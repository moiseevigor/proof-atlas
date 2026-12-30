import SE2Conjugate.DilationConfinement

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter
open scoped Topology

/-- At threshold every sufficiently large physical source of either selected
family lies in any prescribed neighborhood of the single limiting offset. -/
theorem critical_source_confinement {U V w ν : ℝ} (hu : 0<U) (hv : 0<V)
    (hw : 0<w) (hn : 1≤ν) (hm : targetThreshold U V w ∈ Ioo (0:ℝ) 1)
    (root : 2*ν*completeGap (targetThreshold U V w)=sqrt (U^2+V^2)/sqrt (1+w^2))
    {O : Set ℝ} (op : IsOpen O) (center : sqrt (w*V/U)∈O) :
    ∃ S>0, ∀ s≥S, ∀ ε k a : ℝ, ε^2=1 → k∈Ioo (0:ℝ) 1 →
      a∈Ioo (0:ℝ) (π/2) → angleRatio w k a<1 →
      signedU ε w k a (s*ν)=s*U → signedV ε w k a (s*ν)=s*V → offset w k a∈O := by
  let R := sqrt (U^2+V^2)
  have rp : 0<R := sqrt_pos.mpr (by positivity)
  have coord : (V/R)*w/(U/R) = w*V/U := by field_simp
  have roots (x : ℝ) (hx : x∈Icc (0:ℝ) 1)
      (zero : dilationPolynomial U V w (targetThreshold U V w) x=0) : x∈O := by
    have xp : 0<x := by
      rcases hx.1.lt_or_eq with h|h
      · exact h
      · subst x; simp [dilationPolynomial,hv.ne',hw.ne'] at zero
    have char := (dilation_threshold_roots (div_pos hu rp) (div_pos hv rp) hw xp).2
    rw [coord] at char
    exact (char.mp ((dilation_polynomial_level hu xp).mp zero)) ▸ center
  obtain ⟨δ,dp,sep⟩ := Metric.eventually_nhds_iff.mp (dilation_polynomial_localization op roots)
  obtain ⟨S,M,_,sp,mp,_,bound⟩ := dilation_uniform_limit hw hn hu hm root
  refine ⟨max S (1+max (1/δ) (M/δ)),sp.trans_le (le_max_left ..),?_⟩
  intro s large ε k a sign hk ha inside hU hV
  obtain ⟨ss,extra⟩ := max_le_iff.mp large
  have spos := sp.trans_le ss
  have small : 1/s<δ := (div_lt_iff₀ spos).mpr (by
    have H := (div_lt_iff₀ dp).mp (show 1/δ<s by linarith [le_max_left (1/δ) (M/δ)])
    linarith)
  have close : M/s<δ := (div_lt_iff₀ spos).mpr (by
    have H := (div_lt_iff₀ dp).mp (show M/δ<s by linarith [le_max_right (1/δ) (M/δ)])
    linarith)
  obtain ⟨arc,poly⟩ := dilation_source_polynomial_zero hu hw spos hk ha inside hU hV
  have shift := (dilation_corrected_direction hu hw spos sign hk ha inside hU hV).1
  have err := (bound s ss ε k a sign hk ha inside hU hV).1
  apply sep (y:=(V-ε*offset w k a/s,k^2)) _ _ ⟨arc.1.le,arc.2.le⟩ poly
  exact max_lt (shift.trans small) (err.trans_lt close)

end JacobiConcrete.HalfTurn
