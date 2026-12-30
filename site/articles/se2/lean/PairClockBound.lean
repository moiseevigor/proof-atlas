import SE2Conjugate.PairSourceOrder
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace SE2Inverse.PairOrder
open Real Set

theorem momentum_reciprocal_deficit {u V w a : ℝ} (hu : 0<u) (hw : 0<w) (hn : a≠0) :
    1/(lineMomentum u V w a)^2 - w^2/4 =
      a^2/4+(a^2+w^2)*(V-a)^2/(4*u^2*a^2) := by
  have rad : 0 < (a^2+w^2)*(u^2*a^2+(V-a)^2) := by positivity
  unfold lineMomentum
  rw [div_pow,mul_pow,sq_abs,sq_sqrt rad.le]
  field_simp [hu.ne',hn,rad.ne']; ring

theorem line_momentum_bounds {u V w a : ℝ} (hu : 0<u) (hw : 0<w) (hn : a≠0) :
    lineMomentum u V w a ∈ Ioo 0 (2/w) := by
  have pos : 0 < lineMomentum u V w a := by unfold lineMomentum; positivity
  have rhs : 0 < a^2/4+(a^2+w^2)*(V-a)^2/(4*u^2*a^2) := by positivity
  have deficit := momentum_reciprocal_deficit (V:=V) hu hw hn
  have less : w^2/4 < 1/(lineMomentum u V w a)^2 := by linarith
  have bound := (div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos pos)).mp less
  refine ⟨pos,(lt_div_iff₀ hw).mpr ?_⟩
  by_contra! h
  have H := pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) h 2
  nlinarith only [H,bound]

/-- At w=3/4 the gap between any two branch clocks changes by less than
4/3 across a nonzero segment of width at most one half, including fold
endpoints where only one-sided continuity is available. -/
theorem half_segment_clock_gap {L R V : ℝ} {T₁ T₂ : ℝ → ℝ} (lr : L<R) (width : R-L≤1/2)
    (c₁ : ContinuousOn T₁ (Icc L R)) (c₂ : ContinuousOn T₂ (Icc L R))
    (rates : ∀ u ∈ Ioo L R, 0<u ∧ ∃ a b : ℝ, a≠0 ∧ b≠0 ∧
      HasDerivAt T₁ (lineMomentum u V (3/4) a) u ∧
      HasDerivAt T₂ (lineMomentum u V (3/4) b) u) :
    |(T₂ R-T₁ R)-(T₂ L-T₁ L)| < 4/3 := by
  let f := fun u => T₂ u-T₁ u
  have diff : DifferentiableOn ℝ f (Ioo L R) := by
    intro u h
    obtain ⟨_,_,_,_,_,p,q⟩ := rates u h
    exact (q.sub p).differentiableAt.differentiableWithinAt
  obtain ⟨u,h,slope⟩ := exists_deriv_eq_slope f lr (c₂.sub c₁) diff
  obtain ⟨hu,a,b,an,bn,p,q⟩ := rates u h
  have A := line_momentum_bounds (V:=V) hu (show (0:ℝ)<3/4 by norm_num) an
  have B := line_momentum_bounds (V:=V) hu (show (0:ℝ)<3/4 by norm_num) bn
  have eq : deriv f u = _ := (q.sub p).deriv
  rw [eq] at slope
  have bound : |lineMomentum u V (3/4) b-lineMomentum u V (3/4) a| < 8/3 := by
    apply abs_lt.mpr; constructor <;> linarith [A.1,A.2,B.1,B.2]
  rw [slope,abs_div,abs_of_pos (sub_pos.mpr lr)] at bound
  exact ((div_lt_iff₀ (sub_pos.mpr lr)).mp bound).trans_le (by linarith)

end SE2Inverse.PairOrder
