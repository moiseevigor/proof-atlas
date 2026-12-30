import SE2Conjugate.DilationExclusion
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter
open scoped Topology

/-- Clearing the radius denominators keeps the residual continuous even at x=0. -/
def dilationPolynomial (U z w m x : ℝ) :=
  U^2*(x^2)^2+(U^2*w^2+z^2-(1+w^2)*(U^2+z^2)*m)*x^2+z^2*w^2

theorem dilation_polynomial_level {U z w m x : ℝ} (hu : 0<U) (hx : 0<x) :
    let R := sqrt (U^2+z^2)
    dilationPolynomial U z w m x=0 ↔ limitingModulus (U/R) (z/R) w x=m := by
  intro R
  rw [dilation_quadratic hx]
  have rp : 0<R := sqrt_pos.mpr (by positivity)
  have rs : R^2=U^2+z^2 := sq_sqrt (by positivity)
  unfold dilationPolynomial
  field_simp [rp.ne']
  rw [rs]
  constructor <;> intro H <;> linear_combination H

theorem dilation_source_polynomial_zero {U V w s ν k a ε : ℝ} (hu : 0<U) (hw : 0<w)
    (hs : 0<s) (hk : k∈Ioo (0:ℝ) 1) (ha : a∈Ioo (0:ℝ) (π/2))
    (inside : angleRatio w k a<1) (hU : signedU ε w k a (s*ν)=s*U)
    (hV : signedV ε w k a (s*ν)=s*V) :
    let x := offset w k a
    x∈Ioo (0:ℝ) 1 ∧ dilationPolynomial U (V-ε*x/s) w (k^2) x=0 := by
  intro x
  have fac : 0≤firstDirection w k a := div_nonneg (sqrt_nonneg _) (speed_pos k hk.1 hk.2 a).le
  have prod : 0<signedDrift ε k a (s*ν)*firstDirection w k a := by
    change 0<signedU ε w k a (s*ν); rw [hU]; exact mul_pos hs hu
  obtain ⟨arc,poly⟩ := dilation_source_polynomial hw hk ha inside (pos_of_mul_pos_left prod fac)
  change x∈Ioo (0:ℝ) 1 at arc
  refine ⟨arc,(dilation_polynomial_level hu arc.1).mpr ?_⟩
  let z := V-ε*x/s
  have vert : s*V-ε*x=s*z := by dsimp [z]; field_simp [hs.ne']
  have len : sqrt ((s*U)^2+(s*z)^2)=s*sqrt (U^2+z^2) := by
    rw [show (s*U)^2+(s*z)^2=s^2*(U^2+z^2) by ring,sqrt_mul (sq_nonneg _),sqrt_sq hs.le]
  change limitingModulus _ _ w x=k^2 at poly
  rw [hU,hV] at poly
  change limitingModulus ((s*U)/sqrt ((s*U)^2+(s*V-ε*x)^2))
    ((s*V-ε*x)/sqrt ((s*U)^2+(s*V-ε*x)^2)) w x=k^2 at poly
  rwa [vert,len,mul_div_mul_left _ _ hs.ne',mul_div_mul_left _ _ hs.ne'] at poly

/-- A compact interval of source coordinates prevents additional roots from
appearing away from the zero set when the two parameters move. -/
theorem dilation_polynomial_localization {U V w m : ℝ} {O : Set ℝ} (op : IsOpen O)
    (roots : ∀ x∈Icc (0:ℝ) 1, dilationPolynomial U V w m x=0 → x∈O) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (V,m), ∀ x∈Icc (0:ℝ) 1, dilationPolynomial U p.1 w p.2 x=0 → x∈O := by
  let X := Icc (0:ℝ) 1
  let bad : Set ((ℝ × ℝ) × X) := {y | dilationPolynomial U y.1.1 w y.1.2 y.2=0 ∧ (y.2:ℝ)∉O}
  have closed : IsClosed bad := by
    apply IsClosed.inter
    · apply isClosed_eq _ continuous_const
      unfold dilationPolynomial; fun_prop
    · exact op.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd)
  have image := isClosedMap_fst_of_compactSpace bad closed
  have outside : (V,m) ∉ Prod.fst '' bad := by
    rintro ⟨⟨p,x⟩,⟨zero,away⟩,rfl⟩
    exact away (roots x x.property zero)
  filter_upwards [image.isOpen_compl.mem_nhds outside] with p hp x hx zero
  by_contra away
  exact hp ⟨(p,⟨x,hx⟩),⟨zero,away⟩,rfl⟩

/-- Above threshold, any open neighborhoods of the two limiting coordinates
capture every sufficiently large physical source of either selected sign. -/
theorem dilation_two_root_confinement {U V w ν m : ℝ} (hu : 0<U) (hv : 0<V)
    (hw : 0<w) (hn : 1≤ν) (hm : m∈Ioo (0:ℝ) 1) (sector : w*V<U)
    (root : 2*ν*completeGap m=sqrt (U^2+V^2)/sqrt (1+w^2))
    (above : targetThreshold U V w<m) :
    let ρ := sqrt (U^2+V^2)
    ∃ L R : ℝ, w*V/U<L ∧ L<R ∧ R<1 ∧
      (∀ x>0, limitingModulus (U/ρ) (V/ρ) w x=m ↔ x=L ∨ x=R) ∧
      ∀ O : Set ℝ, IsOpen O → L∈O → R∈O → ∃ S>0, ∀ s≥S, ∀ ε k a : ℝ,
      ε^2=1 → k∈Ioo (0:ℝ) 1 → a∈Ioo (0:ℝ) (π/2) → angleRatio w k a<1 →
      signedU ε w k a (s*ν)=s*U → signedV ε w k a (s*ν)=s*V → offset w k a∈O := by
  intro ρ
  have pos : 0<ρ := sqrt_pos.mpr (by positivity)
  have N := (dilation_zero_scale (w:=w) hu hv (show (0:ℝ)<1 by norm_num)).2
  have A : V/ρ*w<U/ρ := by field_simp [pos]; linarith
  obtain ⟨L,R,bl,lr,ru,_,onlyRoots,_⟩ :=
    dilation_limiting_roots (div_pos hu pos) (div_pos hv pos) hw N A above hm.2
  have lo : (V/ρ)*w/(U/ρ)=w*V/U := by field_simp [pos.ne',hu.ne']
  refine ⟨L,R,lo ▸ bl,lr,ru,onlyRoots,?_⟩
  intro O op left right
  have roots (x : ℝ) (hx : x∈Icc (0:ℝ) 1) (zero : dilationPolynomial U V w m x=0) : x∈O := by
    have xp : 0<x := by
      rcases hx.1.lt_or_eq with h|h
      · exact h
      · subst x; simp [dilationPolynomial,hv.ne',hw.ne'] at zero
    rcases (onlyRoots x xp).mp ((dilation_polynomial_level hu xp).mp zero) with rfl|rfl <;> assumption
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
