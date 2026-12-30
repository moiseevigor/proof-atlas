import SE2Conjugate.AffineSlopeCuts

noncomputable section
namespace SE2Inverse.Trial
open Real Set
variable (I : Trial)

/-- At a collision of the circle coordinates, the forward half-plane
selects the positive square root in the rotation identity. -/
theorem collision_on_seam (hs : sin I.θ ≠ 0) (hc : I.C=0)
    (hd : I.D^2=I.z^2) (hf : 0≤cos I.θ+I.z*sin I.θ) :
    I.x*cos (I.θ/2)+I.y*sin (I.θ/2)=0 := by
  let t := I.θ/2
  have two : I.θ=2*t := by dsimp [t]; ring
  have rot : I.D^2+(cos I.θ+I.z*sin I.θ)^2=1+I.z^2 := by
    unfold D
    linear_combination (1+I.z^2)*sin_sq_add_cos_sq I.θ
  have h : cos I.θ+I.z*sin I.θ=1 := by nlinarith
  have sn : sin I.θ=2*sin t*cos t := two ▸ sin_two_mul _
  have cs : cos I.θ=cos t^2-sin t^2 := by rw [show cos I.θ=2*cos t^2-1 from two ▸ cos_two_mul _]; linarith [sin_sq_add_cos_sq t]
  have st : sin t≠0 := by intro e; simp [e] at sn; exact hs sn
  have prod : sin t*(I.z*cos t-sin t)=0 := by
    rw [sn,cs] at h
    linarith only [h,sin_sq_add_cos_sq t]
  have zc := (mul_eq_zero.mp prod).resolve_left st
  change I.x+I.y*I.z=0 at hc
  change I.x*cos t+I.y*sin t=0
  linear_combination cos t*hc-I.y*zc

/-- A closed description of the possible slopes under two uniform bounds.
The redundant endpoint inequalities retain information when C vanishes. -/
def boundedSlope (a M : ℝ) : Prop :=
  a*I.h ≤ I.x*I.z-I.y ∧ 0≤cos I.θ+I.z*sin I.θ ∧
  I.z^2≤M*(1+I.z^2) ∧ I.D^2≤M*(1+I.z^2) ∧
  4*I.C^2*I.z^2+(I.C^2+(I.D^2-I.z^2))^2≤4*I.C^2*(M*(1+I.z^2))

theorem boundedSlope_of_admissible {a M : ℝ} (ha : I.Admissible)
    (la : a≤I.A) (ub : I.m≤M) : I.boundedSlope a M := by
  have hp := I.h_pos
  have hsq : I.h^2=1+I.z^2 := sq_sqrt (by positivity)
  have circ := I.data_spec ha.1
  have bound (z f : ℝ) (e : f^2+(z/I.h)^2=I.m) : z^2≤M*(1+I.z^2) := by
    rw [div_pow] at e
    rw [←hsq]
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mp
    linarith [sq_nonneg f]
  refine ⟨(le_div_iff₀ hp).mp la,ha.2.1.le,bound _ _ circ.2.1,bound _ _ circ.2.2,?_⟩
  have u := (div_le_iff₀ (by positivity : 0<1+I.z^2)).mp ub
  rw [div_pow] at u
  have v := (div_le_iff₀ (sq_pos_of_ne_zero (mul_ne_zero (by norm_num : (2:ℝ)≠0) ha.1))).mp
    (show (I.C^2+(I.D^2-I.z^2))^2/(2*I.C)^2 ≤ M*(1+I.z^2)-I.z^2 by linarith only [u])
  linarith only [v]

theorem admissible_of_boundedSlope {a M : ℝ} (ha : 0<a) (hm : M<1)
    (hs : sin I.θ ≠ 0) (seam : I.x*cos (I.θ/2)+I.y*sin (I.θ/2)≠0)
    (h : I.boundedSlope a M) : I.Admissible := by
  obtain ⟨ax,hf,_,hd,poly⟩ := h
  have hc : I.C≠0 := by
    intro eq
    rw [eq] at poly
    simp at poly
    exact seam (I.collision_on_seam hs eq (by nlinarith) hf)
  have rot : I.D^2+(cos I.θ+I.z*sin I.θ)^2=1+I.z^2 := by
    unfold D
    linear_combination (1+I.z^2)*sin_sq_add_cos_sq I.θ
  have strict := mul_lt_mul_of_pos_right hm (by positivity : 0<1+I.z^2)
  have pos := mul_pos ha I.h_pos
  apply I.admissible_factor_signs.mpr
  refine ⟨hc,by nlinarith,by linarith,?_⟩
  have gap := mul_lt_mul_of_pos_left strict (by positivity : 0<4*I.C^2)
  linarith only [poly,gap]

theorem compact_boundedSlopes (a M : ℝ) (hm : M<1) :
    IsCompact {z : ℝ | ({I with z:=z}).boundedSlope a M} := by
  let R := √(M/(1-M))
  apply (isCompact_Icc (a := -R) (b := R)).of_isClosed_subset
  · unfold boundedSlope h C D
    have closed (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) : IsClosed (fun z => f z ≤ g z) := isClosed_le hf hg
    repeat' apply IsClosed.inter
    all_goals exact closed _ _ (by fun_prop) (by fun_prop)
  · intro z hz
    have q := hz.2.2.1
    change z^2≤M*(1+z^2) at q
    have hq : z^2≤M/(1-M) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hR : |z|≤R := by simpa [R,Real.sqrt_sq_eq_abs] using sqrt_le_sqrt hq
    exact abs_le.mp hR
/-- A continuous inverse level inherits compact superlevels from the physical
displacement and modulus estimates, even if it is undefined at chart cuts. -/
theorem compact_slope_superlevel (N : ℝ → ℝ) (ell a M : ℝ) (ha : 0<a) (hm : M<1)
    (hs : sin I.θ ≠ 0) (seam : I.x*cos (I.θ/2)+I.y*sin (I.θ/2)≠0)
    (cont : ContinuousOn N {z | ({I with z:=z}).Admissible})
    (bounds : ∀ z, ({I with z:=z}).Admissible → ell≤N z →
      a≤({I with z:=z}).A ∧ ({I with z:=z}).m≤M) :
    IsCompact {z | ({I with z:=z}).Admissible ∧ ell≤N z} := by
  let K := {z : ℝ | ({I with z:=z}).boundedSlope a M}
  have compact : IsCompact K := I.compact_boundedSlopes a M hm
  have inside : K ⊆ {z | ({I with z:=z}).Admissible} := fun z hz =>
    ({I with z:=z}).admissible_of_boundedSlope ha hm hs seam hz
  have eq : {z | ({I with z:=z}).Admissible ∧ ell≤N z} = K ∩ N ⁻¹' Ici ell := by
    ext z
    constructor
    · rintro ⟨adm,level⟩
      obtain ⟨la,ub⟩ := bounds z adm level
      exact ⟨({I with z:=z}).boundedSlope_of_admissible adm la ub,level⟩
    · rintro ⟨hz,level⟩
      exact ⟨inside hz,level⟩
  rw [eq]
  exact compact.of_isClosed_subset
    ((cont.mono inside).preimage_isClosed_of_isClosed compact.isClosed isClosed_Ici)
    inter_subset_left
end SE2Inverse.Trial
