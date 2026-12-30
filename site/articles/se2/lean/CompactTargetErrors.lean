import SE2Conjugate.JointCriticalTargets
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
namespace JacobiConcrete.FirstCaustic
open Real Set
open scoped Topology

/-- A common first-order error bound in the modulus for a C¹ family
along the zero slice of a compact set of phase pairs. -/
theorem compact_modulus_error {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    {F : ℝ×ℝ×ℝ → ℝ} (h : ∀ y∈P, ContDiffAt ℝ 1 F (0,y)) :
    ∃ C : ℝ, ∀ᶠ m : ℝ in 𝓝 0, ∀ y∈P, |F (m,y)-F (0,y)| ≤ C*|m| := by
  apply hc.induction_on (p:=fun S => ∃ C : ℝ, ∀ᶠ m : ℝ in 𝓝 0,
    ∀ y∈S, |F (m,y)-F (0,y)| ≤ C*|m|)
  · exact ⟨0, Filter.Eventually.of_forall (by simp)⟩
  · intro s t st ⟨C,hC⟩
    exact ⟨C,hC.mono fun _ hm y hy => hm y (st hy)⟩
  · intro s t ⟨A,hA⟩ ⟨B,hB⟩
    refine ⟨max A B,?_⟩
    filter_upwards [hA,hB] with m ha hb
    intro y hy
    rcases hy with hs|ht
    · exact (ha y hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · exact (hb y ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  · intro y hy
    obtain ⟨K,S,hS,hK⟩ := (h y hy).exists_lipschitzOnWith
    rw [nhds_prod_eq] at hS
    obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp hS
    refine ⟨V,nhdsWithin_le_nhds hV,K,?_⟩
    filter_upwards [hU] with m hm
    intro z hz
    have H := hK.dist_le_mul (x:=(m,z)) (y:=(0,z)) (hUV ⟨hm,hz⟩) (hUV ⟨mem_of_mem_nhds hU,hz⟩)
    simpa [Prod.dist_eq,Real.dist_eq] using H

def innerTargetFormula (x : ℝ×ℝ×ℝ) :=
  let c := centralCoefficients x.2.1 x.2.2 x.1
  2*c.1/(-c.2.1 + sqrt (c.2.1^2-4*x.1*c.2.2*c.1))

def outerTargetFormula (x : ℝ×ℝ×ℝ) :=
  let c := centralCoefficients x.2.1 x.2.2 x.1
  (-c.2.1 + sqrt (c.2.1^2-4*x.1*c.2.2*c.1))/(2*c.2.2)

theorem compact_inner_target_error {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (adm : ∀ y∈P, 0<cos y.1-cos y.2 ∧ 0<sin (y.2-y.1)) :
    ∃ C : ℝ, ∀ᶠ m : ℝ in 𝓝 0, ∀ y∈P,
      |innerTargetFormula (m,y)-innerTargetFormula (0,y)| ≤ C*|m| :=
  compact_modulus_error hc fun y hy => (joint_critical_targets (adm y hy).1 (adm y hy).2).1.contDiffAt

theorem compact_outer_target_error {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (adm : ∀ y∈P, 0<cos y.1-cos y.2 ∧ 0<sin (y.2-y.1) ∧ cos y.1*cos y.2<0) :
    ∃ C : ℝ, ∀ᶠ m : ℝ in 𝓝 0, ∀ y∈P,
      |outerTargetFormula (m,y)-outerTargetFormula (0,y)| ≤ C*|m| :=
  compact_modulus_error hc fun y hy =>
    ((joint_critical_targets (adm y hy).1 (adm y hy).2.1).2 (adm y hy).2.2).contDiffAt

private def endpoints (y : ℝ×ℝ) := (y.1-y.2,y.1+y.2)

private theorem endpoints_admissible {y : ℝ×ℝ}
    (hy : y.1∈Ioo 0 π ∧ y.2∈Ioo 0 (π/2)) :
    0<cos (endpoints y).1-cos (endpoints y).2 ∧ 0<sin ((endpoints y).2-(endpoints y).1) := by
  obtain ⟨⟨ma,mb⟩,⟨ea,eb⟩⟩ := hy
  have sm := sin_pos_of_pos_of_lt_pi ma mb
  have se := sin_pos_of_pos_of_lt_pi ea (by linarith : y.2<π)
  dsimp only [endpoints]
  constructor
  · rw [cos_sub,cos_add];linarith [mul_pos sm se]
  · rw [show y.1+y.2-(y.1-y.2)=2*y.2 by ring]
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private theorem inner_target_center {y : ℝ×ℝ} (hy : y.1∈Ioo 0 π ∧ y.2∈Ioo 0 (π/2)) :
    innerTargetFormula (0,endpoints y)=criticalScale y.1 y.2 := by
  let c := centralCoefficients (endpoints y).1 (endpoints y).2 0
  have B := (central_coefficients_limit (endpoints y).1 (endpoints y).2).1
  change c.2.1=_ at B
  have adm := endpoints_admissible hy
  have bn : c.2.1<0 := B ▸ div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) adm.2) adm.1
  have root : c.1+c.2.1*criticalScale y.1 y.2=0 := inner_coefficient_center hy.1 hy.2
  change 2*c.1/(-c.2.1+sqrt (c.2.1^2-4*0*c.2.2*c.1))=_
  simp only [mul_zero,zero_mul,sub_zero,sqrt_sq_eq_abs,abs_of_neg bn]
  apply (div_eq_iff (by linarith)).2
  linarith only [root]

/-- The uniform target error in the original bisector coordinates, with
the manuscript's explicit leading coefficient. -/
theorem compact_inner_target_expansion {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (adm : ∀ y∈P, y.1∈Ioo 0 π ∧ y.2∈Ioo 0 (π/2)) :
    ∃ C : ℝ, ∀ᶠ m : ℝ in 𝓝 0, ∀ y∈P,
      |innerTargetFormula (m,y.1-y.2,y.1+y.2)-criticalScale y.1 y.2| ≤ C*|m| := by
  obtain ⟨C,h⟩ := compact_inner_target_error (hc.image (f:=endpoints) (by unfold endpoints;fun_prop))
    (fun z ⟨y,hy,eq⟩ => eq ▸ endpoints_admissible (adm y hy))
  refine ⟨C,h.mono ?_⟩
  intro m hm y hy
  have bound := hm (endpoints y) ⟨y,hy,rfl⟩
  rw [inner_target_center (adm y hy)] at bound
  exact bound

theorem compact_outer_target_expansion {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (adm : ∀ y∈P, (y.1∈Ioo 0 π ∧ y.2∈Ioo 0 (π/2)) ∧ cos (y.1-y.2)*cos (y.1+y.2)<0) :
    ∃ C : ℝ, ∀ᶠ m : ℝ in 𝓝 0, ∀ y∈P,
      |outerTargetFormula (m,y.1-y.2,y.1+y.2)-outerScale (y.1-y.2) (y.1+y.2)| ≤ C*|m| := by
  have facts y (hy : y∈P) := endpoints_admissible (adm y hy).1
  obtain ⟨C,h⟩ := compact_outer_target_error (hc.image (f:=endpoints) (by unfold endpoints;fun_prop))
    (fun z ⟨y,hy,eq⟩ => eq ▸ ⟨(facts y hy).1,(facts y hy).2,(adm y hy).2⟩)
  refine ⟨C,h.mono ?_⟩
  intro m hm y hy
  have zero : outerTargetFormula (0,endpoints y)=outerScale (endpoints y).1 (endpoints y).2 :=
    (analytic_outer_target (facts y hy).1 (adm y hy).2 (facts y hy).2).2.1
  have bound := hm (endpoints y) ⟨y,hy,rfl⟩
  rw [zero] at bound
  exact bound

end JacobiConcrete.FirstCaustic
