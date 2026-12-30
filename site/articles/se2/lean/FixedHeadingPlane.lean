import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import SE2Conjugate.FixedHeadingChart
import SE2Conjugate.RadialConvexity

noncomputable section
namespace SE2Inverse.Separatrix
open Real Set

def planeSheet (s W : ℝ) (hw : W≠0) : Set (ℝ × ℝ) :=
  {x | height (planeChart W x).2 |W| (abs_pos.mpr hw) < s*(planeChart W x).1}

private theorem Hpos (V : ℝ) {w : ℝ} (hw : 0<w) : 0<height V w hw := by
  let p := parameter V w hw
  have hp : 0<p := (graph_root_unique V hw).choose_spec.1.1
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope sinh cosh hp
    continuous_sinh.continuousOn (fun z _ => hasDerivAt_sinh z)
  simp only [sinh_zero,sub_zero] at eq
  have h := cosh_strictMonoOn ht.1.le hp.le ht.2
  apply mul_pos hw (sub_pos.mpr ((one_lt_div (sinh_pos_iff.mpr hp)).mpr ?_))
  linarith [(div_lt_iff₀ hp).mp (eq ▸ h : sinh p/p<cosh p)]

theorem plane_sheet_open_convex (s W : ℝ) (hw : W≠0) :
    IsOpen (planeSheet s W hw) ∧ Convex ℝ (planeSheet s W hw) := by
  let A := planeChart W
  let F := fun v => height v |W| (abs_pos.mpr hw)
  have C : Continuous F := continuous_iff_continuousAt.mpr fun v => by
    have H := (height_analytic v (abs_pos.mpr hw)).continuousAt.comp
      (f:=fun y : ℝ => (y,|W|)) (continuous_id.continuousAt.prodMk continuousAt_const)
    simpa [F,Function.comp_def,heightAt,rootAt,abs_pos.mpr hw,height] using H
  have AC := A.toLinearMap.continuous_of_finiteDimensional
  refine ⟨isOpen_lt (C.comp (continuous_snd.comp AC)) (continuous_const.mul (continuous_fst.comp AC)),?_⟩
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := ((LinearMap.snd ℝ ℝ ℝ).prod
    (s • LinearMap.fst ℝ ℝ ℝ)).comp A.toLinearMap
  have E := (signed_height_strict_convex (abs_pos.mpr hw)).convexOn.convex_strict_epigraph.linear_preimage L
  simpa [planeSheet,L,A,Set.preimage,smul_eq_mul] using E

theorem plane_sheet_components (W : ℝ) (hw : W≠0) :
    let S := fun s => planeSheet s W hw
    planeRegion W hw = S 1 ∪ S (-1) ∧ Disjoint (S 1) (S (-1)) ∧
    ∀ s : ℝ, s^2=1 → (S s).Nonempty ∧
      ∀ x∈S s, connectedComponentIn (planeRegion W hw) x=S s := by
  intro S
  have cover (s : ℝ) (hs : s^2=1) : planeRegion W hw = S s ∪ S (-s) := by
    ext x
    change _ < |(planeChart W x).1| ↔ _ < s*(planeChart W x).1 ∨ _ < -s*(planeChart W x).1
    rcases sq_eq_one_iff.mp hs with rfl|rfl <;> simp [lt_abs,or_comm]
  have disj (s : ℝ) : Disjoint (S s) (S (-s)) := by
    apply Set.disjoint_left.mpr
    intro x h k
    change _ < s*(planeChart W x).1 at h
    change _ < -s*(planeChart W x).1 at k
    linarith [Hpos (planeChart W x).2 (abs_pos.mpr hw)]
  refine ⟨cover 1 (by norm_num),disj 1,?_⟩
  intro s hs
  let a := height 0 |W| (abs_pos.mpr hw)+1
  have witness : (planeChart W).symm (s*a,0) ∈ S s := by
    change height (planeChart W ((planeChart W).symm _)).2 _ _ < s*(planeChart W ((planeChart W).symm _)).1
    rw [LinearEquiv.apply_symm_apply]
    dsimp [a]
    nlinarith only [congrArg (fun z : ℝ => z*(height 0 |W| (abs_pos.mpr hw)+1)) hs]
  refine ⟨⟨_,witness⟩,?_⟩
  intro x hx
  have incl : S s ⊆ planeRegion W hw := (cover s hs) ▸ subset_union_left
  apply Set.Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (plane_sheet_open_convex s W hw).1 (plane_sheet_open_convex (-s) W hw).1 (disj s)
    · rw [←cover s hs];exact connectedComponentIn_subset _ _
    · exact ⟨x,mem_connectedComponentIn (incl hx),hx⟩
  · exact (plane_sheet_open_convex s W hw).2.isPreconnected.subset_connectedComponentIn hx incl

/-- On the ray V=0 the signed graph has one boundary radius, with one separatrix
source there. The strict target region is precisely the open tail. -/
theorem physical_axial_ray {W : ℝ} (hw : W≠0) (e : ℝ × ℝ)
    (unit : e.1^2+e.2^2=1) (axis : (planeChart W e).2=0) :
    let u := |(planeChart W e).1|
    let c := height 0 |W| (abs_pos.mpr hw)/u
    0<u ∧ 0<c ∧ ∀ R : ℝ, 0<R →
      (R • e ∈ planeRegion W hw ↔ c<R) ∧
      ((∃! x : Source, x.reaches (planeChart W (R • e)).1 (planeChart W (R • e)).2 W) ↔ R=c) := by
  intro u c
  have hu : 0<u := by
    apply abs_pos.mpr
    intro h
    have length := plane_chart_unit W e unit
    rw [h,axis] at length
    nlinarith [sq_nonneg W]
  refine ⟨hu,div_pos (Hpos 0 (abs_pos.mpr hw)) hu,?_⟩
  intro R hR
  have V : (planeChart W (R • e)).2=0 := by rw [map_smul];simp [axis]
  have U : |(planeChart W (R • e)).1|=R*u := by
    rw [map_smul];change |R*(planeChart W e).1|=R*u
    rw [abs_mul,abs_of_pos hR]
  constructor
  · change height _ _ _ < _ ↔ _
    rw [V,U]
    exact (div_lt_iff₀ hu).symm
  · rw [←graph_iff_unique_source hw,V,U]
    exact (eq_div_iff hu.ne').symm

/-- The boundary with spatial displacement opposite the final heading and its
reflections have |V|=|R|/2 and |U|=|W||R|/2. Signed R also covers the other direction. -/
theorem boundary_heading_chart (R θ : ℝ) (hc : cos θ≠ -1) :
    let W := tan (θ/2)
    planeChart W (-R*cos θ,-R*sin θ) = (R*W/2,R/2) := by
  intro W
  have C := cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq θ hc
  have S := sin_eq_two_mul_tan_half_div_one_add_tan_half_sq θ
  change cos θ=(1-W^2)/(1+W^2) at C
  change sin θ=2*W/(1+W^2) at S
  rw [C,S]
  ext <;> dsimp only [planeChart,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk]
      <;> field_simp [show 1+W^2≠0 by positivity] <;> ring

/-- An explicit finite threshold excludes every separatrix source on the physical
boundary. It works for both signs of the heading and of the displacement. -/
theorem boundary_heading_no_separatrix (R θ : ℝ) (hc : cos θ≠ -1)
    (hw : tan (θ/2)≠0) (large : 2+(tan (θ/2))^2≤|R|/2) :
    let W := tan (θ/2)
    let z := planeChart W (-R*cos θ,-R*sin θ)
    ¬ ∃ x : Source, x.reaches z.1 z.2 W := by
  intro W z
  rintro ⟨x,hx⟩
  have H := source_on_graph hw hx
  change |z.1|=height z.2 |W| (abs_pos.mpr hw) at H
  dsimp only [z] at H
  rw [boundary_heading_chart R θ hc] at H
  change |R*W/2|=height (R/2) |W| (abs_pos.mpr hw) at H
  have E : height (R/2) |W| (abs_pos.mpr hw)=height (|R|/2) |W| (abs_pos.mpr hw) := by
    rcases le_or_gt 0 R with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,neg_div,height_even]
  rw [E,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at H
  have B := height_lt_asymptotic_line (abs_pos.mpr hw) (V:=|R|/2) (by rwa [sq_abs])
  linarith

end SE2Inverse.Separatrix
