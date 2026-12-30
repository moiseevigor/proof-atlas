import SE2Conjugate.OscillatingJacobianSign
import SE2Conjugate.UmbilicCoordinates

noncomputable section
namespace JacobiConcrete.Winding
open Real Set AmplitudeChart
open scoped Topology ContDiff

private theorem chart_smooth (σ : ℝ) (z : V3) (hk : z 2∈Ioo (0:ℝ) 1) (ca : cos (z 0)≠0) :
    ContDiffAt ℝ ∞ (oscillatingAmplitudeChart σ) z := by
  let pair := fun x : V3 => (x 2,x 0)
  have cp : ContDiffAt ℝ ∞ pair z := by dsimp [pair];fun_prop
  obtain ⟨F,E⟩ := incomplete_integrals_smooth (z:=pair z) hk
  have f := F.comp z cp
  have e := E.comp z cp
  change ContDiffAt ℝ ∞ (first 0) z at f
  change ContDiffAt ℝ ∞ (second 0) z at e
  have r := (radicand_pos _ hk.1 hk.2 (z 0)).ne'
  have r' := (radicand_pos _ hk.1 hk.2 (z 1)).ne'
  have den := mul_ne_zero hk.1.ne' ca
  apply contDiffAt_pi.mpr
  intro i; fin_cases i
  · change ContDiffAt ℝ ∞ (fun x : V3 => (first 0 x-second 0 x)/x 2*(cos (x 1)/cos (x 0))) z
    fun_prop (disch := first | assumption | exact hk.1.ne')
  · change ContDiffAt ℝ ∞ (fun x : V3 => -σ*(x 2^2*cos (x 0)*sin (x 0)+speed (x 2) (x 0)*(first 0 x-second 0 x))/(x 2*cos (x 0))*sin (x 1)) z
    unfold speed;fun_prop (disch := assumption)
  · change ContDiffAt ℝ ∞ (fun x : V3 => -σ*tan (x 0)*speed (x 2) (x 1)) z
    simp only [tan_eq_sin_div_cos,speed];fun_prop (disch := assumption)

theorem oscillating_cell_local_homeomorph {σ : ℝ} (hs : σ^2=1) (n : ℕ) (hn : 0<n) :
    IsLocalHomeomorphOn (oscillatingAmplitudeChart σ) (windingCell n 0 (2*π)) := by
  intro z hz
  obtain ⟨off,_,hk⟩ := hz
  have cp := cos_pos_of_mem_Ioo (abs_lt.mp off)
  have ca : cos (z 0) ≠ 0 := by
    rw [show z 0=(z 0-n*π)+n*π by ring,cos_add_nat_mul_pi]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) cp.ne'
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have high : π/2≤z 0 := by linarith [(abs_lt.mp off).1,mul_le_mul_of_nonneg_right one pi_pos.le]
  have neg := oscillating_jacobian_neg σ (z 2) (z 0) (z 1) hk high ca hs
  have rep : ![z 0,z 1,z 2]=z := by ext i;fin_cases i <;> rfl
  rw [rep] at neg
  let L := fderiv ℝ (oscillatingAmplitudeChart σ) z
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hv'
    exact neg.ne ((nontrivial_kernel_iff _ _).mp ⟨v,hv',hv⟩)
  let B := (L.toLinearMap.linearEquivOfInjective inj rfl).toContinuousLinearEquiv
  have smooth := chart_smooth σ z hk ca
  have one' : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have der : HasFDerivAt (oscillatingAmplitudeChart σ) (B : V3 →L[ℝ] V3) z := by
    have eq : (B : V3 →L[ℝ] V3)=L := by ext x i; rfl
    rw [eq]
    exact (smooth.differentiableAt one').hasFDerivAt
  exact ⟨smooth.toOpenPartialHomeomorph _ der one',smooth.mem_toOpenPartialHomeomorph_source der one',rfl⟩

/-- Each target off the three seams has exactly one unwrapped source
in a given positive winding cell and orientation chart. -/
theorem oscillating_octant_unique {σ u v w : ℝ} (hs : σ^2=1) (hu : u^2=1)
    (hv : v^2=1) (hw : w^2=1) (n : ℕ) (hn : 0<n) :
    let O := windingOctant u v w
    let F := windingCellMap σ n 0 (2*π) O
    ∀ t, ∃! z, F z=t := by
  intro O F
  apply oscillating_octant_one_sheet hs hu hv hw n hn
  let D := windingCell n 0 (2*π) ∩ oscillatingAmplitudeChart σ ⁻¹' O
  have op : IsOpen O := (oscillating_octant_convex hu hv hw).2.2
  have loc := oscillating_cell_local_homeomorph hs n hn
  have od : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨⟨off,mid,hk⟩,hit⟩ := hz
    have sn : sin (z 1)≠0 := by
      intro h
      have hh := hit.2.1
      change sign ((-σ*_/_)*sin (z 1))=v at hh
      rw [h,mul_zero,sign_zero] at hh
      rw [←hh] at hv;norm_num at hv
    have inside : z 1∈Ioo 0 (2*π) := by
      refine ⟨lt_of_le_of_ne mid.1 ?_,lt_of_le_of_ne mid.2 ?_⟩
      · intro h;exact sn (by rw [←h,sin_zero])
      · intro h;exact sn (by rw [h,sin_two_pi])
    have cut : Continuous (fun x : V3 => |x 0-n*π|) := by fun_prop
    have hcell : z∈windingCell n 0 (2*π) := ⟨off,mid,hk⟩
    filter_upwards [cut.continuousAt (Iio_mem_nhds off),
      (continuous_apply (1:Fin 3)).continuousAt (Ioo_mem_nhds inside.1 inside.2),
      (continuous_apply (2:Fin 3)).continuousAt (Ioo_mem_nhds hk.1 hk.2),
      loc.continuousAt hcell (op.mem_nhds hit)] with x a b c h
    exact ⟨⟨a,⟨b.1.le,b.2.le⟩,c⟩,h⟩
  have comp := loc.comp (od.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn (s:=univ))
    (show MapsTo (Subtype.val : D → V3) univ (windingCell n 0 (2*π)) from fun x _ => x.property.1)
  apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
  apply IsLocalHomeomorphOn.of_comp_left (g:=(Subtype.val : O → V3)) (f:=F) comp
    op.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
  intro x _
  exact (op.isOpenEmbedding_subtypeVal.isInducing.continuousAt_iff).mpr (comp.continuousAt (x:=x) trivial)

end JacobiConcrete.Winding
