import SE2Conjugate.ZeroSeamEndpointRegular
import SE2Conjugate.RawWindingFiber

noncomputable section
namespace JacobiConcrete.Winding
open Real Set AmplitudeChart

/-- Recover position and principal heading from the finite half-angle target. -/
def principalCartesian (b : V3) : V3 :=
  ![2*(b 0*b 2-b 1)/(1+b 2^2), -2*(b 0+b 1*b 2)/(1+b 2^2), 2*arctan (b 2)]

private theorem target_inverse (b : V3) : windingTarget (principalCartesian b)=b := by
  ext i
  fin_cases i <;> simp [windingTarget,principalCartesian]
  all_goals field_simp [show (1:ℝ)+b 2^2≠0 by positivity]; ring

private theorem differentiable_of_det_neg {f : V3 → V3} {z : V3}
    (h : (jacobian f z).det<0) : DifferentiableAt ℝ f z := by
  by_contra hd
  have eq : jacobian f z=0 := by
    ext i j
    simp [jacobian,fderiv_zero_of_not_differentiableAt hd]
  rw [eq,Matrix.det_zero] at h
  exact lt_irrefl _ h

/-- In Cartesian position and principal heading the oscillating endpoint
has positive Jacobian in amplitude parameters for every positive finite
half-time. The change back to half-angle coordinates reverses orientation. -/
theorem oscillating_cartesian_det_pos (σ k A η : ℝ) (hk : k∈Ioo (0:ℝ) 1)
    (hA : 0<A) (ca : cos A≠0) (hs : σ^2=1) :
    (jacobian (principalCartesian ∘ oscillatingAmplitudeChart σ) ![A,η,k]).det>0 := by
  let z : V3 := ![A,η,k]
  let F := oscillatingAmplitudeChart σ
  let G := principalCartesian ∘ F
  have neg := oscillating_all_cells_jacobian_neg σ k A η hk hA ca hs
  have df : DifferentiableAt ℝ F z := differentiable_of_det_neg neg
  have inv : DifferentiableAt ℝ principalCartesian (F z) := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> dsimp [principalCartesian]
    · fun_prop (disch := positivity)
    · fun_prop (disch := positivity)
    · exact ((differentiableAt_arctan _).comp (F z) (differentiableAt_apply ..)).const_mul 2
  have dg : DifferentiableAt ℝ G z := inv.comp z df
  have finite : cos (G z 2/2)≠0 := by
    change cos (2*arctan (F z 2)/2)≠0
    simpa using (cos_arctan_pos (F z 2)).ne'
  have orient := (winding_target_det (G z) finite).2
  have idF : windingTarget ∘ G=F := funext (fun x => target_inverse (F x))
  have dt := differentiable_of_det_neg orient
  have mat : jacobian F z=jacobian windingTarget (G z)*jacobian G z := by
    calc
      jacobian F z=jacobian (windingTarget ∘ G) z := congrArg (fun f => jacobian f z) idF.symm
      _ = _ := by
        rw [jacobian_eq_linearMatrix,jacobian_eq_linearMatrix,jacobian_eq_linearMatrix,
          fderiv_comp z dt dg,linearMatrix_comp]
  change (jacobian F z).det<0 at neg
  rw [mat,Matrix.det_mul] at neg
  exact pos_of_mul_neg_right neg orient.le

/-- The Cartesian chart returns exactly the flow position and the
principal representative of its lifted heading. -/
theorem oscillating_cartesian_flow_endpoint {k σ : ℝ} (hk : k∈Ioo (0:ℝ) 1) (sg : σ^2=1)
    (τ p : ℝ) (hp : 0<p) (finite : cn k hk.1 hk.2 p≠0) :
    let a := amplitude k hk.1 hk.2
    let z : V3 := ![a p,a τ,k]
    let f := oscillatingFlow hk σ (τ-p) (2*p)
    let w := tan (f 2/2)
    principalCartesian (oscillatingAmplitudeChart σ z)=![f 0,f 1,2*arctan w] ∧
      (jacobian (principalCartesian ∘ oscillatingAmplitudeChart σ) z).det>0 := by
  intro a z f w
  have ap := amplitude_strictMono k hk.1 hk.2 hp
  rw [amplitude_zero] at ap
  refine ⟨?_,oscillating_cartesian_det_pos σ k _ _ hk ap finite sg⟩
  rw [(oscillating_flow_chart_regular hk sg τ p hp finite).2.1]
  change principalCartesian ![-(f 1-f 0*w)/2,-(f 0+f 1*w)/2,w]=_
  ext i
  fin_cases i <;> simp [principalCartesian]
  all_goals field_simp [show (1:ℝ)+w^2≠0 by positivity]; ring

end JacobiConcrete.Winding
