import SE2Conjugate.RayProfile
import SE2Conjugate.TailEndpointLimit

noncomputable section
namespace SE2Inverse.RayProfile
open Real Set Filter JacobiConcrete.Seam
open scoped Topology

/-- At a moving cut the numerator evaluated on the unit-modulus face grows
like the ray radius. The two signed short integrals contribute lower order. -/
theorem ray_cut_residue_ratio (a b σ τ : ℝ)
    (ha : |sin a| < 1) (hb : |sin b| < 1) :
    let x := fun R => cut a b R σ τ
    let s := fun R => sin (movingAngle a R (x R))
    let t := fun R => sin (movingAngle b R (x R))
    Tendsto (fun R : ℝ => (R * √(1-(x R/R)^2) +
      σ * shortIntegral (s R) 1 - τ * shortIntegral (t R) 1)/R) atTop (𝓝 1) := by
  intro x s t
  have hx : Tendsto x atTop (𝓝 (σ*cos a-τ*cos b)) :=
    ray_endpoint_limit _ _
  have small : Tendsto (fun R => x R/R) atTop (𝓝 0) := hx.div_atTop (show Tendsto (fun R : ℝ => R) atTop atTop from tendsto_id)
  have angle (c : ℝ) : Tendsto (fun R => sin (movingAngle c R (x R))) atTop (𝓝 (sin c)) := by
    have H := continuous_sin.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := c)).sub (continuous_arcsin.continuousAt.tendsto.comp small))
    simpa [movingAngle, Function.comp_def] using H
  have correction (c : ℝ) (hc : |sin c|<1) :
      Tendsto (fun R => shortIntegral (sin (movingAngle c R (x R))) 1) atTop
        (𝓝 (shortIntegral (sin c) 1)) := by
    have sq : sin c ^ 2 < 1 := by
      nlinarith [mul_pos (sub_pos.mpr hc) (by linarith [abs_nonneg (sin c)] : 0<1+|sin c|), sq_abs (sin c)]
    have pair : Tendsto (fun R => ((1:ℝ), sin (movingAngle c R (x R)))) atTop (𝓝 (1,sin c)) :=
      (tendsto_const_nhds (x := (1:ℝ))).prodMk_nhds (angle c)
    have val := (short_joint_derivative (m := 1) (s := sin c) sq sq).continuousAt.tendsto.comp pair
    simpa only [Function.comp_def] using val
  have low := ((tendsto_const_nhds (x := σ)).mul (correction a ha) |>.sub
    ((tendsto_const_nhds (x := τ)).mul (correction b hb))).div_atTop (show Tendsto (fun R : ℝ => R) atTop atTop from tendsto_id)
  have main := ((tendsto_const_nhds (x := (1:ℝ))).sub (small.pow 2)).sqrt
  have result : Tendsto (fun R : ℝ => √(1-(x R/R)^2) + (σ*shortIntegral (s R) 1 - τ*shortIntegral (t R) 1)/R) atTop (𝓝 1) := by
    simpa [s,t] using main.add low
  apply result.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  dsimp [s,t]; field_simp [hR.ne']; ring

/-- Strict positivity required by the one-sided physical level limit. -/
theorem ray_cut_residue_positive (a b σ τ : ℝ)
    (ha : |sin a| < 1) (hb : |sin b| < 1) :
    ∀ᶠ R : ℝ in atTop, let x := cut a b R σ τ
      0 < R * √(1-(x/R)^2) + σ * shortIntegral (sin (movingAngle a R x)) 1 -
        τ * shortIntegral (sin (movingAngle b R x)) 1 := by
  have H := ray_cut_residue_ratio a b σ τ ha hb
  filter_upwards [H.eventually (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1)), eventually_gt_atTop (0:ℝ)] with R h hp
  exact (div_pos_iff_of_pos_right hp).mp h
/-- The nonzero transverse displacement distinguishes the signed cosine
pair at a cut even when the squared circle equations lose both signs. -/
theorem ray_cut_signed_cosines {a b R σ τ : ℝ} (hR : 2<R)
    (hs : σ∈({-1,1}:Set ℝ)) (ht : τ∈({-1,1}:Set ℝ))
    (nx : cut a b R σ τ ≠ 0)
    (pa : movingAngle a R (cut a b R σ τ)∈Ioo (-(π/2)) (π/2)) :
    let x := cut a b R σ τ
    (trial a b R x).f = σ*cos (movingAngle a R x) ∧
    (trial a b R x).g = τ*cos (movingAngle b R x) := by
  intro x
  have pos : 0<R := by linarith
  have direction : 0<R-(σ*sin a-τ*sin b) := by
    simp only [mem_insert_iff,mem_singleton_iff] at hs ht
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
      linarith [sin_le_one a,neg_one_le_sin a,sin_le_one b,neg_one_le_sin b]
  have inside : |x|<R := (ray_boundary_equation (u:=σ*cos a-τ*cos b) pos direction).1
  have E := (ray_signed_endpoint (a:=a) (b:=b) pos inside direction).mpr rfl
  obtain ⟨B,_,M⟩ := ray_trial_coordinates (b:=b) pos inside nx pa
  let T := trial a b R x
  have C : T.C≠0 := by
    intro eq
    exact nx (B.symm.trans (by change T.B=0; simp [Trial.B,eq]))
  have unit := (ray_moving_unit_roots hR inside nx).mpr ⟨σ,hs,τ,ht,rfl⟩
  have ang : arctan T.z=movingAngle a R x := arctan_tan pa.1 pa.2
  have ang2 : movingAngle a R x-T.θ=movingAngle b R x := by dsimp [T,trial,movingAngle];ring
  obtain ⟨D,F,G⟩ := Trial.Chart.angle_circles T C
  change T.B=x at B
  change T.m=movingModulus a b R x at M
  rw [ang,M,unit] at F
  rw [ang,ang2,M,unit] at G
  rw [B] at D
  have signSq (z : ℝ) (hz : z∈({-1,1}:Set ℝ)) : z^2=1 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl <;> norm_num
  let u := σ*cos (movingAngle a R x)
  let v := τ*cos (movingAngle b R x)
  have f2 : T.f^2=u^2 := by dsimp [u]; rw [mul_pow,signSq σ hs,one_mul]; linarith [sin_sq_add_cos_sq (movingAngle a R x)]
  have g2 : T.g^2=v^2 := by dsimp [v]; rw [mul_pow,signSq τ ht,one_mul]; linarith [sin_sq_add_cos_sq (movingAngle b R x)]
  change x=u-v at E
  have eq : T.f=u := by
    have g : T.g=T.f-x := by linarith
    have V : v=u-x := by linarith
    rw [g,V] at g2
    exact mul_right_cancel₀ (show x≠0 from nx) (show T.f*x=u*x by nlinarith only [f2,g2])
  exact ⟨eq,by change T.g=v; linarith⟩
end SE2Inverse.RayProfile
