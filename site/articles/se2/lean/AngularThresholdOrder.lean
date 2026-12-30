import SE2Conjugate.PairSourceOrder

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

/-- The angular slope in the manuscript, with k the modulus and A the acute amplitude. -/
def angularSlope (n : ℕ) (k A w : ℝ) :=
  let d := speed k A
  let z := sqrt (1-(w*d/(k*sin A))^2)
  let D := sqrt (1-k^2*z^2)
  let q := periodDrift n k A
  D*q/(k*z*(cos A*q+d*sin A))

/-- Clearing the two positive denominators cancels the terms quadratic in the drifts. -/
theorem angular_slope_difference {k A w : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (ha : A ∈ Ioo (0:ℝ) (π/2)) (hw : 0 < w)
    (domain : w^2/(1+w^2) < (k*sin A)^2) {i j : ℕ} (ij : i < j) :
    let d := speed k A
    let z := sqrt (1-(w*d/(k*sin A))^2)
    let D := sqrt (1-k^2*z^2)
    let qi := periodDrift i k A
    let qj := periodDrift j k A
    angularSlope j k A w-angularSlope i k A w =
      D*d*sin A*(2*((j:ℝ)-(i:ℝ))*(K k-secondIntegral k (π/2)))/(k*z*(cos A*qi+d*sin A)*(cos A*qj+d*sin A)) ∧
    angularSlope i k A w < angularSlope j k A w := by
  intro d z D qi qj
  have kp := hk.1
  have sa := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have ca := cos_pos_of_mem_Ioo (show A∈Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos,ha.1],ha.2⟩)
  have dp : 0<d := speed_pos k hk.1 hk.2 A
  have ds : d^2=1-(k*sin A)^2 := by rw [mul_pow];exact sq_sqrt (radicand_pos k hk.1 hk.2 A).le
  have t := (div_lt_iff₀ (by positivity : 0<1+w^2)).mp domain
  have small : w*d/(k*sin A)<1 := by
    apply (div_lt_one (mul_pos kp sa)).mpr
    apply (sq_lt_sq₀ (mul_pos hw dp).le (mul_pos kp sa).le).mp
    rw [mul_pow,ds]; nlinarith only [t]
  have pos := div_pos (mul_pos hw dp) (mul_pos kp sa)
  have zz : 0 < 1-(w*d/(k*sin A))^2 := by nlinarith [mul_pos (sub_pos.mpr small) (add_pos (by norm_num : (0:ℝ)<1) pos)]
  have zp : 0<z := sqrt_pos.mpr zz
  have zsq : z^2=1-(w*d/(k*sin A))^2 := sq_sqrt zz.le
  have zl : z^2≤1 := by linarith [sq_nonneg (w*d/(k*sin A))]
  have kl : k^2<1 := by nlinarith [mul_pos (sub_pos.mpr hk.2) (add_pos (by norm_num : (0:ℝ)<1) kp)]
  have Dp : 0<D := sqrt_pos.mpr (by nlinarith [mul_le_mul_of_nonneg_left zl (sq_nonneg k)])
  have gap : 0<K k-secondIntegral k (π/2) := sub_pos.mpr (by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K)
  have base : 0≤arcDrift k A := by simpa [arcDrift,firstIntegral_zero,secondIntegral_zero] using arc_drift_angle_mono hk ha.1.le
  have qpos (n : ℕ) : 0≤periodDrift n k A := by
    change 0≤2*(n:ℝ)*(K k-secondIntegral k (π/2))+arcDrift k A
    positivity
  have denom (n : ℕ) : 0<cos A*periodDrift n k A+d*sin A :=
    add_pos_of_nonneg_of_pos (mul_nonneg ca.le (qpos n)) (mul_pos dp sa)
  have dq : qj-qi=2*((j:ℝ)-(i:ℝ))*(K k-secondIntegral k (π/2)) := by
    change (2*(j:ℝ)*(K k-secondIntegral k (π/2))+arcDrift k A)-(2*(i:ℝ)*(K k-secondIntegral k (π/2))+arcDrift k A)=_
    ring
  have e : angularSlope j k A w-angularSlope i k A w =
      D*d*sin A*(2*((j:ℝ)-(i:ℝ))*(K k-secondIntegral k (π/2)))/(k*z*(cos A*qi+d*sin A)*(cos A*qj+d*sin A)) := by
    change D*qj/(k*z*(cos A*qj+d*sin A))-D*qi/(k*z*(cos A*qi+d*sin A))=_
    rw [← dq]
    let u := cos A*qi+d*sin A
    let v := cos A*qj+d*sin A
    have hu : u≠0 := (denom i).ne'
    have hv : v≠0 := (denom j).ne'
    change D*qj/(k*z*v)-D*qi/(k*z*u)=D*d*sin A*(qj-qi)/(k*z*u*v)
    field_simp [hu,hv,kp.ne',zp.ne',Dp.ne']
    dsimp only [u,v]
    ring
  refine ⟨e,sub_pos.mp ?_⟩
  rw [e]
  have ji : (i:ℝ)<j := by exact_mod_cast ij
  exact div_pos (mul_pos (mul_pos (mul_pos Dp dp) sa) (mul_pos (mul_pos (by norm_num) (sub_pos.mpr ji)) gap))
    (mul_pos (mul_pos (mul_pos kp zp) (denom i)) (denom j))

end JacobiConcrete.HalfTurn
