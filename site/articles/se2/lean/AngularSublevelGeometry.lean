import SE2Conjugate.Construction
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- At fixed heading, controlling both coefficients of the affine denominator
gives a drift ceiling independently of the period. -/
theorem angular_denominator_bound {k A w : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (ha : A∈Ioo (0:ℝ) (π/2)) (hw : 0<w)
    (domain : w^2/(1+w^2)<(k*sin A)^2) :
    let d := speed k A
    let h := w*d/(k*sin A)
    let z := sqrt (1-h^2)
    let D := sqrt (1-k^2*z^2)
    0<z ∧ 0<D ∧ ∀ q : ℝ, 0≤q →
      0<k*z*(cos A*q+d*sin A) ∧ w*(k*z*(cos A*q+d*sin A))<D*(q+1) := by
  intro d h z D
  have kp := hk.1
  have sa := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have ca := cos_pos_of_mem_Ioo (show A∈Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos,ha.1],ha.2⟩)
  have dp : 0<d := speed_pos k hk.1 hk.2 A
  have ds : d^2=1-(k*sin A)^2 := by rw [mul_pow];exact sq_sqrt (radicand_pos k hk.1 hk.2 A).le
  have t := (div_lt_iff₀ (by positivity : 0<1+w^2)).mp domain
  have hp : 0<h := div_pos (mul_pos hw dp) (mul_pos kp sa)
  have small : h<1 := by
    apply (div_lt_one (mul_pos kp sa)).mpr
    apply (sq_lt_sq₀ (mul_pos hw dp).le (mul_pos kp sa).le).mp
    rw [mul_pow,ds]; nlinarith only [t]
  have zz : 0<1-h^2 := by nlinarith [mul_pos (sub_pos.mpr small) (add_pos (by norm_num : (0:ℝ)<1) hp)]
  have zp : 0<z := sqrt_pos.mpr zz
  have zs : z^2=1-h^2 := sq_sqrt zz.le
  have zl : z≤1 := by nlinarith [sq_nonneg h]
  have kl : k^2<1 := by nlinarith [mul_pos (sub_pos.mpr hk.2) (add_pos (by norm_num : (0:ℝ)<1) kp)]
  have rad : 0<1-k^2*z^2 := by nlinarith [mul_lt_mul_of_pos_right kl (sq_pos_of_pos zp)]
  have Ds : D^2=1-k^2*z^2 := sq_sqrt rad.le
  have Dp : 0<D := sqrt_pos.mpr rad
  have hD : h≤D := (sq_le_sq₀ hp.le Dp.le).mp (by nlinarith [mul_le_mul_of_nonneg_right kl.le (sq_nonneg z)])
  have sc := sin_sq_add_cos_sq A
  have cd : cos A≤d := (sq_le_sq₀ ca.le dp.le).mp (by rw [ds,mul_pow]; nlinarith [mul_le_mul_of_nonneg_right kl.le (sq_nonneg (sin A))])
  have ks : k*sin A<1 := (mul_le_of_le_one_right kp.le (sin_le_one A)).trans_lt hk.2
  have wd : w*d≤h := by
    have H : h*(k*sin A)=w*d := div_mul_cancel₀ _ (mul_pos kp sa).ne'
    rw [←H]; exact mul_le_of_le_one_right hp.le ks.le
  have kz : k*z<1 := (mul_le_of_le_one_right kp.le zl).trans_lt hk.2
  have slope : w*(k*z*cos A)≤D := by
    calc
      w*(k*z*cos A) ≤ w*cos A := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ca.le kz.le) hw.le
      _ ≤ w*d := mul_le_mul_of_nonneg_left cd hw.le
      _ ≤ D := wd.trans hD
  have strict : w*d*(k*z*sin A)<D :=
    (mul_lt_of_lt_one_right (mul_pos hw dp) ((mul_le_of_le_one_right (mul_pos kp zp).le (sin_le_one A)).trans_lt kz)).trans_le (wd.trans hD)
  refine ⟨zp,Dp,fun q hq => ⟨mul_pos (mul_pos kp zp) (add_pos_of_nonneg_of_pos (mul_nonneg ca.le hq) (mul_pos dp sa)),?_⟩⟩
  nlinarith only [mul_le_mul_of_nonneg_right slope hq,strict]
end JacobiConcrete.HalfTurn
