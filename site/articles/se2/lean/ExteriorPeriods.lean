import SE2Conjugate.DilationLimit
import SE2Conjugate.LevelCount
import SE2Conjugate.UmbilicGeometry

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- Two component estimates for the actual midpoint chart. The horizontal
component dominates the heading times the drift; the vertical component is
strictly smaller than the drift plus one. -/
theorem exterior_component_bounds {k A B : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    let q := firstIntegral k A-secondIntegral k A
    let T := Umbilic.geometricTarget k A B
    0≤q → |T.2| *q ≤ |T.1.1| ∧ |T.1.2| <q+1 := by
  intro q T hq
  let d := speed k A
  let D := speed k B
  have dp : 0<d := speed_pos k hk.1 hk.2 A
  have Dp : 0<D := speed_pos k hk.1 hk.2 B
  have hcos (y : ℝ) : |cos y| ≤speed k y := by
    have H := speed_sq k y hk.1 hk.2
    nlinarith only [H,sin_sq_add_cos_sq y,sq_abs (cos y),abs_nonneg (cos y),
      speed_pos k hk.1 hk.2 y,mul_nonneg (show 0≤1-k^2 by nlinarith [hk.1,hk.2]) (sq_nonneg (sin y))]
  have ks (y : ℝ) : k*|sin y| <1 := (mul_le_of_le_one_right hk.1.le (abs_sin_le_one y)).trans_lt hk.2
  have kc : k*|cos A| ≤d := (mul_le_of_le_one_left (abs_nonneg _) hk.2.le).trans (hcos A)
  change |(Umbilic.geometricTarget k A B).2| *q ≤ |(Umbilic.geometricTarget k A B).1.1| ∧ _
  dsimp only [T]
  rw [Umbilic.geometric_target_components hk]
  change |(-k)*sin A*cos B/d| *q ≤ |q*D/d| ∧ |k*(-(cos A*q)-d*sin A)*sin B/d| <q+1
  simp only [abs_div,abs_mul,abs_neg,abs_of_pos dp,abs_of_pos Dp,abs_of_pos hk.1,abs_of_nonneg hq]
  constructor
  · rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ dp.le
    have l := (mul_le_of_le_one_left (abs_nonneg (cos B)) (ks A).le).trans (hcos B)
    nlinarith only [mul_le_mul_of_nonneg_right l hq]
  · apply (div_lt_iff₀ dp).mpr
    have a : |-(cos A*q)-d*sin A| ≤|cos A| *q+d*|sin A| := by
      simpa only [abs_neg,abs_mul,abs_of_nonneg hq,abs_of_pos dp] using abs_sub (-(cos A*q)) (d*sin A)
    have coef := mul_le_mul_of_nonneg_right kc hq
    have main : k*|cos A| *q*|sin B| ≤d*q := (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hk.1.le (abs_nonneg _)) hq) (abs_sin_le_one B)).trans coef
    have offset : k*d*|sin A| *|sin B| <d := by
      have l := (mul_le_of_le_one_right (mul_nonneg hk.1.le (abs_nonneg (sin A))) (abs_sin_le_one B)).trans_lt (ks A)
      nlinarith only [mul_lt_mul_of_pos_left l dp]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a hk.1.le) (abs_nonneg (sin B)),main,offset]

/-- At each exterior endpoint the transverse-to-longitudinal ratio gives
a strict ceiling on the drift at that source. -/
theorem exterior_drift_bound {k A B : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    let q := firstIntegral k A-secondIntegral k A
    let T := Umbilic.geometricTarget k A B
    let b := |T.1.1| /|T.1.2|
    let w := |T.2|
    0≤q → 0<b → b<w → q<b/(w-b) := by
  intro q T b w hq hb ext
  obtain ⟨horizontal,vertical⟩ := exterior_component_bounds (B:=B) hk hq
  have vn : |T.1.2|≠0 := by intro h; simp [b,h] at hb
  have eqn : b*|T.1.2|=|T.1.1| := div_mul_cancel₀ _ vn
  change w*q≤|T.1.1| at horizontal
  apply (lt_div_iff₀ (sub_pos.mpr ext)).mpr
  nlinarith only [eqn,horizontal,mul_lt_mul_of_pos_left vertical hb]

/-- The measured heading bounds the squared modulus from below. -/
theorem exterior_heading_modulus {k A B : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    let w := |(Umbilic.geometricTarget k A B).2|
    w^2/(1+w^2)≤(k*sin A)^2 := by
  intro w
  have d := speed_pos k hk.1 hk.2 A
  have eqn : w^2*speed k A^2=(k*sin A)^2*cos B^2 := by
    unfold w; rw [Umbilic.geometric_target_components hk]; dsimp only
    rw [sq_abs]; field_simp
  apply (div_le_iff₀ (by positivity : 0<1+w^2)).mpr
  have bound := mul_le_of_le_one_right (sq_nonneg (k*sin A)) (cos_sq_le_one B)
  nlinarith only [eqn,bound,speed_sq k A hk.1 hk.2,
    show w^2*speed k A^2=w^2*(1-k^2*sin A^2) by rw [speed_sq k A hk.1 hk.2]]

/-- The floor counts complete periods. The drift accrued before the source
is at least the sum of their complete elliptic gaps. -/
theorem midpoint_completed_period_drift {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hp : 0≤firstIntegral k A) :
    let p := firstIntegral k A
    let n := ⌊p/(2*K k)⌋₊
    2*(n:ℝ)*(K k-E k)≤p-secondIntegral k A := by
  intro p n
  let J := core k hk.1 hk.2
  have period : 0<2*K k := mul_pos (by norm_num) (K_pos k hk.1 hk.2)
  have lower : (n:ℝ)*(2*K k)≤p := (le_div_iff₀ period).mp (Nat.floor_le (div_nonneg hp period.le))
  have start : 0+2*n*J.K≤p := by change 0+2*n*K k≤p; linarith
  have order := J.toJacobiInit.q_monotone start
  change 0+2*n*J.K-J.eps (0+2*n*J.K)≤p-J.eps p at order
  rw [J.epsilon_periods,J.eps0] at order
  have je : J.E=E k := full_E k hk.1 hk.2
  rw [je] at order
  change 0+2*n*K k-(0+2*n*E k)≤p-secondIntegral k (amplitude k hk.1 hk.2 p) at order
  rw [show amplitude k hk.1 hk.2 p=A from amplitude_integral k hk.1 hk.2 A] at order
  linarith only [order]

theorem exterior_period_bound {k A B : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hp : 0≤firstIntegral k A) :
    let T := Umbilic.geometricTarget k A B
    let b := |T.1.1| /|T.1.2|
    let w := |T.2|
    let n := ⌊firstIntegral k A/(2*K k)⌋₊
    0<b → b<w → (n:ℝ)<b/(2*(w-b)*completeGap (w^2/(1+w^2))) := by
  intro T b w n hb ext
  let m := w^2/(1+w^2)
  have kg : 0<K k-E k := sub_pos.mpr (by simpa only [full_K,full_E,E] using (full k hk.1 hk.2).E_lt_K)
  have acc := midpoint_completed_period_drift hk hp
  change 2*(n:ℝ)*(K k-E k)≤_ at acc
  have qpos := (mul_nonneg (by positivity : 0≤2*(n:ℝ)) kg.le).trans acc
  have upper := exterior_drift_bound (B:=B) hk qpos hb ext
  have wp := hb.trans ext
  have mp : 0<m := div_pos (sq_pos_of_pos wp) (by positivity)
  have ml : m<1 := (div_lt_one (by positivity : 0<1+w^2)).mpr (by linarith)
  have mm : m≤k^2 := (exterior_heading_modulus (A:=A) (B:=B) hk).trans (by
    rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg k) (sin_sq_le_one A))
  have ord := SE2Inverse.Trial.Count.drift_increasing.monotoneOn
    (show m∈Ioo (0:ℝ) 1 from ⟨mp,ml⟩) (show k^2∈Ioo (0:ℝ) 1 from ⟨sq_pos_of_pos hk.1,by nlinarith [hk.1,hk.2]⟩) mm
  change 4*completeGap m ≤ 4*(K (sqrt (k^2))-E (sqrt (k^2))) at ord
  rw [sqrt_sq hk.1.le] at ord
  have sk := sqrt_pos.mpr mp
  have sl : sqrt m<1 := by simpa using sqrt_lt_sqrt mp.le ml
  have gap : 0<completeGap m := sub_pos.mpr (by simpa only [full_K,full_E,completeGap,E] using (full _ sk sl).E_lt_K)
  have lim := (mul_le_mul_of_nonneg_left (show completeGap m≤K k-E k by linarith only [ord])
    (by positivity : 0≤2*(n:ℝ))).trans_lt (acc.trans_lt upper)
  have wb := sub_pos.mpr ext
  apply (lt_div_iff₀ (show 0<2*(w-b)*completeGap m by positivity)).mpr
  nlinarith only [(lt_div_iff₀ wb).mp lim]

end JacobiConcrete.HalfTurn
