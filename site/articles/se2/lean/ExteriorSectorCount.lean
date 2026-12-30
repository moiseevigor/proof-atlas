import SE2Conjugate.ExteriorSectorGap

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.Trial.Chart

/-- At |W|=3/4 the squared numerator is a concave quadratic in
r=(k sin A)². Completing the square bounds its contribution by 1/5. -/
theorem sector_drift_inequality {k A B : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    let T := Umbilic.geometricTarget k A B
    let q := firstIntegral k A-secondIntegral k A
    |T.2|=3/4 → |T.1.1| ≤ |T.1.2|/2 → 0≤q →
    9/25≤k^2 ∧ q*(5/4*sqrt (1-k^2)-1/2*sqrt (k^2-9/25))≤1/5 := by
  intro T q head sector hq
  let m := k^2
  let r := (k*sin A)^2
  let d := speed k A
  let D := speed k B
  let z := |sin B|
  have dp : 0<d := speed_pos k hk.1 hk.2 A
  have Dp : 0<D := speed_pos k hk.1 hk.2 B
  have dr : d^2=1-r := by dsimp [d,r];rw [speed_sq k A hk.1 hk.2,mul_pow]
  have DD : D^2=1-m*z^2 := by dsimp [D,m,z];rw [speed_sq k B hk.1 hk.2,sq_abs]
  have zc : z^2+cos B^2=1 := by rw [show z^2=sin B^2 from sq_abs _];exact sin_sq_add_cos_sq B
  have rm : r≤m := by dsimp [r,m];rw [mul_pow];exact mul_le_of_le_one_right (sq_nonneg _) (sin_sq_le_one A)
  have mm : m<1 := by dsimp [m];nlinarith [hk.1,hk.2]
  have floor := exterior_heading_modulus (A:=A) (B:=B) hk
  change |T.2|^2/(1+|T.2|^2)≤r at floor
  rw [head] at floor
  norm_num at floor
  have rp : 0<r := by linarith
  change |(Umbilic.geometricTarget k A B).2|=_ at head
  change |(Umbilic.geometricTarget k A B).1.1| ≤ |(Umbilic.geometricTarget k A B).1.2|/2 at sector
  rw [Umbilic.geometric_target_components hk] at head sector
  change |(-k)*sin A*cos B/d|=3/4 at head
  change |q*D/d| ≤ |k*(-(cos A*q)-d*sin A)*sin B/d|/2 at sector
  have head2 := congrArg (fun y : ℝ => y^2) head
  change |(-k)*sin A*cos B/d|^2=(3/4:ℝ)^2 at head2
  rw [sq_abs,div_pow,mul_pow,div_eq_iff (pow_ne_zero 2 dp.ne')] at head2
  have h : r*cos B^2=9/16*(1-r) := by
    change (k*sin A)^2*cos B^2=_
    rw [←dr];nlinarith only [head2]
  have rz : r*z^2=(25*r-9)/16 := by linear_combination r*zc-h
  have Ds : r*(D^2-25/16*(1-m))=9/16*(m-r) := by linear_combination r*DD-m*rz
  have DDlo := nonneg_of_mul_nonneg_right (Ds ▸ mul_nonneg (by norm_num) (sub_nonneg.mpr rm)) rp
  have Dlo : 5/4*sqrt (1-m)≤D := by nlinarith [sq_sqrt (sub_nonneg.mpr mm.le),sqrt_nonneg (1-m)]
  have kc : (k*|cos A|)^2=m-r := by
    dsimp [m,r];rw [mul_pow,sq_abs,mul_pow];linear_combination k^2*sin_sq_add_cos_sq A
  have upper : k*|cos A| *z≤sqrt (m-9/25) := by
    have le := mul_le_of_le_one_right (mul_nonneg hk.1.le (abs_nonneg (cos A))) (abs_sin_le_one B)
    have mpos : 0≤m-9/25 := by linarith
    have bound : k*|cos A|≤sqrt (m-9/25) := by nlinarith [sq_sqrt mpos,sqrt_nonneg (m-9/25)]
    exact le.trans bound
  have numer : k*z*d*|sin A|≤2/5 := by
    have prod : (k*z*d*|sin A|)^2=(25*r-9)/16*(1-r) := by
      calc _ = (r*z^2)*d^2 := by dsimp [r];simp only [mul_pow,sq_abs];ring
           _ = _ := by rw [rz,dr]
    apply (sq_le_sq₀ (mul_nonneg (mul_nonneg (mul_nonneg hk.1.le (abs_nonneg _)) dp.le) (abs_nonneg _)) (by norm_num : (0:ℝ)≤2/5)).mp
    nlinarith only [prod,sq_nonneg (r-17/25)]
  rw [abs_div,abs_div,abs_mul,abs_mul,abs_mul,abs_of_nonneg hq,abs_of_pos dp,abs_of_pos Dp,abs_of_pos hk.1] at sector
  have triangle := abs_sub (-(cos A*q)) (d*sin A)
  rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg hq,abs_of_pos dp] at triangle
  change q*D/d≤k*|-(cos A*q)-d*sin A| *z/d/2 at sector
  exact ⟨floor.trans rm,by
    have pre : q*D≤(k*|cos A| *z*q+k*z*d*|sin A|)/2 := by
      field_simp [dp.ne'] at sector
      rw [mul_comm q (cos A)] at sector
      change _ ≤ |cos A| *q+d*|sin A| at triangle
      dsimp [z] at sector ⊢
      nlinarith only [sector,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left triangle hk.1.le) (abs_nonneg (sin B))]
    change q*(5/4*sqrt (1-m)-1/2*sqrt (m-9/25))≤1/5
    linarith [mul_le_mul_of_nonneg_right Dlo hq,mul_le_mul_of_nonneg_right upper hq]⟩
/-- Every positive-time rotating midpoint in the stated sector is in cell
zero, strictly before its first quarter period. -/
theorem exterior_sector_first_quarter {k A B : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hp : 0<firstIntegral k A) :
    let T := Umbilic.geometricTarget k A B
    let p := firstIntegral k A
    |T.2|=3/4 → |T.1.1| ≤ |T.1.2|/2 →
    ⌊p/(2*K k)⌋₊=0 ∧ p<K k := by
  intro T p head sector
  let J := core k hk.1 hk.2
  let q := firstIntegral k A-secondIntegral k A
  let m := k^2
  let n := ⌊p/(2*K k)⌋₊
  have hm : m∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos hk.1,by dsimp [m];nlinarith [hk.1,hk.2]⟩
  have qp := J.toJacobiInit.q_pos hp
  change 0<firstIntegral k A-secondIntegral k (amplitude k hk.1 hk.2 (firstIntegral k A)) at qp
  rw [amplitude_integral] at qp
  change 0<q at qp
  obtain ⟨horizontal,vertical⟩ := exterior_component_bounds (B:=B) hk qp.le
  change |T.2| *q ≤ |T.1.1| at horizontal
  rw [head] at horizontal
  change |T.1.2| <q+1 at vertical
  obtain ⟨floor,bound⟩ := sector_drift_inequality hk head sector qp.le
  have acc := midpoint_completed_period_drift hk hp.le
  change 2*(n:ℝ)*(K k-E k)≤q at acc
  have gap : completeGap m=K k-E k := by dsimp [m,completeGap];rw [sqrt_sq hk.1.le]
  have zero : n=0 := by
    by_contra hn
    have one : (1:ℝ)≤n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have gp : 0<K k-E k := sub_pos.mpr (by simpa only [full_K,full_E,E] using (full k hk.1 hk.2).E_lt_K)
    have lower : 2*completeGap m≤q := by rw [gap];nlinarith only [acc,mul_le_mul_of_nonneg_right one gp.le]
    by_cases large : 4/5≤m
    · have big := sector_large_gap hm large
      linarith
    · have small := sector_small_drift floor (le_of_not_ge large) qp.le bound
      have lin := finite_drift_lower 0 hm
      change 2*π*driftSum 0 m≤4*completeGap m at lin
      norm_num [driftSum,wallisWeight] at lin
      nlinarith only [lower,small,lin,mul_lt_mul_of_pos_right pi_gt_three hm.1]
  have ub : 0< |T.1.1| := by linarith
  have vb : 0< |T.1.2| := by linarith
  have ratio := div_pos ub vb
  have ext : |T.1.1|/|T.1.2| < |T.2| := by rw [head,div_lt_iff₀ vb];linarith
  have half := (exterior_first_half (A:=A) (B:=B) hk hp.le ratio ext).2
  change p<(2*(n:ℝ)+1)*K k at half
  exact ⟨zero,by simpa [zero] using half⟩
end JacobiConcrete.HalfTurn
