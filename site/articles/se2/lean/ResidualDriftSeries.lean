import SE2Conjugate.ShortArcLowLevel
import SE2Conjugate.ResidualPartitionData
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real Set JacobiConcrete

/-- Normalized even sine moments on a quarter period. -/
def wallisWeight : ℕ → ℝ
  | 0 => 1
  | n+1 => wallisWeight n * (2*(n:ℝ)+1)/(2*(n:ℝ)+2)

private theorem wallis_pos (n : ℕ) : 0<wallisWeight n := by
  induction n with
  | zero => norm_num [wallisWeight]
  | succ n ih => unfold wallisWeight;positivity

def invSpeedSum : ℕ → ℝ → ℝ
  | 0,_ => 1
  | n+1,x => invSpeedSum n x + wallisWeight (n+1)*x^(n+1)

private theorem invSpeed_derivative (n : ℕ) (x : ℝ) :
    ∃ d, HasDerivAt (invSpeedSum n) d x ∧
      2*(1-x)*d-invSpeedSum n x= -(2*(n:ℝ)+1)*wallisWeight n*x^n := by
  induction n with
  | zero => exact ⟨0,hasDerivAt_const _ _,by simp [invSpeedSum,wallisWeight]⟩
  | succ n ih =>
    obtain ⟨d,D,E⟩ := ih
    have H := D.add (((hasDerivAt_pow (n+1) x).const_mul (wallisWeight (n+1))))
    refine ⟨_,H,?_⟩
    simp only [invSpeedSum,Nat.cast_succ,Nat.add_sub_cancel,wallisWeight,pow_succ]
    have den : 2*(n:ℝ)+2≠0 := by positivity
    field_simp [den]
    linear_combination (2*(n:ℝ)+2)*E

/-- The nonpositive derivative of sqrt(1−x) times the partial sum proves
the lower bound for every truncation, including the endpoint x=0. -/
theorem partial_inv_speed_lower (n : ℕ) {x : ℝ} (hx : 0≤x) (small : x<1) :
    invSpeedSum n x ≤ 1/sqrt (1-x) := by
  let f := fun y => sqrt (1-y)*invSpeedSum n y
  have rate (y : ℝ) (hy : y<1) : ∃ v, HasDerivAt f v y ∧
      2*sqrt (1-y)*v = -(2*(n:ℝ)+1)*wallisWeight n*y^n := by
    obtain ⟨d,D,E⟩ := invSpeed_derivative n y
    have pos : 0<1-y := by linarith
    have sq := sq_sqrt pos.le
    have H := ((((hasDerivAt_id' y).const_sub 1).sqrt pos.ne').mul D)
    refine ⟨_,H,?_⟩
    have sn : sqrt (1-y)≠0 := (sqrt_pos.mpr pos).ne'
    field_simp [sn]
    linear_combination E + 2*d*sq
  have ant : AntitoneOn f (Icc 0 x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
    · intro y hy;obtain ⟨_,H,_⟩ := rate y (hy.2.trans_lt small)
      exact H.continuousAt.continuousWithinAt
    · intro y hy;obtain ⟨_,H,_⟩ := rate y ((interior_subset hy).2.trans_lt small)
      exact H.differentiableAt.differentiableWithinAt
    · intro y hy;have mem := interior_subset hy
      obtain ⟨v,H,E⟩ := rate y (mem.2.trans_lt small)
      rw [H.deriv]
      have nonpos : -(2*(n:ℝ)+1)*wallisWeight n*y^n≤0 := by
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (wallis_pos n).le) (pow_nonneg mem.1 _)
      have positive : 0<2*sqrt (1-y) := by have := mem.2.trans_lt small;positivity
      exact nonpos_of_mul_nonpos_right (E.trans_le nonpos) positive
  have atZero (j : ℕ) : invSpeedSum j 0=1 := by induction j with
                                         | zero => rfl
                                         | succ n ih => simp [invSpeedSum,ih]
  have result := ant (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  apply (le_div_iff₀ (sqrt_pos.mpr (sub_pos.mpr small))).mpr
  simpa only [f,sub_zero,sqrt_one,atZero,one_mul,mul_comm (sqrt (1-x))] using result

private theorem wallis_integral (n : ℕ) :
    (∫ t in (0:ℝ)..π/2, sin t^(2*n))=π/2*wallisWeight n := by
  induction n with
  | zero => simp [wallisWeight]
  | succ n ih =>
    rw [Nat.mul_succ,integral_sin_pow,ih]
    simp only [sin_zero,zero_pow (Nat.succ_ne_zero _),zero_mul,cos_pi_div_two,mul_zero,
      sub_zero,zero_div,zero_add,wallisWeight,Nat.cast_mul,Nat.cast_ofNat]
    ring

/-- The first n+1 positive terms of the normalized complete drift. -/
def driftSum : ℕ → ℝ → ℝ
  | 0,m => m*wallisWeight 1
  | n+1,m => driftSum n m + wallisWeight (n+1)*m^(n+2)*wallisWeight (n+2)

private theorem partial_integral (n : ℕ) (m : ℝ) :
    (∫ t in (0:ℝ)..π/2, m*sin t^2*invSpeedSum n (m*sin t^2))=π/2*driftSum n m := by
  have cont (j : ℕ) : Continuous (fun t : ℝ => m*sin t^2*invSpeedSum j (m*sin t^2)) := by
    have C : Continuous (invSpeedSum j) := by
      induction j with
      | zero => exact continuous_const
      | succ j ih => exact ih.add (continuous_const.mul (continuous_id.pow _))
    fun_prop
  induction n with
  | zero =>
    simp only [invSpeedSum,mul_one,driftSum,intervalIntegral.integral_const_mul]
    rw [show (2:ℕ)=2*1 by decide,wallis_integral]
    ring
  | succ n ih =>
    have eq (t : ℝ) : m*sin t^2*invSpeedSum (n+1) (m*sin t^2) =
        m*sin t^2*invSpeedSum n (m*sin t^2)+
        (wallisWeight (n+1)*m^(n+2))*sin t^(2*(n+2)) := by
      simp only [invSpeedSum,mul_pow,←pow_mul];ring
    simp_rw [eq]
    rw [intervalIntegral.integral_add ((cont n).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t : ℝ => (wallisWeight (n+1)*m^(n+2))*sin t^(2*(n+2)))).intervalIntegrable _ _),
      ih,intervalIntegral.integral_const_mul,wallis_integral]
    simp only [driftSum];ring

theorem finite_drift_lower (n : ℕ) {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    2*π*driftSum n m ≤ Seam.cellDrift m := by
  let k := sqrt m
  have kpos : 0<k := sqrt_pos.mpr hm.1
  have sq : k^2=m := sq_sqrt hm.1.le
  have kl : k<1 := by nlinarith only [kpos,sq,hm.2]
  let f := fun t => m*sin t^2
  have C : Continuous f := by unfold f;fun_prop
  have cp (j : ℕ) : Continuous (invSpeedSum j) := by
    induction j with
    | zero => exact continuous_const
    | succ j ih => exact ih.add (continuous_const.mul (continuous_id.pow _))
  have g := (weight_continuous k kpos kl).sub (speed_continuous k)
  have bd (t : ℝ) : f t*invSpeedSum n (f t)≤weight k t-speed k t := by
    have pos : 0≤f t := mul_nonneg hm.1.le (sq_nonneg _)
    have small : f t<1 := (mul_le_of_le_one_right hm.1.le (sin_sq_le_one t)).trans_lt hm.2
    have D := speed_pos k kpos kl t
    have ds := speed_sq k t kpos kl
    rw [sq] at ds
    have E : weight k t-speed k t=f t*(1/sqrt (1-f t)) := by
      change 1/speed k t-speed k t=f t*(1/sqrt (1-f t))
      rw [show sqrt (1-f t)=speed k t by unfold speed;rw [sq]]
      field_simp [D.ne'];dsimp only [f];linarith
    rw [E];exact mul_le_mul_of_nonneg_left (partial_inv_speed_lower n pos small) pos
  have H := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (show (0:ℝ)≤π/2 by positivity)
    ((C.mul ((cp n).comp C)).intervalIntegrable _ _) (g.intervalIntegrable _ _) (fun t _ => bd t)
  have value : (∫ t in (0:ℝ)..π/2, weight k t-speed k t)=K k-Floquet.E k := intervalIntegral.integral_sub ((weight_continuous k kpos kl).intervalIntegrable 0 (π/2))
    ((speed_continuous k).intervalIntegrable 0 (π/2))
  change (∫ t in (0:ℝ)..π/2, f t*invSpeedSum n (f t))≤∫ t in (0:ℝ)..π/2, weight k t-speed k t at H
  rw [value] at H
  dsimp only [f] at H
  rw [partial_integral] at H
  change _ ≤ 4*(K k-Floquet.E k)
  linarith only [H]

/-- The arithmetic used by the replay, with no floating-point operations. -/
def wallisRat : ℕ → ℚ
  | 0 => 1
  | n+1 => wallisRat n*(2*(n:ℚ)+1)/(2*(n:ℚ)+2)

def rationalDriftSum : ℕ → ℚ → ℚ
  | 0,m => m*wallisRat 1
  | n+1,m => rationalDriftSum n m+wallisRat (n+1)*m^(n+2)*wallisRat (n+2)

private theorem cast_wallis (n : ℕ) : (wallisRat n : ℝ)=wallisWeight n := by
  induction n with
  | zero => simp [wallisRat,wallisWeight]
  | succ n ih => simp [wallisRat,wallisWeight,ih]

private theorem cast_sum (n : ℕ) (r : ℚ) : (rationalDriftSum n r : ℝ)=driftSum n r := by
  induction n with
  | zero => simp [driftSum,rationalDriftSum,cast_wallis]
  | succ n ih => simp [driftSum,rationalDriftSum,cast_wallis,ih]

theorem rational_drift_floor (n : ℕ) {r : ℚ} {m : ℝ} (hm : m∈Ioo (0:ℝ) 1)
    (lo : 0≤(r:ℝ)) (hi : (r:ℝ)≤m) :
    ((2*(3141592/1000000)*rationalDriftSum n r : ℚ):ℝ)≤Seam.cellDrift m := by
  have cmp (j : ℕ) : driftSum j r≤driftSum j m := by
    induction j with
    | zero => exact mul_le_mul_of_nonneg_right hi (wallis_pos 1).le
    | succ j ih =>
      apply add_le_add ih
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lo hi _) (wallis_pos _).le) (wallis_pos _).le
  have pos (j : ℕ) : 0≤driftSum j r := by
    induction j with
    | zero => exact mul_nonneg lo (wallis_pos 1).le
    | succ j ih => exact add_nonneg ih (mul_nonneg (mul_nonneg (wallis_pos _).le (pow_nonneg lo _)) (wallis_pos _).le)
  push_cast
  rw [cast_sum]
  apply le_trans _ (finite_drift_lower n hm)
  apply mul_le_mul _ (cmp n) (pos n) (by positivity)
  linarith only [pi_gt_d6]

/-- Every point of each of the 16 concrete root boxes, hence also any leaf
of those trees, has period drift greater than 4.08. -/
theorem recorded_drift_above_four {p : Fin 3 → ℝ}
    (member : ∃ e∈ResidualPartition.recorded, ∃ s∈e.2.leaves e.1, p∈s) :
    (4.08:ℝ)<Seam.cellDrift (p 0) := by
  obtain ⟨e,he,hp⟩ := (ResidualPartition.recorded_partition_cover p).mpr member
  have bounds : (39/50:ℝ)≤p 0 ∧ p 0<1 := by
    simp only [ResidualPartition.recorded,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      subst e
      have a := hp.1 0
      have b := hp.2 0
      norm_num at a b
      constructor <;> linarith
  have hm : p 0∈Ioo (0:ℝ) 1 := ⟨by linarith only [bounds.1],bounds.2⟩
  have H := rational_drift_floor 16 (r:=39/50) hm (by norm_num) (by norm_num;exact bounds.1)
  apply lt_of_lt_of_le _ H
  norm_num [rationalDriftSum,wallisRat]

end SE2Inverse.Trial.Chart
