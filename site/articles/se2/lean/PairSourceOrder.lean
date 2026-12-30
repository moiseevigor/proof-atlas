import SE2Conjugate.PairAmplitudeOrder
import SE2Conjugate.Construction

noncomputable section
namespace SE2Inverse.PairOrder
open Real Set NineSource JacobiConcrete

def arcDrift (k A : ℝ) := firstIntegral k A-secondIntegral k A
def periodDrift (n : ℕ) (k A : ℝ) := 2*n*arcDrift k (π/2)+arcDrift k A

theorem arc_drift_modulus_mono {k l A : ℝ} (hk : k∈Ioo 0 1) (hl : l∈Ioo 0 1)
    (kl : k≤l) (ha : 0≤A) : arcDrift k A ≤ arcDrift l A := by
  have speeds (t : ℝ) : speed l t ≤ speed k t := by
    apply sqrt_le_sqrt
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.1.le kl 2) (sq_nonneg _)) _
  have f := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) ha
    ((weight_continuous k hk.1 hk.2).intervalIntegrable 0 A)
    ((weight_continuous l hl.1 hl.2).intervalIntegrable 0 A)
    (fun t _ => one_div_le_one_div_of_le (speed_pos l hl.1 hl.2 t) (speeds t))
  have g := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) ha
    ((speed_continuous l).intervalIntegrable 0 A) ((speed_continuous k).intervalIntegrable 0 A)
    (fun t _ => speeds t)
  exact sub_le_sub f g

theorem arc_drift_angle_mono {k : ℝ} (hk : k∈Ioo 0 1) : Monotone (arcDrift k) := by
  apply monotone_of_hasDerivAt_nonneg
    (fun A => (hasDerivAt_firstIntegral k hk.1 hk.2 A).sub (hasDerivAt_secondIntegral k A))
  exact fun A => sub_nonneg.mpr ((speed_le_one k A).trans (one_le_weight k hk.1 hk.2 A))

/-- The full endpoint angle increases with the signed parameter on either arm.
Consequently a modulus increase is incompatible with equal-target drift. -/
theorem signed_source_modulus_order {u V w a b k l : ℝ} (n : ℕ) (hu : 0<u)
    (v : 1<V) (ha : |a|<1) (hb : |b|<1) (ab : a<b) (side : 0<a ∨ b<0)
    (hk : k∈Ioo 0 1) (hl : l∈Ioo 0 1)
    (left : periodDrift n k (sourceAngle a (sigma u V a)) = targetDrift u V w a)
    (right : periodDrift n l (sourceAngle b (sigma u V b)) = targetDrift u V w b) :
    l^2 < k^2 := by
  suffices lt : l<k by nlinarith [mul_pos (sub_pos.mpr lt) (add_pos hk.1 hl.1)]
  by_contra! kl
  have nz : a≠0 := by rcases side with h|h; exact h.ne';exact (ab.trans h).ne
  have low : 0 ≤ sourceAngle a (sigma u V a) := by
    unfold sourceAngle; split
    · exact (arcsin_pos.mpr (sqrt_pos.mpr (sigma_in_unit (u:=u) v ha nz).1)).le
    · linarith [arcsin_le_pi_div_two (sqrt (sigma u V a)),Real.pi_pos]
  have angle := full_angle_rises hu v ha hb ab side
  have per := arc_drift_modulus_mono hk hl kl (show (0:ℝ)≤π/2 by positivity)
  have spatial := (arc_drift_modulus_mono hk hl kl low).trans (arc_drift_angle_mono hl angle.le)
  have order := add_le_add (mul_le_mul_of_nonneg_left per (show 0≤2*(n:ℝ) by positivity)) spatial
  change periodDrift n k _ ≤ periodDrift n l _ at order
  rw [left,right] at order
  exact (target_drift_falls v hb ab).not_ge order

def lineMomentum (u V w a : ℝ) :=
  2*u*|a| / sqrt ((a^2+w^2)*(u^2*a^2+(V-a)^2))

theorem momentum_product {u V w a k : ℝ} (hu : 0<u) (v : 1<V) (ha : |a|<1)
    (an : a≠0) (hk : 0<k) (source : k^2 = (a^2+w^2)/((1+w^2)*sigma u V a)) :
    0 < lineMomentum u V w a ∧
      k*targetDrift u V w a*lineMomentum u V w a = 2*u/(1+w^2) := by
  have g : 0 < V-a := by linarith [(abs_lt.mp ha).2]
  have z : 0 < a^2+w^2 := by positivity
  have h : 0 < 1+w^2 := by positivity
  have d : 0 < u^2*a^2+(V-a)^2 := by positivity
  have f : 0 < u^2+(V-a)^2 := by positivity
  have lam : 0 < lineMomentum u V w a := by unfold lineMomentum; positivity
  have q : 0 < targetDrift u V w a := div_pos (sqrt_pos.mpr f) (sqrt_pos.mpr h)
  refine ⟨lam,(sq_eq_sq₀ (mul_pos (mul_pos hk q) lam).le (by positivity)).mp ?_⟩
  unfold lineMomentum targetDrift
  simp only [mul_pow,div_pow,sq_abs,sq_sqrt f.le,sq_sqrt h.le,sq_sqrt (mul_pos z d).le]
  rw [source]; unfold sigma; field_simp [an,h.ne',d.ne',f.ne',z.ne']

/-- Two reconstructed roots on the same signed period family. -/
theorem signed_source_momentum_order {u V w a b k l : ℝ} (n : ℕ) (hu : 0<u)
    (v : 1<V) (ha : |a|<1) (hb : |b|<1) (ab : a<b) (side : 0<a ∨ b<0)
    (hk : k∈Ioo 0 1) (hl : l∈Ioo 0 1)
    (ka : k^2=(a^2+w^2)/((1+w^2)*sigma u V a))
    (lb : l^2=(b^2+w^2)/((1+w^2)*sigma u V b))
    (left : periodDrift n k (sourceAngle a (sigma u V a)) = targetDrift u V w a)
    (right : periodDrift n l (sourceAngle b (sigma u V b)) = targetDrift u V w b) :
    l^2 < k^2 ∧ 0 < lineMomentum u V w a ∧ lineMomentum u V w a < lineMomentum u V w b := by
  have ms := signed_source_modulus_order n hu v ha hb ab side hk hl left right
  have kl : l<k := by by_contra! h; exact ms.not_ge (pow_le_pow_left₀ hk.1.le h 2)
  have an : a≠0 := by rcases side with h|h; exact h.ne';exact (ab.trans h).ne
  have bn : b≠0 := by rcases side with h|h; exact (h.trans ab).ne';exact h.ne
  obtain ⟨pa,ea⟩ := momentum_product hu v ha an hk.1 ka
  obtain ⟨pb,eb⟩ := momentum_product hu v hb bn hl.1 lb
  have qpos : 0 < targetDrift u V w b := by unfold targetDrift; positivity
  have prod := mul_lt_mul_of_pos_right kl qpos
  have lt := prod.trans (mul_lt_mul_of_pos_left (target_drift_falls (u:=u) (w:=w) v hb ab) hk.1)
  refine ⟨ms,pa,?_⟩
  by_contra! h
  have h₁ := mul_le_mul_of_nonneg_left h (mul_pos hl.1 qpos).le
  have h₂ := mul_lt_mul_of_pos_right lt pa
  exact (h₁.trans_lt h₂).ne (eb.trans ea.symm)

end SE2Inverse.PairOrder
