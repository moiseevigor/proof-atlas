import SE2Conjugate.AngularInteriorContinuous

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

def angularLower (w m : ℝ) := arcsin (sqrt ((w^2/(1+w^2))/m))
def sliceZ (k A w : ℝ) := sqrt (1-(w*speed k A/(k*sin A))^2)
def slopeDen (n : ℕ) (k A w : ℝ) :=
  k*sliceZ k A w*(cos A*periodDrift n k A+speed k A*sin A)
def slopeResidual (n : ℕ) (k A w b : ℝ) :=
  sqrt (1-k^2*(sliceZ k A w)^2)*periodDrift n k A-b*slopeDen n k A w

/-- At the lower angle the slope denominator vanishes, but the
cleared equation still has a strictly positive residual for every level. -/
theorem angular_lower_residual {w m : ℝ} (hw : 0<w) (floor : w^2/(1+w^2)<m) (top : m<1)
    {n : ℕ} (hn : 0<n) (b : ℝ) :
    let a := angularLower w m
    a∈Ioo (0:ℝ) (π/2) ∧ sliceZ (sqrt m) a w=0 ∧ 0<slopeResidual n (sqrt m) a w b := by
  intro a
  let h := w^2/(1+w^2)
  let k := sqrt m
  have wp : 0<1+w^2 := by positivity
  have hp : 0<h := div_pos (sq_pos_of_pos hw) wp
  have mp := hp.trans floor
  have kp : 0<k := sqrt_pos.mpr mp
  have kl : k<1 := by simpa [k] using sqrt_lt_sqrt mp.le top
  have root := sqrt_pos.mpr (div_pos hp mp)
  have cut : sqrt (h/m)<1 := by simpa using sqrt_lt_sqrt (div_pos hp mp).le ((div_lt_one mp).mpr floor)
  have A : a∈Ioo (0:ℝ) (π/2) := ⟨arcsin_pos.mpr root, arcsin_lt_pi_div_two.mpr cut⟩
  have sa : sin a=sqrt (h/m) := sin_arcsin (by linarith) cut.le
  have t : (k*sin a)^2=h := by rw [mul_pow,sa,sq_sqrt (div_pos hp mp).le,show k^2=m from sq_sqrt mp.le];field_simp
  have ds : speed k a^2=1-h := by rw [← t,mul_pow];exact sq_sqrt (radicand_pos k kp kl a).le
  have zz : sliceZ k a w=0 := by
    unfold sliceZ
    rw [div_pow,mul_pow w,ds,t,show w^2*(1-h)=h by dsimp [h];field_simp;ring,div_self hp.ne',sub_self,sqrt_zero]
  have gap : 0<arcDrift k (π/2) := sub_pos.mpr (by simpa only [full_K,full_E,K] using (full k kp kl).E_lt_K)
  have base : 0≤arcDrift k a := by simpa [arcDrift,firstIntegral_zero,secondIntegral_zero] using arc_drift_angle_mono ⟨kp,kl⟩ A.1.le
  have qp : 0<periodDrift n k a := add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hn)) gap) base
  refine ⟨A,zz,?_⟩
  change 0<slopeResidual n k a w b
  simpa [slopeResidual,slopeDen,zz] using qp

/-- The cleared level equation is continuous even at the lower angle. -/
theorem angular_slice_continuous (n : ℕ) {k a u : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (lo : 0<a) (hi : u<π/2) (w b : ℝ) : ContinuousOn (fun A => slopeResidual n k A w b) (Icc a u) := by
  intro A hA
  apply ContinuousAt.continuousWithinAt
  have sp := sin_pos_of_pos_of_lt_pi (lo.trans_le hA.1) (by linarith [hi,hA.2,pi_pos])
  have d := (speed_continuous k).continuousAt (x:=A)
  have z : ContinuousAt (fun A => sliceZ k A w) A :=
    (continuousAt_const.sub (((continuousAt_const.mul d).div (continuousAt_const.mul continuous_sin.continuousAt) (mul_pos hk.1 sp).ne').pow 2)).sqrt
  have q : ContinuousAt (periodDrift n k) A :=
    continuousAt_const.add ((hasDerivAt_firstIntegral k hk.1 hk.2 A).continuousAt.sub (hasDerivAt_secondIntegral k A).continuousAt)
  exact (((continuousAt_const.sub (continuousAt_const.mul (z.pow 2))).sqrt).mul q).sub
    (continuousAt_const.mul ((continuousAt_const.mul z).mul ((continuous_cos.continuousAt.mul q).add (d.mul continuous_sin.continuousAt))))
end JacobiConcrete.HalfTurn
