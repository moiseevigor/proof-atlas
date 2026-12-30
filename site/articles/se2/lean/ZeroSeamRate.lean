import SE2Conjugate.OscillatingPositiveSeam

noncomputable section
namespace JacobiConcrete.Winding
open Real Set AmplitudeChart

private theorem moving_seam_rate {A : ℝ → ℝ} {a k : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (dA : HasDerivAt A a k) :
    HasDerivAt (fun x => seamDrift (A x) x)
      ((∫ t in (0:ℝ)..A k, weightModulus k t)/k+k*sin (A k)^2/speed k (A k)*a) k := by
  let u := A k
  have pair := (hasDerivAt_id' k).prodMk dA
  have f := (hasStrictFDerivAt_firstIntegral k u hk.1 hk.2).hasFDerivAt.comp_hasDerivAt k pair
  have g := (hasStrictFDerivAt_secondIntegral k u hk.1 hk.2).hasFDerivAt.comp_hasDerivAt k pair
  have eq := (hasDerivAt_firstIntegral_modulus k u hk.1 hk.2).unique
    (hasDerivAt_firstIntegral_modulus_integral k u hk.1 hk.2)
  apply (((f.sub g).div (hasDerivAt_id' k) hk.1.ne')).congr_deriv
  simp only [integralDifferential_apply,Function.comp_apply,Pi.sub_apply,eq,mul_one,secondModulusPrimitive]
  dsimp only [u] at *
  unfold weight
  field_simp [hk.1.ne',(speed_pos k hk.1 hk.2 (A k)).ne']
  linear_combination -k*a*(speed_sq k (A k) hk.1 hk.2)

/-- The adverse sign convention with negative signed slope gives the
positive-time branch in cell zero. Both terms of its derivative are positive
or nonnegative, and the rational term is strictly positive. -/
theorem zero_seam_signed_rate (w : ℝ) (hw : w<0) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    let A := (0:ℕ)*π-arctan (w/sqrt (1-k^2))
    let d := sqrt (1+w^2)*((∫ t in (0:ℝ)..A, weightModulus k t)/k)-w/((1-k^2)*sqrt (1-k^2+w^2))
    HasDerivAt (adverseSeamLevel 0 w) d k ∧ 0<d := by
    let n : ℕ := 0
    let h := sqrt (1-k^2)
    let L := sqrt (1-k^2+w^2)
    let C := sqrt (1+w^2)
    let A := fun x : ℝ => n*π-arctan (w/sqrt (1-x^2))
    have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
    have hp : 0<h := sqrt_pos.mpr delta
    have hh : h^2=1-k^2 := sq_sqrt delta.le
    have lp : 0<L := sqrt_pos.mpr (by nlinarith [sq_nonneg w])
    have ll : L^2=h^2+w^2 := by dsimp [L];rw [sq_sqrt (by nlinarith [sq_nonneg w]),hh]
    have cp : 0<C := sqrt_pos.mpr (by positivity)
    have cc : C^2=1+w^2 := sq_sqrt (by positivity)
    have d := (hasDerivAt_const k (1:ℝ)).sub ((hasDerivAt_id' k).pow 2)
    have dh : HasDerivAt (fun x : ℝ => sqrt (1-x^2)) (-k/h) k := by
      apply (d.sqrt delta.ne').congr_deriv; dsimp [h];ring
    have dl : HasDerivAt (fun x : ℝ => sqrt (1-x^2+w^2)) (-k/L) k := by
      apply ((d.add_const (w^2)).sqrt (by change 1-k^2+w^2 ≠ 0; nlinarith [sq_nonneg w])).congr_deriv;dsimp [L];ring
    have da : HasDerivAt A (-(w*k)/(h*L^2)) k := by
      apply (((hasDerivAt_const k w).div dh hp.ne').arctan.const_sub ((n:ℝ)*π)).congr_deriv
      change -(1/(1+(w/h)^2)*((0*h-w*(-k/h))/h^2))=_
      field_simp [hp.ne',lp.ne'];ring_nf at ll ⊢; nlinarith only [congrArg (fun x => -w*k*x) ll]
    have sqsin : sin (A k)^2=w^2/L^2 := by
      have angle : A k= -(arctan (w/h))+n*π := by dsimp [A,h];ring
      rw [angle,sin_add_nat_mul_pi,mul_pow,neg_one_pow_sq,one_mul,sin_neg,neg_sq,sin_sq_arctan]
      field_simp [hp.ne',lp.ne'];nlinarith only [congrArg (fun x => w^2*x) ll]
    have ds : speed k (A k)=h*C/L := by
      apply (sq_eq_sq₀ (speed_pos k hk.1 hk.2 _).le (by positivity)).mp
      rw [speed_sq _ _ hk.1 hk.2,sqsin,div_pow,mul_pow,cc]
      field_simp [lp.ne'];nlinarith only [ll,hh,congrArg (fun x => x*w^2) hh]
    have hA : 0≤A k := by simp only [A,n,Nat.cast_zero,zero_mul,zero_sub,neg_nonneg]; exact (arctan_le_zero.mpr (div_nonpos_of_nonpos_of_nonneg hw.le hp.le))
    have nonneg : 0≤∫ t in (0:ℝ)..A k, weightModulus k t := by
      apply intervalIntegral.integral_nonneg hA
      intro t _
      unfold weightModulus
      exact div_nonneg (mul_nonneg hk.1.le (sq_nonneg _)) (pow_nonneg (speed_pos k hk.1 hk.2 t).le _)
    have pos := sub_pos.mpr ((div_neg_of_neg_of_pos hw (mul_pos delta lp)).trans_le
      (mul_nonneg cp.le (div_nonneg nonneg hk.1.le)))
    refine ⟨?_,pos⟩
    apply (((moving_seam_rate hk da).const_mul C).sub (((hasDerivAt_id' k).mul_const w).div dl lp.ne')).congr_deriv
    change C*(_+k*sin (A k)^2/speed k (A k)*(-(w*k)/(h*L^2)))-((1*w*L-k*w*(-k/L))/L^2)=C*_-w/((1-k^2)*L)
    rw [←hh,sqsin,ds]
    field_simp [hp.ne',lp.ne',cp.ne',hk.1.ne']
    ring_nf
    grind only

/-- Strict increase, with an explicit positive derivative, on the ordinary
positive branch of the U=0 cell-zero scalar. -/
theorem zero_seam_level_rate {w k : ℝ} (hw : 0<w) (hk : k∈Ioo (0:ℝ) 1) :
    ∃ d>0, HasDerivAt (positiveSeamLevel 0 w) d k := by
  have rate := zero_seam_signed_rate (-w) (neg_lt_zero.mpr hw) hk
  refine ⟨_,rate.2,?_⟩
  have eq : adverseSeamLevel 0 (-w)=positiveSeamLevel 0 w := by
    funext x
    simp [adverseSeamLevel,positiveSeamLevel,neg_div,arctan_neg]
  rw [←eq]
  exact rate.1

end JacobiConcrete.Winding
