import SE2Conjugate.OscillatingSeamRegular

noncomputable section
namespace JacobiConcrete.Winding
open Real Set HalfTurn

def cosineMoment (k : ℝ) := ∫ t in (0:ℝ)..π/2, cos t^2/speed k t

/-- A single integrated square gives the strict moment bound. -/
theorem oscillating_cosine_moment_lower {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    1/(1+sqrt (1-k^2)) < cosineMoment k := by
  let h := sqrt (1-k^2)
  let a := 1+h
  have hsq : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have hp : 0<h := sqrt_pos.mpr hsq
  have hh : h^2=1-k^2 := sq_sqrt hsq.le
  have ap : 0<a := by dsimp [a];linarith
  let f := fun t => (1+2*h)*cos t-h*sin t
  let g := fun t => a^2*(cos t^2/speed k t)
  have hc : Continuous (fun t => cos t^2/speed k t) :=
    (continuous_cos.pow 2).div (speed_continuous k) (fun t => (speed_pos k hk.1 hk.2 t).ne')
  have bound := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    pi_div_two_pos (f:=f) (g:=g) (by unfold f;fun_prop)
    (continuous_const.mul hc).continuousOn (fun t ht => by
      have cp : 0≤cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1,pi_pos],ht.2⟩
      have sp : 0≤sin t := sin_nonneg_of_mem_Icc ⟨ht.1.le,by linarith [ht.2,pi_pos]⟩
      have dp := speed_pos k hk.1 hk.2 t
      have ds : speed k t ^2=cos t^2+(h*sin t)^2 := by
        rw [speed_sq k t hk.1 hk.2,mul_pow,hh];nlinarith [sin_sq_add_cos_sq t]
      have tri : speed k t≤cos t+h*sin t := by
        apply (sq_le_sq₀ dp.le (add_nonneg cp (mul_nonneg hp.le sp))).mp
        nlinarith [ds,mul_nonneg cp (mul_nonneg hp.le sp)]
      change f t≤a^2*(cos t^2/speed k t)
      rw [←mul_div_assoc,le_div_iff₀ dp]
      dsimp [f]
      have sq := sq_nonneg (a*cos t-speed k t)
      dsimp [a] at sq ⊢
      nlinarith only [sq,mul_le_mul_of_nonneg_right tri dp.le])
    (by refine ⟨π/2,⟨pi_div_two_pos.le,le_rfl⟩,?_⟩;simpa [f,g] using hp)
  have val : (∫ t in (0:ℝ)..π/2, f t)=a := by
    unfold f
    rw [intervalIntegral.integral_sub ((continuous_cos.const_mul (1+2*h)).intervalIntegrable _ _)
      ((continuous_sin.const_mul h).intervalIntegrable _ _)]
    simp [intervalIntegral.integral_const_mul,integral_cos,integral_sin,a];ring
  rw [val] at bound
  change a < ∫ t in (0:ℝ)..π/2, a^2*(cos t^2/speed k t) at bound
  rw [intervalIntegral.integral_const_mul] at bound
  change 1/a<cosineMoment k
  apply (div_lt_iff₀ ap).mpr
  change a<a^2*cosineMoment k at bound
  apply lt_of_mul_lt_mul_left (a:=a) _ ap.le
  nlinarith only [bound]

/-- The complementary modulus squared transfers the complete modulus
derivative to the cosine moment. -/
theorem oscillating_complementary_moment {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    (1-k^2)*((∫ t in (0:ℝ)..π/2, weightModulus k t)/k)=cosineMoment k := by
  have rate := (oscillating_seam_drift_rate hk (le_refl (π/2))).1
  have exactRate := (modulus_rates hk).1.unique rate
  have cont := (weight_continuous k hk.1 hk.2)
  have point (t : ℝ) : k^2*(cos t^2/speed k t)=speed k t-(1-k^2)*weight k t := by
    unfold weight;field_simp [(speed_pos k hk.1 hk.2 t).ne']
    nlinarith only [speed_sq k t hk.1 hk.2,congrArg (fun x : ℝ => k^2*x) (sin_sq_add_cos_sq t)]
  have data := intervalIntegral.integral_congr (μ:=MeasureTheory.volume) (a:=(0:ℝ)) (b:=π/2) (fun t _ => point t)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub ((speed_continuous k).intervalIntegrable _ _)
    ((cont.const_mul (1-k^2)).intervalIntegrable _ _),intervalIntegral.integral_const_mul] at data
  change k^2*cosineMoment k=E k-(1-k^2)*K k at data
  rw [←exactRate];unfold HalfTurn.slope
  have nz : 1-k^2≠0 := by nlinarith [hk.1,hk.2]
  field_simp [hk.1.ne',nz];nlinarith only [data]

/-- Uniform in the spatial slope w. The elementary square (w²−h)²
bounds the adverse endpoint correction by the complete elliptic moment. -/
theorem oscillating_adverse_slope_pos {k w A : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hw : 0≤w) (hA : π/2≤A) :
    let h := sqrt (1-k^2)
    let L := sqrt (h^2+w^2)
    let C := sqrt (1+w^2)
    0<C*((∫ t in (0:ℝ)..A, weightModulus k t)/k)-w/(h^2*L) := by
  intro h L C
  have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have hp : 0<h := sqrt_pos.mpr delta
  have hh : h^2=1-k^2 := sq_sqrt delta.le
  have lp : 0<L := sqrt_pos.mpr (by positivity)
  have cp : 0<C := sqrt_pos.mpr (by positivity)
  have ll : L^2=h^2+w^2 := sq_sqrt (by positivity)
  have cc : C^2=1+w^2 := sq_sqrt (by positivity)
  have geom : (1+h)*w≤C*L := by
    apply (sq_le_sq₀ (by positivity) (mul_pos cp lp).le).mp
    rw [mul_pow,mul_pow,cc,ll];nlinarith only [sq_nonneg (w^2-h)]
  have strict := oscillating_cosine_moment_lower hk
  change 1/(1+h)<cosineMoment k at strict
  have j := (div_lt_iff₀ (show 0<1+h by linarith)).mp strict
  have weight : w < C*L*cosineMoment k := by
    apply lt_of_mul_lt_mul_left (a:=1+h) _ (by linarith)
    nlinarith only [geom,mul_lt_mul_of_pos_left j (mul_pos cp lp)]
  have incl := intervalIntegral.integral_mono_interval (μ:=MeasureTheory.volume) (f:=weightModulus k)
    (le_refl (0:ℝ)) pi_div_two_pos.le hA (Filter.Eventually.of_forall (fun t =>
      div_nonneg (mul_nonneg hk.1.le (sq_nonneg _)) (pow_nonneg (speed_pos k hk.1 hk.2 t).le 3)))
    ((weightModulus_continuous k hk.1 hk.2).intervalIntegrable 0 A)
  rw [←oscillating_complementary_moment hk,←hh] at weight
  apply sub_pos.mpr
  apply (div_lt_iff₀ (mul_pos (sq_pos_of_pos hp) lp)).mpr
  have extend := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right incl hk.1.le)
    (mul_nonneg (mul_pos cp lp).le (sq_nonneg h))
  linarith only [weight,extend]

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

def adverseSeamLevel (n : ℕ) (w k : ℝ) :=
  let h := sqrt (1-k^2)
  let A := n*π-arctan (w/h)
  sqrt (1+w^2)*seamDrift A k-k*w/sqrt (1-k^2+w^2)

/-- The adverse branch is strictly increasing even after differentiating
the moving integration endpoint and the rational correction. -/
theorem oscillating_adverse_level_increasing {w : ℝ} (hw : 0≤w) (n : ℕ) (hn : 0<n) :
    StrictMonoOn (adverseSeamLevel n w) (Ioo (0:ℝ) 1) := by
  have positive (k : ℝ) (hk : k∈Ioo (0:ℝ) 1) : ∃ d>0, HasDerivAt (adverseSeamLevel n w) d k := by
    let h := sqrt (1-k^2)
    let L := sqrt (1-k^2+w^2)
    let C := sqrt (1+w^2)
    let A := fun x : ℝ => n*π-arctan (w/sqrt (1-x^2))
    have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
    have hp : 0<h := sqrt_pos.mpr delta
    have hh : h^2=1-k^2 := sq_sqrt delta.le
    have lp : 0<L := sqrt_pos.mpr (by nlinarith [sq_nonneg w])
    have ll : L^2=h^2+w^2 := by dsimp [L];rw [sq_sqrt (by change 0 ≤ 1-k^2+w^2; nlinarith [sq_nonneg w]),hh]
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
      field_simp [hp.ne',lp.ne'];ring_nf at ll ⊢ <;> nlinarith only [congrArg (fun x => -w*k*x) ll]
    have sqsin : sin (A k)^2=w^2/L^2 := by
      have angle : A k= -(arctan (w/h))+n*π := by dsimp [A,h];ring
      rw [angle,sin_add_nat_mul_pi,mul_pow,neg_one_pow_sq,one_mul,sin_neg,neg_sq,sin_sq_arctan]
      field_simp [hp.ne',lp.ne'];nlinarith only [congrArg (fun x => w^2*x) ll]
    have ds : speed k (A k)=h*C/L := by
      apply (sq_eq_sq₀ (speed_pos k hk.1 hk.2 _).le (by positivity)).mp
      rw [speed_sq _ _ hk.1 hk.2,sqsin,div_pow,mul_pow,cc]
      field_simp [lp.ne'];nlinarith only [ll,hh,congrArg (fun x => x*w^2) hh]
    have one : (1:ℝ)≤n := by exact_mod_cast hn
    have hA : π/2≤A k := by dsimp [A];nlinarith [mul_le_mul_of_nonneg_right one pi_pos.le,arctan_lt_pi_div_two (w/sqrt (1-k^2))]
    have pos := oscillating_adverse_slope_pos hk hw hA
    change 0<C*_-w/(h^2*sqrt (h^2+w^2)) at pos
    rw [hh] at pos
    refine ⟨_,pos,?_⟩
    apply (((moving_seam_rate hk da).const_mul C).sub (((hasDerivAt_id' k).mul_const w).div dl lp.ne')).congr_deriv
    change C*(_+k*sin (A k)^2/speed k (A k)*(-(w*k)/(h*L^2)))-((1*w*L-k*w*(-k/L))/L^2)=C*_-w/((1-k^2)*L)
    rw [←hh,sqsin,ds]
    field_simp [hp.ne',lp.ne',cp.ne',hk.1.ne']
    ring_nf
    grind only
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
  · intro k hk;obtain ⟨_,_,hd⟩ := positive k hk;exact hd.continuousAt.continuousWithinAt
  · intro k hk;obtain ⟨_,pos,hd⟩ := positive k (interior_subset hk);rwa [hd.deriv]

end JacobiConcrete.Winding
