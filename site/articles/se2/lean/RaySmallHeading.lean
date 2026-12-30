import SE2Conjugate.SeamReflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace JacobiConcrete
open Set Real Filter Asymptotics
open scoped Topology

/-- Bounding the complete-drift integrand by multiples of sine squared gives
a uniform additive bound for its reciprocal, all the way to zero modulus. -/
theorem reciprocal_drift {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    1/(π*k^2)-1/π ≤ 1/Floquet.length k ∧ 1/Floquet.length k ≤ 1/(π*k^2) := by
  let f := fun t : ℝ => k^2*sin t^2
  let g := fun t : ℝ => weight k t-speed k t
  have pos : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have cont : Continuous f := by dsimp [f]; fun_prop
  have cg : Continuous g := (weight_continuous k hk.1 hk.2).sub (speed_continuous k)
  have bounds (t : ℝ) : f t≤g t ∧ (1-k^2)*g t≤f t := by
    have d := speed_pos k hk.1 hk.2 t
    have sq := speed_sq k t hk.1 hk.2
    have rad : speed k t≤1 := by nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg (sin t))]
    have low : 1-k^2 ≤ speed k t := by
      have A : 1-k^2≤(speed k t)^2 := by nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr (sin_sq_le_one t))]
      nlinarith [mul_nonneg d.le (sub_nonneg.mpr rad)]
    have eq : g t=f t/speed k t := by
      dsimp [g,f,weight]; field_simp [d.ne']; nlinarith
    rw [eq]; constructor
    · exact (le_div_iff₀ d).mpr (by nlinarith [mul_nonneg (show 0≤f t by dsimp [f]; positivity) (sub_nonneg.mpr rad)])
    · rw [←mul_div_assoc]; apply (div_le_iff₀ d).mpr
      nlinarith [mul_nonneg (show 0≤f t by dsimp [f]; positivity) (sub_nonneg.mpr low)]
  let I := fun u : ℝ → ℝ => ∫ t in (0:ℝ)..π/2, u t
  have lower : I f≤I g := intervalIntegral.integral_mono_on (by positivity)
    (cont.intervalIntegrable _ _) (cg.intervalIntegrable _ _) (fun t _ => (bounds t).1)
  have upper : I (fun t => (1-k^2)*g t)≤I f := intervalIntegral.integral_mono_on (by positivity)
    ((continuous_const.mul cg).intervalIntegrable _ _) (cont.intervalIntegrable _ _) (fun t _ => (bounds t).2)
  have fval : I f=k^2*(π/4) := by dsimp [I,f]; rw [intervalIntegral.integral_const_mul, integral_sin_sq]; simp only [sin_zero,cos_pi_div_two,zero_mul,mul_zero,sub_zero,zero_add]; ring
  have gval : I g=K k-Floquet.E k := intervalIntegral.integral_sub
    ((weight_continuous k hk.1 hk.2).intervalIntegrable _ _) ((speed_continuous k).intervalIntegrable _ _)
  have mult : I (fun t => (1-k^2)*g t)=(1-k^2)*I g := intervalIntegral.integral_const_mul ..
  rw [mult,gval,fval] at upper
  rw [fval,gval] at lower
  let L := Floquet.length k
  have lb : π*k^2≤L := by dsimp [L,Floquet.length]; linarith
  have ub : (1-k^2)*L≤π*k^2 := by dsimp [L,Floquet.length]; linarith
  have lp : 0<L := (mul_pos pi_pos (sq_pos_of_pos hk.1)).trans_le lb
  change _≤1/L ∧ 1/L≤_
  constructor
  · rw [show 1/(π*k^2)-1/π=(1-k^2)/(π*k^2) by field_simp [pi_ne_zero,hk.1.ne']]
    apply (div_le_div_iff₀ (mul_pos pi_pos (sq_pos_of_pos hk.1)) lp).mpr
    simpa using ub
  · exact one_div_le_one_div_of_le (mul_pos pi_pos (sq_pos_of_pos hk.1)) lb

private theorem reciprocal_sin {a : ℝ} (ha : 0<a) (h1 : a≤1) :
    0≤1/sin a^2-1/a^2 ∧ 1/sin a^2-1/a^2≤2 := by
  have cub : a^3≤a := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h1),mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h1)]
  have t := sin_ge_sub_cube ha.le
  have s := sin_le ha.le
  have sp : 0<sin a := by linarith
  have h : a≤2*sin a := by linarith
  have d : a-sin a≤a^3/6 := by linarith
  have prod := mul_le_mul d (show a+sin a≤2*a by linarith) (by linarith : 0≤a+sin a) (by positivity)
  have sq : a^2≤4*sin a^2 := by nlinarith [(sq_le_sq₀ ha.le (by positivity : 0≤2*sin a)).mpr h]
  have sq' := mul_le_mul_of_nonneg_right sq (sq_nonneg a)
  constructor
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos sp) ((sq_le_sq₀ sp.le ha.le).mpr s))
  · field_simp [sq_pos_of_pos sp,sq_pos_of_pos ha]
    nlinarith

private theorem selected_reciprocal {a R : ℝ} (ha : 0<a) (h1 : a≤1) (hr : 0<R) :
    let A := R^2/(R^2+4)
    let delta := 1/sin a^2+1/raySelectedModulus a R-(1+A)/a^2
    0≤delta ∧ delta≤5 := by
  intro A delta
  have sp := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_gt_three])
  have rp : 0<R^2 := sq_pos_of_pos hr
  have cp : 0<R^2+4*cos a^2 := by positivity
  have ap : 0<A := div_pos rp (by positivity)
  have al : A≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have mp : 0<raySelectedModulus a R := by unfold raySelectedModulus; positivity
  let d := 4*A/(R^2+4*cos a^2)
  have form : 1/raySelectedModulus a R=A/(sin a)^2+d := by
    dsimp [raySelectedModulus,d,A]
    field_simp [sp.ne',hr.ne',cp.ne',show R^2+4≠0 by positivity]
    nlinarith [sin_sq_add_cos_sq a, mul_self_nonneg R,
      show (sin a)^2+(cos a)^2=1 from sin_sq_add_cos_sq a]
  have dp : 0≤d := by dsimp [d]; positivity
  have dl : d≤1 := by
    apply (div_le_one cp).mpr
    have est : 4*A≤R^2 := by
      dsimp [A]; rw [←mul_div_assoc]; apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [sq_nonneg (R^2)]
    linarith [sq_nonneg (cos a)]
  have ds := reciprocal_sin ha h1
  have eq : delta=(1+A)*(1/sin a^2-1/a^2)+d := by dsimp only [delta]; rw [form]; ring
  rw [eq]; constructor
  · exact add_nonneg (mul_nonneg (by linarith) ds.1) dp
  · nlinarith [mul_nonneg (show 0≤1+A by linarith) (sub_nonneg.mpr ds.2)]

/-- A radius-explicit error bound for the manuscript's leading coefficient
in physical heading θ=2a. -/
theorem small_heading_remainder {a R : ℝ} (ha : a∈Ioo 0 (π/2)) (h1 : a≤1)
    (hr : 2*sin a<R) (hq : 2*(artanh (sin a)-sin a)<R) :
    |((signedRayFiber a R).ncard:ℝ)-
      16*R*(R^2+2)/(π*(R^2+4)*(2*a)^2)|≤4+10*R/π := by
  let s := sin a
  let k := sqrt (raySelectedModulus a R)
  have sp : 0<s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have cp := cos_pos_of_mem_Ioo (show a∈Ioo (-(π/2)) (π/2) from ⟨by linarith [ha.1,pi_pos],ha.2⟩)
  have sl : s<1 := by dsimp [s]; nlinarith [sin_sq_add_cos_sq a,sq_pos_of_pos cp,sq_nonneg (sin a-1)]
  change 2*s<R at hr
  have rp : 0<R := by linarith
  let h := 2*s*cos a/R
  have hp : 0<h := by dsimp [h]; positivity
  have hc : h<cos a := (div_lt_iff₀ rp).mpr (by nlinarith [mul_pos (sub_pos.mpr hr) cp])
  have kk : k^2=raySelectedModulus a R := sq_sqrt (add_nonneg (sq_nonneg s) (sq_nonneg h))
  have hk : k∈Ioo (0:ℝ) 1 := by
    have sc : s^2+cos a^2=1 := sin_sq_add_cos_sq a
    have km : k^2=s^2+h^2 := kk
    exact ⟨sqrt_pos.mpr (show 0<s^2+h^2 by positivity),
      by nlinarith [(sq_lt_sq₀ hp.le cp.le).mpr hc,sq_nonneg (k-1)]⟩
  let A := R^2/(R^2+4)
  have geom := selected_reciprocal ha.1 h1 rp
  change 0≤1/s^2+1/raySelectedModulus a R-(1+A)/a^2 ∧ _ at geom
  rw [←kk] at geom
  have D (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) :
      1/u^2-1≤π/Floquet.length u ∧ π/Floquet.length u≤1/u^2 := by
    obtain ⟨l,r⟩ := reciprocal_drift hu
    have e : π*(1/(π*u^2))=1/u^2 := by field_simp [pi_ne_zero]
    have l' := mul_le_mul_of_nonneg_left l pi_pos.le
    have r' := mul_le_mul_of_nonneg_left r pi_pos.le
    rw [mul_sub,e, mul_one_div,div_self pi_ne_zero,mul_one_div] at l'
    rw [e,mul_one_div] at r'
    exact ⟨l',r'⟩
  obtain ⟨u,v⟩ := D s ⟨sp,sl⟩
  obtain ⟨w,j⟩ := D k hk
  let e := π/Floquet.length s+π/Floquet.length k-(1+A)/a^2
  have le : -2≤e := by dsimp [e]; linarith [geom.1]
  have ue : e≤5 := by dsimp [e]; linarith [geom.2]
  let scale := 2*R/π
  have sc : 0<scale := by dsimp [scale]; positivity
  have lo := mul_le_mul_of_nonneg_left le sc.le
  have hi := mul_le_mul_of_nonneg_left ue sc.le
  have coeff : 16*R*(R^2+2)/(π*(R^2+4)*(2*a)^2)=scale*((1+A)/a^2) := by
    dsimp [scale,A]; field_simp [pi_ne_zero,ha.1.ne',show R^2+4≠0 by positivity]; ring
  have id (L : ℝ) : scale*(π/L)=2*(R/L) := by dsimp [scale]; field_simp [pi_ne_zero]
  have hE : scale*e=2*(R/Floquet.length s)+2*(R/Floquet.length k)-scale*((1+A)/a^2) := by
    dsimp only [e]; rw [mul_sub,mul_add,id,id]
  rw [hE] at lo hi
  obtain ⟨l,r⟩ := ray_bounded_count_error ha hr hq
  change -4<((signedRayFiber a R).ncard:ℝ)-2*(R/Floquet.length s)-2*(R/Floquet.length k) at l
  change ((signedRayFiber a R).ncard:ℝ)-2*(R/Floquet.length s)-2*(R/Floquet.length k)<2 at r
  rw [coeff,abs_le,show 10*R/π=5*scale by dsimp [scale]; ring]
  constructor <;> linarith only [lo,hi,l,r,sc]

/-- The heading neighborhood is common to every radius in [r,M].
The error constant is explicit and depends only on the upper radius. -/
theorem small_heading_uniform {r : ℝ} (hr : 0<r) (M : ℝ) :
    ∀ᶠ θ in 𝓝[>] (0:ℝ), ∀ R∈Icc r M,
      |((signedRayFiber (θ/2) R).ncard:ℝ)-16*R*(R^2+2)/(π*(R^2+4)*θ^2)|≤4+10*M/π := by
  let f := fun θ : ℝ => sin (θ/2)
  have f0 : f 0=0 := by simp [f]
  have fc : ContinuousAt f 0 := by dsimp [f]; fun_prop
  have eq (θ : ℝ) : artanh (f θ)=1/2*log ((1+f θ)/(1-f θ)) :=
    artanh_eq_half_log ⟨neg_one_le_sin _,sin_le_one _⟩
  have c1 : ContinuousAt (fun θ => 2*f θ) 0 := by fun_prop
  have c2 : ContinuousAt (fun θ => 2*(artanh (f θ)-f θ)) 0 := by
    simp_rw [eq]
    fun_prop (disch := simp [f0])
  have e1 : ∀ᶠ θ in 𝓝 (0:ℝ), 2*f θ<r := c1 (Iio_mem_nhds (by simpa [f0] using hr))
  have e2 : ∀ᶠ θ in 𝓝 (0:ℝ), 2*(artanh (f θ)-f θ)<r := c2 (Iio_mem_nhds (by simpa [f0] using hr))
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    e1.filter_mono nhdsWithin_le_nhds,e2.filter_mono nhdsWithin_le_nhds] with θ hθ hA hQ
  intro R hR
  have aa : θ/2∈Ioo (0:ℝ) (π/2) := ⟨by linarith [hθ.1],by linarith [hθ.2,pi_gt_three]⟩
  have h := small_heading_remainder aa (by linarith [hθ.2]) (hA.trans_le hR.1) (hQ.trans_le hR.1)
  rw [show 2*(θ/2)=θ by ring] at h
  exact h.trans (by gcongr; exact hR.2)

theorem ray_small_heading_asymptotic {R : ℝ} (hr : 0<R) :
    (fun θ : ℝ => ((signedRayFiber (θ/2) R).ncard:ℝ)-
      16*R*(R^2+2)/(π*(R^2+4)*θ^2)) =O[𝓝[>] (0:ℝ)] (fun _ => (1:ℝ)) := by
  apply isBigO_iff.mpr
  refine ⟨4+10*R/π,?_⟩
  filter_upwards [small_heading_uniform hr R] with θ h
  simpa only [Real.norm_eq_abs,abs_one,mul_one] using h R ⟨le_rfl,le_rfl⟩

end JacobiConcrete
