import Mathlib.Analysis.Calculus.DerivativeTest
import SE2Conjugate.NormalizedElliptic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

noncomputable section
namespace JacobiConcrete.FirstCaustic
open Real Set FormalMultilinearSeries
open scoped Topology

/-- Even and odd coefficients of the endpoint rotation, indexed in the
squared angle. The offset is zero for cosine and one for normalized sine. -/
private def coeff (j n : ℕ) : ℝ := (-1)^n / (2*n+j).factorial

private def kernel (j : ℕ) := ofScalarsSum (coeff j) (E:=ℝ)

private theorem kernel_analytic (j : ℕ) : AnalyticAt ℝ (kernel j) 0 := by
  let S := ofScalars ℝ (coeff j)
  have bound : 1≤S.radius := by
    apply S.le_radius_of_bound (r:=1) 1
    intro n
    simp only [S,ofScalars_norm,coeff,Real.norm_eq_abs,abs_div,abs_pow,abs_neg,abs_one,one_pow,
      NNReal.coe_one,mul_one,abs_of_nonneg (Nat.cast_nonneg (2*n+j).factorial : (0:ℝ)≤_)]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos (2*n+j)) (by positivity)
  exact (S.hasFPowerSeriesOnBall (zero_lt_one.trans_le bound)).hasFPowerSeriesAt.analyticAt

def rotationC (m w : ℝ) := kernel 0 (m*(w/2)^2)
def rotationT (m w : ℝ) := w/2*kernel 1 (m*(w/2)^2)

theorem rotation_analytic :
    AnalyticAt ℝ (fun x : ℝ×ℝ => rotationC x.1 x.2) (0,0) ∧
    AnalyticAt ℝ (fun x : ℝ×ℝ => rotationT x.1 x.2) (0,0) := by
  let a := fun x : ℝ×ℝ => x.1*(x.2/2)^2
  have h : AnalyticAt ℝ a (0,0) := analyticAt_fst.mul ((analyticAt_snd.div_const).pow 2)
  have eqn : a (0,0)=0 := by simp [a]
  have H (j : ℕ) : AnalyticAt ℝ (fun x => kernel j (a x)) (0,0) :=
    (eqn.symm ▸ kernel_analytic j).comp h
  exact ⟨H 0,analyticAt_snd.div_const.mul (H 1)⟩

theorem rotation_zero (w : ℝ) : rotationC 0 w=1 ∧ rotationT 0 w=w/2 := by
  simp [rotationC,rotationT,kernel,coeff]

theorem rotation_physical {m : ℝ} (hm : 0<m) (w : ℝ) :
    rotationC m w=cos (sqrt m*w/2) ∧ rotationT m w=sin (sqrt m*w/2)/sqrt m := by
  let u := w/2
  let k := sqrt m
  have kp : 0<k := sqrt_pos.mpr hm
  have sq : k^2=m := sq_sqrt hm.le
  have ang : sqrt m*w/2=k*u := by dsimp [k,u];ring
  have even (n : ℕ) : (k*u)^(2*n)=(m*u^2)^n := by rw [pow_mul,mul_pow,sq]
  rw [ang]
  constructor
  · rw [Real.cos_eq_tsum,rotationC,kernel,ofScalars_sum_eq]
    apply tsum_congr;intro n
    rw [even];simp [coeff,smul_eq_mul,u];ring
  · apply (eq_div_iff kp.ne').2
    rw [Real.sin_eq_tsum,rotationT,kernel,ofScalars_sum_eq,←tsum_mul_left,←tsum_mul_right]
    apply tsum_congr;intro n
    rw [pow_succ (k*u) (2*n),even];simp [coeff,smul_eq_mul,u];ring

private def phase (p r t : ℝ) :=
  p+arctan ((cos p*t-sin p*r)/(cos p*r+sin p*t))

/-- The same circle reconstruction serves the two scalings. For the inner
branch use (shift,center,weight)=(mX,X,1), and for the outer use (A,A,m). -/
def regularLevel (p q m shift center weight w : ℝ) :=
  let b := cos p-cos q
  let C := rotationC m w
  let T := rotationT m w
  let h := fun φ => sin φ*C+endpointSpeed φ m*T
  let B := b*C-shift*T
  let R := ((h q)^2-(h p)^2+B^2)/(2*B)
  let M := (h p)^2+R^2
  ((center*C+weight*b*T)/M-weight*
    normalizedArc (m*M) (phase p R (h p)) (phase q (R-B) (h q)))/normalizedLength (m*M)

theorem regular_inner_physical {m : ℝ} (hm : 0<m) (p q X w : ℝ) :
    regularLevel p q m (m*X) X 1 w=fixedTargetLevel p q m X w := by
  obtain ⟨hc,ht⟩ := rotation_physical hm w
  unfold regularLevel fixedTargetLevel
  simp only [hc,ht,sq_sqrt hm.le,one_mul]
  rfl

theorem regular_outer_physical {m : ℝ} (hm : 0<m) (p q A w : ℝ) :
    regularLevel p q m A A m w=m*fixedTargetLevel p q m (A/m) w := by
  obtain ⟨hc,ht⟩ := rotation_physical hm w
  unfold regularLevel fixedTargetLevel
  simp only [hc,ht,sq_sqrt hm.le,mul_div_cancel₀ _ hm.ne']
  have algebra (c b t M J L : ℝ) :
      ((A*c+m*b*t)/M-m*J)/L=m*(((A/m*c+b*t)/M-J)/L) := by
    simp only [div_eq_mul_inv]
    linear_combination -A*c*M⁻¹*L⁻¹*(inv_mul_cancel₀ hm.ne') 
  apply algebra

theorem regular_outer_zero (p q A w : ℝ) :
    regularLevel p q 0 A A 0 w=outerLevel p q A w := by
  unfold regularLevel outerLevel outerMass
  simp only [(rotation_zero w).1,(rotation_zero w).2,endpointSpeed,zero_mul,sub_zero,sqrt_one,
    one_mul,mul_one,add_zero,normalized_length_at_zero,sub_zero]
  rw [←mul_div_assoc A w 2,div_div, mul_comm _ π]

/-- Smoothness in (squared modulus, scaled displacement) holds across the
central slice for any smooth choice of the three target parameters. -/
theorem regular_level_smooth {p q : ℝ} (hb : cos p-cos q≠0) {A X W : ℝ → ℝ}
    (ha : ContDiffAt ℝ 3 A 0) (hx : ContDiffAt ℝ 3 X 0) (hw : ContDiffAt ℝ 3 W 0) :
    ContDiffAt ℝ 3 (fun z : ℝ×ℝ => regularLevel p q z.1 (A z.1) (X z.1) (W z.1) z.2) (0,0) := by
  let o : ℝ×ℝ := (0,0)
  let b := cos p-cos q
  let C := fun z : ℝ×ℝ => rotationC z.1 z.2
  let T := fun z : ℝ×ℝ => rotationT z.1 z.2
  let h := fun φ (z : ℝ×ℝ) => sin φ*C z+endpointSpeed φ z.1*T z
  let B := fun z : ℝ×ℝ => b*C z-A z.1*T z
  let R := fun z => ((h q z)^2-(h p z)^2+(B z)^2)/(2*B z)
  let M := fun z => (h p z)^2+(R z)^2
  let P := fun z => phase p (R z) (h p z)
  let Q := fun z => phase q (R z-B z) (h q z)
  let Z := fun z : ℝ×ℝ => z.1*M z
  have cr : ContDiffAt ℝ 3 C o := rotation_analytic.1.contDiffAt
  have tr : ContDiffAt ℝ 3 T o := rotation_analytic.2.contDiffAt
  have h0 (φ : ℝ) : h φ o=sin φ := by simp [h,C,T,o,rotation_zero]
  have b0 : B o=b := by simp [B,C,T,o,rotation_zero]
  have r0 : R o=cos p := by
    dsimp only [R];rw [h0,h0,b0]
    apply (div_eq_iff (mul_ne_zero (by norm_num) hb)).2
    dsimp [b];linear_combination sin_sq_add_cos_sq q-sin_sq_add_cos_sq p
  have r1 : R o-B o=cos q := by rw [r0,b0];dsimp [b];ring
  have m0 : M o=1 := by dsimp only [M];rw [r0,h0,sin_sq_add_cos_sq]
  have z0 : Z o=0 := by simp [Z,o]
  have hr (φ : ℝ) : ContDiffAt ℝ 3 (h φ) o := by
    have pos : 1-o.1*sin φ^2≠0 := by simp [o]
    dsimp only [h,endpointSpeed];fun_prop
  have br : ContDiffAt ℝ 3 B o := by dsimp only [B];fun_prop
  have rr : ContDiffAt ℝ 3 R o := by
    dsimp only [R];fun_prop (disch := rw [b0];exact mul_ne_zero (by norm_num) hb)
  have mr : ContDiffAt ℝ 3 M o := by dsimp only [M];fun_prop
  have ph {r t : ℝ×ℝ → ℝ} {a : ℝ} (dr : ContDiffAt ℝ 3 r o) (dt : ContDiffAt ℝ 3 t o)
      (rv : r o=cos a) (tv : t o=sin a) : ContDiffAt ℝ 3 (fun z => phase a (r z) (t z)) o := by
    have nz : cos a*r o+sin a*t o≠0 := by rw [rv,tv,←sq,←sq,cos_sq_add_sin_sq];norm_num
    dsimp only [phase]
    apply contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp o _)
    fun_prop
  have pr : ContDiffAt ℝ 3 P o := ph rr (hr p) r0 (h0 p)
  have qr : ContDiffAt ℝ 3 Q o := ph (rr.sub br) (hr q) r1 (h0 q)
  have zr : ContDiffAt ℝ 3 Z o := by dsimp only [Z];fun_prop
  have bound : |Z o|<1 := by rw [z0];norm_num
  have jr := (normalized_arc_analytic (w:=(Z o,P o,Q o)) bound).contDiffAt (n:=3) |>.comp o (zr.prodMk (pr.prodMk qr))
  have lr := (normalized_length_analytic bound).contDiffAt (n:=3) |>.comp o zr
  have lm : normalizedLength (Z o)≠0 := by rw [z0,normalized_length_at_zero];exact pi_ne_zero
  change ContDiffAt ℝ 3 (fun z : ℝ×ℝ => ((X z.1*C z+W z.1*b*T z)/M z-W z.1*
    normalizedArc (Z z) (P z) (Q z))/normalizedLength (Z z)) o
  apply ContDiffAt.div _ lr lm
  apply ContDiffAt.sub _ ((hw.comp o contDiffAt_fst).mul jr)
  apply ContDiffAt.div _ mr (by rw [m0];norm_num)
  fun_prop

/-- A twice differentiated displacement slice still has a modulus derivative
when the original two-variable chart has three continuous derivatives. -/
theorem regular_vertical_curvature {F : ℝ×ℝ → ℝ} (reg : ContDiffAt ℝ 3 F (0,0)) :
    DifferentiableAt ℝ (fun m => iteratedDeriv 2 (fun w => F (m,w)) 0) 0 := by
  let V := fun (f : ℝ×ℝ → ℝ) (z : ℝ×ℝ) => deriv (fun w => f (z.1,w)) z.2
  have step {n : ℕ} (f : ℝ×ℝ → ℝ) (h : ContDiffAt ℝ (n+1) f (0,0)) :
      ContDiffAt ℝ n (V f) (0,0) := by
    have H : ContDiffAt ℝ (n+1)
        (Function.uncurry (fun (z : ℝ×ℝ) w => f (z.1,w))) ((0,0),0) :=
      h.comp (f:=fun x : (ℝ×ℝ)×ℝ => (x.1.1,x.2)) _ ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    change ContDiffAt ℝ n (fun z : ℝ×ℝ => (fderiv ℝ (fun w => f (z.1,w)) z.2) 1) (0,0)
    exact (H.fderiv (g:=Prod.snd) contDiffAt_snd (by simp)).clm_apply contDiffAt_const
  have H := step (n:=1) (V F) (step (n:=2) F reg)
  have D := H.comp (f:=fun m : ℝ => (m,(0:ℝ))) (0:ℝ) (contDiffAt_id.prodMk (contDiffAt_const (c:=(0:ℝ))))
  have eqn : (fun m => iteratedDeriv 2 (fun w => F (m,w)) 0) = (V (V F) ∘ fun m : ℝ => (m,0)) := by
    funext m; simp only [iteratedDeriv_succ,iteratedDeriv_zero];rfl
  rw [eqn]
  exact D.differentiableAt (by norm_num)

/-- Return to the unscaled displacement ν−ν* after w=(ν−ν*)/√m.
This gives the exact factor m in the second displacement derivative. -/
theorem displacement_curvature {m : ℝ} (hm : 0<m) (f : ℝ → ℝ) :
    m*iteratedDeriv 2 (fun y => f (y/sqrt m)) 0=iteratedDeriv 2 f 0 := by
  let c := (sqrt m)⁻¹
  have E : (fun y => f (y/sqrt m))=(fun y => f (c*y)) := funext fun y => by rw [div_eq_inv_mul]
  have H : deriv (fun y => f (c*y))=fun y => c*deriv f (c*y) :=
    funext fun y => deriv_comp_mul_left c f y
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  rw [E,H,
    deriv_const_mul_field,deriv_comp_mul_left]
  change m*(c*(c*deriv (deriv f) (c*0)))=_
  rw [mul_zero]
  change m*((sqrt m)⁻¹*((sqrt m)⁻¹*_))=deriv (deriv f) 0
  field_simp [(sqrt_pos.mpr hm).ne']
  rw [sq_sqrt hm.le]

/-- A negative second derivative at a stationary point gives a strict
peak. Add a small positive quadratic and apply the weak maximum test. -/
private theorem strict_peak {f : ℝ → ℝ} (reg : ContDiffAt ℝ 2 f 0)
    (crit : deriv f 0=0) (neg : iteratedDeriv 2 f 0<0) :
    ∀ᶠ w in 𝓝 (0:ℝ), w≠0 → f w<f 0 := by
  let c := -iteratedDeriv 2 f 0/4
  let g := fun w : ℝ => c*w^2
  have pos : 0<c := by dsimp [c];linarith
  have gr : ContDiffAt ℝ 2 g 0 := by dsimp [g];fun_prop
  have d0 : HasDerivAt g 0 0 := (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul c).congr_deriv (by norm_num)
  have df : deriv (f+g) 0=0 := by
    rw [deriv_add (reg.differentiableAt (by norm_num)) d0.differentiableAt,crit,d0.deriv,add_zero]
  have dd : iteratedDeriv 2 (f+g) 0<0 := by
    rw [iteratedDeriv_add reg gr]
    dsimp only [g];rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero]
    norm_num [c];linarith
  have max := isLocalMax_of_deriv_deriv_neg
    (by simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using dd) df (reg.add gr).continuousAt
  filter_upwards [max] with w h
  intro hn
  change f w+c*w^2≤f 0+c*0^2 at h
  linarith [mul_pos pos (sq_pos_of_ne_zero hn)]

private theorem smooth_slices {F : ℝ×ℝ → ℝ} (h : ContDiffAt ℝ 3 F (0,0)) :
    ∀ᶠ m : ℝ in 𝓝 0, ContDiffAt ℝ 2 (fun w => F (m,w)) 0 := by
  have C : ContinuousAt (fun m : ℝ => (m,(0:ℝ))) 0 := by fun_prop
  filter_upwards [C.eventually (h.eventually (by norm_num))] with m (hm : ContDiffAt ℝ 3 F (m,0))
  exact (hm.of_le (by norm_num : (2:WithTop ℕ∞)≤3)).comp (f:=fun w : ℝ => (m,w)) 0 (contDiffAt_const.prodMk contDiffAt_id)

/-- At fixed endpoint phases all three asymptotic coefficients of the
outer branch hold with O(m) remainders for the actual unscaled level. -/
theorem physical_outer_curvature {p q : ℝ} (hp : 0<cos p) (hq : cos q<0) (arc : 0<sin (q-p)) :
    let A₀ := outerScale p q
    let D := (cos p^2+cos p*cos q+cos q^2)/(2*cos p^2*cos q^2)
    ∃ A H K : ℝ → ℝ, AnalyticAt ℝ A 0 ∧ A 0=A₀ ∧ H 0=A₀/π ∧ K 0= -A₀*D/π ∧
      (fun m => A m-A₀) =O[𝓝 0] (fun m => m) ∧
      (fun m => H m-A₀/π) =O[𝓝 0] (fun m => m) ∧
      (fun m => K m-(-A₀*D/π)) =O[𝓝 0] (fun m => m) ∧
      ∀ᶠ m in 𝓝 0, 0<m →
        let N := fixedTargetLevel p q m (A m/m)
        deriv N 0=0 ∧ m*N 0=H m ∧
        m^2*iteratedDeriv 2 (fun y => N (y/sqrt m)) 0=K m ∧ K m<0 ∧
        (∀ᶠ w in 𝓝 (0:ℝ), w≠0 → N w<N 0) := by
  intro A₀ D
  have sep := sub_pos.mpr (hq.trans hp)
  have opp := mul_neg_of_pos_of_neg hp hq
  obtain ⟨A,H,ar,_,a0,h0,ae,he,branch⟩ := physical_outer_continuation sep opp arc
  let F := fun z : ℝ×ℝ => regularLevel p q z.1 (A z.1) (A z.1) z.1 z.2
  let K := fun m => iteratedDeriv 2 (fun w => F (m,w)) 0
  have smooth : ContDiffAt ℝ 3 F (0,0) :=
    regular_level_smooth sep.ne' ar.contDiffAt ar.contDiffAt contDiffAt_id
  have kr : DifferentiableAt ℝ K 0 := regular_vertical_curvature smooth
  have eqn : (fun w => F (0,w))=outerLevel p q A₀ := by
    funext w;dsimp [F];rw [regular_outer_zero,a0]
  have k0 : K 0= -A₀*D/π := by
    dsimp only [K];rw [eqn,(outer_level_curvature hp hq).2];dsimp only [D,A₀];ring
  have kn : K 0<0 := by
    have dp : 0<D := by
      have num : 0<cos p^2+cos p*cos q+cos q^2 := by nlinarith [sq_nonneg (cos p+cos q),sq_pos_of_ne_zero hp.ne',sq_nonneg (cos q)]
      dsimp only [D];exact div_pos num (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hp.ne')) (sq_pos_of_ne_zero hq.ne))
    have ap : 0<A₀ := div_pos_of_neg_of_neg (neg_lt_zero.mpr arc) opp
    rw [k0];exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ap) dp) pi_pos
  refine ⟨A,H,K,ar,a0,h0,k0,ae,he,?_,?_⟩
  · simpa only [k0,sub_zero] using kr.isBigO_sub
  filter_upwards [branch,kr.continuousAt.eventually (Iio_mem_nhds kn),smooth_slices smooth] with m h hk hs
  intro hm
  obtain ⟨large,center,crit⟩ := h hm
  let N := fixedTargetLevel p q m (A m/m)
  have S : (fun w => F (m,w))=(fun w => m*N w) := funext (regular_outer_physical hm p q (A m))
  have nc : deriv N 0=0 := (crit _ large).2 rfl
  refine ⟨nc,center,?_,hk,?_⟩
  · change m^2*iteratedDeriv 2 (fun y => N (y/sqrt m)) 0=iteratedDeriv 2 (fun w => F (m,w)) 0
    rw [S,iteratedDeriv_const_mul_field,←displacement_curvature hm N]
    ring
  · have dc : deriv (fun w => F (m,w)) 0=0 := by rw [S,deriv_const_mul_field,nc,mul_zero]
    filter_upwards [strict_peak hs dc hk] with w h
    intro hn
    have order := h hn
    change (fun w => F (m,w)) w < (fun w => F (m,w)) 0 at order
    rw [S] at order
    exact (mul_lt_mul_iff_right₀ hm).mp order

private theorem phase_polar {a θ ρ : ℝ} (hr : ρ≠0) (lo : -(π/2)<θ-a) (hi : θ-a<π/2) :
    phase a (ρ*cos θ) (ρ*sin θ)=θ := by
  have num : cos a*(ρ*sin θ)-sin a*(ρ*cos θ)=ρ*sin (θ-a) := by rw [sin_sub];ring
  have den : cos a*(ρ*cos θ)+sin a*(ρ*sin θ)=ρ*cos (θ-a) := by rw [cos_sub];ring
  unfold phase
  rw [num,den,mul_div_mul_left _ _ hr,←tan_eq_sin_div_cos,arctan_tan lo hi]
  ring

/-- On the positive bisector half-plane, the zero slice of the regular
reconstruction is exactly the sine-squared limiting integral. The local
argument lifts agree for both endpoints. -/
theorem regular_inner_zero {μ η w : ℝ} (hm : μ∈Ioo 0 π) (he : η∈Ioo 0 (π/2))
    (hz : 0<limitCoordinate μ η w) (X : ℝ) :
    regularLevel (μ-η) (μ+η) 0 0 X 1 w=limitingLevel μ η X w := by
  let z := limitCoordinate μ η w
  let δ := arctan (sin η/z)
  let ρ := z/cos δ
  let b := cos (μ-η)-cos (μ+η)
  have sm := sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have se := sin_pos_of_pos_of_lt_pi he.1 (by linarith [he.2,pi_pos])
  have gap : b=2*sin μ*sin η := by dsimp [b];rw [cos_sub,cos_add];ring
  have bn : b≠0 := gap.symm ▸ (mul_pos (mul_pos (by norm_num) sm) se).ne'
  have cd : 0<cos δ := cos_arctan_pos _
  have rp : 0<ρ := div_pos hz cd
  have dc : ρ*cos δ=z := div_mul_cancel₀ _ cd.ne'
  have ds : ρ*sin δ=sin η := by
    have H := tan_arctan (sin η/z)
    rw [tan_eq_sin_div_cos] at H
    change sin δ/cos δ=sin η/z at H
    dsimp only [ρ];field_simp [cd.ne',show z≠0 from hz.ne'] at H ⊢
    linarith only [H]
  have dp : 0<δ := arctan_pos.mpr (div_pos se hz)
  have du : δ<π/2 := arctan_lt_pi_div_two _
  have shift : sin μ*z=sin μ*cos η+w/2 := by dsimp [z,limitCoordinate];field_simp [sm.ne']
  have t₀ : ρ*sin (μ-δ)=sin (μ-η)+w/2 := by
    rw [sin_sub,sin_sub];linear_combination sin μ*dc-cos μ*ds+shift
  have t₁ : ρ*sin (μ+δ)=sin (μ+η)+w/2 := by
    rw [sin_add,sin_add];linear_combination sin μ*dc+cos μ*ds+shift
  have sep : ρ*cos (μ-δ)-ρ*cos (μ+δ)=b := by
    rw [cos_sub,cos_add,gap];linear_combination 2*sin μ*ds
  let r := ((sin (μ+η)+w/2)^2-(sin (μ-η)+w/2)^2+b^2)/(2*b)
  have circ (a : ℝ) : (ρ*sin a)^2+(ρ*cos a)^2=ρ^2 := by linear_combination ρ^2*sin_sq_add_cos_sq a
  have rv : r=ρ*cos (μ-δ) := by
    apply (div_eq_iff (mul_ne_zero (by norm_num) bn)).2
    rw [←t₀,←t₁,←sep];linear_combination circ (μ+δ)-circ (μ-δ)
  have rv₁ : r-b=ρ*cos (μ+δ) := by rw [rv,←sep];ring
  have mass : (sin (μ-η)+w/2)^2+r^2=z^2+sin η^2 := by
    rw [←t₀,rv,circ,←dc,←ds];linear_combination -ρ^2*cos_sq_add_sin_sq δ
  have a₀ : phase (μ-η) r (sin (μ-η)+w/2)=μ-δ := by
    rw [rv,←t₀];apply phase_polar rp.ne' <;> linarith [he.1,he.2]
  have a₁ : phase (μ+η) (r-b) (sin (μ+η)+w/2)=μ+δ := by
    rw [rv₁,←t₁];apply phase_polar rp.ne' <;> linarith [he.1,he.2]
  unfold regularLevel
  simp only [(rotation_zero w).1,(rotation_zero w).2,endpointSpeed,zero_mul,sub_zero,sqrt_one,
    one_mul,mul_one,normalized_length_at_zero]
  change ((X+b*(w/2))/((sin (μ-η)+w/2)^2+r^2)-normalizedArc 0 _ _)/π=_
  rw [mass,a₀,a₁,gap]
  simp only [normalizedArc,zero_mul,sub_zero,sqrt_one,div_one]
  change _=((X+sin μ*sin η*w)/(z^2+sin η^2)-_)/π
  ring

/-- For every fixed admissible phase pair, the inner curvature persists
at positive modulus with the rate in the manuscript. -/
theorem physical_inner_curvature {μ η : ℝ} (hm : μ∈Ioo 0 π) (he : η∈Ioo 0 (π/2)) :
    let p := μ-η
    let q := μ+η
    let X₀ := criticalScale μ η
    let d := -(sin η)^3/(2*π*sin μ^2*cos η)
    ∃ X H K : ℝ → ℝ, AnalyticAt ℝ X 0 ∧ X 0=X₀ ∧ H 0=(tan η-η)/π ∧ K 0=d ∧
      (fun m => X m-X₀) =O[𝓝 0] (fun m => m) ∧
      (fun m => H m-(tan η-η)/π) =O[𝓝 0] (fun m => m) ∧
      (fun m => K m-d) =O[𝓝 0] (fun m => m) ∧
      ∀ᶠ m in 𝓝 0, 0<m →
        let N := fixedTargetLevel p q m (X m)
        deriv N 0=0 ∧ N 0=H m ∧
        m*iteratedDeriv 2 (fun y => N (y/sqrt m)) 0=K m ∧ K m<0 ∧
        (∀ᶠ w in 𝓝 (0:ℝ), w≠0 → N w<N 0) := by
  intro p q X₀ d
  obtain ⟨X,H,xr,x0,_,h0,xe,he',branch⟩ := physical_inner_height hm he
  let F := fun z : ℝ×ℝ => regularLevel p q z.1 (z.1*X z.1) (X z.1) 1 z.2
  let K := fun m => iteratedDeriv 2 (fun w => F (m,w)) 0
  have sm := sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have se := sin_pos_of_pos_of_lt_pi he.1 (by linarith [he.2,pi_pos])
  have ce := cos_pos_of_mem_Ioo (x:=η) ⟨by linarith [he.1,pi_pos],he.2⟩
  have sep : 0<cos p-cos q := by dsimp [p,q];rw [cos_add,cos_sub];linarith [mul_pos sm se]
  have smooth : ContDiffAt ℝ 3 F (0,0) :=
    regular_level_smooth sep.ne' (contDiffAt_id.mul xr.contDiffAt) xr.contDiffAt contDiffAt_const
  have kr : DifferentiableAt ℝ K 0 := regular_vertical_curvature smooth
  have tz : ContinuousAt (limitCoordinate μ η) 0 := by unfold limitCoordinate;fun_prop
  have z0 : 0<limitCoordinate μ η 0 := by simpa [limitCoordinate] using ce
  have eqn : (fun w => F (0,w)) =ᶠ[𝓝 0] limitingLevel μ η X₀ := by
    filter_upwards [tz.eventually (Ioi_mem_nhds z0)] with w hz
    dsimp only [F];rw [zero_mul,x0]
    exact regular_inner_zero hm he hz _
  obtain ⟨_,jet,neg⟩ := limiting_critical_jet hm he
  have k0 : K 0=d := by
    dsimp only [K];rw [eqn.iteratedDeriv_eq 2]
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using jet.deriv
  have kn : K 0<0 := k0.symm ▸ neg
  refine ⟨X,H,K,xr,x0,h0,k0,xe,he',?_,?_⟩
  · simpa only [k0,sub_zero] using kr.isBigO_sub
  filter_upwards [branch,kr.continuousAt.eventually (Iio_mem_nhds kn),smooth_slices smooth] with m h hk hs
  intro mp
  obtain ⟨_,near,center,crit⟩ := h mp
  let N := fixedTargetLevel p q m (X m)
  have S : (fun w => F (m,w))=N := funext (regular_inner_physical mp p q (X m))
  have nc : deriv N 0=0 := (crit _ near).2 rfl
  refine ⟨nc,center,?_,hk,?_⟩
  · change m*iteratedDeriv 2 (fun y => N (y/sqrt m)) 0=iteratedDeriv 2 (fun w => F (m,w)) 0
    rw [S,displacement_curvature mp]
  · rw [S] at hs
    apply strict_peak hs nc
    simpa only [K,S] using hk

end JacobiConcrete.FirstCaustic
