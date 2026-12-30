import SE2Conjugate.LevelCount
import Mathlib.Analysis.Calculus.DerivativeTest

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real Set
variable (I : Trial)

/-- The sum of the initial and terminal axis angles. -/
def omega := arctan I.z + (arctan I.z-I.θ)

theorem angle_circles (hc : I.C≠0) :
    I.f-I.g=I.B ∧ I.f^2+sin (arctan I.z)^2=I.m ∧
    I.g^2+sin (arctan I.z-I.θ)^2=I.m := by
  have sa : sin (arctan I.z)=I.z/I.h := sin_arctan _
  have sb : sin (arctan I.z-I.θ)=I.D/I.h := by
    rw [sin_sub,sa,show cos (arctan I.z)=1/I.h from cos_arctan _]; unfold D; ring
  simpa only [sa,sb] using I.data_spec hc

private theorem angle_products (a b : ℝ) :
    sin a^2-sin b^2=sin (a-b)*sin (a+b) ∧
    sin a^2+sin b^2=1-cos (a-b)*cos (a+b) := by
  rw [sin_sub,sin_add,cos_sub,cos_add]
  constructor
  · linear_combination sin b^2*sin_sq_add_cos_sq a - sin a^2*sin_sq_add_cos_sq b
  · linear_combination cos a^2*sin_sq_add_cos_sq b + (1-sin b^2)*sin_sq_add_cos_sq a

theorem transverse_sum (hc : I.C≠0) :
    I.B*(I.f+I.g) = -sin I.θ*sin (omega I) := by
  obtain ⟨B,hf,hg⟩ := angle_circles I hc
  have A := (angle_products (arctan I.z) (arctan I.z-I.θ)).1
  rw [sub_sub_cancel] at A
  rw [←B]; unfold omega
  linear_combination hf-hg-A

theorem modulus_closed_form (hc : I.C≠0) :
    4*I.m=I.B^2+2-2*cos I.θ*cos (omega I)+(sin I.θ)^2*(sin (omega I))^2/I.B^2 := by
  obtain ⟨B,hf,hg⟩ := angle_circles I hc
  have A := (angle_products (arctan I.z) (arctan I.z-I.θ)).2
  rw [sub_sub_cancel] at A
  change _=1-cos I.θ*cos (omega I) at A
  have hn : I.B≠0 := div_ne_zero hc I.h_pos.ne'
  have S := transverse_sum I hc
  have sq : (sin I.θ)^2*(sin (omega I))^2/I.B^2=(I.f+I.g)^2 := by
    apply (div_eq_iff (pow_ne_zero 2 hn)).mpr
    linear_combination -(I.B*(I.f+I.g)-sin I.θ*sin (omega I))*S
  rw [sq,←B]
  linear_combination -2*hf-2*hg+2*A

theorem modulus_unit_factor (hc : I.C≠0) :
    4*(I.m-1)*I.B^2 =
    (I.B^2-(1-cos I.θ)*(1-cos (omega I)))*
    (I.B^2-(1+cos I.θ)*(1+cos (omega I))) := by
  have hn : I.B≠0 := div_ne_zero hc I.h_pos.ne'
  have form := modulus_closed_form I hc
  field_simp [hn] at form
  linear_combination form + (sin (omega I))^2*sin_sq_add_cos_sq I.θ +
    (1-(cos I.θ)^2)*sin_sq_add_cos_sq (omega I)

theorem modulus_admissible_window (ha : I.Admissible) :
    (1-cos I.θ)*(1-cos (omega I)) < I.B^2 ∧
    I.B^2 < (1+cos I.θ)*(1+cos (omega I)) := by
  let a := arctan I.z
  let b := a-I.θ
  have H : 0<cos b := by
    have e : cos b=(cos I.θ+I.z*sin I.θ)/I.h := by
      change cos (arctan I.z-I.θ)=_
      rw [cos_sub,show sin (arctan I.z)=I.z/I.h from sin_arctan _,
        show cos (arctan I.z)=1/I.h from cos_arctan _];ring
    rw [e];exact div_pos ha.2.1 I.h_pos
  have ha' : 0<cos a := cos_arctan_pos _
  have E : cos I.θ+cos (omega I)=2*cos a*cos b := by
    change cos I.θ+cos (a+b)=_
    conv_lhs => lhs;rw [show I.θ=a-b by dsimp [b];ring,cos_sub]
    rw [cos_add];ring
  have P : 0<cos I.θ+cos (omega I) := E ▸ (by positivity : 0<2*cos a*cos b)
  have hn : I.B≠0 := div_ne_zero ha.1 I.h_pos.ne'
  have F := modulus_unit_factor I ha.1
  have neg : 4*(I.m-1)*I.B^2<0 := mul_neg_of_neg_of_pos (by linarith [ha.2.2.2.2]) (sq_pos_of_ne_zero hn)
  rw [F,mul_neg_iff] at neg
  rcases neg with h|h <;> constructor <;> linarith

/-- Eliminate both endpoint velocities from a twice-differentiated circle at a stationary modulus. -/
theorem circle_acceleration {s d c m v w q : ℝ} (circle : c^2+s^2=m)
    (rot : d^2+s^2=1) (stationary : 2*c*v = -s*d)
    (second : 2*c*w+2*v^2+(d^2-s^2)/2=q) :
    4*c^3*w=2*c^2*q-c^4-m*(1-m) := by
  subst m
  linear_combination 2*c^2*second - (2*c*v-s*d)*stationary -
    (c^2+s^2)*rot

/-- In the manuscript angle coordinate, q is the common second derivative of the squared modulus. -/
theorem stationary_curvature_identity {c e m u v q : ℝ}
    (hu : 4*c^3*u=2*c^2*q-c^4-m*(1-m))
    (hv : 4*e^3*v=2*e^2*q-e^4-m*(1-m)) (drift : u-v= -(c-e)/4)
    (ne : c-e≠0) :
    2*c^2*e^2*q=m*(1-m)*(c^2+c*e+e^2) := by
  apply mul_left_cancel₀ ne
  linear_combination e^3*hu-c^3*hv-4*c^3*e^3*drift

theorem stationary_curvature_positive {c e m q : ℝ} (hm : m∈Ioo (0:ℝ) 1)
    (ne : c-e≠0) (eq : 2*c^2*e^2*q=m*(1-m)*(c^2+c*e+e^2)) : 0<q := by
  have gram : 0<c^2+c*e+e^2 := by nlinarith [sq_pos_of_ne_zero ne,sq_nonneg (c+e)]
  have pos := mul_pos (mul_pos hm.1 (sub_pos.mpr hm.2)) gram
  by_contra! h
  exact pos.not_ge (eq ▸ mul_nonpos_of_nonneg_of_nonpos (by positivity) h)

open Filter
open scoped Topology

def sine (offset t : ℝ) := sin (t/2-offset)
def cosine (offset t : ℝ) := cos (t/2-offset)
def transverse (t : ℝ) := I.x*cosine 0 t + I.y*sine 0 t
def initial (t : ℝ) := ((transverse I t)^2+(sine I.θ t)^2-(sine 0 t)^2)/(2*transverse I t)
def terminal (t : ℝ) := initial I t-transverse I t
def curve (t : ℝ) := initial I t ^2 + sine 0 t ^2

theorem transverse_at_slope : transverse I (2*arctan I.z)=I.B := by
  simp only [transverse,cosine,sine,show 2*arctan I.z/2=arctan I.z by ring,sub_zero]
  rw [show cos (arctan I.z)=1/I.h from cos_arctan _,show sin (arctan I.z)=I.z/I.h from sin_arctan _]
  unfold Trial.B Trial.C;ring

theorem curve_at_slope (hc : I.C≠0) :
    curve I (2*arctan I.z)=I.m := by
  let t := 2*arctan I.z
  have E : t/2=arctan I.z := by dsimp [t];ring
  have B : transverse I t=I.B := transverse_at_slope I
  obtain ⟨bf,f,g⟩ := angle_circles I hc
  have hn : I.B≠0 := div_ne_zero hc I.h_pos.ne'
  have F : initial I t=I.f := by
    unfold initial;rw [B]
    apply (div_eq_iff (mul_ne_zero (by norm_num) hn)).mpr
    simp only [sine,E,sub_zero];rw [←bf];linear_combination g-f
  change initial I t^2+sine 0 t^2=I.m
  rw [F];simpa [sine,E] using f

private theorem sine_jet (o t : ℝ) :
    HasDerivAt (sine o) (cosine o t/2) t ∧ HasDerivAt (cosine o) (-sine o t/2) t := by
  have D := ((hasDerivAt_id t).div_const 2).sub_const o
  constructor
  · exact D.sin.congr_deriv (by change cos (t/2-o)*(1/2)=_;unfold cosine;ring)
  · exact D.cos.congr_deriv (by change -sin (t/2-o)*(1/2)=_;unfold sine;ring)

private theorem terminal_circle {t : ℝ} (h : transverse I t≠0) :
    curve I t=terminal I t^2+sine I.θ t^2 := by
  unfold curve terminal initial;field_simp [h];ring

/-- Differentiate the circle equation twice. The constant angular speed is one half. -/
private theorem circle_jet {f M : ℝ → ℝ} {o t : ℝ}
    (smooth : ContDiffAt ℝ 2 f t)
    (circle : M =ᶠ[𝓝 t] fun u => f u^2+sine o u^2) :
    deriv M t = 2*f t*deriv f t+sine o t*cosine o t ∧
    deriv (deriv M) t = 2*f t*deriv (deriv f) t+2*(deriv f t)^2+
      (cosine o t^2-sine o t^2)/2 := by
  have E : deriv M =ᶠ[𝓝 t] fun u => 2*f u*deriv f u+sine o u*cosine o u := by
    refine circle.deriv.trans ?_
    filter_upwards [smooth.eventually (by decide)] with u su
    have d := (su.differentiableAt (by norm_num)).hasDerivAt
    have ds := (sine_jet o u).1
    exact ((d.pow 2).add (ds.pow 2)).deriv.trans (by ring)
  refine ⟨E.eq_of_nhds, E.deriv_eq.trans ?_⟩
  have d := (smooth.differentiableAt (by norm_num)).hasDerivAt
  have dd := ((smooth.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  obtain ⟨ds,dc⟩ := sine_jet o t
  exact (((d.const_mul 2).mul dd).add (ds.mul dc)).deriv.trans (by ring)

private theorem transverse_jet (t : ℝ) :
    HasDerivAt (transverse I) ((-I.x*sine 0 t+I.y*cosine 0 t)/2) t ∧
    HasDerivAt (deriv (transverse I)) (-transverse I t/4) t := by
  have E (u : ℝ) : HasDerivAt (transverse I) ((-I.x*sine 0 u+I.y*cosine 0 u)/2) u :=
    (((sine_jet 0 u).2.const_mul I.x).add ((sine_jet 0 u).1.const_mul I.y)).congr_deriv (by ring)
  refine ⟨E t,?_⟩
  rw [show deriv (transverse I)=(fun u => (-I.x*sine 0 u+I.y*cosine 0 u)/2) from funext (fun u => (E u).deriv)]
  exact ((((sine_jet 0 t).1.const_mul (-I.x)).add ((sine_jet 0 t).2.const_mul I.y)).div_const 2).congr_deriv (by unfold transverse;ring)

private theorem initial_smooth {t : ℝ} (h : transverse I t≠0) : ContDiffAt ℝ 2 (initial I) t := by
  unfold initial
  have hn := mul_ne_zero (show (2:ℝ)≠0 by norm_num) h
  unfold transverse sine cosine at *
  fun_prop (disch := assumption)

theorem curve_stationary_identity {t : ℝ} (h : transverse I t≠0)
    (crit : deriv (curve I) t=0) : 
    2*initial I t^2*terminal I t^2*deriv (deriv (curve I)) t =
      curve I t*(1-curve I t)*(initial I t^2+initial I t*terminal I t+terminal I t^2) := by
  have sf := initial_smooth I h
  have sb : ContDiff ℝ 2 (transverse I) := by unfold transverse sine cosine;fun_prop
  have sg : ContDiffAt ℝ 2 (terminal I) t := sf.sub sb.contDiffAt
  have N : ∀ᶠ u in 𝓝 t, transverse I u≠0 := sb.continuous.continuousAt.eventually_ne h
  have EC : curve I =ᶠ[𝓝 t] fun u => terminal I u^2+sine I.θ u^2 := N.mono fun _ hu => terminal_circle I hu
  have fj := circle_jet (o:=0) sf (Filter.EventuallyEq.rfl (f:=curve I))
  have gj := circle_jet sg EC
  have acc {f o} (C : curve I t=f t^2+sine o t^2)
      (D : deriv (curve I) t=2*f t*deriv f t+sine o t*cosine o t)
      (DD : deriv (deriv (curve I)) t=2*f t*deriv (deriv f) t+2*(deriv f t)^2+
        (cosine o t^2-sine o t^2)/2) :=
    circle_acceleration C.symm (show cosine o t^2+sine o t^2=1 from cos_sq_add_sin_sq (t/2-o)) (by linarith only [crit,D]) DD.symm
  have E : deriv (terminal I) =ᶠ[𝓝 t] fun u => deriv (initial I) u-deriv (transverse I) u := by
    filter_upwards [N] with u hu
    exact deriv_sub ((initial_smooth I hu).differentiableAt (by norm_num)) (sb.differentiable (by norm_num) u)
  have ss := ((sf.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have dd := E.deriv_eq.trans (ss.sub (transverse_jet I t).2).deriv
  have diff : initial I t-terminal I t=transverse I t := by unfold terminal;ring
  have nz := diff.trans_ne h
  apply stationary_curvature_identity (acc rfl fj.1 fj.2) (acc EC.eq_of_nhds gj.1 gj.2) _ nz
  rw [diff,dd];ring

theorem curve_stationary_positive {t : ℝ} (h : transverse I t≠0) (hm : curve I t∈Ioo (0:ℝ) 1)
    (crit : deriv (curve I) t=0) : 0<deriv (deriv (curve I)) t := by
  apply stationary_curvature_positive hm (show initial I t-terminal I t≠0 by simpa [terminal] using h)
  exact curve_stationary_identity I h crit

theorem curve_first_identity {t : ℝ} (h : transverse I t≠0) :
    transverse I t*deriv (curve I) t =
      (I.x*sine 0 t-I.y*cosine 0 t)*initial I t*terminal I t+
      initial I t*sine I.θ t*cosine I.θ t-terminal I t*sine 0 t*cosine 0 t := by
  have sf := initial_smooth I h
  have sb : ContDiff ℝ 2 (transverse I) := by unfold transverse sine cosine;fun_prop
  have sg : ContDiffAt ℝ 2 (terminal I) t := sf.sub sb.contDiffAt
  have N : ∀ᶠ u in 𝓝 t, transverse I u≠0 := sb.continuous.continuousAt.eventually_ne h
  have f := (circle_jet (o:=0) sf (Filter.EventuallyEq.rfl (f:=curve I))).1
  have g := (circle_jet sg (N.mono fun _ hu => terminal_circle I hu)).1
  have v : deriv (terminal I) t=deriv (initial I) t-(-I.x*sine 0 t+I.y*cosine 0 t)/2 :=
    (((sf.differentiableAt (by norm_num)).hasDerivAt).sub (transverse_jet I t).1).deriv
  rw [v] at g
  rw [show transverse I t=initial I t-terminal I t by unfold terminal;ring]
  linear_combination initial I t*g-terminal I t*f

theorem curve_strict_minimum {t : ℝ} (h : transverse I t≠0) (hm : curve I t∈Ioo (0:ℝ) 1)
    (crit : deriv (curve I) t=0) :
    ∀ᶠ u in 𝓝 t, u≠t → curve I t<curve I u := by
  have pos := curve_stationary_positive I h hm crit
  have cf := (initial_smooth I h).continuousAt
  have cont : ContinuousAt (curve I) t := cf.pow 2 |>.add ((sine_jet 0 t).1.continuousAt.pow 2)
  have low : ∀ᶠ u in 𝓝 t, curve I t≤curve I u := isLocalMin_of_deriv_deriv_pos pos crit cont
  filter_upwards [low, eventually_eventually_nhds.mpr low, eventually_nhdsWithin_sign_eq_of_deriv_pos pos crit] with u hu neigh signEq
  intro ne
  refine hu.lt_of_ne ?_
  intro eq
  have L : IsLocalMin (curve I) u := neigh.mono (fun _ hv => eq.ge.trans hv)
  rw [L.deriv_eq_zero,sign_zero] at signEq
  exact ne (sub_eq_zero.mp (sign_eq_zero_iff.mp signEq.symm))

theorem curve_excludes_maximum {t : ℝ} (h : transverse I t≠0) (hm : curve I t∈Ioo (0:ℝ) 1) :
    ¬IsLocalMax (curve I) t := by
  intro hi
  have pos := curve_stationary_positive I h hm hi.deriv_eq_zero
  have cf := (initial_smooth I h).continuousAt
  have cont : ContinuousAt (curve I) t := cf.pow 2 |>.add ((sine_jet 0 t).1.continuousAt.pow 2)
  have lo := isLocalMin_of_deriv_deriv_pos pos hi.deriv_eq_zero cont
  have E : curve I =ᶠ[𝓝 t] fun _ => curve I t :=
    (show ∀ᶠ u in 𝓝 t, curve I u≤curve I t from hi).and
    (show ∀ᶠ u in 𝓝 t, curve I t≤curve I u from lo) |>.mono (fun _ hu => le_antisymm hu.1 hu.2)
  have flat := E.deriv.deriv_eq
  simp at flat
  linarith

theorem component_modulus_bound (z : ℝ) : Count.ModulusBound I z := by
  intro a ha b hb d hd
  let T (u : ℝ) := 2*arctan u
  have M : StrictMono T := fun _ _ h => mul_lt_mul_of_pos_left (arctan_strictMono h) (by norm_num)
  have C : Continuous T := continuous_const.mul continuous_arctan
  have ab := hd.1.trans hd.2
  have img := C.continuousOn.image_Icc_of_monotoneOn ab (M.monotone.monotoneOn _)
  have segment := (isPreconnected_iff_ordConnected.mp (isPreconnected_connectedComponentIn (F:=I.slopeDomain) (x:=z))).out ha hb
  have adm {u} (hu : u∈Icc a b) : ({I with z:=u}).Admissible := connectedComponentIn_subset I.slopeDomain z (segment hu)
  have E {u} (hu : u∈Icc a b) : curve I (T u)=Count.modulus I u := curve_at_slope ({I with z:=u}) (adm hu).1
  have regular {v} (hv : v∈Icc (T a) (T b)) : transverse I v≠0 ∧ curve I v∈Ioo (0:ℝ) 1 := by
    rw [←img] at hv
    obtain ⟨u,hu,rfl⟩ := hv
    rw [E hu]
    refine ⟨?_,(adm hu).2.2.2⟩
    exact (transverse_at_slope ({I with z:=u})).trans_ne (div_ne_zero (adm hu).1 (Trial.h_pos _).ne')
  have cont : ContinuousOn (curve I) (Icc (T a) (T b)) := fun v hv =>
    (((initial_smooth I (regular hv).1).continuousAt.pow 2).add ((sine_jet 0 v).1.continuousAt.pow 2)).continuousWithinAt
  obtain ⟨v,hv,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (M.monotone ab)) cont
  have ends : v=T a ∨ v=T b := by
    by_contra! h
    exact curve_excludes_maximum I (regular hv).1 (regular hv).2
      (top.isLocalMax (Icc_mem_nhds (lt_of_le_of_ne hv.1 h.1.symm) (lt_of_le_of_ne hv.2 h.2)))
  have cap := top (show T d∈Icc (T a) (T b) from ⟨M.monotone hd.1,M.monotone hd.2⟩)
  rw [←E hd,←E (left_mem_Icc.mpr ab),←E (right_mem_Icc.mpr ab)]
  rcases ends with rfl|rfl
  · exact cap.trans (le_max_left _ _)
  · exact cap.trans (le_max_right _ _)

theorem chart_threshold_count {z ℓ : ℝ} (one : 1≤ℓ) (mt : Count.MinimumTest I z)
    (head : 0 < |I.θ|) (bound : |I.θ|<π) (seam : I.x*cos (I.θ/2)+I.y*sin (I.θ/2)≠0)
    (hz : z∈I.slopeDomain) : (Count.roots I z ℓ).encard =
      if ℓ<Count.height I z then 2 else if ℓ=Count.height I z then 1 else 0 :=
  Count.threshold_count I one (component_modulus_bound I z) mt head bound seam hz

end SE2Inverse.Trial.Chart
