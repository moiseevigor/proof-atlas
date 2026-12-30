import SE2Conjugate.BoundaryResidual
import SE2Conjugate.TailQuadrature
import SE2Conjugate.PhysicalMultiplicity

noncomputable section
namespace SE2Inverse.Boundary
open Real Set Filter JacobiConcrete JacobiConcrete.Seam
open scoped Topology ContDiff

/-- Integrating the triangle inequality for the elliptic speed gives a
uniform bound for the complete second integral near the separatrix. -/
theorem second_integral_error {m : ℝ} (hm : m∈Ioo 0 1) :
    0 ≤ Floquet.E (sqrt m)-1 ∧ Floquet.E (sqrt m)-1 ≤ sqrt (1-m) := by
  let k := sqrt m
  have hk : k ∈ Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr hm.1,by simpa [k] using sqrt_lt_sqrt hm.1.le hm.2⟩
  have c := sqrt_nonneg (1-m)
  have ss := sq_sqrt (sub_nonneg.mpr hm.2.le)
  have cmp (t : ℝ) (ht : t∈Icc 0 (π/2)) :
      speed k t ≤ cos t+sqrt (1-m)*sin t := by
    have sc := sin_nonneg_of_mem_Icc (show t∈Icc 0 π from ⟨ht.1,by linarith [ht.2,pi_pos]⟩)
    have cc := cos_nonneg_of_mem_Icc (show t∈Icc (-(π/2)) (π/2) from ⟨by linarith [ht.1,pi_pos],ht.2⟩)
    have sq : (speed k t)^2=cos t^2+(sqrt (1-m)*sin t)^2 := by
      rw [speed,sq_sqrt (radicand_pos k hk.1 hk.2 t).le,mul_pow,ss,show k^2=m from sq_sqrt hm.1.le]
      linarith [sin_sq_add_cos_sq t]
    nlinarith [mul_nonneg cc (mul_nonneg c sc),add_nonneg cc (mul_nonneg c sc)]
  have h := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (by positivity : 0≤π/2)
    ((speed_continuous k).intervalIntegrable _ _)
    ((continuous_cos.add (continuous_const.mul continuous_sin)).intervalIntegrable _ _) cmp
  change (∫ t in (0:ℝ)..π/2, speed k t) ≤ ∫ t in (0:ℝ)..π/2, cos t+sqrt (1-m)*sin t at h
  rw [intervalIntegral.integral_add (f:=cos) (g:=fun t => sqrt (1-m)*sin t) (continuous_cos.intervalIntegrable _ _) ((continuous_const.mul continuous_sin).intervalIntegrable _ _)] at h
  simp [intervalIntegral.integral_const_mul] at h
  exact ⟨sub_nonneg.mpr (completeSecond_ge_one hk),by change secondIntegral k (π/2)-1≤_;unfold secondIntegral;linarith⟩

def driftRemainder (m : ℝ) := cellDrift m+2*log (1-m)

/-- Removing the leading logarithm leaves a bounded monotone remainder.
The variation from m to n is at most four times the drop in √(1−m). -/
theorem drift_remainder_variation {m n : ℝ} (hm : m∈Ioo 0 1) (hn : n∈Ioo 0 1) (order : m≤n) :
    0≤driftRemainder n-driftRemainder m ∧
    driftRemainder n-driftRemainder m ≤ 4*(sqrt (1-m)-sqrt (1-n)) := by
  have rate (x : ℝ) (hx : x∈Ioo 0 1) :
      HasDerivAt driftRemainder (2*(Floquet.E (sqrt x)-1)/(1-x)) x := by
    have L := (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).log (sub_pos.mpr hx.2).ne').const_mul 2
    apply ((drift_derivative hx).add L).congr_deriv
    simp only [Pi.sub_apply,zero_sub];ring
  have lo : MonotoneOn driftRemainder (Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · exact fun x hx => (rate x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (rate x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have h := interior_subset hx
      rw [(rate x h).deriv]
      exact div_nonneg (mul_nonneg (by norm_num) (second_integral_error h).1) (sub_nonneg.mpr h.2.le)
  let F := fun x => driftRemainder x+4*sqrt (1-x)
  have top (x : ℝ) (hx : x∈Ioo 0 1) :
      HasDerivAt F (2*(Floquet.E (sqrt x)-1)/(1-x)-2/sqrt (1-x)) x := by
    have dx := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).sqrt (sub_pos.mpr hx.2).ne'
    apply ((rate x hx).add (dx.const_mul 4)).congr_deriv
    simp only [Pi.sub_apply,zero_sub];ring
  have anti : AntitoneOn F (Ioo 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    · exact fun x hx => (top x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (top x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have h := interior_subset hx
      rw [(top x h).deriv]
      have hp := sub_pos.mpr h.2
      have H := (second_integral_error h).2
      have eq : 2/sqrt (1-x)=2*sqrt (1-x)/(1-x) := by
        field_simp [hp.ne',(sqrt_pos.mpr hp).ne'];nlinarith [sq_sqrt hp.le]
      rw [eq,←sub_div];exact div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
  exact ⟨sub_nonneg.mpr (lo hm hn order),by linarith [show F n≤F m from anti hm hn order]⟩

theorem drift_remainder_bound {m : ℝ} (hm : m∈Ioo 0 1) :
    |driftRemainder m| ≤ |driftRemainder (1/2)|+4 := by
  have half : (1/2:ℝ)∈Ioo 0 1 := by constructor <;> norm_num
  have root (x : ℝ) (hx : x∈Ioo 0 1) : sqrt (1-x)≤1 := by
    nlinarith [sq_sqrt (sub_nonneg.mpr hx.2.le),hx.1,sqrt_nonneg (1-x)]
  rcases le_total m (1/2) with h|h
  · obtain ⟨lo,hi⟩ := drift_remainder_variation hm half h
    exact abs_le.mpr ⟨by linarith [root m hm,sqrt_nonneg (1-(1/2:ℝ)),neg_abs_le (driftRemainder (1/2))],
      by linarith [le_abs_self (driftRemainder (1/2))]⟩
  · obtain ⟨lo,hi⟩ := drift_remainder_variation half hm h
    exact abs_le.mpr ⟨by linarith [neg_abs_le (driftRemainder (1/2))],
      by linarith [root _ half,sqrt_nonneg (1-m),le_abs_self (driftRemainder (1/2))]⟩

private theorem log_cosh_bounds (z : ℝ) : |z|-log 2 ≤ log (cosh z) ∧ log (cosh z) ≤ |z| := by
  have e : exp (-|z|) ≤ exp |z| := exp_le_exp.mpr (by linarith [abs_nonneg z])
  have bounds : exp |z|/2 ≤ cosh z ∧ cosh z ≤ exp |z| := by
    rw [←cosh_abs z,cosh_eq];constructor <;> linarith [exp_pos (-|z|)]
  have l := log_le_log (by positivity) bounds.1
  have h := log_le_log (cosh_pos _) bounds.2
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at l
  exact ⟨l,by simpa using h⟩

/-- At fixed radius and angle the short quadrature, displacement, and
logarithm of the chart parameter extend boundedly to both ends w=±1. -/
theorem boundary_compact_data {R α : ℝ} (large : 2<R) (ang : 0<cos α) :
    ∃ C : ℝ, ∀ w∈Ioo (-1:ℝ) 1,
      let I := boundaryTrial R α (boundarySlope R α w)
      let J := sqrt (R^2+2*R*w+1)
      let d := cos α^2/(cos α^2+(sin α+J)^2)
      |I.A-shortIntegral (I.z/I.h) I.m|+|log d|≤C := by
  let J := fun w => sqrt (R^2+2*R*w+1)
  let D := fun w => sqrt (cos α^2+(sin α+J w)^2)
  let d := fun w => cos α^2/(D w)^2
  let s := fun w => (1+sin α*J w)/D w
  let m := fun w => 1-d w*(1-w^2)
  let A := fun w => R*(sin α+J w)/D w
  have jcont : Continuous J := by dsimp [J];fun_prop
  have dcont : Continuous D := by dsimp [D];fun_prop
  have pos (w : ℝ) : 0<D w := sqrt_pos.mpr (by nlinarith [sq_pos_of_pos ang,sq_nonneg (sin α+J w)])
  have cp : Continuous d := continuous_const.div (dcont.pow 2) (fun w => (sq_pos_of_pos (pos w)).ne')
  have cs : Continuous s := (continuous_const.add (continuous_const.mul jcont)).div dcont (fun w => (pos w).ne')
  have cm : Continuous m := by dsimp [m];fun_prop
  have ca : Continuous A := (continuous_const.mul (continuous_const.add jcont)).div dcont (fun w => (pos w).ne')
  have hd (w : ℝ) : (D w)^2=cos α^2+(sin α+J w)^2 := sq_sqrt (by positivity)
  have cq : ContinuousOn (fun w => shortIntegral (s w) (m w)) (Icc (-1) 1) := by
    intro w hw
    have r := mul_pos (show 0<R by linarith) (show 0<R-2 by linarith)
    have rad : 0<R^2+2*R*w+1 := by nlinarith [mul_nonneg (show 0≤R by linarith) (show 0≤w+1 by linarith [hw.1])]
    have hj : (J w)^2=R^2+2*R*w+1 := sq_sqrt rad.le
    have circle := sin_sq_add_cos_sq α
    have ident : m w-(s w)^2=(cos α*(R+w)/D w)^2 := by
      dsimp only [m,s,d]
      field_simp [(pos w).ne'];rw [hd]
      linear_combination (norm := ring) (1-(J w)^2)*circle+(cos α)^2*hj
    have gap : (s w)^2<m w := by
      have := sq_pos_of_pos (div_pos (mul_pos ang (show 0<R+w by linarith [hw.1])) (pos w))
      linarith
    have ml : m w≤1 := by
      have p : 0≤d w := div_nonneg (sq_nonneg _) (sq_nonneg _)
      dsimp only [m]
      nlinarith [mul_nonneg p (show 0≤1-w^2 by nlinarith [mul_nonneg (show 0≤w+1 by linarith [hw.1]) (sub_nonneg.mpr hw.2)])]
    exact ((short_joint_derivative (gap.trans_le ml) gap).continuousAt.comp
      (f:=fun w => (m w,s w)) (cm.continuousAt.prodMk cs.continuousAt)).continuousWithinAt
  have cl : Continuous (fun w => log (d w)) := cp.log (fun w => (div_pos (sq_pos_of_pos ang) (sq_pos_of_pos (pos w))).ne')
  obtain ⟨v,_,bound⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (-1:ℝ)≤1))
    ((ca.continuousOn.sub cq).abs.add cl.continuousOn.abs)
  refine ⟨|A v-shortIntegral (s v) (m v)|+|log (d v)|,fun w hw => ?_⟩
  have b := bound (Ioo_subset_Icc_self hw)
  change |A w-shortIntegral (s w) (m w)|+|log (d w)|≤_ at b
  obtain ⟨_,A',s',_,_,_,_,_,m'⟩ := boundary_endpoint_data large ang hw
  change _=A w at A'
  change _=s w at s'
  change _=m w at m'
  change |_ - shortIntegral _ _|+|log (cos α^2/(cos α^2+(sin α+J w)^2))|≤_
  rw [A',s',m',←hd w];exact b

def boundaryScale (R α w : ℝ) :=
  cos α^2/(cos α^2+(sin α+sqrt (R^2+2*R*w+1))^2)

def boundaryP (R α z : ℝ) :=
  let I := boundaryTrial R α (boundarySlope R α (tanh z))
  I.A-shortIntegral (I.z/I.h) I.m+boundaryG (boundaryScale R α (tanh z)) z

def boundaryL (R α z : ℝ) := cellDrift (boundaryTrial R α (boundarySlope R α (tanh z))).m

/-- At fixed radius the errors in P=z+O(1) and L=4|z|+O(1) are
bounded on the entire real chart. -/
theorem boundary_tail_bounds {R α : ℝ} (large : 2<R) (ang : 0<cos α) :
    ∃ C : ℝ, ∀ z, |boundaryP R α z-z|≤C ∧ abs (boundaryL R α z-4*|z|)≤C := by
  obtain ⟨B,hB⟩ := boundary_compact_data large ang
  refine ⟨2*|B|+1/(R-2)^2+|driftRemainder (1/2)|+4+4*log 2,fun z => ?_⟩
  let w := tanh z
  let d := boundaryScale R α w
  let I := boundaryTrial R α (boundarySlope R α w)
  have hw : w∈Ioo (-1) 1 := ⟨neg_one_lt_tanh _,tanh_lt_one _⟩
  have ad : I.Admissible := (boundary_coordinate_bijection large ang).mapsTo hw
  have data := hB w hw
  change |I.A-shortIntegral (I.z/I.h) I.m|+|log d|≤B at data
  have err := chart_integral_error (α:=α) large z
  change |boundaryG d z-z|≤1/(R-2)^2 at err
  have sc := (boundary_endpoint_data large ang hw).2.2.2.2.2.2.2.2
  simp only [sq_sqrt (by positivity : 0≤cos α^2+(sin α+sqrt (R^2+2*R*w+1))^2)] at sc
  change I.m=1-d*(1-w^2) at sc
  have dz : 0<d := div_pos (sq_pos_of_pos ang) (by nlinarith [sq_pos_of_pos ang,sq_nonneg (sin α+sqrt (R^2+2*R*w+1))])
  have cz := cosh_pos z
  have diff : 1-I.m=d/(cosh z)^2 := by
    rw [sc,show w=tanh z from rfl,tanh_eq_sinh_div_cosh];field_simp [cz.ne']
    linear_combination d*(cosh_sq_sub_sinh_sq z)
  have logeq := congrArg log diff
  rw [log_div dz.ne' (sq_pos_of_pos cz).ne',log_pow] at logeq
  norm_num at logeq
  have rem := drift_remainder_bound ad.2.2.2
  have hp := abs_add_le (I.A-shortIntegral (I.z/I.h) I.m) (boundaryG d z-z)
  have cl := log_cosh_bounds z
  have logpos : 0≤log 2 := log_nonneg (by norm_num)
  have ep : 0≤1/(R-2)^2 := by positivity
  have rest : driftRemainder I.m=boundaryL R α z+2*log (1-I.m) := rfl
  change |driftRemainder I.m|≤_ at rem
  constructor
  · change |I.A-shortIntegral (I.z/I.h) I.m+boundaryG d z-z|≤_
    rw [add_sub_assoc]
    linarith [le_abs_self B,abs_nonneg (log d),abs_nonneg (driftRemainder (1/2)),abs_nonneg B]
  · have lu := le_abs_self (log d)
    have ll := neg_abs_le (log d)
    rcases abs_le.mp rem with ⟨rlo,rhi⟩
    rw [rest,logeq] at rlo rhi
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self B,abs_nonneg (I.A-shortIntegral (I.z/I.h) I.m),cl.1,cl.2]

private theorem bounded_over_radius {f : ℝ → ℝ} {C : ℝ} (b : ∀ t, |f t|≤C) :
    Tendsto (fun t => f t/t) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a:=fun t : ℝ => C*t⁻¹)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [Real.norm_eq_abs,abs_div,abs_of_pos ht,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (b t) (inv_nonneg.mpr ht.le)
  · simpa using (tendsto_inv_atTop_zero.const_mul C)

/-- Both endpoint limits hold throughout the chart, without a
large-radius threshold beyond R>2. -/
theorem boundary_endpoint_limits {R α : ℝ} (large : 2<R) (ang : 0<cos α) :
    Tendsto (explicitBoundaryLevel R α) atBot (𝓝 (-(1/2):ℝ)) ∧
    Tendsto (explicitBoundaryLevel R α) atTop (𝓝 0) := by
  obtain ⟨C,B⟩ := boundary_tail_bounds large ang
  have side (e : ℝ) (sg : |e|=1) :
      Tendsto (fun x => explicitBoundaryLevel R α (e*x)) atTop (𝓝 (e/4-1/4)) := by
    let P := fun t => boundaryP R α (e*t)
    let L := fun t => boundaryL R α (e*t)
    have a := bounded_over_radius (f:=fun t => P t-e*t) (fun t => (B (e*t)).1)
    have b := bounded_over_radius (f:=fun t => L t-4*|e*t|) (fun t => (B (e*t)).2)
    have hP : Tendsto (fun t => P t/t) atTop (𝓝 e) := by
      apply (show Tendsto (fun t => (P t-e*t)/t+e) atTop (𝓝 e) by simpa using a.add_const e).congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht;field_simp [ht.ne'];ring
    have hL : Tendsto (fun t => L t/t) atTop (𝓝 4) := by
      apply (show Tendsto (fun t => (L t-4*|e*t|)/t+4) atTop (𝓝 4) by simpa using b.add_const 4).congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      rw [abs_mul,sg,one_mul,abs_of_pos ht];field_simp [ht.ne'];ring
    apply ((hP.div hL (by norm_num)).sub_const (1/4)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    change (P t/t)/(L t/t)-1/4=P t/L t-1/4
    rw [div_div_div_cancel_right₀ ht.ne']
  constructor
  · have H := (side (-1) (by norm_num)).comp tendsto_neg_atBot_atTop
    convert H using 1 <;> simp [Function.comp_def];norm_num
  · simpa using side 1 (by norm_num)

set_option maxHeartbeats 900000 in
/-- Uniform in the chart coordinate, for fixed angle and large radius:
the longitudinal numerator exceeds z+R/2−C and the denominator differs
from 4|z| by at most a logarithmic cost in R. -/
theorem boundary_large_radius_bounds {α : ℝ} (ang : 0<cos α) :
    ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ z,
      R/2-C ≤ boundaryP R α z-z ∧
      -C ≤ boundaryL R α z-4*|z| ∧ boundaryL R α z-4*|z| ≤ C+4*log (R+3) := by
  let c := cos α
  let S := sqrt (1-(c/4)^2)
  have cone : c≤1 := cos_le_one _
  have ss : S^2=1-(c/4)^2 := sq_sqrt (by nlinarith [mul_nonneg (show 0≤1-c by linarith) (show 0≤1+c by linarith : 0≤1+c)])
  have sl : S^2<1 := by rw [ss];nlinarith [sq_pos_of_pos (show 0<c/4 by dsimp [c];linarith)]
  let mc := (1+S^2)/2
  obtain ⟨Q,hQ,quad⟩ := short_uniform_strip (S:=S) (mc:=mc) (sqrt_nonneg _) (by dsimp [mc];linarith) (by dsimp [mc];linarith)
  let C := Q+1+|driftRemainder (1/2)|+4+4*|log c|+4*log 2
  refine ⟨C,?_⟩
  filter_upwards [eventually_gt_atTop (4+8/c)] with R large
  have inv : 0<8/c := div_pos (by norm_num) ang
  have rr : 4<R := by linarith
  have h2 : 2<R := by linarith
  intro z
  let w := tanh z
  let J := sqrt (R^2+2*R*w+1)
  let D := sqrt (c^2+(sin α+J)^2)
  let d := c^2/D^2
  let I := boundaryTrial R α (boundarySlope R α w)
  have hw : w∈Ioo (-1) 1 := ⟨neg_one_lt_tanh _,tanh_lt_one _⟩
  have Jsq : J^2=R^2+2*R*w+1 := sq_sqrt (by nlinarith [mul_pos (show 0<R by linarith) (show 0<w+1 by linarith [hw.1]),sq_nonneg (R-1)])
  have jbound : R-1≤J ∧ J≤R+1 := by
    constructor <;> nlinarith [show 0≤J from sqrt_nonneg _,mul_nonneg (show 0≤R by linarith) (show 0≤1+w by linarith [hw.1]),mul_nonneg (show 0≤R by linarith) (show 0≤1-w by linarith [hw.2])]
  let a := sin α+J
  have ab : R-2≤a ∧ a≤R+2 := by dsimp [a];constructor <;> linarith [jbound.1,jbound.2,neg_one_le_sin α,sin_le_one α]
  have dp : 0<D := sqrt_pos.mpr (by nlinarith [sq_pos_of_pos ang,sq_nonneg (sin α+J)])
  have dsq : D^2=c^2+a^2 := sq_sqrt (by positivity)
  have db : a≤D ∧ D≤a+1 := by
    constructor <;> nlinarith [sq_nonneg c,ab.1,mul_nonneg (show 0≤1-c by linarith) (show 0≤1+c by dsimp [c];linarith)]
  have ds : 0<d := div_pos (sq_pos_of_pos ang) (sq_pos_of_pos dp)
  have dsmall : d ≤ (c/4)^2/2 := by
    apply (div_le_iff₀ (sq_pos_of_pos dp)).mpr
    have eight : 8<c*D := by have := (div_lt_iff₀ ang).mp (show 8/c<D by linarith [ab.1,db.1]);linarith
    have D8 : 8<D := by nlinarith [mul_le_mul_of_nonneg_right cone dp.le]
    have dd : 32≤D^2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr dd)]
  have dOne : d≤1 := by apply (div_le_iff₀ (sq_pos_of_pos dp)).mpr;nlinarith [sq_nonneg a]
  have ad : I.Admissible := (boundary_coordinate_bijection h2 ang).mapsTo hw
  obtain ⟨_,al,_,ca,_,_,_,_,md⟩ := boundary_endpoint_data h2 ang hw
  change I.A=R*a/D at al
  change 1/I.h=c*J/D at ca
  change I.m=1-d*(1-w^2) at md
  have half : R/2≤I.A := by rw [al];apply (le_div_iff₀ dp).mpr;nlinarith [mul_nonneg (show 0≤R by linarith) (show 0≤2*a-D by linarith [db.2,ab.1])]
  have cosLo : c/4≤1/I.h := by
    rw [ca];apply (le_div_iff₀ dp).mpr
    nlinarith [mul_nonneg ang.le (show 0≤4*J-D by linarith [jbound.1,ab.2,db.2])]
  have id : (I.z/I.h)^2+(1/I.h)^2=1 := by
    have hh : I.h^2=1+I.z^2 := sq_sqrt (by positivity)
    rw [div_pow,div_pow,one_pow,←add_div,add_comm,←hh,div_self (sq_pos_of_pos I.h_pos).ne']
  have arg : I.z/I.h∈Icc (-S) S := by
    apply abs_le.mp
    apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
    rw [sq_abs,ss]
    nlinarith [sq_le_sq' (show -(1/I.h)≤c/4 by linarith [one_div_pos.mpr I.h_pos,show 0<c from ang]) cosLo]
  have mdom : I.m∈Icc mc 1 := by
    refine ⟨?_,ad.2.2.2.2.le⟩
    dsimp [mc];rw [md,ss];nlinarith [mul_nonneg ds.le (sq_nonneg w)]
  have qb := (quad I.m mdom (I.z/I.h) arg).1
  have gs := boundary_integral_error ⟨ds.le,dOne⟩ z
  have scale : boundaryScale R α w=d := by change c^2/(c^2+a^2)=c^2/D^2;rw [dsq]
  have rem := abs_le.mp (drift_remainder_bound ad.2.2.2)
  have se : 1-I.m=d/(cosh z)^2 := by
    rw [md,show w=tanh z from rfl,tanh_eq_sinh_div_cosh];field_simp [(cosh_pos z).ne'];linear_combination d*(cosh_sq_sub_sinh_sq z)
  have llog : log d=2*log c-2*log D := by rw [show d=c^2/D^2 from rfl,log_div (sq_pos_of_pos ang).ne' (sq_pos_of_pos dp).ne',log_pow,log_pow];norm_num [c]
  have leq : driftRemainder I.m=boundaryL R α z+2*(log d-2*log (cosh z)) := by
    unfold driftRemainder;rw [se,log_div ds.ne' (sq_pos_of_pos (cosh_pos z)).ne',log_pow];rfl
  have cl := log_cosh_bounds z
  have lD := log_le_log dp (show D≤R+3 by linarith [ab.2,db.2])
  have lzero := log_nonpos ds.le dOne
  have ltwo := log_nonneg (by norm_num : (1:ℝ)≤2)
  rcases rem with ⟨l,u⟩
  rw [leq] at l u
  dsimp only [C]
  refine ⟨?_,?_,?_⟩
  · change _ ≤ I.A-shortIntegral (I.z/I.h) I.m+boundaryG (boundaryScale R α w) z-z
    rw [scale]
    linarith [(abs_le.mp gs).1,le_abs_self (shortIntegral (I.z/I.h) I.m),abs_nonneg (driftRemainder (1/2)),abs_nonneg (log c)]
  · linarith [cl.1,abs_nonneg (log c)]
  · linarith [cl.2,neg_abs_le (log c)]

/-- For sufficiently large radius each tail stays strictly above its
limiting height. In fact the sign holds on each entire half-line. -/
theorem boundary_approach_from_above {α : ℝ} (ang : 0<cos α) :
    ∀ᶠ R : ℝ in atTop, ∀ z, (z≤0 → -(1/2:ℝ)<explicitBoundaryLevel R α z) ∧
      (0≤z → 0<explicitBoundaryLevel R α z) := by
  obtain ⟨C,B⟩ := boundary_large_radius_bounds ang
  filter_upwards [B,eventually_gt_atTop (2:ℝ),eventually_gt_atTop (5*C+4*log 4+4),
    eventually_gt_atTop (3*C)] with R h Rpos big larger
  intro z
  let I := boundaryTrial R α (boundarySlope R α (tanh z))
  have ad : I.Admissible := (boundary_coordinate_bijection Rpos ang).mapsTo
    (show tanh z∈Ioo (-1) 1 from ⟨neg_one_lt_tanh _,tanh_lt_one _⟩)
  have L := I.residual_range ad
  have lp : 0<boundaryL R α z := L.1.trans L.2
  obtain ⟨p,l,u⟩ := h z
  have cmp := log_le_sub_one_of_pos (show 0<(R+3)/4 by linarith)
  rw [log_div (by linarith : R+3≠0) (by norm_num)] at cmp
  change (z≤0 → - (1/2:ℝ)<boundaryP R α z/boundaryL R α z-1/4) ∧
    (0≤z → 0<boundaryP R α z/boundaryL R α z-1/4)
  constructor
  · intro hz
    rw [abs_of_nonpos hz] at l
    have H : -(1/4:ℝ)<boundaryP R α z/boundaryL R α z := (lt_div_iff₀ lp).mpr (by linarith)
    linarith
  · intro hz
    rw [abs_of_nonneg hz] at u
    have H : (1/4:ℝ)<boundaryP R α z/boundaryL R α z := (lt_div_iff₀ lp).mpr (by linarith)
    linarith

theorem boundary_positive_maximum {α : ℝ} (angle : α∈Ioo (-(π/2)) (π/2)) :
    ∀ᶠ R : ℝ in atTop, ∃ a : ℝ, 0<explicitBoundaryLevel R α a ∧
      ∀ z, explicitBoundaryLevel R α z ≤ explicitBoundaryLevel R α a := by
  have c := cos_pos_of_mem_Ioo angle
  filter_upwards [boundary_approach_from_above c,eventually_gt_atTop (2:ℝ)] with R above large
  let N := explicitBoundaryLevel R α
  have positive : 0<N 0 := (above 0).2 le_rfl
  obtain ⟨left,right⟩ := boundary_endpoint_limits large c
  obtain ⟨l,hl⟩ := eventually_atBot.mp (left.eventually_lt_const (show -(1/2:ℝ)<N 0 by linarith))
  obtain ⟨r,hr⟩ := eventually_atTop.mp (right.eventually_lt_const positive)
  have zero : (0:ℝ)∈Icc (min l 0) (max r 0) := ⟨min_le_right ..,le_max_right ..⟩
  obtain ⟨a,_,maximal⟩ := isCompact_Icc.exists_isMaxOn ⟨0,zero⟩ (continuous_boundary_level large angle).continuousOn
  have peak : N 0 ≤ N a := maximal zero
  refine ⟨a,positive.trans_le peak,fun z => ?_⟩
  rcases lt_or_ge z (min l 0) with h|h
  · exact (hl z (h.le.trans (min_le_left ..))).le.trans peak
  rcases lt_or_ge (max r 0) z with g|g
  · exact (hr z ((le_max_left ..).trans g.le)).le.trans peak
  exact maximal ⟨h,g⟩

theorem smooth_boundary_level {R α : ℝ} (large : 2<R) (angle : α∈Ioo (-(π/2)) (π/2)) :
    ContDiff ℝ ∞ (explicitBoundaryLevel R α) := by
  let T := fun z => boundaryTrial R α (boundarySlope R α (tanh z))
  have eq : explicitBoundaryLevel R α=(fun z => (T z).slopeLevel (T z).z) :=
    funext fun z => (boundary_level_identity large angle z).symm
  rw [eq,contDiff_iff_contDiffAt]
  intro z
  have ad : (T z).Admissible := (boundary_real_chart large (cos_pos_of_mem_Ioo angle)).mapsTo (mem_univ z)
  have r : 0<R := by linarith
  have hp : 0<R^2+2*R*tanh z+1 := by nlinarith [mul_pos r (show 0<1+tanh z by linarith [neg_one_lt_tanh z]),sq_nonneg (R-1)]
  apply Trial.level_chart_regularity ad contDiffAt_const contDiffAt_const contDiffAt_const
  · change ContDiffAt ℝ ∞ (fun z => boundarySlope R α (tanh z)) z
    have th : ContDiffAt ℝ ∞ tanh z := by
      rw [show tanh=(fun z => sinh z/cosh z) from funext tanh_eq_sinh_div_cosh]
      fun_prop (disch := exact (cosh_pos z).ne')
    dsimp only [boundarySlope]
    fun_prop (disch := first | exact hp.ne' | exact (sqrt_pos.mpr hp).ne')
  · intro a;exact incomplete_integrals_smooth ((T z).modulus_mem ad)

private theorem branches_from_peak {f : ℝ → ℝ} {a : ℝ} (cont : Continuous f)
    (peak : ∀ z, f z≤f a) (crit : ∀ z, deriv f z=0 → z=a) :
    StrictMonoOn f (Iic a) ∧ StrictAntiOn f (Ici a) := by
  have inj {l r : ℝ} (ex : a∉Ioo l r) : InjOn f (Icc l r) := by
    intro x hx y hy eq
    by_contra diff
    wlog lt : x<y generalizing x y
    · exact this hy hx eq.symm (Ne.symm diff) (lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm diff))
    obtain ⟨z,hz,d⟩ := exists_deriv_eq_zero lt cont.continuousOn eq
    exact ex (crit z d ▸ ⟨hx.1.trans_lt hz.1,hz.2.trans_le hy.2⟩)
  constructor
  · intro x hx y hy h
    have mono := cont.continuousOn.strictMonoOn_of_injOn_Icc (show x≤a from hx) (peak x) (inj (by simp))
    exact mono ⟨le_rfl,hx⟩ ⟨h.le,hy⟩ h
  · intro x hx y hy h
    have anti := cont.continuousOn.strictAntiOn_of_injOn_Icc (show a≤y from hy) (peak y) (inj (by simp))
    exact anti ⟨hx,h.le⟩ ⟨hy,le_rfl⟩ h

/-- For sufficiently large radius the remaining scalar counting condition
is uniqueness of a critical point. Its existence and both endpoint limits
are proved for the explicit physical level. -/
theorem boundary_count_from_stationarity {α : ℝ} (angle : α∈Ioo (-(π/2)) (π/2)) :
    ∀ᶠ R : ℝ in atTop, let N := explicitBoundaryLevel R α
      ∃ a : ℝ, 0<N a ∧ (∀ z, N z≤N a) ∧ deriv N a=0 ∧
        ((∀ z, deriv N z=0 → z=a) →
          (boundarySources R α).encard=((2*⌊N a⌋₊+1-(if (⌊N a⌋₊:ℝ)=N a then 1 else 0):ℕ):ℕ∞)) := by
  filter_upwards [boundary_positive_maximum angle,eventually_gt_atTop (2:ℝ)] with R H large
  obtain ⟨a,pos,peak⟩ := H
  have loc : IsLocalMax (explicitBoundaryLevel R α) a := Eventually.of_forall peak
  refine ⟨a,pos,peak,loc.deriv_eq_zero,fun crit => ?_⟩
  have S := branches_from_peak (continuous_boundary_level large angle) peak crit
  have L := boundary_endpoint_limits large (cos_pos_of_mem_Ioo angle)
  exact boundary_sources_from_peak large angle S.1 S.2 L.1 L.2 pos

end SE2Inverse.Boundary
