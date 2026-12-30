import SE2Conjugate.BoundarySlopeChart
import SE2Conjugate.BoundaryLevelCount
import SE2Conjugate.TailResidual

noncomputable section
namespace SE2Inverse.Boundary
open Real Set JacobiConcrete JacobiConcrete.Seam

/-- At fixed modulus k, the terminal amplitude is measured from the
negative sine axis. This choice also includes zero terminal cosine. -/
def terminalLift (k z : ℝ) :=
  π+π/2-arcsin (sqrt (1-k^2)*sinh z/k)

private theorem terminal_trig (k z : ℝ) (h : |sqrt (1-k^2)*sinh z/k|<1) :
    let v := sqrt (1-k^2)*sinh z/k
    sin (terminalLift k z)= -sqrt (1-v^2) ∧ cos (terminalLift k z)= -v := by
  intro v
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  simp [terminalLift,sin_sub,cos_sub,sin_add,cos_add,cos_arcsin,sin_arcsin hl.le hu.le,v]

private theorem lift_argument {k z : ℝ} (hk : k∈Ioo 0 1)
    (inside : (1-k^2)*cosh z^2<1) :
    |sqrt (1-k^2)*sinh z/k|<1 := by
  have hc : 0<1-k^2 := by nlinarith [mul_pos (sub_pos.mpr hk.2) (show 0<1+k by linarith [hk.1])]
  have H := cosh_sq_sub_sinh_sq z
  have sq : (sqrt (1-k^2)*sinh z)^2<k^2 := by
    rw [mul_pow,sq_sqrt hc.le]
    rw [show sinh z^2=cosh z^2-1 by linarith]
    linarith only [inside]
  rw [abs_div,abs_of_pos hk.1,div_lt_one hk.1]
  exact (sq_lt_sq.mp sq).trans_eq (abs_of_pos hk.1)

/-- The derivative of the terminal drift is particularly simple in the
hyperbolic coordinate when the modulus is held fixed. -/
theorem terminal_drift_rate {k z : ℝ} (hk : k∈Ioo 0 1) (inside : (1-k^2)*cosh z^2<1) :
    HasDerivAt (fun v => arcDisplacement k (π+π/2) (terminalLift k v))
      (-sqrt (1-(1-k^2)*cosh z^2)) z := by
  let c := sqrt (1-k^2)
  let v := c*sinh z/k
  let b := terminalLift k z
  have hc : 0<1-k^2 := by nlinarith [mul_pos (sub_pos.mpr hk.2) (show 0<1+k by linarith [hk.1])]
  have cp : 0<c := sqrt_pos.mpr hc
  have cs : c^2=1-k^2 := sq_sqrt hc.le
  obtain ⟨lo,hi⟩ := abs_lt.mp (lift_argument hk inside)
  have vs : 0<1-v^2 := by nlinarith [mul_pos (show 0<1-v by linarith) (show 0<1+v by linarith)]
  have ds := (hasDerivAt_arcsin lo.ne' hi.ne).comp z (((hasDerivAt_sinh z).const_mul c).div_const k)
  have db := ds.const_sub (π+π/2)
  change HasDerivAt (terminalLift k) _ z at db
  have P := ((hasDerivAt_firstIntegral k hk.1 hk.2 b).sub (hasDerivAt_secondIntegral k b)).comp z db
  apply (P.sub_const (firstIntegral k (π+π/2)-secondIntegral k (π+π/2))).congr_deriv
  have H : k*v=c*sinh z := by dsimp [v];field_simp [hk.1.ne']
  have rel : k^2*v^2=c^2*sinh z^2 := by rw [←mul_pow,←mul_pow,H]
  have S := (terminal_trig k z (lift_argument hk inside)).1
  change sin b= -sqrt (1-v^2) at S
  have speedEq : speed k b=c*cosh z := by
    unfold speed
    rw [S,neg_sq,sq_sqrt vs.le]
    apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_pos cp (cosh_pos _)).le).mp
    have eq : 1-k^2*(1-v^2)=(c*cosh z)^2 := by
      linear_combination rel-cs+c^2*(-(cosh_sq_sub_sinh_sq z))
    rw [eq,sq_sqrt (sq_nonneg _)]
  have rootEq : sqrt (1-(1-k^2)*cosh z^2)=k*sqrt (1-v^2) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_pos hk.1 (sqrt_pos.mpr vs)).le).mp
    rw [sq_sqrt (sub_pos.mpr inside).le,mul_pow,sq_sqrt vs.le]
    linear_combination rel-(1-k^2)*(cosh_sq_sub_sinh_sq z)+(sinh z)^2*cs
  change (weight k b-speed k b)*(-(1/√(1-v^2)*(c*cosh z/k))) = _
  rw [weight,speedEq,rootEq]
  field_simp [cp.ne',(cosh_pos z).ne',hk.1.ne',(sqrt_pos.mpr vs).ne']
  rw [sq_sqrt vs.le]
  nlinarith only [rel,cs,congrArg (fun x : ℝ => c^2*x) (cosh_sq_sub_sinh_sq z)]

theorem terminal_integral_identity {k z : ℝ} (hk : k∈Ioo 0 1)
    (inside : (1-k^2)*cosh z^2<1) :
    arcDisplacement k (π+π/2) (terminalLift k z) =
      -boundaryG ((1-k^2)*cosh z^2) z := by
  have hc : 0≤1-k^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk.2.le) (show 0≤1+k by linarith [hk.1])]
  have sub (t : ℝ) (ht : t∈uIcc 0 z) : (1-k^2)*cosh t^2<1 := by
    have hab : |t|≤|z| := by
      rcases mem_uIcc.mp ht with h|h
      · rw [abs_of_nonneg h.1,abs_of_nonneg (h.1.trans h.2)];exact h.2
      · rw [abs_of_nonpos h.2,abs_of_nonpos (h.1.trans h.2)];linarith [h.1]
    have cmp := cosh_le_cosh.mpr hab
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cosh_pos _).le cmp 2) hc).trans_lt inside
  have D := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => terminal_drift_rate hk (sub t ht))
    (show IntervalIntegrable (fun t => -sqrt (1-(1-k^2)*cosh t^2)) MeasureTheory.volume 0 z from
      (by fun_prop : Continuous (fun t => -sqrt (1-(1-k^2)*cosh t^2))).intervalIntegrable ..)
  have zero : terminalLift k 0=π+π/2 := by simp [terminalLift]
  rw [zero,show arcDisplacement k (π+π/2) (π+π/2)=0 by simp [arcDisplacement],sub_zero,intervalIntegral.integral_neg] at D
  rw [←D,boundaryG]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  field_simp [(cosh_pos z).ne']

private theorem initial_arc {k s : ℝ} (hk : k∈Ioo 0 1) (hs : |s|<k) :
    arcDisplacement k (π-arcsin (s/k)) (π+π/2)=
      cellDrift (k^2)/4+shortIntegral s (k^2) := by
  let a := arcsin (s/k)
  let f := fun u => k^2*sin u^2/speed k u
  have cf : Continuous f := Continuous.div (by fun_prop) (speed_continuous k)
    (fun u => (speed_pos k hk.1 hk.2 u).ne')
  have flip : (fun t => f (π-t))=f := by funext t;simp [f,speed,sin_pi_sub]
  have even : (fun t => f (-t))=f := by funext t;simp [f,speed]
  have C := intervalIntegral.integral_comp_sub_left (a:=-(π/2)) (b:=a) f π
  rw [flip] at C
  have E := intervalIntegral.integral_comp_neg (a:=0) (b:=π/2) (f:=f)
  rw [even,neg_zero] at E
  have split := intervalIntegral.integral_add_adjacent_intervals
    (cf.intervalIntegrable (μ:=MeasureTheory.volume) (-(π/2)) 0) (cf.intervalIntegrable 0 a)
  have short := short_eq_difference hk hs
  change shortIntegral s (k^2)=firstIntegral k a-secondIntegral k (amplitude k _ _ (firstIntegral k a)) at short
  rw [amplitude_integral] at short
  have zero (u : ℝ) : (∫ x in (0:ℝ)..u, f x)=firstIntegral k u-secondIntegral k u := by
    rw [←arc_density hk];simp [arcDisplacement,firstIntegral_zero,secondIntegral_zero]
  rw [arc_density hk]
  change (∫ x in (π-a)..(π+π/2), f x)=_
  rw [sub_neg_eq_add] at C
  rw [←C,←split,←E,zero,zero,short]
  simp [cellDrift,Floquet.length,sqrt_sq hk.1.le,JacobiConcrete.K,Floquet.E]

/-- If the initial cosine is negative and the terminal point is on the
lower sine semicircle, a single pair of amplitudes covers both signs
of the terminal cosine. -/
theorem residual_via_terminal_lift (I : Trial) (ad : I.Admissible) (z : ℝ)
    (hf : I.f<0) (ht : I.D/I.h<0) (order : I.D/I.h<I.z/I.h)
    (g : I.g= -sqrt (1-I.m)*sinh z) (inside : (1-I.m)*cosh z^2<1) :
    I.residual ad=cellDrift I.m/4+shortIntegral (I.z/I.h) I.m-
      boundaryG ((1-I.m)*cosh z^2) z := by
  let k := sqrt I.m
  let s := I.z/I.h
  let a := π-arcsin (s/k)
  let b := terminalLift k z
  have hk : k∈Ioo 0 1 := I.modulus_mem ad
  have ksq : k^2=I.m := sq_sqrt ad.2.2.2.1.le
  obtain ⟨_,F,G⟩ := I.data_spec ad.1
  change I.f^2+s^2=I.m at F
  have sbound : |s|<k := (sq_lt_sq.mp (by nlinarith [sq_pos_of_neg hf] : s^2<k^2)).trans_eq (abs_of_pos hk.1)
  have lo : -1<s/k := (lt_div_iff₀ hk.1).mpr (by linarith [(abs_lt.mp sbound).1])
  have hi : s/k<1 := (div_lt_iff₀ hk.1).mpr (by linarith [(abs_lt.mp sbound).2])
  have sa : k*sin a=s := by rw [show sin a=sin (arcsin (s/k)) from sin_pi_sub _,sin_arcsin lo.le hi.le];field_simp [hk.1.ne']
  have ca : k*cos a=I.f := by
    have nonpos : k*cos a≤0 := by
      rw [show cos a= -cos (arcsin (s/k)) from cos_pi_sub _]
      exact mul_nonpos_of_nonneg_of_nonpos hk.1.le (neg_nonpos.mpr (cos_arcsin_nonneg _))
    apply neg_injective
    apply (sq_eq_sq₀ (neg_nonneg.mpr nonpos) (neg_nonneg.mpr hf.le)).mp
    rw [neg_sq,neg_sq,mul_pow,show cos a^2=1-sin a^2 by linarith [sin_sq_add_cos_sq a]]
    nlinarith only [F,ksq,show k^2*sin a^2=s^2 by rw [←mul_pow,sa]]
  have valid : (1-k^2)*cosh z^2<1 := ksq.symm ▸ inside
  obtain ⟨sinb,cosb⟩ := terminal_trig k z (lift_argument hk valid)
  change cos b=_ at cosb
  have cb : k*cos b=I.g := by rw [cosb,ksq,g];field_simp [hk.1.ne']
  have sb : k*sin b=I.D/I.h := by
    change sin b=_ at sinb
    have nonpos : k*sin b≤0 := by rw [sinb];exact mul_nonpos_of_nonneg_of_nonpos hk.1.le (neg_nonpos.mpr (sqrt_nonneg _))
    apply neg_injective
    apply (sq_eq_sq₀ (neg_nonneg.mpr nonpos) (neg_nonneg.mpr ht.le)).mp
    rw [neg_sq,neg_sq,mul_pow,show sin b^2=1-cos b^2 by linarith [sin_sq_add_cos_sq b]]
    nlinarith only [G,ksq,show k^2*cos b^2=I.g^2 by rw [←mul_pow,cb]]
  have rangeA : a∈Ioo (π/2) (π+π/2) := by
    constructor <;> dsimp [a] <;> linarith [arcsin_lt_pi_div_two.mpr hi,neg_pi_div_two_lt_arcsin.mpr lo]
  obtain ⟨vlow,vhigh⟩ := abs_lt.mp (lift_argument hk valid)
  have rangeB : b∈Ioo π (2*π) := by
    constructor <;> dsimp [b,terminalLift] <;> linarith [arcsin_lt_pi_div_two.mpr vhigh,neg_pi_div_two_lt_arcsin.mpr vlow]
  have gap : b-a∈Ioo 0 (2*π) := by
    constructor
    · by_contra! h
      have al : a-π∈Icc (-(π/2)) (π/2) := ⟨by linarith [rangeA.1],by linarith [rangeA.2]⟩
      have bl : b-π∈Icc (-(π/2)) (π/2) := ⟨by linarith [rangeB.1,pi_pos],by linarith [rangeA.2]⟩
      have wrong := strictMonoOn_sin.monotoneOn bl al (by linarith)
      simp [sin_sub] at wrong
      have scaled := mul_le_mul_of_nonneg_left wrong hk.1.le
      linarith [show I.D/I.h<s from order]
    · linarith [rangeA.1,rangeB.2,pi_pos]
  rw [I.residual_of_lifts ad gap sa ca sb cb]
  have center := initial_arc hk sbound
  have term := terminal_integral_identity hk valid
  rw [ksq] at center term
  change arcDisplacement k a b=_
  calc
    _ = arcDisplacement k a (π+π/2)+arcDisplacement k (π+π/2) b := by unfold arcDisplacement;ring
    _ = _ := by rw [show arcDisplacement k a (π+π/2)=_ from center,show arcDisplacement k (π+π/2) b=_ from term];ring

/-- All boundary slopes have the manuscript's explicit residual integral,
including the central point w=0. -/
theorem boundary_residual_formula {R α : ℝ} (large : 2<R)
    (angle : α∈Ioo (-(π/2)) (π/2)) (z : ℝ) :
    let w := tanh z
    let J := sqrt (R^2+2*R*w+1)
    let D := sqrt (cos α^2+(sin α+J)^2)
    let d := cos α^2/D^2
    let I := boundaryTrial R α (boundarySlope R α w)
    ∀ ad : I.Admissible, I.residual ad=cellDrift I.m/4+shortIntegral (I.z/I.h) I.m-boundaryG d z := by
  intro w J D d I ad
  have c := cos_pos_of_mem_Ioo angle
  have hw : w∈Ioo (-1) 1 := ⟨neg_one_lt_tanh _,tanh_lt_one _⟩
  have r : 0<R := by linarith
  have rad : 1<R^2+2*R*w+1 := by nlinarith [mul_pos r (show 0<1+w by linarith [hw.1]),mul_pos r (sub_pos.mpr large)]
  have jsq : J^2=R^2+2*R*w+1 := sq_sqrt (by linarith)
  have big : 1<J := by nlinarith [show 0≤J from sqrt_nonneg _]
  have h : 0<sin α+J := by linarith [neg_one_le_sin α]
  have dr : 0<cos α^2+(sin α+J)^2 := by positivity
  have dp : 0<D := sqrt_pos.mpr dr
  have Dsq : D^2=cos α^2+(sin α+J)^2 := sq_sqrt dr.le
  obtain ⟨_,_,sa,_,sb,_,f,g,m⟩ := boundary_endpoint_data large c hw
  change I.z/I.h=(1+sin α*J)/D at sa
  change I.D/I.h= -(sin α+J)/D at sb
  change I.f= -cos α*(R+w)/D at f
  change I.g= -cos α*w/D at g
  change I.m=1-d*(1-w^2) at m
  have cz := cosh_pos z
  have sech : (1-w^2)*cosh z^2=1 := by
    dsimp [w];rw [tanh_eq_sinh_div_cosh];field_simp [cz.ne'];linarith [cosh_sq_sub_sinh_sq z]
  have id : (1-I.m)*cosh z^2=d := by rw [m];linear_combination d*sech
  have inside : (1-I.m)*cosh z^2<1 := by rw [id];apply (div_lt_iff₀ (sq_pos_of_pos dp)).mpr;nlinarith [sq_pos_of_pos h]
  have rt : sqrt (1-I.m)=cos α/(D*cosh z) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (div_pos c (mul_pos dp cz)).le).mp
    rw [sq_sqrt (sub_nonneg.mpr ad.2.2.2.2.le)]
    change (1-I.m)*cosh z^2=cos α^2/D^2 at id
    field_simp [dp.ne',cz.ne'] at id ⊢
    linarith only [id]
  rw [←id]
  apply residual_via_terminal_lift I ad z _ _ _ _ inside
  · rw [f];exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr c) (by linarith [hw.1])) dp
  · rw [sb];exact div_neg_of_neg_of_pos (neg_lt_zero.mpr h) dp
  · rw [sa,sb,div_lt_div_iff_of_pos_right dp]
    have s : -1<sin α := by nlinarith [sin_sq_add_cos_sq α,sq_pos_of_pos c,sq_nonneg (sin α+1)]
    nlinarith [mul_pos (show 0<1+sin α by linarith) (show 0<1+J by linarith)]
  · rw [g,rt];dsimp [w];rw [tanh_eq_sinh_div_cosh];ring

/-- The level N_R from the boundary lemma, with the printed integral G. -/
def explicitBoundaryLevel (R α z : ℝ) :=
  let w := tanh z
  let J := sqrt (R^2+2*R*w+1)
  let d := cos α^2/(cos α^2+(sin α+J)^2)
  let I := boundaryTrial R α (boundarySlope R α w)
  (I.A-shortIntegral (I.z/I.h) I.m+boundaryG d z)/cellDrift I.m-1/4

theorem boundary_level_identity {R α : ℝ} (large : 2<R)
    (angle : α∈Ioo (-(π/2)) (π/2)) (z : ℝ) :
    let I := boundaryTrial R α (boundarySlope R α (tanh z))
    I.slopeLevel I.z=explicitBoundaryLevel R α z := by
  intro I
  have ad : I.Admissible := (boundary_real_chart large (cos_pos_of_mem_Ioo angle)).mapsTo (mem_univ z)
  have eq := boundary_residual_formula large angle z ad
  simp only [sq_sqrt (by positivity : 0≤cos α^2+(sin α+sqrt (R^2+2*R*tanh z+1))^2)] at eq
  have L := I.residual_range ad
  have lp : 0<cellDrift I.m := L.1.trans L.2
  rw [show I.slopeLevel I.z=I.physicalLevel ad by simp [Trial.slopeLevel,ad],Trial.physicalLevel,eq]
  unfold explicitBoundaryLevel
  change (I.A-(cellDrift I.m/4+_-_))/cellDrift I.m=(I.A- _+_)/cellDrift I.m-1/4
  field_simp [lp.ne']
  ring

theorem boundary_level_source {R α : ℝ} (large : 2<R)
    (angle : α∈Ioo (-(π/2)) (π/2)) (z : ℝ) (n : ℕ) :
    let I := boundaryTrial R α (boundarySlope R α (tanh z))
    explicitBoundaryLevel R α z=n ↔ ∃! s : Source, s.hits I ∧
      (core s.k s.modulus_mem.1 s.modulus_mem.2).periodCount s.t=n := by
  rw [←boundary_level_identity large angle z]
  exact boundary_period_source large angle z n

def boundarySources (R α : ℝ) : Set Source :=
  {s | let F := (core s.k s.modulus_mem.1 s.modulus_mem.2).toJacobiFull
       F.endpointX 1 s.ψ s.t=R*sin α ∧ F.endpointY 1 s.ψ s.t= -R*cos α ∧
       F.endpointTheta s.ψ s.t=α+π/2}

private theorem unique_boundary_hit {R α : ℝ} (large : 2<R) (angle : α∈Ioo (-(π/2)) (π/2))
    (s : Source) (mem : s∈boundarySources R α) :
    ∃! z : ℝ, s.hits (boundaryTrial R α (boundarySlope R α (tanh z))) := by
  obtain ⟨hx,hy,ht⟩ := mem
  obtain ⟨z,coord,un⟩ := boundary_source_coordinate large angle s.modulus_mem s.time_pos s.phase_mem hx hy ht
  have off := boundary_seam_excluded (core s.k s.modulus_mem.1 s.modulus_mem.2) (by linarith : 0<R) hx hy ht
  exact ⟨z,⟨hx.symm,hy.symm,ht.symm,coord,off⟩,fun v hit => un v hit.2.2.2.1⟩

/-- All canonical boundary sources correspond one-to-one to nonnegative
integer intersections of the explicit integral. The separate negative-sign
exclusion completes the signed rotating chart. -/
theorem boundary_source_bijection {R α : ℝ} (large : 2<R)
    (angle : α∈Ioo (-(π/2)) (π/2)) :
    ∃ e : {z : ℝ // ∃ n : ℕ, explicitBoundaryLevel R α z=n} ≃ boundarySources R α,
      ∀ z, let s := (e z).val
           explicitBoundaryLevel R α z.val=(core s.k s.modulus_mem.1 s.modulus_mem.2).periodCount s.t := by
  classical
  let Z := {z : ℝ // ∃ n : ℕ, explicitBoundaryLevel R α z=n}
  let I := fun z => boundaryTrial R α (boundarySlope R α (tanh z))
  have sol (z : Z) := ((boundary_level_source large angle z.val z.property.choose).mp z.property.choose_spec).exists
  let map (z : Z) : boundarySources R α :=
    let s := (sol z).choose
    have H := (sol z).choose_spec.1
    ⟨s,H.1.symm,H.2.1.symm,H.2.2.1.symm⟩
  have hit (z : Z) : (map z).val.hits (I z.val) := (sol z).choose_spec.1
  have nz : α+π/2≠0 := by linarith [angle.1]
  have inject : Function.Injective map := by
    intro x y eq
    have H := unique_boundary_hit large angle (map x).val (map x).property
    apply Subtype.ext
    apply H.unique (hit x)
    rw [eq];exact hit y
  have surj : Function.Surjective map := by
    intro s
    obtain ⟨z,hz,_⟩ := unique_boundary_hit large angle s.val s.property
    let n := (core s.val.k s.val.modulus_mem.1 s.val.modulus_mem.2).periodCount s.val.t
    have level : explicitBoundaryLevel R α z=n :=
      (boundary_level_source large angle z n).mpr ⟨s.val,⟨hz,rfl⟩,fun q h => Trial.unique_source nz h.1 hz⟩
    let v : Z := ⟨z,n,level⟩
    exact ⟨v,Subtype.ext (Trial.unique_source (I:=I z) nz (hit v) hz)⟩
  refine ⟨Equiv.ofBijective map ⟨inject,surj⟩,fun z => ?_⟩
  exact z.property.choose_spec.trans (congrArg (fun n : ℕ => (n:ℝ)) (sol z).choose_spec.2.symm)

private theorem continuous_chart_slope {R α : ℝ} (large : 2<R) :
    Continuous (fun z => boundarySlope R α (tanh z)) := by
  have pos (z : ℝ) : 0<R^2+2*R*tanh z+1 := by
    nlinarith [mul_pos (show 0<R by linarith) (show 0<1+tanh z by linarith [neg_one_lt_tanh z]),
      sq_nonneg (R-1)]
  unfold boundarySlope
  have ctanh : Continuous tanh := by
    simp only [show tanh=(fun z => sinh z/cosh z) from funext tanh_eq_sinh_div_cosh]
    exact continuous_sinh.div continuous_cosh (fun z => (cosh_pos z).ne')
  have rad : Continuous (fun z => R^2+2*R*tanh z+1) := by fun_prop
  exact (continuous_const.add (rad.sqrt.inv₀ (fun z => (sqrt_pos.mpr (pos z)).ne'))).div_const _

/-- The admissible slope set consists of one path-connected component. -/
theorem boundary_chart_connected {R α : ℝ} (large : 2<R) (angle : 0<cos α) :
    IsPathConnected {t | (boundaryTrial R α t).Admissible} := by
  rw [←(boundary_real_chart large angle).image_eq]
  exact isPathConnected_univ.image (continuous_chart_slope large)

theorem continuous_boundary_level {R α : ℝ} (large : 2<R)
    (angle : α∈Ioo (-(π/2)) (π/2)) : Continuous (explicitBoundaryLevel R α) := by
  let t := fun z => boundarySlope R α (tanh z)
  let I := boundaryTrial R α 0
  have ct : Continuous t := continuous_chart_slope large
  have dom (z : ℝ) : ({I with z:=t z}).Admissible :=
    (boundary_real_chart large (cos_pos_of_mem_Ioo angle)).mapsTo (mem_univ z)
  have comp := I.continuous_slopeLevel.comp_continuous ct dom
  exact comp.congr (fun z => boundary_level_identity large angle z)

/-- The physical count now requires only peak shape and endpoint limits
for the explicit boundary level. Continuity and source exhaustion are derived. -/
theorem boundary_sources_from_peak {R α a : ℝ} (large : 2<R)
    (angle : α∈Ioo (-(π/2)) (π/2)) :
    let N := explicitBoundaryLevel R α
    StrictMonoOn N (Iic a) → StrictAntiOn N (Ici a) →
    Filter.Tendsto N Filter.atBot (nhds (-(1/2):ℝ)) → Filter.Tendsto N Filter.atTop (nhds 0) →
    0<N a → (boundarySources R α).encard=
      ((2*⌊N a⌋₊+1-(if (⌊N a⌋₊:ℝ)=N a then 1 else 0) : ℕ) : ℕ∞) := by
  intro N rising falling left right pos
  obtain ⟨e,_⟩ := boundary_source_bijection large angle
  have card : {z : ℝ | ∃ n : ℕ, N z=n}.encard=(boundarySources R α).encard := Set.encard_congr e
  rw [←card]
  exact boundary_integer_count (continuous_boundary_level large angle) rising falling left right pos

end SE2Inverse.Boundary
