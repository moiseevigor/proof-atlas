import SE2Conjugate.WindingReconstruction
import SE2Conjugate.BisectorBoundary
import SE2Conjugate.ResidualDriftSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace JacobiConcrete.FirstCaustic
open Real Set
open SE2Inverse.Trial.Chart

def cornerOffset (k a b : ℝ) := tan b*speed k b-tan a*speed k a

/-- The offset minus the second integral has a positive density away from zero. -/
theorem corner_offset_integral {k a b : ℝ} (hk : k∈Ioo 0 1) (ab : a≤b)
    (left : -(π/2)<a) (right : b<π/2) :
    cornerOffset k a b-(secondIntegral k b-secondIntegral k a)=
      (1-k^2)*(∫ t in a..b, tan t^2/speed k t) := by
  let f := fun t => tan t*speed k t-secondIntegral k t
  have cp (t) (ht : t∈Icc a b) := cos_pos_of_mem_Ioo ⟨left.trans_le ht.1,ht.2.trans_lt right⟩
  have cont : ContinuousOn (fun t => tan t^2/speed k t) (Icc a b) := fun t ht =>
    (((hasDerivAt_tan (cp t ht).ne').continuousAt.pow 2).div (speed_continuous k).continuousAt
      (speed_pos k hk.1 hk.2 t).ne').continuousWithinAt
  have D (t) (ht : t∈Icc a b) : HasDerivAt f ((1-k^2)*(tan t^2/speed k t)) t := by
    apply (((hasDerivAt_tan (cp t ht).ne').mul (hasDerivAt_speed_amplitude k t hk.1 hk.2)).sub
      (hasDerivAt_secondIntegral k t)).congr_deriv
    rw [tan_eq_sin_div_cos]
    field_simp [(cp t ht).ne',(speed_pos k hk.1 hk.2 t).ne']
    ring_nf
    simp only [speed_sq k t hk.1 hk.2,cos_sq']
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun t ht => D t (by simpa [uIcc_of_le ab] using ht))
    ((continuousOn_const.mul cont).intervalIntegrable_of_Icc ab)
  rw [intervalIntegral.integral_const_mul] at h
  dsimp [f,cornerOffset] at *;linarith only [h]

theorem corner_period_bounds {k : ℝ} (hk : k∈Ioo 0 1) :
    π*k^2≤Floquet.length k ∧ 0<bisectorBeta k ∧ 1-k^2≤k^2*bisectorBeta k := by
  have m : k^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos hk.1,by nlinarith [hk.1,hk.2]⟩
  have h := finite_drift_lower 0 m
  have len : π*k^2≤Floquet.length k := by
    simp [Seam.cellDrift,driftSum,wallisWeight,Real.sqrt_sq hk.1.le] at h
    linarith only [h]
  have L : 0<Floquet.length k := (mul_pos pi_pos m.1).trans_le len
  have E : 0<Floquet.E k := by simpa only [full_E] using (full k hk.1 hk.2).E_pos
  refine ⟨len,div_pos (mul_pos (by norm_num) E) L,?_⟩
  have int := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (show (0:ℝ)≤π/2 by positivity)
    ((continuous_const.mul (weight_continuous k hk.1 hk.2)).intervalIntegrable _ _)
    ((speed_continuous k).intervalIntegrable _ _) (f:=fun t => (1-k^2)*weight k t) (fun t _ => by
      unfold weight;rw [mul_one_div];apply (div_le_iff₀ (speed_pos k hk.1 hk.2 t)).mpr
      nlinarith only [speed_sq k t hk.1 hk.2,mul_le_mul_of_nonneg_left (sin_sq_le_one t) m.1.le])
  rw [intervalIntegral.integral_const_mul] at int
  change (1-k^2)*K k ≤ Floquet.E k at int
  unfold bisectorBeta
  rw [←mul_div_assoc,le_div_iff₀ L,Floquet.length]
  linarith only [int]

private theorem integral_cap {f : ℝ → ℝ} {a b C : ℝ} (ab : a≤b)
    (c : ContinuousOn f (Icc a b)) (upper : ∀ t∈Icc a b, f t≤C) :
    (∫ t in a..b, f t)≤(b-a)*C := by
  simpa [smul_eq_mul] using intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume)
    ab (c.intervalIntegrable_of_Icc ab) (continuous_const.intervalIntegrable _ _) upper

/-- Bounds for the actual short arc, before imposing stationarity. -/
theorem corner_arc_bounds {k μ η : ℝ} (hk : k∈Ioo 0 1)
    (hm : μ∈Ioc 0 (2/25)) (he : η∈Ioc 0 (1/10)) :
    let a := μ-η; let b := μ+η
    let Q := arcDisplacement k a b; let W := cornerOffset k a b
    let T := ∫ t in a..b, tan t^2/speed k t
    0≤Q ∧ Q<k^2/150 ∧ 0≤T ∧ Q+k^2*T<k^2/70 ∧
      0<W ∧ W<21/100 ∧ 0<2*k*sin μ*sin η ∧ 2*k*sin μ*sin η≤2*k/125 := by
  intro a b Q W T
  have ab : a<b := by dsimp [a,b];linarith [he.1]
  have span : b-a≤1/5 := by dsimp [a,b];linarith [he.2]
  have strip (x) (hx : x∈Icc a b) : |x|≤9/50 := by
    apply abs_le.mpr;dsimp [a,b] at hx;constructor <;> linarith [hx.1,hx.2,hm.1,hm.2,he.2]
  have cosb (x) (hx : x∈Icc a b) : 49/50<cos x := by
    nlinarith [sq_le_sq' (abs_le.mp (strip x hx)).1 (abs_le.mp (strip x hx)).2,one_sub_sq_div_two_le_cos (x:=x)]
  have speedb (x) (hx : x∈Icc a b) : 49/50<speed k x := by
    have h := cosb x hx
    nlinarith only [h,speed_pos k hk.1 hk.2 x,speed_sq k x hk.1 hk.2,sin_sq_add_cos_sq x,
      mul_nonneg (show 0≤1-k^2 by nlinarith [hk.1,hk.2]) (sq_nonneg (sin x)),
      sq_nonneg (cos x-speed k x),sq_nonneg (speed k x-49/50),
      mul_nonneg (show 0≤cos x-49/50 by linarith) (show 0≤cos x+49/50 by linarith)]
  have sinb (x) (hx : x∈Icc a b) : sin x^2≤81/2500 := by
    have s := (abs_sin_le_abs (x:=x)).trans (strip x hx)
    have H := sq_le_sq' (abs_le.mp s).1 (abs_le.mp s).2
    norm_num at H;exact H
  have k2 := sq_pos_of_pos hk.1
  let q := fun t => k^2*sin t^2/speed k t
  have cq : Continuous q := Continuous.div (by fun_prop) (speed_continuous k) (fun t => (speed_pos k hk.1 hk.2 t).ne')
  have ct : ContinuousOn (fun t => tan t^2/speed k t) (Icc a b) := fun t ht =>
    (((hasDerivAt_tan (by linarith [cosb t ht] : cos t≠0)).continuousAt.pow 2).div
      (speed_continuous k).continuousAt (speed_pos k hk.1 hk.2 t).ne').continuousWithinAt
  have qc : Q≤(b-a)*(k^2*(81/2500)*(50/49)) := by
    rw [show Q=∫ t in a..b,q t from arc_density hk a b]
    apply integral_cap ab.le cq.continuousOn
    intro x hx;apply (div_le_iff₀ (speed_pos k hk.1 hk.2 x)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (sinb x hx) k2.le,
      mul_le_mul_of_nonneg_left (speedb x hx).le k2.le]
  have tc : T≤(b-a)*(81/2401*(50/49)) := by
    apply integral_cap ab.le ct
    intro x hx;apply (div_le_iff₀ (speed_pos k hk.1 hk.2 x)).mpr
    have c := cosb x hx
    have H : tan x^2 ≤ 81/2401 := by
      rw [tan_eq_sin_div_cos,div_pow];apply (div_le_iff₀ (sq_pos_of_pos (by linarith))).mpr
      nlinarith [sinb x hx,sq_nonneg (cos x-49/50)]
    linarith [speedb x hx]
  have qbound : Q ≤ k^2*(81/2500)*(10/49) := by nlinarith only [qc,mul_le_mul_of_nonneg_right span k2.le]
  have tbound : T ≤ 81/2401*(10/49) := by linarith
  have qpos : 0≤Q := by rw [show Q=∫ t in a..b,q t from arc_density hk a b];exact intervalIntegral.integral_nonneg ab.le (fun t _ => div_nonneg (mul_nonneg k2.le (sq_nonneg _)) (speed_pos k hk.1 hk.2 t).le)
  have tpos : 0≤T := intervalIntegral.integral_nonneg ab.le (fun t _ => div_nonneg (sq_nonneg _) (speed_pos k hk.1 hk.2 t).le)
  have el : secondIntegral k b-secondIntegral k a=∫ t in a..b,speed k t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_secondIntegral k t) ((speed_continuous k).intervalIntegrable _ _)).symm
  have es := integral_cap ab.le (speed_continuous k).continuousOn (C:=1) (fun t _ => by nlinarith [speed_sq k t hk.1 hk.2,sq_nonneg (k*sin t),speed_pos k hk.1 hk.2 t])
  have ep := intervalIntegral.integral_pos ab (speed_continuous k).continuousOn
    (fun t _ => (speed_pos k hk.1 hk.2 t).le) ⟨a,⟨le_rfl,ab.le⟩,speed_pos k hk.1 hk.2 a⟩
  have ident := corner_offset_integral hk ab.le (a:=a) (b:=b) (by dsimp [a];linarith [pi_gt_three,hm.1,he.2]) (by dsimp [b];linarith [pi_gt_three,hm.2,he.2])
  change W-(secondIntegral k b-secondIntegral k a)=(1-k^2)*T at ident
  rw [el] at ident
  have sm := sin_pos_of_pos_of_lt_pi hm.1 (by linarith [hm.2,pi_gt_three])
  have se := sin_pos_of_pos_of_lt_pi he.1 (by linarith [he.2,pi_gt_three])
  refine ⟨qpos,by linarith,tpos,by nlinarith only [qbound,mul_le_mul_of_nonneg_left tbound k2.le,k2],
    by nlinarith only [ident,ep,mul_nonneg (show 0≤1-k^2 by nlinarith [hk.1,hk.2]) tpos],
    by nlinarith only [ident,es,tbound,span,mul_nonneg k2.le tpos],mul_pos (mul_pos (mul_pos (by norm_num) hk.1) sm) se,?_⟩
  have product := mul_le_mul ((sin_le hm.1.le).trans hm.2) ((sin_le he.1.le).trans he.2) se.le (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left product hk.1.le]

/-- For either orientation the stationary quadratic is a product plus a
strictly positive term. Its two variable factors must have opposite signs. -/
theorem corner_critical_product {k A S Q Δ B χ : ℝ} (hk : k∈Ioo 0 1)
    (base : B≠0) (cosines : χ≠0)
    (crit : bisectorBeta k*(A-S)^2+(S+Δ+bisectorBeta k*(S-Q))*(A-S)+
      k^2*(1-k^2)*B^2/χ^2=0) :
    (A-S)*(S+Δ+bisectorBeta k*(A-Q))<0 := by
  have sm : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have pos : 0<k^2*(1-k^2)*B^2/χ^2 :=
    div_pos (mul_pos (mul_pos (sq_pos_of_pos hk.1) sm) (sq_pos_of_ne_zero base)) (sq_pos_of_ne_zero cosines)
  linarith only [crit,pos]

/-- Every positive root of the two stationary equations in endpoint coordinates
obeys the stated bounds. No isolation or simple-root hypothesis is needed. -/
theorem corner_stationary_bounds {k μ η A χ : ℝ} (hk : k∈Ioo 0 1)
    (hm : μ∈Ioc 0 (2/25)) (he : η∈Ioc 0 (1/10)) (pos : 0<A) (cosines : χ≠0) :
    let a := μ-η; let b := μ+η; let B := 2*k*sin μ*sin η
    let W := cornerOffset k a b; let Q := arcDisplacement k a b
    let Δ := secondIntegral k b-secondIntegral k a
    let β := bisectorBeta k; let L := Floquet.length k
    let eqn := fun S Q₀ Δ₀ => β*(A-S)^2+(S+Δ₀+β*(S-Q₀))*(A-S)+k^2*(1-k^2)*B^2/χ^2=0
    (eqn (-W) Q Δ → A<k^2/70 ∧ (A-Q)/L<1/210 ∧
      (1/35000≤k^2 → sqrt (A^2+B^2)<L)) ∧
    (eqn W (L-Q) (4*Floquet.E k-Δ) → A<21/100 ∧
      (1/10≤k^2 → (A-(L-Q))/L<0 ∧ sqrt (A^2+B^2)<L)) := by
  intro a b B W Q Δ β L eqn
  obtain ⟨q0,qu,t0,qt,w0,wu,b0,bu⟩ := corner_arc_bounds hk hm he
  let T := ∫ t in a..b,tan t^2/speed k t
  change 0≤Q at q0
  change Q<k^2/150 at qu
  change 0≤T at t0
  change Q+k^2*T<k^2/70 at qt
  change 0<W at w0
  change W<21/100 at wu
  change 0<B at b0
  change B≤2*k/125 at bu
  obtain ⟨pl,bp,ratio⟩ := corner_period_bounds hk
  have k2 := sq_pos_of_pos hk.1
  have small : 0≤1-k^2 := by nlinarith [hk.1,hk.2]
  have length : 3*k^2<L := (mul_lt_mul_of_pos_right pi_gt_three k2).trans_le pl
  have lp : 0<L := (by positivity : 0<3*k^2).trans length
  have b2 : B^2≤4*k^2/15625 := by
    have H := sq_le_sq' (show -(2*k/125)≤B by linarith [hk.1]) bu
    nlinarith only [H]
  have ident : W-Δ=(1-k^2)*T := corner_offset_integral hk
    (by dsimp [a,b];linarith [he.1]) (by dsimp [a];linarith [hm.1,he.2,pi_gt_three])
    (by dsimp [b];linarith [hm.2,he.2,pi_gt_three])
  have scaled : β*L=4*Floquet.E k := div_mul_cancel₀ _ lp.ne'
  constructor
  · intro crit
    have sign := corner_critical_product hk b0.ne' cosines (S:= -W) (Δ:=Δ) (Q:=Q) crit
    have neg := neg_of_mul_neg_right sign (by linarith : 0≤A- -W)
    change -W+Δ+β*(A-Q)<0 at neg
    have test : A<Q+k^2*T := by
      by_contra! h
      nlinarith only [neg,ident,mul_le_mul_of_nonneg_right ratio t0,mul_le_mul_of_nonneg_left h bp.le]
    have cap := test.trans qt
    refine ⟨cap,(div_lt_iff₀ lp).mpr (by linarith),fun threshold => ?_⟩
    apply (sqrt_lt' lp).mpr
    have a2 := mul_self_lt_mul_self pos.le cap
    nlinarith only [a2,b2,mul_self_lt_mul_self (show 0≤3*k^2 by positivity) length,
      mul_le_mul_of_nonneg_right threshold k2.le,k2]
  · intro crit
    have sign := corner_critical_product hk b0.ne' cosines (S:=W) (Δ:=4*Floquet.E k-Δ) (Q:=L-Q) crit
    have factor : 0<W+(4*Floquet.E k-Δ)+β*(A-(L-Q)) := by
      nlinarith only [ident,scaled,mul_pos bp pos,mul_nonneg bp.le q0,mul_nonneg small t0]
    have aw := neg_of_mul_neg_left sign factor.le
    have cap : A<21/100 := by linarith
    refine ⟨cap,fun threshold => ⟨div_neg_of_neg_of_pos (by linarith) lp,?_⟩⟩
    apply (sqrt_lt' lp).mpr
    have a2 := mul_self_lt_mul_self pos.le cap
    nlinarith only [a2,b2,mul_self_lt_mul_self (show 0≤3*k^2 by positivity) length,
      mul_le_mul_of_nonneg_right threshold k2.le,threshold]

def cornerNumerator (k A a b : ℝ) :=
  regularLevelNumerator (k^2) A (k*sin a) (k*cos a) (speed k a)
    (k*sin b) (k*cos b) (speed k b) (secondIntegral k b-secondIntegral k a+
      bisectorBeta k*(A-arcDisplacement k a b))

theorem corner_numerator_equation {k a b A : ℝ} (hk : k∈Ioo 0 1)
    (ca : cos a≠0) (cb : cos b≠0) (root : cornerNumerator k A a b=0) :
    let S := -cornerOffset k a b; let B := k*cos a-k*cos b; let χ := (k*cos a)*(k*cos b)
    let Δ := secondIntegral k b-secondIntegral k a; let Q := arcDisplacement k a b
    bisectorBeta k*(A-S)^2+(S+Δ+bisectorBeta k*(S-Q))*(A-S)+k^2*(1-k^2)*B^2/χ^2=0 := by
  intro S B χ Δ Q
  let c := k*cos a; let d := k*cos b; let u := k*sin a; let v := k*sin b
  let f := speed k a; let g := speed k b
  let Γ := d*u*f-c*v*g
  let lambdaTerm := χ*(4*k^2-2-c^2-d^2)+2*(k^2*(1-k^2)-u*f*v*g)
  have circ (x : ℝ) : (k*cos x)^2+(k*sin x)^2=k^2 := by linear_combination k^2*sin_sq_add_cos_sq x
  have rot (x : ℝ) : (speed k x)^2+(k*sin x)^2=1 := by rw [speed_sq k x hk.1 hk.2];ring
  have idn : Γ^2-k^2*(1-k^2)*B^2=χ*lambdaTerm := critical_numerator_factor (circ a) (circ b) (rot a) (rot b)
  have cosines : χ≠0 := mul_ne_zero (mul_ne_zero hk.1.ne' ca) (mul_ne_zero hk.1.ne' cb)
  have off : χ*S=Γ := by
    dsimp [χ,S,cornerOffset,Γ,c,d,u,v,f,g];simp only [tan_eq_sin_div_cos];field_simp;ring
  change lambdaTerm-A*Γ-(χ*A-Γ)*(Δ+bisectorBeta k*(A-Q))=0 at root
  rw [←off] at root idn
  field_simp [cosines]
  linear_combination -χ*root-idn

private theorem complementary_increments {k : ℝ} (hk : k∈Ioo 0 1) (a b : ℝ) :
    secondIntegral k (a+π)-secondIntegral k (b-π)=4*Floquet.E k-(secondIntegral k b-secondIntegral k a) ∧
    arcDisplacement k (b-π) (a+π)=Floquet.length k-arcDisplacement k a b := by
  have shift (v : ℝ) : secondIntegral k (v+π)=secondIntegral k v+2*Floquet.E k := by
    have per : Function.Periodic (speed k) π := fun t => by simp [speed]
    have h := per.intervalIntegral_add_eq_add 0 v (speed_continuous k).intervalIntegrable
    have H := intervalIntegral.integral_comp_sub_left (a:=0) (b:=π/2) (speed k) π
    have sym : (fun x => speed k (π-x))=speed k := by funext x;simp [speed]
    rw [sym,sub_zero,show π-π/2=π/2 by ring] at H
    have add := intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
      ((speed_continuous k).intervalIntegrable 0 (π/2)) ((speed_continuous k).intervalIntegrable (π/2) π)
    unfold secondIntegral Floquet.E;unfold secondIntegral;simp at h;linarith
  have E := shift (b-π);have F := Winding.integral_half_shift hk (b-π)
  rw [sub_add_cancel] at E F
  refine ⟨by linarith [shift a],?_⟩
  unfold arcDisplacement Floquet.length
  linarith [shift a,Winding.integral_half_shift hk a]

/-- At the actual short and complementary endpoint amplitudes, every positive
zero of the regular level numerator has the stated level and radius bounds. -/
theorem corner_root_bounds {k μ η A : ℝ} (hk : k∈Ioo 0 1) (hm : μ∈Ioc 0 (2/25))
    (he : η∈Ioc 0 (1/10)) (pos : 0<A) :
    let a := μ-η; let b := μ+η; let L := Floquet.length k
    let level := fun x y => (A-arcDisplacement k x y)/L
    let radius := fun x y => sqrt (A^2+(k*cos x-k*cos y)^2)
    (cornerNumerator k A a b=0 → A<k^2/70 ∧ level a b<1/210 ∧
      (1/35000≤k^2 → radius a b<L)) ∧
    (cornerNumerator k A (b-π) (a+π)=0 → A<21/100 ∧
      (1/10≤k^2 → level (b-π) (a+π)<0 ∧ radius (b-π) (a+π)<L)) := by
  intro a b L level radius
  have ca : 0<cos a := cos_pos_of_mem_Ioo ⟨by dsimp [a];linarith [hm.1,he.2,pi_gt_three],by dsimp [a];linarith [hm.2,he.1,pi_gt_three]⟩
  have cb : 0<cos b := cos_pos_of_mem_Ioo ⟨by dsimp [b];linarith [hm.1,he.1,pi_gt_three],by dsimp [b];linarith [hm.2,he.2,pi_gt_three]⟩
  have B : k*cos a-k*cos b=2*k*sin μ*sin η := by dsimp [a,b];rw [cos_sub,cos_add];ring
  have χ := mul_ne_zero (mul_ne_zero hk.1.ne' ca.ne') (mul_ne_zero hk.1.ne' cb.ne')
  have H := corner_stationary_bounds hk hm he pos χ
  constructor
  · intro root
    have h := corner_numerator_equation hk ca.ne' cb.ne' root
    dsimp only at h;rw [B] at h
    simpa only [radius,B] using H.1 h
  · intro root
    have h := corner_numerator_equation hk (a:=b-π) (b:=a+π) (by simpa using cb.ne') (by simpa using ca.ne') root
    have eq := complementary_increments hk a b
    have W : -cornerOffset k (b-π) (a+π)=cornerOffset k a b := by simp [cornerOffset,speed,tan_eq_sin_div_cos]
    have base : k*cos (b-π)-k*cos (a+π)=2*k*sin μ*sin η := by simp;linarith only [B]
    have ch : (k*cos (b-π))*(k*cos (a+π))=(k*cos a)*(k*cos b) := by simp;ring
    dsimp only at h
    rw [W,base,ch,eq.1,eq.2] at h
    simpa only [level,radius,eq.2,base] using H.2 h

/-- For ordered endpoint amplitudes the corner test uses the physical
derivative, longitudinal level and actual target radius. -/
theorem corner_physical_coordinates (I : SE2Inverse.Trial) {t a b : ℝ} (low : -(π/2)<t/2)
    (high : t/2<π/2) (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I t; let k := sqrt T.m; let N := fun q => I.slopeLevel (angleTrial I q).z
    b-a∈Ioo 0 (2*π) → k*sin a=T.z/T.h → k*cos a=T.f → k*sin b=T.D/T.h → k*cos b=T.g →
    cos a≠0 → cos b≠0 →
    (deriv N t=0 ↔ cornerNumerator k T.A a b=0) ∧
      N t=(T.A-arcDisplacement k a b)/Floquet.length k ∧
      SE2Inverse.Trial.Count.radius I=sqrt (T.A^2+(k*cos a-k*cos b)^2) := by
  classical
  intro T k N gap sa ca sb cb c0 c1
  have hk := T.modulus_mem adm
  have km : k^2=T.m := sq_sqrt adm.2.2.2.1.le
  have coord := angle_trial_coordinates I low high
  have ct := cos_pos_of_mem_Ioo ⟨low,high⟩
  have cv : 0<cos (t/2-I.θ) := by
    rw [cos_sub,show cos (t/2)=1/T.h by rw [←arctan_tan low high];exact cos_arctan _,←coord.1]
    have H := div_pos adm.2.1 T.h_pos
    change 0<(cos I.θ+T.z*sin I.θ)/T.h at H
    convert H using 1;ring
  have sp (x v : ℝ) (s : k*sin x=sin v) (c : 0<cos v) : speed k x=cos v := by
    nlinarith only [speed_sq k x hk.1 hk.2,sin_sq_add_cos_sq v,congrArg (fun z : ℝ => z^2) s,
      speed_pos k hk.1 hk.2 x,c]
  have s₀ := sa.trans coord.1
  have s₁ := sb.trans coord.2.1
  have L := ((T.residual_range adm).1.trans (T.residual_range adm).2)
  have value : N t=(T.A-arcDisplacement k a b)/Floquet.length k := by
    change I.slopeLevel T.z=_
    change (if h : T.Admissible then T.physicalLevel h else 0)=_
    rw [dif_pos adm]
    unfold SE2Inverse.Trial.physicalLevel;rw [T.residual_of_lifts adm gap sa ca sb cb];rfl
  have rate := physical_regular_off_flip I low high adm (ca ▸ mul_ne_zero hk.1.ne' c0)
    (cb ▸ mul_ne_zero hk.1.ne' c1) gap sa ca sb cb
  have scale : 4*N t*Floquet.E k=bisectorBeta k*(T.A-arcDisplacement k a b) := by
    rw [value];unfold bisectorBeta;ring
  change 2*T.B*(1-T.m)*(Floquet.length k*deriv N t)=_ at rate
  have eq : 2*T.B*(1-T.m)*(Floquet.length k*deriv N t)=cornerNumerator k T.A a b := by
    rw [rate];unfold cornerNumerator
    rw [sp a _ s₀ ct,sp b _ s₁ cv,km,s₀,s₁,ca,cb,←scale]
  refine ⟨?_,value,?_⟩
  · have nz : 2*T.B*(1-T.m)≠0 := mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero adm.1 T.h_pos.ne')) (sub_pos.mpr adm.2.2.2.2).ne'
    have nzL : Floquet.length k≠0 := L.ne'
    rw [←eq,mul_eq_zero_iff_left nz,mul_eq_zero_iff_left nzL]
  · rw [ca,cb,(T.data_spec adm.1).1];exact short_arc_radius I low high

/-- Article II, explicit bounds in the two residual corners, in physical chart
coordinates. The half-width is η for the short arc and π−η for its complement. -/
theorem corner_physical_bounds (I : SE2Inverse.Trial) {t μ η δ : ℝ} (low : -(π/2)<t/2)
    (high : t/2<π/2) (adm : (angleTrial I t).Admissible)
    (hm : μ∈Ioc 0 (2/25)) (he : η∈Ioc 0 (1/10)) :
    let T := angleTrial I t; let k := sqrt T.m; let N := fun q => I.slopeLevel (angleTrial I q).z
    let a := μ-δ; let b := μ+δ
    0<T.A → deriv N t=0 → k*sin a=T.z/T.h → k*cos a=T.f → k*sin b=T.D/T.h → k*cos b=T.g →
    (δ=η → T.A<T.m/70 ∧ N t<1/210 ∧
      (1/35000≤T.m → SE2Inverse.Trial.Count.radius I<Floquet.length k)) ∧
    (δ=π-η → T.A<21/100 ∧ (1/10≤T.m → N t<0 ∧ SE2Inverse.Trial.Count.radius I<Floquet.length k)) := by
  intro T k N a b pos stationary sa ca sb cb
  have hk := T.modulus_mem adm
  have km : k^2=T.m := sq_sqrt adm.2.2.2.1.le
  have cl : 0<cos (μ-η) := cos_pos_of_mem_Ioo ⟨by linarith [hm.1,he.2,pi_gt_three],by linarith [hm.2,he.1,pi_gt_three]⟩
  have cr : 0<cos (μ+η) := cos_pos_of_mem_Ioo ⟨by linarith [hm.1,he.1,pi_gt_three],by linarith [hm.2,he.2,pi_gt_three]⟩
  have applyRoot := corner_physical_coordinates I low high adm (a:=a) (b:=b)
  have corners := corner_root_bounds hk hm he pos
  constructor
  · intro h
    have act := applyRoot (by dsimp [a,b];rw [h];constructor <;> linarith [he.1,he.2,pi_gt_three]) sa ca sb cb
      (by simpa [a,h] using cl.ne') (by simpa [b,h] using cr.ne')
    have val : N t=(T.A-arcDisplacement k a b)/Floquet.length k := act.2.1
    have rad : SE2Inverse.Trial.Count.radius I=sqrt (T.A^2+(k*cos a-k*cos b)^2) := act.2.2
    rw [val,rad,←km]
    simpa only [a,b,h] using corners.1 (by simpa only [a,b,h] using act.1.mp stationary)
  · intro h
    have l : a=μ+η-π := by dsimp [a];rw [h];ring
    have r : b=μ-η+π := by dsimp [b];rw [h];ring
    have act := applyRoot (by rw [l,r];constructor <;> linarith [he.1,he.2,pi_gt_three]) sa ca sb cb
      (by simpa [l] using cr.ne') (by simpa [r] using cl.ne')
    have val : N t=(T.A-arcDisplacement k a b)/Floquet.length k := act.2.1
    have rad : SE2Inverse.Trial.Count.radius I=sqrt (T.A^2+(k*cos a-k*cos b)^2) := act.2.2
    rw [val,rad,←km,l,r]
    exact corners.2 (by simpa only [l,r] using act.1.mp stationary)

end JacobiConcrete.FirstCaustic
