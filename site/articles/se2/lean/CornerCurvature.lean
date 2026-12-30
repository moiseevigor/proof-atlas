import SE2Conjugate.ComplementaryCorner

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real Set Filter JacobiConcrete
open scoped Topology

def cornerStar (I : Trial) (t : ℝ) :=
  shortArcProduct 0 t/(angleTrial I t).f-shortArcProduct I.θ t/(angleTrial I t).g

def cornerBracket (I : Trial) (t : ℝ) := cornerStar I t+shortArcIncrement I t

private theorem regular_near (I : Trial) {t : ℝ} (lo : -(π/2)<t/2) (hi : t/2<π/2)
    (adm : (angleTrial I t).Admissible) :
    ∀ᶠ v in 𝓝 t, v/2∈Ioo (-(π/2)) (π/2) ∧ (angleTrial I v).Admissible := by
  have c : ContinuousAt (fun v : ℝ => tan (v/2)) t := by
    simp only [tan_eq_sin_div_cos];fun_prop (disch := exact (cos_pos_of_mem_Ioo ⟨lo,hi⟩).ne')
  have a : ∀ᶠ v in 𝓝 t, v/2∈Ioo (-(π/2)) (π/2) := ((continuous_id.div_const (2:ℝ)).continuousAt) (Ioo_mem_nhds lo hi)
  have b : ∀ᶠ v in 𝓝 t, (angleTrial I v).Admissible := c (I.slopeDomain_open.mem_nhds adm)
  exact a.and b

theorem corner_modulus_identity (I : Trial) {t : ℝ} (lo : -(π/2)<t/2) (hi : t/2<π/2)
    (adm : (angleTrial I t).Admissible) (cf : (angleTrial I t).f≠0) (cg : (angleTrial I t).g≠0) :
    let T := angleTrial I t
    deriv (fun v => (angleTrial I v).m) t=T.f*T.g*(T.A-cornerStar I t)/T.B := by
  intro T
  have h := angle_modulus_rate I lo hi adm
  have bn : T.B≠0 := div_ne_zero adm.1 T.h_pos.ne'
  apply (eq_div_iff bn).mpr
  rw [mul_comm, h]
  dsimp only [cornerStar,shortArcProduct,sub_zero,T]
  field_simp [cf,cg];ring

/-- Only the value of the offset at the evaluation point is used here. -/
theorem corner_cosine_jets (I : Trial) {t Y : ℝ} (lo : -(π/2)<t/2) (hi : t/2<π/2)
    (adm : (angleTrial I t).Admissible) (cf : (angleTrial I t).f≠0) (cg : (angleTrial I t).g≠0) :
    let T := angleTrial I; let c := (T t).f; let d := (T t).g; let B := (T t).B
    (T t).A-cornerStar I t=B^2*Y →
    HasDerivAt (fun v => (T v).f) (-shortArcProduct 0 t/(2*c)+d*B*Y/2) t ∧
    HasDerivAt (fun v => (T v).g) (-shortArcProduct I.θ t/(2*d)+c*B*Y/2) t ∧
    deriv (fun v => (T v).m) t=c*d*B*Y := by
  intro T c d B off
  obtain ⟨df,dg⟩ := short_arc_cosine_rates I lo hi adm
  have base : c-d=B := ((T t).data_spec adm.1).1
  have bn : B≠0 := div_ne_zero adm.1 (T t).h_pos.ne'
  change c≠0 at cf;change d≠0 at cg
  have ax : (T t).A=shortArcProduct 0 t/c-shortArcProduct I.θ t/d+B^2*Y := by
    change (T t).A-(_/c-_/d)=_ at off;linarith
  constructor
  · apply df.congr_deriv
    change (((shortArcProduct I.θ t-shortArcProduct 0 t)/B)+((T t).A/B)*d)/2=_
    rw [ax,←base];field_simp [cf,cg,show c-d≠0 from base.symm ▸ bn];ring
  constructor
  · apply dg.congr_deriv
    change (((shortArcProduct I.θ t-shortArcProduct 0 t)/B)+((T t).A/B)*c)/2=_
    rw [ax,←base];field_simp [cf,cg,show c-d≠0 from base.symm ▸ bn];ring
  · rw [corner_modulus_identity I lo hi adm cf cg]
    change c*d*((T t).A-cornerStar I t)/B=_
    rw [off];field_simp [bn]

private theorem endpoint_ratio {c : ℝ → ℝ} {o t m V : ℝ} (cn : c t≠0)
    (circ : c t^2+sin (t/2-o)^2=m)
    (dc : HasDerivAt c (-shortArcProduct o t/(2*c t)+V/2) t) :
    HasDerivAt (fun v => shortArcProduct o v/c v)
      (c t/2+m*(1-m)/(2*(c t)^3)-shortArcProduct o t*V/(2*(c t)^2)) t := by
  have dt := ((hasDerivAt_id' t).div_const 2).sub_const o
  have dq : HasDerivAt (shortArcProduct o) ((cos (t/2-o)^2-sin (t/2-o)^2)/2) t := by
    apply (dt.sin.mul dt.cos).congr_deriv;ring
  apply (dq.div dc cn).congr_deriv
  have q2 := endpoint_square_product m (sin (t/2-o)) (c t) (cos (t/2-o)) circ (cos_sq_add_sin_sq _)
  dsimp only [shortArcProduct]
  generalize he : t/2-o=v at circ q2 ⊢
  field_simp [cn]
  nlinarith only [q2,circ,cos_sq_add_sin_sq v,
    congrArg (fun z : ℝ => z*(c t)^2) circ,congrArg (fun z : ℝ => z*(c t)^2) (cos_sq_add_sin_sq v)]

/-- The gap derivative at a single point where Ξ=B²Y. No curve of roots
or derivative of the selected root enters the calculation. -/
theorem corner_gap_rate (I : Trial) {t Y : ℝ} (lo : -(π/2)<t/2) (hi : t/2<π/2)
    (adm : (angleTrial I t).Admissible) (cf : (angleTrial I t).f≠0) (cg : (angleTrial I t).g≠0) :
    let T := angleTrial I; let c := (T t).f; let d := (T t).g; let B := (T t).B
    let m := (T t).m; let χ := c*d; let S := c^2+χ+d^2
    let J := shortArcProduct 0 t*d/c^2-shortArcProduct I.θ t*c/d^2
    (T t).A-cornerStar I t=B^2*Y →
    HasDerivAt (fun v => (T v).A-cornerStar I v) (m*(1-m)*B*S/(2*χ^3)+B*Y*J/2) t := by
  intro T c d B m χ S J off
  obtain ⟨dc,dd,_⟩ := corner_cosine_jets I lo hi adm cf cg off
  obtain ⟨base,ac,bc⟩ := angle_circles (T t) adm.1
  rw [show arctan (T t).z=t/2 from arctan_tan lo hi] at ac bc
  have left := endpoint_ratio (c:=fun v => (T v).f) (o:=0) cf (by simpa using ac) dc
  have right := endpoint_ratio (c:=fun v => (T v).g) (o:=I.θ) cg bc dd
  apply ((short_arc_displacement_rates I lo hi).1.sub (left.sub right)).congr_deriv
  change B/2-((c/2+m*(1-m)/(2*c^3)-shortArcProduct 0 t*(d*B*Y)/(2*c^2))-
    (d/2+m*(1-m)/(2*d^3)-shortArcProduct I.θ t*(c*B*Y)/(2*d^2)))=_
  change c-d=B at base
  change c≠0 at cf;change d≠0 at cg
  dsimp only [χ,S,J];rw [←base];field_simp [cf,cg];ring

/-- Values at one fixed-target chart point, with the pointwise scale Y. -/
structure CornerPoint where
  m : ℝ
  A : ℝ
  B : ℝ
  c : ℝ
  d : ℝ
  q : ℝ
  p : ℝ
  Y : ℝ
  D : ℝ

namespace CornerPoint
variable (x : CornerPoint)
def chi := x.c*x.d
def S := x.c^2+x.chi+x.d^2
def J := x.q*x.d/x.c^2-x.p*x.c/x.d^2
def cRate := -x.q/(2*x.c)+x.d*x.B*x.Y/2
def dRate := -x.p/(2*x.d)+x.c*x.B*x.Y/2
def chiRate := x.d*x.cRate+x.c*x.dRate
def mRate := x.chi*x.B*x.Y
def gapRate := x.m*(1-x.m)*x.B*x.S/(2*x.chi^3)+x.B*x.Y*x.J/2
def mSecond := x.chiRate*x.B*x.Y+x.m*(1-x.m)*x.S/(2*x.chi^2)+x.chi*x.Y*(x.J+x.A)/2
def bracketRate := x.B*((1-x.m)/(2*x.chi)-x.m*(1-x.m)*x.S/(2*x.chi^3)-x.Y*x.J/2-x.chi*x.B^2*x.Y^2/(2*x.m))
def scaledCurvature := -(x.mRate*x.B-x.m*x.A/2)/(2*x.chi)+x.m*x.B*x.chiRate/(2*x.chi^2)-
  x.mSecond*x.D/(2*(1-x.m))-x.mRate*x.bracketRate/(2*(1-x.m))-x.mRate^2*x.D/(2*(1-x.m)^2)
end CornerPoint

def cornerPoint (I : Trial) (t Y : ℝ) : CornerPoint :=
  let T := angleTrial I t
  ⟨T.m,T.A,T.B,T.f,T.g,shortArcProduct 0 t,shortArcProduct I.θ t,Y,cornerBracket I t⟩

private theorem second_collect (x : CornerPoint) (b : x.B≠0) (c : x.chi≠0) :
    ((x.chiRate*(x.B^2*x.Y)+x.chi*x.gapRate)*x.B-x.chi*(x.B^2*x.Y)*(-x.A/2))/x.B^2=x.mSecond := by
  dsimp only [CornerPoint.gapRate,CornerPoint.mSecond];field_simp [b,c];ring

theorem corner_modulus_second (I : Trial) {t Y : ℝ} (lo : -(π/2)<t/2) (hi : t/2<π/2)
    (adm : (angleTrial I t).Admissible) (cf : (angleTrial I t).f≠0) (cg : (angleTrial I t).g≠0)
    (off : (angleTrial I t).A-cornerStar I t=(angleTrial I t).B^2*Y) :
    let T := angleTrial I; let x := cornerPoint I t Y
    HasDerivAt (fun v => (T v).f*(T v).g) x.chiRate t ∧
      HasDerivAt (deriv (fun v => (T v).m)) x.mSecond t := by
  intro T x
  have bn : x.B≠0 := div_ne_zero adm.1 (T t).h_pos.ne'
  have cn : x.chi≠0 := mul_ne_zero cf cg
  obtain ⟨df,dg,_⟩ := corner_cosine_jets I lo hi adm cf cg off
  have C : HasDerivAt (fun v => (T v).f*(T v).g) x.chiRate t := by
    apply (df.mul dg).congr_deriv
    change x.cRate*x.d+x.c*x.dRate=x.d*x.cRate+x.c*x.dRate
    ring
  refine ⟨C,?_⟩
  have gap := corner_gap_rate I lo hi adm cf cg off
  have B := (short_arc_displacement_rates I lo hi).2
  apply (((C.mul gap).div B bn).congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [regular_near I lo hi adm,df.continuousAt.eventually_ne cf,dg.continuousAt.eventually_ne cg] with v hv f g
    exact corner_modulus_identity I hv.1.1 hv.1.2 hv.2 f g
  · change ((x.chiRate*((T t).A-cornerStar I t)+x.chi*x.gapRate)*x.B-x.chi*((T t).A-cornerStar I t)*(-x.A/2))/x.B^2=_
    rw [off];exact second_collect x bn cn

/-- Level balance at a regular chart point, prior to differentiation. -/
theorem corner_level_balance (I : Trial) {t : ℝ} (lo : -(π/2)<t/2) (hi : t/2<π/2)
    (adm : (angleTrial I t).Admissible) (cf : (angleTrial I t).f≠0) (cg : (angleTrial I t).g≠0) :
    let T := angleTrial I; let m := fun v => (T v).m; let N := fun v => I.slopeLevel (T v).z
    Floquet.length (sqrt (m t))*deriv N t= -(m t*(T t).B)/(2*((T t).f*(T t).g))-
      deriv m t*cornerBracket I t/(2*(1-m t)) := by
  intro T m N
  obtain ⟨a,b,span,sa,ca,sb,cb,H⟩ := physical_level_rate I lo hi adm cf cg
  have coord := angle_trial_coordinates I lo hi
  have inc := forward_increment_eq (T t) adm span (sa.trans coord.1.symm) ca (sb.trans coord.2.1.symm) cb
  have L : Floquet.length (sqrt (m t))≠0 := ((T t).residual_range adm).1.trans ((T t).residual_range adm).2 |>.ne'
  rw [H.deriv];unfold cornerBracket shortArcIncrement;rw [dif_pos adm,inc]
  dsimp only [cornerStar,shortArcProduct,sub_zero,T,N,m] at *
  field_simp [L,cf,cg,(sub_pos.mpr adm.2.2.2.2).ne'];ring

private theorem increment_collect {m A B g h χ Y : ℝ} (mn : m≠0) (bn : B≠0) (cn : χ≠0)
    (sq : g^2=m*(1-m)+χ*h) (rate : g+χ*(A/B)=χ*B*Y) :
    (-B*(h+m+g*(A/B))-A*(χ*B*Y))/(2*m)=
      -B/2+B*(1-m)/(2*χ)-χ*B^3*Y^2/(2*m) := by
  have ra : B*g+χ*A=χ*B^2*Y := by field_simp [bn] at rate;linarith only [rate]
  field_simp [mn,bn,cn]
  linear_combination B*sq - (χ*B*Y+g)*ra

/-- Differentiate the period-corrected increment only at a physical
stationary point, then add the moving endpoint offset. -/
theorem corner_bracket_rate (I : Trial) {t Y : ℝ} (lo : -(π/2)<t/2) (hi : t/2<π/2)
    (adm : (angleTrial I t).Admissible) (cf : (angleTrial I t).f≠0) (cg : (angleTrial I t).g≠0)
    (off : (angleTrial I t).A-cornerStar I t=(angleTrial I t).B^2*Y)
    (critical : deriv (fun v => I.slopeLevel (angleTrial I v).z) t=0) :
    HasDerivAt (cornerBracket I) (cornerPoint I t Y).bracketRate t := by
  let T := angleTrial I t
  let x := cornerPoint I t Y
  let r := shortArcR I t
  let g := shortArcProduct 0 t+T.f*r
  let h := r^2+1-2*T.m+T.f^2+T.f*T.g+T.g^2
  have bn : T.B≠0 := div_ne_zero adm.1 T.h_pos.ne'
  have cn : x.chi≠0 := mul_ne_zero cf cg
  have mn : x.m≠0 := adm.2.2.2.1.ne'
  obtain ⟨bf,c0,c1⟩ := angle_circles T adm.1
  rw [show arctan T.z=t/2 from arctan_tan lo hi] at c0 c1
  have chord : (T.f-T.g)*r=sin (t/2-T.θ)*cos (t/2-T.θ)-sin (t/2)*cos (t/2) := by
    rw [bf];dsimp only [r,shortArcR,shortArcProduct,sub_zero]
    rw [show T.θ=I.θ from rfl];simp only [sub_zero];change T.B*((_-_)/T.B)=_;field_simp [bn]
  have sq : g^2=x.m*(1-x.m)+x.chi*h := by
    change (shortArcProduct 0 t+T.f*r)^2=T.m*(1-T.m)+T.f*T.g*(r^2+1-2*T.m+T.f^2+T.f*T.g+T.g^2)
    simpa only [shortArcProduct,sub_zero] using short_arc_square c0 (cos_sq_add_sin_sq _)
      c1 (cos_sq_add_sin_sq _) (bf ▸ bn) chord
  have M := (corner_cosine_jets I lo hi adm cf cg off).2.2
  have rate : g+x.chi*(x.A/x.B)=x.chi*x.B*x.Y := (short_arc_modulus_rate I lo hi adm).symm.trans M
  have Z := physical_short_arc_increment_rate I lo hi adm critical
  change HasDerivAt (shortArcIncrement I) ((-x.B*(h+x.m+g*(x.A/x.B))-x.A*deriv (fun v => (angleTrial I v).m) t)/(2*x.m)) t at Z
  rw [M] at Z
  have net := increment_collect mn bn cn sq rate
  have z : HasDerivAt (shortArcIncrement I) (-x.B/2+x.B*(1-x.m)/(2*x.chi)-x.chi*x.B^3*x.Y^2/(2*x.m)) t :=
    Z.congr_deriv net
  have gap := corner_gap_rate I lo hi adm cf cg off
  have axis := (short_arc_displacement_rates I lo hi).1
  have star : HasDerivAt (cornerStar I) (x.B/2-x.gapRate) t := by
    apply (axis.sub gap).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun v => by dsimp;ring)
  apply (star.add z).congr_deriv
  change x.B/2-x.gapRate+_=x.bracketRate
  dsimp only [CornerPoint.gapRate,CornerPoint.bracketRate]
  field_simp [cn,mn];ring

/-- Differentiate the fixed-target level balance at a stationary point. -/
private theorem curvature_from_rates {m B χ D L N : ℝ → ℝ} {t : ℝ} (x : CornerPoint)
    (xm : m t=x.m) (xb : B t=x.B) (xc : χ t=x.chi) (xd : D t=x.D)
    (one : 1-x.m≠0) (cn : x.chi≠0)
    (dm : HasDerivAt m x.mRate t) (db : HasDerivAt B (-x.A/2) t)
    (dc : HasDerivAt χ x.chiRate t) (dd : HasDerivAt D x.bracketRate t)
    (d2 : HasDerivAt (deriv m) x.mSecond t) (dl : DifferentiableAt ℝ L t)
    (dn : DifferentiableAt ℝ (deriv N) t) (crit : deriv N t=0)
    (balance : ∀ᶠ v in 𝓝 t, L v*deriv N v= -(m v*B v)/(2*χ v)-deriv m v*D v/(2*(1-m v))) :
    L t*deriv (deriv N) t=x.scaledCurvature := by
  have cden : 2*χ t≠0 := by rw [xc];exact mul_ne_zero (by norm_num) cn
  have mden : 2*(1-m t)≠0 := by rw [xm];exact mul_ne_zero (by norm_num) one
  have first := ((dm.mul db).neg.div (dc.const_mul 2) cden)
  have last := (d2.mul dd).div ((dm.const_sub 1).const_mul 2) mden
  have H := ((first.sub last).congr_of_eventuallyEq balance).unique (dl.hasDerivAt.mul dn.hasDerivAt)
  rw [crit,mul_zero,zero_add] at H
  rw [←H];simp only [Pi.neg_apply,Pi.mul_apply,dm.deriv,xm,xb,xc,xd]
  unfold CornerPoint.scaledCurvature
  field_simp [one,cn];ring

theorem corner_physical_curvature (I : Trial) {t Y : ℝ} (lo : -(π/2)<t/2) (hi : t/2<π/2)
    (adm : (angleTrial I t).Admissible) (cf : (angleTrial I t).f≠0) (cg : (angleTrial I t).g≠0)
    (off : (angleTrial I t).A-cornerStar I t=(angleTrial I t).B^2*Y) :
    let T := angleTrial I; let N := fun v => I.slopeLevel (T v).z
    deriv N t=0 → Floquet.length (sqrt (T t).m)*deriv (deriv N) t=(cornerPoint I t Y).scaledCurvature := by
  intro T N crit
  let m := fun v => (T v).m
  let x := cornerPoint I t Y
  obtain ⟨df,dg,dm⟩ := corner_cosine_jets I lo hi adm cf cg off
  obtain ⟨dc,d2⟩ := corner_modulus_second I lo hi adm cf cg off
  have near := regular_near I lo hi adm
  have M : DifferentiableAt ℝ m t := by
    have d := (df.pow 2).add ((((hasDerivAt_id' t).div_const 2).sin).pow 2)
    apply d.differentiableAt.congr_of_eventuallyEq
    filter_upwards [near] with v hv
    have C := (angle_circles (T v) hv.2.1).2.1
    rw [show arctan (T v).z=v/2 from arctan_tan hv.1.1 hv.1.2] at C
    exact C.symm
  have L := ((Floquet.length_derivative ((T t).modulus_mem adm)).1.comp t (M.hasDerivAt.sqrt adm.2.2.2.1.ne')).differentiableAt
  have N2 : ContDiffAt ℝ 2 N t := (canonical_level_smooth I lo hi adm).of_le (by decide)
  apply curvature_from_rates (m:=m) (B:=fun v => (T v).B) (χ:=fun v => (T v).f*(T v).g)
    (D:=cornerBracket I) (L:=fun v => Floquet.length (sqrt (m v))) (N:=N) x rfl rfl rfl rfl
    (sub_pos.mpr adm.2.2.2.2).ne' (mul_ne_zero cf cg) (M.hasDerivAt.congr_deriv dm)
    (short_arc_displacement_rates I lo hi).2 dc (corner_bracket_rate I lo hi adm cf cg off crit)
    d2 L ((N2.derivWithin (m:=1) (by decide)).differentiableAt (by decide)) crit
  filter_upwards [near,df.continuousAt.eventually_ne cf,dg.continuousAt.eventually_ne cg] with v hv f g
  exact corner_level_balance I hv.1.1 hv.1.2 hv.2 f g

end SE2Inverse.Trial.Chart

namespace JacobiConcrete.FirstCaustic
open Real Set Filter SE2Inverse.Trial.Chart

/-- Inputs of the complementary-corner evaluation, using the rationalized
positive root and reflected short amplitudes. -/
def cornerCertificatePoint (k μ η : ℝ) : CornerPoint :=
  let a := μ-η; let e := μ+η; let m := k^2
  let c := -(k*cos e); let d := -(k*cos a); let B := 2*k*sin μ*sin η
  let W := cornerOffset k a e; let Q := arcDisplacement k a e
  let R := W-(secondIntegral k e-secondIntegral k a)
  let β := bisectorBeta k; let b := R+β*(W+Q); let a₀ := m*(1-m)/(c*d)^2
  let Y := -2*a₀/(b+sqrt (b^2-4*β*a₀*B^2)); let A := W+B^2*Y
  ⟨m,A,B,c,d,-(k*sin e)*speed k e,-(k*sin a)*speed k a,Y,R+β*(A+Q)⟩

/-- Every input used to evaluate the critical curvature agrees with the
corresponding fixed-target chart quantity at the selected positive root. -/
theorem corner_certificate_coordinates (I : SE2Inverse.Trial) {t μ η : ℝ} (lo : -(π/2)<t/2)
    (hi : t/2<π/2) (adm : (angleTrial I t).Admissible) (hm : μ∈Ioc 0 (2/25)) (he : η∈Ioc 0 (1/10)) :
    let T := angleTrial I t; let k := sqrt T.m; let a := μ-η; let e := μ+η
    let x := cornerCertificatePoint k μ η
    0<T.A → deriv (fun v => I.slopeLevel (angleTrial I v).z) t=0 →
    k*sin (e-π)=T.z/T.h → k*cos (e-π)=T.f → k*sin (a+π)=T.D/T.h → k*cos (a+π)=T.g →
    T.f≠0 ∧ T.g≠0 ∧ T.A-cornerStar I t=T.B^2*x.Y ∧ cornerPoint I t x.Y=x := by
  intro T k a e x pos crit sa ca sb cb
  have hk := T.modulus_mem adm
  have km : k^2=T.m := sq_sqrt adm.2.2.2.1.le
  have cl : 0<cos a := cos_pos_of_mem_Ioo ⟨by dsimp [a];linarith [hm.1,he.2,pi_gt_three],by dsimp [a];linarith [hm.2,he.1,pi_gt_three]⟩
  have cr : 0<cos e := cos_pos_of_mem_Ioo ⟨by dsimp [e];linarith [hm.1,he.1,pi_gt_three],by dsimp [e];linarith [hm.2,he.2,pi_gt_three]⟩
  have f : T.f= -(k*cos e) := by simpa using ca.symm
  have g : T.g= -(k*cos a) := by simpa using cb.symm
  have cf : T.f≠0 := f ▸ neg_ne_zero.mpr (mul_ne_zero hk.1.ne' cr.ne')
  have cg : T.g≠0 := g ▸ neg_ne_zero.mpr (mul_ne_zero hk.1.ne' cl.ne')
  have prod : -(k*cos e)* -(k*cos a)=(k*cos a)*(k*cos e) := by ring
  have base : T.B=2*k*sin μ*sin η := by
    rw [←(T.data_spec adm.1).1,f,g];dsimp [a,e];rw [cos_add,cos_sub];ring
  have root := (corner_physical_branch I lo hi adm hm he pos sa ca sb cb).mp crit
  have A : T.A=x.A := by
    dsimp only [x,cornerCertificatePoint];rw [show -(k*cos (μ+η))* -(k*cos (μ-η))=_ from prod];exact root
  have coords := angle_trial_coordinates I lo hi
  have ct := cos_pos_of_mem_Ioo ⟨lo,hi⟩
  have cv : 0<cos (t/2-I.θ) := by
    rw [cos_sub,show cos (t/2)=1/T.h by rw [←arctan_tan lo hi];exact cos_arctan _,←coords.1]
    have H := div_pos adm.2.1 T.h_pos
    change 0<(cos I.θ+T.z*sin I.θ)/T.h at H
    convert H using 1;ring
  have speedEq {u v : ℝ} (s : -(k*sin u)=sin v) (c : 0<cos v) : speed k u=cos v := by
    nlinarith only [speed_sq k u hk.1 hk.2,sin_sq_add_cos_sq v,congrArg (fun z : ℝ => z^2) s,
      speed_pos k hk.1 hk.2 u,c]
  have s : -(k*sin e)=sin (t/2) := by simpa using sa.trans coords.1
  have u : -(k*sin a)=sin (t/2-I.θ) := by simpa using sb.trans coords.2.1
  have q : shortArcProduct 0 t= -(k*sin e)*speed k e := by rw [shortArcProduct,sub_zero,s,speedEq s ct]
  have p : shortArcProduct I.θ t= -(k*sin a)*speed k a := by rw [shortArcProduct,u,speedEq u cv]
  have star : cornerStar I t=cornerOffset k a e := by
    change shortArcProduct 0 t/T.f-shortArcProduct I.θ t/T.g=_
    rw [q,p,f,g];simp only [cornerOffset,tan_eq_sin_div_cos];field_simp [(show k≠0 from hk.1.ne'),cr.ne',cl.ne']
  have off : T.A-cornerStar I t=T.B^2*x.Y := by
    rw [star,A,base];change (cornerOffset k a e+_*x.Y)-cornerOffset k a e=_;ring
  have span : (a+π)-(e-π)∈Ioo 0 (2*π) := by dsimp [a,e];constructor <;> linarith [he.1,he.2,pi_gt_three]
  have inc := forward_increment_eq T adm span sa ca sb cb
  have comp := corner_complement_reflection hk a e
  have val := (corner_physical_coordinates I lo hi adm span sa ca sb cb (by simpa using cr.ne') (by simpa using cl.ne')).2.1
  change I.slopeLevel T.z=(T.A-arcDisplacement k (e-π) (a+π))/Floquet.length k at val
  have length : Floquet.length k≠0 := ((T.residual_range adm).1.trans (T.residual_range adm).2).ne'
  have br : cornerBracket I t=x.D := by
    rw [cornerBracket,star,shortArcIncrement,dif_pos adm]
    change cornerOffset k a e+(forwardSecondIncrement T adm+4*I.slopeLevel T.z*Floquet.E k)=_
    rw [inc,val,comp.1,comp.2,A]
    change _=cornerOffset k a e-(secondIntegral k e-secondIntegral k a)+bisectorBeta k*(x.A+arcDisplacement k a e)
    unfold bisectorBeta;field_simp [length];ring
  refine ⟨cf,cg,off,?_⟩
  change CornerPoint.mk T.m T.A T.B T.f T.g (shortArcProduct 0 t) (shortArcProduct I.θ t) x.Y (cornerBracket I t)=x
  rw [←km,A,base,f,g,q,p,br];rfl

theorem corner_certificate_curvature (I : SE2Inverse.Trial) {t μ η : ℝ} (lo : -(π/2)<t/2)
    (hi : t/2<π/2) (adm : (angleTrial I t).Admissible) (hm : μ∈Ioc 0 (2/25)) (he : η∈Ioc 0 (1/10)) :
    let T := angleTrial I t; let k := sqrt T.m; let a := μ-η; let e := μ+η
    let N := fun v => I.slopeLevel (angleTrial I v).z
    0<T.A → deriv N t=0 →
    k*sin (e-π)=T.z/T.h → k*cos (e-π)=T.f → k*sin (a+π)=T.D/T.h → k*cos (a+π)=T.g →
    deriv (deriv N) t=(cornerCertificatePoint k μ η).scaledCurvature/Floquet.length k := by
  intro T k a e N pos crit sa ca sb cb
  obtain ⟨f,g,off,value⟩ := corner_certificate_coordinates I lo hi adm hm he pos crit sa ca sb cb
  have H := corner_physical_curvature I lo hi adm f g off crit
  rw [value] at H
  apply (eq_div_iff (show Floquet.length k≠0 from ((T.residual_range adm).1.trans (T.residual_range adm).2).ne')).mpr
  simpa only [mul_comm] using H

/-- Exact semantic test for the nontrivial branch in the interval certificate. -/
theorem corner_certificate_predicate (I : SE2Inverse.Trial) {t μ η : ℝ} (lo : -(π/2)<t/2)
    (hi : t/2<π/2) (adm : (angleTrial I t).Admissible) (hm : μ∈Ioc 0 (2/25)) (he : η∈Ioc 0 (1/10)) :
    let T := angleTrial I t; let k := sqrt T.m; let a := μ-η; let e := μ+η
    let x := cornerCertificatePoint k μ η; let L := Floquet.length k
    let N := fun v => I.slopeLevel (angleTrial I v).z
    0<T.A → deriv N t=0 →
    k*sin (e-π)=T.z/T.h → k*cos (e-π)=T.f → k*sin (a+π)=T.D/T.h → k*cos (a+π)=T.g →
    ((deriv (deriv N) t<0 ∨ N t<1/2 ∧ SE2Inverse.Trial.Count.radius I<L) ↔
      (x.scaledCurvature/L<0 ∨ (x.A+arcDisplacement k a e)/L-1<1/2 ∧ sqrt (x.A^2+x.B^2)<L)) := by
  intro T k a e x L N pos crit sa ca sb cb
  have K := corner_certificate_curvature I lo hi adm hm he pos crit sa ca sb cb
  obtain ⟨cf,cg,_,eqn⟩ := corner_certificate_coordinates I lo hi adm hm he pos crit sa ca sb cb
  have A : T.A=x.A := congrArg CornerPoint.A eqn
  have B : T.B=x.B := congrArg CornerPoint.B eqn
  have R : SE2Inverse.Trial.Count.radius I=sqrt (x.A^2+x.B^2) := by
    rw [←A,←B];exact short_arc_radius I lo hi
  have eq := corner_complement_reflection (T.modulus_mem adm) a e
  have L0 : L≠0 := ((T.residual_range adm).1.trans (T.residual_range adm).2).ne'
  have val := T.residual_of_lifts adm (a:=e-π) (b:=a+π)
    (by dsimp [a,e];constructor <;> linarith [he.1,he.2,pi_gt_three]) sa ca sb cb
  have lev : N t=(x.A+arcDisplacement k a e)/L-1 := by
    have H : N t=T.physicalLevel adm := by classical unfold N SE2Inverse.Trial.slopeLevel;exact dif_pos adm
    rw [H];change (T.A-T.residual adm)/L=_
    rw [A,val,eq.2];change (x.A-(L-arcDisplacement k a e))/L=_
    field_simp [L0];ring
  change deriv (deriv N) t=x.scaledCurvature/L at K
  rw [K,R,lev]

/-- Regularity of the curvature expression as a function of its inputs.
The transverse displacement B may vanish. -/
private theorem continuous_curvature {X : Type*} [TopologicalSpace X] {z : X} (x : X → CornerPoint)
    (m : ContinuousAt (fun v => (x v).m) z) (A : ContinuousAt (fun v => (x v).A) z)
    (B : ContinuousAt (fun v => (x v).B) z) (c : ContinuousAt (fun v => (x v).c) z)
    (d : ContinuousAt (fun v => (x v).d) z) (q : ContinuousAt (fun v => (x v).q) z)
    (p : ContinuousAt (fun v => (x v).p) z) (Y : ContinuousAt (fun v => (x v).Y) z)
    (D : ContinuousAt (fun v => (x v).D) z) (mn : (x z).m≠0) (one : 1-(x z).m≠0)
    (cn : (x z).c≠0) (dn : (x z).d≠0) :
    ContinuousAt (fun v => (x v).scaledCurvature) z := by
  have two : (2:ℝ)≠0 := by norm_num
  have nc : (x z).chi≠0 := mul_ne_zero cn dn
  have ch : ContinuousAt (fun v => (x v).chi) z := c.mul d
  have cr : ContinuousAt (fun v => (x v).cRate) z := by
    unfold CornerPoint.cRate;fun_prop (disch := exact mul_ne_zero two cn)
  have dr : ContinuousAt (fun v => (x v).dRate) z := by
    unfold CornerPoint.dRate;fun_prop (disch := exact mul_ne_zero two dn)
  have dc : ContinuousAt (fun v => (x v).chiRate) z := (d.mul cr).add (c.mul dr)
  have dm : ContinuousAt (fun v => (x v).mRate) z := (ch.mul B).mul Y
  have j : ContinuousAt (fun v => (x v).J) z := by
    unfold CornerPoint.J;fun_prop (disch := first | exact pow_ne_zero _ cn | exact pow_ne_zero _ dn)
  have s : ContinuousAt (fun v => (x v).S) z := ((c.pow 2).add ch).add (d.pow 2)
  have mm : ContinuousAt (fun v => (x v).mSecond) z := by
    unfold CornerPoint.mSecond;fun_prop (disch := exact mul_ne_zero two (pow_ne_zero _ nc))
  have dd : ContinuousAt (fun v => (x v).bracketRate) z := by
    unfold CornerPoint.bracketRate
    fun_prop (disch := first | exact mul_ne_zero two nc | exact mul_ne_zero two (pow_ne_zero _ nc) | exact mul_ne_zero two mn)
  unfold CornerPoint.scaledCurvature
  fun_prop (disch := first | exact mul_ne_zero two nc | exact mul_ne_zero two (pow_ne_zero _ nc) |
    exact mul_ne_zero two one | exact mul_ne_zero two (pow_ne_zero _ one))

set_option maxHeartbeats 600000 in
/-- Joint continuity through the bisector of the analytic expression evaluated
by closed boxes. There is no physical level evaluation at B=0 in this statement. -/
theorem corner_curvature_extension {k η : ℝ} (hk : k∈Ioo 0 1) (he : η∈Ioo 0 (π/2)) :
    ContinuousAt (fun v : ℝ×ℝ×ℝ =>
      (cornerCertificatePoint v.1 v.2.1 v.2.2).scaledCurvature/Floquet.length v.1) (k,0,η) := by
  let z : ℝ×ℝ×ℝ := (k,0,η)
  let K := fun v : ℝ×ℝ×ℝ => v.1
  let a := fun v : ℝ×ℝ×ℝ => v.2.1-v.2.2
  let e := fun v : ℝ×ℝ×ℝ => v.2.1+v.2.2
  let c := fun v => -(K v*cos (e v));let d := fun v => -(K v*cos (a v))
  let B := fun v : ℝ×ℝ×ℝ => 2*K v*sin v.2.1*sin v.2.2
  let W := fun v => cornerOffset (K v) (a v) (e v)
  let Q := fun v => arcDisplacement (K v) (a v) (e v)
  let E := fun v => secondIntegral (K v) (e v)-secondIntegral (K v) (a v)
  let b := fun v => W v-E v+bisectorBeta (K v)*(W v+Q v)
  let C := fun v => K v^2*(1-K v^2)/(c v*d v)^2
  let Y := fun v => -2*C v/(b v+sqrt (b v^2-4*bisectorBeta (K v)*C v*B v^2))
  let A := fun v => W v+B v^2*Y v
  have kc : ContinuousAt K z := continuousAt_fst
  have ac : ContinuousAt a z := by dsimp [a];fun_prop
  have ec : ContinuousAt e z := by dsimp [e];fun_prop
  have H := cos_pos_of_mem_Ioo (show η∈Ioo (-(π/2)) (π/2) from ⟨by linarith [he.1,pi_pos],he.2⟩)
  have ca : cos (a z)≠0 := by simpa [a,z] using H.ne'
  have ce : cos (e z)≠0 := by simpa [e,z] using H.ne'
  have cn : c z≠0 := neg_ne_zero.mpr (mul_ne_zero hk.1.ne' ce)
  have dn : d z≠0 := neg_ne_zero.mpr (mul_ne_zero hk.1.ne' ca)
  have sp (f : ℝ×ℝ×ℝ → ℝ) (cf : ContinuousAt f z) : ContinuousAt (fun v => speed (K v) (f v)) z := by
    unfold speed;fun_prop
  have wc : ContinuousAt W z := by
    dsimp only [W,cornerOffset];exact (((continuousAt_tan.mpr ce).comp ec).mul (sp e ec)).sub (((continuousAt_tan.mpr ca).comp ac).mul (sp a ac))
  have prim (f : ℝ×ℝ×ℝ → ℝ) (cf : ContinuousAt f z) :
      ContinuousAt (fun v => secondIntegral (K v) (f v)) z ∧ ContinuousAt (fun v => firstIntegral (K v) (f v)) z := by
    have H := incomplete_integrals_smooth (z:=(k,f z)) hk
    exact ⟨H.2.continuousAt.comp (g:=fun w : ℝ×ℝ => secondIntegral w.1 w.2) (f:=fun v => (K v,f v)) (kc.prodMk cf),H.1.continuousAt.comp (g:=fun w : ℝ×ℝ => firstIntegral w.1 w.2) (f:=fun v => (K v,f v)) (kc.prodMk cf)⟩
  have ee : ContinuousAt E z := (prim e ec).1.sub (prim a ac).1
  have qq : ContinuousAt Q z := ((prim e ec).2.sub (prim e ec).1).sub ((prim a ac).2.sub (prim a ac).1)
  have len : 0<Floquet.length k := lt_of_lt_of_le (b:=π*k^2) (mul_pos pi_pos (sq_pos_of_pos hk.1)) (corner_period_bounds hk).1
  have lh : ContinuousAt Floquet.length (K z) := (Floquet.length_derivative hk).1.continuousAt
  have ll := ContinuousAt.comp (x:=z) (f:=K) (g:=Floquet.length) lh kc
  have EH : ContinuousAt Floquet.E (K z) := (hasDerivAt_completeSecond k hk.1 hk.2).continuousAt
  have EC := ContinuousAt.comp (x:=z) (f:=K) (g:=Floquet.E) EH kc
  have beta : ContinuousAt (fun v => bisectorBeta (K v)) z := by
    change ContinuousAt (fun v => 4*Floquet.E (K v)/Floquet.length (K v)) z
    exact ((continuousAt_const (y:=(4:ℝ))).mul EC).div ll len.ne'
  have w0 : 0<W z := by
    have tp := tan_pos_of_pos_of_lt_pi_div_two he.1 he.2
    simpa [W,K,z,a,e,cornerOffset,speed] using (show 0<tan η*speed k η+tan η*speed k η from add_pos (mul_pos tp (speed_pos k hk.1 hk.2 η)) (mul_pos tp (speed_pos k hk.1 hk.2 η)))
  have rem : 0≤W z-E z := by
    change 0≤cornerOffset k (0-η) (0+η)-(secondIntegral k (0+η)-secondIntegral k (0-η))
    simp only [zero_sub,zero_add];rw [corner_offset_integral hk (by linarith [he.1]) (by linarith [he.2]) he.2]
    exact mul_nonneg (by nlinarith [hk.1,hk.2]) (intervalIntegral.integral_nonneg (by linarith [he.1]) (fun t _ => div_nonneg (sq_nonneg _) (speed_pos k hk.1 hk.2 t).le))
  have q0 : 0≤Q z := by
    change 0≤arcDisplacement k (0-η) (0+η);rw [arc_density hk]
    exact intervalIntegral.integral_nonneg (by linarith [he.1]) (fun t _ => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (speed_pos k hk.1 hk.2 t).le)
  have b0 : 0<b z := add_pos_of_nonneg_of_pos rem (mul_pos (corner_period_bounds hk).2.1 (add_pos_of_pos_of_nonneg w0 q0))
  have bc : ContinuousAt b z := (wc.sub ee).add (beta.mul (wc.add qq))
  have cc : ContinuousAt c z := (kc.mul (continuous_cos.continuousAt.comp (f:=e) (g:=cos) ec)).neg
  have dc : ContinuousAt d z := (kc.mul (continuous_cos.continuousAt.comp (f:=a) (g:=cos) ac)).neg
  have BB : ContinuousAt B z := by dsimp [B,K];fun_prop
  have coeff : ContinuousAt C z := ((kc.pow 2).mul (continuousAt_const.sub (kc.pow 2))).div ((cc.mul dc).pow 2) (pow_ne_zero _ (mul_ne_zero cn dn))
  have yy : ContinuousAt Y z := by
    have disc := (bc.pow 2).sub ((((continuousAt_const (y:= (4:ℝ))).mul beta).mul coeff).mul (BB.pow 2))
    exact (continuousAt_const.mul coeff).div (bc.add disc.sqrt) (add_pos_of_pos_of_nonneg b0 (sqrt_nonneg _)).ne'
  have aa : ContinuousAt A z := wc.add ((BB.pow 2).mul yy)
  let x := fun v : ℝ×ℝ×ℝ => cornerCertificatePoint v.1 v.2.1 v.2.2
  apply ContinuousAt.div (f:=fun v => (x v).scaledCurvature) (g:=fun v => Floquet.length (K v)) _ ll len.ne'
  exact continuous_curvature x (kc.pow 2) aa BB cc dc ((kc.mul (continuous_sin.continuousAt.comp (f:=e) (g:=sin) ec)).neg.mul (sp e ec))
    ((kc.mul (continuous_sin.continuousAt.comp (f:=a) (g:=sin) ac)).neg.mul (sp a ac)) yy ((wc.sub ee).add (beta.mul (aa.add qq)))
    (pow_ne_zero 2 hk.1.ne') (by change 1-k^2≠0;nlinarith [hk.1,hk.2]) cn dn

end JacobiConcrete.FirstCaustic
