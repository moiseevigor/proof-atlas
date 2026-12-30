import SE2Conjugate.SeparatrixCurvature
import SE2Conjugate.RadialMinimum
import Mathlib.Analysis.Convex.Deriv

noncomputable section
namespace SE2Inverse.Separatrix
open Set Real

private theorem profile_positive {p : ℝ} (hp : 0<p) : 0<profile p := by
    have sp := sinh_pos_iff.mpr hp
    have t (z : ℝ) := (((hasDerivAt_id' z).mul (hasDerivAt_cosh z)).sub (hasDerivAt_sinh z)).congr_deriv
      (show _=z*sinh z by ring)
    have mono := strictMonoOn_of_deriv_pos (convex_Ici (0:ℝ))
      (fun z _ => (t z).continuousAt.continuousWithinAt) (fun z hz => by
        have h : 0<z := by simpa only [interior_Ici,mem_Ioi] using hz
        rw [(t z).deriv];exact mul_pos h (sinh_pos_iff.mpr h))
    have v := mono (show (0:ℝ)∈Ici 0 from le_refl (0:ℝ)) hp.le hp
    apply sub_pos.mpr ((one_lt_div sp).mpr ?_)
    simpa using v

private def rate (p : ℝ) := (sinh p*cosh p-p)/(sinh p)^2
private def weight (w p : ℝ) := w^2/(sinh p)^2*profile p

private theorem rate_derivative (p : ℝ) (hp : 0<p) : HasDerivAt rate (2*profile p/(sinh p)^2) p := by
  have sp := (sinh_pos_iff.mpr hp).ne'
  apply (((((hasDerivAt_sinh p).mul (hasDerivAt_cosh p)).sub (hasDerivAt_id' p))).div
    ((hasDerivAt_sinh p).pow 2) (pow_ne_zero 2 sp)).congr_deriv
  unfold profile
  simp only [Pi.pow_apply,Pi.sub_apply,Pi.mul_apply]
  field_simp [sp]
  ring_nf
  rw [cosh_sq]
  ring

private theorem rate_rises : StrictMonoOn rate (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun p hp => (rate_derivative p hp).continuousAt.continuousWithinAt)
  intro p h
  have hp : 0<p := interior_subset h
  rw [(rate_derivative p hp).deriv]
  exact div_pos (mul_pos (by norm_num) (profile_positive hp)) (sq_pos_of_pos (sinh_pos_iff.mpr hp))

private theorem weight_derivative (w : ℝ) (p : ℝ) (hp : 0<p) : HasDerivAt (weight w)
    (w^2/(sinh p)^2*(cosh p/sinh p-p/(sinh p)^2-2*profile p*(cosh p/sinh p))) p := by
  have sp := (sinh_pos_iff.mpr hp).ne'
  apply (((hasDerivAt_const p (w^2)).div ((hasDerivAt_sinh p).pow 2)
    (pow_ne_zero 2 sp)).mul (profile_rate hp).1).congr_deriv
  simp only [Pi.pow_apply,Pi.div_apply]
  field_simp [sp];ring

private theorem weight_falls {w : ℝ} (hw : 0<w) : StrictAntiOn (weight w) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun p hp => (weight_derivative w p hp).continuousAt.continuousWithinAt)
  intro p h
  have hp : 0<p := interior_subset h
  rw [(weight_derivative w p hp).deriv]
  exact mul_neg_of_pos_of_neg (div_pos (sq_pos_of_pos hw) (sq_pos_of_pos (sinh_pos_iff.mpr hp)))
    (radial_bracket_neg hp)

private theorem height_rate_formula (V : ℝ) {w : ℝ} (hw : 0<w) :
    let p := parameter V w hw
    deriv (fun v => height v w hw) V = w*(rate p * (V/p)/(1+weight w p)) := by
  dsimp only
  let f := fun v => parameter v w hw
  let p := f V
  have root (v : ℝ) : level v w (f v)=1 := (graph_root_unique v hw).choose_spec.1.2
  have hp : 0<p := (graph_root_unique V hw).choose_spec.1.1
  have sp := sinh_pos_iff.mpr hp
  have J := (root_analytic V hw).differentiableAt.hasFDerivAt.comp_hasDerivAt V
    ((hasDerivAt_id' V).prodMk (hasDerivAt_const V w))
  have D : DifferentiableAt ℝ f V := by
    simpa [f,Function.comp_def,rootAt,hw] using J.differentiableAt
  let d := deriv f V
  have F : HasDerivAt f d V := D.hasDerivAt
  have sh : HasDerivAt (fun v => sinh (f v)) (cosh p*d) V := (hasDerivAt_sinh (f V)).comp V F
  have implicit := ((((hasDerivAt_id' V).pow 2).div (F.pow 2) (sq_pos_of_pos hp).ne').add
    ((hasDerivAt_const V (w^2)).div (sh.pow 2) (sq_pos_of_pos sp).ne'))
  have const : (fun v : ℝ => level v w (f v))=fun _ => 1 := funext root
  have dz := implicit.unique (show HasDerivAt (fun v => level v w (f v)) 0 V by rw [const];exact hasDerivAt_const _ _)
  let a := w^2/(sinh p)^2
  have A : 0<a := div_pos (sq_pos_of_pos hw) (sq_pos_of_pos sp)
  have eq : V^2/p^2+a=1 := root V
  have Ppos := profile_positive hp
  have ident : d*(1+a*profile p)=V/p := by
    change (2*V^(2-1)*1*(p^2)-V^2*(2*p^(2-1)*d))/(p^2)^2+
      (0*(sinh p)^2-w^2*(2*(sinh p)^(2-1)*(cosh p*d)))/((sinh p)^2)^2=0 at dz
    rw [←eq];dsimp [a,profile]
    field_simp [sp.ne',hp.ne'] at dz ⊢
    apply mul_left_cancel₀ (show 2*p*sinh p≠0 by positivity)
    linear_combination -dz
  have H := (profile_rate hp).1.comp V F
  have answer : HasDerivAt (fun v => height v w hw) _ V := H.const_mul w
  rw [answer.deriv]
  change w*(rate p*d)=w*(rate p*(V/p)/(1+a*profile p))
  rw [←ident]
  field_simp [show 1+a*profile p≠0 by positivity]

/-- The derivative of the positive-radius boundary height strictly increases. -/
theorem radial_height_slope_rises {w : ℝ} (hw : 0<w) :
    StrictMonoOn (deriv (fun v => height v w hw)) (Ioi 0) := by
  intro x hx y hy xy
  have x0 : 0<x := hx
  have y0 : 0<y := hy
  let p := parameter x w hw
  let q := parameter y w hw
  have P := (graph_root_unique x hw).choose_spec.1
  have Q := (graph_root_unique y hw).choose_spec.1
  change 0<p ∧ x^2/p^2+w^2/(sinh p)^2=1 at P
  change 0<q ∧ y^2/q^2+w^2/(sinh q)^2=1 at Q
  have pq : p<q := by
    by_contra! h
    have H := (level_decreases y hw).antitoneOn Q.1 P.1 h
    change y^2/p^2+w^2/(sinh p)^2 ≤ y^2/q^2+w^2/(sinh q)^2 at H
    have sq := div_lt_div_of_pos_right (sq_lt_sq' (by linarith) xy) (sq_pos_of_pos P.1)
    linarith only [sq,H,P.2,Q.2]
  have sp := sinh_pos_iff.mpr P.1
  have sq := sinh_lt_sinh.mpr pq
  have drop := div_lt_div_of_pos_left (sq_pos_of_pos hw) (sq_pos_of_pos sp)
    (sq_lt_sq' (by linarith) sq)
  have ratio : x/p<y/q := by
    have lt : (x/p)^2<(y/q)^2 := by rw [div_pow,div_pow];linarith only [P.2,Q.2,drop]
    exact lt_of_not_ge (fun h => (not_le.mpr lt) (pow_le_pow_left₀ (div_pos y0 Q.1).le h 2))
  have pos : 0<weight w q := mul_pos (div_pos (sq_pos_of_pos hw)
    (sq_pos_of_pos (sinh_pos_iff.mpr Q.1))) (profile_positive Q.1)
  have anti := weight_falls hw P.1 Q.1 pq
  have num := mul_lt_mul_of_pos_right (rate_rises P.1 Q.1 pq) (div_pos x0 P.1)
  have num' := mul_lt_mul_of_pos_left ratio (profile_rate Q.1).2.1
  rw [height_rate_formula x hw,height_rate_formula y hw]
  apply mul_lt_mul_of_pos_left _ hw
  change rate p*(x/p)/(1+weight w p)<rate q*(y/q)/(1+weight w q)
  exact (div_lt_div_of_pos_right (num.trans num') (by linarith)).trans
    (div_lt_div_of_pos_left (mul_pos (profile_rate Q.1).2.1 (div_pos y0 Q.1))
      (by linarith) (by linarith))

private theorem height_diff (V : ℝ) {w : ℝ} (hw : 0<w) :
    DifferentiableAt ℝ (fun v => height v w hw) V := by
  have H := (height_analytic V hw).differentiableAt.hasFDerivAt.comp_hasDerivAt V
    ((hasDerivAt_id' V).prodMk (hasDerivAt_const V w))
  simpa [Function.comp_def,heightAt,rootAt,hw,height] using H.differentiableAt

/-- Evenness extends the positive-axis slope comparison across the origin. -/
theorem signed_height_strict_convex {w : ℝ} (hw : 0<w) :
    StrictConvexOn ℝ univ (fun v => height v w hw) := by
  let f := fun v => height v w hw
  have odd (x : ℝ) : deriv f (-x) = -deriv f x := by
    have H := deriv_comp_neg f x
    rw [show (fun y => f (-y))=f from funext (fun y => height_even y hw)] at H
    linarith
  have pos (x : ℝ) (hx : 0<x) : 0<deriv f x :=
    (height_slope_bound (V:=x/2) (by linarith) hw).1.trans_lt
      (radial_height_slope_rises hw (a:=x/2) (b:=x) (by exact half_pos hx) hx (by linarith))
  have hz : deriv f 0=0 := (height_horizontal hw).deriv
  have mono : StrictMono (deriv f) := by
    intro x y xy
    rcases lt_trichotomy x 0 with neg|rfl|xp
    · have dx := pos (-x) (neg_pos.mpr neg)
      rw [odd] at dx
      rcases lt_trichotomy y 0 with yn|rfl|yp
      · have comp := radial_height_slope_rises hw (a:=-y) (b:=-x) (neg_pos.mpr yn) (neg_pos.mpr neg) (neg_lt_neg xy)
        change deriv f (-y)<deriv f (-x) at comp
        rw [odd,odd] at comp
        linarith
      · linarith
      · linarith [pos y yp]
    · simpa only [hz] using pos y xy
    · exact radial_height_slope_rises hw xp (xp.trans xy) xy
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_univ)
    (fun x _ => (height_diff x hw).continuousAt.continuousWithinAt)
  exact mono.strictMonoOn _

private theorem gap_rate_falls (b : ℝ) {w : ℝ} (hw : 0<w) :
    StrictAntiOn (deriv (radialGap b w hw)) (Ioi 0) := by
  have rate' (x : ℝ) : deriv (radialGap b w hw) x=b-deriv (fun v => height v w hw) x := by
    have D := (((hasDerivAt_id' x).const_mul b).sub (height_diff x hw).hasDerivAt).deriv
    change deriv (radialGap b w hw) x = b*1-_ at D
    simpa only [mul_one] using D
  intro x hx y hy xy
  rw [rate',rate']
  exact sub_lt_sub_left (radial_height_slope_rises hw hx hy xy) b

private theorem gap_cont (b : ℝ) {w : ℝ} (hw : 0<w) : Continuous (radialGap b w hw) :=
  (continuous_const.mul continuous_id).sub (continuous_iff_continuousAt.mpr (fun x => (height_diff x hw).continuousAt))

/-- The two intermediate crossings are transverse and delimit the entire positive interval. -/
theorem radial_intermediate_exact {w c b : ℝ} (hw : 0<w) (hc : 0<c)
    (pos : 0<raySlope w hw c) (hb : raySlope w hw c<b) (hbw : b<w) :
    let g := radialGap b w hw
    ∃ L R : ℝ, 0<L ∧ L<c ∧ c<R ∧ 0<deriv g L ∧ deriv g R<0 ∧
      ∀ V : ℝ, 0<V → (g V=0 ↔ V=L ∨ V=R) ∧ (0<g V ↔ L<V ∧ V<R) := by
  intro g
  obtain ⟨L,R,hL,Lc,cR,zL,zR⟩ := ray_two_intersections hw hc pos hb hbw
  obtain ⟨z,hz,d⟩ := exists_deriv_eq_zero (Lc.trans cR) (gap_cont b hw).continuousOn (zL.trans zR.symm)
  have zpos := hL.trans hz.1
  have down := gap_rate_falls b hw
  have inc : StrictMonoOn g (Ioc 0 z) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) (gap_cont b hw).continuousOn
    intro x hx
    rw [interior_Ioc] at hx
    exact lt_of_le_of_lt d.ge (down hx.1 zpos hx.2)
  have dec : StrictAntiOn g (Ici z) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (gap_cont b hw).continuousOn
    intro x hx
    rw [interior_Ici] at hx
    exact lt_of_lt_of_le (down zpos (zpos.trans hx) hx) d.le
  refine ⟨L,R,hL,Lc,cR,d.ge.trans_lt (down hL zpos hz.1),
    (down zpos (hc.trans cR) hz.2).trans_le d.le,?_⟩
  intro V hV
  change g L=0 at zL
  change g R=0 at zR
  by_cases side : V≤z
  · have eq := inc.eq_iff_eq (show V∈Ioc 0 z from ⟨hV,side⟩) ⟨hL,hz.1.le⟩
    have lt := inc.lt_iff_lt (show L∈Ioc 0 z from ⟨hL,hz.1.le⟩) ⟨hV,side⟩
    rw [zL] at eq lt
    simp [eq,lt,(side.trans_lt hz.2).ne,side.trans_lt hz.2]
  · have zv := le_of_lt (lt_of_not_ge side)
    have eq := dec.eq_iff_eq (show V∈Ici z from zv) hz.2.le
    have lt := dec.lt_iff_gt (show R∈Ici z from hz.2.le) zv
    rw [zR] at eq lt
    simp [eq,lt,(hz.1.trans_le zv).ne',(hz.1.trans_le zv),eq_comm]

/-- A ray of minimum slope touches the boundary at exactly one positive radius. -/
theorem radial_contact_exact {w : ℝ} (hw : 0<w) :
    ∃ c : ℝ, 0<c ∧ 0<raySlope w hw c ∧ raySlope w hw c<w ∧
      IsMinOn (raySlope w hw) (Ioi 0) c ∧
      ∀ V : ℝ, 0<V → (raySlope w hw V=raySlope w hw c ↔ V=c) ∧
        (radialGap (raySlope w hw c) w hw V=0 ↔ V=c) := by
  obtain ⟨c,hc,pos,upper,mn,_⟩ := ray_slope_minimum hw
  let b := raySlope w hw c
  let g := radialGap b w hw
  have zero : g c=0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hc.ne')
  have top (x : ℝ) (hx : 0<x) : g x≤0 := sub_nonpos.mpr ((le_div_iff₀ hx).mp (mn hx))
  have stationary (x : ℝ) (hx : 0<x) (eq : g x=0) : deriv g x=0 := by
    have mx : IsMaxOn g (Ioi 0) x := fun v hv => (top v hv).trans_eq eq.symm
    exact (mx.isLocalMax (Ioi_mem_nhds hx)).deriv_eq_zero
  refine ⟨c,hc,pos,upper,mn,?_⟩
  intro V hV
  have single : g V=0 ↔ V=c := ⟨fun h => (gap_rate_falls b hw).injOn hV hc
    ((stationary V hV h).trans (stationary c hc zero).symm),fun h => h ▸ zero⟩
  refine ⟨?_,single⟩
  constructor
  · intro h
    apply single.mp
    exact sub_eq_zero.mpr ((div_eq_iff hV.ne').mp h).symm
  · rintro rfl
    rfl

/-- The polar slope strictly decreases before its minimum and strictly increases after it. -/
theorem ray_slope_branches {w : ℝ} (hw : 0<w) :
    ∃ c : ℝ, 0<c ∧ IsMinOn (raySlope w hw) (Ioi 0) c ∧
      StrictAntiOn (raySlope w hw) (Ioc 0 c) ∧ StrictMonoOn (raySlope w hw) (Ici c) := by
  obtain ⟨c,hc,_,_,mn,only⟩ := radial_contact_exact hw
  let f := fun V => height V w hw
  have below {x y z b : ℝ} (hy : 0<y) (xy : x<y) (yz : y<z)
      (hx : f x≤b*x) (hz : f z≤b*z) : raySlope w hw y<b := by
    apply (div_lt_iff₀ hy).mpr
    change f y<b*y
    by_contra! h
    have H := (signed_height_strict_convex hw).slope_strict_mono_adjacent (mem_univ x) (mem_univ z) xy yz
    change (f y-f x)/(y-x)<(f z-f y)/(z-y) at H
    have A : b≤(f y-f x)/(y-x) := (le_div_iff₀ (sub_pos.mpr xy)).mpr (by linarith)
    have B : (f z-f y)/(z-y)≤b := (div_le_iff₀ (sub_pos.mpr yz)).mpr (by linarith)
    linarith
  refine ⟨c,hc,mn,?_,?_⟩
  · intro x hx y hy xy
    rcases hy.2.lt_or_eq with yc|rfl
    · exact below hy.1 xy yc (le_of_eq (div_mul_cancel₀ _ hx.1.ne').symm)
        ((div_le_iff₀ hc).mp (mn hx.1))
    · exact (mn hx.1).lt_of_ne (fun h => xy.ne ((only x hx.1).1.mp h.symm))
  · intro x hx y hy xy
    have y0 := hc.trans_le (show c≤y from hy)
    rcases (show c≤x from hx).lt_or_eq with cx|rfl
    · exact below (hc.trans cx) cx xy ((div_le_iff₀ hc).mp (mn y0))
        (le_of_eq (div_mul_cancel₀ _ y0.ne').symm)
    · exact (mn y0).lt_of_ne (fun h => xy.ne ((only y y0).1.mp h.symm).symm)

/-- The rise in V/p gives strictly positive curvature even at V=0. -/
theorem radial_height_curvature {w V : ℝ} (hw : 0<w) (hV : 0≤V) :
    0 < deriv (deriv (fun x => height x w hw)) V := by
  let P := fun x => parameter x w hw
  let p := P V
  have hp : 0<p := (graph_root_unique V hw).choose_spec.1.1
  have sp := sinh_pos_iff.mpr hp
  have D := (root_analytic V hw).differentiableAt.hasFDerivAt.comp_hasDerivAt V
    ((hasDerivAt_id' V).prodMk (hasDerivAt_const V w))
  have Dp : DifferentiableAt ℝ P V := by
    simpa [P,Function.comp_def,rootAt,hw] using D.differentiableAt
  let d := deriv P V
  have dp : HasDerivAt P d V := Dp.hasDerivAt
  have hc : 0<weight w p := mul_pos (div_pos (sq_pos_of_pos hw) (sq_pos_of_pos sp)) (profile_positive hp)
  have den : 0<1+weight w p := by linarith
  have hrate : 0<rate p := (profile_rate hp).2.1
  have inner := (profile_rate hp).1.comp V dp
  have first : HasDerivAt (fun x => height x w hw) (w*(rate p*d)) V :=
    inner.const_mul w
  have id := first.deriv.symm.trans (height_rate_formula V hw)
  change w*(rate p*d)=w*(rate p*(V/p)/(1+weight w p)) at id
  have dval : d=(V/p)/(1+weight w p) := by
    apply mul_left_cancel₀ hrate.ne'
    rw [←mul_div_assoc]
    exact mul_left_cancel₀ hw.ne' id
  have d0 : 0≤d := dval ▸ div_nonneg (div_nonneg hV hp.le) den.le
  have vp := (le_abs_self V).trans_lt (parameter_bounds V hw).1
  change V<p at vp
  have d1 : d<1 := by rw [dval];apply (div_lt_one den).mpr;linarith [(div_lt_one hp).mpr vp]
  have ratio := (hasDerivAt_id' V).div dp hp.ne'
  have r := (rate_derivative p hp).comp V dp
  have q := (weight_derivative w p hp).comp V dp
  have derivative := (((r.mul ratio).div (q.const_add 1) den.ne').const_mul w).deriv
  have slope := funext (fun x => height_rate_formula x hw)
  rw [slope]
  change deriv (fun x => w*(rate (P x)*(x/P x)/(1+weight w (P x)))) V =
    _ at derivative
  rw [derivative]
  change 0<w*((((2*profile p/(sinh p)^2*d)*(V/p)+rate p*((1*p-V*d)/p^2))*(1+weight w p)
    -(rate p*(V/p))*(w^2/(sinh p)^2*(cosh p/sinh p-p/(sinh p)^2-2*profile p*(cosh p/sinh p))*d))
    /(1+weight w p)^2)
  have dv : 0<1*p-V*d := by nlinarith only [vp,mul_nonneg hV (sub_nonneg.mpr d1.le)]
  have left := mul_pos hrate (div_pos dv (sq_pos_of_pos hp))
  have extra := mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (profile_positive hp).le)
    (sq_nonneg (sinh p))) d0) (div_nonneg hV hp.le)
  have neg := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (sq_nonneg w) (sq_nonneg (sinh p))) (radial_bracket_neg hp).le) d0
  have positive := mul_pos (add_pos_of_nonneg_of_pos extra left) den
  have nonpos := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hrate.le (div_nonneg hV hp.le)) neg
  exact mul_pos hw (div_pos (sub_pos.mpr (nonpos.trans_lt positive)) (sq_pos_of_pos den))

end SE2Inverse.Separatrix
