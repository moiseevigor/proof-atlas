import SE2Conjugate.PhysicalLevel
import SE2Conjugate.UmbilicCoordinates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
namespace JacobiConcrete
open Real Set
open scoped ContDiff

def arcDisplacement (k a b : ℝ) :=
  (firstIntegral k b-secondIntegral k b)-(firstIntegral k a-secondIntegral k a)

theorem arc_density {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (a b : ℝ) :
    arcDisplacement k a b =
      ∫ u in a..b, k^2*sin u^2/speed k u := by
  let q := fun u => firstIntegral k u-secondIntegral k u
  have der (u) : HasDerivAt q (k^2*sin u^2/speed k u) u := by
    apply ((hasDerivAt_firstIntegral k hk.1 hk.2 u).sub (hasDerivAt_secondIntegral k u)).congr_deriv
    have H : (speed k u)^2=1-k^2*sin u^2 := sq_sqrt (radicand_pos k hk.1 hk.2 u).le
    unfold weight
    field_simp [(speed_pos k hk.1 hk.2 u).ne']
    linarith
  have cont : Continuous (fun u => k^2*sin u^2/speed k u) :=
    Continuous.div (by fun_prop) (speed_continuous k) (fun u => (speed_pos k hk.1 hk.2 u).ne')
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => der u)
    (cont.intervalIntegrable a b)).symm

theorem arc_shift {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (a b : ℝ) (n : ℤ) :
    arcDisplacement k (a+n•(2*π)) (b+n•(2*π))=arcDisplacement k a b := by
  let f := fun u => k^2*sin u^2/speed k u
  have per : Function.Periodic f (2*π) := by intro x; simp [f,speed]
  rw [arc_density hk,arc_density hk]
  change (∫ x in a+n•(2*π)..b+n•(2*π), f x)=_
  rw [←intervalIntegral.integral_comp_add_right]
  exact intervalIntegral.integral_congr (fun x _ => per.zsmul n x)

theorem arc_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k a b : X → ℝ} {x : X} (hk : k x∈Ioo (0:ℝ) 1)
    (ck : ContDiffAt ℝ ∞ k x) (ca : ContDiffAt ℝ ∞ a x) (cb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun w => arcDisplacement (k w) (a w) (b w)) x := by
  have q (f : X → ℝ) (cf : ContDiffAt ℝ ∞ f x) :
      ContDiffAt ℝ ∞ (fun w => firstIntegral (k w) (f w)-secondIntegral (k w) (f w)) x := by
    obtain ⟨F,E⟩ := incomplete_integrals_smooth (z:=(k x,f x)) hk
    exact (F.sub E).comp x (ck.prodMk cf)
  exact (q b cb).sub (q a ca)

theorem first_full_shift {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (a : ℝ) :
    firstIntegral k (a+2*π)=firstIntegral k a+4*K k := by
  have per : Function.Periodic (weight k) (2*π) := by
    intro x; simp [weight,speed]
  rw [←integral_full_turn hk]
  simpa [firstIntegral] using
    per.intervalIntegral_add_eq_add 0 a (weight_continuous k hk.1 hk.2).intervalIntegrable

end JacobiConcrete

namespace SE2Inverse.Trial
open JacobiConcrete Real Set
variable (I : Trial)

/-- Unwrapped amplitudes of the physical forward arc, including a terminal
amplitude beyond the first full turn when the canonical phase wraps. -/
theorem residual_lifts (ha : I.Admissible) :
    ∃ a b : ℝ, b-a∈Ioo 0 (2*π) ∧
      √I.m*sin a=I.z/I.h ∧ √I.m*cos a=I.f ∧
      √I.m*sin b=I.D/I.h ∧ √I.m*cos b=I.g ∧
      I.residual ha=arcDisplacement (√I.m) a b := by
  let p := (I.phases ha).exists.choose
  obtain ⟨hp,hq,hn,ps,pc,qs,qc⟩ := (I.phases ha).exists.choose_spec
  let hk := I.modulus_mem ha
  let J := core (√I.m) hk.1 hk.2
  let δ := forwardArc (4*J.K) p.1 p.2
  have hd : δ∈Ioo 0 (4*J.K) := forwardArc_range hp hq hn.symm
  let a := amplitude (√I.m) hk.1 hk.2 p.1
  let b := amplitude (√I.m) hk.1 hk.2 (p.1+δ)
  have fA : firstIntegral _ a=p.1 := integral_amplitude ..
  have fB : firstIntegral _ b=p.1+δ := integral_amplitude ..
  have mono := firstIntegral_strictMono _ hk.1 hk.2
  have ab : a<b := mono.lt_iff_lt.mp (by rw [fA,fB]; linarith [hd.1])
  have ba : b<a+2*π := mono.lt_iff_lt.mp (by rw [fB,first_full_shift hk,fA]; have h : δ<4*K (√I.m) := hd.2; linarith)
  have hterm : J.toJacobiFull.terminalPhase p.1 (J.k*δ)=p.1+δ := by
    change p.1+J.k*δ/J.k=_; field_simp [J.k_pos.ne']
  obtain ⟨hs,hc,_⟩ := J.inverse_terminal p.1 p.2 0
  simp only [Nat.cast_zero,zero_mul,add_zero] at hs hc
  change J.s (J.toJacobiFull.terminalPhase p.1 (J.k*δ))=J.s p.2 at hs
  change J.c (J.toJacobiFull.terminalPhase p.1 (J.k*δ))=J.c p.2 at hc
  rw [hterm] at hs hc
  refine ⟨a,b,⟨by linarith,by linarith⟩,ps,pc,?_,?_,?_⟩
  · change √I.m*J.s (p.1+δ)=_; rw [hs]; exact qs
  · change √I.m*J.c (p.1+δ)=_; rw [hc]; exact qc
  · change J.k*δ/J.k+J.eps p.1-J.eps (J.toJacobiFull.terminalPhase p.1 (J.k*δ))=_
    rw [hterm,arcDisplacement,fA,fB]
    change J.k*δ/J.k+secondIntegral _ a-secondIntegral _ b=_
    field_simp [J.k_pos.ne']; ring
theorem residual_of_lifts (ha : I.Admissible) {a b : ℝ} (gap : b-a∈Ioo 0 (2*π))
    (ps : √I.m*sin a=I.z/I.h) (pc : √I.m*cos a=I.f)
    (qs : √I.m*sin b=I.D/I.h) (qc : √I.m*cos b=I.g) :
    I.residual ha=arcDisplacement (√I.m) a b := by
  obtain ⟨u,v,span,us,uc,vs,vc,eq⟩ := I.residual_lifts ha
  have hk := I.modulus_mem ha
  have A := Angle.cos_sin_inj (mul_left_cancel₀ hk.1.ne' (pc.trans uc.symm))
    (mul_left_cancel₀ hk.1.ne' (ps.trans us.symm))
  have B := Angle.cos_sin_inj (mul_left_cancel₀ hk.1.ne' (qc.trans vc.symm))
    (mul_left_cancel₀ hk.1.ne' (qs.trans vs.symm))
  have angle : ((b-a : ℝ) : Angle)=((v-u : ℝ) : Angle) := by simp only [Angle.coe_sub,A,B]
  have : Fact (0 < 2*π) := ⟨two_pi_pos⟩
  have same := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=2*π) (a:=(0:ℝ))
    (x:=b-a) (y:=v-u) (by exact ⟨gap.1.le,by linarith [gap.2]⟩)
    (by exact ⟨span.1.le,by linarith [span.2]⟩)).mp angle
  obtain ⟨n,hn⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.mp A
  have fa : a=u+n•(2*π) := by rw [zsmul_eq_mul]; linarith
  have fb : b=v+n•(2*π) := by rw [zsmul_eq_mul]; linarith
  rw [fa,fb,arc_shift hk,eq]

/-- Rotate a unit circle pair into a neighborhood of angle a. The inverse sine
then gives a continuous lift even when the original representative wraps. -/
def localLift (a c s : ℝ) := a+arcsin (s*cos a-c*sin a)

theorem localLift_spec (a c s : ℝ) (unit : c^2+s^2=1)
    (near : 0<c*cos a+s*sin a) :
    cos (localLift a c s)=c ∧ sin (localLift a c s)=s := by
  let d := c*cos a+s*sin a
  let e := s*cos a-c*sin a
  have circle : d^2+e^2=1 := by
    dsimp [d,e]; linear_combination (c^2+s^2)*sin_sq_add_cos_sq a+unit
  have co : cos (arcsin e)=d := by
    rw [cos_arcsin,show 1-e^2=d^2 by linarith,Real.sqrt_sq_eq_abs,abs_of_pos near]
  have si : sin (arcsin e)=e := sin_arcsin (by nlinarith [sq_nonneg d]) (by nlinarith [sq_nonneg d])
  change cos (a+arcsin e)=c ∧ sin (a+arcsin e)=s
  rw [cos_add,sin_add,co,si]; dsimp [d,e]
  constructor
  · linear_combination c*sin_sq_add_cos_sq a
  · linear_combination s*sin_sq_add_cos_sq a

open Filter
open scoped Topology

/-- Continuity of the physical level along arbitrary continuous families
of targets and slopes inside the admissible domain. -/
theorem continuous_physical_family {X : Type*} [TopologicalSpace X] (T : X → Trial)
    (adm : ∀ x, (T x).Admissible) (cx : Continuous fun x => (T x).x)
    (cy : Continuous fun x => (T x).y) (ct : Continuous fun x => (T x).θ)
    (cz : Continuous fun x => (T x).z) :
    Continuous (fun x => (T x).physicalLevel (adm x)) := by
  let k := fun x => √(T x).m
  have ch : Continuous fun x => (T x).h := by unfold h; fun_prop
  have cC : Continuous fun x => (T x).C := by unfold C; fun_prop
  have cD : Continuous fun x => (T x).D := by unfold D; fun_prop
  have hn x := (T x).h_pos.ne'
  have cn x := (adm x).1
  have den x : 2*(T x).C≠0 := mul_ne_zero (by norm_num) (cn x)
  have dn x : 2*(T x).C*(T x).h≠0 := mul_ne_zero (den x) (hn x)
  have cm : Continuous fun x => (T x).m := by
    unfold m
    apply Continuous.div _ _ (fun x => by positivity)
    · fun_prop (disch := exact den)
    · fun_prop
  have ck : Continuous k := cm.sqrt
  let c := fun x => (T x).f/k x
  let s := fun x => ((T x).z/(T x).h)/k x
  let d := fun x => (T x).g/k x
  let r := fun x => ((T x).D/(T x).h)/k x
  have kp x : 0<k x := ((T x).modulus_mem (adm x)).1
  have kn x := (kp x).ne'
  have cc : Continuous c := by unfold c f; fun_prop (disch := first | apply dn | apply kn)
  have cs : Continuous s := by unfold s; fun_prop (disch := first | apply hn | apply kn)
  have cd : Continuous d := by unfold d g; fun_prop (disch := first | apply dn | apply kn)
  have cr : Continuous r := by unfold r; fun_prop (disch := first | apply hn | apply kn)
  have unit (y) : c y^2+s y^2=1 ∧ d y^2+r y^2=1 := by
    have H := ((T y).data_spec (cn y)).2
    have sqk : k y^2=(T y).m := sq_sqrt (adm y).2.2.2.1.le
    dsimp only [c,s,d,r]
    constructor <;> rw [div_pow,div_pow,←add_div] <;> simp [H,sqk,(adm y).2.2.2.1.ne']
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨a,b,span,as',ac',bs',bc',_⟩ := (T x).residual_lifts (adm x)
  have ac : c x=cos a := (div_eq_iff (kn x)).mpr (by linarith only [ac'])
  have asn : s x=sin a := (div_eq_iff (kn x)).mpr (by linarith only [as'])
  have bc : d x=cos b := (div_eq_iff (kn x)).mpr (by linarith only [bc'])
  have bs : r x=sin b := (div_eq_iff (kn x)).mpr (by linarith only [bs'])
  let u := fun y => localLift a (c y) (s y)
  let v := fun y => localLift b (d y) (r y)
  have cu : Continuous u := by unfold u localLift; fun_prop
  have cv : Continuous v := by unfold v localLift; fun_prop
  have ux : u x=a := by simp [u,localLift,ac,asn,mul_comm]
  have vx : v x=b := by simp [v,localLift,bc,bs,mul_comm]
  have dot (a : ℝ) : 0<cos a*cos a+sin a*sin a := by nlinarith [sin_sq_add_cos_sq a]
  have h₁ : ∀ᶠ y in 𝓝 x, 0<c y*cos a+s y*sin a :=
    (show Continuous (fun y => c y*cos a+s y*sin a) by fun_prop).continuousAt (Ioi_mem_nhds (by change 0<c x*cos a+s x*sin a; rw [ac,asn]; exact dot a))
  have h₂ : ∀ᶠ y in 𝓝 x, 0<d y*cos b+r y*sin b :=
    (show Continuous (fun y => d y*cos b+r y*sin b) by fun_prop).continuousAt (Ioi_mem_nhds (by change 0<d x*cos b+r x*sin b; rw [bc,bs]; exact dot b))
  have gap : ∀ᶠ y in 𝓝 x, v y-u y∈Ioo 0 (2*π) :=
    (cv.sub cu).continuousAt (Ioo_mem_nhds (by simpa [vx,ux] using span.1) (by simpa [vx,ux] using span.2))
  have hk := (T x).modulus_mem (adm x)
  have prim (w : X → ℝ) (cw : Continuous w) :
      ContinuousAt (fun y => firstIntegral (k y) (w y)-secondIntegral (k y) (w y)) x := by
    obtain ⟨F,E⟩ := incomplete_integrals_smooth (z:=(k x,w x)) hk
    exact (F.continuousAt.sub E.continuousAt).comp (f := fun y => (k y,w y)) (ck.prodMk cw).continuousAt
  have arc := (prim v cv).sub (prim u cu)
  have ca : Continuous fun y => (T y).A := by unfold A; fun_prop (disch := apply hn)
  have drift : ContinuousAt (fun y => Floquet.length (k y)) x := (Floquet.length_derivative hk).1.continuousAt.comp (f:=k) ck.continuousAt
  have q := (T x).residual_range (adm x)
  apply ((ca.continuousAt.sub arc).div drift (q.1.trans q.2).ne').congr_of_eventuallyEq
  filter_upwards [h₁,h₂,gap] with y H G gap
  obtain ⟨uc,us⟩ := localLift_spec a (c y) (s y) (unit y).1 H
  obtain ⟨vc,vs⟩ := localLift_spec b (d y) (r y) (unit y).2 G
  have eq := (T y).residual_of_lifts (adm y) gap
    (by change k y*sin (u y)=_; rw [show sin (u y)=s y from us]; dsimp [s]; field_simp [kn y])
    (by change k y*cos (u y)=_; rw [show cos (u y)=c y from uc]; dsimp [c]; field_simp [kn y])
    (by change k y*sin (v y)=_; rw [show sin (v y)=r y from vs]; dsimp [r]; field_simp [kn y])
    (by change k y*cos (v y)=_; rw [show cos (v y)=d y from vc]; dsimp [d]; field_simp [kn y])
  unfold physicalLevel; rw [eq]; rfl

theorem continuous_slopeLevel :
    ContinuousOn I.slopeLevel {z | ({I with z:=z}).Admissible} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let T := fun z : {z : ℝ // ({I with z:=z}).Admissible} => ({I with z:=z.val})
  have H := continuous_physical_family T (fun z => z.property) continuous_const continuous_const
    continuous_const continuous_subtype_val
  apply H.congr
  intro z
  simp [slopeLevel,T,z.property]

theorem physical_superlevel_compact {ell : ℝ} (he : 0<ell)
    (heading : |I.θ|<π) (hs : sin I.θ≠0)
    (seam : I.x*cos (I.θ/2)+I.y*sin (I.θ/2)≠0) :
    IsCompact {z | ({I with z:=z}).Admissible ∧ ell≤I.slopeLevel z} :=
  I.compact_physical_superlevel he heading hs seam I.continuous_slopeLevel
def slopeDomain := {z : ℝ | ({I with z:=z}).Admissible}

theorem slopeDomain_open : IsOpen I.slopeDomain := by
  let T := fun z : ℝ => {I with z:=z}
  let u := fun z => (T z).C^2+(T z).D^2-z^2
  have eq : I.slopeDomain = {z | (T z).C≠0} ∩ {z | 0<cos I.θ+z*sin I.θ} ∩
      {z | 0<I.x*z-I.y} ∩ {z | (u z-2*(T z).C)*(u z+2*(T z).C)<0} := by
    ext z
    change (T z).Admissible ↔ _
    simp only [mem_inter_iff,mem_setOf_eq,and_assoc]
    exact (T z).admissible_factor_signs
  rw [eq]
  have Cc : Continuous fun z => (T z).C := by dsimp [T,C]; fun_prop
  have cu : Continuous u := by dsimp [u,T,C,D]; fun_prop
  exact (((isOpen_ne_fun Cc continuous_const).inter
    (isOpen_lt continuous_const (by fun_prop))).inter
    (isOpen_lt continuous_const (by fun_prop))).inter
    (isOpen_lt (by fun_prop) continuous_const)

theorem physical_component_compact {ell z : ℝ} (he : 0<ell)
    (heading : |I.θ|<π) (hs : sin I.θ≠0)
    (seam : I.x*cos (I.θ/2)+I.y*sin (I.θ/2)≠0) (hz : z∈I.slopeDomain) :
    IsCompact {u ∈ connectedComponentIn I.slopeDomain z | ell≤I.slopeLevel u} := by
  let S := {u ∈ I.slopeDomain | ell≤I.slopeLevel u}
  have compact : IsCompact S := I.physical_superlevel_compact he heading hs seam
  let f : I.slopeDomain → ℝ := Subtype.val
  have sub : S ⊆ range f := fun u hu => ⟨⟨u,hu.1⟩,rfl⟩
  have pre := Topology.IsInducing.subtypeVal.isCompact_preimage' compact sub
  let p : I.slopeDomain := ⟨z,hz⟩
  have img := (pre.inter_right (isClosed_connectedComponent (x:=p))).image continuous_subtype_val
  convert img using 1
  symm
  ext u
  rw [connectedComponentIn_eq_image hz]
  constructor
  · rintro ⟨v,⟨hv,comp⟩,rfl⟩
    exact ⟨⟨v,comp,rfl⟩,hv.2⟩
  · rintro ⟨⟨v,hv,rfl⟩,lev⟩
    exact ⟨v,⟨⟨v.property,lev⟩,hv⟩,rfl⟩

theorem component_not_constant_positive {ell z : ℝ} (he : 0<ell)
    (heading : |I.θ|<π) (hs : sin I.θ≠0)
    (seam : I.x*cos (I.θ/2)+I.y*sin (I.θ/2)≠0) (hz : z∈I.slopeDomain) :
    ∃ u∈connectedComponentIn I.slopeDomain z, I.slopeLevel u<ell := by
  let U := connectedComponentIn I.slopeDomain z
  have compact := I.physical_component_compact he heading hs seam hz
  by_contra! h
  have eq : {u∈U | ell≤I.slopeLevel u}=U := Set.ext fun u => ⟨And.left,fun hu => ⟨hu,h u hu⟩⟩
  change IsCompact {u∈U | ell≤I.slopeLevel u} at compact
  rw [eq] at compact
  have op : IsOpen U := I.slopeDomain_open.connectedComponentIn
  have ne : U.Nonempty := ⟨z,mem_connectedComponentIn hz⟩
  have all := (isClopen_iff.mp ⟨compact.isClosed,op⟩).resolve_left ne.ne_empty
  rw [all] at compact
  exact not_bddAbove_univ compact.bddAbove

theorem finite_component_of_analytic {ell z : ℝ} (he : 0<ell)
    (heading : |I.θ|<π) (hs : sin I.θ≠0)
    (seam : I.x*cos (I.θ/2)+I.y*sin (I.θ/2)≠0) (hz : z∈I.slopeDomain)
    (an : AnalyticOnNhd ℝ I.slopeLevel (connectedComponentIn I.slopeDomain z)) :
    {u∈connectedComponentIn I.slopeDomain z | I.slopeLevel u=ell}.Finite :=
  finite_analytic_level I.slopeDomain_open.connectedComponentIn isPreconnected_connectedComponentIn
    an (I.physical_component_compact he heading hs seam hz)
end SE2Inverse.Trial
