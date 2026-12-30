import SE2Conjugate.CompactTargetFamily
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

noncomputable section
namespace SE2Inverse.Trial
open Real Set Filter JacobiConcrete
open scoped Topology ContDiff

/-- Order-parametric local chart: all regularity beyond that of the two elliptic
primitives follows from algebra, elementary angle lifts and the forward arc. -/
theorem level_chart_regularity {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → Trial} {x : X} {n : ℕ∞ω} (ha : (T x).Admissible)
    (cx : ContDiffAt ℝ n (fun y => (T y).x) x) (cy : ContDiffAt ℝ n (fun y => (T y).y) x)
    (ct : ContDiffAt ℝ n (fun y => (T y).θ) x) (cz : ContDiffAt ℝ n (fun y => (T y).z) x)
    (prim : ∀ a : ℝ, ContDiffAt ℝ n (fun w : ℝ×ℝ => firstIntegral w.1 w.2)
        (√(T x).m,a) ∧ ContDiffAt ℝ n (fun w : ℝ×ℝ => secondIntegral w.1 w.2) (√(T x).m,a)) :
    ContDiffAt ℝ n (fun y => (T y).slopeLevel (T y).z) x := by
  classical
  let k := fun y => √(T y).m
  have hn := (T x).h_pos.ne'
  have cn := ha.1
  have den : 2*(T x).C≠0 := mul_ne_zero (by norm_num) cn
  have dn := mul_ne_zero den hn
  have ch : ContDiffAt ℝ n (fun y => (T y).h) x := by unfold h; fun_prop (disch := positivity)
  have cC : ContDiffAt ℝ n (fun y => (T y).C) x := by unfold C; fun_prop
  have cD : ContDiffAt ℝ n (fun y => (T y).D) x := by unfold D; fun_prop
  have cm : ContDiffAt ℝ n (fun y => (T y).m) x := by
    unfold m; fun_prop (disch := first | exact den | positivity)
  have ck : ContDiffAt ℝ n k x := cm.sqrt ha.2.2.2.1.ne'
  have hk := (T x).modulus_mem ha
  have kn : k x≠0 := hk.1.ne'
  let c := fun y => (T y).f/k y
  let s := fun y => ((T y).z/(T y).h)/k y
  let d := fun y => (T y).g/k y
  let r := fun y => ((T y).D/(T y).h)/k y
  have cc : ContDiffAt ℝ n c x := by unfold c f; fun_prop (disch := assumption)
  have cs : ContDiffAt ℝ n s x := by unfold s; fun_prop (disch := assumption)
  have cd : ContDiffAt ℝ n d x := by unfold d g; fun_prop (disch := assumption)
  have cr : ContDiffAt ℝ n r x := by unfold r; fun_prop (disch := assumption)
  have ad : ∀ᶠ y in 𝓝 x, (T y).Admissible := by
    have H := ha
    obtain ⟨hc,hh,hp,hm⟩ := H
    have cg : ContinuousAt (fun y => cos (T y).θ+(T y).z*sin (T y).θ) x :=
      ((continuous_cos.continuousAt.comp ct.continuousAt).add (cz.continuousAt.mul (continuous_sin.continuousAt.comp ct.continuousAt)))
    have cp := (cx.continuousAt.mul cz.continuousAt).sub cy.continuousAt
    filter_upwards [cC.continuousAt.eventually_ne hc,cg (Ioi_mem_nhds hh),
      cp (Ioi_mem_nhds hp),cm.continuousAt (Ioo_mem_nhds hm.1 hm.2)] with y a b e f
    exact ⟨a,b,e,f⟩
  have unit (y) (ay : (T y).Admissible) : c y^2+s y^2=1 ∧ d y^2+r y^2=1 := by
    have H := ((T y).data_spec ay.1).2
    have sqk : k y^2=(T y).m := sq_sqrt ay.2.2.2.1.le
    dsimp only [c,s,d,r]
    constructor <;> rw [div_pow,div_pow,←add_div] <;> simp [H,sqk,ay.2.2.2.1.ne']
  obtain ⟨a,b,span,as',ac',bs',bc',_⟩ := (T x).residual_lifts ha
  have ac : c x=cos a := (div_eq_iff kn).mpr (by linarith only [ac'])
  have asn : s x=sin a := (div_eq_iff kn).mpr (by linarith only [as'])
  have bc : d x=cos b := (div_eq_iff kn).mpr (by linarith only [bc'])
  have bs : r x=sin b := (div_eq_iff kn).mpr (by linarith only [bs'])
  let u := fun y => localLift a (c y) (s y)
  let v := fun y => localLift b (d y) (r y)
  have lift (A : ℝ) (C S : X → ℝ) (hc : ContDiffAt ℝ n C x) (hs : ContDiffAt ℝ n S x)
      (cx : C x=cos A) (sx : S x=sin A) :
      ContDiffAt ℝ n (fun y => localLift A (C y) (S y)) x := by
    have zero : S x*cos A-C x*sin A=0 := by rw [cx,sx]; ring
    apply contDiffAt_const.add
    apply (contDiffAt_arcsin (by rw [zero]; norm_num) (by rw [zero]; norm_num)).comp x
    exact (hs.mul contDiffAt_const).sub (hc.mul contDiffAt_const)
  have cu : ContDiffAt ℝ n u x := lift a c s cc cs ac asn
  have cv : ContDiffAt ℝ n v x := lift b d r cd cr bc bs
  have ux : u x=a := by simp [u,localLift,ac,asn,mul_comm]
  have vx : v x=b := by simp [v,localLift,bc,bs,mul_comm]
  have dot (a : ℝ) : 0<cos a*cos a+sin a*sin a := by nlinarith [sin_sq_add_cos_sq a]
  have h₁ : ∀ᶠ y in 𝓝 x, 0<c y*cos a+s y*sin a :=
    ((cc.mul contDiffAt_const).add (cs.mul contDiffAt_const)).continuousAt
      (Ioi_mem_nhds (by change 0<c x*cos a+s x*sin a; rw [ac,asn]; exact dot a))
  have h₂ : ∀ᶠ y in 𝓝 x, 0<d y*cos b+r y*sin b :=
    ((cd.mul contDiffAt_const).add (cr.mul contDiffAt_const)).continuousAt
      (Ioi_mem_nhds (by change 0<d x*cos b+r x*sin b; rw [bc,bs]; exact dot b))
  have gap : ∀ᶠ y in 𝓝 x, v y-u y∈Ioo 0 (2*π) :=
    (cv.sub cu).continuousAt (Ioo_mem_nhds (by simpa [vx,ux] using span.1) (by simpa [vx,ux] using span.2))
  have primitive (w : X → ℝ) (cw : ContDiffAt ℝ n w x) :
      ContDiffAt ℝ n (fun y => firstIntegral (k y) (w y)-secondIntegral (k y) (w y)) x :=
    ((prim (w x)).1.comp x (ck.prodMk cw)).sub ((prim (w x)).2.comp x (ck.prodMk cw))
  have arc := (primitive v cv).sub (primitive u cu)
  have ca : ContDiffAt ℝ n (fun y => (T y).A) x := by unfold A; fun_prop (disch := assumption)
  have drift : ContDiffAt ℝ n (fun y => Floquet.length (k y)) x :=
    contDiffAt_const.mul (primitive (fun _ => π/2) contDiffAt_const)
  have q := (T x).residual_range ha
  apply ((ca.sub arc).div drift (q.1.trans q.2).ne').congr_of_eventuallyEq
  filter_upwards [ad,h₁,h₂,gap] with y ay H G gap
  obtain ⟨uc,us⟩ := localLift_spec a (c y) (s y) (unit y ay).1 H
  obtain ⟨vc,vs⟩ := localLift_spec b (d y) (r y) (unit y ay).2 G
  have ky : k y≠0 := ((T y).modulus_mem ay).1.ne'
  have eq := (T y).residual_of_lifts ay gap
    (by change k y*sin (u y)=_; rw [show sin (u y)=s y from us]; dsimp [s]; field_simp [ky])
    (by change k y*cos (u y)=_; rw [show cos (u y)=c y from uc]; dsimp [c]; field_simp [ky])
    (by change k y*sin (v y)=_; rw [show sin (v y)=r y from vs]; dsimp [r]; field_simp [ky])
    (by change k y*cos (v y)=_; rw [show cos (v y)=d y from vc]; dsimp [d]; field_simp [ky])
  change (if h : (T y).Admissible then (T y).physicalLevel h else 0)=_
  rw [dif_pos ay,physicalLevel,eq]; rfl

theorem finite_root_order (I : Trial) {ell z : ℝ} (he : 0<ell)
    (heading : |I.θ|<π) (hs : sin I.θ≠0)
    (seam : I.x*cos (I.θ/2)+I.y*sin (I.θ/2)≠0) (hz : z∈I.slopeDomain)
    (root : I.slopeLevel z=ell)
    (an : AnalyticOnNhd ℝ I.slopeLevel (connectedComponentIn I.slopeDomain z)) :
    let f := fun u => I.slopeLevel u-ell
    ∃ j : ℕ, 0<j ∧ analyticOrderAt f z=j ∧
      (∀ i<j, iteratedDeriv i f z=0) ∧ iteratedDeriv j f z≠0 := by
  intro f
  have mem := mem_connectedComponentIn hz
  have af : AnalyticOnNhd ℝ f (connectedComponentIn I.slopeDomain z) :=
    fun u hu => (an u hu).sub analyticAt_const
  have nt : analyticOrderAt f z≠⊤ := by
    intro ht
    have vanish := af.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_connectedComponentIn mem (analyticOrderAt_eq_top.mp ht)
    obtain ⟨v,hv,lt⟩ := I.component_not_constant_positive he heading hs seam hz
    have eq : I.slopeLevel v-ell=0 := vanish hv
    linarith
  have eq := (Nat.cast_analyticOrderNatAt nt).symm
  have D := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (af z mem)).mp eq
  refine ⟨_,?_,eq,D⟩
  by_contra! h
  have zero := Nat.eq_zero_of_le_zero h
  rw [zero,iteratedDeriv_zero] at D
  exact D.2 (sub_eq_zero.mpr root)

abbrev TargetCoords := ℝ×ℝ×ℝ
def coordinateTrial (w : ℝ×TargetCoords) : Trial := ⟨w.2.1,w.2.2.1,w.2.2.2,w.1⟩
def coordinateLevel (w : ℝ×TargetCoords) := (coordinateTrial w).slopeLevel w.1

theorem coordinate_level_smooth {w : ℝ×TargetCoords} (ha : (coordinateTrial w).Admissible) :
    ContDiffAt ℝ ∞ coordinateLevel w := by
  apply level_chart_regularity (T:=coordinateTrial) ha
  all_goals first | intro a; exact incomplete_integrals_smooth ((coordinateTrial w).modulus_mem ha)
                  | unfold coordinateTrial; fun_prop

theorem coordinate_level_analytic {w : ℝ×TargetCoords} (ha : (coordinateTrial w).Admissible)
    (primitives : ∀ a : ℝ, let k := √(coordinateTrial w).m
      AnalyticAt ℝ (fun v : ℝ×ℝ => firstIntegral v.1 v.2) (k,a) ∧
      AnalyticAt ℝ (fun v : ℝ×ℝ => secondIntegral v.1 v.2) (k,a)) :
    AnalyticAt ℝ coordinateLevel w := by
  apply ContDiffAt.analyticAt
  apply level_chart_regularity (T:=coordinateTrial) ha
  all_goals first | intro a; exact ⟨(primitives a).1.contDiffAt,(primitives a).2.contDiffAt⟩
                  | unfold coordinateTrial; fun_prop

/-- Slope derivatives keep the target fixed. Differentiating a smooth function
in that one coordinate still gives a jointly smooth function. -/
theorem partial_jet_smooth {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ×Y → ℝ} {w : ℝ×Y} (hf : ContDiffAt ℝ ∞ f w) (j : ℕ) :
    ContDiffAt ℝ ∞ (fun v : ℝ×Y => iteratedDeriv j (fun s => f (s,v.2)) v.1) w := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero,Prod.mk.eta] using hf
  | succ j ih =>
    let g := fun (v : ℝ×Y) (s : ℝ) => iteratedDeriv j (fun t => f (t,v.2)) s
    have comp : ContDiffAt ℝ ∞ (Function.uncurry g) (w,w.1) := by
      exact ih.comp (w,w.1) (show ContDiffAt ℝ ∞ (fun t : (ℝ×Y)×ℝ => (t.2,t.1.2)) (w,w.1) by fun_prop)
    have D := ContDiffAt.fderiv (g:=Prod.fst) comp (show ContDiffAt ℝ ∞ Prod.fst w by fun_prop)
      (show (∞ : ℕ∞ω)+1≤∞ by simp)
    simpa only [iteratedDeriv_succ,deriv,g] using D.clm_apply (contDiffAt_const (c:=(1:ℝ)))

end SE2Inverse.Trial

namespace SE2Inverse.TargetFamily
open Set Real Filter JacobiConcrete
open scoped Topology ContDiff
variable {P : Type*} [TopologicalSpace P] (F : TargetFamily P)

theorem family_domain_open : IsOpen {w | (F.trial w).Admissible} := by
  let T := F.trial
  let u := fun w => (T w).C^2+(T w).D^2-(T w).z^2
  have Cc : Continuous fun w => (T w).C := by dsimp [T,trial,Trial.C]; fun_prop
  have cu : Continuous u := by dsimp [u,T,trial,Trial.C,Trial.D]; fun_prop
  have eq : {w | (F.trial w).Admissible} =
      {w | (T w).C≠0} ∩ {w | 0<cos (F.θ w.2)+w.1*sin (F.θ w.2)} ∩
      {w | 0<F.x w.2*w.1-F.y w.2} ∩ {w | (u w-2*(T w).C)*(u w+2*(T w).C)<0} := by
    ext w
    simp only [mem_inter_iff,mem_ofPred_eq,and_assoc]
    exact (T w).admissible_factor_signs
  rw [eq]
  exact (((isOpen_ne_fun Cc continuous_const).inter
    (isOpen_lt continuous_const (by fun_prop))).inter
    (isOpen_lt continuous_const (by fun_prop))).inter (isOpen_lt (by fun_prop) continuous_const)

theorem continuous_physical_jet (c : ℝ) (j : ℕ) {w : ℝ×P} (ha : (F.trial w).Admissible) :
    ContinuousAt (fun v : ℝ×P => iteratedDeriv j (fun s => F.level (s,v.2)-c) v.1) w := by
  let lift := fun v : ℝ×P => (v.1,F.x v.2,F.y v.2,F.θ v.2)
  have co : Continuous lift := by dsimp [lift]; fun_prop
  have smooth := (Trial.coordinate_level_smooth (w:=lift w) ha).sub (contDiffAt_const (c:=c))
  exact (Trial.partial_jet_smooth smooth j).continuousAt.comp (f:=lift) co.continuousAt

variable [CompactSpace P]
theorem uniform_cells_of_slice_analytic
    (an : ∀ p : P, ∀ z, (F.trial (z,p)).Admissible → AnalyticAt ℝ (fun u => F.level (u,p)) z) :
    ∃ B : ℕ, ∀ p n, {z : ℝ | ((z,p),n)∈F.roots}.encard≤B := by
  apply F.uniform_cell_bound_of_rolle
  rintro ⟨⟨z,p⟩,n⟩ ⟨positive,hit⟩
  let I := F.trial (z,p)
  have ha : I.Admissible := hit.choose
  have analytic : AnalyticOnNhd ℝ I.slopeLevel (connectedComponentIn I.slopeDomain z) :=
    fun u hu => an p u (connectedComponentIn_subset I.slopeDomain z hu)
  have root := (F.level_eq (z,p) ha).trans ((I.intersection_iff_level ha n).mp hit)
  obtain ⟨j,_,_,_,nz⟩ := I.finite_root_order (ell:=(n:ℝ)) (by exact_mod_cast positive)
    (F.strict p) (F.half_mem p).2 (F.seam p) ha root analytic
  let jet := fun w : ℝ×P => iteratedDeriv j (fun t => F.level (t,w.2)-(n:ℝ)) w.1
  have A : {w | (F.trial w).Admissible}∈𝓝 (z,p) := F.family_domain_open.mem_nhds ha
  have N : {w | jet w≠0}∈𝓝 (z,p) := (F.continuous_physical_jet n j ha).eventually_ne nz
  obtain ⟨U,V,ou,zu,ov,pv,sub⟩ := mem_nhds_prod_iff'.mp (inter_mem A N)
  obtain ⟨l,r,inside,small⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ou.mem_nhds zu)
  refine ⟨Ioo l r,V,j,isOpen_Ioo,ov,inside,pv,ordConnected_Ioo,?_⟩
  intro q hq
  constructor
  · intro i _ t ht
    have H := (sub (show (t,q)∈U ×ˢ V from ⟨small ht,hq⟩)).1
    exact ((F.continuous_physical_jet n i H).comp (f:=fun a => (a,q))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  · intro t ht; exact (sub (show (t,q)∈U ×ˢ V from ⟨small ht,hq⟩)).2

theorem signed_uniform_of_primitives
    (primitives : ∀ k∈Ioo (0:ℝ) 1, ∀ a : ℝ,
      AnalyticAt ℝ (fun w : ℝ×ℝ => firstIntegral w.1 w.2) (k,a) ∧
      AnalyticAt ℝ (fun w : ℝ×ℝ => secondIntegral w.1 w.2) (k,a)) :
    ∃ C : ℕ, ∀ p : P, {u : Bool×ℝ | ∃ n, ((u.2,(u.1,p)),n)∈F.signed.roots}.encard≤C := by
  apply Exists.elim (F.signed.uniform_cells_of_slice_analytic ?_) (fun _ h => F.signed_total_from_cells h)
  intro p z ha
  let target : Trial.TargetCoords := (F.signed.x p,F.signed.y p,F.signed.θ p)
  have H := Trial.coordinate_level_analytic (w:=(z,target)) ha
    (primitives _ ((F.signed.trial (z,p)).modulus_mem ha))
  exact H.comp (f:=fun s => (s,target)) (analyticAt_id.prod analyticAt_const)
end SE2Inverse.TargetFamily
