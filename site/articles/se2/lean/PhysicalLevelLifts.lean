import SE2Conjugate.PhysicalMultiplicity
import SE2Conjugate.LevelIntegralRates
import SE2Conjugate.LevelCriticalQuadratic

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real Set Filter JacobiConcrete
open scoped Topology ContDiff

/-- Smooth local endpoint amplitudes represent the canonical forward arc,
including at isolated endpoint cosine zeros. -/
theorem physical_level_local_lifts {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → Trial} {x : X} {n : ℕ∞ω} (ha : (T x).Admissible)
    (cx : ContDiffAt ℝ n (fun y => (T y).x) x) (cy : ContDiffAt ℝ n (fun y => (T y).y) x)
    (ct : ContDiffAt ℝ n (fun y => (T y).θ) x) (cz : ContDiffAt ℝ n (fun y => (T y).z) x)
    : ∃ u v : X → ℝ, ContDiffAt ℝ n u x ∧ ContDiffAt ℝ n v x ∧
        ∀ᶠ y in 𝓝 x, let I := T y; let k := sqrt I.m
        I.Admissible ∧ v y-u y ∈ Ioo 0 (2*π) ∧ k*sin (u y)=I.z/I.h ∧
        k*cos (u y)=I.f ∧ k*sin (v y)=I.D/I.h ∧ k*cos (v y)=I.g ∧
        I.slopeLevel I.z=(I.A-(shortPrimitive I.m (v y)-shortPrimitive I.m (u y))) /
          Floquet.length k := by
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
  refine ⟨u,v,cu,cv,?_⟩
  filter_upwards [ad,h₁,h₂,gap] with y ay H G gap
  obtain ⟨uc,us⟩ := localLift_spec a (c y) (s y) (unit y ay).1 H
  obtain ⟨vc,vs⟩ := localLift_spec b (d y) (r y) (unit y ay).2 G
  have ky : k y≠0 := ((T y).modulus_mem ay).1.ne'
  have coord (θ S C : ℝ) (hs : sin θ=S/k y) (hc : cos θ=C/k y) :
      k y*sin θ=S ∧ k y*cos θ=C := by rw [hs,hc];constructor <;> field_simp [ky]
  obtain ⟨su,cu⟩ := coord (u y) _ _ us uc
  obtain ⟨sv,cv⟩ := coord (v y) _ _ vs vc
  refine ⟨ay,gap,su,cu,sv,cv,?_⟩
  have eq := (T y).residual_of_lifts ay gap su cu sv cv
  change (if h : (T y).Admissible then (T y).physicalLevel h else 0)=_
  rw [dif_pos ay,physicalLevel,eq]; rfl

def angleTrial (I : Trial) (t : ℝ) : Trial := {I with z:=tan (t/2)}

/-- In the principal angle coordinate, the two scaled sines and the
longitudinal displacement are elementary trigonometric functions. -/
theorem angle_trial_coordinates (I : Trial) {t : ℝ} (low : -(π/2)<t/2) (high : t/2<π/2) :
    let T := angleTrial I t
    T.z/T.h=sin (t/2) ∧ T.D/T.h=sin (t/2-I.θ) ∧
    T.A=I.x*sin (t/2)-I.y*cos (t/2) ∧ T.B=I.x*cos (t/2)+I.y*sin (t/2) := by
  intro T
  have inv : arctan T.z=t/2 := arctan_tan low high
  have S : sin (t/2)=T.z/T.h := inv ▸ sin_arctan T.z
  have C : cos (t/2)=1/T.h := inv ▸ cos_arctan T.z
  refine ⟨S.symm,?_,?_,?_⟩
  · rw [sin_sub,S,C];unfold Trial.D;change (T.z*cos I.θ-sin I.θ)/T.h=_;ring
  · rw [S,C];unfold Trial.A;change (I.x*T.z-I.y)/T.h=_;ring
  · rw [S,C];unfold Trial.B Trial.C;change (I.x+I.y*T.z)/T.h=_;ring

/-- At every admissible non-flip point, the derivative belongs to the
canonical physical level itself. The ordered lift witnesses also specify ΔE. -/
theorem physical_level_rate (I : Trial) {t : ℝ} (low : -(π/2)<t/2) (high : t/2<π/2)
    (adm : (angleTrial I t).Admissible) (nc₀ : (angleTrial I t).f ≠ 0)
    (nc₁ : (angleTrial I t).g ≠ 0) :
    let T := angleTrial I
    let m := fun v => (T v).m
    let N := fun v => I.slopeLevel (T v).z
    let k := sqrt (m t)
    let L := Floquet.length k
    let S := sin (t/2)*cos (t/2)/(T t).f-sin (t/2-I.θ)*cos (t/2-I.θ)/(T t).g
    ∃ a b : ℝ, b-a∈Ioo 0 (2*π) ∧
      k*sin a=sin (t/2) ∧ k*cos a=(T t).f ∧
      k*sin b=sin (t/2-I.θ) ∧ k*cos b=(T t).g ∧
      HasDerivAt N ((-(m t*(T t).B)/(2*(T t).f*(T t).g) -
        deriv m t/(2*(1-m t))*(S+(secondIntegral k b-secondIntegral k a)+4*N t*Floquet.E k))/L) t := by
  intro T m N k L S
  let A := fun v => (T v).A
  have ct : 0<cos (t/2) := cos_pos_of_mem_Ioo ⟨low,high⟩
  have zreg : ContDiffAt ℝ 1 (fun v => (T v).z) t := by
    change ContDiffAt ℝ 1 (fun v : ℝ => tan (v/2)) t
    simp only [tan_eq_sin_div_cos]
    fun_prop (disch := exact ct.ne')
  obtain ⟨u,v,du,dv,lifts⟩ := physical_level_local_lifts (T:=T) adm
    (contDiffAt_const (c:=I.x)) (contDiffAt_const (c:=I.y)) (contDiffAt_const (c:=I.θ)) zreg
  have coord := angle_trial_coordinates I low high
  have angle : ∀ᶠ q in 𝓝 t, q/2∈Ioo (-(π/2)) (π/2) :=
    ((continuous_id.div_const (2:ℝ)).continuousAt) (Ioo_mem_nhds low high)
  obtain ⟨_,gap,su,cu,sv,cv,lev⟩ := lifts.self_of_nhds
  have hm : m t∈Ioo (0:ℝ) 1 := adm.2.2.2
  have hk := (T t).modulus_mem adm
  have ct₁ : 0<cos (t/2-I.θ) := by
    rw [cos_sub,show cos (t/2)=1/(T t).h by
      rw [← arctan_tan low high]; exact cos_arctan _,←coord.1]
    have := div_pos adm.2.1 (T t).h_pos
    change 0<(cos I.θ+(T t).z*sin I.θ)/(T t).h at this
    convert this using 1; ring
  have sp (a o : ℝ) (hs : k*sin a=sin (t/2-o)) (hc : 0<cos (t/2-o)) :
      speed k a=cos (t/2-o) := by
    have H := speed_sq k a hk.1 hk.2
    have U := sin_sq_add_cos_sq (t/2-o)
    have V := congrArg (fun z : ℝ => z^2) hs
    have pos := speed_pos k hk.1 hk.2 a
    nlinarith only [H,U,V,hc,pos]
  have S₀ := su.trans coord.1
  have S₁ := sv.trans coord.2.1
  have d₀ : speed k (u t)=cos (t/2) := by simpa using sp (u t) 0 (by simpa using S₀) (by simpa using ct)
  have d₁ := sp (v t) I.θ S₁ ct₁
  have sineRate (o : ℝ) : HasDerivAt (fun q : ℝ => sin (q/2-o)) (cos (t/2-o)/2) t := by
    apply ((((hasDerivAt_id' t).div_const 2).sub_const o).sin).congr_deriv
    ring
  have along : HasDerivAt A ((k*cos (u t)-k*cos (v t))/2) t := by
    rw [cu,cv,(T t).data_spec adm.1 |>.1,coord.2.2.2]
    have D := (hasDerivAt_id' t).div_const 2
    have H := (D.sin.const_mul I.x).sub (D.cos.const_mul I.y)
    have H' : HasDerivAt (fun q : ℝ => I.x*sin (q/2)-I.y*cos (q/2)) ((I.x*cos (t/2)+I.y*sin (t/2))/2) t := H.congr_deriv (by ring)
    apply H'.congr_of_eventuallyEq
    filter_upwards [angle] with q aq
    exact (angle_trial_coordinates I aq.1 aq.2).2.2.1
  have axis₀ : HasDerivAt (fun q => sqrt (m q)*sin (u q)) (speed k (u t)/2) t := by
    rw [d₀]
    apply (show HasDerivAt (fun q : ℝ => sin (q/2)) (cos (t/2)/2) t by simpa using sineRate 0).congr_of_eventuallyEq
    filter_upwards [lifts,angle] with q h aq
    exact h.2.2.1.trans (angle_trial_coordinates I aq.1 aq.2).1
  have axis₁ : HasDerivAt (fun q => sqrt (m q)*sin (v q)) (speed k (v t)/2) t := by
    rw [d₁]
    apply (sineRate I.θ).congr_of_eventuallyEq
    filter_upwards [lifts,angle] with q h aq
    exact h.2.2.2.2.1.trans (angle_trial_coordinates I aq.1 aq.2).2.1
  have C : ContDiffAt ℝ 1 (fun q => (T q).C) t := by unfold Trial.C;change ContDiffAt ℝ 1 (fun q => I.x+I.y*(T q).z) t;fun_prop
  have D : ContDiffAt ℝ 1 (fun q => (T q).D) t := by unfold Trial.D;change ContDiffAt ℝ 1 (fun q => (T q).z*cos I.θ-sin I.θ) t;fun_prop
  have den : 2*(T t).C ≠ 0 := mul_ne_zero (by norm_num) adm.1
  have M : ContDiffAt ℝ 1 m t := by unfold m Trial.m;fun_prop (disch := first | exact den | positivity)
  have dr := (T t).residual_range adm
  have nr : L ≠ 0 := (dr.1.trans dr.2).ne'
  have localRate := unwrapped_level_rate hm (M.differentiableAt (by decide)).hasDerivAt
    (du.differentiableAt (by decide)).hasDerivAt (dv.differentiableAt (by decide)).hasDerivAt
    along axis₀ axis₁ (by intro h;rw [h,mul_zero] at cu;exact nc₀ cu.symm)
    (by intro h;rw [h,mul_zero] at cv;exact nc₁ cv.symm) nr
  have same : N =ᶠ[𝓝 t] unwrappedLevel A m u v := lifts.mono fun _ h => h.2.2.2.2.2.2
  refine ⟨u t,v t,gap,S₀,cu,S₁,cv,?_⟩
  apply (localRate.congr_of_eventuallyEq same).congr_deriv
  dsimp only at localRate ⊢
  rw [←same.self_of_nhds,cu,cv,S₀,S₁,d₀,d₁,(T t).data_spec adm.1 |>.1]

theorem angle_modulus_rate (I : Trial) {t : ℝ} (low : -(π/2)<t/2) (high : t/2<π/2)
    (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I t
    T.B * deriv (fun v => (angleTrial I v).m) t =
      T.A*T.f*T.g+T.f*sin (t/2-I.θ)*cos (t/2-I.θ)-T.g*sin (t/2)*cos (t/2) := by
  intro T
  have coord := angle_trial_coordinates I low high
  have inv : arctan T.z=t/2 := arctan_tan low high
  have B : transverse I t=T.B := by simpa [transverse,cosine,sine] using coord.2.2.2.symm
  have hn : T.B ≠ 0 := div_ne_zero adm.1 T.h_pos.ne'
  obtain ⟨bf,f,g⟩ := angle_circles T adm.1
  rw [inv] at f g
  change T.g^2+sin (t/2-I.θ)^2=T.m at g
  have F : initial I t=T.f := by
    unfold initial; rw [B]
    apply (div_eq_iff (mul_ne_zero (by norm_num) hn)).mpr
    simp only [sine,sub_zero]
    rw [←bf]
    linear_combination g-f
  have G : terminal I t=T.g := by unfold terminal;rw [F,B,←bf];ring
  have angle : ∀ᶠ q in 𝓝 t, q/2∈Ioo (-(π/2)) (π/2) :=
    ((continuous_id.div_const (2:ℝ)).continuousAt) (Ioo_mem_nhds low high)
  have eqC : ContinuousAt (fun q => (angleTrial I q).C) t := by
    change ContinuousAt (fun q : ℝ => I.x+I.y*tan (q/2)) t
    simp only [tan_eq_sin_div_cos];fun_prop (disch := exact (cos_pos_of_mem_Ioo ⟨low,high⟩).ne')
  have same : (fun q => (angleTrial I q).m) =ᶠ[𝓝 t] curve I := by
    filter_upwards [angle,eqC.eventually_ne adm.1] with q aq hc
    let U := angleTrial I q
    have H := curve_at_slope U hc
    rw [show 2*arctan U.z=q by rw [show arctan U.z=q/2 from arctan_tan aq.1 aq.2];ring] at H
    exact H.symm
  rw [same.deriv_eq,←B,curve_first_identity I (B ▸ hn),F,G,coord.2.2.1]
  simp [sine,cosine]

theorem physical_critical_quadratic (I : Trial) {t : ℝ} (low : -(π/2)<t/2) (high : t/2<π/2)
    (adm : (angleTrial I t).Admissible) (nc₀ : (angleTrial I t).f ≠ 0)
    (nc₁ : (angleTrial I t).g ≠ 0) :
    let T := angleTrial I t
    let N := fun q => I.slopeLevel (angleTrial I q).z
    let k := sqrt T.m
    let L := Floquet.length k
    let S := sin (t/2)*cos (t/2)/T.f - sin (t/2-I.θ)*cos (t/2-I.θ)/T.g
    let ξ := T.A-S
    let β := 4*Floquet.E k/L
    ∃ a b : ℝ, b-a∈Ioo 0 (2*π) ∧ k*sin a=sin (t/2) ∧ k*cos a=T.f ∧
      k*sin b=sin (t/2-I.θ) ∧ k*cos b=T.g ∧
      (deriv N t=0 ↔ β*ξ^2+(S+(secondIntegral k b-secondIntegral k a)+
        β*(S-T.residual adm))*ξ+T.m*(1-T.m)*T.B^2/(T.f*T.g)^2=0) := by
  classical
  intro T N k L S ξ β
  obtain ⟨a,b,gap,sa,ca,sb,cb,rate⟩ := physical_level_rate I low high adm nc₀ nc₁
  refine ⟨a,b,gap,sa,ca,sb,cb,?_⟩
  have dr := T.residual_range adm
  have nl : L≠0 := (dr.1.trans dr.2).ne'
  apply level_critical_quadratic (B:=T.B) (C:=T.f*T.g) (L:=L) (m:=T.m) (A:=T.A) (S:=S) (Q:=T.residual adm) (E:=Floquet.E k) (Δ:=secondIntegral k b-secondIntegral k a) adm.2.2.2.2 (div_ne_zero adm.1 T.h_pos.ne')
    (mul_ne_zero nc₀ nc₁) nl (dm:=deriv (fun q => (angleTrial I q).m) t) (N:=N t)
  · rw [angle_modulus_rate I low high adm]
    dsimp only [S,T]
    field_simp [nc₀,nc₁]
    ring
  · change (if h : T.Admissible then T.physicalLevel h else 0)=_
    rw [dif_pos adm];rfl
  · let term := -(T.m*T.B)/(2*T.f*T.g) - deriv (fun q => (angleTrial I q).m) t/(2*(1-T.m))*(S+(secondIntegral k b-secondIntegral k a)+4*N t*Floquet.E k)
    have val : deriv N t=term/L := rate.deriv
    rw [val,mul_div_cancel₀ _ nl]
    dsimp only [term];ring

end SE2Inverse.Trial.Chart
