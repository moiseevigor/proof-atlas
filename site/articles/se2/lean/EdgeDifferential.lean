import SE2Conjugate.EdgePhase
import SE2Conjugate.FirstVariation
import SE2Conjugate.FloquetGeometry
import SE2Conjugate.CriticalModulus

noncomputable section
namespace JacobiConcrete.AmplitudeChart
open Real Set Filter
open scoped Topology

private abbrev basis (i : Fin 3) : V3 := Pi.single i 1

private theorem paper_diff (σ : ℝ) (y : V3) (hk : y 2∈Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (paperEndpoint σ) y := by
  apply (rectified_deriv σ (paperSource y) hk.1 hk.2).differentiableAt.comp
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i <;> simp [paperSource] <;> fun_prop

private theorem phase_column {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (σ ψ t : ℝ)
    (h : let F := full k hk.1 hk.2
         HasDerivAt (fun u => F.endpointX σ u t) 0 ψ ∧
         HasDerivAt (fun u => F.endpointY σ u t) 0 ψ ∧
         HasDerivAt (fun u => F.endpointTheta u t) 0 ψ) :
    fderiv ℝ (paperEndpoint σ) ![t,ψ,k] (basis 1)=0 := by
  let line := fun u : ℝ => (![t,u,k] : V3)
  have du : HasDerivAt line (basis 1) ψ := by
    apply hasDerivAt_pi.mpr
    intro i; fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id' _
    · exact hasDerivAt_const _ _
  have actual := (paper_diff σ (line ψ) hk).hasFDerivAt.comp_hasDerivAt ψ du
  apply actual.unique
  apply hasDerivAt_pi.mpr
  intro i
  have E (u : ℝ) := paperEndpoint_eq σ (line u) hk.1 hk.2
  fin_cases i
  · exact h.1.congr_of_eventuallyEq (.of_forall fun u => congrFun (E u) 0)
  · exact h.2.1.congr_of_eventuallyEq (.of_forall fun u => congrFun (E u) 1)
  · exact h.2.2.congr_of_eventuallyEq (.of_forall fun u => congrFun (E u) 2)

theorem maxwell_phase_kernel {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) {τ p : ℝ}
    (hz : (core k hk.1 hk.2).s τ=0) (root : (full k hk.1 hk.2).toJacobiData.f1 p=0) (σ : ℝ) :
    fderiv ℝ (paperEndpoint σ) ![2*k*p,τ-p,k] (Pi.single 1 1)=0 :=
  phase_column hk σ _ _ ((core k hk.1 hk.2).maxwell_edge_stationary_phase hz root σ)

def periodEdgePoint (k : ℝ) : V3 := ![Floquet.period k,-K k,k]

private theorem edge_time {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (σ : ℝ) :
    fderiv ℝ (paperEndpoint σ) (periodEdgePoint k) (basis 0)= ![-σ,0,0] := by
  let J := core k hk.1 hk.2
  let F := J.toJacobiFull
  let ψ := -J.K
  let t := Floquet.period k
  let line := fun u : ℝ => (![u,ψ,k]:V3)
  have du : HasDerivAt line (basis 0) t := by
    apply hasDerivAt_pi.mpr
    intro i; fin_cases i
    · exact hasDerivAt_id' _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  have S := J.s_shift_n 2 ψ
  have C := J.c_shift_n 2 ψ
  norm_num at S C
  have term : F.terminalPhase ψ t=ψ+4*J.K := by
    change ψ+4*(k*J.K)/k=_; field_simp [hk.1.ne']
  have initS : J.s ψ= -1 := by rw [show ψ= -J.K from rfl,J.s_neg,J.sK]
  have initC : J.c ψ=0 := ((JacobiCore.Addition.even_cd J J.K).1).trans J.cK
  have angle := (J.period_edge_endpoint σ ψ).2.2
  change F.endpointTheta ψ t=0 at angle
  have X := F.hasDerivAt_endpointX σ ψ t
  have Y := F.hasDerivAt_endpointY σ ψ t
  have T := F.hasDerivAt_endpointTheta ψ t
  change HasDerivAt _ (σ*J.s (F.terminalPhase ψ t)*cos (F.endpointTheta ψ t)) t at X
  change HasDerivAt _ (σ*J.s (F.terminalPhase ψ t)*sin (F.endpointTheta ψ t)) t at Y
  change HasDerivAt _ (-J.c (F.terminalPhase ψ t)) t at T
  simp only [term,S,C,initS,initC,angle,sin_zero,cos_zero,mul_neg_one,mul_one,mul_zero,neg_zero] at X Y T
  apply ((paper_diff σ (line t) hk).hasFDerivAt.comp_hasDerivAt t du).unique
  apply hasDerivAt_pi.mpr
  intro i
  have E (u : ℝ) := paperEndpoint_eq σ (line u) hk.1 hk.2
  fin_cases i
  · exact X.congr_of_eventuallyEq (.of_forall fun u => congrFun (E u) 0)
  · exact Y.congr_of_eventuallyEq (.of_forall fun u => congrFun (E u) 1)
  · exact T.congr_of_eventuallyEq (.of_forall fun u => congrFun (E u) 2)

private theorem period_edge_value {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (σ : ℝ) :
    paperEndpoint σ (periodEdgePoint k)=
      ![-σ*k*Floquet.length k,-σ*sqrt (1-k^2)*Floquet.length k,0] := by
  let J := core k hk.1 hk.2
  obtain ⟨x,y,t⟩ := J.period_edge_endpoint σ (-J.K)
  rw [J.s_neg,J.sK] at x
  rw [(JacobiCore.Addition.even_cd J J.K).2,J.dK] at y
  have E : J.E=Floquet.E k := full_E k hk.1 hk.2
  rw [E] at x y
  rw [paperEndpoint_eq σ (periodEdgePoint k) hk.1 hk.2]
  ext i; fin_cases i
  · exact x.trans (by change σ*k*(-1)*_= -σ*k*_; change σ*k*(-1)*(4*(K k-Floquet.E k))= -σ*k*(4*(K k-Floquet.E k)); ring)
  · exact y
  · exact t

private theorem split_direction (v : V3) :
    v=v 0 • basis 0 + v 1 • basis 1 + v 2 • basis 2 := by
  ext i; fin_cases i <;> simp [basis]

/-- At the half-period edge, the modulus column at fixed time is the
derivative along the return curve minus its time component. -/
theorem period_edge_differential {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (σ : ℝ) (v : V3) :
    let A := 4*(2*Floquet.E k-K k)
    fderiv ℝ (paperEndpoint σ) (periodEdgePoint k) v=
      ![-σ*v 0+σ*A*v 2,-σ*k*A/sqrt (1-k^2)*v 2,0] := by
  intro A
  let D := fderiv ℝ (paperEndpoint σ) (periodEdgePoint k)
  let d := sqrt (1-k^2)
  have pos : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have dp : 0<d := sqrt_pos.mpr pos
  have ds : d^2=1-k^2 := sq_sqrt pos.le
  let P := 4*Floquet.E k/(1-k^2)
  let B := Floquet.E k/(k*(1-k^2))-K k/k
  let L' := 4*k*Floquet.E k/(1-k^2)
  have kder : HasDerivAt K B k := hasDerivAt_K k hk.1 hk.2
  have pder : HasDerivAt Floquet.period P k := by
    apply (((hasDerivAt_id' k).mul kder).const_mul 4).congr_deriv
    dsimp [P,B]; field_simp [hk.1.ne',pos.ne']; ring
  have lder : HasDerivAt Floquet.length L' k := (Floquet.length_derivative hk).1
  have dder : HasDerivAt (fun u : ℝ => sqrt (1-u^2)) (-k/d) k := by
    apply (((hasDerivAt_id' k).pow 2).const_sub 1 |>.sqrt pos.ne').congr_deriv
    dsimp [d]; ring
  let tangent : V3 := ![P,-B,1]
  have curve : HasDerivAt periodEdgePoint tangent k := by
    apply hasDerivAt_pi.mpr
    intro i; fin_cases i
    · exact pder
    · exact kder.neg
    · exact hasDerivAt_id' _
  have actual := (paper_diff σ (periodEdgePoint k) hk).hasFDerivAt.comp_hasDerivAt k curve
  have hd : D tangent= ![-σ*Floquet.length k-σ*k*L',σ*k/d*Floquet.length k-σ*d*L',0] := by
    apply actual.unique
    apply (HasDerivAt.congr_of_eventuallyEq (f := fun u => (![-σ*u*Floquet.length u,-σ*sqrt (1-u^2)*Floquet.length u,0]:V3)) _)
    · filter_upwards [Ioo_mem_nhds hk.1 hk.2] with u hu using period_edge_value hu σ
    · apply hasDerivAt_pi.mpr
      intro i; fin_cases i
      · apply (((hasDerivAt_id' k).const_mul (-σ)).mul lder).congr_deriv
        dsimp; ring
      · apply ((dder.const_mul (-σ)).mul lder).congr_deriv
        dsimp [d]; ring
      · exact hasDerivAt_const _ _
  have time : D (basis 0)= ![-σ,0,0] := edge_time hk σ
  have phase : D (basis 1)=0 := phase_column hk σ _ _ ((core k hk.1 hk.2).period_edge_stationary_phase σ)
  have decomp (w : V3) : D w=w 0 • ![-σ,0,0]+w 2 • D (basis 2) := by
    conv_lhs => rw [split_direction w]
    simp [map_add,map_smul,time,phase]
  rw [decomp] at hd
  have x := congrFun hd 0
  have y := congrFun hd 1
  have z := congrFun hd 2
  change P*(-σ)+1*(D (basis 2)) 0= -σ*Floquet.length k-σ*k*L' at x
  change P*0+1*(D (basis 2)) 1=σ*k/d*Floquet.length k-σ*d*L' at y
  change P*0+1*(D (basis 2)) 2=0 at z
  have xx : D (basis 2) 0=σ*A := by
    calc
      _ = σ*P-σ*Floquet.length k-σ*k*L' := by linarith
      _ = _ := by dsimp [A,P,L',Floquet.length]; field_simp [pos.ne']; ring
  have yy : D (basis 2) 1= -σ*k*A/d := by
    calc
      _ = σ*k/d*Floquet.length k-σ*d*L' := by linarith
      _ = _ := by dsimp only [A,L',Floquet.length]; rw [←ds]; field_simp [dp.ne']; ring
  change D v=_
  rw [decomp]
  ext i; fin_cases i
  · change v 0*(-σ)+v 2*D (basis 2) 0=_
    rw [xx]; dsimp; ring
  · change v 0*0+v 2*D (basis 2) 1=_
    rw [yy]; dsimp [d]; ring
  · change v 0*0+v 2*D (basis 2) 2=0
    simp at z; simp [z]

/-- The derivative loses exactly one more dimension at K=2E. -/
theorem period_edge_kernel_dimension {k σ : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hs : σ^2=1) :
    let D := (fderiv ℝ (paperEndpoint σ) (periodEdgePoint k)).toLinearMap
    Module.finrank ℝ (LinearMap.ker D)=if K k=2*Floquet.E k then 2 else 1 := by
  intro D
  have sign : σ≠0 := by intro H; simp [H] at hs
  by_cases crit : K k=2*Floquet.E k
  · rw [if_pos crit]
    have eq : LinearMap.ker D=LinearMap.ker (coord 0).toLinearMap := by
      ext v
      change fderiv ℝ _ _ v=0 ↔ v 0=0
      rw [period_edge_differential hk]
      simp only [crit,sub_self,mul_zero,zero_mul,zero_div,add_zero]
      constructor
      · intro H
        have h := congrFun H 0
        change -σ*v 0=0 at h
        exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr sign)
      · intro h
        ext i; fin_cases i <;> simp [h]
    rw [eq]
    have surj : Function.Surjective (coord 0).toLinearMap := fun x => ⟨![x,0,0],rfl⟩
    have h := (coord 0).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_self,Module.finrank_fin_fun] at h
    omega
  · rw [if_neg crit]
    have nonzero : 4*(2*Floquet.E k-K k)≠0 := by intro H; apply crit; linarith
    have denom : 0<sqrt (1-k^2) := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
    have coef := div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr sign) hk.1.ne') nonzero) denom.ne'
    have eq : LinearMap.ker D=Submodule.span ℝ {basis 1} := by
      ext v
      constructor
      · intro hv
        change fderiv ℝ _ _ v=0 at hv
        have time := paper_kernel_time σ hs (periodEdgePoint k) v hk.1 hk.2 hv
        rw [period_edge_differential hk] at hv
        have h := congrFun hv 1
        change -σ*k*(4*(2*Floquet.E k-K k))/sqrt (1-k^2)*v 2=0 at h
        have mod := (mul_eq_zero.mp h).resolve_left coef
        have form := split_direction v
        rw [time,mod] at form
        simp only [zero_smul,zero_add,add_zero] at form
        exact Submodule.mem_span_singleton.mpr ⟨v 1,form.symm⟩
      · rintro hv
        obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv
        change fderiv ℝ _ _ _=0
        rw [map_smul]
        have ph := phase_column hk σ _ _ ((core k hk.1 hk.2).period_edge_stationary_phase σ)
        change fderiv ℝ (paperEndpoint σ) (periodEdgePoint k) (basis 1)=0 at ph
        rw [ph,smul_zero]
    rw [eq,finrank_span_singleton]
    intro H
    have h := congrFun H 1
    norm_num [basis] at h

theorem unique_corank_two_period_edge {σ : ℝ} (hs : σ^2=1) :
    ∃! k : ℝ, k∈Ioo (0:ℝ) 1 ∧ Module.finrank ℝ
      (LinearMap.ker (fderiv ℝ (paperEndpoint σ) (periodEdgePoint k)).toLinearMap)=2 := by
  obtain ⟨k,⟨dom,eq⟩,unique⟩ := unique_critical_modulus
  refine ⟨k,⟨dom,by rw [period_edge_kernel_dimension dom hs,if_pos eq]⟩,?_⟩
  rintro j ⟨hj,rank⟩
  apply unique j ⟨hj,?_⟩
  by_contra ne
  simp [period_edge_kernel_dimension hj hs,ne] at rank

/-- The article's (U,V,W) target coordinates, in vector form. -/
def edgeHalfCoordinates (q : V3) : V3 :=
  let w := tan (q 2/2)
  ![-(q 1-q 0*w)/2,-(q 0+q 1*w)/2,w]

theorem edge_half_coordinates_eq (σ : ℝ) (y : V3) (hk : y 2∈Ioo (0:ℝ) 1) :
    let q := (core (y 2) hk.1 hk.2).halfAngleTarget σ (y 1) (y 0)
    edgeHalfCoordinates (paperEndpoint σ y)= ![q.1.1,q.1.2,q.2] := by
  rw [paperEndpoint_eq σ y hk.1 hk.2]
  rfl

private theorem half_diff {q : V3} (h : q 2=0) :
    DifferentiableAt ℝ edgeHalfCoordinates q := by
  have hc : cos (q 2/2)≠0 := by simp [h]
  have H : DifferentiableAt ℝ (fun x : V3 => tan (x 2/2)) q := by
    change DifferentiableAt ℝ (Real.tan ∘ (fun x : V3 => x 2/2)) q
    exact DifferentiableAt.comp (g := Real.tan) (f := fun x : V3 => x 2/2) q (Real.hasDerivAt_tan hc).differentiableAt (by fun_prop)
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · change DifferentiableAt ℝ (fun x : V3 => -(x 1-x 0*tan (x 2/2))/2) q
    fun_prop
  · change DifferentiableAt ℝ (fun x : V3 => -(x 0+x 1*tan (x 2/2))/2) q
    fun_prop
  · change DifferentiableAt ℝ (fun x : V3 => tan (x 2/2)) q
    fun_prop

private theorem half_horizontal {q : V3} (h : q 2=0) (a : ℝ) :
    fderiv ℝ edgeHalfCoordinates q ![a,0,0]= ![0,-a/2,0] := by
  let v : V3 := ![a,0,0]
  have line : HasDerivAt (fun r : ℝ => q+r • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q)
  have D := (half_diff h).hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
  have val (r : ℝ) : edgeHalfCoordinates (q+r • v)= ![-(q 1)/2,-(q 0+r*a)/2,0] := by
    ext i; fin_cases i <;> simp [edgeHalfCoordinates,v,h]
  apply D.unique
  apply HasDerivAt.congr_of_eventuallyEq (f := fun r => (![-(q 1)/2,-(q 0+r*a)/2,0]:V3)) _
  · exact .of_forall val
  · apply hasDerivAt_pi.mpr
    intro i; fin_cases i
    · exact hasDerivAt_const _ _
    · apply ((((hasDerivAt_id' (0:ℝ)).mul_const a).const_add (q 0)).neg.div_const 2).congr_deriv
      simp
    · exact hasDerivAt_const _ _

theorem critical_half_differential {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k)
    (σ : ℝ) (v : V3) :
    fderiv ℝ (edgeHalfCoordinates ∘ paperEndpoint σ) (periodEdgePoint k) v= ![0,σ*v 0/2,0] := by
  have θ := congrFun (period_edge_value hk σ) 2
  change paperEndpoint σ (periodEdgePoint k) 2=0 at θ
  rw [fderiv_comp _ (half_diff θ) (paper_diff σ _ hk),ContinuousLinearMap.comp_apply,period_edge_differential hk]
  simp only [crit,sub_self,mul_zero,zero_mul,zero_div,add_zero]
  rw [half_horizontal θ]
  simp

/-- At the critical point the entire differential image is the V axis. -/
theorem critical_half_range {k σ : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k) (hs : σ^2=1) :
    LinearMap.range (fderiv ℝ (edgeHalfCoordinates ∘ paperEndpoint σ) (periodEdgePoint k)).toLinearMap=
      Submodule.span ℝ {Pi.single (1:Fin 3) (1:ℝ)} := by
  have sign : σ≠0 := by intro H; simp [H] at hs
  ext w
  constructor
  · rintro ⟨v,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨σ*v 0/2,?_⟩
    change _=fderiv ℝ _ _ _
    rw [critical_half_differential hk crit]
    ext i; fin_cases i <;> simp
  · intro mem
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp mem
    refine ⟨![2*a/σ,0,0],?_⟩
    change fderiv ℝ _ _ _=_
    rw [critical_half_differential hk crit]
    ext i; fin_cases i <;> simp
    field_simp [sign]

end JacobiConcrete.AmplitudeChart
