import SE2Conjugate.CentralCuspCubic
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter
open scoped Topology ContDiff

private abbrev Plane := ℝ×ℝ

private theorem cubic_derivatives {f R : ℝ → ℝ} {C : ℝ} (sR : AnalyticAt ℝ R 0)
    (eq : ∀ᶠ b in 𝓝 0, f b=C*b^3+b^5*R b) :
    deriv f 0=0 ∧ deriv (deriv f) 0=0 ∧ deriv (deriv (deriv f)) 0=6*C := by
  change f =ᶠ[𝓝 0] (fun b => C*b^3+b^5*R b) at eq
  have formula (m : ℕ) (hm : m≤3) :
      iteratedDeriv m f 0 = if m=3 then 6*C else 0 := by
    have sRm : ContDiffAt ℝ m R 0 := sR.contDiffAt
    rw [eq.iteratedDeriv_eq m,iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
    rw [iteratedDeriv_const_mul C (by fun_prop),iteratedDeriv_fun_mul (by fun_prop) sR.contDiffAt]
    have rem : ∀ i ∈ Finset.range (m+1), iteratedDeriv i (fun x : ℝ => x^5) 0=0 := by
      intro i hi
      rw [iteratedDeriv_fun_pow_zero,if_neg (by have := Finset.mem_range.mp hi;omega)];norm_num
    rw [Finset.sum_eq_zero (fun i hi => by rw [rem i hi];ring),add_zero,iteratedDeriv_fun_pow_zero]
    split <;> norm_num [*,mul_comm]
  exact ⟨by simpa [iteratedDeriv_succ] using formula 1 (by decide),
    by simpa [iteratedDeriv_succ] using formula 2 (by decide),
    by simpa [iteratedDeriv_succ] using formula 3 (by decide)⟩

/-- Curvature of a level graph F(b,h(b))=0 when Fᵥ=−1 and Fᵦ=0.
The two curves (b,h(b)) and (b,h(0)) have the same velocity at zero,
so their Hessian terms cancel. -/
private theorem level_graph_bend {F : Plane → ℝ} {h : ℝ → ℝ} {V K : ℝ}
    (sf : AnalyticAt ℝ F (0,V)) (sh : AnalyticAt ℝ h 0) (base : h 0=V)
    (hit : ∀ᶠ b in 𝓝 0, F (b,h b)=0)
    (dy : HasDerivAt (fun v => F (0,v)) (-1) V)
    (db : deriv (fun b => F (b,V)) 0=0)
    (ddb : deriv (deriv (fun b => F (b,V))) 0=K) :
    deriv h 0=0 ∧ deriv (deriv h) 0=K := by
  let L := fderiv ℝ F (0,V)
  let p := fun b : ℝ => (b,h b)
  let q := fun b : ℝ => (b,V)
  have dp : HasDerivAt p (1,deriv h 0) 0 := (hasDerivAt_id' 0).prodMk sh.differentiableAt.hasDerivAt
  have dq : HasDerivAt q (1,0) 0 := (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 V)
  have D : HasFDerivAt F L (0,V) := sf.differentiableAt.hasFDerivAt
  have yrate := (D.comp_hasDerivAt (l:=F) (f:=fun v => (0,v)) V
    ((hasDerivAt_const V (0:ℝ)).prodMk (hasDerivAt_id' V))).unique dy
  have brate := (D.comp_hasDerivAt (l:=F) (f:=q) 0 dq).deriv.symm.trans db
  have Dp : HasFDerivAt F L (p 0) := by simpa [p,base] using D
  have both := (Dp.comp_hasDerivAt (l:=F) 0 dp).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hit)
  have vertical (a : ℝ) : L (0,a)= -a := by
    rw [show ((0,a):Plane)=a • ((0,1):Plane) by ext <;> simp,map_smul,yrate];simp
  have flat : deriv h 0=0 := by
    change L (1,deriv h 0)=0 at both
    rw [show ((1,deriv h 0):Plane)=(1,0)+(0,deriv h 0) by simp,map_add,brate,vertical] at both
    simpa using both
  refine ⟨flat,?_⟩
  have vp : deriv p 0=(1,0) := dp.deriv.trans (by rw [flat])
  have sdp : deriv p =ᶠ[𝓝 0] fun x => (1,deriv h x) := by
    filter_upwards [sh.eventually_analyticAt] with x sx
    exact ((hasDerivAt_id' x).prodMk sx.differentiableAt.hasDerivAt).deriv
  have s2p : iteratedDeriv 2 p 0=(0,deriv (deriv h) 0) := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,sdp.deriv_eq]
    exact ((hasDerivAt_const (0:ℝ) (1:ℝ)).prodMk sh.deriv.differentiableAt.hasDerivAt).deriv
  have s2q : iteratedDeriv 2 q 0=0 := by
    have d : deriv q=fun _ => ((1,0):Plane) := funext (fun x =>
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x V)).deriv)
    simp [iteratedDeriv_succ,d]
  have sp : ContDiffAt ℝ 2 p 0 := contDiffAt_id.prodMk sh.contDiffAt
  have sq : ContDiffAt ℝ 2 q 0 := contDiffAt_id.prodMk contDiffAt_const
  have hp := iteratedDeriv_vcomp_two (f:=p) (g:=F) (by simpa [p,base] using (sf.contDiffAt : ContDiffAt ℝ 2 F (0,V))) sp
  have hq := iteratedDeriv_vcomp_two (f:=q) (g:=F) sf.contDiffAt sq
  change (F ∘ p) =ᶠ[𝓝 0] (fun _ => 0) at hit
  have z : iteratedDeriv 2 (F ∘ p) 0=0 := (hit.iteratedDeriv_eq 2).trans (by simp)
  have r : iteratedDeriv 2 (F ∘ q) 0=K := by simpa only [iteratedDeriv_succ,iteratedDeriv_zero,Function.comp_def,q] using ddb
  rw [z,vp,s2p,show p 0=(0,V) by simp [p,base],vertical] at hp
  rw [r,dq.deriv,s2q,map_zero,add_zero] at hq
  change K=iteratedFDeriv ℝ 2 F (0,V) _ at hq
  linarith

end SE2Inverse.ZeroHeading

namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter
open scoped Topology ContDiff

private theorem reduced_kernel {W : CellCoordinates → ℝ} {z : CellCoordinates}
    (sm : DifferentiableAt ℝ W z) :
    (∃ d : CellCoordinates, d≠0 ∧ fderiv ℝ (fun w : CellCoordinates => (w.1,W w)) z d=0) ↔
      deriv (fun b => W (z.1,b)) z.2=0 := by
  let L := fderiv ℝ W z
  have chart := (hasFDerivAt_fst (𝕜:=ℝ) (p:=z)).prodMk sm.hasFDerivAt
  have vertical (b : ℝ) : L (0,b)=b*L (0,1) := by
    rw [show ((0,b):CellCoordinates)=b • ((0,1):CellCoordinates) by ext <;> simp,map_smul];rfl
  have slope := (sm.hasFDerivAt.comp_hasDerivAt (l:=W) (f:=fun b : ℝ => (z.1,b)) z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))).deriv
  change deriv (fun b => W (z.1,b)) z.2=L (0,1) at slope
  rw [slope,chart.fderiv]
  constructor
  · rintro ⟨⟨a,b⟩,ne,zero⟩
    change (a,L (a,b))=0 at zero
    have za : a=0 := congrArg Prod.fst zero
    subst a
    have nb : b≠0 := by intro hb; apply ne; simp [hb]
    have zb : L (0,b)=0 := congrArg Prod.snd zero
    rw [vertical] at zb
    exact (mul_eq_zero.mp zb).resolve_left nb
  · intro zero
    exact ⟨(0,1),by simp,Prod.ext rfl zero⟩

/-- In regular target coordinates (U,V) and midpoint offset b, the
criticality equation is a single analytic graph V=h(U,b). At fixed
central U this graph is tangent to V=V₀ with second derivative 6C. -/
theorem central_critical_graph {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) {n : ℕ} (hn : 0<n)
    (regular : K k≠2*Floquet.E k) :
    let T := (fullCellChart n 1 k 0 (π/2)).1
    ∃ (g : CellCoordinates → ℝ×ℝ) (W : CellCoordinates → ℝ) (C : ℝ) (h : ℝ×ℝ → ℝ),
      g (T,0)=(k,0) ∧ AnalyticAt ℝ g (T,0) ∧ AnalyticAt ℝ W (T,0) ∧
      (∀ᶠ z in 𝓝 (T,0), fullCellChart n 1 (g z).1 (g z).2 (π/2+z.2)=(z.1,W z)) ∧
      C≠0 ∧ deriv (deriv (deriv (fun b => W (T,b)))) 0=6*C ∧
      h (T.1,0)=T.2 ∧ AnalyticAt ℝ h (T.1,0) ∧
      (∀ᶠ z in 𝓝 (T,0), (∃ d : CellCoordinates, d≠0 ∧
        fderiv ℝ (fun w : CellCoordinates => (w.1,W w)) z d=0) ↔ h (z.1.1,z.2)=z.1.2) ∧
      deriv (fun b => h (T.1,b)) 0=0 ∧ deriv (deriv (fun b => h (T.1,b))) 0=6*C := by
  intro T
  obtain ⟨g,W,C,R,g0,sg,sw,physical,nz,sR,cubic,mixed⟩ := central_cusp_derivative_tests hk hn regular
  change ∀ᶠ b in 𝓝 0, W (T,b)=C*b^3+b^5*R b at cubic
  obtain ⟨first,second,third⟩ := cubic_derivatives sR cubic
  let G := fun z : (ℝ×ℝ)×ℝ => deriv (fun b => W ((z.1.1,z.2),b)) z.1.2
  let base : (ℝ×ℝ)×ℝ := ((T.1,0),T.2)
  have gs : ContDiffAt ℝ ω G base := by
    have H : ContDiffAt ℝ ω (Function.uncurry (fun (t : (ℝ×ℝ)×ℝ) x => W ((t.1.1,t.2),x))) (base,base.1.2) :=
      sw.contDiffAt.comp (g:=W) (f:=fun t : ((ℝ×ℝ)×ℝ)×ℝ => ((t.1.1.1,t.1.2),t.2)) _ (by fun_prop)
    exact (H.fderiv (g:=fun t : (ℝ×ℝ)×ℝ => t.1.2) (m:=ω) (by fun_prop) (by simp)).clm_apply contDiffAt_const
  have zero : G base=0 := first
  let L := fderiv ℝ G base
  have d := (gs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (l:=G)
    (f:=fun v : ℝ => ((T.1,0),v)) T.2 ((hasDerivAt_const T.2 (T.1,(0:ℝ))).prodMk (hasDerivAt_id' T.2))
  have unit : L (0,1)= -1 := d.unique mixed
  have inv : (L.comp (ContinuousLinearMap.inr ℝ (ℝ×ℝ) ℝ)).IsInvertible := by
    have ne : L (0,1)≠0 := by rw [unit];norm_num
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L (0,1)) ne),?_⟩
    ext;change 1*L (0,1)=L (0,1);rw [one_mul]
  let h := gs.implicitFunction (by decide) inv
  have h0 : h (T.1,0)=T.2 := gs.implicitFunction_apply_self (by decide) inv
  have sh : AnalyticAt ℝ h (T.1,0) := (gs.contDiffAt_implicitFunction (by decide) inv).analyticAt
  have hit := gs.eventually_apply_implicitFunction (by decide) inv
  have unique := gs.eventually_apply_eq_iff_implicitFunction (by decide) inv
  rw [zero] at hit unique
  have path : ContinuousAt (fun z : CellCoordinates => ((z.1.1,z.2),z.1.2)) (T,0) := by fun_prop
  have fixU : ContinuousAt (fun b : ℝ => (T.1,b)) 0 := continuousAt_const.prodMk continuousAt_id
  let F := fun w : ℝ×ℝ => G ((T.1,w.1),w.2)
  have sF : AnalyticAt ℝ F (0,T.2) := by
    have pack : ContDiffAt ℝ ω (fun w : ℝ×ℝ => ((T.1,w.1),w.2)) (0,T.2) := by fun_prop
    exact (gs.comp (g:=G) (f:=fun w : Plane => ((T.1,w.1),w.2)) (0,T.2) pack).analyticAt
  have sh' : AnalyticAt ℝ (fun b : ℝ => h (T.1,b)) 0 := sh.comp (f:=fun b : ℝ => (T.1,b)) (by fun_prop)
  have bend := level_graph_bend sF sh' h0 (fixU.tendsto.eventually hit) mixed second third
  refine ⟨g,W,C,h,g0,sg,sw,physical,nz,third,h0,sh,?_,bend⟩
  filter_upwards [sw.eventually_analyticAt,path.tendsto.eventually unique] with z sz eq
  exact (reduced_kernel sz.differentiableAt).trans eq
end SE2Inverse.ZeroHeading
