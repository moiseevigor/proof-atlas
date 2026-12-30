import SE2Conjugate.CentralCuspUnfolding
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter
open scoped Topology ContDiff
private abbrev Plane := ℝ×ℝ

/-- The two horizontal endpoint coordinates as analytic functions of
squared midpoint sine near the central source. -/
def squaredHorizontal (n : ℕ) (z : ℝ×Plane) : Plane :=
  let u := z.2
  let T := (fullCellChart n 1 u.1 u.2 (π/2)).1
  (T.1*sqrt (1+u.1^2*z.1/(1-u.1^2)),T.2*sqrt (1-z.1))

theorem squared_horizontal_realization (n : ℕ) {u : Plane} (hk : u.1∈Ioo (0:ℝ) 1)
    {b : ℝ} (hb : 0≤cos b) :
    squaredHorizontal n (sin b^2,u)=(fullCellChart n 1 u.1 u.2 (π/2+b)).1 := by
  have rad : 0<1-u.1^2 := by nlinarith [hk.1,hk.2]
  have mag : sqrt (1-u.1^2)*sqrt (1+u.1^2*sin b^2/(1-u.1^2))=sqrt (1-u.1^2*cos b^2) := by
    rw [←sqrt_mul rad.le];congr 1
    field_simp [rad.ne'];nlinarith [sin_sq_add_cos_sq b]
  have cb : sqrt (1-sin b^2)=cos b := by rw [←cos_sq',sqrt_sq hb]
  ext <;> simp [squaredHorizontal,fullCellChart,speed,sin_add,cb]
  linear_combination
    cellQ n u.1 u.2 / sqrt (1-u.1^2*sin u.2^2) * mag

/-- The derivatives in squared midpoint sine are one half the physical
second-order coefficients for modulus and amplitude. -/
theorem central_squared_rates {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) {n : ℕ} (hn : 0<n)
    (regular : K k≠2*Floquet.E k) :
    let q := 2*(n:ℝ)*(K k-Floquet.E k)
    let e := 2*(n:ℝ)*Floquet.E k
    let h := sqrt (1-k^2)
    ∃ g : ℝ → Plane, g 0=(k,0) ∧ AnalyticAt ℝ g 0 ∧
      (∀ᶠ x in 𝓝 0, squaredHorizontal n (x,g x)=squaredHorizontal n (0,(k,0))) ∧
      HasDerivAt g (-q*k/(2*(e-q)),q*e/(2*h^2*(e-q))) 0 := by
  intro q e h
  let G := squaredHorizontal n
  let z : ℝ×Plane := (0,(k,0))
  have rad : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have hh : h≠0 := (sqrt_pos.mpr rad).ne'
  have h2 : h^2=1-k^2 := sq_sqrt rad.le
  let s := -(-1:ℝ)^n
  let a := k*(e-q)/h
  let b := s*(q+k*(k*e/h^2))
  let c := s*k
  have gap : e≠q := by
    intro eq
    have ne : 2*(n:ℝ)≠0 := by positivity
    have he := mul_left_cancel₀ ne eq
    apply regular;linarith
  have ha := div_ne_zero (mul_ne_zero hk.1.ne' (sub_ne_zero.mpr gap)) hh
  have hc : c≠0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))) hk.1.ne'
  have smoothSlice : ContDiffAt ℝ ω (fun w : ℝ×Plane => (fullCellChart n 1 w.2.1 w.2.2 (π/2)).1) z :=
    ((cell_map_analytic hk n 1).comp (g:=cellMap n 1) (f:=fun w : ℝ×Plane => (w.2,π/2)) z
      (contDiffAt_snd.prodMk contDiffAt_const)).fst
  have sm : ContDiffAt ℝ ω G z := by
    apply ContDiffAt.prodMk
    · apply smoothSlice.fst.mul
      fun_prop (disch := first | exact rad.ne' | norm_num [z])
    · apply smoothSlice.snd.mul
      fun_prop (disch := norm_num [z])
  let D := fderiv ℝ G z
  let L := D.comp (ContinuousLinearMap.inr ℝ ℝ Plane)
  have formula (v : Plane) : L v=(v.1*a,v.1*b+v.2*c) := by
    have A := (sm.differentiableAt (by decide)).hasFDerivAt.comp (g:=G) (k,0)
      ((hasFDerivAt_const (0:ℝ) (k,0)).prodMk (hasFDerivAt_id (𝕜:=ℝ) (k,0)))
    have B := ((cell_map_differentiable (z:=((k,0),π/2)) hk n 1).hasFDerivAt.comp (g:=cellMap n 1) (k,0)
      ((hasFDerivAt_id (𝕜:=ℝ) (k,0)).prodMk (hasFDerivAt_const (π/2) (k,0)))).fst
    have eqFun : (G ∘ Prod.mk 0) = fun v : Plane => (cellMap n 1 (v,π/2)).1 := by
      funext v; simp [G,squaredHorizontal,cellMap]
    rw [eqFun] at A
    have eq := congrArg (fun M : Plane →L[ℝ] Plane => M v) (A.unique B)
    change L v=(fderiv ℝ (cellMap n 1) ((k,0),π/2) (v,0)).1 at eq
    rw [eq,central_endpoint_differential hk n]
  have bij : Function.Bijective L := by
    constructor
    · intro v w eq
      rw [formula,formula] at eq
      have x := mul_right_cancel₀ ha (congrArg Prod.fst eq)
      exact Prod.ext x (mul_right_cancel₀ hc (add_left_cancel (x ▸ congrArg Prod.snd eq)))
    · intro w
      refine ⟨(w.1/a,(w.2-(w.1/a)*b)/c),?_⟩
      rw [formula];ext <;> simp [show a≠0 from ha,hc]
  have inv : L.IsInvertible := ⟨(LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquiv,rfl⟩
  let g := sm.implicitFunction (by decide) inv
  have g0 : g 0=(k,0) := sm.implicitFunction_apply_self (by decide) inv
  have sg := sm.contDiffAt_implicitFunction (by decide) inv
  have hit : ∀ᶠ x in 𝓝 0, G (x,g x)=G z := sm.eventually_apply_implicitFunction (by decide) inv
  let v := deriv g 0
  have dg : HasDerivAt g v 0 := (sg.differentiableAt (by decide)).hasDerivAt
  have sm0 : HasFDerivAt G D (0,g 0) := g0 ▸ (sm.differentiableAt (by decide)).hasFDerivAt
  have zero := (sm0.comp_hasDerivAt (l:=G) 0 ((hasDerivAt_id' 0).prodMk dg)).unique
    ((hasDerivAt_const (0:ℝ) (G z)).congr_of_eventuallyEq hit)
  have dx := (sm.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (l:=G)
    (f:=fun x : ℝ => (x,(k,(0:ℝ)))) 0 ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (k,(0:ℝ))))
  have dU := (((((hasDerivAt_id' (0:ℝ)).const_mul (k^2)).div_const (1-k^2)).const_add 1).sqrt
    (by simp)).const_mul (q*h)
  have dV := (((hasDerivAt_id' (0:ℝ)).const_sub 1).sqrt (by norm_num)).const_mul (s*k*q)
  have rate : HasDerivAt (fun x => G (x,(k,0)))
      (q*h*(k^2/(1-k^2)/2),s*k*q*(-1/2)) 0 := by
    simpa [G,squaredHorizontal,fullCellChart,cellV,cellQ,speed,q,h,s,firstIntegral_zero,
      secondIntegral_zero,Function.comp_def,Pi.div_def, mul_assoc] using dU.prodMk dV
  have drift : D (1,0)=(q*h*(k^2/(1-k^2)/2),s*k*q*(-1/2)) := dx.unique rate
  change D (1,v)=0 at zero
  have split : ((1,v):ℝ×Plane)=(1,0)+(0,v) := by simp
  rw [split,map_add,drift,show D (0,v)=L v from rfl,formula] at zero
  let expected : Plane := (-q*k/(2*(e-q)),q*e/(2*h^2*(e-q)))
  have cancel : (q*h*(k^2/(1-k^2)/2),s*k*q*(-1/2))+L expected=0 := by
    rw [formula,← h2]
    ext <;> dsimp [expected,a,b,c] <;> field_simp [hh,sub_ne_zero.mpr gap] <;> ring_nf
    rw [h2];ring
  have vel := bij.1 (add_left_cancel ((show (q*h*(k^2/(1-k^2)/2),s*k*q*(-1/2))+L v=0 by rwa [formula]).trans cancel.symm))
  exact ⟨g,g0,sg.analyticAt,hit,dg.congr_deriv vel⟩
end SE2Inverse.ZeroHeading

namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter
open scoped Topology ContDiff

private theorem analytic_dslope {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (dslope f 0) 0 := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨_,hp.has_fpower_series_dslope_fslope⟩

private theorem slope_identity (f : ℝ → ℝ) (x : ℝ) :
    x*dslope f 0 x=f x-f 0 := by simpa using sub_smul_dslope f 0 x

/-- At fixed central horizontal target the heading equals its nonzero
cubic term plus a fifth power times a locally analytic remainder. -/
theorem central_cubic_expansion {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) {n : ℕ} (hn : 0<n)
    (regular : K k≠2*Floquet.E k) :
    let q := 2*(n:ℝ)*(K k-Floquet.E k)
    let e := 2*(n:ℝ)*Floquet.E k
    let h := sqrt (1-k^2)
    let C := (-1:ℝ)^n*k*q*e/(2*h^2*(e-q))
    let T := (fullCellChart n 1 k 0 (π/2)).1
    C≠0 ∧ ∃ (u : ℝ → ℝ×ℝ) (R : ℝ → ℝ),
      u 0=(k,0) ∧ AnalyticAt ℝ u 0 ∧ AnalyticAt ℝ R 0 ∧
      ∀ᶠ b in 𝓝 0, fullCellChart n 1 (u b).1 (u b).2 (π/2+b)=(T,C*b^3+b^5*R b) := by
  intro q e h C T
  have rad : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have ep : 0<Floquet.E k := by simpa only [full_E] using (full k hk.1 hk.2).E_pos
  have kp : Floquet.E k<K k := by simpa only [full_E,full_K] using (full k hk.1 hk.2).E_lt_K
  have qp : 0<q := mul_pos (by positivity) (sub_pos.mpr kp)
  have epos : 0<e := by dsimp [e];positivity
  have gap : e≠q := by
    intro eq
    have ne : 2*(n:ℝ)≠0 := by positivity
    have he := mul_left_cancel₀ ne eq
    apply regular;linarith
  constructor
  · dsimp [C]; exact div_ne_zero (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hk.1.ne') qp.ne') epos.ne')
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (sqrt_pos.mpr rad).ne')) (sub_ne_zero.mpr gap))
  obtain ⟨g,g0,sg,hit,dg⟩ := central_squared_rates hk hn regular
  let f := fun x => centralHeadingSlope n (g x)
  let d := dslope f 0
  let S := dslope sin 0
  let B := fun b => d (sin b^2)*S b^3
  have f0 : f 0=0 := by simp [f,centralHeadingSlope,g0]
  have fA : AnalyticAt ℝ f 0 := by
    apply ContDiffAt.analyticAt
    unfold f centralHeadingSlope
    have ag : ContDiffAt ℝ ω g 0 := sg.contDiffAt
    have nz : speed (g 0).1 (g 0).2≠0 := by simp [g0,speed]
    have sp : ContDiffAt ℝ ω (fun x => speed (g x).1 (g x).2) 0 := by
      unfold speed;fun_prop (disch := simp [g0])
    fun_prop (disch := assumption)
  have df : HasDerivAt f C 0 := by
    have den : DifferentiableAt ℝ (fun x => speed (g x).1 (g x).2) 0 := by
      unfold speed
      have ag := sg.differentiableAt
      fun_prop (disch := simp [g0])
    have dk : HasDerivAt (fun x => (g x).1) (-q*k/(2*(e-q))) 0 := dg.fst
    have dA : HasDerivAt (fun x => (g x).2) (q*e/(2*h^2*(e-q))) 0 := dg.snd
    have der := (((dk.mul_const ((-1:ℝ)^n)).mul dA.sin).div den.hasDerivAt
      (show speed (g 0).1 (g 0).2≠0 by simp [g0,speed]))
    apply der.congr_deriv
    simp [C,q,e,h,g0,speed];ring
  have sa : AnalyticAt ℝ S 0 := analytic_dslope (by fun_prop)
  have da := analytic_dslope fA
  have sa0 : S 0=1 := by simp [S,dslope_same]
  have term (b : ℝ) : b*S b=sin b := by simpa [S] using slope_identity sin b
  have seven (b : ℝ) : S (-b)=S b := by
    by_cases z : b=0
    · simp [z]
    · apply mul_left_cancel₀ z
      linarith [term b,show (-b)*S (-b)= -sin b by simpa using term (-b)]
  have bx : AnalyticAt ℝ (fun b : ℝ => sin b^2) 0 := by fun_prop
  have bA : AnalyticAt ℝ B 0 := by
    have dd : AnalyticAt ℝ d (sin 0^2) := by simpa [d] using da
    exact (dd.comp (f:=fun b : ℝ => sin b^2) bx).mul (sa.pow _)
  have b0 : B 0=C := by simp [B,d,sa0,dslope_same,df.deriv]
  have even (b : ℝ) : B (-b)=B b := by simp [B,seven]
  have bflat : deriv B 0=0 := by
    have base := bA.differentiableAt.hasDerivAt
    have baseNeg : HasDerivAt B (deriv B 0) (-0) := by simpa using base
    have neg := baseNeg.comp (0:ℝ) (hasDerivAt_neg' (0:ℝ))
    have dneg := neg.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun x => (even x).symm))
    linarith [base.unique dneg]
  let R := dslope (dslope B 0) 0
  have remainder (b : ℝ) : B b=C+b^2*R b := by
    have d1 := slope_identity B b
    have d2 := slope_identity (dslope B 0) b
    rw [dslope_same,bflat,sub_zero] at d2
    rw [b0,← d2] at d1
    dsimp [R];linarith only [d1,show b*(b*dslope (dslope B 0) 0 b)=b^2*dslope (dslope B 0) 0 b by ring]
  let u := fun b => g (sin b^2)
  have ug : AnalyticAt ℝ u 0 := (by simpa using sg : AnalyticAt ℝ g (sin 0^2)).comp (f:=fun b : ℝ => sin b^2) bx
  have kr : ∀ᶠ b in 𝓝 0, (u b).1∈Ioo (0:ℝ) 1 :=
    ug.continuousAt.fst.eventually (Ioo_mem_nhds (by simpa [u,g0] using hk.1) (by simpa [u,g0] using hk.2))
  have cospos : ∀ᶠ b : ℝ in 𝓝 0, 0<cos b := continuous_cos.continuousAt.eventually (Ioi_mem_nhds (by simp))
  refine ⟨u,R,by simp [u,g0],ug,analytic_dslope (analytic_dslope bA),?_⟩
  have hlim : Tendsto (fun b : ℝ => sin b^2) (𝓝 0) (𝓝 0) := by simpa using bx.continuousAt.tendsto
  filter_upwards [hlim.eventually hit,kr,cospos] with b eq domain pos
  refine Prod.ext ?_ ?_
  · rw [←squared_horizontal_realization n domain pos.le]
    simpa [squaredHorizontal,T] using eq
  · change -((u b).1)*(-1:ℝ)^n*sin (u b).2*cos (π/2+b)/speed (u b).1 (u b).2=_
    have fac : f (sin b^2)=sin b^2*d (sin b^2) := by simpa [d,f0] using (slope_identity f (sin b^2)).symm
    calc
      _ = f (sin b^2)*sin b := by dsimp [f,u,centralHeadingSlope];simp [cos_add];ring
      _ = b^3*B b := by rw [fac];dsimp [B];nth_rewrite 1 [←term b];ring_nf; rw [←term b]; ring
      _ = _ := by rw [remainder];ring

end SE2Inverse.ZeroHeading

namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter
open scoped Topology ContDiff

/-- Both cusp derivative tests hold for the same analytic reduced heading
in the physical chart. Local uniqueness of the horizontal inverse identifies
the fixed-target cubic curve with the slice of the unfolding. -/
theorem central_cusp_derivative_tests {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) {n : ℕ} (hn : 0<n)
    (regular : K k≠2*Floquet.E k) :
    let T := (fullCellChart n 1 k 0 (π/2)).1
    ∃ (g : CellCoordinates → ℝ×ℝ) (W : CellCoordinates → ℝ) (C : ℝ) (R : ℝ → ℝ),
      g (T,0)=(k,0) ∧ AnalyticAt ℝ g (T,0) ∧ AnalyticAt ℝ W (T,0) ∧
      (∀ᶠ z in 𝓝 (T,0), fullCellChart n 1 (g z).1 (g z).2 (π/2+z.2)=(z.1,W z)) ∧
      C≠0 ∧ AnalyticAt ℝ R 0 ∧ (∀ᶠ b in 𝓝 0, W (T,b)=C*b^3+b^5*R b) ∧
      HasDerivAt (fun y => deriv (fun b => W ((T.1,y),b)) 0) (-1) T.2 := by
  intro T
  obtain ⟨g,g0,sg,Wg⟩ := central_horizontal_graph hk hn regular
  obtain ⟨Wg',W0,aW,ag,sW,realized,_,mixed⟩ := central_unfolding_rate hk hn regular
  obtain ⟨nz,u,R,u0,su,sR,cubic⟩ := central_cubic_expansion hk hn regular
  change Wg' (T,0)=(k,0) at aW
  have slice : ContinuousAt (fun b : ℝ => (T,b)) 0 := continuousAt_const.prodMk continuousAt_id
  have test (f : ℝ → ℝ×ℝ) (f0 : f 0=(k,0)) (sf : ContinuousAt f 0) :
      ∀ᶠ b in 𝓝 0, (fullCellChart n 1 (f b).1 (f b).2 (π/2+b)).1=T ↔ g (T,b)=f b := by
    have H := slice.prodMk sf
    have path : Tendsto (fun b => ((T,b),f b)) (𝓝 0) (𝓝 ((T,0),(k,0))) := by simpa [f0] using H.tendsto
    exact path.eventually Wg.2
  refine ⟨Wg',W0,_,R,aW,ag,sW,realized,nz,sR,?_,mixed⟩
  · filter_upwards [test u u0 su.continuousAt,test (fun b => Wg' (T,b)) aW
       (ag.continuousAt.comp (f:=fun b : ℝ => (T,b)) slice),
       slice.tendsto.eventually realized,cubic] with b testU testG phys cub
    have hg := congrArg Prod.fst phys
    have hu := congrArg Prod.fst cub
    have eq := (testG.mp hg).symm.trans (testU.mp hu)
    have same := congrArg Prod.snd phys
    change (fullCellChart n 1 (Wg' (T,b)).1 (Wg' (T,b)).2 (π/2+b)).2=W0 (T,b) at same
    rw [eq] at same
    exact same.symm.trans (congrArg Prod.snd cub)
end SE2Inverse.ZeroHeading
