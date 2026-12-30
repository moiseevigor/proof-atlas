import SE2Conjugate.UmbilicTransport
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
namespace JacobiConcrete.Umbilic
open Set Real Filter AmplitudeChart
open scoped Topology ContDiff

/-- At a stationary point the acceleration of a source curve makes no
contribution to the second derivative of the scalar observable. -/
theorem stationary_curve_second {F : V3 → ℝ} {γ : ℝ → V3}
    (hF : ContDiffAt ℝ 2 F (γ 0)) (hγ : ContDiffAt ℝ 2 γ 0)
    (stationary : fderiv ℝ F (γ 0)=0) :
    deriv (deriv (F ∘ γ)) 0 =
      fderiv ℝ (fderiv ℝ F) (γ 0) (deriv γ 0) (deriv γ 0) := by
  have dγ := (hγ.differentiableAt (by simp)).hasDerivAt
  have dDF := (hF.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have dDγ := (hγ.derivWithin (m:=1) (by norm_num)).differentiableAt (by simp)
  have hd := (dDF.hasFDerivAt.comp_hasDerivAt 0 dγ).clm_apply dDγ.hasDerivAt
  have eq : deriv (F ∘ γ) =ᶠ[𝓝 0] fun t => fderiv ℝ F (γ t) (deriv γ t) := by
    filter_upwards [hγ.eventually (by simp), hγ.continuousAt (hF.eventually (by simp))] with t ht hu
    change ContDiffAt ℝ 2 F (γ t) at hu
    exact ((hu.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (ht.differentiableAt (by simp)).hasDerivAt).deriv
  rw [eq.deriv_eq]
  simpa [Function.comp_def,stationary] using hd.deriv

def physicalU (y : V3) := (geometricTarget (y 2) (y 0) (y 1)).1.1

theorem physicalU_smooth {y : V3} (hk : y 2∈Ioo (0:ℝ) 1) : ContDiffAt ℝ ∞ physicalU y := by
  let pair := fun z : V3 => (z 2,z 0)
  have cp : ContDiffAt ℝ ∞ pair y := by dsimp [pair]; fun_prop
  obtain ⟨F,E⟩ := incomplete_integrals_smooth (z:=pair y) hk
  have q := (F.sub E).comp y cp
  have sp (i : Fin 3) : ContDiffAt ℝ ∞ (fun z : V3 => speed (z 2) (z i)) y := by
    have pos := (radicand_pos _ hk.1 hk.2 (y i)).ne'
    unfold speed; fun_prop (disch := assumption)
  have H := (q.mul (sp 1)).div (sp 0) (speed_pos _ hk.1 hk.2 _).ne'
  apply H.congr_of_eventuallyEq
  filter_upwards [(continuous_apply (2:Fin 3)).continuousAt (Ioo_mem_nhds hk.1 hk.2)] with w hw
  exact congrArg (fun z : (ℝ×ℝ)×ℝ => z.1.1) (geometric_target_components hw (w 0) (w 1))

private def unitAxis (i : Fin 3) : V3 := Pi.single i 1

private def axisLine (i : Fin 3) (a : V3) (t : ℝ) : V3 := Function.update a i t

@[simp] private theorem axis_center (i : Fin 3) (a : V3) : axisLine i a (a i)=a := Function.update_eq_self ..

private theorem axis_deriv (i : Fin 3) (a : V3) (t : ℝ) :
    HasDerivAt (axisLine i a) (unitAxis i) t := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases h : j=i
  · subst j; simpa [axisLine,unitAxis] using hasDerivAt_id' t
  · simpa [axisLine,unitAxis,h] using hasDerivAt_const t (a j)

private def partialAxis (F : V3 → ℝ) (i : Fin 3) (a : V3) :=
  deriv (F ∘ axisLine i a) (a i)

private theorem partial_eq {F : V3 → ℝ} {a : V3} (i : Fin 3) (h : DifferentiableAt ℝ F a) :
    partialAxis F i a=fderiv ℝ F a (unitAxis i) :=
  (HasFDerivAt.comp_hasDerivAt_of_eq _ h.hasFDerivAt (axis_deriv i a _) (axis_center i a).symm).deriv

private theorem second_partial_eq {F : V3 → ℝ} {a : V3} (i j : Fin 3) (sm : ContDiffAt ℝ 2 F a) :
    partialAxis (partialAxis F i) j a = fderiv ℝ (fderiv ℝ F) a (unitAxis j) (unitAxis i) := by
  let L := axisLine j a
  have line := axis_deriv j a (a j)
  have center : L (a j)=a := axis_center j a
  have dDF := (sm.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have dg := HasFDerivAt.comp_hasDerivAt_of_eq _ dDF.hasFDerivAt line center.symm
  have applyConst := dg.clm_apply (hasDerivAt_const (a j) (unitAxis i))
  have eq : partialAxis F i ∘ L =ᶠ[𝓝 (a j)] fun t => fderiv ℝ F (L t) (unitAxis i) := by
    have H : ∀ᶠ t in 𝓝 (a j), ContDiffAt ℝ 2 F (L t) :=
      line.continuousAt (center ▸ sm.eventually (by simp))
    filter_upwards [H] with t ht using partial_eq i (ht.differentiableAt (by simp))
  change deriv (partialAxis F i ∘ L) (a j)=_
  rw [eq.deriv_eq]
  simpa [L,Function.comp_def] using applyConst.deriv

theorem physicalU_stationary {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k) :
    fderiv ℝ physicalU ![π,π/2,k]=0 := by
  let a : V3 := ![π,π/2,k]
  let D := fderiv ℝ physicalU a
  have sm := (physicalU_smooth (y:=a) hk).differentiableAt (by simp)
  have ja : HasDerivAt (fun t : ℝ => (![t,π/2,k] : V3)) ![1,0,0] π := by
    apply hasDerivAt_pi.mpr; intro i; fin_cases i
    exacts [hasDerivAt_id' _,hasDerivAt_const _ _,hasDerivAt_const _ _]
  have jb : HasDerivAt (fun t : ℝ => (![π,t,k] : V3)) ![0,1,0] (π/2) := by
    apply hasDerivAt_pi.mpr; intro i; fin_cases i
    exacts [hasDerivAt_const _ _,hasDerivAt_id' _,hasDerivAt_const _ _]
  have jk : HasDerivAt (fun t : ℝ => (![π,π/2,t] : V3)) ![0,0,1] k := by
    apply hasDerivAt_pi.mpr; intro i; fin_cases i
    exacts [hasDerivAt_const _ _,hasDerivAt_const _ _,hasDerivAt_id' _]
  have da : D ![1,0,0]=0 := (HasFDerivAt.comp_hasDerivAt (l:=physicalU) π sm.hasFDerivAt ja).unique
    (geometric_mixed_slices hk π (π/2)).1
  have db : D ![0,1,0]=0 := (HasFDerivAt.comp_hasDerivAt (l:=physicalU) (π/2) sm.hasFDerivAt jb).unique
    (geometric_mixed_slices hk π (π/2)).2
  have dk : D ![0,0,1]=0 := (HasFDerivAt.comp_hasDerivAt (l:=physicalU) k sm.hasFDerivAt jk).unique
    (critical_modulus_curvature hk crit).1
  apply ContinuousLinearMap.ext; intro v
  have split : v=v 0 • (![1,0,0] : V3)+v 1 • (![0,1,0] : V3)+v 2 • (![0,0,1] : V3) := by
    ext i; fin_cases i <;> simp
  change D v=0
  rw [split,map_add,map_add,map_smul,map_smul,map_smul,da,db,dk]; simp

theorem physicalU_hessian_frame {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k)
    (z x y : ℝ) :
    let p : V3 := ![π,π/2,k]
    let v : V3 := ![z/k-K k*y,x,k*(1-k^2)*y]
    fderiv ℝ (fderiv ℝ physicalU) p v v / 2 =
      K k*sqrt (1-k^2)/2*z^2+a k*x^2+b k*y^2+c k*z*y := by
  intro p v
  let H := fderiv ℝ (fderiv ℝ physicalU) p
  have sm : ContDiffAt ℝ 2 physicalU p := contDiffAt_infty.mp (physicalU_smooth (y:=p) hk) 2
  have sym := sm.isSymmSndFDerivAt (by simp)
  have entry (i j : Fin 3) : H (unitAxis j) (unitAxis i)=partialAxis (partialAxis physicalU i) j p :=
    (second_partial_eq i j sm).symm
  have split : v=v 0 • unitAxis 0+v 1 • unitAxis 1+v 2 • unitAxis 2 := by
    ext i; fin_cases i <;> simp [unitAxis]
  have sums (i j : Fin 3) : H (unitAxis i) (unitAxis j)=H (unitAxis j) (unitAxis i) :=
    sym _ _
  have contract := geometric_U_quadratic hk crit z x y
  let P (i j : Fin 3) := partialAxis (partialAxis physicalU i) j p
  change (P 0 0*(v 0)^2+P 1 1*(v 1)^2+P 2 2*(v 2)^2)/2+
    P 0 1*v 0*v 1+P 0 2*v 0*v 2+P 1 2*v 1*v 2=_ at contract
  change H v v / 2=_
  calc
    _ = (P 0 0*(v 0)^2+P 1 1*(v 1)^2+P 2 2*(v 2)^2)/2+
        P 0 1*v 0*v 1+P 0 2*v 0*v 2+P 1 2*v 1*v 2 := by
      conv_lhs => rw [split]
      simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
      rw [sums 0 1,sums 0 2,sums 1 2]
      simp only [entry,P]
      ring
    _ = _ := contract

private theorem subtract_square_second {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) (c z : ℝ) :
    deriv (deriv (fun t => g t-c*(t*z)^2)) 0=deriv (deriv g) 0-2*c*z^2 := by
  have sq (t : ℝ) : HasDerivAt (fun s : ℝ => c*(s*z)^2) (2*c*z^2*t) t := by
    apply ((((hasDerivAt_id' t).mul_const z).pow 2).const_mul c).congr_deriv
    ring
  have eq : deriv (fun t => g t-c*(t*z)^2) =ᶠ[𝓝 0] fun t => deriv g t-2*c*z^2*t := by
    filter_upwards [hg.eventually (by simp)] with t ht
    exact ((ht.differentiableAt (by simp)).hasDerivAt.sub (sq t)).deriv
  rw [eq.deriv_eq]
  have h := (hg.derivWithin (m:=1) (by norm_num)).differentiableAt (by simp)
  exact (h.hasDerivAt.sub ((hasDerivAt_id' (0:ℝ)).const_mul (2*c*z^2))).deriv.trans (by simp)

/-- Both singular quadratics on the same inverse image of a line in the exact
regular chart. The spatial change subtracts the manuscript's pure square. -/
theorem straightened_singular_quadratics {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k)
    (z x y : ℝ) :
    let p : V3 := ![π,π/2,k]
    let q : V3 := ![z,x,k*(1-k^2)*y]
    let C := K k*sqrt (1-k^2)/2
    ∃ γ : ℝ → V3, γ 0=p ∧ ContDiffAt ℝ ∞ γ 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), regularCoordinates k (γ t)=regularCoordinates k p+t • q) ∧
      deriv (deriv (fun t => physicalU (γ t)-C*(physicalV (γ t)-physicalV p)^2)) 0 / 2 =
        a k*x^2+b k*y^2+c k*z*y ∧
      ∃ G : ℝ → ℝ, ContinuousAt G 0 ∧ G 0=K k*k*x*y-z*x ∧
        ∀ᶠ t in 𝓝 (0:ℝ), (geometricTarget (γ t 2) (γ t 0) (γ t 1)).2=t^2*G t := by
  intro p q C
  obtain ⟨γ,h0,hv,hline,hW⟩ := straightened_heading hk crit z x y
  obtain ⟨e,he,hp,hi,_⟩ := critical_regular_chart hk crit
  change p∈e.source at hp
  change ContDiffAt ℝ ∞ (e.symm : V3 → V3) (e p) at hi
  change γ 0=p at h0
  let l := fun t : ℝ => e p+t • q
  have l0 : l 0=e p := by simp [l]
  have smLine : ContDiffAt ℝ ∞ l 0 := by dsimp [l]; fun_prop
  have smInv : ContDiffAt ℝ ∞ ((e.symm : V3 → V3) ∘ l) 0 := (l0 ▸ hi).comp 0 smLine
  have same : γ =ᶠ[𝓝 0] (e.symm : V3 → V3) ∘ l := by
    filter_upwards [hline,hv.continuousAt (e.open_source.mem_nhds (h0 ▸ hp))] with t ht hs
    change regularCoordinates k (γ t)=regularCoordinates k p+t • q at ht
    rw [←he] at ht
    change γ t=e.symm (e p+t • q)
    rw [←ht,e.left_inv hs]
  have smooth := smInv.congr_of_eventuallyEq same
  refine ⟨γ,h0,smooth,hline,?_,hW⟩
  have u2 : ContDiffAt ℝ 2 physicalU (γ 0) := h0 ▸ contDiffAt_infty.mp (physicalU_smooth (y:=p) hk) 2
  have path2 := contDiffAt_infty.mp smooth 2
  have hu := stationary_curve_second u2 path2 (h0 ▸ physicalU_stationary hk crit)
  rw [h0,hv.deriv] at hu
  have eq : (fun t => physicalU (γ t)-C*(physicalV (γ t)-physicalV p)^2) =ᶠ[𝓝 0]
      fun t => (physicalU ∘ γ) t-C*(t*z)^2 := by
    filter_upwards [hline] with t ht
    have hh := congrFun ht 0
    change physicalV (γ t)-physicalV p=(physicalV p-physicalV p)+t*z at hh
    simp only [sub_self,zero_add] at hh
    rw [hh]; rfl
  rw [eq.deriv.deriv_eq,subtract_square_second (u2.comp 0 path2),hu]
  have calcH := physicalU_hessian_frame hk crit z x y
  dsimp only at calcH
  dsimp only [p,C]
  linarith

end JacobiConcrete.Umbilic
