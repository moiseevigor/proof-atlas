import SE2Conjugate.ZeroHeadingCentralRank
import SE2Conjugate.ZeroHeadingFoldGraph

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter
open scoped Topology ContDiff

/-- Analyticity of all three endpoint coordinates in the physical cell chart. -/
theorem cell_map_analytic {z : CellCoordinates} (hk : z.1.1∈Ioo (0:ℝ) 1) (n : ℕ) (σ : ℝ) :
    ContDiffAt ℝ ω (cellMap n σ) z := by
  obtain ⟨fa,ea⟩ := AnalyticElliptic.incomplete_analytic (w:=z.1) hk
  obtain ⟨fc,ec⟩ := AnalyticElliptic.incomplete_analytic (w:=(z.1.1,π/2)) hk
  have fixed : ContDiffAt ℝ ω (fun w : CellCoordinates => (w.1.1,π/2)) z := by fun_prop
  have F : ContDiffAt ℝ ω (fun w : CellCoordinates => firstIntegral w.1.1 w.1.2) z := fa.contDiffAt.comp (g:=fun t : ℝ×ℝ => firstIntegral t.1 t.2) z contDiffAt_fst
  have E : ContDiffAt ℝ ω (fun w : CellCoordinates => secondIntegral w.1.1 w.1.2) z := ea.contDiffAt.comp (g:=fun t : ℝ×ℝ => secondIntegral t.1 t.2) z contDiffAt_fst
  have Kc : ContDiffAt ℝ ω (fun w : CellCoordinates => K w.1.1) z :=
    fc.contDiffAt.comp (g:=fun t : ℝ×ℝ => firstIntegral t.1 t.2) z fixed
  have Ec : ContDiffAt ℝ ω (fun w : CellCoordinates => Floquet.E w.1.1) z :=
    ec.contDiffAt.comp (g:=fun t : ℝ×ℝ => secondIntegral t.1 t.2) z fixed
  have Q : ContDiffAt ℝ ω (fun w : CellCoordinates => cellQ n w.1.1 w.1.2) z :=
    ((contDiffAt_const.mul (Kc.sub Ec)).add F).sub E
  have speedD (f : CellCoordinates → ℝ) (hf : ContDiffAt ℝ ω f z) :
      ContDiffAt ℝ ω (fun w => speed w.1.1 (f w)) z := by
    unfold speed
    fun_prop (disch := exact (radicand_pos z.1.1 hk.1 hk.2 (f z)).ne')
  have dA := speedD (fun w => w.1.2) (by fun_prop)
  have dη := speedD Prod.snd contDiffAt_snd
  have nz := (speed_pos z.1.1 hk.1 hk.2 z.1.2).ne'
  unfold cellMap fullCellChart cellV
  fun_prop (disch := assumption)

private abbrev HPlane := ℝ×ℝ

/-- Horizontal coordinates are even and heading is odd in the midpoint offset. -/
theorem central_midpoint_parity (n : ℕ) (l A b : ℝ) :
    fullCellChart n 1 l A (π/2-b) =
      ((fullCellChart n 1 l A (π/2+b)).1,-(fullCellChart n 1 l A (π/2+b)).2) := by
  simp [fullCellChart,speed,sin_sub,sin_add,cos_sub,cos_add,neg_div]

/-- At every regular central overlap, solve the two horizontal target coordinates
for modulus and amplitude, retaining the midpoint offset as a parameter. -/
theorem central_horizontal_graph {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) {n : ℕ} (hn : 0<n)
    (regular : K k≠2*Floquet.E k) :
    let T := (fullCellChart n 1 k 0 (π/2)).1
    ∃ g : CellCoordinates → HPlane, g (T,0)=(k,0) ∧ AnalyticAt ℝ g (T,0) ∧
      (∀ᶠ z in 𝓝 (T,0), (fullCellChart n 1 (g z).1 (g z).2 (π/2+z.2)).1=z.1) ∧
      (∀ᶠ z : CellCoordinates×HPlane in 𝓝 ((T,0),(k,0)),
        (fullCellChart n 1 z.2.1 z.2.2 (π/2+z.1.2)).1=z.1.1 ↔ g z.1=z.2) := by
  intro T
  let base : CellCoordinates×HPlane := ((T,0),(k,0))
  let pack := fun z : CellCoordinates×HPlane => (z.2,π/2+z.1.2)
  let G := fun z : CellCoordinates×HPlane => (cellMap n 1 (pack z)).1-z.1.1
  have pc : pack base=((k,0),π/2) := by simp [pack,base]
  have sp : ContDiffAt ℝ ω pack base := by unfold pack;fun_prop
  have sac : ContDiffAt ℝ ω (cellMap n 1) (pack base) := pc ▸ cell_map_analytic hk n 1
  have sm : ContDiffAt ℝ ω G base := (sac.comp (g:=cellMap n 1) base sp).fst.sub (by fun_prop)
  have zero : G base=0 := by simp [G,pc,base,T,cellMap]
  let L := (fderiv ℝ G base).comp (ContinuousLinearMap.inr ℝ CellCoordinates HPlane)
  let q := 2*(n:ℝ)*(K k-Floquet.E k)
  let e := 2*(n:ℝ)*Floquet.E k
  let h := sqrt (1-k^2)
  let s := -(-1:ℝ)^n
  let a := k*(e-q)/h
  let b := s*(q+k*(k*e/h^2))
  let c := s*k
  have ha : a≠0 := by
    have hh : h≠0 := (sqrt_pos.mpr (by nlinarith [hk.1,hk.2])).ne'
    have diff : e≠q := by
      intro eq
      have ne : 2*(n:ℝ)≠0 := by positivity
      have he := mul_left_cancel₀ ne eq
      apply regular;linarith
    exact div_ne_zero (mul_ne_zero hk.1.ne' (sub_ne_zero.mpr diff)) hh
  have hc : c≠0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))) hk.1.ne'
  have formula (v : HPlane) : L v=(v.1*a,v.1*b+v.2*c) := by
    let j := ContinuousLinearMap.inl ℝ HPlane ℝ
    let proj := ContinuousLinearMap.fst ℝ HPlane ℝ
    have A := (sm.differentiableAt (by decide)).hasFDerivAt.comp (g:=G) (k,0)
      ((hasFDerivAt_const (T,(0:ℝ)) (k,0)).prodMk (hasFDerivAt_id (𝕜:=ℝ) (k,0)))
    have B := ((cell_map_differentiable (z:=((k,0),π/2)) hk n 1).hasFDerivAt.comp (g:=cellMap n 1) (k,0)
      ((hasFDerivAt_id (𝕜:=ℝ) (k,0)).prodMk (hasFDerivAt_const (π/2) (k,0)))).fst.sub_const T
    have BB : HasFDerivAt (fun x : HPlane => G ((T,0),x))
        ((proj.comp (fderiv ℝ (cellMap n 1) ((k,0),π/2))).comp j) (k,0) := by
      convert! B using 1
      funext x; simp [G,pack]
    have eq := congrArg (fun M : HPlane →L[ℝ] HPlane => M v) (A.unique BB)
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
      rw [formula];ext <;> simp [ha,hc]
  have inv : L.IsInvertible := ⟨(LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquiv,rfl⟩
  refine ⟨sm.implicitFunction (by decide) inv,sm.implicitFunction_apply_self (by decide) inv,
    (sm.contDiffAt_implicitFunction (by decide) inv).analyticAt,?_,?_⟩
  · filter_upwards [sm.eventually_apply_implicitFunction (by decide) inv] with z eq
    exact sub_eq_zero.mp (eq.trans zero)
  · filter_upwards [sm.eventually_apply_eq_iff_implicitFunction (by decide) inv] with z eq
    rw [zero] at eq
    exact sub_eq_zero.symm.trans eq

end SE2Inverse.ZeroHeading

namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter
open scoped Topology ContDiff

/-- After fixing both horizontal target coordinates the recovered modulus
and amplitude are even in midpoint offset. The remaining endpoint
coordinate is odd, also for nearby horizontal target values. -/
theorem central_reduced_parity {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) {n : ℕ} (hn : 0<n)
    (regular : K k≠2*Floquet.E k) :
    let T := (fullCellChart n 1 k 0 (π/2)).1
    ∃ (g : CellCoordinates → ℝ×ℝ) (W : CellCoordinates → ℝ),
      g (T,0)=(k,0) ∧ AnalyticAt ℝ g (T,0) ∧ AnalyticAt ℝ W (T,0) ∧
      fderiv ℝ W (T,0)=0 ∧
      ∀ᶠ z in 𝓝 (T,0), fullCellChart n 1 (g z).1 (g z).2 (π/2+z.2)=(z.1,W z) ∧
        g (z.1,-z.2)=g z ∧ W (z.1,-z.2)= -W z := by
  intro T
  obtain ⟨g,g0,sg,hit,unique⟩ := central_horizontal_graph hk hn regular
  change g (T,0)=(k,0) at g0
  let W := fun z : CellCoordinates => (fullCellChart n 1 (g z).1 (g z).2 (π/2+z.2)).2
  let flip := fun z : CellCoordinates => (z.1,-z.2)
  have path : ContDiffAt ℝ ω (fun z : CellCoordinates => (g z,π/2+z.2)) (T,0) :=
    sg.contDiffAt.prodMk (contDiffAt_const.add contDiffAt_snd)
  have sW : ContDiffAt ℝ ω W (T,0) := by
    apply (ContDiffAt.comp (g:=cellMap n 1) _ _ path).snd
    apply cell_map_analytic
    simpa [g0] using hk
  have reflect : Tendsto (fun z : CellCoordinates => (flip z,g z)) (𝓝 (T,0)) (𝓝 ((T,0),(k,0))) := by
    have H : ContinuousAt (fun z : CellCoordinates => (flip z,g z)) (T,0) :=
      (continuousAt_fst.prodMk continuousAt_snd.neg).prodMk sg.continuousAt
    simpa [flip,g0] using H.tendsto
  have flat : fderiv ℝ W (T,0)=0 := by
    let j := fun z : CellCoordinates => (g z,π/2+z.2)
    have base : j (T,0)=((k,0),π/2) := by simp [j,g0]
    have outer : DifferentiableAt ℝ (cellMap n 1) (j (T,0)) := base ▸ cell_map_differentiable hk n 1
    have d := (outer.hasFDerivAt.comp (g:=cellMap n 1) (f:=j) (T,0)
      (path.differentiableAt (by decide)).hasFDerivAt).snd
    refine d.fderiv.trans ?_
    apply ContinuousLinearMap.ext; intro v
    change (fderiv ℝ (cellMap n 1) (j (T,0)) _).2=0
    rw [base,central_endpoint_differential hk n]
  refine ⟨g,W,g0,sg,sW.analyticAt,flat,?_⟩
  filter_upwards [hit,reflect.eventually unique] with z eq uniq
  have par := central_midpoint_parity n (g z).1 (g z).2 z.2
  have even : g (flip z)=g z := uniq.mp (by simpa [flip,← sub_eq_add_neg] using (congrArg Prod.fst par).trans eq)
  refine ⟨Prod.ext eq rfl,even,?_⟩
  change (fullCellChart n 1 (g (flip z)).1 (g (flip z)).2 (π/2 + -z.2)).2 = -W z
  rw [even,← sub_eq_add_neg]
  exact congrArg Prod.snd par

end SE2Inverse.ZeroHeading
