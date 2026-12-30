import SE2Conjugate.RealCellCurvature

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter
open scoped Topology ContDiff
private abbrev Plane := ℝ×ℝ

private theorem endpoint_analytic (n : ℝ) {w : Plane} (hk : w.1∈Ioo 0 1) :
    ContDiffAt ℝ ω (Function.uncurry (cellU n)) w ∧
    ContDiffAt ℝ ω (Function.uncurry (cellV n)) w := by
  obtain ⟨fa,ea⟩ := AnalyticElliptic.incomplete_analytic hk
  obtain ⟨fc,ec⟩ := AnalyticElliptic.incomplete_analytic (w:=(w.1,π/2)) hk
  have fixed : ContDiffAt ℝ ω (fun z : Plane => (z.1,π/2)) w := contDiffAt_fst.prodMk contDiffAt_const
  have F : ContDiffAt ℝ ω (fun z : Plane => firstIntegral z.1 z.2) w := fa.contDiffAt
  have E : ContDiffAt ℝ ω (fun z : Plane => secondIntegral z.1 z.2) w := ea.contDiffAt
  have Kc : ContDiffAt ℝ ω (fun z : Plane => K z.1) w := by
    have H := (show ContDiffAt ℝ ω (fun z : Plane => firstIntegral z.1 z.2) (w.1,π/2) from fc.contDiffAt).comp w fixed
    exact H
  have Ec : ContDiffAt ℝ ω (fun z : Plane => Floquet.E z.1) w := by
    have H := (show ContDiffAt ℝ ω (fun z : Plane => secondIntegral z.1 z.2) (w.1,π/2) from ec.contDiffAt).comp w fixed
    exact H
  have Q : ContDiffAt ℝ ω (fun z : Plane => cellQ n z.1 z.2) w := ((contDiffAt_const.mul (Kc.sub Ec)).add F).sub E
  have S : ContDiffAt ℝ ω (fun z : Plane => speed z.1 z.2) w := by
    unfold speed; fun_prop (disch := exact (radicand_pos w.1 hk.1 hk.2 w.2).ne')
  have den := (speed_pos w.1 hk.1 hk.2 w.2).ne'
  have gap : 1-w.1^2≠0 := by nlinarith [hk.1,hk.2]
  constructor
  · unfold Function.uncurry cellU; fun_prop (disch := first | exact gap | exact den)
  · unfold Function.uncurry cellV; fun_prop (disch := exact den)

private def partialA (f : Plane → ℝ) (p : Plane) := fderiv ℝ f p (0,1)

theorem critical_level_analytic_graph {k n : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n) :
    let A := criticalAmplitude n k
    ∃ a : ℝ → ℝ, a k=A ∧ AnalyticAt ℝ a k ∧ AnalyticAt ℝ (fun x => cellU n x (a x)) k ∧
      (∀ᶠ x in 𝓝 k, cellV n x (a x)=criticalTarget n k) ∧
      ∀ᶠ p : Plane in 𝓝 (k,A), cellV n p.1 p.2=criticalTarget n k ↔ a p.1=p.2 := by
  intro A
  obtain ⟨strip,positive,zero⟩ := criticalAmplitude_spec hk hn
  let V := Function.uncurry (cellV n)
  have H := (endpoint_analytic n (w:=(k,A)) hk).2
  let L := fderiv ℝ V (k,A)
  have va := (real_cell_root_v_rate hk hn (Ioo_subset_Icc_self strip) positive zero).2.2
  have dy : L (0,1)≠0 := by
    have D := (H.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (l:=V)
      (f:=fun a : ℝ => (k,a)) A ((hasDerivAt_const A k).prodMk (hasDerivAt_id' A))
    exact D.deriv.symm.trans_ne va.ne'
  have inv : (L.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L (0,1)) dy),?_⟩
    ext; change 1*L (0,1)=L (0,1); rw [one_mul]
  let a := H.implicitFunction (by decide) inv
  have center : a k=A := H.implicitFunction_apply_self (by decide) inv
  have sg := H.contDiffAt_implicitFunction (by decide) inv
  have U := (endpoint_analytic n (w:=(k,a k)) hk).1
  have both : ContDiffAt ℝ ω (fun x : ℝ => (x,a x)) k := contDiffAt_id.prodMk sg
  refine ⟨a,center,sg.analyticAt,(U.comp (g:=Function.uncurry (cellU n)) k both).analyticAt,?_,?_⟩
  · exact H.eventually_apply_implicitFunction (by decide) inv
  · exact H.eventually_apply_eq_iff_implicitFunction (by decide) inv

end SE2Inverse.ZeroHeading
