import SE2Conjugate.SignedLevelAnalytic
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
namespace SE2Inverse.SignedBranch
open Real Set Filter
open scoped Topology ContDiff

/-- The selected modulus is jointly analytic in cutoff and level. The
hypotheses isolate the two scalar facts needed from each signed arc. -/
theorem analytic_inverse_of_simple (long : Bool) (n : ℕ)
    (roots : ∀ p : ℝ×ℝ, admissible p →
      ∃! m, m∈Ioo p.1 1 ∧ scalarLevel long n p.1 m=p.2)
    (simple : ∀ {r m : ℝ}, r∈Ioo (0:ℝ) 1 → m∈Ioo r 1 →
      0 < deriv (scalarLevel long n r) m) :
    ∃ g : ℝ×ℝ → ℝ, ∀ p, admissible p →
      (g p∈Ioo p.1 1 ∧ scalarLevel long n p.1 (g p)=p.2) ∧ AnalyticAt ℝ g p := by
  classical
  let g (p : ℝ×ℝ) := if hp : admissible p then (roots p hp).exists.choose else 0
  have spec (p : ℝ×ℝ) (hp : admissible p) :
      g p∈Ioo p.1 1 ∧ scalarLevel long n p.1 (g p)=p.2 := by
    simpa [g,hp] using (roots p hp).exists.choose_spec
  refine ⟨g,fun p hp => ⟨spec p hp,?_⟩⟩
  let m := g p
  have hm := (spec p hp).1
  let H (z : (ℝ×ℝ)×ℝ) := scalarLevel long n z.1.1 z.2 - z.1.2
  have zero : H (p,m)=0 := sub_eq_zero.mpr (spec p hp).2
  have smooth : ContDiffAt ℝ ω H (p,m) := by
    have pair : ContDiffAt ℝ ω (fun z : (ℝ×ℝ)×ℝ => (z.1.1,z.2)) (p,m) :=
      (contDiffAt_fst.comp (p,m) contDiffAt_fst).prodMk contDiffAt_snd
    exact ((signed_level_analytic long n hp.1.1 hm).comp (p,m) pair).sub
      (contDiffAt_snd.comp (p,m) contDiffAt_fst)
  let D := fderiv ℝ H (p,m)
  have col := (smooth.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt m
    ((hasDerivAt_const m p).prodMk (hasDerivAt_id' m))
  have pos := simple hp.1 hm
  have diff := differentiableAt_of_deriv_ne_zero pos.ne'
  have nz : D (0,1)≠0 := by
    rw [show D (0,1)=_ from col.unique (diff.hasDerivAt.sub_const p.2)]
    exact pos.ne'
  have inv : (D.comp (ContinuousLinearMap.inr ℝ (ℝ×ℝ) ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (D (0,1)) nz),?_⟩
    ext; change 1*D (0,1)=D (0,1); rw [one_mul]
  let f := smooth.implicitFunction (by decide) inv
  have anchor : f p=m := smooth.implicitFunction_apply_self (by decide) inv
  have reg : ContDiffAt ℝ ω f p := smooth.contDiffAt_implicitFunction (by decide) inv
  have eqn : ∀ᶠ z in 𝓝 p, H (z,f z)=0 := by
    simpa only [zero] using smooth.eventually_apply_implicitFunction (by decide) inv
  have within : ∀ᶠ z in 𝓝 p, z.1 < f z :=
    (continuousAt_fst.eventually_lt reg.continuousAt (anchor.symm ▸ hm.1))
  have small : ∀ᶠ z in 𝓝 p, f z<1 :=
    reg.continuousAt.eventually_lt continuousAt_const (anchor.symm ▸ hm.2)
  apply reg.analyticAt.congr
  filter_upwards [eqn,within,small,continuousAt_fst (Ioo_mem_nhds hp.1.1 hp.1.2),
    continuousAt_snd (lt_mem_nhds hp.2)] with z hz lo hi zr zL
  exact (roots z ⟨zr,zL⟩).unique ⟨⟨lo,hi⟩,sub_eq_zero.mp hz⟩ (spec z ⟨zr,zL⟩)

end SE2Inverse.SignedBranch
