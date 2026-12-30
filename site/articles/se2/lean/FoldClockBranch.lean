import SE2Conjugate.FoldClockRegularity
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter
open scoped Topology

/-- Along a physical source path at fixed V, the clock derivative is its
U-momentum times the horizontal velocity. No inverse derivative is required. -/
theorem fold_branch_clock_rate (n : ℕ) {w v t u : ℝ} {p : ℝ → ℝ×ℝ}
    (hk : (p t).1∈Ioo (0:ℝ) 1) (hs : sin (p t).2≠0) (hz : 0<sliceZ (p t).1 (p t).2 w)
    (source : DifferentiableAt ℝ p t) (level : ∀ᶠ s in 𝓝 t, foldPhysicalV n w (p s)=v)
    (horizontal : HasDerivAt (fun s => foldPhysicalU n w (p s)) u t) :
    HasDerivAt (fun s => foldPhysicalClock n (p s)) (foldPhysicalMomentum w (p t)*u) t := by
  obtain ⟨dt,du,dv⟩ := fold_clock_target_differentiable n hk hs hz
  have v0 := (dv.hasFDerivAt.comp_hasDerivAt (f:=p) t source.hasDerivAt).unique
    ((hasDerivAt_const t v).congr_of_eventuallyEq level)
  have vel := (du.hasFDerivAt.comp_hasDerivAt (f:=p) t source.hasDerivAt).unique horizontal
  apply (dt.hasFDerivAt.comp_hasDerivAt (f:=p) t source.hasDerivAt).congr_deriv
  have eq := fold_clock_variation n hk hs hz (deriv p t)
  change fderiv ℝ (foldPhysicalClock n) (p t) (deriv p t)=
    2/((p t).1*(1+w^2))*(_*fderiv ℝ (foldPhysicalU n w) (p t) (deriv p t)+
    _*fderiv ℝ (foldPhysicalV n w) (p t) (deriv p t)) at eq
  rw [eq,vel,v0,mul_zero,add_zero]
  dsimp only [foldPhysicalMomentum];ring

/-- Both one-sided endpoint limits follow from coalescence in source
coordinates; the elliptic clock is continuous even at the fold. -/
theorem fold_physical_gap_limit (n : ℕ) {ι : Type*} {l : Filter ι} {L R : ι → ℝ×ℝ}
    {p : ℝ×ℝ} (hk : p.1∈Ioo (0:ℝ) 1) (left : Tendsto L l (𝓝 p)) (right : Tendsto R l (𝓝 p)) :
    Tendsto (fun s => foldPhysicalClock n (R s)-foldPhysicalClock n (L s)) l (𝓝 0) := by
  have i := (hasStrictFDerivAt_firstIntegral p.1 p.2 hk.1 hk.2).continuousAt
  have cK := (hasDerivAt_K p.1 hk.1 hk.2).continuousAt.comp (f:=Prod.fst) (continuousAt_fst (p:=p))
  have ct : ContinuousAt (foldPhysicalClock n) p :=
    (continuousAt_const.mul continuousAt_fst).mul ((continuousAt_const.mul cK).add i)
  simpa only [sub_self,Function.comp_apply] using (ct.tendsto.comp right).sub (ct.tendsto.comp left)
end JacobiConcrete.HalfTurn
