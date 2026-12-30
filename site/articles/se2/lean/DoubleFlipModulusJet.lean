import SE2Conjugate.DoubleFlipSmoothCircle

noncomputable section
namespace DoubleFlip
open Real Set Filter
open scoped Topology ContDiff

private theorem angular_second_continuous {F : ℝ×ℝ → ℝ} {w : ℝ}
    (reg : ContDiffAt ℝ 3 F (0,w)) :
    ContinuousAt (fun t => deriv (deriv (fun u => F (t,u))) w) 0 := by
  let V := fun (f : ℝ×ℝ → ℝ) (z : ℝ×ℝ) => deriv (fun u => f (z.1,u)) z.2
  have step {n : ℕ} (f : ℝ×ℝ → ℝ) (h : ContDiffAt ℝ (n+1) f (0,w)) :
      ContDiffAt ℝ n (V f) (0,w) := by
    have H : ContDiffAt ℝ (n+1) (Function.uncurry (fun (z : ℝ×ℝ) u => f (z.1,u))) ((0,w),w) :=
      h.comp (f:=fun t : (ℝ×ℝ)×ℝ => (t.1.1,t.2)) _ ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    change ContDiffAt ℝ n (fun z : ℝ×ℝ => (fderiv ℝ (fun u => f (z.1,u)) z.2) 1) (0,w)
    exact (H.fderiv (g:=Prod.snd) contDiffAt_snd (by simp)).clm_apply contDiffAt_const
  exact ((step (n:=1) (V F) (step (n:=2) F reg)).comp (f:=fun t : ℝ => (t,w)) 0
    (contDiffAt_id.prodMk contDiffAt_const)).continuousAt

/-- The angular second derivative of the finite-scale squared-modulus
correction converges to the angular second derivative of the limiting
profile anywhere the limiting width is nonzero. -/
theorem moving_modulus_second_limit {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (κ a w : ℝ)
    (hb : circleWidth k a w≠0) :
    Tendsto (fun t => deriv (deriv (scaledModulus k κ a t)) w) (𝓝 0)
      (𝓝 (deriv (deriv (modulusProfile k (sqrt (1-k^2)) κ a)) w)) := by
  let F := fun z : ℝ×ℝ => scaledModulus k κ a z.1 z.2
  have reg (u : ℝ) (hu : circleWidth k a u≠0) : ContDiffAt ℝ 3 F (0,u) :=
    (moving_circle_smooth (k:=fun _ => k) (κ:=fun _ => κ) (a:=fun _ => a)
      (t:=Prod.fst) (w:=Prod.snd) contDiffAt_const contDiffAt_const contDiffAt_const
      contDiffAt_fst contDiffAt_snd hk rfl hu).2
  have width : ContinuousAt (circleWidth k a) w := by unfold circleWidth; fun_prop
  have eqn : scaledModulus k κ a 0 =ᶠ[𝓝 w] modulusProfile k (sqrt (1-k^2)) κ a := by
    filter_upwards [width.eventually_ne hb] with u hu
    have ct := ((reg u hu).comp (f:=fun t : ℝ => (t,u)) 0
      (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
    exact tendsto_nhds_unique ct (moving_modulus_limit k κ a u hu)
  rw [←eqn.deriv.deriv_eq]
  exact angular_second_continuous (F:=F) (reg w hb)

end DoubleFlip
