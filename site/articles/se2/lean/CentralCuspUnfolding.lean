import SE2Conjugate.CentralCuspGraph

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter
open scoped Topology ContDiff

private abbrev Plane := ℝ×ℝ

/-- Coefficient of the sine of the midpoint offset in the physical heading coordinate. -/
def centralHeadingSlope (n : ℕ) (u : Plane) := u.1*(-1)^n*sin u.2/speed u.1 u.2

private theorem slope_smooth {u : Plane} (hk : u.1∈Ioo (0:ℝ) 1) (n : ℕ) :
    ContDiffAt ℝ ω (centralHeadingSlope n) u := by
  have nz := (speed_pos u.1 hk.1 hk.2 u.2).ne'
  have ss : ContDiffAt ℝ ω (fun w : Plane => speed w.1 w.2) u := by
    unfold speed; fun_prop (disch := exact (radicand_pos u.1 hk.1 hk.2 u.2).ne')
  unfold centralHeadingSlope
  fun_prop (disch := assumption)

private theorem vertical_rate {T : Plane} {H : ℝ → Plane} {c v : ℝ} (hc : c≠0)
    (base : H 0=T) (dh : HasDerivAt H (0,c) 0) {J : Plane → ℝ}
    (dj : DifferentiableAt ℝ J T) (rate : HasDerivAt (fun a => J (H a)) v 0) :
    HasDerivAt (fun y => J (T.1,y)) (v/c) T.2 := by
  let L := fderiv ℝ J T
  have d0 : HasFDerivAt J L (H 0) := base ▸ dj.hasFDerivAt
  have eq := (d0.comp_hasDerivAt (l:=J) 0 dh).unique rate
  have d1 := dj.hasFDerivAt.comp_hasDerivAt (l:=J) (f:=fun y => (T.1,y)) T.2
    ((hasDerivAt_const T.2 T.1).prodMk (hasDerivAt_id' T.2))
  apply d1.congr_deriv
  apply (eq_div_iff hc).mpr
  change L (0,1)*c=v
  rw [← eq,show ((0,c):Plane)=c • ((0,1):Plane) by ext <;> simp,map_smul]
  simp [mul_comm]

/-- At fixed first horizontal target coordinate the amplitude derivative is
the reciprocal of its vertical endpoint slope. The derivative in V of the
midpoint slope of the reduced heading is exactly minus one. -/
theorem central_unfolding_rate {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) {n : ℕ} (hn : 0<n)
    (regular : K k≠2*Floquet.E k) :
    let T := (fullCellChart n 1 k 0 (π/2)).1
    ∃ (g : CellCoordinates → Plane) (W : CellCoordinates → ℝ),
      g (T,0)=(k,0) ∧ AnalyticAt ℝ g (T,0) ∧ AnalyticAt ℝ W (T,0) ∧
      (∀ᶠ z in 𝓝 (T,0), fullCellChart n 1 (g z).1 (g z).2 (π/2+z.2)=(z.1,W z)) ∧
      HasDerivAt (fun y => (g ((T.1,y),0)).2) (1/(-(-1:ℝ)^n*k)) T.2 ∧
      HasDerivAt (fun y => deriv (fun b => W ((T.1,y),b)) 0) (-1) T.2 := by
  intro T
  obtain ⟨g,g0,sg,hit,unique⟩ := central_horizontal_graph hk hn regular
  change g (T,0)=(k,0) at g0
  let C := centralHeadingSlope n
  let W := fun z : CellCoordinates => C (g z)*sin z.2
  have center : (g (T,0)).1∈Ioo (0:ℝ) 1 := g0 ▸ hk
  have smooth : ContDiffAt ℝ ω (fun z => C (g z)) (T,0) :=
    (slope_smooth center n).comp (g:=C) (T,0) sg.contDiffAt
  have sw : ContDiffAt ℝ ω W (T,0) := smooth.mul (by fun_prop)
  have physical : ∀ᶠ z in 𝓝 (T,0), fullCellChart n 1 (g z).1 (g z).2 (π/2+z.2)=(z.1,W z) := by
    filter_upwards [hit] with z eq
    refine Prod.ext eq ?_
    dsimp [fullCellChart,W,C,centralHeadingSlope]
    simp [cos_add];ring
  let H := fun a => (fullCellChart n 1 k a (π/2)).1
  let c := -(-1:ℝ)^n*k
  have hc : c≠0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))) hk.1.ne'
  have dh : HasDerivAt H (0,c) 0 := (central_endpoint_columns hk n).1.fst
  have back : ∀ᶠ a : ℝ in 𝓝 0, g (H a,0)=(k,a) := by
    have path : ContinuousAt (fun a => ((H a,(0:ℝ)),(k,a))) 0 :=
      (dh.continuousAt.prodMk continuousAt_const).prodMk (continuousAt_const.prodMk continuousAt_id)
    filter_upwards [path.tendsto.eventually unique] with a eq
    exact eq.mp (by simp [H])
  let J := fun t : Plane => C (g (t,0))
  have lift : ContDiffAt ℝ ω (fun t : Plane => (t,(0:ℝ))) T := contDiffAt_id.prodMk contDiffAt_const
  have dg := sg.contDiffAt.comp (g:=g) T lift
  have dj := smooth.comp (g:=fun z => C (g z)) T lift
  have da : HasDerivAt (fun a => (g (H a,0)).2) 1 0 :=
    (hasDerivAt_id' (0:ℝ)).congr_of_eventuallyEq (back.mono (fun _ eq => congrArg Prod.snd eq))
  have tangent : HasDerivAt (fun a => C (k,a)) (k*(-1:ℝ)^n) 0 := by
    have d := ((hasDerivAt_sin (0:ℝ)).const_mul (k*(-1:ℝ)^n)).div
      (hasDerivAt_speed_amplitude k 0 hk.1 hk.2) (speed_pos k hk.1 hk.2 0).ne'
    simpa [C,centralHeadingSlope,Pi.div_def,speed] using d
  have pulled : HasDerivAt (fun a => J (H a)) (k*(-1:ℝ)^n) 0 :=
    tangent.congr_of_eventuallyEq (back.mono (fun _ eq => congrArg C eq))
  have mixed := vertical_rate hc (T:=T) rfl dh (J:=J) (dj.differentiableAt (by decide)) pulled
  have along : ∀ᶠ y in 𝓝 T.2, deriv (fun b => W ((T.1,y),b)) 0=J (T.1,y) := by
    have near := (smooth.of_le (show (1:WithTop ℕ∞) ≤ ω by simp)).eventually (by simp)
    have path : ContinuousAt (fun y : ℝ => ((T.1,y),(0:ℝ))) T.2 :=
      (continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const
    filter_upwards [path.tendsto.eventually near] with y sy
    have f := (sy.comp (g:=fun z => C (g z)) (f:=fun b : ℝ => ((T.1,y),b)) 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
    have d := (f.hasDerivAt.mul (hasDerivAt_sin (0:ℝ))).deriv
    simpa [W,J,Function.comp_def,Pi.mul_def] using d
  refine ⟨g,W,g0,sg,sw.analyticAt,physical,?_,?_⟩
  · exact vertical_rate hc (T:=T) rfl dh (J:=fun t => (g (t,0)).2) (dg.snd.differentiableAt (by decide)) da
  · apply (mixed.congr_of_eventuallyEq along).congr_deriv
    apply (div_eq_iff hc).mpr
    dsimp [c]; ring

end SE2Inverse.ZeroHeading
