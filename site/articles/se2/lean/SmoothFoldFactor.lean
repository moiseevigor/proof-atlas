import SE2Conjugate.MovingFoldFactor
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

noncomputable section
namespace SE2Inverse.ZeroHeading.Scalar
open Set Filter MeasureTheory
open scoped Topology ContDiff
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def partialD (f : X×ℝ → E) (w : X×ℝ) :=
  fderiv ℝ (fun x => f (x,w.2)) w.1

omit [CompleteSpace E] in
private theorem partial_smooth {f : X×ℝ → E} {w : X×ℝ} (hf : ContDiffAt ℝ ∞ f w) :
    ContDiffAt ℝ ∞ (partialD f) w := by
  have H : ContDiffAt ℝ ∞ (Function.uncurry (fun (t : X×ℝ) x => f (x,t.2))) (w,w.1) :=
    hf.comp (f:=fun t : (X×ℝ)×X => (t.2,t.1.2)) _ (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))
  exact H.fderiv (g:=Prod.fst) contDiffAt_fst (by simp)

omit [CompleteSpace E] in
private theorem eventually_integral_derivative {f : X×ℝ → E} {x₀ : X}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ f (x₀,t)) :
    ∀ᶠ x in 𝓝 x₀, HasFDerivAt (fun y => ∫ t in (0:ℝ)..1, f (y,t))
      (∫ t in (0:ℝ)..1, partialD f (x,t)) x := by
  have hd (t) (ht : t∈Icc (0:ℝ) 1) := partial_smooth (hf t ht)
  have hc : ContinuousOn (fun t => partialD f (x₀,t)) (Icc 0 1) := fun t ht =>
    ((hd t ht).continuousAt.comp (f:=fun t => (x₀,t)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨C,bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let S := {x : X | ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 f (x,t) ∧
    ContDiffAt ℝ 1 (partialD f) (x,t) ∧ ‖partialD f (x,t)‖ < C+1}
  have near : S ∈ 𝓝 x₀ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually (P:=fun x t => ContDiffAt ℝ 1 f (x,t) ∧
      ContDiffAt ℝ 1 (partialD f) (x,t) ∧ ‖partialD f (x,t)‖ < C+1)
    intro t ht
    exact ((hf t ht).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp) |>.eventually (by simp)).and
      (((hd t ht).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp) |>.eventually (by simp)).and
      ((hd t ht).continuousAt.norm.eventually (Iio_mem_nhds (lt_of_le_of_lt (bound t ht) (by linarith)))))
  have fInt (x) (hx : x∈S) : IntervalIntegrable (fun t => f (x,t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => ((hx t ht).1.continuousAt.comp (f:=fun t => (x,t)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  filter_upwards [eventually_mem_nhds_iff.mpr near] with x nx
  have hx := mem_of_mem_nhds nx
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (s:=S) (bound:=fun _ => C+1) nx
  · filter_upwards [nx] with y hy
    exact (fInt y hy).aestronglyMeasurable_restrict_uIoc
  · exact fInt x hx
  · apply IntervalIntegrable.aestronglyMeasurable_restrict_uIoc
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => ((hx t ht).2.1.continuousAt.comp (f:=fun t => (x,t)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  · exact Filter.Eventually.of_forall fun t ht y hy => (hy t (by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht)).2.2.le
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun t ht y hy => ?_
    have ht' : t∈Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht
    exact (((hy t ht').1.comp (f:=fun y => (y,t)) y (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)).hasFDerivAt

/-- Smoothness near the compact segment above a parameter suffices for
differentiation under the fixed-interval integral to every finite order. -/
theorem smooth_unit_integral {f : X×ℝ → E} {x₀ : X}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ f (x₀,t)) :
    ContDiffAt ℝ ∞ (fun x => ∫ t in (0:ℝ)..1, f (x,t)) x₀ := by
  apply contDiffAt_infty.mpr
  intro n
  induction n generalizing E with
  | zero =>
    apply contDiffAt_zero.mpr
    exact ⟨_,eventually_integral_derivative hf, fun y hy => hy.continuousAt.continuousWithinAt⟩
  | succ n ih =>
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    exact ⟨_,⟨_,eventually_integral_derivative hf,fun _ h => h⟩,ih (fun t ht => partial_smooth (hf t ht))⟩

end SE2Inverse.ZeroHeading.Scalar

namespace SE2Inverse.ZeroHeading.Scalar
open Set Filter Real
open scoped Topology ContDiff
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem smooth_fold_factor {F : P×ℝ → ℝ} {c : P → ℝ} {p : P}
    (sm : ContDiffAt ℝ ∞ F (p,c p)) (sc : ContDiffAt ℝ ∞ c p) :
    ContDiffAt ℝ ∞ (foldFactor F c) (p,c p) := by
  have ds {J : P×ℝ → ℝ} (h : ContDiffAt ℝ ∞ J (p,c p)) :
      ContDiffAt ℝ ∞ (fiberDerivative J) (p,c p) := by
    have H : ContDiffAt ℝ ∞ (Function.uncurry (fun (t : P×ℝ) x => J (t.1,x))) ((p,c p),c p) :=
      h.comp (f:=fun t : (P×ℝ)×ℝ => (t.1.1,t.2)) _ ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    exact (H.fderiv (g:=Prod.snd) contDiffAt_snd (by simp)).clm_apply contDiffAt_const
  apply smooth_unit_integral (f:=fun w : (P×ℝ)×ℝ => (1-w.2)*fiberDerivative (fiberDerivative F)
    (w.1.1,c w.1.1+w.2*(w.1.2-c w.1.1)))
  intro t _
  have path : ContDiffAt ℝ ∞ (fun w : (P×ℝ)×ℝ => (w.1.1,c w.1.1+w.2*(w.1.2-c w.1.1))) ((p,c p),t) := by
    fun_prop (disch := assumption)
  apply (contDiffAt_const.sub contDiffAt_snd).mul
  apply ContDiffAt.comp (g:=fiberDerivative (fiberDerivative F)) _ _ path
  simpa using ds (ds sm)

/-- The signed square coordinate has positive derivative in the modulus
direction, including exactly on the moving stationary graph. -/
theorem signed_fold_coordinate {F : P×ℝ → ℝ} {c : P → ℝ} {p : P}
    (sm : ContDiffAt ℝ ∞ F (p,c p)) (sc : ContDiffAt ℝ ∞ c p)
    (stat : ∀ᶠ q in 𝓝 p, fiberDerivative F (q,c q)=0)
    (curv : 0 < fiberDerivative (fiberDerivative F) (p,c p)) :
    ∃ r : P×ℝ → ℝ, r (p,c p)=0 ∧ ContDiffAt ℝ ∞ r (p,c p) ∧
      0 < fiberDerivative r (p,c p) ∧
      ∀ᶠ z in 𝓝 (p,c p), F z=F (z.1,c z.1)+(r z)^2 := by
  have fac := moving_fold_factor sm sc.continuousAt stat curv
  have pos := fac.self_of_nhds.2
  let b := fun z => sqrt (foldFactor F c z)
  have sb : ContDiffAt ℝ ∞ b (p,c p) := (smooth_fold_factor sm sc).sqrt pos.ne'
  let r := fun z : P×ℝ => (z.2-c z.1)*b z
  have sr : ContDiffAt ℝ ∞ r (p,c p) := (contDiffAt_snd.sub (sc.comp _ contDiffAt_fst)).mul sb
  refine ⟨r,by simp [r],sr,?_,?_⟩
  · have db := (sb.comp (f:=fun x : ℝ => (p,x)) _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
    have D := (((hasDerivAt_id' (c p)).sub_const (c p)).mul db.hasDerivAt).deriv
    change 0 < deriv (fun x => (x-c p)*b (p,x)) (c p)
    simpa [b,Pi.mul_apply,Function.comp_def,Pi.mul_def] using D.trans_gt (by simpa [b] using Real.sqrt_pos.2 pos)
  · filter_upwards [fac] with z h
    dsimp [r,b]
    rw [mul_pow,Real.sq_sqrt h.2.le,← h.1]
    ring

end SE2Inverse.ZeroHeading.Scalar

namespace SE2Inverse.ZeroHeading.Scalar
open Filter Set
open scoped Topology ContDiff
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- Invert a regular scalar coordinate while retaining its parameters. -/
theorem inverse_fiber_coordinate {r : P×ℝ → ℝ} {p : P} {k : ℝ}
    (sm : ContDiffAt ℝ ∞ r (p,k)) (zero : r (p,k)=0) (pos : 0<fiberDerivative r (p,k)) :
    ∃ b : P×ℝ → ℝ, b (p,0)=k ∧ ContDiffAt ℝ ∞ b (p,0) ∧
      (∀ᶠ z in 𝓝 (p,0), r (z.1,b z)=z.2) ∧
      ∀ᶠ z in 𝓝 (p,k), b (z.1,r z)=z.2 := by
  let G := fun z : (P×ℝ)×ℝ => r (z.1.1,z.2)-z.1.2
  let w : (P×ℝ)×ℝ := ((p,0),k)
  have gs : ContDiffAt ℝ ∞ G w := (sm.comp (f:=fun z : (P×ℝ)×ℝ => (z.1.1,z.2)) w
    ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)).sub (contDiffAt_snd.comp _ contDiffAt_fst)
  have gz : G w=0 := by simp [G,w,zero]
  let L := fderiv ℝ G w
  have dy : L (0,1)≠0 := by
    have d := (gs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (l:=G)
      (f:=fun x : ℝ => ((p,(0:ℝ)),x)) k ((hasDerivAt_const k (p,(0:ℝ))).prodMk (hasDerivAt_id' k))
    have D : deriv (fun x => G ((p,0),x)) k = fiberDerivative r (p,k) := by simp [G,fiberDerivative]
    exact (d.deriv.symm.trans D).trans_ne pos.ne'
  have inv : (L.comp (ContinuousLinearMap.inr ℝ (P×ℝ) ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L (0,1)) dy),?_⟩
    ext;change 1*L (0,1)=L (0,1);rw [one_mul]
  let b := gs.implicitFunction (by decide) inv
  refine ⟨b,gs.implicitFunction_apply_self (by decide) inv,gs.contDiffAt_implicitFunction (by decide) inv,?_,?_⟩
  · filter_upwards [gs.eventually_apply_implicitFunction (by decide) inv] with z eq
    exact sub_eq_zero.mp (eq.trans gz)
  · have path : Tendsto (fun z : P×ℝ => ((z.1,r z),z.2)) (𝓝 (p,k)) (𝓝 w) := by
      simpa [w,zero] using ((continuousAt_fst.prodMk sm.continuousAt).prodMk continuousAt_snd).tendsto
    filter_upwards [path.eventually (gs.eventually_apply_eq_iff_implicitFunction (by decide) inv)] with z eq
    apply eq.mp
    rw [gz]; exact sub_self _

end SE2Inverse.ZeroHeading.Scalar

namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter Scalar
open scoped Topology ContDiff

/-- Smooth square normal form in the physical reduced chart, with a jointly
smooth two-sided local inverse for the signed modulus coordinate. -/
theorem complementary_fold_normal_form {k η σ : ℝ} (hk : k∈Ioo (0:ℝ) 1) {n : ℕ} (hn : 0<n)
    (hs : σ≠0) (hz : cos η=0) (ha : sin (criticalAmplitude n k)≠0) :
    let A := criticalAmplitude n k
    let V := (reducedHorizontal n σ η ((k,A),0)).2
    let p : FoldParameter := (V,0)
    ∃ (a r b : FoldParameter×ℝ → ℝ) (level : FoldParameter → ℝ),
      a (p,k)=A ∧ r (p,k)=0 ∧ b (p,0)=k ∧
      ContDiffAt ℝ ∞ a (p,k) ∧ ContDiffAt ℝ ∞ r (p,k) ∧
      ContDiffAt ℝ ∞ b (p,0) ∧ ContDiffAt ℝ ∞ level p ∧
      (∀ᶠ z in 𝓝 (p,0), r (z.1,b z)=z.2) ∧ (∀ᶠ z in 𝓝 (p,k), b (z.1,r z)=z.2) ∧
      ∀ᶠ z in 𝓝 (p,k), reducedHorizontal n σ η ((z.2,a z),z.1.2) =
        (σ*(level z.1+(r z)^2),z.1.1) := by
  intro A V p
  obtain ⟨a,F,c,ac,cc,sa,sm,sc,sl,physical,stat,_,curv⟩ := moving_critical_modulus hk hn hs hz ha
  change c p=k at cc
  have sm' : ContDiffAt ℝ ∞ F (p,c p) := cc ▸ sm
  have pos : 0 < fiberDerivative (fiberDerivative F) (p,c p) := cc ▸ curv.self_of_nhds
  obtain ⟨r,r0,sr,dr,square⟩ := signed_fold_coordinate sm' sc stat pos
  rw [cc] at r0 sr dr square
  obtain ⟨b,b0,sb,right,left⟩ := inverse_fiber_coordinate sr r0 dr
  refine ⟨a,r,b,_,ac,r0,b0,sa,sr,sb,sl,right,left,?_⟩
  filter_upwards [physical,square] with z eq sq
  exact eq.trans (by rw [sq])

end SE2Inverse.ZeroHeading
