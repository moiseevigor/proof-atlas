import SE2Conjugate.ZeroHeadingMovingMinimum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace SE2Inverse.ZeroHeading.Scalar
open Set Filter MeasureTheory
open scoped Topology ContDiff
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Taylor's quadratic coefficient, integrated on a fixed interval even when
the modulus agrees with the critical modulus. -/
def foldFactor (F : P × ℝ → ℝ) (c : P → ℝ) (z : P × ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, (1-t) * fiberDerivative (fiberDerivative F)
    (z.1, c z.1 + t * (z.2-c z.1))

private theorem regular_fiber {F : P × ℝ → ℝ} {z : P × ℝ} (h : ContDiffAt ℝ ∞ F z) :
    ContDiffAt ℝ ∞ (fiberDerivative F) z := by
  have H : ContDiffAt ℝ ∞ (Function.uncurry (fun (t : P×ℝ) x => F (t.1,x))) (z,z.2) :=
    h.comp (f:=fun t : (P×ℝ)×ℝ => (t.1.1,t.2)) _ ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact (H.fderiv (g:=Prod.snd) contDiffAt_snd (by simp)).clm_apply contDiffAt_const

theorem moving_fold_factor {F : P×ℝ → ℝ} {c : P → ℝ} {p : P}
    (sm : ContDiffAt ℝ ∞ F (p,c p)) (hc : ContinuousAt c p)
    (stat : ∀ᶠ q in 𝓝 p, fiberDerivative F (q,c q)=0)
    (curv : 0 < fiberDerivative (fiberDerivative F) (p,c p)) :
    ∀ᶠ z in 𝓝 (p,c p), F z - F (z.1,c z.1) = (z.2-c z.1)^2 * foldFactor F c z ∧
      0 < foldFactor F c z := by
  let G := fiberDerivative F
  let H := fiberDerivative G
  let s (z : P×ℝ) (t : ℝ) := c z.1 + t*(z.2-c z.1)
  have rg := regular_fiber sm
  have rh := regular_fiber rg
  have nearby := ((sm.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).and
    (((rg.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).and
    (((rh.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).and
      (rh.continuousAt.eventually (Ioi_mem_nhds curv))))
  have uniform := isCompact_Icc.eventually_forall_of_forall_eventually (x₀:=(p,c p))
    (K:=Icc (0:ℝ) 1) (P:=fun z t => ContDiffAt ℝ 1 F (z.1,s z t) ∧ ContDiffAt ℝ 1 G (z.1,s z t) ∧
      ContDiffAt ℝ 1 H (z.1,s z t) ∧ 0 < H (z.1,s z t)) (by
      intro t _
      have h : ContinuousAt (fun w : (P×ℝ)×ℝ => (w.1.1,s w.1 w.2)) ((p,c p),t) := by
        dsimp [s]; fun_prop (disch := assumption)
      have pathLimit : Tendsto (fun w : (P×ℝ)×ℝ => (w.1.1,s w.1 w.2)) (𝓝 ((p,c p),t)) (𝓝 (p,c p)) := by simpa [s] using h.tendsto
      exact pathLimit.eventually nearby)
  filter_upwards [uniform, continuousAt_fst.tendsto.eventually stat] with z reg zero
  let d := z.2-c z.1
  let B := fun t => (1-t)*H (z.1,s z t)
  have ds (t : ℝ) : HasDerivAt (s z) d t := by
    change HasDerivAt (fun x : ℝ => c z.1+x*d) d t
    exact (hasDerivAt_mul_const (x:=t) d).const_add (c z.1)
  have path (J : P×ℝ → ℝ) (t : ℝ) (h : ContDiffAt ℝ 1 J (z.1,s z t)) :
      HasDerivAt (fun u => J (z.1,s z u)) (fiberDerivative J (z.1,s z t)*d) t := by
    have e := (h.comp (f:=fun x : ℝ => (z.1,x)) _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
    exact e.hasDerivAt.comp t (ds t)
  have cb : ContinuousOn B (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hp : ContinuousAt (fun u => (z.1,s z u)) t := continuousAt_const.prodMk (ds t).continuousAt
    exact ((continuousAt_const.sub continuousAt_id).mul (((reg t ht).2.2.1.continuousAt).comp (f:=fun u => (z.1,s z u)) hp)).continuousWithinAt
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (f:=fun t => F (z.1,s z t)+(1-t)*G (z.1,s z t)*d) (f':=fun t => d^2*B t) (by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      convert (path F t (reg t ht).1).add ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).mul
        (path G t (reg t ht).2.1)).mul_const d) using 1 <;> first | rfl | (dsimp [B,G,H]; ring))
    ((continuousOn_const.mul cb).intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at integral
  constructor
  · simpa [foldFactor,B,s,d,G,H,zero] using integral.symm
  · change 0 < ∫ t in (0:ℝ)..1, B t
    apply intervalIntegral.integral_pos zero_lt_one (by simpa only [uIcc_of_le zero_le_one] using cb)
    · intro t ht
      exact mul_nonneg (sub_nonneg.mpr ht.2) (reg t ⟨ht.1.le,ht.2⟩).2.2.2.le
    · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
      simpa [B] using (reg 0 ⟨le_rfl,zero_le_one⟩).2.2.2

end SE2Inverse.ZeroHeading.Scalar

namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter Scalar
open scoped Topology ContDiff

/-- At every nearby target the oriented displacement from the critical level
is the squared modulus displacement times a strictly positive coefficient. -/
theorem complementary_fold_factor {k η σ : ℝ} (hk : k∈Ioo (0:ℝ) 1) {n : ℕ} (hn : 0<n)
    (hs : σ≠0) (hz : cos η=0) (ha : sin (criticalAmplitude n k)≠0) :
    let A := criticalAmplitude n k
    let V := (reducedHorizontal n σ η ((k,A),0)).2
    let p : FoldParameter := (V,0)
    ∃ (a F : FoldParameter×ℝ → ℝ) (c : FoldParameter → ℝ),
      a (p,k)=A ∧ c p=k ∧ ContDiffAt ℝ ∞ a (p,k) ∧ ContDiffAt ℝ ∞ c p ∧
      ∀ᶠ z in 𝓝 (p,k), 0 < foldFactor F c z ∧
        reducedHorizontal n σ η ((z.2,a z),z.1.2) =
          (σ*(F (z.1,c z.1)+(z.2-c z.1)^2*foldFactor F c z),z.1.1) := by
  intro A V p
  obtain ⟨a,F,c,ac,cc,sa,sm,sc,_,physical,stat,_,curv⟩ := moving_critical_modulus hk hn hs hz ha
  change c p=k at cc
  have sm' : ContDiffAt ℝ ∞ F (p,c p) := cc ▸ sm
  have pos : 0 < fiberDerivative (fiberDerivative F) (p,c p) := cc ▸ curv.self_of_nhds
  have factor := moving_fold_factor sm' sc.continuousAt stat pos
  rw [cc] at factor
  refine ⟨a,F,c,ac,cc,sa,sc,?_⟩
  filter_upwards [physical,factor] with z eq hf
  exact ⟨hf.2,eq.trans (by rw [← hf.1]; congr 2; ring)⟩

end SE2Inverse.ZeroHeading
