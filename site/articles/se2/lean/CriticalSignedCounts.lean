import SE2Conjugate.CriticalCountWindow
import SE2Conjugate.CriticalSignedHeights

noncomputable section
namespace JacobiConcrete.HalfTurn
open Filter Set Real SE2Inverse.ZeroHeading.Scalar
open scoped Topology ContDiff

/-- On one interval, a positive leading sign selects exactly two simple roots;
a negative leading sign excludes all roots. -/
def windowCountBySign (f : ℝ → ℝ) (a b s : ℝ) :=
  (0<s → twoWindowRoots f a b) ∧ (s<0 → ∀ x∈Icc a b, f x<0)

private theorem classify_height {f : ℝ → ℝ} {a b s v : ℝ} (same : 0<s*v)
    (test : (0<v → twoWindowRoots f a b) ∧ (v<0 → ∀ x∈Icc a b, f x<0)) :
    windowCountBySign f a b s := by
  rcases mul_pos_iff.mp same with ⟨hs,hv⟩ | ⟨hs,hv⟩
  · exact ⟨fun _ => test.1 hv,fun h => False.elim (hs.asymm h)⟩
  · exact ⟨fun h => False.elim (hs.asymm h),fun _ => test.2 hv⟩

theorem critical_signed_window_counts {U V w ν : ℝ} (hu : 0<U) (hv : 0<V) (hw : 0<w)
    (hn : 0<ν) (sector : w*V<U) (hm : targetThreshold U V w∈Ioo (0:ℝ) 1)
    (root : 2*ν*completeGap (targetThreshold U V w)=sqrt (U^2+V^2)/sqrt (1+w^2)) :
    let t := sqrt (w*V/U)
    let H := dilationResidual U V w ν 1
    let N := dilationResidual U V w ν (-1)
    let L := deriv (fun τ => H (τ,t)) 0
    let A := 8*ν*deriv completeGap (targetThreshold U V w)*(U/sqrt (U^2+V^2))^2/(1+w^2)
    let b := deriv (fun τ => fiberDerivative H (τ,t)) 0
    let κ := deriv (deriv (fun τ => H (τ,t))) 0 / 2 + b^2/(4*A)
    ∀ O∈𝓝 t, ∃ l r : ℝ, l<t ∧ t<r ∧ Icc l r ⊆ O ∧
      (L≠0 → ∀ᶠ τ in 𝓝[>] (0:ℝ), windowCountBySign (fun x => H (τ,x)) l r L ∧
        windowCountBySign (fun x => N (τ,x)) l r (-L)) ∧
      (L=0 → κ≠0 → ∀ᶠ τ in 𝓝[>] (0:ℝ), windowCountBySign (fun x => H (τ,x)) l r κ ∧
        windowCountBySign (fun x => N (τ,x)) l r κ) := by
  intro t H N L A b κ O allowed
  obtain ⟨c,base,sc,stat,linear,quad⟩ := critical_signed_height_chart hu hv hw hn sector hm root
  obtain ⟨_,_,_,_,_,curv⟩ := critical_moving_peak hu hv hw hn sector 1 hm root
  have sm := critical_target_analytic (ν:=ν) hu hv hw sector 1 hm
  obtain ⟨l,r,lt',tr,sub,test⟩ := critical_count_window allowed (sm.of_le (by decide)) base sc.continuousAt
    (stat.mono fun _ h => h.1) curv (critical_residual_maximum hu hv hw hn 1 hm root).2.2
  have negAt : Tendsto (fun s : ℝ => -s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have reflect (τ : ℝ) : (fun x => N (τ,x))=(fun x => H (-τ,x)) :=
    funext (dilation_residual_reflection U V w ν 1 τ)
  refine ⟨l,r,lt',tr,sub,?_,?_⟩
  · intro hnz
    filter_upwards [test.filter_mono nhdsWithin_le_nhds,negAt.eventually test,linear hnz] with τ pos neg sign
    refine ⟨classify_height sign.1 pos,?_⟩
    rw [reflect]
    have same := sign.2
    rw [dilation_residual_reflection] at same
    exact classify_height (by simpa only [neg_mul,neg_pos] using same) neg
  · intro hz hk
    filter_upwards [test.filter_mono nhdsWithin_le_nhds,negAt.eventually test,quad hz hk] with τ pos neg sign
    refine ⟨classify_height sign.1 pos,?_⟩
    rw [reflect]
    exact classify_height (by simpa only [dilation_residual_reflection] using sign.2) neg

end JacobiConcrete.HalfTurn
