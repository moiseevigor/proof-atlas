import SE2Conjugate.DoubleFlipFourSamples
import SE2Conjugate.PositiveSampleExtrapolation

noncomputable section
namespace DoubleFlip
open Set Filter
open scoped Topology

/-- Uniform sign transfer to an observed curvature function on the positive
half-line. Its four tests and the critical root use only positive drift. -/
theorem positive_sample_sign (P : Set (ℝ×ℝ)) (compact : IsCompact P)
    (dom : ∀ p∈P, p.1∈Ioo (0:ℝ) 1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ t : ℝ in 𝓝 0, ∀ p∈P, ∀ a : ℝ, 0<t → 0<a →
      circleNumerator (t,p) (a/t)=0 → ∀ F : ℝ → ℝ,
      (∃ c : Fin 4 → ℝ, ∀ x>0, F x=cubicError c x) →
      let q := coneParameters p
      (∀ j : Fin 4, |F (j.val+1)-coneCubic q.1 q.2.1 q.2.2 (j.val+1) 1 0|<δ) →
      F a<0 := by
  obtain ⟨ε,he,near⟩ := four_sample_critical_sign P compact dom
  refine ⟨ε/15,by positivity,?_⟩
  filter_upwards [near] with t stable
  intro p hp a ht ha root F repr q tests
  obtain ⟨c,hc⟩ := repr
  let d := q.1
  let k := q.2.1
  let β := q.2.2
  let e : Fin 4 → ℝ := ![c 0,c 1-(8-4*β)*d^2,c 2-(8*β-4)*d*k,c 3+β*(1+3*k^2)]
  have err (x : ℝ) (hx : 0<x) : F x-coneCubic d k β x 1 0=cubicError e x := by
    rw [hc x hx]; simp [coneCubic,cubicError,e]; ring
  have samples (j : Fin 4) : |cubicError e (j.val+1)|<ε/15 := by
    rw [←err _ (by positivity)]; exact tests j
  have small := positive_sample_extrapolation e (by positivity) samples
  rw [show 15*(ε/15)=ε by ring] at small
  have sign := stable p hp a ht ha.le root e small
  have id := err a ha
  change coneCubic d k β a 1 0+cubicError e a<0 at sign
  linarith

end DoubleFlip
