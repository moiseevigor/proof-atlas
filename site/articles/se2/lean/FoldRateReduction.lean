import SE2Conjugate.FoldScaleData
import SE2Conjugate.FoldRateAlgebra
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace SE2Fold.Scalar

/-- At fixed flight time the motion of the half-time enters through h. -/
theorem scaled_rates (k p s c d e : ℝ) (hk : k ≠ 0) (hm : 1-k^2 ≠ 0) (hd : d ≠ 0) :
    let m := k^2
    let u := m*s*c-e*d
    let w := k*(1-m)*d
    let h := (m*s*c-(e-(1-m)*p)*d)/(k*(1-m))-(p/k)*d
    w*(c*h) = c*d*u ∧
    w*(-s*h) = -s*d*u ∧
    w*(-(k*s^2+m*s*(c*h))/d) = -m*((1-m)*s^2+s*c*u) ∧
    w*((e-p)/k+d*h) = -(p-e)*(1-m)*d+d^2*u ∧
    w*(-p/k) = -p*(1-m)*d := by
  intro m u w h
  have H : k*(1-m)*h = u := scaled_amplitude_algebra k p s c d e hk hm
  rw [←H]
  dsimp only [w,m]
  refine ⟨by ring, by ring, ?_, ?_, ?_⟩
  · field_simp [hd]
  · field_simp [hk]; ring
  · field_simp [hk]

/-- Scaling all five rates commutes with the two product-rule expressions. -/
theorem scaled_products (k p s c d e w ds dc dd de dp : ℝ)
    (hw : w=k*(1-k^2)*d)
    (hs : w*ds=c*d*(k^2*s*c-e*d))
    (hc : w*dc= -s*d*(k^2*s*c-e*d))
    (hd : w*dd= -k^2*((1-k^2)*s^2+s*c*(k^2*s*c-e*d)))
    (he : w*de= -(p-e)*(1-k^2)*d+d^2*(k^2*s*c-e*d))
    (hp : w*dp= -p*(1-k^2)*d) :
    let F := c*d*(p-2*e)+s*(d^2+e*(p-e))
    let dotF := (dc*d+c*dd)*(p-2*e)+c*d*(dp-2*de)+ds*(d^2+e*(p-e))
      +s*(2*d*dd+de*(p-e)+e*(dp-de))
    let common := dd*s+d*ds
    w*((-2*k*s+(1-k^2)*ds)*F+(1-k^2)*s*dotF)=aScaled s c d (k^2) e (p-e) ∧
    w*((dc*(e-p)+c*(de-dp)-common)*(c*e-d*s)+(c*(e-p)-d*s)*(dc*e+c*de-common))
      =bScaled s c d (k^2) e (p-e) := by
  dsimp only [aScaled,bScaled]
  rw [sub_add_cancel,show p-e-e=p-2*e by ring,←hs,←hc,←hd,←he,←hp]
  constructor
  · linear_combination (-2*k*s*(c*d*(p-2*e)+s*(d^2+e*(p-e))))*hw
  · ring

/-- The coefficient comparison now has only scalar inputs and domain hypotheses. -/
theorem scaled_coefficient_pair (k p s c d e : ℝ) (hk : k ≠ 0) (hm : 1-k^2 ≠ 0) (hd : d ≠ 0) :
    let m := k^2
    let w := k*(1-m)*d
    let h := (m*s*c-(e-(1-m)*p)*d)/(k*(1-m))-(p/k)*d
    let ds := c*h
    let dc := -s*h
    let dd := -(k*s^2+m*s*ds)/d
    let de := (e-p)/k+d*h
    let dp := -p/k
    let F := c*d*(p-2*e)+s*(d^2+e*(p-e))
    let dotF := (dc*d+c*dd)*(p-2*e)+c*d*(dp-2*de)+ds*(d^2+e*(p-e))
      +s*(2*d*dd+de*(p-e)+e*(dp-de))
    let common := dd*s+d*ds
    w*((-2*k*s+(1-m)*ds)*F+(1-m)*s*dotF)=aScaled s c d m e (p-e) ∧
    w*((dc*(e-p)+c*(de-dp)-common)*(c*e-d*s)+(c*(e-p)-d*s)*(dc*e+c*de-common))
      =bScaled s c d m e (p-e) := by
  obtain ⟨hs,hc,hD,he,hp⟩ := scaled_rates k p s c d e hk hm hd
  exact scaled_products _ _ _ _ _ _ _ _ _ _ _ _ rfl hs hc hD he hp

end SE2Fold.Scalar
