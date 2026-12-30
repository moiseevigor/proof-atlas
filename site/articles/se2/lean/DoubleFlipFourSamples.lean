import SE2Conjugate.DoubleFlipCriticalLimit
import SE2Conjugate.DoubleFlipTolerance
import SE2Conjugate.DoubleFlipInterpolation

noncomputable section
namespace DoubleFlip
open Real Set Filter
open scoped Topology

/-- On each compact physical parameter set, four curvature tests suffice
for all positive critical roots. The exact curvature must separately be
identified as a cubic with the stated errors at the four test drifts. -/
theorem four_sample_critical_sign (P : Set (ℝ×ℝ)) (compact : IsCompact P)
    (dom : ∀ p∈P, p.1∈Ioo (0:ℝ) 1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ t : ℝ in 𝓝 0, ∀ p∈P, ∀ a : ℝ, 0<t → 0≤a →
      circleNumerator (t,p) (a/t)=0 → ∀ e : Fin 4 → ℝ,
      (∀ j : Fin 4, |cubicError e j.val|<δ) →
      let q := coneParameters p
      coneCubic q.1 q.2.1 q.2.2 a 1 0+cubicError e a<0 := by
  obtain ⟨ε,he,stable⟩ := physical_coefficient_tolerance P compact dom
  refine ⟨ε/7,by positivity,?_⟩
  filter_upwards [uniform_critical_coefficients P compact dom he] with t small
  intro p hp a ht ha root e tests
  let q := coneParameters p
  let C := physicalCritical (t,p)
  let G : Fin 3 → ℝ := ![4*q.1^2,2*q.1*q.2.1*(q.2.2-1),q.2.2*(1-q.2.1^2)]
  have dsq : q.1^2=1-p.1 := sq_sqrt (sub_nonneg.mpr (dom p hp).2.le)
  have ec : ‖C-G‖<ε := by
    dsimp only [G]; rw [dsq]
    exact small p hp
  have id := physical_critical_identity (dom p hp).1 ht.ne' p.2 a
  change circleNumerator (t,p) (a/t)/p.1=C 0+C 1*a+C 2*a^2 at id
  rw [root,zero_div] at id
  exact four_sample_transfer he C e ec id tests (fun E tiny => stable p hp E tiny a ha)

end DoubleFlip
