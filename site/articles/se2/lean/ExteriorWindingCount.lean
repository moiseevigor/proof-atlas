import SE2Conjugate.RawWindingFiber

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

/-- A positive-time source in the oscillating chart, with regular changes
of source parameters and regular endpoint coordinates at the same point. -/
def regularOscillatingSource (x y θ : ℝ) (v : Fin 4 → ℝ) : Prop :=
    ∃ k, ∃ hk : k∈Ioo (0:ℝ) 1, ∃ σ ψ : ℝ, σ^2=1 ∧
      let p := v 3/2
      let A := amplitude k hk.1 hk.2
      let z : AmplitudeChart.V3 := ![A p,A (ψ+p),k]
      oscillatingFlow hk σ ψ 0=![0,0,0,v 0,v 1,v 2] ∧
      oscillatingSourceChart z=![ψ,v 3,k] ∧
      oscillatingAmplitudeChart σ z=![-(y-x*tan (θ/2))/2,-(x+y*tan (θ/2))/2,tan (θ/2)] ∧
      (AmplitudeChart.jacobian oscillatingSourceChart z).det≠0 ∧
      (AmplitudeChart.jacobian (oscillatingAmplitudeChart σ) z).det<0

/-- The nonzero winding count singles out one physical source, and proves
regularity for that very source. Uniqueness ranges over all physical sources. -/
theorem unique_regular_nonzero_winding {x y θ : ℝ} (space : x≠0 ∨ y≠0)
    (angle : θ∈Ioo (-π) π) (head : θ≠0) {ℓ : ℤ} (w : ℓ≠0) :
    ∃ v, physicalWindingSource x y θ ℓ v ∧ regularOscillatingSource x y θ v ∧
      ∀ v', physicalWindingSource x y θ ℓ v' → v'=v := by
  obtain ⟨v,hit,unique⟩ := nonzero_winding_physical_count space angle head w
  exact ⟨v,hit,physical_winding_regular space angle head w hit,unique⟩

/-- The positive-radius exterior ray has one regular oscillating source in
each nonzero winding class, even before the exterior radius threshold. -/
theorem exterior_regular_nonzero_windings {α θ R : ℝ} (ha : |α| < π/2)
    (ht : |θ| < π) (ext : π/2 < |α-θ|) (radius : 0<R) {ℓ : ℤ} (w : ℓ≠0) :
    let x := R*sin α
    let y := -R*cos α
    ∃ v, physicalWindingSource x y θ ℓ v ∧ regularOscillatingSource x y θ v ∧
      ∀ v', physicalWindingSource x y θ ℓ v' → v'=v := by
  intro x y
  have head : θ≠0 := by
    rintro rfl
    simp only [sub_zero] at ext
    exact ha.asymm ext
  exact unique_regular_nonzero_winding
    (Or.inr (mul_ne_zero (neg_ne_zero.mpr radius.ne') (cos_pos_of_mem_Ioo (abs_lt.mp ha)).ne'))
    (abs_lt.mp ht) head w

/-- On the U=0 seam these are the inverse Cartesian coordinates for
(0,V,W). Each nonzero winding has one regular physical source. -/
theorem useam_regular_nonzero_windings {V W : ℝ} (vne : V≠0) (wne : W≠0)
    {ℓ : ℤ} (wind : ℓ≠0) :
    let x := -2*V/(1+W^2)
    let y := -2*W*V/(1+W^2)
    let θ := 2*arctan W
    (x*W-y)/2=0 ∧ -(x+y*W)/2=V ∧ tan (θ/2)=W ∧
      ∃ v, physicalWindingSource x y θ ℓ v ∧ regularOscillatingSource x y θ v ∧
        ∀ v', physicalWindingSource x y θ ℓ v' → v'=v := by
  intro x y θ
  have den : 0<1+W^2 := by positivity
  have angle : θ∈Ioo (-π) π := by
    constructor <;> dsimp [θ] <;> linarith [neg_pi_div_two_lt_arctan W,arctan_lt_pi_div_two W]
  have tangent : tan (θ/2)=W := by simp [θ]
  have head : θ≠0 := by
    intro hz
    exact wne (by simpa [hz] using tangent.symm)
  refine ⟨?_,?_,tangent,unique_regular_nonzero_winding (Or.inl ?_) angle head wind⟩
  · dsimp [x,y]; field_simp [den.ne']; ring
  · dsimp [x,y]; field_simp [den.ne']; ring
  · exact div_ne_zero (mul_ne_zero (by norm_num) vne) den.ne'

end JacobiConcrete.Winding
