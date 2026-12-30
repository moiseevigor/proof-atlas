import SE2Conjugate.ZeroHeadingCentralRank

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set

private def reflection (σ s : ℝ) : CellCoordinates →L[ℝ] CellCoordinates :=
  let U := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ×ℝ) ℝ)
  let V := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ×ℝ) ℝ)
  ((σ • U).prod ((σ*s) • V)).prod (s • ContinuousLinearMap.snd ℝ (ℝ×ℝ) ℝ)

private theorem reflection_involutive {σ s : ℝ} (hσ : σ^2=1) (hs : s^2=1) :
    Function.Involutive (reflection σ s) := by
  intro z
  change ((σ*(σ*z.1.1),(σ*s)*((σ*s)*z.1.2)),s*(s*z.2))=z
  ext <;> dsimp only <;> first | linear_combination z.1.1*hσ | linear_combination s^2*z.1.2*hσ + z.1.2*hs | linear_combination z.2*hs

/-- Translating the midpoint to a quarter turn acts on the entire target by
a fixed diagonal sign change. The identity also holds off the central slice. -/
theorem cell_chart_reflection (n : ℕ) (σ η : ℝ) (zero : cos η=0) (z : CellCoordinates) :
    cellMap n σ z=reflection σ (sin η) (cellMap n 1 (z+((0,0),π/2-η))) := by
  have sq : sin η^2=1 := by simpa [zero] using sin_sq_add_cos_sq η
  have S : sin (z.2+(π/2-η))=sin z.2*sin η := by simp [sin_add,cos_sub,sin_sub,zero]
  have C : cos (z.2+(π/2-η))=cos z.2*sin η := by simp [cos_add,cos_sub,sin_sub,zero]
  have speedEq : speed z.1.1 (z.2+(π/2-η))=speed z.1.1 z.2 := by simp [speed,S,mul_pow,sq]
  change fullCellChart n σ z.1.1 z.1.2 z.2=_
  dsimp [reflection,cellMap,fullCellChart]
  simp only [add_zero,S,C,speedEq,one_mul,neg_one_mul]
  ext <;> dsimp only <;> ring_nf <;> simp <;> ring_nf <;> simp [sq]

/-- Every central sign representative has rank one at K=2E and rank two
elsewhere, for all positive cells and all midpoint quarter turns. -/
theorem reflected_central_endpoint_rank {k σ η : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hσ : σ^2=1) (zero : cos η=0) {n : ℕ} (hn : 0<n) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (cellMap n σ) ((k,0),η)).toLinearMap) =
      if K k=2*Floquet.E k then 1 else 2 := by
  let c : CellCoordinates := ((0,0),π/2-η)
  let z : CellCoordinates := ((k,0),η)
  let T := reflection σ (sin η)
  let D := fderiv ℝ (cellMap n 1) ((k,0),π/2)
  have center : z+c=((k,0),π/2) := by ext <;> simp [z,c]
  have d : HasFDerivAt (cellMap n 1) D (z+c) := by rw [center];exact (cell_map_differentiable hk n 1).hasFDerivAt
  have shift := (hasFDerivAt_id (𝕜:=ℝ) z).add_const c
  have H := T.hasFDerivAt.comp z (d.comp z shift)
  have eq : cellMap n σ=fun w => T (cellMap n 1 (w+c)) := funext (cell_chart_reflection n σ η zero)
  have der : fderiv ℝ (cellMap n σ) z=T.comp D := by
    rw [eq];exact H.fderiv
  have inv := reflection_involutive hσ (show sin η^2=1 by simpa [zero] using sin_sq_add_cos_sq η)
  let E := LinearEquiv.ofBijective T.toLinearMap inv.bijective
  change Module.finrank ℝ (LinearMap.range (fderiv ℝ (cellMap n σ) z).toLinearMap)=_
  rw [der]
  change Module.finrank ℝ (LinearMap.range (E.toLinearMap.comp D.toLinearMap))=_
  rw [LinearMap.range_comp,E.finrank_map_eq]
  exact central_endpoint_rank hk hn

end SE2Inverse.ZeroHeading
