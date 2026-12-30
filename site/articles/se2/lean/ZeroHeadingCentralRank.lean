import SE2Conjugate.ZeroHeadingCentralDifferential

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set

private theorem triangular_rank (L : CellCoordinates →ₗ[ℝ] CellCoordinates) {a b c : ℝ}
    (hc : c≠0) (form : ∀ w : CellCoordinates, L w=((w.1.1*a,w.1.1*b+w.1.2*c),0)) :
    Module.finrank ℝ (LinearMap.range L) = if a=0 then 1 else 2 := by
  let plane := LinearMap.inl ℝ (ℝ×ℝ) ℝ
  let axis := plane.comp (LinearMap.inr ℝ ℝ ℝ)
  have pi : Function.Injective plane := fun _ _ h => congrArg Prod.fst h
  have ai : Function.Injective axis := fun _ _ h => congrArg (fun z : CellCoordinates => z.1.2) h
  by_cases ha : a=0
  · rw [if_pos ha]
    have eq : LinearMap.range L=LinearMap.range axis := by
      apply le_antisymm
      · rintro _ ⟨w,rfl⟩
        exact ⟨_,by rw [form,ha,mul_zero];rfl⟩
      · rintro _ ⟨y,rfl⟩
        refine ⟨((0,y/c),0),?_⟩
        rw [form]
        change ((0*a,0*b+(y/c)*c),0)=((0,y),0)
        simp [hc]
    rw [eq,LinearMap.finrank_range_of_inj ai,Module.finrank_self]
  · rw [if_neg ha]
    have eq : LinearMap.range L=LinearMap.range plane := by
      apply le_antisymm
      · rintro _ ⟨w,rfl⟩
        exact ⟨_,(form w).symm⟩
      · rintro _ ⟨⟨x,y⟩,rfl⟩
        refine ⟨((x/a,(y-(x/a)*b)/c),0),?_⟩
        rw [form]
        change ((x/a*a,x/a*b+((y-x/a*b)/c)*c),0)=((x,y),0)
        simp [ha,hc]
    rw [eq,LinearMap.finrank_range_of_inj pi]
    simp

/-- Rank of the full chart differential in each positive cell, for the
central representative with midpoint π/2 and positive sign. -/
theorem central_endpoint_rank {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) {n : ℕ} (hn : 0<n) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (cellMap n 1) ((k,0),π/2)).toLinearMap) =
      if K k=2*Floquet.E k then 1 else 2 := by
  let q := 2*(n:ℝ)*(K k-Floquet.E k)
  let e := 2*(n:ℝ)*Floquet.E k
  let h := sqrt (1-k^2)
  have hp : h≠0 := (sqrt_pos.mpr (by nlinarith [hk.1,hk.2])).ne'
  have test : k*(e-q)/h=0 ↔ K k=2*Floquet.E k := by
    simp only [div_eq_zero_iff,mul_eq_zero,hk.1.ne',hp,false_or,or_false,sub_eq_zero]
    dsimp [e,q]
    rw [mul_right_inj' (show 2*(n:ℝ)≠0 by positivity)]
    constructor <;> intro H <;> linarith
  have c := triangular_rank (fderiv ℝ (cellMap n 1) ((k,0),π/2)).toLinearMap
    (c:=-(-1:ℝ)^n*k) (by exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))) hk.1.ne')
    (central_endpoint_differential hk n)
  change _ = if k*(e-q)/h=0 then 1 else 2 at c
  simpa only [test] using c

end SE2Inverse.ZeroHeading
