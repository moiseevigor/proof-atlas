import SE2Conjugate.UpperSeamEmbedding

noncomputable section
namespace JacobiConcrete
open FirstRoot

structure AxisReflections where
  u : Bool
  v : Bool
  w : Bool

private def flipAxis (s : Bool) (x : ℝ) := if s then -x else x

def AxisReflections.act (s : AxisReflections) (T : (ℝ × ℝ) × ℝ) :=
  ((flipAxis s.u T.1.1,flipAxis s.v T.1.2),flipAxis s.w T.2)

private theorem flip_eq {a b : Bool} {x y : ℝ}
    (side : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)) :
    flipAxis a x = flipAxis b y ↔ a=b ∧ x=y := by
  cases a <;> cases b <;> simp [flipAxis] <;> rcases side with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith

theorem lower_seam_incidence (a b : AxisReflections) (k l : Modulus) :
    a.act (lowerSeamTarget k) = b.act (lowerSeamTarget l) ↔
      k=l ∧ a.u=b.u ∧ a.w=b.w := by
  have spec (m : Modulus) : 0 < (lowerSeamTarget m).1.1 ∧ (lowerSeamTarget m).1.2=0 ∧
      (lowerSeamTarget m).2 < 0 := by
    have H := (core m m.2.1 m.2.2).lower_seam_recovers_modulus
    exact ⟨H.1,H.2.1,H.2.2.1⟩
  simp only [AxisReflections.act,Prod.mk.injEq,(spec k).2.1,(spec l).2.1,
    show ∀ s, flipAxis s 0=0 by intro s; cases s <;> simp [flipAxis],and_true,
    flip_eq (Or.inl ⟨(spec k).1,(spec l).1⟩),flip_eq (Or.inr ⟨(spec k).2.2,(spec l).2.2⟩)]
  constructor
  · rintro ⟨⟨u,x⟩,w,y⟩
    exact ⟨lower_seam_embedding.injective (Prod.ext (Prod.ext x ((spec k).2.1.trans (spec l).2.1.symm)) y),u,w⟩
  · rintro ⟨rfl,u,w⟩
    exact ⟨⟨u,rfl⟩,w,rfl⟩

theorem upper_seam_incidence (a b : AxisReflections) (k l : Modulus) :
    a.act (upperSeamTarget k) = b.act (upperSeamTarget l) ↔
      k=l ∧ a.u=b.u ∧ a.v=b.v := by
  have spec (m : Modulus) := (core m m.2.1 m.2.2).upper_seam_coordinates
  change ∀ m : Modulus, 0 < (upperSeamTarget m).1.1 ∧ 0 < (upperSeamTarget m).1.2 ∧
    (upperSeamTarget m).2 = 0 at spec
  simp only [AxisReflections.act,Prod.mk.injEq,(spec k).2.2,(spec l).2.2,
    show ∀ s, flipAxis s 0=0 by intro s; cases s <;> simp [flipAxis],and_true,
    flip_eq (Or.inl ⟨(spec k).1,(spec l).1⟩),flip_eq (Or.inl ⟨(spec k).2.1,(spec l).2.1⟩)]
  constructor
  · rintro ⟨⟨u,x⟩,v,y⟩
    exact ⟨upper_seam_embedding.injective (Prod.ext (Prod.ext x y) ((spec k).2.2.trans (spec l).2.2.symm)),u,v⟩
  · rintro ⟨rfl,u,v⟩
    exact ⟨⟨u,rfl⟩,v,rfl⟩
theorem opposite_seams_disjoint (a b : AxisReflections) (k l : Modulus) :
    a.act (lowerSeamTarget k) ≠ b.act (upperSeamTarget l) := by
  intro hit
  have v := congrArg (fun T : (ℝ × ℝ) × ℝ => T.1.2) hit
  change flipAxis a.v (lowerSeamTarget k).1.2 = flipAxis b.v (upperSeamTarget l).1.2 at v
  have z : (lowerSeamTarget k).1.2=0 := ((core k k.2.1 k.2.2).lower_seam_recovers_modulus).2.1
  have pos : 0 < (upperSeamTarget l).1.2 := ((core l l.2.1 l.2.2).upper_seam_coordinates).2.1
  rw [z] at v
  cases ha : a.v <;> cases hb : b.v <;> simp [flipAxis, ha, hb] at v <;> linarith
end JacobiConcrete
