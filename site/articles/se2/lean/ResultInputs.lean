import Mathlib

/- Definitional equalities for reading the arguments supplied to theorem results.
   The variables stand for the parameters of the predicate, not a particular call. -/
namespace AtlasResults
universe u v
section Order
variable {α : Type u} {β : Type v} [Preorder α] [Preorder β] (f : α → β) (s : Set α)

theorem strictMonoOn : StrictMonoOn f s =
    (∀ ⦃a : α⦄, a ∈ s → ∀ ⦃b : α⦄, b ∈ s → a < b → f a < f b) := rfl

theorem strictAntiOn : StrictAntiOn f s =
    (∀ ⦃a : α⦄, a ∈ s → ∀ ⦃b : α⦄, b ∈ s → a < b → f b < f a) := rfl

theorem strictMono : StrictMono f = (∀ ⦃a b : α⦄, a < b → f a < f b) := rfl
theorem strictAnti : StrictAnti f = (∀ ⦃a b : α⦄, a < b → f b < f a) := rfl
theorem monotone : Monotone f = (∀ ⦃a b : α⦄, a ≤ b → f a ≤ f b) := rfl
end Order

theorem negation (P : Prop) : Not P = (P → False) := rfl
theorem unequal {α : Sort u} (a b : α) : Ne a b = (a = b → False) := rfl

theorem injective {α : Sort u} {β : Sort v} (f : α → β) :
    Function.Injective f = (∀ ⦃a b : α⦄, f a = f b → a = b) := rfl

theorem injOn {α : Type u} {β : Type v} (f : α → β) (s : Set α) :
    Set.InjOn f s = (∀ ⦃a : α⦄, a ∈ s → ∀ ⦃b : α⦄, b ∈ s → f a = f b → a = b) := rfl

section Topology
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)

theorem continuousAt (x : X) : ContinuousAt f x =
    (∀ ⦃V : Set Y⦄, V ∈ nhds (f x) → f ⁻¹' V ∈ nhds x) := rfl

theorem continuousOn (s : Set X) : ContinuousOn f s =
    (∀ x ∈ s, ContinuousWithinAt f s x) := rfl
end Topology
end AtlasResults
