import SE2Conjugate.CriticalDilationExamples

namespace SE2Inverse.ExteriorCover
open Set

inductive Cover where
  | range (positive : Bool)
  | slope (increasing leftPositive rightPositive : Bool)
  | split (cut : Int) (left right : Cover)
  deriving Repr

noncomputable def coord (i : Int) : ℝ := (i : ℝ) / 3276800000

def Signed (positive : Bool) (x : ℝ) : Prop := if positive then 0 < x else x < 0

/-- Only signs of the actual function and its derivative enter the input. -/
def Bounds (f : ℝ → ℝ) (a b : Int) : Cover → Prop
  | .range s => ∀ x ∈ Icc (coord a) (coord b), Signed s (f x)
  | .slope inc l r => Signed l (f (coord a)) ∧ Signed r (f (coord b)) ∧
      ∀ x ∈ Ioo (coord a) (coord b), Signed inc (deriv f x)
  | .split c t u => Bounds f a c t ∧ Bounds f c b u

def brackets (a b : Int) : Cover → List (Int × Int)
  | .range _ => []
  | .slope _ l r => if l == r then [] else [(a,b)]
  | .split c t u => brackets a c t ++ brackets c b u

def ordered (a b : Int) : Cover → Bool
  | .range _ | .slope _ _ _ => decide (a < b)
  | .split c t u => decide (a < c ∧ c < b) && ordered a c t && ordered c b u

/-- A zero in a signed cover must belong to a recorded sign-changing leaf. -/
theorem locate {f : ℝ → ℝ} (t : Cover) {a b : Int}
    (order : ordered a b t = true) (cont : ContinuousOn f (Icc (coord a) (coord b))) (bounds : Bounds f a b t)
    {x : ℝ} (hx : x ∈ Icc (coord a) (coord b)) (hz : f x = 0) :
    ∃ p ∈ brackets a b t, x ∈ Ioo (coord p.1) (coord p.2) := by
  induction t generalizing a b with
  | range s =>
    have h := bounds x hx
    cases s <;> simp_all [Signed]
  | split c t u ht hu =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at order
    have left := order.1.1.1.le
    have right := order.1.1.2.le
    have ac : coord a ≤ coord c := by unfold coord; gcongr
    have cb : coord c ≤ coord b := by unfold coord; gcongr
    rcases le_total x (coord c) with hc | hc
    · obtain ⟨p,hp,h⟩ := ht order.1.2 (cont.mono (Icc_subset_Icc le_rfl cb)) bounds.1 ⟨hx.1,hc⟩
      exact ⟨p,List.mem_append_left _ hp,h⟩
    · obtain ⟨p,hp,h⟩ := hu order.2 (cont.mono (Icc_subset_Icc ac le_rfl)) bounds.2 ⟨hc,hx.2⟩
      exact ⟨p,List.mem_append_right _ hp,h⟩
  | slope inc l r =>
    obtain ⟨hl,hr,hd⟩ := bounds
    have ne (s : Bool) (v : ℝ) (h : Signed s v) : v ≠ 0 := by
      cases s <;> simp [Signed] at h <;> first | exact ne_of_lt h | exact ne_of_gt h
    have inner : x ∈ Ioo (coord a) (coord b) :=
      ⟨lt_of_le_of_ne hx.1 (fun e => ne l _ hl (e ▸ hz)),
       lt_of_le_of_ne hx.2 (fun e => ne r _ hr (e ▸ hz))⟩
    by_cases same : l = r
    · subst r
      have ends := hx.1.trans hx.2
      have left : coord a ∈ Icc (coord a) (coord b) := ⟨le_rfl,ends⟩
      have right : coord b ∈ Icc (coord a) (coord b) := ⟨ends,le_rfl⟩
      cases inc
      · have anti := strictAntiOn_of_deriv_neg (convex_Icc (coord a) (coord b)) cont
          (by simpa [interior_Icc,Signed] using hd)
        have h1 := anti left hx inner.1
        have h2 := anti hx right inner.2
        cases l <;> simp [Signed] at hl hr <;> linarith
      · have mono := strictMonoOn_of_deriv_pos (convex_Icc (coord a) (coord b)) cont
          (by simpa [interior_Icc,Signed] using hd)
        have h1 := mono left hx inner.1
        have h2 := mono hx right inner.2
        cases l <;> simp [Signed] at hl hr <;> linarith
    · exact ⟨(a,b),by simp [brackets,same],inner⟩
end SE2Inverse.ExteriorCover
