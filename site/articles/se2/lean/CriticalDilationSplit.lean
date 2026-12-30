import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace SE2Inverse.CriticalSplit
open Set Real

/-- Completing the square for either reflected family. -/
theorem signed_square {A e : ℝ} (hA : 0 < A) (he : e^2 = 1) (b c y : ℝ) :
    -A*y^2 + e*b*y + c = (c+b^2/(4*A)) - A*(y-e*b/(2*A))^2 := by
  field_simp
  nlinarith only [congrArg (fun x : ℝ => x*b^2) he]

theorem square_roots {A h : ℝ} (hA : 0 < A) (hh : 0 < h) (d y : ℝ) :
    h-A*(y-d)^2 = 0 ↔ y = d-sqrt (h/A) ∨ y = d+sqrt (h/A) := by
  have sq := Real.sq_sqrt (div_pos hh hA).le
  have scale : A * (sqrt (h/A))^2 = h := by rw [sq]; field_simp
  constructor
  · intro root
    have product : (y-d+sqrt (h/A))*(y-d-sqrt (h/A))=0 := by
      have eqn : (y-d)^2 = (sqrt (h/A))^2 := by
        apply mul_left_cancel₀ hA.ne'
        linarith only [root,scale]
      nlinarith only [eqn]
    rcases mul_eq_zero.mp product with left | right
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> nlinarith only [scale]

theorem square_root_rates {A h : ℝ} (hA : 0 < A) (hh : 0 < h) (d : ℝ) :
    0 < deriv (fun y => h-A*(y-d)^2) (d-sqrt (h/A)) ∧
    deriv (fun y => h-A*(y-d)^2) (d+sqrt (h/A)) < 0 := by
  have rate (y : ℝ) : HasDerivAt (fun z => h-A*(z-d)^2) (- (A*(2*(y-d)))) y := by
    convert (((((hasDerivAt_id y).sub_const d).pow 2).const_mul A).const_sub h) using 1 <;> first | rfl | (try simp only [id_eq]); ring
  rw [(rate _).deriv, (rate _).deriv]
  have pos := mul_pos hA (Real.sqrt_pos.mpr (div_pos hh hA))
  constructor <;> linarith

theorem square_negative {A h : ℝ} (hA : 0 < A) (hh : h < 0) (d y : ℝ) :
    h-A*(y-d)^2 < 0 := sub_neg.mpr (hh.trans_le (mul_nonneg hA.le (sq_nonneg _)))

/-- The nonzero-linear unfolding in the manuscript. -/
theorem linear_split {A e L : ℝ} (hA : 0 < A) (win : 0 < e*L) (y : ℝ) :
    -A*y^2+e*L = 0 ↔ y = -sqrt (e*L/A) ∨ y = sqrt (e*L/A) := by
  simpa [sub_eq_add_neg, add_comm, neg_mul] using square_roots hA win 0 y

/-- Both signs give the same maximum height in the quadratic unfolding. -/
theorem quadratic_split {A e b c : ℝ} (hA : 0 < A) (he : e^2 = 1)
    (win : 0 < c+b^2/(4*A)) (y : ℝ) :
    -A*y^2+e*b*y+c = 0 ↔ y=e*b/(2*A)-sqrt ((c+b^2/(4*A))/A) ∨
      y=e*b/(2*A)+sqrt ((c+b^2/(4*A))/A) := by
  rw [signed_square hA he]
  exact square_roots hA win _ _

/-- A positive interior maximum with increasing and decreasing sides yields
exactly two roots on the entire closed interval, both simple. -/
theorem two_roots_at_peak {f : ℝ → ℝ} {a p b : ℝ} (ap : a < p) (pb : p < b)
    (cont : ContinuousOn f (Icc a b)) (left : f a < 0) (peak : 0 < f p) (right : f b < 0)
    (rise : ∀ x ∈ Ioo a p, 0 < deriv f x) (fall : ∀ x ∈ Ioo p b, deriv f x < 0) :
    ∃ l ∈ Ioo a p, ∃ r ∈ Ioo p b, 0 < deriv f l ∧ deriv f r < 0 ∧
      ∀ x ∈ Icc a b, f x = 0 ↔ x = l ∨ x = r := by
  have lc := cont.mono (Icc_subset_Icc le_rfl pb.le)
  have rc := cont.mono (Icc_subset_Icc ap.le le_rfl)
  obtain ⟨l,hl,zl⟩ := intermediate_value_Icc ap.le lc ⟨left.le,peak.le⟩
  obtain ⟨r,hr,zr⟩ := intermediate_value_Icc' pb.le rc ⟨right.le,peak.le⟩
  have li : l ∈ Ioo a p := ⟨lt_of_le_of_ne hl.1 (fun h => left.ne (h.symm ▸ zl)),
    lt_of_le_of_ne hl.2 (fun h => peak.ne' (h ▸ zl))⟩
  have ri : r ∈ Ioo p b := ⟨lt_of_le_of_ne hr.1 (fun h => peak.ne' (h.symm ▸ zr)),
    lt_of_le_of_ne hr.2 (fun h => right.ne (h ▸ zr))⟩
  have lm := strictMonoOn_of_deriv_pos (convex_Icc a p) lc (by simpa only [interior_Icc] using rise)
  have rm := strictAntiOn_of_deriv_neg (convex_Icc p b) rc (by simpa only [interior_Icc] using fall)
  refine ⟨l, li, r, ri, rise l li, fall r ri, ?_⟩
  intro x hx
  constructor
  · intro z
    rcases le_total x p with h | h
    · exact Or.inl (lm.injOn ⟨hx.1,h⟩ hl (z.trans zl.symm))
    · exact Or.inr (rm.injOn ⟨h,hx.2⟩ hr (z.trans zr.symm))
  · rintro (rfl | rfl) <;> assumption

/-- Strict negative curvature supplies the two derivative signs directly. -/
theorem concave_peak_counts {f : ℝ → ℝ} {a p b : ℝ} (ap : a < p) (pb : p < b)
    (cont : ContinuousOn f (Icc a b)) (dc : ContinuousOn (deriv f) (Icc a b))
    (curv : ∀ x ∈ Ioo a b, deriv (deriv f) x < 0) (stationary : deriv f p = 0)
    (left : f a < 0) (right : f b < 0) :
    (0 < f p → ∃ l ∈ Ioo a p, ∃ r ∈ Ioo p b, 0 < deriv f l ∧ deriv f r < 0 ∧
      ∀ x ∈ Icc a b, f x = 0 ↔ x = l ∨ x = r) ∧
    (f p < 0 → ∀ x ∈ Icc a b, f x < 0) := by
  have anti := strictAntiOn_of_deriv_neg (convex_Icc a b) dc (by simpa only [interior_Icc] using curv)
  have hp : p ∈ Icc a b := ⟨ap.le,pb.le⟩
  have rise (x : ℝ) (hx : x ∈ Ioo a p) : 0 < deriv f x := by
    rw [← stationary]
    exact anti ⟨hx.1.le,(hx.2.trans pb).le⟩ hp hx.2
  have fall (x : ℝ) (hx : x ∈ Ioo p b) : deriv f x < 0 := by
    rw [← stationary]
    exact anti hp ⟨(ap.trans hx.1).le,hx.2.le⟩ hx.1
  refine ⟨fun pos => two_roots_at_peak ap pb cont left pos right rise fall, ?_⟩
  intro neg x hx
  rcases le_total x p with h | h
  · have mono := strictMonoOn_of_deriv_pos (convex_Icc a p)
      (cont.mono (Icc_subset_Icc le_rfl pb.le)) (by simpa only [interior_Icc] using rise)
    exact lt_of_le_of_lt (mono.monotoneOn ⟨hx.1,h⟩ ⟨ap.le,le_rfl⟩ h) neg
  · have mono := strictAntiOn_of_deriv_neg (convex_Icc p b)
      (cont.mono (Icc_subset_Icc ap.le le_rfl)) (by simpa only [interior_Icc] using fall)
    exact lt_of_le_of_lt (mono.antitoneOn ⟨le_rfl,pb.le⟩ ⟨h,hx.2⟩ h) neg

end SE2Inverse.CriticalSplit
