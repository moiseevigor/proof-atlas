import SE2Conjugate.SeamPeriodLabels
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace JacobiConcrete
open Set

/-- Apply the weighted integer bound to the cardinalities of three period sets. -/
theorem period_set_bound {C base : ℕ} {B E M : Set ℕ} (cp : 0<C) (hb : base≤1)
    (disj : Disjoint B E) (even : ∀ n∈B∪E, 0<n ∧ 2*n<C) (odd : ∀ n∈M, 2*n+1<C) :
    base+2*B.ncard+E.ncard+2*M.ncard≤2*C-1 := by
  classical
  have b : B.Finite := (finite_lt_nat C).subset fun n hn => by
    have := (even n (Or.inl hn)).2; change n<C; omega
  have e : E.Finite := (finite_lt_nat C).subset fun n hn => by
    have := (even n (Or.inr hn)).2; change n<C; omega
  have m : M.Finite := (finite_lt_nat C).subset fun n hn => by
    have := odd n hn; change n<C; omega
  have nd : (b.toFinset.toList ++ e.toFinset.toList).Nodup := by
    refine List.nodup_append.mpr ⟨b.toFinset.nodup_toList,e.toFinset.nodup_toList,?_⟩
    · intro i hi j hj eq
      subst j
      exact Set.disjoint_left.mp disj (by simpa using hi) (by simpa using hj)
  have bd := SE2Inverse.SeamLabels.weighted_seam_bound nd m.toFinset.nodup_toList
    (cutoff:=C) (base:=base) (fun n hn => even n (by simpa using hn))
    (fun n hn => odd n (by simpa using hn)) cp hb
  simpa only [Finset.length_toList,← ncard_eq_toFinset_card] using bd

/-- The ceiling bound with the exact real threshold sets from the signed count.
Strict and equal seam minima have different weights. -/
theorem threshold_seam_ceiling {S T : ℕ → ℝ} {R L : ℝ} (hr : 0<R) (hl : 0<L)
    (seam : ∀ n : ℕ, 0<n → (n:ℝ)*L<S n)
    (maxwell : ∀ n : ℕ, ((n:ℝ)+1/2)*L<T n) (base : ℕ) (hb : base≤1) :
    base+2*{n : ℕ | 0<n ∧ S n<R}.ncard+{n : ℕ | 0<n ∧ S n=R}.ncard+
      2*{n : ℕ | T n<R}.ncard ≤ 2*⌈2*R/L⌉₊-1 := by
  apply period_set_bound (Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num : (0:ℝ)<2) hr) hl)) hb
  · exact Set.disjoint_left.mpr fun _ h e => h.2.ne e.2
  · intro n hn
    have H : 0<n ∧ S n≤R := by
      rcases hn with h|h
      · exact ⟨h.1,h.2.le⟩
      · exact ⟨h.1,h.2.le⟩
    refine ⟨H.1,Nat.lt_ceil.mpr ((lt_div_iff₀ hl).mpr ?_)⟩
    push_cast
    linarith only [seam n H.1,H.2]
  · intro n hn
    change T n<R at hn
    apply Nat.lt_ceil.mpr ((lt_div_iff₀ hl).mpr ?_)
    push_cast
    linarith only [maxwell n,hn]
end JacobiConcrete
