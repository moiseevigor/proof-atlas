import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SE2Fold.Octants

/-- The signed coordinate formulas place a fundamental patch in an open octant. -/
theorem coordinate_octant {q D d k S C f s vSign wSign : ℝ}
    (hq : 0 < q) (hD : 0 < D) (hd : 0 < d) (hk : 0 < k)
    (hS : 0 < S) (hC : 0 < C) (hf : 0 < vSign*f) (hs : 0 < wSign*(-s)) :
    0 < q*D/d ∧ 0 < vSign*(k*f*S/d) ∧ 0 < wSign*(-k*s*C/d) := by
  constructor
  · exact div_pos (mul_pos hq hD) hd
  constructor
  · rw [show vSign*(k*f*S/d) = k*(vSign*f)*S/d by ring]
    exact div_pos (mul_pos (mul_pos hk hf) hS) hd
  · rw [show wSign*(-k*s*C/d) = k*(wSign*(-s))*C/d by ring]
    exact div_pos (mul_pos (mul_pos hk hs) hC) hd

/-- Two nonzero magnitudes can agree after reflection only with the matching sign. -/
theorem reflection_sign {a b g x y : ℝ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (hg : g = 1 ∨ g = -1)
    (hx : 0 < x) (hy : 0 < y) (hit : a*x = g*(b*y)) : g = a*b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hg with rfl | rfl <;>
    norm_num at hit ⊢ <;> linarith

/-- An intersection fixes both reflections once the open-sheet octants are known. -/
theorem sheet_reflection_forced {n m b c g h V V' W W' : ℝ}
    (hn : n = 1 ∨ n = -1) (hm : m = 1 ∨ m = -1)
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (hg : g = 1 ∨ g = -1) (hh : h = 1 ∨ h = -1)
    (hV : 0 < V) (hV' : 0 < V') (hW : 0 < W) (hW' : 0 < W')
    (v : n*V = g*(m*V')) (w : (b*n)*W = h*((c*m)*W')) :
    g = n*m ∧ h = b*c*n*m := by
  have product_sign {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
      x*y = 1 ∨ x*y = -1 := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
  exact ⟨reflection_sign hn hm hg hV hV' v,
    (reflection_sign (product_sign hb hn) (product_sign hc hm) hh hW hW' w).trans (by ring)⟩
end SE2Fold.Octants
