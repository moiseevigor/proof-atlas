import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section
namespace SE2Inverse.NineSource
open Real Set

def arcSinSq (a : ℝ) := a^2*(36+(3-a)^2)/(36*a^2+(3-a)^2)
def arcModulusSq (a : ℝ) :=
  (16*a^2+9)*(37*a^2-6*a+9)/(25*a^2*(a^2-6*a+45))

/-- The factorization determining which signed arcs have modulus below one. -/
theorem nine_modulus_deficit {a : ℝ} (hn : a ≠ 0) :
    (1-arcModulusSq a)*(25*a^2*(36+(3-a)^2)) =
      27*(1-a^2)*(3*a-1)*(7*a+3) := by
  have pos : 0 < 36+(3-a)^2 := by positivity
  unfold arcModulusSq
  rw [show a^2-6*a+45 = 36+(3-a)^2 by ring]
  field_simp [hn, pos.ne']; ring

theorem nine_admissible_arcs {a : ℝ} (unit : |a| < 1) (hn : a ≠ 0) :
    arcModulusSq a ∈ Ioo 0 1 ↔ a ∈ Ioo (1/3) 1 ∨ a ∈ Ioo (-1) (-3/7) := by
  obtain ⟨lo,hi⟩ := abs_lt.mp unit
  have D : 0 < 25*a^2*(36+(3-a)^2) := by positivity
  have M : 0 < arcModulusSq a := by
    unfold arcModulusSq
    rw [show 37*a^2-6*a+9 = 36*a^2+(3-a)^2 by ring,
      show a^2-6*a+45 = 36+(3-a)^2 by ring]
    positivity
  have factor : 0 < 27*(1-a^2) := by nlinarith [mul_pos (sub_pos.mpr hi) (show 0<1+a by linarith)]
  have deficit := nine_modulus_deficit hn
  rw [mul_assoc (27*(1-a^2))] at deficit
  have test : arcModulusSq a < 1 ↔ 0 < (3*a-1)*(7*a+3) := by
    rw [← sub_pos, ← mul_pos_iff_of_pos_right D, deficit, mul_pos_iff_of_pos_left factor]
  constructor
  · intro hm
    rcases mul_pos_iff.mp (test.mp hm.2) with h | h
    · exact Or.inl ⟨by linarith [h.1],hi⟩
    · exact Or.inr ⟨lo,by linarith [h.2]⟩
  · intro h
    refine ⟨M,test.mpr ?_⟩
    rcases h with h | h
    · exact mul_pos (by linarith [h.1]) (by linarith [h.1])
    · exact mul_pos_of_neg_of_neg (by linarith [h.2]) (by linarith [h.2])

/-- Restoring the sign of the endpoint cosine makes the squared equation
equivalent to the unsquared midpoint identity. -/
theorem nine_signed_midpoint {a S C : ℝ} (ha : |a| < 1) (hn : a ≠ 0)
    (rad : a^2 < S) (circle : C^2 = 1-S) :
    3 = a*(1+6*C/sqrt (S-a^2)) ↔ S = arcSinSq a ∧ 0 < a*C := by
  have hr := Real.sqrt_pos.mpr (sub_pos.mpr rad)
  have sq := Real.sq_sqrt (sub_nonneg.mpr rad.le)
  have pa : 0 < 3-a := by linarith [(abs_lt.mp ha).2]
  have den : 0 < 36*a^2+(3-a)^2 := by positivity
  have lin : (3 = a*(1+6*C/sqrt (S-a^2))) ↔
      (3-a)*sqrt (S-a^2) = 6*(a*C) := by
    field_simp [hr.ne']; constructor <;> intro h <;> linarith
  rw [lin]
  have squared : ((3-a)*sqrt (S-a^2))^2 = (6*(a*C))^2 ↔ S = arcSinSq a := by
    unfold arcSinSq
    rw [eq_div_iff den.ne',mul_pow,sq,mul_pow,mul_pow,circle]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · intro h
    exact ⟨squared.mp (congrArg (fun t : ℝ => t^2) h), by linarith [mul_pos pa hr]⟩
  · rintro ⟨eq,sign⟩
    exact (sq_eq_sq₀ (mul_pos pa hr).le (by positivity)).mp (squared.mpr eq)

/-- Both square roots used to recover the endpoint angle are strictly real;
the modulus and the recovered sine satisfy the remaining midpoint equation. -/
theorem nine_radicals_and_modulus {a : ℝ} (unit : |a| < 1) (hn : a ≠ 0) :
    a^2 < arcSinSq a ∧ arcSinSq a < 1 ∧
      arcModulusSq a * arcSinSq a = (16*a^2+9)/25 := by
  obtain ⟨lo,hi⟩ := abs_lt.mp unit
  have gap : 0 < 1-a^2 := by nlinarith [mul_pos (sub_pos.mpr hi) (show 0<1+a by linarith)]
  have pa : 0 < 3-a := by linarith
  have den : 0 < 36*a^2+(3-a)^2 := by positivity
  have top : 0 < 36+(3-a)^2 := by positivity
  unfold arcSinSq arcModulusSq
  refine ⟨(lt_div_iff₀ den).mpr ?_, (div_lt_iff₀ den).mpr ?_, ?_⟩
  · nlinarith only [mul_pos (sq_pos_of_ne_zero hn) gap]
  · nlinarith only [mul_pos (sq_pos_of_pos pa) gap]
  · rw [show a^2-6*a+45 = 36+(3-a)^2 by ring,
      show 37*a^2-6*a+9 = 36*a^2+(3-a)^2 by ring]
    field_simp [hn, den.ne', top.ne']

end SE2Inverse.NineSource
