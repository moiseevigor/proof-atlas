import SE2Conjugate.FoldRateReduction
import SE2Conjugate.FoldShear

noncomputable section
namespace JacobiConcrete.PhysicalFold
open Set FixedArgument FoldShear SE2Fold.Scalar

/-- At fixed flight time the actual modulus derivatives have the polynomial numerators. -/
theorem physical_coefficient_rates (t : ℝ) {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    let p := halfTime t k
    let w := k*(1-k^2)*d p k
    w*deriv (alpha t) k = aScaled (s p k) (c p k) (d p k) (k^2) (e p k) (p-e p k) ∧
    w*deriv (beta t) k = bScaled (s p k) (c p k) (d p k) (k^2) (e p k) (p-e p k) := by
  intro p w
  have hm : 1-k^2 ≠ 0 := sub_ne_zero.mpr ((sq_lt_one_iff_abs_lt_one k).2
    (by simpa only [abs_of_pos hk.1] using hk.2)).ne'
  have hd : d p k ≠ 0 := (speed_pos k hk.1 hk.2 _).ne'
  obtain ⟨A,B⟩ := scaled_coefficient_pair k p (s p k) (c p k) (d p k) (e p k) hk.1.ne' hm hd
  rw [(coefficient_rates t hk).1.deriv,(coefficient_rates t hk).2.deriv]
  refine ⟨A,?_⟩
  change w*((halfC t k*(e p k-p)+c p k*(halfE t k-(-p/k))-
    (halfD t k*s p k+d p k*halfS t k))*(c p k*e p k-d p k*s p k)+
    (c p k*(e p k-p)-d p k*s p k)*(halfC t k*e p k+c p k*halfE t k-
    (halfD t k*s p k+d p k*halfS t k)))=_ at B
  rw [neg_div,sub_neg_eq_add] at B
  exact B

end JacobiConcrete.PhysicalFold
