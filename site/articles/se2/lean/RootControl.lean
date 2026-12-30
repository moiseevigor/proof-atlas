import SE2Conjugate.FirstTimeAtlas

namespace AtlasRoots
open JacobiConcrete JacobiConcrete.FirstRoot

-- A new statement packaging the manuscript's two scalar clauses on real phase lifts.
theorem root_claim (k : Modulus) (ψ : ℝ) :
    let J := full k.1 k.2.1 k.2.2
    (∃! p, p ∈ Set.Icc J.p0 J.p1 ∧ J.J2 (ψ + p) p = 0) ∧
    (∀ p ∈ Set.Ioo 0 J.p0, J.J2 (ψ + p) p ≠ 0) := by
  intro J
  exact ⟨J.exact_first_time ψ, fun p hp => (J.J2_pos_before_p0 hp (ψ + p)).ne'⟩

-- An unrelated polynomial refutes the proposed inference from bracket uniqueness alone.
theorem earlier_zero :
    let f : ℝ → ℝ := fun x => (x - 1) * (x - 2)
    (∃! p, p ∈ Set.Icc (2 : ℝ) 3 ∧ f p = 0) ∧
    (∃ p ∈ Set.Ioo (0 : ℝ) 2, f p = 0) := by
  intro f
  refine ⟨⟨2, by norm_num [f], ?_⟩, ⟨1, by norm_num [f]⟩⟩
  rintro p ⟨⟨lo, _⟩, h⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by linarith))

#print axioms root_claim
#print axioms earlier_zero
end AtlasRoots
