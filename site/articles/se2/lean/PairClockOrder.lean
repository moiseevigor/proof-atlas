import SE2Conjugate.PairSourceOrder

noncomputable section
namespace SE2Inverse.PairOrder
open Real Set NineSource

/-- A point on a reconstructed signed period branch with the first-variation
clock derivative supplied in the manuscript coordinates. -/
structure ClockRoot (n : ℕ) (u V w a k : ℝ) (T : ℝ → ℝ) : Prop where
  arm : |a| < 1
  modulus : k ∈ Ioo 0 1
  reconstruction : k^2=(a^2+w^2)/((1+w^2)*sigma u V a)
  drift : periodDrift n k (sourceAngle a (sigma u V a)) = targetDrift u V w a
  variation : HasDerivAt T (lineMomentum u V w a) u

theorem regular_clock_gap_rate {u V w a b k l : ℝ} {n : ℕ} {T₁ T₂ : ℝ → ℝ}
    (hu : 0<u) (v : 1<V) (ab : a<b) (side : 0<a ∨ b<0)
    (left : ClockRoot n u V w a k T₁) (right : ClockRoot n u V w b l T₂) :
    0 < deriv (fun x => T₂ x-T₁ x) u := by
  obtain ⟨_,_,lt⟩ := signed_source_momentum_order n hu v left.arm right.arm ab side
    left.modulus right.modulus left.reconstruction right.reconstruction left.drift right.drift
  change 0 < deriv (T₂-T₁) u
  rw [(right.variation.sub left.variation).deriv]
  exact sub_pos.mpr lt

/-- On a regular signed pair that extends continuously to a common birth
clock, the right source is later at every larger target. No derivative at
the fold and no uniform lower bound on the gap derivative are required. -/
theorem clock_order_from_birth {L R V w : ℝ} {n : ℕ} {T₁ T₂ : ℝ → ℝ}
    (v : 1<V) (c₁ : ContinuousOn T₁ (Icc L R)) (c₂ : ContinuousOn T₂ (Icc L R))
    (birth : T₁ L = T₂ L)
    (branches : ∀ u ∈ Ioo L R, 0<u ∧ ∃ a b k l, a<b ∧ (0<a ∨ b<0) ∧
      ClockRoot n u V w a k T₁ ∧ ClockRoot n u V w b l T₂) :
    StrictMonoOn (fun u => T₂ u-T₁ u) (Icc L R) ∧
      ∀ u ∈ Ioc L R, T₁ u < T₂ u := by
  have mono : StrictMonoOn (fun u => T₂ u-T₁ u) (Icc L R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc L R) (c₂.sub c₁)
    intro u h
    rw [interior_Icc] at h
    obtain ⟨hu,a,b,k,l,ab,side,left,right⟩ := branches u h
    exact regular_clock_gap_rate hu v ab side left right
  refine ⟨mono,?_⟩
  intro u hu
  have lt := mono (left_mem_Icc.mpr (hu.1.le.trans hu.2)) ⟨hu.1.le,hu.2⟩ hu.1
  change T₂ L-T₁ L < T₂ u-T₁ u at lt
  linarith

end SE2Inverse.PairOrder
