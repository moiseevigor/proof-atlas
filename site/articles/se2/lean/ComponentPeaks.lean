import SE2Conjugate.ChartModulus

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real Set Filter
open scoped Topology
variable (I : Trial)

/-- Under the local-minimum test a high local maximum strictly dominates every
other point of its component. The curvature at critical points is not used. -/
theorem high_peak_dominates {z c : ℝ} (test : Count.MinimumTest I z)
    (hc : c ∈ Count.component I z) (high : 1 ≤ I.slopeLevel c)
    (peak : IsLocalMax I.slopeLevel c) {u : ℝ} (hu : u ∈ Count.component I z)
    (ne : u ≠ c) : I.slopeLevel u < I.slopeLevel c := by
  by_contra! lower
  have above := high.trans lower
  have nearby {l r : ℝ} (lt : l < r) (mem : c ∈ Icc l r) :
      ∃ v ∈ Ioo l r, I.slopeLevel v ≤ I.slopeLevel c := by
    have cl : c ∈ closure (Ioo l r) := by rwa [closure_Ioo lt.ne]
    obtain ⟨v,hv,loc⟩ := ((mem_closure_iff_frequently.mp cl).and_eventually peak).exists
    exact ⟨v,hv,loc⟩
  have modBound := component_modulus_bound I z
  rcases lt_or_gt_of_ne ne with lt | gt
  · obtain ⟨v,hv,loc⟩ := nearby lt (right_mem_Icc.mpr lt.le)
    have h := Count.strict_between I modBound test hu hc above high hv
    rw [min_eq_right lower] at h
    exact h.not_ge loc
  · obtain ⟨v,hv,loc⟩ := nearby gt (left_mem_Icc.mpr gt.le)
    have h := Count.strict_between I modBound test hc hu high above hv
    rw [min_eq_left lower] at h
    exact h.not_ge loc

/-- The extra high-critical curvature hypothesis converts peak uniqueness into
critical-point uniqueness. Neither hypothesis asserts the conclusion. -/
theorem high_critical_unique {z : ℝ} (test : Count.MinimumTest I z)
    (curv : ∀ c ∈ Count.component I z, 1 ≤ I.slopeLevel c →
      deriv I.slopeLevel c = 0 → deriv (deriv I.slopeLevel) c < 0) :
    {c ∈ Count.component I z | 1 ≤ I.slopeLevel c ∧ deriv I.slopeLevel c = 0}.Subsingleton := by
  have peak {c : ℝ} (hc : c ∈ Count.component I z) (high : 1 ≤ I.slopeLevel c)
      (crit : deriv I.slopeLevel c = 0) : IsLocalMax I.slopeLevel c := by
    have dom := connectedComponentIn_subset I.slopeDomain z hc
    exact isLocalMax_of_deriv_deriv_neg (curv c hc high crit) crit
      (I.continuous_slopeLevel.continuousAt (I.slopeDomain_open.mem_nhds dom))
  rintro a ⟨ha,la,ca⟩ b ⟨hb,lb,cb⟩
  by_contra ne
  exact (high_peak_dominates I test ha la (peak ha la ca) hb (Ne.symm ne)).not_gt
    (high_peak_dominates I test hb lb (peak hb lb cb) ha ne)

/-- Root counts are at most two and nonincreasing over all real levels at
least one, in particular over the positive integer levels of the conjecture. -/
theorem positive_count_antitone {z : ℝ} (test : Count.MinimumTest I z)
    (head : 0 < |I.θ|) (bound : |I.θ| < π)
    (seam : I.x*cos (I.θ/2)+I.y*sin (I.θ/2) ≠ 0) (hz : z ∈ I.slopeDomain) :
    (∀ ℓ ∈ Ici (1:ℝ), (Count.roots I z ℓ).encard ≤ 2) ∧
      AntitoneOn (fun ℓ => (Count.roots I z ℓ).encard) (Ici 1) := by
  have count {ℓ : ℝ} (h : 1 ≤ ℓ) := chart_threshold_count I h test head bound seam hz
  constructor
  · intro ℓ h; rw [count h]; split_ifs <;> norm_num
  · intro a ha b hb ab
    change (Count.roots I z b).encard ≤ (Count.roots I z a).encard
    rw [count hb,count ha]
    split_ifs <;> norm_num <;> grind

/-- The manuscript sign predicate, required only at local minima and at
critical points above the half-level. Its validity is an explicit hypothesis. -/
def componentSignTest (z : ℝ) := ∀ c ∈ Count.component I z,
    (IsLocalMin I.slopeLevel c ∨ (1/2 ≤ I.slopeLevel c ∧ deriv I.slopeLevel c = 0)) →
    deriv (deriv I.slopeLevel) c < 0 ∨
      (I.slopeLevel c < 1/2 ∧ Count.radius I < JacobiConcrete.Seam.cellDrift (Count.modulus I c))

theorem component_sign_consequences {z : ℝ} (test : componentSignTest I z) :
    Count.MinimumTest I z ∧ ∀ c ∈ Count.component I z, 1 ≤ I.slopeLevel c →
      deriv I.slopeLevel c = 0 → deriv (deriv I.slopeLevel) c < 0 := by
  constructor
  · intro c hc localMin
    rcases test c hc (Or.inl localMin) with neg | low
    · have dom := connectedComponentIn_subset I.slopeDomain z hc
      have cont := I.continuous_slopeLevel.continuousAt (I.slopeDomain_open.mem_nhds dom)
      have max := isLocalMax_of_deriv_deriv_neg neg localMin.deriv_eq_zero cont
      have flat : I.slopeLevel =ᶠ[𝓝 c] fun _ => I.slopeLevel c :=
        (show ∀ᶠ u in 𝓝 c, I.slopeLevel u ≤ I.slopeLevel c from max).and
          (show ∀ᶠ u in 𝓝 c, I.slopeLevel c ≤ I.slopeLevel u from localMin)
          |>.mono (fun _ h => le_antisymm h.1 h.2)
      have eq := flat.deriv.deriv_eq
      simp at eq
      linarith
    · exact low.2
  · intro c hc high crit
    rcases test c hc (Or.inr ⟨by linarith,crit⟩) with neg | low
    · exact neg
    · linarith [low.1]

theorem conditional_two_maxima_counts {z : ℝ} (test : componentSignTest I z)
    (head : 0 < |I.θ|) (bound : |I.θ| < π)
    (seam : I.x*cos (I.θ/2)+I.y*sin (I.θ/2) ≠ 0) (hz : z ∈ I.slopeDomain) :
    {c ∈ Count.component I z | 1 ≤ I.slopeLevel c ∧ deriv I.slopeLevel c = 0}.Subsingleton ∧
    (∀ ℓ ∈ Ici (1:ℝ), (Count.roots I z ℓ).encard ≤ 2) ∧
      AntitoneOn (fun ℓ => (Count.roots I z ℓ).encard) (Ici 1) := by
  obtain ⟨minimum,curvature⟩ := component_sign_consequences I test
  exact ⟨high_critical_unique I minimum curvature,
    positive_count_antitone I minimum head bound seam hz⟩

end SE2Inverse.Trial.Chart
