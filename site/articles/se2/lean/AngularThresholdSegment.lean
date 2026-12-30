import SE2Conjugate.AngularThresholdHierarchy
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology
/-- Strict increase and convergence give a unique last threshold below
or equal to each exterior slope, with zero denoting the empty segment. -/
theorem angular_threshold_segment {w b : ℝ} (hw : 0<w) (ext : b<w) :
    ∃! N : ℕ, ∀ n : ℕ, 0<n → (angularThreshold n w≤b ↔ n≤N) := by
  classical
  have ev := (angular_threshold_limit hw).eventually (lt_mem_nhds ext)
  obtain ⟨M,hM⟩ := eventually_atTop.1 ev
  have miss : ∃ j : ℕ, b<angularThreshold (j+1) w := ⟨M,hM _ (Nat.le_succ _)⟩
  let N := Nat.find miss
  have first : b<angularThreshold (N+1) w := Nat.find_spec miss
  have classify (n : ℕ) (hn : 0<n) : angularThreshold n w≤b ↔ n≤N := by
    constructor
    · intro low
      by_contra! beyond
      rcases (Nat.succ_le_of_lt beyond).eq_or_lt with eqn|later
      · subst n;exact first.not_ge low
      · exact first.not_ge ((angular_threshold_strict_order hw (Nat.zero_lt_succ N) later).le.trans low)
    · intro le
      cases n with
      | zero => exact (Nat.lt_irrefl _ hn).elim
      | succ j => exact le_of_not_gt (Nat.find_min miss (Nat.lt_of_succ_le le))
  refine ⟨N,classify,?_⟩
  intro L hL
  apply le_antisymm
  · by_contra! h
    exact (Nat.not_succ_le_self N) ((classify _ (Nat.zero_lt_succ N)).mp ((hL _ (Nat.zero_lt_succ N)).mpr h))
  · by_contra! h
    exact (Nat.not_succ_le_self L) ((hL _ (Nat.zero_lt_succ L)).mp ((classify _ (Nat.zero_lt_succ L)).mpr h))
theorem angular_first_threshold_cutoff {w b : ℝ} (hw : 0<w) :
    (¬ ∃ n : ℕ, 0<n ∧ angularThreshold n w≤b) ↔ b<angularThreshold 1 w := by
  constructor
  · intro absent
    exact lt_of_not_ge (fun h => absent ⟨1,Nat.zero_lt_one,h⟩)
  · rintro below ⟨n,hn,source⟩
    have low := source
    rcases (Nat.succ_le_of_lt hn).eq_or_lt with eqn|later
    · subst n;exact below.not_ge low
    · exact below.not_ge ((angular_threshold_strict_order hw Nat.zero_lt_one later).le.trans low)

/-- Transfer a threshold segment through a pointwise realization criterion. -/
theorem period_segment_of_criterion {w b : ℝ} (hw : 0<w) (ext : b<w) {P : ℕ → Prop}
    (criterion : ∀ n : ℕ, 0<n → (P n ↔ angularThreshold n w≤b)) :
    ∃! N : ℕ, ∀ n : ℕ, 0<n → (P n ↔ n≤N) := by
  obtain ⟨N,segment,uniq⟩ := angular_threshold_segment hw ext
  refine ⟨N,fun n hn => (criterion n hn).trans (segment n hn),?_⟩
  intro L hL
  exact uniq L (fun n hn => (criterion n hn).symm.trans (hL n hn))
end JacobiConcrete.HalfTurn
