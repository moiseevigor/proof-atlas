import SE2Conjugate.ArticleBridges

namespace AtlasCrossing

-- On [0,1/2], u(p) = √(2p). Compare squares to see strict expansion.
lemma expands {p q : ℝ} (hp : 0 ≤ p) (h : p < q) (hq : q ≤ 1/2) :
    Real.sqrt (2*p) - p < Real.sqrt (2*q) - q := by
  have pq : Real.sqrt (2*p) < Real.sqrt (2*q) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have bound : Real.sqrt (2*q) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have prod := mul_pos (sub_pos.mpr pq)
    (show 0 < 2 - (Real.sqrt (2*q) + Real.sqrt (2*p)) by linarith)
  nlinarith [Real.sq_sqrt (show 0 ≤ 2*p by positivity),
             Real.sq_sqrt (show 0 ≤ 2*q by linarith)]

noncomputable def branch : CrossingData where
  K := 1
  K_pos := by norm_num
  lo := 0
  hi := 1/2
  lo_lt_hi := by norm_num
  u p := Real.sqrt (2*p)
  u_cont := by fun_prop
  u_lo := by norm_num
  u_hi := by norm_num
  plus_mono := fun _ hp _ hq h => expands hp.1 h hq.2
  minus_anti := by
    intro p hp q hq h
    change -Real.sqrt (2*q) - q < -Real.sqrt (2*p) - p
    linarith [expands hp.1 h hq.2]

theorem one_meeting (ψ : ℝ) :
    ∃! p, p ∈ Set.Icc (0:ℝ) (1/2) ∧
      Real.sqrt (2*p) = ‖((ψ + p : ℝ) : AddCircle (2 * (1:ℝ)))‖ :=
  SE2Article.circle_crossing branch ψ

noncomputable def weak (p : ℝ) := p + max 0 (2*p - 1/2)

-- Keep the endpoints, continuity, weak expansion and opposite-branch condition.
-- At phase zero the comparison f(p)=p agrees on the whole initial quarter.
theorem weak_meetings :
    Continuous weak ∧ weak 0 = 0 ∧ weak (1/2) = 1 ∧
    Monotone (fun p => weak p - p) ∧ StrictAnti (fun p => -weak p - p) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 1/2 → (weak p = p ↔ p ≤ 1/4) := by
  have inc : Monotone (fun p : ℝ => max 0 (2*p - 1/2)) := by
    intro p q h
    exact max_le_max le_rfl (by linarith)
  unfold weak
  refine ⟨by fun_prop, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro p q h
    simpa using inc h
  · intro p q h
    dsimp
    have := inc h.le
    dsimp at this
    linarith
  · intro p _ _
    constructor
    · intro he
      linarith [le_max_right (0:ℝ) (2*p - 1/2)]
    · intro h
      rw [max_eq_left (by linarith : 2*p - 1/2 ≤ 0), add_zero]

theorem interval_of_meetings (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1/2) :
    weak p = ‖((0 + p : ℝ) : AddCircle (2 * (1:ℝ)))‖ ↔ p ≤ 1/4 := by
  have hn := (AddCircle.norm_coe_eq_abs_iff (p := 2 * (1:ℝ)) (x := p) (by norm_num)).mpr
    (by rw [abs_of_nonneg hp, abs_of_pos (by norm_num : (0:ℝ) < 2*1)]; linarith)
  rw [zero_add, hn, abs_of_nonneg hp]
  exact weak_meetings.2.2.2.2.2 p hp hq

#print axioms interval_of_meetings
#print axioms one_meeting
#print axioms weak_meetings
end AtlasCrossing
