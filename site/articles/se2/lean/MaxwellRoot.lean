import SE2Conjugate.Construction

noncomputable section

namespace JacobiPeriodic

/-- At the Maxwell root the numerator inherits the quotient slope times cn. -/
theorem maxwell_root_derivative (J : JacobiPeriodic) (n : ℕ) :
    let p := J.pM n
    deriv J.toJacobiData.f1 p = -(J.d p ^ 2) / J.c p := by
  intro p
  obtain ⟨hp,hzero⟩ := J.pM_spec n
  have hc : J.c p ≠ 0 := J.c_ne_on_I n ⟨hp.1,by nlinarith [hp.2,J.K_pos]⟩
  have dq := J.toJacobiData.hasDerivAt_f1_div_c p hc
  have df := J.toJacobiData.hasDerivAt_f1 p
  have eq := dq.unique (df.div (J.hc p) hc)
  change J.toJacobiData.f1 p=0 at hzero
  rw [hzero,zero_mul,sub_zero] at eq
  rw [df.deriv]
  field_simp [hc] at eq ⊢
  nlinarith [eq]

end JacobiPeriodic

namespace JacobiConcrete

/-- The selected positive root in each open half-cell is unique and simple. -/
theorem simple_maxwell_root (k : ℝ) (hk₀ : 0<k) (hk₁ : k<1) (n : ℕ) :
    let J := (full k hk₀ hk₁).toJacobiPeriodic
    let I := Set.Ioo ((2*n+1)*J.K) ((2*n+2)*J.K)
    ∃ p ∈ I, J.toJacobiData.f1 p=0 ∧ deriv J.toJacobiData.f1 p ≠ 0 ∧
      ∀ q ∈ I, J.toJacobiData.f1 q=0 → q=p := by
  intro J I
  obtain ⟨hp,hz⟩ := J.pM_spec n
  have hc := J.c_ne_on_I n ⟨hp.1,by nlinarith [hp.2,J.K_pos]⟩
  exact ⟨_,hp,hz,by rw [J.maxwell_root_derivative]; exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (J.d_pos _).ne')) hc,
    fun _ hq eq => J.pM_unique n hq eq⟩

/-- The actual period is the integer part of p/(2K).  The complementary
half-period contributes no additional positive roots. -/
theorem maxwell_period_iff (k : ℝ) (hk₀ : 0<k) (hk₁ : k<1) (p : ℝ) (hp : 0<p) :
    let F := full k hk₀ hk₁
    let J := F.toJacobiPeriodic
    let n := ⌊p/(2*J.K)⌋₊
    J.toJacobiData.f1 p=0 ↔ p=J.pM n := by
  intro F J n
  have Kpos := J.K_pos
  have denom : 0<2*J.K := by positivity
  have lower := (le_div_iff₀ denom).mp (Nat.floor_le (div_nonneg hp.le denom.le))
  have upper := (div_lt_iff₀ denom).mp (Nat.lt_floor_add_one (p/(2*J.K)))
  change (n:ℝ)*(2*J.K)≤p at lower
  change p<((n:ℝ)+1)*(2*J.K) at upper
  constructor
  · intro hz
    apply J.pM_unique n _ hz
    refine ⟨?_,by nlinarith⟩
    by_contra! h
    rcases lt_or_eq_of_le h with lt | eq
    · cases e : n with
      | zero =>
        rw [e] at lt
        have first := (J.pM_spec 0).1.1
        have neg := F.f1_neg_first (p := p) ⟨hp,by
          change p<J.pM 0
          norm_num at lt first
          linarith⟩
        exact neg.ne hz
      | succ j =>
        rw [e] at lt lower
        push_cast at lt lower
        exact J.f1_ne_zero_after j ⟨by nlinarith,by nlinarith⟩ hz
    · rw [eq,J.f1_odd n] at hz
      exact (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) J.k'_pos.ne')) hz
  · intro eq; exact (congrArg J.toJacobiData.f1 eq).trans (J.pM_spec n).2

end JacobiConcrete
