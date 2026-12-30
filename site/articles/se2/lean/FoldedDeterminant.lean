import SE2Conjugate.ArticleBridges
import SE2Conjugate.PhaseDistribution

/-! The two signed phase lifts agree with one folded ordinate on a closed bracket. -/
namespace SE2Article

theorem fold_iff_lifts {K t v : ℝ} (hK : 0 < K) (hv : v ∈ Set.Icc 0 K) :
    v = ‖(t : AddCircle (2*K))‖ ↔ ∃ n : ℤ, t = v + 2*K*n ∨ t = -v + 2*K*n := by
  constructor
  · rw [AddCircle.norm_eq]
    intro h
    let n := round ((2*K)⁻¹*t)
    change v = |t - (n : ℝ)*(2*K)| at h
    refine ⟨n, ?_⟩
    rcases le_total 0 (t - (n : ℝ)*(2*K)) with hs | hs
    · rw [abs_of_nonneg hs] at h
      exact Or.inl (by linarith [mul_comm (n : ℝ) (2*K)])
    · rw [abs_of_nonpos hs] at h
      exact Or.inr (by linarith [mul_comm (n : ℝ) (2*K)])
  · rintro ⟨n, h⟩
    have hz : ((2*K*n : ℝ) : AddCircle (2*K)) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨n, by rw [zsmul_eq_mul, mul_comm]⟩
    have hn : ‖(v : AddCircle (2*K))‖ = v := by
      rw [(AddCircle.norm_coe_eq_abs_iff _ (by positivity)).mpr, abs_of_nonneg hv.1]
      rw [abs_of_nonneg hv.1, abs_of_pos (by positivity : 0 < 2*K)]
      linarith [hv.2]
    rcases h with rfl | rfl <;> simp [AddCircle.coe_add, AddCircle.coe_neg, hz, hn]

end SE2Article

namespace SBracket
variable (B : SBracket)

/-- Both orientations, including both closed endpoints. -/
theorem J2_zero_iff_fold {p : ℝ} (hp : p ∈ Set.Icc B.p0 B.p1) (ψ : ℝ) :
    B.J2 (ψ+p) p = 0 ↔
      B.uu p = ‖((ψ-B.phaseOrigin+p : ℝ) : AddCircle (2*B.K))‖ := by
  have hm := B.psiP_strictMono.monotoneOn
  have h₀ := hm B.Icc_mem_p0 hp hp.1
  have h₁ := hm hp B.Icc_mem_p1 hp.2
  simp only [B.uu_p0, B.uu_p1] at h₀ h₁
  have hr : B.uu p ∈ Set.Icc 0 B.K := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  rw [SE2Article.fold_iff_lifts B.K_pos hr, B.J2_eq_zero_iff hp,
    ← B.Finv_spec (B.r p) (B.r_mem_Icc hp), B.sn_sq_eq_iff]
  change (∃ n : ℤ, ψ+p = B.u p + 2*B.K*n ∨ ψ+p = -B.u p + 2*B.K*n) ↔ _
  unfold phaseOrigin
  rcases B.hε with h | h
  · simp [uu, h]
  · have hu : B.u p = B.K - B.uu p := by simp [uu,h]; ring
    rw [hu]
    simp only [h]
    constructor
    · rintro ⟨n,hp'|hp'⟩
      · exact ⟨n,Or.inr (by linarith)⟩
      · exact ⟨n-1,Or.inl (by push_cast; linarith)⟩
    · rintro ⟨n,hp'|hp'⟩
      · exact ⟨n+1,Or.inr (by push_cast; linarith)⟩
      · exact ⟨n,Or.inl (by linarith)⟩

theorem exact_time_via_fold (ψ : ℝ) :
    ∃! p, p ∈ Set.Icc B.p0 B.p1 ∧ B.J2 (ψ+p) p = 0 := by
  obtain ⟨p, ⟨hp,he⟩, huniq⟩ := SE2Article.circle_crossing B.phaseCrossing (ψ-B.phaseOrigin)
  exact ⟨p, ⟨hp,(B.J2_zero_iff_fold hp ψ).2 he⟩,
    fun q hq => huniq q ⟨hq.1,(B.J2_zero_iff_fold hq.1 ψ).1 hq.2⟩⟩

end SBracket
