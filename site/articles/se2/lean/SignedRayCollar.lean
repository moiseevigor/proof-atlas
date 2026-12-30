import SE2Conjugate.RayCollar

noncomputable section
namespace JacobiConcrete
open Set Real

theorem signed_collar_count {α R : ℝ} (ha : |α|∈Ioo 0 (π/2)) (hr : R≠0)
    (upper : |R|<Seam.joinRadius 0 (sin |α|)) :
    (signedRayFiber α R).encard = if 2*(artanh (sin |α|)-sin |α|) < |R| then 1 else 0 := by
  calc
    _ = (signedRayFiber |α| R).encard := by
      rcases le_or_gt 0 α with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, (ray_card_symmetries α R).1]
    _ = (signedRayFiber |α| |R|).encard := by
      rcases le_or_gt 0 R with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, (ray_card_symmetries |α| R).2]
    _ = _ := ray_collar_count ha (abs_pos.mpr hr) upper

private abbrev ZeroPeriodFiber (α R : ℝ) :=
  ∃ x : RaySource, signedRayFiber α R={x} ∧
    ∃ hk : x.2.1∈Ioo (0:ℝ) 1, (core x.2.1 hk.1 hk.2).periodCount x.2.2.2=0

theorem signed_collar_period_zero {α R : ℝ} (ha : |α|∈Ioo 0 (π/2))
    (hr : |R|∈Ioo (2*(artanh (sin |α|)-sin |α|)) (Seam.joinRadius 0 (sin |α|))) :
    ∃ x : RaySource, signedRayFiber α R={x} ∧
      ∃ hk : x.2.1∈Ioo (0:ℝ) 1, (core x.2.1 hk.1 hk.2).periodCount x.2.2.2=0 := by
  obtain ⟨x,eq,period⟩ := ray_collar_period_zero ha hr
  have heading : ZeroPeriodFiber α |R| := by
    rcases le_or_gt 0 α with h|h
    · exact ⟨x,(abs_of_nonneg h) ▸ eq,period⟩
    · refine ⟨reflectPhase x,?_,period⟩
      simpa only [abs_of_neg h,neg_neg,eq,image_singleton] using
        (ray_reflection_image |α| |R|).trans (by rw [eq,image_singleton])
  obtain ⟨y,ey,py⟩ := heading
  rcases le_or_gt 0 R with h|h
  · exact ⟨y,(abs_of_nonneg h) ▸ ey,py⟩
  · refine ⟨flipSign y,?_,py⟩
    simpa only [abs_of_neg h,neg_neg] using
      (ray_negation_image α |R|).trans (by rw [ey,image_singleton])

/-- A compact family of admissible signed half-headings admits one radial
width around the separatrix on which the strict count formula holds. -/
theorem compact_ray_collar {A : Set ℝ} (compact : IsCompact A)
    (admissible : ∀ α∈A, |α|∈Ioo 0 (π/2)) :
    ∃ δ>0, ∀ α∈A, ∀ R : ℝ, R≠0 →
      abs (|R| - 2*(artanh (sin |α|)-sin |α|)) < δ →
      (signedRayFiber α R).encard = if 2*(artanh (sin |α|)-sin |α|) < |R| then 1 else 0 := by
  rcases A.eq_empty_or_nonempty with rfl|ne
  · exact ⟨1,zero_lt_one,by simp⟩
  let s := fun α : ℝ => sin |α|
  let gap := fun α => Seam.joinRadius 0 (s α) - 2*(artanh (s α)-s α)
  have cont : ContinuousOn gap A := by
    intro α hα
    have h := admissible α hα
    have hs : s α∈Ioo (0:ℝ) 1 :=
      ⟨sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,pi_pos]),
       (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [h.1,pi_pos]) le_rfl h.2).trans_eq sin_pi_div_two⟩
    have cs : ContinuousAt s α := continuous_sin.continuousAt.comp continuous_abs.continuousAt
    have den : 0 < 1-s α := sub_pos.mpr hs.2
    have rat := div_pos (show 0<1+s α by linarith [hs.1]) den
    have ca : ContinuousAt (fun x => artanh (s x)) α :=
      ((((continuousAt_const.add cs).div (continuousAt_const.sub cs) den.ne').sqrt).log (sqrt_pos.mpr rat).ne')
    exact ((continuousAt_const.mul ((Floquet.length_derivative hs).1.continuousAt.comp cs)).sub
      (continuousAt_const.mul (ca.sub cs))).continuousWithinAt
  obtain ⟨b,hb,low⟩ := compact.exists_isMinOn ne cont
  obtain ⟨_,_,lower,upper⟩ := regular_base_radius_exists (admissible b hb)
  refine ⟨gap b,sub_pos.mpr (lower.trans upper),?_⟩
  intro α hα R nz close
  apply signed_collar_count (admissible α hα) nz
  have bound := (le_abs_self _).trans_lt close
  have minGap := low hα
  change gap b ≤ gap α at minGap
  change |R| - 2*(artanh (s α)-s α) < _ at bound
  change _ ≤ Seam.joinRadius 0 (s α) - 2*(artanh (s α)-s α) at minGap
  linarith [bound.trans_le minGap]

end JacobiConcrete
