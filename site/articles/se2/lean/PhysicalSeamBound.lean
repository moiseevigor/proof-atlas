import SE2Conjugate.SeamPeriodSets
import SE2Conjugate.SeamReflection

noncomputable section
namespace JacobiConcrete
open Real Set

/-- The ceiling estimate for the actual signed positive-time rotating fiber. -/
theorem physical_seam_ceiling {α R : ℝ} (ha : α∈Ioo 0 (π/2)) (hr : 0<R) :
    (signedRayFiber α R).encard ≤ ((2*⌈2*R/Floquet.length (sin α)⌉₊-1 : ℕ) : ℕ∞) := by
  classical
  let s := sin α
  have sp : 0<s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have sl : s<1 := (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1,pi_pos]) le_rfl ha.2).trans_eq sin_pi_div_two
  let L := Floquet.length s
  have lp : 0<L := by
    have h := (full s sp sl).E_lt_K
    rw [full_E,full_K] at h
    exact mul_pos (by norm_num) (sub_pos.mpr h)
  let C := ⌈2*R/L⌉₊
  let B := {n : ℕ | 0<n ∧ Seam.threshold n s<R}
  let E := {n : ℕ | 0<n ∧ Seam.threshold n s=R}
  let M := {n : ℕ | maxwellTransitionRadius n α<R}
  let base : ℕ := if 2*(artanh s-s)<R then 1 else 0
  have q : 0≤artanh s-s := by
    rw [← Seam.short_at_one sp sl]
    exact intervalIntegral.integral_nonneg sp.le (fun x _ => by unfold Seam.shortDensity; positivity)
  have low (n : ℕ) (hn : 0<n) : (n:ℝ)*L < Seam.threshold n s := by
    obtain ⟨c,hc,minc,eq⟩ := Seam.threshold_attained sp sl hn
    have H := (Seam.minimum_bounds sp sl hn hc minc).1
    rw [eq]; dsimp [L]; linarith only [H,q]
  have bound := threshold_seam_ceiling hr lp low (fun n => maxwell_transition_lower n ha)
    base (by dsimp [base]; split <;> decide)
  have cnt : (signedRayFiber α R).encard = ((base+2*B.ncard+E.ncard+2*M.ncard : ℕ) : ℕ∞) := by
    rw [signed_ray_count ha hr]
    dsimp [base,B,E,M,s]; split_ifs <;> push_cast <;> rfl
  rw [cnt]
  exact_mod_cast bound

/-- Both radius signs and both strict half-heading signs obey the same bound. -/
theorem signed_seam_ceiling {α R : ℝ} (ha : |α|∈Ioo 0 (π/2)) (hr : R≠0) :
    (signedRayFiber α R).encard ≤ ((2*⌈2*|R|/Floquet.length (sin |α|)⌉₊-1 : ℕ) : ℕ∞) := by
  have bound := physical_seam_ceiling ha (abs_pos.mpr hr)
  have heading : (signedRayFiber |α| R).encard=(signedRayFiber α R).encard := by
    rcases le_or_gt 0 α with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h]; exact (ray_card_symmetries α R).1
  have radius : (signedRayFiber |α| |R|).encard=(signedRayFiber |α| R).encard := by
    rcases le_or_gt 0 R with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h]; exact (ray_card_symmetries |α| R).2
  rwa [radius,heading] at bound
/-- A single finite bound for every continuous compact family contained in
the signed target seam, including either sign of half-heading and radius. -/
theorem compact_seam_ceiling {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {a r : P → ℝ} (ca : Continuous a) (cr : Continuous r)
    (strict : ∀ p, |a p|∈Ioo 0 (π/2)) (nonzero : ∀ p, r p≠0) :
    ∃ B : ℕ, ∀ p, (signedRayFiber (a p) (r p)).encard ≤ B := by
  cases isEmpty_or_nonempty P with
  | inl empty => exact ⟨0,fun p => isEmptyElim p⟩
  | inr inhabited =>
    let ratio := fun p => 2*|r p|/Floquet.length (sin |a p|)
    have cont : Continuous ratio := by
      apply continuous_iff_continuousAt.mpr
      intro p
      have h := strict p
      have sp : 0<sin |a p| := sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,pi_pos])
      have sl : sin |a p|<1 := (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [h.1,pi_pos]) le_rfl h.2).trans_eq sin_pi_div_two
      have diff : ContinuousAt (fun u => Floquet.length (sin |a u|)) p := (Floquet.length_derivative ⟨sp,sl⟩).1.continuousAt.comp (f := fun u => sin |a u|) (continuous_sin.comp ca.abs).continuousAt
      have pos := (full _ sp sl).E_lt_K
      rw [full_E,full_K] at pos
      have lp : 0<Floquet.length (sin |a p|) := mul_pos (by norm_num) (sub_pos.mpr pos)
      exact (continuousAt_const.mul cr.abs.continuousAt).div diff lp.ne'
    obtain ⟨p,_,top⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cont.continuousOn
    refine ⟨2*⌈ratio p⌉₊-1,fun u => (signed_seam_ceiling (strict u) (nonzero u)).trans ?_⟩
    have le : ⌈ratio u⌉₊ ≤ ⌈ratio p⌉₊ := Nat.ceil_mono (top (mem_univ u))
    have cap : 2*⌈ratio u⌉₊-1 ≤ 2*⌈ratio p⌉₊-1 := by omega
    exact_mod_cast cap
end JacobiConcrete
