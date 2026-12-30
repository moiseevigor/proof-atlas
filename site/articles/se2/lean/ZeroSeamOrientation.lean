import SE2Conjugate.ZeroSeamSource

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

/-- A positive half-time in cell zero forces the orientation opposite to W. -/
theorem zero_seam_orientation {V W σ k τ p : ℝ} (hk : k∈Ioo (0:ℝ) 1) (sg : σ^2=1)
    (hp : 0<p) (small : p<K k)
    (hit : oscillatingChart (core k hk.1 hk.2) σ (τ-p) p=(0,V,W)) : σ*W<0 := by
  have signed : σ*(σ*W)=W := by linear_combination W*sg
  rw [←signed] at hit
  have band : |p-2*(0:ℕ)*(core k hk.1 hk.2).K|<(core k hk.1 hk.2).K := by
    simp only [Nat.cast_zero,mul_zero,zero_mul,sub_zero,abs_of_pos hp]
    exact small
  have recoverTime : p=firstIntegral k ((0:ℕ)*π-arctan (σ*W/sqrt (1-k^2))) := (oscillating_signed_recover hk sg 0 hp band hit).1
  simp only [Nat.cast_zero,zero_mul,zero_sub] at recoverTime
  have integral : firstIntegral k 0 < firstIntegral k (-arctan (σ*W/sqrt (1-k^2))) := by
    rw [firstIntegral_zero,←recoverTime];exact hp
  have a := (firstIntegral_strictMono k hk.1 hk.2).lt_iff_lt.mp integral
  by_contra! h
  exact (arctan_lt_zero.mp (neg_pos.mp a)).not_ge (div_nonneg h (sqrt_nonneg _))

def zeroSeamSource (V W : ℝ) (s : ℝ×ℝ×ℝ×ℝ) : Prop :=
  s.1^2=1 ∧ ∃ hk : s.2.1∈Ioo (0:ℝ) 1,
    let J := core s.2.1 hk.1 hk.2
    let τ := s.2.2.1
    let p := s.2.2.2
    τ∈Ico 0 (4*J.K) ∧ 0<p ∧ p<J.K ∧ oscillatingChart J s.1 (τ-p) p=(0,V,W)

theorem zero_seam_complete_chart_count {V W : ℝ} (vne : V≠0) (wne : W≠0) :
    ∃! s, zeroSeamSource V W s := by
  let σ := -(W/|W|)
  have sg : σ^2=1 := by dsimp [σ];rw [neg_sq,div_pow,sq_abs,div_self (pow_ne_zero 2 wne)]
  have sw : σ*W<0 := by
    dsimp [σ]
    rcases lt_or_gt_of_ne wne with h|h
    · rw [abs_of_neg h];field_simp;linarith
    · rw [abs_of_pos h,div_self wne];linarith
  have eq : σ*(σ*W)=W := by linear_combination W*sg
  obtain ⟨z,⟨hk,ph,hp,band,hit⟩,unique⟩ := zero_seam_unique_source sw vne sg
  simp only [Nat.cast_zero,mul_zero,zero_mul,sub_zero,abs_of_pos hp] at band
  rw [eq] at hit
  refine ⟨(σ,z),⟨sg,hk,ph,hp,band,hit⟩,?_⟩
  rintro ⟨s,j,m,t⟩ ⟨ss,hj,ph',ht,small,hit'⟩
  have forced := zero_seam_orientation hj ss ht small hit'
  change s*W<0 at forced
  change s^2=1 at ss
  have same : s=σ := by
    rcases sq_eq_one_iff.mp ss with q|q <;> rcases sq_eq_one_iff.mp sg with r|r <;>
      rw [q] at forced ⊢ <;> rw [r] at sw ⊢ <;> linarith
  subst s
  apply congrArg (Prod.mk σ)
  apply unique
  change 0<t at ht
  refine ⟨hj,ph',ht,?_,?_⟩
  · simp only [Nat.cast_zero,mul_zero,zero_mul,sub_zero,abs_of_pos ht];exact small
  · rw [eq];exact hit'

end JacobiConcrete.Winding
