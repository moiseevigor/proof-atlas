import SE2Conjugate.AngularInteriorContinuous
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- A closed box with strict margins in the three boundary directions
contains only admissible points, including on its own boundary. -/
theorem angular_compact_box {w c M a δ : ℝ} (n : ℕ) (hw : 0<w)
    (top : M<1) (right : a<π/2) (pos : 0<δ)
    (trap : ∀ p ∈ angularDomain w, angularSlope n (sqrt p.1) p.2 w≤c →
      p.1≤M ∧ p.2≤a ∧ w^2/(1+w^2)+δ≤p.1*sin p.2^2) :
    IsCompact {p ∈ angularDomain w | angularSlope n (sqrt p.1) p.2 w≤c} := by
  let h := w^2/(1+w^2)
  let f := fun p : ℝ × ℝ => angularSlope n (sqrt p.1) p.2 w
  let box := (Icc (h+δ) M ×ˢ Icc (0:ℝ) a) ∩ {p : ℝ × ℝ | h+δ≤p.1*sin p.2^2}
  have closed : IsClosed {p : ℝ × ℝ | h+δ≤p.1*sin p.2^2} :=
    isClosed_le continuous_const (continuous_fst.mul ((continuous_sin.comp continuous_snd).pow 2))
  have compact : IsCompact box := (isCompact_Icc.prod isCompact_Icc).inter_right closed
  have inside : box ⊆ angularDomain w := by
    intro p hp
    obtain ⟨⟨⟨ml,mu⟩,⟨al,au⟩⟩,sl⟩ := hp
    have low : h<p.1 := by linarith
    have hp0 : 0<h := div_pos (sq_pos_of_pos hw) (by positivity)
    have mp := hp0.trans low
    have aq := au.trans_lt right
    have ss : 0≤sin p.2 := sin_nonneg_of_nonneg_of_le_pi al (by linarith [pi_pos])
    have sq : h/p.1 < sin p.2^2 := (div_lt_iff₀ mp).mpr (by change h+δ≤p.1*sin p.2^2 at sl; nlinarith only [sl,pos])
    have sp : 0<sin p.2 := lt_of_le_of_ne ss (fun hz => by rw [←hz] at sq; nlinarith [div_pos hp0 mp])
    have angle := (arcsin_lt_iff_lt_sin' (show p.2 ∈ Ioc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],aq.le⟩)).mpr
      ((sqrt_lt' sp).mpr sq)
    exact ⟨low,mu.trans_lt top,angle,aq⟩
  have same : {p ∈ angularDomain w | f p≤c}=box ∩ f ⁻¹' Iic c := by
    ext p
    constructor
    · rintro ⟨hp,sub⟩
      obtain ⟨m,a',sl⟩ := trap p hp sub
      obtain ⟨_,ha,_⟩ := angular_domain_bounds hw hp
      have mp := (div_pos (sq_pos_of_pos hw) (by positivity : 0<1+w^2)).trans (show h<p.1 from hp.1)
      exact ⟨⟨⟨⟨sl.trans (mul_le_of_le_one_right mp.le (sin_sq_le_one _)),m⟩,ha.1.le,a'⟩,sl⟩,sub⟩
    · rintro ⟨hp,sub⟩;exact ⟨inside hp,sub⟩
  change IsCompact {p ∈ angularDomain w | f p≤c}
  rw [same]
  exact compact.of_isClosed_subset (((angular_interior_continuous n hw).mono inside).preimage_isClosed_of_isClosed compact.isClosed isClosed_Iic) inter_subset_left
end JacobiConcrete.HalfTurn
