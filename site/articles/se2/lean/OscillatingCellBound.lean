import SE2Conjugate.Construction
import SE2Conjugate.HalfTurnSpectrum

noncomputable section
namespace JacobiFull
open Real Set
variable (J : JacobiFull)

def oscillatingF2 (p : ℝ) := J.k^2*J.c p*J.s p+J.d p*J.toJacobiData.q p

/-- The oscillating chart quotient is the complement of the rotating
Gamma primitive. Its derivative is a square. -/
theorem oscillating_quotient_rate (p : ℝ) :
    HasDerivAt (fun x => J.oscillatingF2 x / J.d x) ((J.k*J.c p/J.d p)^2) p := by
  have eq : (fun x => J.oscillatingF2 x / J.d x) = fun x => x-J.toJacobiData.Γ x := by
    funext x
    unfold oscillatingF2 JacobiData.Γ JacobiData.q
    field_simp [ (J.d_pos x).ne' ]; ring
  rw [eq]
  apply ((hasDerivAt_id' p).sub (J.toJacobiData.hasDerivAt_Γ p (J.d_pos p).ne')).congr_deriv
  field_simp [(J.d_pos p).ne']
  linear_combination J.sd p - J.k^2*J.sc p

theorem oscillating_f2_positive {p : ℝ} (hp : 0 < p) : 0 < J.oscillatingF2 p := by
  let f := fun x => J.oscillatingF2 x / J.d x
  have mono : Monotone f := monotone_of_deriv_nonneg (fun x => (J.oscillating_quotient_rate x).differentiableAt)
    (fun x => (J.oscillating_quotient_rate x).deriv ▸ sq_nonneg _)
  have strict : StrictMonoOn f (Icc 0 J.K) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun x _ => (J.oscillating_quotient_rate x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    exact (J.oscillating_quotient_rate x).deriv ▸ sq_pos_of_pos (div_pos (mul_pos J.k_pos (J.c_pos_first ⟨hx.1.le,hx.2⟩)) (J.d_pos x))
  have small := strict (left_mem_Icc.mpr J.K_pos.le) (show min p J.K ∈ Icc 0 J.K from
    ⟨le_min hp.le J.K_pos.le,min_le_right ..⟩) (lt_min hp J.K_pos)
  have pos := small.trans_le (mono (min_le_left p J.K))
  have zero : f 0=0 := by simp [f,oscillatingF2,JacobiData.q,J.s0,J.eps0]
  rw [zero] at pos
  exact (div_pos_iff_of_pos_right (J.d_pos p)).mp pos

/-- The two endpoint coordinates bound the drift on each positive winding cell.
The natural index j is one below the paper's positive cell label n. -/
theorem oscillating_cell_drift_bound (j : ℕ) {p U V η σ : ℝ}
    (lower : (2*(j:ℝ)+1)*J.K ≤ p) (sign : σ^2=1) (cn : J.c p≠0)
    (x : U*(J.k*J.c p)=J.toJacobiData.q p*cos η)
    (y : V*(J.k*J.c p)= -σ*J.oscillatingF2 p*sin η) :
    (2*(j:ℝ)+1)*(J.K-J.E)/J.k ≤ max 2 (sqrt (U^2+4*V^2)) := by
  let q := J.toJacobiData.q p
  let c := J.c p
  have kp := J.k_pos
  have k1 := J.k_lt_one
  have early := J.toJacobiInit.q_monotone lower
  change (2*(j:ℝ)+1)*J.K-J.eps _ ≤ q at early
  rw [J.toJacobiPeriodic.eps_odd j] at early
  apply le_trans ((div_le_div_iff_of_pos_right kp).mpr (by linarith : (2*(j:ℝ)+1)*(J.K-J.E)≤q))
  by_cases small : q ≤ 2*J.k^2
  · apply le_trans _ (le_max_left ..)
    apply (div_le_iff₀ kp).mpr
    nlinarith [mul_pos kp (sub_pos.mpr k1)]
  apply le_trans _ (le_max_right ..)
  have large : 2*J.k^2<q := lt_of_not_ge small
  have qp : 0<q := by nlinarith [sq_nonneg J.k]
  have cd : |c| ≤ J.d p := by
    apply (sq_le_sq₀ (abs_nonneg _) (J.d_pos p).le).mp
    rw [sq_abs,J.sd]; dsimp [c]
    nlinarith [J.sc p,mul_nonneg (show 0≤1-J.k^2 by nlinarith [kp,k1]) (sq_nonneg (J.s p))]
  have cs : -(abs c) ≤ c*J.s p := by
    have sn : |J.s p|≤1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs]; nlinarith [J.sc p,sq_nonneg (J.c p)])
    exact (neg_le.mpr (by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left sn (abs_nonneg c))).trans (neg_abs_le _)
  have fbound : (abs c)*q ≤ 2*J.oscillatingF2 p := by
    change (abs c)*q ≤ 2*(J.k^2*c*J.s p+J.d p*q)
    nlinarith [mul_le_mul_of_nonneg_left cs (sq_nonneg J.k),mul_le_mul_of_nonneg_right cd qp.le,
      mul_nonneg (abs_nonneg c) (sub_nonneg.mpr large.le)]
  have fpos : 0≤J.oscillatingF2 p := by nlinarith [mul_nonneg (abs_nonneg c) qp.le]
  have sqbound := (sq_le_sq₀ (mul_nonneg (abs_nonneg c) qp.le) (by linarith)).mpr fbound
  rw [mul_pow,sq_abs] at sqbound
  have vx := congrArg (fun z : ℝ => z^2) x
  have vy := congrArg (fun z : ℝ => z^2) y
  simp only [mul_pow,neg_sq,sign,one_mul] at vx vy
  change U^2*(J.k^2*c^2)=q^2*cos η^2 at vx
  change V^2*(J.k^2*c^2)=J.oscillatingF2 p^2*sin η^2 at vy
  have strip : c^2*q^2 ≤ c^2*(J.k^2*(U^2+4*V^2)) := by
    nlinarith only [mul_le_mul_of_nonneg_right sqbound (sq_nonneg (sin η)),
      congrArg (fun t : ℝ => c^2*q^2*t) (sin_sq_add_cos_sq η),
      congrArg (fun t : ℝ => c^2*t) vx,vy,
      mul_nonneg (sq_nonneg U) (mul_nonneg (sq_nonneg J.k) (mul_nonneg (sq_nonneg c)
        (show 0≤1-c^2 by dsimp [c]; nlinarith [J.sc p,sq_nonneg (J.s p)])))]
  have bound := le_of_mul_le_mul_left strip (sq_pos_of_ne_zero cn)
  apply (le_sqrt (div_nonneg qp.le kp.le) (by positivity)).mpr
  rw [div_pow,div_le_iff₀ (sq_pos_of_pos kp)]
  nlinarith only [bound]

end JacobiFull

namespace JacobiConcrete
open Set Real

/-- At fixed spatial target a single modulus cutoff works for every
positive oscillating winding cell. It is the inverse half-turn drift at Q. -/
theorem oscillating_modulus_cap (U V : ℝ) :
    ∃ b ∈ Ioo (0:ℝ) 1, HalfTurn.H b = max 2 (sqrt (U^2+4*V^2)) ∧
      ∀ (k : ℝ) (hk : k ∈ Ioo (0:ℝ) 1) (j : ℕ) (p η σ : ℝ),
        let J := full k hk.1 hk.2
        (2*(j:ℝ)+1)*J.K ≤ p → σ^2=1 → J.c p≠0 →
        U*(k*J.c p)=J.toJacobiData.q p*cos η →
        V*(k*J.c p)= -σ*J.oscillatingF2 p*sin η → k≤b := by
  let Q : ℝ := max 2 (sqrt (U^2+4*V^2))
  obtain ⟨b,hb,eq⟩ := HalfTurn.radius_bijection.surjOn (show Q∈Ioi 0 from lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left ..))
  refine ⟨b,hb,eq,?_⟩
  intro k hk j p η σ J lower sign cn x y
  have bound := J.oscillating_cell_drift_bound j lower sign cn x y
  have base : HalfTurn.H k ≤ Q := by
    have e : J.E = HalfTurn.E k := full_E ..
    have a : J.K = K k := full_K ..
    rw [HalfTurn.H,←e,←a]
    apply le_trans ((div_le_div_iff_of_pos_right hk.1).mpr ?_) bound
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sub_nonneg.mpr J.E_lt_K.le)]
  exact (HalfTurn.radius_strictMono.le_iff_le hk hb).mp (base.trans_eq eq.symm)

end JacobiConcrete
