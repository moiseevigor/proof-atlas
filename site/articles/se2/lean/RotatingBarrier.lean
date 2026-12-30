import SE2Conjugate.DisplacementBounds
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace JacobiCore
open Real Set Filter Topology
open scoped Topology

private theorem deficit_deriv {x : ℝ} (h : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun r => artanh r-r) (x^2/(1-x^2)) x := by
  have a : 0<1+x := by linarith [h.1]
  have b : 0<1-x := by linarith [h.2]
  have d := ((((hasDerivAt_id' x).const_add 1).log a.ne').sub
    (((hasDerivAt_id' x).const_sub 1).log b.ne')).const_mul (1/2:ℝ)
  have f := (d.sub (hasDerivAt_id' x)).congr_of_eventuallyEq (f₁ := fun t => artanh t-t) (by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with t ht
    rw [artanh_eq_half_log (Ioo_subset_Icc_self ht),Real.log_div (by linarith [ht.1]) (by linarith [ht.2])]
    rfl)
  apply f.congr_deriv
  have ab : 1-x^2=(1+x)*(1-x) := by ring
  rw [ab]; field_simp [a.ne',b.ne']; ring

/-- Each signed primitive has slope bounded above by k times the longitudinal
slope. The sign is fixed throughout differentiation. -/
theorem signed_barrier_monotone (J : JacobiCore) (σ : ℝ) (hs : σ^2=1) :
    Monotone (fun p => J.k*J.toJacobiFull.toJacobiData.q p -
      (artanh (σ*J.k*J.s p)-σ*J.k*J.s p)) := by
  let F := J.toJacobiFull.toJacobiData
  have deriv (p : ℝ) :
      HasDerivAt (fun p => J.k*F.q p-(artanh (σ*J.k*J.s p)-σ*J.k*J.s p))
        (J.k*(J.k^2*J.s p^2)*(1-σ*J.c p/J.d p)) p := by
    have sa : |σ|=1 := (sq_eq_one_iff.mp hs).elim (fun h => by simp [h]) (fun h => by simp [h])
    have ax : |σ*J.k*J.s p|<1 := by
      rw [abs_mul,abs_mul,sa,one_mul,abs_of_pos J.k_pos]
      exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left (J.abs_s_le_one p) J.k_pos.le) J.k_lt_one
    have e := (deficit_deriv (abs_lt.mp ax)).comp p ((J.hs p).const_mul (σ*J.k))
    apply (((F.hasDerivAt_q p).const_mul J.k).sub e).congr_deriv
    have den : 1-(σ*J.k*J.s p)^2=J.d p^2 := by rw [mul_pow,mul_pow,hs,one_mul,J.sd]
    rw [den,mul_pow,mul_pow,hs,one_mul]
    change J.k*(J.k^2*J.s p^2) - _ = _
    field_simp [(J.d_pos p).ne']
  apply monotone_of_deriv_nonneg (fun p => (deriv p).differentiableAt)
  intro p
  rw [(deriv p).deriv]
  have cd : (σ*J.c p)^2 ≤ J.d p^2 := by
    rw [mul_pow,hs,one_mul,J.sd]
    nlinarith only [J.sc p,mul_nonneg (sub_nonneg.mpr (le_of_lt (show J.k^2<1 by nlinarith [J.k_pos,J.k_lt_one,mul_pos J.k_pos (sub_pos.mpr J.k_lt_one)]))) (sq_nonneg (J.s p))]
  have ratio := (div_le_one (J.d_pos p)).mpr ((abs_le.mp (abs_le_of_sq_le_sq cd (J.d_pos p).le)).2)
  exact mul_nonneg (mul_nonneg J.k_pos.le (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sub_nonneg.mpr ratio)

theorem all_period_barrier_deficit (J : JacobiCore) {p : ℝ} (hp : 0<p) :
    let r := J.k*|J.s p|
    let q := J.toJacobiFull.toJacobiData.q p
    artanh r-r ≤ J.k*q ∧ J.k*q < q := by
  intro r q
  have pos : 0<q := J.toJacobiFull.toJacobiInit.q_pos hp
  refine ⟨?_,by simpa using mul_lt_mul_of_pos_right J.k_lt_one pos⟩
  have comp (σ : ℝ) (hs : σ^2=1) := J.signed_barrier_monotone σ hs hp.le
  by_cases s : 0≤J.s p
  · have h := comp 1 (by norm_num)
    simpa [r,q,abs_of_nonneg s,J.s0,J.toJacobiFull.toJacobiInit.q_zero,sub_nonneg] using h
  · have h := comp (-1) (by norm_num)
    simpa [r,q,abs_of_neg (lt_of_not_ge s),J.s0,J.toJacobiFull.toJacobiInit.q_zero,sub_nonneg] using h
end JacobiCore
