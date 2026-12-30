import SE2Conjugate.AngularSublevelDrift
import SE2Conjugate.AngularQuarterElementary
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

/-- After an upper modulus cutoff, the slope ceiling forces a uniform
positive distance in the coordinate z from the vanishing denominator. -/
theorem angular_sublevel_edge {w c M : ℝ} (hw : 0<w) (hc : 0<c) (cw : c<w) (top : M<1) :
    ∃ e : ℝ, 0<e ∧ ∀ {n : ℕ}, 0<n → ∀ p ∈ angularDomain w, p.1≤M →
      angularSlope n (sqrt p.1) p.2 w≤c →
      let k := sqrt p.1
      e ≤ sqrt (1-(w*speed k p.2/(k*sin p.2))^2) := by
  let h := w^2/(1+w^2)
  let g := h*(π/4)
  let L := c/(w-c)
  have hp0 : 0<h := div_pos (sq_pos_of_pos hw) (by positivity)
  have gp : 0<g := mul_pos hp0 (by positivity)
  have Lp : 0<L := div_pos hc (sub_pos.mpr cw)
  have sp := sqrt_pos.mpr (sub_pos.mpr top)
  refine ⟨sqrt (1-M)*g/(c*(L+1)),div_pos (mul_pos sp gp) (mul_pos hc (by positivity)),?_⟩
  intro n hn p hp cut upper
  let k := sqrt p.1
  let d := speed k p.2
  let z := sqrt (1-(w*d/(k*sin p.2))^2)
  let D := sqrt (1-k^2*z^2)
  let q := periodDrift n k p.2
  obtain ⟨hk,ha,dom⟩ := angular_domain_bounds hw hp
  have floor : h<p.1 := hp.1
  have mp := hp0.trans floor
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have moment := angular_first_moment (show p.1∈Ioo (0:ℝ) 1 from ⟨mp,hp.2.1⟩)
  have gq : g≤arcDrift k (π/2) := (mul_le_mul_of_nonneg_right floor.le (by positivity : 0≤π/4)).trans moment
  obtain ⟨qlo,qhi⟩ := angular_sublevel_drift hn hw cw hp upper
  have low : g≤q := gq.trans ((le_mul_of_one_le_left (gp.le.trans gq) (show 1≤2*(n:ℝ) by linarith)).trans qlo)
  have qp := gp.trans_le low
  obtain ⟨zp,_,H⟩ := angular_denominator_bound hk ha hw dom
  change 0<z at zp
  have dp : 0<d := speed_pos k hk.1 hk.2 p.2
  have zl : z≤1 := sqrt_le_one.mpr (by linarith [sq_nonneg (w*d/(k*sin p.2))])
  have zz : z^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr zl) (add_nonneg zp.le zero_le_one)]
  have ds : sqrt (1-M)≤D := sqrt_le_sqrt (sub_le_sub_left ((mul_le_of_le_one_right (sq_nonneg k) zz).trans (by simpa [k,sq_sqrt mp.le] using cut)) 1)
  have denp := (H q qp.le).1
  change D*q/(k*z*(cos p.2*q+d*sin p.2))≤c at upper
  have up := (div_le_iff₀ denp).mp upper
  have dS : d*sin p.2≤1 := (mul_le_of_le_one_right dp.le (sin_le_one _)).trans (speed_le_one k p.2)
  have Cq := mul_le_of_le_one_left qp.le (cos_le_one p.2)
  have den : k*z*(cos p.2*q+d*sin p.2)≤z*(L+1) := by
    have kz := mul_le_of_le_one_left zp.le hk.2.le
    have inner : 0<cos p.2*q+d*sin p.2 := pos_of_mul_pos_right denp (mul_pos hk.1 zp).le
    apply mul_le_mul kz _ inner.le zp.le
    change q<L at qhi
    linarith only [Cq,dS,qhi]
  apply (div_le_iff₀ (show 0<c*(L+1) by positivity)).mpr
  calc
    sqrt (1-M)*g ≤ D*q := mul_le_mul ds low gp.le (sp.le.trans ds)
    _ ≤ _ := up
    _ ≤ c*(z*(L+1)) := mul_le_mul_of_nonneg_left den hc.le
    _ = _ := by ring
end JacobiConcrete.HalfTurn
