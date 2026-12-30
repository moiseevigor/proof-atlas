import SE2Conjugate.ComplementDriftRoot
import SE2Conjugate.AcuteDriftIntegral

noncomputable section
namespace SE2Inverse.ComplementDrift
open Real Set Filter Topology JacobiConcrete PairOrder WeightedDrift

/-- On the complementary arc the increasing complete drift and decreasing
incomplete drift reinforce each other. -/
theorem complementary_level_rate_positive_of_quarter (n : ℕ) {r m : ℝ} (hr : r∈Ioo (0:ℝ) 1) (hm : m∈Ioo r 1) {q : ℝ} (hq : 0<q)
    (Q : HasDerivAt (fun z => arcDrift (sqrt z) (π/2)) q m) :
    0 < deriv (level n r) m := by
  have M : m∈Ioo (0:ℝ) 1 := ⟨hr.1.trans hm.1,hm.2⟩
  have sr := modulus hr
  have gap : (sqrt r)^2<m := by simpa only [sq_sqrt hr.1.le] using hm.1
  have B := Seam.short_modulus_derivative sr.1 sr.2 gap
  have b := Seam.short_slope_negative sr.1 sr.2 gap
  rw [B.deriv] at b
  have W := ((hasDerivAt_id' m).sub_const r).sqrt (sub_pos.mpr hm.1).ne'
  let c : ℝ := 2*((n:ℝ)+1)
  have hc : 0<c := by dsimp [c]; positivity
  have id (z : ℝ) (hz : z∈Ioo r 1) :
      periodDrift n (sqrt z) (angle r z) = c*arcDrift (sqrt z) (π/2)-Seam.shortIntegral (sqrt r) z := by
    have Bz : Seam.shortIntegral (sqrt r) z = drift r z := by
      unfold Seam.shortIntegral Seam.shortDensity drift
      simp only [mul_comm (sqrt (z-_))]
    rw [Bz,AcuteDrift.acute_integral_eq hr.1 hz]
    unfold periodDrift angle
    rw [reflected_drift (modulus ⟨hr.1.trans hz.1,hz.2⟩)]
    change 2*(n:ℝ)*arcDrift (sqrt z) (π/2)+(2*arcDrift (sqrt z) (π/2)-_)=2*((n:ℝ)+1)*arcDrift (sqrt z) (π/2)-_
    unfold arcDrift
    ring
  have val := (quarter_pos (modulus M)).trans_le (quarter_le n r M)
  rw [id m hm] at val
  have D := W.mul ((Q.const_mul c).sub B)
  have eqn : level n r =ᶠ[𝓝 m] (fun z => sqrt (z-r)*(c*arcDrift (sqrt z) (π/2)-Seam.shortIntegral (sqrt r) z)) := by
    filter_upwards [Ioo_mem_nhds hm.1 hm.2] with z hz
    exact congrArg (sqrt (z-r)*·) (id z hz)
  rw [(D.congr_of_eventuallyEq eqn).deriv]
  change 0<1/(2*sqrt (m-r))*(c*arcDrift (sqrt m) (π/2)-Seam.shortIntegral (sqrt r) m)+
    sqrt (m-r)*(c*q-_)
  have hw := sqrt_pos.mpr (sub_pos.mpr hm.1)
  exact add_pos (mul_pos (by positivity) val) (mul_pos hw (by linarith [mul_pos hc hq]))

end SE2Inverse.ComplementDrift
