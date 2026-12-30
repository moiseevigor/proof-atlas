import SE2Conjugate.RayCuspSeriesInversion
import SE2Conjugate.RayCuspNormalizedErrors

noncomputable section
namespace JacobiConcrete
open Real Set Filter Topology Asymptotics

/-- Polynomial reversion estimates for both observables. The scaled
radius is r=R/b and z=m h^(2/3). -/
theorem ray_cusp_series_reversion {r h m C : ℝ} (hm : 0 ≤ m) (small : m ≤ 1) (hc : 0 ≤ C)
    (band : h ∈ Icc (1/2:ℝ) 2) (he : |h-1-3*m/8| ≤ C*m^2) (re : |r-m-3*m^2/8| ≤ C*m^3) :
    let z := m*h^(2/3:ℝ)
    let D := C+2*(C+1)^2
    let B := 32*(D+C+1)
    |m-z+z^2/4| ≤ B*z^3 ∧ |r-z-z^2/8| ≤ B*z^3 := by
  intro z D B
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have hp : 0 ≤ h := by linarith [band.1]
  have low : (1/2:ℝ) ≤ h^(2/3:ℝ) := calc
    _ = (1/2:ℝ)^(1:ℝ) := (rpow_one _).symm
    _ ≤ _ := (rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/2) (by norm_num) (by norm_num : (2/3:ℝ)≤1)).trans
      (rpow_le_rpow (by norm_num) band.1 (by norm_num))
  have top : h^(2/3:ℝ) ≤ 2 := calc
    _ ≤ (2:ℝ)^(2/3:ℝ) := rpow_le_rpow hp band.2 (by norm_num)
    _ ≤ (2:ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = _ := rpow_one _
  have zp : 0 ≤ z := mul_nonneg hm (rpow_nonneg hp _)
  have comp : m ≤ 2*z := by dsimp [z]; nlinarith [mul_le_mul_of_nonneg_left low hm]
  have cap : z ≤ 2*m := by dsimp [z]; nlinarith [mul_le_mul_of_nonneg_left top hm]
  have F := mul_le_mul_of_nonneg_left (ray_cusp_power_error hm small hc band he) hm
  have forward : |z-m-m^2/4| ≤ D*m^3 := by
    rw [show z-m-m^2/4=m*(h^(2/3:ℝ)-1-m/4) by dsimp [z]; ring,abs_mul,abs_of_nonneg hm]
    linarith only [F]
  have inv := ray_cusp_inverse_error hm small hd comp cap forward
  have cmp : m^3 ≤ 8*z^3 := by nlinarith [pow_le_pow_left₀ hm comp 3]
  have ce := mul_le_mul_of_nonneg_left cmp hc
  have de := mul_le_mul_of_nonneg_left cmp hd
  have dz := mul_nonneg hd (pow_nonneg zp 3)
  have cz := mul_nonneg hc (pow_nonneg zp 3)
  dsimp only [B]
  refine ⟨by linarith [inv,pow_nonneg zp 3],?_⟩
  have e := abs_le.mp re
  have f := abs_le.mp forward
  have i := abs_le.mp inv
  apply abs_le.mpr
  constructor <;> linarith [e.1,e.2,f.1,f.2,i.1,i.2,pow_nonneg zp 3]

/-- Both second-order expansions of the small-heading cusp proposition,
in the full physical heading and for every fixed actual period. -/
theorem ray_cusp_second_order (n : ℕ) :
    let b := ((n+1:ℕ):ℝ)*π
    let z := fun θ : ℝ => (θ/b)^(2/3:ℝ)
    (fun θ => (maxwellTransition n (θ/2))^2-z θ+(z θ)^2/4) =O[𝓝[>] 0] (fun θ => (z θ)^3) ∧
    (fun θ => maxwellTransitionRadius n (θ/2)/b-z θ-(z θ)^2/8) =O[𝓝[>] 0] (fun θ => (z θ)^3) := by
  intro b z
  let C := 266*b^2+6
  let B := 32*(C+2*(C+1)^2+C+1)
  have bp : 0 < b := by dsimp [b]; positivity
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have half : Tendsto (fun θ : ℝ => θ/2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((continuousAt_id (x:=(0:ℝ))).continuousWithinAt (s:=Ioi 0)).tendsto.div_const 2
    · filter_upwards [self_mem_nhdsWithin] with θ (h : 0<θ) using half_pos h
  have H : ∀ᶠ θ in 𝓝[>] (0:ℝ), let m := (maxwellTransition n (θ/2))^2
      |m-z θ+(z θ)^2/4| ≤ B*(z θ)^3 ∧ |maxwellTransitionRadius n (θ/2)/b-z θ-(z θ)^2/8| ≤ B*(z θ)^3 := by
    filter_upwards [half.eventually (ray_cusp_normalized_errors n), half.eventually
      (Ioo_mem_nhdsGT (show (0:ℝ)<π/2 by positivity))] with θ err ha
    let k := maxwellTransition n (θ/2)
    have kp : 0 < k := (maxwell_transition_spec n ha).1.1
    let h := 2*(θ/2)/(b*k^3)
    obtain ⟨small,band,re,he⟩ := err
    have cap : 256*b^2+6 ≤ C := by dsimp [C]; nlinarith [sq_nonneg b]
    have v := ray_cusp_series_reversion (sq_nonneg k) small hc band he
      (re.trans (mul_le_mul_of_nonneg_right cap (pow_nonneg (sq_nonneg k) 3)))
    have eq : k^2*h^(2/3:ℝ) = z θ := by
      have hh : h*k^3=θ/b := by dsimp [h]; field_simp [bp.ne',kp.ne']
      have hp : 0 ≤ h := by change h ∈ Icc _ _ at band; linarith [band.1]
      have powk : (k^3)^(2/3:ℝ)=k^2 := by rw [←rpow_natCast k 3,←rpow_mul kp.le]; norm_num
      dsimp only [z]; rw [←hh,mul_rpow hp (pow_nonneg kp.le 3),powk,mul_comm]
    change |k^2-k^2*h^(2/3:ℝ)+(k^2*h^(2/3:ℝ))^2/4| ≤ B*(k^2*h^(2/3:ℝ))^3 ∧
      |maxwellTransitionRadius n (θ/2)/b-k^2*h^(2/3:ℝ)-(k^2*h^(2/3:ℝ))^2/8| ≤ B*(k^2*h^(2/3:ℝ))^3 at v
    rwa [eq] at v
  constructor
  all_goals
    apply IsBigO.of_bound B
    filter_upwards [H,self_mem_nhdsWithin] with θ bounds (pos : 0 < θ)
    have zp : 0 ≤ z θ := rpow_nonneg (div_nonneg pos.le bp.le) _
    simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg zp 3)]
    first | exact bounds.1 | exact bounds.2

end JacobiConcrete
