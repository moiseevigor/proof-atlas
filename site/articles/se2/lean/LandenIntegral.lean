import SE2Conjugate.WindingReconstruction

noncomputable section
namespace JacobiConcrete
open Real Set

def landenModulus (k : ℝ) := 2*sqrt k/(1+k)
def landenAngle (k t : ℝ) := (t+arcsin (k*sin t))/2

theorem landen_modulus_data {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    landenModulus k ∈ Ioo (0:ℝ) 1 ∧
    1-landenModulus k^2=(1-k^2)^2/(1+k)^4 := by
  have pos : 0<1+k := by linarith [hk.1]
  have sq := sq_sqrt hk.1.le
  have s : sqrt k<1 := by simpa using sqrt_lt_sqrt hk.1.le hk.2
  unfold landenModulus
  refine ⟨⟨div_pos (mul_pos (by norm_num) (sqrt_pos.mpr hk.1)) pos,(div_lt_iff₀ pos).mpr (by nlinarith [sq_pos_of_pos (sub_pos.mpr s)])⟩,?_⟩
  field_simp
  linear_combination -4*k^2*sq-8*k*sq-4*sq

/-- The angular substitution gives a positive square root everywhere,
including the second half of the integration interval. -/
theorem landen_speed {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (t : ℝ) :
    speed (landenModulus k) (landenAngle k t)=(speed k t+k*cos t)/(1+k) := by
  let d := speed k t
  have dp : 0<d := speed_pos k hk.1 hk.2 t
  have ds : d^2=1-k^2*sin t^2 := sq_sqrt (radicand_pos k hk.1 hk.2 t).le
  have unit := sin_sq_add_cos_sq t
  have strict : (k*cos t)^2<d^2 := by rw [mul_pow,ds];nlinarith [congrArg (fun z => k^2*z) unit,mul_pos (sub_pos.mpr hk.2) (show 0<1+k by linarith [hk.1])]
  have plus : 0<d+k*cos t := by linarith [(abs_lt.mp (by simpa [abs_of_pos dp] using sq_lt_sq.mp strict : |k*cos t|<d)).1]
  have bounds : |k*sin t|<1 := by rw [abs_mul,abs_of_pos hk.1];exact lt_of_le_of_lt (by nlinarith [mul_le_mul_of_nonneg_left (abs_le.mpr ⟨neg_one_le_sin t,sin_le_one t⟩) hk.1.le]) hk.2
  let φ := landenAngle k t
  have cos2 : cos (2*φ)=cos t*d-k*sin t^2 := by
    rw [show 2*φ=t+arcsin (k*sin t) by dsimp [φ,landenAngle];ring,cos_add,cos_arcsin,sin_arcsin (abs_lt.mp bounds).1.le (abs_lt.mp bounds).2.le,mul_pow]
    dsimp [d,speed];ring
  have double : 2*sin φ^2=1-(cos t*d-k*sin t^2) := by
    rw [cos_two_mul] at cos2;linarith [sin_sq_add_cos_sq φ]
  have sq : (speed (landenModulus k) φ)^2=1-landenModulus k^2*sin φ^2 :=
    sq_sqrt (radicand_pos _ (landen_modulus_data hk).1.1 (landen_modulus_data hk).1.2 φ).le
  have eq : ((1+k)*speed (landenModulus k) φ)^2=(d+k*cos t)^2 := by
    rw [mul_pow,sq];unfold landenModulus
    field_simp [show 1+k≠0 by linarith [hk.1]]
    ring_nf
    nlinarith only [sq_sqrt hk.1.le,ds,congrArg (fun z => k^2*z) unit,
      congrArg (fun z => k*z) double,congrArg (fun z => z*sin φ^2) (sq_sqrt hk.1.le)]
  change speed (landenModulus k) φ=_
  apply (eq_div_iff (by linarith [hk.1] : 1+k≠0)).2
  have nn : 0≤(1+k)*speed (landenModulus k) φ := mul_nonneg (by linarith [hk.1]) (sqrt_nonneg _)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h <;> linarith

theorem landen_complete_first {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    K (landenModulus k)=(1+k)*K k := by
  let F := fun t => firstIntegral (landenModulus k) (landenAngle k t)-(1+k)/2*firstIntegral k t
  have deriv (t : ℝ) : HasDerivAt F 0 t := by
    have d := speed_pos k hk.1 hk.2 t
    have b : |k*sin t|<1 := by
      rw [abs_mul,abs_of_pos hk.1]
      exact lt_of_le_of_lt (by nlinarith [mul_le_mul_of_nonneg_left (abs_le.mpr ⟨neg_one_le_sin t,sin_le_one t⟩) hk.1.le]) hk.2
    have arc := (hasDerivAt_arcsin (abs_lt.mp b).1.ne' (abs_lt.mp b).2.ne).comp t ((hasDerivAt_sin t).const_mul k)
    have ang := ((hasDerivAt_id' t).add arc).div_const 2
    have h := (landen_modulus_data hk).1
    apply (((hasDerivAt_firstIntegral _ h.1 h.2 _).comp t ang).sub ((hasDerivAt_firstIntegral _ hk.1 hk.2 t).const_mul ((1+k)/2))).congr_deriv
    change weight (landenModulus k) (landenAngle k t)*((1+1/sqrt (1-(k*sin t)^2)*(k*cos t))/2)-(1+k)/2*weight k t=0
    rw [mul_pow,show sqrt (1-k^2*sin t^2)=speed k t from rfl,weight,landen_speed hk,weight]
    have nz : speed k t+k*cos t≠0 := by
      have := speed_pos (landenModulus k) h.1 h.2 (landenAngle k t)
      rw [landen_speed hk] at this
      exact (div_pos_iff_of_pos_right (by linarith [hk.1])).mp this |>.ne'
    field_simp [nz,d.ne',show 1+k≠0 by linarith [hk.1]];ring
  have val := is_const_of_deriv_eq_zero (fun t => (deriv t).differentiableAt) (fun t => (deriv t).deriv) π 0
  have period := Winding.integral_half_shift hk 0
  simp only [zero_add,firstIntegral_zero] at period
  simp [F,landenAngle,firstIntegral_zero,period,K] at val
  unfold K;linarith only [val]
end JacobiConcrete
