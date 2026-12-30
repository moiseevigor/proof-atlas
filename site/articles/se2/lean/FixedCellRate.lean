import SE2Conjugate.FixedCellScale

noncomputable section
namespace SE2Inverse.Trial
open Real Set Filter Asymptotics JacobiConcrete.Seam
open scoped Topology

/-- A pointwise bound on the error relative to the predicted scale. -/
theorem fixed_cell_relative_error {k a R C L : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (ha : 0<a) :
    let E := a*L-R-C
    let D := L-(2*log (16/(1-k^2))-4)
    let q := D/2-E/(2*a)
    |q|≤1 → |(1-k)/(8*exp (-2)*exp (-(R+C)/(2*a)))-1| ≤ (1-k)+4*|q| := by
  intro E D q small
  rw [fixed_cell_scale_identity hk ha]
  change |2/(1+k)*exp q-1| ≤ _
  have denom : 0<1+k := by linarith [hk.1]
  have pref : 2/(1+k)≤2 := (div_le_iff₀ denom).2 (by linarith [hk.1])
  have off : 2/(1+k)-1=(1-k)/(1+k) := by field_simp;ring
  have off_le : (1-k)/(1+k)≤1-k := (div_le_iff₀ denom).2 (by nlinarith [mul_pos hk.1 (sub_pos.mpr hk.2)])
  calc
    _ = |2/(1+k)*(exp q-1)+(2/(1+k)-1)| := by congr 1;ring
    _ ≤ _ := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul,abs_of_pos (div_pos (by norm_num) denom),off,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hk.2.le) denom.le)]
      linarith [mul_le_mul pref (abs_exp_sub_one_le small) (abs_nonneg _) (by norm_num : (0:ℝ)≤2)]

/-- Local joint control of the signed endpoint correction, including
the limiting modulus one. The product norm is the maximum of the two
parameter errors. -/
theorem fixed_cell_short_error {s : ℝ} (hs : |s|<1) :
    (fun p : ℝ×ℝ => shortIntegral p.2 p.1-(artanh s-s)) =O[𝓝 ((1:ℝ),s)] (fun p => p-((1:ℝ),s)) := by
  have H : s^2<1 := by nlinarith [mul_pos (sub_pos.mpr hs) (by linarith [abs_nonneg s] : 0<1+|s|),sq_abs s]
  rw [←signed_short_at_one hs]
  exact (short_joint_derivative H H).hasFDerivAt.isBigO_sub

/-- The logarithmic remainder is bounded by a square root on the
physical deficit interval. This makes its exponential decay explicit. -/
theorem fixed_cell_log_envelope {d : ℝ} (hd : d ∈ Ioc (0:ℝ) 1) :
    sqrt d*|log d| ≤ 2 := by
  have hs := sqrt_pos.2 hd.1
  have h := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv,log_sqrt hd.1.le] at h
  rw [abs_of_nonpos (log_nonpos hd.1.le hd.2)]
  have cancel : sqrt d*(sqrt d)⁻¹=1 := mul_inv_cancel₀ hs.ne'
  nlinarith [mul_le_mul_of_nonneg_left h hs.le]

set_option maxHeartbeats 450000 in
/-- The two manuscript estimates imply a relative O(1/R) error for
any branch satisfying them. Constants are allowed to depend on the arm
and the cell. Existence of that branch is a separate assertion. -/
theorem fixed_cell_inverse_radius {k : ℝ → ℝ} {a C A B : ℝ} (ha : 0<a)
    (hA : 0≤A) (hB : 0≤B)
    (inputs : ∀ᶠ R in atTop, k R ∈ Ioo (0:ℝ) 1 ∧
      |a*cellDrift (k R^2)-R-C| ≤ A/R+B*(1-k R^2) ∧
      |cellDrift (k R^2)-(2*log (16/(1-k R^2))-4)| ≤ B*((1-k R^2)*|log (1-k R^2)|)) :
    (fun R => (1-k R)/(8*exp (-2)*exp (-(R+C)/(2*a)))-1) =O[atTop] (fun R => R⁻¹) := by
  let K := a*(2*|log 16|+2*B)+|C|+A+B
  let M := K+4*a
  let H := B*M+(A+B*M)/(2*a)
  have kp : 0≤K := by dsimp [K];positivity
  have mp : 0≤M := by dsimp [M];positivity
  apply IsBigO.of_bound (M+4*H)
  filter_upwards [inputs,eventually_ge_atTop (max 1 H)] with R info large
  obtain ⟨hk,he,hd⟩ := info
  have r1 : 1≤R := (le_max_left ..).trans large
  have rpos : 0<R := by linarith
  let d := 1-k R^2
  let u := sqrt d
  let L := cellDrift (k R^2)
  let E := a*L-R-C
  let D := L-(2*log (16/d)-4)
  change |E|≤A/R+B*d at he
  change |D|≤B*(d*|log d|) at hd
  have dr : d ∈ Ioc (0:ℝ) 1 := ⟨by dsimp [d];nlinarith [mul_pos (sub_pos.mpr hk.2) (show 0<1+k R by linarith [hk.1])],by dsimp [d];nlinarith [sq_nonneg (k R)]⟩
  have up : 0≤u := sqrt_nonneg _
  have uu : u^2=d := sq_sqrt dr.1.le
  have u1 : u≤1 := by nlinarith [dr.2]
  have dl := fixed_cell_log_envelope dr
  change u*|log d|≤2 at dl
  have du : d≤u := by nlinarith [mul_nonneg up (sub_nonneg.mpr u1)]
  have dlog : d*|log d|≤2*u := by nlinarith [mul_le_mul_of_nonneg_left dl up,congrArg (fun z => z*|log d|) uu]
  have Ebd : |E|≤A+B := he.trans (add_le_add ((div_le_iff₀ rpos).2 (by nlinarith [mul_nonneg hA (sub_nonneg.mpr r1)])) (by nlinarith [mul_nonneg hB (sub_nonneg.mpr dr.2)]))
  have Dbd : |D|≤2*B := hd.trans (by nlinarith [mul_le_mul_of_nonneg_left dlog hB,mul_le_mul_of_nonneg_left u1 hB])
  have eq : R=a*(D+2*(log 16-log d)-4)-C-E := by
    dsimp [D,E];rw [log_div (by norm_num) dr.1.ne'];ring
  have rb : R≤K+2*a*|log d| := by
    rw [eq];dsimp [K]
    nlinarith [mul_le_mul_of_nonneg_left ((le_abs_self D).trans Dbd) ha.le,
      mul_le_mul_of_nonneg_left (le_abs_self (log 16)) ha.le,
      mul_le_mul_of_nonneg_left (neg_le_abs (log d)) ha.le,neg_le_abs C,(neg_le_abs E).trans Ebd]
  have ru : R*u≤M := by
    dsimp [M];nlinarith [mul_le_mul_of_nonneg_right rb up,mul_le_mul_of_nonneg_left u1 kp,mul_le_mul_of_nonneg_left dl ha.le]
  have rd : R*d≤M := (mul_le_mul_of_nonneg_left du rpos.le).trans ru
  have Re : R*|E|≤A+B*M := by
    have h := mul_le_mul_of_nonneg_left he rpos.le
    rw [mul_add,show R*(A/R)=A by field_simp] at h
    nlinarith [mul_le_mul_of_nonneg_left rd hB]
  have Rd : R*|D|≤2*B*M := by
    nlinarith [mul_le_mul_of_nonneg_left hd rpos.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left dlog hB) rpos.le,mul_le_mul_of_nonneg_left ru hB]
  let q := D/2-E/(2*a)
  have bound : R*|q|≤H := by
    have tri := abs_sub (D/2) (E/(2*a))
    rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by positivity : 0<2*a)] at tri
    have b := mul_le_mul_of_nonneg_left tri rpos.le
    change R*|D/2-E/(2*a)|≤B*M+(A+B*M)/(2*a)
    calc
      _ ≤ _ := b
      _ = (R*|D|)/2+(R*|E|)/(2*a) := by ring
      _ ≤ _ := add_le_add (by linarith) (div_le_div_of_nonneg_right Re (by positivity))
  have small : |q|≤1 := by exact (le_of_mul_le_mul_left (a:=R) (by linarith [(le_max_right 1 H).trans large] : R*|q|≤R*1) rpos)
  have err := fixed_cell_relative_error (R:=R) (C:=C) (L:=L) hk ha small
  change |(1-k R)/(8*exp (-2)*exp (-(R+C)/(2*a)))-1|≤1-k R+4*|q| at err
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_inv,abs_of_pos rpos,←div_eq_mul_inv]
  apply (le_div_iff₀ rpos).2
  have defic : 1-k R≤d := by dsimp [d];nlinarith [mul_pos hk.1 (sub_pos.mpr hk.2)]
  calc
    _ ≤ (1-k R+4*|q|)*R := mul_le_mul_of_nonneg_right err rpos.le
    _ = R*(1-k R)+4*(R*|q|) := by ring
    _ ≤ _ := add_le_add ((mul_le_mul_of_nonneg_left defic rpos.le).trans rd)
      (mul_le_mul_of_nonneg_left bound (by norm_num))
end SE2Inverse.Trial
