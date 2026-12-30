import SE2Conjugate.AngularCertificateFactors
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- The closed rectangle in the ξ,ζ coordinates used by the local fold certificate. -/
def thresholdRectangle : Set (ℝ × ℝ) :=
  Icc (96027/10000) (960275/100000) ×ˢ Icc (91943/100000) (919431/1000000)

/-- Recover squared modulus and acute amplitude in the local certificate chart. -/
def thresholdSource (x : ℝ × ℝ) : ℝ × ℝ :=
  let m := 1-16/25*exp (-x.1)
  let r := 9/25+(m-9/25)*sin (π/2*x.2)^2
  (m,arcsin (sqrt (r/m)))

def thresholdChartSlope (x : ℝ × ℝ) :=
  angularSlope 1 (sqrt (thresholdSource x).1) (thresholdSource x).2 (3/4)

theorem threshold_rectangle_admissible {x : ℝ × ℝ} (mem : x ∈ thresholdRectangle) :
    thresholdSource x ∈ angularDomain (3/4) := by
  let m := 1-16/25*exp (-x.1)
  let v := π/2*x.2
  let r := 9/25+(m-9/25)*sin v^2
  obtain ⟨⟨xl,xh⟩,⟨yl,yh⟩⟩ := mem
  change 96027/10000 ≤ x.1 at xl
  change 91943/100000 ≤ x.2 at yl
  change x.2 ≤ 919431/1000000 at yh
  have xp : 0 < x.1 := by linarith
  have zl : 0 < x.2 := by linarith
  have zh : x.2 < 1 := by linarith
  have ml : 9/25 < m := by dsimp [m]; linarith [exp_lt_one_iff.mpr (neg_lt_zero.mpr xp)]
  have mh : m < 1 := by dsimp [m]; linarith [exp_pos (-x.1)]
  have mp : 0 < m := by linarith
  have vp : 0 < v := mul_pos (by linarith [pi_pos]) zl
  have vh : v < π/2 := mul_lt_of_lt_one_right (by linarith [pi_pos]) zh
  have sp := sin_pos_of_pos_of_lt_pi vp (by linarith [vh,pi_pos])
  have sh : sin v < 1 := (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [vp,pi_pos]) le_rfl vh).trans_eq sin_pi_div_two
  have rl : 9/25 < r := by dsimp [r]; linarith [mul_pos (sub_pos.mpr ml) (sq_pos_of_pos sp)]
  have rh : r < m := by dsimp [r]; linarith only [mul_lt_mul_of_pos_left ((sq_lt_sq₀ sp.le zero_le_one).mpr sh) (sub_pos.mpr ml)]
  have s1 : sqrt (r/m) < 1 := by simpa using sqrt_lt_sqrt (div_nonneg (by linarith) mp.le) ((div_lt_one mp).mpr rh)
  have lower := arcsin_lt_arcsin (by linarith [sqrt_nonneg ((9/25)/m)] : -1 ≤ sqrt ((9/25)/m))
    (sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right rl mp)) s1.le
  change (3/4:ℝ)^2/(1+(3/4:ℝ)^2)<m ∧ m<1 ∧ arcsin (sqrt (_/m))<arcsin (sqrt (r/m)) ∧ arcsin (sqrt (r/m))<π/2
  norm_num only [show (3/4:ℝ)^2/(1+(3/4:ℝ)^2)=9/25 by norm_num]
  exact ⟨ml,mh,lower,arcsin_lt_pi_div_two.mpr s1⟩

/-- Every localized physical source decodes to its original acute amplitude. -/
theorem threshold_source_recovers {m a ξ ζ : ℝ} (mem : (m,a)∈angularDomain (3/4))
    (chart : m=1-16/25*exp (-ξ))
    (eq : (sqrt m*sin a)^2=9/25+(m-9/25)*sin (π/2*ζ)^2) :
    thresholdSource (ξ,ζ) = (m,a) := by
  obtain ⟨hk,ha,_⟩ := angular_domain_bounds (by norm_num : (0:ℝ)<3/4) mem
  have mp := sqrt_pos.mp hk.1
  have sa := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  simp only [thresholdSource,←chart,←eq,mul_pow,sq_sqrt mp.le,mul_div_cancel_left₀ _ mp.ne',sqrt_sq sa.le,
    arcsin_sin (by linarith [ha.1,pi_pos]) ha.2.le]

end JacobiConcrete.HalfTurn
