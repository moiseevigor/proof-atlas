import SE2Conjugate.LevelIntegralRates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace JacobiConcrete.FirstCaustic
open Real Set

/-- Central rates of the three scaled trigonometric coordinates on the
physical curve. At nonzero k the derivative of sin(kw/2)/k is 1/2. -/
theorem finite_target_rates {k : ℝ} (hk : k≠0) (S d b X : ℝ) :
    let C := fun w : ℝ => cos (k*w/2)
    let T := fun w : ℝ => sin (k*w/2)/k
    HasDerivAt (fun w => S*C w+d*T w) (d/2) 0 ∧
    HasDerivAt (fun w => b*C w-k^2*X*T w) (-k^2*X/2) 0 ∧
    HasDerivAt (fun w => X*C w+b*T w) (b/2) 0 := by
  intro C T
  have ang := ((hasDerivAt_id' (0:ℝ)).const_mul k).div_const 2
  have cd : HasDerivAt C 0 0 := by
    apply ang.cos.congr_deriv
    simp
  have td : HasDerivAt T (1/2) 0 := by
    apply (ang.sin.div_const k).congr_deriv
    simp
    field_simp
  refine ⟨((cd.const_mul S).add (td.const_mul d)).congr_deriv ?_,
    ((cd.const_mul b).sub (td.const_mul (k^2*X))).congr_deriv ?_,
    ((cd.const_mul X).add (td.const_mul b)).congr_deriv ?_⟩ <;> ring

/-- A local phase measured in the frame of the central unit endpoint.
Its derivative needs no division by the central endpoint cosine. -/
theorem finite_phase_rate {R T : ℝ → ℝ} {φ v u : ℝ}
    (r₀ : R 0=cos φ) (t₀ : T 0=sin φ)
    (dr : HasDerivAt R v 0) (dt : HasDerivAt T u 0) :
    let A := fun w => cos φ*T w-sin φ*R w
    let B := fun w => cos φ*R w+sin φ*T w
    HasDerivAt (fun w => φ+arctan (A w/B w)) (cos φ*u-sin φ*v) 0 := by
  intro A B
  have a : A 0=0 := by dsimp [A];rw [r₀,t₀];ring
  have b : B 0=1 := by dsimp [B];rw [r₀,t₀,←sq,←sq,cos_sq_add_sin_sq]
  have da := (dt.const_mul (cos φ)).sub (dr.const_mul (sin φ))
  have db := (dr.const_mul (cos φ)).add (dt.const_mul (sin φ))
  apply (((da.div db (show B 0≠0 by rw [b];norm_num)).arctan).const_add φ).congr_deriv
  change _ * (((cos φ*u-sin φ*v)*B 0-A 0*(cos φ*v+sin φ*u))/B 0^2) = _
  dsimp only [Pi.div_apply,Pi.sub_apply,Pi.add_apply,Function.comp_apply]
  simp [r₀,t₀,mul_comm (sin φ) (cos φ),A,B,←sq,cos_sq_add_sin_sq]

/-- Central derivative of the moving squared radius from the circle
reconstruction. The formula is affine in the scaled target X. -/
theorem finite_mass_rate {t₀ t₁ B : ℝ → ℝ} {S₀ S₁ C₀ C₁ d₀ d₁ b m X : ℝ}
    (unit₀ : S₀^2+C₀^2=1) (unit₁ : S₁^2+C₁^2=1)
    (sep : C₀-C₁=b) (hb : b≠0)
    (s₀ : t₀ 0=S₀) (s₁ : t₁ 0=S₁) (base : B 0=b)
    (dt₀ : HasDerivAt t₀ (d₀/2) 0) (dt₁ : HasDerivAt t₁ (d₁/2) 0)
    (db : HasDerivAt B (-m*X/2) 0) :
    let R := fun w => (t₁ w^2-t₀ w^2+B w^2)/(2*B w)
    let v := (S₁*d₁-S₀*d₀+m*X*C₁)/(2*b)
    R 0=C₀ ∧ HasDerivAt R v 0 ∧
    HasDerivAt (fun w => t₀ w^2+R w^2) (S₀*d₀+2*C₀*v) 0 := by
  intro R v
  have num : S₁^2-S₀^2+b^2=2*b*C₀ := by
    rw [←sep];linear_combination unit₁-unit₀
  have val : R 0=C₀ := by
    dsimp [R];rw [s₀,s₁,base,num];field_simp
  have h := ((((dt₁.pow 2).sub (dt₀.pow 2)).add (db.pow 2)).div (db.const_mul 2)
    (by simpa [base] using (mul_ne_zero (by norm_num : (2:ℝ)≠0) hb)))
  have rate : HasDerivAt R v 0 := by
    apply h.congr_deriv
    dsimp [v]
    rw [s₀,s₁,base,num]
    field_simp [hb]
    rw [←sep]
    ring
  refine ⟨val, rate, ((dt₀.pow 2).add (rate.pow 2)).congr_deriv ?_⟩
  rw [s₀,val];ring

/-- For positive moving squared modulus, divide the elliptic primitive
difference by that modulus. Its path derivative separates into the
modulus derivative and the two moving endpoint terms. -/
theorem finite_integral_rate {z φ₀ φ₁ : ℝ → ℝ} {md v₀ v₁ t : ℝ}
    (hm : z t ∈ Ioo (0:ℝ) 1) (dz : HasDerivAt z md t)
    (d₀ : HasDerivAt φ₀ v₀ t) (d₁ : HasDerivAt φ₁ v₁ t) :
    let k := sqrt (z t)
    let J := fun w => (SE2Inverse.Trial.Chart.shortPrimitive (z w) (φ₁ w) -
      SE2Inverse.Trial.Chart.shortPrimitive (z w) (φ₀ w))/z w
    let H := fun φ => (JacobiConcrete.secondIntegral k φ -
      sin φ*cos φ/JacobiConcrete.speed k φ)/(2*(1-z t))
    let f := fun φ => sin φ^2/JacobiConcrete.speed k φ
    HasDerivAt J (((H (φ₁ t)-H (φ₀ t)-J t)/z t)*md+
      (f (φ₁ t)*v₁-f (φ₀ t)*v₀)) t := by
  intro k J H f
  apply (((SE2Inverse.Trial.Chart.short_primitive_rate hm dz d₁).sub
    (SE2Inverse.Trial.Chart.short_primitive_rate hm dz d₀)).div dz hm.1.ne').congr_deriv
  dsimp only [Pi.sub_apply,J,H,f,k]
  generalize JacobiConcrete.speed (sqrt (z t)) (φ₁ t) = D₁
  generalize JacobiConcrete.speed (sqrt (z t)) (φ₀ t) = D₀
  ring_nf
  field_simp [hm.1.ne']
  ring

/-- Derivative of the normalized complete length at positive squared modulus. -/
theorem finite_normalized_length_rate {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    let k := sqrt m
    let L := fun z => Floquet.length (sqrt z)/z
    HasDerivAt L ((2*Floquet.E k/(1-m)-L m)/m) m := by
  intro k L
  have pos : 0<k := sqrt_pos.mpr hm.1
  have sq : k^2=m := sq_sqrt hm.1.le
  have hk : k∈Ioo (0:ℝ) 1 := ⟨pos,by nlinarith [hm.2]⟩
  have d := (Floquet.length_derivative hk).1.comp m ((hasDerivAt_id' m).sqrt hm.1.ne')
  apply (d.div (hasDerivAt_id' m) hm.1.ne').congr_deriv
  change ((4*k*Floquet.E k/(1-k^2)*(1/(2*k)))*m-Floquet.length k*1)/m^2=_
  dsimp only [L]
  rw [sq]
  field_simp [hm.1.ne',pos.ne',show 1-m≠0 by linarith [hm.2]]
  ring

/-- The derivative of the desingularized level along the fixed target.
The integral derivative splits into the moving-modulus and endpoint terms. -/
theorem finite_level_derivative {A M J L : ℝ → ℝ} {m X b M₁ Jₘ Γ : ℝ}
    (a : A 0 = X) (mass : M 0 = 1) (hm : HasDerivAt M M₁ 0)
    (ha : HasDerivAt A (b/2) 0)
    (hj : HasDerivAt J (m*M₁*Jₘ+Γ) 0) {Lₘ : ℝ} (hl : HasDerivAt L Lₘ m)
    (hne : L m ≠ 0) :
    let N := fun w => (A w / M w - J w) / L (m*M w)
    L m ^ 2 * deriv N 0 =
      L m*(b/2-X*M₁-m*M₁*Jₘ-Γ) - (X-J 0)*m*M₁*Lₘ := by
  intro N
  have den := hl.comp_of_eq 0 (hm.const_mul m) (by simp [mass])
  have d := (((ha.div hm (by simp [mass])).sub hj).div den (by simpa [mass] using hne)).deriv
  change L m ^ 2 * deriv (fun w => _) 0 = _
  rw [show deriv N 0 = _ from d]
  simp only [Function.comp_apply,Pi.sub_apply,Pi.div_apply,mass,a,mul_one,one_pow,div_one]
  field_simp [hne]
  ring

/-- Coefficients in ascending powers of the scaled target X. -/
def branchPolynomial (a b c x : ℝ) := a+b*x+c*x^2

/-- Substituting affine mass and endpoint rates in the critical equation
gives a quadratic, even if its highest coefficient vanishes. -/
theorem finite_branch_coefficients (L b m J Jₘ Lₘ u v g h X : ℝ) :
    L*(b/2-X*(u+v*X)-m*(u+v*X)*Jₘ-(g+h*X)) -
      (X-J)*m*(u+v*X)*Lₘ =
    branchPolynomial (L*(b/2-m*u*Jₘ-g)+J*m*u*Lₘ)
      (L*(-u-m*v*Jₘ-h)+m*Lₘ*(J*v-u)) (-v*(L+m*Lₘ)) X := by
  unfold branchPolynomial
  rw [mul_add ((X-J)*m)]
  ring

def interiorBranchRoot (a b c : ℝ) := 2*a/(-b+sqrt (b^2-4*a*c))

/-- Opposite endpoint signs alone put the rationalized quadratic root
strictly inside the interval. This also covers a linear polynomial. -/
theorem finite_branch_root {a b c : ℝ} (left : 0<a) (right : branchPolynomial a b c 1<0) :
    let r := interiorBranchRoot a b c
    0<b^2-4*a*c ∧ r∈Ioo 0 1 ∧ branchPolynomial a b c r=0 := by
  have neg : a+b+c<0 := by simpa [branchPolynomial] using right
  have gap : (b+2*a)^2 < b^2-4*a*c := by nlinarith [mul_neg_of_pos_of_neg left neg]
  have pos : 0<b^2-4*a*c := lt_of_le_of_lt (sq_nonneg _) gap
  let s := sqrt (b^2-4*a*c)
  have ss : s^2=b^2-4*a*c := Real.sq_sqrt pos.le
  have lt : b+2*a<s := by nlinarith only [gap,ss,Real.sqrt_nonneg (b^2-4*a*c),sq_nonneg (s+(b+2*a))]
  have den : 0< -b+s := by linarith
  change 0<_ ∧ 2*a/(-b+s)∈Ioo 0 1 ∧ branchPolynomial a b c (2*a/(-b+s))=0
  refine ⟨pos, ⟨div_pos (by linarith) den,(div_lt_iff₀ den).2 (by linarith)⟩,?_⟩
  unfold branchPolynomial
  field_simp [den.ne']
  linear_combination a*ss

/-- Factoring at the root leaves an affine factor negative at both ends.
Consequently the interior root is simple and the sign changes exactly once. -/
theorem finite_branch_crossing {a b c : ℝ} (left : 0<a) (right : branchPolynomial a b c 1<0) :
    let r := interiorBranchRoot a b c
    deriv (branchPolynomial a b c) r<0 ∧
    ∀ x∈Icc (0:ℝ) 1, (0<branchPolynomial a b c x ↔ x<r) ∧
      (branchPolynomial a b c x=0 ↔ x=r) ∧ (branchPolynomial a b c x<0 ↔ r<x) := by
  intro r
  obtain ⟨_,hr,root⟩ := finite_branch_root left right
  let F := fun x => b+c*(x+r)
  have factor (x : ℝ) : branchPolynomial a b c x=(x-r)*F x := by
    dsimp [branchPolynomial,F]
    change a+b*r+c*r^2=0 at root
    linear_combination root
  have h0 : F 0<0 := by
    have H := factor 0
    simp [branchPolynomial] at H
    by_contra! h
    nlinarith [mul_nonneg hr.1.le h]
  have h1 : F 1<0 := by
    rw [factor] at right
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg (by linarith [hr.2]) h)) right
  have neg (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : F x<0 := by
    have interp : F x = F 0 + x*(F 1-F 0) := by dsimp [F];ring
    rw [interp]
    rcases le_total (F 1) (F 0) with h|h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hx.1 (sub_nonpos.mpr h)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr h)]
  constructor
  · have d := ((((hasDerivAt_id' r).const_mul b).const_add a).add (((hasDerivAt_id' r).pow 2).const_mul c)).deriv
    change deriv (fun x => a+b*x+c*x^2) r < 0
    rw [show deriv (fun x => a+b*x+c*x^2) r = _ from d]
    convert neg r ⟨hr.1.le,hr.2.le⟩ using 1
    dsimp [F]
    ring
  · intro x hx
    have hn := neg x hx
    rw [factor]
    simp [mul_pos_iff, mul_neg_iff, hn, hn.ne, hn.not_gt,sub_eq_zero]
end JacobiConcrete.FirstCaustic
