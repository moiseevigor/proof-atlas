import SE2Conjugate.ZeroHeadingThreshold
import SE2Conjugate.FloquetGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

noncomputable section
namespace SE2Inverse.ZeroHeading
open Real JacobiConcrete

/-- All solutions, including every full-turn translate, of the zero-heading
angular equation at an admissible modulus. -/
theorem complementary_angles {u v k : ℝ} (hu : 0 < u) (hv : 0 < v) (hk : 0 < k) (hk1 : k < 1) :
    let h := sqrt (1-k^2)
    let z := 1+u^2+v^2
    let φ := arctan (u/h)
    let a := arcsin (v*h/(k*sqrt (u^2+h^2)))
    2*v^2/(z+sqrt (z^2-4*v^2)) ≤ k^2 → ∀ A : ℝ,
      sin A + (u/h)*cos A = v/k ↔ ∃ n : ℤ,
        A = a-φ+2*n*π ∨ A = π-a-φ+2*n*π := by
  intro h z φ a admissible
  have hh : 0<h := sqrt_pos.mpr (by nlinarith)
  let r := sqrt (u^2+h^2)
  have hr : 0<r := sqrt_pos.mpr (by positivity)
  have norm : sqrt (1+(u/h)^2) = r/h := by
    have H : 1+(u/h)^2 = (u^2+h^2)/h^2 := by field_simp; ring
    rw [H,sqrt_div (by positivity),sqrt_sq hh.le]
  have angle (A : ℝ) : sin A + (u/h)*cos A = v/k ↔
      sin (A+φ) = v*h/(k*r) := by
    dsimp only [φ]; rw [sin_add,cos_arctan,sin_arctan,norm]
    field_simp
  obtain ⟨B,hB⟩ := (exact_threshold hu hv hk hk1).mpr admissible
  have val := (angle B).mp hB
  have one : sin a = v*h/(k*r) := sin_arcsin (by rw [←val]; exact neg_one_le_sin _) (by rw [←val]; exact sin_le_one _)
  intro A
  rw [angle,←one,eq_comm,Real.sin_eq_sin_iff]
  constructor <;> rintro ⟨n,lo|hi⟩ <;> refine ⟨n,?_⟩
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

/-- The two principal angle formulas agree exactly at the lower modulus
threshold. Feasibility excludes the saturated extension of real arcsine. -/
theorem complementary_gluing {u v k : ℝ} (hu : 0<u) (hv : 0<v) (hk : 0<k) (hk1 : k<1) :
    let h := sqrt (1-k^2)
    let z := 1+u^2+v^2
    let t := 2*v^2/(z+sqrt (z^2-4*v^2))
    let φ := arctan (u/h)
    let a := arcsin (v*h/(k*sqrt (u^2+h^2)))
    t ≤ k^2 → (a-φ = π-a-φ ↔ k^2=t) := by
  intro h z t φ a adm
  have hh : 0<h := sqrt_pos.mpr (by nlinarith)
  have hs : h^2=1-k^2 := sq_sqrt (by nlinarith)
  let r := sqrt (u^2+h^2)
  have hr : 0<r := sqrt_pos.mpr (by positivity)
  have rs : r^2=u^2+h^2 := sq_sqrt (by positivity)
  let D := sqrt (z^2-4*v^2)
  have delta : z^2-4*v^2 = (z-2)^2+4*u^2 := by dsimp [z]; ring
  have ds : D^2=z^2-4*v^2 := sq_sqrt (by rw [delta]; positivity)
  have dn : 0 ≤ D := sqrt_nonneg _
  have gap : |z-2| < D := by
    apply (sq_lt_sq₀ (abs_nonneg _) dn).mp
    rw [sq_abs,ds,delta]; nlinarith [sq_pos_of_pos hu]
  have upper : k^2 < (z+D)/2 := by
    nlinarith [neg_le_abs (z-2),mul_pos (sub_pos.mpr hk1) (show 0<1+k by linarith)]
  have lower : t=(z-D)/2 := by
    apply (div_eq_iff (show z+D≠0 by dsimp [z]; positivity)).mpr
    nlinarith [ds]
  have product : (v*h)^2-(k*r)^2=(k^2-t)*(k^2-(z+D)/2) := by
    rw [mul_pow,mul_pow,rs,hs,lower]
    dsimp [z] at ds ⊢
    linear_combination ds/4
  have high : v*h/(k*r) ≤ 1 := by
    apply (div_le_one (mul_pos hk hr)).mpr
    apply (sq_le_sq₀ (mul_pos hv hh).le (mul_pos hk hr).le).mp
    exact sub_nonpos.mp (product.trans_le (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr adm) (sub_nonpos.mpr upper.le)))
  have coinc : a-φ = π-a-φ ↔ a=π/2 := by constructor <;> intro H <;> linarith
  rw [coinc]
  change arcsin (v*h/(k*r))=π/2 ↔ _
  rw [arcsin_eq_pi_div_two]
  constructor
  · intro reverse
    have eq := (div_eq_one_iff_eq (mul_pos hk hr).ne').mp (le_antisymm high reverse)
    rw [eq,sub_self] at product
    exact sub_eq_zero.mp ((mul_eq_zero.mp product.symm).resolve_right (sub_neg.mpr upper).ne)
  · intro eq
    have delta0 : (v*h)^2=(k*r)^2 := sub_eq_zero.mp (by simpa only [eq,sub_self,zero_mul] using product)
    have same := (sq_eq_sq₀ (mul_pos hv hh).le (mul_pos hk hr).le).mp delta0
    rw [same,div_self (mul_pos hk hr).ne']

/-- For a fixed sign-normalized angle and a nonnegative integer label,
the index equation and angular equation recover both endpoint coordinates. -/
theorem complementary_index {u v k A : ℝ} (hk : 0<k) (hk1 : k<1) (n : ℕ) :
    let h := sqrt (1-k^2)
    let d := speed k A
    let gap := K k-Floquet.E k
    let F := firstIntegral k A
    let E := secondIntegral k A
    let q := 2*n*gap+F-E
    (u=h*q/d ∧ v=k*(sin A+q*cos A/d)) ↔
      (u*d/h-F+E)/(2*gap)=n ∧ sin A+(u/h)*cos A=v/k := by
  intro h d gap F E q
  have hh : 0<h := sqrt_pos.mpr (by nlinarith)
  have hd : 0<d := speed_pos k hk hk1 A
  have hg : 0<gap := sub_pos.mpr (by simpa only [full_K,full_E] using (full k hk hk1).E_lt_K)
  have label : (u*d/h-F+E)/(2*gap)=n ↔ u=h*q/d := by
    dsimp only [q]
    field_simp
    constructor <;> intro H <;> linear_combination H
  constructor
  · intro H
    exact ⟨label.mpr H.1,(eliminate_displacement hh hk hd).mp ⟨q,H⟩⟩
  · rintro ⟨id,angle⟩
    have left := label.mp id
    refine ⟨left,?_⟩
    rw [left] at angle
    field_simp at angle ⊢
    linear_combination -angle

/-- The angular equation cancels the apparent singularity in the reconstructed
displacement. The bound is uniform all the way to modulus one. -/
theorem complementary_displacement_bound {u v k A : ℝ} (hu : 0<u) (hv : 0<v)
    (hk : 0<k) (hk1 : k<1) :
    let h := sqrt (1-k^2)
    sin A+(u/h)*cos A=v/k →
      (u*speed k A/h)^2 = u^2+(v-k*sin A)^2 ∧
      u*speed k A/h ≤ sqrt (u^2+(v+1)^2) := by
  intro h angle
  have hh : 0<h := sqrt_pos.mpr (by nlinarith)
  have hs : h^2=1-k^2 := sq_sqrt (by nlinarith)
  have ds : (speed k A)^2 = h^2 + k^2*cos A^2 := by
    change (sqrt (1-k^2*sin A^2))^2 = _
    rw [sq_sqrt (radicand_pos k hk hk1 A).le,hs,cos_sq']; ring
  have proj : u*k*cos A=h*(v-k*sin A) := by
    field_simp at angle
    linear_combination angle
  have identity : (u*speed k A/h)^2 = u^2+(v-k*sin A)^2 := by
    rw [div_pow,mul_pow,ds]
    field_simp
    linear_combination (u*k*cos A+h*(v-k*sin A))*proj
  refine ⟨identity,?_⟩
  apply (sq_le_sq₀ (div_pos (mul_pos hu (speed_pos k hk hk1 A)) hh).le (sqrt_nonneg _)).mp
  rw [identity,sq_sqrt (by positivity)]
  have lo : -(v+1) ≤ v-k*sin A := by nlinarith [mul_le_mul_of_nonneg_left (sin_le_one A) hk.le]
  have hi : v-k*sin A ≤ v+1 := by nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_sin A) hk.le]
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]

end SE2Inverse.ZeroHeading
