import SE2Conjugate.FloquetGeometry
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real Set JacobiConcrete

/-- F−E in the paper's squared-modulus convention m=k². -/
def shortPrimitive (m φ : ℝ) := firstIntegral (sqrt m) φ-secondIntegral (sqrt m) φ

/-- Differentiate the incomplete integral in both variables along a path. -/
theorem short_primitive_rate {m φ : ℝ → ℝ} {md φd t : ℝ}
    (hm : m t ∈ Ioo (0:ℝ) 1) (M : HasDerivAt m md t) (P : HasDerivAt φ φd t) :
    let k := sqrt (m t)
    let d := speed k (φ t)
    let s := sin (φ t)
    let c := cos (φ t)
    HasDerivAt (fun v => shortPrimitive (m v) (φ v))
      ((secondIntegral k (φ t)-s*c/d)/(2*(1-m t))*md + m t*s^2/d*φd) t := by
  intro k d s c
  have K : 0<k := sqrt_pos.mpr hm.1
  have sq : k^2=m t := sq_sqrt hm.1.le
  have K1 : k<1 := by nlinarith only [sq,hm.2,K]
  have den : 1-k^2≠0 := by linarith only [sq,hm.2]
  have nd := (speed_pos k K K1 (φ t)).ne'
  have path : HasDerivAt (fun v => (sqrt (m v),φ v)) (md/(2*k),φd) t :=
    HasDerivAt.prodMk (M.sqrt hm.1.ne') P
  have F := (hasStrictFDerivAt_firstIntegral k (φ t) K K1).hasFDerivAt.comp_hasDerivAt t path
  have E := (hasStrictFDerivAt_secondIntegral k (φ t) K K1).hasFDerivAt.comp_hasDerivAt t path
  apply (F.sub E).congr_deriv
  simp only [integralDifferential_apply]
  dsimp only [firstModulusPrimitive,secondModulusPrimitive,boundaryTerm,weight,d,s,c]
  rw [←sq]
  field_simp [K.ne',den,nd]
  have D := speed_sq k (φ t) K K1
  grind

/-- On a principal-angle chart, eliminate the amplitude velocity using the
signed sine velocity. Only the signed cosine must be nonzero. -/
theorem short_endpoint_rate {m φ : ℝ → ℝ} {md φd t : ℝ}
    (hm : m t ∈ Ioo (0:ℝ) 1) (M : HasDerivAt m md t) (P : HasDerivAt φ φd t)
    (axis : HasDerivAt (fun v => sqrt (m v)*sin (φ v)) (speed (sqrt (m t)) (φ t)/2) t)
    (nc : cos (φ t) ≠ 0) :
    let k := sqrt (m t)
    let d := speed k (φ t)
    let s := k*sin (φ t)
    let c := k*cos (φ t)
    HasDerivAt (fun v => shortPrimitive (m v) (φ v))
      (s^2/(2*c) + md/(2*(1-m t))*(secondIntegral k (φ t)-s*d/c)) t := by
  intro k d s c
  have K : 0<k := sqrt_pos.mpr hm.1
  have sq : k^2=m t := sq_sqrt hm.1.le
  have K1 : k<1 := by nlinarith only [sq,hm.2,K]
  have den : 1-k^2≠0 := by linarith only [sq,hm.2]
  have nd := (speed_pos k K K1 (φ t)).ne'
  have H := ((M.sqrt hm.1.ne').mul ((hasDerivAt_sin (φ t)).comp t P)).unique axis
  change md/(2*k)*sin (φ t)+k*(cos (φ t)*φd)=d/2 at H
  have velocity : φd = (k*d-md*sin (φ t))/(2*k^2*cos (φ t)) := by
    apply (eq_div_iff (by positivity)).mpr
    field_simp [K.ne'] at H
    linear_combination H
  apply (short_primitive_rate hm M P).congr_deriv
  dsimp only [s,c,d] at *
  rw [←sq,velocity]
  field_simp [K.ne',nc,nd,den]
  have D := speed_sq k (φ t) K K1
  have circle := sin_sq_add_cos_sq (φ t)
  grind

def unwrappedLevel (A m φ₀ φ₁ : ℝ → ℝ) (t : ℝ) :=
  (A t-(shortPrimitive (m t) (φ₁ t)-shortPrimitive (m t) (φ₀ t))) /
    Floquet.length (sqrt (m t))

/-- Differentiate the level of a smooth unwrapped endpoint pair.
The endpoint velocities are the principal-axis sine velocities. -/
theorem unwrapped_level_rate {A m φ₀ φ₁ : ℝ → ℝ} {md v₀ v₁ t : ℝ}
    (hm : m t ∈ Ioo (0:ℝ) 1) (M : HasDerivAt m md t)
    (P₀ : HasDerivAt φ₀ v₀ t) (P₁ : HasDerivAt φ₁ v₁ t) :
    let k := sqrt (m t)
    let L := Floquet.length k
    let s (φ : ℝ → ℝ) := k*sin (φ t)
    let c (φ : ℝ → ℝ) := k*cos (φ t)
    let d (φ : ℝ → ℝ) := speed k (φ t)
    let B := c φ₀-c φ₁
    let S := s φ₀*d φ₀/c φ₀ - s φ₁*d φ₁/c φ₁
    let Δ := secondIntegral k (φ₁ t)-secondIntegral k (φ₀ t)
    let N := unwrappedLevel A m φ₀ φ₁
    HasDerivAt A (B/2) t →
    HasDerivAt (fun v => sqrt (m v)*sin (φ₀ v)) (d φ₀/2) t →
    HasDerivAt (fun v => sqrt (m v)*sin (φ₁ v)) (d φ₁/2) t →
    cos (φ₀ t) ≠ 0 → cos (φ₁ t) ≠ 0 → L ≠ 0 →
    HasDerivAt N ((-(m t*B)/(2*c φ₀*c φ₁) -
      md/(2*(1-m t))*(S+Δ+4*N t*Floquet.E k))/L) t := by
  intro k L s c d B S Δ N along axis₀ axis₁ nc₀ nc₁ nl
  have K : 0<k := sqrt_pos.mpr hm.1
  have sq : k^2=m t := sq_sqrt hm.1.le
  have K1 : k<1 := by nlinarith only [sq,hm.2,K]
  have C₀ : c φ₀ ≠ 0 := mul_ne_zero K.ne' nc₀
  have C₁ : c φ₁ ≠ 0 := mul_ne_zero K.ne' nc₁
  have circle (φ : ℝ → ℝ) : (s φ)^2=m t-(c φ)^2 := by
    dsimp only [s,c]
    linear_combination k^2*sin_sq_add_cos_sq (φ t)+sq
  have const : B/2 - ((s φ₁)^2/(2*c φ₁)-(s φ₀)^2/(2*c φ₀)) =
      -(m t*B)/(2*c φ₀*c φ₁) := by
    rw [circle,circle]
    dsimp only [B]
    field_simp [C₀,C₁];ring
  have X₀ := short_endpoint_rate hm M P₀ axis₀ nc₀
  have X₁ := short_endpoint_rate hm M P₁ axis₁ nc₁
  have drift := (Floquet.length_derivative (show k ∈ Ioo (0:ℝ) 1 from ⟨K,K1⟩)).1.comp t (M.sqrt hm.1.ne')
  have Ld : HasDerivAt (fun v => Floquet.length (sqrt (m v))) (2*Floquet.E k*md/(1-m t)) t := by
    apply drift.congr_deriv
    change 4*k*Floquet.E k/(1-k^2)*(md/(2*k))=_
    rw [←sq]
    field_simp [K.ne'];ring
  apply ((along.sub (X₁.sub X₀)).div Ld nl).congr_deriv
  let Q := shortPrimitive (m t) (φ₁ t)-shortPrimitive (m t) (φ₀ t)
  change ((B/2-(((s φ₁)^2/(2*c φ₁)+md/(2*(1-m t))*(secondIntegral k (φ₁ t)-s φ₁*d φ₁/c φ₁))-
    ((s φ₀)^2/(2*c φ₀)+md/(2*(1-m t))*(secondIntegral k (φ₀ t)-s φ₀*d φ₀/c φ₀))))*L -
    (A t-Q)*(2*Floquet.E k*md/(1-m t)))/L^2=_
  change _ = (-(m t*B)/(2*c φ₀*c φ₁)-md/(2*(1-m t))*(S+Δ+4*((A t-Q)/L)*Floquet.E k))/L
  rw [←const]
  dsimp only [S,Δ]
  field_simp [nl,C₀,C₁,show 1-m t ≠ 0 by linarith only [hm.2]]
  ring

end SE2Inverse.Trial.Chart
