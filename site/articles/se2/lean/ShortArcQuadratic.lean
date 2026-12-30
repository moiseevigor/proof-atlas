import SE2Conjugate.PhysicalCriticalOrder

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real Set JacobiConcrete

theorem short_arc_product_square {m c s d : ℝ} (circle : c^2+s^2=m) (rot : d^2+s^2=1) :
    (s*d)^2=m*(1-m)+(2*m-1)*c^2-c^4 := by
  linear_combination s^2*rot + (1-s^2-m+c^2)*circle

theorem short_arc_ratio {m c₀ c₁ s₀ s₁ d₀ d₁ : ℝ}
    (c0 : c₀^2+s₀^2=m) (c1 : c₁^2+s₁^2=m)
    (d0 : d₀^2+s₀^2=1) (d1 : d₁^2+s₁^2=1)
    (hs : s₀*d₀+s₁*d₁≠0) :
    (c₀-c₁)*((c₀+c₁)*(1-2*m+c₀^2+c₁^2)/(s₀*d₀+s₁*d₁))=s₁*d₁-s₀*d₀ := by
  field_simp [hs]
  linear_combination short_arc_product_square c0 d0 - short_arc_product_square c1 d1

def shortArcPolynomial (h g χ ω β z : ℝ) :=
  h-g*ω+(-g*(β-1)-χ*ω)*z-χ*β*z^2

theorem short_arc_factor {m c₀ c₁ s₀ s₁ d₀ d₁ B r : ℝ}
    (c0 : c₀^2+s₀^2=m) (c1 : c₁^2+s₁^2=m)
    (d0 : d₀^2+s₀^2=1) (d1 : d₁^2+s₁^2=1)
    (base : c₀-c₁=B) (rate : B*r=s₁*d₁-s₀*d₀) (z ω β : ℝ) :
    let χ := c₀*c₁
    let g := s₀*d₀+c₀*r
    let h := r^2+1-2*m+c₀^2+χ+c₁^2
    regularLevelNumerator m (B*z) s₀ c₀ d₀ s₁ c₁ d₁ (B*(ω+β*z)) =
      B^2*shortArcPolynomial h g χ ω β z := by
  intro χ g h
  have gamma : c₁*s₀*d₀-c₀*s₁*d₁= -B*g := by
    dsimp [g]; linear_combination c₀*rate - s₀*d₀*base
  have lam : χ*(4*m-2-c₀^2-c₁^2)+2*(m*(1-m)-s₀*d₀*s₁*d₁)=B^2*h := by
    dsimp [h,χ]
    rw [show B^2*(r^2+1-2*m+c₀^2+c₀*c₁+c₁^2)=(B*r)^2+B^2*(1-2*m+c₀^2+c₀*c₁+c₁^2) by ring,rate,← base]
    linear_combination -short_arc_product_square c0 d0 - short_arc_product_square c1 d1
  unfold regularLevelNumerator
  change _ - _ * (c₁*s₀*d₀-c₀*s₁*d₁) - (χ*_-(c₁*s₀*d₀-c₀*s₁*d₁))*_ = _
  rw [lam,gamma]; unfold shortArcPolynomial; ring

/-- Physical short-arc critical test, including either endpoint flip. -/
theorem short_arc_stationary (I : Trial) {t : ℝ} (low : -(π/2)<t/2)
    (high : t/2<π/2) (heading : sin I.θ≠0) (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I t
    let u := t/2
    let v := u-I.θ
    let q := sin u*cos u
    let p := sin v*cos v
    let χ := T.f*T.g
    let r := (T.f+T.g)*(1-2*T.m+T.f^2+T.g^2)/(q+p)
    let g := q+T.f*r
    let h := r^2+1-2*T.m+T.f^2+χ+T.g^2
    let β := 4*Floquet.E (sqrt T.m)/Seam.cellDrift T.m
    let ω := (forwardSecondIncrement T adm-β*T.residual adm)/T.B
    q+p≠0 → (deriv (fun ν => I.slopeLevel (angleTrial I ν).z) t=0 ↔
      shortArcPolynomial h g χ ω β (T.A/T.B)=0) := by
  intro T u v q p χ r g h β ω nonzero
  obtain ⟨bf,c0,c1⟩ := angle_circles T adm.1
  rw [show arctan T.z=t/2 from arctan_tan low high] at c0 c1
  have B : T.B≠0 := div_ne_zero adm.1 T.h_pos.ne'
  have L := ((T.residual_range adm).1.trans (T.residual_range adm).2).ne'
  have rate := short_arc_ratio c0 c1 (cos_sq_add_sin_sq u) (cos_sq_add_sin_sq v) nonzero
  rw [bf] at rate
  have factor := short_arc_factor c0 c1 (cos_sq_add_sin_sq u) (cos_sq_add_sin_sq v) bf rate (T.A/T.B) ω β
  have ax : T.B*(T.A/T.B)=T.A := by field_simp
  have W : T.B*(ω+β*(T.A/T.B))=forwardSecondIncrement T adm+4*I.slopeLevel T.z*Floquet.E (sqrt T.m) := by
    have eq : I.slopeLevel T.z=T.physicalLevel adm := by unfold Trial.slopeLevel; exact dif_pos adm
    rw [eq]; dsimp only [ω,β,Trial.physicalLevel];field_simp [B,L];ring
  rw [ax,W] at factor
  have phys : physicalNumerator I t = T.B^2*shortArcPolynomial h g χ ω β (T.A/T.B) := by
    unfold physicalNumerator; rw [dif_pos adm];exact factor
  rw [(canonical_physical_derivative I low high heading adm).deriv,phys]
  simp [(multiplier_factors I adm).2,B]

end SE2Inverse.Trial.Chart
