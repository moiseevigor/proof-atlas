import SE2Conjugate.ProjectionColumns

noncomputable section
namespace SE2Fold

def projectionBracket (L x t y : ℝ) :=
  L^2 + L*y*(1-t+t*x) + L*t + y*t*x

/-- The extra factor from the squared projection columns is the manuscript bracket,
with an explicit scale. No expansion of the certificate polynomial is needed. -/
theorem projection_factor_scale {L x t g s : ℝ} (hL : 0 < L) (circle : s^2=1-g^2) :
    projectionFactor (1/(1+L)) (g*(1-x)) (g*(1+x*t/L)) (-g) s * (L*(1+L)) =
      g*x*projectionBracket L x t (g^2) := by
  unfold projectionFactor projectionBracket
  rw [circle]
  field_simp [hL.ne',show 1+L ≠ 0 by positivity]
  ring

theorem projection_columns_certificate {L x t g s d : ℝ} (hL : 0 < L)
    (circle : s^2=1-g^2) (speed : d^2=1-1/(1+L)+(1/(1+L))*g^2) :
    let m := 1/(1+L)
    let a := g*(1-x)
    let b := g*(1+x*t/L)
    let K := modulusColumn m a b (-g) (s^2) (d^2)
    let A := amplitudeColumn m a b (-g) (s^2) (d^2)
    (K.1*A.2-A.1*K.2)*L^4*(1+L)^2 =
      -2*m*d^2*g^3*x^2*projectionBracket L x t (g^2)*P L x t (g^2) := by
  intro m a b K A
  have C : s^2=1-(-g)^2 := by rw [circle]; ring
  have D : d^2=1-m+m*(-g)^2 := by dsimp [m]; rw [speed]; ring
  have det := projection_factorization m a b (-g) s d C D
  change K.1*A.2-A.1*K.2 = _ at det
  rw [det]
  calc
    _ = (-2*m*d^2)*(projectionFactor m a b (-g) s*(L*(1+L)))*
          (Q a b (-g) s m*L^3*(1+L)) := by ring
    _ = _ := by
      rw [projection_factor_scale hL circle, Q_scale hL circle]
      ring

end SE2Fold

namespace JacobiConcrete
open Set Real SE2Fold

/-- Exact factorization for the two squared observables, with the column scales
left visible. The derivative columns here are ordered (k,A). -/
theorem square_projection_certificate {k A L x t g : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hL : 0 < L) (hm : k^2=1/(1+L)) (hc : cos A = -g)
    (ha : edgeFactorA k A = g*(1-x)) (hb : edgeFactorB k A = g*(1+x*t/L))
    (hs : sin A ≠ 0) (he : secondIntegral k A ≠ 0)
    (hq : firstIntegral k A-secondIntegral k A ≠ 0)
    (na : edgeFactorA k A ≠ 0) (nb : edgeFactorB k A ≠ 0)
    (nz : coordZ (k^2) (edgeFactorA k A) (edgeFactorB k A) ≠ 0) :
    let m := k^2
    let a := edgeFactorA k A
    let b := edgeFactorB k A
    let d := speed k A
    let zK := k*(1-m)*(d^2*(a+cos A)*(b+cos A))
    let zA := d^2*sin A
    let det := deriv (fun v => amplitudeU2 v A) k * deriv (amplitudeH2 k) A -
      deriv (amplitudeU2 k) A * deriv (fun v => amplitudeH2 v A) k
    det * L^4*(1+L)^2 =
      amplitudeU2 k A * amplitudeH2 k A *
        (-2*m*d^2*g^3*x^2*projectionBracket L x t (g^2)*P L x t (g^2)) /
        (coordZ m a b*(a*b)*zK*zA) := by
  intro m a b d zK zA det
  let K := modulusColumn m a b (cos A) (sin A^2) (d^2)
  let C := amplitudeColumn m a b (cos A) (sin A^2) (d^2)
  have circ : sin A^2=1-g^2 := by
    have H := sin_sq_add_cos_sq A
    rw [hc] at H
    nlinarith only [H]
  have sp : d^2=1-1/(1+L)+(1/(1+L))*g^2 := by
    dsimp only [d]
    rw [speed_sq k A hk.1 hk.2, circ, hm]
    ring
  have fact : (K.1*C.2-C.1*K.2)*L^4*(1+L)^2 =
      -2*m*d^2*g^3*x^2*projectionBracket L x t (g^2)*P L x t (g^2) := by
    dsimp only [K,C,m,a,b]
    rw [hm,ha,hb,hc]
    exact projection_columns_certificate hL circ sp
  obtain ⟨uk,vk⟩ := projection_modulus_rates hk hs he hq na nb nz
  obtain ⟨ua,va⟩ := projection_amplitude_rates hk hs he hq na nb nz
  have H : det = amplitudeU2 k A * amplitudeH2 k A * (K.1*C.2-C.1*K.2) /
      (coordZ m a b*(a*b)*zK*zA) := by
    dsimp only [det]
    rw [(uk : HasDerivAt _ _ _).deriv,(vk : HasDerivAt _ _ _).deriv,
        (ua : HasDerivAt _ _ _).deriv,(va : HasDerivAt _ _ _).deriv]
    dsimp only [a,b,K,C,d,m,zK,zA]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [H,← fact]
  ring

end JacobiConcrete
