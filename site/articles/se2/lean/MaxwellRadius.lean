import SE2Conjugate.MaxwellHeading

noncomputable section
namespace JacobiCore
open Real

private theorem radius_balance (m x y q r a : ℝ)
    (root : q^2*(1-x)=(1-m*x)*x) (den : 1-m*x*y≠0)
    (spatial : r*(1-m*x*y)=q^2*(1-m*y))
    (heading : a*(1-m*x*y)=m*x*(1-y)) : r=q^2+a-m*x := by
  apply mul_right_cancel₀ den
  linear_combination spatial - heading - m*y*root

/-- The equation f₁=0 eliminates the squared drift at a Maxwell time. -/
theorem maxwell_root_square (J : JacobiCore) (p : ℝ)
    (hf : J.toJacobiFull.toJacobiData.f1 p=0) :
    (J.toJacobiFull.toJacobiData.q p)^2*(1-J.s p^2)=
      (1-J.k^2*J.s p^2)*J.s p^2 := by
  let q := J.toJacobiFull.toJacobiData.q p
  let w := J.k^2*J.s p^2
  have Dp := J.sd p
  have root0 : J.c p*q= -(J.d p*J.s p) := by
    change J.c p*(J.eps p-p)-J.d p*J.s p=0 at hf
    dsimp [q,JacobiData.q]; change J.c p*(p-J.eps p)=_
    linear_combination -hf
  change q^2*(1-J.s p^2)=(1-w)*J.s p^2
  rw [show 1-J.s p^2=J.c p^2 by linarith [J.sc p],show 1-w=J.d p^2 from Dp.symm]
  linear_combination (q*J.c p-J.d p*J.s p)*root0

/-- At a Maxwell root the radius depends only on the modulus, time and heading.
The common denominator drops out by the defining equation of the root. -/
theorem maxwell_radius_identity (J : JacobiCore) (σ τ p α : ℝ) (hσ : σ^2=1)
    (hα : α∈Set.Ioo 0 (π/2))
    (hf : J.toJacobiFull.toJacobiData.f1 p=0)
    (hθ : J.toJacobiFull.endpointTheta (τ-p) (2*J.k*p)=2*α) :
    (J.radius σ (τ-p) (2*J.k*p))^2 =
      4*((J.toJacobiFull.toJacobiData.q p)^2 + sin α^2 - J.k^2*J.s p^2) := by
  let F := J.toJacobiFull
  let ψ := τ-p
  let t := 2*J.k*p
  let X := F.endpointX σ ψ t
  let Y := F.endpointY σ ψ t
  let W := tan α
  let q := F.toJacobiData.q p
  let w := J.k^2*J.s p^2
  let T := 1-w*J.s τ^2
  have dn := (J.d_pos p).ne'
  have ca := cos_pos_of_mem_Ioo (show α∈Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [hα.1,pi_pos],hα.2⟩)
  have atlas := J.half_angle_atlas σ τ p
  change ((-(Y-X*tan (F.endpointTheta ψ t/2))/2,-(X+Y*tan (F.endpointTheta ψ t/2))/2),_) = _ at atlas
  change F.endpointTheta ψ t=2*α at hθ
  rw [hθ,show 2*α/2=α by ring,hf] at atlas
  have U := congrArg (fun z : (ℝ×ℝ)×ℝ => z.1.1) atlas
  have V := congrArg (fun z : (ℝ×ℝ)×ℝ => z.1.2) atlas
  have angle := congrArg Prod.snd atlas
  change W= -J.k*J.s p*J.c τ/J.d p at angle
  change -(Y-X*W)/2=σ*(q*J.d τ/J.d p) at U
  change -(X+Y*W)/2=σ*(J.k*0*J.s τ/J.d p) at V
  simp only [mul_zero,zero_mul,zero_div] at V
  have Wd : W^2*J.d p^2=w*J.c τ^2 := by rw [angle]; dsimp [w]; field_simp [dn]
  have Dp := J.sd p
  have Dt := J.sd τ
  have circ := J.sc τ
  have Wden : (1+W^2)*J.d p^2=T := by
    dsimp [T,w] at *
    linear_combination Wd + Dp + J.k^2*J.s p^2*circ
  have tpos : 0<T := by rw [← Wden]; positivity
  have radius : (J.radius σ ψ t)^2=X^2+Y^2 := Real.sq_sqrt (by positivity)
  have space : ((J.radius σ ψ t)^2/4)*T=q^2*(1-J.k^2*J.s τ^2) := by
    rw [radius,← Wden,← Dt]
    calc
      _ = ((-(Y-X*W)/2)^2+(-(X+Y*W)/2)^2)*J.d p^2 := by ring
      _ = _ := by rw [U,V]; field_simp [dn]; linear_combination q^2*J.d τ^2*hσ
  have trig : sin α^2*(1+W^2)=W^2 := by
    dsimp [W]; rw [tan_eq_sin_div_cos]; field_simp [ca.ne']
    linear_combination sin α^2*(sin_sq_add_cos_sq α)
  have heading : sin α^2*T=w*(1-J.s τ^2) := by
    rw [← Wden,← mul_assoc,trig,Wd]
    linear_combination w*circ
  have root := J.maxwell_root_square p hf
  have result := radius_balance (J.k^2) (J.s p^2) (J.s τ^2) q ((J.radius σ ψ t)^2/4)
    (sin α^2) root tpos.ne' space heading
  change (J.radius σ ψ t)^2=4*(q^2+sin α^2-w)
  dsimp only [w]; linarith

theorem maxwell_radius_strict (J : JacobiCore) (σ τ p α : ℝ) (hσ : σ^2=1)
    (hp : 0<p) (hα : α∈Set.Ioo 0 (π/2))
    (hf : J.toJacobiFull.toJacobiData.f1 p=0)
    (hθ : J.toJacobiFull.endpointTheta (τ-p) (2*J.k*p)=2*α) :
    4*sin α^2 < (J.radius σ (τ-p) (2*J.k*p))^2 := by
  rw [J.maxwell_radius_identity σ τ p α hσ hα hf hθ]
  let q := J.toJacobiFull.toJacobiData.q p
  let x := J.s p^2
  let m := J.k^2
  have eq := J.maxwell_root_square p hf
  change q^2*(1-x)=(1-m*x)*x at eq
  have qp : 0<q := J.toJacobiFull.q_pos hp
  have xp : 0<x := by
    have nonneg : 0≤x := sq_nonneg _
    by_contra! h
    rw [le_antisymm h nonneg] at eq
    nlinarith [sq_pos_of_pos qp]
  have complement : 0≤1-x := by dsimp [x]; nlinarith [J.sc p,sq_nonneg (J.c p)]
  have km : 0<1-m := by dsimp [m]; nlinarith [J.k_pos,J.k_lt_one]
  have excess : m*x<q^2 := by
    by_contra! h
    have := mul_nonneg (sub_nonneg.mpr h) complement
    nlinarith [mul_pos km xp]
  change 4*sin α^2<4*(q^2+sin α^2-m*x)
  linarith

end JacobiCore
