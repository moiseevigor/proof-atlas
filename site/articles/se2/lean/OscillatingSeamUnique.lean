import SE2Conjugate.OscillatingSeamModulus
import SE2Conjugate.OscillatingCellBound

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

/-- Recover the reduced seam data from the three coordinates of any candidate. -/
theorem oscillating_vzero_recover {U W σ k τ p : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (sign : σ^2=1) (n : ℕ) (hp : 0<p) (band : |p-2*n*K k|<K k)
    (target : oscillatingChart (core k hk.1 hk.2) σ (τ-p) p=(U,0,W)) :
    let ρ := arctan (-σ*W)
    let A := (n:ℝ)*π+ρ
    let J := core k hk.1 hk.2
    p=firstIntegral k A ∧ seamDrift A k / cos ρ=|U| ∧ J.s τ=0 ∧
      (p-J.eps p)*J.c τ=U*(k*J.c p) := by
  intro ρ A J
  let r := p-2*n*K k
  let a := amplitude k hk.1 hk.2 r
  let e := (-1:ℝ)^n
  have en : e≠0 := pow_ne_zero _ (by norm_num)
  have ea : |e|=1 := by simp [e,abs_pow]
  have F := integral_amplitude k hk.1 hk.2 r
  have negK := integral_half_shift hk (-(π/2))
  rw [show -(π/2)+π=π/2 by ring] at negK
  change K k=firstIntegral k (-(π/2))+2*K k at negK
  have ord := firstIntegral_strictMono k hk.1 hk.2
  obtain ⟨lo,hi⟩ := abs_lt.mp band
  have inside : a∈Ioo (-(π/2)) (π/2) := by
    constructor <;> apply ord.lt_iff_lt.mp
    · change firstIntegral k _ < firstIntegral k (amplitude k _ _ r);rw [F];dsimp [r];linarith
    · change firstIntegral k (amplitude k _ _ r)<K k;rw [F];exact hi
  have cospos := cos_pos_of_mem_Ioo inside
  have amp : amplitude k hk.1 hk.2 p=a+n*π := by
    convert amplitude_half_turns hk r n using 2; dsimp [r];ring
  have cp : J.c p=e*cos a := by change cos (amplitude k _ _ p)=_;rw [amp,cos_add_nat_mul_pi]
  have sp : J.s p=e*sin a := by change sin (amplitude k _ _ p)=_;rw [amp,sin_add_nat_mul_pi]
  have den := mul_ne_zero hk.1.ne' (cp ▸ mul_ne_zero en cospos.ne')
  change oscillatingChart J σ (τ-p) p=(U,0,W) at target
  unfold oscillatingChart at target
  simp only [sub_add_cancel,Prod.mk.injEq] at target
  obtain ⟨x,y,w⟩ := target
  change -σ*J.toJacobiFull.oscillatingF2 p*J.s τ/(k*J.c p)=0 at y
  have snzero : J.s τ=0 := by
    have snon : σ≠0 := by intro z;rw [z] at sign;norm_num at sign
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp y).resolve_right den)).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr snon) (J.toJacobiFull.oscillating_f2_positive hp).ne')
  have dn : J.d τ=1 := by have H := J.sd τ;rw [snzero] at H;nlinarith [J.d_pos τ]
  have unit : |J.c τ|=1 := by
    have H := J.sc τ;rw [snzero] at H
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs];nlinarith)
  rw [sp,cp,dn,mul_one] at w
  have tanEq : tan a= -σ*W := by
    rw [tan_eq_sin_div_cos];apply (div_eq_iff cospos.ne').mpr
    have h := (div_eq_iff (mul_ne_zero en cospos.ne')).mp w
    apply mul_left_cancel₀ en
    linear_combination -σ*h - (e*sin a)*sign
  have angle : a=ρ := by rw [←arctan_tan inside.1 inside.2,tanEq]
  have ampA : amplitude k hk.1 hk.2 p=A := by rw [amp,angle];dsimp [A];ring
  have time : p=firstIntegral k A := by rw [←ampA,integral_amplitude]
  change (p-J.eps p)*J.c τ/(k*J.c p)=U at x
  have space := (div_eq_iff den).mp x
  refine ⟨time,?_,snzero,space⟩
  have qpos : 0<p-J.eps p := J.toJacobiFull.toJacobiInit.q_pos hp
  have absEq := congrArg abs space
  simp only [abs_mul,abs_of_pos qpos,unit,mul_one,abs_of_pos hk.1,cp,ea,one_mul,abs_of_pos cospos] at absEq
  change (firstIntegral k A-secondIntegral k A)/k/cos ρ=_
  rw [←time,←angle]
  have eps : J.eps p=secondIntegral k A := by change secondIntegral k (amplitude k _ _ p)=_;rw [ampA]
  rw [←eps]
  apply (div_eq_iff cospos.ne').mpr
  apply (div_eq_iff hk.1.ne').mpr
  linarith only [absEq]

/-- At fixed rotation sign there is exactly one normalized midpoint,
modulus and half-time reaching the specified seam target in this cell. -/
theorem oscillating_vzero_unique_source {U W σ : ℝ} (target : U≠0) (sign : σ^2=1)
    (n : ℕ) (cell : 0<n) :
    ∃! z : ℝ×ℝ×ℝ, ∃ hk : z.1∈Ioo (0:ℝ) 1,
      let J := core z.1 hk.1 hk.2
      z.2.1∈Ico 0 (4*J.K) ∧ 0<z.2.2 ∧ |z.2.2-2*n*J.K|<J.K ∧
      oscillatingChart J σ (z.2.1-z.2.2) z.2.2=(U,0,W) := by
  obtain ⟨k,hk,τ,p,phase,hp,band,_,hit⟩ := oscillating_vzero_chart_exists (W:=W) target sign n cell
  refine ⟨(k,τ,p),⟨hk,phase,hp,band,hit⟩,?_⟩
  rintro ⟨j,v,t⟩ ⟨hj,phase',ht,band',hit'⟩
  have a := oscillating_vzero_recover hk sign n hp band hit
  have b := oscillating_vzero_recover hj sign n ht band' hit'
  let ρ := arctan (-σ*W)
  have unique := oscillating_seam_unique_modulus (show ρ∈Ioo (-(π/2)) (π/2) from
    ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩) target n cell
  have same := unique.unique ⟨hj,b.2.1⟩ ⟨hk,a.2.1⟩
  change j=k at same
  subst j
  have time : t=p := b.1.trans a.1.symm
  subst t
  let J := core k hk.1 hk.2
  have cosEq : J.c v=J.c τ := mul_left_cancel₀ (J.toJacobiFull.toJacobiInit.q_pos hp).ne'
    (b.2.2.2.trans a.2.2.2.symm)
  have circ : (k*J.s τ)^2+(k*J.c τ)^2=k^2 := by rw [mul_pow,mul_pow,←mul_add];nlinarith [J.sc τ]
  have normalized := signed_phase hk circ
  have mid : v=τ := normalized.unique ⟨phase',congrArg (k*·) (b.2.2.1.trans a.2.2.1.symm),congrArg (k*·) cosEq⟩
    ⟨phase,rfl,rfl⟩
  rw [mid]

end JacobiConcrete.Winding
