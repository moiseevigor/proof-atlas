import SE2Conjugate.OscillatingUSeamSource

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

/-- Recover the adverse scalar level from any source in the open cell. -/
theorem oscillating_adverse_recover {w V σ k τ p : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hw : 0≤w) (sign : σ^2=1) (n : ℕ) (hn : 0<n) (hp : 0<p) (band : |p-2*n*K k|<K k)
    (target : oscillatingChart (core k hk.1 hk.2) σ (τ-p) p=(0,V,σ*w)) :
    let A := n*π-arctan (w/sqrt (1-k^2))
    let J := core k hk.1 hk.2
    p=firstIntegral k A ∧ adverseSeamLevel n w k=|V| ∧ J.c τ=0 ∧
      -σ*((-1:ℝ)^n*|V|)*J.s τ=V := by
  intro A J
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
  change oscillatingChart J σ (τ-p) p=(0,V,σ*w) at target
  unfold oscillatingChart at target
  simp only [sub_add_cancel,Prod.mk.injEq] at target
  obtain ⟨x,y,z⟩ := target
  have cz : J.c τ=0 := by
    change (p-J.eps p)*J.c τ/(k*J.c p)=0 at x
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp x).resolve_right den)).resolve_left
      (J.toJacobiFull.toJacobiInit.q_pos hp).ne'
  let h := sqrt (1-k^2)
  have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have hpos : 0<h := sqrt_pos.mpr delta
  have ss : J.s τ^2=1 := by have H := J.sc τ;rw [cz] at H;linarith
  have ds : J.d τ=h := by
    apply (sq_eq_sq₀ (J.d_pos _).le hpos.le).mp
    have H := J.sd τ;rw [ss,mul_one] at H
    exact H.trans (sq_sqrt delta.le).symm
  have sig : σ≠0 := by intro Z;rw [Z] at sign;norm_num at sign
  rw [sp,cp,ds] at z
  have tangent : tan a= -(w/h) := by
    rw [tan_eq_sin_div_cos]
    field_simp [cospos.ne',hpos.ne']
    have H := (div_eq_iff (mul_ne_zero en cospos.ne')).mp z
    apply mul_left_cancel₀ (mul_ne_zero sig en)
    linear_combination -H
  have angle : a= -arctan (w/h) := by rw [←arctan_tan inside.1 inside.2,tangent,arctan_neg]
  have ampA : amplitude k hk.1 hk.2 p=A := by rw [amp,angle];dsimp [A,h];ring
  have time : p=firstIntegral k A := by rw [←ampA,integral_amplitude]
  have fact := oscillating_adverse_factor hk w n
  change (k^2*cos A*sin A+speed k A*(firstIntegral k A-secondIntegral k A))/(k*cos A)=e*adverseSeamLevel n w k at fact
  change -σ*(k^2*cos (amplitude k _ _ p)*sin (amplitude k _ _ p)+speed k (amplitude k _ _ p)*
    (p-secondIntegral k (amplitude k _ _ p)))*J.s τ/(k*cos (amplitude k _ _ p))=V at y
  rw [ampA,time] at y
  have signed : -σ*(e*adverseSeamLevel n w k)*J.s τ=V := by rw [←fact];linear_combination y
  have pos : 0 < adverseSeamLevel n w k := by
    obtain ⟨u,hu,uk⟩ := exists_between hk.1
    have U : u∈Ioo (0:ℝ) 1 := ⟨hu,uk.trans hk.2⟩
    apply lt_of_le_of_lt _ (oscillating_adverse_level_increasing hw n hn U hk uk)
    apply le_of_tendsto (oscillating_adverse_limits hw n hn).1
    filter_upwards [Ioo_mem_nhdsGT hu] with j hj
    exact (oscillating_adverse_level_increasing hw n hn ⟨hj.1,hj.2.trans U.2⟩ U hj.2).le
  have us : |J.s τ|=1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,ss];norm_num)
  have sg : |σ|=1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,sign];norm_num)
  have level := congrArg abs signed
  simp only [abs_mul,abs_neg,sg,ea,us,one_mul,mul_one,abs_of_pos pos] at level
  exact ⟨time,level,cz,level ▸ signed⟩

/-- Exactly one normalized oscillating chart source reaches the adverse
seam target for each positive cell and fixed rotation sign. -/
theorem oscillating_adverse_unique_source {w V σ : ℝ} (hw : 0≤w) (target : V≠0)
    (sign : σ^2=1) (n : ℕ) (cell : 0<n) :
    ∃! z : ℝ×ℝ×ℝ, ∃ hk : z.1∈Ioo (0:ℝ) 1,
      let J := core z.1 hk.1 hk.2
      z.2.1∈Ico 0 (4*J.K) ∧ 0<z.2.2 ∧ |z.2.2-2*n*J.K|<J.K ∧
      oscillatingChart J σ (z.2.1-z.2.2) z.2.2=(0,V,σ*w) := by
  obtain ⟨k,hk,τ,p,lo,hi,hp,band,hit⟩ := oscillating_adverse_chart_exists hw target sign n cell
  refine ⟨(k,τ,p),⟨hk,⟨lo,hi⟩,hp,band,hit⟩,?_⟩
  rintro ⟨j,v,t⟩ ⟨hj,phase',ht,band',hit'⟩
  have a := oscillating_adverse_recover hk hw sign n cell hp band hit
  have b := oscillating_adverse_recover hj hw sign n cell ht band' hit'
  have unique := oscillating_adverse_unique_modulus hw (abs_pos.mpr target) n cell
  have same := unique.unique ⟨hj,b.2.1⟩ ⟨hk,a.2.1⟩
  change j=k at same
  subst j
  have time : t=p := b.1.trans a.1.symm
  subst t
  let J := core k hk.1 hk.2
  have sig : σ≠0 := by intro Z; rw [Z] at sign; norm_num at sign
  have coeff : -σ*((-1:ℝ)^n*|V|)≠0 := mul_ne_zero (neg_ne_zero.mpr sig)
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (abs_pos.mpr target).ne')
  have snEq : J.s v=J.s τ := mul_left_cancel₀ coeff (b.2.2.2.trans a.2.2.2.symm)
  have circ : (k*J.s τ)^2+(k*J.c τ)^2=k^2 := by rw [mul_pow,mul_pow,←mul_add];nlinarith [J.sc τ]
  have mid := (signed_phase hk circ).unique
    ⟨phase',congrArg (k*·) snEq,congrArg (k*·) (b.2.2.1.trans a.2.2.1.symm)⟩
    ⟨⟨lo,hi⟩,rfl,rfl⟩
  change v=τ at mid
  rw [mid]

end JacobiConcrete.Winding
