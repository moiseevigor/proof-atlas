import SE2Conjugate.MaxwellVariation

noncomputable section
namespace JacobiConcrete
open Set Real Filter Topology

def maxwellAmplitude (n : ℕ) (k : ℝ) :=
  if hk : k ∈ Ioo (0:ℝ) 1 then amplitude k hk.1 hk.2 ((full k hk.1 hk.2).toJacobiPeriodic.pM n) else 0

def maxwellBranchScale (n : ℕ) (k : ℝ) := maxwellScale k (maxwellAmplitude n k)

private theorem time_equation {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hc : cos A≠0) :
    (full k hk.1 hk.2).toJacobiData.f1 (firstIntegral k A)=0 ↔ maxwellConstraint k A=0 := by
  change cos (amplitude k _ _ _) *(secondIntegral k (amplitude k _ _ _)-firstIntegral k A)-
    speed k (amplitude k _ _ _) *sin (amplitude k _ _ _)=0 ↔ _
  rw [amplitude_integral]; unfold maxwellConstraint
  field_simp [hc]
  constructor <;> intro H <;> linear_combination -H

private theorem branch_spec (n : ℕ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    let A := maxwellAmplitude n k
    firstIntegral k A=(full k hk.1 hk.2).toJacobiPeriodic.pM n ∧
    cos A≠0 ∧ maxwellConstraint k A=0 := by
  intro A
  let J := (full k hk.1 hk.2).toJacobiPeriodic
  obtain ⟨hp,hz⟩ := J.pM_spec n
  have ha : A=amplitude k hk.1 hk.2 (J.pM n) := dif_pos hk
  have time : firstIntegral k A=J.pM n := ha ▸ integral_amplitude .. 
  have hc : cos A≠0 := by
    rw [ha]; exact J.c_ne_on_I n ⟨hp.1,by nlinarith [hp.2,J.K_pos]⟩
  exact ⟨time,hc,(time_equation hk hc).mp (time ▸ hz)⟩

private theorem constraint_strict {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hc : cos A≠0) :
    let G := Function.uncurry maxwellConstraint
    HasStrictFDerivAt G (fderiv ℝ G (k,A)) (k,A) := by
  intro G
  have smooth : ContDiffAt ℝ 1 (fun z : ℝ×ℝ => speed z.1 z.2*(sin z.2/cos z.2)) (k,A) := by
    unfold speed; fun_prop (disch := first | exact hc | exact (radicand_pos k hk.1 hk.2 A).ne')
  have H := ((hasStrictFDerivAt_firstIntegral k A hk.1 hk.2).sub
    (hasStrictFDerivAt_secondIntegral k A hk.1 hk.2)).add (smooth.hasStrictFDerivAt one_ne_zero)
  exact H.hasFDerivAt.fderiv ▸ H

theorem maxwell_amplitude_derivative (n : ℕ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    let A := maxwellAmplitude n k
    HasDerivAt (maxwellAmplitude n) (-(k*firstIntegral k A*(cos A)^2)/((1-k^2)*speed k A)) k := by
  intro A
  obtain ⟨time,hc,root⟩ := branch_spec n hk
  let G := Function.uncurry maxwellConstraint
  let D := fderiv ℝ G (k,A)
  have H := constraint_strict hk hc
  have hkcol := H.hasFDerivAt.comp_hasDerivAt k ((hasDerivAt_id' k).prodMk (hasDerivAt_const k A))
  have hacol := H.hasFDerivAt.comp_hasDerivAt A ((hasDerivAt_const A k).prodMk (hasDerivAt_id' A))
  have dx : D (1,0)=k*firstIntegral k A/(1-k^2) := hkcol.unique (maxwell_constraint_k hk hc root)
  have dy : D (0,1)=speed k A/(cos A)^2 := hacol.unique (maxwell_constraint_A hk hc)
  have ny : D (0,1)≠0 := dy ▸ div_ne_zero (speed_pos k hk.1 hk.2 A).ne' (pow_ne_zero _ hc)
  have inv : (D.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (D (0,1)) ny),?_⟩
    ext; change 1*D (0,1)=D (0,1); rw [one_mul]
  let g := H.implicitFunctionOfProdDomain inv
  have atA : g k=A := (H.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv).self_of_nhds.mp rfl
  have dg := (H.hasStrictFDerivAt_implicitFunctionOfProdDomain inv).differentiableAt.hasDerivAt
  have cg : ContinuousAt g k := dg.continuousAt
  have solve : (fun x => G (x,g x)) =ᶠ[𝓝 k] (fun _ => G (k,A)) := H.eventually_apply_implicitFunctionOfProdDomain inv
  let P (x : ℝ) := firstIntegral x (g x)
  have cp : ContinuousAt P k := by
    apply ContinuousAt.comp (g := Function.uncurry firstIntegral) (f := fun x => (x,g x))
    · rw [atA]; exact (hasStrictFDerivAt_firstIntegral k A hk.1 hk.2).continuousAt
    · exact continuousAt_id.prodMk cg
  have ck := (hasDerivAt_K k hk.1 hk.2).continuousAt
  have pt : P k=(full k hk.1 hk.2).toJacobiPeriodic.pM n := by dsimp [P]; rwa [atA]
  have range := ((full k hk.1 hk.2).toJacobiPeriodic.pM_spec n).1
  rw [← pt] at range
  change (2*(n:ℝ)+1)*K k<P k ∧ P k<(2*(n:ℝ)+2)*K k at range
  have lo := (continuousAt_const.mul ck).eventually_lt cp range.1
  have hi := cp.eventually_lt (continuousAt_const.mul ck) range.2
  have cosN := (continuous_cos.continuousAt.comp cg).eventually_ne (show cos (g k)≠0 by rw [atA]; exact hc)
  have same : maxwellAmplitude n =ᶠ[𝓝 k] g := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2,lo,hi,solve,cosN] with x hx h1 h2 eq ne
    change maxwellConstraint x (g x)=maxwellConstraint k A at eq
    have zero := (time_equation hx ne).mpr (eq.trans root)
    have uniq := (full x hx.1 hx.2).toJacobiPeriodic.pM_unique n ⟨h1,h2⟩ zero
    rw [maxwellAmplitude,dif_pos hx,← uniq,amplitude_integral]
  have Dg : HasFDerivAt G D (k,g k) := atA ▸ H.hasFDerivAt
  have curve := Dg.comp_hasDerivAt k ((hasDerivAt_id' k).prodMk dg)
  have z : D (1,deriv g k)=0 := (curve.congr_of_eventuallyEq solve.symm).deriv.symm.trans (deriv_const _ _)
  have split : D (1,deriv g k)=D (1,0)+deriv g k*D (0,1) := by
    rw [show ((1,deriv g k):ℝ × ℝ)=(1,0)+(deriv g k) • ((0,1):ℝ × ℝ) by ext <;> simp,map_add,map_smul]; rfl
  rw [split,dx,dy] at z
  apply (dg.congr_of_eventuallyEq same).congr_deriv
  change deriv g k=_
  have delta : 1-k^2≠0 := by nlinarith [hk.1,hk.2]
  have nc : cos A≠0 := hc
  field_simp [nc,delta] at z
  field_simp [delta,(speed_pos k hk.1 hk.2 A).ne']
  linear_combination z

theorem maxwell_branch_scale_rate (n : ℕ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    let A := maxwellAmplitude n k
    HasDerivAt (maxwellBranchScale n) (k*secondIntegral k A/(sqrt (1-k^2)*speed k A)) k :=
  maxwell_scale_derivative hk (branch_spec n hk).2.1 rfl (branch_spec n hk).2.2 (maxwell_amplitude_derivative n hk)

theorem maxwell_branch_positive (n : ℕ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    let A := maxwellAmplitude n k
    0<secondIntegral k A ∧ 0 < maxwellBranchScale n k := by
  intro A
  let J := full k hk.1 hk.2
  let p := J.toJacobiPeriodic.pM n
  have bound := (J.toJacobiPeriodic.pM_spec n).1.1
  have hp : 0<p := lt_trans (mul_pos (by positivity) J.K_pos) bound
  have ha : A=amplitude k hk.1 hk.2 p := dif_pos hk
  have eps : 0<secondIntegral k A := ha ▸ J.eps_pos hp
  have q : 0<firstIntegral k A-secondIntegral k A := by
    rw [ha,integral_amplitude]; exact J.q_pos hp
  have root := (branch_spec n hk).2.2
  change firstIntegral k A-secondIntegral k A+speed k A*(sin A/cos A)=0 at root
  have d := speed_pos k hk.1 hk.2 A
  have neg : sin A/cos A<0 := by
    by_contra! h
    linarith [mul_nonneg d.le h]
  have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  exact ⟨eps,mul_pos_of_neg_of_neg (neg_lt_zero.mpr (sqrt_pos.mpr delta)) neg⟩

theorem maxwell_scale_strictMono (n : ℕ) :
    StrictMonoOn (maxwellBranchScale n) (Ioo (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro k hk; exact (maxwell_branch_scale_rate n hk).continuousAt.continuousWithinAt
  · intro k h
    have hk := interior_subset h
    rw [(maxwell_branch_scale_rate n hk).deriv]
    have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
    exact div_pos (mul_pos hk.1 (maxwell_branch_positive n hk).1)
      (mul_pos (sqrt_pos.mpr delta) (speed_pos k hk.1 hk.2 _))

def maxwellRayRadius (n : ℕ) (α k : ℝ) :=
  2*sqrt ((sin α)^2+(maxwellBranchScale n k)^2)

theorem maxwell_radius_strictMono (n : ℕ) (α : ℝ) :
    StrictMonoOn (maxwellRayRadius n α) (Ioo (0:ℝ) 1) := by
  intro a ha b hb ab
  have lt := maxwell_scale_strictMono n ha hb ab
  have sq := (sq_lt_sq₀ (maxwell_branch_positive n ha).2.le (maxwell_branch_positive n hb).2.le).mpr lt
  exact mul_lt_mul_of_pos_left (sqrt_lt_sqrt (by positivity) (by linarith : sin α^2+_ < sin α^2+(maxwellBranchScale n b)^2)) (by norm_num)

theorem maxwell_scale_square (n : ℕ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    let J := core k hk.1 hk.2
    let p := J.toJacobiFull.toJacobiPeriodic.pM n
    (maxwellBranchScale n k)^2=(J.toJacobiFull.toJacobiData.q p)^2-k^2*J.s p^2 := by
  intro J p
  let A := maxwellAmplitude n k
  let q := J.toJacobiFull.toJacobiData.q p
  let s := J.s p
  let c := J.c p
  have ha : A=amplitude k hk.1 hk.2 p := dif_pos hk
  have hc : c≠0 := by have H := (branch_spec n hk).2.1; rwa [show maxwellAmplitude n k=amplitude k hk.1 hk.2 p from ha] at H
  have root := (J.toJacobiFull.toJacobiPeriodic.pM_spec n).2
  have eq := J.maxwell_root_square p root
  change q^2*(1-s^2)=(1-k^2*s^2)*s^2 at eq
  have circle : c^2+s^2=1 := J.sc p
  have delta : 0≤1-k^2 := by nlinarith [hk.1,hk.2]
  have elim : (maxwellBranchScale n k)^2=q^2-k^2*s^2 := by
    change (-sqrt (1-k^2)*(sin A/cos A))^2=_
    rw [ha]; change (-sqrt (1-k^2)*(s/c))^2=_
    rw [mul_pow,neg_sq,sq_sqrt delta,div_pow]; field_simp [hc]
    linear_combination -eq + (k^2*s^2-q^2)*circle
  exact elim

theorem maxwell_physical_radius (n : ℕ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (σ τ α : ℝ) (hσ : σ^2=1) (hα : α∈Ioo 0 (π/2)) :
    let J := core k hk.1 hk.2
    let p := J.toJacobiFull.toJacobiPeriodic.pM n
    J.toJacobiFull.endpointTheta (τ-p) (2*k*p)=2*α →
    J.radius σ (τ-p) (2*k*p)=maxwellRayRadius n α k := by
  intro J p heading
  let q := J.toJacobiFull.toJacobiData.q p
  let s := J.s p
  have root := (J.toJacobiFull.toJacobiPeriodic.pM_spec n).2
  have elim := maxwell_scale_square n hk
  change (maxwellBranchScale n k)^2=q^2-k^2*s^2 at elim
  have radius := J.maxwell_radius_identity σ τ p α hσ hα root heading
  change (J.radius σ (τ-p) (2*k*p))^2=4*(q^2+sin α^2-k^2*s^2) at radius
  apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg (by norm_num) (sqrt_nonneg _))).mp
  change (J.radius σ (τ-p) (2*k*p))^2=(2*sqrt (sin α^2+(maxwellBranchScale n k)^2))^2
  rw [radius,mul_pow,sq_sqrt (by positivity),elim]; ring

end JacobiConcrete
