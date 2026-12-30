import SE2Conjugate.RealCellNegative
noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set

/-- All four partial derivatives in the manuscript, with the cell label
allowed to be any real number and held fixed during differentiation. -/
theorem real_cell_integral_rates {k : ℝ} (hk : k∈Ioo 0 1) (n A : ℝ) :
    let q := cellQ n k A
    let e := cellE n k A
    let d := speed k A
    HasDerivAt (fun x => cellQ n x A) (k*(e-sin A*cos A/d)/(1-k^2)) k ∧
    HasDerivAt (fun x => cellE n x A) (-q/k) k ∧
    HasDerivAt (cellQ n k) (k^2*sin A^2/d) A ∧
    HasDerivAt (cellE n k) d A := by
  intro q e d
  have E := hasDerivAt_completeSecond k hk.1 hk.2
  have Kd := hasDerivAt_K k hk.1 hk.2
  have incE := hasDerivAt_secondIntegral_modulus k A hk.1 hk.2
  have den : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  refine ⟨?_,?_,?_,(hasDerivAt_secondIntegral k A).const_add _⟩
  · apply (((((Kd.sub E).const_mul (2*n)).add (hasDerivAt_firstIntegral_modulus k A hk.1 hk.2)).sub incE)).congr_deriv
    dsimp [e,cellE,Floquet.E,firstModulusPrimitive,secondModulusPrimitive,boundaryTerm,d]
    field_simp [hk.1.ne',den.ne',(speed_pos k hk.1 hk.2 A).ne'];ring
  · apply ((E.const_mul (2*n)).add incE).congr_deriv
    dsimp [q,cellQ,Floquet.E,secondModulusPrimitive];field_simp;ring
  · apply (((hasDerivAt_firstIntegral k hk.1 hk.2 A).const_add _).sub (hasDerivAt_secondIntegral k A)).congr_deriv
    change 1/d-d=_
    field_simp [show d≠0 from (speed_pos k hk.1 hk.2 A).ne']
    linear_combination -(speed_sq k A hk.1 hk.2)

theorem real_cell_v_amplitude_rate {k : ℝ} (hk : k∈Ioo 0 1) (n A : ℝ) :
    let d := speed k A
    let q := cellQ n k A
    HasDerivAt (cellV n k) (k*(cos A*d-(1-k^2)*q*sin A)/d^3) A := by
  intro d q
  have D := hasDerivAt_speed_amplitude k A hk.1 hk.2
  have Q := (real_cell_integral_rates hk n A).2.2.1
  apply (((hasDerivAt_sin A).add ((Q.mul (hasDerivAt_cos A)).div D (speed_pos k hk.1 hk.2 A).ne')).const_mul k).congr_deriv
  let c := cos A
  let s := sin A
  change k*(c+(((k^2*s^2/d)*c+q*(-s))*d-q*c*(-k^2*s*c/d))/d^2)=_
  have rad : d^2=1-k^2*s^2 := speed_sq k A hk.1 hk.2
  have circ : c^2+s^2=1 := by dsimp [c,s];linarith [sin_sq_add_cos_sq A]
  change _=k*(c*d-(1-k^2)*q*s)/d^3
  field_simp [show d≠0 from (speed_pos k hk.1 hk.2 A).ne']
  ring_nf
  simp only [show d^3=d*(1-k^2*s^2) by rw [pow_succ,rad];ring,rad,show c^2=1-s^2 by linarith]
  ring

theorem real_cell_root_v_rate {k n A : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n)
    (strip : A∈Icc (-(π/2)) π) (pos : 0<cellV n k A) (root : cellAlpha n k A=0) :
    let s := sin A
    let c := cos A
    let d := speed k A
    let e := cellE n k A
    let D := c*d+e*s
    let B := d^3+k^2*c*e*s
    0<B ∧ HasDerivAt (cellV n k) (k*B/(d^2*D)) A ∧ 0<deriv (cellV n k) A := by
  intro s c d e D B
  obtain ⟨PD,fact,_,_,last⟩ := real_cell_root_identities hk hn strip.1 pos root
  change 0<D at PD
  let q := cellQ n k A
  change q*D=d*(c*e-d*s) at fact
  change c*d-q*s=d^2/D at last
  have dp : 0<d := speed_pos k hk.1 hk.2 A
  have rad : d^2=1-k^2*s^2 := speed_sq k A hk.1 hk.2
  have circ : c^2+s^2=1 := by dsimp [c,s];linarith [sin_sq_add_cos_sq A]
  obtain ⟨L,l,R,r,_,_,region⟩ := real_cell_positive_interval hk hn
  have inner := (region A strip).mp pos
  have lo : -(π/2)<A := l.1.trans inner.1
  have emin := real_cell_energy_floor hk hn strip.1
  have ep : 0<e := by
    change 0<cellE n k A
    nlinarith [neg_one_le_sin A,hk.1,hk.2]
  have cp : 0<c := by
    by_cases nonpos : A≤0
    · exact cos_pos_of_mem_Ioo ⟨lo,by linarith [pi_pos]⟩
    · have sp : 0<s := sin_pos_of_pos_of_lt_pi (lt_of_not_ge nonpos) (inner.2.trans r.2)
      have mono : Monotone (cellQ n k) := monotone_of_hasDerivAt_nonneg
        (fun x => (real_cell_integral_rates hk n x).2.2.1)
        (fun x => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (speed_pos k hk.1 hk.2 x).le)
      have q0 : 0<cellQ n k 0 := by
        have gap := (full k hk.1 hk.2).E_lt_K
        simp only [full_K,full_E] at gap
        simp only [cellQ,firstIntegral_zero,secondIntegral_zero,add_zero,sub_zero]
        exact mul_pos (by linarith) (sub_pos.mpr gap)
      have qp := q0.trans_le (mono (le_of_not_ge nonpos))
      have beta := (mul_pos_iff_of_pos_left dp).mp (fact ▸ mul_pos qp PD)
      exact (mul_pos_iff_of_pos_right ep).mp (by linarith [mul_pos dp sp])
  have bp : 0<B := by
    have id : B=d*(1-k^2)+k^2*c*D := by
      dsimp [B,D];linear_combination d*rad-k^2*d*circ
    rw [id];exact add_pos (mul_pos dp (by nlinarith [hk.1,hk.2])) (mul_pos (mul_pos (sq_pos_of_pos hk.1) cp) PD)
  have rate := real_cell_v_amplitude_rate hk n A
  have result : HasDerivAt (cellV n k) (k*B/(d^2*D)) A := by
    apply rate.congr_deriv
    change k*(c*d-(1-k^2)*q*s)/d^3=_
    have last' := (eq_div_iff PD.ne').mp last
    field_simp [dp.ne',PD.ne']
    dsimp [B]
    linear_combination k*(last'+k^2*s*fact-d^2*rad)
  exact ⟨bp,result,result.deriv.symm ▸ div_pos (mul_pos hk.1 bp) (mul_pos (sq_pos_of_pos dp) PD)⟩


def cellU (n k A : ℝ) := √(1-k^2)*cellQ n k A/speed k A

/-- The oriented determinant of the restricted endpoint chart factors through
the same scalar whose positive-target root was counted above. -/
theorem real_cell_restricted_determinant {k : ℝ} (hk : k∈Ioo 0 1) (n A : ℝ) :
    deriv (cellU n k) A * deriv (fun x => cellV n x A) k -
    deriv (fun x => cellU n x A) k * deriv (cellV n k) A =
    k^2*cellAlpha n k A/(√(1-k^2)*speed k A^2) := by
  let d := speed k A
  let h := √(1-k^2)
  let c := cos A
  let s := sin A
  let e := cellE n k A
  let q := cellQ n k A
  have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have dp : d≠0 := (speed_pos k hk.1 hk.2 A).ne'
  have hp : h≠0 := (sqrt_pos.mpr delta).ne'
  have rad : d^2=1-k^2*s^2 := speed_sq k A hk.1 hk.2
  have hs : h^2=1-k^2 := Real.sq_sqrt delta.le
  have circ : c^2=1-s^2 := by dsimp [c,s];linarith [sin_sq_add_cos_sq A]
  have H : HasDerivAt (fun x : ℝ => √(1-x^2)) (-k/h) k := by
    apply (((hasDerivAt_id' k).pow 2).const_sub 1 |>.sqrt delta.ne').congr_deriv
    dsimp [h];ring
  obtain ⟨Qk,_,Qa,_⟩ := real_cell_integral_rates hk n A
  have Da := hasDerivAt_speed_amplitude k A hk.1 hk.2
  have Dk := hasDerivAt_speed_modulus k A hk.1 hk.2
  have Ua := ((Qa.const_mul h).div Da dp).deriv
  have Uk := ((H.mul Qk).div Dk dp).deriv
  have Vk := ((hasDerivAt_id' k).mul ((((Qk.mul_const c).div Dk dp).const_add s))).deriv
  have Va := (real_cell_v_amplitude_rate hk n A).deriv
  rw [show deriv (cellU n k) A = _ from Ua,show deriv (fun x => cellV n x A) k = _ from Vk,
    show deriv (fun x => cellU n x A) k = _ from Uk,Va]
  change ((h*(k^2*s^2/d)*d-h*q*(-k^2*s*c/d))/d^2)*
    (1*(s+q*c/d)+k*((k*(e-s*c/d)/(1-k^2)*c*d-q*c*(-k*s^2/d))/d^2)) -
    (((-k/h*q+h*(k*(e-s*c/d)/(1-k^2)))*d-h*q*(-k*s^2/d))/d^2)*
    (k*(c*d-(1-k^2)*q*s)/d^3) = k^2*(c*d*(q-e)+s*(d^2+e*q))/(h*d^2)
  rw [← hs]
  field_simp [dp,hp]
  ring_nf
  simp only [show h^4=(1-k^2)^2 by rw [← hs]; ring, hs]
  simp only [
    show d^6=(1-k^2*s^2)^3 by rw [← rad]; ring,
    show d^5=d*(1-k^2*s^2)^2 by rw [← rad]; ring,
    show d^4=(1-k^2*s^2)^2 by rw [← rad]; ring,
    show d^3=d*(1-k^2*s^2) by rw [← rad]; ring, rad]
  simp only [show c^3=c*(1-s^2) by rw [← circ]; ring, circ]
  ring

end SE2Inverse.ZeroHeading
