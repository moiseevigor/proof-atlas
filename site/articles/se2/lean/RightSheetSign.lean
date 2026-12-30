import SE2Conjugate.RightPhysicalMargins
import SE2Conjugate.CellCount

noncomputable section
namespace SE2Fold.RightFace.Sheet
open JacobiConcrete Set

def value (J : JacobiFull) (p : ℝ) :=
  Q (J.toJacobiData.f1 p / J.toJacobiData.q p) (-J.toJacobiData.β1 p / J.eps p)
    (J.c p) (J.s p) (J.k^2)

private theorem orient {a b c s d q e m : ℝ} 
    (a_eq : a= -c-d*s/q) (b_eq : b= -c+d*s/e)
    (product : a*b≤1) (sg : ℝ) (parity : sg=1 ∨ sg= -1)
    (cs : 0<sg*c) (ss : 0<sg*s) (bs : sg*b<0)
    (sign : 0<abs c-abs s * d/e →
      (abs c+abs s * d/q)*(abs c-abs s * d/e)≤1 →
      Q (abs c+abs s * d/q) (abs c-abs s * d/e) (-abs c) s m<0) :
    Q a b c s m<0 := by
  rcases parity with rfl | rfl
  · simp only [one_mul] at cs ss bs
    rw [abs_of_pos cs,abs_of_pos ss] at sign
    have A : c+s*d/q= -a := by rw [a_eq];ring
    have B : c-s*d/e= -b := by rw [b_eq];ring
    rw [A,B,neg_mul_neg,simultaneous_negation] at sign
    exact sign (neg_pos.mpr bs) product
  · simp only [neg_one_mul] at cs ss bs
    rw [abs_of_neg (neg_pos.mp cs),abs_of_neg (neg_pos.mp ss),neg_neg] at sign
    have A : -c+ -s*d/q=a := by rw [a_eq];ring
    have B : -c- -s*d/e=b := by rw [b_eq];ring
    rw [A,B] at sign
    exact sign (neg_lt_zero.mp bs) product

/-- The left endpoint is included whenever it lies strictly after the
period center; the beta endpoint is excluded as in the manuscript. -/
theorem right_sheet_negative {k : ℝ} (hk : 0<k) (hk1 : k<1) (j : ℕ) {p : ℝ}
    (member : p ∈ Ico ((full k hk hk1).eR j) ((full k hk hk1).bR j))
    (after : (2*(j:ℝ)+2)*(K k)<p) : value (full k hk hk1) p<0 := by
  let J := full k hk hk1
  let C := core k hk hk1
  let n := j+1
  let sg : ℝ := (-1)^n
  let u := p-2*(n:ℝ)*J.K
  have eq : 2*(n:ℝ)*J.K+u=p := by dsimp [u];ring
  have cn : 2*(n:ℝ)*J.K=(2*(j:ℝ)+2)*J.K := J.cast2 j
  have hi := (J.bR_mem j).2
  have hK := J.K_pos
  have hu : u ∈ Ioo 0 (K k) := by
    change 0<p-2*(n:ℝ)*J.K ∧ p-2*(n:ℝ)*J.K<J.K
    rw [cn]
    change (2*(j:ℝ)+2)*J.K<p at after
    constructor <;> linarith [member.2]
  have cp := C.c_shift_n n u
  have sp := C.s_shift_n n u
  rw [add_comm,show 2*(n:ℝ)*C.K+u=p from eq] at cp sp
  have cs : 0<sg*J.c p := by
    change 0<(-1:ℝ)^n*C.c p
    rw [cp,←mul_assoc,←sq,neg_one_pow_sq,one_mul]; exact C.c_pos u ⟨hu.1.le,hu.2⟩
  have ss : 0<sg*J.s p := by
    change 0<(-1:ℝ)^n*C.s p
    rw [sp,←mul_assoc,←sq,neg_one_pow_sq,one_mul];exact C.s_pos_of_mem_Ioc ⟨hu.1,hu.2.le⟩
  have bp := J.signed_β1_pos_before_bR j ⟨after.le,member.2⟩
  have ax : 0≤sg*J.toJacobiData.α1 p := by
    rcases eq_or_lt_of_le member.1 with h|h
    · have h0 := J.α1_eR_of_gt j (h ▸ after)
      rw [←h,h0,mul_zero]
    · exact (J.signed_α1_pos_R j ⟨h,member.2⟩).le
  have parity : sg=1 ∨ sg= -1 := sq_eq_one_iff.mp (neg_one_pow_sq n)
  have X : 0≤J.s p*J.toJacobiData.α1 p := by
    rcases parity with h|h <;> rw [h] at ss ax <;> simp only [one_mul,neg_one_mul] at ss ax
    · exact mul_nonneg ss.le ax
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hp := (J.two_m_two_pos j).trans after
  have e0 := J.toJacobiInit.eps_pos hp
  have q0 := J.toJacobiInit.q_pos hp
  let D := J.toJacobiData
  have prod : D.f1 p/D.q p*(-D.β1 p/J.eps p)≤1 := by
    rw [div_mul_div_comm,div_le_one (mul_pos q0 e0)]
    have H := D.collapse_beta p
    change D.f1 p*D.β1 p=J.s p*D.α1 p-J.eps p*D.q p at H
    linarith only [X,H]
  have bound := Interior.physical_bracket_negative hk hk1 n (by dsimp [n];omega) u hu
  dsimp only at bound
  change 2*(n:ℝ)*C.K+u=p at eq
  rw [eq] at bound
  apply orient (q:=D.q p) (e:=J.eps p) (d:=J.d p) _ _ prod sg parity cs ss _ bound
  · unfold JacobiData.f1 JacobiData.q
    change (J.c p*(J.eps p-p)-J.d p*J.s p)/(p-J.eps p)= -J.c p-J.d p*J.s p/(p-J.eps p)
    field_simp [show p-J.eps p≠0 from q0.ne'];ring
  · unfold JacobiData.β1
    field_simp;ring
  · rw [←mul_div_assoc]; apply div_neg_of_neg_of_pos _ e0
    rw [mul_neg];exact neg_lt_zero.mpr bp
private theorem period_value (J : JacobiFull) (j : ℕ) :
    value J ((2*(j:ℝ)+2)*J.K)=0 := by
  let p := (2*(j:ℝ)+2)*J.K
  have hp := J.two_m_two_pos j
  have q0 := J.toJacobiInit.q_pos hp
  have e0 := J.toJacobiInit.eps_pos hp
  have S : J.s p=0 := by dsimp [p];rw [←J.cast2 j,J.s_even]
  have C : J.c p=(-1)^(j+1) := by dsimp [p];rw [←J.cast2 j,J.c_even]
  have A : J.toJacobiData.f1 p/J.toJacobiData.q p= -J.c p := by
    apply (div_eq_iff q0.ne').mpr
    change J.c p*(J.eps p-p)-J.d p*J.s p= -J.c p*(p-J.eps p)
    rw [S];ring
  have B : -J.toJacobiData.β1 p/J.eps p= -J.c p := by
    apply (div_eq_iff e0.ne').mpr
    change -(J.c p*J.eps p-J.d p*J.s p)=_
    rw [S];ring
  change Q _ _ (J.c p) (J.s p) _=0
  rw [A,B,S];apply common_end
  rw [C];exact neg_one_pow_sq _

/-- All three clauses of the right-sheet proposition, in the paper's
physical f₁/q and −β₁/e coordinates. The statement covers either mirror phase. -/
theorem right_sheet_sign_chart {k κ : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hκ : κ ∈ Ioo (0:ℝ) 1)
    (critical : K κ=2*secondIntegral κ (Real.pi/2)) (j : ℕ) :
    let J := full k hk.1 hk.2
    (∀ p ∈ Ioo (J.eR j) (J.bR j), value J p<0) ∧
    (k<κ → let p := J.eR j
           J.toJacobiData.α1 p=0 ∧
           J.toJacobiData.f1 p/J.toJacobiData.q p*(-J.toJacobiData.β1 p/J.eps p)=1 ∧ value J p<0) ∧
    (k=κ → J.eR j=(2*(j:ℝ)+2)*J.K ∧ value J (J.eR j)=0) := by
  intro J
  have critGap : normalizedGap κ=0 := by unfold normalizedGap;rw [critical];ring
  refine ⟨?_,?_,?_⟩
  · intro p hp
    exact right_sheet_negative hk.1 hk.2 j ⟨hp.1.le,hp.2⟩ ((J.eR_ge j).trans_lt hp.1)
  · intro lt
    have gap := gap_strictAnti hk hκ lt
    rw [critGap] at gap
    have pos := (div_pos_iff_of_pos_right hk.1).mp gap
    have sub : J.K<2*J.E := by
      change K k<2*(full k hk.1 hk.2).E
      rw [full_E];linarith
    have after := (J.eR_gt_iff j).mpr sub
    have A := J.α1_eR_of_gt j after
    let p := J.eR j
    have hp := (J.two_m_two_pos j).trans after
    have e0 := J.toJacobiInit.eps_pos hp
    have q0 := J.toJacobiInit.q_pos hp
    refine ⟨A,?_,right_sheet_negative hk.1 hk.2 j ⟨le_rfl,J.eR_lt_bR j⟩ after⟩
    rw [div_mul_div_comm,div_eq_one_iff_eq (mul_pos q0 e0).ne']
    have H := J.toJacobiData.collapse_beta p
    change J.toJacobiData.f1 p*J.toJacobiData.β1 p=J.s p*J.toJacobiData.α1 p-J.eps p*J.toJacobiData.q p at H
    change J.toJacobiData.α1 p=0 at A
    rw [A,mul_zero,zero_sub] at H
    linarith only [H]
  · intro eq
    have equal : J.K=2*J.E := by
      change K k=2*(full k hk.1 hk.2).E
      rw [full_E];exact eq ▸ critical
    have center := le_antisymm (le_of_not_gt (fun gt => (equal.not_lt ((J.eR_gt_iff j).mp gt)))) (J.eR_ge j)
    exact ⟨center,center ▸ period_value J j⟩

end SE2Fold.RightFace.Sheet
