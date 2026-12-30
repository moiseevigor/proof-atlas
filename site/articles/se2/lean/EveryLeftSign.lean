import SE2Conjugate.RightSheetSign
import SE2Conjugate.FoldPositive

noncomputable section
namespace SE2Fold.RightFace.Sheet
open JacobiConcrete Set

private theorem energy_after_quarter {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) {p : ℝ} (hp : K k≤p) :
    let J := full k hk.1 hk.2
    (1-k^2)*J.toJacobiData.q p<k^2*J.eps p := by
  intro J
  let f (z : ℝ) := J.eps z-(1-k^2)*z
  have mon : Monotone f := by
    apply monotone_of_deriv_nonneg
    · exact fun z => ((J.heps z).sub ((hasDerivAt_id' z).const_mul (1-k^2))).differentiableAt
    · intro z
      rw [show deriv f z=_ from ((J.heps z).sub ((hasDerivAt_id' z).const_mul (1-k^2))).deriv]
      have speed : J.d z^2=1-k^2*J.s z^2 := J.sd z
      nlinarith only [speed,congrArg (fun t : ℝ => k^2*t) (J.sc z),mul_nonneg (sq_nonneg k) (sq_nonneg (J.c z))]
  have E := RightCell.drift_positive hk.1 hk.2
  change 0<(2-k^2)*secondIntegral k (Real.pi/2)-2*(1-k^2)*K k at E
  have ej : J.eps (K k)=secondIntegral k (Real.pi/2) := full_E k hk.1 hk.2
  have positive : 0<secondIntegral k (Real.pi/2) := (full_E k hk.1 hk.2) ▸ J.E_pos
  have base : 0<f (K k) := by
    dsimp [f];rw [ej];nlinarith only [E,mul_pos (sq_pos_of_pos hk.1) positive]
  have z := base.trans_le (mon hp)
  change 0<J.eps p-(1-k^2)*p at z
  change (1-k^2)*(p-J.eps p)<_
  linarith only [z]

private theorem left_orient {a b c s d q e m σ : ℝ} (sg : σ=1 ∨ σ= -1)
    (ss : 0<σ*s) (cc : 0< -(σ*c)) (aa : 0<σ*a)
    (A : a= -c-s*d/q) (B : b= -c+s*d/e) (prod : a*b≤1)
    (hm : m∈Ioo (0:ℝ) 1) (hd : 0<d) (hq : 0<q) (he : 1<e)
    (unit : s^2+c^2=1) (speed : d^2=1-m*s^2) (gap : (1-m)*q<m*e) : 0<Q a b c s m := by
  rcases sg with rfl|rfl
  · simp only [one_mul] at ss cc aa
    rw [A] at aa
    rw [A,B] at prod ⊢
    simpa only [neg_neg] using Q_pos_of_sheet_bounds (g:=-c) hm cc ss hd hq he (by nlinarith only [unit]) speed gap aa prod
  · simp only [neg_one_mul,neg_neg] at ss cc aa
    have a1 : c-(-s)*d/q= -a := by rw [A];ring
    have b1 : c+(-s)*d/e= -b := by rw [B];ring
    have H := Q_pos_of_sheet_bounds hm cc ss hd hq he (by nlinarith only [unit])
      (by nlinarith only [speed] : d^2=1-m*(-s)^2) gap (a1 ▸ aa) (by rwa [a1,b1,neg_mul_neg])
    rw [a1,b1,simultaneous_negation] at H
    simpa only [Q,neg_sq] using H

theorem left_sheet_positive {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (j : ℕ) {p : ℝ}
    (member : p ∈ Ioc ((full k hk.1 hk.2).pL j) ((full k hk.1 hk.2).eL j))
    (before : p<(2*(j:ℝ)+2)*K k) : 0<value (full k hk.1 hk.2) p := by
  let J := full k hk.1 hk.2
  change p<(2*(j:ℝ)+2)*J.K at before
  let D := J.toJacobiData
  have kr := (J.pL_mem j).1.trans member.1
  have kp : J.K<p := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) J.K_pos.le]
  have pp := J.K_pos.trans kp
  have q := J.toJacobiInit.q_pos pp
  have ec : 1≤J.eps J.K := by
    rw [show J.eps J.K=secondIntegral k (Real.pi/2) from full_E k hk.1 hk.2]
    exact completeSecond_ge_one hk
  have e := ec.trans_lt (J.toJacobiInit.eps_strictMono kp)
  have ss := J.signed_s_pos j (p:=p) ⟨kr,before⟩
  have cc := J.c_sign j p ⟨kr,by linarith [J.K_pos,before]⟩
  have f := J.signed_f1_pos_cell j (p:=p)
    ⟨member.1,member.2.trans_lt ((J.eL_le j).trans_lt ((J.bR_mem j).1.trans ((J.bR_mem j).2.trans (J.pL_succ_mem j).1)))⟩
  have signedA : 0<(-1:ℝ)^j*D.a p := by
    change 0<(-1:ℝ)^j*(D.f1 p/D.q p)
    rw [←mul_div_assoc];exact div_pos f q
  change 0<Q (D.a p) (D.b p) (J.c p) (J.s p) (k^2)
  refine left_orient (σ:=(-1)^j) (d:=J.d p) (q:=D.q p) (e:=J.eps p) (neg_one_pow_eq_or ℝ j) ss ?_ signedA ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [pow_succ] at cc;linarith
  · change (J.c p*(J.eps p-p)-J.d p*J.s p)/(p-J.eps p)= -J.c p-J.s p*J.d p/(p-J.eps p)
    field_simp [show p-J.eps p≠0 from q.ne'];ring
  · change -(J.c p*J.eps p-J.d p*J.s p)/J.eps p=_
    field_simp [show J.eps p≠0 from (zero_lt_one.trans e).ne'];ring
  · exact (J.leftBracket j).z_le_one_Icc ⟨member.1.le,member.2⟩
  · exact ⟨sq_pos_of_pos hk.1,by nlinarith [hk.1,hk.2]⟩
  · exact J.d_pos p
  · exact q
  · exact e
  · linarith [J.sc p]
  · exact J.sd p
  · exact energy_after_quarter hk kp.le
/-- The left open bracket in every cell, its supercritical alpha end, and
its common critical endpoint, all evaluated on the original fold polynomial. -/
theorem left_sheet_sign_chart {k κ : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hκ : κ ∈ Ioo (0:ℝ) 1)
    (critical : K κ=2*secondIntegral κ (Real.pi/2)) (j : ℕ) :
    let J := full k hk.1 hk.2
    (∀ p ∈ Ioo (J.pL j) (J.eL j), 0<value J p) ∧
    (κ<k → J.toJacobiData.α1 (J.eL j)=0 ∧ 0<value J (J.eL j)) ∧
    (k=κ → J.eL j=J.eR j ∧ value J (J.eL j)=0) := by
  intro J
  have critGap : normalizedGap κ=0 := by unfold normalizedGap;rw [critical];ring
  refine ⟨?_,?_,?_⟩
  · intro p hp
    exact left_sheet_positive hk j ⟨hp.1,hp.2.le⟩ (hp.2.trans_le (J.eL_le j))
  · intro lt
    have gap := gap_strictAnti hκ hk lt
    rw [critGap] at gap
    have neg := (div_lt_iff₀ hk.1).mp gap
    have super : 2*J.E<J.K := by
      change 2*(full k hk.1 hk.2).E<K k
      rw [full_E];linarith
    have before := (J.eL_lt_iff j).mpr super
    exact ⟨J.α1_eL_of_lt j before,left_sheet_positive hk j ⟨J.pL_lt_eL j,le_rfl⟩ before⟩
  · intro eq
    have equal : J.K=2*J.E := by
      change K k=2*(full k hk.1 hk.2).E
      rw [full_E];exact eq ▸ critical
    have left := le_antisymm (J.eL_le j)
      (le_of_not_gt (fun lt => equal.symm.not_lt ((J.eL_lt_iff j).mp lt)))
    obtain ⟨right,zero⟩ := (right_sheet_sign_chart hk hκ critical j).2.2 eq
    have both := left.trans right.symm
    exact ⟨both,both ▸ zero⟩
end SE2Fold.RightFace.Sheet
