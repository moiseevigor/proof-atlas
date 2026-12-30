import SE2Conjugate.FoldCertificate

noncomputable section
namespace SE2Fold
open Set

/-- Transfer the Bernstein certificate to the geometric variables, including
the face ab=1. Both domain margins have elementary factorizations. -/
theorem Q_pos_of_sheet_bounds {m g s d q e : ℝ} (hm : m∈Ioo (0:ℝ) 1)
    (hg : 0 < g) (hs : 0 < s) (hd : 0 < d) (hq : 0 < q) (he : 1 < e)
    (unit : s^2+g^2=1) (speed : d^2=1-m*s^2)
    (gap : (1-m)*q < m*e) (ha : 0 < g-s*d/q)
    (hz : (g-s*d/q)*(g+s*d/e) ≤ 1) :
    0 < Q (g-s*d/q) (g+s*d/e) (-g) s m := by
  let L := (1-m)/m
  let x := s*d/(q*g)
  let t := L*q/e
  let y := g^2
  have ep : 0 < e := zero_lt_one.trans he
  have lp : 0 < L := div_pos (sub_pos.mpr hm.2) hm.1
  have xp : x∈Ioo (0:ℝ) 1 := by
    refine ⟨div_pos (mul_pos hs hd) (mul_pos hq hg), (div_lt_one (mul_pos hq hg)).2 ?_⟩
    have H := (div_lt_iff₀ hq).1 (sub_pos.mp ha); linarith
  have tp : t∈Ioo (0:ℝ) 1 := by
    refine ⟨div_pos (mul_pos lp hq) ep,(div_lt_one ep).2 ?_⟩
    dsimp [L]; rw [div_mul_eq_mul_div]; exact (div_lt_iff₀ hm.1).2 (by linarith only [gap])
  have yp : y∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos hg,by dsimp [y]; nlinarith [sq_pos_of_pos hs]⟩
  have ml : m=1/(1+L) := by dsimp [L]; field_simp [hm.1.ne']; ring
  have dl : (1+L)*d^2=L+y := by
    dsimp [L,y]; field_simp [hm.1.ne']; linear_combination speed - m*unit
  have bs : boxB L x t y = L^2*(1+L)*(s*d)^2*(1-(1/e)^2) := by
    unfold boxB
    rw [show 1-y=s^2 by dsimp [y]; linarith,← dl]
    dsimp [x,t,y]; field_simp [hq.ne',hg.ne',ep.ne']
  have bp : 0 < boxB L x t y := by
    rw [bs]
    have iv : (1:ℝ)/e < 1 := (div_lt_one ep).2 he
    have ivp : 0 < (1:ℝ)/e := by positivity
    have : 0 < 1-(1/e)^2 := by nlinarith [mul_pos (sub_pos.mpr iv) (add_pos zero_lt_one ivp)]
    positivity
  have zs : boxZ L x t y=L*(1-(g-s*d/q)*(g+s*d/e)) := by
    dsimp [boxZ,x,t,y]; field_simp [hq.ne',hg.ne',ep.ne']
  have zp : 0 ≤ boxZ L x t y := zs ▸ mul_nonneg lp.le (sub_nonneg.mpr hz)
  have cert := certificate_positive lp xp tp yp bp.le zp
  have scale := Q_scale (x := x) (t := t) (g := g) (s := s) lp (by linarith)
  have a : g*(1-x)=g-s*d/q := by dsimp [x]; field_simp [hq.ne',hg.ne']
  have b : g*(1+x*t/L)=g+s*d/e := by dsimp [x,t]; field_simp [hq.ne',hg.ne',ep.ne',lp.ne']
  rw [← ml,a,b] at scale
  have pp := mul_pos (mul_pos (sq_pos_of_pos hg) xp.1) cert
  change 0 < g^2*x*P L x t (g^2) at pp
  rw [← scale] at pp
  exact (mul_pos_iff_of_pos_right (pow_pos lp 3)).1 ((mul_pos_iff_of_pos_right (add_pos zero_lt_one lp)).1 pp)

end SE2Fold

namespace JacobiConcrete
open Set Real

private theorem complementary_energy {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) {p : ℝ} (hp : K k ≤ p) :
    let J := full k hk.1 hk.2
    (1-k^2)*J.toJacobiData.q p < k^2*J.eps p := by
  intro J
  have delta : 0 < 1-k^2 := by nlinarith [hk.1,hk.2]
  let F (t : ℝ) := J.eps t-(1-k^2)*t
  have mon : Monotone F := by
    apply monotone_of_deriv_nonneg
    · exact fun t => ((J.heps t).sub ((hasDerivAt_id' t).const_mul (1-k^2))).differentiableAt
    · intro t
      have dy := ((J.heps t).sub ((hasDerivAt_id' t).const_mul (1-k^2))).deriv
      change 0 ≤ deriv (J.eps-(fun x : ℝ => (1-k^2)*x)) t
      rw [dy]
      have h := J.sd t
      change (J.d t)^2=1-k^2*(J.s t)^2 at h
      nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg (J.c t)),congrArg (fun w : ℝ => k^2*w) (J.sc t)]
  have ek := J.eps_odd 0; norm_num at ek
  have gt := paired_complete_bound hk
  have j := Real.sq_sqrt delta.le
  have sl : 1-k^2 ≤ sqrt (1-k^2) := by
    have le : sqrt (1-k^2) ≤ 1 := (Real.sqrt_le_one).2 (by nlinarith)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (1-k^2)) (sub_nonneg.mpr le)]
  have kp : 0 < K k := J.K_pos
  have hK : 0 < F (K k) := by
    have e : J.eps (K k)=secondIntegral k (π/2) := ek.trans (full_E k hk.1 hk.2)
    dsimp [F]; rw [e]; linarith [mul_le_mul_of_nonneg_right sl kp.le]
  have z := hK.trans_le (mon hp)
  change 0 < J.eps p-(1-k^2)*p at z
  change (1-k^2)*(p-J.eps p) < _
  linarith only [z]

/-- Every interior first-sheet source and the supercritical alpha edge satisfy
the certificate hypotheses. The excluded time 2K is exactly where sn vanishes. -/
theorem first_sheet_Q_pos {k p : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hp : p∈Ioc (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1) (hs2 : p < 2*K k) :
    let J := full k hk.1 hk.2
    0 < SE2Fold.Q (J.toJacobiData.a p) (J.toJacobiData.b p) (J.c p) (J.s p) (k^2) := by
  intro J
  let A := J.toJacobiData
  let B := J.leftBracket 0
  have kp := (J.pL_mem 0).1
  norm_num at kp; change J.K < J.p0 at kp
  have kr := kp.trans hp.1
  change p < 2*J.K at hs2
  have ss := J.signed_s_pos 0 (p := p) (by constructor <;> norm_num <;> linarith [J.K_pos])
  have cc := J.c_sign 0 p (by constructor <;> norm_num <;> linarith [J.K_pos])
  norm_num at ss cc
  have g : 0 <  -J.c p := by linarith
  have q := J.toJacobiInit.q_pos (J.p0_pos.trans hp.1)
  have ek := J.eps_odd 0; norm_num at ek
  have es := J.toJacobiInit.eps_strictMono kr
  rw [ek] at es
  have E : 1 ≤ J.E := by change 1 ≤ (full k hk.1 hk.2).E; rw [full_E]; exact completeSecond_ge_one hk
  have e := E.trans_lt es
  have en : J.eps p≠0 := (zero_lt_one.trans e).ne'
  have dd := J.d_pos p
  have a : A.a p= -J.c p-J.s p*J.d p/A.q p := by
    change (J.c p*(J.eps p-p)-J.d p*J.s p)/(p-J.eps p)=_
    change (J.c p*(J.eps p-p)-J.d p*J.s p)/(p-J.eps p)= -J.c p-J.s p*J.d p/(p-J.eps p)
    have qq : p-J.eps p≠0 := q.ne'
    field_simp [qq]; ring
  have b : A.b p= -J.c p+J.s p*J.d p/J.eps p := by
    dsimp [A,JacobiData.b,JacobiData.β1]; field_simp [en]; ring
  have bound := J.signed_f1_pos_cell 0 (p := p)
    ⟨hp.1,hp.2.trans_lt ((J.eL_le 0).trans_lt ((J.bR_mem 0).1.trans ((J.bR_mem 0).2.trans (J.pL_succ_mem 0).1)))⟩
  norm_num at bound
  have ap : 0 < A.a p := div_pos bound q
  have zle : A.a p*A.b p ≤ 1 := B.z_le_one_Icc ⟨hp.1.le,hp.2⟩
  change 0 < SE2Fold.Q (A.a p) (A.b p) _ _ _
  rw [a] at ap
  rw [a,b] at zle ⊢
  have cert := SE2Fold.Q_pos_of_sheet_bounds
    (m := k^2) ⟨sq_pos_of_pos hk.1,by nlinarith [hk.1,hk.2]⟩ g ss dd q e
    (by nlinarith [J.sc p]) (J.sd p) (complementary_energy hk kr.le) ap zle
  simpa only [neg_neg] using cert

theorem open_and_edge_Q_positive {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    let J := full k hk.1 hk.2
    let Q := fun p => SE2Fold.Q (J.toJacobiData.a p) (J.toJacobiData.b p) (J.c p) (J.s p) (k^2)
    (∀ p∈Ioo J.p0 J.p1, 0<Q p) ∧ (2*J.E < J.K → 0<Q J.p1) := by
  intro J Q
  constructor
  · intro p hp
    exact first_sheet_Q_pos hk ⟨hp.1,hp.2.le⟩ (hp.2.trans_le J.p1_le)
  · intro crit
    have lt : J.p1<2*J.K := by simpa [JacobiFull.p1] using (J.eL_lt_iff 0).2 crit
    exact first_sheet_Q_pos hk ⟨J.p0_lt_p1,le_rfl⟩ lt

end JacobiConcrete
