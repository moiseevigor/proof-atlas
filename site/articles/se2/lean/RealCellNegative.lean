import Mathlib.Analysis.Real.Pi.Bounds
import SE2Conjugate.RealCellPositive
import SE2Conjugate.UpperEdgeBounds
noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set

/-- On the negative quarter the incomplete energy differs from sine by at
most the complete energy excess. -/
theorem real_cell_energy_floor {k n A : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n) (lo : -(π/2)≤A) :
    2*n+sin A+(1-k^2)/4 < cellE n k A := by
  let δ := 1-k^2
  have hp : 0<δ := by dsimp [δ];nlinarith [hk.1,hk.2]
  have mono : Monotone (fun x => secondIntegral k x-sin x) := by
    apply monotone_of_hasDerivAt_nonneg (fun x => (hasDerivAt_secondIntegral k x).sub (hasDerivAt_sin x))
    intro x;apply sub_nonneg.mpr
    calc cos x ≤ |cos x| := le_abs_self _
         _ = sqrt (cos x^2) := (sqrt_sq_eq_abs _).symm
         _ ≤ speed k x := sqrt_le_sqrt (by nlinarith only [sin_sq_add_cos_sq x,mul_nonneg (show 0≤1-k^2 from hp.le) (sq_nonneg (sin x))])
  have negE : secondIntegral k (-(π/2))= -Floquet.E k := by
    change (∫ x in (0:ℝ)..-(π/2), speed k x)= -(∫ x in (0:ℝ)..(π/2), speed k x)
    rw [←intervalIntegral.integral_symm]
    simpa [speed] using (intervalIntegral.integral_comp_neg (f:=speed k) (a:=π/2) (b:=(0:ℝ))).symm
  have inc := mono lo
  change secondIntegral k (-(π/2))-sin (-(π/2))≤_ at inc
  rw [negE,sin_neg,sin_pi_div_two] at inc
  have bound : 1+δ*π/8≤Floquet.E k := complete_second_margin hk
  have extra : 1+δ/4<Floquet.E k := by linarith only [bound,mul_pos hp (show 0<π-2 by linarith [Real.pi_gt_three])]
  change 2*n+sin A+δ/4<2*n*Floquet.E k+secondIntegral k A
  have ep : 1≤Floquet.E k := by linarith
  change -Floquet.E k- -1 ≤ secondIntegral k A-sin A at inc
  nlinarith only [extra,inc,mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr ep)]

theorem real_cell_negative_energy {k n A : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n)
    (angle : A∈Ioo (-(π/2)) 0) (pos : 0<cellV n k A) (root : cellAlpha n k A=0) :
    -(1/2)<sin A ∧ 2*n-1/2<cellE n k A := by
  let s := -sin A
  let c := cos A
  let e := cellE n k A
  let d := speed k A
  let δ := 1-k^2
  have sp : 0<s := neg_pos.mpr (sin_neg_of_neg_of_neg_pi_lt angle.2 (by linarith [angle.1,pi_pos]))
  have s1 : s≤1 := by dsimp [s];linarith [neg_one_le_sin A]
  have dp : 0<δ := by dsimp [δ];nlinarith [hk.1,hk.2]
  have d1 : δ≤1 := by dsimp [δ];nlinarith [sq_nonneg k]
  have circ : c^2+s^2=1 := by dsimp [s,c];linarith [sin_sq_add_cos_sq A]
  have rad : d^2=c^2+δ*s^2 := by
    have H := sq_sqrt (radicand_pos k hk.1 hk.2 A).le
    change (speed k A)^2=_ at H
    dsimp [d,c,s,δ];linear_combination H-sin_sq_add_cos_sq A
  have coeff := (real_cell_root_identities hk hn angle.1.le pos root).1
  have atRoot : e*s<c*d := by dsimp [s,c,d,e];linarith only [coeff]
  have floor := real_cell_energy_floor hk hn angle.1.le
  have EF : 2*n-s+δ/4<e := by simpa [s,e,δ] using floor
  have cs : 2*(c*d) ≤ 2*c^2+δ*s^2 := by nlinarith only [rad,sq_nonneg (d-c)]
  have side : s<1/2 := by
    by_contra! H
    have loss := mul_le_mul_of_nonneg_right s1 (show 0≤δ*(s-1/2) from mul_nonneg dp.le (sub_nonneg.mpr H))
    have cap := mul_le_mul_of_nonneg_right d1 (sub_nonneg.mpr H)
    nlinarith only [loss,cap,mul_lt_mul_of_pos_right EF sp,cs,circ,atRoot,
      mul_nonneg (sub_nonneg.mpr hn) sp.le,H]
  exact ⟨by dsimp [s] at side;linarith,by change _<e;linarith⟩

theorem real_cell_negative_substitution {k s c d e r z : ℝ} (hz : 0<z) (arc : s= -r*z*c)
    (height : e*z=d) (circle : c^2+s^2=1) (speed : d^2+k^2*s^2=1) :
    orderingNumerator k s c d e*z^3=d^3*c^3*SE2UpperEdge.G (k^2) r z := by
  have E := (eq_div_iff hz.ne').mpr height
  rw [arc] at circle speed ⊢
  rw [E]
  unfold orderingNumerator SE2UpperEdge.G
  field_simp [hz.ne']
  linear_combination d^3*c*(-r*(z-1)^2*(z+1)^2*speed+(r*z^4+r+z^2-1)*circle)

private theorem negative_drift {k n A : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n)
    (angle : A∈Ioo (-(π/2)) 0) (pos : 0<cellV n k A) (root : cellAlpha n k A=0) :
    (1-k^2)∈Ioo (0:ℝ) (1/4) ∧ (1-k^2)*(cellQ n k A/n)<3/4 := by
  have crit := ((real_cell_root_location hk hn ⟨angle.1.le,by linarith [angle.2,pi_pos]⟩ pos root).2.2).mp angle.2
  let h := sqrt (1-k^2)
  have dp : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have hp : 0<h := sqrt_pos.mpr dp
  have paired : h*K k < Floquet.E k := paired_complete_bound hk
  have Kp : 0<K k := (core k hk.1 hk.2).K_pos
  have half : h<1/2 := by
    by_contra! hbad
    linarith only [crit,paired,mul_le_mul_of_nonneg_right hbad Kp.le]
  have hs : h^2=1-k^2 := sq_sqrt dp.le
  have large : 3/4<k^2 := by nlinarith only [hs,mul_pos (sub_pos.mpr half) (show 0<1/2+h by linarith)]
  have bound : 2*(1-k^2)*(K k-Floquet.E k)<3/4 := drift_complement_bound hk large
  have mono : Monotone (fun x => firstIntegral k x-secondIntegral k x) := by
    apply monotone_of_hasDerivAt_nonneg (fun x => (hasDerivAt_firstIntegral k hk.1 hk.2 x).sub (hasDerivAt_secondIntegral k x))
    intro x;exact sub_nonneg.mpr ((speed_le_one k x).trans (one_le_weight k hk.1 hk.2 x))
  have gap := mono angle.2.le
  change _ ≤ firstIntegral k 0-secondIntegral k 0 at gap
  rw [firstIntegral_zero,secondIntegral_zero,sub_zero] at gap
  have loss : cellQ n k A/n≤2*(K k-Floquet.E k) := by
    apply (div_le_iff₀ (by linarith : 0<n)).mpr
    unfold cellQ;linarith
  exact ⟨⟨dp,by linarith⟩,(mul_le_mul_of_nonneg_left loss dp.le).trans_lt (by linarith only [bound])⟩

theorem real_cell_negative_numerator {k n A : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n)
    (angle : A∈Ioo (-(π/2)) 0) (pos : 0<cellV n k A) (root : cellAlpha n k A=0) :
    0<orderingNumerator k (sin A) (cos A) (speed k A) (cellE n k A) := by
  let s := sin A
  let c := cos A
  let d := speed k A
  let e := cellE n k A
  let q := cellQ n k A
  let z := d/e
  let r := -s*e/(c*d)
  have small := (real_cell_negative_energy hk hn angle pos root).2
  have np : 0<n := by linarith
  have ep : 0<e := by change 0<cellE n k A;linarith
  have cp : 0<c := cos_pos_of_mem_Ioo ⟨angle.1,by linarith [angle.2,pi_pos]⟩
  have sn : s<0 := sin_neg_of_neg_of_neg_pi_lt angle.2 (by linarith [angle.1,pi_pos])
  have dp : 0<d := speed_pos k hk.1 hk.2 A
  have zp : 0<z := div_pos dp ep
  have rp : 0<r := div_pos (mul_pos (neg_pos.mpr sn) ep) (mul_pos cp dp)
  obtain ⟨PD,fact,_,_,_⟩ := real_cell_root_identities hk hn angle.1.le pos root
  change 0<c*d+e*s at PD
  have cut : r<1 := (div_lt_one (mul_pos cp dp)).mpr (by linarith)
  change q*(c*d+e*s)=d*(c*e-d*s) at fact
  have rel : q*(1-r)=e*(1+r*z^2) := by
    dsimp only [r,z];field_simp [cp.ne',dp.ne',ep.ne'];linear_combination fact
  have eq : e<q := by
    have right := mul_pos ep (mul_pos rp (sq_pos_of_pos zp))
    have qp : 0<q := (mul_pos_iff_of_pos_right (sub_pos.mpr cut)).mp (rel ▸ mul_pos ep (by positivity))
    nlinarith only [rel,mul_pos qp rp,right]
  obtain ⟨hm,drift⟩ := negative_drift hk hn angle pos root
  have zratio : (d/n)/(e/n)=z := by dsimp [z];field_simp
  have norm : 0<SE2UpperEdge.G (k^2) r ((d/n)/(e/n)) := by
    apply SE2UpperEdge.G_pos (e:=e/n) (q:=q/n)
    · apply (lt_div_iff₀ np).mpr;change _<cellE n k A;linarith
    · exact div_lt_div_of_pos_right eq np
    · exact ⟨div_pos dp np,(div_le_one np).mpr ((speed_le_one k A).trans hn)⟩
    · exact hm
    · exact drift
    · exact ⟨rp,cut⟩
    · rw [zratio];linear_combination rel/n
  rw [zratio] at norm
  have arc : s= -r*z*c := by dsimp [r,z];field_simp
  have ht : e*z=d := by dsimp [z];field_simp
  have sc : c^2+s^2=1 := by dsimp [s,c];linarith [sin_sq_add_cos_sq A]
  have sd : d^2+k^2*s^2=1 := by
    have H := sq_sqrt (radicand_pos k hk.1 hk.2 A).le
    change d^2=_ at H;linarith
  have I := real_cell_negative_substitution zp arc ht sc sd
  exact (mul_pos_iff_of_pos_right (pow_pos zp 3)).mp (I.symm ▸ mul_pos (mul_pos (pow_pos dp 3) (pow_pos cp 3)) norm)

theorem real_cell_negative_margin {k n A : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n)
    (angle : A∈Ioo (-(π/2)) 0) (pos : 0<cellV n k A) (root : cellAlpha n k A=0) :
    let e := cellE n k A
    0≤(n-1)*(32*n^2+8*n-3)/4 ∧ (n-1)*(32*n^2+8*n-3)/4 <
      e*(e^2-1)-(1-k^2)*(2*n*(K k-Floquet.E k)+3*e) := by
  intro e
  have E : 2*n-1/2<e := (real_cell_negative_energy hk hn angle pos root).2
  have cut := (negative_drift hk hn angle pos root).1.2
  have G : 2*(1-k^2)*(K k-Floquet.E k)<3/4 := drift_complement_bound hk (by linarith)
  let a := 2*n-1/2
  have ap : 3/2≤a := by dsimp [a];linarith
  have comp : 0<e^2+e*a+a^2-7/4 := by nlinarith only [ap,E,sq_nonneg e,sq_nonneg (a-3/2),mul_pos (show 0<e by linarith) (show 0<a by linarith)]
  have poly : a*(a^2-7/4)-3*n/4=(n-1)*(32*n^2+8*n-3)/4 := by dsimp [a];ring
  refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hn) (by nlinarith [sq_nonneg n])) (by norm_num),?_⟩
  rw [←poly]
  nlinarith only [mul_pos (show 0<e-a from sub_pos.mpr E) comp,
    mul_lt_mul_of_pos_right cut (show 0<3*e by linarith),
    mul_lt_mul_of_pos_right G (show 0<n by linarith)]

theorem real_cell_ordering_numerator_positive {k n A : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n)
    (strip : A∈Icc (-(π/2)) π) (pos : 0<cellV n k A) (root : cellAlpha n k A=0) :
    0<orderingNumerator k (sin A) (cos A) (speed k A) (cellE n k A) := by
  obtain ⟨L,l,R,r,_,_,region⟩ := real_cell_positive_interval hk hn
  have inner := (region A strip).mp pos
  rcases lt_trichotomy A 0 with neg|eq|posA
  · exact real_cell_negative_numerator hk hn ⟨l.1.trans inner.1,neg⟩ pos root
  · subst A
    have ep : 1<cellE n k 0 := by
      have E : 1≤Floquet.E k := completeSecond_ge_one hk
      simp only [cellE,secondIntegral_zero,add_zero]
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr E)]
    simp only [orderingNumerator,sin_zero,cos_zero,speed,zero_pow (by decide : 2≠0),
      mul_zero,sub_zero,sqrt_one,one_mul,zero_mul,zero_add,one_pow]
    exact mul_pos (by linarith) (by nlinarith [sq_nonneg (cellE n k 0-1)])
  · exact real_cell_acute_numerator hk hn ⟨posA,inner.2.trans r.2⟩ pos root

end SE2Inverse.ZeroHeading
