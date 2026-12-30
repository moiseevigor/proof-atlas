import SE2Conjugate.RealCellOrdering
import SE2Conjugate.SeamConvexity
noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set

def boundaryPolynomial (w x : ℝ) :=
  4*w^2*(x-2)^2+w*(-8*x^2+19*x-4)+3*x*(2*x-1)

/-- At the lower boundary the linear Taylor coefficient is a positive term
plus x(1−2x) times a positive quadratic. -/
theorem real_cell_boundary_positive {w x : ℝ} (hw : 0<w) (hx : 0<x) (hx1 : x<1)
    (active : 1/4-x^2≤w) : 0<boundaryPolynomial w x := by
  by_cases mid : 1/2≤x
  · have coeff : 0< -8*x^2+19*x-4 := by nlinarith [mul_pos hx (sub_pos.mpr hx1)]
    unfold boundaryPolynomial
    nlinarith [mul_nonneg (sq_nonneg w) (sq_nonneg (x-2)),mul_pos hw coeff,
      mul_nonneg hx.le (show 0≤2*x-1 by linarith)]
  · let a := 1/4-x^2
    have small : 0<1-2*x := by linarith
    have base : boundaryPolynomial a x=
        x*(1-x)*(3-2*x)*(1-2*x)*(1+4*x*(1-x))/4 := by unfold boundaryPolynomial a;ring
    have p0 : 0<boundaryPolynomial a x := by
      rw [base];have u : 0<1-x := by linarith
      have v : 0<3-2*x := by linarith
      positivity
    let b := 4-x+x*(1-2*x)*(12-14*x+4*x^2)
    have bp : 0<b := by
      have quad : 0<12-14*x+4*x^2 := by nlinarith [sq_nonneg x]
      dsimp [b];nlinarith [mul_pos (mul_pos hx small) quad]
    have diff : boundaryPolynomial w x=boundaryPolynomial a x+
        (w-a)*b+4*(w-a)^2*(x-2)^2 := by unfold boundaryPolynomial a b;ring
    rw [diff]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg p0 (mul_nonneg (show 0≤w-a from sub_nonneg.mpr active) bp.le)) (by positivity)

def positiveSignFactor (D r w : ℝ) :=
  D*(2+r*(1-w))^2+2*r^2*w+3*r*w-3*r-4

theorem real_cell_factor_positive {D r w : ℝ} (hr : 0<r) (hw : 0<w) (cut : r*w<1)
    (one : w<1) (lower : 4*w<D) (circle : 1/(1+r^2*w)<D) :
    0<positiveSignFactor D r w := by
  let c := 1/(1+r^2*w)
  let x := r*w
  have den : 0<1+r^2*w := by positivity
  have xp : 0<x := mul_pos hr hw
  have inc : StrictMono (fun t => positiveSignFactor t r w) := by
    intro a b h
    unfold positiveSignFactor
    have fac : 0<2+r*(1-w) := by nlinarith [mul_pos hr (sub_pos.mpr one)]
    nlinarith [mul_pos (sub_pos.mpr h) (sq_pos_of_pos fac)]
  by_cases low : 4*w≤c
  · have con := (le_div_iff₀ den).mp low
    have bound : 4*w+4*x^2≤1 := by dsimp [x];nlinarith
    have half : x<1/2 := by nlinarith
    have lin : (2*r+1)*w<1 := by
      change r*w<1 at cut
      have prod := mul_pos (show 0<1/2-x by linarith) (show 0<3/2-x by linarith)
      dsimp [x] at bound prod;nlinarith
    have val : positiveSignFactor c r w=
        r*(r+1)*(1-r*w)*(1-(2*r+1)*w)/(1+r^2*w) := by
      dsimp [positiveSignFactor,c];field_simp;ring
    apply lt_trans _ (inc circle)
    rw [show (fun t => positiveSignFactor t r w) (1/(1+r^2*w))=positiveSignFactor c r w by rfl,val]
    exact div_pos (mul_pos (mul_pos (mul_pos hr (by linarith)) (sub_pos.mpr cut)) (sub_pos.mpr lin)) den
  · have con := (div_le_iff₀ den).mp (le_of_not_ge low)
    have active : 1/4-x^2≤w := by dsimp [x];nlinarith
    have eq : w*positiveSignFactor (4*w) r w=boundaryPolynomial w x := by
      dsimp [positiveSignFactor,boundaryPolynomial,x];ring
    exact ((mul_pos_iff_of_pos_left hw).mp (eq ▸ real_cell_boundary_positive hw xp cut active)).trans (inc lower)

def orderingNumerator (k s c d e : ℝ) :=
  d*s*((e^2-d^2)^2+2*e^2*(1-2*k^2*c^2))+c*e*(1-4*k^2*s^2)*(e^2-d^2)

/-- Polynomial substitution on the acute branch, written without a square root
by using its positive cosine. -/
theorem real_cell_positive_substitution {k s c d e r z : ℝ} (hz : 0<z)
    (arc : s=r*z*c) (height : e*z=d)
    (speed : d^2+k^2*s^2=1) :
    orderingNumerator k s c d e * (r*z^3)=d^3*c*positiveSignFactor (d^2) r (z^2) := by
  have radius : e=d/z := (eq_div_iff hz.ne').mpr height
  rw [arc] at speed
  rw [radius,arc]
  unfold orderingNumerator positiveSignFactor
  field_simp [hz.ne']
  linear_combination -4*d^3*c*(1+r-r*z^2)*speed

/-- The time-derivative numerator in the manuscript is strictly positive
at every positive-amplitude physical root, for all real n ≥ 1. -/
theorem real_cell_acute_numerator {k n A : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n)
    (angle : A∈Ioo 0 π) (vpos : 0<cellV n k A) (root : cellAlpha n k A=0) :
    0<orderingNumerator k (sin A) (cos A) (speed k A) (cellE n k A) := by
  let s := sin A
  let c := cos A
  let d := speed k A
  let e := cellE n k A
  let q := cellQ n k A
  have sp : 0<s := sin_pos_of_pos_of_lt_pi angle.1 angle.2
  have dp : 0<d := speed_pos k hk.1 hk.2 A
  have E := completeSecond_ge_one hk
  have emono := strictMono_of_deriv_pos (f:=secondIntegral k) (fun x => by
    rw [(hasDerivAt_secondIntegral k x).deriv];exact speed_pos k hk.1 hk.2 x)
  have Ei := emono angle.1
  rw [secondIntegral_zero] at Ei
  have ep : 2<e := by
    change 2<2*n*Floquet.E k+secondIntegral k A
    change 1≤Floquet.E k at E
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤Floquet.E k by linarith)]
  have Qmono : Monotone (fun x => firstIntegral k x-secondIntegral k x) := by
    apply monotone_of_hasDerivAt_nonneg (fun x => (hasDerivAt_firstIntegral k hk.1 hk.2 x).sub (hasDerivAt_secondIntegral k x))
    intro x;exact sub_nonneg.mpr ((speed_le_one k x).trans (one_le_weight k hk.1 hk.2 x))
  have Q := Qmono angle.1.le
  change firstIntegral k 0-secondIntegral k 0 ≤ _ at Q
  rw [firstIntegral_zero,secondIntegral_zero,sub_self] at Q
  have qp : 0<q := by
    have gap : 0<K k-Floquet.E k := sub_pos.mpr (by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K)
    dsimp [q,cellQ]; linarith [mul_pos (show 0<2*n by linarith) gap]
  obtain ⟨Dpos,factor,_,_,_⟩ := real_cell_root_identities hk hn (by linarith [angle.1,pi_pos]) vpos root
  change q*(c*d+e*s)=d*(c*e-d*s) at factor
  have beta : 0<c*e-d*s := (mul_pos_iff_of_pos_left dp).mp (factor ▸ mul_pos qp Dpos)
  have cp : 0<c := (mul_pos_iff_of_pos_right (show 0<e by linarith)).mp (by linarith [mul_pos dp sp])
  let z := d/e
  let r := s/(c*z)
  have zp : 0<z := div_pos dp (by linarith)
  have rp : 0<r := div_pos sp (mul_pos cp zp)
  have arc : s=r*z*c := by dsimp [r];field_simp
  have height : e*z=d := by dsimp [z];field_simp
  have circ : c^2+s^2=1 := by dsimp [s,c];linarith [sin_sq_add_cos_sq A]
  have speedEq : d^2+k^2*s^2=1 := by
    have rad := sq_sqrt (radicand_pos k hk.1 hk.2 A).le
    change d^2=1-k^2*s^2 at rad;linarith
  have cut : r*z^2<1 := by
    dsimp only [r];rw [div_mul_eq_mul_div,div_lt_one (mul_pos cp zp)]
    have sz : s*z<c := by dsimp [z];rw [←mul_div_assoc,div_lt_iff₀ (by linarith : 0<e)];linarith
    nlinarith only [mul_lt_mul_of_pos_right sz zp]
  have lower : 4*z^2<d^2 := by rw [←height,mul_pow];nlinarith only [mul_pos (show 0<e^2-4 by nlinarith only [ep,sq_nonneg (e-2)]) (sq_pos_of_pos zp)]
  have cone : 1/(1+r^2*z^2)<d^2 := by
    have cs : c^2*(1+r^2*z^2)=1 := by rw [arc] at circ;linear_combination circ
    have sep : c^2<d^2 := by nlinarith only [speedEq,circ,mul_pos (show 0<1-k^2 by nlinarith [hk.1,hk.2]) (sq_pos_of_pos sp)]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [cs,mul_lt_mul_of_pos_right sep (show 0<1+r^2*z^2 by positivity)]
  have ww : z^2<1 := by linarith only [lower,speedEq,mul_nonneg (sq_nonneg k) (sq_nonneg s)]
  have pos := real_cell_factor_positive rp (sq_pos_of_pos zp) cut ww lower cone
  have I := real_cell_positive_substitution zp arc height speedEq
  exact (mul_pos_iff_of_pos_right (mul_pos rp (pow_pos zp 3))).mp
    (I.symm ▸ mul_pos (mul_pos (pow_pos dp 3) cp) pos)

end SE2Inverse.ZeroHeading
