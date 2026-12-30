import SE2Conjugate.RightCuspCharts

import SE2Conjugate.RightCuspHighCertificate

import SE2Conjugate.RightCuspLowCertificate

import SE2Conjugate.RightThirdControl

noncomputable section

namespace SE2Fold.RightFace.SecondControl

set_option maxHeartbeats 6000000

set_option maxRecDepth 8192

def normalizedTarget (r c : ℝ) : ℝ :=
  c*(18 - 12*c) + r*(c*(c*(c*(188*c - 272) + 152) - 70) + r*(c*(c*(c*(c*(c*(1336 - 672*c) - 1464) + 999) - 362) + 64) + r*(c*(c*(c*(c*(c*(c*(c*(128*c - 2112) + 4800) - 4732) + 2548) - 865) + 198) + 60) + r*(c*(c*(c*(c*(c*(c*(c*(c*(c*(1024*c - 1472) - 2880) + 7920) - 7680) + 4028) - 468) - 599) + 178) - 110) + r*(c*(c*(c*(c*(c*(c*(c*(c*(c*(c*(256*c - 256) - 1664) + 4800) - 5248) + 2192) + 752) - 1704) + 1077) - 130) + 2) + r*(c*r*(c*(c*(c*(c*(c*(16*c - 16) - 44) + 88) - 80) + 60) - 24) + c*(c*(c*(c*(c*(c*(c*(c*(128*c - 128) - 576) + 1376) - 1340) + 812) - 260) - 84) + 60) + 12) - 57) + 105) - 90) + 30) + 3) - 3

private theorem high_target {h : ℝ} (h0 : 0 ≤ h) (u : ℝ) :
    (8*(h^2 + 2*h + 2)^7)*normalizedTarget (u/(h^2 + 2*h + 2)) ((1+h)/2) = h^0*Cusp.High.target h u := by
  unfold normalizedTarget Cusp.High.target
  field_simp [show h^2 + 2*h + 2 ≠ 0 by positivity]
  ring

private theorem high_margin {h : ℝ} (h0 : 0 ≤ h) (u : ℝ) :
    (2*(h^2 + 2*h + 2)^3)*ThirdControl.gapNumerator (u/(h^2 + 2*h + 2)) ((1+h)/2) = h^0*Cusp.High.margin h u := by
  unfold ThirdControl.gapNumerator Cusp.High.margin
  field_simp [show h^2 + 2*h + 2 ≠ 0 by positivity]
  ring

private theorem low_target {h : ℝ} (u : ℝ) :
    (8*(1+h^2)^7)*normalizedTarget (1-h^2+h^4*u/(1+h^2)) (h/2) = h^13*Cusp.Low.target h u := by
  unfold normalizedTarget Cusp.Low.target
  field_simp [show 1+h^2 ≠ 0 by positivity]
  ring

private theorem low_margin {h : ℝ} (u : ℝ) :
    (2*(1+h^2)^3)*ThirdControl.gapNumerator (1-h^2+h^4*u/(1+h^2)) (h/2) = h^5*Cusp.Low.margin h u := by
  unfold ThirdControl.gapNumerator Cusp.Low.margin
  field_simp [show 1+h^2 ≠ 0 by positivity]
  ring
theorem normalized_positive {r c : ℝ} (hr : 0<r) (hc : 0<c) (hc1 : c<1)
    (m0 : 0<1-r-4*r*c^2) (m1 : 0<r+4*c^2-1)
    (gap : 0<ThirdControl.gapNumerator r c) : 0<normalizedTarget r c := by
  apply Cusp.cover (P := fun r c => 0<ThirdControl.gapNumerator r c → 0<normalizedTarget r c) hr hc hc1 m0 m1 _ _ gap
  · intro h u h0 h1 u0 u1 g
    have M := low_margin (h:=h) u
    have G := mul_pos (show 0<2*(1+h^2)^3 by positivity) g
    rw [M] at G
    have T := Cusp.Low.positive h0 h1 u0 u1 (pos_of_mul_pos_right G (by positivity)).le
    have E := low_target (h:=h) u
    have H := mul_pos (show 0<h^13 by positivity) T
    rw [←E] at H
    exact pos_of_mul_pos_right H (by positivity)
  · intro h u h0 h1 u0 u1 g
    have M := high_margin h0 u
    have G := mul_pos (show 0<2*(h^2+2*h+2)^3 by positivity) g
    rw [M, pow_zero, one_mul] at G
    have T := Cusp.High.positive h0 h1 u0 u1 G.le
    have E := high_target h0 u
    rw [pow_zero, one_mul] at E
    rw [← E] at T
    exact pos_of_mul_pos_right T (by positivity)

private theorem clear_control {n : ℝ} (hn : n≠0) (k A B C D : ℝ) :
    3*n^2*((A+k/n*(B+k/n*(C+k/n*(n*D))))+
      (1-k/n)*(B+2*(k/n)*C+3*(k/n)^2*(n*D))/3) =
    3*(n^2*A+n*k*B+k^2*C+k^3*D)+(n-k)*(n*B+2*k*C+3*k^2*D) := by
  field_simp; ring

/-- The first interior control is strictly positive on the full physical domain. -/
theorem second_control_positive {r c : ℝ} (hr : 0<r) (hc : 0<c) (hc1 : c<1)
    (m0 : 0<1-r-4*r*c^2) (m1 : 0<r+4*c^2-1) (cut : lowerCut r c<1) :
    let l := lowerCut r c
    let p := faceCubic r c
    0<p.value l+(1-l)*p.slope l/3 := by
  intro l p
  let n := 1-r-4*r*c^2
  let k := r*(1-c)*(n+2*(r*(r+4*c^2-1))*c)
  have G : ThirdControl.gapNumerator r c=n*(1-lowerCut r c) := by
    change _=n*(1-k/n)
    have H : n*(1-k/n)=n-k := by field_simp [show n≠0 from m0.ne']
    rw [H]
    unfold ThirdControl.gapNumerator k n
    ring
  have P := normalized_positive hr hc hc1 m0 m1 (G ▸ mul_pos m0 (sub_pos.mpr cut))
  have D : p.cubic=n*(-3*r*(1-c)) := by dsimp [p,faceCubic,n];ring
  have E : 3*n^2*(p.value l+(1-l)*p.slope l/3)=c*r^2*(1-c)*normalizedTarget r c := by
    unfold Cubic.value Cubic.slope
    change 3*n^2*((p.constant+k/n*(p.linear+k/n*(p.quadratic+k/n*p.cubic)))+
      (1-k/n)*(p.linear+2*(k/n)*p.quadratic+3*(k/n)^2*p.cubic)/3)=_
    rw [D,clear_control m0.ne']
    dsimp [p,k,n,faceCubic,normalizedTarget]
    ring
  apply pos_of_mul_pos_right (a:=3*n^2) _ (by positivity)
  rw [E]
  have w := sub_pos.mpr hc1
  positivity

/-- Strict negativity on the second face, including its upper endpoint. -/
theorem second_face_negative {a b g c s m : ℝ} (hg : 0<g) (hg1 : g<1)
    (hc : 0<c) (hc1 : c<1) (hm : 0<m) (hm1 : m<1)
    (unit : s^2=1-g^2) (face : m*(1-g^2)^2=1-g^2-4*g^2*c^2)
    (coord : b=g*(1-c)) (ratio : 2*(1-m)*g*c<m*(a-g)) (hi : a*b≤1) :
    Q a b (-g) s m<0 := by
  obtain ⟨m0,m1,cut⟩ := second_face_lower_cut hg hg1 hc1 hm hm1 coord face
  have B := second_control_positive (sq_pos_of_pos hg) hc hc1 m0 m1 ((cut.mp ratio).trans_le hi)
  exact ThirdControl.sign_of_one_control hg hg1 hc hc1 hm hm1 unit face coord ratio hi B.le

end SE2Fold.RightFace.SecondControl
