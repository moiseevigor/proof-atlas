import SE2Conjugate.RightThirdCertificate
import SE2Conjugate.RightFirstControl

noncomputable section
namespace SE2Fold.RightFace.ThirdControl

private theorem clear_gap {n : ℝ} (hn : n≠0) (k : ℝ) :
    n-k=n*(1-k/n) := by field_simp

private theorem clear_slope {n : ℝ} (hn : n≠0) (k A B : ℝ) :
    3*n*(A-(1-k/n)*B/3)=3*n*A-(n-k)*B := by field_simp

/-- B₂ is the upper endpoint value corrected by one third of the
interval length times its slope. The normalizing factor is positive. -/
theorem third_control_positive {r c : ℝ} (hr : 0<r) (hr1 : r<1) (hc : 0<c) (hc1 : c<1)
    (m0 : 0<1-r-4*r*c^2) (m1 : 0<r+4*c^2-1) (cut : lowerCut r c<1) :
    let p := faceCubic r c
    0<p.value 1-(1-lowerCut r c)*p.slope 1/3 := by
  intro p
  let n := 1-r-4*r*c^2
  let k := r*(1-c)*(n+2*(r*(r+4*c^2-1))*c)
  have G : gapNumerator r c=n*(1-lowerCut r c) := by
    change _=n*(1-k/n)
    rw [←clear_gap m0.ne']
    unfold gapNumerator k n
    ring
  have pos := third_weight_sum_positive hr hr1 hc hc1 m0 m1 (G ▸ mul_pos m0 (sub_pos.mpr cut))
  have eq : 3*n*(p.value 1-(1-lowerCut r c)*p.slope 1/3)=r*normalizedTarget r c := by
    change 3*n*(p.value 1-(1-k/n)*p.slope 1/3)=_
    rw [clear_slope m0.ne']
    dsimp [p,k,n,faceCubic,Cubic.value,Cubic.slope,normalizedTarget]
    ring
  apply pos_of_mul_pos_right (a:=3*n) _ (mul_nonneg (by norm_num) m0.le)
  rw [eq]; exact mul_pos hr pos

/-- Only the first interior Bernstein coefficient remains as a hypothesis. -/
theorem sign_of_one_control {a b g c s m : ℝ} (hg : 0<g) (hg1 : g<1)
    (hc : 0<c) (hc1 : c<1) (hm : 0<m) (hm1 : m<1)
    (unit : s^2=1-g^2) (face : m*(1-g^2)^2=1-g^2-4*g^2*c^2)
    (coord : b=g*(1-c)) (ratio : 2*(1-m)*g*c<m*(a-g)) (hi : a*b≤1) :
    let l := lowerCut (g^2) c
    let p := faceCubic (g^2) c
    0≤p.value l+(1-l)*p.slope l/3 → Q a b (-g) s m<0 := by
  intro l p B1
  obtain ⟨m0,m1,cut⟩ := second_face_lower_cut hg hg1 hc1 hm hm1 coord face
  have hr1 : g^2<1 := by nlinarith [mul_pos (sub_pos.mpr hg1) (by linarith : 0<1+g)]
  have B2 := third_control_positive (sq_pos_of_pos hg) hr1 hc hc1 m0 m1 ((cut.mp ratio).trans_le hi)
  exact FirstControl.sign_of_two_controls hg hg1 hc hc1 hm hm1 unit face coord ratio hi B1 B2.le
end SE2Fold.RightFace.ThirdControl
