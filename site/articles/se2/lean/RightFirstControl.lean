import SE2Conjugate.RightFirstCertificate
import SE2Conjugate.RightFaceCubic

noncomputable section
namespace SE2Fold.RightFace.FirstControl

private theorem clear_gap {n : ℝ} (hn : n≠0) (k : ℝ) :
    n-k=n*(1-k/n) := by field_simp

private theorem clear_value {n : ℝ} (hn : n≠0) (k A B C D : ℝ) :
    n^2*(A+k/n*(B+k/n*(C+k/n*(n*D)))) =
      n^2*A+n*k*B+k^2*C+k^3*D := by field_simp;ring

/-- The normalized certificate target and the actual cubic value at z₀ differ
by explicit positive factors. -/
theorem first_control_positive {r c : ℝ} (hr : 0<r) (hr1 : r<1) (hc : 0<c) (hc1 : c<1)
    (m0 : 0<1-r-4*r*c^2) (m1 : 0<r+4*c^2-1) (cut : lowerCut r c<1) :
    0<(faceCubic r c).value (lowerCut r c) := by
  let n := 1-r-4*r*c^2
  let k := r*(1-c)*(n+2*(r*(r+4*c^2-1))*c)
  have G : gapNumerator r c=(1-r-4*r*c^2)*(1-lowerCut r c) := by
    change _=n*(1-k/n)
    rw [←clear_gap m0.ne']
    unfold gapNumerator k n
    ring
  have T := first_weight_sum_positive hr hr1 hc hc1 m0 m1 (G ▸ mul_pos m0 (sub_pos.mpr cut))
  have eq : (1-r-4*r*c^2)^2*(faceCubic r c).value (lowerCut r c) =
      c^2*r^4*(1-c)^2*(r+4*c^2-1)*normalizedTarget r c := by
    let p := faceCubic r c
    have D : p.cubic=n*(-3*r*(1-c)) := by dsimp [p,faceCubic,n];ring
    change n^2*(p.constant+k/n*(p.linear+k/n*(p.quadratic+k/n*p.cubic)))=_
    rw [D,clear_value m0.ne']
    dsimp [p,k,n,faceCubic,normalizedTarget]
    ring
  apply pos_of_mul_pos_right (a:=(1-r-4*r*c^2)^2) _ (sq_nonneg _)
  rw [eq];have w := sub_pos.mpr hc1;positivity
/-- For the physical second face only the two interior controls remain as
sign hypotheses. Both endpoint controls follow from proved inequalities. -/
theorem sign_of_two_controls {a b g c s m : ℝ} (hg : 0<g) (hg1 : g<1)
    (hc : 0<c) (hc1 : c<1) (hm : 0<m) (hm1 : m<1)
    (unit : s^2=1-g^2) (face : m*(1-g^2)^2=1-g^2-4*g^2*c^2)
    (coord : b=g*(1-c)) (ratio : 2*(1-m)*g*c<m*(a-g)) (hi : a*b≤1) :
    let l := lowerCut (g^2) c
    let p := faceCubic (g^2) c
    0≤p.value l+(1-l)*p.slope l/3 →
      0≤p.value 1-(1-l)*p.slope 1/3 → Q a b (-g) s m<0 := by
  intro l p B1 B2
  obtain ⟨m0,m1,cut⟩ := second_face_lower_cut hg hg1 hc1 hm hm1 coord face
  have lower := cut.mp ratio
  have hr1 : g^2<1 := by nlinarith [mul_pos (sub_pos.mpr hg1) (by linarith : 0<1+g)]
  have B0 := first_control_positive (sq_pos_of_pos hg) hr1 hc hc1 m0 m1 (lower.trans_le hi)
  exact second_face_sign_of_controls hg hg1 hc hc1 hm hm1 unit face coord lower hi B0.le B1 B2
end SE2Fold.RightFace.FirstControl
