import SE2Conjugate.LateFoldExpansion

-- Independent source check for the reader's declaration 830. Adapted from
-- LateFoldExpansion.lean lines 98–105 in the SE(2) archive.
open SE2Fold SE2Fold.Late
set_option maxHeartbeats 1500000

theorem atlasErrorIdentity {s g m r δ η h D E : ℝ} (unit : s^2=1-g^2)
    (hD : 0<D) (A : D≤2*D+h*δ) (B : E≤2*E+h*η) :
    Q (g-h*(r/(2*D+h*δ))) (g+h*(r/(2*E+h*η))) (-g) s m
      -h*(linearCoeff g m*r/(2*D)) =
      h^2*errorValue D E m ![h,g,r,δ,η] := by
  rw [scaled_polynomial unit]
  simp [errorValue,max_eq_right A,max_eq_right B]
  field_simp [hD.ne',(hD.trans_le A).ne']
  ring

-- The remaining hypotheses admit E < 0 even with nonzero denominators.
example : ∃ s g δ η h D E : ℝ, s^2 = 1-g^2 ∧ 0 < D ∧
    D ≤ 2*D+h*δ ∧ E ≤ 2*E+h*η ∧ E < 0 ∧ 2*D+h*δ ≠ 0 ∧ 2*E+h*η ≠ 0 := by
  exact ⟨1,0,0,3,1,1,-1,by norm_num⟩

#print axioms atlasErrorIdentity
