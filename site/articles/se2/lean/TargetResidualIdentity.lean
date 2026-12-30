import SE2Conjugate.TargetWeight
import SE2Conjugate.ComplementDriftRoot

noncomputable section
namespace SE2Inverse.SignedBranch
open Real Set PairOrder

/-- The two original target-line residuals in quarter-integral notation. -/
def targetResidual (long : Bool) (n : ℕ) (V w a u : ℝ) :=
  let k := sqrt (targetModulus V w a u)
  let q := targetDrift u V w a
  let Q := arcDrift k (π/2)
  let B := arcDrift k (arcsin (sqrt (sigma u V a)))
  if long then q-2*((n:ℝ)+1)*Q+B else q-2*(n:ℝ)*Q-B

def weightedResidual (long : Bool) (n : ℕ) (V w a u : ℝ) :=
  sqrt (targetModulus V w a u-cutoff w a)*targetResidual long n V w a u

theorem weighted_residual_identity (long : Bool) (n : ℕ) {V w a u : ℝ}
    (hv : 1<V) (hw : 0<w) (ha : |a|<1) (an : a≠0)
    (hm : targetModulus V w a u∈Ioo (cutoff w a) 1) :
    weightedResidual long n V w a u =
      required V w a - scalarLevel long n (cutoff w a) (targetModulus V w a u) := by
  let m := targetModulus V w a u
  let r := cutoff w a
  have rp : 0<r := (cutoff_bounds hw ha).1
  have k := ComplementDrift.modulus (show m∈Ioo (0:ℝ) 1 from ⟨rp.trans hm.1,hm.2⟩)
  have ss := (sigma_in_unit (u:=u) hv ha an).1
  have ratio : r/m=sigma u V a := by
    change r/(r/sigma u V a)=_
    field_simp [rp.ne',ss.ne']
  have D := weighted_required_drift hv hw ha an u
  rw [←D]
  cases long with
  | false =>
    change sqrt (m-r)*(targetDrift u V w a-2*(n:ℝ)*arcDrift (sqrt m) (π/2)-_) =
      sqrt (m-r)*targetDrift u V w a - sqrt (m-r)*(2*(n:ℝ)*arcDrift (sqrt m) (π/2)+arcDrift (sqrt m) (arcsin (sqrt (r/m))))
    rw [ratio]; ring
  | true =>
    change sqrt (m-r)*(targetDrift u V w a-2*((n:ℝ)+1)*arcDrift (sqrt m) (π/2)+_) =
      sqrt (m-r)*targetDrift u V w a - sqrt (m-r)*(2*(n:ℝ)*arcDrift (sqrt m) (π/2)+arcDrift (sqrt m) (π-arcsin (sqrt (r/m))))
    rw [ratio,ComplementDrift.reflected_drift k]; ring

end SE2Inverse.SignedBranch
