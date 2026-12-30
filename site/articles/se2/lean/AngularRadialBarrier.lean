import SE2Conjugate.PhysicalRotatingBarrier
import SE2Conjugate.RadialTangentMotion
import SE2Conjugate.AngularRayPeriodPredicate

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.Separatrix

/-- At the minimum slope of the separatrix graph the strict rotating
barrier rules out a source, at every positive transverse scale. -/
theorem radial_contact_excludes_period (n : ℕ) {w : ℝ} (hw : 0<w) :
    ¬rayHasPeriod n w (tangentSlope w) 1 1 1 := by
  rintro ⟨k,hk,ψ,t,R,ht,hr,_,hit⟩
  let J := core k hk.1 hk.2
  obtain ⟨_,pos,_,val,minimal⟩ := analytic_slope_is_minimum hw
  have above := J.physical_rotating_barrier 1 ψ t (by norm_num) ht
  dsimp only at above
  simp only [one_mul] at hit
  rw [hit] at above
  have gap := above hw.ne'
  simp only [abs_of_pos hw,abs_of_pos (mul_pos pos hr)] at gap
  have least := minimal (show R∈Ioi (0:ℝ) from hr)
  rw [←val] at least
  exact ((div_lt_iff₀ hr).mpr gap).not_ge least
end JacobiConcrete.HalfTurn
