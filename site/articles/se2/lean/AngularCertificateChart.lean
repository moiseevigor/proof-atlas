import SE2Conjugate.AngularCertificateFactors

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- Every admissible source is represented by an interior point of the
certificate strip. The transverse coordinate is reconstructed from r. -/
theorem certificate_chart_covers {m a : ℝ} (mem : (m,a)∈angularDomain (3/4)) :
    let r := (sqrt m*sin a)^2
    ∃ ξ ζ : ℝ, 0<ξ ∧ ζ∈Ioo (0:ℝ) 1 ∧ m=1-16/25*exp (-ξ) ∧
      r=9/25+(m-9/25)*sin (π/2*ζ)^2 := by
  intro r
  obtain ⟨floor,top,_⟩ := certificate_factors mem
  change 9/25<r at floor
  change r<m at top
  have high : m<1 := mem.2.1
  let e := (1-m)/(16/25)
  have ep : 0<e := div_pos (sub_pos.mpr high) (by norm_num)
  have el : e<1 := (div_lt_one (by norm_num : (0:ℝ)<16/25)).mpr (by linarith)
  let s := (r-9/25)/(m-9/25)
  have mp : 0<m-9/25 := sub_pos.mpr (floor.trans top)
  have sp : 0<s := div_pos (sub_pos.mpr floor) mp
  have sl : s<1 := (div_lt_one mp).mpr (by linarith)
  let v := arcsin (sqrt s)
  have root := sqrt_pos.mpr sp
  have rootL : sqrt s<1 := by simpa using sqrt_lt_sqrt sp.le sl
  have vp : 0<v := arcsin_pos.mpr root
  have vtop : v<π/2 := arcsin_lt_pi_div_two.mpr rootL
  have sinV : sin v=sqrt s := sin_arcsin (by linarith) rootL.le
  have pp : 0<π/2 := by linarith [pi_pos]
  refine ⟨-log e,v/(π/2),neg_pos.mpr (log_neg ep el),⟨div_pos vp pp,(div_lt_one pp).mpr vtop⟩,?_,?_⟩
  · rw [neg_neg,exp_log ep];dsimp [e];ring
  · rw [mul_div_cancel₀ _ pp.ne',sinV,sq_sqrt sp.le]
    dsimp [s];rw [mul_div_cancel₀ _ mp.ne'];ring
end JacobiConcrete.HalfTurn
