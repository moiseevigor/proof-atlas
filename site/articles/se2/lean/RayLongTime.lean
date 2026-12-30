import SE2Conjugate.MaxwellJoin

noncomputable section
namespace JacobiConcrete
open Set Real

/-- On the open period-zero long branch, physical time crosses the first
Maxwell time exactly as the radius crosses the transition radius. -/
theorem ray_long_time_order {α k : ℝ} (ha : α ∈ Ioo 0 (π/2))
    (hk : k ∈ Ioo (sin α) 1) :
    let s := sin α
    let J := core k ((sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])).trans hk.1) hk.2
    let t := 2*k*(2*J.K-Seam.quarterPhase s k)
    let T := 2*k*J.toJacobiFull.toJacobiPeriodic.pM 0
    let R := Seam.longRadius 0 s (k^2)
    let C := maxwellTransitionRadius 0 α
    (t < T ↔ R < C) ∧ (t = T ↔ R = C) ∧ (T < t ↔ C < R) := by
  intro s J t T R C
  have sp : 0 < s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have ik : k ∈ Ioo (0:ℝ) 1 := ⟨sp.trans hk.1,hk.2⟩
  let a := maxwellTransition 0 α
  obtain ⟨ia,wa⟩ := maxwell_transition_spec 0 ha
  have ha' : s < a := (sq_lt_sq₀ sp.le ia.1.le).mp (maxwell_threshold_radius 0 ha ia wa).1
  let p := J.toJacobiFull.toJacobiPeriodic.pM 0
  let v := 2*J.K-p
  let u := Seam.quarterPhase s k
  have band := (J.toJacobiFull.toJacobiPeriodic.pM_spec 0).1
  norm_num [Set.mem_Ioo] at band
  change J.K < p ∧ p < 2*J.K at band
  have hv : v ∈ Icc 0 J.K := by dsimp [v]; constructor <;> linarith [band.1,band.2]
  obtain ⟨qu,ks,_⟩ := Seam.quarter_spec ik sp hk.1.le
  have hu : u ∈ Icc 0 J.K := ⟨qu.1.le,qu.2⟩
  let w := fun x => k^2*J.s2 x
  have inc : StrictMonoOn w (Icc 0 J.K) := fun x hx y hy xy =>
    mul_lt_mul_of_pos_left (J.s2_strictMonoOn hx hy xy) (sq_pos_of_pos ik.1)
  have wu : w u = s^2 := by change k^2*J.s u^2=_; rw [←mul_pow,ks]
  have wv : w v = maxwellWeight 0 k := by
    change k^2*J.s (2*J.K-p)^2=_
    rw [J.s_reflect,maxwellWeight,maxwellAmplitude,dif_pos ik]
    rfl
  let radius := fun x : ℝ => Seam.longRadius 0 s (x^2)
  have rad : StrictMonoOn radius (Ioo s 1) := by
    intro x hx y hy xy
    simpa [radius,Seam.longRadius,Seam.cellDrift,sqrt_sq (sp.trans hx.1).le,
      sqrt_sq (sp.trans hy.1).le] using Seam.long_increasing sp 0 hx hy xy
  have join : C = radius a := maxwell_threshold_long 0 ha ia wa
  have aa : a ∈ Ioo s 1 := ⟨ha',ia.2⟩
  have low : (v < u) ↔ R < C := by
    rw [←inc.lt_iff_lt hv hu,wv,wu,←wa,join]
    exact ((maxwell_weight_strictMono 0).lt_iff_lt ik ia).trans (rad.lt_iff_lt hk aa).symm
  have high : (u < v) ↔ C < R := by
    rw [←inc.lt_iff_lt hu hv,wu,wv,←wa,join]
    exact ((maxwell_weight_strictMono 0).lt_iff_lt ia ik).trans (rad.lt_iff_lt aa hk).symm
  have pos : 0 < 2*k := by linarith [ik.1]
  have before : t < T ↔ R < C := by
    change 2*k*(2*J.K-u) < 2*k*p ↔ _
    rw [mul_lt_mul_iff_right₀ pos,←low]; dsimp [v]; constructor <;> intro h <;> linarith
  have after : T < t ↔ C < R := by
    change 2*k*p < 2*k*(2*J.K-u) ↔ _
    rw [mul_lt_mul_iff_right₀ pos,←high]; dsimp [v]; constructor <;> intro h <;> linarith
  refine ⟨before,?_,after⟩
  rw [le_antisymm_iff, le_antisymm_iff]
  exact and_congr (not_lt.symm.trans (not_congr after) |>.trans not_lt) (not_lt.symm.trans (not_congr before) |>.trans not_lt)

end JacobiConcrete
