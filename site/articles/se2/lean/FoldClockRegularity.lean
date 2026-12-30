import SE2Conjugate.FoldClockVariation
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter SE2Inverse.PairOrder
open scoped Topology
def foldPhysicalClock (n : ℕ) (p : ℝ×ℝ) := 2*p.1*(2*n*K p.1+firstIntegral p.1 p.2)
def foldPhysicalU (n : ℕ) (w : ℝ) (p : ℝ×ℝ) :=
  periodDrift n p.1 p.2*(sqrt (1-p.1^2*sliceZ p.1 p.2 w^2)/speed p.1 p.2)
def foldPhysicalV (n : ℕ) (w : ℝ) (p : ℝ×ℝ) :=
  periodDrift n p.1 p.2*(p.1*sliceZ p.1 p.2 w*cos p.2/speed p.1 p.2)+p.1*sliceZ p.1 p.2 w*sin p.2
def foldPhysicalMomentum (w : ℝ) (p : ℝ×ℝ) :=
  2/(p.1*(1+w^2))*(sqrt (1-p.1^2*sliceZ p.1 p.2 w^2)/speed p.1 p.2)

set_option backward.isDefEq.respectTransparency false in
/-- Joint regularity of the clock and both target coordinates on the interior sheet. -/
theorem fold_clock_target_differentiable (n : ℕ) {k a w : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hs : sin a≠0) (hz : 0<sliceZ k a w) :
    DifferentiableAt ℝ (foldPhysicalClock n) (k,a) ∧
    DifferentiableAt ℝ (foldPhysicalU n w) (k,a) ∧ DifferentiableAt ℝ (foldPhysicalV n w) (k,a) := by
  let p := (k,a)
  let d := fun v : ℝ×ℝ => speed v.1 v.2
  let z := fun v : ℝ×ℝ => sliceZ v.1 v.2 w
  let A := fun v : ℝ×ℝ => sqrt (1-v.1^2*z v^2)/d v
  let B := fun v : ℝ×ℝ => v.1*z v*cos v.2/d v
  let q := fun v : ℝ×ℝ => periodDrift n v.1 v.2
  let U := fun v => q v*A v
  let V := fun v : ℝ×ℝ => q v*B v+v.1*z v*sin v.2
  let T := fun v : ℝ×ℝ => 2*v.1*(2*n*K v.1+firstIntegral v.1 v.2)
  have dc (v : ℝ) : DifferentiableAt ℝ (fun _ : ℝ×ℝ => v) p := differentiableAt_const _
  have x : DifferentiableAt ℝ (fun v : ℝ×ℝ => v.1) p := differentiableAt_fst
  have y : DifferentiableAt ℝ (fun v : ℝ×ℝ => v.2) p := differentiableAt_snd
  have I (b : ℝ×ℝ → ℝ) (db : DifferentiableAt ℝ b p) :
      DifferentiableAt ℝ (fun v : ℝ×ℝ => firstIntegral v.1 (b v)) p ∧
      DifferentiableAt ℝ (fun v : ℝ×ℝ => secondIntegral v.1 (b v)) p := by
    have e := (hasStrictFDerivAt_firstIntegral p.1 (b p) hk.1 hk.2).differentiableAt
    have f := (hasStrictFDerivAt_secondIntegral p.1 (b p) hk.1 hk.2).differentiableAt
    exact ⟨e.comp (f:=fun v : ℝ×ℝ => (v.1,b v)) p (x.prodMk db),f.comp (f:=fun v : ℝ×ℝ => (v.1,b v)) p (x.prodMk db)⟩
  have fixed := I _ (dc (π/2))
  have angle := I _ y
  have dq : DifferentiableAt ℝ q p := ((dc _).mul (fixed.1.sub fixed.2)).add (angle.1.sub angle.2)
  have dt : DifferentiableAt ℝ T p := ((dc _).mul x).mul (((dc _).mul fixed.1).add angle.1)
  have dd : DifferentiableAt ℝ d p := ((dc _).sub ((x.pow 2).mul (y.sin.pow 2))).sqrt (radicand_pos k hk.1 hk.2 a).ne'
  have rad : 0<1-(w*d p/(k*sin a))^2 := sqrt_pos.mp hz
  have den : (fun v : ℝ×ℝ => v.1*sin v.2) p≠0 := mul_ne_zero hk.1.ne' hs
  let denom := fun v : ℝ×ℝ => v.1*sin v.2
  have denomD : DifferentiableAt ℝ denom p := x.mul y.sin
  let quot := fun v => w*d v/denom v
  have quotientD : DifferentiableAt ℝ quot p := by
    unfold quot
    simp_rw [div_eq_mul_inv]
    exact ((dc w).mul dd).mul (denomD.inv den)
  have dz : DifferentiableAt ℝ z p :=
    ((dc _).sub (quotientD.pow 2)).sqrt rad.ne'
  have bound : z p^2≤1 := by rw [show z p^2=_ from sq_sqrt rad.le]; linarith [sq_nonneg (w*d p/(k*sin a))]
  have pos : 0<1-k^2*z p^2 := by
    have := mul_le_mul_of_nonneg_left bound (sq_nonneg k)
    nlinarith [hk.1,hk.2,mul_pos (sub_pos.mpr hk.2) (show 0<1+k by linarith [hk.1])]
  have hd : d p≠0 := (speed_pos k hk.1 hk.2 a).ne'
  have da : DifferentiableAt ℝ A p := by
    unfold A
    simp_rw [div_eq_mul_inv]
    exact (((dc 1).sub ((x.pow 2).mul (dz.pow 2))).sqrt pos.ne').mul (dd.inv hd)
  have db : DifferentiableAt ℝ B p := by
    unfold B
    simp_rw [div_eq_mul_inv]
    exact ((x.mul dz).mul y.cos).mul (dd.inv hd)
  exact ⟨dt,dq.mul da,(dq.mul db).add ((x.mul dz).mul y.sin)⟩
end JacobiConcrete.HalfTurn
