import SE2Conjugate.AngularRayCriterion
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology

/-- Every physical threshold source supplies a minimizing acute amplitude
at its own modulus. Its coordinates still reproduce the given radius. -/
theorem angular_threshold_source_min {n : ℕ} (hn : 0<n) {k ψ t R w su sv sw : ℝ}
    (hk : k∈Ioo (0:ℝ) 1) (ht : 0<t) (hr : 0<R) (hw : 0<w)
    (u2 : su^2=1) (v2 : sv^2=1) (w2 : sw^2=1)
    (per : (core k hk.1 hk.2).periodCount t=n)
    (ray : (core k hk.1 hk.2).halfAngleTarget su ψ t=((su*(angularThreshold n w*R),sv*R),sw*w)) :
    ∃ a B : ℝ, (k^2,a)∈angularDomain w ∧
      R=k*abs (sin B)*(cos a*SE2Inverse.PairOrder.periodDrift n k a+speed k a*sin a)/speed k a ∧
      IsMinOn (fun p : ℝ × ℝ => angularSlope n (sqrt p.1) p.2 w) (angularDomain w) (k^2,a) := by
  obtain ⟨_,below,least⟩ := angular_threshold_least hn hw
  obtain ⟨a,B,ha,coord⟩ := angular_exterior_reduction hk ht hr hw below u2 v2 w2 per ray
  obtain ⟨mem,eqn⟩ := angular_component_slope hk ha n hr.ne' coord
  rw [mul_div_cancel_right₀ _ hr.ne'] at eqn
  refine ⟨a,B,mem,(Prod.mk.inj (Prod.mk.inj coord).2).1,isMinOn_iff.mpr ?_⟩
  intro p hp
  simpa only [Prod.fst,Prod.snd,sqrt_sq hk.1.le,←eqn] using least p hp

/-- A positive actual period lies strictly past the first Maxwell time
in the rotating clock. Identifying that time with cut time is a separate input. -/
theorem positive_period_past_maxwell {k t : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (period : 0<(core k hk.1 hk.2).periodCount t) :
    2*k*(full k hk.1 hk.2).p0<t := by
  have Kp := K_pos k hk.1 hk.2
  have bound : 1≤t/(4*(k*K k)) := Nat.floor_pos.mp period
  have whole := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) (mul_pos hk.1 Kp))).mp bound
  have root := (full k hk.1 hk.2).p0_mem.2
  change _<2*K k at root
  linarith only [mul_lt_mul_of_pos_left root (mul_pos (by norm_num : (0:ℝ)<2) hk.1),whole]

end JacobiConcrete.HalfTurn
