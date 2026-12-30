import SE2Conjugate.AngularEndpointClock
import SE2Conjugate.Modulus

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology

/-- At a whole period the half-angle heading vanishes. A nonzero heading
therefore puts the normalized physical clock strictly between integers. -/
theorem period_clock_interior {k ψ t s : ℝ} (hk : k∈Ioo (0:ℝ) 1) (ht : 0<t)
    (heading : ((core k hk.1 hk.2).halfAngleTarget s ψ t).2≠0) :
    let J := core k hk.1 hk.2
    let n := J.periodCount t
    t/(4*(k*K k)) ∈ Ioo (n:ℝ) ((n:ℝ)+1) := by
  intro J n
  let T := 4*(k*K k)
  have dp : 0<T := mul_pos (by norm_num) (mul_pos hk.1 (K_pos k hk.1 hk.2))
  have lo : (n:ℝ)≤t/T := Nat.floor_le (div_pos ht dp).le
  refine ⟨lt_of_le_of_ne lo ?_,Nat.lt_floor_add_one _⟩
  intro h
  have eqn := (eq_div_iff dp.ne').mp h
  let p := 2*(n:ℝ)*J.K
  have clock : 2*J.k*p=t := by
    change 2*k*(2*(n:ℝ)*K k)=t
    rw [←eqn];dsimp only [T];ring
  have target := J.half_angle_atlas s (ψ+p) p
  rw [add_sub_cancel_right,clock] at target
  apply heading
  change (J.halfAngleTarget s ψ t).2=0
  rw [target];simp only [p,J.s_even,mul_zero,zero_mul,zero_div]

abbrev TimeSource := (ℝ×ℝ)×ℝ

/-- In modulus, phase and time coordinates, all nearby sources stay in the
same clock cell if the actual endpoint has nonzero half-angle heading. -/
theorem period_cell_neighborhood {x : TimeSource} (hk : x.1.1∈Ioo (0:ℝ) 1) (ht : 0<x.2)
    (s : ℝ) (heading : ((core x.1.1 hk.1 hk.2).halfAngleTarget s x.1.2 x.2).2≠0) :
    ∀ᶠ y : TimeSource in 𝓝 x, ∃ hy : y.1.1∈Ioo (0:ℝ) 1, 0<y.2 ∧
      (core y.1.1 hy.1 hy.2).periodCount y.2=(core x.1.1 hk.1 hk.2).periodCount x.2 := by
  let n := (core x.1.1 hk.1 hk.2).periodCount x.2
  have kc : Continuous (fun y : TimeSource => y.1.1) := continuous_fst.comp continuous_fst
  have Kc := (hasDerivAt_K x.1.1 hk.1 hk.2).continuousAt.comp (f:=fun y : TimeSource => y.1.1) kc.continuousAt
  have den : 0<4*(x.1.1*K x.1.1) := mul_pos (by norm_num) (mul_pos hk.1 (K_pos _ hk.1 hk.2))
  have ratio : ContinuousAt (fun y : TimeSource => y.2/(4*(y.1.1*K y.1.1))) x :=
    continuous_snd.continuousAt.div (continuousAt_const.mul (kc.continuousAt.mul Kc)) den.ne'
  obtain ⟨lo,hi⟩ := period_clock_interior hk ht heading
  filter_upwards [kc.continuousAt (Ioo_mem_nhds hk.1 hk.2),continuous_snd.continuousAt (lt_mem_nhds ht),
    ratio (Ioo_mem_nhds lo hi)] with y hy pos cell
  refine ⟨hy,pos,(Nat.floor_eq_iff (div_pos pos (mul_pos (by norm_num) (mul_pos hy.1 (K_pos _ hy.1 hy.2)))).le).mpr ⟨cell.1.le,cell.2⟩⟩
end JacobiConcrete.HalfTurn
