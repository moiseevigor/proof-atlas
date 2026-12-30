import SE2Conjugate.ResidualDriftSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real Set JacobiConcrete

private theorem coord_gap (x y z : ℝ) : ![x,y,z] 2=z := rfl

/-- All recorded angle intervals are short and their centers lie in the
positive-sine half-turn. The third coordinate is the full angle gap. -/
theorem recorded_short_ranges {p : Fin 3 → ℝ}
    (member : ∃ e∈ResidualPartition.recorded, ∃ s∈e.2.leaves e.1, p∈s) :
    0<p 0 ∧ p 0≤0.84 ∧ 0<p 1 ∧ p 1<π ∧ 0<p 2 ∧ p 2≤0.1 := by
  obtain ⟨e,he,hp⟩ := (ResidualPartition.recorded_partition_cover p).mpr member
  simp only [ResidualPartition.recorded,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals
    subst e
    have m := hp.1 0; have M := hp.2 0
    have a := hp.1 1; have A := hp.2 1
    have d := hp.1 2; have D := hp.2 2
    norm_num [coord_gap] at m M a A d D
    exact ⟨by linarith only [m],by linarith only [M],by linarith only [a],by linarith only [A,pi_gt_three],by linarith only [d],by linarith only [D]⟩

private theorem residual_cap {k a b : ℝ} (hk : k∈Ioo (0:ℝ) 1) (m : k^2≤0.84)
    (ab : a≤b) (gap : b-a≤0.1) : arcDisplacement k a b≤1/4 := by
  rw [arc_density hk]
  have C : Continuous (fun x => k^2*sin x^2/speed k x) :=
    Continuous.div (by fun_prop) (speed_continuous k) (fun x => (speed_pos k hk.1 hk.2 x).ne')
  have bound (x : ℝ) : k^2*sin x^2/speed k x≤5/2 := by
    have num := (mul_le_of_le_one_right (sq_nonneg k) (sin_sq_le_one x)).trans m
    have sp := speed_sq k x hk.1 hk.2
    have pos := speed_pos k hk.1 hk.2 x
    have lower : (0.4:ℝ)≤speed k x := by nlinarith
    apply (div_le_iff₀ pos).mpr;linarith
  have H := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) ab
    (C.intervalIntegrable a b) (intervalIntegrable_const (c:=(5/2:ℝ))) (fun x _ => bound x)
  rw [intervalIntegral.integral_const,smul_eq_mul] at H
  linarith

/-- Uniform displacement and residual bounds for the actual endpoint lifts
on all sixteen boxes. -/
theorem recorded_arc_caps (I : Trial) {t μ δ : ℝ} (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I t
    let k := sqrt T.m
    let a := μ-δ/2
    let b := μ+δ/2
    (∃ e∈ResidualPartition.recorded, ∃ s∈e.2.leaves e.1, ![T.m,μ,δ]∈s) →
    k*sin a=T.z/T.h → k*cos a=T.f → k*sin b=T.D/T.h → k*cos b=T.g →
    0<T.B ∧ T.B≤δ ∧ T.residual adm≤1/4 := by
  intro T k a b mem sa ca sb cb
  obtain ⟨_,m,mu,muπ,d,cap⟩ := recorded_short_ranges mem
  change T.m≤0.84 at m
  change 0<μ at mu
  change μ<π at muπ
  change 0<δ at d
  change δ≤0.1 at cap
  have hk := T.modulus_mem adm
  have len : b-a=δ := by dsimp [a,b];ring
  have disp : T.B=k*(cos a-cos b) := by
    rw [mul_sub,ca,cb,(angle_circles T adm.1).1]
  have diff : cos a-cos b=2*sin μ*sin (δ/2) := by dsimp [a,b];rw [cos_sub,cos_add];ring
  have bp : 0<T.B := by
    rw [disp,diff];have := sin_pos_of_pos_of_lt_pi mu muπ
    have := sin_pos_of_pos_of_lt_pi (show 0<δ/2 by linarith) (by linarith [pi_gt_three])
    have : 0<k := hk.1
    positivity
  have c := abs_cos_sub_cos_le b a
  rw [abs_sub_comm (cos b),len,abs_of_pos d] at c
  have bn : T.B≤δ := by
    rw [disp]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans c) hk.1.le).trans
      (by simpa using mul_le_mul_of_nonneg_right hk.2.le d.le)
  have span : b-a∈Ioo 0 (2*π) := by rw [len];exact ⟨d,by linarith [pi_gt_three]⟩
  refine ⟨bp,bn,?_⟩
  rw [T.residual_of_lifts adm span sa ca sb cb]
  exact residual_cap hk ((sq_sqrt adm.2.2.2.1.le).le.trans m)
    (by linarith only [len,d]) (len.trans_le cap)

/-- On the recorded boxes the low-level predicate for a nonnegative
axial ratio reduces to its level inequality. A sufficiently short arc
also gives a direct test before evaluating the residual. -/
theorem recorded_low_level_reduction (I : Trial) {t μ δ : ℝ} (lo : -(π/2)<t/2)
    (hi : t/2<π/2) (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I t
    let k := sqrt T.m
    let a := μ-δ/2
    let b := μ+δ/2
    let L := Seam.cellDrift T.m
    let N := I.slopeLevel T.z
    let z := T.A/T.B
    (∃ e∈ResidualPartition.recorded, ∃ s∈e.2.leaves e.1, ![T.m,μ,δ]∈s) →
    k*sin a=T.z/T.h → k*cos a=T.f → k*sin b=T.D/T.h → k*cos b=T.g →
    0≤z → ((N<1/2 ∧ Count.radius I<L) ↔ N<1/2) ∧ (2*δ*z≤4.08 → N<1/2) := by
  intro T k a b L N z mem sa ca sb cb zp
  obtain ⟨bp,bd,res⟩ := recorded_arc_caps I (t:=t) (μ:=μ) (δ:=δ) adm mem sa ca sb cb
  have drift : (4.08:ℝ)<L := recorded_drift_above_four (p:=![T.m,μ,δ]) mem
  have gap : δ≤0.1 := (recorded_short_ranges (p:=![T.m,μ,δ]) mem).2.2.2.2.2
  have A : T.B*z=T.A := by dsimp only [z];field_simp [show T.B≠0 from bp.ne']
  have ap : 0≤T.A := by rw [←A];exact mul_nonneg bp.le zp
  have lv : N=(T.A-T.residual adm)/L := by
    change I.slopeLevel T.z=T.physicalLevel adm
    unfold Trial.slopeLevel;exact dif_pos adm
  have lp : 0<L := by linarith
  constructor
  · refine ⟨And.left,fun n => ⟨n,?_⟩⟩
    rw [lv] at n
    have cap := (div_lt_iff₀ lp).mp n
    have rad : Count.radius I≤T.A+T.B := by
      rw [short_arc_radius I lo hi]
      apply (sqrt_le_iff).mpr
      exact ⟨add_nonneg ap bp.le,by nlinarith only [mul_nonneg ap bp.le]⟩
    linarith only [rad,cap,bd,gap,res,drift]
  · intro test
    rw [lv];apply (div_lt_iff₀ lp).mpr
    have ax := mul_le_mul_of_nonneg_right bd zp
    rw [A] at ax
    linarith only [ax,drift,test,(T.residual_range adm).1]

end SE2Inverse.Trial.Chart
