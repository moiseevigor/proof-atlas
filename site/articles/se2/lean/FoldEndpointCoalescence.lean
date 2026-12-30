import SE2Conjugate.FoldCompactFiber
import SE2Conjugate.FoldClockBranch
import SE2Conjugate.AngularSlopeSmooth
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter
open scoped Topology
/-- Uniform compactness below the heading excludes escaping sources at
either radial endpoint. A singleton limiting (slope,V) fiber suffices. -/
theorem fold_endpoint_coalescence {n : ℕ} (hn : 0<n) {b w v : ℝ} (hw : 0<w) (bw : b<w)
    {p : ℝ×ℝ}
    (unique : ∀ q∈angularDomain w, angularSlope n (sqrt q.1) q.2 w=b →
      foldPhysicalV n w (sqrt q.1,q.2)=v → q=p)
    {ι : Type*} {l : Filter ι} {u : ι → ℝ×ℝ}
    (onRay : ∀ᶠ i in l, u i∈angularDomain w ∧ angularSlope n (sqrt (u i).1) (u i).2 w=b)
    (target : Tendsto (fun i => foldPhysicalV n w (sqrt (u i).1,(u i).2)) l (𝓝 v)) :
    Tendsto u l (𝓝 p) := by
  let src := fun q : ℝ×ℝ => (sqrt q.1,q.2)
  let F := fun q : ℝ×ℝ => (angularSlope n (sqrt q.1) q.2 w,foldPhysicalV n w (src q))
  let s := {q ∈ angularDomain w | angularSlope n (sqrt q.1) q.2 w≤b}
  have compact : IsCompact s := angular_compact_sublevel hw bw hn
  have cont : ContinuousOn F s := by
    intro q hq
    have mem : q∈angularDomain w := hq.1
    obtain ⟨hk,ha,dom⟩ := angular_domain_bounds hw mem
    have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
    have z := (angular_denominator_bound hk ha hw dom).1
    have co := (fold_clock_target_differentiable n hk sp.ne' z).2.2.continuousAt
    have sc : ContinuousAt src q := continuousAt_fst.sqrt.prodMk continuousAt_snd
    exact ((angular_slope_smooth n hw mem).continuousAt.prodMk
      (co.comp (f:=src) sc)).continuousWithinAt
  have first : Tendsto (fun i => angularSlope n (sqrt (u i).1) (u i).2 w) l (𝓝 b) :=
    tendsto_const_nhds.congr' (onRay.mono fun i h => h.2.symm)
  exact SE2Inverse.fold_compact_fiber_limit compact cont
    (v:=(b,v)) (fun q h eq => unique q h.1 (congrArg Prod.fst eq) (congrArg Prod.snd eq))
    (onRay.mono fun i h => ⟨h.1,h.2.le⟩) (first.prodMk_nhds target)

/-- The physical gap vanishes at a one-source target, without a continuity
assumption on either selected inverse branch. -/
theorem fold_singleton_target_gap {n : ℕ} (hn : 0<n) {b w v : ℝ} (hw : 0<w) (bw : b<w)
    {p : ℝ×ℝ} (mem : p∈angularDomain w)
    (unique : ∀ q∈angularDomain w, angularSlope n (sqrt q.1) q.2 w=b →
      foldPhysicalV n w (sqrt q.1,q.2)=v → q=p)
    {ι : Type*} {l : Filter ι} (L R : ι → ℝ×ℝ)
    (rays : ∀ u ∈ ({L,R} : Set (ι → ℝ×ℝ)),
      (∀ᶠ i in l, u i∈angularDomain w ∧ angularSlope n (sqrt (u i).1) (u i).2 w=b) ∧
      Tendsto (fun i => foldPhysicalV n w (sqrt (u i).1,(u i).2)) l (𝓝 v)) :
    Tendsto (fun i => foldPhysicalClock n (sqrt (R i).1,(R i).2)-
      foldPhysicalClock n (sqrt (L i).1,(L i).2)) l (𝓝 0) := by
  have convergence (u) (hu : u∈({L,R} : Set (ι → ℝ×ℝ))) :=
    fold_endpoint_coalescence hn hw bw unique (rays u hu).1 (rays u hu).2
  have chart : ContinuousAt (fun q : ℝ×ℝ => (sqrt q.1,q.2)) p := continuousAt_fst.sqrt.prodMk continuousAt_snd
  exact fold_physical_gap_limit n (angular_domain_bounds hw mem).1
    (chart.tendsto.comp (convergence L (by simp))) (chart.tendsto.comp (convergence R (by simp)))
end JacobiConcrete.HalfTurn
