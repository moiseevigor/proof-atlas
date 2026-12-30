import SE2Conjugate.AngularEndpointRegularity
import SE2Conjugate.AngularLocalPeriodImage
import SE2Conjugate.RayBoundaryRank

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology AmplitudeChart

def halfCoords (v : V3) : (ℝ×ℝ)×ℝ :=
  let W := tan (v 2/2)
  ((-(v 1-v 0*W)/2,-(v 0+v 1*W)/2),W)

/-- Vary the first half-angle component by h while keeping the real heading
and the transverse component fixed in the original endpoint coordinates. -/
def shiftEndpoint (v : V3) (h : ℝ) : V3 :=
  let W := tan (v 2/2)
  ![v 0+2*W*h/(1+W^2),v 1-2*h/(1+W^2),v 2]

theorem half_shift_endpoint (v : V3) (h : ℝ) :
    halfCoords (shiftEndpoint v h)=(((halfCoords v).1.1+h,(halfCoords v).1.2),(halfCoords v).2) := by
  let W := tan (v 2/2)
  change ((-((v 1-2*h/(1+W^2))-(v 0+2*W*h/(1+W^2))*W)/2,
    -((v 0+2*W*h/(1+W^2))+(v 1-2*h/(1+W^2))*W)/2),W)=_
  dsimp only [halfCoords]
  change _=((-(v 1-v 0*W)/2+h,-(v 0+v 1*W)/2),W)
  congr 2 <;> field_simp [show 1+W^2≠0 by positivity] <;> ring

theorem half_rectified_endpoint (s : ℝ) (y : V3) (hk : y 2∈Ioo (0:ℝ) 1) :
    halfCoords (rectifiedEndpoint s y)=(core (y 2) hk.1 hk.2).halfAngleTarget s (y 1/y 2) (y 0) := by
  rw [rectified_eq_concrete s y hk.1 hk.2];rfl

/-- At fixed real heading the inverse spatial change of coordinates
turns every forbidden smaller slope into a missing nearby physical endpoint. -/
theorem raw_rank_of_missing {s sv sw β R w : ℝ} {y : V3} (hk : y 2∈Ioo (0:ℝ) 1) (ht : 0<y 0)
    (heading : ((core (y 2) hk.1 hk.2).halfAngleTarget s (y 1/y 2) (y 0)).2≠0)
    (ray : halfCoords (rectifiedEndpoint s y)=((s*(β*R),sv*R),sw*w))
    (missing : ∀ b<β, ((s*(b*R),sv*R),sw*w)∉periodImage ((core (y 2) hk.1 hk.2).periodCount (y 0)) s) :
    (fderiv ℝ (rectifiedEndpoint s) y).range≠⊤ := by
  let n := (core (y 2) hk.1 hk.2).periodCount (y 0)
  let v := rectifiedEndpoint s y
  let toSource := fun z : V3 => (((z 2,z 1/z 2),z 0) : TimeSource)
  have hc : ContinuousAt toSource y := ((continuous_apply 2).continuousAt.prodMk ((continuous_apply 1).continuousAt.div (continuous_apply 2).continuousAt hk.1.ne')).prodMk (continuous_apply 0).continuousAt
  have cell := period_cell_neighborhood (x:=toSource y) hk ht s heading
  have near : ∀ᶠ z in 𝓝 y, halfCoords (rectifiedEndpoint s z)∈periodImage n s := by
    filter_upwards [hc cell] with z H
    obtain ⟨hz,pos,per⟩ := H
    exact ⟨z 2,hz,z 1/z 2,z 0,pos,per,(half_rectified_endpoint s z hz).symm⟩
  apply rank_obstruction_of_boundary (f:=rectifiedEndpoint s) (S:=halfCoords ⁻¹' periodImage n s) near _ (rectified_strict_at s y hk)
  intro nbhd
  let path := fun b : ℝ => shiftEndpoint v (s*((b-β)*R))
  have continuousPath : Continuous path := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [path,shiftEndpoint] <;> fun_prop
  have atZero : path β=v := by
    ext i;fin_cases i <;> simp [path,shiftEndpoint]
  have pre : path ⁻¹' (halfCoords ⁻¹' periodImage n s)∈𝓝 β := continuousPath.continuousAt (atZero ▸ nbhd)
  obtain ⟨δ,hd,ball⟩ := Metric.mem_nhds_iff.mp pre
  let b := β-δ/2
  have before : b<β := by dsimp [b];linarith
  have inside : b∈Metric.ball β δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr before)];dsimp [b];linarith
  have found := ball inside
  change halfCoords (shiftEndpoint v (s*((b-β)*R)))∈periodImage n s at found
  rw [half_shift_endpoint,show halfCoords v=_ from ray] at found
  apply missing b before
  convert found using 2 <;> dsimp <;> ring
end JacobiConcrete.HalfTurn
