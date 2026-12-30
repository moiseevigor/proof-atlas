import SE2Conjugate.ZeroSeamOrientation
import SE2Conjugate.ZeroWindingClock

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

/-- The entire cell-zero band lies in the principal heading lift. Hence
inverting the half-angle loses no winding information in this cell. -/
theorem zero_seam_lift_iff {k σ V W τ p : ℝ} (hk : k∈Ioo (0:ℝ) 1) (sg : σ^2=1)
    (hp : 0<p) (small : p<K k) :
    let f := oscillatingFlow hk σ (τ-p) (2*p)
    oscillatingChart (core k hk.1 hk.2) σ (τ-p) p=(0,V,W) ↔
      f 0= -2*V/(1+W^2) ∧ f 1= -2*W*V/(1+W^2) ∧ f 2=2*arctan W := by
  intro f
  have residual := oscillating_residual_range hk τ (r:=p) (by rwa [abs_of_pos hp])
  have principal : f 2∈Ioo (-π) π := by
    change σ*(_-amplitude k _ _ (τ-p+2*p))∈_
    rw [show τ-p+2*p=τ+p by ring]
    rcases sq_eq_one_iff.mp sg with h|h <;> rw [h] <;> norm_num <;>
      constructor <;> linarith [residual.1,residual.2]
  have ltA : amplitude k hk.1 hk.2 p<π/2 :=
    (firstIntegral_strictMono k hk.1 hk.2).lt_iff_lt.mp (by rw [integral_amplitude];exact small)
  have ap := amplitude_strictMono k hk.1 hk.2 hp
  rw [amplitude_zero] at ap
  have cp : cn k hk.1 hk.2 p≠0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ltA⟩).ne'
  have chart := oscillating_flow_target hk sg τ p cp
  change (-(f 1-f 0*tan (f 2/2))/2,-(f 0+f 1*tan (f 2/2))/2,tan (f 2/2))=_ at chart
  have den : 1+W^2≠0 := by positivity
  rw [←chart,Prod.mk.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨u,v,heading⟩
    rw [heading] at u v
    refine ⟨(eq_div_iff den).mpr ?_,(eq_div_iff den).mpr ?_,?_⟩
    · linear_combination 2*W*u-2*v
    · linear_combination -2*u-2*W*v
    · have h := congrArg arctan heading
      rw [arctan_tan (by linarith [principal.1]) (by linarith [principal.2])] at h
      linarith
  · rintro ⟨x,y,h⟩
    rw [x,y,h]; simp only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),tan_arctan]
    constructor
    · field_simp [den];ring
    · constructor
      · field_simp [den];ring
      · simp

end JacobiConcrete.Winding
