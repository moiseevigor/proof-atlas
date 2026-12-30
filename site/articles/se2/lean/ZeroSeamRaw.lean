import SE2Conjugate.ZeroSeamLift
import SE2Conjugate.RawWindingFiber

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

def zeroSeamData (s : ℝ×ℝ×ℝ×ℝ) : Fin 4 → ℝ :=
  if hk : s.2.1∈Ioo (0:ℝ) 1 then
    let f := oscillatingFlow hk s.1 (s.2.2.1-s.2.2.2) 0
    ![f 3,f 4,f 5,2*s.2.2.2]
  else 0

def seamOscillatingPhysical (V W : ℝ) (v : Fin 4 → ℝ) : Prop :=
  physicalWindingSource (-2*V/(1+W^2)) (-2*W*V/(1+W^2)) (2*arctan W) 0 v ∧
  1+2*(v 2^2-v 1^2)∈Ioo (-1:ℝ) 1

/-- Reconstruction sends a chart source to a unit physical momentum and
positive travel time with oscillating energy and the required real lift. -/
theorem zero_seam_data_reaches {V W : ℝ} {s : ℝ×ℝ×ℝ×ℝ} (mem : zeroSeamSource V W s) :
    seamOscillatingPhysical V W (zeroSeamData s) := by
  rcases s with ⟨σ,k,τ,p⟩
  obtain ⟨sg,hk,_,hp,small,target⟩ := mem
  change σ^2=1 at sg
  change 0<p at hp
  let f := oscillatingFlow hk σ (τ-p)
  have raw : zeroSeamData (σ,k,τ,p)=![f 0 3,f 0 4,f 0 5,2*p] := dif_pos hk
  unfold seamOscillatingPhysical
  rw [raw]
  have hit := (zero_seam_lift_iff hk sg hp small).mp target
  let J := full k hk.1 hk.2
  let m := τ-p
  have ds := J.sd m
  have cs := J.sc m
  change J.d m^2=1-k^2*J.s m^2 at ds
  constructor
  · refine ⟨?_,by change 0<2*p;linarith,f,oscillating_flow_solves hk sg _,?_,hit.1,hit.2.1,by simpa using hit.2.2⟩
    · change (σ*k*J.s (m+0))^2+(-σ*J.d (m+0))^2=1
      simp only [add_zero,mul_pow,neg_sq,sg,one_mul,ds];ring
    · ext i;fin_cases i <;> simp [f,oscillatingFlow]
  · change 1+2*((k*J.c (m+0))^2-(-σ*J.d (m+0))^2)∈_
    simp only [add_zero,mul_pow,neg_sq,sg,one_mul,ds]
    have eq : k^2*J.c m^2-(1-k^2*J.s m^2)=k^2-1 := by linear_combination k^2*cs
    rw [eq];constructor <;> nlinarith [hk.1,hk.2]

/-- Every physical source in the oscillating energy interval has a
normalized representative with exactly the original momentum and time. -/
theorem zero_seam_data_surjective {V W : ℝ} {v : Fin 4 → ℝ} (mem : seamOscillatingPhysical V W v) :
    ∃ s, zeroSeamSource V W s ∧ zeroSeamData s=v := by
  obtain ⟨⟨unit,time,f,hf,init,hx,hy,hθ⟩,energy⟩ := mem
  simp only [Int.cast_zero,zero_mul,add_zero] at hθ
  obtain ⟨k,hk,σ,ψ,sg,_,flow⟩ := oscillating_flow_representation unit energy f
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t) init
  let p := v 3/2
  have hp : 0<p := half_pos time
  obtain ⟨m,phase,same⟩ := oscillating_wrap_initial hk σ ψ p
  let g := oscillatingFlow hk σ (m-p)
  have start : g 0=f 0 := same.trans (flow (show (0:ℝ)∈Icc 0 (v 3) from ⟨le_rfl,time.le⟩)).symm
  have finish := hamiltonian_unique (oscillating_flow_solves hk sg (m-p)) hf (b:=v 3) start ⟨time.le,le_rfl⟩
  change g (v 3)=f (v 3) at finish
  have dur : 2*p=v 3 := by dsimp [p];ring
  have angle : |2*arctan W|<π := abs_lt.mpr ⟨by linarith [neg_pi_div_two_lt_arctan W],by linarith [arctan_lt_pi_div_two W]⟩
  have clock := (oscillating_principal_clock hk sg angle (m-p) (v 3)).mp
    ⟨time,(congrFun finish 2).trans hθ⟩
  have small : p<K k := by dsimp [p]; linarith [clock.2.1.2]
  refine ⟨(σ,k,m,p),⟨sg,hk,phase,hp,small,(zero_seam_lift_iff hk sg hp small).mpr ?_⟩,?_⟩
  · change g (2*p) 0=_ ∧ g (2*p) 1=_ ∧ g (2*p) 2=_
    rw [dur,finish];exact ⟨hx,hy,hθ⟩
  · have raw : zeroSeamData (σ,k,m,p)=![g 0 3,g 0 4,g 0 5,2*p] := dif_pos hk
    rw [raw,start,init,dur];ext i;fin_cases i <;> rfl

theorem zero_seam_unique_oscillating_physical {V W : ℝ} (vne : V≠0) (wne : W≠0) :
    ∃! v, seamOscillatingPhysical V W v := by
  obtain ⟨s,hs,only⟩ := zero_seam_complete_chart_count vne wne
  refine ⟨zeroSeamData s,zero_seam_data_reaches hs,?_⟩
  intro v hv
  obtain ⟨q,hq,rfl⟩ := zero_seam_data_surjective hv
  rw [only q hq]

end JacobiConcrete.Winding
