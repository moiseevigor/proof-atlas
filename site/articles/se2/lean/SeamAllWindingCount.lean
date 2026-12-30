import SE2Conjugate.ZeroSeamBoundaryFlow
import SE2Conjugate.ZeroSeamEndpointRegular
import SE2Conjugate.ExteriorWindingCount

namespace JacobiConcrete.Winding
open Real Set AmplitudeChart

/-- At the seam the unique source in each integer winding class is
oscillating and regular. Uniqueness quantifies over all physical sources. -/
theorem seam_all_windings_unique_regular {V W : ℝ} (vne : V≠0) (wne : W≠0) (ℓ : ℤ) :
    let x := -2*V/(1+W^2)
    let y := -2*W*V/(1+W^2)
    let θ := 2*arctan W
    ∃ v, physicalWindingSource x y θ ℓ v ∧ regularOscillatingSource x y θ v ∧
      ∀ v', physicalWindingSource x y θ ℓ v' → v'=v := by
  intro x y θ
  by_cases hn : ℓ=0
  · subst ℓ
    obtain ⟨s,hs,_⟩ := zero_seam_complete_chart_count vne wne
    obtain ⟨σ,k,τ,p⟩ := s
    obtain ⟨sg,hk,_,hp,small,target⟩ := hs
    have data := zero_seam_data_reaches (V:=V) (W:=W) (s:=(σ,k,τ,p)) ⟨sg,hk,by assumption,hp,small,target⟩
    let f := oscillatingFlow hk σ (τ-p)
    let v : Fin 4 → ℝ := ![f 0 3,f 0 4,f 0 5,2*p]
    have raw : zeroSeamData (σ,k,τ,p)=v := dif_pos hk
    rw [raw] at data
    refine ⟨v,data.1,?_,fun v' hv => (zero_seam_full_physical_count vne wne).unique hv data.1⟩
    refine ⟨k,hk,σ,τ-p,sg,?_⟩
    change 0<p at hp
    change p<K k at small
    let a := amplitude k hk.1 hk.2
    let z : V3 := ![a p,a τ,k]
    have init : f 0=![0,0,0,v 0,v 1,v 2] := by ext i;fin_cases i <;> simp [v,f,oscillatingFlow]
    have duration : v 3/2=p := by change 2*p/2=p;ring
    dsimp only
    rw [duration,sub_add_cancel]
    obtain ⟨_,out,src,det⟩ := zero_seam_endpoint_regular (V:=V) (W:=W) (s:=(σ,k,τ,p)) ⟨sg,hk,by assumption,hp,small,target⟩
    have coord := useam_regular_nonzero_windings vne wne (ℓ:=1) (by decide)
    refine ⟨init,?_,?_,src,det⟩
    · change oscillatingSourceChart z=![τ-p,2*p,k]
      unfold oscillatingSourceChart
      rw [show first 0 z=p from integral_amplitude ..,show first 1 z=τ from integral_amplitude ..]
      rfl
    · change oscillatingAmplitudeChart σ z=_
      change oscillatingAmplitudeChart σ z=![0,V,W] at out
      rw [out,coord.2.2.1,←coord.2.1]
      congr 2
      linear_combination -coord.1
  · exact (useam_regular_nonzero_windings vne wne hn).2.2.2

end JacobiConcrete.Winding
