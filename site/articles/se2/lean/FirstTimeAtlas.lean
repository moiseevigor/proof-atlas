import SE2Conjugate.FirstRootDependence
import SE2Conjugate.CovectorChart
import SE2Conjugate.FoldedDeterminant

noncomputable section
open Set
namespace JacobiFull
variable (J : JacobiFull)

/-- Inverting either first-bracket branch recovers the same first-root function. -/
theorem first_branch_inverse (ψ p : ℝ) (hp : p∈Icc J.p0 J.p1) :
    J.firstRoot ψ=p ↔ ∃ n : ℤ,
      ψ=(J.leftBracket 0).u p-p+2*J.K*n ∨ ψ= -(J.leftBracket 0).u p-p+2*J.K*n := by
  let B := J.leftBracket 0
  rw [J.firstRoot_eq_iff ψ hp]
  change B.J2 (ψ+p) p=0 ↔ _
  rw [B.J2_eq_zero_iff hp,← B.Finv_spec (B.r p) (B.r_mem_Icc hp),B.sn_sq_eq_iff]
  change (∃ n : ℤ, ψ+p=B.u p+2*J.K*n ∨ ψ+p= -B.u p+2*J.K*n) ↔ _
  constructor <;> rintro ⟨n,h|h⟩ <;> refine ⟨n,?_⟩
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem first_root_period (ψ : ℝ) : J.firstRoot (ψ+2*J.K)=J.firstRoot ψ := by
  let p := J.firstRoot ψ
  have hp := (J.firstRoot_spec ψ).1
  obtain ⟨n,h⟩ := (J.first_branch_inverse ψ p hp).1 rfl
  apply (J.first_branch_inverse _ p hp).2
  refine ⟨n+1,?_⟩
  push_cast
  rcases h with h|h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem first_root_range : range J.firstRoot=Icc J.p0 J.p1 := by
  ext p
  constructor
  · rintro ⟨ψ,rfl⟩; exact (J.firstRoot_spec ψ).1
  · intro hp
    exact ⟨(J.leftBracket 0).u p-p,(J.first_branch_inverse _ p hp).2 ⟨0,Or.inl (by simp)⟩⟩

end JacobiFull

namespace JacobiConcrete.FirstRoot
open AmplitudeChart

/-- All positive physical times with a stationary endpoint variation of the
normalized rotating source, for fixed modulus and phase. -/
def stationaryTimes (σ k ψ : ℝ) := {t : ℝ | 0<t ∧ StationaryVariation σ ![t,k*ψ,k]}

theorem least_stationary_time (σ : ℝ) (hσ : σ^2=1) (k : Modulus) (ψ : ℝ) :
    IsLeast (stationaryTimes σ k ψ) (2*(k:ℝ)*scaled (k,ψ)) := by
  let J := full k.1 k.2.1 k.2.2
  let p := J.firstRoot ψ
  have h := J.firstRoot_spec ψ
  have hpos : 0<2*(k:ℝ) := by linarith [k.2.1]
  have htime := (stationaryVariation_scaled σ hσ k k.2.1 k.2.2 ψ p).2 h.2
  have hwin : 2*(k:ℝ)*p∈Ioc 0 (2*(k:ℝ)*J.p1) :=
    ⟨mul_pos hpos (J.p0_pos.trans_le h.1.1),mul_le_mul_of_nonneg_left h.1.2 hpos.le⟩
  refine ⟨⟨hwin.1,htime⟩,?_⟩
  rintro t ⟨ht,hv⟩
  change 2*(k:ℝ)*p≤t
  by_contra! hlt
  have hu := first_stationary_time_unique σ hσ k k.2.1 k.2.2 ψ
  exact hlt.ne (hu.unique ⟨⟨ht,hlt.le.trans hwin.2⟩,hv⟩ ⟨hwin,htime⟩)

theorem physical_range (k : Modulus) :
    let J := full k.1 k.2.1 k.2.2
    range (fun ψ => 2*(k:ℝ)*scaled (k,ψ)) = Icc (2*(k:ℝ)*J.p0) (2*(k:ℝ)*J.p1) := by
  intro J
  have hpos : 0<2*(k:ℝ) := by linarith [k.2.1]
  ext t
  constructor
  · rintro ⟨ψ,rfl⟩
    have H := (J.firstRoot_spec ψ).1
    exact ⟨mul_le_mul_of_nonneg_left H.1 hpos.le,mul_le_mul_of_nonneg_left H.2 hpos.le⟩
  · intro ht
    have H : t/(2*(k:ℝ))∈Icc J.p0 J.p1 :=
      ⟨(le_div_iff₀ hpos).2 (by linarith [mul_comm J.p0 (2*(k:ℝ)),ht.1]),
       (div_le_iff₀ hpos).2 (by linarith [mul_comm J.p1 (2*(k:ℝ)),ht.2])⟩
    rw [← J.first_root_range] at H
    obtain ⟨ψ,hψ⟩ := H
    refine ⟨ψ,?_⟩
    change 2*(k:ℝ)*J.firstRoot ψ=t
    rw [hψ]; field_simp [k.2.1.ne']

theorem physical_extreme_phases (k : Modulus) (ψ : ℝ) :
    let J := full k.1 k.2.1 k.2.2
    let t := 2*(k:ℝ)*scaled (k,ψ)
    (t=2*(k:ℝ)*J.p0 ↔ ∃ n : ℤ, ψ= -J.p0+2*J.K*n) ∧
    (t=2*(k:ℝ)*J.p1 ↔ ∃ n : ℤ, ψ=J.K-J.p1+2*J.K*n) := by
  intro J t
  have hn : 2*(k:ℝ)≠0 := mul_ne_zero (by norm_num) k.2.1.ne'
  exact ⟨(mul_right_inj' hn).trans (J.firstRoot_lower_iff ψ),
    (mul_right_inj' hn).trans (J.firstRoot_upper_iff ψ)⟩

private def turnsLift (k : Modulus) (x : ℝ) := scaled (k,2*K k*x)

private theorem turns_periodic (k : Modulus) : Function.Periodic (turnsLift k) 1 := by
  intro x
  change (full k.1 k.2.1 k.2.2).firstRoot (2*K k*(x+1))=_
  rw [show 2*K k*(x+1)=2*K k*x+2*K k by ring]
  exact (full k.1 k.2.1 k.2.2).first_root_period _

/-- A fixed unit phase circle as k varies. One turn corresponds to 2K(k)
in the conjugate-time phase variable. -/
def rootOnTurns (x : Modulus × AddCircle (1:ℝ)) : ℝ := (turns_periodic x.1).lift x.2

theorem rootOnTurns_coe (k : Modulus) (x : ℝ) :
    rootOnTurns (k,(x : AddCircle (1:ℝ)))=scaled (k,2*K k*x) := rfl

theorem continuous_rootOnTurns : Continuous rootOnTurns := by
  have Q : IsOpenQuotientMap (fun x : ℝ => (x : AddCircle (1:ℝ))) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  rw [(IsOpenQuotientMap.id.prodMap Q).isQuotientMap.continuous_iff]
  have C : Continuous (fun x : Modulus => K (x:ℝ)) :=
    continuous_iff_continuousAt.mpr fun k => (hasDerivAt_K k k.2.1 k.2.2).continuousAt.comp continuous_subtype_val.continuousAt
  change Continuous (fun x : Param => scaled (x.1,2*K x.1*x.2))
  exact continuous_scaled.comp (continuous_fst.prodMk ((continuous_const.mul (C.comp continuous_fst)).mul continuous_snd))

theorem conditional_cut_comparison (σ : ℝ) (hσ : σ^2=1) (k : Modulus) (ψ cutTime : ℝ)
    (published_cut_formula : cutTime=2*(k:ℝ)*(full k.1 k.2.1 k.2.2).p0) :
    let J := full k.1 k.2.1 k.2.2
    ∃ t, IsLeast (stationaryTimes σ k ψ) t ∧ cutTime≤t ∧
      (t=cutTime ↔ ∃ n : ℤ, ψ= -J.p0+2*J.K*n) := by
  intro J
  exact ⟨_,least_stationary_time σ hσ k ψ,J.first_time_cut_comparison ψ cutTime published_cut_formula⟩
end JacobiConcrete.FirstRoot

namespace JacobiFull
variable (J : JacobiFull)

/-- Phase classes realizing a given first scaled time in the determinant
phase circle R/(2K Z). -/
def firstPhaseFiber (p : ℝ) : Set (AddCircle (2*J.K)) :=
  (fun ψ : ℝ => (ψ : AddCircle (2*J.K))) '' {ψ | J.firstRoot ψ=p}

theorem first_phase_pair {p : ℝ} (hp : p∈Icc J.p0 J.p1) :
    let u := (J.leftBracket 0).u p
    J.firstPhaseFiber p = {((u-p : ℝ) : AddCircle (2*J.K)), ((-u-p : ℝ) : AddCircle (2*J.K))} := by
  intro u
  ext z
  constructor
  · rintro ⟨ψ,h,rfl⟩
    obtain ⟨n,hp'⟩ := (J.first_branch_inverse ψ p hp).1 h
    have H : ((2*J.K*n : ℝ) : AddCircle (2*J.K))=0 :=
      (AddCircle.coe_eq_zero_iff _).2 ⟨n,by rw [zsmul_eq_mul,mul_comm]⟩
    rcases hp' with h|h
    · exact Or.inl (by change (ψ : AddCircle (2*J.K))=_; rw [h,AddCircle.coe_add,H,add_zero])
    · exact Or.inr (by change (ψ : AddCircle (2*J.K))= _; rw [h,AddCircle.coe_add,H,add_zero])
  · rintro (rfl|hz)
    · exact ⟨u-p,(J.first_branch_inverse _ p hp).2 ⟨0,Or.inl (by simp [u])⟩,rfl⟩
    · change z=(( -u-p : ℝ) : AddCircle (2*J.K)) at hz
      exact ⟨-u-p,(J.first_branch_inverse _ p hp).2 ⟨0,Or.inr (by simp [u])⟩,hz.symm⟩

theorem first_phase_count {p : ℝ} (hp : p∈Icc J.p0 J.p1) :
    (J.firstPhaseFiber p).ncard = if p=J.p0 ∨ p=J.p1 then 1 else 2 := by
  let B := J.leftBracket 0
  let _ : Fact (0<2*J.K) := ⟨by linarith [J.K_pos]⟩
  have E (x : ℝ) : B.u x=B.uu x := by rw [B.u_eq_uu]; change (1:ℝ)*_ - 1*(1-1)*_/2=_; ring
  rw [J.first_phase_pair hp]
  change ({((B.u p-p : ℝ) : AddCircle (2*J.K)),((-B.u p-p : ℝ) : AddCircle (2*J.K))} : Set _).ncard=_
  split_ifs with h
  · rcases h with rfl|rfl
    · have h0 : B.u J.p0=0 := (E _).trans B.uu_p0
      simp [h0]
    · have h1 : B.u J.p1=J.K := (E _).trans B.uu_p1
      have P : ((2*J.K : ℝ) : AddCircle (2*J.K))=0 := AddCircle.coe_period _
      have e : ((J.K-J.p1 : ℝ) : AddCircle (2*J.K))=((-J.K-J.p1 : ℝ) : AddCircle (2*J.K)) := by
        rw [show J.K-J.p1=(-J.K-J.p1)+2*J.K by ring,AddCircle.coe_add,P,add_zero]
      simp [h1,e]
  · have hlo := hp.1.lt_of_ne (by intro eq; exact h (Or.inl eq.symm))
    have hhi := hp.2.lt_of_ne (fun eq => h (Or.inr eq))
    have lo := B.psiP_strictMono B.Icc_mem_p0 hp hlo
    have hi := B.psiP_strictMono hp B.Icc_mem_p1 hhi
    dsimp only at lo hi
    rw [B.uu_p0] at lo
    rw [B.uu_p1] at hi
    change 0-J.p0<B.uu p-p at lo
    change B.uu p-p<J.K-J.p1 at hi
    have hu : 0<B.u p ∧ B.u p<J.K := by rw [E]; constructor <;> linarith
    have ne : ((B.u p-p : ℝ) : AddCircle (2*J.K))≠((-B.u p-p : ℝ) : AddCircle (2*J.K)) := by
      intro eq
      let a := -J.K-p
      have M : B.u p-p∈Ico a (a+2*J.K) := by dsimp [a]; constructor <;> linarith [hu.1,hu.2,J.K_pos]
      have N : -B.u p-p∈Ico a (a+2*J.K) := by dsimp [a]; constructor <;> linarith [hu.1,hu.2,J.K_pos]
      have := (AddCircle.coe_eq_coe_iff_of_mem_Ico M N).1 eq
      linarith [hu.1]
    exact Set.ncard_pair ne
end JacobiFull
