import SE2Conjugate.ExactCellCount
import SE2Conjugate.CovectorChart
import SE2Conjugate.CriticalContact
import SE2Conjugate.TangencyCount

noncomputable section
open Set
open scoped Classical

namespace JacobiFull
variable (J : JacobiFull) (m : ℕ) (ψ : ℝ)

/-- The only phase lost on passing from a half-open cell to an open one. -/
theorem cell_left_root_iff :
    J.J2 (ψ+J.pL m) (J.pL m)=0 ↔ ∃ j : ℤ, ψ= -J.pL m+2*J.K*j := by
  let B := J.leftBracket m
  have hr := B.J2_eq_zero_iff B.Icc_mem_p0 (ψ+J.pL m)
  have h0 : B.r B.p0=0 := B.r_of_z_zero (by rw [B.z_p0,show B.ε=1 from rfl]; norm_num)
  rw [h0] at hr
  change J.J2 (ψ+J.pL m) (J.pL m)=0 ↔ J.s (ψ+J.pL m)^2=0 at hr
  rw [hr,show (0:ℝ)=J.s 0^2 by simp [J.s0],J.sn_sq_eq_iff]
  constructor
  · rintro ⟨j,h|h⟩ <;> exact ⟨j,by linarith⟩
  · rintro ⟨j,h⟩; exact ⟨j,Or.inl (by linarith)⟩

/-- Count distinct roots after deleting just the left endpoint. The critical
collision is strictly inside the cell and cannot cost a second root. -/
theorem open_cell_count :
    {x | x∈Ioo (J.pL m) (J.pL (m+1)) ∧ J.J2 (ψ+x) x=0}.ncard =
      if (∃ j : ℤ, ψ= -J.pL m+2*J.K*j) ∨ (J.K=2*J.E ∧ ∃ j : ℤ, ψ=J.K+2*J.K*j)
      then 1 else 2 := by
  classical
  let a := J.pL m
  let H := {x | x∈Ico a (J.pL (m+1)) ∧ J.J2 (ψ+x) x=0}
  obtain ⟨p,hp,q,hq,pair,collision,_⟩ := J.cell_root_pair m ψ
  change H={p,q} at pair
  have aq : a<q := ((J.pL_mem m).2.trans_le (J.eR_ge m)).trans_le hq.1
  have inside : q∈H := by rw [pair]; simp
  have left : a∈H ↔ ∃ j : ℤ, ψ= -J.pL m+2*J.K*j :=
    ⟨fun h => (J.cell_left_root_iff m ψ).1 h.2,fun h => ⟨⟨le_rfl,aq.trans inside.1.2⟩,(J.cell_left_root_iff m ψ).2 h⟩⟩
  have del : {x | x∈Ioo a (J.pL (m+1)) ∧ J.J2 (ψ+x) x=0}=H \ {a} := by
    ext x
    change (_ ∧ _) ↔ (_ ∧ _) ∧ x≠a
    constructor
    · rintro ⟨hx,h⟩; exact ⟨⟨⟨hx.1.le,hx.2⟩,h⟩,hx.1.ne'⟩
    · rintro ⟨⟨hx,h⟩,ne⟩; exact ⟨⟨hx.1.lt_of_ne ne.symm,hx.2⟩,h⟩
  rw [del]
  simp only [← left,← collision]
  by_cases mem : a∈H
  · rw [if_pos (Or.inl mem),Set.ncard_sdiff_singleton_of_mem mem,pair]
    rw [pair] at mem
    have ap : a=p := mem.resolve_right aq.ne
    rw [Set.ncard_pair (ap ▸ aq.ne)]
  · simp only [mem,false_or,Set.sdiff_singleton_eq_self mem]
    rw [pair]
    by_cases e : p=q
    · simp [e]
    · simp [e,Set.ncard_pair e]
end JacobiFull

namespace JacobiConcrete.AmplitudeChart
variable {k σ : ℝ} (hk0 : 0<k) (hk1 : k<1) (hσ : σ^2=1) (ψ : ℝ)

include hσ

/-- Scaling time is a bijection on each prescribed set of scaled times.
The stationarity predicate is for the normalized rotating endpoint. -/
theorem stationary_time_image (S : Set ℝ) :
    {t | t/(2*k)∈S ∧ StationaryVariation σ ![t,k*ψ,k]} =
    (fun p => 2*k*p) '' {p | p∈S ∧ (full k hk0 hk1).J2 (ψ+p) p=0} := by
  have hn : 2*k≠0 := mul_ne_zero (by norm_num) hk0.ne'
  ext t
  constructor
  · rintro ⟨ht,hv⟩
    have e : 2*k*(t/(2*k))=t := by field_simp
    exact ⟨_,⟨ht,(stationaryVariation_scaled σ hσ k hk0 hk1 ψ _).1 (by rw [e]; exact hv)⟩,e⟩
  · rintro ⟨p,⟨hp,hz⟩,rfl⟩
    exact ⟨by simpa [hn] using hp,(stationaryVariation_scaled σ hσ k hk0 hk1 ψ _).2 hz⟩

/-- Distinct physical stationary times in half-open and open cells, simultaneously. -/
theorem physical_cell_counts (m : ℕ) :
    let J := full k hk0 hk1
    let crit := J.K=2*J.E ∧ ∃ j : ℤ, ψ=J.K+2*J.K*j
    let edge := ∃ j : ℤ, ψ= -J.pL m+2*J.K*j
    let times := fun (S : Set ℝ) => {t | t/(2*k)∈S ∧ StationaryVariation σ ![t,k*ψ,k]}
    (times (Ico (J.pL m) (J.pL (m+1)))).ncard = (if crit then 1 else 2) ∧
    (times (Ioo (J.pL m) (J.pL (m+1)))).ncard = (if edge ∨ crit then 1 else 2) := by
  intro J crit edge times
  have inj : Function.Injective (fun p : ℝ => 2*k*p) :=
    fun _ _ h => mul_left_cancel₀ (mul_ne_zero (by norm_num) hk0.ne') h
  dsimp only [times]
  rw [stationary_time_image hk0 hk1 hσ ψ,Set.ncard_image_of_injective _ inj,
      stationary_time_image hk0 hk1 hσ ψ,Set.ncard_image_of_injective _ inj]
  refine ⟨?_,J.open_cell_count m ψ⟩
  dsimp only [crit,J]; rw [full_K,full_E]
  exact (exact_cell_count k hk0 hk1 m ψ).2
end JacobiConcrete.AmplitudeChart

namespace SBracket
/-- Both bracket orientations in one statement: the oriented lift moves from
zero to K, strictly increases, and has derivative at least one. -/
theorem oriented_cell_lift (B : SBracket) :
    B.uu B.p0=0 ∧ B.uu B.p1=B.K ∧ StrictMonoOn B.uu (Icc B.p0 B.p1) ∧
    ∀ x∈Ioo B.p0 B.p1, 1≤deriv B.uu x := by
  refine ⟨B.uu_p0,B.uu_p1,?_,fun x hx => (B.hasDerivAt_uu hx).deriv ▸ B.one_le_uup hx⟩
  intro x hx y hy h
  have H := B.psiP_monotone hx hy h.le
  dsimp only at H
  linarith
end SBracket

namespace JacobiCore
open Filter
open scoped Topology
/-- The nonzero quartic coefficient holds for every lift of the critical
phase. The time variable here is scaled by 2k as in the manuscript. -/
theorem cell_quartic (J : JacobiCore) (n : ℕ) {ψ : ℝ} (hc : J.K=2*J.E)
    (hψ : ∃ j : ℤ, ψ=J.K+2*J.K*j) :
    0<(1-J.k^2)/3 ∧ Tendsto
      (fun h => J.toJacobiFull.J2 (ψ+(2*n*J.K+h)) (2*n*J.K+h)/h^4)
      (𝓝[≠] 0) (𝓝 ((1-J.k^2)/3)) := by
  obtain ⟨j,rfl⟩ := hψ
  refine ⟨by nlinarith [mul_pos (sub_pos.mpr J.k_lt_one) (show 0<1+J.k by linarith [J.k_pos])],?_⟩
  apply (J.critical_quartic_limit n hc).congr
  intro h
  let t := h+J.K+2*n*J.K
  have hs := J.s2_shift_int j t
  change J.s (t+2*J.K*j)^2=J.s t^2 at hs
  have he : J.c (t+2*J.K*j)^2=J.c t^2 := by linarith [J.sc (t+2*J.K*j),J.sc t]
  rw [show J.K+2*J.K*j+(2*n*J.K+h)=t+2*J.K*j by dsimp [t];ring,add_comm (2*n*J.K) h]
  change (_*J.s t^2+_*J.c t^2)/_=(_*J.s (t+2*J.K*j)^2+_*J.c (t+2*J.K*j)^2)/_
  rw [hs,he]
end JacobiCore

namespace JacobiFull
variable (J : JacobiFull)

private theorem ratio_interior_iff (z : ℝ) :
    z/(1-J.k^2+J.k^2*z)∈Ioo (0:ℝ) 1 ↔ z∈Ioo (0:ℝ) 1 := by
  let d := 1-J.k^2+J.k^2*z
  have pos : 0<1-J.k^2 := by nlinarith [J.k_pos,J.k_lt_one]
  change z/d∈Ioo (0:ℝ) 1 ↔ _
  constructor
  · intro h
    have dn : d≠0 := by intro e; simpa [e] using h.1
    have eq := div_mul_cancel₀ z dn
    have t : 0<1-J.k^2*(z/d) := by nlinarith [mul_nonneg (sq_nonneg J.k) (sub_nonneg.mpr h.2.le)]
    have id : z*(1-J.k^2*(z/d))=(z/d)*(1-J.k^2) := by
      change z / (1-J.k^2+J.k^2*z) * (1-J.k^2+J.k^2*z) = z at eq
      dsimp [d]; linarith only [eq]
    constructor
    · exact (mul_pos_iff_of_pos_right t).mp (id ▸ mul_pos h.1 pos)
    · apply (mul_lt_mul_iff_left₀ t).mp
      rw [id,one_mul]; linarith [h.2]
  · intro h
    have hd : 0<d := add_pos_of_pos_of_nonneg pos (mul_nonneg (sq_nonneg J.k) h.1.le)
    exact ⟨div_pos h.1 hd,(div_lt_one hd).2 (by dsimp [d]; nlinarith [mul_pos pos (sub_pos.mpr h.2)])⟩

/-- Both projective ratio tests pick out precisely the two open brackets
in a half-open Maxwell cell. In particular no endpoint passes either test. -/
theorem cell_bracket_interior (m : ℕ) {p : ℝ} (hp : p∈Ico (J.pL m) (J.pL (m+1))) :
    let A := J.toJacobiData
    let B := Ioo (J.pL m) (J.eL m) ∪ Ioo (J.eR m) (J.bR m)
    (A.X p/A.ell p∈Ioo (0:ℝ) 1 ↔ p∈B) ∧ (A.z p/A.Dz p∈Ioo (0:ℝ) 1 ↔ p∈B) := by
  intro A B
  have pos := (J.pL_pos m).trans_le hp.1
  have q := J.toJacobiInit.q_pos pos
  have e := J.toJacobiInit.eps_pos pos
  have ell : 0<A.ell p := mul_pos e q
  have sum : A.X p/A.ell p=1-A.z p := by
    rw [A.z_eq_neg_beta_div_ell p q.ne' e.ne',A.collapse_beta]; field_simp [ell.ne']; ring
  have bracket : A.z p∈Ioo (0:ℝ) 1 ↔ p∈B := by
    constructor
    · intro hz
      have xpos : 0<A.X p := (div_pos_iff_of_pos_right ell).mp (by rw [sum]; linarith [hz.2])
      have bneg : A.β p<0 := by
        have h := hz.1; rw [A.z_eq_neg_beta_div_ell p q.ne' e.ne'] at h
        linarith [(div_pos_iff_of_pos_right ell).mp h]
      have lp : J.pL m<p := hp.1.lt_of_ne (by rintro rfl; simp [JacobiData.β,A,J.f1_pL] at bneg)
      rcases lt_or_ge p (J.eL m) with l|l
      · exact Or.inl ⟨lp,l⟩
      have rr : J.eR m<p := by
        by_contra! h
        rcases l.eq_or_lt with rfl|l
        · exact xpos.ne' (J.X_eL m)
        rcases h.eq_or_lt with rfl|h
        · exact xpos.ne' (J.X_eR m)
        · exact (J.X_neg_gap m ⟨l,h⟩).not_gt xpos
      refine Or.inr ⟨rr,?_⟩
      by_contra! h
      rcases h.eq_or_lt with rfl|h
      · simp [A,JacobiData.β,J.β1_bR] at bneg
      · exact (J.β_pos_after_bR m ⟨h,hp.2⟩).not_gt bneg
    · rintro (l|r)
      · exact ⟨(J.leftBracket m).z_pos l,(J.leftBracket m).z_lt_one l⟩
      · exact ⟨(J.rightBracket m).z_pos r,(J.rightBracket m).z_lt_one r⟩
  refine ⟨?_,(J.ratio_interior_iff _).trans bracket⟩
  rw [← bracket,sum]; constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
end JacobiFull

namespace SBracket
/-- The phase image is taken on each bracket individually. Two brackets may
contribute contacts at different times for the same phase. -/
def contactPhases (B : SBracket) : Set (AddCircle (2*B.K)) :=
  (fun p : ℝ => ((B.ε*B.u p-p : ℝ) : AddCircle (2*B.K))) '' B.tangentPoints
end SBracket

namespace JacobiConcrete
/-- A single uniquely characterized critical modulus governs the count of
actual tangent phase classes on each bracket in every cell. -/
theorem critical_contact_phases :
    ∃! κ : ℝ, (κ∈Ioo (0:ℝ) 1 ∧ K κ=2*secondIntegral κ (Real.pi/2)) ∧
      ∀ k (hk : k∈Ioo (0:ℝ) 1) (m : ℕ),
      let F := full k hk.1 hk.2
      let L := (F.leftBracket m).contactPhases
      let R := (F.rightBracket m).contactPhases
      (k≤κ → L=∅ ∧ R=∅) ∧ (κ<k → L.ncard=1 ∧ R.ncard=1) := by
  obtain ⟨κ,hκ,unique⟩ := unique_critical_modulus
  refine ⟨κ,⟨hκ,?_⟩,fun x hx => unique x hx.1⟩
  intro k hk m F L R
  have H := cell_tangencies hk hκ.1 hκ.2 m
  have singleton (B : SBracket) (h : B.tangentPoints.ncard=1) :
      B.contactPhases.ncard=1 := by
    obtain ⟨p,hp⟩ := Set.ncard_eq_one.mp h
    simp [SBracket.contactPhases,hp]
  constructor
  · intro le
    obtain ⟨l,r⟩ := H.1 le
    exact ⟨by simp [L,F,SBracket.contactPhases,l],by simp [R,F,SBracket.contactPhases,r]⟩
  · intro lt
    obtain ⟨l,r⟩ := H.2 lt
    exact ⟨singleton _ l,singleton _ r⟩
end JacobiConcrete
