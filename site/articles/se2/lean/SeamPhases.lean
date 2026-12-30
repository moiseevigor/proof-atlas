import SE2Conjugate.ScalarInverse

/-! Canonical phase and time on the zero-transverse rotating fiber. -/
noncomputable section
open Set Real

namespace JacobiCore
variable (J : JacobiCore)

/-- Nonzero heading on the seam forces opposite initial and terminal angles. -/
theorem seam_half_heading (ψ t : ℝ) (hz : J.transverse ψ t=0)
    (hθ : J.toJacobiFull.endpointTheta ψ t≠0) :
    let F := J.toJacobiFull
    let v := F.terminalPhase ψ t
    J.c v=J.c ψ ∧ J.s v= -J.s ψ ∧ F.endpointTheta ψ t=2*F.rotationAngle ψ := by
  intro F v
  have hc : J.c ψ-J.c v=0 := (mul_eq_zero.mp hz).resolve_left J.k_pos.ne'
  have he : J.c v=J.c ψ := by linarith
  have hv := J.sc v
  rw [he] at hv
  have hsq : J.s v^2=J.s ψ^2 := by linarith [J.sc ψ]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exfalso; apply hθ
    change arcsin (J.k*J.s ψ)-arcsin (J.k*J.s v)=0
    rw [h,sub_self]
  · refine ⟨he,h,?_⟩
    change arcsin (J.k*J.s ψ)-arcsin (J.k*J.s v)=2*arcsin (J.k*J.s ψ)
    rw [h,mul_neg,arcsin_neg]; ring

def seamTime (ψ : ℝ) (n : ℕ) := J.k*(4*J.K-2*ψ)+n*J.physicalPeriod

private theorem seam_terminal (ψ : ℝ) :
    J.s (4*J.K-ψ)= -J.s ψ ∧ J.c (4*J.K-ψ)=J.c ψ ∧
    J.eps (4*J.K-ψ)=4*J.E-J.eps ψ := by
  rw [show 4*J.K-ψ=(2*J.K-ψ)+2*J.K by ring,J.s_shift,J.c_shift,J.eps_shift,
    J.s_reflect,J.c_reflect]
  exact ⟨rfl,neg_neg _,by linarith [J.eps_reflect ψ]⟩

theorem seam_endpoint (ψ : ℝ) (hp : ψ∈Ioo 0 (2*J.K)) (n : ℕ) :
    let F := J.toJacobiFull
    let t := J.seamTime ψ n
    0<t ∧ J.periodCount t=n ∧ J.transverse ψ t=0 ∧
    F.endpointTheta ψ t=2*F.rotationAngle ψ ∧
    F.endpointW ψ t=(n+1 : ℝ)*J.driftLength-2*(ψ-J.eps ψ) := by
  intro F t
  let v := 4*J.K-ψ
  let δ := 4*J.K-2*ψ
  have hlt : ¬v<ψ := by dsimp [v]; linarith [hp.2]
  have harc : SE2Inverse.forwardArc (4*J.K) ψ v=δ := by
    rw [SE2Inverse.forwardArc,if_neg hlt]; dsimp [v,δ]; ring
  have hδ : δ∈Ioo 0 (4*J.K) := ⟨by dsimp [δ]; linarith [hp.2],by dsimp [δ]; linarith [hp.1]⟩
  obtain ⟨ht,hn,_⟩ := J.inverse_clock ψ δ 0 n hδ
  obtain ⟨hs,hc,he⟩ := J.inverse_terminal ψ v n
  rw [harc] at hs hc he
  rw [if_neg hlt] at he
  have hv := J.seam_terminal ψ
  change J.s (F.terminalPhase ψ t)=J.s v at hs
  change J.c (F.terminalPhase ψ t)=J.c v at hc
  change F.endpointW ψ (J.k*δ)=δ-J.eps v+J.eps ψ-0 at he
  refine ⟨ht,hn,?_,?_,?_⟩
  · change J.k*(J.c ψ-J.c (F.terminalPhase ψ t))=0
    rw [hc,hv.2.1,sub_self,mul_zero]
  · change arcsin (J.k*J.s ψ)-arcsin (J.k*J.s (F.terminalPhase ψ t))=2*arcsin (J.k*J.s ψ)
    rw [hs,hv.1,mul_neg,arcsin_neg]; ring
  · change J.toJacobiFull.endpointW ψ (J.k*δ+n*J.physicalPeriod)=_
    rw [J.longitudinal_add_periods,he,hv.2.2]
    dsimp [δ,driftLength]; ring

end JacobiCore

namespace JacobiConcrete.Seam
variable {k s : ℝ}

/-- The exact inverse amplitude used by the short and long seam branches. -/
def quarterPhase (s k : ℝ) := firstIntegral k (arcsin (s/k))

theorem quarter_spec (hk : k∈Ioo (0:ℝ) 1) (hs : 0<s) (hsk : s≤k) :
    let J := core k hk.1 hk.2
    let u := quarterPhase s k
    u∈Ioc 0 J.K ∧ k*J.s u=s ∧ (u=J.K ↔ s=k) := by
  intro J u
  have hm := firstIntegral_strictMono k hk.1 hk.2
  have hr : 0<s/k := div_pos hs hk.1
  have hr' : s/k≤1 := (div_le_one hk.1).2 hsk
  change firstIntegral k (arcsin (s/k))∈Ioc 0 (firstIntegral k (π/2)) ∧ _ ∧ _
  refine ⟨⟨?_,hm.monotone (arcsin_le_pi_div_two _)⟩,?_,?_⟩
  · simpa only [firstIntegral_zero] using hm (arcsin_pos.mpr hr)
  · change k * sin (amplitude k hk.1 hk.2 (firstIntegral k (arcsin (s/k))))=s
    rw [amplitude_integral,sin_arcsin (by linarith) hr']; field_simp [hk.1.ne']
  · change firstIntegral k (arcsin (s/k))=firstIntegral k (π/2) ↔ _
    rw [hm.injective.eq_iff,arcsin_eq_pi_div_two]
    constructor
    · intro h; exact (div_eq_one_iff_eq hk.1.ne').1 (le_antisymm hr' h)
    · rintro rfl; simp [hk.1.ne']

/-- Exactly the two canonical initial phase representatives with prescribed signed sine. -/
theorem phase_cases (hk : k∈Ioo (0:ℝ) 1) (hs : 0<s) (hsk : s≤k) (ψ : ℝ) :
    let J := core k hk.1 hk.2
    let u := quarterPhase s k
    (ψ∈Ico 0 (4*J.K) ∧ k*J.s ψ=s) ↔ ψ=u ∨ ψ=2*J.K-u := by
  intro J u
  obtain ⟨hu,hsu,_⟩ := quarter_spec hk hs hsk
  have hK := J.K_pos
  have hu₀ : u ∈ Ico 0 (4*J.K) := ⟨hu.1.le,by linarith [hu.2]⟩
  have hr : 2*J.K-u∈Ico 0 (4*J.K) := ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have su : k*J.s (2*J.K-u)=s := by rw [J.s_reflect]; exact hsu
  constructor
  · rintro ⟨hp,hp'⟩
    have hu' : J.s ψ=J.s u := mul_left_cancel₀ hk.1.ne' (hp'.trans hsu.symm)
    have hsq : J.c ψ^2=J.c u^2 := by linarith [J.sc ψ,J.sc u,congrArg (·^2) hu']
    have unique (c : ℝ) (x y : ℝ) (hx : x∈Ico 0 (4*J.K)) (hy : y∈Ico 0 (4*J.K))
        (hxs : k*J.s x=s) (hys : k*J.s y=s) (hxc : k*J.c x=c) (hyc : k*J.c y=c) : x=y := by
      have hh : s^2+c^2=k^2 := by rw [← hxs,← hxc]; linear_combination k^2*J.sc x
      exact (signed_phase hk hh).unique ⟨hx,hxs,hxc⟩ ⟨hy,hys,hyc⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hc | hc
    · exact Or.inl (unique _ _ _ hp hu₀ hp' hsu (congrArg (k*·) hc) rfl)
    · exact Or.inr (unique _ _ _ hp hr hp' su (congrArg (k*·) (hc.trans (J.c_reflect u).symm)) rfl)
  · rintro (rfl|rfl); exact ⟨hu₀,hsu⟩; exact ⟨hr,su⟩

end JacobiConcrete.Seam

namespace JacobiConcrete.Seam
variable {k s : ℝ}

theorem time_forced (hk : k∈Ioo (0:ℝ) 1) {ψ t : ℝ} (ht : 0<t)
    (hp : ψ∈Ioo 0 (2*K k)) :
    let J := core k hk.1 hk.2
    let F := J.toJacobiFull
    J.transverse ψ t=0 → F.endpointTheta ψ t≠0 → t=J.seamTime ψ (J.periodCount t) := by
  intro J F hz hθ
  have hK := J.K_pos
  change ψ∈Ioo 0 (2*J.K) at hp
  have hp₄ : ψ∈Ico 0 (4*J.K) := ⟨hp.1.le,by linarith [hp.2]⟩
  obtain ⟨v,hv,_,htime⟩ := J.recover_arc hp₄ ht hθ
  obtain ⟨hc,hs,_⟩ := J.seam_half_heading ψ t hz hθ
  let n := J.periodCount t
  let δ := SE2Inverse.forwardArc (4*J.K) ψ v
  obtain ⟨hsv,hcv,_⟩ := J.inverse_terminal ψ v n
  change J.s (F.terminalPhase ψ (k*δ+n*J.physicalPeriod))=J.s v at hsv
  change J.c (F.terminalPhase ψ (k*δ+n*J.physicalPeriod))=J.c v at hcv
  change t=k*δ+n*J.physicalPeriod at htime
  rw [← htime] at hsv hcv
  have w := J.seam_terminal ψ
  have hu : (-k*J.s ψ)^2+(k*J.c ψ)^2=k^2 := by linear_combination k^2*J.sc ψ
  have e : v=4*J.K-ψ := (signed_phase hk hu).unique
    ⟨hv,by change k*J.s v=_; rw [← hsv,hs]; ring, congrArg (k*·) (hcv.symm.trans hc)⟩
    ⟨⟨by linarith [hp.2],by change 4*J.K-ψ<4*J.K; linarith [hp.1]⟩,by change k*J.s _=_; rw [w.1]; ring,congrArg (k*·) w.2.1⟩
  have ed : δ=4*J.K-2*ψ := by
    dsimp [δ,SE2Inverse.forwardArc]; rw [e,if_neg (by linarith [hp.2] : ¬4*J.K-ψ<ψ)]; ring
  rwa [ed] at htime

/-- At fixed modulus, heading and period index, the two phase-time pairs
are the entire zero-transverse source set, before a radius is prescribed. -/
theorem source_cases (hk : k∈Ioo (0:ℝ) 1) (hs : 0<s) (hsk : s≤k)
    (n : ℕ) (ψ t : ℝ) :
    let J := core k hk.1 hk.2
    let u := quarterPhase s k
    (ψ∈Ico 0 (4*J.K) ∧ 0<t ∧ J.periodCount t=n ∧ J.transverse ψ t=0 ∧
      J.toJacobiFull.endpointTheta ψ t=2*arcsin s) ↔
      (ψ=u ∨ ψ=2*J.K-u) ∧ t=J.seamTime ψ n := by
  intro J u
  obtain ⟨hu,_,_⟩ := quarter_spec hk hs hsk
  have hK := J.K_pos
  have hmem (h : ψ=u ∨ ψ=2*J.K-u) : ψ∈Ioo 0 (2*J.K) := by
    rcases h with h | h <;> rw [h] <;> constructor <;> linarith [hu.1,hu.2]
  constructor
  · rintro ⟨hp,ht,hn,hz,hθ⟩
    have hne : J.toJacobiFull.endpointTheta ψ t≠0 := by rw [hθ]; exact (mul_pos (by norm_num) (arcsin_pos.mpr hs)).ne'
    have hangle := (J.seam_half_heading ψ t hz hne).2.2
    have he : J.toJacobiFull.rotationAngle ψ=arcsin s := by linarith
    have hsin := congrArg sin he
    rw [J.toJacobiFull.sin_rotationAngle,sin_arcsin (by linarith) (hsk.trans hk.2.le)] at hsin
    have hc := (phase_cases hk hs hsk ψ).1 ⟨hp,hsin⟩
    exact ⟨hc,hn ▸ time_forced hk ht (hmem hc) hz hne⟩
  · rintro ⟨hc,rfl⟩
    obtain ⟨hp,hps⟩ := (phase_cases hk hs hsk ψ).2 hc
    obtain ⟨ht,hn,hz,hθ,_⟩ := J.seam_endpoint ψ (hmem hc) n
    change k*J.s ψ=s at hps
    exact ⟨hp,ht,hn,hz,by rw [hθ]; change 2*arcsin (k*J.s ψ)=_; rw [hps]⟩

theorem phase_time_card (hk : k∈Ioo (0:ℝ) 1) (hs : 0<s) (hsk : s≤k) (n : ℕ) :
    let J := core k hk.1 hk.2
    let u := quarterPhase s k
    let v := 2*J.K-u
    ({(u,J.seamTime u n),(v,J.seamTime v n)} : Finset (ℝ×ℝ)).card =
      if k^2=s^2 then 1 else 2 := by
  classical
  intro J u v
  have eq := (quarter_spec hk hs hsk).2.2
  by_cases h : k^2=s^2
  · have H : u=J.K := eq.2 (by nlinarith [hk.1,hs])
    have hv : v=u := by change 2*J.K-u=u; linarith
    simp [hv,h]
  · have hv : u≠v := by
      intro he
      have hh : u=J.K := by change u=2*J.K-u at he; linarith
      exact h (by rw [eq.1 hh])
    simp [h,hv]

end JacobiConcrete.Seam

namespace JacobiCore

theorem seam_radius (J : JacobiCore) (ψ : ℝ) (hp : ψ∈Ioo 0 (2*J.K)) (n : ℕ) :
    J.radius 1 ψ (J.seamTime ψ n)=(n+1 : ℝ)*J.driftLength-2*(ψ-J.eps ψ) := by
  obtain ⟨ht,_,hz,_,hw⟩ := J.seam_endpoint ψ hp n
  have H := J.radius_sq 1 ψ (J.seamTime ψ n) (by norm_num)
  rw [hz] at H
  have hW := J.endpointW_strict ψ ht
  have h0 : J.toJacobiFull.endpointW ψ 0=0 := by
    simp [JacobiFull.endpointW,JacobiFull.terminalPhase]
  change J.toJacobiFull.endpointW ψ 0 < _ at hW
  rw [h0] at hW
  have hr : 0 ≤ J.radius 1 ψ (J.seamTime ψ n) := Real.sqrt_nonneg _
  rw [← hw]
  nlinarith

end JacobiCore

namespace JacobiConcrete.Seam
variable {k s : ℝ}

theorem branch_radii (hk : k∈Ioo (0:ℝ) 1) (hs : 0<s) (hsk : s≤k) (n : ℕ) :
    let J := core k hk.1 hk.2
    let u := quarterPhase s k
    let v := 2*J.K-u
    J.radius 1 u (J.seamTime u n)=(n+1 : ℝ)*J.driftLength-2*(u-J.eps u) ∧
    J.radius 1 v (J.seamTime v n)=n*J.driftLength+2*(u-J.eps u) := by
  intro J u v
  obtain ⟨hu,_,_⟩ := quarter_spec hk hs hsk
  change u∈Ioc 0 J.K at hu
  have hK := J.K_pos
  constructor
  · exact J.seam_radius u ⟨hu.1,by linarith [hu.2]⟩ n
  · rw [J.seam_radius v ⟨by dsimp [v]; linarith [hu.2],by dsimp [v]; linarith [hu.1]⟩ n]
    dsimp [v,JacobiCore.driftLength]
    linear_combination 2 * J.eps_reflect u

theorem collision_radius (hk : k∈Ioo (0:ℝ) 1) (n : ℕ) :
    let J := core k hk.1 hk.2
    J.radius 1 (quarterPhase k k) (J.seamTime (quarterPhase k k) n)=
      (n+1/2 : ℝ)*J.driftLength := by
  intro J
  have he := (quarter_spec hk hk.1 le_rfl).2.2.mpr rfl
  have h := (branch_radii hk hk.1 le_rfl n).1
  change J.radius 1 _ _=(_ : ℝ)*J.driftLength-2*(_-J.eps _) at h
  rw [h,he]
  change _*(4*(J.K-J.E))-2*(J.K-J.E)=_* (4*(J.K-J.E))
  ring
end JacobiConcrete.Seam
