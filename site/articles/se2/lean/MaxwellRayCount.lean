import SE2Conjugate.MaxwellRay

noncomputable section
namespace JacobiConcrete
open Set Real

def maxwellHeadingPhases (n : ℕ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (α : ℝ) : Set ℝ :=
  let J := full k hk.1 hk.2
  let p := J.toJacobiPeriodic.pM n
  {τ ∈ Ico 0 (4*K k) | J.endpointTheta (τ-p) (2*k*p)=2*α}

/-- Coordinates of a nonzero-transverse source: its modulus and its midpoint
phase, represented in a full half-open period. Time is 2kPₙ. -/
def maxwellRaySources (n : ℕ) (α R : ℝ) : Set (ℝ×ℝ) :=
  {z | ∃ hk : z.1∈Ioo (0:ℝ) 1,
    let J := core z.1 hk.1 hk.2
    let F := J.toJacobiFull
    let p := F.toJacobiPeriodic.pM n
    let ψ := z.2-p
    let t := 2*z.1*p
    z.2∈maxwellHeadingPhases n hk α ∧ J.transverse ψ t≠0 ∧
    F.endpointX 1 ψ t=R*sin α ∧ F.endpointY 1 ψ t= -(R*cos α)}

theorem maxwell_source_iff (n : ℕ) {α R k τ : ℝ} (ha : α∈Ioo 0 (π/2)) (hr : 0<R)
    (hk : k∈Ioo (0:ℝ) 1) :
    (k,τ)∈maxwellRaySources n α R ↔
      τ∈maxwellHeadingPhases n hk α ∧ sin α^2 < maxwellWeight n k ∧ maxwellRayRadius n α k=R := by
  let J := core k hk.1 hk.2
  let F := J.toJacobiFull
  let p := F.toJacobiPeriodic.pM n
  have bound := (F.toJacobiPeriodic.pM_spec n).1.1
  have hp : 0<p := lt_trans (mul_pos (by positivity) F.K_pos) bound
  have w : maxwellWeight n k=k^2*J.s p^2 := by rw [maxwellWeight,maxwellAmplitude,dif_pos hk]; rfl
  have step (h : τ∈maxwellHeadingPhases n hk α) :
      J.transverse (τ-p) (2*k*p)≠0 ↔ sin α^2 < maxwellWeight n k := by
    rw [w]; exact J.transverse_iff_weight τ p α ha h.2
  constructor
  · rintro ⟨_,h,tr,x,y⟩
    have target := (J.ray_target_iff 1 τ p α R (by norm_num) hp ha hr h.2 tr).mp ⟨x,y⟩
    exact ⟨h,(step h).mp tr,(maxwell_physical_radius n hk 1 τ α (by norm_num) ha h.2).symm.trans target.2.2⟩
  · rintro ⟨h,lt,rad⟩
    have tr := (step h).mpr lt
    refine ⟨hk,h,tr,?_⟩
    exact (J.ray_target_iff 1 τ p α R (by norm_num) hp ha hr h.2 tr).mpr
      ⟨rfl,(F.toJacobiPeriodic.pM_spec n).2,(maxwell_physical_radius n hk 1 τ α (by norm_num) ha h.2).trans rad⟩

/-- All physical nonzero-transverse sources on the ray are represented at
the selected Maxwell time. The period is recovered from the actual time. -/
theorem ray_source_exhaustion {α R k τ p σ : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hs : σ^2=1)
    (ha : α∈Ioo 0 (π/2)) (hr : 0<R) (hp : 0<p) (phase : τ∈Ico 0 (4*K k)) :
    let J := core k hk.1 hk.2
    let F := J.toJacobiFull
    let n := ⌊p/(2*K k)⌋₊
    F.endpointTheta (τ-p) (2*k*p)=2*α →
    J.transverse (τ-p) (2*k*p)≠0 →
    F.endpointX σ (τ-p) (2*k*p)=R*sin α → F.endpointY σ (τ-p) (2*k*p)= -(R*cos α) →
    σ=1 ∧ p=F.toJacobiPeriodic.pM n ∧ (k,τ)∈maxwellRaySources n α R := by
  intro J F n heading tr x y
  have target := (J.ray_target_iff σ τ p α R hs hp ha hr heading tr).mp ⟨x,y⟩
  have time : p=F.toJacobiPeriodic.pM n := (maxwell_period_iff k hk.1 hk.2 p hp).mp target.2.1
  refine ⟨target.1,time,hk,?_⟩
  let q := F.toJacobiPeriodic.pM n
  change (τ∈Ico 0 (4*K k) ∧ F.endpointTheta (τ-q) (2*k*q)=2*α) ∧
    J.transverse (τ-q) (2*k*q)≠0 ∧ F.endpointX 1 (τ-q) (2*k*q)=_ ∧ F.endpointY 1 (τ-q) (2*k*q)=_
  rw [show q=p from time.symm,← target.1]
  exact ⟨⟨phase,heading⟩,tr,x,y⟩

/-- Strict inequality at the threshold is essential: its single heading
phase has zero transverse component and belongs to the seam count. -/
theorem maxwell_ray_cell_count (n : ℕ) {α R κ : ℝ} (ha : α∈Ioo 0 (π/2)) (hr : 0<R)
    (hκ : κ∈Ioo (0:ℝ) 1) (thresh : maxwellWeight n κ=sin α^2) :
    (maxwellRaySources n α R).encard=if maxwellRayRadius n α κ<R then 2 else 0 := by
  classical
  by_cases high : maxwellRayRadius n α κ<R
  · obtain ⟨k,band,rad⟩ := (maxwell_radius_range n α hκ).surjOn high
    have hk : k∈Ioo (0:ℝ) 1 := ⟨hκ.1.trans band.1,band.2⟩
    have hw : sin α^2 < maxwellWeight n k := thresh ▸ maxwell_weight_strictMono n hκ hk band.1
    have image : maxwellRaySources n α R=Prod.mk k '' maxwellHeadingPhases n hk α := by
      ext z; rcases z with ⟨x,τ⟩
      constructor
      · intro mem
        have hx := mem.choose
        have h := (maxwell_source_iff n ha hr hx).mp mem
        have id : x=k := (maxwell_radius_strictMono n α).injOn hx hk (h.2.2.trans rad.symm)
        subst x; exact ⟨τ,h.1,rfl⟩
      · rintro ⟨v,hv,eq⟩
        cases eq
        exact (maxwell_source_iff n ha hr hk).mpr ⟨hv,hw,rad⟩
    rw [image,Function.Injective.encard_image (f:=Prod.mk k) (fun _ _ h => congrArg Prod.snd h),if_pos high]
    let J := core k hk.1 hk.2
    let p := J.toJacobiFull.toJacobiPeriodic.pM n
    have W : maxwellWeight n k=k^2*J.s p^2 := by rw [maxwellWeight,maxwellAmplitude,dif_pos hk]; rfl
    have count := ray_heading_phase_count hk ha p
    change (maxwellHeadingPhases n hk α).encard=if k^2*J.s p^2<sin α^2 then 0 else if k^2*J.s p^2=sin α^2 then 1 else 2 at count
    simpa [← W,hw.not_gt,hw.ne'] using count
  · have empty : maxwellRaySources n α R=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ⟨k,τ⟩ mem
      have hk := mem.choose
      have h := (maxwell_source_iff n ha hr hk).mp mem
      have above := (maxwell_weight_strictMono n).lt_iff_lt hκ hk |>.mp (thresh ▸ h.2.1)
      exact high ((maxwell_radius_strictMono n α hκ hk above).trans_eq h.2.2)
    simp [empty,high]

theorem maxwell_threshold_radius (n : ℕ) {α κ : ℝ} (ha : α∈Ioo 0 (π/2))
    (hk : κ∈Ioo (0:ℝ) 1) (threshold : maxwellWeight n κ=sin α^2) :
    sin α^2<κ^2 ∧ maxwellRayRadius n α κ=2*sin α*cos α/sqrt (κ^2-sin α^2) := by
  let l := maxwellBranchScale n κ
  let s := sin α
  let c := cos α
  have lp : 0<l := (maxwell_branch_positive n hk).2
  have sp : 0<s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have cp : 0<c := cos_pos_of_mem_Ioo ⟨by linarith [ha.1,pi_pos],ha.2⟩
  have delta : 0<1-κ^2 := by nlinarith [hk.1,hk.2]
  have eq := (maxwell_weight_formula n hk).symm.trans threshold
  change κ^2/(1+(1-κ^2)/l^2)=s^2 at eq
  have den : 0<1+(1-κ^2)/l^2 := by positivity
  have bal := (div_eq_iff den.ne').mp eq
  field_simp [lp.ne'] at bal
  have ge : s^2<κ^2 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg l),mul_pos delta (sq_pos_of_pos sp)]
  refine ⟨ge,?_⟩
  have unit : s^2+c^2=1 := sin_sq_add_cos_sq α
  let d := sqrt (κ^2-s^2)
  have dp : 0<d := sqrt_pos.mpr (sub_pos.mpr ge)
  have d2 : d^2=κ^2-s^2 := sq_sqrt (sub_nonneg.mpr ge.le)
  change 2*sqrt (s^2+l^2)=2*s*c/d
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_sqrt (by positivity),div_pow,d2]
  field_simp [(sub_pos.mpr ge).ne']
  linear_combination bal - s^2*unit

theorem maxwell_ray_count_all_radii (n : ℕ) {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    ∃! κ, κ∈Ioo (0:ℝ) 1 ∧ maxwellWeight n κ=sin α^2 ∧ sin α^2<κ^2 ∧
      ∀ R>0, (maxwellRaySources n α R).encard=
        if 2*sin α*cos α/sqrt (κ^2-sin α^2)<R then 2 else 0 := by
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have cp := cos_pos_of_mem_Ioo (show α∈Ioo (-(π/2)) (π/2) from ⟨by linarith [ha.1,pi_pos],ha.2⟩)
  have hi : sin α^2<1 := by nlinarith [sin_sq_add_cos_sq α,sq_pos_of_pos cp]
  obtain ⟨κ,h,uniq⟩ := maxwell_weight_threshold n (u:=sin α^2) ⟨sq_pos_of_pos sp,hi⟩
  obtain ⟨lt,formula⟩ := maxwell_threshold_radius n ha h.1 h.2
  refine ⟨κ,⟨h.1,h.2,lt,?_⟩,fun k h => uniq k ⟨h.1,h.2.1⟩⟩
  intro R hr
  rw [← formula]
  exact maxwell_ray_cell_count n ha hr h.1 h.2

end JacobiConcrete
