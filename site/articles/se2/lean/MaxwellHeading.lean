import SE2Conjugate.HalfAngleAtlas
import SE2Conjugate.MaxwellRoot
import SE2Conjugate.ScalarInverse

noncomputable section
namespace JacobiCore
open Real Set

/-- At fixed scaled time, prescribing the heading prescribes a single cn value. -/
theorem heading_cosine_iff (J : JacobiCore) (τ p α : ℝ)
    (hα : α∈Ioo (-(π/2)) (π/2)) (hs : J.s p ≠ 0) :
    J.toJacobiFull.endpointTheta (τ-p) (2*J.k*p)=2*α ↔
      J.c τ = -(J.d p*tan α)/(J.k*J.s p) := by
  let F := J.toJacobiFull
  let θ := F.endpointTheta (τ-p) (2*J.k*p)
  have interval (x : ℝ) : F.rotationAngle x∈Ioo (-(π/2)) (π/2) :=
    ⟨neg_pi_div_two_lt_arcsin.mpr (F.modulus_sine_mem x).1,
     arcsin_lt_pi_div_two.mpr (F.modulus_sine_mem x).2⟩
  have ht : θ/2∈Ioo (-(π/2)) (π/2) := by
    obtain ⟨a,b⟩ := interval (τ-p)
    obtain ⟨c,d⟩ := interval (F.terminalPhase (τ-p) (2*J.k*p))
    dsimp only [θ,JacobiFull.endpointTheta]
    constructor <;> linarith
  have W := congrArg Prod.snd (J.half_angle_atlas 1 τ p)
  change tan (θ/2)= -J.k*J.s p*J.c τ/J.d p at W
  have hk := J.k_pos.ne'
  have hd := (J.d_pos p).ne'
  change θ=2*α ↔ _
  constructor
  · intro eq
    rw [show θ/2=α by linarith] at W
    field_simp [hd] at W
    field_simp [hk,hs]
    linarith
  · intro eq
    rw [eq] at W
    have e : tan (θ/2)=tan α := by rw [W]; field_simp [hk,hs,hd]
    have := injOn_tan ht hα e
    linarith

end JacobiCore

namespace JacobiConcrete
open Set Real

/-- Count a cosine level on one full, half-open Jacobi period. -/
theorem cosine_phase_count {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (c : ℝ) :
    let J := core k hk.1 hk.2
    {τ ∈ Ico 0 (4*K k) | J.c τ=c}.encard =
      if 1<c^2 then 0 else if c^2=1 then 1 else 2 := by
  classical
  intro J
  let D := {τ ∈ Ico 0 (4*K k) | J.c τ=c}
  change D.encard=_
  by_cases out : 1<c^2
  · have empty : D=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro τ ⟨_,eq⟩
      have circ := J.sc τ
      rw [eq] at circ
      nlinarith [sq_nonneg (J.s τ)]
    simp [empty,out]
  have sq : (√(1-c^2))^2=1-c^2 := Real.sq_sqrt (by linarith)
  let a := √(1-c^2)
  have pick (x : ℝ) (hx : x^2=1-c^2) :
      ∃! τ, τ∈Ico 0 (4*K k) ∧ J.s τ=x ∧ J.c τ=c := by
    obtain ⟨v,hv,un⟩ := signed_phase (k:=k) (s:=k*x) (c:=k*c) hk
      (by linear_combination k^2*hx)
    change v∈Ico 0 (4*K k) ∧ k*J.s v=k*x ∧ k*J.c v=k*c at hv
    refine ⟨v,⟨hv.1,mul_left_cancel₀ hk.1.ne' hv.2.1,mul_left_cancel₀ hk.1.ne' hv.2.2⟩,?_⟩
    rintro u ⟨hu,hs,hc⟩
    apply un u; exact ⟨hu,congrArg (k*·) hs,congrArg (k*·) hc⟩
  obtain ⟨u,hu,uu⟩ := pick a sq
  obtain ⟨v,hv,uv⟩ := pick (-a) (by rwa [neg_sq])
  have pair : D={u,v} := by
    ext τ
    constructor
    · rintro ⟨hτ,hc⟩
      have e := J.sc τ
      rw [hc] at e
      have side : (J.s τ)^2=a^2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp side with pos | neg
      · exact Or.inl (uu τ ⟨hτ,pos,hc⟩)
      · exact Or.inr (uv τ ⟨hτ,neg,hc⟩)
    · rintro (rfl | rfl)
      · exact ⟨hu.1,hu.2.2⟩
      · exact ⟨hv.1,hv.2.2⟩
  rw [pair,if_neg out]
  by_cases edge : c^2=1
  · have az : a=0 := by simp [a,edge]
    have same := uu v ⟨hv.1,by simpa [az] using hv.2.1,hv.2.2⟩
    simp [same,edge]
  · have distinct : u≠v := by
      intro he
      have e := (hu.2.1.symm.trans ((congrArg J.s he).trans hv.2.1))
      have az : a=0 := by linarith
      change a^2=1-c^2 at sq
      rw [az] at sq
      exact edge (by linarith)
    simpa [edge] using Set.encard_pair distinct

/-- The exact zero, one or two heading phases, counted modulo a full period. -/
theorem ray_heading_phase_count {k α : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hα : α∈Ioo 0 (π/2)) (p : ℝ) :
    let J := core k hk.1 hk.2
    let w := k^2*J.s p^2
    {τ ∈ Ico 0 (4*K k) | J.toJacobiFull.endpointTheta (τ-p) (2*k*p)=2*α}.encard =
      if w<sin α^2 then 0 else if w=sin α^2 then 1 else 2 := by
  intro J w
  have ha : α∈Ioo (-(π/2)) (π/2) := ⟨by linarith [hα.1,pi_pos], hα.2⟩
  have ca := cos_pos_of_mem_Ioo ha
  have sa := sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2,pi_pos])
  by_cases hs : J.s p=0
  · have empty : {τ ∈ Ico 0 (4*K k) | J.toJacobiFull.endpointTheta (τ-p) (2*k*p)=2*α}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro τ ⟨_,eq⟩
      have W := congrArg Prod.snd (J.half_angle_atlas 1 τ p)
      change tan (J.toJacobiFull.endpointTheta (τ-p) (2*k*p)/2)= -J.k*J.s p*J.c τ/J.d p at W
      rw [eq,show 2*α/2=α by ring,hs] at W
      simp only [mul_zero,zero_mul,zero_div] at W
      exact (tan_pos_of_pos_of_lt_pi_div_two hα.1 hα.2).ne' W
    rw [empty]; simp [w,hs,sq_pos_of_pos sa]
  let c := -(J.d p*tan α)/(k*J.s p)
  have region : {τ ∈ Ico 0 (4*K k) | J.toJacobiFull.endpointTheta (τ-p) (2*k*p)=2*α}=
      {τ ∈ Ico 0 (4*K k) | J.c τ=c} := by
    ext τ
    exact and_congr_right (fun _ => J.heading_cosine_iff τ p α ha hs)
  rw [region,cosine_phase_count hk c]
  let scale := (k*J.s p*cos α)^2
  have pos : 0<scale := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hk.1.ne' hs) ca.ne')
  have speed := J.sd p
  change J.d p^2=1-k^2*J.s p^2 at speed
  have unit := sin_sq_add_cos_sq α
  have balance : (1-c^2)*scale=w-sin α^2 := by
    dsimp [c,scale,w]; rw [tan_eq_sin_div_cos]
    field_simp [hk.1.ne',hs,ca.ne']
    linear_combination -(sin α)^2*speed + k^2*J.s p^2*unit
  have low : 1<c^2 ↔ w<sin α^2 := by
    constructor
    · intro lt; have := mul_neg_of_neg_of_pos (sub_neg.mpr lt) pos; linarith
    · intro lt; by_contra! h; have := mul_nonneg (sub_nonneg.mpr h) pos.le; linarith
  have equal : c^2=1 ↔ w=sin α^2 := by
    rw [← sub_eq_zero (a:=w),← balance,mul_eq_zero]
    simp only [pos.ne',or_false,sub_eq_zero]; exact eq_comm
  simp only [low,equal]

end JacobiConcrete
