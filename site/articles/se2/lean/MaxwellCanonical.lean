import SE2Conjugate.MaxwellJoin
import SE2Conjugate.SeamCellCount

noncomputable section
namespace JacobiConcrete
open Set Real

private def wrap {P : ℝ} (h : 0<P) (x : ℝ) := toIcoMod h 0 x

private theorem wrap_mem {P : ℝ} (h : 0<P) (x : ℝ) : wrap h x∈Ico 0 P := toIcoMod_mem_Ico' h x

private theorem wrap_shift {P x : ℝ} (h : 0<P) (hx : x∈Ico 0 P) (a : ℝ) :
    wrap h (wrap h (x+a)-a)=x := by
  let j := toIcoDiv h 0 (x+a)
  have eq : wrap h (x+a)-a=x-j • P := by
    unfold wrap
    have E := self_sub_toIcoDiv_zsmul h 0 (x+a)
    change x+a-j • _ = _ at E
    linarith only [E]
  rw [eq,wrap,toIcoMod_sub_zsmul]
  exact (toIcoMod_eq_self h).mpr (by simpa using hx)

private theorem data_periodic (J : JacobiCore) (t : ℝ) :
    Function.Periodic (fun ψ => (J.toJacobiFull.endpointX 1 ψ t,
      J.toJacobiFull.endpointY 1 ψ t,J.toJacobiFull.endpointTheta ψ t,J.transverse ψ t)) (4*J.K) := by
  intro ψ
  have H := J.inverse_endpoint_periodic 1 t ψ
  have C (u : ℝ) : J.c (u+4*J.K)=J.c u := by
    convert J.c_shift_n 2 u using 1 <;> norm_num
  have term : J.toJacobiFull.terminalPhase (ψ+4*J.K) t=J.toJacobiFull.terminalPhase ψ t+4*J.K := by
    unfold JacobiFull.terminalPhase; ring
  have B : J.transverse (ψ+4*J.K) t=J.transverse ψ t := by unfold JacobiCore.transverse; rw [C,term,C]
  change (_,_,_,_) = (_,_,_,_)
  exact Prod.ext (congrArg (fun z : ℝ×ℝ×ℝ => z.1) H) (Prod.ext (congrArg (fun z => z.2.1) H) (Prod.ext (congrArg (fun z => z.2.2) H) B))

private def offAt (J : JacobiCore) (α R ψ t : ℝ) : Prop :=
  let F := J.toJacobiFull
  F.endpointTheta ψ t=2*α ∧ J.transverse ψ t≠0 ∧
  F.endpointX 1 ψ t=R*sin α ∧ F.endpointY 1 ψ t= -(R*cos α)

private theorem off_wrap (J : JacobiCore) (α R x a t : ℝ) (h : 0<4*J.K) :
    offAt J α R (wrap h (x+a)-a) t ↔ offAt J α R x t := by
  let j := toIcoDiv h 0 (x+a)
  have eq : wrap h (x+a)-a=x-j • (4*J.K) := by
    unfold wrap
    have E := self_sub_toIcoDiv_zsmul h 0 (x+a)
    change x+a-j • _ = _ at E
    linarith only [E]
  have H := (data_periodic J t).sub_zsmul_eq (x:=x) j
  rw [eq]
  unfold offAt
  exact congrArg (fun z : ℝ×ℝ×ℝ×ℝ => z.2.2.1=2*α ∧ z.2.2.2≠0 ∧ z.1=R*sin α ∧ z.2.1= -(R*cos α)) H |>.to_iff

/-- All canonical positive-sign rotating sources reaching the specified ray,
in the same initial-phase and time coordinates used in the seam count. -/
def physicalRayFiber (α R : ℝ) : Set (ℝ×ℝ×ℝ) :=
  {z | ∃ hk : z.1∈Ioo (0:ℝ) 1,
    let F := full z.1 hk.1 hk.2
    z.2.1∈Ico 0 (4*F.K) ∧ 0<z.2.2 ∧ F.endpointTheta z.2.1 z.2.2=2*α ∧
      F.endpointX 1 z.2.1 z.2.2=R*sin α ∧ F.endpointY 1 z.2.1 z.2.2= -(R*cos α)}

def maxwellInitial (n : ℕ) (z : ℝ×ℝ) : ℝ×ℝ×ℝ :=
  if hk : z.1∈Ioo (0:ℝ) 1 then
    let J := core z.1 hk.1 hk.2
    let p := J.toJacobiFull.toJacobiPeriodic.pM n
    (z.1,wrap (mul_pos (by norm_num : (0:ℝ)<4) J.K_pos) (z.2-p),2*z.1*p)
  else (z.1,0,0)

def offRayCell (n : ℕ) (α R : ℝ) := maxwellInitial n '' maxwellRaySources n α R

private theorem initial_spec {n : ℕ} {α R k τ : ℝ} (mem : (k,τ)∈maxwellRaySources n α R) :
    let z := maxwellInitial n (k,τ)
    ∃ hk : z.1∈Ioo (0:ℝ) 1,
      let J := core z.1 hk.1 hk.2
      z.2.1∈Ico 0 (4*J.K) ∧ 0<z.2.2 ∧ J.periodCount z.2.2=n ∧ offAt J α R z.2.1 z.2.2 := by
  obtain ⟨hk,ph,tr,x,y⟩ := mem
  change k ∈ Ioo (0:ℝ) 1 at hk
  let J := core k hk.1 hk.2
  let p := J.toJacobiFull.toJacobiPeriodic.pM n
  let hP : 0<4*J.K := mul_pos (by norm_num) J.K_pos
  let t := 2*k*p
  let ψ := wrap hP (τ-p)
  simp only [maxwellInitial,Prod.fst,Prod.snd,dif_pos hk]
  refine ⟨hk,wrap_mem hP _,?_,?_,?_⟩
  · have H := (J.toJacobiFull.toJacobiPeriodic.pM_spec n).1.1
    exact mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hk.1) (lt_trans (mul_pos (by positivity : 0<2*(n:ℝ)+1) J.K_pos) H)
  · have band := (J.toJacobiFull.toJacobiPeriodic.pM_spec n).1
    change p∈Ioo ((2*(n:ℝ)+1)*J.K) ((2*(n:ℝ)+2)*J.K) at band
    change ⌊(2*k*p)/(4*(k*J.K))⌋₊=n
    have kp := hk.1
    have kp' := J.K_pos
    have pp : 0<p := lt_trans (mul_pos (by positivity : 0<2*(n:ℝ)+1) J.K_pos) band.1
    apply (Nat.floor_eq_iff (by positivity)).mpr
    constructor
    · apply (le_div_iff₀ (by positivity : 0<4*(k*J.K))).mpr
      have := mul_pos hk.1 (sub_pos.mpr band.1); nlinarith [mul_pos hk.1 J.K_pos]
    · apply (div_lt_iff₀ (by positivity : 0<4*(k*J.K))).mpr
      have := mul_pos hk.1 (sub_pos.mpr band.2); nlinarith
  · have per := data_periodic J t
    have H := per.sub_zsmul_eq (x:=τ-p) (toIcoDiv hP 0 (τ-p))
    rw [self_sub_toIcoDiv_zsmul] at H
    have eq := congrArg (fun z : ℝ×ℝ×ℝ×ℝ => z.2.2.1=2*α ∧ z.2.2.2≠0 ∧ z.1=R*sin α ∧ z.2.1= -(R*cos α)) H
    exact eq.mpr ⟨ph.2,tr,x,y⟩

private theorem initial_injective (n : ℕ) (α R : ℝ) : InjOn (maxwellInitial n) (maxwellRaySources n α R) := by
  rintro ⟨k,τ⟩ mem ⟨j,v⟩ mem' eq
  have hk := mem.choose
  have hj := mem'.choose
  simp only [maxwellInitial,dif_pos hk,dif_pos hj,Prod.fst,Prod.snd] at eq
  have same := congrArg Prod.fst eq
  change k=j at same; subst j
  have ph := mem.choose_spec.1.1
  have ph' := mem'.choose_spec.1.1
  let J := core k hk.1 hk.2
  let p := J.toJacobiFull.toJacobiPeriodic.pM n
  let hP : 0<4*J.K := mul_pos (by norm_num) J.K_pos
  have e := congrArg (fun z : ℝ×ℝ×ℝ => wrap hP (z.2.1+p)) eq
  change wrap hP (wrap hP (τ-p)+p)=wrap hP (wrap hP (v-p)+p) at e
  have undo (u : ℝ) (hu : u∈Ico 0 (4*J.K)) : wrap hP (wrap hP (u-p)+p)=u := by
    simpa only [sub_eq_add_neg,neg_neg] using wrap_shift hP hu (-p)
  rw [undo τ ph,undo v ph'] at e; exact Prod.ext rfl e

private theorem off_exhaust {α R k ψ t : ℝ} (ha : α∈Ioo 0 (π/2)) (hr : 0<R)
    (hk : k∈Ioo (0:ℝ) 1) (phase : ψ∈Ico 0 (4*K k)) (ht : 0<t)
    (off : offAt (core k hk.1 hk.2) α R ψ t) :
    (k,ψ,t)∈⋃ n,offRayCell n α R := by
  let J := core k hk.1 hk.2
  let F := J.toJacobiFull
  let p := t/(2*k)
  let n := ⌊p/(2*K k)⌋₊
  let hP : 0<4*J.K := mul_pos (by norm_num) J.K_pos
  let τ := wrap hP (ψ+p)
  have hp : 0<p := div_pos ht (mul_pos (by norm_num : (0:ℝ)<2) hk.1)
  have clock : 2*k*p=t := mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hk.1.ne')
  have ph := wrap_mem hP (ψ+p)
  have target : offAt J α R (τ-p) (2*k*p) := by
    rw [clock]; exact (off_wrap J α R ψ p t hP).mpr off
  obtain ⟨h,tr,x,y⟩ := target
  obtain ⟨_,root,mem⟩ := ray_source_exhaustion hk (by norm_num : (1:ℝ)^2=1) ha hr hp ph h tr x y
  refine mem_iUnion.mpr ⟨n,(k,τ),mem,?_⟩
  let q := F.toJacobiPeriodic.pM n
  simp only [maxwellInitial,Prod.fst,Prod.snd,dif_pos hk]
  change (k,wrap hP (τ-q),2*k*q)=(k,ψ,t)
  rw [show q=p from root.symm,clock]
  exact Prod.ext rfl (Prod.ext (wrap_shift hP phase p) rfl)

theorem physical_ray_partition {α R : ℝ} (ha : α∈Ioo 0 (π/2)) (hr : 0<R) :
    physicalRayFiber α R=(⋃ n,Seam.cellSources (sin α) R n) ∪ ⋃ n,offRayCell n α R := by
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have arc := arcsin_sin (by linarith [ha.1,pi_pos] : -(π/2)≤α) ha.2.le
  ext z; rcases z with ⟨k,ψ,t⟩
  constructor
  · rintro ⟨hk,ph,ht,h,x,y⟩
    let J := core k hk.1 hk.2
    let F := J.toJacobiFull
    by_cases seam : J.transverse ψ t=0
    · have hθ : F.endpointTheta ψ t=2*arcsin (sin α) := by rwa [arc]
      have e := Seam.ray_coordinates hk sp hr.le ht seam hθ
      rw [arc] at e
      exact Or.inl (mem_iUnion.mpr ⟨_,hk,⟨ph,ht,rfl,seam,hθ⟩,e.mpr ⟨x,y⟩⟩)
    · exact Or.inr (off_exhaust ha hr hk ph ht ⟨h,seam,x,y⟩)
  · rintro (seam | off)
    · obtain ⟨_,hk,⟨ph,ht,_,b,h⟩,r⟩ := mem_iUnion.mp seam
      have e := (Seam.ray_coordinates hk sp hr.le ht b h).mp r
      rw [arc] at e h
      exact ⟨hk,ph,ht,h,e⟩
    · obtain ⟨n,⟨_,_⟩,mem,e⟩ := mem_iUnion.mp off
      have H := initial_spec mem
      dsimp only at H
      rw [e] at H
      obtain ⟨hk,ph,ht,_,h,_,x,y⟩ := H
      exact ⟨hk,ph,ht,h,x,y⟩

private theorem cells_disjoint (α R : ℝ) {a b : ℕ} (ne : a≠b) :
    Disjoint (offRayCell a α R) (offRayCell b α R) := by
  apply disjoint_left.mpr
  rintro z ⟨⟨_,_⟩,ha,rfl⟩ ⟨⟨_,_⟩,hb,e⟩
  obtain ⟨ka,_,_,pa,_⟩ := initial_spec ha
  have H := initial_spec hb
  rw [e] at H
  obtain ⟨_,_,_,pb,_⟩ := H
  exact ne (pa.symm.trans pb)

private theorem seam_off_disjoint (α R : ℝ) :
    Disjoint (⋃ n,Seam.cellSources (sin α) R n) (⋃ n,offRayCell n α R) := by
  apply disjoint_left.mpr
  rintro z seam off
  obtain ⟨_,hk,⟨_,_,_,zero,_⟩,_⟩ := mem_iUnion.mp seam
  obtain ⟨_,⟨_,_⟩,mem,e⟩ := mem_iUnion.mp off
  have H := initial_spec mem; rw [e] at H
  obtain ⟨_,_,_,_,_,ne,_,_⟩ := H
  exact ne zero

theorem off_ray_total_count {α R : ℝ} (ha : α∈Ioo 0 (π/2)) (hr : 0<R) :
    (⋃ n,offRayCell n α R).encard=2*({n : ℕ | maxwellTransitionRadius n α<R}.ncard : ℕ) := by
  classical
  let D := {n : ℕ | maxwellTransitionRadius n α<R}
  have fin : D.Finite := finite_maxwell_periods ha R
  have count (n : ℕ) : (offRayCell n α R).encard=if n∈D then 2 else 0 := by
    have H := maxwell_transition_spec n ha
    rw [offRayCell,(initial_injective n α R).encard_image]
    exact maxwell_ray_cell_count n ha hr H.1 H.2
  have cover : (⋃ n,offRayCell n α R)=⋃ n∈D,offRayCell n α R := by
    ext x; simp only [mem_iUnion]
    constructor
    · rintro ⟨n,h⟩
      by_cases eligible : n∈D
      · exact ⟨n,eligible,h⟩
      · exact (encard_ne_zero_of_mem h (by rw [count,if_neg eligible])).elim
    · rintro ⟨n,_,h⟩; exact ⟨n,h⟩
  rw [cover,fin.encard_biUnion (fun _ _ _ _ ne => cells_disjoint α R ne)]
  have two (n : ℕ) (hn : n∈D) : (offRayCell n α R).encard=2 := by rw [count,if_pos hn]
  rw [finsum_mem_congr rfl two,finsum_mem_eq_finite_toFinset_sum _ fin]
  simp [mul_comm,Set.ncard_eq_toFinset_card D fin,D]

/-- The all-radius ray count in canonical initial-phase, physical-time and
modulus coordinates. Each period is counted once, including at a threshold. -/
theorem physical_ray_count {α R : ℝ} (ha : α∈Ioo 0 (π/2)) (hr : 0<R) :
    let s := sin α
    (physicalRayFiber α R).encard=(if 2*(artanh s-s)<R then 1 else 0) +
      2*({n : ℕ | 0<n ∧ Seam.threshold n s<R}.ncard : ℕ) +
      ({n : ℕ | 0<n ∧ Seam.threshold n s=R}.ncard : ℕ) +
      2*({n : ℕ | maxwellTransitionRadius n α<R}.ncard : ℕ) := by
  intro s
  have sp : 0<s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have cp := cos_pos_of_mem_Ioo (show α∈Ioo (-(π/2)) (π/2) from ⟨by linarith [ha.1,pi_pos],ha.2⟩)
  have sl : s<1 := by dsimp [s]; nlinarith [sin_sq_add_cos_sq α,sq_pos_of_pos cp,sq_nonneg (sin α-1)]
  rw [physical_ray_partition ha hr,encard_union_eq (seam_off_disjoint α R),off_ray_total_count ha hr,Seam.seam_count sp sl]

/-- The positive spatial projection determines the rotation sign even on the seam. -/
theorem ray_rotation_sign (J : JacobiCore) {σ ψ t α R : ℝ} (hs : σ^2=1)
    (ht : 0<t) (ha : α∈Ioo 0 (π/2)) (hr : 0<R)
    (heading : J.toJacobiFull.endpointTheta ψ t=2*α)
    (x : J.toJacobiFull.endpointX σ ψ t=R*sin α)
    (y : J.toJacobiFull.endpointY σ ψ t= -(R*cos α)) : σ=1 := by
  let p := t/(2*J.k)
  have kp := J.k_pos
  have hp : 0<p := div_pos ht (by positivity)
  have time : 2*J.k*p=t := by dsimp [p]; field_simp
  have h := J.ray_components σ (ψ+p) p α ha (by rw [add_sub_cancel_right,time]; exact heading)
  have u := h.1
  rw [add_sub_cancel_right,time,x,y] at u
  have eq : R=σ*(2*cos α*(J.toJacobiFull.toJacobiData.q p*J.d (ψ+p)/J.d p)) := by
    linear_combination u-R*(sin_sq_add_cos_sq α)
  rcases sq_eq_one_iff.mp hs with plus|minus
  · exact plus
  · have hc := cos_pos_of_mem_Ioo (show α∈Ioo (-(π/2)) (π/2) from ⟨by linarith [ha.1,pi_pos],ha.2⟩)
    have hq := J.toJacobiFull.q_pos hp
    have d1 := J.d_pos (ψ+p)
    have d2 := J.d_pos p
    have pos : 0<2*cos α*(J.toJacobiFull.toJacobiData.q p*J.d (ψ+p)/J.d p) := by positivity
    rw [minus] at eq
    linarith

def signedRayFiber (α R : ℝ) : Set (ℝ×(ℝ×ℝ×ℝ)) :=
  {z | ∃ hk : z.2.1∈Ioo (0:ℝ) 1,
    let F := full z.2.1 hk.1 hk.2
    z.1^2=1 ∧ z.2.2.1∈Ico 0 (4*F.K) ∧ 0<z.2.2.2 ∧ F.endpointTheta z.2.2.1 z.2.2.2=2*α ∧
      F.endpointX z.1 z.2.2.1 z.2.2.2=R*sin α ∧ F.endpointY z.1 z.2.2.1 z.2.2.2= -(R*cos α)}

theorem signed_ray_count {α R : ℝ} (ha : α∈Ioo 0 (π/2)) (hr : 0<R) :
    let s := sin α
    (signedRayFiber α R).encard=(if 2*(artanh s-s)<R then 1 else 0) +
      2*({n : ℕ | 0<n ∧ Seam.threshold n s<R}.ncard : ℕ) +
      ({n : ℕ | 0<n ∧ Seam.threshold n s=R}.ncard : ℕ) +
      2*({n : ℕ | maxwellTransitionRadius n α<R}.ncard : ℕ) := by
  have E : signedRayFiber α R=Prod.mk (1:ℝ) '' physicalRayFiber α R := by
    ext ⟨σ,k,ψ,t⟩
    constructor
    · rintro ⟨hk,hs,ph,ht,h,x,y⟩
      have sign := ray_rotation_sign (core k hk.1 hk.2) hs ht ha hr h x y
      change σ=1 at sign
      subst σ
      exact ⟨(k,ψ,t),⟨hk,ph,ht,h,x,y⟩,rfl⟩
    · rintro ⟨⟨j,v,u⟩,⟨hk,ph,ht,h,x,y⟩,e⟩
      cases e
      exact ⟨hk,by norm_num,ph,ht,h,x,y⟩
  rw [E,Function.Injective.encard_image (f:=Prod.mk (1:ℝ)) (fun _ _ h => congrArg Prod.snd h)]
  exact physical_ray_count ha hr

end JacobiConcrete
