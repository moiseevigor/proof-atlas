import SE2Conjugate.RayMaxwellWindow
import SE2Conjugate.RayLongTime
import SE2Conjugate.MaxwellCanonical

noncomputable section
namespace JacobiConcrete
open Set Real

def firstMaxwellWindow : Set (ℝ × ℝ × ℝ) :=
  {z | ∃ hk : z.1 ∈ Ioo (0:ℝ) 1, z.2.2 ≤ 2*z.1*(full z.1 hk.1 hk.2).toJacobiPeriodic.pM 0}

private theorem zero_seam_window {α R : ℝ} (ha : α ∈ Ioo 0 (π/2))
    {z} (hz : z ∈ Seam.cellSources (sin α) R 0) :
    z ∈ firstMaxwellWindow ↔ R ≤ maxwellTransitionRadius 0 α := by
  let s := sin α
  have sp : 0<s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have sl : s<1 := (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1,pi_pos]) le_rfl ha.2).trans_eq sin_pi_div_two
  have join : Seam.joinRadius 0 s < maxwellTransitionRadius 0 α := maxwell_transition_lower 0 ha
  have dom {m : ℝ} (hm : m ∈ Ioo (s^2) 1) : sqrt m ∈ Ioo s 1 :=
    ⟨(lt_sqrt sp.le).2 hm.1,by simpa using sqrt_lt_sqrt ((sq_nonneg s).trans hm.1.le) hm.2⟩
  obtain ⟨q,hq,rfl⟩ := (Seam.parameter_source_bijection sp sl R 0).surjOn hz
  rcases hq with (⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩) | j
  · obtain ⟨band,rad⟩ := hm
    have d := dom band
    have hk : sqrt m ∈ Ioo (0:ℝ) 1 := ⟨sp.trans d.1,d.2⟩
    have short := (ray_short_and_later_times hk sp d.1.le).1
    have below := ((Seam.zero_short_range sp sl).mapsTo band).2
    exact iff_of_true ⟨hk,short.le⟩ (rad ▸ (below.trans join).le)
  · obtain ⟨band,rad⟩ := hm
    have d := dom band
    have hk : sqrt m ∈ Ioo (0:ℝ) 1 := ⟨sp.trans d.1,d.2⟩
    let J := core (sqrt m) hk.1 hk.2
    let u := Seam.quarterPhase s (sqrt m)
    have order := (ray_long_time_order ha d).2.2
    rw [sq_sqrt ((sq_nonneg s).trans band.1.le),rad] at order
    have clock : (Seam.decode s 0 (true,m)).2.2=2*sqrt m*(2*J.K-u) := by
      change sqrt m*(4*J.K-2*u)+((0:ℕ):ℝ)*(4*(sqrt m*J.K))=_
      ring
    constructor
    · rintro ⟨_,le⟩
      rw [clock] at le
      exact le_of_not_gt fun h => (order.mpr h).not_ge le
    · intro le
      refine ⟨hk,?_⟩
      rw [clock]
      exact le_of_not_gt fun h => (order.mp h).not_ge le
  · change q ∈ (if Seam.joinRadius 0 s=R then {(true,s^2)} else (∅ : Set (Bool×ℝ))) at j
    split_ifs at j with eq
    · obtain rfl := mem_singleton_iff.mp j
      have hk : s ∈ Ioo (0:ℝ) 1 := ⟨sp,sl⟩
      have early := (ray_short_and_later_times hk sp le_rfl).2.1 rfl
      have ident : Seam.decode s 0 (true,s^2) =
          (s,Seam.quarterPhase s s,(core s sp sl).seamTime (Seam.quarterPhase s s) 0) := by
        simp only [Seam.decode,sqrt_sq sp.le]; rfl
      rw [ident]
      exact iff_of_true ⟨hk,early.le⟩ (eq ▸ join.le)
    · exact j.elim

/-- Keeping only physical sources on the seam arriving through the first
Maxwell time retains the unique period-zero source exactly on (2Q,C]. -/
theorem ray_seam_first_count {α R : ℝ} (ha : α ∈ Ioo 0 (π/2)) :
    let s := sin α
    (((⋃ n, Seam.cellSources s R n) ∩ firstMaxwellWindow).encard) =
      if 2*(artanh s-s)<R ∧ R≤maxwellTransitionRadius 0 α then 1 else 0 := by
  intro s
  have sp : 0<s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have sl : s<1 := (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1,pi_pos]) le_rfl ha.2).trans_eq sin_pi_div_two
  have onlyZero : (⋃ n, Seam.cellSources s R n) ∩ firstMaxwellWindow =
      (if R≤maxwellTransitionRadius 0 α then Seam.cellSources s R 0 else ∅) := by
    ext z
    constructor
    · rintro ⟨mem,window⟩
      obtain ⟨n,source⟩ := mem_iUnion.mp mem
      cases n with
      | zero => simpa [if_pos ((zero_seam_window ha source).mp window)] using source
      | succ n =>
        obtain ⟨hk,⟨_,ht,count,_,_⟩,_⟩ := source
        have past := (ray_short_and_later_times hk hk.1 le_rfl).2.2 z.2.2 ht (by rw [count]; omega)
        exact (past.not_ge window.choose_spec).elim
    · split_ifs with h
      · intro mem; exact ⟨mem_iUnion.mpr ⟨0,mem⟩,(zero_seam_window ha mem).mpr h⟩
      · intro mem; exact mem.elim
  rw [onlyZero]
  split_ifs <;> simp_all [Seam.zero_source_count sp sl]

private theorem off_window_count {α R : ℝ} (ha : α ∈ Ioo 0 (π/2)) (hr : 0<R) :
    (((⋃ n,offRayCell n α R) ∩ firstMaxwellWindow).encard) =
      if maxwellTransitionRadius 0 α<R then 2 else 0 := by
  have eq : (⋃ n,offRayCell n α R) ∩ firstMaxwellWindow = offRayCell 0 α R := by
    ext z
    constructor
    · rintro ⟨mem,win⟩
      obtain ⟨n,⟨k,τ⟩,src,rfl⟩ := mem_iUnion.mp mem
      have hk := src.choose
      obtain ⟨_,le⟩ := win
      simp only [maxwellInitial,dif_pos hk] at le
      cases n with
      | zero => exact ⟨_,src,rfl⟩
      | succ j =>
        let J := (full k hk.1 hk.2).toJacobiPeriodic
        have first := (J.pM_spec 0).1.2
        have later := (J.pM_spec (j+1)).1.1
        norm_num at first
        push_cast at later
        have lt : J.pM 0 < J.pM (j+1) := by
          nlinarith [J.K_pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) J.K_pos.le]
        exact ((mul_lt_mul_of_pos_left lt (show 0<2*k by linarith [hk.1])).not_ge le).elim
    · intro mem
      refine ⟨mem_iUnion.mpr ⟨0,mem⟩,?_⟩
      obtain ⟨⟨k,τ⟩,src,rfl⟩ := mem
      have hk := src.choose
      simp only [maxwellInitial,dif_pos hk]
      exact ⟨hk,le_rfl⟩
  have inj : InjOn (maxwellInitial 0) (maxwellRaySources 0 α R) := by
    rintro ⟨k,τ⟩ src ⟨j,v⟩ src' h
    have hk := src.choose
    have hj := src'.choose
    simp only [maxwellInitial,dif_pos hk,dif_pos hj] at h
    have e := congrArg Prod.fst h
    change k=j at e
    subst j
    let J := core k hk.1 hk.2
    let hp := mul_pos (by norm_num : (0:ℝ)<4) J.K_pos
    let p := J.toJacobiFull.toJacobiPeriodic.pM 0
    have shifted := congrArg (fun z : ℝ×ℝ×ℝ => z.2.1) h
    change toIcoMod hp 0 (τ-p)=toIcoMod hp 0 (v-p) at shifted
    have same : toIcoMod hp 0 τ=toIcoMod hp 0 v := by
      rw [toIcoMod_eq_toIcoMod] at shifted ⊢
      simpa only [sub_sub_sub_cancel_right] using shifted
    have left := (toIcoMod_eq_self hp).mpr (by rw [zero_add]; exact src.choose_spec.1.1 : τ ∈ Ico 0 (0+4*J.K))
    have right := (toIcoMod_eq_self hp).mpr (by rw [zero_add]; exact src'.choose_spec.1.1 : v ∈ Ico 0 (0+4*J.K))
    exact Prod.ext rfl (left.symm.trans (same.trans right))
  rw [eq,offRayCell,inj.encard_image]
  exact maxwell_ray_cell_count 0 ha hr (maxwell_transition_spec 0 ha).1 (maxwell_transition_spec 0 ha).2

/-- The lower limiting radius is strictly below the cusp, so the middle
regime of the count has nonempty interior. -/
theorem ray_first_threshold_order {α : ℝ} (ha : α ∈ Ioo 0 (π/2)) :
    2*(artanh (sin α)-sin α) < maxwellTransitionRadius 0 α := by
  let s := sin α
  have sp : 0<s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have sl : s<1 := (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1,pi_pos]) le_rfl ha.2).trans_eq sin_pi_div_two
  obtain ⟨m,hm⟩ := nonempty_Ioo.mpr (show s^2 < 1 by nlinarith [sq_lt_sq' (by linarith : -1<s) sl])
  have range := (Seam.zero_short_range sp sl).mapsTo hm
  exact (range.1.trans range.2).trans (maxwell_transition_lower 0 ha)

/-- Count actual signed rotating sources at or before their first Maxwell
time. The external cut-time theorem supplies the minimizing interpretation. -/
theorem ray_first_maxwell_count {α R : ℝ} (ha : α ∈ Ioo 0 (π/2)) (hr : 0<R) :
    let s := sin α
    ({z ∈ signedRayFiber α R | z.2 ∈ firstMaxwellWindow}).encard =
      if maxwellTransitionRadius 0 α < R then 2 else if 2*(artanh s-s)<R then 1 else 0 := by
  intro s
  have image : {z ∈ signedRayFiber α R | z.2 ∈ firstMaxwellWindow} =
      Prod.mk (1:ℝ) '' (physicalRayFiber α R ∩ firstMaxwellWindow) := by
    ext ⟨σ,k,ψ,t⟩
    constructor
    · rintro ⟨⟨hk,hs,ph,ht,h,x,y⟩,window⟩
      have sign := ray_rotation_sign (core k hk.1 hk.2) hs ht ha hr h x y
      change σ=1 at sign
      subst σ
      exact ⟨_,⟨⟨hk,ph,ht,h,x,y⟩,window⟩,rfl⟩
    · rintro ⟨⟨j,v,u⟩,⟨⟨hk,ph,ht,h,x,y⟩,window⟩,e⟩
      cases e
      exact ⟨⟨hk,by norm_num,ph,ht,h,x,y⟩,window⟩
  rw [image,Function.Injective.encard_image (f:=Prod.mk (1:ℝ)) (fun _ _ h => congrArg Prod.snd h),
    physical_ray_partition ha hr,union_inter_distrib_right]
  have seam := ray_seam_first_count (R:=R) ha
  dsimp only at seam
  have off := off_window_count ha hr
  by_cases high : maxwellTransitionRadius 0 α<R
  · rw [if_pos high] at off ⊢
    simp only [high.not_ge,and_false,if_false] at seam
    rw [encard_eq_zero.mp seam,empty_union,off]
  · rw [if_neg high] at off ⊢
    rw [encard_eq_zero.mp off,union_empty,seam]
    simp [le_of_not_gt high,s]

end JacobiConcrete
