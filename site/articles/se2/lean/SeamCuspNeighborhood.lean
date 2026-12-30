import SE2Conjugate.SeamCuspLift

noncomputable section
namespace JacobiConcrete
open Set Real Filter

/-- Isolate the first quarter of the initial phase and the open time band
of the actual period. The modulus restriction excludes the common endpoint. -/
def cuspSourceWindow (n : ℕ) (s : ℝ) : Set (ℝ×ℝ×ℝ) :=
  {z | s<z.1 ∧ z.2.1<K z.1 ∧ z.2.2/(4*(z.1*K z.1))∈Ioo (n:ℝ) (n+1)}

private theorem long_decode_window (n : ℕ) {s m : ℝ} (hs : 0<s) (hm : m∈Ioo (s^2) 1) :
    Seam.decode s n (true,m) ∈ cuspSourceWindow n s := by
  let k := sqrt m
  have above : s<k := (lt_sqrt hs.le).mpr hm.1
  have hk : k∈Ioo (0:ℝ) 1 := ⟨hs.trans above,by simpa [k] using sqrt_lt_sqrt ((sq_nonneg s).trans hm.1.le) hm.2⟩
  let u := Seam.quarterPhase s k
  obtain ⟨q,_,edge⟩ := Seam.quarter_spec hk hs above.le
  change u∈Ioc 0 (K k) at q
  have uq : u<K k := lt_of_le_of_ne q.2 fun e => above.ne (edge.mp e)
  have kp := K_pos k hk.1 hk.2
  have den : 0<4*(k*K k) := by have := hk.1; positivity
  change s<k ∧ u<K k ∧ (k*(4*K k-2*u)+(n:ℝ)*(4*(k*K k)))/(4*(k*K k))∈Ioo (n:ℝ) (n+1)
  refine ⟨above,uq,(lt_div_iff₀ den).mpr ?_,(div_lt_iff₀ den).mpr ?_⟩
  · have := mul_pos hk.1 (show 0<4*K k-2*u by linarith); linarith
  · nlinarith [mul_pos hk.1 q.1]

theorem cusp_source_window_nhds (n : ℕ) {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    let k := maxwellTransition n α
    let u := Seam.quarterPhase (sin α) k
    cuspSourceWindow n (sin α) ∈ nhds (k,u,cuspClock n k) := by
  intro k u
  obtain ⟨hk,w⟩ := maxwell_transition_spec n ha
  change k ∈ Ioo (0:ℝ) 1 at hk
  let z := (k,u,cuspClock n k)
  have sa := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have band := (maxwell_long_equation n ha).1
  have mem := long_decode_window n sa band
  have eq : Seam.decode (sin α) n (true,k^2)=z := by
    simp only [Seam.decode,sqrt_sq hk.1.le]
    exact Prod.ext rfl (Prod.ext rfl (cusp_clock_at_long_source n ha).symm)
  rw [eq] at mem
  obtain ⟨sk,ph,t⟩ := mem
  have ck : ContinuousAt (fun v : ℝ×ℝ×ℝ => K v.1) z :=
    ContinuousAt.comp (g:=fun v : ℝ×ℝ => firstIntegral v.1 v.2)
      (firstIntegral_joint_continuousAt k (π/2) hk.1 hk.2) (f:=fun v : ℝ×ℝ×ℝ => (v.1,π/2))
      (continuous_fst.continuousAt.prodMk continuousAt_const)
  have cs : ContinuousAt (fun v : ℝ×ℝ×ℝ => v.2.2/(4*(v.1*K v.1))) z :=
    (continuous_snd.comp continuous_snd).continuousAt.div
      (continuousAt_const.mul (continuous_fst.continuousAt.mul ck))
      (mul_ne_zero (by norm_num) (mul_ne_zero hk.1.ne' (K_pos k hk.1 hk.2).ne'))
  exact (continuousAt_const.eventually_lt continuous_fst.continuousAt sk).and
    (((continuous_fst.comp continuous_snd).continuousAt.eventually_lt ck ph).and (cs (Ioo_mem_nhds t.1 t.2)))

theorem cusp_seam_window_singleton (n : ℕ) {s R : ℝ} (hs : 0<s) (hs1 : s<1)
    (above : Seam.joinRadius n s<R) :
    ∃ z, (⋃ j,Seam.cellSources s R j) ∩ cuspSourceWindow n s={z} := by
  obtain ⟨m,hm,rad⟩ := (Seam.long_range hs hs1 n).surjOn above
  refine ⟨Seam.decode s n (true,m),?_⟩
  ext z
  constructor
  · rintro ⟨src,win⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp src
    have per := hj.choose_spec.1.2.2.1
    have idx := (Nat.floor_eq_iff (show 0≤z.2.2/(4*(z.1*K z.1)) from
      (Nat.cast_nonneg n).trans win.2.2.1.le)).mpr ⟨win.2.2.1.le,win.2.2.2⟩
    change ⌊z.2.2/(4*(z.1*K z.1))⌋₊=j at per
    obtain rfl : j=n := per.symm.trans idx
    obtain ⟨q,tag,rfl⟩ := (Seam.parameter_source_bijection hs hs1 R j).surjOn hj
    rcases tag with (⟨a,⟨dom,_⟩,rfl⟩|⟨a,⟨dom,val⟩,rfl⟩)|join
    · have h : s<sqrt a := (lt_sqrt hs.le).mpr dom.1
      have hk : sqrt a∈Ioo (0:ℝ) 1 := ⟨hs.trans h,by simpa using sqrt_lt_sqrt ((sq_nonneg s).trans dom.1.le) dom.2⟩
      have q := (Seam.quarter_spec hk hs h.le).1.2
      have wrong := win.2.1
      change 2*K (sqrt a)-Seam.quarterPhase s (sqrt a)<K (sqrt a) at wrong
      change Seam.quarterPhase s (sqrt a)≤K (sqrt a) at q
      exact False.elim (by linarith)
    · have same := (Seam.long_range hs hs1 j).injOn dom hm (val.trans rad.symm)
      rw [same]; rfl
    · change q∈(if Seam.joinRadius j s=R then {(true,s^2)} else (∅ : Set (Bool×ℝ))) at join
      simp [above.ne] at join
  · rintro rfl
    exact ⟨mem_iUnion.mpr ⟨n,(Seam.parameter_source_bijection hs hs1 R n).mapsTo
      (Or.inl (Or.inr ⟨m,⟨hm,rad⟩,rfl⟩))⟩,long_decode_window n hs hm⟩

theorem cusp_off_cell_count (n : ℕ) {α R : ℝ} (ha : α∈Ioo 0 (π/2)) (hr : 0<R) :
    (offRayCell n α R).encard=if maxwellTransitionRadius n α<R then 2 else 0 := by
  have inj : InjOn (maxwellInitial n) (maxwellRaySources n α R) := by
    rintro ⟨k,τ⟩ src ⟨j,v⟩ src' h
    have hk := src.choose
    have hj := src'.choose
    simp only [maxwellInitial,dif_pos hk,dif_pos hj] at h
    have e := congrArg Prod.fst h
    change k=j at e
    subst j
    let J := core k hk.1 hk.2
    let hp := mul_pos (by norm_num : (0:ℝ)<4) J.K_pos
    let p := J.toJacobiFull.toJacobiPeriodic.pM n
    have shifted := congrArg (fun z : ℝ×ℝ×ℝ => z.2.1) h
    change toIcoMod hp 0 (τ-p)=toIcoMod hp 0 (v-p) at shifted
    have same : toIcoMod hp 0 τ=toIcoMod hp 0 v := by
      rw [toIcoMod_eq_toIcoMod] at shifted ⊢
      simpa only [sub_sub_sub_cancel_right] using shifted
    have left := (toIcoMod_eq_self hp).mpr (by rw [zero_add]; exact src.choose_spec.1.1 : τ ∈ Ico 0 (0+4*J.K))
    have right := (toIcoMod_eq_self hp).mpr (by rw [zero_add]; exact src'.choose_spec.1.1 : v ∈ Ico 0 (0+4*J.K))
    exact Prod.ext rfl (left.symm.trans (same.trans right))
  rw [offRayCell,inj.encard_image]
  exact maxwell_ray_cell_count n ha hr (maxwell_transition_spec n ha).1 (maxwell_transition_spec n ha).2

private theorem off_properties {j : ℕ} {α R : ℝ} {z : ℝ×ℝ×ℝ} (hz : z∈offRayCell j α R) :
    ∃ hk : z.1∈Ioo (0:ℝ) 1, (core z.1 hk.1 hk.2).transverse z.2.1 z.2.2≠0 ∧
      z.2.2/(4*(z.1*K z.1))∈Ioo (j:ℝ) (j+1) := by
  obtain ⟨⟨k,τ⟩,src,rfl⟩ := hz
  obtain ⟨hk,_,tr,_,_⟩ := src
  change k∈Ioo (0:ℝ) 1 at hk
  let J := core k hk.1 hk.2
  let p := J.toJacobiFull.toJacobiPeriodic.pM j
  let t := 2*k*p
  let hP : 0<4*J.K := mul_pos (by norm_num) J.K_pos
  let per := 4*(k*J.K)
  have den : 0<per := mul_pos (by norm_num) (mul_pos hk.1 J.K_pos)
  simp only [maxwellInitial,dif_pos hk]
  refine ⟨hk,?_,?_⟩
  · have c : Function.Periodic J.c (4*J.K) := by
      intro b; convert J.c_shift_n 2 b using 1 <;> norm_num
    have B : Function.Periodic (fun ψ => J.transverse ψ t) (4*J.K) := by
      intro ψ
      have term : J.toJacobiFull.terminalPhase (ψ+4*J.K) t=J.toJacobiFull.terminalPhase ψ t+4*J.K := by
        unfold JacobiFull.terminalPhase; ring
      change J.transverse (ψ+4*J.K) t=J.transverse ψ t; unfold JacobiCore.transverse; rw [term,c,c]
    have eq := B.sub_zsmul_eq (x:=τ-p) (toIcoDiv hP 0 (τ-p))
    rw [self_sub_toIcoDiv_zsmul] at eq
    change J.transverse (toIcoMod hP 0 (τ-p)) t≠0
    exact eq.trans_ne tr
  · obtain ⟨lo,hi⟩ := (J.toJacobiFull.toJacobiPeriodic.pM_spec j).1
    change (2*(j:ℝ)+1)*J.K<p at lo
    change p<(2*(j:ℝ)+2)*J.K at hi
    change 2*k*p/per∈Ioo (j:ℝ) (j+1)
    refine ⟨(lt_div_iff₀ den).mpr ?_,(div_lt_iff₀ den).mpr ?_⟩ <;> dsimp [per]
    · nlinarith [mul_pos hk.1 (sub_pos.mpr lo),mul_pos hk.1 J.K_pos]
    · nlinarith [mul_pos hk.1 (sub_pos.mpr hi)]

/-- In a physical neighborhood of the long seam source, the full ray fiber
has one point below and at the cusp, and three immediately above it. -/
theorem cusp_physical_local_count (n : ℕ) {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    ∀ᶠ R in nhds (maxwellTransitionRadius n α),
      (physicalRayFiber α R ∩ cuspSourceWindow n (sin α)).encard =
        if R≤maxwellTransitionRadius n α then 1 else 3 := by
  let s := sin α
  let W := cuspSourceWindow n s
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have sl := (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1,pi_pos]) le_rfl ha.2).trans_eq sin_pi_div_two
  have join : Seam.joinRadius n s<maxwellTransitionRadius n α := maxwell_transition_lower n ha
  have len := (full s sp sl).E_lt_K
  rw [full_E,full_K] at len
  have positive : 0<Seam.joinRadius n s :=
    mul_pos (by positivity) (mul_pos (by norm_num : (0:ℝ)<4) (sub_pos.mpr len))
  filter_upwards [Ioi_mem_nhds join,cusp_physical_source_limit n ha W (cusp_source_window_nhds n ha)] with R above loc
  have hr := positive.trans above
  obtain ⟨z,seam⟩ := cusp_seam_window_singleton n sp sl above
  have off : (⋃ j,offRayCell j α R) ∩ W=offRayCell n α R := by
    ext x
    constructor
    · rintro ⟨mem,win⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp mem
      obtain ⟨_,_,band⟩ := off_properties hj
      have idx {l : ℕ} (h : x.2.2/(4*(x.1*K x.1))∈Ioo (l:ℝ) (l+1)) :
          ⌊x.2.2/(4*(x.1*K x.1))⌋₊=l :=
        (Nat.floor_eq_iff ((Nat.cast_nonneg l).trans h.1.le)).mpr ⟨h.1.le,h.2⟩
      exact (idx band).symm.trans (idx win.2.2) ▸ hj
    · exact fun h => ⟨mem_iUnion.mpr ⟨n,h⟩,loc hr x h⟩
  have sep : Disjoint ({z}:Set (ℝ×ℝ×ℝ)) (offRayCell n α R) := by
    apply disjoint_left.mpr
    intro x h hx
    rw [← seam] at h
    obtain ⟨_,hj⟩ := mem_iUnion.mp h.1
    obtain ⟨_,zero,_⟩ := hj
    obtain ⟨_,ne,_⟩ := off_properties hx
    exact ne zero.2.2.2.1
  change (physicalRayFiber α R ∩ W).encard=_
  rw [physical_ray_partition ha hr,union_inter_distrib_right,seam,off,encard_union_eq sep,
    encard_singleton,cusp_off_cell_count n ha hr]
  by_cases high : maxwellTransitionRadius n α<R
  · rw [if_pos high,if_neg high.not_ge]; rfl
  · rw [if_neg high,if_pos (le_of_not_gt high),add_zero]

end JacobiConcrete
