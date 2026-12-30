import SE2Conjugate.SeamCuspPhase

noncomputable section
namespace JacobiConcrete
open Set Real Filter

/-- Initial phase after choosing a continuous midpoint representative near
the multiple of the half-period selected by the long seam. -/
def cuspInitialLift (n : ℕ) (k x : ℝ) :=
  firstIntegral k (arcsin x) + 2*((n:ℝ)+1)*K k - firstIntegral k (maxwellAmplitude n k)

theorem cusp_initial_lift_at_threshold (n : ℕ) {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    let k := maxwellTransition n α
    cuspInitialLift n k 0=Seam.quarterPhase (sin α) k := by
  intro k
  obtain ⟨hk,_⟩ := maxwell_transition_spec n ha
  change k∈Ioo (0:ℝ) 1 at hk
  have H := (cusp_clock_eq n hk).symm.trans (cusp_clock_at_long_source n ha)
  let p := (full k hk.1 hk.2).toJacobiPeriodic.pM n
  let u := Seam.quarterPhase (sin α) k
  change 2*k*p=k*(4*K k-2*u)+(n:ℝ)*(4*(k*K k)) at H
  have eq : k*(2*((n:ℝ)+1)*K k-p-u)=0 := by linear_combination -H/2
  have := (mul_eq_zero.mp eq).resolve_left hk.1.ne'
  simp only [cuspInitialLift,arcsin_zero,firstIntegral_zero,zero_add,maxwellAmplitude,dif_pos hk,integral_amplitude]
  change 2*((n:ℝ)+1)*K k-p=u
  linarith

theorem cusp_initial_lift_continuous (n : ℕ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    ContinuousAt (fun v : ℝ×ℝ => cuspInitialLift n v.1 v.2) (k,0) := by
  have integral (g : ℝ×ℝ → ℝ) (hg : ContinuousAt g (k,0)) :
      ContinuousAt (fun v : ℝ×ℝ => firstIntegral v.1 (g v)) (k,0) := by
    exact ContinuousAt.comp (g:=fun v : ℝ×ℝ => firstIntegral v.1 v.2) (firstIntegral_joint_continuousAt k (g (k,0)) hk.1 hk.2)
      (f:=fun v : ℝ×ℝ => (v.1,g v)) (continuous_fst.continuousAt.prodMk hg)
  exact ((integral _ (continuous_arcsin.comp continuous_snd).continuousAt).add
    (continuousAt_const.mul (integral _ continuousAt_const))).sub
    (integral _ ((maxwell_amplitude_derivative n hk).continuousAt.comp (g:=maxwellAmplitude n) (x:=(k,(0:ℝ))) continuous_fst.continuousAt))

/-- The signed limiting midpoint cosine is fixed by the parity of the period. -/
theorem cusp_midpoint_parity (n : ℕ) {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    cuspPhaseCos n α (maxwellTransition n α)=(-1:ℝ)^(n+1) := by
  let k := maxwellTransition n α
  obtain ⟨hk,w⟩ := maxwell_transition_spec n ha
  change k∈Ioo (0:ℝ) 1 at hk
  let J := core k hk.1 hk.2
  let p := J.toJacobiFull.toJacobiPeriodic.pM n
  let τ := 2*((n:ℝ)+1)*J.K
  let u := Seam.quarterPhase (sin α) k
  have ini : cuspInitialLift n k 0=u := cusp_initial_lift_at_threshold n ha
  simp only [cuspInitialLift,arcsin_zero,firstIntegral_zero,zero_add,maxwellAmplitude,dif_pos hk,integral_amplitude] at ini
  change τ-p=u at ini
  have sa := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have sk := (sq_lt_sq₀ sa.le hk.1.le).mp (maxwell_threshold_radius n ha hk w).1
  obtain ⟨quart,ks,_⟩ := Seam.quarter_spec hk sa sk.le
  change u∈Ioc 0 J.K at quart
  change k*J.s u=sin α at ks
  have head := (J.seam_endpoint u ⟨quart.1,by linarith [quart.2,J.K_pos]⟩ n).2.2.2.1
  have clock := (cusp_clock_at_long_source n ha).symm.trans (cusp_clock_eq n hk)
  change J.seamTime u n=2*k*p at clock
  change J.toJacobiFull.endpointTheta u (J.seamTime u n)=2*arcsin (k*J.s u) at head
  rw [clock,ks,arcsin_sin (by linarith [ha.1,pi_pos]) ha.2.le] at head
  have sine : sin (maxwellAmplitude n k)=J.s p := by simp only [maxwellAmplitude,dif_pos hk]; rfl
  change k^2*sin (maxwellAmplitude n k)^2=sin α^2 at w
  have hs : J.s p≠0 := by rw [← sine]; intro h; rw [h] at w; nlinarith
  have hc := (J.heading_cosine_iff τ p α ⟨by linarith [ha.1,pi_pos],ha.2⟩ hs).mp (by rw [ini]; exact head)
  have parity : J.c τ=(-1:ℝ)^(n+1) := by simpa [τ,J.c0] using J.c_shift_n (n+1) 0
  change cuspPhaseCos n α k=_
  rw [← parity,hc]
  unfold cuspPhaseCos
  rw [sine]
  simp only [maxwellAmplitude,dif_pos hk]
  rfl

/-- On the hemisphere facing the long seam, the continuous lift represents
the actual initial phase, up to the canonical full-period reduction. -/
theorem cusp_initial_lift_decode (n : ℕ) {k τ : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (range : τ∈Ico 0 (4*K k)) :
    let J := core k hk.1 hk.2
    let e := (-1:ℝ)^(n+1)
    0 < e*J.c τ →
    (maxwellInitial n (k,τ)).2.1 =
      toIcoMod (mul_pos (by norm_num : (0:ℝ)<4) J.K_pos) 0 (cuspInitialLift n k (e*J.s τ)) := by
  intro J e side
  let x := e*J.s τ
  let a := firstIntegral k (arcsin x)
  let m := a+2*((n:ℝ)+1)*J.K
  let hP : 0<4*J.K := mul_pos (by norm_num) J.K_pos
  let v := toIcoMod hP 0 m
  have ee : e^2=1 := by dsimp [e]; rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have circ := J.sc τ
  have xs : x^2=(J.s τ)^2 := by dsimp [x]; rw [mul_pow,ee,one_mul]
  have dom : -1≤x ∧ x≤1 := by constructor <;> nlinarith [sq_nonneg (J.c τ)]
  have sa : J.s a=x := by
    change sin (amplitude k _ _ (firstIntegral k (arcsin x)))=x
    rw [amplitude_integral,sin_arcsin dom.1 dom.2]
  have ca : 0≤J.c a := by
    change 0≤cos (amplitude k _ _ (firstIntegral k (arcsin x)))
    rw [amplitude_integral]; exact cos_nonneg_of_mem_Icc ⟨neg_pi_div_two_le_arcsin _,arcsin_le_pi_div_two _⟩
  have cca : J.c a=e*J.c τ := by
    have sc := J.sc a
    rw [sa] at sc
    apply (sq_eq_sq₀ ca side.le).mp
    rw [mul_pow,ee,one_mul]; linarith
  have sm : J.s m=J.s τ := by
    have h := J.s_shift_n (n+1) a
    push_cast at h
    change J.s m=e*J.s a at h
    rw [h,sa]; dsimp [x]; linear_combination J.s τ*ee
  have cm : J.c m=J.c τ := by
    have h := J.c_shift_n (n+1) a
    push_cast at h
    change J.c m=e*J.c a at h
    rw [h,cca]; linear_combination J.c τ*ee
  have periodicS : Function.Periodic J.s (4*J.K) := by
    intro b; convert J.s_shift_n 2 b using 1 <;> norm_num
  have periodicC : Function.Periodic J.c (4*J.K) := by
    intro b; convert J.c_shift_n 2 b using 1 <;> norm_num
  let j := toIcoDiv hP 0 m
  have mv : m-j • (4*J.K)=v := self_sub_toIcoDiv_zsmul hP 0 m
  have eq : v=τ := by
    apply (signed_phase hk (s:=k*J.s τ) (c:=k*J.c τ) (by linear_combination k^2*circ)).unique _ ⟨range,rfl,rfl⟩
    refine ⟨toIcoMod_mem_Ico' hP m,?_,?_⟩
    · change k*J.s v=k*J.s τ
      rw [←mv,periodicS.sub_zsmul_eq,sm]
    · change k*J.c v=k*J.c τ
      rw [←mv,periodicC.sub_zsmul_eq,cm]
  let p := J.toJacobiFull.toJacobiPeriodic.pM n
  simp only [maxwellInitial,dif_pos hk,cuspInitialLift,maxwellAmplitude,integral_amplitude]
  change toIcoMod hP 0 (τ-p)=toIcoMod hP 0 (m-p)
  rw [← eq,← mv,show m-j • (4*J.K)-p=m-p-j • (4*J.K) by ring,toIcoMod_sub_zsmul]

/-- Every off-seam physical source in the period converges in all three
canonical coordinates to the long seam source as the radius approaches its cusp. -/
theorem cusp_physical_source_limit (n : ℕ) {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    let κ := maxwellTransition n α
    let u := Seam.quarterPhase (sin α) κ
    ∀ U ∈ nhds (κ,u,cuspClock n κ), ∀ᶠ R in nhds (maxwellTransitionRadius n α),
      0<R → ∀ z ∈ offRayCell n α R, z∈U := by
  intro κ u U hU
  obtain ⟨hk,w⟩ := maxwell_transition_spec n ha
  change κ∈Ioo (0:ℝ) 1 at hk
  let L := fun v : ℝ×ℝ => cuspInitialLift n v.1 v.2
  have at0 : L (κ,0)=u := cusp_initial_lift_at_threshold n ha
  have cont : ContinuousAt L (κ,0) := cusp_initial_lift_continuous n hk
  have sa := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have sk := (sq_lt_sq₀ sa.le hk.1.le).mp (maxwell_threshold_radius n ha hk w).1
  have quart := (Seam.quarter_spec hk sa sk.le).1
  change u∈Ioc 0 (K κ) at quart
  have cK : ContinuousAt (fun v : ℝ×ℝ => 4*K v.1) (κ,0) := by
    apply continuousAt_const.mul
    exact ContinuousAt.comp (g:=fun v : ℝ×ℝ => firstIntegral v.1 v.2)
      (firstIntegral_joint_continuousAt κ (π/2) hk.1 hk.2) (f:=fun v : ℝ×ℝ => (v.1,π/2))
      (continuous_fst.continuousAt.prodMk continuousAt_const)
  have inside : ∀ᶠ v in nhds (κ,(0:ℝ)), 0<L v ∧ L v<4*K v.1 :=
    (continuousAt_const.eventually_lt cont (at0 ▸ quart.1)).and
      (cont.eventually_lt cK (by change L (κ,0)<4*K κ; rw [at0]; linarith [quart.1,quart.2]))
  have ctr : ContinuousAt (fun v : ℝ×ℝ => (v.1,L v,cuspClock n v.1)) (κ,0) :=
    continuous_fst.continuousAt.prodMk (cont.prodMk ((cusp_clock_continuous n hk).comp
      (g:=cuspClock n) (x:=(κ,(0:ℝ))) continuous_fst.continuousAt))
  have inU : ∀ᶠ v in nhds (κ,(0:ℝ)), (v.1,L v,cuspClock n v.1)∈U :=
    ctr (by simpa only [at0] using hU)
  obtain ⟨δ,pos,ball⟩ := Metric.mem_nhds_iff.mp (inside.and inU)
  let ε := min δ 1
  have ep : 0<ε := lt_min pos one_pos
  have hd := cusp_observable_limit n ha (f:=id) continuousAt_id (Metric.ball_mem_nhds κ pos)
  filter_upwards [hd,cusp_midpoint_circle_limit n ha ep] with R mod phase
  rintro hr _ ⟨⟨k,τ⟩,h,rfl⟩
  let J := core k h.choose.1 h.choose.2
  let e := (-1:ℝ)^(n+1)
  have ee : e^2=1 := by dsimp [e]; rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have q := phase hr k τ h
  rw [cusp_midpoint_parity n ha] at q
  change (J.c τ-e)^2+(J.s τ)^2<ε^2 at q
  have e1 : ε^2≤1 := by nlinarith [sq_le_sq₀ ep.le zero_le_one |>.mpr (min_le_right δ 1)]
  have side : 0<e*J.c τ := by nlinarith [sq_nonneg (J.c τ),sq_nonneg (J.s τ)]
  have small : |e*J.s τ|<δ := by
    have es : (e*J.s τ)^2=(J.s τ)^2 := by rw [mul_pow,ee,one_mul]
    exact (abs_lt.mpr (by constructor <;> nlinarith [sq_nonneg (J.c τ-e),
      (sq_le_sq₀ ep.le pos.le).mpr (min_le_left δ 1)]))
  have mem : (k,e*J.s τ)∈Metric.ball (κ,(0:ℝ)) δ := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨mod hr (k,τ) h,by simpa only [Real.dist_eq,sub_zero] using small⟩
  obtain ⟨⟨lo,hi⟩,yes⟩ := ball mem
  have heading := ((maxwell_source_iff n ha hr h.choose).mp h).1
  have dec := cusp_initial_lift_decode n h.choose heading.1 side
  rw [(toIcoMod_eq_self _).mpr (by exact ⟨lo.le,by change L (k,e*J.s τ)<0+4*K k; rwa [zero_add]⟩)] at dec
  have domain : k∈Ioo (0:ℝ) 1 := h.choose
  have m : (maxwellInitial n (k,τ)).1=k := by simp only [maxwellInitial,dif_pos domain]
  have t : (maxwellInitial n (k,τ)).2.2=cuspClock n k := by
    rw [cusp_clock_eq n h.choose]; simp only [maxwellInitial,dif_pos domain]; rfl
  change (k,cuspInitialLift n k (e*J.s τ),cuspClock n k)∈U at yes
  exact (show maxwellInitial n (k,τ)=(k,cuspInitialLift n k (e*J.s τ),cuspClock n k) from
    Prod.ext m (Prod.ext dec t)) ▸ yes

end JacobiConcrete
