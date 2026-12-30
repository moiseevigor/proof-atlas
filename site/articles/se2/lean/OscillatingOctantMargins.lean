import SE2Conjugate.OscillatingOctant

noncomputable section
namespace JacobiConcrete.Winding
open Real Set AmplitudeChart

/-- Uniform quadratic bounds for both numerators in the amplitude chart. -/
theorem oscillating_numerator_bounds {k b A B : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (kb : k<b) (b1 : b<1) (a0 : 0≤A) (aB : A≤B) :
    let q := firstIntegral k A-secondIntegral k A
    let h := sqrt (1-b^2)
    0≤q ∧ q≤k^2*(B/h) ∧ |k^2*cos A*sin A+speed k A*q|≤k^2*(1+B/h) := by
  intro q h
  have hp : 0<h := sqrt_pos.mpr (by nlinarith [hk.1])
  let f := fun t => k^2*sin t^2/speed k t
  have C : Continuous f := Continuous.div (by fun_prop) (speed_continuous k)
    (fun t => (speed_pos k hk.1 hk.2 t).ne')
  have eq : q=∫ t in (0:ℝ)..A, f t := by
    simpa [q,arcDisplacement,f,firstIntegral_zero,secondIntegral_zero] using arc_density hk 0 A
  have nn : 0≤q := by
    rw [eq]
    exact intervalIntegral.integral_nonneg a0 (fun t _ => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (speed_pos k hk.1 hk.2 t).le)
  have bound := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) a0 (C.intervalIntegrable _ _)
    (g:=fun _ => k^2/h) intervalIntegrable_const (fun t _ => div_le_div₀ (sq_nonneg k)
      (by simpa using mul_le_mul_of_nonneg_left (sin_sq_le_one t) (sq_nonneg k)) hp (speed_lower k b t hk.1 kb b1))
  rw [←eq,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at bound
  have upper : q≤k^2*(B/h) := by
    calc q ≤ A*(k^2/h) := bound
         _ ≤ B*(k^2/h) := mul_le_mul_of_nonneg_right aB (div_nonneg (sq_nonneg _) hp.le)
         _ = _ := by ring
  have speed1 : speed k A≤1 := by
    have H := speed_sq k A hk.1 hk.2
    nlinarith [sq_nonneg (k*sin A)]
  have trig (x : ℝ) : |cos x|≤1 ∧ |sin x|≤1 :=
    ⟨abs_le.mpr ⟨neg_one_le_cos x,cos_le_one x⟩,abs_le.mpr ⟨neg_one_le_sin x,sin_le_one x⟩⟩
  refine ⟨nn,upper,(abs_add_le ..).trans ?_⟩
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg k),abs_of_pos (speed_pos k hk.1 hk.2 A),abs_of_nonneg nn]
  have first := mul_le_mul (mul_le_mul_of_nonneg_left (trig A).1 (sq_nonneg k)) (trig A).2
    (abs_nonneg _) (by positivity)
  have second := mul_le_mul_of_nonneg_right speed1 nn
  nlinarith only [first,second,upper]

/-- Product bounds retain the midpoint factors that vanish on the axes. -/
theorem oscillating_octant_product_bounds {k b ρ η σ r : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (kb : k<b) (b1 : b<1) (hs : σ^2=1) (n : ℕ) (hn : 0<n)
    (off : |ρ|≤r) (edge : r<π/2) :
    let A := n*π+ρ
    let z : V3 := ![A,η,k]
    let X := oscillatingAmplitudeChart σ z
    let C := (1+(n*π+r)/sqrt (1-b^2))/cos r
    0<C ∧ |X 0|≤C*k*|cos η| ∧ |X 1|≤C*k*|sin η| := by
  intro A z X C
  let h := sqrt (1-b^2)
  let B := n*π+r
  have hp : 0<h := sqrt_pos.mpr (by nlinarith [hk.1])
  have R := (abs_nonneg ρ).trans off
  have cp : 0<cos r := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],edge⟩
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have a0 : 0≤A := by dsimp [A];nlinarith [(abs_le.mp off).1,mul_le_mul_of_nonneg_right one pi_pos.le,pi_pos]
  have aB : A≤B := add_le_add_right ((le_abs_self ρ).trans off) _
  have Bp := a0.trans aB
  have q := oscillating_numerator_bounds hk kb b1 a0 aB
  let Q := firstIntegral k A-secondIntegral k A
  let F := k^2*cos A*sin A+speed k A*Q
  change 0≤Q ∧ Q≤k^2*(B/h) ∧ |F|≤k^2*(1+B/h) at q
  have coef : 0<1+B/h := by positivity
  have ca : cos r≤|cos A| := by
    have H := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ρ) (by linarith [pi_pos] : r≤π) off
    have eq : cos |ρ|=cos ρ := by rcases le_total 0 ρ with h|h <;> simp [abs_of_nonneg,abs_of_nonpos,h]
    rw [eq] at H
    dsimp [A];rw [add_comm,cos_add_nat_mul_pi,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact H.trans (le_abs_self _)
  have quot (N : ℝ) (H : |N|≤k^2*(1+B/h)) : |N|/(k*|cos A|) ≤ C*k := by
    apply (div_le_iff₀ (mul_pos hk.1 (cp.trans_le ca))).mpr
    calc |N| ≤ k^2*(1+B/h) := H
         _ = C*k*(k*cos r) := by change _=(1+B/h)/cos r*k*(k*cos r);field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ca hk.1.le)
           (mul_nonneg (div_nonneg coef.le cp.le) hk.1.le)
  have sg : |σ|=1 := by rcases sq_eq_one_iff.mp hs with H|H <;> simp [H]
  refine ⟨div_pos coef cp,?_,?_⟩
  · change |Q/k*(cos η/cos A)|≤_
    rw [abs_mul,abs_div,abs_div,abs_of_pos hk.1]
    have H : |Q|≤k^2*(1+B/h) := by rw [abs_of_nonneg q.1];nlinarith only [q.2.1,sq_nonneg k]
    calc _ = |Q|/(k*|cos A|)*|cos η| := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (quot Q H) (abs_nonneg _)
  · change |-σ*F/(k*cos A)*sin η|≤_
    rw [abs_mul,abs_div,abs_mul,abs_mul,abs_neg,sg,one_mul,abs_of_pos hk.1]
    exact mul_le_mul_of_nonneg_right (quot F q.2.2) (abs_nonneg _)

/-- One positive constant, independent of the source and rotation sign,
bounds the modulus and both midpoint factors away from zero. -/
theorem oscillating_octant_source_margins {b m M : ℝ} (hb : b∈Ioo (0:ℝ) 1)
    (hm : 0<m) (hM : m≤M) (n : ℕ) (hn : 0<n) :
    ∃ ε>0, ∀ {U V W σ k τ p : ℝ} (hk : k∈Ioo (0:ℝ) 1), k<b → σ^2=1 →
      0<p → |p-2*n*K k|<K k →
      oscillatingChart (core k hk.1 hk.2) σ (τ-p) p=(U,V,W) →
      m≤|U| → m≤|V| → m≤|W| → |W|≤M →
      let J := core k hk.1 hk.2
      ε≤k ∧ ε≤|J.c τ| ∧ ε≤|J.s τ| := by
  let r := arctan (M/sqrt (1-b^2))
  let C := (1+(n*π+r)/sqrt (1-b^2))/cos r
  have hp : 0<sqrt (1-b^2) := sqrt_pos.mpr (by nlinarith [hb.1,hb.2])
  have rp : 0<r := arctan_pos.mpr (div_pos (hm.trans_le hM) hp)
  have r1 : r<π/2 := arctan_lt_pi_div_two _
  have cp : 0<C := by
    have pos := cos_pos_of_mem_Ioo (show r∈Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],r1⟩)
    dsimp only [C];positivity
  refine ⟨m/C,div_pos hm cp,?_⟩
  intro U V W σ k τ p hk kb sig pp band target um vm wm wM J
  let a := amplitude k hk.1 hk.2 (p-2*n*K k)
  let η := amplitude k hk.1 hk.2 τ
  let z : V3 := ![n*π+a,η,k]
  have off : |a|≤r := (oscillating_octant_offset_bounds hk sig n pp band target kb hb.2 hm wm wM).2.2.1
  have prod := oscillating_octant_product_bounds (η:=η) hk kb hb.2 sig n hn off r1
  have amp : amplitude k hk.1 hk.2 p=n*π+a := by
    rw [add_comm];convert amplitude_half_turns hk (p-2*n*K k) n using 2;ring
  have half : first 0 z=p := by change firstIntegral k (n*π+a)=_;rw [←amp,integral_amplitude]
  have mid : first 1 z=τ := integral_amplitude ..
  have hit := oscillating_amplitude_endpoint σ z hk
  dsimp only at hit
  rw [half,mid] at hit
  have coords := target.symm.trans hit
  have ueq : oscillatingAmplitudeChart σ z 0=U := (congrArg Prod.fst coords).symm
  have veq : oscillatingAmplitudeChart σ z 1=V := (congrArg (fun y : ℝ×ℝ×ℝ => y.2.1) coords).symm
  obtain ⟨_,u,v⟩ := prod
  change |oscillatingAmplitudeChart σ z 0|≤C*k*|cos η| at u
  change |oscillatingAmplitudeChart σ z 1|≤C*k*|sin η| at v
  rw [ueq] at u;rw [veq] at v
  have cu := abs_le.mpr ⟨neg_one_le_cos η,cos_le_one η⟩
  have cut := mul_le_mul_of_nonneg_left cu (mul_pos cp hk.1).le
  have bound (y : ℝ) (hy : m≤C*k*|y|) : m/C≤|y| := by
    apply (div_le_iff₀ cp).mpr
    calc m ≤ C*k*|y| := hy
         _ ≤ C*1*|y| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk.2.le cp.le) (abs_nonneg _)
         _ = _ := by ring
  exact ⟨(div_le_iff₀ cp).mpr (by nlinarith only [um,u,cut]),bound _ (um.trans u),bound _ (vm.trans v)⟩

/-- A common upper cutoff works for every cell and every source with
bounded spatial target coordinates and nonzero U. -/
theorem oscillating_octant_uniform_cap {M : ℝ} (hM : 0≤M) :
    ∃ b∈Ioo (0:ℝ) 1, ∀ {U V W σ k τ p : ℝ} (hk : k∈Ioo (0:ℝ) 1) (n : ℕ),
      0<n → σ^2=1 → |p-2*n*K k|<K k →
      oscillatingChart (core k hk.1 hk.2) σ (τ-p) p=(U,V,W) →
      U≠0 → |U|≤M → |V|≤M → k<b := by
  let Q := max 2 (sqrt (M^2+4*M^2))+1
  obtain ⟨b,hb,atb⟩ := HalfTurn.radius_bijection.surjOn (show Q∈Ioi 0 from by
    dsimp [Q];apply lt_of_lt_of_le (by norm_num : (0:ℝ)<2+1);exact add_le_add_left (le_max_left ..) _)
  refine ⟨b,hb,?_⟩
  intro U V W σ k τ p hk n hn sig band hit un uM vM
  cases n with
  | zero => omega
  | succ j =>
    let J := full k hk.1 hk.2
    have low : (2*(j:ℝ)+1)*J.K≤p := by
      have l := (abs_lt.mp band).1
      push_cast at l
      change (2*(j:ℝ)+1)*K k≤p
      linarith
    unfold oscillatingChart at hit
    simp only [sub_add_cancel,Prod.mk.injEq] at hit
    obtain ⟨u,v,_⟩ := hit
    change J.toJacobiData.q p*J.c τ/(k*J.c p)=U at u
    change -σ*J.oscillatingF2 p*J.s τ/(k*J.c p)=V at v
    have cn : J.c p≠0 := by intro H;rw [H,mul_zero,div_zero] at u;exact un u.symm
    let η := amplitude k hk.1 hk.2 τ
    have bound := J.oscillating_cell_drift_bound j (η:=η) low sig cn
      ((div_eq_iff (mul_ne_zero hk.1.ne' cn)).mp u).symm ((div_eq_iff (mul_ne_zero hk.1.ne' cn)).mp v).symm
    change (2*(j:ℝ)+1)*(J.K-J.E)/k ≤ _ at bound
    have base : HalfTurn.H k≤max 2 (sqrt (U^2+4*V^2)) := by
      apply le_trans _ bound
      have e : J.E=HalfTurn.E k := full_E ..
      have a : J.K=K k := full_K ..
      rw [HalfTurn.H,←e,←a]
      apply div_le_div_of_nonneg_right _ hk.1.le
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sub_nonneg.mpr J.E_lt_K.le)]
    have su := (sq_le_sq₀ (abs_nonneg U) hM).mpr uM
    have sv := (sq_le_sq₀ (abs_nonneg V) hM).mpr vM
    rw [sq_abs] at su sv
    apply (HalfTurn.radius_strictMono.lt_iff_lt hk hb).mp
    rw [atb]
    exact lt_of_le_of_lt (base.trans (max_le_max_left 2 (sqrt_le_sqrt (by linarith : U^2+4*V^2≤M^2+4*M^2))))
      (by dsimp only [Q];linarith)

/-- All bounds apply simultaneously to a whole target rectangle in an
open octant. The offset and midpoint avoid their boundary angles. -/
theorem oscillating_octant_uniform_margins {m M : ℝ} (hm : 0<m) (hM : m≤M) (n : ℕ) (hn : 0<n) :
    ∃ ε>0, ∃ b<1, ∃ r<π/2, ∀ {U V W σ k τ p : ℝ} (hk : k∈Ioo (0:ℝ) 1), σ^2=1 →
      0<p → |p-2*n*K k|<K k →
      oscillatingChart (core k hk.1 hk.2) σ (τ-p) p=(U,V,W) →
      |U|∈Icc m M → |V|∈Icc m M → |W|∈Icc m M →
      let J := core k hk.1 hk.2
      k∈Icc ε b ∧ |amplitude k hk.1 hk.2 (p-2*n*K k)|∈Icc (arctan m) r ∧
        ε≤|J.c τ| ∧ ε≤|J.s τ| := by
  obtain ⟨b,hb,cap⟩ := oscillating_octant_uniform_cap (hm.le.trans hM)
  obtain ⟨ε,ep,bounds⟩ := oscillating_octant_source_margins hb hm hM n hn
  refine ⟨ε,ep,b,hb.2,_,arctan_lt_pi_div_two (M/sqrt (1-b^2)),?_⟩
  intro U V W σ k τ p hk sig pp band target um vm wm J
  have kb := cap hk n hn sig band target (abs_pos.mp (hm.trans_le um.1)) um.2 vm.2
  have H := bounds hk kb sig pp band target um.1 vm.1 wm.1 wm.2
  have off := oscillating_octant_offset_bounds hk sig n pp band target kb hb.2 hm wm.1 wm.2
  exact ⟨⟨H.1,kb.le⟩,⟨off.2.1,off.2.2.1⟩,H.2⟩

end JacobiConcrete.Winding
