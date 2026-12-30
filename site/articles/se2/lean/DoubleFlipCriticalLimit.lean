import SE2Conjugate.DoubleFlipCriticalCircle

noncomputable section
namespace DoubleFlip
open JacobiConcrete Real Set Filter
open scoped Topology

theorem physical_critical_continuity {z : ConePoint} (hm : z.2.1∈Ioo (0:ℝ) 1) :
    ContinuousAt physicalCritical z ∧ ContinuousAt coneResidual z ∧
    ContinuousAt coneLength z ∧ 0<coneLength z := by
  let k := sqrt z.2.1
  have hk : k∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr hm.1,by simpa [k] using sqrt_lt_sqrt hm.1.le hm.2⟩
  have sc : ContinuousAt (fun w : ConePoint => sqrt w.2.1) z := by fun_prop
  have ec : ContinuousAt (fun w : ConePoint => Floquet.E (sqrt w.2.1)) z :=
    (hasDerivAt_completeSecond k hk.1 hk.2).continuousAt.comp (f := fun w : ConePoint => sqrt w.2.1) sc
  have lc : ContinuousAt coneLength z := (Floquet.length_derivative hk).1.continuousAt.comp (f := fun w : ConePoint => sqrt w.2.1) sc
  have gap : Floquet.E k<K k := by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K
  have lp : 0<coneLength z := mul_pos (by norm_num) (sub_pos.mpr gap)
  have bc : ContinuousAt coneBeta z := (ec.const_mul 4).div lc lp.ne'
  have integrals (A : ConePoint → ℝ) (ac : ContinuousAt A z) :
      ContinuousAt (fun w => firstIntegral (sqrt w.2.1) (A w)) z ∧
      ContinuousAt (fun w => secondIntegral (sqrt w.2.1) (A w)) z :=
    ⟨(firstIntegral_joint_continuousAt k (A z) hk.1 hk.2).comp (f := fun w : ConePoint => (sqrt w.2.1,A w)) (sc.prodMk ac),
     secondIntegral_joint_continuous.continuousAt.comp (f := fun w : ConePoint => (sqrt w.2.1,A w)) (sc.prodMk ac)⟩
  obtain ⟨f₀,e₀⟩ := integrals lowerAngle (by unfold lowerAngle; fun_prop)
  obtain ⟨f₁,e₁⟩ := integrals upperAngle (by unfold upperAngle; fun_prop)
  have de : ContinuousAt coneDeltaE z := e₁.sub e₀
  have q : ContinuousAt coneResidual z := (f₁.sub f₀).sub de
  have uc : ContinuousAt coneOffset z := de.sub (bc.mul q)
  exact ⟨critical_coefficients_continuousAt (m := fun w : ConePoint => w.2.1) (κ := fun w => w.2.2)
    (continuousAt_fst.comp continuousAt_snd) (continuousAt_snd.comp continuousAt_snd) bc uc continuousAt_fst,q,lc,lp⟩

private theorem compact_limit {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    {P : Set X} (compact : IsCompact P) (f : ℝ×X → E)
    (cont : ∀ p∈P, ContinuousAt f (0,p)) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ p∈P, ‖f (t,p)-f (0,p)‖<ε := by
  apply compact.eventually_forall_of_forall_eventually
  intro p hp
  have c := cont p hp
  have cc : ContinuousAt (fun w : ℝ×X => ‖f w-f (0,w.2)‖) (0,p) :=
    (c.sub (c.comp (f:=fun w : ℝ×X => ((0:ℝ),w.2)) (continuousAt_const.prodMk continuousAt_snd))).norm
  exact cc.eventually_lt (g:=fun _ => ε) continuousAt_const (by simpa using he)

/-- All three physical coefficients converge uniformly on compact parameter
sets to the displayed limiting quadratic. No simplicity hypothesis is used. -/
theorem uniform_critical_coefficients (P : Set (ℝ×ℝ)) (compact : IsCompact P)
    (dom : ∀ p∈P, p.1∈Ioo (0:ℝ) 1) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ p∈P,
      ‖physicalCritical (t,p)-![4*(1-p.1),2*sqrt (1-p.1)*p.2*(coneBeta (0,p)-1),
        coneBeta (0,p)*(1-p.2^2)]‖<ε := by
  have h := compact_limit compact physicalCritical
    (fun p hp => (physical_critical_continuity (z:=(0,p)) (dom p hp)).1) he
  filter_upwards [h] with t small
  intro p hp
  have h0 := critical_coefficients_at_zero (dom p hp).2.le p.2 (coneBeta (0,p)) (coneOffset (0,p))
  change physicalCritical (0,p)=_ at h0
  rw [←h0]
  exact small p hp

end DoubleFlip
