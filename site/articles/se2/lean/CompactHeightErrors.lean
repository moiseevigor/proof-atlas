import SE2Conjugate.CompactTargetErrors

noncomputable section
namespace JacobiConcrete.FirstCaustic
open Real Set
open scoped Topology

private abbrev Params := ℝ×ℝ×ℝ
private def chart (x : Params) : Params := (x.1,x.2.1-x.2.2,x.2.1+x.2.2)
private theorem chart_analytic (x : Params) : AnalyticAt ℝ chart x := by
  have p : AnalyticAt ℝ (fun t : Params => t.2.1) x := analyticAt_fst.comp analyticAt_snd
  have q : AnalyticAt ℝ (fun t : Params => t.2.2) x := analyticAt_snd.comp analyticAt_snd
  exact analyticAt_fst.prod ((p.sub q).prod (p.add q))

private theorem admissible {μ η : ℝ} (hm : μ∈Ioo 0 π) (he : η∈Ioo 0 (π/2)) :
    0<cos (μ-η)-cos (μ+η) ∧ 0<sin ((μ+η)-(μ-η)) := by
  have sm := sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have se := sin_pos_of_pos_of_lt_pi he.1 (by linarith [he.2,pi_pos])
  constructor
  · rw [cos_sub,cos_add];linarith [mul_pos sm se]
  · rw [show μ+η-(μ-η)=2*η by ring];exact sin_pos_of_pos_of_lt_pi (by linarith [he.1]) (by linarith [he.2])

def innerCriticalHeight (x : Params) :=
  (innerTargetFormula x-normalizedArc x.1 x.2.1 x.2.2)/normalizedLength x.1
def outerCriticalHeight (x : Params) :=
  (outerTargetFormula x-x.1*normalizedArc x.1 x.2.1 x.2.2)/normalizedLength x.1

theorem joint_critical_heights {p q : ℝ} (sep : 0<cos p-cos q) (arc : 0<sin (q-p)) :
    AnalyticAt ℝ innerCriticalHeight (0,p,q) ∧
    (cos p*cos q<0 → AnalyticAt ℝ outerCriticalHeight (0,p,q)) := by
  let w : Params := (0,p,q)
  have J := normalized_arc_analytic (w:=w) (by norm_num [w])
  have L : AnalyticAt ℝ (fun x : Params => normalizedLength x.1) w :=
    (normalized_length_analytic (m:=w.1) (by norm_num [w])).comp analyticAt_fst
  have nz : normalizedLength w.1≠0 := normalized_length_at_zero.symm ▸ pi_ne_zero
  have targets := joint_critical_targets sep arc
  exact ⟨(targets.1.sub J).div L nz, fun h =>
    ((targets.2 h).sub (analyticAt_fst.mul J)).div L nz⟩

/-- Uniform height of the actual inner stationary level, in bisector coordinates. -/
theorem compact_inner_height_expansion {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (adm : ∀ y∈P, y.1∈Ioo 0 π ∧ y.2∈Ioo 0 (π/2)) :
    ∃ C : ℝ, ∀ᶠ m : ℝ in 𝓝 0, ∀ y∈P,
      let p := y.1-y.2
      let q := y.1+y.2
      |fixedTargetLevel p q m (innerTargetFormula (m,p,q)) 0-(tan y.2-y.2)/π| ≤ C*|m| := by
  have h y (hy : y∈P) := admissible (adm y hy).1 (adm y hy).2
  obtain ⟨C,H⟩ := compact_modulus_error (F:=innerCriticalHeight ∘ chart) hc fun y hy =>
    ((joint_critical_heights (h y hy).1 (h y hy).2).1.comp (f:=chart) (chart_analytic (0,y))).contDiffAt
  obtain ⟨B,hB⟩ := compact_inner_target_expansion hc adm
  refine ⟨C,H.mono ?_⟩
  intro m hm y hy
  let p := y.1-y.2
  let q := y.1+y.2
  have zero := hB.self_of_nhds y hy
  have val : innerTargetFormula (0,p,q)=criticalScale y.1 y.2 := by
    simpa [abs_nonpos_iff,sub_eq_zero,p,q] using zero
  have area : normalizedArc 0 p q=y.2-cos (2*y.1)*sin y.2*cos y.2 := by
    simp only [normalizedArc,zero_mul,sub_zero,sqrt_one,div_one,p,q]
    rw [integral_sin_sq,sin_add,cos_add,sin_sub,cos_sub,cos_two_mul]
    linear_combination sin y.2*cos y.2*(sin_sq_add_cos_sq y.1)
  have ce := cos_pos_of_mem_Ioo (x:=y.2) ⟨by linarith [(adm y hy).2.1,pi_pos],(adm y hy).2.2⟩
  have lim : innerCriticalHeight (0,p,q)=(tan y.2-y.2)/π := by
    change (innerTargetFormula (0,p,q)-normalizedArc 0 p q)/normalizedLength 0=_
    rw [val,area,normalized_length_at_zero]
    unfold criticalScale;rw [tan_eq_sin_div_cos];field_simp [ce.ne',pi_ne_zero];ring
  have bound := hm y hy
  change |innerCriticalHeight (m,p,q)-innerCriticalHeight (0,p,q)|≤_ at bound
  rw [lim] at bound
  change |fixedTargetLevel p q m _ 0-_|≤_
  rw [fixed_target_center (h y hy).1.ne']
  exact bound

/-- Uniform height of the outer stationary level after multiplication by m. -/
theorem compact_outer_height_expansion {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (adm : ∀ y∈P, (y.1∈Ioo 0 π ∧ y.2∈Ioo 0 (π/2)) ∧ cos (y.1-y.2)*cos (y.1+y.2)<0) :
    ∃ C : ℝ, ∀ᶠ m : ℝ in 𝓝 0, 0<m → ∀ y∈P,
      let p := y.1-y.2
      let q := y.1+y.2
      |m*fixedTargetLevel p q m (outerTargetFormula (m,p,q)/m) 0-outerScale p q/π| ≤ C*|m| := by
  have h y (hy : y∈P) := admissible (adm y hy).1.1 (adm y hy).1.2
  obtain ⟨C,H⟩ := compact_modulus_error (F:=outerCriticalHeight ∘ chart) hc fun y hy =>
    (((joint_critical_heights (h y hy).1 (h y hy).2).2 (adm y hy).2).comp (f:=chart) (chart_analytic (0,y))).contDiffAt
  refine ⟨C,H.mono ?_⟩
  intro m hm hp y hy
  let p := y.1-y.2
  let q := y.1+y.2
  have val : outerTargetFormula (0,p,q)=outerScale p q :=
    (analytic_outer_target (h y hy).1 (adm y hy).2 (h y hy).2).2.1
  have bound := hm y hy
  change |outerCriticalHeight (m,p,q)-outerCriticalHeight (0,p,q)|≤_ at bound
  have lim : outerCriticalHeight (0,p,q)=outerScale p q/π := by
    change (outerTargetFormula (0,p,q)-0*_)/normalizedLength 0=_
    rw [zero_mul,sub_zero,val,normalized_length_at_zero]
  rw [lim] at bound
  change |m*fixedTargetLevel p q m _ 0-_|≤_
  rw [fixed_target_center (h y hy).1.ne',←mul_div_assoc,mul_sub,mul_div_cancel₀ _ hp.ne']
  exact bound

end JacobiConcrete.FirstCaustic
