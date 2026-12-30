import SE2Conjugate.ScalarInverse
import SE2Conjugate.DisplacementBounds
import Mathlib.Analysis.Analytic.IsolatedZeros
noncomputable section
namespace JacobiConcrete
open Set Real

theorem half_heading_modulus (J : JacobiFull) (ψ t : ℝ) :
    |sin (J.endpointTheta ψ t/2)|≤J.k := by
  have ang (p) : |J.rotationAngle p|≤arcsin J.k := by
    have u : |J.s p|≤1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [J.sc p,sq_nonneg (J.c p)])
    have b : |J.k*J.s p|≤J.k := by rw [abs_mul,abs_of_pos J.k_pos]; simpa using mul_le_mul_of_nonneg_left u J.k_pos.le
    obtain ⟨hl,hr⟩ := abs_le.mp b
    exact abs_le.mpr ⟨by simpa [JacobiFull.rotationAngle] using arcsin_le_arcsin hl,
      arcsin_le_arcsin hr⟩
  have h := abs_sub (J.rotationAngle ψ) (J.rotationAngle (J.terminalPhase ψ t))
  have b : |J.endpointTheta ψ t/2|≤arcsin J.k := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    unfold JacobiFull.endpointTheta; linarith [ang ψ,ang (J.terminalPhase ψ t)]
  have l := (abs_le.mp b).1
  have r := (abs_le.mp b).2
  have lo : -(π/2)≤J.endpointTheta ψ t/2 := by linarith [arcsin_le_pi_div_two J.k]
  have hi : J.endpointTheta ψ t/2≤π/2 := r.trans (arcsin_le_pi_div_two _)
  have eq := sin_arcsin (show -1≤J.k by linarith [J.k_pos]) J.k_lt_one.le
  apply abs_le.mpr
  constructor
  · have := sin_le_sin_of_le_of_le_pi_div_two (neg_le_neg (arcsin_le_pi_div_two _)) hi l
    simpa [sin_neg,eq] using this
  · simpa [eq] using sin_le_sin_of_le_of_le_pi_div_two lo (arcsin_le_pi_div_two _) r

theorem actual_period_strict {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (σ ψ t : ℝ) (hs : σ^2=1)
    (ht : 0≤t) (hθ : (full k hk.1 hk.2).endpointTheta ψ t≠0) :
    let J := core k hk.1 hk.2
    let s := |sin (J.toJacobiFull.endpointTheta ψ t/2)|
    (J.periodCount t:ℝ)<J.radius σ ψ t/Floquet.length s := by
  intro J s
  let F := J.toJacobiFull
  have sm := half_heading_modulus F ψ t
  change s≤k at sm
  have hθ' : F.endpointTheta ψ t≠0 := hθ
  have angle (u) : F.rotationAngle u∈Ioo (-(π/2)) (π/2) := by
    have hu := F.modulus_sine_mem u
    exact ⟨(neg_pi_div_two_lt_arcsin.mpr hu.1),(arcsin_lt_pi_div_two.mpr hu.2)⟩
  have a := angle ψ
  have b := angle (F.terminalPhase ψ t)
  have nz : 0<s := by
    apply abs_pos.mpr
    intro hz
    have he : F.endpointTheta ψ t/2=0 := by
      apply strictMonoOn_sin.injOn _ (show (0:ℝ)∈Icc (-(π/2)) (π/2) by constructor <;> linarith [pi_pos])
      · simpa using hz
      · unfold JacobiFull.endpointTheta; constructor <;> linarith [a.1,a.2,b.1,b.2]
    exact hθ' (by linarith)
  have sk : s∈Ioo (0:ℝ) 1 := ⟨nz,sm.trans_lt hk.2⟩
  have mono : StrictMonoOn Floquet.length (Ioo (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact fun u hu => (Floquet.length_derivative hu).1.continuousAt.continuousWithinAt
    · exact fun u hu => (Floquet.length_derivative (interior_subset hu)).2
  have lp : 0<Floquet.length s := by
    have e := (full s sk.1 sk.2).E_lt_K
    rw [full_E,full_K] at e
    exact mul_pos (by norm_num) (sub_pos.mpr e)
  have d : J.driftLength=Floquet.length k := by
    change 4*(K k-(full k hk.1 hk.2).E)=_
    rw [full_E]; rfl
  have strict := J.residual_pos_of_heading_ne_zero ψ t ht hθ'
  rw [d] at strict
  have upper : F.endpointW ψ t≤J.radius σ ψ t := by
    nlinarith [J.radius_sq σ ψ t hs, sq_nonneg (J.transverse ψ t),
      show 0≤J.radius σ ψ t from sqrt_nonneg _]
  apply (lt_div_iff₀ lp).mpr
  exact ((mul_le_mul_of_nonneg_left (mono.monotoneOn sk hk sm) (Nat.cast_nonneg _)).trans_lt strict).trans_le upper

/-- Project the planar trajectory onto its final displacement and apply the
mean value theorem. Its projected velocity is bounded by the final radius. -/
theorem rotating_radius_le_time (J : JacobiCore) (σ ψ t : ℝ) (hs : σ^2=1) (ht : 0<t) :
    J.radius σ ψ t≤t := by
  let F := J.toJacobiFull
  let X := F.endpointX σ ψ t
  let Y := F.endpointY σ ψ t
  let R := J.radius σ ψ t
  let f := fun u => X*F.endpointX σ ψ u+Y*F.endpointY σ ψ u
  let v := fun u => σ*F.s (F.terminalPhase ψ u)*(X*cos (F.endpointTheta ψ u)+Y*sin (F.endpointTheta ψ u))
  have der (u) : HasDerivAt f (v u) u := by
    apply (((F.hasDerivAt_endpointX σ ψ u).const_mul X).add ((F.hasDerivAt_endpointY σ ψ u).const_mul Y)).congr_deriv
    dsimp [v]; ring
  obtain ⟨c,_,vel⟩ := exists_hasDerivAt_eq_slope f v ht
    (fun u _ => (der u).continuousAt.continuousWithinAt) (fun u _ => der u)
  have f0 : f 0=0 := by dsimp [f]; rw [(F.endpoint_at_zero σ ψ).1,(F.endpoint_at_zero σ ψ).2.1]; ring
  have sq : R^2=X^2+Y^2 := sq_sqrt (by positivity)
  have ft : f t=R^2 := by change X*X+Y*Y=R^2; linarith only [sq]
  rw [ft,f0,sub_zero,sub_zero] at vel
  let a := F.endpointTheta ψ c
  have dot : |X*cos a+Y*sin a|≤R := by
    have q : (X*cos a+Y*sin a)^2+(X*sin a-Y*cos a)^2=R^2 := by
      rw [sq]; linear_combination (X^2+Y^2)*sin_sq_add_cos_sq a
    apply (sq_le_sq₀ (abs_nonneg _) (show 0≤R from sqrt_nonneg _)).mp
    rw [sq_abs]; linarith [sq_nonneg (X*sin a-Y*cos a)]
  have speed : |σ*F.s (F.terminalPhase ψ c)|≤1 := abs_le_one_iff_mul_self_le_one.mpr
    (by nlinarith [F.controls_unit σ (F.terminalPhase ψ c) hs,sq_nonneg (F.c (F.terminalPhase ψ c))])
  have bound : v c≤R := by
    apply (le_abs_self _).trans
    change |σ*F.s (F.terminalPhase ψ c)*(X*cos a+Y*sin a)|≤R
    rw [abs_mul]
    simpa using mul_le_mul speed dot (abs_nonneg _) zero_le_one
  rw [vel] at bound
  have := (div_le_iff₀ ht).mp bound
  by_contra! h
  change t<R at h
  nlinarith [mul_pos (ht.trans h) (sub_pos.mpr h)]

theorem zero_period_time_bounds {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (σ ψ t : ℝ)
    (hs : σ^2=1) (ht : 0<t) (hn : (core k hk.1 hk.2).periodCount t=0) :
    let J := core k hk.1 hk.2
    J.radius σ ψ t≤t ∧ t<J.radius σ ψ t+2*π := by
  intro J
  refine ⟨rotating_radius_le_time J σ ψ t hs ht,?_⟩
  let F := J.toJacobiFull
  have P : 0<J.physicalPeriod := mul_pos (by norm_num) (mul_pos J.k_pos J.K_pos)
  have h := Nat.lt_succ_floor (t/J.physicalPeriod)
  change t/J.physicalPeriod<((J.periodCount t+1:ℕ):ℝ) at h
  change J.periodCount t=0 at hn
  rw [hn] at h
  have less : t<J.physicalPeriod := by simpa using (div_lt_iff₀ P).mp h
  have limit : F.terminalPhase ψ t<ψ+4*J.K := by
    change ψ+t/k<ψ+4*J.K
    apply add_lt_add_right
    apply (div_lt_iff₀ hk.1).mpr
    change t<4*(k*J.K) at less; linarith
  have eps := J.eps_strictMono limit
  have per : J.eps (ψ+4*J.K)=J.eps ψ+4*J.E := by
    rw [show ψ+4*J.K=ψ+2*J.K+2*J.K by ring,J.eps_shift,J.eps_shift]; ring
  rw [per] at eps
  have E : J.E≤π/2 := by
    change (full k hk.1 hk.2).E≤_
    rw [full_E]; unfold secondIntegral
    calc
      _ ≤ ∫ _ in (0:ℝ)..π/2, (1:ℝ) := intervalIntegral.integral_mono_on (by positivity)
        ((speed_continuous k).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (fun u _ => speed_le_one k u)
      _ = _ := by simp
  have w : F.endpointW ψ t=t/k+J.eps ψ-J.eps (F.terminalPhase ψ t) := rfl
  have r : F.endpointW ψ t≤J.radius σ ψ t := by
    nlinarith [J.radius_sq σ ψ t hs,sq_nonneg (J.transverse ψ t),
      show 0≤J.radius σ ψ t from sqrt_nonneg _]
  have tk : t<t/k := (lt_div_iff₀ hk.1).mpr (by nlinarith [mul_pos ht (sub_pos.mpr hk.2)])
  linarith

theorem no_positive_period_below_drift {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (σ ψ t : ℝ) (hs : σ^2=1)
    (ht : 0≤t) (hθ : (full k hk.1 hk.2).endpointTheta ψ t≠0) :
    let J := core k hk.1 hk.2
    let L := Floquet.length |sin (J.toJacobiFull.endpointTheta ψ t/2)|
    J.radius σ ψ t≤L → J.periodCount t=0 := by
  intro J L hR
  have bound := actual_period_strict hk σ ψ t hs ht hθ
  change (J.periodCount t:ℝ)<J.radius σ ψ t/L at bound
  have lp : 0<L := by
    have nonneg : 0≤J.radius σ ψ t := sqrt_nonneg _
    by_contra! h
    linarith [div_nonpos_of_nonneg_of_nonpos nonneg h,Nat.cast_nonneg (α:=ℝ) (J.periodCount t)]
  have lt1 := bound.trans_le ((div_le_one lp).mpr hR)
  exact Nat.lt_one_iff.mp (by exact_mod_cast lt1)

theorem initial_vertical_bound {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (σ ψ t : ℝ)
    (hs : σ^2=1) (hn : sin ((full k hk.1 hk.2).endpointTheta ψ t/2)≠0) :
    |pendulumW k hk.1 hk.2 σ ψ 0| ≤ 2/|sin ((full k hk.1 hk.2).endpointTheta ψ t/2)| := by
  have sm := half_heading_modulus (full k hk.1 hk.2) ψ t
  have sig : |σ|=1 := by rcases sq_eq_one_iff.mp hs with h|h <;> simp [h]
  have dn0 : |dn k hk.1 hk.2 ψ|≤1 := by
    unfold dn
    rw [abs_of_pos (speed_pos k hk.1 hk.2 _)]
    exact speed_le_one k _
  calc
    _ ≤ 2/k := by
      simp only [pendulumW,zero_div,add_zero,abs_div,abs_mul,abs_of_pos hk.1,
        abs_of_pos (by norm_num : (0:ℝ)<2),sig,mul_one]
      apply div_le_div_of_nonneg_right _ hk.1.le
      linarith
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (abs_pos.mpr hn) sm

/-- On one open connected component, compactness of the superlevel rules out
a constant level function. The analytic identity theorem then gives finiteness. -/
theorem finite_analytic_level {U : Set ℝ} {N : ℝ → ℝ} {c : ℝ} (op : IsOpen U)
    (conn : IsPreconnected U) (an : AnalyticOnNhd ℝ N U)
    (compact : IsCompact {x∈U | c≤N x}) : {x∈U | N x=c}.Finite := by
  by_cases empty : U=∅
  · simp [empty]
  let S := {x∈U | c≤N x}
  have sub : S⊆U := fun _ hx => hx.1
  obtain flat|isolated := an.eqOn_or_eventually_ne_of_preconnected
    (g:=fun _ => c) analyticOnNhd_const conn
  · have eq : S=U := Subset.antisymm sub fun x hx => ⟨hx,(flat hx).ge⟩
    change IsCompact S at compact
    rw [eq] at compact
    have whole := (isClopen_iff.mp ⟨compact.isClosed,op⟩).resolve_left empty
    rw [whole] at compact
    exact (not_bddAbove_univ compact.bddAbove).elim
  · have ev := isolated.filter_mono (Filter.codiscreteWithin_mono sub)
    have fin := compact.finite_sdiff_of_mem_codiscreteWithin ev
    apply fin.subset
    rintro x ⟨hx,he⟩
    exact ⟨⟨hx,he.ge⟩,fun h => h he⟩

private theorem rolle_chain (n : ℕ) {S : Set ℝ} (conv : OrdConnected S) (f : ℝ → ℝ)
    (smooth : ∀ i<n, ContinuousOn (iteratedDeriv i f) S)
    (z : Fin (n+1) → ℝ) (inc : StrictMono z) (roots : ∀ i, z i∈S ∧ f (z i)=0) :
    ∃ c∈S, iteratedDeriv n f c=0 := by
  induction n generalizing f with
  | zero => exact ⟨z 0,(roots 0).1,by simpa using (roots 0).2⟩
  | succ n ih =>
    have gap (i : Fin (n+1)) : ∃ c∈Ioo (z i.castSucc) (z i.succ), deriv f c=0 := by
      apply exists_deriv_eq_zero (inc Fin.castSucc_lt_succ)
      · apply ContinuousOn.mono (show ContinuousOn f S by simpa using smooth 0 (by omega))
        exact conv.out (roots i.castSucc).1 (roots i.succ).1
      · rw [(roots i.castSucc).2,(roots i.succ).2]
    choose g hg zero using gap
    have mono : StrictMono g := by
      intro i j ij
      have le : i.succ≤j.castSucc := by exact_mod_cast (show i.val+1≤j.val from ij)
      exact (hg i).2.trans_le ((inc.monotone le).trans (hg j).1.le)
    rw [iteratedDeriv_succ']
    refine ih (deriv f) ?_ g mono ?_
    · intro i hi; rw [←iteratedDeriv_succ']; exact smooth (i+1) (by omega)
    · intro i
      exact ⟨conv.out (roots i.castSucc).1 (roots i.succ).1 ⟨(hg i).1.le,(hg i).2.le⟩,zero i⟩

/-- A nonzero jth derivative on an interval bounds the number of distinct
roots, without an assumption about the multiplicity of the roots. -/
theorem rolle_root_bound {S : Set ℝ} (conv : OrdConnected S) (f : ℝ → ℝ) (n : ℕ)
    (smooth : ∀ i<n, ContinuousOn (iteratedDeriv i f) S)
    (nonzero : ∀ u∈S, iteratedDeriv n f u≠0) : {u∈S | f u=0}.encard≤n := by
  classical
  by_contra! h
  have large : ((n+1 : ℕ):ℕ∞)≤{u∈S | f u=0}.encard := by
    simpa using (Order.add_one_le_of_lt h)
  obtain ⟨D,sub,card⟩ := Set.exists_subset_encard_eq large
  have fin := finite_of_encard_eq_coe card
  have size : fin.toFinset.card=n+1 := by rw [←Set.ncard_eq_toFinset_card D fin,ncard_def,card]; simp
  let z := fin.toFinset.orderEmbOfFin size
  obtain ⟨c,hc,zero⟩ := rolle_chain n conv f smooth z z.strictMono
    (fun i => sub (fin.mem_toFinset.mp (fin.toFinset.orderEmbOfFin_mem size i)))
  exact nonzero c hc zero

/-- The compact-cover step in the parameter-uniform root count. Local
bounds can differ in order and neighborhoods can overlap. -/
theorem uniform_fiber_of_local_bounds {P : Type*} [TopologicalSpace P] {K : Set (ℝ×P)}
    (compact : IsCompact K)
    (localBound : ∀ a∈K, ∃ U : Set (ℝ×P), IsOpen U ∧ a∈U ∧
      ∃ n : ℕ, ∀ q : P, {x : ℝ | (x,q)∈K ∩ U}.encard≤n) :
    ∃ B : ℕ, ∀ q : P, {x : ℝ | (x,q)∈K}.encard≤B := by
  classical
  choose U op inside n bound using fun a : K => localBound a.val a.property
  obtain ⟨t,cover⟩ := compact.elim_finite_subcover U op (fun a ha => mem_iUnion.mpr ⟨⟨a,ha⟩,inside ⟨a,ha⟩⟩)
  refine ⟨∑ a ∈ t, n a,?_⟩
  intro q
  let fiber := fun a : K => {x : ℝ | (x,q)∈K ∩ U a}
  have sub : {x : ℝ | (x,q)∈K} ⊆ ⋃ a∈t, fiber a := by
    intro x hx
    obtain ⟨a,ha,hu⟩ := mem_iUnion₂.mp (cover hx)
    exact mem_iUnion₂.mpr ⟨a,ha,hx,hu⟩
  calc
    _ ≤ _ := encard_mono sub
    _ ≤ _ := t.set_encard_biUnion_le fiber
    _ ≤ ∑ a ∈ t, (n a : ℕ∞) := Finset.sum_le_sum fun a _ => bound a q
    _ = _ := by simp

end JacobiConcrete

namespace SE2Inverse.Trial
open Polynomial Set Real
variable (I : Trial)

/-- For fixed target coordinates only the trial slope varies. -/
def cutPolynomial : ℝ[X] :=
  let c := Polynomial.C I.x+Polynomial.C I.y*X
  let d := X*Polynomial.C (cos I.θ)-Polynomial.C (sin I.θ)
  let u := c^2+d^2-X^2
  c*(Polynomial.C (cos I.θ)+X*Polynomial.C (sin I.θ))*
    (Polynomial.C I.x*X-Polynomial.C I.y)*(u-2*c)*(u+2*c)

theorem modulus_factor (hc : I.C≠0) :
    let u := I.C^2+I.D^2-I.z^2
    I.m-1=(u-2*I.C)*(u+2*I.C)/(4*I.C^2*(1+I.z^2)) := by
  intro u
  unfold m
  dsimp only [u]
  field_simp [hc,show 1+I.z^2≠0 by positivity]; ring

theorem admissible_factor_signs :
    let u := I.C^2+I.D^2-I.z^2
    I.Admissible ↔ I.C≠0 ∧ 0<cos I.θ+I.z*sin I.θ ∧ 0<I.x*I.z-I.y ∧
      (u-2*I.C)*(u+2*I.C)<0 := by
  intro u
  by_cases hc : I.C=0
  · simp [Admissible,hc]
  have mp : 0<I.m := by
    unfold m
    apply div_pos _ (by positivity)
    by_cases hz : I.z=0
    · have hp : I.C^2+I.D^2≠0 := (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc) (sq_nonneg I.D)).ne'
      have den : 2*I.C≠0 := mul_ne_zero (by norm_num) hc
      simpa [hz] using sq_pos_of_ne_zero (div_ne_zero hp den)
    · positivity
  have pos : 0<4*I.C^2*(1+I.z^2) := by positivity
  have h := I.modulus_factor hc
  change I.m-1=(u-2*I.C)*(u+2*I.C)/(4*I.C^2*(1+I.z^2)) at h
  have lt : I.m<1 ↔ (u-2*I.C)*(u+2*I.C)<0 := by
    rw [←sub_neg, h,div_neg_iff]; simp [pos,pos.not_gt]
  simp [Admissible,hc,Set.mem_Ioo,mp,lt]

theorem cut_degree : I.cutPolynomial.natDegree≤7 := by
  dsimp only [cutPolynomial]
  compute_degree

theorem admissible_not_cut (h : I.Admissible) : I.cutPolynomial.eval I.z≠0 := by
  obtain ⟨hc,hd,ha,hf⟩ := I.admissible_factor_signs.mp h
  unfold cutPolynomial
  simp only [eval_mul,eval_add,eval_C,eval_X,eval_sub,eval_pow,eval_ofNat]
  change I.C*(cos I.θ+I.z*sin I.θ)*(I.x*I.z-I.y)*_*_≠0
  rw [mul_assoc]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc hd.ne') ha.ne') hf.ne

/-- All potential cuts are roots of a single nonzero polynomial whenever
the target admits any slope. Repeated roots are counted only once here. -/
theorem finite_domain_cuts (h : I.Admissible) :
    {z : ℝ | I.cutPolynomial.eval z=0}.Finite ∧ {z : ℝ | I.cutPolynomial.eval z=0}.ncard≤7 := by
  have hp : I.cutPolynomial≠0 := by intro eq; simpa [eq] using I.admissible_not_cut h
  have eq : {z : ℝ | I.cutPolynomial.eval z=0}=I.cutPolynomial.rootSet ℝ := by
    ext z; simp [mem_rootSet_of_ne hp]
  rw [eq]
  exact ⟨I.cutPolynomial.rootSet_finite ℝ,(I.cutPolynomial.ncard_rootSet_le ℝ).trans (cut_degree I)⟩

/-- On each connected subset of the complement of the cuts, admissibility
at a single test slope determines admissibility at every slope. -/
theorem admissible_on_cut_interval {S : Set ℝ} (conn : IsPreconnected S)
    (avoid : ∀ z∈S, I.cutPolynomial.eval z≠0) {a b : ℝ} (ha : a∈S) (hb : b∈S) :
    ({I with z:=a}).Admissible ↔ ({I with z:=b}).Admissible := by
  let c := fun z : ℝ => I.x+I.y*z
  let d := fun z : ℝ => z*cos I.θ-sin I.θ
  let u := fun z : ℝ => (c z)^2+(d z)^2-z^2
  let H := fun z : ℝ => cos I.θ+z*sin I.θ
  let A := fun z : ℝ => I.x*z-I.y
  let G := fun z : ℝ => (u z-2*c z)*(u z+2*c z)
  have no (z : ℝ) (hz : z∈S) : c z≠0 ∧ H z≠0 ∧ A z≠0 ∧ G z≠0 := by
    have h := avoid z hz
    simp only [cutPolynomial,eval_mul,eval_add,eval_C,eval_X,eval_sub,eval_pow,eval_ofNat] at h
    change c z*H z*A z*(u z-2*c z)*(u z+2*c z)≠0 at h
    rw [mul_assoc] at h
    exact ⟨fun e => h (by simp [e]),fun e => h (by simp [e]),
      fun e => h (by simp [e]),fun e => h (by change _*G z=0; rw [e,mul_zero])⟩
  have sign (f : ℝ → ℝ) (cont : Continuous f) (nz : ∀ z∈S, f z≠0) {x y : ℝ}
      (hx : x∈S) (hy : y∈S) (pos : 0<f x) : 0<f y := by
    by_contra! h
    obtain ⟨z,hz,zero⟩ := conn.intermediate_value hy hx cont.continuousOn ⟨h,pos.le⟩
    exact nz z hz zero
  have move {x y : ℝ} (hx : x∈S) (hy : y∈S) (ok : ({I with z:=x}).Admissible) :
      ({I with z:=y}).Admissible := by
    obtain ⟨_,hH,hA,hG⟩ := (admissible_factor_signs _).mp ok
    apply (admissible_factor_signs _).mpr
    refine ⟨(no y hy).1,sign H (by dsimp [H]; fun_prop) (fun z hz => (no z hz).2.1) hx hy hH,
      sign A (by dsimp [A]; fun_prop) (fun z hz => (no z hz).2.2.1) hx hy hA,?_⟩
    exact neg_pos.mp (sign (fun z => -G z) (by dsimp [G,u,d,c]; fun_prop)
      (fun z hz => neg_ne_zero.mpr (no z hz).2.2.2) hx hy (neg_pos.mpr hG))
  exact ⟨move ha hb,move hb ha⟩

end SE2Inverse.Trial
