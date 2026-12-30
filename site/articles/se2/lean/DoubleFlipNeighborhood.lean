import SE2Conjugate.DoubleFlipRegularNumerator

noncomputable section
namespace DoubleFlip
open JacobiConcrete Real Set Filter SE2Inverse.Trial.Chart
open scoped Topology

/-- Independent offsets (μ,η−π/2) for the two physical endpoint angles. -/
def flipAngles (p : ℝ×ℝ) : ℝ×ℝ := (p.1-(π/2+p.2),p.1+(π/2+p.2))
def flipArc (p : ℝ×ℝ) (m : ℝ) :=
  secondIntegral (sqrt m) (flipAngles p).2-secondIntegral (sqrt m) (flipAngles p).1
def flipResidual (p : ℝ×ℝ) (m : ℝ) :=
  firstIntegral (sqrt m) (flipAngles p).2-firstIntegral (sqrt m) (flipAngles p).1-flipArc p m
def flipLevel (p : ℝ×ℝ) (m A : ℝ) := (A-flipResidual p m)/Floquet.length (sqrt m)

def flipNumerator (p : ℝ×ℝ) (m A : ℝ) :=
  let k := sqrt m
  let l := (flipAngles p).1
  let r := (flipAngles p).2
  regularLevelNumerator m A (k*sin l) (k*cos l) (speed k l)
    (k*sin r) (k*cos r) (speed k r) (flipArc p m+4*flipLevel p m A*Floquet.E k)

theorem flip_numerator_chart (z : ConePoint) (A : ℝ) :
    circleNumerator z A=flipNumerator (z.1,z.2.2*z.1) z.2.1 A := circle_regular_numerator z A

/-- The limiting regular numerator loses all dependence on drift at the
double flip. This polynomial evaluation extends to the bisector. -/
theorem flip_center_value {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) (A : ℝ) :
    flipNumerator (0,0) m A=4*m*(1-m) := by
  simp [flipNumerator,flipAngles,regularLevelNumerator,speed,sq_sqrt hm.1.le]
  nlinarith [sq_sqrt hm.1.le,sq_sqrt (sub_nonneg.mpr hm.2.le),
    mul_self_nonneg (sqrt m*sqrt (1-m)),show (sqrt m)^2*(sqrt (1-m))^2=m*(1-m) by
      rw [sq_sqrt hm.1.le,sq_sqrt (sub_nonneg.mpr hm.2.le)]]

/-- Every positive critical root exceeds every fixed level threshold
uniformly on compact modulus sets, as both angular offsets approach zero. -/
theorem neighborhood_critical_level (I : Set ℝ) (compact : IsCompact I) (dom : I⊆Ioo (0:ℝ) 1)
    (M : ℝ) : ∀ᶠ p : ℝ×ℝ in 𝓝 (0,0), ∀ m∈I, ∀ A : ℝ,
      0<A → flipNumerator p m A=0 → M<flipLevel p m A := by
  let K := I ×ˢ Icc (0:ℝ) 1
  let X := (ℝ×ℝ)×(ℝ×ℝ)
  let m := fun z : X => z.2.1
  let k := fun z : X => sqrt (m z)
  let A := fun z : X => z.2.2*(flipResidual z.1 (m z)+M*Floquet.length (k z))
  have pos : ∀ᶠ p : ℝ×ℝ in 𝓝 (0,0), ∀ w∈K, 0<flipNumerator p w.1 (A (p,w)) := by
    apply (compact.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro w hw
    let x : X := ((0,0),w)
    have hm := dom hw.1
    have hk : k x∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr hm.1,by simpa [k,m,x] using sqrt_lt_sqrt hm.1.le hm.2⟩
    have ck : ContinuousAt k x := by unfold k m;fun_prop
    let l := fun z : X => (flipAngles z.1).1
    let r := fun z : X => (flipAngles z.1).2
    have cl : ContinuousAt l x := by unfold l flipAngles;fun_prop
    have cr : ContinuousAt r x := by unfold r flipAngles;fun_prop
    have lf := (firstIntegral_joint_continuousAt _ _ hk.1 hk.2).comp (f:=fun z => (k z,l z)) (ck.prodMk cl)
    have rf := (firstIntegral_joint_continuousAt _ _ hk.1 hk.2).comp (f:=fun z => (k z,r z)) (ck.prodMk cr)
    have le' := secondIntegral_joint_continuous.continuousAt.comp (f:=fun z => (k z,l z)) (ck.prodMk cl)
    have re' := secondIntegral_joint_continuous.continuousAt.comp (f:=fun z => (k z,r z)) (ck.prodMk cr)
    have arc : ContinuousAt (fun z : X => flipArc z.1 (m z)) x := re'.sub le'
    have res : ContinuousAt (fun z : X => flipResidual z.1 (m z)) x := (rf.sub lf).sub arc
    have len := (Floquet.length_derivative hk).1.continuousAt.comp (f:=k) ck
    have ec := (hasDerivAt_completeSecond _ hk.1 hk.2).continuousAt.comp (f:=k) ck
    have gap : Floquet.E (k x)<JacobiConcrete.K (k x) := by simpa only [full_K,full_E] using (full _ hk.1 hk.2).E_lt_K
    have lp : 0<Floquet.length (k x) := mul_pos (by norm_num) (sub_pos.mpr gap)
    have aC : ContinuousAt A x := (continuousAt_snd.comp continuousAt_snd).mul (res.add (len.const_mul M))
    have lvl : ContinuousAt (fun z : X => flipLevel z.1 (m z) (A z)) x := (aC.sub res).div len lp.ne'
    have sl := speed_joint_continuous.continuousAt.comp (f:=fun z => (k z,l z)) (ck.prodMk cl)
    have sr := speed_joint_continuous.continuousAt.comp (f:=fun z => (k z,r z)) (ck.prodMk cr)
    have mc : ContinuousAt m x := by unfold m;fun_prop
    have cont : ContinuousAt (fun z : X => flipNumerator z.1 (m z) (A z)) x := by
      change ContinuousAt (fun z : X => regularLevelNumerator (m z) (A z) (k z*sin (l z)) (k z*cos (l z))
        (speed (k z) (l z)) (k z*sin (r z)) (k z*cos (r z)) (speed (k z) (r z))
        (flipArc z.1 (m z)+4*flipLevel z.1 (m z) (A z)*Floquet.E (k z))) x
      have c₀ := ck.mul (continuous_cos.continuousAt.comp (f:=l) cl)
      have c₁ := ck.mul (continuous_cos.continuousAt.comp (f:=r) cr)
      have s₀ := ck.mul (continuous_sin.continuousAt.comp (f:=l) cl)
      have s₁ := ck.mul (continuous_sin.continuousAt.comp (f:=r) cr)
      have χ := c₀.mul c₁
      have Γ := ((c₁.mul s₀).mul sl).sub ((c₀.mul s₁).mul sr)
      have Λ := (χ.mul ((((mc.const_mul 4).sub_const 2).sub (c₀.pow 2)).sub (c₁.pow 2))).add
        (((mc.mul ((continuousAt_const (y:=(1:ℝ))).sub mc)).sub ((((s₀.mul sl).mul s₁).mul sr))).const_mul 2)
      exact (Λ.sub (aC.mul Γ)).sub (((χ.mul aC).sub Γ).mul (arc.add ((lvl.const_mul 4).mul ec)))
    have val : 0<flipNumerator (0,0) w.1 (A x) := by rw [flip_center_value hm];exact mul_pos (mul_pos (by norm_num) hm.1) (sub_pos.mpr hm.2)
    exact continuousAt_const.eventually_lt cont val
  filter_upwards [pos] with p H
  intro u hu a ha root
  have hm := dom hu
  have hk : sqrt u∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr hm.1,by simpa using sqrt_lt_sqrt hm.1.le hm.2⟩
  have gap : Floquet.E (sqrt u)<JacobiConcrete.K (sqrt u) := by simpa only [full_K,full_E] using (full _ hk.1 hk.2).E_lt_K
  have lp : 0<Floquet.length (sqrt u) := mul_pos (by norm_num) (sub_pos.mpr gap)
  by_contra! fail
  have bound := (div_le_iff₀ lp).mp fail
  let B := flipResidual p u+M*Floquet.length (sqrt u)
  have ab : a≤B := by dsimp [B];linarith
  have bp := ha.trans_le ab
  have j := H (u,a/B) ⟨hu,div_nonneg ha.le bp.le,(div_le_one bp).mpr ab⟩
  change 0<flipNumerator p u (a/B*B) at j
  rw [div_mul_cancel₀ _ bp.ne',root] at j
  exact lt_irrefl _ j

end DoubleFlip

namespace DoubleFlip
open JacobiConcrete Real Set Filter
open scoped Topology

/-- The level clause with the manuscript's two independent angular bounds.
The ratio (η−π/2)/μ need not stay bounded. -/
theorem neighborhood_level_clause (I : Set ℝ) (compact : IsCompact I) (dom : I⊆Ioo (0:ℝ) 1) :
    ∃ ε : ℝ, 0<ε ∧ ∀ m∈I, ∀ μ η A : ℝ, 0<μ → μ<ε → |η-π/2|<ε → 0<A →
      let z : ConePoint := (μ,m,(η-π/2)/μ)
      circleNumerator z A=0 → 1<(A-coneResidual z)/coneLength z := by
  obtain ⟨ε,pos,small⟩ := Metric.eventually_nhds_iff.mp (neighborhood_critical_level I compact dom 1)
  refine ⟨ε,pos,?_⟩
  intro m hm μ η A hμ left right hA z root
  have within : dist (μ,η-π/2) ((0,0):ℝ×ℝ)<ε := by
    simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hμ] using (max_lt left right)
  have link := flip_numerator_chart z A
  dsimp only [z] at link root ⊢
  rw [div_mul_cancel₀ _ hμ.ne'] at link
  have level := small within m hm A hA (link.symm.trans root)
  simpa [flipLevel,flipResidual,flipArc,flipAngles,coneResidual,coneDeltaE,coneLength,
    lowerAngle,upperAngle,div_mul_cancel₀ _ hμ.ne'] using level

end DoubleFlip
