import SE2Conjugate.DilationPolynomial

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- At finite scale the polynomial modulus is exact if its direction is
measured from the displaced endpoint, rather than from the base target. -/
theorem dilation_source_polynomial {w k a n ε : ℝ} (hw : 0<w)
    (hk : k∈Ioo (0:ℝ) 1) (ha : a∈Ioo (0:ℝ) (π/2)) (inside : angleRatio w k a<1)
    (hq : 0<signedDrift ε k a n) :
    let x := offset w k a
    let u := signedU ε w k a n
    let v := signedV ε w k a n-ε*x
    let R := sqrt (u^2+v^2)
    x∈Ioo (0:ℝ) 1 ∧ limitingModulus (u/R) (v/R) w x=k^2 := by
  intro x u v R
  let c := sqrt (1+w^2)
  let d := speed k a
  have cp : 0<c := sqrt_pos.mpr (by positivity)
  have cs : c^2=1+w^2 := sq_sqrt (by positivity)
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have dp : 0<d := speed_pos k hk.1 hk.2 a
  have hpos : 0<angleRatio w k a := div_pos (mul_pos hw dp) (mul_pos hk.1 sp)
  have zp : 0<branchSine w k a := sqrt_pos.mpr (by nlinarith)
  have xp : 0<x := mul_pos (mul_pos hk.1 zp) sp
  have xs := (period_direction_lengths hw hk ha inside).2
  change x^2=(1+w^2)*(k*sin a)^2-w^2 at xs
  have ds : d^2=1-k^2*sin a^2 := speed_sq k a hk.1 hk.2
  have comp : 1-x^2=c^2*d^2 := by rw [xs,cs,ds]; ring
  have xl : x<1 := by nlinarith [mul_pos (sq_pos_of_pos cp) (sq_pos_of_pos dp)]
  obtain ⟨rad,proj,_,_⟩ := dilation_source_momentum hw hk ha inside hq
  change R=c*signedDrift ε k a n at rad
  have rp : 0<R := by rw [rad]; exact mul_pos cp hq
  have norm : (u/R)^2+(v/R)^2=1 := by
    have rr : R^2=u^2+v^2 := sq_sqrt (by positivity)
    field_simp [rp.ne']; linarith only [rr]
  change x*cos a/(c*sin a*d)=v/R at proj
  have transverse : (v/R)^2*(1-x^2)*sin a^2=x^2*cos a^2 := by
    rw [←proj,comp]; field_simp [cp.ne',sp.ne',dp.ne']
  have aux : ((u/R)^2*x^2+(v/R)^2)*sin a^2=x^2 := by
    linear_combination x^2*sin a^2*norm + transverse + x^2*(sin_sq_add_cos_sq a)
  refine ⟨⟨xp,xl⟩,?_⟩
  apply (dilation_quadratic xp).mpr
  calc _ = (x^2+w^2)*((u/R)^2*x^2+(v/R)^2)-(1+w^2)*k^2*x^2 := by ring
       _ = 0 := by
          rw [show x^2+w^2=(1+w^2)*(k*sin a)^2 by linarith only [xs]]
          linear_combination (1+w^2)*k^2*aux

def targetThreshold (U v w : ℝ) :=
  thresholdModulus (U/sqrt (U^2+v^2)) (v/sqrt (U^2+v^2)) w

/-- The corrected vertical coordinate differs from the base coordinate by
less than the reciprocal scale. The exact physical arc also implies w*z<U. -/
theorem dilation_corrected_direction {U V w s ν k a ε : ℝ} (hu : 0<U) (hw : 0<w)
    (hs : 0<s) (sign : ε^2=1) (hk : k∈Ioo (0:ℝ) 1) (ha : a∈Ioo (0:ℝ) (π/2))
    (inside : angleRatio w k a<1) (hU : signedU ε w k a (s*ν)=s*U)
    (hV : signedV ε w k a (s*ν)=s*V) :
    let x := offset w k a
    let z := V-ε*x/s
    |z-V| < 1/s ∧ (0<z → targetThreshold U z w ≤ k^2 ∧ w*z<U) := by
  intro x z
  have fac : 0≤firstDirection w k a := div_nonneg (sqrt_nonneg _) (speed_pos k hk.1 hk.2 a).le
  have prod : 0<signedDrift ε k a (s*ν)*firstDirection w k a := by
    change 0<signedU ε w k a (s*ν); rw [hU]; exact mul_pos hs hu
  obtain ⟨arc,poly⟩ := dilation_source_polynomial hw hk ha inside (pos_of_mul_pos_left prod fac)
  change x∈Ioo (0:ℝ) 1 at arc
  have unit : |ε|=1 := by rcases sq_eq_one_iff.mp sign with rfl | rfl <;> norm_num
  constructor
  · change |V-ε*x/s-V| < _
    rw [show V-ε*x/s-V= -(ε*x/s) by ring,abs_neg,abs_div,abs_mul,unit,one_mul,abs_of_pos arc.1,abs_of_pos hs]
    exact div_lt_div_of_pos_right arc.2 hs
  · intro zp
    let R := sqrt (U^2+z^2)
    have rp : 0<R := sqrt_pos.mpr (by positivity)
    have vert : s*V-ε*x=s*z := by dsimp [z]; field_simp [hs.ne']
    have len : sqrt ((s*U)^2+(s*z)^2)=s*R := by
      rw [show (s*U)^2+(s*z)^2=s^2*(U^2+z^2) by ring,sqrt_mul (sq_nonneg _),sqrt_sq hs.le]
    change limitingModulus _ _ w x=k^2 at poly
    rw [hU,hV] at poly
    change limitingModulus ((s*U)/sqrt ((s*U)^2+(s*V-ε*x)^2))
      ((s*V-ε*x)/sqrt ((s*U)^2+(s*V-ε*x)^2)) w x=k^2 at poly
    rw [vert,len,mul_div_mul_left _ _ hs.ne',mul_div_mul_left _ _ hs.ne'] at poly
    have rpos := div_pos hu rp
    have bpos := div_pos zp rp
    have N := (dilation_zero_scale (w:=w) hu zp arc.1).2
    have T := (dilation_threshold_roots rpos bpos hw arc.1).1
    have interior := (dilation_limiting_arc rpos bpos hw N arc).mp (poly.trans_lt (by nlinarith [hk.1,hk.2]))
    change thresholdModulus (U/R) (z/R) w ≤ k^2 ∧ _
    refine ⟨T.trans_eq poly,?_⟩
    have lt := (div_lt_one rpos).mp (interior.trans arc.2)
    field_simp [rp] at lt
    linarith

open Filter
open scoped Topology

/-- Uniform nonexistence for both selected arcs. Includes the boundary
U = w V, where the threshold is exactly one. -/
theorem dilation_eventual_exclusion {U V w ν m₀ : ℝ} (hu : 0<U) (hv : 0<V)
    (hw : 0<w) (hn : 1≤ν) (hm : m₀∈Ioo (0:ℝ) 1)
    (root : 2*ν*completeGap m₀=sqrt (U^2+V^2)/sqrt (1+w^2))
    (regime : m₀<targetThreshold U V w ∨ U≤w*V) :
    ∃ S>0, ∀ s≥S, ∀ ε k a : ℝ, ε^2=1 → k∈Ioo (0:ℝ) 1 →
      a∈Ioo (0:ℝ) (π/2) → angleRatio w k a<1 →
      ¬(signedU ε w k a (s*ν)=s*U ∧ signedV ε w k a (s*ν)=s*V) := by
  have cases' : m₀<targetThreshold U V w ∨ U<w*V := by
    rcases regime with h|h
    · exact Or.inl h
    · rcases h.lt_or_eq with h|h
      · exact Or.inr h
      · have rad : 0<sqrt (U^2+V^2) := sqrt_pos.mpr (by positivity)
        have eqn : targetThreshold U V w=1 := by
          unfold targetThreshold thresholdModulus
          field_simp [rad.ne',show 1+w^2≠0 by positivity]
          rw [sq_sqrt (by positivity),h]; ring
        exact Or.inl (by rw [eqn]; exact hm.2)
  have avoid : ∃ η>0, ∀ᶠ z in 𝓝 V, 0<z ∧ (m₀+η<targetThreshold U z w ∨ U<w*z) := by
    rcases cases' with sub|ext
    · let η := (targetThreshold U V w-m₀)/2
      have gap : m₀+η<targetThreshold U V w := by dsimp [η]; linarith
      have cont : ContinuousAt (fun z => targetThreshold U z w) V := by
        unfold targetThreshold thresholdModulus
        fun_prop (disch := positivity)
      refine ⟨η,by dsimp [η]; linarith,?_⟩
      filter_upwards [lt_mem_nhds hv,cont.eventually_const_lt gap] with z hz hz'
      exact ⟨hz,Or.inl hz'⟩
    · have C : ContinuousAt (fun z : ℝ => w*z) V := by fun_prop
      refine ⟨1,zero_lt_one,?_⟩
      filter_upwards [lt_mem_nhds hv,C.eventually_const_lt ext] with z hz hz'
      exact ⟨hz,Or.inr hz'⟩
  obtain ⟨η,ep,away⟩ := avoid
  obtain ⟨δ,dp,sep⟩ := Metric.eventually_nhds_iff.mp away
  obtain ⟨S,M,_,Sp,Mp,_,uniform⟩ := dilation_uniform_limit hw hn hu hm root
  refine ⟨max S (max (1/δ) (M/η)),Sp.trans_le (le_max_left ..),?_⟩
  intro s large ε k a sign hk ha inside hits
  obtain ⟨hU,hV⟩ := hits
  obtain ⟨ss,rest⟩ := max_le_iff.mp large
  obtain ⟨zz,mm⟩ := max_le_iff.mp rest
  have spos := Sp.trans_le ss
  obtain ⟨shift,geom⟩ := dilation_corrected_direction hu hw spos sign hk ha inside hU hV
  let z := V-ε*offset w k a/s
  have near : dist z V<δ := by
    change |z-V| < δ
    apply shift.trans_le
    exact (div_le_iff₀ spos).mpr (by linarith only [(div_le_iff₀ dp).mp zz])
  obtain ⟨zp,exclude⟩ := sep near
  obtain ⟨lb,lt⟩ := geom zp
  have md := (uniform s ss ε k a sign hk ha inside hU hV).1
  have upper : k^2≤m₀+η := by
    have := (le_abs_self (k^2-m₀)).trans md
    have small : M/s≤η := (div_le_iff₀ spos).mpr (by linarith only [(div_le_iff₀ ep).mp mm])
    linarith
  rcases exclude with h|h
  · exact (not_lt_of_ge (lb.trans upper)) h
  · exact (not_lt_of_ge lt.le) h

end JacobiConcrete.HalfTurn
