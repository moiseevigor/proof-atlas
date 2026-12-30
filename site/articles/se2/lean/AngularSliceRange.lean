import SE2Conjugate.AngularSliceResidual
import SE2Conjugate.AngularThresholdHierarchy

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

theorem angular_residual_identity {w b : ℝ} (hw : 0<w) {p : ℝ × ℝ} (hp : p∈angularDomain w) (n : ℕ) :
    let k := sqrt p.1
    0<slopeDen n k p.2 w ∧
    slopeResidual n k p.2 w b=(angularSlope n k p.2 w-b)*slopeDen n k p.2 w := by
  intro k
  obtain ⟨hk,ha,dom⟩ := angular_domain_bounds hw hp
  have gap : 0<arcDrift k (π/2) := sub_pos.mpr (by simpa only [full_K,full_E,K] using (full k hk.1 hk.2).E_lt_K)
  have base : 0≤arcDrift k p.2 := by simpa [arcDrift,firstIntegral_zero,secondIntegral_zero] using arc_drift_angle_mono hk ha.1.le
  have qp : 0≤periodDrift n k p.2 := add_nonneg (mul_nonneg (by positivity) gap.le) base
  have den : 0<slopeDen n k p.2 w := ((angular_denominator_bound hk ha hw dom).2.2 _ qp).1
  refine ⟨den,?_⟩
  change _ - b*slopeDen n k p.2 w=(_/slopeDen n k p.2 w-b)*slopeDen n k p.2 w
  rw [sub_mul,div_mul_cancel₀ _ den.ne']
  rfl

/-- Holding the modulus fixed, every level above a given slope is reached
between that amplitude and the lower domain boundary. -/
theorem angular_slice_reaches {w b : ℝ} (hw : 0<w) {n : ℕ} (hn : 0<n)
    {p : ℝ × ℝ} (hp : p∈angularDomain w) (level : angularSlope n (sqrt p.1) p.2 w≤b) :
    ∃ A ≤ p.2, (p.1,A)∈angularDomain w ∧ angularSlope n (sqrt p.1) A w=b := by
  let k := sqrt p.1
  let a := angularLower w p.1
  have au : a<p.2 := hp.2.2.1
  obtain ⟨ha,_,pos⟩ := angular_lower_residual hw hp.1 hp.2.1 hn b
  obtain ⟨den,eqn⟩ := angular_residual_identity (b:=b) hw hp n
  have neg : slopeResidual n k p.2 w b≤0 := eqn ▸ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr level) den.le
  have cont := angular_slice_continuous n (angular_domain_bounds hw hp).1 ha.1 hp.2.2.2 w b
  obtain ⟨A,hA,hz⟩ := intermediate_value_Icc' au.le cont (show (0:ℝ)∈Icc _ _ from ⟨neg,pos.le⟩)
  have interior : a<A := lt_of_le_of_ne hA.1 (by rintro rfl; exact pos.ne' hz)
  have mem : (p.1,A)∈angularDomain w := ⟨hp.1,hp.2.1,interior,hA.2.trans_lt hp.2.2.2⟩
  obtain ⟨denA,idA⟩ := angular_residual_identity (b:=b) hw mem n
  change slopeResidual n k A w b=0 at hz
  exact ⟨A,hA.2,mem,sub_eq_zero.mp ((mul_eq_zero.mp (idA.symm.trans hz)).resolve_right denA.ne')⟩

theorem angular_exact_range {n : ℕ} (hn : 0<n) {w : ℝ} (hw : 0<w) :
    (fun p : ℝ × ℝ => angularSlope n (sqrt p.1) p.2 w) '' angularDomain w = Ici (angularThreshold n w) := by
  obtain ⟨⟨p,hp,atMin⟩,_,lower⟩ := angular_threshold_least hn hw
  ext b
  constructor
  · rintro ⟨y,hy,rfl⟩;exact lower y hy
  · intro hb
    obtain ⟨A,_,mem,H⟩ := angular_slice_reaches hw hn hp (atMin.trans_le hb)
    exact ⟨(p.1,A),mem,H⟩
end JacobiConcrete.HalfTurn
