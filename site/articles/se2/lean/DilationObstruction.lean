import SE2Conjugate.DilationCount
import SE2Conjugate.LevelCount

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

private theorem acute_gap_bounds {k a : ℝ} (hk : k∈Ioo (0:ℝ) 1) (ha : a∈Ioo (0:ℝ) (π/2)) :
    0 ≤ firstIntegral k a-secondIntegral k a ∧
    firstIntegral k a-secondIntegral k a ≤ K k-E k := by
  let f := fun z => firstIntegral k z-secondIntegral k z
  have D (z : ℝ) : HasDerivAt f (weight k z-speed k z) z :=
    (hasDerivAt_firstIntegral k hk.1 hk.2 z).sub (hasDerivAt_secondIntegral k z)
  have mono : Monotone f := monotone_of_deriv_nonneg (fun z => (D z).differentiableAt) (fun z => by
    rw [(D z).deriv]; apply sub_nonneg.mpr
    apply (le_div_iff₀ (speed_pos k hk.1 hk.2 z)).mpr
    nlinarith [speed_sq k z hk.1 hk.2,mul_nonneg (sq_nonneg k) (sq_nonneg (sin z))])
  exact ⟨by simpa [f,firstIntegral_zero,secondIntegral_zero] using mono ha.1.le,mono ha.2.le⟩

private theorem radius_difference (u v h : ℝ) :
    |sqrt (u^2+(v-h)^2)-sqrt (u^2+v^2)| ≤ |h| := by
  let A : ℂ := ⟨u,v-h⟩
  let B : ℂ := ⟨u,v⟩
  have sub : A-B=⟨0,-h⟩ := by apply Complex.ext <;> simp [A,B]
  have H := abs_norm_sub_norm_le A B
  rw [sub] at H
  simpa [A,B,Complex.norm_def,Complex.normSq_apply,←sq,Real.sqrt_sq_eq_abs] using H

/-- The angular threshold is one minus a squared directional deficit. -/
theorem dilation_threshold_deficit {U : ℝ} (hu : 0<U) (v w : ℝ) :
    1-targetThreshold U v w=(U-w*v)^2/((1+w^2)*(U^2+v^2)) := by
  let R := sqrt (U^2+v^2)
  have rp : 0<R := sqrt_pos.mpr (by positivity)
  have rr : R^2=U^2+v^2 := sq_sqrt (by positivity)
  change 1-(v/R+w*(U/R))^2/(1+w^2)=_
  field_simp [rp.ne',show 1+w^2≠0 by positivity,show U^2+v^2≠0 by positivity]
  rw [rr]; ring

/-- On the sector used by the obstruction, increasing the corrected
vertical coordinate decreases the squared deficit. -/
theorem dilation_threshold_mono {U u v w : ℝ} (hu : 0<U) (hw : 0<w)
    (lo : 0<u) (ord : u≤v) (sector : w*v≤U) :
    targetThreshold U u w ≤ targetThreshold U v w := by
  have num : (U-w*v)^2≤(U-w*u)^2 := by
    apply pow_le_pow_left₀ (sub_nonneg.mpr sector) _ 2
    linarith [mul_le_mul_of_nonneg_left ord hw.le]
  have den : (1+w^2)*(U^2+u^2)≤(1+w^2)*(U^2+v^2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add_right (pow_le_pow_left₀ lo.le ord 2) _
  have bound := div_le_div₀ (sq_nonneg (U-w*u)) num (by positivity : 0<(1+w^2)*(U^2+u^2)) den
  linarith only [bound,dilation_threshold_deficit hu v w,dilation_threshold_deficit hu u w]

/-- At every scale above S the source equation bounds the complete gap
by the single quotient evaluated at S. -/
theorem dilation_uniform_gap_ceiling {U V w ν ε S s k a : ℝ}
    (hu : 0<U) (hw : 0<w) (hn : 1≤ν) (hS : 1≤S) (hs : S≤s)
    (sign : ε^2=1) (source : (k,a)∈dilationSources U V w ν ε s) :
    let c := sqrt (1+w^2)
    let q₀ := sqrt (U^2+V^2)/c
    K k-E k ≤ (q₀+1/(c*S))/(2*ν-1/S) := by
  intro c q₀
  obtain ⟨hk,ha,inside,u,v⟩ := source
  have spos := zero_lt_one.trans_le (hS.trans hs)
  have Sp := zero_lt_one.trans_le hS
  have cp : 0<c := sqrt_pos.mpr (by positivity)
  have pos : 0<signedDrift ε k a (s*ν) := by
    apply pos_of_mul_pos_left (show 0<signedU ε w k a (s*ν) by rw [u]; exact mul_pos spos hu)
    exact div_nonneg (sqrt_nonneg _) (speed_pos k hk.1 hk.2 a).le
  let Q := K k-E k
  let B := firstIntegral k a-secondIntegral k a
  let x := offset w k a
  have gap := acute_gap_bounds hk ha
  have qpos : 0≤Q := gap.1.trans gap.2
  have bnd : -Q≤ε*B := by
    rcases sq_eq_one_iff.mp sign with rfl|rfl <;> dsimp only [B,Q] <;> nlinarith only [gap.1,gap.2]
  have arc := (dilation_source_polynomial_zero hu hw spos hk ha inside u v).1
  have shift : |ε*x|≤1 := by
    rw [abs_mul,abs_of_pos (show 0<x from arc.1)]
    rcases sq_eq_one_iff.mp sign with rfl|rfl <;> simpa using arc.2.le
  have rad := (dilation_source_momentum hw hk ha inside pos).1
  rw [u,v] at rad
  have base : sqrt ((s*U)^2+(s*V)^2)=s*sqrt (U^2+V^2) := by
    rw [show (s*U)^2+(s*V)^2=s^2*(U^2+V^2) by ring,sqrt_mul (sq_nonneg _),sqrt_sq spos.le]
  have err := (abs_le.mp ((radius_difference (s*U) (s*V) (ε*x)).trans shift)).2
  rw [rad,base] at err
  have qeq : q₀*c=sqrt (U^2+V^2) := div_mul_cancel₀ _ cp.ne'
  change c*(2*(s*ν)*Q+ε*B)-s*sqrt (U^2+V^2)≤1 at err
  rw [←qeq] at err
  have h : (2*(s*ν)-1)*Q≤s*q₀+1/c := by
    apply (le_of_mul_le_mul_left _ cp)
    rw [mul_add,mul_one_div_cancel cp.ne']
    nlinarith only [err,mul_le_mul_of_nonneg_left bnd cp.le]
  have unit : 1/S≤1 := (div_le_one Sp).mpr hS
  apply (le_div_iff₀ (by linarith : 0<2*ν-1/S)).mpr
  have inv : 1/s≤1/S := one_div_le_one_div_of_le Sp hs
  have a1 : Q*(2*ν-1/s)≤q₀+1/c*(1/s) := by
    apply (le_of_mul_le_mul_right _ spos)
    field_simp [spos.ne',cp.ne'] at h ⊢
    linarith only [h]
  rw [show 1/(c*S)=1/c*(1/S) by ring]
  exact ((mul_le_mul_of_nonneg_left (sub_le_sub_left inv _) qpos).trans a1).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left inv (by positivity : 0≤1/c)) _)

/-- A single strict separation of complete elliptic gaps excludes every
source at every real scale above the threshold, for either sign. -/
theorem dilation_obstruction_tail {U V w ν S : ℝ} (hu : 0<U) (hw : 0<w)
    (hn : 1≤ν) (hS : 1≤S) (vl : 0<V-1/S) (sector : w*(V+1/S)<U) :
    let c := sqrt (1+w^2)
    let q₀ := sqrt (U^2+V^2)/c
    (q₀+1/(c*S))/(2*ν-1/S)<completeGap (targetThreshold U (V-1/S) w) →
    ∀ s≥S, ∀ ε : ℝ, ε^2=1 → dilationSources U V w ν ε s=∅ := by
  intro c q₀ separation s hs ε sign
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨k,a⟩ source
  have ceiling := dilation_uniform_gap_ceiling hu hw hn hS hs sign source
  obtain ⟨hk,ha,inside,u,v⟩ := source
  have Sp := zero_lt_one.trans_le hS
  have spos := Sp.trans_le hs
  obtain ⟨shift,geo⟩ := dilation_corrected_direction hu hw spos sign hk ha inside u v
  let z := V-ε*offset w k a/s
  change |z-V|<1/s at shift
  have bnd := abs_lt.mp (shift.trans_le (one_div_le_one_div_of_le Sp hs))
  have left : V-1/S≤z := by linarith only [bnd.1]
  have right : z≤V+1/S := by linarith only [bnd.2]
  have wz : w*z≤U := (mul_le_mul_of_nonneg_left right hw.le).trans sector.le
  have lower := (dilation_threshold_mono hu hw vl left wz).trans (geo (vl.trans_le left)).1
  let m := targetThreshold U (V-1/S) w
  have mp : 0<m := by
    unfold m targetThreshold thresholdModulus
    have vr : 0<sqrt (U^2+(V-1/S)^2) := sqrt_pos.mpr (by positivity)
    positivity
  have kk : k^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos hk.1,by nlinarith [hk.1,hk.2]⟩
  have ord := SE2Inverse.Trial.Count.drift_increasing.monotoneOn
    (show m∈Ioo (0:ℝ) 1 from ⟨mp,lower.trans_lt kk.2⟩) kk lower
  change 4*(K (sqrt m)-E (sqrt m))≤4*(K (sqrt (k^2))-E (sqrt (k^2))) at ord
  rw [sqrt_sq hk.1.le] at ord
  change _<K (sqrt m)-E (sqrt m) at separation
  linarith only [separation,ord,ceiling]

end JacobiConcrete.HalfTurn
