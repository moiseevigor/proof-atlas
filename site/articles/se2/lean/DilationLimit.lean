import SE2Conjugate.DilationIntercept
import SE2Conjugate.CentralCellRadius
import Mathlib.Analysis.Complex.Norm

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

def completeGap (m : ℝ) := K (sqrt m)-E (sqrt m)

/-- The unit central period already parametrizes the entire positive radius
axis. A change of radius therefore handles any real positive effective label. -/
theorem dilation_limit_unique {ν q : ℝ} (hn : 0<ν) (hq : 0<q) :
    ∃! m, m ∈ Ioo (0:ℝ) 1 ∧ 2*ν*completeGap m=q := by
  have B := SE2Inverse.ZeroHeading.central_radius_range (n:=1) (by decide)
  obtain ⟨k,hk,eqn⟩ := B.surjOn (show q/ν ∈ Ioi (0:ℝ) from div_pos hq hn)
  have eq1 : 2*(K k-E k)=q/ν := by simpa [SE2Inverse.ZeroHeading.centralRadius,Floquet.E,E] using eqn
  refine ⟨k^2,⟨⟨sq_pos_of_pos hk.1,by nlinarith [hk.1,hk.2]⟩,?_⟩,?_⟩
  · unfold completeGap; rw [sqrt_sq hk.1.le]
    linear_combination (eq_div_iff hn.ne').mp eq1
  · rintro m ⟨hm,h⟩
    have root : sqrt m ∈ Ioo (0:ℝ) 1 :=
      ⟨sqrt_pos.mpr hm.1,by simpa using sqrt_lt_sqrt hm.1.le hm.2⟩
    have e : SE2Inverse.ZeroHeading.centralRadius 1 (sqrt m)=q/ν := by
      apply (eq_div_iff hn.ne').mpr
      simp only [SE2Inverse.ZeroHeading.centralRadius,Nat.cast_one,mul_one]
      change 2*(K (sqrt m)-E (sqrt m))*ν=q
      unfold completeGap at h; linarith only [h]
    have same := B.injOn root hk (e.trans eqn.symm)
    rw [←same,sq_sqrt hm.1.le]

/-- Globally the inverse of Q has Lipschitz constant two, since
2Q'(m)=E/(1-m) is at least one on the whole open interval. -/
theorem dilation_inverse_gap_bound {x y : ℝ} (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) :
    |x-y| ≤ 2*|completeGap x-completeGap y| := by
  let f := fun m => Seam.cellDrift m / 2-m
  have mono : MonotoneOn f (Ioo (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo ..)
    · exact fun m hm => (((Seam.drift_derivative hm).div_const 2).sub (hasDerivAt_id' m)).continuousAt.continuousWithinAt
    · exact fun m hm => (((Seam.drift_derivative (interior_subset hm)).div_const 2).sub (hasDerivAt_id' m)).differentiableAt.differentiableWithinAt
    · intro m hm
      have h := interior_subset hm
      have D := ((Seam.drift_derivative h).div_const 2).sub (hasDerivAt_id' m)
      change 0 ≤ deriv ((fun z => Seam.cellDrift z/2) - (fun z : ℝ => z)) m
      rw [D.deriv]
      have Epos := completeSecond_ge_one (show sqrt m ∈ Ioo (0:ℝ) 1 from
        ⟨sqrt_pos.mpr h.1,by simpa using sqrt_lt_sqrt h.1.le h.2⟩)
      change 1≤Floquet.E (sqrt m) at Epos
      have pos := sub_pos.mpr h.2
      have le : 1 ≤ Floquet.E (sqrt m)/(1-m) := (le_div_iff₀ pos).mpr (by linarith [h.1])
      convert sub_nonneg.mpr le using 1; ring
  have ord (a b : ℝ) (A : a∈Ioo (0:ℝ) 1) (B : b∈Ioo (0:ℝ) 1) (h : a≤b) :
      b-a ≤ 2*(completeGap b-completeGap a) := by
    have H := mono A B h
    change 4*(K (sqrt a)-E (sqrt a))/2-a ≤ 4*(K (sqrt b)-E (sqrt b))/2-b at H
    unfold completeGap; linarith
  rcases le_total x y with h | h
  · have H := ord x y hx hy h
    rw [abs_of_nonpos (by linarith : x-y≤0),abs_of_nonpos (by linarith : completeGap x-completeGap y≤0)]
    linarith
  · have H := ord y x hy hx h
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (by linarith : 0≤completeGap x-completeGap y)]
    linarith

private theorem short_gap_bounds {k a : ℝ} (hk : k∈Ioo (0:ℝ) 1) (ha : a∈Ioo (0:ℝ) (π/2)) :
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

private theorem radius_shift (u v h : ℝ) :
    |sqrt (u^2+(v-h)^2)-sqrt (u^2+v^2)| ≤ |h| := by
  let A : ℂ := ⟨u,v-h⟩
  let B : ℂ := ⟨u,v⟩
  have sub : A-B=⟨0,-h⟩ := by apply Complex.ext <;> simp [A,B]
  have H := abs_norm_sub_norm_le A B
  rw [sub] at H
  simpa [A,B,Complex.norm_def,Complex.normSq_apply,←sq,Real.sqrt_sq_eq_abs] using H

/-- A source at scale s is enough: the estimate does not require the source
to extend to any other scale. -/
theorem dilation_source_error {w k a ε s ν U V : ℝ} (hw : 0<w) (sign : ε^2=1)
    (hk : k∈Ioo (0:ℝ) 1) (ha : a∈Ioo (0:ℝ) (π/2)) (inside : angleRatio w k a<1)
    (hs : 1≤s) (hn : 1≤ν) (hq : 0<signedDrift ε k a (s*ν))
    (hU : signedU ε w k a (s*ν)=s*U) (hV : signedV ε w k a (s*ν)=s*V) :
    let c := sqrt (1+w^2)
    let q₀ := sqrt (U^2+V^2)/c
    let Q := K k-E k
    |2*ν*Q-q₀| ≤ (q₀+2/c)/s := by
  intro c q₀ Q
  have cp : 0<c := sqrt_pos.mpr (by positivity)
  have spos : 0<s := by linarith
  let b := offset w k a
  let q := signedDrift ε k a (s*ν)
  let B := firstIntegral k a-secondIntegral k a
  have gap := short_gap_bounds hk ha
  have Bbound : |ε*B| ≤Q := by
    rw [abs_mul,abs_of_nonneg (show 0≤B from gap.1)]
    rcases sq_eq_one_iff.mp sign with rfl | rfl <;> simpa only [abs_neg,abs_one,one_mul] using gap.2
  have absb : |ε*b| ≤1 := by
    have H := (period_direction_lengths hw hk ha inside).2
    have S : (k*sin a)^2≤1 := by
      rw [mul_pow]; exact mul_le_one₀ (by nlinarith [hk.1,hk.2]) (sq_nonneg _) (sin_sq_le_one a)
    have W := mul_le_mul_of_nonneg_left S (show 0≤1+w^2 by positivity)
    change b^2=_ at H
    rcases sq_eq_one_iff.mp sign with rfl | rfl <;> simp only [one_mul,neg_one_mul,abs_neg] <;> exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have R := (dilation_source_momentum hw hk ha inside hq).1
  rw [hU,hV] at R
  have base : sqrt ((s*U)^2+(s*V)^2)=s*sqrt (U^2+V^2) := by
    rw [show (s*U)^2+(s*V)^2=s^2*(U^2+V^2) by ring,Real.sqrt_mul (sq_nonneg _),sqrt_sq spos.le]
  have H := (radius_shift (s*U) (s*V) (ε*b)).trans absb
  rw [R,base] at H
  have Hq : |q-s*q₀| ≤1/c := by
    apply (le_div_iff₀ cp).mpr
    rw [←abs_of_pos cp,←abs_mul]
    change |(q-s*q₀)*c| ≤1
    change |c*q-s*sqrt (U^2+V^2)| ≤1 at H
    rw [show (q-s*q₀)*c=c*q-s*sqrt (U^2+V^2) by dsimp only [q₀]; field_simp [cp.ne']]
    exact H
  have source : q=2*s*ν*Q+ε*B := by dsimp [q,signedDrift,Q,B]; ring
  have Hgap : |2*ν*Q-q₀| * s ≤ Q+1/c := by
    rw [←abs_of_pos spos,←abs_mul,show (2*ν*Q-q₀)*s=(q-s*q₀)-ε*B by rw [source];ring]
    linarith only [abs_sub (q-s*q₀) (ε*B),Hq,Bbound]
  have nonnegQ : 0≤Q := gap.1.trans gap.2
  have plain := (le_mul_of_one_le_right (abs_nonneg (2*ν*Q-q₀)) hs).trans Hgap
  have upper : Q≤q₀+1/c := by
    nlinarith [le_abs_self (2*ν*Q-q₀),mul_nonneg (sub_nonneg.mpr hn) nonnegQ]
  apply (le_div_iff₀ spos).mpr
  rw [show 2/c=1/c+1/c by ring]; linarith only [Hgap,upper]

def limitClockFactor (m : ℝ) := sqrt m*K (sqrt m)

/-- The same constants work for every source that exists above the scale
threshold; the two signs are quantified after the constants are chosen. -/
theorem dilation_uniform_limit {w ν U V m₀ : ℝ} (hw : 0<w) (hn : 1≤ν) (positiveU : 0<U)
    (hm : m₀∈Ioo (0:ℝ) 1)
    (root : 2*ν*completeGap m₀=sqrt (U^2+V^2)/sqrt (1+w^2)) :
    ∃ S M C : ℝ, 0<S ∧ 0<M ∧ 0<C ∧ ∀ s≥S, ∀ ε k a : ℝ,
      ε^2=1 → k∈Ioo (0:ℝ) 1 → a∈Ioo (0:ℝ) (π/2) → angleRatio w k a<1 →
      signedU ε w k a (s*ν)=s*U →
      signedV ε w k a (s*ν)=s*V →
      |k^2-m₀| ≤M/s ∧ |signedClock ε k a (s*ν)/s-4*ν*limitClockFactor m₀| ≤C/s := by
  let c := sqrt (1+w^2)
  let q₀ := sqrt (U^2+V^2)/c
  let M := (q₀+2/c)/ν
  have hp : 0<ν := by linarith
  have cp : 0<c := sqrt_pos.mpr (by positivity)
  have qp : 0≤q₀ := div_nonneg (sqrt_nonneg _) cp.le
  have mp : 0<M := div_pos (by positivity) hp
  have k0 := sqrt_pos.mpr hm.1
  have k1 : sqrt m₀<1 := by simpa using sqrt_lt_sqrt hm.1.le hm.2
  have Apos : 0<limitClockFactor m₀ := mul_pos k0 (K_pos _ k0 k1)
  have d := hasDerivAt_sqrt hm.1.ne'
  have differentiable : DifferentiableAt ℝ limitClockFactor m₀ :=
    (d.mul ((hasDerivAt_K _ k0 k1).comp _ d)).differentiableAt
  obtain ⟨L,lp,H⟩ := differentiable.isBigO_sub.exists_pos
  obtain ⟨δ,δp,localBound⟩ := Metric.eventually_nhds_iff.mp H.bound
  let r := min δ 1
  have rp : 0<r := lt_min δp zero_lt_one
  let C := 4*ν*L*M + 2*(limitClockFactor m₀+L)
  refine ⟨1+M/r,M,C,by positivity,mp,by dsimp only [C]; positivity,?_⟩
  intro s scale ε k a sign hk ha inside hU hV
  have hs : 1≤s := by linarith [div_pos mp rp]
  have sp : 0<s := by linarith
  have factor : 0≤firstDirection w k a := div_nonneg (sqrt_nonneg _) (speed_pos k hk.1 hk.2 a).le
  have product : 0<signedDrift ε k a (s*ν)*firstDirection w k a := by change 0<signedU ε w k a (s*ν); rw [hU]; exact mul_pos sp positiveU
  have hq := pos_of_mul_pos_left product factor
  have error := dilation_source_error hw sign hk ha inside hs hn hq hU hV
  change |2*ν*(K k-E k)-q₀| ≤ (q₀+2/c)/s at error
  change 2*ν*completeGap m₀=q₀ at root
  rw [←root] at error
  rw [←mul_sub,abs_mul,abs_of_pos (mul_pos (by norm_num) hp)] at error
  rw [root] at error
  have km : k^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos hk.1,by nlinarith [hk.1,hk.2]⟩
  have inv := dilation_inverse_gap_bound km hm
  rw [show completeGap (k^2)=K k-E k by simp [completeGap,sqrt_sq hk.1.le]] at inv
  have modBound : |k^2-m₀| ≤M/s := by
    unfold M
    rw [div_right_comm,le_div_iff₀ hp]
    exact (by nlinarith only [error, mul_le_mul_of_nonneg_right inv hp.le])
  refine ⟨modBound,?_⟩
  have near : |k^2-m₀|<r := modBound.trans_lt ((div_lt_iff₀ sp).mpr (by
    have := (div_lt_iff₀ rp).mp (show M/r<s by linarith)
    linarith))
  have loc := localBound (show dist (k^2) m₀<δ from near.trans_le (min_le_left ..))
  change |limitClockFactor (k^2)-limitClockFactor m₀| ≤ L*|k^2-m₀| at loc
  have val : limitClockFactor (k^2)=k*K k := by simp [limitClockFactor,sqrt_sq hk.1.le]
  rw [val] at loc
  have small := (le_abs_self (k*K k-limitClockFactor m₀)).trans loc
  have coord : k*K k ≤ limitClockFactor m₀+L := by
    have z := mul_le_mul_of_nonneg_left (near.le.trans (min_le_right ..)) lp.le
    linarith
  have bound := (firstIntegral_strictMono k hk.1 hk.2).monotone ha.2.le
  have pos := (firstIntegral_strictMono k hk.1 hk.2).monotone ha.1.le
  rw [firstIntegral_zero] at pos
  change firstIntegral k a ≤ K k at bound
  have short : |ε*2*k*firstIntegral k a| ≤ 2*(limitClockFactor m₀+L) := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hk.1,abs_of_nonneg pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have unit : |ε|=1 := by rcases sq_eq_one_iff.mp sign with rfl | rfl <;> norm_num
    rw [unit,one_mul]; nlinarith [mul_le_mul_of_nonneg_left bound hk.1.le]
  have diff : signedClock ε k a (s*ν)/s-4*ν*limitClockFactor m₀ =
      4*ν*(k*K k-limitClockFactor m₀)+(ε*2*k*firstIntegral k a)/s := by
    unfold signedClock; field_simp [sp.ne']; ring
  rw [diff]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos (show 0<4*ν by positivity),abs_div,abs_of_pos sp]
  have big := mul_le_mul_of_nonneg_left (loc.trans (mul_le_mul_of_nonneg_left modBound lp.le))
    (show 0≤4*ν by positivity)
  calc _ ≤ 4*ν*(L*(M/s)) + (2*(limitClockFactor m₀+L))/s :=
          add_le_add big (div_le_div_of_nonneg_right short sp.le)
       _ = C/s := by dsimp [C]; ring

end JacobiConcrete.HalfTurn
