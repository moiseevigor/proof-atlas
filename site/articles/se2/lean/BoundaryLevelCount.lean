import SE2Conjugate.SeamCellCount
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
namespace SE2Inverse.Boundary
open Real Set Filter Topology

/-- A rising half-branch attains every value between its finite limit
and its maximum. The limit at infinity is excluded. -/
theorem rising_half_range {f : ℝ → ℝ} {a L : ℝ} (C : Continuous f)
    (inc : StrictMonoOn f (Iic a)) (lim : Tendsto f atBot (𝓝 L)) :
    f '' Iic a = Ioc L (f a) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have low : L ≤ f (x-1) := by
      apply le_of_tendsto lim
      filter_upwards [eventually_le_atBot (x-1)] with t ht
      exact inc.monotoneOn (ht.trans (by change x-1≤a; linarith [show x≤a from hx])) (by change x-1≤a; linarith [show x≤a from hx]) ht
    exact ⟨low.trans_lt (inc (by change x-1≤a;linarith [show x≤a from hx]) hx (by linarith)),inc.monotoneOn hx (mem_Iic.mpr le_rfl) hx⟩
  · intro hy
    obtain ⟨b,hb,hv⟩ := ((eventually_le_atBot a).and (lim.eventually_lt_const hy.1)).exists
    obtain ⟨x,hx,eq⟩ := intermediate_value_Icc hb C.continuousOn ⟨hv.le,hy.2⟩
    exact ⟨x,hx.2,eq⟩

/-- Count actual scalar parameters with a nonnegative integer level.
The peak belongs to the left half, so an integral maximum appears once. -/
theorem boundary_integer_count {f : ℝ → ℝ} {a : ℝ} (C : Continuous f)
    (inc : StrictMonoOn f (Iic a)) (dec : StrictAntiOn f (Ici a))
    (left : Tendsto f atBot (𝓝 (-(1/2):ℝ))) (right : Tendsto f atTop (𝓝 0))
    (pos : 0 < f a) :
    {z : ℝ | ∃ n : ℕ, f z=n}.encard =
      ((2*⌊f a⌋₊+1-(if (⌊f a⌋₊:ℝ)=f a then 1 else 0) : ℕ) : ℕ∞) := by
  classical
  let M := f a
  let N := ⌊M⌋₊
  let D := if (N:ℝ)=M then N-1 else N
  let A := {z : ℝ | ∃ n : ℕ, f z=n}
  have L := rising_half_range C inc left
  have negInc : StrictMonoOn (fun t => f (-t)) (Iic (-a)) := by
    intro x hx y hy xy
    exact dec (by change a≤ -y;linarith [show y≤ -a from hy]) (by change a≤ -x;linarith [show x≤ -a from hx]) (neg_lt_neg xy)
  have mirror := rising_half_range (C.comp continuous_neg) negInc (right.comp tendsto_neg_atBot_atTop)
  change (fun t => f (-t)) '' Iic (-a) = Ioc 0 (f (-(-a))) at mirror
  have R : f '' Ioi a = Ioo 0 M := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      have h : f z ∈ (fun t => f (-t)) '' Iic (-a) := ⟨-z,mem_Iic.mpr (neg_le_neg (show a<z from hz).le),by simp⟩
      rw [mirror] at h
      exact ⟨h.1,dec (mem_Ici.mpr le_rfl) (mem_Ici.mpr (show a<z from hz).le) hz⟩
    · intro hy
      have h : y∈Ioc 0 ((fun t => f (-t)) (-a)) := ⟨hy.1,by simpa [M] using hy.2.le⟩
      rw [←mirror] at h
      obtain ⟨t,ht,eq⟩ := h
      refine ⟨-t,?_,eq⟩
      change a< -t
      have ne : -t≠a := by intro e;change f (-t)=y at eq;rw [e] at eq;exact hy.2.ne (eq.symm)
      exact lt_of_le_of_ne (by linarith [show t≤ -a from ht]) ne.symm
  have less (n : ℕ) : (n:ℝ)<M ↔ n≤D := by
    have last : (N:ℝ)≤M := Nat.floor_le pos.le
    by_cases hit : (N:ℝ)=M
    · have nz : 0<N := by
        apply Nat.pos_of_ne_zero
        intro eq
        have hm : 0 < (N:ℝ) := hit.symm ▸ pos
        simp [eq] at hm
      simp only [D,if_pos hit,←hit,Nat.cast_lt];omega
    · simp only [D,if_neg hit]
      exact ⟨fun h => Nat.le_floor h.le,fun h => (Nat.cast_le.mpr h).trans_lt (lt_of_le_of_ne last hit)⟩
  have branch {B V : Set ℝ} (img : f '' B = V) (inj : InjOn f B)
      {S : Finset ℕ} (allowed : ∀ n : ℕ, (n:ℝ)∈V ↔ n∈S) :
      (A ∩ B).encard = S.card := by
    have im : f '' (A ∩ B) = (fun n : ℕ => (n:ℝ)) '' (S : Set ℕ) := by
      ext y
      constructor
      · rintro ⟨z,⟨⟨n,eq⟩,hz⟩,rfl⟩
        exact ⟨n,(allowed n).mp (img ▸ ⟨z,hz,eq⟩),eq.symm⟩
      · rintro ⟨n,hn,rfl⟩
        obtain ⟨z,hz,eq⟩ := img.symm ▸ (allowed n).mpr hn
        exact ⟨z,⟨⟨n,eq⟩,hz⟩,eq⟩
    rw [← (inj.mono inter_subset_right).encard_image,im,(Nat.cast_injective (R:=ℝ)).encard_image]
    simp
  have lc := branch (B:=Iic a) L inc.injOn (S:=Finset.range (N+1)) (by
    intro n;simp only [mem_Ioc,Finset.mem_range,Nat.lt_succ_iff]
    exact ⟨fun h => Nat.le_floor h.2,fun h => ⟨by linarith [Nat.cast_nonneg (α:=ℝ) n], (Nat.le_floor_iff pos.le).mp h⟩⟩)
  have rc := branch (B:=Ioi a) R (dec.injOn.mono Ioi_subset_Ici_self) (S:=Finset.Icc 1 D) (by
    intro n;simp only [mem_Ioo,Finset.mem_Icc,less,Nat.cast_pos];omega)
  have union : A=(A ∩ Iic a) ∪ (A ∩ Ioi a) := by ext z;simp only [mem_union,mem_inter_iff,mem_Iic,mem_Ioi];grind
  have dis : Disjoint (A ∩ Iic a) (A ∩ Ioi a) := disjoint_left.mpr fun z h k => (show a<z from k.2).not_ge h.2
  change A.encard = _
  rw [union,encard_union_eq dis,lc,rc,Finset.card_range,Nat.card_Icc]
  change ((N+1:ℕ):ℕ∞)+((D+1-1:ℕ):ℕ∞)=((2*N+1-(if (N:ℝ)=M then 1 else 0):ℕ):ℕ∞)
  rw [←Nat.cast_add]
  congr 1
  dsimp only [D]
  split_ifs with hit
  · have nz : N≠0 := by intro z;have hm : 0 < (N:ℝ) := hit.symm ▸ pos;simp [z] at hm
    omega
  · omega

/-- The integer correction costs strictly less than one unit relative to
twice the peak height, including at a peak lying on an integer level. -/
theorem boundary_rounding_error {M : ℝ} (pos : 0<M) :
    let N := ⌊M⌋₊
    let count := 2*N+1-(if (N:ℝ)=M then 1 else 0)
    |(count:ℝ)-2*M|<1 := by
  intro N count
  have above : M < (N:ℝ)+1 := Nat.lt_floor_add_one M
  have below : (N:ℝ)≤M := Nat.floor_le pos.le
  by_cases hit : (N:ℝ)=M
  · have eq : count=2*N := by simp [count,if_pos hit]
    rw [eq,Nat.cast_mul,Nat.cast_ofNat,hit,sub_self,abs_zero];norm_num
  · have strict := lt_of_le_of_ne below hit
    simp only [count,if_neg hit,Nat.sub_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- The parameter d is held fixed inside the integral, as in the
boundary chart. -/
def boundaryG (d z : ℝ) :=
  ∫ v in (0:ℝ)..z, sqrt (1-d*cosh v^2/cosh z^2)

private theorem boundaryG_pos_bound {d z : ℝ} (hd : d∈Icc 0 1) (hz : 0≤z) :
    |boundaryG d z-z| ≤ d := by
  let h := fun v : ℝ => d*cosh v^2/cosh z^2
  let g := fun v : ℝ => sqrt (1-h v)
  let b := fun v : ℝ => d*(cosh v^2+sinh v^2)/cosh z^2
  have hc : Continuous h := by dsimp [h];fun_prop
  have gc : Continuous g := by dsimp [g];fun_prop
  have bc : Continuous b := by dsimp [b];fun_prop
  have bounds (v : ℝ) (hv : v∈Icc 0 z) : 0≤1-g v ∧ 1-g v≤b v := by
    have le : cosh v ≤ cosh z := cosh_le_cosh.mpr (by simpa [abs_of_nonneg hv.1,abs_of_nonneg hz] using hv.2)
    have hpos : 0 ≤ h v := by dsimp [h]; positivity [hd.1]
    have hle : h v ≤ 1 := by
      apply (div_le_iff₀ (sq_pos_of_pos (cosh_pos z))).mpr
      nlinarith [mul_le_mul_of_nonneg_right hd.2 (sq_nonneg (cosh v)),sq_le_sq' (by linarith [cosh_pos v,cosh_pos z]) le]
    have sq := sq_sqrt (sub_nonneg.mpr hle)
    have gp : 0≤g v := sqrt_nonneg _
    change g v^2=1-h v at sq
    have gu : g v≤1 := by nlinarith
    have hb : h v≤b v := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [mul_nonneg hd.1 (sq_nonneg (sinh v))]
    constructor <;> nlinarith [mul_nonneg gp (sub_nonneg.mpr gu)]
  have deficit : (∫ v in (0:ℝ)..z, 1-g v)=z-boundaryG d z := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (gc.intervalIntegrable _ _)]
    simp [boundaryG,g,h]
  have low := intervalIntegral.integral_nonneg (μ:=MeasureTheory.volume) hz (fun v hv => (bounds v hv).1)
  have high := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) hz ((continuous_const.sub gc).intervalIntegrable _ _) (bc.intervalIntegrable _ _) (fun v hv => (bounds v hv).2)
  have area : (∫ v in (0:ℝ)..z, b v)=d*tanh z := by
    have db (v : ℝ) : HasDerivAt (fun t => d*(sinh t*cosh t)/cosh z^2) (b v) v := by
      apply ((((hasDerivAt_sinh v).mul (hasDerivAt_cosh v)).const_mul d).div_const _).congr_deriv
      dsimp [b];ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => db v) (bc.intervalIntegrable _ _)]
    simp [tanh_eq_sinh_div_cosh];field_simp [(cosh_pos z).ne']
  change (∫ v in (0:ℝ)..z, 1-g v) ≤ ∫ v in (0:ℝ)..z, b v at high
  rw [deficit] at low high
  rw [area] at high
  rw [abs_of_nonpos (by linarith)]
  linarith [mul_le_mul_of_nonneg_left (tanh_lt_one z).le hd.1]

/-- A direct uniform bound on the integral remainder needs no series
expansion and applies also when d varies with the outer coordinate. -/
theorem boundary_integral_error {d : ℝ} (hd : d∈Icc 0 1) (z : ℝ) :
    |boundaryG d z-z|≤d := by
  rcases le_total 0 z with h|h
  · exact boundaryG_pos_bound hd h
  · have odd : boundaryG d (-z)= -boundaryG d z := by
      dsimp [boundaryG]
      rw [cosh_neg,←intervalIntegral.integral_symm]
      have E := intervalIntegral.integral_comp_neg (f:=fun v => sqrt (1-d*cosh v^2/cosh z^2)) (a:=z) (b:=0)
      simpa using E.symm
    have est := boundaryG_pos_bound hd (neg_nonneg.mpr h)
    rw [odd,show -boundaryG d z - -z = -(boundaryG d z-z) by ring,abs_neg] at est
    exact est

/-- At every radius R > 2 the chart parameter obeys a uniform explicit
bound, yielding the integral contribution at order R⁻². -/
theorem chart_integral_error {R α : ℝ} (large : 2<R) (z : ℝ) :
    let J := sqrt (R^2+2*R*tanh z+1)
    let d := cos α^2/(cos α^2+(sin α+J)^2)
    |boundaryG d z-z| ≤ 1/(R-2)^2 := by
  intro J d
  have rad : (R-1)^2 ≤ R^2+2*R*tanh z+1 := by
    nlinarith [mul_nonneg (show 0≤R by linarith) (show 0≤1+tanh z by linarith [neg_one_lt_tanh z])]
  have Jsq : J^2=R^2+2*R*tanh z+1 := sq_sqrt ((sq_nonneg _).trans rad)
  have Jp : 0≤J := sqrt_nonneg _
  have jl : R-1≤J := by nlinarith
  have den : (R-2)^2 ≤ cos α^2+(sin α+J)^2 := by
    have H : R-2≤sin α+J := by linarith [neg_one_le_sin α]
    nlinarith [sq_le_sq' (by linarith) H,sq_nonneg (cos α)]
  have dp := (sq_pos_of_pos (sub_pos.mpr large)).trans_le den
  have ok : d∈Icc 0 1 := ⟨div_nonneg (sq_nonneg _) dp.le,(div_le_iff₀ dp).mpr (by nlinarith [sq_nonneg (sin α+J)])⟩
  apply (boundary_integral_error ok z).trans
  apply (div_le_div_iff₀ dp (sq_pos_of_pos (sub_pos.mpr large))).mpr
  nlinarith [mul_le_mul_of_nonneg_right (show cos α^2≤1 by nlinarith [sin_sq_add_cos_sq α,sq_nonneg (sin α)]) (sq_nonneg (R-2))]

end SE2Inverse.Boundary
