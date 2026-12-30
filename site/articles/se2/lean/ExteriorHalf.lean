import SE2Conjugate.ExteriorPeriods

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter
open scoped Topology

/-- The gap accumulated at the quarter period exceeds the maximum
angular factor that enters the exterior endpoint test. -/
theorem exterior_quarter_gap {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    1-sqrt (1-m)<completeGap m := by
  let f := fun t : ℝ => t*FirstCaustic.normalizedLength t/4+sqrt (1-t)
  have mono : StrictMonoOn f (Icc 0 m) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · intro t ht
      have N := (FirstCaustic.normalized_length_analytic (m:=t)
        (by rw [abs_of_nonneg ht.1];exact ht.2.trans_lt hm.2)).continuousAt
      exact (((continuousAt_id.mul N).div_const 4).add
        (continuousAt_const.sub continuousAt_id).sqrt).continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h : t∈Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans hm.2⟩
      have ht1 := sub_pos.mpr h.2
      have sq := sqrt_pos.mpr ht1
      have sqs := sq_sqrt ht1.le
      have lt : sqrt (1-t)<1 := by nlinarith [h.1]
      have sk : sqrt t∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr h.1,by simpa using sqrt_lt_sqrt h.1.le h.2⟩
      have ep : 1≤Floquet.E (sqrt t) := completeSecond_ge_one sk
      have D := ((Seam.drift_derivative h).div_const 4).add
        (((hasDerivAt_id' t).const_sub 1).sqrt ht1.ne')
      have same : f =ᶠ[𝓝 t] (fun z => Seam.cellDrift z/4+sqrt (1-z)) := by
        filter_upwards [Ioo_mem_nhds h.1 h.2] with z hz
        dsimp only [f,Seam.cellDrift]; rw [FirstCaustic.physical_length_factor hz]
      rw [(D.congr_of_eventuallyEq same).deriv]
      have pos := sub_pos.mpr (lt.trans_le ep)
      have eqn : 2*Floquet.E (sqrt t)/(1-t)/4+ -1/(2*sqrt (1-t)) =
          (Floquet.E (sqrt t)-sqrt (1-t))/(2*(1-t)) := by
        field_simp [sq.ne',ht1.ne']; linear_combination 4*sqs
      change 0<2*Floquet.E (sqrt t)/(1-t)/4+ -1/(2*sqrt (1-t))
      rw [eqn];exact div_pos pos (by positivity)
  have H := mono (left_mem_Icc.mpr hm.1.le) (right_mem_Icc.mpr hm.1.le) hm.1
  dsimp only [f] at H
  rw [←FirstCaustic.physical_length_factor hm] at H
  change 0*_ /4+sqrt (1-0)<4*completeGap m/4+sqrt (1-m) at H
  simp only [zero_mul,zero_div,zero_add,sub_zero,sqrt_one] at H
  linarith

/-- Sharp upper bound on the angular product, by a perfect square. -/
theorem exterior_angular_factor {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (B : ℝ) :
    k^2*|cos B| *|sin B| ≤(1-sqrt (1-k^2))*speed k B := by
  let r := sqrt (1-k^2)
  have pos : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have rp : 0<r := sqrt_pos.mpr pos
  have rs : r^2=1-k^2 := sq_sqrt pos.le
  have rl : r<1 := by nlinarith [sq_pos_of_pos hk.1]
  have h : ((1+r)*|cos B| *|sin B|)^2≤speed k B^2 := by
    rw [mul_pow,mul_pow,sq_abs,sq_abs,speed_sq k B hk.1 hk.2]
    have square := sq_nonneg (1-(1+r)*sin B^2)
    rw [show cos B^2=1-sin B^2 by linarith only [sin_sq_add_cos_sq B],
      show k^2=1-r^2 by linarith only [rs]]
    nlinarith only [square]
  have base : (1+r)*|cos B| *|sin B| ≤speed k B := by nlinarith only [h,speed_pos k hk.1 hk.2 B,sq_nonneg ((1+r)*|cos B| *|sin B|-speed k B)]
  have fac : k^2=(1-r)*(1+r) := by nlinarith only [rs]
  change k^2*|cos B| *|sin B| ≤(1-r)*speed k B
  rw [fac]
  nlinarith only [mul_le_mul_of_nonneg_left base (sub_nonneg.mpr rl.le)]

private theorem opposite_sum_bound {u v : ℝ} (opp : u*v≤0) :
    |u+v| ≤max |u| |v| := by
  rcases le_total u 0 with hu|hu <;> rcases le_total v 0 with hv|hv
  · rw [abs_of_nonpos (add_nonpos hu hv),abs_of_nonpos hu,abs_of_nonpos hv]
    rcases (mul_nonneg_of_nonpos_of_nonpos hu hv).lt_or_eq with h|h
    · linarith
    · rcases mul_eq_zero.mp h.symm with rfl|rfl <;> simp
  · rw [abs_le,abs_of_nonpos hu,abs_of_nonneg hv]
    constructor <;> linarith [le_max_left (-u) v,le_max_right (-u) v]
  · rw [abs_le,abs_of_nonneg hu,abs_of_nonpos hv]
    constructor <;> linarith [le_max_left u (-v),le_max_right u (-v)]
  · rcases (mul_nonneg hu hv).lt_or_eq with h|h
    · linarith
    · rcases mul_eq_zero.mp h.symm with rfl|rfl <;> simp

/-- Opposite sine and cosine signs make the ratio strictly interior once
the phase drift exceeds the angular threshold. -/
theorem exterior_opposite_signs {k A B : ℝ} (hk : k∈Ioo (0:ℝ) 1) (opp : cos A*sin A≤0) :
    let q := firstIntegral k A-secondIntegral k A
    let T := Umbilic.geometricTarget k A B
    1-sqrt (1-k^2)<q → |T.2| * |T.1.2| < |T.1.1| := by
  intro q T gap
  let l := 1-sqrt (1-k^2)
  let d := speed k A
  let D := speed k B
  have dp : 0<d := speed_pos k hk.1 hk.2 A
  have Dp : 0<D := speed_pos k hk.1 hk.2 B
  have rad : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have low : 0<l := by dsimp [l];nlinarith only [sq_sqrt rad.le,sq_pos_of_pos hk.1,sqrt_nonneg (1-k^2)]
  have up : l<1 := by dsimp [l];linarith [sqrt_pos.mpr rad]
  have qp := low.trans gap
  have C : |cos A| ≤d := by
    nlinarith only [speed_sq k A hk.1 hk.2,sin_sq_add_cos_sq A,sq_abs (cos A),dp,
      mul_nonneg rad.le (sq_nonneg (sin A)),abs_nonneg (cos A)]
  have small : l*|sin A| <1 := (mul_le_of_le_one_right low.le (abs_sin_le_one A)).trans_lt up
  have H := opposite_sum_bound (u:=cos A*q) (v:=d*sin A)
    (by nlinarith only [mul_nonpos_of_nonpos_of_nonneg opp (mul_pos qp dp).le])
  simp only [abs_mul,abs_of_pos qp,abs_of_pos dp] at H
  have est : l*|sin A| * |cos A*q+d*sin A| <q*d := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left H (mul_nonneg low.le (abs_nonneg _)))
    rw [mul_max_of_nonneg _ _ (mul_nonneg low.le (abs_nonneg (sin A)))]
    apply max_lt
    · calc _ ≤ (l*|sin A|)*(d*q) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right C qp.le) (mul_nonneg low.le (abs_nonneg _))
           _ < q*d := by nlinarith only [mul_lt_mul_of_pos_right small (mul_pos dp qp)]
    · have h := mul_le_of_le_one_right low.le (sin_sq_le_one A)
      nlinarith only [mul_lt_mul_of_pos_left (h.trans_lt gap) dp,sq_abs (sin A),
        show l*d*|sin A|^2=l*d*sin A^2 by rw [sq_abs]]
  have ang := exterior_angular_factor hk B
  change k^2*|cos B| * |sin B| ≤l*D at ang
  dsimp only [T];rw [Umbilic.geometric_target_components hk]
  change |(-k)*sin A*cos B/d| * |k*(-(cos A*q)-d*sin A)*sin B/d| < |q*D/d|
  rw [show -(cos A*q)-d*sin A= -(cos A*q+d*sin A) by ring]
  simp only [abs_div,abs_mul,abs_neg,abs_of_pos dp,abs_of_pos Dp,abs_of_pos qp,abs_of_pos hk.1]
  field_simp [dp.ne']
  nlinarith only [mul_le_mul_of_nonneg_right ang (mul_nonneg (abs_nonneg (sin A)) (abs_nonneg (cos A*q+d*sin A))),mul_lt_mul_of_pos_right est Dp]

/-- For an exterior source, the phase lies strictly in the first half of
the period indexed by its actual floor. -/
theorem exterior_first_half {k A B : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hp : 0≤firstIntegral k A) :
    let T := Umbilic.geometricTarget k A B
    let p := firstIntegral k A
    let n := ⌊p/(2*K k)⌋₊
    0< |T.1.1| /|T.1.2| → |T.1.1| /|T.1.2| < |T.2| →
      2*n*K k<p ∧ p<(2*n+1)*K k := by
  intro T p n hb ext
  let J := core k hk.1 hk.2
  have Kp := K_pos k hk.1 hk.2
  have Pp : 0<2*K k := by positivity
  have lower := (le_div_iff₀ Pp).mp (Nat.floor_le (div_nonneg hp Pp.le))
  have top := (div_lt_iff₀ Pp).mp (Nat.lt_floor_add_one (p/(2*K k)))
  change (n:ℝ)*(2*K k)≤p at lower
  change p<((n:ℝ)+1)*(2*K k) at top
  have sn : J.s p=sin A := by change sin (amplitude k hk.1 hk.2 p)=_;rw [amplitude_integral]
  have cn : J.c p=cos A := by change cos (amplitude k hk.1 hk.2 p)=_;rw [amplitude_integral]
  have epos := hb.trans ext
  have ne : sin A≠0 := by
    intro z; dsimp only [T] at epos
    rw [Umbilic.geometric_target_components hk] at epos
    simp [z] at epos
  have lo : 2*n*K k<p := by
    refine lt_of_le_of_ne (by linarith only [lower]) ?_
    intro eqn
    exact ne (sn.symm.trans (eqn ▸ J.s_even n))
  refine ⟨lo,?_⟩
  by_contra! beyond
  have opp : cos A*sin A≤0 := by
    rcases beyond.eq_or_lt with eqn|strict
    · have h := J.c_odd n
      change J.c ((2*n+1)*K k)=0 at h
      rw [eqn,cn] at h;rw [h,zero_mul]
    · have snsign := J.s_sign n p ⟨lo,by change p<(2*n+2)*K k;linarith only [top]⟩
      have cnsign := J.c_sign n p ⟨strict,by change p<(2*n+3)*K k;linarith only [top,Kp]⟩
      rw [sn] at snsign
      rw [cn,pow_succ] at cnsign
      have neg := mul_pos snsign cnsign
      have unit : ((-1:ℝ)^n)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
      nlinarith only [neg,show ((-1:ℝ)^n)^2*(sin A*cos A)=sin A*cos A by rw [unit,one_mul]]
  have order := J.toJacobiInit.q_monotone (show (2*n+1)*J.K≤p from beyond)
  change (2*n+1)*J.K-J.eps ((2*n+1)*J.K)≤p-J.eps p at order
  rw [J.eps_odd,show J.E=E k from full_E k hk.1 hk.2] at order
  change (2*n+1)*K k-(2*n+1)*E k≤p-secondIntegral k (amplitude k hk.1 hk.2 p) at order
  rw [amplitude_integral] at order
  have gap := exterior_quarter_gap (show k^2∈Ioo (0:ℝ) 1 from ⟨sq_pos_of_pos hk.1,by nlinarith [hk.1,hk.2]⟩)
  unfold completeGap at gap;rw [sqrt_sq hk.1.le] at gap
  have kg := sub_pos.mpr (show E k<K k by simpa only [full_K,full_E,E] using (full k hk.1 hk.2).E_lt_K)
  have rate : 1-sqrt (1-k^2)<p-secondIntegral k A := by nlinarith only [order,gap,mul_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) kg.le]
  have rev := exterior_opposite_signs (B:=B) hk opp rate
  have vp : 0< |T.1.2| := lt_of_le_of_ne (abs_nonneg _) (by intro h;rw [←h,div_zero] at hb;exact lt_irrefl _ hb)
  exact (not_lt_of_ge rev.le) ((div_lt_iff₀ vp).mp ext)

end JacobiConcrete.HalfTurn
