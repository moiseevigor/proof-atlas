import SE2Conjugate.ResidualCorner

noncomputable section
namespace JacobiConcrete.FirstCaustic
open Real Set
open SE2Inverse.Trial.Chart

/-- Symmetric integration recovers the square of the midpoint sine even when
the interval straddles the origin. -/
theorem corner_sine_moment {μ η : ℝ} (hm : μ∈Ioc 0 (2/25)) (he : 0≤η) :
    2*η*sin μ^2 ≤ ∫ t in μ-η..μ+η,sin t^2 := by
  rw [integral_sin_sq]
  have c := cos_pos_of_mem_Ioo (show 2*μ∈Ioo (-(π/2)) (π/2) by constructor <;> linarith [hm.1,hm.2,pi_gt_three])
  have drop := mul_le_mul_of_nonneg_right (sin_le (show 0≤2*η by linarith)) c.le
  have H := sin_add (2*μ) (2*η)
  have G := sin_sub (2*μ) (2*η)
  rw [show 2*μ+2*η=2*(μ+η) by ring,sin_two_mul] at H
  rw [show 2*μ-2*η=2*(μ-η) by ring,sin_two_mul] at G
  have eq : cos (2*μ)=1-2*sin μ^2 := by rw [cos_two_mul'];linarith [sin_sq_add_cos_sq μ]
  rw [eq] at drop H G
  linarith only [drop,H,G]

/-- The coefficient of the complementary quadratic at zero has a definite
sign. The proof uses integrated sine squares rather than a subdivision. -/
theorem corner_negative_constant {k μ η : ℝ} (hk : k∈Ioo 0 1)
    (hm : μ∈Ioc 0 (2/25)) (he : η∈Ioc 0 (1/10)) :
    let a := μ-η; let b := μ+η; let χ := (k*cos a)*(k*cos b)
    let B := 2*k*sin μ*sin η; let W := cornerOffset k a b
    let Q := arcDisplacement k a b; let R := W-(secondIntegral k b-secondIntegral k a)
    k^2*(1-k^2)*B^2/χ^2 < W*(R+bisectorBeta k*Q) := by
  intro a b χ B W Q R
  let m := k^2
  let M := 2*η*sin μ^2
  have ab : a≤b := by dsimp [a,b];linarith [he.1]
  have m0 : 0<m := sq_pos_of_pos hk.1
  have m1 : 0<1-m := by dsimp [m];nlinarith [hk.1,hk.2]
  have cp (x) (hx : x∈Icc a b) : 19/20≤cos x := by
    have strip : |x|≤9/50 := by apply abs_le.mpr;dsimp [a,b] at hx;constructor <;> linarith [hx.1,hx.2,hm.1,hm.2,he.2]
    nlinarith [sq_le_sq' (abs_le.mp strip).1 (abs_le.mp strip).2,one_sub_sq_div_two_le_cos (x:=x)]
  have ds (x) : speed k x≤1 := by nlinarith only [speed_sq k x hk.1 hk.2,sq_nonneg (k*sin x),speed_pos k hk.1 hk.2 x]
  have cs (x) : cos x≤speed k x := by
    nlinarith only [speed_sq k x hk.1 hk.2,sin_sq_add_cos_sq x,speed_pos k hk.1 hk.2 x,
      mul_nonneg m1.le (sq_nonneg (sin x)),sq_nonneg (speed k x-cos x)]
  have ca := cp a ⟨le_rfl,ab⟩;have cb := cp b ⟨ab,le_rfl⟩
  have ch : 9/10*m≤χ := by
    have v := mul_le_mul ca cb (by norm_num) (by linarith)
    dsimp [χ,m];nlinarith only [mul_le_mul_of_nonneg_left v (sq_nonneg k),sq_nonneg k]
  have sinC : Continuous (fun t : ℝ => sin t^2) := continuous_sin.pow 2
  have tC : ContinuousOn (fun t => tan t^2/speed k t) (Icc a b) := fun t ht =>
    (((hasDerivAt_tan (by linarith [cp t ht] : cos t≠0)).continuousAt.pow 2).div
      (speed_continuous k).continuousAt (speed_pos k hk.1 hk.2 t).ne').continuousWithinAt
  have T := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) ab (sinC.intervalIntegrable _ _)
    (tC.intervalIntegrable_of_Icc ab) (fun x hx => by
      apply (le_div_iff₀ (speed_pos k hk.1 hk.2 x)).mpr
      apply (mul_le_of_le_one_right (sq_nonneg (sin x)) (ds x)).trans
      rw [tan_eq_sin_div_cos,div_pow];apply (le_div_iff₀ (sq_pos_of_pos (by linarith [cp x hx]))).mpr
      exact mul_le_of_le_one_right (sq_nonneg _) (cos_sq_le_one x))
  have p := corner_sine_moment hm he.1.le
  have ident := corner_offset_integral hk ab (a:=a) (b:=b) (by dsimp [a];linarith [hm.1,he.2,pi_gt_three]) (by dsimp [b];linarith [hm.2,he.2,pi_gt_three])
  have rb : (1-m)*M≤R := by
    change (1-m)*M≤cornerOffset k a b-(secondIntegral k b-secondIntegral k a)
    rw [ident];exact mul_le_mul_of_nonneg_left (p.trans T) m1.le
  have qc : Continuous (fun x => m*sin x^2/speed k x) := Continuous.div (by fun_prop) (speed_continuous k) (fun x => (speed_pos k hk.1 hk.2 x).ne')
  have qint := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) ab ((continuous_const.mul sinC).intervalIntegrable _ _) (qc.intervalIntegrable _ _) (f:=fun x => m*sin x^2)
    (fun x _ => (le_div_iff₀ (speed_pos k hk.1 hk.2 x)).mpr (mul_le_of_le_one_right (mul_nonneg m0.le (sq_nonneg _)) (ds x)))
  rw [intervalIntegral.integral_const_mul] at qint
  have qb : m*M≤Q := (mul_le_mul_of_nonneg_left p m0.le).trans (qint.trans_eq (arc_density hk a b).symm)
  have ec := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) ab (continuous_const.intervalIntegrable _ _) ((speed_continuous k).intervalIntegrable _ _)
    (f:=fun _ => (19/20:ℝ)) (fun x hx => (cp x hx).trans (cs x))
  rw [intervalIntegral.integral_const,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_secondIntegral k t) ((speed_continuous k).intervalIntegrable _ _)] at ec
  simp only [smul_eq_mul] at ec
  have sm := sin_pos_of_pos_of_lt_pi hm.1 (by linarith [pi_gt_three,hm.2])
  have se := sin_pos_of_pos_of_lt_pi he.1 (by linarith [pi_gt_three,he.2])
  have M0 : 0<M := mul_pos (mul_pos (by norm_num) he.1) (sq_pos_of_pos sm)
  have w : 3/2*η≤W := by
    change W-(secondIntegral k b-secondIntegral k a)=_ at ident
    have rr : 0≤R := (mul_pos m1 M0).le.trans rb
    change 0≤W-(secondIntegral k b-secondIntegral k a) at rr
    have span : b-a=2*η := by dsimp [a,b];ring
    rw [span] at ec;linarith [he.1]
  obtain ⟨_,bp,ratio⟩ := corner_period_bounds hk
  have bracket : 2*(1-m)*M ≤ R+bisectorBeta k*Q := by
    nlinarith only [rb,mul_le_mul_of_nonneg_left qb bp.le,mul_le_mul_of_nonneg_right ratio M0.le]
  have rhs := mul_le_mul w bracket (by positivity) (by linarith [he.1])
  have bb : B^2≤4*m*sin μ^2*η^2 := by
    have le := mul_self_le_mul_self se.le (sin_le he.1.le)
    dsimp [B,m];nlinarith only [mul_le_mul_of_nonneg_left le (mul_nonneg (sq_nonneg k) (sq_nonneg (sin μ)))]
  have c0 : 0<χ := (by positivity : 0<9/10*m).trans_le ch
  have c2 := mul_self_le_mul_self (show 0≤9/10*m by positivity) ch
  have scale : 0<(1-m)*sin μ^2*η^2 := mul_pos (mul_pos m1 (sq_pos_of_pos sm)) (sq_pos_of_pos he.1)
  have up : m*(1-m)*B^2/χ^2≤5*((1-m)*sin μ^2*η^2) := by
    apply (div_le_iff₀ (sq_pos_of_pos c0)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left bb (mul_pos m0 m1).le,
      mul_le_mul_of_nonneg_right c2 scale.le,mul_pos (sq_pos_of_pos m0) scale]
  change m*(1-m)*B^2/χ^2<_
  dsimp only [M] at rhs
  linarith only [up,rhs,scale]

/-- For an upward-opening shifted quadratic negative at zero the rationalized
root is positive; the other root is strictly negative. -/
theorem corner_stable_roots {β b W B c : ℝ} (beta : 0<β) (lin : 0<b)
    (negative : β*W^2-b*W+c*B^2<0) :
    let D := b^2-4*β*c*B^2
    let plus := W+B^2*(-2*c/(b+sqrt D))
    let minus := W+(-b-sqrt D)/(2*β)
    0<D ∧ minus<0 ∧ 0<plus ∧ ∀ A : ℝ,
      (β*(A-W)^2+b*(A-W)+c*B^2=0 ↔ A=minus ∨ A=plus) := by
  intro D plus minus
  have large : (2*β*W-b)^2<D := by
    dsimp [D];nlinarith only [mul_neg_of_pos_of_neg beta negative]
  have dp : 0<D := (sq_nonneg _).trans_lt large
  let s := sqrt D
  have sp : 0<s := sqrt_pos.mpr dp
  have ss : s^2=D := sq_sqrt dp.le
  have abslt : |2*β*W-b|<s := by
    apply (sq_lt_sq.mp (large.trans_le ss.ge)).trans_le (le_of_eq (abs_of_pos sp))
  have signs := abs_lt.mp abslt
  have den : 0<b+s := add_pos lin sp
  have rational : B^2*(-2*c/(b+s))=(-b+s)/(2*β) := by
    field_simp [den.ne',beta.ne'];dsimp [D] at ss;linarith only [ss]
  change 0<D ∧ W+(-b-s)/(2*β)<0 ∧ 0<W+B^2*(-2*c/(b+s)) ∧ _
  rw [rational]
  have tw : 0<2*β := by positivity
  refine ⟨dp,?_,?_,?_⟩
  · have H := (div_lt_iff₀ tw).mpr (show -b-s< -W*(2*β) by linarith [signs.2])
    linarith
  · have H := (lt_div_iff₀ tw).mpr (show -W*(2*β)< -b+s by linarith [signs.1])
    linarith
  · intro A
    have idn : (2*β*(A-W)+b-s)*(2*β*(A-W)+b+s)=4*β*(β*(A-W)^2+b*(A-W)+c*B^2) := by
      dsimp [D] at ss;linear_combination -ss
    change _ ↔ A=W+(-b-s)/(2*β) ∨ A=W+B^2*(-2*c/(b+s))
    rw [rational]
    constructor
    · intro root
      rw [root,mul_zero,mul_eq_zero] at idn
      rcases idn with h|h
      · right;apply (sub_eq_iff_eq_add').mp;apply (eq_div_iff tw.ne').mpr;linarith
      · left;apply (sub_eq_iff_eq_add').mp;apply (eq_div_iff tw.ne').mpr;linarith
    · rintro (rfl|rfl) <;> field_simp [beta.ne'] <;> dsimp [D] at ss <;> linear_combination ss

/-- Exact factorization of the regular level numerator at endpoint
amplitudes, valid for every longitudinal coordinate including zero. -/
theorem corner_polynomial_identity {k a b : ℝ} (hk : k∈Ioo 0 1)
    (ca : cos a≠0) (cb : cos b≠0) (A : ℝ) :
    let S := -cornerOffset k a b; let B := k*cos a-k*cos b; let χ := (k*cos a)*(k*cos b)
    let Δ := secondIntegral k b-secondIntegral k a; let Q := arcDisplacement k a b
    cornerNumerator k A a b= -χ*((A-S)*(S+Δ+bisectorBeta k*(A-Q))+k^2*(1-k^2)*B^2/χ^2) := by
  intro S B χ Δ Q
  let c := k*cos a; let d := k*cos b; let u := k*sin a; let v := k*sin b
  let f := speed k a; let g := speed k b
  let Γ := d*u*f-c*v*g
  let lam := χ*(4*k^2-2-c^2-d^2)+2*(k^2*(1-k^2)-u*f*v*g)
  have circ (x : ℝ) : (k*cos x)^2+(k*sin x)^2=k^2 := by linear_combination k^2*sin_sq_add_cos_sq x
  have rot (x : ℝ) : (speed k x)^2+(k*sin x)^2=1 := by rw [speed_sq k x hk.1 hk.2];ring
  have idn : Γ^2-k^2*(1-k^2)*B^2=χ*lam := critical_numerator_factor (circ a) (circ b) (rot a) (rot b)
  have non : χ≠0 := mul_ne_zero (mul_ne_zero hk.1.ne' ca) (mul_ne_zero hk.1.ne' cb)
  have off : χ*S=Γ := by
    dsimp [χ,S,cornerOffset,Γ,c,d,u,v,f,g];simp only [tan_eq_sin_div_cos];field_simp;ring
  change lam-A*Γ-(χ*A-Γ)*(Δ+bisectorBeta k*(A-Q))=_
  rw [←off] at idn ⊢
  field_simp [non];linear_combination -idn

/-- Shifting each end by half a period swaps the short and complementary
increments. Both formulas refer to ordered amplitudes. -/
theorem corner_complement_reflection {k : ℝ} (hk : k∈Ioo 0 1) (a b : ℝ) :
    secondIntegral k (a+π)-secondIntegral k (b-π)=4*Floquet.E k-(secondIntegral k b-secondIntegral k a) ∧
    arcDisplacement k (b-π) (a+π)=Floquet.length k-arcDisplacement k a b := by
  have shift (v : ℝ) : secondIntegral k (v+π)=secondIntegral k v+2*Floquet.E k := by
    have per : Function.Periodic (speed k) π := fun t => by simp [speed]
    have h := per.intervalIntegral_add_eq_add 0 v (speed_continuous k).intervalIntegrable
    have H := intervalIntegral.integral_comp_sub_left (a:=0) (b:=π/2) (speed k) π
    have sym : (fun x => speed k (π-x))=speed k := by funext x;simp [speed]
    rw [sym,sub_zero,show π-π/2=π/2 by ring] at H
    have add := intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
      ((speed_continuous k).intervalIntegrable 0 (π/2)) ((speed_continuous k).intervalIntegrable (π/2) π)
    unfold secondIntegral Floquet.E;unfold secondIntegral;simp at h;linarith
  have E := shift (b-π);have F := Winding.integral_half_shift hk (b-π)
  rw [sub_add_cancel] at E F
  refine ⟨by linarith [shift a],?_⟩
  unfold arcDisplacement Floquet.length
  linarith [shift a,Winding.integral_half_shift hk a]

/-- At fixed endpoint parameters the complementary critical polynomial has
one strictly negative and one strictly positive root for every 0 < k < 1. -/
theorem corner_opposite_roots {k μ η : ℝ} (hk : k∈Ioo 0 1)
    (hm : μ∈Ioc 0 (2/25)) (he : η∈Ioc 0 (1/10)) :
    let a := μ-η; let e := μ+η; let χ := (k*cos a)*(k*cos e)
    let B := 2*k*sin μ*sin η; let W := cornerOffset k a e
    let Q := arcDisplacement k a e; let R := W-(secondIntegral k e-secondIntegral k a)
    let β := bisectorBeta k; let b := R+β*(W+Q); let c := k^2*(1-k^2)/χ^2
    let D := b^2-4*β*c*B^2; let plus := W+B^2*(-2*c/(b+sqrt D)); let minus := W+(-b-sqrt D)/(2*β)
    0<b ∧ 0<D ∧ minus<0 ∧ 0<plus ∧ ∀ A : ℝ,
      cornerNumerator k A (e-π) (a+π)=0 ↔ A=minus ∨ A=plus := by
  intro a e χ B W Q R β b c D plus minus
  have cp (x : ℝ) (hx : x∈Icc a e) : 0<cos x := by
    apply cos_pos_of_mem_Ioo;dsimp [a,e] at hx;constructor <;> linarith [hx.1,hx.2,pi_gt_three,hm.1,hm.2,he.1,he.2]
  have span : a≤e := by dsimp [a,e];linarith [he.1]
  have ca := cp a ⟨le_rfl,span⟩;have ce := cp e ⟨span,le_rfl⟩
  have cx : χ≠0 := mul_ne_zero (mul_ne_zero hk.1.ne' ca.ne') (mul_ne_zero hk.1.ne' ce.ne')
  have beta := (corner_period_bounds hk).2.1
  obtain ⟨q0,_,t0,_,w0,_,B0,_⟩ := corner_arc_bounds hk hm he
  have rem : 0≤R := by
    change 0≤cornerOffset k a e-(secondIntegral k e-secondIntegral k a)
    rw [corner_offset_integral hk span (by dsimp [a];linarith [hm.1,he.2,pi_gt_three]) (by dsimp [e];linarith [hm.2,he.2,pi_gt_three])]
    exact mul_nonneg (by nlinarith [hk.1,hk.2]) t0
  have bp : 0<b := add_pos_of_nonneg_of_pos rem (mul_pos beta (add_pos_of_pos_of_nonneg w0 q0))
  have neg := corner_negative_constant hk hm he
  change k^2*(1-k^2)*B^2/χ^2<W*(R+β*Q) at neg
  have z : β*W^2-b*W+c*B^2<0 := by
    dsimp only [b,c];rw [show k^2*(1-k^2)/χ^2*B^2=k^2*(1-k^2)*B^2/χ^2 by ring];linarith only [neg]
  obtain ⟨dp,sm,sp,roots⟩ := corner_stable_roots beta bp z
  refine ⟨bp,dp,sm,sp,fun A => ?_⟩
  have H := corner_polynomial_identity hk (a:=e-π) (b:=a+π) (by simpa using ce.ne') (by simpa using ca.ne') A
  have inc := corner_complement_reflection hk a e
  have off : -cornerOffset k (e-π) (a+π)=W := by simp [W,cornerOffset,speed,tan_eq_sin_div_cos]
  have bval : k*cos (e-π)-k*cos (a+π)=B := by simp [B,a,e,cos_sub,cos_add];ring
  have ch : (k*cos (e-π))*(k*cos (a+π))=χ := by simp [χ];ring
  have lp : 0<Floquet.length k := ((mul_pos pi_pos (sq_pos_of_pos hk.1)).trans_le (corner_period_bounds hk).1)
  have mult : β*Floquet.length k=4*Floquet.E k := div_mul_cancel₀ _ lp.ne'
  dsimp only at H
  rw [off,bval,ch,inc.1,inc.2,←mult] at H
  have eq : cornerNumerator k A (e-π) (a+π)= -χ*(β*(A-W)^2+b*(A-W)+c*B^2) := by
    rw [H];dsimp only [b,R,c,Q,β];ring
  rw [eq,mul_eq_zero_iff_left (neg_ne_zero.mpr cx)]
  exact roots A

/-- Only the positive algebraic branch can give a positive longitudinal
coordinate at a stationary point of the physical fixed-target chart. -/
theorem corner_physical_branch (I : SE2Inverse.Trial) {t μ η : ℝ} (low : -(π/2)<t/2)
    (high : t/2<π/2) (adm : (angleTrial I t).Admissible) (hm : μ∈Ioc 0 (2/25)) (he : η∈Ioc 0 (1/10)) :
    let T := angleTrial I t; let k := sqrt T.m; let a := μ-η; let e := μ+η
    let χ := (k*cos a)*(k*cos e); let B := 2*k*sin μ*sin η; let W := cornerOffset k a e
    let β := bisectorBeta k; let c := k^2*(1-k^2)/χ^2
    let b := W-(secondIntegral k e-secondIntegral k a)+β*(W+arcDisplacement k a e)
    let plus := W+B^2*(-2*c/(b+sqrt (b^2-4*β*c*B^2)))
    0<T.A → k*sin (e-π)=T.z/T.h → k*cos (e-π)=T.f → k*sin (a+π)=T.D/T.h → k*cos (a+π)=T.g →
      (deriv (fun q => I.slopeLevel (angleTrial I q).z) t=0 ↔ T.A=plus) := by
  intro T k a e χ B W β c b plus pos sa ca sb cb
  have cl : 0<cos a := cos_pos_of_mem_Ioo ⟨by dsimp [a];linarith [hm.1,he.2,pi_gt_three],by dsimp [a];linarith [hm.2,he.1,pi_gt_three]⟩
  have cr : 0<cos e := cos_pos_of_mem_Ioo ⟨by dsimp [e];linarith [hm.1,he.1,pi_gt_three],by dsimp [e];linarith [hm.2,he.2,pi_gt_three]⟩
  have phys := corner_physical_coordinates I low high adm (a:=e-π) (b:=a+π)
    (by dsimp [a,e];constructor <;> linarith [he.1,he.2,pi_gt_three]) sa ca sb cb
    (by simpa using cr.ne') (by simpa using cl.ne')
  obtain ⟨_,_,neg,_,roots⟩ := corner_opposite_roots (T.modulus_mem adm) hm he
  apply phys.1.trans
  rw [roots T.A,or_iff_right (ne_of_gt (neg.trans pos))]

end JacobiConcrete.FirstCaustic
