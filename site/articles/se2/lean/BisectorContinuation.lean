import SE2Conjugate.BisectorBoundary
import SE2Conjugate.AnalyticElliptic
import SE2Conjugate.CompactTargetErrors

noncomputable section
namespace JacobiConcrete.FirstCaustic
open Real Set
open SE2Inverse.Trial.Chart
open scoped Topology ContDiff

/-- Undivided stationarity numerator for endpoint angles μ−η and μ+η.
The modulus parameter in the elliptic primitives is k, with m = k². -/
def bisectorFamily (μ k η A : ℝ) :=
  let p := μ-η
  let q := μ+η
  let E := secondIntegral k q-secondIntegral k p
  let Q := firstIntegral k q-firstIntegral k p-E
  regularLevelNumerator (k^2) A (k*sin p) (k*cos p) (speed k p)
    (k*sin q) (k*cos q) (speed k q) (E+bisectorBeta k*(A-Q))

private theorem primitives_odd (k a : ℝ) :
    firstIntegral k (-a)= -firstIntegral k a ∧ secondIntegral k (-a)= -secondIntegral k a := by
  have negI (f : ℝ→ℝ) (even : ∀ x, f (-x)=f x) :
      (∫ x in (0:ℝ)..-a, f x)= -(∫ x in (0:ℝ)..a, f x) := by
    rw [←intervalIntegral.integral_symm]
    simpa [even] using (intervalIntegral.integral_comp_neg (f:=f) (a:=a) (b:=(0:ℝ))).symm
  exact ⟨negI (weight k) (by intro x;simp [weight,speed]),negI (speed k) (by intro x;simp [speed])⟩

theorem bisector_family_zero (k η A : ℝ) : bisectorFamily 0 k η A=bisectorNumerator k η A := by
  unfold bisectorFamily bisectorNumerator
  simp only [zero_sub,zero_add,sin_neg,cos_neg,mul_neg,(primitives_odd k η).1,(primitives_odd k η).2]
  have sp : speed k (-η)=speed k η := by simp [speed]
  rw [sp];congr 1;unfold bisectorResidual;ring

theorem bisector_family_even (μ k η A : ℝ) : bisectorFamily (-μ) k η A=bisectorFamily μ k η A := by
  unfold bisectorFamily regularLevelNumerator
  rw [show -μ-η= -(μ+η) by ring,show -μ+η= -(μ-η) by ring]
  simp only [sin_neg,cos_neg,(primitives_odd k _).1,(primitives_odd k _).2]
  have sp (x) : speed k (-x)=speed k x := by simp [speed]
  simp only [sp];ring

def bisectorLeading (μ k η : ℝ) := -bisectorBeta k*(k*cos (μ-η))*(k*cos (μ+η))
def bisectorLinear (μ k η : ℝ) := bisectorFamily μ k η 1-bisectorFamily μ k η 0-bisectorLeading μ k η

theorem bisector_family_polynomial (μ k η A : ℝ) :
    bisectorFamily μ k η A=bisectorLeading μ k η*A^2+bisectorLinear μ k η*A+bisectorFamily μ k η 0 := by
  unfold bisectorLinear bisectorLeading bisectorFamily regularLevelNumerator;ring

private abbrev Params := ℝ×ℝ×ℝ
private theorem coefficients_smooth {z : Params} (hk : z.2.1∈Ioo 0 1) :
    ContDiffAt ℝ 2 (fun t : Params => bisectorLeading t.1 t.2.1 t.2.2) z ∧
    ContDiffAt ℝ 2 (fun t : Params => bisectorLinear t.1 t.2.1 t.2.2) z ∧
    ContDiffAt ℝ 2 (fun t : Params => bisectorFamily t.1 t.2.1 t.2.2 0) z := by
  let k := fun t : Params => t.2.1
  let p := fun t : Params => t.1-t.2.2
  let q := fun t : Params => t.1+t.2.2
  have kr : ContDiffAt ℝ 2 k z := by dsimp [k];fun_prop
  have pr : ContDiffAt ℝ 2 p z := by dsimp [p];fun_prop
  have qr : ContDiffAt ℝ 2 q z := by dsimp [q];fun_prop
  have F (a : Params → ℝ) (ar : ContDiffAt ℝ 2 a z) := ((AnalyticElliptic.incomplete_analytic (w:=(k z,a z)) hk).1.contDiffAt (n:=2)).comp z (kr.prodMk ar)
  have E (a : Params → ℝ) (ar : ContDiffAt ℝ 2 a z) := ((AnalyticElliptic.incomplete_analytic (w:=(k z,a z)) hk).2.contDiffAt (n:=2)).comp z (kr.prodMk ar)
  have er : ContDiffAt ℝ 2 (fun t => Floquet.E (k t)) z := E _ contDiffAt_const
  have fr : ContDiffAt ℝ 2 (fun t => K (k t)) z := F _ contDiffAt_const
  have gap : 0<K (k z)-Floquet.E (k z) := sub_pos.mpr (by simpa only [full_K,full_E] using (full _ hk.1 hk.2).E_lt_K)
  have beta : ContDiffAt ℝ 2 (fun t => bisectorBeta (k t)) z := by
    unfold bisectorBeta Floquet.length;fun_prop (disch := exact mul_ne_zero (by norm_num) gap.ne')
  have L : ContDiffAt ℝ 2 (fun t : Params => bisectorLeading t.1 t.2.1 t.2.2) z := by
    change ContDiffAt ℝ 2 (fun t => -bisectorBeta (k t)*(k t*cos (p t))*(k t*cos (q t))) z
    fun_prop
  have sp (a : Params → ℝ) (ar : ContDiffAt ℝ 2 a z) : ContDiffAt ℝ 2 (fun t => speed (k t) (a t)) z := by
    unfold speed;fun_prop (disch := exact (radicand_pos _ hk.1 hk.2 _).ne')
  have family (A : ℝ) : ContDiffAt ℝ 2 (fun t : Params => bisectorFamily t.1 t.2.1 t.2.2 A) z := by
    let vals := fun t : Params => secondIntegral (k t) (q t)-secondIntegral (k t) (p t)
    have de : ContDiffAt ℝ 2 vals z := (E q qr).sub (E p pr)
    have dq : ContDiffAt ℝ 2 (fun t => firstIntegral (k t) (q t)-firstIntegral (k t) (p t)-vals t) z :=
      ((F q qr).sub (F p pr)).sub de
    have dW : ContDiffAt ℝ 2 (fun t => vals t+bisectorBeta (k t)*(A-(firstIntegral (k t) (q t)-firstIntegral (k t) (p t)-vals t))) z := by fun_prop
    have s0 := sp p pr
    have s1 := sp q qr
    change ContDiffAt ℝ 2 (fun t => regularLevelNumerator ((k t)^2) A (k t*sin (p t)) (k t*cos (p t)) (speed (k t) (p t))
      (k t*sin (q t)) (k t*cos (q t)) (speed (k t) (q t)) (vals t+bisectorBeta (k t)*(A-(firstIntegral (k t) (q t)-firstIntegral (k t) (p t)-vals t)))) z
    dsimp only [regularLevelNumerator];fun_prop
  exact ⟨L,((family 1).sub (family 0)).sub L,family 0⟩

private theorem tube {P : Set (ℝ×ℝ)} (hc : IsCompact P) {S : Params → Prop}
    (h : ∀ y∈P, ∀ᶠ z in 𝓝 (0,y), S z) : ∀ᶠ m : ℝ in 𝓝 0, ∀ y∈P, S (m,y) := by
  have near (y) (hy : y∈P) : {x | S x} ∈ (𝓝 (0:ℝ)) ×ˢ (𝓝 y) := by rw [←nhds_prod_eq];exact h y hy
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp (hc.mem_prod_nhdsSet_of_forall near)
  filter_upwards [hU] with m hm using fun y hy => hUV ⟨hm,subset_of_mem_nhdsSet hV hy⟩

/-- The positive root uses the minus sign since the leading coefficient is negative. -/
def bisectorPositiveRoot (μ k η : ℝ) :=
  let a := bisectorLeading μ k η
  let b := bisectorLinear μ k η
  let c := bisectorFamily μ k η 0
  (-b-sqrt (b^2-4*a*c))/(2*a)

private theorem signs_at_zero {k η : ℝ} (hk : k∈Ioo 0 1) (ang : η∈Ioo 0 π) (cut : η≠π/2) :
    bisectorLeading 0 k η<0 ∧ 0<bisectorFamily 0 k η 0 := by
  have H := bisector_boundary_roots hk ang cut
  have cn : cos η≠0 := by
    rcases lt_or_gt_of_ne cut with lo|hi
    · exact (cos_pos_of_mem_Ioo ⟨by linarith [ang.1,pi_pos],lo⟩).ne'
    · have h : 0<cos (π-η) := cos_pos_of_mem_Ioo ⟨by linarith [ang.2,pi_pos],by linarith⟩
      simpa using h.ne'
  have gap : 0<K k-Floquet.E k := sub_pos.mpr (by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K)
  have ep : 0<Floquet.E k := by simpa only [full_E] using (full k hk.1 hk.2).E_pos
  have be : 0<bisectorBeta k := div_pos (mul_pos (by norm_num) ep) (mul_pos (by norm_num) gap)
  have cpos := sq_pos_of_ne_zero (mul_ne_zero hk.1.ne' cn)
  constructor
  · simp only [bisectorLeading,zero_sub,zero_add,cos_neg]
    nlinarith [mul_pos be cpos]
  · rw [bisector_family_zero,bisector_factor hk cn];simp only [zero_add,sub_zero]
    rw [mul_assoc,←mul_assoc (bisectorOffset k η),mul_comm (bisectorOffset k η) (bisectorBeta k),mul_assoc]
    apply mul_pos cpos (mul_pos be _)
    rcases lt_or_gt_of_ne cut with lo|hi
    · exact mul_pos (H.2.1 lo).1 (H.2.1 lo).2
    · exact mul_pos_of_neg_of_neg (H.2.2.1 hi).1 (H.2.2.1 hi).2

private theorem positive_quadratic {a b c : ℝ} (ha : a<0) (hc : 0<c) :
    let r := (-b-sqrt (b^2-4*a*c))/(2*a)
    0<r ∧ ∀ x, 0<x → (a*x^2+b*x+c=0 ↔ x=r) := by
  intro r
  let d := sqrt (b^2-4*a*c)
  have neg := mul_neg_of_neg_of_pos ha hc
  have rad : 0<b^2-4*a*c := by nlinarith [sq_nonneg b]
  have sq : d^2=b^2-4*a*c := sq_sqrt rad.le
  have dp : 0<d := sqrt_pos.mpr rad
  have hi : b<d := by
    by_contra! h
    have := mul_self_le_mul_self dp.le h
    nlinarith
  have lo : -b<d := by
    by_contra! h
    have := mul_self_le_mul_self dp.le h
    nlinarith
  have den : 2*a<0 := by linarith
  have rp : 0<r := div_pos_of_neg_of_neg (sub_neg.mpr lo) den
  have eqn : a*r^2+b*r+c=0 := by
    change a*((-b-d)/(2*a))^2+b*((-b-d)/(2*a))+c=0
    field_simp [ha.ne]
    linear_combination sq
  refine ⟨rp,fun x xp => ⟨fun root => ?_,fun e => e ▸ eqn⟩⟩
  have fac : (2*a*x+b-d)*(2*a*x+b+d)=0 := by linear_combination 4*a*root-sq
  have sign : 2*a*x+b-d<0 := by linarith [mul_neg_of_neg_of_pos ha xp]
  change x=(-b-d)/(2*a)
  apply (eq_div_iff den.ne).2
  linarith [(mul_eq_zero.mp fac).resolve_left sign.ne]

theorem compact_bisector_positive_root {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (ad : ∀ y∈P, y.1∈Ioo 0 1 ∧ y.2∈Ioo 0 π ∧ y.2≠π/2) :
    ∀ᶠ μ : ℝ in 𝓝 0, ∀ y∈P,
      0 < bisectorPositiveRoot μ y.1 y.2 ∧ ∀ A, 0<A →
        (bisectorFamily μ y.1 y.2 A=0 ↔ A=bisectorPositiveRoot μ y.1 y.2) := by
  apply tube hc (S:=fun t => 0 < bisectorPositiveRoot t.1 t.2.1 t.2.2 ∧
    ∀ A, 0<A → (bisectorFamily t.1 t.2.1 t.2.2 A=0 ↔ A=bisectorPositiveRoot t.1 t.2.1 t.2.2))
  intro y hy
  obtain ⟨hk,ang,cut⟩ := ad y hy
  have H := coefficients_smooth (z:=(0,y)) hk
  have S := signs_at_zero hk ang cut
  filter_upwards [H.1.continuousAt.eventually (Iio_mem_nhds S.1),
    H.2.2.continuousAt.eventually (Ioi_mem_nhds S.2)] with t ha hC
  have sol := positive_quadratic (b:=bisectorLinear t.1 t.2.1 t.2.2) ha hC
  refine ⟨sol.1,fun A hp => ?_⟩
  rw [bisector_family_polynomial];exact sol.2 A hp

theorem bisector_positive_even (μ k η : ℝ) :
    bisectorPositiveRoot (-μ) k η=bisectorPositiveRoot μ k η := by
  have lead : bisectorLeading (-μ) k η=bisectorLeading μ k η := by
    unfold bisectorLeading
    rw [show -μ-η= -(μ+η) by ring,show -μ+η= -(μ-η) by ring,cos_neg,cos_neg];ring
  unfold bisectorPositiveRoot bisectorLinear
  rw [lead,bisector_family_even,bisector_family_even]

/-- A compact-uniform Taylor estimate for a smooth even family. The constant
comes from the modulus error bound applied to the first partial derivative. -/
theorem compact_even_quadratic_error {P : Set (ℝ×ℝ)} (hc : IsCompact P) {F : Params → ℝ}
    (h : ∀ y∈P, ContDiffAt ℝ 2 F (0,y))
    (even : ∀ y∈P, ∀ u, F (-u,y)=F (u,y)) :
    ∃ C : ℝ, ∀ᶠ u in 𝓝 (0:ℝ), 0<u → ∀ y∈P, |F (u,y)-F (0,y)|≤C*u^2 := by
  let V := fun t : Params => deriv (fun u => F (u,t.2)) t.1
  have reg (y) (hy : y∈P) : ContDiffAt ℝ 1 V (0,y) := by
    have H : ContDiffAt ℝ 2 (Function.uncurry (fun (t : Params) u => F (u,t.2))) ((0,y),0) :=
      (h y hy).comp (f:=fun t : Params×ℝ => (t.2,t.1.2)) _ (by fun_prop)
    change ContDiffAt ℝ 1 (fun t : Params => (fderiv ℝ (fun u => F (u,t.2)) t.1) 1) (0,y)
    exact (H.fderiv (g:=Prod.fst) contDiffAt_fst (by norm_num)).clm_apply contDiffAt_const
  have zero y (hy : y∈P) : V (0,y)=0 := by
    let f := fun u : ℝ => F (u,y)
    have eq : (fun u => f (-u))=f := funext (even y hy)
    have der := deriv_comp_neg (x:=0) f
    rw [eq,neg_zero] at der
    change deriv f 0=0;linarith
  obtain ⟨B,hB⟩ := compact_modulus_error hc reg
  have smooth := tube hc (S:=fun t => ContDiffAt ℝ 2 F t) fun y hy => (h y hy).eventually (by norm_num)
  have both := smooth.and hB
  obtain ⟨a,b,mem,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp both
  refine ⟨|B|,?_⟩
  filter_upwards [Iio_mem_nhds mem.2] with u hu
  intro up y hy
  let f := fun t : ℝ => F (t,y)
  have diff (v) (hv : v∈Icc 0 u) : DifferentiableAt ℝ f v := by
    have inside : v∈Ioo a b := ⟨mem.1.trans_le hv.1,hv.2.trans_lt hu⟩
    exact (((sub inside).1 y hy).comp (f:=fun t : ℝ => (t,y)) v (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  obtain ⟨v,hv,rate⟩ := exists_deriv_eq_slope f up (fun v hv => (diff v hv).continuousAt.continuousWithinAt)
    (fun v hv => (diff v ⟨hv.1.le,hv.2.le⟩).differentiableWithinAt)
  rw [sub_zero] at rate
  have idn := (eq_div_iff up.ne').mp rate
  have bd := (sub (show v∈Ioo a b from ⟨mem.1.trans hv.1,hv.2.trans hu⟩)).2 y hy
  rw [zero y hy,sub_zero,abs_of_pos hv.1] at bd
  change |deriv f v|≤B*v at bd
  change |f u-f 0|≤_
  rw [←idn,abs_mul,abs_of_pos up,sq,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ up.le
  exact bd.trans (mul_le_mul (le_abs_self B) hv.2.le hv.1.le (abs_nonneg _))

theorem bisector_positive_smooth {k η : ℝ} (hk : k∈Ioo 0 1) (ang : η∈Ioo 0 π) (cut : η≠π/2) :
    ContDiffAt ℝ 2 (fun t : Params => bisectorPositiveRoot t.1 t.2.1 t.2.2) (0,k,η) := by
  obtain ⟨a,b,c⟩ := coefficients_smooth (z:=(0,k,η)) hk
  obtain ⟨an,cp⟩ := signs_at_zero hk ang cut
  have rad : bisectorLinear 0 k η^2-4*bisectorLeading 0 k η*bisectorFamily 0 k η 0≠0 := by
    have neg := mul_neg_of_neg_of_pos an cp
    nlinarith [sq_nonneg (bisectorLinear 0 k η)]
  unfold bisectorPositiveRoot;fun_prop (disch := first | exact rad | exact mul_ne_zero (by norm_num) an.ne)

theorem compact_bisector_target_expansion {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (ad : ∀ y∈P, y.1∈Ioo 0 1 ∧ y.2∈Ioo 0 π ∧ y.2≠π/2) :
    ∃ C : ℝ, ∀ᶠ μ in 𝓝 (0:ℝ), 0<μ → ∀ y∈P,
      |bisectorPositiveRoot μ y.1 y.2 -
        (if y.2<π/2 then bisectorTarget y.1 y.2 else -bisectorOffset y.1 y.2)|≤C*μ^2 := by
  obtain ⟨C,E⟩ := compact_even_quadratic_error (F:=fun t => bisectorPositiveRoot t.1 t.2.1 t.2.2) hc
    (fun y hy => bisector_positive_smooth (ad y hy).1 (ad y hy).2.1 (ad y hy).2.2)
    (fun y _ u => bisector_positive_even u y.1 y.2)
  have H := (compact_bisector_positive_root hc ad).self_of_nhds
  refine ⟨C,E.mono ?_⟩
  intro μ h hp y hy
  obtain ⟨hk,ang,cut⟩ := ad y hy
  have roots := bisector_boundary_roots hk ang cut
  have select := (H y hy).2
  have zero : bisectorPositiveRoot 0 y.1 y.2=(if y.2<π/2 then bisectorTarget y.1 y.2 else -bisectorOffset y.1 y.2) := by
    split_ifs with lo
    · symm;apply (select _ (roots.2.1 lo).2).1
      rw [bisector_family_zero];exact (roots.1 _).2 (Or.inr rfl)
    · have hi := lt_of_le_of_ne (le_of_not_gt lo) cut.symm
      symm;apply (select _ (neg_pos.mpr (roots.2.2.1 hi).1)).1
      rw [bisector_family_zero];exact (roots.1 _).2 (Or.inl rfl)
  rw [←zero];exact h hp y hy

/-- The count and second-order approximation with a common constant and
a common positive threshold in the manuscript parameters (m,η). -/
theorem bisector_manuscript_continuation {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (ad : ∀ y∈P, y.1∈Ioo 0 1 ∧ y.2∈Ioo 0 π ∧ y.2≠π/2) :
    ∃ C ε : ℝ, 0<ε ∧ ∀ μ∈Ioo 0 ε, ∀ y∈P,
      let k := sqrt y.1
      let r := bisectorPositiveRoot μ k y.2
      0<r ∧ (∀ A, 0<A → (bisectorFamily μ k y.2 A=0 ↔ A=r)) ∧
        |r-(if y.2<π/2 then bisectorTarget k y.2 else -bisectorOffset k y.2)|≤C*μ^2 := by
  let coords := fun y : ℝ×ℝ => (sqrt y.1,y.2)
  have K := hc.image (f:=coords) (by unfold coords;fun_prop)
  have dom : ∀ z∈coords '' P, z.1∈Ioo 0 1 ∧ z.2∈Ioo 0 π ∧ z.2≠π/2 := by
    rintro z ⟨y,hy,rfl⟩
    obtain ⟨hm,he,hn⟩ := ad y hy
    exact ⟨⟨sqrt_pos.mpr hm.1,by simpa [coords] using Real.sqrt_lt_sqrt hm.1.le hm.2⟩,he,hn⟩
  have roots := compact_bisector_positive_root K dom
  obtain ⟨C,E⟩ := compact_bisector_target_expansion K dom
  obtain ⟨a,b,ab,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (roots.and E)
  refine ⟨C,b,ab.2,?_⟩
  intro μ hμ y hy
  have good := sub (show μ∈Ioo a b from ⟨ab.1.trans hμ.1,hμ.2⟩)
  have pos := good.1 (coords y) ⟨y,hy,rfl⟩
  exact ⟨pos.1,pos.2,good.2 hμ.1 (coords y) ⟨y,hy,rfl⟩⟩

/-- At each admissible off-flip trial having the specified endpoint lifts,
the undivided polynomial detects stationarity of the actual angular level. -/
theorem bisector_physical_stationarity (I : SE2Inverse.Trial) {t μ η : ℝ}
    (low : -(π/2)<t/2) (high : t/2<π/2) (adm : (angleTrial I t).Admissible)
    (he : η∈Ioo 0 π) (np : cos (μ-η)≠0) (nq : cos (μ+η)≠0) :
    let T := angleTrial I t
    let k := sqrt T.m
    k*sin (μ-η)=T.z/T.h → k*cos (μ-η)=T.f →
    k*sin (μ+η)=T.D/T.h → k*cos (μ+η)=T.g →
    (deriv (fun u => I.slopeLevel (angleTrial I u).z) t=0 ↔ bisectorFamily μ k η T.A=0) := by
  intro T k s0 c0 s1 c1
  let p := μ-η
  let q := μ+η
  let N := fun u => I.slopeLevel (angleTrial I u).z
  have hk := T.modulus_mem adm
  have gap : q-p∈Ioo 0 (2*π) := by dsimp [p,q];constructor <;> linarith [he.1,he.2]
  have coord := angle_trial_coordinates I low high
  have ss := s0.trans coord.1
  have st := s1.trans coord.2.1
  have ct₁ : 0<cos (t/2-I.θ) := by
    rw [cos_sub,show cos (t/2)=1/T.h by rw [←arctan_tan low high];exact cos_arctan _,←coord.1]
    have h := div_pos adm.2.1 T.h_pos
    change 0<(cos I.θ+T.z*sin I.θ)/T.h at h
    convert h using 1;ring
  have sp (a v : ℝ) (sv : k*sin a=sin v) (cv : 0<cos v) : speed k a=cos v := by
    have H := sq_sqrt (radicand_pos k hk.1 hk.2 a).le
    change (speed k a)^2=_ at H
    have eq := congrArg (fun z : ℝ => z^2) sv
    nlinarith only [H,sin_sq_add_cos_sq v,eq,cv,speed_pos k hk.1 hk.2 a]
  have dd0 := sp p _ ss (cos_pos_of_mem_Ioo ⟨low,high⟩)
  have dd1 := sp q _ st ct₁
  have L : Floquet.length k≠0 := ((T.residual_range adm).1.trans (T.residual_range adm).2).ne'
  have level : N t=T.physicalLevel adm := by unfold N SE2Inverse.Trial.slopeLevel;exact dif_pos adm
  have inc : 4*N t*Floquet.E k=bisectorBeta k*(T.A-(firstIntegral k q-firstIntegral k p-(secondIntegral k q-secondIntegral k p))) := by
    rw [level];unfold SE2Inverse.Trial.physicalLevel
    rw [T.residual_of_lifts adm gap s0 c0 s1 c1]
    change 4*((T.A-arcDisplacement k p q)/Floquet.length k)*Floquet.E k=_
    unfold arcDisplacement bisectorBeta;ring
  have rate := physical_regular_off_flip I low high adm (c0 ▸ mul_ne_zero hk.1.ne' np)
    (c1 ▸ mul_ne_zero hk.1.ne' nq) gap s0 c0 s1 c1
  change 2*T.B*(1-T.m)*(Floquet.length k*deriv N t)=regularLevelNumerator T.m T.A _ T.f _ _ T.g _ _ at rate
  have fam : bisectorFamily μ k η T.A=2*T.B*(1-T.m)*(Floquet.length k*deriv N t) := by
    rw [rate];dsimp only [bisectorFamily]
    dsimp only [p,q] at inc dd0 dd1
    rw [←inc,dd0,dd1,ss,st,c0,c1,show k^2=T.m from sq_sqrt adm.2.2.2.1.le]
  have bn : T.B≠0 := div_ne_zero adm.1 T.h_pos.ne'
  have on : 1-T.m≠0 := by linarith [adm.2.2.2.2]
  rw [fam];simp [N,bn,on,L]

def bisectorHeight (μ k η : ℝ) :=
  (bisectorPositiveRoot μ k η-arcDisplacement k (μ-η) (μ+η))/Floquet.length k

/-- At admissible positive-root trials, reconstruction by the two endpoint
lifts evaluates exactly the physical level. -/
theorem bisector_physical_height (T : SE2Inverse.Trial) (adm : T.Admissible) {μ η : ℝ}
    (ang : η∈Ioo 0 π) :
    let k := sqrt T.m
    k*sin (μ-η)=T.z/T.h → k*cos (μ-η)=T.f →
    k*sin (μ+η)=T.D/T.h → k*cos (μ+η)=T.g →
    T.A=bisectorPositiveRoot μ k η → T.physicalLevel adm=bisectorHeight μ k η := by
  intro k a b c d root
  have gap : μ+η-(μ-η)∈Ioo 0 (2*π) := by constructor <;> linarith [ang.1,ang.2]
  unfold SE2Inverse.Trial.physicalLevel bisectorHeight
  rw [T.residual_of_lifts adm gap a b c d,root];rfl

theorem compact_bisector_height_expansion {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (ad : ∀ y∈P, y.1∈Ioo 0 1 ∧ y.2∈Ioo 0 π ∧ y.2≠π/2) :
    ∃ C : ℝ, ∀ᶠ μ in 𝓝 (0:ℝ), 0<μ → ∀ y∈P,
      let k := sqrt y.1
      let A := if y.2<π/2 then bisectorTarget k y.2 else -bisectorOffset k y.2
      |bisectorHeight μ k y.2-(A-bisectorResidual k y.2)/Floquet.length k|≤C*μ^2 := by
  let coords := fun y : ℝ×ℝ => (sqrt y.1,y.2)
  have Kc := hc.image (f:=coords) (by unfold coords;fun_prop)
  have dom : ∀ z∈coords '' P, z.1∈Ioo 0 1 ∧ z.2∈Ioo 0 π ∧ z.2≠π/2 := by
    rintro z ⟨y,hy,rfl⟩
    obtain ⟨hm,he,hn⟩ := ad y hy
    exact ⟨⟨sqrt_pos.mpr hm.1,by simpa [coords] using Real.sqrt_lt_sqrt hm.1.le hm.2⟩,he,hn⟩
  let F := fun t : Params => bisectorHeight t.1 t.2.1 t.2.2
  have smooth (y) (hy : y∈coords '' P) : ContDiffAt ℝ 2 F (0,y) := by
    obtain ⟨hk,ang,cut⟩ := dom y hy
    have r := bisector_positive_smooth hk ang cut
    let x : Params := (0,y)
    have dk : ContDiffAt ℝ 2 (fun t : Params => t.2.1) x := by fun_prop
    have arc := (arc_smooth (x:=x) (k:=fun t : Params => t.2.1) hk (by fun_prop : ContDiffAt ℝ ∞ (fun t : Params => t.2.1) x)
      (by fun_prop : ContDiffAt ℝ ∞ (fun t : Params => t.1-t.2.2) x)
      (by fun_prop : ContDiffAt ℝ ∞ (fun t : Params => t.1+t.2.2) x)).of_le (by decide : (2:WithTop ℕ∞)≤∞)
    have H := AnalyticElliptic.incomplete_analytic (w:=(y.1,π/2)) hk
    have reg : ContDiffAt ℝ 2 (fun t : Params => Floquet.length t.2.1) x :=
      contDiffAt_const.mul ((H.1.contDiffAt.comp (f:=fun t : Params => (t.2.1,π/2)) x (dk.prodMk contDiffAt_const)).sub
        (H.2.contDiffAt.comp (f:=fun t : Params => (t.2.1,π/2)) x (dk.prodMk contDiffAt_const)))
    have gap : 0<K y.1-Floquet.E y.1 := sub_pos.mpr (by simpa only [full_K,full_E] using (full _ hk.1 hk.2).E_lt_K)
    exact (r.sub arc).div reg (mul_ne_zero (by norm_num) gap.ne')
  have even (y : ℝ×ℝ) (_ : y∈coords '' P) (u : ℝ) : F (-u,y)=F (u,y) := by
    dsimp only [F,bisectorHeight];rw [bisector_positive_even]
    unfold arcDisplacement
    rw [show -u-y.2= -(u+y.2) by ring, show -u+y.2= -(u-y.2) by ring]
    simp only [(primitives_odd _ _).1,(primitives_odd _ _).2];ring
  obtain ⟨C,E⟩ := compact_even_quadratic_error Kc smooth even
  have count := (compact_bisector_positive_root Kc dom).self_of_nhds
  refine ⟨C,E.mono ?_⟩
  intro μ h hp y hy k A
  have hroot := (count (coords y) ⟨y,hy,rfl⟩).2
  obtain ⟨hk,ang,cut⟩ := dom (coords y) ⟨y,hy,rfl⟩
  have roots := bisector_boundary_roots hk ang cut
  have r : bisectorPositiveRoot 0 k y.2=A := by
    dsimp only [A];split_ifs with lo
    · symm;apply (hroot _ (roots.2.1 lo).2).1
      rw [bisector_family_zero];exact (roots.1 _).2 (Or.inr rfl)
    · symm;apply (hroot _ (neg_pos.mpr (roots.2.2.1 (lt_of_le_of_ne (le_of_not_gt lo) cut.symm)).1)).1
      rw [bisector_family_zero];exact (roots.1 _).2 (Or.inl rfl)
  have b := h hp (coords y) ⟨y,hy,rfl⟩
  change |bisectorHeight μ k y.2-bisectorHeight 0 k y.2|≤_ at b
  have v : bisectorHeight 0 k y.2=(A-bisectorResidual k y.2)/Floquet.length k := by
    unfold bisectorHeight;rw [r];congr 2;unfold arcDisplacement bisectorResidual
    simp only [zero_add,zero_sub,(primitives_odd _ _).1,(primitives_odd _ _).2];ring
  rw [←v];exact b

end JacobiConcrete.FirstCaustic
