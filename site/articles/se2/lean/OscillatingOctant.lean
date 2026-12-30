import SE2Conjugate.OscillatingSignedRate
import Mathlib.Data.Real.Sign

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

private theorem scale_sign {c x : ℝ} (hc : 0<c) : Real.sign (c*x)=Real.sign x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [sign_of_neg (mul_neg_of_pos_of_neg hc h),sign_of_neg h]
  · simp
  · rw [sign_of_pos (mul_pos hc h),sign_of_pos h]

private theorem orientation_sign {s : ℝ} (hs : s^2=1) (x : ℝ) :
    Real.sign (s*x)=s*Real.sign x := by
  rcases sq_eq_one_iff.mp hs with rfl|rfl <;> simp [Real.sign_neg]

/-- Recover the offset from heading at any source in an open cell, and
identify the two signed midpoint factors in the actual chart. -/
theorem oscillating_octant_coordinates {U V W σ k τ p : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hs : σ^2=1) (n : ℕ) (hp : 0<p) (band : |p-2*n*K k|<K k)
    (target : oscillatingChart (core k hk.1 hk.2) σ (τ-p) p=(U,V,W)) :
    let J := core k hk.1 hk.2
    let a := amplitude k hk.1 hk.2 (p-2*n*K k)
    a∈Ioo (-(π/2)) (π/2) ∧ a=arctan (-σ*W/J.d τ) ∧
      Real.sign U=(-1:ℝ)^n*Real.sign (J.c τ) ∧
      Real.sign V= -σ*(-1:ℝ)^n*Real.sign (J.s τ) ∧
      Real.sign W= -σ*Real.sign a := by
  intro J a
  let r := p-2*n*K k
  let e := (-1:ℝ)^n
  have en : e≠0 := pow_ne_zero _ (by norm_num)
  have ea : |e|=1 := by simp [e,abs_pow]
  have F := integral_amplitude k hk.1 hk.2 r
  have negK := integral_half_shift hk (-(π/2))
  rw [show -(π/2)+π=π/2 by ring] at negK
  change K k=firstIntegral k (-(π/2))+2*K k at negK
  have ord := firstIntegral_strictMono k hk.1 hk.2
  obtain ⟨lo,hi⟩ := abs_lt.mp band
  have inside : a∈Ioo (-(π/2)) (π/2) := by
    constructor <;> apply ord.lt_iff_lt.mp
    · change firstIntegral k _ < firstIntegral k (amplitude k _ _ r);rw [F];dsimp [r];linarith
    · change firstIntegral k (amplitude k _ _ r)<K k;rw [F];exact hi
  have cospos := cos_pos_of_mem_Ioo inside
  have amp : amplitude k hk.1 hk.2 p=a+n*π := by
    convert amplitude_half_turns hk r n using 2; dsimp [r];ring
  have cp : J.c p=e*cos a := by change cos (amplitude k _ _ p)=_;rw [amp,cos_add_nat_mul_pi]
  have sp : J.s p=e*sin a := by change sin (amplitude k _ _ p)=_;rw [amp,sin_add_nat_mul_pi]
  have den := mul_ne_zero hk.1.ne' (cp ▸ mul_ne_zero en cospos.ne')
  change oscillatingChart J σ (τ-p) p=(U,V,W) at target
  unfold oscillatingChart at target
  simp only [sub_add_cancel,Prod.mk.injEq] at target
  obtain ⟨x,y,z⟩ := target
  change (p-J.eps p)*J.c τ/(k*J.c p)=U at x
  change -σ*J.toJacobiFull.oscillatingF2 p*J.s τ/(k*J.c p)=V at y
  have ee : e^2=1 := neg_one_pow_sq n
  have D := J.d_pos τ
  have T : tan a= -σ*W/J.d τ := by
    rw [sp,cp] at z
    have H := (div_eq_iff (mul_ne_zero en cospos.ne')).mp z
    rw [tan_eq_sin_div_cos]
    field_simp [cospos.ne',D.ne']
    apply mul_left_cancel₀ en
    linear_combination -σ*H-e*sin a*J.d τ*hs
  have angle : a=arctan (-σ*W/J.d τ) := by rw [←T,arctan_tan inside.1 inside.2]
  have ueq : U=((p-J.eps p)/(k*cos a))*(e*J.c τ) := by
    rw [←x,cp];field_simp [hk.1.ne',cospos.ne',en];linear_combination -(p-J.eps p)*J.c τ*ee
  have veq : V=(J.toJacobiFull.oscillatingF2 p/(k*cos a))*((-σ*e)*J.s τ) := by
    rw [←y,cp];field_simp [hk.1.ne',cospos.ne',en];grind only
  have weq : W=J.d τ*((-σ)*tan a) := by rw [T];field_simp [D.ne'];linear_combination -W*hs
  have unit : (-σ*e)^2=1 := by rw [mul_pow,neg_sq,hs,ee,one_mul]
  have ta : Real.sign (tan a)=Real.sign a := by
    have eq := arctan_tan inside.1 inside.2
    rcases lt_trichotomy (tan a) 0 with h|h|h
    · rw [sign_of_neg h,sign_of_neg (eq ▸ (arctan_lt_zero.mpr h))]
    · rw [h,arctan_zero] at eq;rw [h,←eq]
    · rw [sign_of_pos h,sign_of_pos (eq ▸ (arctan_pos.mpr h))]
  refine ⟨inside,angle,?_,?_,?_⟩
  · rw [ueq,scale_sign (div_pos (show 0<p-J.eps p from J.toJacobiFull.toJacobiInit.q_pos hp) (mul_pos hk.1 cospos)),orientation_sign ee]
  · rw [veq,scale_sign (div_pos (J.toJacobiFull.oscillating_f2_positive hp) (mul_pos hk.1 cospos)),orientation_sign unit]
  · rw [weq,scale_sign D,orientation_sign (show (-σ)^2=1 by simpa using hs),ta]

private theorem sign_times_abs (x : ℝ) : Real.sign x*|x|=x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [sign_of_neg h,abs_of_neg h];ring
  · simp
  · rw [sign_of_pos h,abs_of_pos h,one_mul]

/-- Every off-axis midpoint belongs to the prescribed quadrant and has
a unique unsigned angle strictly between zero and a quarter turn. -/
theorem oscillating_octant_quadrant {U V W σ k τ p : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hs : σ^2=1) (n : ℕ) (hp : 0<p) (band : |p-2*n*K k|<K k)
    (target : oscillatingChart (core k hk.1 hk.2) σ (τ-p) p=(U,V,W)) (u : U≠0) (v : V≠0) :
    let J := core k hk.1 hk.2
    ∃! θ : ℝ, θ∈Ioo 0 (π/2) ∧
      J.c τ=(-1:ℝ)^n*Real.sign U*cos θ ∧ J.s τ= -σ*(-1:ℝ)^n*Real.sign V*sin θ := by
  intro J
  let e := (-1:ℝ)^n
  have ee : e^2=1 := neg_one_pow_sq n
  have ss : (-σ*e)^2=1 := by rw [mul_pow,neg_sq,hs,ee,one_mul]
  have C := oscillating_octant_coordinates hk hs n hp band target
  have cu : Real.sign U=e*Real.sign (J.c τ) := C.2.2.1
  have sv : Real.sign V=(-σ*e)*Real.sign (J.s τ) := C.2.2.2.1
  have cn : J.c τ≠0 := by intro H;rw [H,sign_zero,mul_zero] at cu;exact u (sign_eq_zero_iff.mp cu)
  have sn : J.s τ≠0 := by intro H;rw [H,sign_zero,mul_zero] at sv;exact v (sign_eq_zero_iff.mp sv)
  have sc := J.sc τ
  let θ := arccos |J.c τ|
  have abslt : |J.c τ|<1 := (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs];nlinarith [sq_pos_of_ne_zero sn])
  have interval : θ∈Ioo 0 (π/2) := ⟨arccos_pos.mpr abslt,arccos_lt_pi_div_two.mpr (abs_pos.mpr cn)⟩
  have cc : cos θ=|J.c τ| := cos_arccos (by linarith [abs_nonneg (J.c τ)]) abslt.le
  have st : sin θ=|J.s τ| := by
    apply (sq_eq_sq₀ (sin_nonneg_of_mem_Icc ⟨interval.1.le,by linarith [interval.2,pi_pos]⟩) (abs_nonneg _)).mp
    have H := sin_sq_add_cos_sq θ;rw [cc,sq_abs] at H;rw [sq_abs];linarith
  have csign : e*Real.sign U=Real.sign (J.c τ) := by rw [cu];linear_combination Real.sign (J.c τ)*ee
  have ssign : -σ*e*Real.sign V=Real.sign (J.s τ) := by rw [sv];linear_combination Real.sign (J.s τ)*ss
  refine ⟨θ,⟨interval,?_,?_⟩,?_⟩
  · rw [csign,cc,sign_times_abs]
  · rw [ssign,st,sign_times_abs]
  · rintro t ⟨ht,ct,_⟩
    have unit : |e*Real.sign U|=1 := by
      rw [csign];rcases sign_apply_eq_of_ne_zero _ cn with h|h <;> simp [h]
    have H := congrArg abs ct
    change |J.c τ|=|e*Real.sign U*cos t| at H
    rw [abs_mul,unit,one_mul,abs_of_pos (cos_pos_of_mem_Ioo ⟨by linarith [ht.1,pi_pos],ht.2⟩)] at H
    change t=arccos |J.c τ|
    rw [H,arccos_cos ht.1.le (by linarith [ht.2,pi_pos])]

/-- Each interior box point gives a normalized source reaching the
specified target octant, for any fixed rotation sign and positive cell. -/
theorem oscillating_octant_realization {k σ u v w δ θ : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hs : σ^2=1) (hu : u^2=1) (hv : v^2=1) (hw : w^2=1)
    (hd : δ∈Ioo 0 (π/2)) (ht : θ∈Ioo 0 (π/2)) (n : ℕ) (hn : 0<n) :
    let J := core k hk.1 hk.2
    ∃ τ p : ℝ, τ∈Ico 0 (4*J.K) ∧ 0<p ∧ |p-2*n*J.K|<J.K ∧
      amplitude k hk.1 hk.2 (p-2*n*J.K)= -σ*w*δ ∧
      J.c τ=(-1:ℝ)^n*u*cos θ ∧ J.s τ= -σ*(-1:ℝ)^n*v*sin θ ∧
      let X := oscillatingChart J σ (τ-p) p
      Real.sign X.1=u ∧ Real.sign X.2.1=v ∧ Real.sign X.2.2=w := by
  intro J
  let e := (-1:ℝ)^n
  have ee : e^2=1 := neg_one_pow_sq n
  let c := e*u
  let s := -σ*e*v
  let g := -σ*w
  have cc : c^2=1 := by dsimp [c];rw [mul_pow,ee,hu,one_mul]
  have ss : s^2=1 := by dsimp [s];rw [mul_pow,mul_pow,neg_sq,hs,ee,hv];norm_num
  have gg : g^2=1 := by dsimp [g];rw [mul_pow,neg_sq,hs,hw,one_mul]
  let ρ := g*δ
  have offset : ρ∈Ioo (-(π/2)) (π/2) := by
    rcases sq_eq_one_iff.mp gg with H|H <;> dsimp only [ρ] <;> rw [H] <;> constructor <;> linarith [hd.1,hd.2,pi_pos]
  obtain ⟨τ,⟨phase,hS,hC⟩,_⟩ := signed_phase hk (s:=k*(s*sin θ)) (c:=k*(c*cos θ)) (by
    simp only [mul_pow,ss,cc,one_mul];linear_combination k^2*(sin_sq_add_cos_sq θ))
  have C : J.c τ=c*cos θ := mul_left_cancel₀ hk.1.ne' hC
  have S : J.s τ=s*sin θ := mul_left_cancel₀ hk.1.ne' hS
  let p := 2*n*J.K+firstIntegral k ρ
  have off : p-2*n*J.K=firstIntegral k ρ := by dsimp [p];ring
  have band : |p-2*n*J.K|<J.K := by
    rw [off,abs_lt]
    have negK := integral_half_shift hk (-(π/2))
    rw [show -(π/2)+π=π/2 by ring] at negK
    change K k=firstIntegral k (-(π/2))+2*K k at negK
    change -K k<firstIntegral k ρ ∧ firstIntegral k ρ<K k
    exact ⟨by linarith [firstIntegral_strictMono k hk.1 hk.2 offset.1],
      firstIntegral_strictMono k hk.1 hk.2 offset.2⟩
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have pp : 0<p := by nlinarith [(abs_lt.mp band).1,mul_le_mul_of_nonneg_right one J.K_pos.le,J.K_pos]
  have arg : amplitude k hk.1 hk.2 (p-2*n*J.K)=ρ := by rw [off,amplitude_integral]
  let X := oscillatingChart J σ (τ-p) p
  have Q := oscillating_octant_coordinates (U:=X.1) (V:=X.2.1) (W:=X.2.2) hk hs n pp band rfl
  refine ⟨τ,p,phase,pp,band,arg,C,S,?_,?_,?_⟩
  · have H : Real.sign X.1=e*Real.sign (J.c τ) := Q.2.2.1
    rw [H,C,orientation_sign cc,sign_of_pos (cos_pos_of_mem_Ioo ⟨by linarith [ht.1,pi_pos],ht.2⟩)]
    dsimp [c];linear_combination u*ee
  · have H : Real.sign X.2.1= -σ*e*Real.sign (J.s τ) := Q.2.2.2.1
    rw [H,S,orientation_sign ss,sign_of_pos (sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2,pi_pos]))]
    dsimp [s];grind only
  · have H : Real.sign X.2.2= -σ*Real.sign (amplitude k hk.1 hk.2 (p-2*n*J.K)) := Q.2.2.2.2
    rw [H,arg,show ρ=g*δ from rfl,orientation_sign gg,sign_of_pos hd.1]
    dsimp [g];linear_combination w*hs

/-- The box of unsigned offsets, quadrant angles and moduli is nonempty
and connected. Its coordinates use the target signs as in the realization lemma. -/
theorem oscillating_octant_box_connected :
    IsConnected (Ioo (0:ℝ) (π/2) ×ˢ (Ioo (0:ℝ) (π/2) ×ˢ Ioo (0:ℝ) 1)) :=
  (isConnected_Ioo pi_div_two_pos).prod ((isConnected_Ioo pi_div_two_pos).prod (isConnected_Ioo zero_lt_one))

/-- A compact heading range and an upper modulus cutoff give explicit
margins from both ends of the offset half-interval. -/
theorem oscillating_octant_offset_bounds {U V W σ k τ p b m M : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hs : σ^2=1) (n : ℕ) (hp : 0<p) (band : |p-2*n*K k|<K k)
    (target : oscillatingChart (core k hk.1 hk.2) σ (τ-p) p=(U,V,W))
    (cap : k<b) (b1 : b<1) (lo : 0<m) (lw : m≤|W|) (uw : |W|≤M) :
    let a := amplitude k hk.1 hk.2 (p-2*n*K k)
    0<arctan m ∧ arctan m≤|a| ∧ |a|≤arctan (M/sqrt (1-b^2)) ∧ arctan (M/sqrt (1-b^2))<π/2 := by
  intro a
  let J := core k hk.1 hk.2
  have coord := oscillating_octant_coordinates hk hs n hp band target
  have angle : a=arctan (-σ*W/J.d τ) := coord.2.1
  have absAt (x : ℝ) : |arctan x|=arctan |x| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h,abs_of_nonneg (arctan_nonneg.mpr h)]
    · rw [abs_of_nonpos h,abs_of_nonpos (by simpa using arctan_mono h),arctan_neg]
  have sg : |σ|=1 := by rcases sq_eq_one_iff.mp hs with h|h <;> simp [h]
  rw [angle,absAt,abs_div,abs_mul,abs_neg,sg,one_mul,abs_of_pos (J.d_pos τ)]
  have du : J.d τ≤1 := by nlinarith [J.sd τ,sq_nonneg (J.k*J.s τ)]
  have dl : sqrt (1-b^2)≤J.d τ := speed_lower k b _ hk.1 cap b1
  have bp : 0<sqrt (1-b^2) := sqrt_pos.mpr (by nlinarith [hk.1])
  exact ⟨arctan_pos.mpr lo,arctan_mono (lw.trans ((le_div_iff₀ (J.d_pos τ)).mpr
    (by simpa using mul_le_mul_of_nonneg_left du (abs_nonneg W)))),
    arctan_mono (div_le_div₀ ((abs_nonneg W).trans uw) uw bp dl),arctan_lt_pi_div_two _⟩

end JacobiConcrete.Winding
