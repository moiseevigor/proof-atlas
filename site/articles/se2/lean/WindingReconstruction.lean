import SE2Conjugate.HalfTurnSpectrum
import SE2Conjugate.ScalarInverse
import Mathlib.Analysis.SpecialFunctions.Artanh

noncomputable section
namespace JacobiConcrete.Winding
open Real Set HalfTurn

theorem integral_half_shift {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    firstIntegral k (u+π)=firstIntegral k u+2*K k := by
  have C := weight_continuous k hk.1 hk.2
  have shift (v : ℝ) : firstIntegral k (v+π)= firstIntegral k v+firstIntegral k π := by
    have I := intervalIntegral.integral_comp_add_right (a := 0) (b := v) (weight k) π
    have period : (fun x => weight k (x+π))=weight k := by funext x; simp [weight,speed]
    rw [period,zero_add] at I
    have A := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (C.intervalIntegrable 0 π) (C.intervalIntegrable π (v+π))
    unfold firstIntegral; linarith
  have P := shift π
  rw [←two_mul,integral_full_turn hk] at P
  linarith [shift u]

theorem amplitude_half_turns {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (p : ℝ) (m : ℕ) :
    amplitude k hk.1 hk.2 (p+2*m*K k)=amplitude k hk.1 hk.2 p+m*π := by
  apply (firstIntegral_strictMono k hk.1 hk.2).injective
  rw [integral_amplitude]
  induction m with
  | zero => simp [integral_amplitude]
  | succ m ih =>
    rw [Nat.cast_succ,show amplitude k hk.1 hk.2 p+((m:ℝ)+1)*π=
      (amplitude k hk.1 hk.2 p+m*π)+π by ring,integral_half_shift hk,←ih]; ring

theorem lifted_time_iff {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (p T : ℝ) (m : ℕ) :
    amplitude k hk.1 hk.2 (p+T)-amplitude k hk.1 hk.2 p=m*π ↔ T=2*m*K k := by
  constructor
  · intro h
    have eq := (amplitude_strictMono k hk.1 hk.2).injective
      (show amplitude k hk.1 hk.2 (p+T)=amplitude k hk.1 hk.2 (p+2*m*K k) by rw [amplitude_half_turns hk]; linarith)
    linarith
  · rintro rfl; rw [amplitude_half_turns hk]; ring

def parameters (x y R a σ : ℝ) (q : ℝ × ℝ) : Prop :=
  ∃ hk : q.1 ∈ Ioo (0:ℝ) 1, R=2*a*H q.1 ∧ q.2 ∈ Ico 0 (4*K q.1) ∧
    sn q.1 hk.1 hk.2 q.2=σ*x/R ∧ cn q.1 hk.1 hk.2 q.2= -y/R

theorem canonical_parameters {x y R a σ : ℝ} (hr : 0<R) (circle : x^2+y^2=R^2)
    (ha : 0<a) (sign : σ^2=1) : ∃! q, parameters x y R a σ q := by
  obtain ⟨k,⟨hk,rad⟩,unique⟩ := unique_modulus hr ha
  have unit : (σ*x/R)^2+(-y/R)^2=1 := by
    field_simp [hr.ne']; rw [sign,one_mul,circle]
  have norm : (k*(σ*x/R))^2+(k*(-y/R))^2=k^2 := by rw [mul_pow,mul_pow,←mul_add,unit,mul_one]
  obtain ⟨p,⟨hp,hs,hc⟩,phase⟩ := signed_phase hk norm
  refine ⟨(k,p),⟨hk,rad,hp,mul_left_cancel₀ hk.1.ne' hs,mul_left_cancel₀ hk.1.ne' hc⟩,?_⟩
  rintro ⟨j,v⟩ ⟨hj,eq,hv,sv,cv⟩
  have kj : j=k := unique j ⟨hj,eq⟩
  subst j
  have vp := phase v ⟨hv,congrArg (k*·) sv,congrArg (k*·) cv⟩
  exact Prod.ext rfl vp

theorem nonzero_winding_parameters {x y σ : ℝ} (target : x≠0 ∨ y≠0)
    (n : ℕ) (hn : 0<n) (sign : σ^2=1) :
    ∃! q, parameters x y (√(x^2+y^2)) (2*n) σ q := by
  have h : 0<x^2+y^2 := by rcases target with h|h <;> nlinarith [sq_pos_of_ne_zero h,sq_nonneg x,sq_nonneg y]
  exact canonical_parameters (sqrt_pos.mpr h) (sq_sqrt h.le).symm (by positivity) sign

theorem half_turn_parameters {x y σ : ℝ} (target : x≠0 ∨ y≠0) (n : ℕ) (sign : σ^2=1) :
    ∃! q, parameters x y (√(x^2+y^2)) (2*n+1) σ q := by
  have h : 0<x^2+y^2 := by rcases target with h|h <;> nlinarith [sq_pos_of_ne_zero h,sq_nonneg x,sq_nonneg y]
  exact canonical_parameters (sqrt_pos.mpr h) (sq_sqrt h.le).symm (by positivity) sign

theorem separatrix_angle_strictMono : StrictMono (fun u : ℝ => arcsin (tanh u)) := by
  intro u v huv
  have dom (x : ℝ) : tanh x ∈ Ioo (-1:ℝ) 1 := ⟨neg_one_lt_tanh _,tanh_lt_one _⟩
  apply strictMonoOn_arcsin (Ioo_subset_Icc_self (dom u)) (Ioo_subset_Icc_self (dom v))
  exact (artanh_lt_artanh_iff (dom u) (dom v)).mp (by simpa only [artanh_tanh] using huv)

theorem separatrix_heading_range {p T : ℝ} (ht : 0<T) :
    arcsin (tanh p)-arcsin (tanh (p+T)) ∈ Ioo (-π) 0 := by
  constructor
  · linarith [(neg_pi_div_two_lt_arcsin.mpr (neg_one_lt_tanh p)),(arcsin_lt_pi_div_two.mpr (tanh_lt_one (p+T)))]
  · exact sub_neg.mpr (separatrix_angle_strictMono (show p<p+T by linarith))

theorem separatrix_excludes_full_turn {p T σ : ℝ} (ht : 0<T) (sign : σ=1 ∨ σ= -1) (m : ℤ) :
    σ*(arcsin (tanh p)-arcsin (tanh (p+T))) ≠ (m:ℝ)*(2*π) := by
  have h := separatrix_heading_range (p := p) ht
  have L := h.1
  have U := h.2
  rcases lt_trichotomy m 0 with neg|zero|pos
  · have hm : (m:ℝ) ≤ -1 := by exact_mod_cast (show m≤ -1 by omega)
    have B := mul_le_mul_of_nonneg_right hm (show 0≤2*π by positivity)
    rcases sign with rfl|rfl <;> intro eq <;> linarith [pi_pos]
  · subst m; rcases sign with rfl|rfl <;> simp only [Int.cast_zero,zero_mul,one_mul,neg_mul] <;> linarith
  · have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1≤m by omega)
    have B := mul_le_mul_of_nonneg_right hm (show 0≤2*π by positivity)
    rcases sign with rfl|rfl <;> intro eq <;> linarith [pi_pos]

/-- Oscillating endpoint chart with midpoint specified in Jacobi time. -/
def oscillatingChart (J : JacobiCore) (σ ψ p : ℝ) : ℝ × ℝ × ℝ :=
  let q := p-J.eps p
  let f₂ := J.k^2*J.c p*J.s p+J.d p*q
  (q*J.c (ψ+p)/(J.k*J.c p), -σ*f₂*J.s (ψ+p)/(J.k*J.c p),
    -σ*J.s p*J.d (ψ+p)/J.c p)

theorem zero_heading_chart (J : JacobiCore) (n : ℕ) (σ ψ : ℝ) :
    oscillatingChart J σ ψ (2*n*J.K) =
    (2*n*((J.K-J.E)/J.k)*J.c ψ, -σ*(2*n*((J.K-J.E)/J.k))*J.s ψ,0) := by
  have P := J.eps_even n
  have S : J.s (2*n*J.K)=0 := by simpa [J.s0] using J.s_shift_n n 0
  have C : J.c (2*n*J.K)=(-1:ℝ)^n := by simpa [J.c0] using J.c_shift_n n 0
  have D : J.d (2*n*J.K)=1 := by simpa [J.d0] using J.d_shift_n n 0
  unfold oscillatingChart
  simp only [P,S,C,D,J.c_shift_n,J.s_shift_n,mul_zero,zero_mul,zero_div,zero_add,one_mul,Prod.mk.injEq]
  constructor
  · field_simp [J.k_pos.ne']
  · constructor
    · field_simp [J.k_pos.ne']
    · trivial

theorem chart_target_iff {x y R σ : ℝ} (n : ℕ) (hn : 0<n) (hr : 0<R)
    (circle : x^2+y^2=R^2) (sign : σ^2=1) (k ψ : ℝ) (hk : k ∈ Ioo (0:ℝ) 1) :
    let J := core k hk.1 hk.2
    oscillatingChart J σ ψ (2*n*K k)=(-y/2,-x/2,0) ↔
    R=4*n*H k ∧ sn k hk.1 hk.2 ψ=σ*x/R ∧ cn k hk.1 hk.2 ψ= -y/R := by
  intro J
  change oscillatingChart J σ ψ (2*n*J.K)=_ ↔ _
  have Eeq : J.E=E k := full_E k hk.1 hk.2
  rw [zero_heading_chart,Eeq]
  change ((2*n*H k*cn k hk.1 hk.2 ψ,-σ*(2*n*H k)*sn k hk.1 hk.2 ψ,(0:ℝ)) = _) ↔ _
  let A := 4*n*H k
  let s := sn k hk.1 hk.2 ψ
  let c := cn k hk.1 hk.2 ψ
  have sc : s^2+c^2=1 := (add_comm _ _).trans (J.sc ψ)
  have hh : 0<H k := div_pos (sub_pos.mpr (by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K)) hk.1
  have pos : 0<A := by dsimp [A]; positivity
  constructor
  · intro eq
    have fst := congrArg Prod.fst eq
    have snd := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) eq
    change 2*n*H k*c= -y/2 at fst
    change -σ*(2*n*H k)*s= -x/2 at snd
    have X : x=σ*A*s := by dsimp [A]; linarith
    have Y : y= -A*c := by dsimp [A]; linarith
    have sq : R^2=A^2 := by rw [←circle,X,Y]; linear_combination A^2*sc + A^2*s^2*sign
    have RA : R=A := by nlinarith only [sq,hr,pos]
    refine ⟨RA,(eq_div_iff hr.ne').mpr ?_,(eq_div_iff hr.ne').mpr ?_⟩
    · change s*R=σ*x; rw [RA,X]; linear_combination -(A*s)*sign
    · change c*R= -y; rw [RA,Y]; ring
  · rintro ⟨RA,hs,hc⟩
    have S := (eq_div_iff hr.ne').mp hs
    have C := (eq_div_iff hr.ne').mp hc
    rw [RA] at S C
    apply Prod.ext
    · dsimp; linarith only [C]
    · apply Prod.ext
      · dsimp; linear_combination -σ/2*S - x/2*sign
      · rfl

/-- Initial modulus, canonical phase and positive flight time in the displayed C₁ chart.
The amplitude difference is unsigned; the signed lifted heading multiplies it by −σ. -/
def windingSource (x y σ : ℝ) (n : ℕ) (z : (ℝ × ℝ) × ℝ) : Prop :=
  ∃ hk : z.1.1 ∈ Ioo (0:ℝ) 1, z.1.2 ∈ Ico 0 (4*K z.1.1) ∧ 0<z.2 ∧
    amplitude z.1.1 hk.1 hk.2 (z.1.2+z.2)-amplitude z.1.1 hk.1 hk.2 z.1.2=2*n*π ∧
    oscillatingChart (core z.1.1 hk.1 hk.2) σ z.1.2 (z.2/2)=(-y/2,-x/2,0)

theorem windingSource_iff {x y σ : ℝ} (target : x≠0 ∨ y≠0) (n : ℕ) (hn : 0<n)
    (sign : σ^2=1) (q : ℝ × ℝ) (T : ℝ) :
    windingSource x y σ n (q,T) ↔
    parameters x y (√(x^2+y^2)) (2*n) σ q ∧ T=4*n*K q.1 := by
  let R := √(x^2+y^2)
  have h : 0<x^2+y^2 := by rcases target with h|h <;> nlinarith [sq_pos_of_ne_zero h,sq_nonneg x,sq_nonneg y]
  have hr : 0<R := sqrt_pos.mpr h
  have circ : x^2+y^2=R^2 := (sq_sqrt h.le).symm
  have clock (hk : q.1∈Ioo (0:ℝ) 1) :
      amplitude q.1 hk.1 hk.2 (q.2+T)-amplitude q.1 hk.1 hk.2 q.2=2*n*π ↔ T=4*n*K q.1 := by
    convert lifted_time_iff hk q.2 T (2*n) using 2 <;> push_cast <;> ring
  have chart (hk : q.1∈Ioo (0:ℝ) 1) := chart_target_iff n hn hr circ sign q.1 q.2 hk
  constructor
  · rintro ⟨hk,hp,_,head,sp⟩
    have t := (clock hk).mp head
    change oscillatingChart _ σ q.2 (T/2)=_ at sp
    rw [t,show 4*(n:ℝ)*K q.1/2=2*n*K q.1 by ring] at sp
    obtain ⟨r,s,c⟩ := (chart hk).mp sp
    exact ⟨⟨hk,by convert r using 1; ring,hp,s,c⟩,t⟩
  · rintro ⟨⟨hk,r,hp,s,c⟩,t⟩
    refine ⟨hk,hp,?_,(clock hk).mpr t,?_⟩
    · change 0<T; rw [t]; positivity [K_pos q.1 hk.1 hk.2]
    · change oscillatingChart _ σ q.2 (T/2)=_
      rw [t,show 4*(n:ℝ)*K q.1/2=2*n*K q.1 by ring]
      exact (chart hk).mpr ⟨by convert r using 1; ring,s,c⟩

theorem unique_winding_source {x y σ : ℝ} (target : x≠0 ∨ y≠0) (n : ℕ) (hn : 0<n)
    (sign : σ^2=1) : ∃! z, windingSource x y σ n z := by
  obtain ⟨q,hq,uq⟩ := nonzero_winding_parameters target n hn sign
  refine ⟨(q,4*n*K q.1),(windingSource_iff target n hn sign _ _).mpr ⟨hq,rfl⟩,?_⟩
  rintro ⟨v,t⟩ hz
  obtain ⟨hv,ht⟩ := (windingSource_iff target n hn sign _ _).mp hz
  have eq := uq v hv
  subst v
  exact Prod.ext rfl ht

/-- A signed C₁ chart preimage indexed directly by its integer lifted heading. -/
def signedSource (x y : ℝ) (ℓ : ℤ) (v : ℝ × (ℝ × ℝ) × ℝ) : Prop :=
  (v.1=1 ∨ v.1= -1) ∧ ∃ hk : v.2.1.1 ∈ Ioo (0:ℝ) 1,
    v.2.1.2 ∈ Ico 0 (4*K v.2.1.1) ∧ 0<v.2.2 ∧
    v.1*(amplitude v.2.1.1 hk.1 hk.2 v.2.1.2 -
      amplitude v.2.1.1 hk.1 hk.2 (v.2.1.2+v.2.2))=ℓ*(2*π) ∧
    oscillatingChart (core v.2.1.1 hk.1 hk.2) v.1 v.2.1.2 (v.2.2/2)=(-y/2,-x/2,0)

theorem signed_source_iff {x y : ℝ} {ℓ : ℤ} (hℓ : ℓ≠0) (σ : ℝ) (z : (ℝ × ℝ) × ℝ) :
    signedSource x y ℓ (σ,z) ↔ σ= -(ℓ.sign:ℝ) ∧ windingSource x y σ ℓ.natAbs z := by
  have prod : (ℓ.sign:ℝ)*(ℓ.natAbs:ℝ)=(ℓ:ℝ) := by
    simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) (Int.sign_mul_natAbs ℓ)
  have cases' : (ℓ.sign:ℝ)=1 ∨ (ℓ.sign:ℝ)= -1 := by
    rcases lt_or_gt_of_ne hℓ with h|h
    · right; rw [Int.sign_eq_neg_one_of_neg h]; norm_num
    · left; rw [Int.sign_eq_one_of_pos h]; norm_num
  have hn : (0:ℝ)<ℓ.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hℓ
  constructor
  · rintro ⟨sg,hk,hp,ht,head,sp⟩
    change σ*(_-_)=(ℓ:ℝ)*(2*π) at head
    have d := amplitude_strictMono _ hk.1 hk.2 (show z.1.2<z.1.2+z.2 by linarith)
    have np := mul_pos hn pi_pos
    rw [←prod] at head
    rcases sg with rfl|rfl <;> rcases cases' with e|e <;> rw [e] at head ⊢ <;>
      first | exfalso; linarith | exact ⟨by norm_num, hk,hp,ht,by linarith,sp⟩
  · rintro ⟨rfl,hk,hp,ht,head,sp⟩
    refine ⟨?_,hk,hp,ht,?_,sp⟩
    · rcases cases' with h|h <;> rw [h] <;> norm_num
    · change -(ℓ.sign:ℝ)*(_-_)=(ℓ:ℝ)*(2*π)
      rw [←prod]
      linear_combination (ℓ.sign:ℝ)*head

theorem unique_integer_winding_source {x y : ℝ} (target : x≠0 ∨ y≠0) {ℓ : ℤ} (hℓ : ℓ≠0) :
    ∃! v, signedSource x y ℓ v := by
  have sg : (-(ℓ.sign:ℝ))^2=1 := by
    rcases lt_or_gt_of_ne hℓ with h|h
    · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
    · rw [Int.sign_eq_one_of_pos h]; norm_num
  obtain ⟨z,hz,un⟩ := unique_winding_source target ℓ.natAbs (Int.natAbs_pos.mpr hℓ) sg
  refine ⟨(_,z),(signed_source_iff hℓ _ _).mpr ⟨rfl,hz⟩,?_⟩
  rintro ⟨σ,v⟩ h
  obtain ⟨rfl,hv⟩ := (signed_source_iff hℓ _ _).mp h
  exact Prod.ext rfl (un v hv)

end JacobiConcrete.Winding
