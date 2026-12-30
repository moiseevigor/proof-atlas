import SE2Conjugate.MaxwellOrder
import SE2Conjugate.DisplacementBounds

noncomputable section
namespace JacobiConcrete
open Real Set

/-- Interchange the two half-open halves of the phase circle. -/
def halfTurn (K ψ : ℝ) := if ψ<2*K then ψ+2*K else ψ-2*K

theorem halfTurn_phase {K ψ : ℝ} (h : ψ∈Ico 0 (4*K)) :
    halfTurn K ψ∈Ico 0 (4*K) ∧ halfTurn K (halfTurn K ψ)=ψ := by
  obtain ⟨hl,hu⟩ := h
  by_cases lt : ψ<2*K
  · have right : ¬ψ+2*K<2*K := by linarith
    simp only [halfTurn,if_pos lt,if_neg right,add_sub_cancel_right]
    exact ⟨⟨by linarith,by linarith⟩,trivial⟩
  · have left : ψ-2*K<2*K := by linarith
    simp only [halfTurn,if_neg lt,if_pos left,sub_add_cancel]
    exact ⟨⟨by linarith,by linarith⟩,trivial⟩

private theorem shift_endpoint (J : JacobiCore) (σ ψ t : ℝ) :
    J.toJacobiFull.endpointTheta (ψ+2*J.K) t = -J.toJacobiFull.endpointTheta ψ t ∧
    J.toJacobiFull.endpointX σ (ψ+2*J.K) t = -J.toJacobiFull.endpointX σ ψ t ∧
    J.toJacobiFull.endpointY σ (ψ+2*J.K) t = J.toJacobiFull.endpointY σ ψ t := by
  have ss (u : ℝ) : J.toJacobiFull.s (u+2*J.K)=-J.toJacobiFull.s u := J.s_shift u
  have cs (u : ℝ) : J.toJacobiFull.c (u+2*J.K)=-J.toJacobiFull.c u := J.c_shift u
  have ds (u : ℝ) : J.toJacobiFull.d (u+2*J.K)=J.toJacobiFull.d u := J.d_shift u
  have epss (u : ℝ) : J.toJacobiFull.eps (u+2*J.K)=J.toJacobiFull.eps u+2*J.E := J.eps_shift u
  have terminal : J.toJacobiFull.terminalPhase (ψ+2*J.K) t=J.toJacobiFull.terminalPhase ψ t+2*J.K := by
    unfold JacobiFull.terminalPhase; ring
  have W : J.toJacobiFull.endpointW (ψ+2*J.K) t=J.toJacobiFull.endpointW ψ t := by
    unfold JacobiFull.endpointW; rw [terminal,epss,epss]; ring
  have angle (p) : J.toJacobiFull.rotationAngle (p+2*J.K)= -J.toJacobiFull.rotationAngle p := by
    simp [JacobiFull.rotationAngle,ss]
  constructor
  · unfold JacobiFull.endpointTheta; rw [terminal,angle,angle]; ring
  · constructor
    · unfold JacobiFull.endpointX; rw [W,terminal,ds,cs,cs,ss]; ring
    · unfold JacobiFull.endpointY; rw [W,terminal,ds,cs,cs,ss]; ring

theorem halfTurn_endpoint (J : JacobiCore) (σ ψ t : ℝ) :
    J.toJacobiFull.endpointTheta (halfTurn J.K ψ) t = -J.toJacobiFull.endpointTheta ψ t ∧
    J.toJacobiFull.endpointX σ (halfTurn J.K ψ) t = -J.toJacobiFull.endpointX σ ψ t ∧
    J.toJacobiFull.endpointY σ (halfTurn J.K ψ) t = J.toJacobiFull.endpointY σ ψ t := by
  unfold halfTurn
  split_ifs
  · exact shift_endpoint J σ ψ t
  · obtain ⟨h,x,y⟩ := shift_endpoint J σ (ψ-2*J.K) t
    rw [sub_add_cancel] at h x y
    exact ⟨by linarith,by linarith,y.symm⟩

private abbrev Source := ℝ×(ℝ×ℝ×ℝ)
def reflectPhase (p : Source) : Source :=
  (p.1,p.2.1,halfTurn (K p.2.1) p.2.2.1,p.2.2.2)
def flipSign (p : Source) : Source := (-p.1,p.2)

private theorem reflect_mem {α R : ℝ} {p : Source} (hp : p∈signedRayFiber α R) :
    reflectPhase p∈signedRayFiber (-α) R ∧ reflectPhase (reflectPhase p)=p := by
  rcases p with ⟨σ,k,ψ,t⟩
  obtain ⟨hk,hs,hψ,ht,hθ,hx,hy⟩ := hp
  let J := full k hk.1 hk.2
  obtain ⟨ph,inv⟩ := halfTurn_phase hψ
  obtain ⟨ang,x,y⟩ := halfTurn_endpoint (core k hk.1 hk.2) σ ψ t
  change J.endpointTheta (halfTurn J.K ψ) t= -J.endpointTheta ψ t at ang
  change J.endpointX σ (halfTurn J.K ψ) t= -J.endpointX σ ψ t at x
  change J.endpointY σ (halfTurn J.K ψ) t=J.endpointY σ ψ t at y
  change J.endpointTheta ψ t=2*α at hθ
  change J.endpointX σ ψ t=R*sin α at hx
  change J.endpointY σ ψ t= -(R*cos α) at hy
  refine ⟨⟨hk,hs,ph,ht,?_,?_,?_⟩,?_⟩
  · change J.endpointTheta (halfTurn J.K ψ) t=_
    rw [ang,hθ]; ring
  · change J.endpointX σ (halfTurn J.K ψ) t=_
    rw [x,hx,sin_neg]; ring
  · change J.endpointY σ (halfTurn J.K ψ) t=_
    rw [y,hy,cos_neg]
  · change (σ,k,halfTurn J.K (halfTurn J.K ψ),t)=(σ,k,ψ,t)
    rw [inv]

theorem ray_reflection_image (α R : ℝ) :
    signedRayFiber (-α) R=reflectPhase '' signedRayFiber α R := by
  ext p
  constructor
  · intro h
    obtain ⟨hp,inv⟩ := reflect_mem h
    exact ⟨_,by simpa using hp,inv⟩
  · rintro ⟨u,hu,rfl⟩
    exact (reflect_mem hu).1

private theorem flip_mem {α R : ℝ} {p : Source} (hp : p∈signedRayFiber α R) :
    flipSign p∈signedRayFiber α (-R) := by
  rcases p with ⟨σ,k,ψ,t⟩
  obtain ⟨hk,hs,hψ,ht,hθ,hx,hy⟩ := hp
  refine ⟨hk,by simpa [flipSign] using hs,hψ,ht,hθ,?_,?_⟩
  · simpa [flipSign,JacobiFull.endpointX] using congrArg Neg.neg hx
  · simpa [flipSign,JacobiFull.endpointY] using congrArg Neg.neg hy

theorem ray_negation_image (α R : ℝ) :
    signedRayFiber α (-R)=flipSign '' signedRayFiber α R := by
  ext p
  constructor
  · intro h
    exact ⟨_,by simpa using flip_mem h,by simp [flipSign]⟩
  · rintro ⟨u,hu,rfl⟩; exact flip_mem hu

/-- The two source symmetries preserve multiplicities, even before finiteness
is established. Phase reflection is injective on the canonical phase window. -/
theorem ray_card_symmetries (α R : ℝ) :
    (signedRayFiber (-α) R).encard=(signedRayFiber α R).encard ∧
    (signedRayFiber α (-R)).encard=(signedRayFiber α R).encard := by
  constructor
  · rw [ray_reflection_image]
    apply InjOn.encard_image
    intro u hu v hv eq
    exact (reflect_mem hu).2.symm.trans ((congrArg reflectPhase eq).trans (reflect_mem hv).2)
  · rw [ray_negation_image]
    apply InjOn.encard_image
    intro u _ v _ eq
    simpa [flipSign] using congrArg flipSign eq

theorem positive_ray_finite {α R : ℝ} (ha : α∈Ioo 0 (π/2)) (hr : 0<R) :
    (signedRayFiber α R).Finite := by
  classical
  let s := sin α
  let N : ℕ := (if 2*(artanh s-s)<R then 1 else 0)+
    2*{n : ℕ | 0<n ∧ Seam.threshold n s<R}.ncard+
    {n : ℕ | 0<n ∧ Seam.threshold n s=R}.ncard+
    2*{n : ℕ | maxwellTransitionRadius n α<R}.ncard
  apply finite_of_encard_eq_coe (k:=N)
  rw [signed_ray_count ha hr]
  dsimp [N,s]; split_ifs <;> push_cast <;> rfl

/-- Every nonzero signed radius on either strict half-heading ray has a finite
positive-time rotating fiber with phases represented in [0,4K). -/
theorem signed_seam_finite {α R : ℝ} (ha : |α|∈Ioo 0 (π/2)) (hr : R≠0) :
    (signedRayFiber α R).Finite := by
  have atRadius (β : ℝ) (hb : β∈Ioo 0 (π/2)) : (signedRayFiber β R).Finite := by
    rcases lt_or_gt_of_ne hr with h|h
    · simpa only [neg_neg] using
        (ray_negation_image β (-R) ▸ (positive_ray_finite hb (neg_pos.mpr h)).image flipSign :
          (signedRayFiber β (- -R)).Finite)
    · exact positive_ray_finite hb h
  by_cases h : α<0
  · rw [abs_of_neg h] at ha
    simpa only [neg_neg] using
      (ray_reflection_image (-α) R ▸ (atRadius _ ha).image reflectPhase :
        (signedRayFiber (- -α) R).Finite)
  · rw [abs_of_nonneg (le_of_not_gt h)] at ha
    exact atRadius _ ha

namespace Seam

/-- Sharp rounding error for the zero-transverse contribution. A source at a
fold equality counts once. The bracket endpoints are strict on both sides. -/
theorem sharp_seam_error {s R : ℝ} (hs : 0<s) (hs1 : s<1) (hr : 2*(artanh s-s)<R) :
    let d := ((⋃ n,cellSources s R n).ncard : ℝ)-2*(R/Floquet.length s)
    (-2:ℝ)<d ∧ d<1 := by
  let L := Floquet.length s
  have hL : 0<L := by
    have H := (full s hs hs1).E_lt_K
    rw [full_E,full_K] at H
    exact mul_pos (by norm_num) (sub_pos.mpr H)
  have hQ : 0≤artanh s-s := by
    rw [← short_at_one hs hs1]
    exact intervalIntegral.integral_nonneg hs.le (fun x _ => by unfold shortDensity; positivity)
  let x := R/L
  have xp : 0<x := div_pos (by linarith) hL
  let M := ⌈x⌉₊-1
  let m := ⌊x-1/2⌋₊
  let B := {n : ℕ | 0<n ∧ threshold n s<R}
  let E := {n : ℕ | 0<n ∧ threshold n s=R}
  have bounds {n : ℕ} (hn : 0<n) :
      n*L+2*(artanh s-s)<threshold n s ∧ threshold n s<(n+1/2 : ℝ)*L := by
    obtain ⟨c,hc,hmin,he⟩ := threshold_attained hs hs1 hn
    rw [he]; exact minimum_bounds hs hs1 hn hc hmin
  have ml : (M:ℝ)<x := by
    have hc : 0<⌈x⌉₊ := Nat.ceil_pos.mpr xp
    dsimp [M]; rw [Nat.cast_sub (by omega : 1≤⌈x⌉₊)]
    have := Nat.ceil_lt_add_one xp.le
    push_cast; linarith
  have sub : B∪E ⊆ Ioc 0 M := by
    rintro n (hn|hn)
    all_goals
      have lo := (bounds hn.1).1
      have nx : (n:ℝ)<x := (lt_div_iff₀ hL).mpr (by
        first | linarith [show threshold n s<R from hn.2] | linarith [show threshold n s=R from hn.2])
      have hc := Nat.lt_ceil.mpr nx
      exact ⟨hn.1,by dsimp [M]; omega⟩
  have fin := (Set.finite_Ioc 0 M).subset sub
  have dis : Disjoint B E := disjoint_left.mpr fun _ hb he => hb.2.ne he.2
  have high := ncard_le_ncard sub (Set.finite_Ioc 0 M)
  rw [ncard_union_eq dis (fin.subset subset_union_left) (fin.subset subset_union_right),
    ncard_Ioc_nat,Nat.sub_zero] at high
  have low : (Ioc 0 m : Set ℕ) ⊆ B := by
    intro n hn
    have hn0 := hn.1
    have hn' := hn.2
    have nonneg : 0≤x-1/2 := by
      by_contra! h
      have hz : m=0 := Nat.floor_eq_zero.mpr (by linarith)
      omega
    have nbound : (n:ℝ)≤x-1/2 := (Nat.cast_le.mpr hn').trans (Nat.floor_le nonneg)
    refine ⟨hn0,((bounds hn0).2).trans_le ((le_div_iff₀ hL).mp ?_)⟩
    change (n:ℝ)+1/2≤x; linarith
  have lo := ncard_le_ncard low (fin.subset subset_union_left)
  rw [ncard_Ioc_nat,Nat.sub_zero] at lo
  have C : (⋃ n,cellSources s R n).encard=((1+2*B.ncard+E.ncard : ℕ) : ℕ∞) := by
    rw [seam_count hs hs1,if_pos hr]; push_cast; rfl
  have val : (⋃ n,cellSources s R n).ncard=1+2*B.ncard+E.ncard := by rw [ncard_def,C]; simp
  have upper : (2*B.ncard+E.ncard : ℝ)≤2*(M:ℝ) := by exact_mod_cast (by omega : 2*B.ncard+E.ncard≤2*M)
  have lower : (m:ℝ)≤B.ncard := by exact_mod_cast lo
  have hfloor := Nat.lt_floor_add_one (x-1/2)
  change x-1/2<(m:ℝ)+1 at hfloor
  change -2<((⋃ n,cellSources s R n).ncard:ℝ)-2*x ∧ _
  rw [val]; push_cast
  change _ ∧ 1+2*(B.ncard:ℝ)+E.ncard-2*x<1
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) E.ncard]

end Seam
/-- The incomplete longitudinal primitive is strictly between its endpoint
values for an amplitude strictly inside the first quadrant. -/
theorem ray_quarter_gap {k θ : ℝ} (hk : k∈Ioo (0:ℝ) 1) (ht : θ∈Ioo 0 (π/2)) :
    0<firstIntegral k θ-secondIntegral k θ ∧
    firstIntegral k θ-secondIntegral k θ<Floquet.length k/4 := by
  let J := full k hk.1 hk.2
  have mono : StrictMono (fun A => firstIntegral k A-secondIntegral k A) := by
    have H := J.toJacobiInit.longitudinal_strict.comp (firstIntegral_strictMono k hk.1 hk.2)
    have E (A : ℝ) : J.toJacobiData.q (firstIntegral k A)=firstIntegral k A-secondIntegral k A := by
      change firstIntegral k A-secondIntegral k (amplitude k hk.1 hk.2 (firstIntegral k A))=_
      rw [amplitude_integral]
    intro a b hab
    simpa only [Function.comp_apply,E] using H hab
  have lo := mono ht.1
  have hi := mono ht.2
  refine ⟨by simpa [firstIntegral_zero,secondIntegral_zero] using lo,?_⟩
  change _<4*(firstIntegral k (π/2)-secondIntegral k (π/2))/4
  linarith

theorem sharp_off_seam_error {α R : ℝ} (ha : α∈Ioo 0 (π/2)) (hr : 2*sin α<R) :
    let k := sqrt (raySelectedModulus α R)
    let d := ((⋃ n,offRayCell n α R).ncard:ℝ)-2*(R/Floquet.length k)
    (-2:ℝ)<d ∧ d<1 := by
  intro k d
  let s := sin α
  let c := cos α
  have sp : 0<s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have cp : 0<c := cos_pos_of_mem_Ioo ⟨by linarith [ha.1,pi_pos],ha.2⟩
  change 2*s<R at hr
  have rp : 0<R := by linarith
  let h := 2*s*c/R
  have hp : 0<h := by dsimp [h]; positivity
  have hc : h<c := (div_lt_iff₀ rp).mpr (by nlinarith [mul_pos (sub_pos.mpr hr) cp])
  have eq : k^2=s^2+h^2 := sq_sqrt (add_nonneg (sq_nonneg s) (sq_nonneg h))
  have hk : k∈Ioo (0:ℝ) 1 := by
    have pos : 0<k := sqrt_pos.mpr (show 0<s^2+h^2 by positivity)
    have sc : s^2+c^2=1 := sin_sq_add_cos_sq α
    exact ⟨pos,by nlinarith [(sq_lt_sq₀ hp.le cp.le).mpr hc,sq_nonneg (k-1)]⟩
  let θ := arctan (s/h)
  have ht : θ∈Ioo 0 (π/2) := ⟨arctan_pos.mpr (div_pos sp hp),arctan_lt_pi_div_two _⟩
  let q := firstIntegral k θ-secondIntegral k θ
  let L := Floquet.length k
  obtain ⟨qpos,qlt⟩ := ray_quarter_gap hk ht
  change 0<q at qpos
  change q<L/4 at qlt
  have Lpos : 0<L := by linarith
  let M := rayCenterLevel α R
  have mval : M=(R+2*q)/L-1 := ray_center_integral ha hr
  have lower : R/L-1<M := by rw [mval]; have := (div_lt_div_iff_of_pos_right Lpos).mpr (by linarith : R<R+2*q); linarith
  have upper : M<R/L-1/2 := by
    rw [mval,add_div]; have := (div_lt_iff₀ Lpos).mpr (by linarith : 2*q<1/2*L); linarith
  have lm := Nat.le_ceil M
  have um := Nat.ceil_lt_add_one_of_gt_neg_one (show -1<M by linarith [div_pos rp Lpos])
  have count : (⋃ n,offRayCell n α R).ncard=2*⌈M⌉₊ := by
    rw [ncard_def,ray_ceiling_count ha hr]; simp [M]
  change (-2:ℝ)<((⋃ n,offRayCell n α R).ncard:ℝ)-2*(R/L) ∧ ((⋃ n,offRayCell n α R).ncard:ℝ)-2*(R/L)<1
  rw [count]; push_cast
  constructor <;> linarith

/-- The two strict errors add for the full, signed rotating fiber. -/
theorem ray_bounded_count_error {α R : ℝ} (ha : α∈Ioo 0 (π/2))
    (hr : 2*sin α<R) (hq : 2*(artanh (sin α)-sin α)<R) :
    let s := sin α
    let k := sqrt (raySelectedModulus α R)
    let d := ((signedRayFiber α R).ncard:ℝ)-2*(R/Floquet.length s)-2*(R/Floquet.length k)
    (-4:ℝ)<d ∧ d<2 := by
  intro s k d
  have sp : 0<s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have cp := cos_pos_of_mem_Ioo (show α∈Ioo (-(π/2)) (π/2) from ⟨by linarith [ha.1,pi_pos],ha.2⟩)
  have sl : s<1 := by dsimp [s]; nlinarith [sin_sq_add_cos_sq α,sq_pos_of_pos cp,sq_nonneg (sin α-1)]
  have rp : 0<R := by change 2*s<R at hr; linarith
  let Z := ⋃ n,Seam.cellSources s R n
  let P := ⋃ n,offRayCell n α R
  have part : (signedRayFiber α R).ncard=Z.ncard+P.ncard := by
    change (signedRayFiber α R).encard.toNat=Z.encard.toNat+P.encard.toNat
    have eq : (signedRayFiber α R).encard=Z.encard+P.encard := by
      rw [signed_ray_count ha rp,Seam.seam_count sp sl,off_ray_total_count ha rp]
    rw [eq,ENat.toNat_add]
    · exact (Seam.seam_finite sp sl R).encard_lt_top.ne
    · change (⋃ n,offRayCell n α R).encard≠⊤
      rw [off_ray_total_count ha rp]
      exact_mod_cast ENat.natCast_ne_top (2*{n : ℕ | maxwellTransitionRadius n α<R}.ncard)
  obtain ⟨zlo,zhi⟩ := Seam.sharp_seam_error sp sl hq
  obtain ⟨plo,phi⟩ := sharp_off_seam_error ha hr
  change (-2:ℝ)<(Z.ncard:ℝ)-2*(R/Floquet.length s) at zlo
  change (Z.ncard:ℝ)-2*(R/Floquet.length s)<1 at zhi
  change (-2:ℝ)<(P.ncard:ℝ)-2*(R/Floquet.length k) at plo
  change (P.ncard:ℝ)-2*(R/Floquet.length k)<1 at phi
  dsimp only [d]; rw [part]; push_cast; constructor <;> linarith

end JacobiConcrete
