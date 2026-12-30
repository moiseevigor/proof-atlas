import SE2Conjugate.PositiveCellSum
import SE2Conjugate.NormalizedElliptic

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter Topology

def centralRadius (n : ℕ) (k : ℝ) := 2*n*(K k-Floquet.E k)

/-- Evaluation of the full endpoint map at the central time with arbitrary midpoint. -/
theorem central_endpoint {k : ℝ} (hk : k∈Ioo 0 1) (n : ℕ) (σ τ : ℝ) :
    let J := core k hk.1 hk.2
    let p := 2*n*K k
    let q := centralRadius n k
    J.halfAngleTarget σ (τ-p) (2*k*p) =
      ((σ*q*J.d τ,σ*(-1:ℝ)^(n+1)*k*q*J.s τ),0) := by
  intro J p q
  have sp := J.s_even n
  have ep := J.eps_even n
  have cp := J.c_even n
  change J.s p=0 at sp
  change J.c p=(-1)^n at cp
  have dp : J.d p=1 := by
    have H := J.sd p
    rw [sp] at H
    nlinarith [J.d_pos p]
  have qr : J.toJacobiFull.q p=q := by
    change p-J.eps p=q
    change J.eps p=2*n*(full k hk.1 hk.2).E at ep
    rw [full_E] at ep
    rw [ep];dsimp [p,q,centralRadius];ring
  have fr : J.toJacobiFull.f1 p= -((-1)^n*q) := by
    change J.c p*(J.eps p-p)-J.d p*J.s p=_
    change p-J.eps p=q at qr
    rw [cp,sp,←qr];ring
  change J.halfAngleTarget σ (τ-p) (2*J.k*p)=_
  rw [J.half_angle_atlas,qr,fr,sp,dp]
  rw [show J.k=k from rfl];simp [pow_succ]; constructor <;> ring

private theorem radius_mono {n : ℕ} (hn : 0<n) :
    StrictMonoOn (centralRadius n) (Ioo 0 1) := by
  have F : StrictMonoOn Floquet.length (Ioo 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
    · exact fun x hx => (Floquet.length_derivative hx).1.continuousAt.continuousWithinAt
    · exact fun x hx => (Floquet.length_derivative (interior_subset hx)).2
  intro x hx y hy lt
  have H := F hx hy lt
  change 4*(K x-Floquet.E x)<4*(K y-Floquet.E y) at H
  exact mul_lt_mul_of_pos_left (by linarith) (show 0<2*(n:ℝ) by positivity)

/-- Each positive radius selects exactly one modulus at every positive central period. -/
theorem central_radius_range {n : ℕ} (hn : 0<n) :
    BijOn (centralRadius n) (Ioo 0 1) (Ioi 0) := by
  have lower : Tendsto (centralRadius n) (𝓝[>] 0) (𝓝 0) := by
    have sq : Tendsto (fun k : ℝ => k^2) (𝓝[>] 0) (𝓝 0) := by
      simpa [Pi.pow_def] using ((continuousAt_id (x:=(0:ℝ))).pow 2).continuousWithinAt (s:=Ioi 0) |>.tendsto
    have H := (sq.mul ((FirstCaustic.normalized_length_analytic (m:=0) (by norm_num)).continuousAt.tendsto.comp sq)).const_mul ((n:ℝ)/2)
    simp only [zero_mul,mul_zero] at H
    apply H.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with k hk
    have m : k^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos hk.1,by nlinarith [hk.1,hk.2]⟩
    have F := FirstCaustic.physical_length_factor m
    rw [sqrt_sq hk.1.le] at F
    change (n:ℝ)/2*(k^2*FirstCaustic.normalizedLength (k^2))=centralRadius n k
    rw [←F];unfold centralRadius Floquet.length;ring
  have upper : Tendsto (centralRadius n) (𝓝[<] 1) atTop := by
    have sq : Tendsto (fun k : ℝ => k^2) (𝓝[<] 1) (𝓝[<] 1) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa [Pi.pow_def] using ((continuousAt_id (x:=(1:ℝ))).pow 2).continuousWithinAt (s:=Iio 1) |>.tendsto
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with k hk
        exact show k^2<1 by nlinarith [hk.1,hk.2]
    apply ((Seam.drift_upper_limit.comp sq).const_mul_atTop (show 0<(n:ℝ)/2 by positivity)).congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with k hk
    change (n:ℝ)/2*(4*(K (√(k^2))-Floquet.E (√(k^2))))=centralRadius n k
    rw [sqrt_sq hk.1.le];unfold centralRadius;ring
  refine ⟨fun k hk => mul_pos (show 0<2*(n:ℝ) by positivity) (sub_pos.mpr ?_), (radius_mono hn).injOn,?_⟩
  · simpa only [full_E,full_K] using (full k hk.1 hk.2).E_lt_K
  · apply isPreconnected_Ioo.intermediate_value_Ioi (le_principal_iff.mpr (Ioo_mem_nhdsGT zero_lt_one))
      (le_principal_iff.mpr (Ioo_mem_nhdsLT zero_lt_one)) _ lower upper
    exact fun k hk => (continuousAt_const.mul (((hasDerivAt_K k hk.1 hk.2).sub
      (hasDerivAt_completeSecond k hk.1 hk.2)).continuousAt)).continuousWithinAt

/-- At the selected modulus, comparing k with the angular threshold is equivalent
to comparing the central label with the target's scalar index. -/
theorem central_index_comparison {r ν k : ℝ} {n : ℕ} (hn : 0<n) (hk : k∈Ioo 0 1)
    (hν : ν∈Ioo 0 1) (radius : centralRadius n k=r) :
    let S := r/(2*(K ν-Floquet.E ν))
    (ν<k ↔ (n:ℝ)<S) ∧ (k=ν ↔ (n:ℝ)=S) ∧ (k<ν ↔ S<n) := by
  intro S
  have gp : 0<2*(K ν-Floquet.E ν) := mul_pos (by norm_num) (sub_pos.mpr (by simpa only [full_E,full_K] using (full ν hν.1 hν.2).E_lt_K))
  have eq : centralRadius n ν=(n:ℝ)*(2*(K ν-Floquet.E ν)) := by unfold centralRadius;ring
  dsimp only [S];rw [lt_div_iff₀ gp,eq_div_iff gp.ne',div_lt_iff₀ gp,←radius,←eq]
  exact ⟨((radius_mono hn).lt_iff_lt hν hk).symm,((radius_mono hn).eq_iff_eq hk hν).symm.trans eq_comm,((radius_mono hn).lt_iff_lt hk hν).symm⟩

/-- Swapping sine and cosine gives an involution on the canonical period.
It transfers the previously verified cosine count to sine levels. -/
theorem central_sine_count {k : ℝ} (hk : k∈Ioo 0 1) (s : ℝ) :
    let J := core k hk.1 hk.2
    {τ ∈ Ico 0 (4*K k) | J.s τ=s}.encard =
      if 1<s^2 then 0 else if s^2=1 then 1 else 2 := by
  intro J
  let I := Ico 0 (4*K k)
  have pick (x : ℝ) : ∃! y, y∈I ∧ J.s y=J.c x ∧ J.c y=J.s x := by
    obtain ⟨y,hy,un⟩ := signed_phase (k:=k) (s:=k*J.c x) (c:=k*J.s x) hk
      (by linear_combination k^2*J.sc x)
    refine ⟨y,⟨hy.1,mul_left_cancel₀ hk.1.ne' hy.2.1,mul_left_cancel₀ hk.1.ne' hy.2.2⟩,?_⟩
    rintro z ⟨hz,S,C⟩;exact un z ⟨hz,congrArg (k*·) S,congrArg (k*·) C⟩
  let swap := fun x => (pick x).exists.choose
  have spec (x : ℝ) := (pick x).exists.choose_spec
  have inv (x : ℝ) (hx : x∈I) : swap (swap x)=x :=
    (pick (swap x)).unique (spec (swap x)) ⟨hx,(spec x).2.2.symm,(spec x).2.1.symm⟩
  have bij : BijOn swap {x∈I | J.s x=s} {x∈I | J.c x=s} := by
    refine ⟨fun x hx => ⟨(spec x).1,(spec x).2.2.trans hx.2⟩,?_,?_⟩
    · intro x hx y hy e;exact (inv x hx.1).symm.trans ((congrArg swap e).trans (inv y hy.1))
    · intro y hy;exact ⟨swap y,⟨(spec y).1,(spec y).2.1.trans hy.2⟩,inv y hy.1⟩
  rw [←bij.injOn.encard_image,bij.image_eq]
  exact cosine_phase_count hk s

def centralPhases {k : ℝ} (hk : k∈Ioo 0 1) (n : ℕ) (σ U V : ℝ) :=
  let p := 2*n*K k
  {τ ∈ Ico 0 (4*K k) | (core k hk.1 hk.2).halfAngleTarget σ (τ-p) (2*k*p)=((U,V),0)}

/-- Squaring the two endpoint coordinates eliminates the midpoint phase. -/
theorem central_target_radius {k σ U V τ : ℝ} (hk : k∈Ioo 0 1) {n : ℕ} (hn : 0<n)
    (hs : σ^2=1) (mem : τ∈centralPhases hk n σ U V) :
    centralRadius n k=sqrt (U^2+V^2) := by
  obtain ⟨_,eq⟩ := mem
  rw [central_endpoint hk n σ τ] at eq
  obtain ⟨UV,_⟩ := Prod.mk.inj eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj UV
  let J := core k hk.1 hk.2
  have parity : ((-1:ℝ)^(n+1))^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have qr := (central_radius_range hn).mapsTo hk
  conv_lhs => rw [←sqrt_sq (show 0≤centralRadius n k from le_of_lt qr)]
  apply congrArg sqrt
  simp only [mul_pow,hs,parity,one_mul]
  change _=centralRadius n k^2*J.d τ^2 + k^2*centralRadius n k^2*J.s τ^2
  rw [J.sd];change _=centralRadius n k^2*(1-k^2*J.s τ^2)+_;ring

theorem central_phase_index_count {u v k σ ρ : ℝ} (hu : 0<u) (hv : 0<v)
    (hk : k∈Ioo 0 1) {n : ℕ} (hn : 0<n) (hs : σ^2=1) (hr : ρ^2=1)
    (radius : centralRadius n k=sqrt (u^2+v^2)) :
    let ν := v/sqrt (u^2+v^2)
    let S := sqrt (u^2+v^2)/(2*(K ν-Floquet.E ν))
    (centralPhases hk n σ (σ*u) (ρ*v)).encard =
      if (n:ℝ)<S then 2 else if (n:ℝ)=S then 1 else 0 := by
  intro ν S
  let J := core k hk.1 hk.2
  let r := sqrt (u^2+v^2)
  have rp : 0<r := sqrt_pos.mpr (by positivity)
  have rs : r^2=u^2+v^2 := sq_sqrt (by positivity)
  have hν : ν∈Ioo 0 1 := ⟨div_pos hv rp,(div_lt_one rp).mpr (by nlinarith [sq_pos_of_pos hu])⟩
  let a := σ*(-1:ℝ)^(n+1)
  have par : ((-1:ℝ)^(n+1))^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have asq : a^2=1 := by dsimp [a];rw [mul_pow,hs,par,one_mul]
  have an : a≠0 := by intro z;rw [z] at asq;norm_num at asq
  let t := ρ*v/(a*k*r)
  have den : a*k*r≠0 := mul_ne_zero (mul_ne_zero an hk.1.ne') rp.ne'
  have level : centralPhases hk n σ (σ*u) (ρ*v)={τ∈Ico 0 (4*K k) | J.s τ=t} := by
    ext τ
    simp only [centralPhases,mem_ofPred_eq,central_endpoint hk n σ τ,radius]
    change (_ ∧ ((σ*r*J.d τ,a*k*r*J.s τ),0)=((σ*u,ρ*v),0)) ↔ _
    constructor
    · rintro ⟨h,E⟩
      exact ⟨h,(eq_div_iff den).mpr (by simpa only [mul_comm (J.s τ)] using congrArg (fun z : (ℝ×ℝ)×ℝ => z.1.2) E)⟩
    · rintro ⟨h,st⟩
      have V : J.s τ*(a*k*r)=ρ*v := (eq_div_iff den).mp st
      have V2 := congrArg (fun z : ℝ => z^2) V
      change (_*_)^2=(_*_)^2 at V2
      simp only [mul_pow,asq,hr,one_mul] at V2
      have D := J.sd τ
      change J.d τ^2=1-k^2*J.s τ^2 at D
      have U : (r*J.d τ)^2=u^2 := by rw [mul_pow,D];nlinarith only [rs,V2]
      have Ueq := (sq_eq_sq₀ (mul_nonneg rp.le (J.d_pos τ).le) hu.le).mp U
      exact ⟨h,by rw [mul_assoc, Ueq,mul_comm (a*k*r),V]⟩
  have ts : t^2=(ν/k)^2 := by dsimp [t,ν,r];rw [div_pow,mul_pow,hr,one_mul,mul_pow,mul_pow,asq,one_mul];ring
  obtain ⟨lo,eq,hi⟩ := central_index_comparison hn hk hν radius
  rw [level,central_sine_count hk t,ts]
  have positive := div_pos hν.1 hk.1
  rcases lt_trichotomy k ν with less|same|more
  · have one : 1<ν/k := (one_lt_div hk.1).mpr less
    have := hi.mp less
    rw [if_pos (show 1<(ν/k)^2 by nlinarith),if_neg this.not_gt,if_neg this.ne']
  · have Equ := eq.mp same
    rw [show ν/k=1 by rw [same,div_self hν.1.ne'],if_neg Equ.not_lt,if_pos Equ];norm_num
  · have one : ν/k<1 := (div_lt_one hk.1).mpr more
    rw [if_neg (show ¬1<(ν/k)^2 by nlinarith [mul_pos (sub_pos.mpr one) (show 0<1+ν/k by linarith)]),
      if_neg (show (ν/k)^2≠1 by nlinarith [mul_pos (sub_pos.mpr one) (show 0<1+ν/k by linarith)]),if_pos (lo.mp more)]

def centralRaw {k : ℝ} (hk : k∈Ioo 0 1) (n : ℕ) (σ τ : ℝ) :=
  complementarySource hk σ (amplitude k hk.1 hk.2 τ) (2*n*K k)

/-- All raw central source tuples at the given target and period, allowing
arbitrary real midpoint lifts, signs and interior moduli. -/
def centralCellSources (n : ℕ) (U V : ℝ) : Set (Fin 4 → ℝ) :=
  {z | ∃ (k : ℝ) (hk : k∈Ioo 0 1) (s τ : ℝ), s^2=1 ∧
    (core k hk.1 hk.2).halfAngleTarget s (τ-2*n*K k) (2*k*(2*n*K k))=((U,V),0) ∧
    z=centralRaw hk n s τ}

private theorem raw_midpoint {k : ℝ} (hk : k∈Ioo 0 1) (n : ℕ) (σ τ : ℝ) :
    let J := core k hk.1 hk.2
    let a := (-1:ℝ)^n
    centralRaw hk n σ τ= ![σ*a*J.s τ,-(a*J.c τ),σ*J.d τ/k,2*k*(2*n*K k)] := by
  intro J a
  let ψ := τ-2*n*K k
  have P : ψ+2*n*J.K=τ := by dsimp [ψ];change _+2*n*K k=τ;ring
  have S := J.s_shift_n n ψ
  have C := J.c_shift_n n ψ
  have D := J.d_shift_n n ψ
  rw [P] at S C D
  have par : a^2=1 := by dsimp [a];rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  change J.s τ=a*J.s ψ at S
  change J.c τ=a*J.c ψ at C
  have SS : J.s ψ=a*J.s τ := by rw [S,←mul_assoc,←sq,par,one_mul]
  have CC : J.c ψ=a*J.c τ := by rw [C,←mul_assoc,←sq,par,one_mul]
  unfold centralRaw complementarySource
  rw [integral_amplitude]
  change ![σ*J.s ψ,-J.c ψ,σ*J.d ψ/k,_]=_
  rw [SS,CC,←D];simp only [mul_assoc]

private theorem direction_unique {k : ℝ} (hk : k∈Ioo 0 1) {x y : ℝ}
    (hx : x∈Ico 0 (4*K k)) (hy : y∈Ico 0 (4*K k))
    (S : (core k hk.1 hk.2).s x=(core k hk.1 hk.2).s y)
    (C : (core k hk.1 hk.2).c x=(core k hk.1 hk.2).c y) : x=y := by
  let J := core k hk.1 hk.2
  have un := signed_phase (k:=k) (s:=k*J.s y) (c:=k*J.c y) hk (by linear_combination k^2*J.sc y)
  exact un.unique ⟨hx,congrArg (k*·) S,congrArg (k*·) C⟩ ⟨hy,rfl,rfl⟩

theorem central_sources_at_modulus {k u v σ ρ : ℝ} (hk : k∈Ioo 0 1) (hu : 0<u)
    {n : ℕ} (hn : 0<n) (hs : σ^2=1) (hr : ρ^2=1) (radius : centralRadius n k=sqrt (u^2+v^2)) :
    BijOn (centralRaw hk n σ) (centralPhases hk n σ (σ*u) (ρ*v)) (centralCellSources n (σ*u) (ρ*v)) := by
  let J := core k hk.1 hk.2
  have snz : σ≠0 := by intro z;rw [z] at hs;norm_num at hs
  have non : (-1:ℝ)^n≠0 := pow_ne_zero _ (by norm_num)
  refine ⟨fun τ h => ⟨k,hk,σ,τ,hs,h.2,rfl⟩,?_,?_⟩
  · intro x hx y hy eq
    rw [raw_midpoint,raw_midpoint] at eq
    have S := congrFun eq 0
    have C := congrFun eq 1
    change σ*(-1:ℝ)^n*J.s x=σ*(-1:ℝ)^n*J.s y at S
    change -((-1:ℝ)^n*J.c x)= -((-1:ℝ)^n*J.c y) at C
    exact direction_unique hk hx.1 hy.1 (mul_left_cancel₀ (mul_ne_zero snz non) S)
      (mul_left_cancel₀ non (neg_inj.mp C))
  · rintro _ ⟨l,hl,s,t,ss,hit,rfl⟩
    let L := core l hl.1 hl.2
    obtain ⟨τ,hτ,_⟩ := signed_phase (k:=l) (s:=l*L.s t) (c:=l*L.c t) hl (by linear_combination l^2*L.sc t)
    have S : L.s τ=L.s t := mul_left_cancel₀ hl.1.ne' hτ.2.1
    have C : L.c τ=L.c t := mul_left_cancel₀ hl.1.ne' hτ.2.2
    have D : L.d τ=L.d t := (sq_eq_sq₀ (L.d_pos τ).le (L.d_pos t).le).mp (by rw [L.sd,L.sd,S])
    have h : τ∈centralPhases hl n s (σ*u) (ρ*v) := by
      refine ⟨hτ.1,?_⟩; rw [central_endpoint hl n s t] at hit;rw [central_endpoint hl n s τ]
      change ((s*centralRadius n l*L.d τ,s*_ *l*centralRadius n l*L.s τ),0)=_
      rw [S,D];exact hit
    have q := central_target_radius hl hn ss h
    rw [mul_pow,mul_pow,hs,hr,one_mul,one_mul] at q
    have lk := (central_radius_range hn).injOn hl hk (q.trans radius.symm)
    have U := congrArg (fun z : (ℝ×ℝ)×ℝ => z.1.1) h.2
    change (L.halfAngleTarget s (τ-2*n*K l) (2*l*(2*n*K l))).1.1=σ*u at U
    rw [central_endpoint hl n s τ] at U
    have qp : 0<centralRadius n l := (central_radius_range hn).mapsTo hl
    have pos := mul_pos qp (L.d_pos τ)
    change s*centralRadius n l*L.d τ=σ*u at U
    rw [mul_assoc] at U
    have signs : s=σ := by
      rcases sq_eq_one_iff.mp ss with a|a <;> rcases sq_eq_one_iff.mp hs with b|b <;> rw [a,b] at U ⊢ <;> linarith
    subst s;subst l
    refine ⟨τ,h,?_⟩
    rw [raw_midpoint,raw_midpoint]
    change ![_,_,_,_]=![_,_,_,_]
    dsimp only [L] at S C D
    rw [S,C,D]

theorem central_cell_source_count {u v σ ρ : ℝ} (hu : 0<u) (hv : 0<v)
    {n : ℕ} (hn : 0<n) (hs : σ^2=1) (hr : ρ^2=1) :
    let r := sqrt (u^2+v^2)
    let S := r/(2*(K (v/r)-Floquet.E (v/r)))
    (centralCellSources n (σ*u) (ρ*v)).encard =
      if (n:ℝ)<S then 2 else if (n:ℝ)=S then 1 else 0 := by
  intro r S
  obtain ⟨k,hk,radius⟩ := (central_radius_range hn).surjOn (show r∈Ioi 0 from sqrt_pos.mpr (by positivity))
  have bij := central_sources_at_modulus hk hu hn hs hr radius
  rw [←bij.image_eq,bij.injOn.encard_image]
  exact central_phase_index_count hu hv hk hn hs hr radius

theorem central_cells_disjoint (U V : ℝ) {n m : ℕ} (diff : n≠m) :
    Disjoint (centralCellSources n U V) (centralCellSources m U V) := by
  apply disjoint_left.mpr
  rintro z ⟨k,hk,s,t,ss,_,ek⟩ ⟨l,hl,r,w,rr,_,el⟩
  have inv {a : ℝ} (ha : a∈Ioo 0 1) {b : ℝ} (hb : b^2=1) {j : ℕ} {x : ℝ}
      (eq : z=centralRaw ha j b x) : a^2*(z 0^2+z 2^2)=1 := by
    rw [eq];exact complementary_modulus_recovery ha hb _ _
  have K := inv hk ss ek
  have L := inv hl rr el
  have nz : z 0^2+z 2^2≠0 := by intro e;rw [e,mul_zero] at K;norm_num at K
  have kl := (sq_eq_sq₀ hk.1.le hl.1.le).mp (mul_right_cancel₀ nz (K.trans L.symm))
  subst l
  have time := congrFun (ek.symm.trans el) 3
  change 2*k*(2*n*JacobiConcrete.K k)=2*k*(2*m*JacobiConcrete.K k) at time
  have kp := hk.1
  have Kp : 0<JacobiConcrete.K k := (core k hk.1 hk.2).K_pos
  have nm := mul_right_cancel₀ Kp.ne' (mul_left_cancel₀ (show 2*k≠0 by positivity) time)
  apply diff;exact_mod_cast (mul_left_cancel₀ (show (2:ℝ)≠0 by norm_num) nm)

/-- A disjoint family indexed by positive integers, with weights two below a
threshold and one at equality, has the integer-corrected floor count. -/
theorem disjoint_cell_floor {α : Type*} (C : ℕ → Set α) {M : ℝ} (Mpos : 0<M)
    (apart : ∀ {i j}, i≠j → Disjoint (C i) (C j))
    (cellCount : ∀ {n : ℕ}, 0<n → (C n).encard = if (n:ℝ)<M then 2 else if (n:ℝ)=M then 1 else 0) :
    let N := ⌊M⌋₊
    (⋃ j : ℕ, ⋃ (_ : 0<j), C j).encard = ((2*N - (if (N:ℝ)=M then 1 else 0) : ℕ) : ℕ∞) := by
  intro N
  let P := fun j : ℕ => ⋃ n∈Ioc 0 j, C n
  have last : (N:ℝ)≤M := Nat.floor_le Mpos.le
  have step (j : ℕ) : P (j+1)=P j ∪ C (j+1) := by
    ext x; simp only [P,mem_iUnion,mem_union,mem_Ioc]
    constructor
    · rintro ⟨n,⟨pos,upper⟩,mem⟩
      rcases Nat.lt_or_eq_of_le upper with small|rfl
      · exact Or.inl ⟨n,⟨pos,by omega⟩,mem⟩
      · exact Or.inr mem
    · rintro (⟨n,⟨pos,upper⟩,mem⟩|mem)
      · exact ⟨n,⟨pos,by omega⟩,mem⟩
      · exact ⟨j+1,⟨by omega,le_rfl⟩,mem⟩
  have dis (j : ℕ) : Disjoint (P j) (C (j+1)) := by
    simp only [P,disjoint_iUnion_left]
    exact fun n hn => apart (by have := hn.2;omega)
  have empty : P 0=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [P,mem_iUnion] at hx
    obtain ⟨n,hn,_⟩ := hx
    exact hn.1.not_ge hn.2
  have pair (j : ℕ) (bound : (j:ℝ)<M) : (P j).encard=2*j := by
    induction j with
    | zero => simp [empty]
    | succ j ih =>
      have prev : (j:ℝ)<M := by push_cast at bound;linarith
      rw [step,encard_union_eq (dis j),ih prev]
      have card := cellCount (n:=j+1) (by omega)
      change (C (j+1)).encard=_ at card
      rw [if_pos bound] at card
      rw [card];push_cast;ring
  have cover : (⋃ j : ℕ, ⋃ (_ : 0<j), C j)=P N := by
    ext x; simp only [P,mem_iUnion,mem_Ioc]
    constructor
    · rintro ⟨n,pos,h⟩
      by_cases good : n≤N
      · exact ⟨n,⟨pos,good⟩,h⟩
      have gt : M<(n:ℝ) := lt_of_not_ge (fun e => good (Nat.le_floor e))
      have count := cellCount (n:=n) pos
      change M<(n:ℝ) at gt
      change (C n).encard = (if (n:ℝ)<M then 2 else if (n:ℝ)=M then 1 else 0) at count
      exact False.elim (encard_ne_zero_of_mem h (by simpa only [if_neg gt.not_gt,if_neg gt.ne'] using count))
    · rintro ⟨n,⟨pos,_⟩,h⟩;exact ⟨n,pos,h⟩
  rw [cover]
  by_cases hit : (N:ℝ)=M
  · rw [if_pos hit]
    cases eq : N with
    | zero => rw [eq] at hit;norm_num at hit;linarith
    | succ j =>
      have bound : (j:ℝ)<M := by rw [←hit,eq];push_cast;linarith
      have atLast := cellCount (n:=j+1) (by omega)
      change (C (j+1)).encard=_ at atLast
      have same : ((j+1:ℕ):ℝ)=M := eq ▸ hit
      rw [if_neg same.not_lt,if_pos same] at atLast
      rw [step,encard_union_eq (dis j),pair j bound,atLast]
      rw [show 2*(j+1)-1=2*j+1 by omega];push_cast; rfl
  · simp only [if_neg hit,Nat.sub_zero,Nat.cast_mul,Nat.cast_ofNat]
    exact pair N (lt_of_le_of_ne last hit)

/-- Count all central geodesic sources at a generic zero-heading target. -/
theorem central_sources_floor_count {u v σ ρ : ℝ} (hu : 0<u) (hv : 0<v) (hs : σ^2=1) (hr : ρ^2=1) :
    let r := sqrt (u^2+v^2)
    let S := r/(2*(K (v/r)-Floquet.E (v/r)))
    let N := ⌊S⌋₊
    (⋃ n : ℕ, ⋃ (_ : 0<n), centralCellSources n (σ*u) (ρ*v)).encard =
      ((2*N - (if (N:ℝ)=S then 1 else 0) : ℕ) : ℕ∞) := by
  intro r S N
  have rp : 0<r := sqrt_pos.mpr (by positivity)
  have rs : r^2=u^2+v^2 := sq_sqrt (by positivity)
  have hν : v/r∈Ioo 0 1 := ⟨div_pos hv rp,(div_lt_one rp).mpr (by nlinarith [sq_pos_of_pos hu])⟩
  have gap := (full (v/r) hν.1 hν.2).E_lt_K
  simp only [full_K,full_E] at gap
  apply disjoint_cell_floor _ (show 0<S from div_pos rp (mul_pos (by norm_num) (sub_pos.mpr gap)))
    (fun diff => central_cells_disjoint _ _ diff)
  exact fun hn => central_cell_source_count hu hv hn hs hr

end SE2Inverse.ZeroHeading
