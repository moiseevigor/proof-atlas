import SE2Conjugate.CentralCellRadius

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set

/-- At a positive central time, membership in the complementary fiber is
equivalent to vanishing of the midpoint cosine for this very source. -/
theorem central_complementary_iff {k σ U V τ : ℝ} (hk : k∈Ioo 0 1) {n : ℕ} (hn : 0<n)
    (hs : σ^2=1) (hit : τ∈centralPhases hk n σ U V) :
    centralRaw hk n σ τ∈ComplementaryFiber U V ↔ (core k hk.1 hk.2).c τ=0 := by
  let J := core k hk.1 hk.2
  let p := 2*n*K k
  let η := amplitude k hk.1 hk.2 τ
  let z := centralRaw hk n σ τ
  have int : firstIntegral k η=τ := integral_amplitude k hk.1 hk.2 τ
  have shift (t : ℝ) : J.c t=(-1)^n*J.c (t-p) := by
    have H := J.c_shift_n n (t-p)
    rw [show t-p+2*n*J.K=t by change t-(2*n*K k)+2*n*K k=t;ring] at H
    exact H
  constructor
  · rintro ⟨l,hl,s,a,b,ss,ca,_,_,eq⟩
    change z=complementarySource hl s a b at eq
    have K := complementary_modulus_recovery hk hs η p
    have L := complementary_modulus_recovery hl ss a b
    change k^2*(z 0^2+z 2^2)=1 at K
    rw [←eq] at L
    have nz : z 0^2+z 2^2≠0 := by intro h;rw [h,mul_zero] at K;norm_num at K
    have kl := (sq_eq_sq₀ hk.1.le hl.1.le).mp (mul_right_cancel₀ nz (K.trans L.symm))
    subst l
    have time := congrFun eq 3
    change 2*k*p=2*k*b at time
    have pb := mul_left_cancel₀ (show 2*k≠0 by have := hk.1;positivity) time
    subst b
    have c := congrFun eq 1
    change -J.c (firstIntegral k η-p)= -J.c (firstIntegral k a-p) at c
    rw [int] at c
    have cmp : J.c (firstIntegral k a)=cos a := congrArg cos (amplitude_integral k hk.1 hk.2 a)
    exact (shift τ).trans ((congrArg ((-1:ℝ)^n*·) (neg_inj.mp c)).trans
      ((shift _).symm.trans (cmp.trans ca)))
  · intro c
    have kp : 0<K k := J.K_pos
    exact ⟨k,hk,σ,η,p,hs,c,mul_pos (by positivity) kp,by rw [int];exact hit.2,rfl⟩

/-- Once a central source is specified, the second endpoint coordinate
forces saturation of the sine exactly at the angular threshold. -/
theorem central_overlap_label {u v k σ ρ τ : ℝ} (hu : 0<u) (hv : 0<v)
    (hk : k∈Ioo 0 1) {n : ℕ} (hn : 0<n) (hs : σ^2=1) (hr : ρ^2=1)
    (hit : τ∈centralPhases hk n σ (σ*u) (ρ*v)) :
    let r := sqrt (u^2+v^2)
    let ν := v/r
    let S := r/(2*(K ν-Floquet.E ν))
    centralRaw hk n σ τ∈ComplementaryFiber (σ*u) (ρ*v) ↔ (n:ℝ)=S := by
  intro r ν S
  let J := core k hk.1 hk.2
  have rp : 0<r := sqrt_pos.mpr (by positivity)
  have rs : r^2=u^2+v^2 := sq_sqrt (by positivity)
  have hν : ν∈Ioo 0 1 := ⟨div_pos hv rp,(div_lt_one rp).mpr (by nlinarith [sq_pos_of_pos hu])⟩
  have rad := central_target_radius hk hn hs hit
  rw [mul_pow,mul_pow,hs,hr,one_mul,one_mul] at rad
  have comp := (central_index_comparison hn hk hν rad).2.1
  change k=ν ↔ (n:ℝ)=S at comp
  rw [central_complementary_iff hk hn hs hit,←comp]
  have V := congrArg (fun z : (ℝ×ℝ)×ℝ => z.1.2) hit.2
  rw [central_endpoint hk n σ τ] at V
  change σ*(-1:ℝ)^(n+1)*k*centralRadius n k*J.s τ=ρ*v at V
  rw [rad] at V
  have P := congrArg (fun z : ℝ => z^2) V
  change (_*_)^2=(_*_)^2 at P
  have par : ((-1:ℝ)^(n+1))^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  simp only [mul_pow,hs,hr,par,one_mul] at P
  change k^2*r^2*J.s τ^2=v^2 at P
  have circ := J.sc τ
  constructor
  · intro cz
    change J.c τ=0 at cz
    rw [cz] at circ
    rw [show J.s τ^2=1 by linarith,mul_one] at P
    exact (eq_div_iff rp.ne').mpr ((sq_eq_sq₀ (mul_nonneg hk.1.le rp.le) hv.le).mp (by rwa [mul_pow]))
  · intro eq
    have kr := (eq_div_iff rp.ne').mp eq
    have H : k^2*r^2=v^2 := by rw [←mul_pow,kr]
    rw [H] at P
    have one : J.s τ^2=1 := mul_left_cancel₀ (pow_ne_zero 2 hv.ne') (by simpa only [mul_one] using P : v^2*J.s τ^2=v^2*1)
    change J.c τ=0
    nlinarith [sq_nonneg (J.c τ)]

theorem central_cell_overlap {u v σ ρ : ℝ} (hu : 0<u) (hv : 0<v) {n : ℕ} (hn : 0<n)
    (hs : σ^2=1) (hr : ρ^2=1) :
    let r := sqrt (u^2+v^2)
    let S := r/(2*(K (v/r)-Floquet.E (v/r)))
    centralCellSources n (σ*u) (ρ*v) ∩ ComplementaryFiber (σ*u) (ρ*v) =
      if (n:ℝ)=S then centralCellSources n (σ*u) (ρ*v) else ∅ := by
  intro r S
  obtain ⟨k,hk,rad⟩ := (central_radius_range hn).surjOn (show r∈Ioi 0 from sqrt_pos.mpr (by positivity))
  have bij := central_sources_at_modulus hk hu hn hs hr rad
  ext z
  by_cases mem : z∈centralCellSources n (σ*u) (ρ*v)
  · obtain ⟨τ,hτ,rfl⟩ := bij.surjOn mem
    have test := central_overlap_label hu hv hk hn hs hr hτ
    change _ ↔ (n:ℝ)=S at test
    by_cases eq : (n:ℝ)=S <;> simp [eq,mem,test]
  · by_cases eq : (n:ℝ)=S <;> simp [eq,mem]

def allCentral (U V : ℝ) := ⋃ n : ℕ, ⋃ (_ : 0<n), centralCellSources n U V

/-- Exactly one common raw source at an integral target index, otherwise none. -/
theorem central_overlap_count {u v σ ρ : ℝ} (hu : 0<u) (hv : 0<v) (hs : σ^2=1) (hr : ρ^2=1) :
    let r := sqrt (u^2+v^2)
    let S := r/(2*(K (v/r)-Floquet.E (v/r)))
    (allCentral (σ*u) (ρ*v) ∩ ComplementaryFiber (σ*u) (ρ*v)).encard =
      if (⌊S⌋₊:ℝ)=S then 1 else 0 := by
  intro r S
  let C := fun n => centralCellSources n (σ*u) (ρ*v)
  let F := ComplementaryFiber (σ*u) (ρ*v)
  let N := ⌊S⌋₊
  have rp : 0<r := sqrt_pos.mpr (by positivity)
  have rs : r^2=u^2+v^2 := sq_sqrt (by positivity)
  have hν : v/r∈Ioo 0 1 := ⟨div_pos hv rp,(div_lt_one rp).mpr (by nlinarith [sq_pos_of_pos hu])⟩
  have gap := (full (v/r) hν.1 hν.2).E_lt_K
  simp only [full_K,full_E] at gap
  have sp : 0<S := div_pos rp (mul_pos (by norm_num) (sub_pos.mpr gap))
  have pieces (n : ℕ) (hn : 0<n) : C n ∩ F=if (n:ℝ)=S then C n else ∅ :=
    central_cell_overlap hu hv hn hs hr
  have collapse : allCentral (σ*u) (ρ*v) ∩ F=if (N:ℝ)=S then C N else ∅ := by
    ext z
    constructor
    · rintro ⟨hc,hf⟩
      simp only [allCentral,mem_iUnion] at hc
      obtain ⟨n,hn,mem⟩ := hc
      have both : z∈C n ∩ F := ⟨mem,hf⟩
      rw [pieces n hn] at both
      split_ifs at both with eq
      · have idx : N=n := by dsimp [N];rw [←eq,Nat.floor_natCast]
        subst n;simpa [eq] using both
      · exact False.elim both
    · split_ifs with eq
      · intro mem
        have hn : 0<N := by exact_mod_cast (show (0:ℝ)<N by linarith)
        have both : z∈C N ∩ F := by rwa [pieces N hn,if_pos eq]
        exact ⟨by simpa only [allCentral,mem_iUnion] using (show ∃ n : ℕ, ∃ _ : 0<n, z∈C n from ⟨N,hn,mem⟩),both.2⟩
      · simp
  change (allCentral (σ*u) (ρ*v) ∩ F).encard=_
  rw [collapse]
  split_ifs with eq
  · have hn : 0<N := by exact_mod_cast (show (0:ℝ)<N by linarith)
    have H := central_cell_source_count hu hv hn hs hr
    change (C N).encard=(if (N:ℝ)<S then 2 else if (N:ℝ)=S then 1 else 0) at H
    simpa [eq] using H
  · simp

/-- At the shared-source modulus ν, zero is the left inverse angle and its
inverse label is exactly the central threshold S. -/
theorem central_left_index {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    let r := sqrt (u^2+v^2)
    let k := v/r
    k∈inverseModuli u v ∧ complementaryAngle true u v k=0 ∧
    complementaryIndex true u v k=r/(2*(K k-Floquet.E k)) := by
  intro r k
  let h := sqrt (1-k^2)
  have rp : 0<r := sqrt_pos.mpr (by positivity)
  have rs : r^2=u^2+v^2 := sq_sqrt (by positivity)
  have hk : k∈Ioo 0 1 := ⟨div_pos hv rp,(div_lt_one rp).mpr (by nlinarith [sq_pos_of_pos hu])⟩
  have hp : 0<h := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
  have kR : k*r=v := div_mul_cancel₀ _ rp.ne'
  have hR : h*r=u := by
    apply (sq_eq_sq₀ (mul_nonneg hp.le rp.le) hu.le).mp
    have H := sq_sqrt (show 0≤1-k^2 by nlinarith [hk.1,hk.2])
    change h^2=1-k^2 at H
    rw [mul_pow,H];nlinarith only [rs,show k^2*r^2=v^2 by rw [←mul_pow,kR]]
  have uh : u/h=r := (div_eq_iff hp.ne').mpr (by rw [mul_comm, hR])
  have vk : v/k=r := (div_eq_iff hk.1.ne').mpr (by rw [mul_comm,kR])
  have feasible := (exact_threshold hu hv hk.1 hk.2).mp (show ∃ A, sin A+(u/h)*cos A=v/k from
    ⟨0,by rw [sin_zero,cos_zero,mul_one,zero_add,uh,vk]⟩)
  let φ := arctan (u/h)
  have norm : sqrt (1+(u/h)^2)=sqrt (u^2+h^2)/h := by
    rw [show 1+(u/h)^2=(u^2+h^2)/h^2 by field_simp;ring,sqrt_div (by positivity),sqrt_sq hp.le]
  have angle : complementaryAngle true u v k=0 := by
    change arcsin (v*h/(k*sqrt (u^2+h^2)))-φ=0
    have eq : v*h/(k*sqrt (u^2+h^2))=sin φ := by
      dsimp [φ];rw [sin_arctan,norm];field_simp [hk.1.ne',hp.ne',(sqrt_pos.mpr (show 0<u^2+h^2 by positivity)).ne']
      rw [←kR,←hR];ring
    rw [eq,arcsin_sin (neg_pi_div_two_lt_arctan _).le (arctan_lt_pi_div_two _).le,sub_self]
  refine ⟨⟨hk,feasible⟩,angle,?_⟩
  unfold complementaryIndex;rw [angle];dsimp only;rw [firstIntegral_zero,secondIntegral_zero]
  have speed0 : speed k 0=1 := by simp [speed]
  rw [speed0,mul_one,sub_zero,add_zero,uh]

/-- Every positive-time rotating source reaching the zero-heading target,
in raw momenta and time, without any restriction on midpoint or period. -/
def rotatingZeroFiber (U V : ℝ) : Set (Fin 4 → ℝ) :=
  {z | ∃ (k : ℝ) (hk : k∈Ioo 0 1) (σ η p : ℝ), σ^2=1 ∧ 0<p ∧
    (core k hk.1 hk.2).halfAngleTarget σ (firstIntegral k η-p) (2*k*p)=((U,V),0) ∧
    z=complementarySource hk σ η p}

theorem rotating_zero_fiber_decomposition (U V : ℝ) :
    rotatingZeroFiber U V=allCentral U V ∪ ComplementaryFiber U V := by
  ext z
  constructor
  · rintro ⟨k,hk,σ,η,p,hs,hp,hit,raw⟩
    by_cases c : cos η=0
    · exact Or.inr ⟨k,hk,σ,η,p,hs,c,hp,hit,raw⟩
    let J := core k hk.1 hk.2
    let τ := firstIntegral k η
    have W := congrArg Prod.snd hit
    change (J.halfAngleTarget σ (τ-p) (2*J.k*p)).2=0 at W
    rw [J.half_angle_atlas] at W
    change -(J.k)*J.s p*J.c τ/J.d p=0 at W
    have C : J.c τ=cos η := congrArg cos (amplitude_integral k hk.1 hk.2 η)
    rw [C,div_eq_zero_iff] at W
    have zero := (mul_eq_zero.mp ((mul_eq_zero.mp (W.resolve_right (J.d_pos p).ne')).resolve_right c)).resolve_left (neg_ne_zero.mpr J.k_pos.ne')
    have zero2 : J.s p^2=J.s 0^2 := by rw [zero,J.s0]
    obtain ⟨m,hm⟩ := (J.sn_sq_eq_iff p 0).mp zero2
    have eq : p=2*J.K*m := by rcases hm with hm|hm <;> simpa using hm
    have mp : (0:ℝ)<m := (mul_pos_iff_of_pos_left (show 0<2*J.K by have := J.K_pos;positivity)).mp (eq ▸ hp)
    lift m to ℕ using (show (0:ℤ)≤m by exact_mod_cast mp.le)
    have time : p=2*m*K k := by change p=2*m*J.K;push_cast at eq;rw [eq];ring
    have mn : 0<m := by exact_mod_cast mp
    left;apply mem_iUnion.mpr;refine ⟨m,mem_iUnion.mpr ⟨mn,k,hk,σ,τ,hs,time ▸ hit,?_⟩⟩
    rw [raw];unfold centralRaw;rw [←time,show amplitude k hk.1 hk.2 τ=η from amplitude_integral ..]
  · rintro (hc|hf)
    · simp only [allCentral,mem_iUnion] at hc
      obtain ⟨n,hn,k,hk,σ,τ,hs,hit,raw⟩ := hc
      have kp : 0<K k := (core k hk.1 hk.2).K_pos
      exact ⟨k,hk,σ,amplitude k hk.1 hk.2 τ,2*n*K k,hs,mul_pos (by positivity) kp,
        by rw [integral_amplitude];exact hit,raw⟩
    · obtain ⟨k,hk,σ,η,p,hs,_,hp,hit,raw⟩ := hf
      exact ⟨k,hk,σ,η,p,hs,hp,hit,raw⟩

/-- Inclusion-exclusion for the entire rotating chart. Only the cardinality
of complementary cell zero is left as a mathematical unknown. -/
theorem rotating_zero_count_reduction {u v σ ρ : ℝ} (hu : 0<u) (hv : 0<v) (hs : σ^2=1) (hr : ρ^2=1) :
    let r := sqrt (u^2+v^2)
    let S := r/(2*(K (v/r)-Floquet.E (v/r)))
    let M := inverseMaximum u v
    let NS := ⌊S⌋₊
    let NM := ⌊M⌋₊
    let eS : ℕ := if (NS:ℝ)=S then 1 else 0
    let eM : ℕ := if (NM:ℝ)=M then 1 else 0
    (rotatingZeroFiber (σ*u) (ρ*v)).encard =
      (integerCellSources u v σ ρ 0).encard + ((2*NS+2*NM-2*eS-eM : ℕ) : ℕ∞) := by
  intro r S M NS NM eS eM
  let A := allCentral (σ*u) (ρ*v)
  let F := ComplementaryFiber (σ*u) (ρ*v)
  let Z := integerCellSources u v σ ρ 0
  have cent : A.encard=((2*NS-eS : ℕ) : ℕ∞) := central_sources_floor_count hu hv hs hr
  have pos := positive_cells_floor_count hu hv hs hr
  have over : (A∩F).encard=(eS:ℕ∞) := by
    have H := central_overlap_count hu hv hs hr
    change _ = if (NS:ℝ)=S then 1 else 0 at H
    dsimp only [eS];split_ifs at H ⊢ <;> exact H
  obtain ⟨split,dis⟩ := complementary_fiber_split hu hv hs hr
  have comp : F.encard=Z.encard+((2*NM-eM : ℕ) : ℕ∞) := by
    change (ComplementaryFiber _ _).encard=_
    rw [split,encard_union_eq dis,pos]
  have H := encard_union_add_encard_inter A F
  rw [over,cent,comp] at H
  have rp : 0<r := sqrt_pos.mpr (by positivity)
  have rs : r^2=u^2+v^2 := sq_sqrt (by positivity)
  have hν : v/r∈Ioo 0 1 := ⟨div_pos hv rp,(div_lt_one rp).mpr (by nlinarith [sq_pos_of_pos hu])⟩
  have gap := (full (v/r) hν.1 hν.2).E_lt_K
  simp only [full_K,full_E] at gap
  have sp : 0<S := div_pos rp (mul_pos (by norm_num) (sub_pos.mpr gap))
  have mp : 0<M := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (inverse_maximum_half_le hu hv)
  have bound {x : ℝ} (hx : 0<x) : (if (⌊x⌋₊:ℝ)=x then 1 else 0 : ℕ)≤⌊x⌋₊ := by
    split_ifs with h
    · exact_mod_cast (show (0:ℝ)<⌊x⌋₊ by linarith)
    · exact Nat.zero_le _
  have sB : eS≤NS := bound sp
  have mB : eM≤NM := bound mp
  have ar : 2*NS+2*NM-2*eS-eM+eS=(2*NS-eS)+(2*NM-eM) := by omega
  rw [rotating_zero_fiber_decomposition]
  change (A∪F).encard=Z.encard+_
  apply ENat.add_right_injective_of_ne_top (n:=(eS:ℕ∞)) (by simp)
  calc
    (eS:ℕ∞)+(A∪F).encard = (A∪F).encard+eS := add_comm ..
    _ = _ := H
    _ = Z.encard + (((2*NS+2*NM-2*eS-eM+eS : ℕ) : ℕ∞)) := by rw [ar,Nat.cast_add];ac_rfl
    _ = _ := by dsimp only;rw [Nat.cast_add];ac_rfl

/-- For the rotating chart, the printed count is equivalent to the cell-zero
singleton claim, even without any prior assumption of finiteness. -/
theorem rotating_formula_iff_cell_zero {u v σ ρ : ℝ} (hu : 0<u) (hv : 0<v) (hs : σ^2=1) (hr : ρ^2=1) :
    let r := sqrt (u^2+v^2)
    let S := r/(2*(K (v/r)-Floquet.E (v/r)))
    let M := inverseMaximum u v
    let T := 2*⌊S⌋₊+2*⌊M⌋₊ - 2*(if (⌊S⌋₊:ℝ)=S then 1 else 0) - (if (⌊M⌋₊:ℝ)=M then 1 else 0)
    (rotatingZeroFiber (σ*u) (ρ*v)).encard=1+(T:ℕ∞) ↔ (integerCellSources u v σ ρ 0).encard=1 := by
  intro r S M T
  rw [rotating_zero_count_reduction hu hv hs hr]
  change _+(T:ℕ∞)=1+(T:ℕ∞) ↔ _
  rw [add_comm _ (T:ℕ∞),add_comm 1 (T:ℕ∞)]
  exact (ENat.add_right_injective_of_ne_top (n:=(T:ℕ∞)) (by simp)).eq_iff

end SE2Inverse.ZeroHeading
