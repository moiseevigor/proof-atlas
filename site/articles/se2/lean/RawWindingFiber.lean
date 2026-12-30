import SE2Conjugate.OscillatingHamiltonian

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

/-- A physical source is just the three initial momenta and positive
travel time. The heading coordinate is the real lift starting at zero. -/
def physicalWindingSource (x y θ : ℝ) (ℓ : ℤ) (v : Fin 4 → ℝ) : Prop :=
  v 0^2+v 1^2=1 ∧ 0<v 3 ∧ ∃ f : ℝ → State,
    (∀ t, HasDerivAt f (hamiltonianField (f t)) t) ∧ f 0=![0,0,0,v 0,v 1,v 2] ∧
    f (v 3) 0=x ∧ f (v 3) 1=y ∧ f (v 3) 2=θ+(ℓ:ℝ)*(2*π)

theorem oscillating_cell_exists {k p : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hp : 0<p)
    (cnz : cn k hk.1 hk.2 p≠0) : ∃ n : ℕ, |p-2*n*K k|<K k := by
  let J := core k hk.1 hk.2
  have pos : 0<K k := J.K_pos
  have den : 0<2*K k := by positivity
  let n := ⌊(p+K k)/(2*K k)⌋₊
  have lo : (n:ℝ)*(2*K k)≤p+K k := (le_div_iff₀ den).mp (Nat.floor_le (by positivity))
  have hi : p+K k<((n:ℝ)+1)*(2*K k) := (div_lt_iff₀ den).mp (Nat.lt_floor_add_one _)
  refine ⟨n,abs_lt.mpr ⟨?_,by linarith⟩⟩
  apply lt_of_le_of_ne (by linarith)
  intro h
  have arg : p= -J.K+2*n*J.K := by change p= -(K k)+2*n*K k;linarith
  apply cnz
  change J.c p=0
  rw [arg,J.c_shift_n,(JacobiCore.Addition.even_cd J _).1,J.cK,mul_zero]

/-- Wrapping the midpoint by a full period leaves the complete initial
state unchanged, including its three momenta. -/
theorem oscillating_wrap_initial {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (σ ψ p : ℝ) :
    ∃ m∈Ico 0 (4*K k), oscillatingFlow hk σ (m-p) 0=oscillatingFlow hk σ ψ 0 := by
  let J := core k hk.1 hk.2
  have pos : 0<4*K k := mul_pos (by norm_num) J.K_pos
  let g := fun m : ℝ => oscillatingFlow hk σ (m-p) 0
  have per : Function.Periodic g (4*K k) := by
    intro m
    have shift : m+4*K k-p=(m-p)+4*J.K := by change m+4*K k-p=(m-p)+4*K k;ring
    have S := J.s_shift_n 2 (m-p)
    have C := J.c_shift_n 2 (m-p)
    have D := J.d_shift_n 2 (m-p)
    norm_num only [Nat.cast_ofNat,neg_one_sq,one_mul] at S C D
    ext i
    fin_cases i <;> simp [g,oscillatingFlow,shift] <;> first
      | rw [show (full k hk.1 hk.2).s (m-p+4*J.K)=(full k hk.1 hk.2).s (m-p) from S]
      | rw [show (full k hk.1 hk.2).c (m-p+4*J.K)=(full k hk.1 hk.2).c (m-p) from C]
      | rw [show (full k hk.1 hk.2).d (m-p+4*J.K)=(full k hk.1 hk.2).d (m-p) from D]
    all_goals exact Or.inl rfl
  have H := per.sub_zsmul_eq (x:=ψ+p) (toIcoDiv pos 0 (ψ+p))
  rw [self_sub_toIcoDiv_zsmul] at H
  refine ⟨_,toIcoMod_mem_Ico' pos (ψ+p),?_⟩
  simpa only [g,add_sub_cancel_right] using H

private abbrev Params := ℤ×ℕ×(ℝ×ℝ×ℝ)

private def reaches (x y θ : ℝ) (ℓ : ℤ) (q : Params) : Prop :=
  let s := q.2.2
  (q.1=1 ∨ q.1= -1) ∧ ∃ hk : s.1∈Ioo (0:ℝ) 1,
    s.2.1∈Ico 0 (4*K s.1) ∧ 0<s.2.2 ∧ |s.2.2-2*q.2.1*K s.1|<K s.1 ∧
    let z := oscillatingFlow hk q.1 (s.2.1-s.2.2) (2*s.2.2)
    z 0=x ∧ z 1=y ∧ z 2=θ+(ℓ:ℝ)*(2*π)

private def rawSource (q : Params) : Fin 4 → ℝ :=
  let s := q.2.2
  if hk : s.1∈Ioo (0:ℝ) 1 then
    let z := oscillatingFlow hk q.1 (s.2.1-s.2.2) 0
    ![z 3,z 4,z 5,2*s.2.2]
  else 0

private theorem to_raw {x y θ : ℝ} {ℓ : ℤ} {q : Params} (h : reaches x y θ ℓ q) :
    physicalWindingSource x y θ ℓ (rawSource q) := by
  rcases q with ⟨σ,n,k,m,p⟩
  obtain ⟨sg,hk,_,hp,_,hx,hy,hθ⟩ := h
  change σ=1 ∨ σ= -1 at sg
  have sq : (σ:ℝ)^2=1 := by rcases sg with h|h <;> rw [h] <;> norm_num
  let f := oscillatingFlow hk (σ:ℝ) (m-p)
  have raw : rawSource (σ,n,k,m,p)=![f 0 3,f 0 4,f 0 5,2*p] := dif_pos hk
  rw [raw]
  refine ⟨?_,by change 0<2*p;linarith,f,oscillating_flow_solves hk sq (m-p),?_,hx,hy,hθ⟩
  · have H := (full k hk.1 hk.2).sd (m-p)
    let J := full k hk.1 hk.2
    change ((σ:ℝ)*k*J.s (m-p+0))^2+(-(σ:ℝ)*J.d (m-p+0))^2=1
    change J.d (m-p)^2=1-k^2*J.s (m-p)^2 at H
    simp only [add_zero,mul_pow,neg_sq,sq,one_mul,H];ring
  · ext i;fin_cases i <;> simp [f,oscillatingFlow]

private theorem from_raw {x y θ : ℝ} (space : x≠0 ∨ y≠0) (angle : θ∈Ioo (-π) π)
    (head : θ≠0) {ℓ : ℤ} (w : ℓ≠0) {v : Fin 4 → ℝ} (h : physicalWindingSource x y θ ℓ v) :
    ∃ q, reaches x y θ ℓ q ∧ rawSource q=v := by
  obtain ⟨unit,time,f,hf,init,hit⟩ := h
  obtain ⟨k,hk,σ,ψ,sg,_,flow,cnz,_⟩ := winding_hamiltonian_target unit time angle head space w f hf init hit
  obtain ⟨s,orient,eq⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ (s:ℝ)=σ := by
    rcases sq_eq_one_iff.mp sg with h|h
    · exact ⟨1,Or.inl rfl,by simpa using h.symm⟩
    · exact ⟨-1,Or.inr rfl,by simpa using h.symm⟩
  subst σ
  let p := v 3/2
  have hp : 0<p := half_pos time
  obtain ⟨n,band⟩ := oscillating_cell_exists hk hp cnz
  obtain ⟨m,phase,same⟩ := oscillating_wrap_initial hk (s:ℝ) ψ p
  let g := oscillatingFlow hk (s:ℝ) (m-p)
  have start : g 0=f 0 := same.trans (flow (show (0:ℝ)∈Icc 0 (v 3) from ⟨le_rfl,time.le⟩)).symm
  have finish := hamiltonian_unique (oscillating_flow_solves hk sg (m-p)) hf (b:=v 3) start ⟨time.le,le_rfl⟩
  have dur : 2*p=v 3 := by dsimp [p];ring
  refine ⟨(s,n,k,m,p),⟨orient,hk,phase,hp,band,?_⟩,?_⟩
  · change g (2*p) 0=x ∧ g (2*p) 1=y ∧ g (2*p) 2=_
    change g (v 3)=f (v 3) at finish
    rw [dur,finish];exact hit
  · have raw : rawSource (s,n,k,m,p)=![g 0 3,g 0 4,g 0 5,2*p] := dif_pos hk
    rw [raw,start,init,dur]
    ext i;fin_cases i <;> rfl

/-- At every displaced target with a strict nonzero principal heading, the
physical fiber in each nonzero winding class contains exactly one initial
momentum and positive travel time. No cell or phase label is part of the count. -/
theorem nonzero_winding_physical_count {x y θ : ℝ} (space : x≠0 ∨ y≠0)
    (angle : θ∈Ioo (-π) π) (head : θ≠0) {ℓ : ℤ} (w : ℓ≠0) :
    ∃! v, physicalWindingSource x y θ ℓ v := by
  obtain ⟨q,hq,unique⟩ := oscillating_hamiltonian_winding_count space angle head w
  refine ⟨rawSource q,to_raw hq,?_⟩
  intro v hv
  obtain ⟨r,hr,eq⟩ := from_raw space angle head w hv
  rw [←eq,unique r hr]

/-- For the physical source counted above, both the change to initial
phase, time and modulus and the finite-heading endpoint have full rank
in the same local parameters. The endpoint is the actual Cartesian target. -/
theorem physical_winding_regular {x y θ : ℝ} (space : x≠0 ∨ y≠0)
    (angle : θ∈Ioo (-π) π) (head : θ≠0) {ℓ : ℤ} (w : ℓ≠0)
    {v : Fin 4 → ℝ} (mem : physicalWindingSource x y θ ℓ v) :
    ∃ k, ∃ hk : k∈Ioo (0:ℝ) 1, ∃ σ ψ : ℝ, σ^2=1 ∧
      let p := v 3/2
      let A := amplitude k hk.1 hk.2
      let z : AmplitudeChart.V3 := ![A p,A (ψ+p),k]
      oscillatingFlow hk σ ψ 0=![0,0,0,v 0,v 1,v 2] ∧
      oscillatingSourceChart z=![ψ,v 3,k] ∧
      oscillatingAmplitudeChart σ z=![-(y-x*tan (θ/2))/2,-(x+y*tan (θ/2))/2,tan (θ/2)] ∧
      (AmplitudeChart.jacobian oscillatingSourceChart z).det≠0 ∧
      (AmplitudeChart.jacobian (oscillatingAmplitudeChart σ) z).det<0 := by
  obtain ⟨unit,time,f,hf,init,hit⟩ := mem
  obtain ⟨k,hk,σ,ψ,sg,_,flow,cp,target⟩ := winding_hamiltonian_target unit time angle head space w f hf init hit
  refine ⟨k,hk,σ,ψ,sg,?_⟩
  intro p A z
  have hp : 0<p := half_pos time
  obtain ⟨n,band⟩ := oscillating_cell_exists hk hp cp
  have start := (flow (show (0:ℝ)∈Icc 0 (v 3) from ⟨le_rfl,time.le⟩)).symm.trans init
  have lift := (congrFun (flow (show v 3∈Icc 0 (v 3) from ⟨time.le,le_rfl⟩)) 2).symm.trans hit.2.2
  obtain ⟨s,orient,eq⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ (s:ℝ)=σ := by
    rcases sq_eq_one_iff.mp sg with h|h
    · exact ⟨1,Or.inl rfl,by simpa using h.symm⟩
    · exact ⟨-1,Or.inr rfl,by simpa using h.symm⟩
  have label := oscillating_winding_cell_unique hk n ψ (v 3) θ band angle orient w (by rw [eq];exact lift)
  have one : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by rw [label.1];exact Int.natAbs_pos.mpr w)
  let m := ψ+p
  have sub : m-p=ψ := add_sub_cancel_right ..
  have H := oscillating_octant_coordinates hk sg n (τ:=m) hp band (by rw [sub])
  have shift : A p=A (p-2*n*K k)+n*π := by
    convert amplitude_half_turns hk (p-2*n*K k) n using 2;ring
  have high : π/2≤A p := by
    rw [shift];linarith [H.1.1,mul_le_mul_of_nonneg_right one pi_pos.le]
  have F0 : AmplitudeChart.first 0 z=p := integral_amplitude ..
  have F1 : AmplitudeChart.first 1 z=m := integral_amplitude ..
  have E := oscillating_amplitude_endpoint σ z hk
  dsimp only at E
  rw [F0,F1,sub] at E
  have vals := E.symm.trans target
  refine ⟨start,?_,?_,(oscillating_source_jacobian z hk).2,
    oscillating_jacobian_neg σ k (A p) (A m) hk high cp sg⟩
  · unfold oscillatingSourceChart;rw [F0,F1,sub,show 2*p=v 3 by dsimp [p];ring];rfl
  · ext i;fin_cases i
    · exact congrArg Prod.fst vals
    · exact congrArg (fun q : ℝ×ℝ×ℝ => q.2.1) vals
    · exact congrArg (fun q : ℝ×ℝ×ℝ => q.2.2) vals

open AmplitudeChart

/-- On an oscillating orientation branch the second momentum is nonzero,
so the first and third momenta, together with travel time, are source coordinates. -/
def momentumTime (σ : ℝ) (u : V3) : V3 :=
  ![σ*u 2*sin (u 0),u 2*cos (u 0),u 1]

private def dMomentumTime (σ : ℝ) (u : V3) : V3 →L[ℝ] V3 := ContinuousLinearMap.pi
  ![(σ*u 2*cos (u 0)) • coord 0 + (σ*sin (u 0)) • coord 2,
    (-u 2*sin (u 0)) • coord 0 + cos (u 0) • coord 2,coord 1]

/-- Initial amplitude, time and modulus give Jacobian -σk in the physical
source coordinates (first momentum, third momentum, travel time). -/
theorem oscillating_momentum_det (σ : ℝ) (u : V3) :
    (jacobian (momentumTime σ) u).det= -σ*u 2 := by
  have v (i : Fin 3) := hasStrictFDerivAt_apply (𝕜:=ℝ) i u
  have deriv : HasStrictFDerivAt (momentumTime σ) (dMomentumTime σ u) u := by
    apply hasStrictFDerivAt_pi.mpr
    intro i;fin_cases i
    · apply (((v 2).const_mul σ).mul (v 0).sin).congr_fderiv
      ext h
      simp [coord];ring
    · apply ((v 2).mul (v 0).cos).congr_fderiv
      ext h
      simp [coord];ring
    · exact v 1
  unfold jacobian
  rw [deriv.hasFDerivAt.fderiv]
  erw [Matrix.det_fin_three]
  simp [dMomentumTime,coord]
  linear_combination -(σ*u 2)*(sin_sq_add_cos_sq (u 0))

/-- The companion initial-coordinate change replaces amplitude by its first
elliptic integral. Its determinant is positive on the whole modulus interval. -/
theorem oscillating_initial_time_det (u : V3) (hk : u 2∈Ioo (0:ℝ) 1) :
    let F := fun z : V3 => (![first 0 z,z 1,z 2] : V3)
    (jacobian F u).det=weight (u 2) (u 0) := by
  intro F
  let L : V3 →L[ℝ] V3 := ContinuousLinearMap.pi ![dFirst 0 u,coord 1,coord 2]
  have der : HasStrictFDerivAt F L u := by
    apply hasStrictFDerivAt_pi.mpr
    intro i;fin_cases i
    · exact first_strict 0 u hk.1 hk.2
    · exact hasStrictFDerivAt_apply _ _
    · exact hasStrictFDerivAt_apply _ _
  unfold jacobian
  rw [der.hasFDerivAt.fderiv]
  erw [Matrix.det_fin_three]
  simp [L,dFirst,coord]

/-- Finite target coordinates as functions of Cartesian position and
real lifted heading. -/
def windingTarget (z : V3) : V3 :=
  let w := tan (z 2/2)
  ![-(z 1-z 0*w)/2,-(z 0+z 1*w)/2,w]

/-- At every finite heading the target change has a strictly negative
Jacobian, so regularity transfers to Cartesian position and heading. -/
theorem winding_target_det (z : V3) (finite : cos (z 2/2)≠0) :
    (jacobian windingTarget z).det= -(1+tan (z 2/2)^2)/(8*cos (z 2/2)^2) ∧
    (jacobian windingTarget z).det<0 := by
  let W := fun x : V3 => tan (x 2/2)
  let v (i : Fin 3) := coord i
  have dv (i : Fin 3) : HasStrictFDerivAt (fun x : V3 => x i) (v i) z := hasStrictFDerivAt_apply _ _
  let h := 1/(2*cos (z 2/2)^2)
  have w : HasStrictFDerivAt W (h • v 2) z := by
    have d := (dv 2).const_mul (1/2:ℝ)
    have a : HasStrictFDerivAt (fun x : V3 => x 2/2) ((1/2:ℝ) • v 2) z := by
      simpa only [one_div,mul_comm (2:ℝ)⁻¹,←div_eq_mul_inv] using d
    apply ((hasStrictDerivAt_tan finite).comp_hasStrictFDerivAt z a).congr_fderiv
    ext x; simp [h];ring
  let L : V3 →L[ℝ] V3 := ContinuousLinearMap.pi
    ![((-1/2:ℝ) • (v 1-(z 0 • (h • v 2)+W z • v 0))),
      ((-1/2:ℝ) • (v 0+(z 1 • (h • v 2)+W z • v 1))),h • v 2]
  have der : HasStrictFDerivAt windingTarget L z := by
    apply hasStrictFDerivAt_pi.mpr
    intro i;fin_cases i
    · change HasStrictFDerivAt (fun x : V3 => -(x 1-x 0*W x)/2) _ z
      rw [show (fun x : V3 => -(x 1-x 0*W x)/2)=(fun x => (-1/2:ℝ)*(x 1-x 0*W x)) by funext x;ring]
      exact (((dv 1).sub ((dv 0).mul w)).const_mul (-1/2:ℝ))
    · change HasStrictFDerivAt (fun x : V3 => -(x 0+x 1*W x)/2) _ z
      rw [show (fun x : V3 => -(x 0+x 1*W x)/2)=(fun x => (-1/2:ℝ)*(x 0+x 1*W x)) by funext x;ring]
      exact (((dv 0).add ((dv 1).mul w)).const_mul (-1/2:ℝ))
    · exact w
  have eq : (jacobian windingTarget z).det= -(1+tan (z 2/2)^2)/(8*cos (z 2/2)^2) := by
    unfold jacobian
    rw [der.hasFDerivAt.fderiv]
    erw [Matrix.det_fin_three]
    simp [L,h,v,W,coord];ring
  exact ⟨eq,eq.trans_lt (div_neg_of_neg_of_pos (by nlinarith [sq_nonneg (tan (z 2/2))])
    (mul_pos (by norm_num) (sq_pos_of_ne_zero finite)))⟩

/-- For a fixed initial momentum and travel time the lifted endpoint
determines the integer label uniquely. -/
theorem physical_winding_label_unique {x y θ : ℝ} {v : Fin 4 → ℝ} {i j : ℤ}
    (hi : physicalWindingSource x y θ i v) (hj : physicalWindingSource x y θ j v) : i=j := by
  obtain ⟨_,time,f,hf,fi,_,_,lift⟩ := hi
  obtain ⟨_,_,g,hg,gi,_,_,lift'⟩ := hj
  have eq := hamiltonian_unique hf hg (b:=v 3) (fi.trans gi.symm) ⟨time.le,le_rfl⟩
  have same := lift.symm.trans ((congrFun eq 2).trans lift')
  have real : (i:ℝ)=j := by
    exact mul_right_cancel₀ (show (2:ℝ)*π≠0 by positivity) (add_left_cancel same)
  exact_mod_cast real

/-- Only physical sources are counted. The integer is a uniquely
recoverable label, giving a bijection for the whole nonzero-winding fiber. -/
noncomputable def physicalWindingEquiv {x y θ : ℝ} (space : x≠0 ∨ y≠0)
    (angle : θ∈Ioo (-π) π) (head : θ≠0) :
    {ℓ : ℤ // ℓ≠0} ≃ {v : Fin 4 → ℝ // ∃ ℓ : ℤ, ℓ≠0 ∧ physicalWindingSource x y θ ℓ v} := by
  classical
  let one (i : {ℓ : ℤ // ℓ≠0}) := nonzero_winding_physical_count space angle head i.property
  let pick (i : {ℓ : ℤ // ℓ≠0}) := Classical.choose (one i)
  have hits (i : {ℓ : ℤ // ℓ≠0}) : physicalWindingSource x y θ i.val (pick i) := (Classical.choose_spec (one i)).1
  let F (i : {ℓ : ℤ // ℓ≠0}) : {v : Fin 4 → ℝ // ∃ ℓ : ℤ, ℓ≠0 ∧ physicalWindingSource x y θ ℓ v} :=
    ⟨pick i,i.val,i.property,hits i⟩
  apply Equiv.ofBijective F
  constructor
  · intro i j h
    have eq : pick i=pick j := congrArg Subtype.val h
    exact Subtype.ext (physical_winding_label_unique (eq ▸ hits i) (hits j))
  · rintro ⟨v,i,nonzero,hv⟩
    let l : {ℓ : ℤ // ℓ≠0} := ⟨i,nonzero⟩
    exact ⟨l,Subtype.ext ((Classical.choose_spec (one l)).2 v hv).symm⟩

theorem nonzero_winding_countably_infinite {x y θ : ℝ} (space : x≠0 ∨ y≠0)
    (angle : θ∈Ioo (-π) π) (head : θ≠0) :
    let S := {v : Fin 4 → ℝ // ∃ ℓ : ℤ, ℓ≠0 ∧ physicalWindingSource x y θ ℓ v}
    Countable S ∧ Infinite S := by
  intro S
  let e := physicalWindingEquiv space angle head
  have count : Countable S := e.symm.injective.countable
  let positive (n : ℕ) : {i : ℤ // i≠0} := ⟨(n:ℤ)+1,by omega⟩
  have inj : Function.Injective positive := by
    intro n m h
    have H := congrArg Subtype.val h
    change (n:ℤ)+1=(m:ℤ)+1 at H
    omega
  exact ⟨count,Infinite.of_injective (fun n => e (positive n)) (e.injective.comp inj)⟩

end JacobiConcrete.Winding
