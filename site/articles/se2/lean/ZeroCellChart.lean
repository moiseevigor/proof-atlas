import SE2Conjugate.CentralOverlap
import SE2Conjugate.MaxwellRange

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter Topology

private theorem zero_chart_values {k : ℝ} (hk : k∈Ioo 0 1) (A : ℝ) :
    let F := full k hk.1 hk.2
    let p := firstIntegral k A
    F.q p=cellQ 0 k A ∧ F.f1 p= -(speed k A*cellV 0 k A/k) ∧
    F.α1 p=cellAlpha 0 k A := by
  intro F p
  have inv := amplitude_integral k hk.1 hk.2 A
  change firstIntegral k A-secondIntegral k (amplitude k _ _ p)=_ ∧
    cos (amplitude k _ _ p)*(secondIntegral k (amplitude k _ _ p)-p)-
      speed k (amplitude k _ _ p)*sin (amplitude k _ _ p)=_ ∧
    cos (amplitude k _ _ p)*speed k (amplitude k _ _ p)*(p-2*secondIntegral k (amplitude k _ _ p))+
      sin (amplitude k _ _ p)*(speed k (amplitude k _ _ p)^2+secondIntegral k (amplitude k _ _ p)*(p-secondIntegral k (amplitude k _ _ p)))=_
  dsimp only [p];rw [inv]
  simp only [cellQ,cellE,cellAlpha,cellV,mul_zero,zero_mul,zero_add]
  refine ⟨trivial,?_,?_⟩ <;> field_simp [hk.1.ne',(speed_pos k hk.1 hk.2 A).ne'] <;> ring

private theorem zero_chart_end {k : ℝ} (hk : k∈Ioo 0 1) :
    let R := maxwellAmplitude 0 k
    R∈Ioo (π/2) π ∧ firstIntegral k R=(full k hk.1 hk.2).p0 ∧
      cellV 0 k R=0 ∧ cellU 0 k R=maxwellBranchScale 0 k := by
  intro R
  let F := full k hk.1 hk.2
  have amp : R=amplitude k hk.1 hk.2 F.p0 := dif_pos hk
  have time : firstIntegral k R=F.p0 := amp ▸ integral_amplitude ..
  have Kp := F.p0_mem
  have πtime := Winding.integral_half_shift hk 0
  rw [zero_add,firstIntegral_zero,zero_add] at πtime
  have mono := firstIntegral_strictMono k hk.1 hk.2
  have range : R∈Ioo (π/2) π := ⟨mono.lt_iff_lt.mp (time ▸ Kp.1),mono.lt_iff_lt.mp (by rw [time,πtime];exact Kp.2)⟩
  have eq := (zero_chart_values hk R).2.1
  rw [time,show F.f1 F.p0=0 from F.f1_pL 0] at eq
  have V : cellV 0 k R=0 := by
    have H := (neg_eq_zero.mp eq.symm)
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp H).resolve_right hk.1.ne')).resolve_left (speed_pos k hk.1 hk.2 R).ne'
  have nc : cos R≠0 := (cos_neg_of_pi_div_two_lt_of_lt range.1 (by linarith [range.2,pi_pos])).ne
  refine ⟨range,time,V,?_⟩
  change k*(sin R+cellQ 0 k R*cos R/speed k R)=0 at V
  have Z := (mul_eq_zero.mp V).resolve_left hk.1.ne'
  change √(1-k^2)*cellQ 0 k R/speed k R= -√(1-k^2)*(sin R/cos R)
  field_simp [nc,(speed_pos k hk.1 hk.2 R).ne'] at Z ⊢
  linear_combination √(1-k^2)*Z

/-- The positive-target part of cell zero runs from zero time to the
first Maxwell root. Its closing endpoint has v = 0. -/
theorem zero_cell_interval {k A : ℝ} (hk : k∈Ioo 0 1) (strip : A∈Icc (-(π/2)) π) :
    let R := maxwellAmplitude 0 k
    (0<cellU 0 k A ∧ 0≤cellV 0 k A ↔ A∈Ioc 0 R) ∧
    (0<cellU 0 k A ∧ 0<cellV 0 k A ↔ A∈Ioo 0 R) := by
  intro R
  let F := full k hk.1 hk.2
  let p := firstIntegral k A
  have mono := firstIntegral_strictMono k hk.1 hk.2
  have tim : 0<p ↔ 0<A := by simpa only [firstIntegral_zero] using (mono.lt_iff_lt (a:=0) (b:=A))
  have piTime := Winding.integral_half_shift hk 0
  rw [zero_add,firstIntegral_zero,zero_add] at piTime
  have top : p≤2*F.K := (mono.monotone strip.2).trans_eq piTime
  have Q := (zero_chart_values hk A).1
  have U : 0<cellU 0 k A ↔ 0<A := by
    have hp : 0<√(1-k^2) := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
    rw [cellU,div_pos_iff_of_pos_right (speed_pos k hk.1 hk.2 A),mul_pos_iff_of_pos_left hp,←Q,←tim]
    constructor
    · intro h;by_contra! hle
      have H := F.toJacobiInit.q_monotone hle
      change F.q _≤0-F.eps 0 at H
      rw [F.eps0,sub_self] at H;exact h.not_ge H
    · exact F.toJacobiInit.q_pos
  obtain ⟨_,endTime,endV,_⟩ := zero_chart_end hk
  have f := (zero_chart_values hk A).2.1
  have negative (lo : 0<A) (lt : A<R) : 0<cellV 0 k A := by
    have pre := F.f1_neg_first ⟨tim.mpr lo,endTime ▸ mono lt⟩
    rw [f] at pre
    exact (mul_pos_iff_of_pos_left (speed_pos k hk.1 hk.2 A)).mp ((div_pos_iff_of_pos_right hk.1).mp (neg_neg_iff_pos.mp pre))
  have after (lt : R<A) : cellV 0 k A<0 := by
    have H := F.toJacobiPeriodic.f1_sign_after 0 (p:=p) ⟨(show F.p0<p by rw [←endTime];exact mono lt),by push_cast;linarith [F.K_pos]⟩
    simp only [pow_zero,one_mul] at H
    rw [f] at H
    by_contra! h
    exact (neg_pos.mp H).not_ge (div_nonneg (mul_nonneg (speed_pos k hk.1 hk.2 A).le h) hk.1.le)
  rw [U]
  rcases lt_trichotomy A R with lt|eq|gt
  · exact ⟨⟨fun h => ⟨h.1,lt.le⟩,fun h => ⟨h.1,(negative h.1 lt).le⟩⟩,⟨fun h => ⟨h.1,lt⟩,fun h => ⟨h.1,negative h.1 lt⟩⟩⟩
  · subst A; simp [R,endV]
  · have H := after gt
    exact ⟨⟨fun h => (H.not_ge h.2).elim,fun h => (gt.not_ge h.2).elim⟩,⟨
      fun h => (H.not_gt h.2).elim,fun h => (gt.asymm h.2).elim⟩⟩

/-- The Jacobian has a strict sign up to and including the Maxwell edge.
This deduction works directly on the zero cell and uses no cut-time assumption. -/
theorem zero_cell_regular {k A : ℝ} (hk : k∈Ioo 0 1) (strip : A∈Icc (-(π/2)) π)
    (u : 0<cellU 0 k A) (v : 0≤cellV 0 k A) : 0<cellAlpha 0 k A := by
  let R := maxwellAmplitude 0 k
  obtain ⟨lo,upper⟩ := (zero_cell_interval hk strip).1.mp ⟨u,v⟩
  have mono : StrictMonoOn (fun x => cellAlpha 0 k x/speed k x) (Icc 0 R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · exact fun x _ => (real_cell_normalized_derivative hk 0 x).continuousAt.continuousWithinAt
    · rw [interior_Icc];intro x hx
      have hR := (zero_chart_end hk).1
      have xs : x∈Icc (-(π/2)) π := ⟨by linarith [hx.1,pi_pos],hx.2.le.trans hR.2.le⟩
      have V := ((zero_cell_interval hk xs).2.mpr hx).2
      have em : StrictMono (secondIntegral k) := strictMono_of_deriv_pos fun t => by
        rw [(hasDerivAt_secondIntegral k t).deriv];exact speed_pos k hk.1 hk.2 t
      have e := em hx.1
      rw [secondIntegral_zero] at e
      rw [(real_cell_normalized_derivative hk 0 x).deriv]
      simpa only [cellE,mul_zero,zero_mul,zero_add] using
        div_pos (mul_pos e V) (mul_pos hk.1 (sq_pos_of_pos (speed_pos k hk.1 hk.2 x)))
  have H := mono ⟨le_rfl,lo.le.trans upper⟩ ⟨lo.le,upper⟩ lo
  have Z : cellAlpha 0 k 0=0 := by simp [cellAlpha,cellQ,cellE,firstIntegral_zero,secondIntegral_zero]
  dsimp only at H;rw [Z,zero_div] at H
  exact (div_pos_iff_of_pos_right (speed_pos k hk.1 hk.2 A)).mp H

private theorem upper_drift {k A : ℝ} (hk : k∈Ioo 0 1) (ha : A≤π) (pos : 0<cellU 0 k A) :
    cellU 0 k A≤centralRadius 1 k := by
  let d := speed k A
  let h := √(1-k^2)
  have dp : 0<d := speed_pos k hk.1 hk.2 A
  have hp : 0<h := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
  have hd : h≤d := by
    apply (sq_le_sq₀ hp.le dp.le).mp
    rw [show h^2=1-k^2 from sq_sqrt (by nlinarith [hk.1,hk.2]),show d^2=_ from speed_sq k A hk.1 hk.2]
    nlinarith [mul_le_mul_of_nonneg_left (sin_sq_le_one A) (sq_nonneg k)]
  have qpos : 0<cellQ 0 k A := (mul_pos_iff_of_pos_left hp).mp ((div_pos_iff_of_pos_right dp).mp pos)
  have mono : Monotone (cellQ 0 k) := monotone_of_hasDerivAt_nonneg
    (fun x => (real_cell_integral_rates hk 0 x).2.2.1)
    (fun x => div_nonneg (by positivity) (speed_pos k hk.1 hk.2 x).le)
  have eq := Winding.integral_half_shift hk 0
  rw [zero_add,firstIntegral_zero,zero_add] at eq
  have drift := complementary_drift hk 0 1
  simp only [complementaryTime,firstIntegral_zero,secondIntegral_zero,Nat.cast_one,mul_one,zero_add,add_zero,sub_zero] at drift
  have ep : epsilon k hk.1 hk.2 (2*K k)=secondIntegral k π := by
    rw [←eq];exact congrArg (secondIntegral k) (amplitude_integral ..)
  calc
    cellU 0 k A≤cellQ 0 k A := (div_le_iff₀ dp).mpr (by simpa only [mul_comm (cellQ 0 k A)] using mul_le_mul_of_nonneg_right hd qpos.le)
    _ ≤ cellQ 0 k π := mono ha
    _ = centralRadius 1 k := by simpa [cellQ,centralRadius,eq,ep] using drift

private theorem scale_range (u : ℝ) (hu : 0<u) :
    ∃! k, k∈Ioo 0 1 ∧ maxwellBranchScale 0 k=u := by
  obtain ⟨a,ha,low⟩ := (central_radius_range (n:=1) (by decide)).surjOn (show u/2∈Ioi 0 from half_pos hu)
  obtain ⟨region,_,_,U⟩ := zero_chart_end ha
  have sa := (maxwell_branch_positive 0 ha).2
  have bound := upper_drift ha region.2.le (U.symm ▸ sa)
  rw [U,low] at bound
  have upper := (maxwell_radius_unbounded 0 0).eventually_gt_atTop (2*u)
  have near : ∀ᶠ b in 𝓝[<] (1:ℝ), b∈Ioo a 1 := Ioo_mem_nhdsLT ha.2
  obtain ⟨b,hb,big⟩ := (near.and upper).exists
  have kb : b∈Ioo 0 1 := ⟨ha.1.trans hb.1,hb.2⟩
  have high : u<maxwellBranchScale 0 b := by
    simpa [maxwellRayRadius,sqrt_sq (maxwell_branch_positive 0 kb).2.le] using big
  have cont : ContinuousOn (maxwellBranchScale 0) (Icc a b) := fun x hx =>
    (maxwell_branch_scale_rate 0 ⟨ha.1.trans_le hx.1,hx.2.trans_lt hb.2⟩).continuousAt.continuousWithinAt
  obtain ⟨k,km,eq⟩ := intermediate_value_Icc hb.1.le cont (show u∈Icc _ _ from ⟨by linarith,high.le⟩)
  have hk : k∈Ioo 0 1 := ⟨ha.1.trans_le km.1,km.2.trans_lt hb.2⟩
  exact ⟨k,⟨hk,eq⟩,fun l hl => (maxwell_scale_strictMono 0).injOn hl.1 hk (hl.2.trans eq.symm)⟩

/-- At the boundary v = 0 there is exactly one coordinate preimage for
every positive u, parametrized by the strictly increasing Maxwell scale. -/
theorem zero_cell_boundary_fiber {u : ℝ} (hu : 0<u) :
    ∃! z, z∈physicalFiber 0 u 0 := by
  obtain ⟨k,⟨hk,scale⟩,un⟩ := scale_range u hu
  obtain ⟨rng,_,V,U⟩ := zero_chart_end hk
  refine ⟨(k,maxwellAmplitude 0 k),⟨⟨hk,⟨by linarith [rng.1,pi_pos],rng.2.le⟩,V⟩,U.trans scale⟩,?_⟩
  rintro ⟨l,A⟩ ⟨⟨hl,strip,v⟩,uf⟩
  change cellV 0 l A=0 at v
  change cellU 0 l A=u at uf
  have pos := uf.symm ▸ hu
  have both := zero_cell_interval hl strip
  have lim := (both.1.mp ⟨pos,v.ge⟩).2
  have ang : A=maxwellAmplitude 0 l := le_antisymm lim (le_of_not_gt (fun lt =>
    ((both.2.mpr ⟨(both.1.mp ⟨pos,v.ge⟩).1,lt⟩).2.ne' v)))
  subst A
  have ml := (zero_chart_end hl).2.2.2.symm.trans uf
  have eq : l=k := un l ⟨hl,ml⟩
  subst l;rfl

/-- Uniform modulus bounds for every solution on a bounded vertical target
segment. At label zero the half-index limit keeps solutions away from k = 1. -/
theorem zero_cell_modulus_bounds {u M : ℝ} (hu : 0<u) (hM : 0≤M) :
    ∃ a b : ℝ, 0<a ∧ b<1 ∧ ∀ t∈Icc 0 M, ∀ z∈physicalFiber 0 u t, z.1∈Icc a b := by
  let C := π/2*((2*M+1)/u)
  have cp : 0<C := by dsimp [C];positivity
  let D := 2*(u*(1+C)+C)+1
  obtain ⟨a,ha,low⟩ := (central_radius_range (n:=1) (by decide)).surjOn (show u/2∈Ioi 0 from half_pos hu)
  obtain ⟨b,hb,high⟩ := (central_radius_range (n:=1) (by decide)).surjOn (show 0<D by dsimp [D];positivity)
  obtain ⟨p,hp,uniq⟩ := zero_cell_boundary_fiber hu
  refine ⟨a,max (max b (1/2)) p.1,ha.1,max_lt (max_lt hb.2 (by norm_num)) hp.1.1.2,?_⟩
  intro t ht z hz
  have ⟨⟨hk,strip,_⟩,U⟩ := hz
  have mono : StrictMonoOn (centralRadius 1) (Ioo 0 1) := by
    intro x hx y hy lt
    have inc : StrictMonoOn Floquet.length (Ioo 0 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
      · exact fun k hc => (Floquet.length_derivative hc).1.continuousAt.continuousWithinAt
      · exact fun k hc => (Floquet.length_derivative (interior_subset hc)).2
    have e := inc hx hy lt
    dsimp [Floquet.length] at e
    norm_num only [centralRadius,Nat.cast_one,mul_one];linarith
  have floor := upper_drift hk strip.2 (U.symm ▸ hu)
  rw [U] at floor
  refine ⟨(mono.le_iff_le ha hk).mp (low ▸ (by linarith)),?_⟩
  rcases eq_or_lt_of_le ht.1 with h|pos
  · rw [←h] at hz;rw [uniq z hz];exact le_max_right .. 
  · by_cases small : z.1≤1/2
    · exact (small.trans (le_max_right ..)).trans (le_max_left ..)
    · have hz0 : z∈physicalFiber ((0:ℕ):ℝ) u t := by simpa only [Nat.cast_zero] using hz
      obtain ⟨L,hn,atZ⟩ := (integer_cell_coordinates hu pos 0).surjOn hz0
      have ke : L.k=z.1 := congrArg Prod.fst atZ
      have eq := L.index_eq
      change L.n=0 at hn
      rw [hn,Nat.cast_zero] at eq
      have H := complementary_index_error hu pos (ke.symm ▸ (le_of_not_ge small)) L.modulus.2 L.left
      rw [eq] at H
      let c := π/2*((2*t+1)/u)
      have half : (1:ℝ)/2 ≤ (u*(1+c)+c)/(2*(K L.k-Floquet.E L.k)) := by
        cases e : L.left <;> norm_num [e,c] at H ⊢ <;> exact H
      have gap := (full L.k L.modulus.1 L.modulus.2).E_lt_K
      simp only [full_K,full_E] at gap
      have bound := (le_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr gap))).mp half
      have cle : c≤C := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith [ht.2]) hu.le) (by positivity)
      have val : centralRadius 1 L.k≤D := by
        simp only [centralRadius,Nat.cast_one,mul_one,D,Floquet.E];nlinarith [mul_le_mul_of_nonneg_left cle hu.le]
      have kb := (mono.le_iff_le L.modulus hb).mp (val.trans_eq high.symm)
      rw [←ke];exact (kb.trans (le_max_left ..)).trans (le_max_left ..)

private theorem interior_inclusion {X : Type*} [TopologicalSpace X] (B : Set X) :
    IsLocalHomeomorphOn ((↑) : B → X) (((↑) : B → X) ⁻¹' interior B) := by
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  intro x hx
  let U := ((↑) : B → X) ⁻¹' interior B
  refine ⟨U,(isOpen_interior.preimage continuous_subtype_val).mem_nhds hx,?_⟩
  have emb : Topology.IsEmbedding (U.domRestrict ((↑) : B → X)) :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  refine ⟨emb,?_⟩
  have ran : range (U.domRestrict ((↑) : B → X))=interior B := by
    ext z;constructor
    · rintro ⟨i,rfl⟩;exact i.2
    · intro h; exact ⟨⟨⟨z,interior_subset h⟩,h⟩,rfl⟩
  rw [ran];exact isOpen_interior

private theorem card_in_sheet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X → Y) {y : Y} (cover : IsEvenlyCovered F y (F ⁻¹' {y})) :
    ∀ᶠ z in 𝓝 y, (F ⁻¹' {z}).encard=(F ⁻¹' {y}).encard := by
  obtain ⟨disc,O,base,openO,pre,H,proj⟩ := cover
  filter_upwards [openO.mem_nhds base] with z hz
  have same : IsEvenlyCovered F z (F ⁻¹' {y}) := ⟨disc,O,hz,openO,pre,H,proj⟩
  exact encard_congr same.fiberHomeomorph.toEquiv.symm

/-- Along a vertical ray including its horizontal-axis endpoint the number
of preimages is locally constant, by properness and the regular Jacobian. -/
theorem zero_cell_regular_count {u v : ℝ} (hu : 0<u) (hv : 0≤v) :
    ∀ᶠ t in 𝓝[Ici 0] v, (physicalFiber 0 u t).encard=(physicalFiber 0 u v).encard := by
  obtain ⟨a,b,ap,b1,guard⟩ := zero_cell_modulus_bounds hu (show 0≤v+1 by linarith)
  let B := Icc (a/2) ((b+1)/2) ×ˢ Icc (-(π/2)) π
  have modMem {p : ℝ×ℝ} (hp : p∈B) : p.1∈Ioo 0 1 := ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let F := B.domRestrict (cellEndpoint 0)
  have ct : Continuous F := continuousOn_iff_continuous_domRestrict.mp (fun p hp => (cellEndpoint_contDiffAt 0 (modMem hp)).continuousAt.continuousWithinAt)
  have inner {z : ℝ×ℝ} {t : ℝ} (hz : z∈physicalFiber 0 u t) (ht : t∈Icc 0 (v+1)) : z∈interior B := by
    have ⟨⟨hk,strip,eq⟩,U⟩ := hz
    obtain ⟨lo,up⟩ := (zero_cell_interval hk strip).1.mp ⟨U.symm ▸ hu,eq.symm ▸ ht.1⟩
    have kb := guard t ht z hz
    have R := (zero_chart_end hk).1
    rw [show B=Icc (a/2) ((b+1)/2) ×ˢ Icc (-(π/2)) π from rfl,interior_prod_eq,interior_Icc,interior_Icc]
    exact ⟨⟨by linarith [kb.1],by linarith [kb.2]⟩,by linarith [pi_pos],up.trans_lt R.2⟩
  have equiv (t : ℝ) (ht : t∈Icc 0 (v+1)) : (physicalFiber 0 u t) ≃ (F ⁻¹' {(u,t)}) :=
    { toFun := fun z => ⟨⟨z.1,interior_subset (inner z.2 ht)⟩,Prod.ext z.2.2 z.2.1.2.2⟩
      invFun := fun z => ⟨z.1.1,⟨modMem z.1.2,z.1.2.2,congrArg Prod.snd z.2⟩,congrArg Prod.fst z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let T := F ⁻¹' {(u,v)}
  have physical {x : B} (ht : x∈T) : (x:ℝ×ℝ)∈physicalFiber 0 u v :=
    ⟨⟨modMem x.2,x.2.2,congrArg Prod.snd ht⟩,congrArg Prod.fst ht⟩
  have vmem : v∈Icc 0 (v+1) := ⟨hv,by linarith⟩
  have inB : MapsTo ((↑) : B → ℝ×ℝ) T (interior B) := fun x hx => inner (physical hx) vmem
  let R := {p : ℝ×ℝ | p.1∈Ioo 0 1 ∧ cellAlpha 0 p.1 p.2≠0}
  have localF : IsLocalHomeomorphOn (cellEndpoint 0) R := by
    intro z hz;obtain ⟨e,he,eq⟩ := cellEndpoint_regular_chart hz.1 hz.2
    exact ⟨e,he,eq.symm⟩
  have regular : MapsTo ((↑) : B → ℝ×ℝ) T R := by
    intro x hx
    obtain ⟨⟨hk,strip,V⟩,U⟩ := physical hx
    exact ⟨hk,(zero_cell_regular hk strip (U.symm ▸ hu) (V.symm ▸ hv)).ne'⟩
  have lr := localF.comp ((interior_inclusion B).mono (show T⊆_ from inB)) regular
  have cover : IsEvenlyCovered F (u,v) (F ⁻¹' {(u,v)}) :=
    IsEvenlyCovered.of_openPartialHomeomorph ct (fun x hx => by obtain ⟨e,he,hf⟩ := lr x hx; exact ⟨e,he,hf.symm⟩)
  have line : ContinuousAt (fun t : ℝ => (u,t)) v := continuousAt_const.prodMk continuousAt_id
  filter_upwards [line.continuousWithinAt.tendsto.eventually (card_in_sheet F cover),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show v<v+1 by linarith))] with t equal low small
  exact (encard_congr (equiv t ⟨low,small.le⟩)).trans (equal.trans (encard_congr (equiv v vmem)).symm)

theorem zero_cell_singleton {u v σ ρ : ℝ} (hu : 0<u) (hv : 0<v) (hs : σ^2=1) (hr : ρ^2=1) :
    (integerCellSources u v σ ρ 0).encard=1 := by
  let I := Ici (0:ℝ)
  let count := fun t : I => (physicalFiber 0 u t.1).encard
  have locally : IsLocallyConstant count := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have val : Tendsto (fun x : I => (x:ℝ)) (𝓝 t) (𝓝[Ici 0] (t:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuousAt_subtype_val,Eventually.of_forall fun x => x.2⟩
    exact val.eventually (zero_cell_regular_count hu t.2)
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  have eq := locally.apply_eq_of_isPreconnected isPreconnected_univ (x:=⟨v,hv.le⟩) (y:=⟨0,show (0:ℝ)≤0 from le_rfl⟩) trivial trivial
  have unique := zero_cell_boundary_fiber hu
  obtain ⟨z,hz,un⟩ := unique
  have single : physicalFiber 0 u 0={z} := by
    ext x;exact ⟨fun h => un x h,fun h => (mem_singleton_iff.mp h).symm ▸ hz⟩
  have inj := (complementary_source_bijection hu hv hs hr).1
  have bij := integer_cell_coordinates hu hv 0
  rw [integerCellSources,inj.injOn.encard_image,←bij.injOn.encard_image,bij.image_eq]
  rw [Nat.cast_zero]
  change (physicalFiber 0 u v).encard=(physicalFiber 0 u 0).encard at eq
  rw [eq,single,encard_singleton]

theorem rotating_zero_count {u v σ ρ : ℝ} (hu : 0<u) (hv : 0<v) (hs : σ^2=1) (hr : ρ^2=1) :
    let r := sqrt (u^2+v^2)
    let S := r/(2*(K (v/r)-Floquet.E (v/r)))
    let M := inverseMaximum u v
    let T := 2*⌊S⌋₊+2*⌊M⌋₊ - 2*(if (⌊S⌋₊:ℝ)=S then 1 else 0) - (if (⌊M⌋₊:ℝ)=M then 1 else 0)
    (rotatingZeroFiber (σ*u) (ρ*v)).encard=1+(T:ℕ∞) :=
  (rotating_formula_iff_cell_zero hu hv hs hr).mpr (zero_cell_singleton hu hv hs hr)

/-- In a reconstructed complementary cell, the Maxwell function at the
actual half-time has the alternating sign imposed by the vertical target. -/
theorem complementary_maxwell_value {u v : ℝ} (hu : 0<u) (hv : 0<v) (a : ComplementaryLabel u v) :
    let k := a.k
    let A := complementaryAngle a.left u v k
    let p := complementaryTime k A a.n
    (full k a.modulus.1 a.modulus.2).f1 p= -((-1:ℝ)^a.n)*(speed k A*v/k) := by
  intro k A p
  let J := core k a.modulus.1 a.modulus.2
  have H := (integer_cell_coordinates hu hv a.n).mapsTo (show a∈{x : ComplementaryLabel u v | x.n=a.n} from rfl)
  have V := H.1.2.2
  change k*(sin A+cellQ a.n k A*cos A/speed k A)=v at V
  have S := J.s_shift_n a.n (firstIntegral k A)
  have C := J.c_shift_n a.n (firstIntegral k A)
  have D := J.d_shift_n a.n (firstIntegral k A)
  change J.s p=(-1)^a.n*sin (amplitude k _ _ (firstIntegral k A)) at S
  change J.c p=(-1)^a.n*cos (amplitude k _ _ (firstIntegral k A)) at C
  change J.d p=speed k (amplitude k _ _ (firstIntegral k A)) at D
  rw [amplitude_integral] at S C D
  have Q : p-J.eps p=cellQ a.n k A := complementary_drift a.modulus A a.n
  change J.c p*(J.eps p-p)-J.d p*J.s p=_
  rw [show J.eps p-p= -(cellQ a.n k A) by linarith,S,C,D]
  have val : speed k A*v/k=sin A*speed k A+cellQ a.n k A*cos A := by
    apply (div_eq_iff (show k≠0 from a.modulus.1.ne')).mpr
    field_simp [(speed_pos k a.modulus.1 a.modulus.2 A).ne'] at V
    linear_combination -V
  rw [val];ring

/-- The travel time of label zero is strictly below the published threshold
2k p₀. Every positive complementary label is strictly above it. -/
theorem complementary_time_separation {u v : ℝ} (hu : 0<u) (hv : 0<v) (a : ComplementaryLabel u v) :
    let k := a.k
    let F := full k a.modulus.1 a.modulus.2
    let A := complementaryAngle a.left u v k
    let p := complementaryTime k A a.n
    (a.n=0 → p∈Ioo 0 F.p0) ∧ (0<a.n → F.p0<p) := by
  intro k F A p
  have H := (integer_cell_coordinates hu hv a.n).mapsTo (show a∈{x : ComplementaryLabel u v | x.n=a.n} from rfl)
  obtain ⟨⟨_,strip,V⟩,U⟩ := H
  change A∈Icc (-(π/2)) π at strip
  change cellV a.n k A=v at V
  change cellU a.n k A=u at U
  have mono := firstIntegral_strictMono k a.modulus.1 a.modulus.2
  constructor
  · intro zero
    rw [zero,Nat.cast_zero] at V U
    have I := (zero_cell_interval a.modulus strip).2.mp ⟨U.symm ▸ hu,V.symm ▸ hv⟩
    change firstIntegral k A + 2*(a.n:ℝ)*K k ∈ Ioo 0 F.p0
    rw [zero,Nat.cast_zero,mul_zero,zero_mul,add_zero,←(zero_chart_end a.modulus).2.1]
    exact ⟨by simpa only [firstIntegral_zero] using mono I.1,mono I.2⟩
  · intro pos
    have fhalf := Winding.integral_half_shift a.modulus (-(π/2))
    rw [show -(π/2)+π=π/2 by ring] at fhalf
    change K k=firstIntegral k (-(π/2))+2*K k at fhalf
    have start := mono.monotone strip.1
    have kp : 0<K k := F.K_pos
    have pt : p=firstIntegral k A+2*(a.n:ℝ)*K k := rfl
    by_cases one : a.n=1
    · have eq := complementary_maxwell_value hu hv a
      change F.f1 p= -((-1:ℝ)^a.n)*(speed k A*v/k) at eq
      have fpos : 0<F.f1 p := by rw [eq,one];simpa using div_pos (mul_pos (speed_pos k a.modulus.1 a.modulus.2 A) hv) a.modulus.1
      have pp : 0<p := by rw [pt,one,Nat.cast_one,mul_one];linarith
      rcases lt_trichotomy p F.p0 with lt|same|gt
      · exact ((F.f1_neg_first ⟨pp,lt⟩).asymm fpos).elim
      · have z : F.f1 F.p0=0 := F.f1_pL 0
        rw [same,z] at fpos;exact (lt_irrefl _ fpos).elim
      · exact gt
    · have large : (2:ℝ)≤a.n := by exact_mod_cast (show 2≤a.n by omega)
      have bound := F.p0_mem.2
      change F.p0<2*K k at bound
      rw [pt];nlinarith [mul_nonneg (sub_nonneg.mpr large) kp.le]

/-- Every positive central period is strictly beyond the same threshold. -/
theorem central_time_separation {k : ℝ} (hk : k∈Ioo 0 1) {n : ℕ} (hn : 0<n) :
    (full k hk.1 hk.2).p0<2*n*K k := by
  let F := full k hk.1 hk.2
  have base := F.p0_mem.2
  change F.p0<2*K k at base
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have kp : 0<K k := F.K_pos
  nlinarith [mul_nonneg (sub_nonneg.mpr one) kp.le]

end SE2Inverse.ZeroHeading
