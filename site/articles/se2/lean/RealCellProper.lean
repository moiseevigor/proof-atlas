import SE2Conjugate.RealCellEnvelope

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter
open scoped Topology ContDiff

/-- Subtracting the bounded vertical displacement leaves a vector of length q. -/
theorem real_cell_radius_identity {k : ℝ} (hk : k∈Ioo 0 1) (n A : ℝ) :
    cellQ n k A^2=cellU n k A^2+(cellV n k A-k*sin A)^2 := by
  let d := speed k A
  let h := √(1-k^2)
  let q := cellQ n k A
  let c := cos A
  let s := sin A
  have rad : d^2=1-k^2*s^2 := speed_sq k A hk.1 hk.2
  have circ : c^2+s^2=1 := by dsimp [c,s];linarith [sin_sq_add_cos_sq A]
  have hs : h^2=1-k^2 := sq_sqrt (by nlinarith [hk.1,hk.2])
  change q^2=(h*q/d)^2+(k*(s+q*c/d)-k*s)^2
  field_simp [show d≠0 from (speed_pos k hk.1 hk.2 A).ne']
  linear_combination q^2*(rad-hs-k^2*circ)

/-- The drift at the negative quarter turn bounds the full physical strip. -/
theorem real_cell_drift_floor {k : ℝ} (hk : k∈Ioo 0 1) (n : ℝ) {A : ℝ} (lo : -(π/2)≤A) :
    (2*n-1)*(K k-Floquet.E k)≤cellQ n k A := by
  have mono : Monotone (cellQ n k) := monotone_of_hasDerivAt_nonneg
    (fun x => (real_cell_integral_rates hk n x).2.2.1)
    (fun x => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (speed_pos k hk.1 hk.2 x).le)
  have odd (f : ℝ → ℝ) (even : ∀ x, f (-x)=f x) :
      (∫ x in (0:ℝ)..-(π/2), f x)= -(∫ x in (0:ℝ)..π/2, f x) := by
    rw [←intervalIntegral.integral_symm]
    simpa [even] using (intervalIntegral.integral_comp_neg (f:=f) (a:=π/2) (b:=(0:ℝ))).symm
  have nf : firstIntegral k (-(π/2))= -K k := odd _ (by intro x;simp [weight,speed])
  have ne : secondIntegral k (-(π/2))= -Floquet.E k := odd _ (by intro x;simp [speed])
  calc _ = cellQ n k (-(π/2)) := by unfold cellQ;rw [nf,ne];ring
       _ ≤ _ := mono lo

private theorem target_bounds {n k A : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n)
    (lo : -(π/2)≤A) (pv : 0<cellV n k A) :
    0<cellU n k A ∧ cellQ n k A≤cellU n k A+cellV n k A+1 := by
  have drift : 0<K k-Floquet.E k := sub_pos.mpr (by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K)
  have qp := (mul_pos (by linarith : 0<2*n-1) drift).trans_le (real_cell_drift_floor hk n lo)
  have up : 0<cellU n k A := div_pos (mul_pos (sqrt_pos.mpr (by nlinarith [hk.1,hk.2])) qp) (speed_pos k hk.1 hk.2 A)
  refine ⟨up,?_⟩
  have sa := mul_le_mul_of_nonneg_left (sin_le_one A) hk.1.le
  have sb := mul_le_mul_of_nonneg_left (neg_one_le_sin A) hk.1.le
  have low : -(cellV n k A+1)≤cellV n k A-k*sin A := by linarith [hk.2]
  have high : cellV n k A-k*sin A≤cellV n k A+1 := by linarith [hk.2]
  have squared := sq_le_sq' low high
  have H := real_cell_radius_identity hk n A
  apply (sq_le_sq₀ qp.le (by linarith)).mp
  nlinarith [mul_nonneg up.le (show 0≤cellV n k A+1 by linarith)]

private theorem modulus_lower_bound {n k A v M : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n)
    (lo : -(π/2)≤A) (hv : 0<v) (level : cellV n k A=v) (bound : cellU n k A≤M) :
    min (1/2) (v/(1+2*M)) ≤ k := by
  by_cases small : k≤1/2
  · have uPos := (target_bounds hk hn lo (level.symm ▸ hv)).1
    let h := √(1-k^2)
    have hPos : 0<h := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
    have hs : h^2=1-k^2 := sq_sqrt (by nlinarith [hk.1,hk.2])
    have hLow : 1/2≤h := by nlinarith [mul_nonneg (sub_nonneg.mpr small) (show 0≤1/2+k by linarith [hk.1])]
    have eu : cellV n k A=k*(sin A+cellU n k A*cos A/h) := by
      unfold cellV cellU; change k*(_+_)=k*(_+(h*_/_) * _/h)
      field_simp [hPos.ne',(speed_pos k hk.1 hk.2 A).ne']
    have quotient : cellU n k A*cos A/h≤2*M := by
      apply (div_le_iff₀ hPos).mpr
      nlinarith [mul_nonneg uPos.le (sub_nonneg.mpr (cos_le_one A)),mul_nonneg (uPos.le.trans bound) (sub_nonneg.mpr hLow)]
    have vv := mul_le_mul_of_nonneg_left (add_le_add (sin_le_one A) quotient) hk.1.le
    rw [←eu,level] at vv
    exact (min_le_right ..).trans ((div_le_iff₀ (by linarith)).mpr vv)
  · exact (min_le_left ..).trans (not_le.mp small).le

private theorem drift_tends_to_infinity :
    Tendsto (fun k => K k-Floquet.E k) (𝓝[<] 1) atTop := by
  have sq : Tendsto (fun k : ℝ => k^2) (𝓝[<] 1) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [Pi.pow_def] using ((continuousAt_id (x := (1:ℝ))).pow 2).continuousWithinAt (s:=Iio 1) |>.tendsto
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with k hk
      exact show k^2<1 by nlinarith [hk.1,hk.2]
  have drift := Seam.drift_upper_limit.comp sq
  apply tendsto_atTop.mpr;intro M
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,drift.eventually_gt_atTop (4*M)] with k hk huge
  change 4*(K (√(k^2))-Floquet.E (√(k^2)))>_ at huge
  rw [sqrt_sq hk.1.le] at huge;linarith

/-- A bounded first coordinate at positive fixed target confines the modulus
to a compact interval strictly inside (0,1), uniformly over all labels ≥1. -/
theorem fixed_target_modulus_bounds {v M : ℝ} (hv : 0<v) (hm : 0≤M) :
    ∃ a b : ℝ, 0<a ∧ b<1 ∧ ∀ n k A : ℝ, 1≤n → k∈Ioo 0 1 → -(π/2)≤A →
      cellV n k A=v → cellU n k A≤M → k∈Icc a b := by
  have upper := drift_tends_to_infinity.eventually_gt_atTop (M+v+1)
  obtain ⟨b,hb,near⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp upper
  refine ⟨min (1/2) (v/(1+2*M)),b,lt_min (by norm_num) (div_pos hv (by linarith)),hb,?_⟩
  intro n k A hn hk lo level bound
  refine ⟨modulus_lower_bound hk hn lo hv level bound,le_of_not_gt ?_⟩
  intro past
  have big : M+v+1<K k-Floquet.E k := near ⟨past,hk.2⟩
  have top := (target_bounds hk hn lo (level.symm ▸ hv)).2
  rw [level] at top
  nlinarith [real_cell_drift_floor hk n lo,mul_nonneg (sub_nonneg.mpr hn) (show 0≤K k-Floquet.E k by linarith)]

def cellEndpoint (n : ℝ) (p : ℝ×ℝ) := (cellU n p.1 p.2,cellV n p.1 p.2)

private theorem endpoint_regular (n : ℝ) {p : ℝ×ℝ} (hk : p.1∈Ioo 0 1) :
    ContDiffAt ℝ 1 (cellEndpoint n) p := by
  obtain ⟨f,e⟩ := AnalyticElliptic.incomplete_analytic hk
  obtain ⟨F,E⟩ := AnalyticElliptic.incomplete_analytic (w:=(p.1,π/2)) hk
  have fixed : ContDiffAt ℝ 1 (fun z : ℝ×ℝ => (z.1,π/2)) p := by fun_prop
  have fc := (show ContDiffAt ℝ 1 (fun z : ℝ×ℝ => firstIntegral z.1 z.2) (p.1,π/2) from F.contDiffAt).comp p fixed
  have ec := (show ContDiffAt ℝ 1 (fun z : ℝ×ℝ => secondIntegral z.1 z.2) (p.1,π/2) from E.contDiffAt).comp p fixed
  have Kc : ContDiffAt ℝ 1 (fun z : ℝ×ℝ => K z.1) p := fc
  have Ec : ContDiffAt ℝ 1 (fun z : ℝ×ℝ => Floquet.E z.1) p := ec
  have Q : ContDiffAt ℝ 1 (fun z : ℝ×ℝ => cellQ n z.1 z.2) p :=
    ((contDiffAt_const.mul (Kc.sub Ec)).add f.contDiffAt).sub e.contDiffAt
  have S : ContDiffAt ℝ 1 (fun z : ℝ×ℝ => speed z.1 z.2) p := by
    unfold speed; fun_prop (disch := exact (radicand_pos p.1 hk.1 hk.2 p.2).ne')
  unfold cellEndpoint cellU cellV
  fun_prop (disch := first | exact (speed_pos p.1 hk.1 hk.2 p.2).ne' | exact (show 1-p.1^2≠0 by nlinarith [hk.1,hk.2]))

def physicalLevel (n v : ℝ) := {p : ℝ×ℝ | p.1∈Ioo 0 1 ∧ p.2∈Icc (-(π/2)) π ∧ cellV n p.1 p.2=v}

/-- The fixed-target level has compact sublevel sets of u. -/
theorem fixed_target_compact_sublevel {v M : ℝ} (hv : 0<v) (hm : 0≤M) {n : ℝ} (hn : 1≤n) :
    IsCompact {p ∈ physicalLevel n v | cellU n p.1 p.2≤M} := by
  obtain ⟨a,b,ha,hb,control⟩ := fixed_target_modulus_bounds hv hm
  let box := Icc a b ×ˢ Icc (-(π/2)) π
  have compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have modMem {p : ℝ×ℝ} (hp : p∈box) : p.1∈Ioo 0 1 := ⟨ha.trans_le hp.1.1,hp.1.2.trans_lt hb⟩
  have cont : ContinuousOn (cellEndpoint n) box := fun p hp => (endpoint_regular n (modMem hp)).continuousAt.continuousWithinAt
  have closed := cont.preimage_isClosed_of_isClosed (t:=Iic M ×ˢ {v}) compact.isClosed (isClosed_Iic.prod (isClosed_singleton (X:=ℝ) (x:=v)))
  have eq : {p ∈ physicalLevel n v | cellU n p.1 p.2≤M} = box ∩ (cellEndpoint n) ⁻¹' (Iic M ×ˢ {v}) := by
    ext p; constructor
    · rintro ⟨⟨hk,strip,level⟩,bound⟩
      exact ⟨⟨control n p.1 p.2 hn hk strip.1 level bound,strip⟩,bound,level⟩
    · rintro ⟨hp,bound,level⟩;exact ⟨⟨modMem hp,hp.2,level⟩,bound⟩
  rw [eq];exact compact.of_isClosed_subset closed inter_subset_left

/-- At a regular point the endpoint map fills a neighborhood. Moving to a
smaller first coordinate while holding the second fixed rules out a minimum. -/
theorem fixed_target_minimum_is_critical {v n : ℝ} (hv : 0<v) (hn : 1≤n) {p : ℝ×ℝ}
    (mem : p∈physicalLevel n v) (minimum : IsMinOn (fun z : ℝ×ℝ => cellU n z.1 z.2) (physicalLevel n v) p) :
    cellAlpha n p.1 p.2=0 := by
  obtain ⟨hk,strip,level⟩ := mem
  let U := cellU n p.1 p.2
  let F := cellEndpoint n
  let L := fderiv ℝ F p
  have H := (endpoint_regular n hk).hasStrictFDerivAt one_ne_zero
  have kcol := H.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have acol := H.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  let uk := deriv (fun x => cellU n x p.2) p.1
  let vk := deriv (fun x => cellV n x p.2) p.1
  let ua := deriv (cellU n p.1) p.2
  let va := deriv (cellV n p.1) p.2
  have ukd : (L (1,0)).1=uk := ((hasFDerivAt_fst (𝕜:=ℝ)).comp_hasDerivAt _ kcol).deriv.symm
  have vkd : (L (1,0)).2=vk := ((hasFDerivAt_snd (𝕜:=ℝ)).comp_hasDerivAt _ kcol).deriv.symm
  have uad : (L (0,1)).1=ua := ((hasFDerivAt_fst (𝕜:=ℝ)).comp_hasDerivAt _ acol).deriv.symm
  have vad : (L (0,1)).2=va := ((hasFDerivAt_snd (𝕜:=ℝ)).comp_hasDerivAt _ acol).deriv.symm
  have cx : L (1,0)=(uk,vk) := Prod.ext ukd vkd
  have cy : L (0,1)=(ua,va) := Prod.ext uad vad
  by_contra nonzero
  have det := real_cell_restricted_determinant hk n p.2
  have ne : ua*vk-uk*va≠0 := det.trans_ne (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hk.1.ne') nonzero)
    (mul_ne_zero (sqrt_pos.mpr (by nlinarith [hk.1,hk.2])).ne' (pow_ne_zero 2 (speed_pos _ hk.1 hk.2 _).ne')))
  let D := ua*vk-uk*va
  have dn : D≠0 := ne
  have surj : Function.Surjective L := by
    rintro ⟨u,w⟩
    refine ⟨((ua*w-va*u)/D) • (1,0)+((vk*u-uk*w)/D) • (0,1),?_⟩
    rw [map_add,map_smul,map_smul,cx,cy];ext <;> simp [smul_eq_mul] <;> field_simp [dn] <;> dsimp only [D] <;> ring
  have openAt := H.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr surj)
  obtain ⟨l,hl,r,hr,_,_,region⟩ := real_cell_positive_interval hk hn
  have inside := (region _ strip).mp (level.symm ▸ hv)
  let dom := Ioo (0:ℝ) 1 ×ˢ Ioo (-(π/2)) π
  have interior : dom ∈ 𝓝 p := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hk,hl.1.trans inside.1,inside.2.trans hr.2⟩
  have image : F '' dom ∈ 𝓝 (U,v) := by
    have I : F '' dom ∈ Filter.map F (𝓝 p) := Filter.image_mem_map interior
    rw [openAt] at I
    change F '' dom ∈ 𝓝 (U,cellV n p.1 p.2) at I
    rwa [level] at I
  have line : Tendsto (fun u : ℝ => (u,v)) (𝓝[<] U) (𝓝 (U,v)) :=
    (continuousAt_id.prodMk continuousAt_const).continuousWithinAt.tendsto
  have falling : ∀ᶠ y in 𝓝[<] U, (y,v)∈F '' dom := line image
  obtain ⟨y,hy,point⟩ := (falling.and (self_mem_nhdsWithin (a:=U) (s:=Iio U))).exists
  obtain ⟨z,hz,val⟩ := hy
  have hit : z∈physicalLevel n v := ⟨hz.1,Ioo_subset_Icc_self hz.2,congrArg Prod.snd val⟩
  have le := minimum hit
  have eq : cellU n z.1 z.2=y := congrArg Prod.fst val
  exact (not_le_of_gt (show y<U from point)) (eq ▸ le)

/-- At fixed positive target, the selected critical value is the global
minimum on the full physical level, attained at exactly one modulus and angle. -/
theorem fixed_target_global_minimum {n v : ℝ} (hn : 1≤n) (hv : 0<v) :
    let p := criticalPointAt v n
    p∈physicalLevel n v ∧ ∀ z ∈ physicalLevel n v,
      criticalValue v n≤cellU n z.1 z.2 ∧ (cellU n z.1 z.2=criticalValue v n ↔ z=p) := by
  intro p
  let k := criticalModulusAt v n
  have chosen : k∈Ioo 0 1 ∧ criticalTarget n k=v := by
    simp only [k,criticalModulusAt,dif_pos (show 0<v ∧ 1≤n from ⟨hv,hn⟩)]
    exact ((criticalTarget_range hn).surjOn hv).choose_spec
  obtain ⟨strip,positive,zero⟩ := criticalAmplitude_spec chosen.1 hn
  have pmem : p∈physicalLevel n v := ⟨chosen.1,Ioo_subset_Icc_self strip,chosen.2⟩
  let f := fun z : ℝ×ℝ => cellU n z.1 z.2
  have bound : 0<f p := (target_bounds chosen.1 hn strip.1.le positive).1
  let S := {z ∈ physicalLevel n v | f z≤f p}
  have compact : IsCompact S := fixed_target_compact_sublevel hv bound.le hn
  have cont : ContinuousOn f S := fun z hz => (endpoint_regular n hz.1.1).continuousAt.fst.continuousWithinAt
  obtain ⟨m,hm,least⟩ := compact.exists_isMinOn ⟨p,pmem,le_rfl⟩ cont
  have global : IsMinOn f (physicalLevel n v) m := by
    intro z hz
    by_cases small : f z≤f p
    · exact least (show z∈S from ⟨hz,small⟩)
    · exact hm.2.trans (not_le.mp small).le
  have unique {z : ℝ×ℝ} (hz : z∈physicalLevel n v) (isMin : IsMinOn f (physicalLevel n v) z) : z=p := by
    have root := fixed_target_minimum_is_critical hv hn hz isMin
    have spec := criticalAmplitude_spec hz.1 hn
    have angle := (real_cell_unique_root hz.1 hn).unique ⟨hz.2.1,hz.2.2.symm ▸ hv,root⟩ ⟨Ioo_subset_Icc_self spec.1,spec.2⟩
    have eq : criticalTarget n z.1=v := by change cellV n z.1 (criticalAmplitude n z.1)=v; rw [←angle];exact hz.2.2
    have modEq := (criticalTarget_range hn).injOn hz.1 chosen.1 (eq.trans chosen.2.symm)
    exact Prod.ext modEq (angle.trans (congrArg (criticalAmplitude n) modEq))
  have eqm := unique hm.1 global
  rw [eqm] at global
  refine ⟨pmem,fun z hz => ⟨global hz,?_,?_⟩⟩
  · intro eq; apply unique hz; intro w hw;exact eq.le.trans (global hw)
  · rintro rfl; rfl

def physicalFiber (n u v : ℝ) := {z ∈ physicalLevel n v | cellU n z.1 z.2=u}

/-- Below the threshold the physical chart has empty fiber; at the
threshold its fiber is exactly the selected critical point. -/
theorem zero_count_lower_fibers {n v : ℝ} (hn : 1≤n) (hv : 0<v) :
    (∀ u<criticalValue v n, physicalFiber n u v=∅) ∧
    physicalFiber n (criticalValue v n) v={criticalPointAt v n} := by
  obtain ⟨hit,minimum⟩ := fixed_target_global_minimum hn hv
  constructor
  · intro u hu;apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz,eq⟩;exact hu.not_ge (eq ▸ (minimum z hz).1)
  · ext z;constructor
    · rintro ⟨hz,eq⟩;exact (minimum z hz).2.mp eq
    · rintro rfl;exact ⟨hit,rfl⟩

/-- At fixed positive target only bounded labels can have a source with
bounded u. The critical values therefore tend to infinity with the real label. -/
theorem zero_count_threshold_diverges {v : ℝ} (hv : 0<v) :
    Tendsto (criticalValue v) atTop atTop := by
  apply tendsto_atTop.mpr;intro M
  obtain ⟨a,b,ap,_,bounds⟩ := fixed_target_modulus_bounds hv (abs_nonneg M)
  let t := min a (1/2)
  have ht : t∈Ioo 0 1 := ⟨lt_min ap (by norm_num), (min_le_right ..).trans_lt (by norm_num)⟩
  let G := K t-Floquet.E t
  have gp : 0<G := sub_pos.mpr (by simpa only [full_K,full_E] using (full t ht.1 ht.2).E_lt_K)
  have mono : StrictMonoOn Floquet.length (Ioo 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
    · intro k hk;exact (Floquet.length_derivative hk).1.continuousAt.continuousWithinAt
    · intro k hk;exact (Floquet.length_derivative (interior_subset hk)).2
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((|M|+v+1)/G+2)] with n hn grow
  by_contra! bounded
  let p := criticalPointAt v n
  have mem := (fixed_target_global_minimum hn hv).1
  change p∈physicalLevel n v at mem
  have cap : cellU n p.1 p.2≤|M| := bounded.le.trans (le_abs_self M)
  have box := bounds n p.1 p.2 hn mem.1 mem.2.1.1 mem.2.2 cap
  have comp := mono.monotoneOn ht mem.1 ((min_le_left ..).trans box.1)
  change 4*G≤4*(K p.1-Floquet.E p.1) at comp
  have big : |M|+v+1≤(n-2)*G := (div_le_iff₀ gp).mp (by linarith)
  have top := (target_bounds mem.1 hn mem.2.1.1 (mem.2.2.symm ▸ hv)).2
  rw [mem.2.2] at top
  nlinarith [real_cell_drift_floor mem.1 n mem.2.1.1,
    mul_nonneg (show 0≤2*n-1 by linarith) (show 0≤K p.1-Floquet.E p.1-G by linarith),
    mul_nonneg (sub_nonneg.mpr hn) gp.le]

/-- The real-label ordering lemma in physical coordinates. The final
clause identifies the unique global optimizer and a smooth level chart
with positive second derivative there. -/
theorem real_cell_ordering_lemma {n : ℝ} (hn : 1≤n) :
    (∀ k∈Ioo (0:ℝ) 1, ∃! A : ℝ, A∈Icc (-(π/2)) π ∧ 0<cellV n k A ∧ cellAlpha n k A=0) ∧
    StrictMonoOn (criticalTarget n) (Ioo 0 1) ∧
    Tendsto (criticalTarget n) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (criticalTarget n) (𝓝[<] 1) atTop ∧
    ∀ v>0, StrictMonoOn (criticalValue v) (Ici 1) ∧
      let p := criticalPointAt v n
      p∈physicalLevel n v ∧
      (∀ z∈physicalLevel n v, criticalValue v n≤cellU n z.1 z.2 ∧
        (cellU n z.1 z.2=criticalValue v n ↔ z=p)) ∧
      ∃ a : ℝ → ℝ, a p.1=p.2 ∧ ContDiffAt ℝ ∞ a p.1 ∧
        (∀ᶠ x in 𝓝 p.1, cellV n x (a x)=v) ∧
        deriv (fun x => cellU n x (a x)) p.1=0 ∧
        0<deriv (deriv (fun x => cellU n x (a x))) p.1 := by
  refine ⟨fun _ hk => real_cell_unique_root hk hn,criticalTarget_strictMono hn,
    criticalTarget_lower_limit hn,criticalTarget_upper_limit hn,?_⟩
  intro v hv
  obtain ⟨pm,least⟩ := fixed_target_global_minimum hn hv
  obtain ⟨a,atPoint,smooth,level,_⟩ := critical_level_graph pm.1 hn
  obtain ⟨stat,curv,pos,_⟩ := critical_level_curvature pm.1 hn atPoint smooth level
  exact ⟨criticalValue_strictMono hv,pm,least,a,atPoint,smooth,
    level.mono (fun _ h => h.trans pm.2.2),stat,curv.deriv.symm ▸ pos⟩

end SE2Inverse.ZeroHeading
