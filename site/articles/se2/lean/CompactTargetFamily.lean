import SE2Conjugate.AmplitudeResidual

noncomputable section
namespace SE2Inverse
open Set Real JacobiConcrete
/-- A continuous family of strict-heading targets away from the transverse seam.
A compact subset of the target chart may serve as the parameter space. -/
structure TargetFamily (P : Type*) [TopologicalSpace P] where
  x : C(P,ℝ)
  y : C(P,ℝ)
  θ : C(P,ℝ)
  strict : ∀ p, |θ p|<π
  nonzero : ∀ p, θ p≠0
  seam : ∀ p, x p*cos (θ p/2)+y p*sin (θ p/2)≠0

namespace TargetFamily
variable {P : Type*} [TopologicalSpace P] (F : TargetFamily P)
def trial (w : ℝ×P) : Trial := ⟨F.x w.2,F.y w.2,F.θ w.2,w.1⟩
def level (w : ℝ×P) := (F.trial w).slopeLevel w.1

theorem half_mem (p : P) : |sin (F.θ p/2)|∈Ioo (0:ℝ) 1 ∧ sin (F.θ p)≠0 := by
  obtain ⟨lo,hi⟩ := abs_lt.mp (F.strict p)
  have nz : sin (F.θ p)≠0 := by
    rcases lt_or_gt_of_ne (F.nonzero p) with hn|hp
    · exact (sin_neg_of_neg_of_neg_pi_lt hn lo).ne
    · exact (sin_pos_of_pos_of_lt_pi hp hi).ne'
  have H := cos_pos_of_mem_Ioo (show F.θ p/2∈Ioo (-(π/2)) (π/2) by constructor <;> linarith)
  refine ⟨⟨abs_pos.mpr (fun h => nz ?_),abs_lt.mpr ⟨?_,?_⟩⟩,nz⟩
  · rw [show F.θ p=2*(F.θ p/2) by ring,sin_two_mul,h]; ring
  all_goals nlinarith [sin_sq_add_cos_sq (F.θ p/2),sq_pos_of_pos H]

theorem level_eq (w : ℝ×P) (ha : (F.trial w).Admissible) :
    F.level w=(F.trial w).physicalLevel ha := by
  classical
  change (if h : (F.trial w).Admissible then (F.trial w).physicalLevel h else 0)=_
  exact dif_pos ha

theorem continuous_level : ContinuousOn F.level {w | (F.trial w).Admissible} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let T := fun w : {w // (F.trial w).Admissible} => F.trial w.val
  have H := Trial.continuous_physical_family T (fun w => w.property)
    (F.x.continuous.comp (continuous_snd.comp continuous_subtype_val))
    (F.y.continuous.comp (continuous_snd.comp continuous_subtype_val))
    (F.θ.continuous.comp (continuous_snd.comp continuous_subtype_val))
    (continuous_fst.comp continuous_subtype_val)
  exact H.congr fun w => (F.level_eq w w.property).symm

variable [CompactSpace P]
theorem compact_enclosure (a : P → ℝ) (ca : Continuous a) {M : ℝ} (hm : M<1) :
    IsCompact {w : ℝ×P | (F.trial w).boundedSlope (a w.2) M} := by
  let R := √(M/(1-M))
  apply (isCompact_Icc (a := -R) (b := R) |>.prod (isCompact_univ (X:=P))).of_isClosed_subset
  · unfold Trial.boundedSlope Trial.h Trial.C Trial.D trial
    have closed (f g : ℝ×P → ℝ) (hf : Continuous f) (hg : Continuous g) :
        IsClosed (fun z => f z ≤ g z) := isClosed_le hf hg
    repeat' apply IsClosed.inter
    all_goals exact closed _ _ (by fun_prop) (by fun_prop)
  · intro w hw
    have q := hw.2.2.1
    change w.1^2≤M*(1+w.1^2) at q
    have hq : w.1^2≤M/(1-M) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    exact ⟨abs_le.mp (by simpa [R,sqrt_sq_eq_abs] using sqrt_le_sqrt hq),mem_univ _⟩

theorem compact_superlevel {ell : ℝ} (he : 0<ell) :
    IsCompact {w | (F.trial w).Admissible ∧ ell≤F.level w} := by
  let r := fun p => √(F.x p^2+F.y p^2)
  have cr : Continuous r := by dsimp [r]; fun_prop
  obtain ⟨R,hR⟩ := (isCompact_range cr).bddAbove
  obtain ⟨M,hM,cap⟩ := Trial.physical_modulus_cap ell R he
  let s := fun p => |sin (F.θ p/2)|
  let a := fun p => ell*Floquet.length (s p)
  have cs : Continuous s := by dsimp [s]; fun_prop
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun p =>
    continuousAt_const.mul ((Floquet.length_derivative (F.half_mem p).1).1.continuousAt.comp
      (f:=s) cs.continuousAt)
  have pos p : 0<a p := by
    have hk := (F.half_mem p).1
    have h := (full _ hk.1 hk.2).E_lt_K
    rw [full_E,full_K] at h
    exact mul_pos he (mul_pos (by norm_num) (sub_pos.mpr h))
  let K := {w : ℝ×P | (F.trial w).boundedSlope (a w.2) M}
  have compact : IsCompact K := F.compact_enclosure a ca hM.2
  have inside : K ⊆ {w | (F.trial w).Admissible} := fun w hw =>
    (F.trial w).admissible_of_boundedSlope (pos w.2) hM.2 (F.half_mem w.2).2 (F.seam w.2) hw
  have eq : {w | (F.trial w).Admissible ∧ ell≤F.level w}=K ∩ F.level ⁻¹' Ici ell := by
    ext w
    constructor
    · rintro ⟨adm,lev⟩
      have l := (F.level_eq w adm) ▸ lev
      have low := (F.trial w).physical_displacement_floor he adm (F.strict w.2) (F.half_mem w.2).1.1 l
      exact ⟨(F.trial w).boundedSlope_of_admissible adm low.2.le
        (cap _ adm (hR (mem_range_self w.2)) l).le,lev⟩
    · exact fun h => ⟨inside h.1,h.2⟩
  rw [eq]
  -- Use the compact subtype, so there is no separation assumption on P.
  have co : Continuous (fun w : K => F.level w.val) :=
    continuousOn_iff_continuous_domRestrict.mp (F.continuous_level.mono inside)
  have : CompactSpace K := isCompact_iff_compactSpace.mp compact
  have img := (((isClosed_Ici (a:=ell)).preimage co).isCompact).image continuous_subtype_val
  convert img using 1
  ext w
  exact ⟨fun h => ⟨⟨w,h.1⟩,h.2,rfl⟩,fun ⟨u,hu,eq⟩ => eq ▸ ⟨u.property,hu⟩⟩

/-- The integer coordinate is the actual cell label of the canonical
intersection; the real-valued graph is used only to establish compactness. -/
def roots := {w : (ℝ×P)×ℕ | 0<w.2 ∧ (F.trial w.1).intersection w.2}

theorem compact_roots : IsCompact F.roots := by
  let S := {w | (F.trial w).Admissible ∧ 1≤F.level w}
  have cs : IsCompact S := F.compact_superlevel zero_lt_one
  have co : ContinuousOn F.level S := F.continuous_level.mono fun _ hw => hw.1
  let G := fun w : ℝ×P => (w,F.level w)
  have graph : IsCompact (G '' S) := cs.image_of_continuousOn (continuousOn_id.prodMk co)
  let embed : (ℝ×P)×ℕ → (ℝ×P)×ℝ := Prod.map id Nat.cast
  have ce : Topology.IsClosedEmbedding embed :=
    (Homeomorph.refl (ℝ×P)).isClosedEmbedding.prodMap Nat.isClosedEmbedding_coe_real
  have eq : F.roots=embed ⁻¹' (G '' S) := by
    ext w
    constructor
    · rintro ⟨pn,hit⟩
      have ha := hit.choose
      have l := ((F.trial w.1).intersection_iff_level ha w.2).mp hit
      have ex := (F.level_eq w.1 ha).trans l
      refine ⟨w.1,⟨ha,?_⟩,Prod.ext rfl ex⟩
      rw [ex]; exact_mod_cast pn
    · rintro ⟨u,hu,eq⟩
      have U : u=w.1 := congrArg Prod.fst eq
      subst u
      have L : F.level w.1=(w.2:ℝ) := congrArg Prod.snd eq
      have one : (1:ℝ)≤w.2 := L ▸ hu.2
      refine ⟨by exact_mod_cast one,((F.trial w.1).intersection_iff_level hu.1 w.2).mpr ?_⟩
      exact (F.level_eq _ hu.1).symm.trans L
  rw [eq]; exact ce.isCompact_preimage graph

/-- The witnesses are extrema of the target family itself. All positive
intersections share the same cutoff, displacement floor and modulus band. -/
theorem uniform_physical_bounds [Nonempty P] :
    let r := fun p => √(F.x p^2+F.y p^2)
    let s := fun p => |sin (F.θ p/2)|
    ∃ p₀ p₁ : P, (∀ p, s p₀ ≤ s p ∧ r p≤r p₁) ∧ ∃ M∈Ioo (0:ℝ) 1,
      ∀ w∈F.roots, let I := F.trial w.1
        (w.2:ℝ)<r p₁/Floquet.length (s p₀) ∧
        s p₀^2≤I.m ∧ I.m<M ∧ Floquet.length (s p₀)<I.A := by
  intro r s
  have cr : Continuous r := by dsimp [r]; fun_prop
  have cs : Continuous s := by dsimp [s]; fun_prop
  obtain ⟨p₀,_,h₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty cs.continuousOn
  obtain ⟨p₁,_,h₁⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cr.continuousOn
  have ext (p) : s p₀ ≤ s p ∧ r p≤r p₁ := ⟨h₀ (mem_univ p),h₁ (mem_univ p)⟩
  have hk := (F.half_mem p₀).1
  have e := (full _ hk.1 hk.2).E_lt_K
  rw [full_E,full_K] at e
  have lp : 0<Floquet.length (s p₀) := mul_pos (by norm_num) (sub_pos.mpr e)
  have mono : StrictMonoOn Floquet.length (Ioo (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact fun u hu => (Floquet.length_derivative hu).1.continuousAt.continuousWithinAt
    · exact fun u hu => (Floquet.length_derivative (interior_subset hu)).2
  obtain ⟨M,hm,cap⟩ := Trial.physical_modulus_cap 1 (r p₁) zero_lt_one
  refine ⟨p₀,p₁,ext,M,hm,?_⟩
  rintro ⟨⟨z,p⟩,n⟩ ⟨pn,hit⟩ I
  have ha : I.Admissible := hit.choose
  have lev := (I.intersection_iff_level ha n).mp hit
  have one : (1:ℝ)≤n := by exact_mod_cast pn
  have le : 1≤I.physicalLevel ha := lev ▸ one
  have rad : √(I.x^2+I.y^2)≤r p₁ := (ext p).2
  have floor := I.physical_displacement_floor (ell:=(n:ℝ)) (by linarith) ha (F.strict p)
    (F.half_mem p).1.1 lev.ge
  have fk := I.physical_half_heading ha (F.strict p)
  have sk : s p₀ ≤ √I.m := (ext p).1.trans fk
  have sq := sq_le_sq' (show -(√I.m) ≤ s p₀ from (neg_nonpos.mpr (sqrt_nonneg _)).trans (abs_nonneg _)) sk
  rw [sq_sqrt ha.2.2.2.1.le] at sq
  have drift := mono.monotoneOn hk (F.half_mem p).1 (ext p).1
  have less := (mul_le_mul_of_nonneg_left drift (Nat.cast_nonneg n)).trans_lt floor.2
  have radius := (I.physical_level_bounds ha lev.ge).2.2
  refine ⟨(lt_div_iff₀ lp).mpr ((less.trans_le radius).trans_le rad),sq,cap I ha rad le,?_⟩
  exact (le_mul_of_one_le_left lp.le one).trans_lt less

theorem finite_period_labels : (Prod.snd '' F.roots).Finite :=
  (F.compact_roots.image continuous_snd).finite_of_discrete

theorem uniform_roots_of_local_bounds
    (localBound : ∀ a∈Prod.fst '' F.roots, ∃ U : Set (ℝ×P), IsOpen U ∧ a∈U ∧
      ∃ n : ℕ, ∀ q : P, {z : ℝ | (z,q)∈(Prod.fst '' F.roots) ∩ U}.encard≤n) :
    ∃ B : ℕ, ∀ q : P, {z : ℝ | (z,q)∈Prod.fst '' F.roots}.encard≤B :=
  uniform_fiber_of_local_bounds (F.compact_roots.image continuous_fst) localBound

/-- A Rolle chart supplies one interval and derivative order for the marked
index. Compactness makes the bound uniform in both target and index. -/
theorem uniform_cell_bound_of_rolle
    (charts : ∀ w∈F.roots, ∃ U V j, IsOpen U ∧ IsOpen V ∧ w.1.1∈U ∧ w.1.2∈V ∧
      OrdConnected U ∧ ∀ p∈V, let f := fun z => F.level (z,p)-(w.2:ℝ)
        (∀ i<j, ContinuousOn (iteratedDeriv i f) U) ∧ (∀ z∈U, iteratedDeriv j f z≠0)) :
    ∃ B : ℕ, ∀ p n, {z : ℝ | ((z,p),n)∈F.roots}.encard≤B := by
  let K := {v : ℝ×(P×ℕ) | ((v.1,v.2.1),v.2.2)∈F.roots}
  let reassoc := fun w : (ℝ×P)×ℕ => (w.1.1,(w.1.2,w.2))
  have eq : K=reassoc '' F.roots := by
    ext v; exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨w,hw,e⟩ => e ▸ hw⟩
  have cmp : IsCompact K := eq ▸ F.compact_roots.image (show Continuous reassoc by dsimp [reassoc]; fun_prop)
  have loc : ∀ v∈K, ∃ W : Set (ℝ×(P×ℕ)), IsOpen W ∧ v∈W ∧
      ∃ j : ℕ, ∀ q : P×ℕ, {z : ℝ | (z,q)∈K ∩ W}.encard≤j := by
    rintro ⟨z,p,n⟩ hw
    obtain ⟨U,V,j,ou,ov,zu,pv,conv,der⟩ := charts ((z,p),n) hw
    refine ⟨U ×ˢ (V ×ˢ {n}),ou.prod (ov.prod (isOpen_discrete _)),⟨zu,pv,rfl⟩,j,?_⟩
    rintro ⟨q,m⟩
    by_cases ok : q∈V ∧ m=n
    · obtain ⟨hq,rfl⟩ := ok
      obtain ⟨smooth,nz⟩ := der q hq
      apply le_trans _ (rolle_root_bound conv _ _ smooth nz)
      apply encard_mono
      intro t ht
      obtain ⟨_,hit⟩ := ht.1
      have ha := hit.choose
      have lev := ((F.level_eq (t,q) ha).trans (((F.trial (t,q)).intersection_iff_level ha m).mp hit))
      exact ⟨ht.2.1,sub_eq_zero.mpr lev⟩
    · have empty : {t : ℝ | (t,(q,m))∈K ∩ U ×ˢ (V ×ˢ {n})}=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun t ht => ok ht.2.2
      rw [empty]; simp
  obtain ⟨B,hB⟩ := uniform_fiber_of_local_bounds cmp loc
  exact ⟨B,fun p n => hB (p,n)⟩

theorem uniform_total_from_cells {B : ℕ}
    (cells : ∀ p n, {z : ℝ | ((z,p),n)∈F.roots}.encard≤B) :
    ∃ C : ℕ, ∀ p, {z : ℝ | ∃ n, ((z,p),n)∈F.roots}.encard≤C := by
  classical
  let labels := F.finite_period_labels.toFinset
  refine ⟨labels.card*B,fun p => ?_⟩
  let cell := fun n => {z : ℝ | ((z,p),n)∈F.roots}
  have sub : {z : ℝ | ∃ n, ((z,p),n)∈F.roots} ⊆ ⋃ n∈labels, cell n := by
    rintro z ⟨n,hit⟩
    exact mem_iUnion₂.mpr ⟨n,F.finite_period_labels.mem_toFinset.mpr ⟨_,hit,rfl⟩,hit⟩
  calc
    _ ≤ _ := encard_mono sub
    _ ≤ _ := labels.set_encard_biUnion_le cell
    _ ≤ ∑ _n ∈ labels, (B : ℕ∞) := Finset.sum_le_sum fun n _ => cells p n
    _ = _ := by simp

/-- Bool selects whether the target displacement is preserved or negated. -/
def signed : TargetFamily (Bool×P) :=
  let sign : Bool → ℝ := fun b => if b then -1 else 1
  let cs : Continuous sign := continuous_of_discreteTopology
  { x := ⟨fun p => sign p.1*F.x p.2,(cs.comp continuous_fst).mul (F.x.continuous.comp continuous_snd)⟩
    y := ⟨fun p => sign p.1*F.y p.2,(cs.comp continuous_fst).mul (F.y.continuous.comp continuous_snd)⟩
    θ := ⟨fun p => F.θ p.2,F.θ.continuous.comp continuous_snd⟩
    strict := fun p => F.strict p.2
    nonzero := fun p => F.nonzero p.2
    seam := by
      rintro ⟨b,p⟩
      change sign b*F.x p*cos (F.θ p/2)+sign b*F.y p*sin (F.θ p/2)≠0
      rw [show sign b*F.x p*cos (F.θ p/2)+sign b*F.y p*sin (F.θ p/2)=
          sign b*(F.x p*cos (F.θ p/2)+F.y p*sin (F.θ p/2)) by ring]
      exact mul_ne_zero (by cases b <;> norm_num [sign]) (F.seam p) }

omit [CompactSpace P] in
theorem root_iff_source (w : (ℝ×P)×ℕ) : w∈F.roots ↔
    0<w.2 ∧ ∃! src : Source, src.hits (F.trial w.1) ∧
      (core src.k src.modulus_mem.1 src.modulus_mem.2).periodCount src.t=w.2 :=
  and_congr_right fun _ => (F.trial w.1).intersection_iff_unique _ (F.nonzero _) (F.strict _)

theorem signed_angle_roots_compact :
    IsCompact ((fun w : (ℝ×(Bool×P))×ℕ => ((arctan w.1.1,w.1.2),w.2)) '' F.signed.roots) :=
  F.signed.compact_roots.image (by fun_prop)

/-- The two sign tags are retained even when two slopes agree numerically. -/
theorem signed_total_from_cells {B : ℕ}
    (cells : ∀ q n, {z : ℝ | ((z,q),n)∈F.signed.roots}.encard≤B) :
    ∃ C : ℕ, ∀ p : P, {u : Bool×ℝ | ∃ n, ((u.2,(u.1,p)),n)∈F.signed.roots}.encard≤C := by
  obtain ⟨C,hC⟩ := F.signed.uniform_total_from_cells cells
  refine ⟨C+C,fun p => ?_⟩
  let S := fun b : Bool => {z : ℝ | ∃ n, ((z,(b,p)),n)∈F.signed.roots}
  let T := fun b : Bool => Prod.mk b '' S b
  have bound (b) : (T b).encard≤C := (encard_image_le _ _).trans (hC (b,p))
  have sub : {u : Bool×ℝ | ∃ n, ((u.2,(u.1,p)),n)∈F.signed.roots} ⊆ T false ∪ T true := by
    rintro ⟨b,z⟩ h
    cases b
    · exact Or.inl ⟨z,h,rfl⟩
    · exact Or.inr ⟨z,h,rfl⟩
  simpa using (encard_mono sub).trans ((encard_union_le _ _).trans (add_le_add (bound false) (bound true)))

end TargetFamily
end SE2Inverse
