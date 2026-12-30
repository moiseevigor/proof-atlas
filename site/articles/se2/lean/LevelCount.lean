import SE2Conjugate.SheetLevels

noncomputable section
namespace SE2Inverse.Trial.Count
open Set Real Filter JacobiConcrete
open scoped Topology
variable (I : Trial)

abbrev component (z : ℝ) := connectedComponentIn I.slopeDomain z
def modulus (z : ℝ) := ({I with z:=z}).m
def radius := √(I.x^2+I.y^2)

/-- The chart lemma's no-interior-peak bound for the squared modulus. -/
def ModulusBound (z : ℝ) := ∀ a∈component I z, ∀ b∈component I z, ∀ d∈Icc a b,
  modulus I d ≤ max (modulus I a) (modulus I b)

/-- Only the minimum clause of the paper's predicate is needed for counting. -/
def MinimumTest (z : ℝ) := ∀ d∈component I z, IsLocalMin I.slopeLevel d →
  radius I < Seam.cellDrift (modulus I d)

theorem drift_increasing : StrictMonoOn Seam.cellDrift (Ioo (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun x hx => (Seam.drift_derivative hx).continuousAt.continuousWithinAt
  · intro x hx'
    have hx := interior_subset hx'
    rw [(Seam.drift_derivative hx).deriv]
    have h := completeSecond_ge_one (show √x∈Ioo (0:ℝ) 1 from ⟨sqrt_pos.mpr hx.1,by simpa using sqrt_lt_sqrt hx.1.le hx.2⟩)
    exact div_pos (by change 0<2*Floquet.E (√x);linarith) (sub_pos.mpr hx.2)

theorem level_drift_cap {z : ℝ} (hz : z∈I.slopeDomain) (high : 1≤I.slopeLevel z) :
    Seam.cellDrift (modulus I z)<radius I := by
  have ha : ({I with z:=z}).Admissible := hz
  have h : 1≤({I with z:=z}).physicalLevel ha := by simpa [slopeLevel,ha] using high
  obtain ⟨le,lt,rad⟩ := ({I with z:=z}).physical_level_bounds ha h
  exact (show Seam.cellDrift (modulus I z) ≤ _ by simpa only [modulus,one_mul] using le).trans_lt (lt.trans_le rad)

theorem no_min_between {z a b : ℝ} (modBound : ModulusBound I z) (test : MinimumTest I z)
    (ha : a∈component I z) (hb : b∈component I z) (la : 1≤I.slopeLevel a) (lb : 1≤I.slopeLevel b)
    {d : ℝ} (hd : d∈Icc a b) : ¬IsLocalMin I.slopeLevel d := by
  have seg := isPreconnected_iff_ordConnected.mp (isPreconnected_connectedComponentIn (F := I.slopeDomain) (x := z))
  have dm := seg.out ha hb hd
  have adm {u : ℝ} (hu : u∈component I z) : ({I with z:=u}).Admissible := connectedComponentIn_subset I.slopeDomain z hu
  intro loc
  have exclude := test d dm loc
  have h := modBound a ha b hb d hd
  rcases le_total (modulus I a) (modulus I b) with ab|ba
  · rw [max_eq_right ab] at h
    exact (level_drift_cap I (adm hb) lb).not_ge (exclude.le.trans (drift_increasing.monotoneOn (adm dm).2.2.2 (adm hb).2.2.2 h))
  · rw [max_eq_left ba] at h
    exact (level_drift_cap I (adm ha) la).not_ge (exclude.le.trans (drift_increasing.monotoneOn (adm dm).2.2.2 (adm ha).2.2.2 h))

/-- The level is strictly above the smaller endpoint height throughout the open segment. -/
theorem strict_between {z a b : ℝ} (mb : ModulusBound I z) (mt : MinimumTest I z)
    (ha : a∈component I z) (hb : b∈component I z) (la : 1≤I.slopeLevel a) (lb : 1≤I.slopeLevel b)
    {x : ℝ} (hx : x∈Ioo a b) : min (I.slopeLevel a) (I.slopeLevel b)<I.slopeLevel x := by
  have sub := (isPreconnected_iff_ordConnected.mp (isPreconnected_connectedComponentIn (F := I.slopeDomain) (x := z))).out ha hb
  have C := I.continuous_slopeLevel.mono (sub.trans (connectedComponentIn_subset _ _))
  obtain ⟨d,hd,minimal⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (hx.1.trans hx.2).le) C
  have edge : d=a ∨ d=b := by
    by_contra! h
    exact no_min_between I mb mt ha hb la lb hd (minimal.isLocalMin (Icc_mem_nhds (lt_of_le_of_ne hd.1 h.1.symm) (lt_of_le_of_ne hd.2 h.2)))
  have xx := Ioo_subset_Icc_self hx
  have D : min (I.slopeLevel a) (I.slopeLevel b) ≤ I.slopeLevel d := by rcases edge with rfl|rfl; exact min_le_left _ _;exact min_le_right _ _
  by_contra! h
  have localMin : IsMinOn I.slopeLevel (Icc a b) x := fun v hv => h.trans (D.trans (minimal hv))
  exact no_min_between I mb mt ha hb la lb xx (localMin.isLocalMin (Icc_mem_nhds hx.1 hx.2))

theorem interval_superlevel {z ℓ : ℝ} (one : 1≤ℓ) (mb : ModulusBound I z) (mt : MinimumTest I z) :
    OrdConnected {x∈component I z | ℓ≤I.slopeLevel x} := by
  constructor
  intro a ha b hb x hx
  have comp := (isPreconnected_iff_ordConnected.mp (isPreconnected_connectedComponentIn (F := I.slopeDomain) (x := z))).out ha.1 hb.1 hx
  refine ⟨comp,?_⟩
  rcases hx.1.eq_or_lt with rfl|ax
  · exact ha.2
  rcases hx.2.eq_or_lt with rfl|xb
  · exact hb.2
  exact (le_min ha.2 hb.2).trans (strict_between I mb mt ha.1 hb.1 (one.trans ha.2) (one.trans hb.2) ⟨ax,xb⟩).le

theorem between_component_roots {z ℓ a b c : ℝ} (one : 1≤ℓ) (mb : ModulusBound I z) (mt : MinimumTest I z)
    (ha : a∈component I z) (hc : c∈component I z) (order : b∈Ioo a c)
    (fa : I.slopeLevel a=ℓ) (fc : I.slopeLevel c=ℓ) : ℓ<I.slopeLevel b := by
  have h := strict_between I mb mt ha hc (fa ▸ one) (fc ▸ one) order
  simpa only [fa,fc,min_self] using h

def roots (z ℓ : ℝ) := {u∈component I z | I.slopeLevel u=ℓ}
def height (z : ℝ) := sSup (I.slopeLevel '' component I z)

theorem exact_pair {z ℓ x : ℝ} (one : 1≤ℓ) (mb : ModulusBound I z) (mt : MinimumTest I z)
    (head : 0 < |I.θ|) (bound : |I.θ|<π) (seam : I.x*cos (I.θ/2)+I.y*sin (I.θ/2)≠0)
    (hz : z∈I.slopeDomain) (hx : x∈component I z) (above : ℓ<I.slopeLevel x) :
    ∃ l r, l<x ∧ x<r ∧ roots I z ℓ={l,r} := by
  obtain ⟨l,hl,r,hr,lx,xr,fl,fr⟩ := Sheet.two_boundary_roots I (zero_lt_one.trans_le one) head bound seam hz hx above
  refine ⟨l,r,lx,xr,?_⟩
  ext u
  change (u∈component I z ∧ I.slopeLevel u=ℓ) ↔ _
  constructor
  · rintro ⟨hu,fu⟩
    by_contra! h
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at h
    have lr := lx.trans xr
    rcases lt_or_gt_of_ne h.1 with ul|lu
    · exact (between_component_roots I one mb mt hu hr ⟨ul,lr⟩ fu fr).ne fl.symm
    rcases lt_or_gt_of_ne h.2 with ur|ru
    · exact (between_component_roots I one mb mt hl hr ⟨lu,ur⟩ fl fr).ne fu.symm
    · exact (between_component_roots I one mb mt hl hu ⟨lr,ru⟩ fl fu).ne fr.symm
  · rintro (rfl|h)
    · exact ⟨hl,fl⟩
    · have eq : u=r := h;subst u;exact ⟨hr,fr⟩

theorem threshold_count {z ℓ : ℝ} (one : 1≤ℓ) (mb : ModulusBound I z) (mt : MinimumTest I z)
    (head : 0 < |I.θ|) (bound : |I.θ|<π) (seam : I.x*cos (I.θ/2)+I.y*sin (I.θ/2)≠0)
    (hz : z∈I.slopeDomain) : (roots I z ℓ).encard =
      if ℓ<height I z then 2 else if ℓ=height I z then 1 else 0 := by
  let S := I.slopeLevel '' component I z
  have ne : S.Nonempty := ⟨_,mem_image_of_mem _ (mem_connectedComponentIn hz)⟩
  have top := Sheet.attained_maximum I (show (0:ℝ)<1/2 by norm_num) head bound seam hz
  have B : BddAbove S := by
    by_cases h : ∃ u∈component I z, 1/2≤I.slopeLevel u
    · obtain ⟨c,_,_,hm,_⟩ := top h
      exact ⟨I.slopeLevel c, fun _ ⟨u,hu,e⟩ => e ▸ (show I.slopeLevel u ≤ I.slopeLevel c from hm hu)⟩
    · refine ⟨1/2,fun _ ⟨u,hu,e⟩ => e ▸ le_of_not_ge (fun ge => h ⟨u,hu,ge⟩)⟩
  have cap {u} (hu : u∈component I z) : I.slopeLevel u ≤ height I z :=
    le_csSup B (mem_image_of_mem _ hu)
  have above {v : ℝ} (h : v<height I z) : ∃ u∈component I z, v<I.slopeLevel u := by
    by_contra! no
    exact h.not_ge (csSup_le ne (fun _ ⟨u,hu,e⟩ => e ▸ no u hu))
  split_ifs with below eq
  · obtain ⟨u,hu,high⟩ := above below
    obtain ⟨l,r,lu,ur,E⟩ := exact_pair I one mb mt head bound seam hz hu high
    rw [E,Set.encard_pair (lu.trans ur).ne]
  · obtain ⟨u,hu,high⟩ := above (show 1/2<height I z by linarith)
    obtain ⟨c,hc,_,M,_⟩ := top ⟨u,hu,high.le⟩
    have fc : I.slopeLevel c=ℓ := by
      rw [eq]; exact le_antisymm (cap hc) (csSup_le ne (fun _ ⟨v,hv,e⟩ => e ▸ (show I.slopeLevel v ≤ I.slopeLevel c from M hv)))
    have unique {a b : ℝ} (ha : a∈component I z) (hb : b∈component I z)
        (fa : I.slopeLevel a=ℓ) (fb : I.slopeLevel b=ℓ) : ¬ a<b := by
      intro lt
      have mid : (a+b)/2∈Ioo a b := ⟨by linarith,by linarith⟩
      have mem := (isPreconnected_iff_ordConnected.mp (isPreconnected_connectedComponentIn (F := I.slopeDomain) (x := z))).out ha hb (Ioo_subset_Icc_self mid)
      exact (between_component_roots I one mb mt ha hb mid fa fb).not_ge ((cap mem).trans eq.ge)
    have E : roots I z ℓ={c} := by
      ext v
      change (v∈component I z ∧ I.slopeLevel v=ℓ) ↔ v=c
      constructor
      · rintro ⟨hv,fv⟩
        exact le_antisymm (le_of_not_gt (unique hc hv fc fv)) (le_of_not_gt (unique hv hc fv fc))
      · rintro rfl; exact ⟨hc,fc⟩
    rw [E,Set.encard_singleton]
  · have E : roots I z ℓ=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro u ⟨hu,fu⟩
      exact eq (le_antisymm (fu ▸ cap hu) (le_of_not_gt below))
    rw [E,Set.encard_empty]

end SE2Inverse.Trial.Count
