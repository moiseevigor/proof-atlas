import SE2Conjugate.AmplitudeResidual
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace SE2Inverse.Trial.Sheet
open Real Set Filter JacobiConcrete
open scoped Topology
variable (I : Trial)

/-- Nonnegative integer levels count actual canonical sources at the given trial slope. -/
theorem level_source (ha : I.Admissible) (n : ℕ) (heading : I.θ≠0) (bound : |I.θ|<π) :
    I.physicalLevel ha=n ↔ ∃! s : Source, s.hits I ∧
      (core s.k s.modulus_mem.1 s.modulus_mem.2).periodCount s.t=n :=
  (I.intersection_iff_level ha n).symm.trans (I.intersection_iff_unique n heading bound)

/-- Forward Jacobi argument determined by the two canonical trial phases. -/
def arc (ha : I.Admissible) : ℝ :=
  let p := (I.phases ha).exists.choose
  forwardArc (4*K (√I.m)) p.1 p.2

theorem arc_mem (ha : I.Admissible) : arc I ha∈Ioo 0 (4*K (√I.m)) := by
  obtain ⟨hl,hr,ne,_⟩ := (I.phases ha).exists.choose_spec
  exact forwardArc_range hl hr ne.symm

/-- At a hit, both the scalar level and the trial arc are recovered from the actual flight. -/
theorem hit_clock (ha : I.Admissible) (heading : I.θ≠0) (bound : |I.θ|<π)
    {s : Source} (hit : s.hits I) :
    let n := (core s.k s.modulus_mem.1 s.modulus_mem.2).periodCount s.t
    s.k=√I.m ∧ I.physicalLevel ha=n ∧ s.t/(2*s.k)=2*n*K s.k + arc I ha/2 := by
  rcases s with ⟨k,ψ,t,hk,hψ,ht⟩
  let J := core k hk.1 hk.2
  obtain ⟨hx,hy,hθ,hz,hoff⟩ := hit
  obtain ⟨_,hm,v,hv,ps,pc,vs,vc,clock,_⟩ := I.exhaust hk ht hψ heading hx hy hθ hz hoff
  have eq : √I.m=k := by rw [hm,sqrt_sq hk.1.le]
  subst k
  let n := J.periodCount t
  have src : ∃! r : Source, r.hits I ∧
      (core r.k r.modulus_mem.1 r.modulus_mem.2).periodCount r.t=n := by
    refine ⟨⟨_,ψ,t,hk,hψ,ht⟩,⟨⟨hx,hy,hθ,hz,hoff⟩,rfl⟩,?_⟩
    exact fun r h => I.unique_source heading h.1 ⟨hx,hy,hθ,hz,hoff⟩
  have ne : ψ≠v := by
    rintro rfl
    have H := (I.data_spec ha.1).1
    rw [←pc,←vc,sub_self] at H
    exact div_ne_zero ha.1 I.h_pos.ne' H.symm
  have phases := (I.phases ha).unique
    (show (ψ,v).1∈Ico 0 (4*K (√I.m)) ∧ _ from ⟨hψ,hv,ne,ps,pc,vs,vc⟩)
    (I.phases ha).exists.choose_spec
  refine ⟨rfl,(level_source I ha n heading bound).mpr src,?_⟩
  change t/(2*√I.m)=2*(n:ℝ)*K (√I.m)+arc I ha/2
  unfold arc; rw [←phases]
  change t=√I.m*forwardArc (4*K (√I.m)) ψ v+n*(4*(√I.m*K (√I.m))) at clock
  rw [clock]; field_simp [hk.1.ne']; ring

/-- The two open half-cells of an integer plus a remainder in (0,1). -/
theorem half_cells {f : ℝ} (hf : f∈Ioo (0:ℝ) 1) (N j : ℕ) :
    ((N:ℝ)+f ∈ Ioo (j+1/2:ℝ) (j+1) ↔ N=j ∧ 1/2<f) ∧
    ((N:ℝ)+f ∈ Ioo (j:ℝ) (j+1/2) ↔ N=j ∧ f<1/2) := by
  have idx (lo : (j:ℝ)<N+f) (hi : (N:ℝ)+f<j+1) : N=j := by
    apply le_antisymm
    · by_contra! h
      have b : (j:ℝ)+1≤N := by exact_mod_cast h
      linarith [hf.1]
    · by_contra! h
      have b : (N:ℝ)+1≤j := by exact_mod_cast h
      linarith [hf.2]
  constructor
  · constructor
    · rintro ⟨l,u⟩
      obtain rfl := idx (by linarith) u
      exact ⟨rfl,by linarith⟩
    · rintro ⟨rfl,h⟩; exact ⟨by linarith,by linarith [hf.2]⟩
  · constructor
    · rintro ⟨l,u⟩
      obtain rfl := idx l (by linarith)
      exact ⟨rfl,by linarith⟩
    · rintro ⟨rfl,h⟩; exact ⟨by linarith [hf.1],by linarith⟩

theorem bracket_levels (ha : I.Admissible) (heading : I.θ≠0) (bound : |I.θ|<π)
    {s : Source} (hit : s.hits I) (j : ℕ) :
    let p := s.t/(2*s.k)
    let L := K s.k
    (p∈Ioo ((2*j+1)*L) ((2*j+2)*L) ↔ I.physicalLevel ha=j ∧ 2*L<arc I ha) ∧
    (p∈Ioo (2*j*L) ((2*j+1)*L) ↔ I.physicalLevel ha=j ∧ arc I ha<2*L) := by
  intro p L
  let n := (core s.k s.modulus_mem.1 s.modulus_mem.2).periodCount s.t
  obtain ⟨km,lev,clock⟩ := hit_clock I ha heading bound hit
  have pos : 0<L := K_pos _ s.modulus_mem.1 s.modulus_mem.2
  have δ := arc_mem I ha
  rw [←km] at δ
  have frac : arc I ha/(4*L)∈Ioo (0:ℝ) 1 := ⟨div_pos δ.1 (by positivity),
    (div_lt_one (by positivity)).mpr δ.2⟩
  have H := half_cells frac n j
  have clock' : p/(2*L)=n+arc I ha/(4*L) := by
    change p=2*(n:ℝ)*L+arc I ha/2 at clock
    rw [clock];field_simp [pos.ne'];ring
  have scale (l u : ℝ) : p∈Ioo (l*(2*L)) (u*(2*L)) ↔ p/(2*L)∈Ioo l u :=
    and_congr (lt_div_iff₀ (by positivity)).symm (div_lt_iff₀ (by positivity)).symm
  have left := scale (j+1/2) (j+1)
  have right := scale j (j+1/2)
  rw [clock',H.1] at left
  rw [clock',H.2] at right
  change I.physicalLevel ha=(n:ℝ) at lev
  rw [lev,Nat.cast_inj]
  rw [lt_div_iff₀ (show 0<4*L by positivity)] at left
  rw [div_lt_iff₀ (show 0<4*L by positivity)] at right
  constructor
  · convert left using 2 <;> ring_nf
  · convert right using 2 <;> ring_nf

/-- Positive superlevels, expressed under the manuscript's strict principal-heading hypotheses. -/
theorem sheet_component_superlevel {z ℓ : ℝ} (pos : 0<ℓ) (head : 0 < |I.θ|) (bound : |I.θ|<π)
    (seam : I.x*cos (I.θ/2)+I.y*sin (I.θ/2)≠0) (hz : z∈I.slopeDomain) :
    IsCompact {u ∈ connectedComponentIn I.slopeDomain z | ℓ≤I.slopeLevel u} := by
  apply I.physical_component_compact pos bound _ seam hz
  rcases lt_or_gt_of_ne (abs_pos.mp head) with neg|pos'
  · exact (sin_neg_of_neg_of_neg_pi_lt neg (abs_lt.mp bound).1).ne
  · exact (sin_pos_of_pos_of_lt_pi pos' (abs_lt.mp bound).2).ne'

theorem compact_angle_superlevel {z ℓ : ℝ} (pos : 0<ℓ) (head : 0 < |I.θ|) (bound : |I.θ|<π)
    (seam : I.x*cos (I.θ/2)+I.y*sin (I.θ/2)≠0) (hz : z∈I.slopeDomain) :
    IsCompact {a ∈ arctan '' connectedComponentIn I.slopeDomain z | ℓ≤I.slopeLevel (tan a)} := by
  have C := (sheet_component_superlevel I pos head bound seam hz).image continuous_arctan
  convert C using 1
  ext a
  constructor
  · rintro ⟨⟨u,hu,rfl⟩,lev⟩
    exact ⟨u,⟨hu,by simpa using lev⟩,rfl⟩
  · rintro ⟨u,⟨hu,lev⟩,rfl⟩
    exact ⟨⟨u,hu,rfl⟩,by simpa using lev⟩

theorem attained_maximum {z ℓ : ℝ} (pos : 0<ℓ) (head : 0 < |I.θ|) (bound : |I.θ|<π)
    (seam : I.x*cos (I.θ/2)+I.y*sin (I.θ/2)≠0) (hz : z∈I.slopeDomain)
    (nonempty : ∃ u∈connectedComponentIn I.slopeDomain z, ℓ≤I.slopeLevel u) :
    ∃ c∈connectedComponentIn I.slopeDomain z, ℓ≤I.slopeLevel c ∧
      IsMaxOn I.slopeLevel (connectedComponentIn I.slopeDomain z) c ∧ deriv I.slopeLevel c=0 := by
  let S := {u ∈ connectedComponentIn I.slopeDomain z | ℓ≤I.slopeLevel u}
  have sub : S ⊆ I.slopeDomain := fun u hu => connectedComponentIn_subset _ _ hu.1
  have cont := I.continuous_slopeLevel.mono sub
  obtain ⟨c,hc,M⟩ := (sheet_component_superlevel I pos head bound seam hz).exists_isMaxOn
    (show S.Nonempty from nonempty) cont
  have top : IsMaxOn I.slopeLevel (connectedComponentIn I.slopeDomain z) c := by
    intro u hu
    by_cases h : ℓ≤I.slopeLevel u
    · exact M ⟨hu,h⟩
    · exact (le_of_not_ge h).trans hc.2
  exact ⟨c,hc.1,hc.2,top,(top.isLocalMax (I.slopeDomain_open.connectedComponentIn.mem_nhds hc.1)).deriv_eq_zero⟩

/-- An above-level point lies strictly between two distinct solutions of the level equation.
No uniqueness-of-maximum or numerical box hypothesis enters this lower bound. -/
theorem two_boundary_roots {z ℓ x : ℝ} (pos : 0<ℓ) (head : 0 < |I.θ|) (bound : |I.θ|<π)
    (seam : I.x*cos (I.θ/2)+I.y*sin (I.θ/2)≠0) (hz : z∈I.slopeDomain)
    (hx : x∈connectedComponentIn I.slopeDomain z) (above : ℓ<I.slopeLevel x) :
    ∃ l∈connectedComponentIn I.slopeDomain z, ∃ r∈connectedComponentIn I.slopeDomain z,
      l<x ∧ x<r ∧ I.slopeLevel l=ℓ ∧ I.slopeLevel r=ℓ := by
  let D := connectedComponentIn I.slopeDomain z
  let S := {u∈D | ℓ≤I.slopeLevel u}
  have Dopen : IsOpen D := I.slopeDomain_open.connectedComponentIn
  have C : IsCompact S := sheet_component_superlevel I pos head bound seam hz
  have xs : x∈S := ⟨hx,above.le⟩
  have around {a : ℝ} (ha : a∈D) (lev : ℓ<I.slopeLevel a) : S∈nhds a := by
    have dm := connectedComponentIn_subset _ _ ha
    have ca := (I.continuous_slopeLevel a dm).continuousAt (I.slopeDomain_open.mem_nhds dm)
    filter_upwards [Dopen.mem_nhds ha,ca.eventually (lt_mem_nhds lev)] with u h₁ h₂ using ⟨h₁,h₂.le⟩
  obtain ⟨l,hl,minimal⟩ := C.exists_isMinOn (show S.Nonempty from ⟨x,xs⟩) (f := id) continuous_id.continuousOn
  obtain ⟨r,hr,maximal⟩ := C.exists_isMaxOn (show S.Nonempty from ⟨x,xs⟩) (f := id) continuous_id.continuousOn
  have low : I.slopeLevel l=ℓ := by
    apply le_antisymm _ hl.2
    by_contra! h
    have nb : ∀ᶠ u in 𝓝[<] l, u∈S := nhdsWithin_le_nhds (around hl.1 h)
    obtain ⟨u,hu,lt⟩ := (nb.and self_mem_nhdsWithin : ∀ᶠ u in 𝓝[<] l, u∈S ∧ u<l).exists
    exact lt.not_ge (minimal hu)
  have high : I.slopeLevel r=ℓ := by
    apply le_antisymm _ hr.2
    by_contra! h
    have nb : ∀ᶠ u in 𝓝[>] r, u∈S := nhdsWithin_le_nhds (around hr.1 h)
    obtain ⟨u,hu,lt⟩ := (nb.and self_mem_nhdsWithin : ∀ᶠ u in 𝓝[>] r, u∈S ∧ r<u).exists
    exact lt.not_ge (maximal hu)
  refine ⟨l,hl.1,r,hr.1,lt_of_le_of_ne (minimal xs) ?_,lt_of_le_of_ne (maximal xs) ?_,low,high⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

theorem two_rotating_sources {z x : ℝ} {n : ℕ} (hn : 0<n) (head : 0 < |I.θ|) (bound : |I.θ|<π)
    (seam : I.x*cos (I.θ/2)+I.y*sin (I.θ/2)≠0) (hz : z∈I.slopeDomain)
    (hx : x∈connectedComponentIn I.slopeDomain z) (above : (n:ℝ)<I.slopeLevel x) :
    ∃ l r : ℝ, l<x ∧ x<r ∧ ∃ s t : Source, s≠t ∧
      s.hits {I with z:=l} ∧ t.hits {I with z:=r} ∧
      (core s.k s.modulus_mem.1 s.modulus_mem.2).periodCount s.t=n ∧
      (core t.k t.modulus_mem.1 t.modulus_mem.2).periodCount t.t=n := by
  obtain ⟨l,hl,r,hr,lx,xr,low,high⟩ := two_boundary_roots I (by exact_mod_cast hn) head bound seam hz hx above
  have source {v : ℝ} (hv : v∈connectedComponentIn I.slopeDomain z) (eq : I.slopeLevel v=n) :
      ∃ s : Source, s.hits {I with z:=v} ∧ (core s.k s.modulus_mem.1 s.modulus_mem.2).periodCount s.t=n := by
    have adm : ({I with z:=v}).Admissible := connectedComponentIn_subset I.slopeDomain z hv
    have lev : ({I with z:=v}).physicalLevel adm=(n:ℝ) := by simpa [slopeLevel,adm] using eq
    exact ((level_source _ adm n (abs_pos.mp head) bound).mp lev).exists
  obtain ⟨s,hs,ns⟩ := source hl low
  obtain ⟨t,ht,nt⟩ := source hr high
  refine ⟨l,r,lx,xr,s,t,?_,hs,ht,ns,nt⟩
  rintro rfl
  exact (lx.trans xr).ne (hs.2.2.2.1.trans ht.2.2.2.1.symm)

end SE2Inverse.Trial.Sheet
