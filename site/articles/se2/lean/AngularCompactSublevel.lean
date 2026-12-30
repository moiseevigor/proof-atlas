import SE2Conjugate.AngularCompactBox
import SE2Conjugate.AngularSublevelMargin
import SE2Conjugate.AngularSublevelModulus
import SE2Conjugate.AngularQuarterStrip
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology

theorem angular_compact_sublevel {w c : ℝ} (hw : 0<w) (cw : c<w) {n : ℕ} (hn : 0<n) :
    IsCompact {p ∈ angularDomain w | angularSlope n (sqrt p.1) p.2 w≤c} := by
  let b := max c (w/2)
  have bp : 0<b := (half_pos hw).trans_le (le_max_right ..)
  have bw : b<w := max_lt cw (half_lt_self hw)
  obtain ⟨M,hM,H⟩ := angular_sublevel_modulus hw bw
  obtain ⟨δ,pos,P⟩ := angular_sublevel_margin hw bp bw hM.2
  let h := w^2/(1+w^2)
  let I := Icc (h+δ) M
  have inside : I ⊆ Ioo h 1 := fun m hm => ⟨(lt_add_of_pos_right _ pos).trans_le hm.1,hm.2.trans_lt hM.2⟩
  have strip := angular_quarter_strip hn hw isCompact_Icc inside
  obtain ⟨a,right,excl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (nhdsWithin_le_nhds strip)
  apply angular_compact_box n hw hM.2 right pos
  intro p hp sub
  have up := sub.trans (le_max_left c (w/2))
  have cut := H hn p hp up
  obtain ⟨sl,ml⟩ := P hn p hp cut up
  refine ⟨cut,?_,sl⟩
  by_contra! lower
  exact bw.not_ge ((excl (show p.2∈Ioo a (π/2) from ⟨lower,hp.2.2.2⟩) p.1 ⟨ml,cut⟩).le.trans up)

/-- A single trial point below the heading suffices for global interior
attainment because its sublevel is compact. -/
theorem angular_minimum_of_trial {w : ℝ} (hw : 0<w) {n : ℕ} (hn : 0<n)
    {p : ℝ × ℝ} (hp : p∈angularDomain w) (trial : angularSlope n (sqrt p.1) p.2 w<w) :
    ∃ x ∈ angularDomain w, angularSlope n (sqrt x.1) x.2 w<w ∧
      IsMinOn (fun y : ℝ × ℝ => angularSlope n (sqrt y.1) y.2 w) (angularDomain w) x := by
  let f := fun y : ℝ × ℝ => angularSlope n (sqrt y.1) y.2 w
  let sub := {y ∈ angularDomain w | f y≤f p}
  have compact : IsCompact sub := angular_compact_sublevel hw trial hn
  have mem : p∈sub := ⟨hp,le_rfl⟩
  obtain ⟨x,hx,least⟩ := compact.exists_isMinOn ⟨p,mem⟩ ((angular_interior_continuous n hw).mono (fun y hy => hy.1))
  refine ⟨x,hx.1,hx.2.trans_lt trial,?_⟩
  intro y hy
  by_cases onSub : f y≤f p
  · exact least (show y∈sub from ⟨hy,onSub⟩)
  · exact hx.2.trans (le_of_not_ge onSub)
end JacobiConcrete.HalfTurn
