import SE2Conjugate.DilationCount
import SE2Conjugate.CriticalSignedCounts

noncomputable section
namespace JacobiConcrete.HalfTurn
open Filter Set Real
open scoped Topology

def sourceCountBySign (sources : Set (ℝ×ℝ)) (w label : ℝ) :=
  (0<label → ∃ p q : ℝ×ℝ, offset w p.1 p.2 < offset w q.1 q.2 ∧ sources={p,q}) ∧
  (label<0 → sources=∅)

theorem critical_offset_fiber {U V w ν ε s x : ℝ} (hu : 0<U) (hw : 0<w) (hs : 0<s)
    (hx : x∈Ioo (0:ℝ) 1) (hz : 0<V-ε*(1/s)*x)
    (hm : dilationMu U (V-ε*(1/s)*x) w x∈Ioo (0:ℝ) 1) :
    let S := dilationSources U V w ν ε s
    let off := fun p : ℝ×ℝ => offset w p.1 p.2
    (dilationResidual U V w ν ε (1/s,x)=0 ↔ ∃! p, p∈S ∧ off p=x) ∧
    (∀ p∈S, off p=x → dilationResidual U V w ν ε (1/s,x)=0) := by
  intro S off
  have E := dilation_root_iff_unique_source (ν:=ν) hu hw hs hx hz hm
  have bridge (p : ℝ×ℝ) : p∈S ∧ off p=x ↔
      p.1∈Ioo (0:ℝ) 1 ∧ p.2∈Ioo (0:ℝ) (π/2) ∧ angleRatio w p.1 p.2<1 ∧
        offset w p.1 p.2=x ∧ signedU ε w p.1 p.2 (s*ν)=s*U ∧ signedV ε w p.1 p.2 (s*ν)=s*V := by
    change (_ ∧ _ ∧ _ ∧ _ ∧ _) ∧ _ ↔ _
    tauto
  have equiv := E.trans (existsUnique_congr (fun p => (bridge p).symm))
  refine ⟨equiv,?_⟩
  intro p hp offp
  refine equiv.mpr ⟨p,⟨hp,offp⟩,?_⟩
  have coords (q : ℝ×ℝ) (hq : q∈S) (eqn : off q=x) :
      q.1=sqrt (dilationMu U (V-ε*(1/s)*x) w x) ∧
      q.2=arcsin (sqrt (dilationSigma U (V-ε*(1/s)*x) x)) := by
    obtain ⟨hk,ha,inside,u,v⟩ := hq
    have Q := dilation_source_inverse hu hw hs hk ha inside u v
    dsimp only at Q
    change offset w q.1 q.2=x at eqn
    rw [eqn] at Q
    exact Q hz
  intro q hq
  have P := coords p hp offp
  have Q := coords q hq.1 hq.2
  exact Prod.ext (Q.1.trans P.1.symm) (Q.2.trans P.2.symm)

theorem critical_window_transfer {U V w ν ε s a b label : ℝ} (hu : 0<U) (hw : 0<w) (hs : 0<s)
    (dom : ∀ x∈Icc a b, x∈Ioo (0:ℝ) 1 ∧ 0<V-ε*(1/s)*x ∧
      dilationMu U (V-ε*(1/s)*x) w x∈Ioo (0:ℝ) 1)
    (cover : ∀ p∈dilationSources U V w ν ε s, offset w p.1 p.2∈Icc a b)
    (counts : windowCountBySign (fun x => dilationResidual U V w ν ε (1/s,x)) a b label) :
    sourceCountBySign (dilationSources U V w ν ε s) w label := by
  have fiber (x : ℝ) (hx : x∈Icc a b) := critical_offset_fiber (ν:=ν) hu hw hs
    (dom x hx).1 (dom x hx).2.1 (dom x hx).2.2
  constructor
  · intro win
    obtain ⟨l,hl,r,hr,lr,_,_,all⟩ := counts.1 win
    have L := Ioo_subset_Icc_self hl
    have R := Ioo_subset_Icc_self hr
    obtain ⟨p,⟨hp,op⟩,up⟩ := (fiber l L).1.mp ((all l L).mpr (Or.inl rfl))
    obtain ⟨q,⟨hq,oq⟩,uq⟩ := (fiber r R).1.mp ((all r R).mpr (Or.inr rfl))
    refine ⟨p,q,op.trans_lt (lr.trans_eq oq.symm),?_⟩
    ext j
    constructor
    · intro hj
      have inside := cover j hj
      rcases (all _ inside).mp ((fiber _ inside).2 j hj rfl) with left | right
      · exact Or.inl (up j ⟨hj,left⟩)
      · exact Or.inr (uq j ⟨hj,right⟩)
    · rintro (rfl | eqn)
      · exact hp
      · exact (show j=q from eqn) ▸ hq
  · intro lose
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have inside := cover p hp
    exact (counts.2 lose _ inside).ne ((fiber _ inside).2 p hp rfl)

end JacobiConcrete.HalfTurn
