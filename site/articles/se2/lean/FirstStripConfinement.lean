import SE2Conjugate.FirstStripEscape
import SE2Conjugate.FirstStripCollapse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Circle

noncomputable section
namespace JacobiConcrete
open Set Real

/-- Two continuous target measurements, insensitive to adding a full turn. -/
def stripMeasurements (J : JacobiCore) (σ ψ p : ℝ) : ℝ × ℝ :=
  (J.radius σ ψ (2*J.k*p), ‖((Circle.exp (J.toJacobiFull.endpointTheta ψ (2*J.k*p)) : Circle) : ℂ) - 1‖)

theorem first_strip_confined {ε : ℝ} (he : 0<ε) (M : ℝ) :
    ∃ δ ∈ Ioc (0:ℝ) (1/2), ∀ (k : ℝ) (hk : k∈Ioo (0:ℝ) 1) (σ ψ p : ℝ),
      σ^2=1 → p∈Icc (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1 →
      let v := stripMeasurements (core k hk.1 hk.2) σ ψ p
      ε ≤ max v.1 v.2 → v.1 ≤ M → k ∈ Icc δ (1-δ) := by
  obtain ⟨a,ha,low⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (first_strip_collapses he)
  obtain ⟨b,hb,high⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (first_strip_escapes M)
  change b < 1 at hb
  let δ := min (1/2:ℝ) (min a (1-b))
  have da : δ ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have db : δ ≤ 1-b := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,⟨lt_min (by norm_num) (lt_min ha (by linarith)), min_le_left _ _⟩,?_⟩
  intro k hk σ ψ p hs hp v away cap
  constructor
  · by_contra! h
    obtain ⟨r,t⟩ := low ⟨hk.1,h.trans_le da⟩ hk σ ψ p hs hp
    have angle : v.2 < ε := by
      apply lt_of_le_of_lt _ t
      change ‖((Circle.exp ((full k hk.1 hk.2).endpointTheta ψ (2*k*p)) : Circle) : ℂ)-1‖ ≤ _
      simpa only [Circle.coe_exp,mul_comm Complex.I,Real.norm_eq_abs] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := (full k hk.1 hk.2).endpointTheta ψ (2*k*p)))
    exact (max_lt r angle).not_ge away
  · by_contra! h
    exact (high ⟨by linarith,hk.2⟩ hk σ ψ p hs hp).not_ge cap

/-- Compact measurement sets excluding the identity confine all hitting moduli. -/
theorem first_strip_compact_confined {C : Set (ℝ × ℝ)} (compact : IsCompact C)
    (away : (0,0) ∉ C) :
    ∃ δ ∈ Ioc (0:ℝ) (1/2), ∀ (k : ℝ) (hk : k∈Ioo (0:ℝ) 1) (σ ψ p : ℝ),
      σ^2=1 → p∈Icc (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1 →
      stripMeasurements (core k hk.1 hk.2) σ ψ p ∈ C → k ∈ Icc δ (1-δ) := by
  rcases C.eq_empty_or_nonempty with rfl | ne
  · exact ⟨1/2,⟨by norm_num,le_rfl⟩,by simp⟩
  let size (v : ℝ × ℝ) := max |v.1| |v.2|
  have cont : Continuous size := continuous_fst.abs.max continuous_snd.abs
  obtain ⟨v,hv,small⟩ := compact.exists_isMinOn ne cont.continuousOn
  obtain ⟨w,_,large⟩ := compact.exists_isMaxOn (f := fun z : ℝ × ℝ => z.1) ne continuous_fst.continuousOn
  have pos : 0 < size v := by
    by_contra! h
    obtain ⟨x,y⟩ := max_le_iff.mp h
    exact away ((Prod.ext (abs_nonpos_iff.mp x) (abs_nonpos_iff.mp y) : v=(0,0)) ▸ hv)
  obtain ⟨δ,hδ,conf⟩ := first_strip_confined pos w.1
  refine ⟨δ,hδ,?_⟩
  intro k hk σ ψ p hs hp hit
  apply conf k hk σ ψ p hs hp
  · simpa only [Set.mem_ofPred_eq,size,stripMeasurements,abs_abs,JacobiCore.radius,abs_of_nonneg (norm_nonneg _),abs_of_nonneg (sqrt_nonneg _)] using (small hit : size v ≤ size (stripMeasurements (core k hk.1 hk.2) σ ψ p))
  · exact large hit
/-- Compact sets of planar poses with circle-valued heading that omit the identity. -/
theorem first_strip_compact_pose {C : Set ((ℝ × ℝ) × Circle)} (compact : IsCompact C)
    (away : ((0,0),1) ∉ C) :
    ∃ δ ∈ Ioc (0:ℝ) (1/2), ∀ (k : ℝ) (hk : k∈Ioo (0:ℝ) 1) (σ ψ p : ℝ),
      σ^2=1 → p∈Icc (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1 →
      let F := full k hk.1 hk.2
      let t := 2*k*p
      ((F.endpointX σ ψ t,F.endpointY σ ψ t), Circle.exp (F.endpointTheta ψ t)) ∈ C →
        k ∈ Icc δ (1-δ) := by
  let measure (v : (ℝ × ℝ) × Circle) := (sqrt (v.1.1^2+v.1.2^2), ‖(v.2 : ℂ)-1‖)
  have cont : Continuous measure := by unfold measure; fun_prop
  have nz : (0,0) ∉ measure '' C := by
    rintro ⟨⟨⟨x,y⟩,z⟩,hit,h⟩
    have r := congrArg Prod.fst h
    change sqrt (x^2+y^2)=0 at r
    have sum := (sqrt_eq_zero (by positivity)).mp r
    have w := congrArg Prod.snd h
    change ‖(z:ℂ)-1‖=0 at w
    have ez : z=1 := Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp w))
    have ex : x=0 := by nlinarith [sq_nonneg y,sq_nonneg x]
    have ey : y=0 := by nlinarith [sq_nonneg x,sq_nonneg y]
    exact away (by simpa [ex,ey,ez] using hit)
  obtain ⟨δ,hδ,conf⟩ := first_strip_compact_confined (compact.image cont) nz
  exact ⟨δ,hδ,fun k hk σ ψ p hs hp hit => conf k hk σ ψ p hs hp ⟨_,hit,rfl⟩⟩
end JacobiConcrete
