import SE2Conjugate.DoubleFlipCompact
import SE2Conjugate.FloquetGeometry

noncomputable section
namespace DoubleFlip
open Set Filter
open scoped Topology
open JacobiConcrete Real

/-- Parameter map from the paper's squared modulus and angular offset to
the three independent coefficients of the limiting polynomials. -/
def coneParameters (p : ℝ×ℝ) : ℝ×ℝ×ℝ :=
  (sqrt (1-p.1),p.2,4*Floquet.E (sqrt p.1)/Floquet.length (sqrt p.1))

/-- A common positive tolerance for all seven coefficient errors on any
compact set of physical (squared modulus, offset) parameters. -/
theorem physical_coefficient_tolerance (P : Set (ℝ×ℝ)) (compact : IsCompact P)
    (dom : ∀ p∈P, p.1∈Ioo (0:ℝ) 1) :
    ∃ ε : ℝ, 0<ε ∧ ∀ p∈P, ∀ e : Fin 7 → ℝ, ‖e‖<ε → ∀ a : ℝ, 0≤a →
      let q := coneParameters p
      coneQuadratic q.1 q.2.1 q.2.2 a 1 e=0 → coneCubic q.1 q.2.1 q.2.2 a 1 e<0 := by
  have data {p : ℝ×ℝ} (hp : p∈P) :
      sqrt p.1∈Ioo (0:ℝ) 1 ∧ 0<Floquet.length (sqrt p.1) := by
    have hm := dom p hp
    have hk : sqrt p.1∈Ioo (0:ℝ) 1 :=
      ⟨sqrt_pos.mpr hm.1,by simpa using sqrt_lt_sqrt hm.1.le hm.2⟩
    have gap : Floquet.E (sqrt p.1)<K (sqrt p.1) := by
      simpa only [full_K,full_E] using (full (sqrt p.1) hk.1 hk.2).E_lt_K
    exact ⟨hk,mul_pos (by norm_num) (sub_pos.mpr gap)⟩
  have cont : ContinuousOn coneParameters P := by
    intro p hp
    obtain ⟨hk,hl⟩ := data hp
    have sc : ContinuousAt (fun z : ℝ×ℝ => sqrt z.1) p := by fun_prop
    have ec : ContinuousAt Floquet.E (sqrt p.1) :=
      (hasDerivAt_completeSecond _ hk.1 hk.2).continuousAt
    have lc := (Floquet.length_derivative hk).1.continuousAt
    apply ContinuousAt.continuousWithinAt
    exact (by fun_prop : ContinuousAt (fun z : ℝ×ℝ => sqrt (1-z.1)) p).prodMk
      (continuousAt_snd.prodMk (((ec.comp (f := fun z : ℝ×ℝ => sqrt z.1) sc).const_mul 4).div (lc.comp (f := fun z : ℝ×ℝ => sqrt z.1) sc) hl.ne'))
  have pos : ∀ q∈coneParameters '' P, 0<q.1 ∧ 0<q.2.2 := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨hk,hl⟩ := data hp
    have ep : 0<Floquet.E (sqrt p.1) := by
      simpa only [full_E] using (full (sqrt p.1) hk.1 hk.2).E_pos
    exact ⟨sqrt_pos.mpr (sub_pos.mpr (dom p hp).2),div_pos (mul_pos (by norm_num) ep) hl⟩
  obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp
    (compact_coefficient_stability _ (compact.image_of_continuousOn cont) pos)
  refine ⟨ε,he,?_⟩
  intro p hp e small a ha
  have mem : e∈Metric.ball 0 ε := by simpa [Metric.mem_ball] using small
  exact ball mem (coneParameters p) ⟨p,hp,rfl⟩ a ha

end DoubleFlip
