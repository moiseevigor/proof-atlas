import SE2Conjugate.TailResidual
import SE2Conjugate.TailQuadrature
import SE2Conjugate.SeamUpper

noncomputable section
namespace JacobiConcrete.Seam
open Real Set

/-- At modulus one the signed short integral remains elementary on the whole
strict sine interval, including negative arguments and zero. -/
theorem signed_short_at_one {s : ℝ} (hs : |s|<1) :
    shortIntegral s 1=artanh s-s := by
  rcases lt_trichotomy s 0 with h|rfl|h
  · have eq := short_at_one (s := -s) (by linarith) (by linarith [(abs_lt.mp hs).1])
    have H : artanh (-s) = -artanh s := by
      calc
        artanh (-s) = artanh (tanh (-artanh s)) := by rw [tanh_neg,tanh_artanh (abs_lt.mp hs)]
        _ = _ := artanh_tanh _
    rw [short_odd,H] at eq
    linarith
  · simp [shortIntegral]
  · exact short_at_one h (abs_lt.mp hs).2
end JacobiConcrete.Seam

namespace SE2Inverse.Trial
open Real Set Filter JacobiConcrete.Seam
open scoped Topology

/-- Along any admissible physical tail with converging data and fixed signs,
the drift times the level offset has an explicit finite limit. If this
limit is positive the physical level tends to the endpoint from above. -/
theorem physical_tail_asymptotic {X : Type*} {l : Filter X} (T : X → Trial)
    (adm : ∀ x, (T x).Admissible) {A s t u v c : ℝ}
    (angles : |s|<1 ∧ |t|<1)
    (longitudinal : Tendsto (fun x => (T x).A) l (𝓝 A))
    (initial : Tendsto (fun x => (T x).z/(T x).h) l (𝓝 s))
    (terminal : Tendsto (fun x => (T x).D/(T x).h) l (𝓝 t))
    (modulus : Tendsto (fun x => (T x).m) l (𝓝[<] (1:ℝ)))
    (signs : ∀ᶠ x in l, |(T x).θ|<π ∧ (T x).f≠0 ∧ (T x).g≠0 ∧
      cosineSign (T x).f=u ∧ cosineSign (T x).g=v ∧ tailCoefficient (T x).f (T x).g (T x).θ=c) :
    let offset := fun x => (T x).physicalLevel (adm x)+c
    let residue := A+u*(artanh s-s)-v*(artanh t-t)
    Tendsto (fun x => cellDrift (T x).m * offset x) l (𝓝 residue) ∧
      (0<residue → Tendsto (fun x => (T x).physicalLevel (adm x)) l (𝓝[>] (-c))) := by
  intro offset residue
  have limit {w : ℝ} (hw : |w|<1) {f : X → ℝ} (hf : Tendsto f l (𝓝 w)) :
      Tendsto (fun x => shortIntegral (f x) (T x).m) l (𝓝 (artanh w-w)) := by
    have H : w^2<1 := by nlinarith [mul_pos (sub_pos.mpr hw) (by linarith [abs_nonneg w] : 0<1+|w|),sq_abs w]
    rw [←signed_short_at_one hw]
    exact (short_joint_derivative H H).continuousAt.tendsto.comp (modulus.mono_right nhdsWithin_le_nhds |>.prodMk_nhds hf)
  let P := fun x => (T x).A + u*shortIntegral ((T x).z/(T x).h) (T x).m -
    v*shortIntegral ((T x).D/(T x).h) (T x).m
  have num : Tendsto P l (𝓝 residue) :=
    (longitudinal.add (tendsto_const_nhds.mul (limit angles.1 initial))).sub (tendsto_const_nhds.mul (limit angles.2 terminal))
  have eq : ∀ᶠ x in l, offset x=P x/cellDrift (T x).m := by
    filter_upwards [signs] with x hx
    obtain ⟨head,f,g,F,G,C⟩ := hx
    dsimp [offset,P]
    rw [(T x).physical_tail_formula (adm x) head f g,F,G,C]; ring
  have L := drift_upper_limit.comp modulus
  constructor
  · apply num.congr'
    filter_upwards [eq,L.eventually_gt_atTop 0] with x e pos
    change 0<cellDrift (T x).m at pos
    rw [e]; field_simp [pos.ne']
  · intro pos
    apply tendsto_nhdsWithin_iff.mpr
    have zero : Tendsto offset l (𝓝 0) := (num.div_atTop L).congr' (eq.mono fun _ h => h.symm)
    have lev (x) : (T x).physicalLevel (adm x)=offset x-c := by dsimp [offset];ring
    constructor
    · simpa only [←lev,zero_sub] using zero.sub (tendsto_const_nhds (x:=c))
    · filter_upwards [eq,num.eventually (Ioi_mem_nhds pos),L.eventually_gt_atTop 0] with x e np lp
      have positive : 0 < offset x := e.symm ▸ div_pos np lp
      change -c < (T x).physicalLevel (adm x)
      rw [lev]; linarith
end SE2Inverse.Trial
