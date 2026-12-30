import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

noncomputable section
namespace RotatingLevel
open Real Filter
open scoped Topology

abbrev Plane := ℝ × ℝ
def along (a b t : ℝ) := a * cos (t/2) + b * sin (t/2)
def across (a b t : ℝ) := b * cos (t/2) - a * sin (t/2)
def point (v a b t : ℝ) : Plane := (v + t/2, across a b t)
def U (f : Plane → ℝ) (p : Plane) := fderiv ℝ f p ((1/2,0) : Plane)
def W (f : Plane → ℝ) (p : Plane) := fderiv ℝ f p ((0,-1/2) : Plane)

private theorem rates (a b t : ℝ) :
    HasDerivAt (along a b) (across a b t / 2) t ∧
    HasDerivAt (across a b) (-along a b t / 2) t := by
  have ht := (hasDerivAt_id t).div_const 2
  have c := ht.cos
  have s := ht.sin
  constructor
  · apply ((c.const_mul a).add (s.const_mul b)).congr_deriv
    simp [across, id_eq]; ring
  · apply ((c.const_mul b).sub (s.const_mul a)).congr_deriv
    simp [along, id_eq]; ring

private theorem rate (f : Plane → ℝ) (v a b t : ℝ)
    (df : DifferentiableAt ℝ f (point v a b t)) :
    HasDerivAt (fun h => f (point v a b h))
      (U f (point v a b t) + along a b t * W f (point v a b t)) t := by
  have p : HasDerivAt (point v a b) (1/2,-along a b t/2) t := (((hasDerivAt_id t).div_const 2).const_add v).prodMk (rates a b t).2
  apply (df.hasFDerivAt.comp_hasDerivAt t p).congr_deriv
  have vel : ((1:ℝ)/2,-along a b t/2) =
      ((1/2,0) : Plane) + along a b t • ((0,-1/2) : Plane) := by
    ext <;> simp
    ring
  simp only [vel,map_add,map_smul,smul_eq_mul,U,W,point]

def constantRate (f g : Plane → ℝ) (p : Plane) := p.2/2 * f p + U g p
def linearRate (f g : Plane → ℝ) (p : Plane) := U f p + W g p

private theorem first (f g : Plane → ℝ) (v a b t : ℝ)
    (df : DifferentiableAt ℝ f (point v a b t)) (dg : DifferentiableAt ℝ g (point v a b t)) :
    let p := point v a b t
    let A := along a b t
    HasDerivAt (fun h => along a b h * f (point v a b h) + g (point v a b h))
      (constantRate f g p + A * linearRate f g p + A^2 * W f p) t := by
  apply (((rates a b t).1.mul (rate f v a b t df)).add (rate g v a b t dg)).congr_deriv
  simp only [constantRate,linearRate,point]; ring

/-- Two angle derivatives of a smooth level affine in longitudinal displacement
have degree at most three in the initial displacement. The four coefficients
are independent of this displacement. -/
theorem curvature_cubic (f g : Plane → ℝ) (v b : ℝ)
    (hf : ContDiffAt ℝ 2 f (v,b)) (hg : ContDiffAt ℝ 2 g (v,b)) :
    ∃ c₀ c₁ c₂ c₃ : ℝ, ∀ a : ℝ,
      deriv (deriv (fun h => along a b h*f (point v a b h)+g (point v a b h))) 0 =
        c₀+c₁*a+c₂*a^2+c₃*a^3 := by
  let C := constantRate f g
  let L := linearRate f g
  let Q := W f
  let p : Plane := (v,b)
  refine ⟨U C p+b/2*L p, W C p+U L p+b*Q p, W L p+U Q p, W Q p, ?_⟩
  intro a
  have center : point v a b 0=p := by simp [point,across,p]
  have cont : ContinuousAt (point v a b) 0 := by unfold point across; fun_prop
  have near (F : Plane → ℝ) (hF : ContDiffAt ℝ 2 F p) :
      ∀ᶠ h in 𝓝 (0:ℝ), DifferentiableAt ℝ F (point v a b h) := by
    apply (cont.tendsto.eventually _)
    rw [center]
    exact (hF.eventually (by decide)).mono fun _ r => r.differentiableAt (by decide)
  have eqn : deriv (fun h => along a b h*f (point v a b h)+g (point v a b h)) =ᶠ[𝓝 0]
      fun h => C (point v a b h)+along a b h*L (point v a b h)+along a b h^2*Q (point v a b h) := by
    filter_upwards [near f hf, near g hg] with h df dg
    exact (first f g v a b h df dg).deriv
  have smooth (F : Plane → ℝ) (hF : ContDiffAt ℝ 2 F p) (e : Plane) :
      ContDiffAt ℝ 1 (fun x => fderiv ℝ F x e) p :=
    (hF.fderiv_right (by decide : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiffAt_const
  have db : DifferentiableAt ℝ (fun x : Plane => x.2 / 2) p := by fun_prop
  have dC : DifferentiableAt ℝ C p := by
    exact ((db.mul (hf.differentiableAt (by decide))).add
      ((smooth g hg _).differentiableAt (by decide)))
  have dL : DifferentiableAt ℝ L p :=
    ((smooth f hf _).add (smooth g hg _)).differentiableAt (by decide)
  have dQ : DifferentiableAt ℝ Q p := (smooth f hf _).differentiableAt (by decide)
  have A := (rates a b 0).1
  rw [eqn.deriv_eq]
  apply Eq.trans (((rate C v a b 0 (center ▸ dC)).add
    (A.mul (rate L v a b 0 (center ▸ dL))) |>.add
    ((A.pow 2).mul (rate Q v a b 0 (center ▸ dQ)))).deriv)
  simp [center, along, across]; ring

/-- The angular rescaling in the double-flip chart preserves the degree bound
at every nonzero scale, before imposing any critical equation. -/
theorem scaled_curvature_cubic (f g : Plane → ℝ) (v b : ℝ)
    (hf : ContDiffAt ℝ 2 f (v,b)) (hg : ContDiffAt ℝ 2 g (v,b))
    {t : ℝ} (ht : t ≠ 0) :
    ∃ c₀ c₁ c₂ c₃ : ℝ, ∀ a : ℝ,
      t^3 * deriv (deriv (fun h => along (a/t) b h*f (point v (a/t) b h)
        + g (point v (a/t) b h))) 0 = c₀+c₁*a+c₂*a^2+c₃*a^3 := by
  obtain ⟨d₀,d₁,d₂,d₃,H⟩ := curvature_cubic f g v b hf hg
  refine ⟨t^3*d₀,t^2*d₁,t*d₂,d₃,?_⟩
  intro a
  rw [H]
  field_simp [ht]

end RotatingLevel
