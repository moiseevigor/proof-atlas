import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
namespace JacobiConcrete.HalfTurn
open Set Filter
open scoped Topology ContDiff

/-- For a symmetric two-dimensional Hessian, its two leading principal
minors alone imply positivity in every nonzero direction. -/
theorem threshold_hessian_positive (H : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) →L[ℝ] ℝ)
    (sym : H (0,1) (1,0) = H (1,0) (0,1))
    (first : 0 < H (1,0) (1,0))
    (det : 0 < H (1,0) (1,0)*H (0,1) (0,1)-(H (1,0) (0,1))^2)
    {v : ℝ×ℝ} (ne : v ≠ 0) : 0 < H v v := by
  let a := H (1,0) (1,0)
  let b := H (1,0) (0,1)
  let c := H (0,1) (0,1)
  have split : v = v.1 • ((1,0):ℝ×ℝ) + v.2 • ((0,1):ℝ×ℝ) := by ext <;> simp
  have form : H v v = a*v.1^2+2*b*v.1*v.2+c*v.2^2 := by
    conv_lhs => rw [split]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,sym]
    dsimp [a,b,c]; ring
  change 0<a at first
  change 0<a*c-b^2 at det
  rw [form]
  apply pos_of_mul_pos_right (a:=a) _ first.le
  by_cases zero : v.2=0
  · have nz : v.1 ≠ 0 := by intro h; exact ne (Prod.ext h zero)
    rw [zero]; nlinarith [mul_pos (sq_pos_of_pos first) (sq_pos_of_ne_zero nz)]
  · nlinarith [mul_pos det (sq_pos_of_ne_zero zero),sq_nonneg (a*v.1+b*v.2)]

/-- Restrict to the chord between two minima. Positivity of its second
derivative gives strict convexity on the chord, contradicting equal minima. -/
theorem threshold_hessian_minimum_unique {F : ℝ×ℝ → ℝ} {S : Set (ℝ×ℝ)}
    (conv : Convex ℝ S) (sm : ∀ p ∈ S, ContDiffAt ℝ 2 F p)
    (bounds : ∀ p ∈ S, let H := fderiv ℝ (fderiv ℝ F) p
      0 < H (1,0) (1,0) ∧ 0 < H (1,0) (1,0)*H (0,1) (0,1)-(H (1,0) (0,1))^2)
    {x y : ℝ×ℝ} (hx : x∈S) (hy : y∈S) (mx : IsMinOn F S x) (my : IsMinOn F S y) : x=y := by
  by_contra ne
  let v := y-x
  have nz : v≠0 := sub_ne_zero.mpr (Ne.symm ne)
  let p := fun t : ℝ => x+t • v
  have p0 : p 0=x := by simp [p]
  have p1 : p 1=y := by simp [p,v]
  have dp (t : ℝ) : HasDerivAt p v t := by
    simpa [p] using ((hasDerivAt_id' t).smul_const v).const_add x
  have mem {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : p t∈S := by
    have eq : p t=(1-t) • x+t • y := by dsimp [p,v]; module
    rw [eq]; exact conv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let f := fun t => F (p t)
  have strict : StrictConvexOn ℝ (Icc (0:ℝ) 1) f := by
    apply strictConvexOn_of_deriv2_pos (convex_Icc ..)
    · intro t ht; exact ((sm _ (mem ht)).continuousAt.comp (dp t).continuousAt).continuousWithinAt
    · intro t ht
      have s := sm _ (mem (interior_subset ht))
      have near : deriv f =ᶠ[𝓝 t] fun u => fderiv ℝ F (p u) v := by
        filter_upwards [(dp t).continuousAt (s.eventually (by decide))] with u hu
        change ContDiffAt ℝ 2 F (p u) at hu
        exact ((hu.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt u (dp u)).deriv
      have d := (s.fderiv_right (m:=1) (by norm_num)).differentiableAt (by decide)
      have curve := (d.hasFDerivAt.comp_hasDerivAt t (dp t)).clm_apply (hasDerivAt_const t v)
      change 0 < deriv (deriv f) t
      rw [near.deriv_eq]
      change 0 < deriv (fun u => fderiv ℝ F (p u) v) t
      rw [show deriv (fun u => fderiv ℝ F (p u) v) t = _ from curve.deriv]
      have h := bounds _ (mem (interior_subset ht))
      simpa only [map_zero,add_zero] using threshold_hessian_positive _ (s.isSymmSndFDerivAt (by norm_num) _ _) h.1 h.2 nz
  have m0 : IsMinOn f (Icc 0 1) 0 := by
    intro t ht; change F (p 0) ≤ F (p t); rw [p0]; exact mx (mem ht)
  have m1 : IsMinOn f (Icc 0 1) 1 := by
    intro t ht; change F (p 1) ≤ F (p t); rw [p1]; exact my (mem ht)
  exact zero_ne_one (strict.eq_of_isMinOn m0 m1 (by constructor <;> norm_num) (by constructor <;> norm_num))
end JacobiConcrete.HalfTurn
