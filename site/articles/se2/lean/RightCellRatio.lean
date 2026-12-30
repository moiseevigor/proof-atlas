import SE2Conjugate.RightCellDrift
import SE2Conjugate.CriticalModulus
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

noncomputable section
namespace JacobiConcrete.RightCell
open Set

def residual (J : JacobiCore) (p : ℝ) :=
  J.k^2*p-(2-J.k^2)*(p-J.eps p)

private theorem residual_rate (J : JacobiCore) (p : ℝ) :
    HasDerivAt (residual J) (J.k^2-(2-J.k^2)*(J.k^2*J.s2 p)) p := by
  apply (((hasDerivAt_id' p).const_mul (J.k^2)).sub
    ((J.toJacobiData.hasDerivAt_q p).const_mul (2-J.k^2))).congr_deriv
  change J.k^2*1-(2-J.k^2)*(J.k^2*J.s p^2) = _
  rw [mul_one];rfl

private theorem residual_concave (J : JacobiCore) :
    ConcaveOn ℝ (Icc 0 J.K) (residual J) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (fun p _ => (residual_rate J p).continuousAt.continuousWithinAt)
    (fun p _ => (residual_rate J p).differentiableAt.differentiableWithinAt)
  intro x hx y hy le
  rw [(residual_rate J x).deriv,(residual_rate J y).deriv]
  have h := J.s2_strictMonoOn.monotoneOn (interior_subset hx) (interior_subset hy) le
  have two : 0≤2-J.k^2 := by nlinarith [J.k_pos,J.k_lt_one]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg _)) two) _

private theorem cell_shift (J : JacobiCore) (n : ℕ) (u : ℝ) :
    J.eps (2*(n:ℝ)*J.K+u)=2*(n:ℝ)*J.E+J.eps u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*((n+1:ℕ):ℝ)*J.K+u=(2*(n:ℝ)*J.K+u)+2*J.K by push_cast; ring,J.eps_shift,ih]
    push_cast;ring

/-- On every right half-cell after the first period, the residual is
strictly positive all the way to both ends of the half-cell. -/
theorem cell_residual_positive {k : ℝ} (hk : 0<k) (hk1 : k<1) (n : ℕ) (hn : 0<n)
    (u : ℝ) (hu : u ∈ Icc 0 (K k)) :
    let J := core k hk hk1
    0<residual J (2*(n:ℝ)*J.K+u) := by
  intro J
  have D : 0<(2-J.k^2)*J.E-2*(1-J.k^2)*J.K := by
    change 0<(2-k^2)*(full k hk hk1).E-2*(1-k^2)*K k
    rw [full_E]; exact drift_positive hk hk1
  have end0 : residual J 0=0 := by simp [residual,J.eps0]
  have endK : 0<residual J J.K := by unfold residual; change 0< J.k^2*J.K-(2-J.k^2)*(J.K-J.E); linarith
  have low := (residual_concave J).min_le_of_mem_Icc (left_mem_Icc.mpr J.K_pos.le)
    (right_mem_Icc.mpr J.K_pos.le) (show u ∈ Icc 0 J.K from hu)
  rw [end0,min_eq_left endK.le] at low
  have eq : residual J (2*(n:ℝ)*J.K+u) =
      2*(n:ℝ)*((2-J.k^2)*J.E-2*(1-J.k^2)*J.K)+residual J u := by
    unfold residual; rw [cell_shift];ring
  rw [eq]
  have pos : 0<(n:ℝ) := by exact_mod_cast hn
  positivity

/-- Strictly inside the half-cell, the original Jacobi variables satisfy
both the ratio bound t<1/2 and the epsilon bound used for the face margin. -/
theorem physical_cell_bounds {k : ℝ} (hk : 0<k) (hk1 : k<1) (n : ℕ) (hn : 0<n)
    (u : ℝ) (hu : u ∈ Ioo 0 (K k)) :
    let J := core k hk hk1
    let p := 2*(n:ℝ)*J.K+u
    let e := J.eps p
    2<e ∧ (1-k^2)*(p-e)/(k^2*e)<1/2 := by
  intro J p e
  have E : 1≤J.E := by
    change 1≤(full k hk hk1).E
    rw [full_E]; exact completeSecond_ge_one ⟨hk,hk1⟩
  have offset := J.eps_strictMono hu.1
  rw [J.eps0] at offset
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn
  have ep : 2<e := by
    dsimp [e,p]
    rw [cell_shift]
    nlinarith [mul_nonneg (sub_nonneg.mpr n1) (zero_le_one.trans E)]
  refine ⟨ep,?_⟩
  have pos := cell_residual_positive hk hk1 n hn u ⟨hu.1.le,hu.2.le⟩
  change 0<k^2*p-(2-k^2)*(p-e) at pos
  apply (div_lt_iff₀ (mul_pos (sq_pos_of_pos hk) (by linarith : 0<e))).mpr
  linarith

end JacobiConcrete.RightCell
