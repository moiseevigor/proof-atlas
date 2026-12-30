import SE2Conjugate.WindingReconstruction
import SE2Conjugate.OscillatingCellBound

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

/-- An interval of Jacobi time shorter than a half-period advances the
unwrapped amplitude by strictly less than pi, for every midpoint. -/
theorem oscillating_residual_range {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (τ : ℝ)
    {r : ℝ} (hr : |r|<K k) :
    amplitude k hk.1 hk.2 (τ-r)-amplitude k hk.1 hk.2 (τ+r) ∈ Ioo (-π) π := by
  let A := amplitude k hk.1 hk.2
  have shift (x : ℝ) : A (x+2*K k)=A x+π := by simpa [A] using amplitude_half_turns hk x 1
  obtain ⟨left,right⟩ := abs_lt.mp hr
  have inc : StrictMono A := amplitude_strictMono k hk.1 hk.2
  have low := inc (show τ+r < τ-r+2*K k by linarith)
  have high := inc (show τ-r < τ+r+2*K k by linarith)
  change -π<A (τ-r)-A (τ+r) ∧ A (τ-r)-A (τ+r)<π
  rw [shift] at low high
  constructor <;> linarith

/-- A principal heading and an integer lift agree with the actual
amplitude difference precisely for the residual heading and label -σ n. -/
theorem oscillating_winding_iff {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (n : ℕ)
    (τ : ℝ) {r θ : ℝ} (hr : |r|<K k) (hθ : θ∈Ioo (-π) π)
    {σ : ℤ} (sign : σ=1 ∨ σ= -1) (ℓ : ℤ) :
    let A := amplitude k hk.1 hk.2
    let p := 2*(n:ℝ)*K k+r
    (σ:ℝ)*(A (τ-p)-A (τ+p))=θ+(ℓ:ℝ)*(2*π) ↔
      θ=(σ:ℝ)*(A (τ-r)-A (τ+r)) ∧ ℓ= -σ*(n:ℤ) := by
  intro A p
  let residual := (σ:ℝ)*(A (τ-r)-A (τ+r))
  let label := -σ*(n:ℤ)
  have range : residual ∈ Ioo (-π) π := by
    have H := oscillating_residual_range hk τ hr
    change -π<A (τ-r)-A (τ+r) ∧ A (τ-r)-A (τ+r)<π at H
    rcases sign with rfl|rfl <;> constructor <;> norm_num [residual] <;> linarith [H.1,H.2]
  have right : A (τ+p)=A (τ+r)+n*π := by
    rw [show τ+p=(τ+r)+2*n*K k by dsimp [p];ring];exact amplitude_half_turns hk _ n
  have left : A (τ-p)+n*π=A (τ-r) := by
    rw [←amplitude_half_turns hk]; congr 1; dsimp [p];ring
  have split : (σ:ℝ)*(A (τ-p)-A (τ+p))=residual+(label:ℝ)*(2*π) := by
    rw [right];dsimp [residual,label];push_cast;linear_combination (σ:ℝ)*left
  rw [split]
  constructor
  · intro eq
    have same : ℓ=label := by
      rcases lt_trichotomy ℓ label with lt|eq'|gt
      · have step : (ℓ:ℝ)+1≤(label:ℝ) := by exact_mod_cast (show ℓ+1≤label by omega)
        nlinarith only [eq,range.1,hθ.2,mul_le_mul_of_nonneg_right step (show 0≤2*π by positivity)]
      · exact eq'
      · have step : (label:ℝ)+1≤(ℓ:ℝ) := by exact_mod_cast (show label+1≤ℓ by omega)
        nlinarith only [eq,range.2,hθ.1,mul_le_mul_of_nonneg_right step (show 0≤2*π by positivity)]
    rw [same] at eq
    exact ⟨(add_right_cancel eq).symm,same⟩
  · rintro ⟨rfl,rfl⟩;rfl

/-- A nonzero winding fixes both the cell and its sign for every candidate
with the specified unwrapped physical heading. -/
theorem oscillating_winding_cell_unique {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (n : ℕ)
    (ψ T θ : ℝ) (cell : |T/2-2*n*K k|<K k) (principal : θ∈Ioo (-π) π)
    {σ ℓ : ℤ} (sign : σ=1 ∨ σ= -1) (nonzero : ℓ≠0)
    (lift : (σ:ℝ)*(amplitude k hk.1 hk.2 ψ-amplitude k hk.1 hk.2 (ψ+T))=
      θ+(ℓ:ℝ)*(2*π)) : n=ℓ.natAbs ∧ σ= -ℓ.sign := by
  let τ := ψ+T/2
  have order := oscillating_winding_iff hk n τ cell principal sign ℓ
  have label : ℓ= -σ*(n:ℤ) := by
    apply (order.mp ?_).2
    rw [show τ-(2*n*K k+(T/2-2*n*K k))=ψ by dsimp [τ]; ring,
        show τ+(2*n*K k+(T/2-2*n*K k))=ψ+T by dsimp [τ]; ring]
    exact lift
  cases n with
  | zero => simp_all
  | succ n =>
    rcases sign with rfl|rfl <;> subst ℓ <;>
      simp only [neg_neg, neg_one_mul, one_mul, Int.natAbs_neg, Int.natAbs_natCast,
        Int.sign_neg, Int.sign_natCast_of_ne_zero (Nat.succ_ne_zero _), true_and]

/-- The stored oscillating endpoint chart supplies the two spatial
equations of the drift bound, including targets on a coordinate axis. -/
theorem oscillating_chart_modulus_cap (U V : ℝ) :
    ∃ b ∈ Ioo (0:ℝ) 1, HalfTurn.H b = max 2 (sqrt (U^2+4*V^2)) ∧
      ∀ (k : ℝ) (hk : k ∈ Ioo (0:ℝ) 1) (j : ℕ) (p ψ σ W : ℝ),
        let J := core k hk.1 hk.2
        (2*(j:ℝ)+1)*J.K≤p → σ^2=1 → J.c p≠0 →
        oscillatingChart J σ ψ p=(U,V,W) → k≤b := by
  obtain ⟨b,hb,radius,bound⟩ := oscillating_modulus_cap U V
  refine ⟨b,hb,radius,?_⟩
  intro k hk j p ψ σ W J lower sign cn target
  let η := amplitude k hk.1 hk.2 (ψ+p)
  have den := mul_ne_zero J.k_pos.ne' cn
  apply bound k hk j p η σ lower sign cn
  · exact (eq_div_iff den).mp (congrArg Prod.fst target).symm
  · exact (eq_div_iff den).mp (congrArg (fun z : ℝ×ℝ×ℝ => z.2.1) target).symm

end JacobiConcrete.Winding
