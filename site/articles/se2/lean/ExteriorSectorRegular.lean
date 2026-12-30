import SE2Conjugate.ExteriorSectorCount
import SE2Conjugate.PaperEndpointDet

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set AmplitudeChart

/-- In the exact exterior sector every positive-time rotating endpoint,
for either spatial sign, has trivial differential kernel. -/
theorem exterior_sector_regular (σ : ℝ) (hs : σ^2=1) (y : V3)
    (hk : y 2∈Ioo (0:ℝ) 1) (ht : 0<y 0) :
    let J := core (y 2) hk.1 hk.2
    let T := J.halfAngleTarget σ (y 1) (y 0)
    |T.2|=3/4 → |T.1.1| ≤ |T.1.2|/2 →
    ¬∃ v : V3, v≠0 ∧ fderiv ℝ (paperEndpoint σ) y v=0 := by
  intro J T head sector
  let k := y 2
  let p := y 0/(2*k)
  let τ := y 1+p
  let A := amplitude k hk.1 hk.2 p
  let B := amplitude k hk.1 hk.2 τ
  let G := Umbilic.geometricTarget k A B
  have P : firstIntegral k A=p := integral_amplitude k hk.1 hk.2 p
  have Q : firstIntegral k B=τ := integral_amplitude k hk.1 hk.2 τ
  have arg : τ-p=y 1 := by dsimp [τ];ring
  have time : 2*J.k*p=y 0 := by change 2*k*(y 0/(2*k))=y 0;exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (show k≠0 from hk.1.ne'))
  have Tform : T=J.halfAngleTarget σ (τ-p) (2*J.k*p) := by rw [arg,time]
  have Gform : G=J.halfAngleTarget 1 (τ-p) (2*J.k*p) := by
    dsimp only [G,Umbilic.geometricTarget];rw [dif_pos hk];simp only [P,Q];rfl
  have sabs : |σ|=1 := by rcases sq_eq_one_iff.mp hs with rfl|rfl <;> norm_num
  have he : |G.2|=3/4 := by rw [Tform,J.half_angle_atlas] at head;rw [Gform,J.half_angle_atlas];exact head
  have angle : |G.1.1| ≤ |G.1.2|/2 := by
    rw [Tform,J.half_angle_atlas] at sector
    rw [Gform,J.half_angle_atlas]
    simpa only [abs_mul,sabs,one_mul,abs_one] using sector
  have pos : 0<p := div_pos ht (mul_pos (by norm_num) hk.1)
  have before := (exterior_sector_first_quarter (B:=B) hk (P ▸ pos) he angle).2
  rw [P] at before
  have strict := (full k hk.1 hk.2).J2_pos_before_p0
    (show p∈Ioo (0:ℝ) (full k hk.1 hk.2).p0 from ⟨pos,before.trans (full k hk.1 hk.2).p0_mem.1⟩) τ
  exact fun ker => strict.ne' ((paper_kernel_iff_J2 σ hs y hk.1 hk.2).mp ker)
end JacobiConcrete.HalfTurn
