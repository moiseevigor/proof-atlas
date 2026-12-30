import SE2Conjugate.BarrierMargin
import SE2Conjugate.RotatingTargetComparison

noncomputable section
set_option Elab.async false
set_option linter.all false
namespace JacobiCore
open Real Set SE2Inverse.Separatrix

theorem physical_rotating_barrier (J : JacobiCore) (σ ψ t : ℝ) (hs : σ^2=1) (ht : 0<t) :
    let T := J.halfAngleTarget σ ψ t
    ∀ hw : T.2≠0, height T.1.2 |T.2| (abs_pos.mpr hw) < |T.1.1| :=
  target_of_barrier_bound height (fun {_ _ _ _ _ _ _} hr hz hh hd hq hD speed unit gap v _ =>
    (barrier_margin hr hz hh hd hq hD speed unit gap v).2) J σ ψ t hs ht

theorem rotating_excludes_separatrix (J : JacobiCore) (σ ψ t : ℝ) (hs : σ^2=1) (ht : 0<t) :
    let T := J.halfAngleTarget σ ψ t
    T.2≠0 → ¬ ∃ x : Source, x.reaches T.1.1 T.1.2 T.2 :=
  fun hw ⟨_,hit⟩ => (J.physical_rotating_barrier σ ψ t hs ht hw).ne (source_on_graph hw hit).symm
end JacobiCore
