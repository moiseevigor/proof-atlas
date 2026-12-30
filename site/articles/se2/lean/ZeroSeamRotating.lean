import SE2Conjugate.RawWindingFiber
import SE2Conjugate.HalfAngleAtlas

namespace JacobiConcrete.Winding
open Real Set

/-- At every positive time the first rectified coordinate of a rotating
Hamiltonian trajectory is nonzero, including zero principal heading. -/
theorem rotating_flow_nonzero_u {a b c T : ℝ} (unit : a^2+b^2=1)
    (rot : b^2<c^2) (time : 0<T) (f : ℝ → State)
    (hf : ∀ t, HasDerivAt f (hamiltonianField (f t)) t) (init : f 0=![0,0,0,a,b,c]) :
    -(f T 1-f T 0*tan (f T 2/2))/2≠0 := by
  obtain ⟨k,hk,σ,ψ,sg,initial⟩ := rotating_initial_representation unit rot
  rw [rotatingState_unique k hk.1 hk.2 σ ψ T sg time.le f hf (init.trans initial.symm)]
  let J := core k hk.1 hk.2
  let p := T/(2*k)
  have hp : 0<p := div_pos time (mul_pos (by norm_num) hk.1)
  have dur : 2*J.k*p=T := by change 2*k*(T/(2*k))=T;field_simp [hk.1.ne']
  have eq := congrArg (fun q : (ℝ×ℝ)×ℝ => q.1.1) (J.half_angle_atlas σ (ψ+p) p)
  dsimp only at eq
  rw [add_sub_cancel_right,dur] at eq
  change (J.halfAngleTarget σ ψ T).1.1≠0
  rw [eq]
  have hs : σ≠0 := by intro z;rw [z] at sg;norm_num at sg
  exact mul_ne_zero hs (div_pos (mul_pos (J.toJacobiFull.toJacobiInit.q_pos hp) (J.d_pos _)) (J.d_pos p)).ne'

/-- Every physical zero-winding source on the seam has energy at most the
separatrix value. The lower equilibrium is excluded for displaced targets. -/
theorem zero_seam_energy_range {V W : ℝ} (vne : V≠0) (wne : W≠0) {v : Fin 4 → ℝ}
    (mem : physicalWindingSource (-2*V/(1+W^2)) (-2*W*V/(1+W^2)) (2*arctan W) 0 v) :
    1+2*(v 2^2-v 1^2)∈Ioc (-1:ℝ) 1 := by
  obtain ⟨unit,time,f,hf,init,hx,hy,hθ⟩ := mem
  have den : 1+W^2≠0 := by positivity
  have upper : v 2^2≤v 1^2 := by
    by_contra! h
    apply rotating_flow_nonzero_u unit h time f hf init
    rw [hx,hy,hθ];simp;field_simp [den];ring
  have low : -1<1+2*(v 2^2-v 1^2) := by
    by_contra! bad
    have hc : v 2=0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 2)]
    have ha : v 0=0 := by nlinarith [sq_nonneg (v 2)]
    have angle : 2*arctan W∈Ioo (-π) π := ⟨by linarith [neg_pi_div_two_lt_arctan W],by linarith [arctan_lt_pi_div_two W]⟩
    have head : 2*arctan W≠0 := mul_ne_zero (by norm_num) (by simpa using wne)
    have xne := div_ne_zero (mul_ne_zero (by norm_num : (-2:ℝ)≠0) vne) den
    rw [hc] at init
    exact equilibrium_excludes_target (a:=v 0) (b:=v 1) (by rw [ha,zero_mul]) time.le
      (Or.inl xne) angle head 0 f hf init ⟨hx,hy,hθ⟩
  exact ⟨low,by linarith⟩

end JacobiConcrete.Winding
