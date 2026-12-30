import SE2Conjugate.SeparatrixProjection
import SE2Conjugate.ZeroSeamFiberSplit

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

/-- A moving separatrix trajectory has strictly nonzero transverse
projection relative to its terminal half-heading. -/
theorem separatrix_flow_transverse {ε σ p T : ℝ} (he : ε^2=1) (hs : σ^2=1) (time : 0<T) :
    let f := separatrixFlow ε σ p
    f T 0*sin (f T 2/2)-f T 1*cos (f T 2/2)≠0 := by
  intro f
  let A := fun t => separatrixAngle (p+t)
  let m := (A 0+A T)/2
  have angles := separatrix_heading_range (p:=p) time
  have delta : A 0-A T∈Ioo (-π) 0 := by simpa [A,separatrixAngle] using angles
  have sn : 0<sin (A T-m) := sin_pos_of_pos_of_lt_pi (by dsimp [m]; linarith [delta.2])
    (by dsimp [m]; linarith [delta.1,pi_pos])
  have cont : Continuous A := by
    exact (continuous_iff_continuousAt.mpr fun x => (separatrix_rates x).2.continuousAt).comp (by fun_prop : Continuous (fun t : ℝ => p+t))
  have positive : 0<∫ t in (0:ℝ)..T, sin (A t-m)^2 := by
    apply intervalIntegral.integral_pos time (((continuous_sin.comp (cont.sub continuous_const)).pow 2).continuousOn)
    · intro t _;exact sq_nonneg _
    · exact ⟨T,⟨time.le,le_rfl⟩,sq_pos_of_pos sn⟩
  have id := separatrix_projection_square (p:=p) (T:=T) he hs
  change cos m*(ε*σ)*(f T 0*sin (f T 2/2)-f T 1*cos (f T 2/2))=_ at id
  intro zero
  rw [zero,mul_zero] at id
  exact positive.ne' id.symm

/-- Upper-boundary initial momenta with nonzero angular momentum give
the explicit separatrix flow, by uniqueness of the Hamiltonian ODE. -/
theorem upper_energy_transverse {a b c T : ℝ} (unit : a^2+b^2=1)
    (boundary : c^2=b^2) (moving : b≠0) (time : 0<T) (f : ℝ → State)
    (hf : ∀ t, HasDerivAt f (hamiltonianField (f t)) t) (init : f 0=![0,0,0,a,b,c]) :
    f T 0*sin (f T 2/2)-f T 1*cos (f T 2/2)≠0 := by
  obtain ⟨ε,σ,p,he,hs,ra,rb,rc⟩ := separatrix_initial_representation unit boundary moving
  have start : f 0=separatrixFlow ε σ p 0 := by
    rw [init]
    simp [separatrixFlow,ra,rb,rc]
  have finish := hamiltonian_unique hf (separatrix_flow_solves he hs p) (b:=T) start ⟨time.le,le_rfl⟩
  rw [finish]
  exact separatrix_flow_transverse he hs time

/-- No physical winding-zero source on the displaced U=0 seam has
upper-boundary energy, including the straight equilibrium. -/
theorem zero_seam_no_upper_energy {V W : ℝ} (vne : V≠0) (wne : W≠0) {v : Fin 4 → ℝ}
    (mem : physicalWindingSource (-2*V/(1+W^2)) (-2*W*V/(1+W^2)) (2*arctan W) 0 v) :
    v 2^2≠v 1^2 := by
  intro eq
  obtain ⟨unit,time,f,hf,init,hx,hy,hθ⟩ := mem
  by_cases moving : v 1=0
  · have hc : v 2=0 := by rw [moving] at eq; nlinarith
    rw [hc] at init
    have head : 2*arctan W≠0 := mul_ne_zero (by norm_num) (by simpa using wne)
    have angle : 2*arctan W∈Ioo (-π) π := ⟨by linarith [neg_pi_div_two_lt_arctan W],by linarith [arctan_lt_pi_div_two W]⟩
    exact equilibrium_excludes_target (a:=v 0) (b:=v 1) (by rw [moving,mul_zero]) time.le
      (Or.inl (div_ne_zero (mul_ne_zero (by norm_num : (-2:ℝ)≠0) vne) (by positivity)))
      angle head 0 f hf init ⟨hx,hy,hθ⟩
  · apply upper_energy_transverse unit eq moving time f hf init
    rw [hx,hy,hθ];simp only [Int.cast_zero,zero_mul,add_zero,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
    have tr := tan_arctan W
    rw [tan_eq_sin_div_cos] at tr
    have sn := (div_eq_iff (cos_arctan_pos W).ne').mp tr
    rw [sn];ring

theorem zero_seam_full_physical_count {V W : ℝ} (vne : V≠0) (wne : W≠0) :
    ∃! v, physicalWindingSource (-2*V/(1+W^2)) (-2*W*V/(1+W^2)) (2*arctan W) 0 v := by
  apply (zero_seam_full_count_iff vne wne).mpr
  rintro ⟨v,hv,eq⟩
  exact zero_seam_no_upper_energy vne wne hv eq

end JacobiConcrete.Winding
