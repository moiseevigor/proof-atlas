import SE2Conjugate.LevelIntegralRates

noncomputable section
namespace DoubleFlip
open Real Set JacobiConcrete SE2Inverse.Trial.Chart

def ellipticArc (m l r : ℝ) := shortPrimitive m r-shortPrimitive m l

theorem elliptic_arc_center {k : ℝ} (hk : 0<k) :
    ellipticArc (k^2) (-π/2) (π/2)=Floquet.length k/2 := by
  have odd (f : ℝ → ℝ) (even : ∀ x, f (-x)=f x) :
      (∫ x in (0:ℝ)..-(π/2), f x)= -(∫ x in (0:ℝ)..π/2, f x) := by
    rw [←intervalIntegral.integral_symm]
    simpa [even] using (intervalIntegral.integral_comp_neg (f:=f) (a:=π/2) (b:=(0:ℝ))).symm
  have nf : firstIntegral k (-(π/2))= -K k := odd _ (by intro x;simp [weight,speed])
  have ne : secondIntegral k (-(π/2))= -Floquet.E k := odd _ (by intro x;simp [speed])
  unfold ellipticArc shortPrimitive Floquet.length
  rw [sqrt_sq hk.le,neg_div,nf,ne]
  change K k-Floquet.E k-(-K k- -Floquet.E k)=_
  ring

/-- At the two vertical endpoints the elliptic arc responds only to the
difference of their velocities when the modulus is stationary. -/
theorem elliptic_arc_rate {k L R : ℝ} {m l r : ℝ → ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (m0 : m 0=k^2) (l0 : l 0= -π/2) (r0 : r 0=π/2)
    (dm : HasDerivAt m 0 0) (dl : HasDerivAt l L 0) (dr : HasDerivAt r R 0) :
    HasDerivAt (fun t => ellipticArc (m t) (l t) (r t))
      (k^2*(R-L)/sqrt (1-k^2)) 0 := by
  have hm : m 0 ∈ Ioo (0:ℝ) 1 := by rw [m0];exact ⟨sq_pos_of_pos hk.1,by nlinarith [hk.1,hk.2,mul_pos (sub_pos.mpr hk.2) (by linarith [hk.1] : 0<1+k)]⟩
  apply ((short_primitive_rate hm dm dr).sub (short_primitive_rate hm dm dl)).congr_deriv
  simp [m0,l0,r0,neg_div,speed,sqrt_sq hk.1.le]; ring

end DoubleFlip
