import SE2Conjugate.OscillatingPhysicalCell
import SE2Conjugate.HamiltonianFlow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

private theorem principal_excludes {β θ : ℝ} (b : β∈Ioo (-π) π) (t : θ∈Ioo (-π) π)
    {ℓ : ℤ} (w : ℓ≠0) : β≠θ+(ℓ:ℝ)*(2*π) := by
  rcases lt_or_gt_of_ne w with h|h
  · have m : (ℓ:ℝ)≤ -1 := by exact_mod_cast (show ℓ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right m (show 0≤2*π by positivity),b.1,t.2]
  · have m : (1:ℝ)≤ℓ := by exact_mod_cast (show 1≤ℓ by omega)
    linarith [mul_le_mul_of_nonneg_right m (show 0≤2*π by positivity),b.2,t.1]

/-- Every solution starting in the rotating Jacobi parametrization has
zero heading winding whenever its principal heading is strictly between ±π. -/
theorem rotating_excludes_winding {k ψ σ T θ : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hs : σ^2=1)
    (time : 0≤T) (angle : θ∈Ioo (-π) π) {ℓ : ℤ} (wind : ℓ≠0)
    (f : ℝ → State) (hf : ∀ t, HasDerivAt f (hamiltonianField (f t)) t)
    (init : f 0=rotatingState k hk.1 hk.2 σ ψ 0) : f T 2≠θ+(ℓ:ℝ)*(2*π) := by
  rw [rotatingState_unique k hk.1 hk.2 σ ψ T hs time f hf init]
  apply principal_excludes _ angle wind
  let J := full k hk.1 hk.2
  have bound (u : ℝ) : J.rotationAngle u∈Ioo (-(π/2)) (π/2) :=
    ⟨neg_pi_div_two_lt_arcsin.mpr (J.modulus_sine_mem u).1,arcsin_lt_pi_div_two.mpr (J.modulus_sine_mem u).2⟩
  change J.rotationAngle ψ-J.rotationAngle (J.terminalPhase ψ T)∈Ioo (-π) π
  constructor <;> linarith [(bound ψ).1,(bound ψ).2,(bound (J.terminalPhase ψ T)).1,(bound (J.terminalPhase ψ T)).2]

private def equilibrium (a b t : ℝ) : State := ![a*t,0,b*t,a,b,0]

/-- The equilibrium momenta (a,b,0) with ab=0 produce the pure turn
and the straight line. Uniqueness applies to every solution with these data. -/
theorem equilibrium_endpoints {a b T : ℝ} (ab : a*b=0) (time : 0≤T)
    (f : ℝ → State) (hf : ∀ t, HasDerivAt f (hamiltonianField (f t)) t)
    (init : f 0=![0,0,0,a,b,0]) : f T=![a*T,0,b*T,a,b,0] := by
  have sol (t : ℝ) : HasDerivAt (equilibrium a b) (hamiltonianField (equilibrium a b t)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    rcases mul_eq_zero.mp ab with h|h <;> subst_vars <;> fin_cases i <;>
      simp [equilibrium,hamiltonianField] <;> first | exact hasDerivAt_const .. | simpa using (hasDerivAt_id' t).const_mul a | simpa using (hasDerivAt_id' t).const_mul b
  apply hamiltonian_unique hf sol (a:=0) (b:=T) _ ⟨time,le_rfl⟩
  simpa [equilibrium] using init

/-- At nonzero spatial displacement and strict nonzero principal heading,
neither equilibrium trajectory can reach the target in any winding class. -/
theorem equilibrium_excludes_target {a b T x y θ : ℝ} (ab : a*b=0) (time : 0≤T)
    (space : x≠0 ∨ y≠0) (angle : θ∈Ioo (-π) π) (head : θ≠0) (ℓ : ℤ)
    (f : ℝ → State) (hf : ∀ t, HasDerivAt f (hamiltonianField (f t)) t)
    (init : f 0=![0,0,0,a,b,0]) :
    ¬(f T 0=x ∧ f T 1=y ∧ f T 2=θ+(ℓ:ℝ)*(2*π)) := by
  rw [equilibrium_endpoints ab time f hf init]
  change ¬(a*T=x ∧ 0=y ∧ b*T=θ+(ℓ:ℝ)*(2*π))
  rintro ⟨hx,rfl,hθ⟩
  rcases mul_eq_zero.mp ab with rfl|rfl
  · simp_all
  · rw [zero_mul] at hθ
    by_cases zero : ℓ=0
    · exact head (by simpa [zero] using hθ.symm)
    · exact principal_excludes (show (0:ℝ)∈Ioo (-π) π from ⟨by linarith [pi_pos],pi_pos⟩) angle zero hθ

private def sepAngle (u : ℝ) := arcsin (tanh u)

private theorem sep_rates (u : ℝ) :
    HasDerivAt tanh (1/cosh u^2) u ∧ HasDerivAt sepAngle (1/cosh u) u := by
  have c := (cosh_pos u).ne'
  have id := cosh_sq_sub_sinh_sq u
  have tan : HasDerivAt tanh (1/cosh u^2) u := by
    rw [show tanh=(fun x => sinh x/cosh x) from funext tanh_eq_sinh_div_cosh]
    apply ((hasDerivAt_sinh u).div (hasDerivAt_cosh u) c).congr_deriv
    field_simp [c];nlinarith
  refine ⟨tan,?_⟩
  have sq : sqrt (1-tanh u^2)=1/cosh u := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by nlinarith [neg_one_lt_tanh u,tanh_lt_one u,mul_pos (sub_pos.mpr (tanh_lt_one u)) (show 0<1+tanh u by linarith [neg_one_lt_tanh u])])]
    rw [tanh_eq_sinh_div_cosh];field_simp [c];nlinarith
  apply ((hasDerivAt_arcsin (neg_one_lt_tanh u).ne' (tanh_lt_one u).ne).comp u tan).congr_deriv
  rw [sq];field_simp [c]

private def sepState (ε σ p t : ℝ) : State :=
  let θ := fun s => σ*(sepAngle p-sepAngle (p+s))
  let v := fun s => ε*tanh (p+s)
  ![∫ s in (0:ℝ)..t, v s*cos (θ s), ∫ s in (0:ℝ)..t, v s*sin (θ s),
    θ t,v t,-σ/cosh (p+t),ε*σ/cosh (p+t)]

private theorem sep_solves {ε σ : ℝ} (e : ε^2=1) (h : σ^2=1) (p t : ℝ) :
    HasDerivAt (sepState ε σ p) (hamiltonianField (sepState ε σ p t)) t := by
  let u := p+t
  have c : cosh u≠0 := (cosh_pos _).ne'
  have du := (hasDerivAt_id' t).const_add p
  have tan := (sep_rates u).1.comp t du
  have ang := (sep_rates u).2.comp t du
  have ch := (hasDerivAt_cosh u).comp t du
  have velocity : Continuous (fun s : ℝ => ε*tanh (p+s)) := by
    apply continuous_const.mul;exact (continuous_iff_continuousAt.mpr fun x => (sep_rates x).1.continuousAt).comp (by fun_prop)
  have theta : Continuous (fun s : ℝ => σ*(sepAngle p-sepAngle (p+s))) := by
    apply continuous_const.mul;apply continuous_const.sub
    exact (continuous_iff_continuousAt.mpr fun x => (sep_rates x).2.continuousAt).comp (by fun_prop)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · have C := velocity.mul (continuous_cos.comp theta)
    exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _) C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt
  · have C := velocity.mul (continuous_sin.comp theta)
    exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _) C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt
  · apply ((ang.const_sub (sepAngle p)).const_mul σ).congr_deriv
    change σ*(-(1/cosh u*1))= -σ/cosh u;ring
  · apply (tan.const_mul ε).congr_deriv
    change ε*(1/cosh u^2*1)= -(-σ/cosh u)*(ε*σ/cosh u)
    field_simp [c];linear_combination -ε*h
  · apply ((hasDerivAt_const t (-σ)).div ch c).congr_deriv
    change (0*cosh u-(-σ)*(sinh u*1))/cosh u^2=(ε*tanh u)*(ε*σ/cosh u)
    rw [tanh_eq_sinh_div_cosh];field_simp [c];linear_combination -σ*sinh u*e
  · apply ((hasDerivAt_const t (ε*σ)).div ch c).congr_deriv
    change (0*cosh u-(ε*σ)*(sinh u*1))/cosh u^2=(ε*tanh u)*(-σ/cosh u)
    rw [tanh_eq_sinh_div_cosh];field_simp [c];ring

/-- Signed separatrix initial momenta yield no nonzero heading winding
for any solution of the six Hamiltonian equations. -/
theorem separatrix_excludes_winding {ε σ p T θ : ℝ} (e : ε^2=1) (s : σ^2=1)
    (time : 0<T) (angle : θ∈Ioo (-π) π) {ℓ : ℤ} (w : ℓ≠0)
    (f : ℝ → State) (hf : ∀ t, HasDerivAt f (hamiltonianField (f t)) t)
    (init : f 0=![0,0,0,ε*tanh p,-σ/cosh p,ε*σ/cosh p]) :
    f T 2≠θ+(ℓ:ℝ)*(2*π) := by
  have initial : f 0=sepState ε σ p 0 := by simpa [sepState] using init
  have eq := hamiltonian_unique hf (sep_solves e s p) (b:=T) initial ⟨time.le,le_rfl⟩
  rw [eq]
  apply principal_excludes _ angle w
  have H := separatrix_heading_range (p:=p) time
  change σ*(arcsin (tanh p)-arcsin (tanh (p+T)))∈Ioo (-π) π
  rcases sq_eq_one_iff.mp s with rfl|rfl <;> constructor <;> nlinarith [H.1,H.2,pi_pos]

/-- Exhaustion of rotating initial momenta on the unit energy cylinder.
The sign of the third momentum determines the orientation. -/
theorem rotating_initial_representation {a b c : ℝ} (unit : a^2+b^2=1) (rot : b^2<c^2) :
    ∃ k, ∃ hk : k∈Ioo (0:ℝ) 1, ∃ σ ψ : ℝ, σ^2=1 ∧
      rotatingState k hk.1 hk.2 σ ψ 0=![0,0,0,a,b,c] := by
  let L := sqrt (a^2+c^2)
  have Lsq : L^2=a^2+c^2 := sq_sqrt (by positivity)
  have Lpos : 0<L := sqrt_pos.2 (by linarith)
  have large : 1<L := by nlinarith
  let k := 1/L
  have hk : k∈Ioo (0:ℝ) 1 := ⟨one_div_pos.mpr Lpos,(div_lt_iff₀ Lpos).2 (by linarith)⟩
  let σ := sign c
  have cne : c≠0 := by intro z;rw [z] at rot;nlinarith [sq_nonneg b]
  have sg : σ^2=1 := by rcases lt_or_gt_of_ne cne with h|h <;> simp [σ,sign_of_neg,sign_of_pos,h]
  have cp : 0<σ*c := by rcases lt_or_gt_of_ne cne with h|h <;> simp [σ,sign_of_neg,sign_of_pos,h]
  have norm : (k*(σ*a))^2+(k*(-b))^2=k^2 := by simp only [mul_pow,neg_sq,sg,one_mul];linear_combination k^2*unit
  obtain ⟨ψ,⟨_,sn',cn'⟩,_⟩ := signed_phase hk norm
  have snv := mul_left_cancel₀ hk.1.ne' sn'
  have cnv := mul_left_cancel₀ hk.1.ne' cn'
  let J := full k hk.1 hk.2
  have sd := J.sd ψ
  change (dn k _ _ ψ)^2=1-k^2*(sn k _ _ ψ)^2 at sd
  rw [snv,mul_pow,sg,one_mul] at sd
  have q : dn k hk.1 hk.2 ψ=k*(σ*c) := by
    have dp : 0<dn k hk.1 hk.2 ψ := J.d_pos ψ
    apply (sq_eq_sq₀ dp.le (mul_pos hk.1 cp).le).mp
    rw [mul_pow,mul_pow,sg,one_mul]
    dsimp only [k] at sd ⊢
    field_simp [Lpos.ne'] at sd ⊢
    nlinarith only [sd,Lsq]
  refine ⟨k,hk,σ,ψ,sg,?_⟩
  ext i;fin_cases i <;>
    simp [rotatingState,JacobiFull.endpointX,JacobiFull.endpointY,JacobiFull.endpointTheta,
      JacobiFull.terminalPhase,JacobiFull.endpointW,snv,cnv,q] <;> field_simp [hk.1.ne'] <;> grind only

/-- On the non-equilibrium separatrix the hyperbolic chart represents
every unit initial momentum, including both signs of the third component. -/
theorem separatrix_initial_representation {a b c : ℝ} (unit : a^2+b^2=1)
    (sep : c^2=b^2) (moving : b≠0) :
    ∃ ε σ p : ℝ, ε^2=1 ∧ σ^2=1 ∧
      ε*tanh p=a ∧ -σ/cosh p=b ∧ ε*σ/cosh p=c := by
  let ε := -c/b
  let σ := -sign b
  have e : ε^2=1 := by dsimp [ε];field_simp [moving];nlinarith
  have sg : σ^2=1 := by rcases lt_or_gt_of_ne moving with h|h <;> simp [σ,sign_of_neg,sign_of_pos,h]
  have ap : (ε*a)^2<1 := by rw [mul_pow,e,one_mul];nlinarith [sq_pos_of_ne_zero moving]
  have dom : ε*a∈Ioo (-1:ℝ) 1 := by constructor <;> nlinarith [sq_nonneg (ε*a+1),sq_nonneg (ε*a-1)]
  have rad : sqrt (1-(ε*a)^2)=|b| := by rw [mul_pow,e,one_mul,show 1-a^2=b^2 by linarith,sqrt_sq_eq_abs]
  have mid : -σ*|b|=b := by rcases lt_or_gt_of_ne moving with h|h <;> simp [σ,sign_of_neg,sign_of_pos,abs_of_neg,abs_of_pos,h]
  refine ⟨ε,σ,artanh (ε*a),e,sg,?_,?_,?_⟩
  · rw [tanh_artanh dom];linear_combination a*e
  · rw [cosh_artanh dom,rad,div_div_eq_mul_div];simpa using mid
  · rw [cosh_artanh dom,rad,div_div_eq_mul_div,div_one]
    dsimp only [ε];field_simp [moving];linear_combination c*mid

/-- Every solution with unit initial momenta in the rotating or
separatrix regions has zero winding at strict principal heading. -/
theorem nonoscillating_flow_excludes {a b c T θ x y : ℝ} (unit : a^2+b^2=1)
    (region : b^2≤c^2) (time : 0<T) (angle : θ∈Ioo (-π) π) (head : θ≠0)
    (space : x≠0 ∨ y≠0) {ℓ : ℤ} (w : ℓ≠0)
    (f : ℝ → State) (hf : ∀ t, HasDerivAt f (hamiltonianField (f t)) t)
    (init : f 0=![0,0,0,a,b,c]) :
    ¬(f T 0=x ∧ f T 1=y ∧ f T 2=θ+(ℓ:ℝ)*(2*π)) := by
  rintro ⟨hx,hy,hθ⟩
  rcases region.lt_or_eq with rot|sep
  · obtain ⟨k,hk,σ,ψ,sg,rep⟩ := rotating_initial_representation unit rot
    exact rotating_excludes_winding hk sg time.le angle w f hf (init.trans rep.symm) hθ
  · by_cases zero : b=0
    · have zc : c=0 := by rw [zero] at sep;nlinarith
      subst c
      exact equilibrium_excludes_target (by simp [zero]) time.le space angle head ℓ f hf init ⟨hx,hy,hθ⟩
    · obtain ⟨ε,σ,p,e,s,ha,hb,hc⟩ := separatrix_initial_representation unit sep.symm zero
      exact separatrix_excludes_winding e s time angle w f hf (by rwa [ha,hb,hc]) hθ

/-- A nonzero-winding solution reaching a displaced point at strict
heading must start strictly inside the oscillating energy interval.
The dimensionless pendulum energy in these unit momentum coordinates is
1 + 2(c²-b²). -/
theorem winding_forces_oscillating_energy {a b c T θ x y : ℝ} (unit : a^2+b^2=1)
    (time : 0<T) (angle : θ∈Ioo (-π) π) (head : θ≠0) (space : x≠0 ∨ y≠0)
    {ℓ : ℤ} (w : ℓ≠0) (f : ℝ → State)
    (hf : ∀ t, HasDerivAt f (hamiltonianField (f t)) t) (init : f 0=![0,0,0,a,b,c])
    (hit : f T 0=x ∧ f T 1=y ∧ f T 2=θ+(ℓ:ℝ)*(2*π)) :
    1+2*(c^2-b^2)∈Ioo (-1:ℝ) 1 := by
  have hi : c^2<b^2 := lt_of_not_ge (fun h => nonoscillating_flow_excludes unit h time angle head space w f hf init hit)
  have lower : 0<a^2+c^2 := by
    by_contra! h
    have za : a=0 := by nlinarith [sq_nonneg c]
    have zc : c=0 := by nlinarith [sq_nonneg a]
    subst a;subst c
    exact equilibrium_excludes_target (zero_mul b) time.le space angle head ℓ f hf init hit
  constructor <;> linarith

end JacobiConcrete.Winding
