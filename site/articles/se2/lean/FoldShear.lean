import SE2Conjugate.FixedArgument

noncomputable section
namespace JacobiConcrete.FoldShear
open Real Set Filter AmplitudeChart FixedArgument

def halfTime (t k : ℝ) := t/(2*k)

theorem half_rate (t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    HasDerivAt (halfTime t) (-(halfTime t k)/k) k := by
  apply ((hasDerivAt_const k t).div ((hasDerivAt_id' k).const_mul 2) (mul_ne_zero (by norm_num) hk.1.ne')).congr_deriv
  unfold halfTime; ring

/-- At moving argument, the amplitude differential is the sum of its
fixed-argument modulus column and the phase velocity times dn. -/
theorem amplitude_along {f : ℝ → ℝ} {k v : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hf : HasDerivAt f v k) :
    let u := f k
    HasDerivAt (fun q => amp (f q) q)
      ((k^2*s u k*c u k-gamma u k*d u k)/(k*(1-k^2))+v*d u k) k := by
  intro u
  let y (w : ℝ×ℝ) : V3 := ![0,w.1*w.2,w.1]
  have dy : DifferentiableAt ℝ y (k,u) := by
    apply differentiableAt_pi.mpr; intro i; fin_cases i <;> dsimp [y] <;> fun_prop
  have sm : DifferentiableAt ℝ (fun w : ℝ×ℝ => amp w.2 w.1) (k,u) :=
    differentiableAt_pi.mp ((inverse_source_strict (y (k,u)) hk.1 hk.2).differentiableAt.comp _ dy) 0
  let D := fderiv ℝ (fun w : ℝ×ℝ => amp w.2 w.1) (k,u)
  have H : HasFDerivAt (fun w : ℝ×ℝ => amp w.2 w.1) D (k,u) := sm.hasFDerivAt
  have A : HasDerivAt (amp u) (D (1,0)) k := by
    simpa only [Function.comp_def] using! H.comp_hasDerivAt k ((hasDerivAt_id' k).prodMk (hasDerivAt_const k u))
  have B : HasDerivAt (fun z => amp z k) (D (0,1)) u := by
    simpa only [Function.comp_def] using! H.comp_hasDerivAt u ((hasDerivAt_const u k).prodMk (hasDerivAt_id' u))
  have U : HasDerivAt (fun z => amp z k) (d u k) u := by
    simpa only [d,amp_eq _ hk] using hasDerivAt_amplitude k hk.1 hk.2 u
  have pair : HasDerivAt (fun q => amp (f q) q) (D (1,v)) k := by
    simpa only [Function.comp_def] using! H.comp_hasDerivAt k ((hasDerivAt_id' k).prodMk hf)
  apply pair.congr_deriv
  rw [show ((1,v):ℝ×ℝ)=(1,0)+v • (0,1) by ext <;> simp,map_add,map_smul,A.unique (amp_rate u hk),B.unique U]
  rfl

def alpha (t k : ℝ) :=
  let p := halfTime t k
  (1-k^2)*s p k*(c p k*d p k*(p-2*e p k)+s p k*(d p k^2+e p k*(p-e p k)))

def beta (t k : ℝ) :=
  let p := halfTime t k
  (c p k*(e p k-p)-d p k*s p k)*(c p k*e p k-d p k*s p k)

def reduced (ψ t k : ℝ) :=
  let τ := ψ+halfTime t k
  alpha t k*s τ k^2+beta t k*c τ k^2

theorem reduced_eq (ψ t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    reduced ψ t k=(full k hk.1 hk.2).J2 (ψ+halfTime t k) (halfTime t k) := by
  unfold reduced alpha beta s c d e
  simp only [amp_eq _ hk]; rfl

/-- The four Jacobi rates at a moving half-time; all inputs are evaluated at p. -/
def halfAmplitudeRate (t k : ℝ) :=
  let p := halfTime t k
  (k^2*s p k*c p k-gamma p k*d p k)/(k*(1-k^2))-(p/k)*d p k

def halfS (t k : ℝ) := c (halfTime t k) k*halfAmplitudeRate t k
def halfC (t k : ℝ) := -s (halfTime t k) k*halfAmplitudeRate t k
def halfD (t k : ℝ) :=
  let p := halfTime t k
  (-(k*s p k^2+k^2*s p k*halfS t k))/d p k
def halfE (t k : ℝ) :=
  let p := halfTime t k
  (e p k-p)/k+d p k*halfAmplitudeRate t k

theorem half_jacobi_rates (t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun q => s (halfTime t q) q) (halfS t k) k ∧
    HasDerivAt (fun q => c (halfTime t q) q) (halfC t k) k ∧
    HasDerivAt (fun q => d (halfTime t q) q) (halfD t k) k ∧
    HasDerivAt (fun q => e (halfTime t q) q) (halfE t k) k := by
  let p := halfTime t k
  have A : HasDerivAt (fun q => amp (halfTime t q) q) (halfAmplitudeRate t k) k := by
    apply (amplitude_along hk (half_rate t hk)).congr_deriv
    unfold halfAmplitudeRate; ring
  have S := A.sin
  refine ⟨S,A.cos,?_,?_⟩
  · have H := ((hasDerivAt_const k (1:ℝ)).sub (((hasDerivAt_id' k).pow 2).mul (S.pow 2))).sqrt
      (radicand_pos k hk.1 hk.2 _).ne'
    apply H.congr_deriv
    change (0-(2*k^(2-1)*1*s p k^2+k^2*(2*s p k^(2-1)*halfS t k)))/(2*d p k)=_
    unfold halfD; dsimp only [p]; ring
  · have E := (hasStrictFDerivAt_secondIntegral k (amp p k) hk.1 hk.2).hasFDerivAt.comp_hasDerivAt k
      ((hasDerivAt_id' k).prodMk A)
    apply E.congr_deriv
    have F : firstIntegral k (amp p k)=p := by rw [amp_eq _ hk,integral_amplitude]
    simp only [integralDifferential_apply,secondModulusPrimitive,F,mul_one]
    rfl

/-- Product rule for the unreduced alpha and beta factors. -/
def alphaRate (t k : ℝ) :=
  let p := halfTime t k
  let S := s p k
  let C := c p k
  let D := d p k
  let E := e p k
  let P := -p/k
  let A := C*D*(p-2*E)+S*(D^2+E*(p-E))
  let Ad := (halfC t k*D+C*halfD t k)*(p-2*E)+C*D*(P-2*halfE t k)
    +halfS t k*(D^2+E*(p-E))+S*(2*D*halfD t k+halfE t k*(p-E)+E*(P-halfE t k))
  (-2*k*S+(1-k^2)*halfS t k)*A+(1-k^2)*S*Ad

def betaRate (t k : ℝ) :=
  let p := halfTime t k
  let S := s p k
  let C := c p k
  let D := d p k
  let E := e p k
  let common := halfD t k*S+D*halfS t k
  (halfC t k*(E-p)+C*(halfE t k+p/k)-common)*(C*E-D*S)
    +(C*(E-p)-D*S)*(halfC t k*E+C*halfE t k-common)

theorem coefficient_rates (t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    HasDerivAt (alpha t) (alphaRate t k) k ∧ HasDerivAt (beta t) (betaRate t k) k := by
  obtain ⟨S,C,D,E⟩ := half_jacobi_rates t hk
  have P := half_rate t hk
  have M := (hasDerivAt_const k (1:ℝ)).sub ((hasDerivAt_id' k).pow 2)
  constructor
  · apply ((M.mul S).mul (((C.mul D).mul (P.sub (E.const_mul 2))).add
      (S.mul ((D.pow 2).add (E.mul (P.sub E)))))).congr_deriv
    dsimp only [alphaRate,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,id_eq]; ring
  · apply (((C.mul (E.sub P)).sub (D.mul S)).mul ((C.mul E).sub (D.mul S))).congr_deriv
    dsimp only [betaRate,Pi.mul_apply,Pi.sub_apply,Pi.add_apply]; ring

def phaseRate (ψ t k : ℝ) :=
  let τ := ψ+halfTime t k
  2*s τ k*c τ k*d τ k*(alpha t k-beta t k)

theorem reduced_phase (ψ t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun z => reduced z t k) (phaseRate ψ t k) ψ := by
  let J := core k hk.1 hk.2
  let p := halfTime t k
  have H := (JacobiCore.FoldMidpoint.phase_J2 J (ψ+p) p).comp ψ ((hasDerivAt_id' ψ).add_const p)
  rw [show (fun z => reduced z t k)=(fun z => J.toJacobiFull.J2 (z+p) p) from funext (fun z => reduced_eq z t hk)]
  apply H.congr_deriv
  unfold phaseRate alpha beta s c d e
  simp only [amp_eq _ hk,mul_one]; rfl

/-- Remaining part of the Jacobian modulus column after extracting the common
phase shear, with both half-time coefficient rates evaluated explicitly. -/
def jacobianRemainder (ψ t k : ℝ) :=
  let p := halfTime t k
  let τ := ψ+p
  alphaRate t k*s τ k^2 + betaRate t k*c τ k^2 +
    2*s τ k*c τ k*(alpha t k-beta t k)*(k^2*s τ k*c τ k/(k*(1-k^2))-(p/k)*d τ k)

theorem jacobian_column (ψ t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    HasDerivAt (reduced ψ t)
      (jacobianRemainder ψ t k-gamma (ψ+halfTime t k) k/(k*(1-k^2))*phaseRate ψ t k) k := by
  have P := (half_rate t hk).const_add ψ
  have A := amplitude_along hk P
  obtain ⟨a,b⟩ := coefficient_rates t hk
  apply ((a.mul (A.sin.pow 2)).add (b.mul (A.cos.pow 2))).congr_deriv
  dsimp only [s,c,jacobianRemainder,phaseRate,Pi.pow_apply]
  ring

def delta (τ p k : ℝ) := 1-k^2*s τ k^2*s p k^2

def gammaDifference (τ p k : ℝ) :=
  2*gamma p k-2*k^2*s τ k^2*s p k*c p k*d p k/delta τ p k

def initialCorrection (τ p k : ℝ) :=
  -gamma p k+k^2*s τ k*s p k*s (τ-p) k

theorem endpoint_corrections (τ p : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    gamma (τ+p) k-gamma (τ-p) k=gammaDifference τ p k ∧
    gamma (τ-p) k=gamma τ k+initialCorrection τ p k := by
  let J := core k hk.1 hk.2
  have E := JacobiCore.FoldMidpoint.gamma_increment J τ p
  have I := JacobiCore.FoldMidpoint.gamma_initial J τ p
  unfold gammaDifference initialCorrection delta gamma s c d e
  simp only [amp_eq _ hk]
  refine ⟨E,?_⟩
  dsimp only [JacobiCore.FoldMidpoint.gamma] at I
  rw [show ∀ x y z : ℝ, x+(-y+z)=x-y+z by intros; ring]
  exact I

def headingRemainder (ψ t k : ℝ) :=
  let p := halfTime t k
  let τ := ψ+p
  let v := ψ+t/k
  (s ψ k*d ψ k-s v k*d v k+gammaDifference τ p k*c v k)/(1-k^2)
  - initialCorrection τ p k*(k*(c ψ k-c v k))/(k*(1-k^2))+2*p*c v k

theorem heading_column (ψ t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    HasDerivAt (heading ψ t)
      (headingRemainder ψ t k-gamma (ψ+halfTime t k) k/(k*(1-k^2))*
        deriv (fun z => heading z t k) ψ) k := by
  let p := halfTime t k
  have E := endpoint_corrections (ψ+p) p hk
  have shift : ψ+p+p=ψ+t/k := by dsimp [p,halfTime]; ring
  rw [shift,add_sub_cancel_right] at E
  apply (heading_modulus ψ t hk).congr_deriv
  unfold headingRemainder
  rw [E.1,E.2,heading_phase_diff ψ t hk]
  dsimp only [p,halfTime]
  ring

/-- Antisymmetry of the two derivative columns removes the same multiple of
the phase column from both entries at once. -/
theorem kernel_gamma_cancels (ψ t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    deriv (heading ψ t) k * deriv (fun z => reduced z t k) ψ -
        deriv (fun z => heading z t k) ψ * deriv (reduced ψ t) k =
      headingRemainder ψ t k * phaseRate ψ t k -
        (k*(c ψ k-c (ψ+t/k) k)) * jacobianRemainder ψ t k := by
  rw [(heading_column ψ t hk).deriv,(reduced_phase ψ t hk).deriv,(jacobian_column ψ t hk).deriv,heading_phase_diff ψ t hk]
  ring

/-- The Jacobi triple at either endpoint, written in midpoint and half-time
variables. Use sign -1 for the initial endpoint and 1 for the terminal endpoint. -/
def sideS (b τ p k : ℝ) :=
  (s τ k*c p k*d p k+b*s p k*c τ k*d τ k)/delta τ p k
def sideC (b τ p k : ℝ) :=
  (c τ k*c p k-b*s τ k*d τ k*s p k*d p k)/delta τ p k
def sideD (b τ p k : ℝ) :=
  (d τ k*d p k-b*k^2*s τ k*c τ k*s p k*c p k)/delta τ p k

theorem side_values (τ p : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    (s (τ-p) k=sideS (-1) τ p k ∧ c (τ-p) k=sideC (-1) τ p k ∧ d (τ-p) k=sideD (-1) τ p k) ∧
    (s (τ+p) k=sideS 1 τ p k ∧ c (τ+p) k=sideC 1 τ p k ∧ d (τ+p) k=sideD 1 τ p k) := by
  let J := core k hk.1 hk.2
  have V (z : ℝ) : s z k=J.s z ∧ c z k=J.c z ∧ d z k=J.d z :=
    ⟨(jacobi_values z hk).1,(jacobi_values z hk).2.1,(jacobi_values z hk).2.2.1⟩
  have U := JacobiCore.Addition.addition J τ (-p)
  have W := JacobiCore.Addition.addition J τ p
  have ev := JacobiCore.Addition.even_cd J p
  unfold sideS sideC sideD delta
  simp only [(V _).1,(V _).2.1,(V _).2.2]
  rw [sub_eq_add_neg τ p,U.1,U.2.1,U.2.2,W.1,W.2.1,W.2.2]
  dsimp only [JacobiCore.Addition.addS,JacobiCore.Addition.addC,JacobiCore.Addition.addD,
    JacobiCore.Addition.numS,JacobiCore.Addition.numC,JacobiCore.Addition.numD,JacobiCore.Addition.delta]
  rw [J.s_neg p,ev.1,ev.2]
  rw [show J.k=k from rfl]
  constructor <;> refine ⟨?_,?_,?_⟩ <;> ring

/-- Rational expression for the physical kernel derivative. Neither endpoint
Jacobi values nor midpoint epsilon are independent inputs to this expression. -/
def kernelRational (τ t k : ℝ) :=
  let p := halfTime t k
  let s₀ := sideS (-1) τ p k
  let c₀ := sideC (-1) τ p k
  let d₀ := sideD (-1) τ p k
  let s₁ := sideS 1 τ p k
  let c₁ := sideC 1 τ p k
  let d₁ := sideD 1 τ p k
  let θψ := k*(c₀-c₁)
  let H := (s₀*d₀-s₁*d₁+gammaDifference τ p k*c₁)/(1-k^2)
    -(-gamma p k+k^2*s τ k*s p k*s₀)*θψ/(k*(1-k^2))+2*p*c₁
  H*phaseRate (τ-p) t k-θψ*jacobianRemainder (τ-p) t k

theorem kernel_normal_form (ψ t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    deriv (heading ψ t) k * deriv (fun z => reduced z t k) ψ -
        deriv (fun z => heading z t k) ψ * deriv (reduced ψ t) k =
      kernelRational (ψ+halfTime t k) t k := by
  let p := halfTime t k
  have V := side_values (ψ+p) p hk
  have shift : ψ+p+p=ψ+t/k := by dsimp [p,halfTime]; ring
  rw [shift,add_sub_cancel_right] at V
  rw [kernel_gamma_cancels ψ t hk]
  unfold headingRemainder kernelRational initialCorrection
  simp only [add_sub_cancel_right]
  rw [V.1.1,V.1.2.1,V.1.2.2,V.2.1,V.2.2.1,V.2.2.2]

end JacobiConcrete.FoldShear
