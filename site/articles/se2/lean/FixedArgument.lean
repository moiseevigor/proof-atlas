import SE2Conjugate.RectifiedEndpoint
import SE2Conjugate.FoldMidpoint

noncomputable section
namespace JacobiConcrete.FixedArgument
open Real Set Filter AmplitudeChart
open scoped Topology

/-- Amplitude at fixed Jacobi argument, using the existing inverse source chart. -/
def amp (u k : ℝ) : ℝ := inverseSource ![0,k*u,k] 0

theorem amp_eq (u : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    amp u k=amplitude k hk.1 hk.2 u := by
  simp [amp,inverseSource,hk.1,hk.2,hk.1.ne']

abbrev s (u k : ℝ) := sin (amp u k)
abbrev c (u k : ℝ) := cos (amp u k)
abbrev d (u k : ℝ) := speed k (amp u k)
abbrev e (u k : ℝ) := secondIntegral k (amp u k)
def gamma (u k : ℝ) := e u k-(1-k^2)*u

theorem jacobi_values (u : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    s u k=sn k hk.1 hk.2 u ∧ c u k=cn k hk.1 hk.2 u ∧
    d u k=dn k hk.1 hk.2 u ∧ e u k=epsilon k hk.1 hk.2 u := by
  dsimp only [s,c,d,e,sn,cn,dn,epsilon]
  simp only [amp_eq u hk,and_self]

theorem amp_rate (u : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    HasDerivAt (amp u) ((k^2*s u k*c u k-gamma u k*d u k)/(k*(1-k^2))) k := by
  let y (q : ℝ) : V3 := ![0,q*u,q]
  have dy : DifferentiableAt ℝ y k := by
    apply differentiableAt_pi.mpr
    intro i; fin_cases i <;> dsimp [y] <;> fun_prop
  have da : DifferentiableAt ℝ (amp u) k :=
    differentiableAt_pi.mp ((inverse_source_strict (y k) hk.1 hk.2).differentiableAt.comp k dy) 0
  have D := (hasStrictFDerivAt_firstIntegral k (amp u k) hk.1 hk.2).hasFDerivAt.comp_hasDerivAt k
    ((hasDerivAt_id' k).prodMk da.hasDerivAt)
  have eqn : (fun q => firstIntegral q (amp u q)) =ᶠ[𝓝 k] fun _ => u := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with q hq
    rw [amp_eq u hq,integral_amplitude]
  have dz := D.congr_of_eventuallyEq eqn.symm
  have Z := dz.unique (hasDerivAt_const k u)
  rw [integralDifferential_apply] at Z
  have F : firstIntegral k (amp u k)=u := eqn.self_of_nhds
  have hd := (speed_pos k hk.1 hk.2 (amp u k)).ne'
  have gap : 1-k^2≠0 := by nlinarith [hk.1,hk.2]
  apply da.hasDerivAt.congr_deriv
  simp only [firstModulusPrimitive,F,boundaryTerm,weight,mul_one] at Z
  dsimp [gamma,e,s,c,d]
  field_simp [hk.1.ne',gap,hd] at Z ⊢
  linarith only [Z]

theorem sn_rate (u : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    HasDerivAt (s u) ((k^2*s u k*c u k^2-gamma u k*c u k*d u k)/(k*(1-k^2))) k := by
  apply (amp_rate u hk).sin.congr_deriv
  dsimp only [s,c]; ring

theorem cn_rate (u : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    HasDerivAt (c u) (s u k*(gamma u k*d u k-k^2*s u k*c u k)/(k*(1-k^2))) k := by
  apply (amp_rate u hk).cos.congr_deriv
  dsimp only [s,c]; ring

private theorem circle (u k : ℝ) : c u k^2=1-s u k^2 := by
  linarith [sin_sq_add_cos_sq (amp u k)]

theorem dn_rate (u : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    HasDerivAt (d u) (k*s u k*(gamma u k*c u k-s u k*d u k)/(1-k^2)) k := by
  have H := ((hasDerivAt_const k (1:ℝ)).sub (((hasDerivAt_id' k).pow 2).mul
    ((sn_rate u hk).pow 2))).sqrt (radicand_pos k hk.1 hk.2 (amp u k)).ne'
  apply H.congr_deriv
  change (0-(2*k^(2-1)*1*s u k^2+k^2*(2*s u k^(2-1)*
    ((k^2*s u k*c u k^2-gamma u k*c u k*d u k)/(k*(1-k^2))))))/(2*d u k)=_
  have hd : d u k≠0 := (speed_pos k hk.1 hk.2 _).ne'
  have gap : 1-k^2≠0 := by nlinarith [hk.1,hk.2]
  have sd : d u k^2=1-k^2*s u k^2 := speed_sq k _ hk.1 hk.2
  field_simp [hk.1.ne',gap,hd]
  ring_nf
  rw [sd,circle u k]
  ring

theorem epsilon_rate (u : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    HasDerivAt (e u) (k*(s u k*c u k*d u k-c u k^2*e u k-
      (1-k^2)*u*s u k^2)/(1-k^2)) k := by
  have H := (hasStrictFDerivAt_secondIntegral k (amp u k) hk.1 hk.2).hasFDerivAt.comp_hasDerivAt k
    ((hasDerivAt_id' k).prodMk (amp_rate u hk))
  apply H.congr_deriv
  rw [integralDifferential_apply]
  have F : firstIntegral k (amp u k)=u := by rw [amp_eq u hk,integral_amplitude]
  simp only [secondModulusPrimitive,F,mul_one]
  change (e u k-u)/k + d u k*((k^2*s u k*c u k-gamma u k*d u k)/(k*(1-k^2)))=_
  have sd : d u k^2=1-k^2*s u k^2 := speed_sq k _ hk.1 hk.2
  have gap : 1-k^2≠0 := by nlinarith [hk.1,hk.2]
  unfold gamma
  field_simp [hk.1.ne',gap]
  ring_nf
  rw [sd,circle u k]
  ring

def rotation (k u : ℝ) := arcsin (k*s u k)
def rotationRate (k u : ℝ) := (s u k*d u k-gamma u k*c u k)/(1-k^2)

theorem rotation_eq (u : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    rotation k u=(full k hk.1 hk.2).rotationAngle u := by
  unfold rotation s
  rw [amp_eq u hk]; rfl

theorem rotation_modulus (u : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun q => rotation q u) (rotationRate k u) k := by
  let J := full k hk.1 hk.2
  have hs : s u k=J.s u := by unfold s; rw [amp_eq u hk]; rfl
  have hd : d u k=J.d u := by unfold d; rw [amp_eq u hk]; rfl
  have hmem : k*s u k∈Ioo (-1:ℝ) 1 := hs ▸ J.modulus_sine_mem u
  have root : √(1-(k*s u k)^2)=d u k := by rw [hs,hd]; exact J.sqrt_rotation u
  have H := (hasDerivAt_arcsin hmem.1.ne' hmem.2.ne).comp k ((hasDerivAt_id' k).mul (sn_rate u hk))
  apply H.congr_deriv
  unfold rotationRate
  rw [root]
  have gap : 1-k^2≠0 := by nlinarith [hk.1,hk.2]
  have sd : d u k^2=1-k^2*s u k^2 := speed_sq k _ hk.1 hk.2
  field_simp [hk.1.ne',gap,(show d u k≠0 from (speed_pos k hk.1 hk.2 _).ne')]
  ring_nf
  rw [sd,circle u k]
  ring

private theorem rotation_joint {k u : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (fun w : ℝ×ℝ => rotation w.1 w.2) (k,u) := by
  let y (w : ℝ×ℝ) : V3 := ![0,w.1*w.2,w.1]
  have Y : DifferentiableAt ℝ y (k,u) := by
    apply differentiableAt_pi.mpr; intro i; fin_cases i <;> dsimp [y] <;> fun_prop
  have A : DifferentiableAt ℝ (fun w : ℝ×ℝ => amp w.2 w.1) (k,u) :=
    differentiableAt_pi.mp ((inverse_source_strict (y (k,u)) hk.1 hk.2).differentiableAt.comp _ Y) 0
  have M := (full k hk.1 hk.2).modulus_sine_mem u
  have hs : s u k=(full k hk.1 hk.2).s u := by unfold s; rw [amp_eq u hk]; rfl
  have m : k*s u k∈Ioo (-1:ℝ) 1 := hs ▸ M
  have inner : DifferentiableAt ℝ (fun w : ℝ×ℝ => w.1*s w.2 w.1) (k,u) :=
    differentiableAt_fst.mul A.sin
  exact (hasDerivAt_arcsin m.1.ne' m.2.ne).differentiableAt.comp (k,u) inner

theorem rotation_along {f : ℝ → ℝ} {k v : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hf : HasDerivAt f v k) :
    HasDerivAt (fun q => rotation q (f q)) (rotationRate k (f k)+v*(k*c (f k) k)) k := by
  let u := f k
  let D := fderiv ℝ (fun w : ℝ×ℝ => rotation w.1 w.2) (k,u)
  have H : HasFDerivAt (fun w : ℝ×ℝ => rotation w.1 w.2) D (k,u) := (rotation_joint hk).hasFDerivAt
  have A : HasDerivAt (fun q => rotation q u) (D (1,0)) k := by
    simpa only [Function.comp_def] using! H.comp_hasDerivAt k ((hasDerivAt_id' k).prodMk (hasDerivAt_const k u))
  have r₁ := A.unique (rotation_modulus u hk)
  have U : HasDerivAt (rotation k) (k*c u k) u := by
    have hc : c u k=(full k hk.1 hk.2).c u := by unfold c; rw [amp_eq u hk]; rfl
    rw [hc,show rotation k=(full k hk.1 hk.2).rotationAngle from funext (fun z => rotation_eq z hk)]
    exact (full k hk.1 hk.2).hasDerivAt_rotationAngle u
  have B : HasDerivAt (rotation k) (D (0,1)) u := by
    simpa only [Function.comp_def] using! H.comp_hasDerivAt u ((hasDerivAt_const u k).prodMk (hasDerivAt_id' u))
  have r₂ := B.unique U
  have pair : HasDerivAt (fun q => rotation q (f q)) (D (1,v)) k := by
    simpa only [Function.comp_def] using! H.comp_hasDerivAt k ((hasDerivAt_id' k).prodMk hf)
  apply pair.congr_deriv
  rw [show ((1,v):ℝ×ℝ)=(1,0)+v • (0,1) by ext <;> simp,map_add,map_smul,r₁,r₂]
  rfl

def heading (ψ t k : ℝ) := rotation k ψ-rotation k (ψ+t/k)

theorem heading_eq (ψ t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    heading ψ t k=(full k hk.1 hk.2).endpointTheta ψ t := by
  unfold heading
  rw [rotation_eq _ hk,rotation_eq _ hk]; rfl

theorem heading_phase_diff (ψ t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    deriv (fun z => heading z t k) ψ=k*(c ψ k-c (ψ+t/k) k) := by
  let J := full k hk.1 hk.2
  have E := (J.hasDerivAt_rotationAngle ψ).sub
    ((J.hasDerivAt_rotationAngle (ψ+t/k)).comp ψ ((hasDerivAt_id' ψ).add_const (t/k)))
  have eqC (v : ℝ) : J.c v=c v k := by unfold c; rw [amp_eq v hk]; rfl
  change deriv (fun z => rotation k z-rotation k (z+t/k)) ψ=_
  rw [show rotation k=J.rotationAngle from funext (fun z => rotation_eq z hk)]
  calc
    _ = J.k*J.c ψ-J.k*J.c (ψ+t/k)*1 := E.deriv
    _ = _ := by
      change k*J.c ψ-k*J.c (ψ+t/k)*1=_
      rw [eqC,eqC]; ring

/-- The manuscript modulus column: both initial phase and flight time are fixed. -/
theorem heading_modulus (ψ t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    let v := ψ+t/k
    let p := t/(2*k)
    HasDerivAt (heading ψ t)
      ((s ψ k*d ψ k-s v k*d v k+(gamma v k-gamma ψ k)*c v k)/(1-k^2)
      -gamma ψ k*deriv (fun z => heading z t k) ψ/(k*(1-k^2))+2*p*c v k) k := by
  intro v p
  have T : HasDerivAt (fun q : ℝ => ψ+t/q) (-t/k^2) k := by
    apply (((hasDerivAt_const k t).div (hasDerivAt_id' k) hk.1.ne').const_add ψ).congr_deriv
    ring
  apply ((rotation_modulus ψ hk).sub (rotation_along hk T)).congr_deriv
  rw [heading_phase_diff ψ t hk]
  unfold rotationRate
  dsimp only [v,p]
  have gap : 1-k^2≠0 := by nlinarith [hk.1,hk.2]
  field_simp [hk.1.ne',gap]
  ring

end JacobiConcrete.FixedArgument
