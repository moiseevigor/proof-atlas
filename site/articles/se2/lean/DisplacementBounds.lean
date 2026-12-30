import SE2Conjugate.ArticleBridges
import SE2Conjugate.FloquetGeometry

noncomputable section
open Set Filter
open scoped Topology

namespace JacobiInit

/-- The longitudinal primitive is strictly increasing across arbitrary phases. -/
theorem longitudinal_strict (J : JacobiInit) : StrictMono J.toJacobiData.q := by
  intro a b hab
  apply lt_of_le_of_ne (J.q_monotone hab.le)
  intro he
  apply J.s_not_zero_on_interval (show (2*a+b)/3 < (a+2*b)/3 by linarith)
  intro t ht
  have ht' : t ∈ Ioo a b := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hc : J.toJacobiData.q =ᶠ[𝓝 t] fun _ => J.toJacobiData.q a := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with x hx
    exact le_antisymm ((J.q_monotone hx.2.le).trans he.ge) (J.q_monotone hx.1.le)
  have hz := ((J.toJacobiData.hasDerivAt_q t).congr_of_eventuallyEq hc.symm).unique
    (hasDerivAt_const t (J.toJacobiData.q a))
  exact (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 J.k_pos.ne'))

end JacobiInit

namespace JacobiCore
variable (J : JacobiCore)

def physicalPeriod := 4 * (J.k * J.K)
def driftLength := 4 * (J.K - J.E)
def periodCount (t : ℝ) := ⌊t / J.physicalPeriod⌋₊

theorem longitudinal_period (ψ : ℝ) (n : ℕ) :
    J.toJacobiFull.endpointW ψ (n * J.physicalPeriod) = n * J.driftLength := by
  have hphase : J.toJacobiFull.terminalPhase ψ (n * J.physicalPeriod) =
      ψ + 2 * (↑(2*n : ℕ) : ℝ) * J.K := by
    change ψ + ↑n * (4*(J.k*J.K))/J.k = _
    push_cast; field_simp [J.k_pos.ne']; ring
  unfold JacobiFull.endpointW
  rw [hphase]
  change ↑n * (4*(J.k*J.K))/J.k + J.eps ψ - J.eps (ψ+2*↑(2*n : ℕ)*J.K) = _
  rw [J.epsilon_periods]
  unfold driftLength
  push_cast; field_simp [J.k_pos.ne']; ring

theorem endpointW_strict (ψ : ℝ) : StrictMono (J.toJacobiFull.endpointW ψ) := by
  let F := J.toJacobiFull
  intro x y h
  have H := J.toJacobiInit.longitudinal_strict (a := F.terminalPhase ψ x)
    (b := F.terminalPhase ψ y) (by change ψ+x/J.k < ψ+y/J.k; linarith [div_lt_div_of_pos_right h J.k_pos])
  change ψ+x/J.k-J.eps (F.terminalPhase ψ x) < ψ+y/J.k-J.eps (F.terminalPhase ψ y) at H
  change x/J.k+J.eps ψ-J.eps (F.terminalPhase ψ x) < y/J.k+J.eps ψ-J.eps (F.terminalPhase ψ y)
  linarith

theorem longitudinal_integral (ψ t : ℝ) :
    (∫ u in ψ..J.toJacobiFull.terminalPhase ψ t, J.k^2 * J.s u^2) = J.toJacobiFull.endpointW ψ t := by
  let v := J.toJacobiFull.terminalPhase ψ t
  have hc : Continuous (fun u => J.k^2 * J.s u^2) :=
    continuous_const.mul ((continuous_iff_continuousAt.mpr fun u => (J.hs u).continuousAt).pow 2)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := ψ) (b := v) (fun u _ => J.toJacobiInit.toJacobiData.hasDerivAt_q u)
    (hc.intervalIntegrable ψ v)
  change (∫ u in ψ..v, J.toJacobiInit.k^2 * J.toJacobiInit.s u^2) = _
  rw [he]
  change ψ+t/J.k-J.eps v-(ψ-J.eps ψ) = t/J.k+J.eps ψ-J.eps v
  ring

theorem longitudinal_cell (ψ t : ℝ) (ht : 0 ≤ t) :
    let n := J.periodCount t
    n * J.driftLength ≤ J.toJacobiFull.endpointW ψ t ∧
      J.toJacobiFull.endpointW ψ t < (n+1 : ℝ) * J.driftLength := by
  have mono := J.endpointW_strict ψ
  have hP : 0 < J.physicalPeriod := by unfold physicalPeriod; exact mul_pos (by norm_num) (mul_pos J.k_pos J.K_pos)
  let n := J.periodCount t
  have hlo : (n : ℝ) * J.physicalPeriod ≤ t :=
    (le_div_iff₀ hP).mp (Nat.floor_le (div_nonneg ht hP.le))
  have hhi : t < ((n+1 : ℕ) : ℝ) * J.physicalPeriod :=
    (div_lt_iff₀ hP).mp (Nat.lt_succ_floor _)
  have low := mono.monotone hlo
  have high := mono hhi
  rw [J.longitudinal_period ψ n] at low
  rw [J.longitudinal_period ψ (n+1)] at high
  exact ⟨low,by simpa [n] using high⟩

theorem residual_pos_of_heading_ne_zero (ψ t : ℝ) (ht : 0 ≤ t)
    (hθ : J.toJacobiFull.endpointTheta ψ t ≠ 0) :
    (J.periodCount t : ℝ)*J.driftLength < J.toJacobiFull.endpointW ψ t := by
  let n := J.periodCount t
  have hP : 0 < J.physicalPeriod := mul_pos (by norm_num) (mul_pos J.k_pos J.K_pos)
  have hlo : (n : ℝ)*J.physicalPeriod ≤ t :=
    (le_div_iff₀ hP).mp (Nat.floor_le (div_nonneg ht hP.le))
  have hne : (n : ℝ)*J.physicalPeriod ≠ t := by
    intro he
    apply hθ
    have hu : J.toJacobiFull.terminalPhase ψ t = ψ + 2 * (↑(2*n : ℕ) : ℝ) * J.K := by
      change ψ+t/J.k = _
      rw [← he]; unfold physicalPeriod; push_cast; field_simp [J.k_pos.ne']; ring
    unfold JacobiFull.endpointTheta JacobiFull.rotationAngle
    rw [hu]
    have hs := J.s_shift_n (2*n) ψ
    simp [pow_mul] at hs
    change Real.arcsin (J.k * J.s ψ) - Real.arcsin (J.k * J.s _) = 0
    push_cast
    rw [hs,sub_self]
  rw [← J.longitudinal_period ψ n]
  exact J.endpointW_strict ψ (lt_of_le_of_ne hlo hne)

def transverse (ψ t : ℝ) := J.k * (J.c ψ - J.c (J.toJacobiFull.terminalPhase ψ t))

theorem transverse_bound (ψ t : ℝ) : |J.transverse ψ t| ≤ 2 * J.k := by
  have bound (u : ℝ) : |J.c u| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [J.sc u, sq_nonneg (J.s u)]
  unfold transverse
  rw [abs_mul, abs_of_pos J.k_pos, mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ J.k_pos.le
  exact (abs_sub _ _).trans (by linarith [bound ψ,bound (J.toJacobiFull.terminalPhase ψ t)])

def radius (σ ψ t : ℝ) := Real.sqrt ((J.toJacobiFull.endpointX σ ψ t)^2 +
    (J.toJacobiFull.endpointY σ ψ t)^2)

theorem endpoint_components (σ ψ t : ℝ) :
    let F := J.toJacobiFull
    let A := F.endpointW ψ t
    let B := J.transverse ψ t
    let a := F.rotationAngle ψ
    F.endpointX σ ψ t = σ*(A*Real.sin a + B*Real.cos a) ∧
    F.endpointY σ ψ t = σ*(-(A*Real.cos a) + B*Real.sin a) := by
  let F := J.toJacobiFull
  change _ = _ ∧ _ = _
  have hB : J.transverse ψ t = F.k * (F.c ψ - F.c (F.terminalPhase ψ t)) := rfl
  rw [hB, F.sin_rotationAngle,F.cos_rotationAngle]
  constructor
  · unfold JacobiFull.endpointX; ring
  · unfold JacobiFull.endpointY; ring

theorem radius_sq (σ ψ t : ℝ) (hs : σ^2=1) :
    (J.radius σ ψ t)^2 = (J.toJacobiFull.endpointW ψ t)^2 + (J.transverse ψ t)^2 := by
  let F := J.toJacobiFull
  let A := F.endpointW ψ t
  let B := J.transverse ψ t
  let a := F.rotationAngle ψ
  obtain ⟨hx,hy⟩ := J.endpoint_components σ ψ t
  unfold radius
  rw [Real.sq_sqrt (by positivity), hx,hy,mul_pow,mul_pow,hs,one_mul,one_mul]
  change _ = A^2+B^2
  linear_combination (A^2+B^2)*Real.sin_sq_add_cos_sq a

theorem radial_cell_estimate (σ ψ t : ℝ) (hs : σ^2=1) (ht : 0 ≤ t)
    (hn : 0 < J.periodCount t) (hR : 2 < J.radius σ ψ t) :
    Real.sqrt ((J.radius σ ψ t)^2-4)/((J.periodCount t : ℝ)+1) ≤ J.driftLength ∧
    J.driftLength ≤ J.radius σ ψ t / J.periodCount t := by
  have hb := J.longitudinal_cell ψ t ht
  exact SE2Article.cell_band hn hR (by unfold driftLength; linarith [J.E_lt_K])
    (J.radius_sq σ ψ t hs) ((J.transverse_bound ψ t).trans_lt (by linarith [J.k_lt_one])) hb.1 hb.2

/-- If the longitudinal component is positive, the polar-angle difference
lies on the principal branch of arcsine. -/
private theorem angle_error {a x R A B : ℝ} (hR : 0 < R) (hA : 0 < A)
    (ha : a ∈ Icc (-(Real.pi/2)) (Real.pi/2)) (hx : x ∈ Icc (-(Real.pi/2)) (Real.pi/2))
    (hcos : R*Real.cos (x-a) = A) (hsin : R*Real.sin (x-a) = B) (hB : |B| ≤ 2) :
    |a-x| ≤ Real.arcsin (2/R) := by
  let δ := x-a
  have hc : 0 < Real.cos δ := by
    apply pos_of_mul_pos_right (hcos.symm ▸ hA) hR.le
  have hδ : |δ| ≤ Real.pi := abs_le.mpr ⟨by dsimp [δ]; linarith [ha.1,hx.2,ha.2,hx.1],
    by dsimp [δ]; linarith [ha.1,hx.2]⟩
  have hhalf : |δ| ≤ Real.pi/2 := by
    by_contra! h
    have hnon := Real.cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith [Real.pi_pos] : |δ| ≤ Real.pi + Real.pi/2)
    rw [Real.cos_abs] at hnon
    exact hc.not_ge hnon
  have hsin' : |Real.sin δ| ≤ 2/R := by
    apply (le_div_iff₀ hR).mpr
    rw [← hsin,abs_mul,abs_of_pos hR,mul_comm] at hB
    exact hB
  have hh := abs_le.mp hhalf
  have hl := Real.arcsin_le_arcsin (abs_le.mp hsin').1
  have hu := Real.arcsin_le_arcsin (abs_le.mp hsin').2
  rw [Real.arcsin_neg, Real.arcsin_sin hh.1 hh.2] at hl
  rw [Real.arcsin_sin hh.1 hh.2] at hu
  rw [abs_sub_comm]
  exact abs_le.mpr ⟨hl,hu⟩

theorem angular_cell_estimate (σ ψ t x : ℝ) (hs : σ^2=1) (ht : 0 ≤ t)
    (hn : 0 < J.periodCount t) (hR : 2 < J.radius σ ψ t)
    (hx : x ∈ Ioo (-(Real.pi/2)) (Real.pi/2))
    (hx₁ : σ*J.toJacobiFull.endpointX σ ψ t = J.radius σ ψ t * Real.sin x)
    (hx₂ : σ*J.toJacobiFull.endpointY σ ψ t = -(J.radius σ ψ t * Real.cos x)) :
    let a := J.toJacobiFull.rotationAngle ψ
    let θ := J.toJacobiFull.endpointTheta ψ t
    let ε := Real.arcsin (2 / J.radius σ ψ t)
    |a-x| ≤ ε ∧ max |Real.sin x| |Real.sin (x-θ)| - ε ≤ J.k := by
  let F := J.toJacobiFull
  let a := F.rotationAngle ψ
  let b := F.rotationAngle (F.terminalPhase ψ t)
  let A := F.endpointW ψ t
  let B := J.transverse ψ t
  let R := J.radius σ ψ t
  have hd := J.endpoint_components σ ψ t
  have xeq : A*Real.sin a + B*Real.cos a = R*Real.sin x := by
    rw [hd.1, ← mul_assoc, ← sq,hs,one_mul] at hx₁; exact hx₁
  have yeq : -(A*Real.cos a) + B*Real.sin a = -(R*Real.cos x) := by
    rw [hd.2, ← mul_assoc, ← sq,hs,one_mul] at hx₂; exact hx₂
  have ca : R*Real.cos (x-a) = A := by
    rw [Real.cos_sub]
    linear_combination -Real.sin a * xeq + Real.cos a * yeq + A * Real.sin_sq_add_cos_sq a
  have sa : R*Real.sin (x-a) = B := by
    rw [Real.sin_sub]
    linear_combination -Real.cos a * xeq - Real.sin a * yeq + B * Real.sin_sq_add_cos_sq a
  have hA : 0 < A := lt_of_lt_of_le (mul_pos (by exact_mod_cast hn)
    (by unfold driftLength; linarith [J.E_lt_K])) (J.longitudinal_cell ψ t ht).1
  have hangle := angle_error (by dsimp [R]; linarith) hA
    (show a ∈ Icc _ _ from ⟨Real.neg_pi_div_two_le_arcsin _,Real.arcsin_le_pi_div_two _⟩)
    (Ioo_subset_Icc_self hx) ca sa ((J.transverse_bound ψ t).trans (by linarith [J.k_lt_one]))
  have hmod (u : ℝ) : |Real.sin (F.rotationAngle u)| ≤ J.k := by
    rw [F.sin_rotationAngle, abs_mul]
    change |J.k| * |J.s u| ≤ J.k
    rw [abs_of_pos J.k_pos]
    have h : |J.s u| ≤ 1 := abs_le.mpr ⟨by nlinarith [J.sc u,sq_nonneg (J.c u)],
      by nlinarith [J.sc u,sq_nonneg (J.c u)]⟩
    simpa using mul_le_mul_of_nonneg_left h J.k_pos.le
  have nearsin (p q : ℝ) : |Real.sin p| ≤ |p-q|+|Real.sin q| := by
    calc |Real.sin p| = |(Real.sin p-Real.sin q)+Real.sin q| := by rw [sub_add_cancel]
         _ ≤ _ := (abs_add_le ..).trans (add_le_add_left (Real.abs_sin_sub_sin_le p q) _)
  have h₁ := nearsin x a
  have h₂ := nearsin (x-F.endpointTheta ψ t) b
  rw [show x-F.endpointTheta ψ t-b = x-a by change x-(a-b)-b=x-a; ring] at h₂
  rw [abs_sub_comm x a] at h₁ h₂
  refine ⟨hangle,sub_le_iff_le_add.mpr (max_le ?_ ?_)⟩
  · linarith [hmod ψ]
  · linarith [hmod (F.terminalPhase ψ t)]

end JacobiCore

namespace JacobiConcrete.Floquet

private theorem physical_drift {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    (core k hk.1 hk.2).driftLength = length k := by
  change 4 * (K k - (full k hk.1 hk.2).E) = _
  rw [full_E]; rfl

/-- The bound on the actual integer period count, including the modulus
restriction obtained from the two observed headings. Here length takes k,
whereas the paper denotes the same quantity by L(k²). -/
theorem admissible_period_count {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (σ ψ t x : ℝ)
    (hs : σ^2=1) (ht : 0 ≤ t) :
    let J := core k hk.1 hk.2
    let F := full k hk.1 hk.2
    let n := ⌊t / period k⌋₊
    let R := J.radius σ ψ t
    let cut := max |Real.sin x| |Real.sin (x-F.endpointTheta ψ t)| - Real.arcsin (2/R)
    0 < n → 2 < R → x ∈ Ioo (-(Real.pi/2)) (Real.pi/2) →
    σ*F.endpointX σ ψ t = R*Real.sin x → σ*F.endpointY σ ψ t = -(R*Real.cos x) →
    0 < cut → (n : ℝ) ≤ R / length cut := by
  intro J F n R cut hn hR hx hX hY hc
  have ha := J.angular_cell_estimate σ ψ t x hs ht hn hR hx hX hY
  have hck : cut ≤ k := ha.2
  have hcut : cut ∈ Ioo (0:ℝ) 1 := ⟨hc,hck.trans_lt hk.2⟩
  have hm : StrictMonoOn length (Ioo (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact fun a h => (length_derivative h).1.continuousAt.continuousWithinAt
    · intro a h
      exact (length_derivative (interior_subset h)).2
  have hle := hm.monotoneOn hcut hk hck
  have hl : 0 < length cut := by
    rw [← physical_drift hcut]
    exact mul_pos (by norm_num) (sub_pos.mpr (core cut hcut.1 hcut.2).E_lt_K)
  have hr := (J.radial_cell_estimate σ ψ t hs ht hn hR).2
  change J.driftLength ≤ R / n at hr
  rw [physical_drift hk] at hr
  apply (le_div_iff₀ hl).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)).trans
    ((le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mp hr)

end JacobiConcrete.Floquet
