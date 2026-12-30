import SE2Conjugate.DisplacementBounds

noncomputable section
open Set

namespace SE2Inverse

/-- Recover both cosine coordinates and the common squared modulus.
Only the transverse coordinate C and the positive scale are divisors. -/
theorem inverse_coordinates (z D C h f g m : ℝ) (hh : h^2=1+z^2) (hC : C≠0) :
    (f-g=C/h ∧ f^2+(z/h)^2=m ∧ g^2+(D/h)^2=m) ↔
    f=(C^2+(D^2-z^2))/(2*C*h) ∧ g=(D^2-z^2-C^2)/(2*C*h) ∧
    m=(z^2+((C^2+(D^2-z^2))/(2*C))^2)/(1+z^2) := by
  have hn : h ≠ 0 := by intro he; rw [he] at hh; nlinarith [sq_nonneg z]
  have hH : 1+z^2 ≠ 0 := by positivity
  constructor
  · rintro ⟨hb,hm,hm'⟩
    have hd : (f-g)*(f+g)=(D^2-z^2)/h^2 := by
      linear_combination (norm := field_simp [hn] <;> ring) hm-hm'
    rw [hb] at hd
    have hg : g=(D^2-z^2-C^2)/(2*C*h) := by
      field_simp [hn,hC] at hd hb ⊢
      linear_combination (norm := ring) hd - C*hb
    have hf : f=(C^2+(D^2-z^2))/(2*C*h) := by rw [← sub_add_cancel f g,hb,hg]; field_simp; ring
    refine ⟨hf,hg,?_⟩
    rw [← hm,hf,← hh]
    field_simp; ring
  · rintro ⟨rfl,rfl,rfl⟩
    rw [← hh]
    constructor
    · field_simp; ring
    constructor <;> field_simp <;> ring

/-- The nonzero forward difference of canonical phases is in one period. -/
def forwardArc (P ψ v : ℝ) := v-ψ + if v<ψ then P else 0

theorem forwardArc_range {P ψ v : ℝ} (hψ : ψ ∈ Ico 0 P)
    (hv : v ∈ Ico 0 P) (hne : v≠ψ) : forwardArc P ψ v ∈ Ioo 0 P := by
  unfold forwardArc; split_ifs with h
  · constructor <;> linarith [hv.1,hψ.2]
  · constructor <;> linarith [lt_of_le_of_ne (le_of_not_gt h) hne.symm,hv.2,hψ.1]

end SE2Inverse

namespace JacobiCore
variable (J : JacobiCore)

/-- Period extension for an arbitrary residual time, with the original phase retained. -/
theorem longitudinal_add_periods (ψ t : ℝ) (n : ℕ) :
    J.toJacobiFull.endpointW ψ (t+n*J.physicalPeriod) =
      J.toJacobiFull.endpointW ψ t + n*J.driftLength := by
  let v := J.toJacobiFull.terminalPhase ψ t
  have hv : J.toJacobiFull.terminalPhase ψ (t+n*J.physicalPeriod) =
      v+2*(↑(2*n : ℕ) : ℝ)*J.K := by
    change ψ+(t+n*(4*(J.k*J.K)))/J.k = ψ+t/J.k+_
    push_cast; field_simp [J.k_pos.ne']; ring
  unfold JacobiFull.endpointW
  rw [hv]
  change (t+n*(4*(J.k*J.K)))/J.k+J.eps ψ-J.eps (v+2*↑(2*n : ℕ)*J.K) =
    t/J.k+J.eps ψ-J.eps v+n*(4*(J.K-J.E))
  rw [J.epsilon_periods]; push_cast; field_simp [J.k_pos.ne']; ring

/-- At fixed initial phase and modulus, N=n is equivalent to the observed
longitudinal displacement at exactly the reconstructed physical time. -/
theorem inverse_clock (ψ δ A : ℝ) (n : ℕ) (hδ : δ ∈ Ioo 0 (4*J.K)) :
    let t₀ := J.k*δ
    let T := t₀+n*J.physicalPeriod
    let Q₀ := J.toJacobiFull.endpointW ψ t₀
    0 < T ∧ J.periodCount T=n ∧
    ((A-Q₀)/J.driftLength=n ↔ J.toJacobiFull.endpointW ψ T=A) ∧
    ((A-Q₀)/J.driftLength=n → ∀ t, J.toJacobiFull.endpointW ψ t=A ↔ t=T) := by
  intro t₀ T Q₀
  have hP : 0 < J.physicalPeriod := mul_pos (by norm_num) (mul_pos J.k_pos J.K_pos)
  have ht₀ : 0<t₀ := mul_pos J.k_pos hδ.1
  have ht₁ : t₀<J.physicalPeriod := by
    have := mul_lt_mul_of_pos_left hδ.2 J.k_pos
    change J.k*δ<4*(J.k*J.K); linarith
  have ht : 0<T := add_pos_of_pos_of_nonneg ht₀ (mul_nonneg (Nat.cast_nonneg _) hP.le)
  have hn : J.periodCount T=n := by
    apply (Nat.floor_eq_iff (div_nonneg ht.le hP.le)).2
    exact ⟨(le_div_iff₀ hP).2 (by dsimp [T]; linarith),
      (div_lt_iff₀ hP).2 (by dsimp [T]; linarith)⟩
  have hL : J.driftLength ≠ 0 := (mul_pos (by norm_num) (sub_pos.mpr J.E_lt_K)).ne'
  have he : (A-Q₀)/J.driftLength=n ↔ J.toJacobiFull.endpointW ψ T=A := by
    rw [div_eq_iff hL,J.longitudinal_add_periods]
    dsimp [Q₀]; constructor <;> intro h <;> linarith
  refine ⟨ht,hn,he,?_⟩
  intro hi t
  rw [← he.mp hi]
  exact (J.endpointW_strict ψ).injective.eq_iff

end JacobiCore

namespace JacobiConcrete
open Real

theorem integral_full_turn {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    firstIntegral k (2*π) = 4*K k := by
  let f := weight k
  have hc := weight_continuous k hk.1 hk.2
  have hs : (fun x => f (π-x)) = f := by funext x; simp [f,weight,speed]
  have hp : (fun x => f (x+π)) = f := by funext x; simp [f,weight,speed]
  have h₁ := intervalIntegral.integral_comp_sub_left (a := 0) (b := π/2) f π
  rw [hs,sub_zero,show π-π/2=π/2 by ring] at h₁
  have h₂ := intervalIntegral.integral_comp_add_right (a := 0) (b := π) f π
  rw [hp,zero_add,← two_mul] at h₂
  have h₃ := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable 0 (π/2)) (hc.intervalIntegrable (π/2) π)
  have h₄ := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable 0 π) (hc.intervalIntegrable π (2*π))
  change (∫ x in (0:ℝ)..2*π, f x) = 4*(∫ x in (0:ℝ)..π/2, f x)
  dsimp only [f] at *
  linarith

/-- Unique representative of a signed sine-cosine pair on the phase circle.
The half-open domain includes phases where either coordinate is zero. -/
theorem signed_phase {k s c : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hu : s^2+c^2=k^2) :
    ∃! ψ, ψ ∈ Ico 0 (4*K k) ∧ k*sn k hk.1 hk.2 ψ=s ∧ k*cn k hk.1 hk.2 ψ=c := by
  let S := s/k
  let C := c/k
  have unit : S^2+C^2=1 := by dsimp [S,C]; field_simp [hk.1.ne']; linarith
  have hC : -1≤C ∧ C≤1 := by constructor <;> nlinarith [sq_nonneg S]
  let α := arccos C
  have hc : cos α=C := cos_arccos hC.1 hC.2
  have hs : sin α=|S| := by
    rw [show sin α=√(1-C^2) from sin_arccos C,show 1-C^2=S^2 by linarith,Real.sqrt_sq_eq_abs]
  let φ := if 0≤S then α else 2*π-α
  have hφ : φ ∈ Ico 0 (2*π) ∧ sin φ=S ∧ cos φ=C := by
    dsimp only [φ]; split_ifs with h
    · exact ⟨⟨arccos_nonneg _,by linarith [arccos_le_pi C,pi_pos]⟩,
        hs.trans (abs_of_nonneg h),hc⟩
    · have hlt : C<1 := by nlinarith [sq_pos_of_neg (lt_of_not_ge h)]
      refine ⟨⟨by linarith [arccos_le_pi C,pi_pos],by linarith [arccos_pos.mpr hlt]⟩,?_,?_⟩
      · simp [Real.sin_sub,hs,abs_of_neg (lt_of_not_ge h)]
      · simp [Real.cos_sub,hc]
  let F := firstIntegral k
  have hm := firstIntegral_strictMono k hk.1 hk.2
  have hF (x : ℝ) : F x ∈ Ico 0 (4*K k) ↔ x ∈ Ico 0 (2*π) := by
    change 0 ≤ firstIntegral k x ∧ firstIntegral k x < 4*K k ↔ _
    rw [← firstIntegral_zero k, ← integral_full_turn hk, hm.le_iff_le,hm.lt_iff_lt, firstIntegral_zero]; rfl
  refine ⟨F φ, ⟨(hF _).2 hφ.1,?_,?_⟩,?_⟩
  · change k * sin (amplitude k hk.1 hk.2 (firstIntegral k φ)) = s
    rw [amplitude_integral,hφ.2.1]; dsimp [S]; field_simp [hk.1.ne']
  · change k * cos (amplitude k hk.1 hk.2 (firstIntegral k φ)) = c
    rw [amplitude_integral,hφ.2.2]; dsimp [C]; field_simp [hk.1.ne']
  · rintro p ⟨hI,hp,hq⟩
    let β := amplitude k hk.1 hk.2 p
    have hβ : β ∈ Ico 0 (2*π) := (hF _).mp (by rwa [show F β=p from integral_amplitude ..])
    have hsin : sin β = sin φ := by rw [hφ.2.1]; apply (eq_div_iff hk.1.ne').2; exact (mul_comm ..).trans hp
    have hcos : cos β = cos φ := by rw [hφ.2.2]; apply (eq_div_iff hk.1.ne').2; exact (mul_comm ..).trans hq
    have eq := Real.Angle.cos_sin_inj hcos hsin
    haveI : Fact (0 < 2*π) := ⟨by positivity⟩
    have he : β=φ := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2*π) (a := 0)
      (by simpa using hβ) (by simpa using hφ.1)).mp eq
    exact (integral_amplitude k hk.1 hk.2 p).symm.trans (congrArg F he)

end JacobiConcrete

namespace SE2Inverse
open Real JacobiConcrete

/-- All quantities below are computed from the target and a trial value z. -/
structure Trial where
  x : ℝ
  y : ℝ
  θ : ℝ
  z : ℝ

namespace Trial
variable (I : Trial)
def h := √(1+I.z^2)
def C := I.x+I.y*I.z
def D := I.z*cos I.θ-sin I.θ
def A := (I.x*I.z-I.y)/I.h
def B := I.C/I.h
def f := (I.C^2+(I.D^2-I.z^2))/(2*I.C*I.h)
def g := (I.D^2-I.z^2-I.C^2)/(2*I.C*I.h)
def m := (I.z^2+((I.C^2+(I.D^2-I.z^2))/(2*I.C))^2)/(1+I.z^2)
def Admissible := I.C≠0 ∧ 0<cos I.θ+I.z*sin I.θ ∧ 0<I.x*I.z-I.y ∧ I.m∈Ioo 0 1

theorem h_pos : 0<I.h := by unfold h; positivity

theorem data_spec (hC : I.C≠0) :
    I.f-I.g=I.B ∧ I.f^2+(I.z/I.h)^2=I.m ∧ I.g^2+(I.D/I.h)^2=I.m :=
  (inverse_coordinates I.z I.D I.C I.h I.f I.g I.m (Real.sq_sqrt (by positivity)) hC).2
    ⟨rfl,rfl,rfl⟩

theorem modulus_mem (ha : I.Admissible) : √I.m ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.sqrt_pos.mpr ha.2.2.2.1,by simpa using Real.sqrt_lt_sqrt ha.2.2.2.1.le ha.2.2.2.2⟩

/-- Two uniquely determined canonical phases, including either cosine zero. -/
theorem phases (ha : I.Admissible) :
    let k := √I.m
    let hk := I.modulus_mem ha
    ∃! p : ℝ × ℝ, p.1 ∈ Ico 0 (4*K k) ∧ p.2 ∈ Ico 0 (4*K k) ∧ p.1 ≠ p.2 ∧
      k*sn k hk.1 hk.2 p.1=I.z/I.h ∧ k*cn k hk.1 hk.2 p.1=I.f ∧
      k*sn k hk.1 hk.2 p.2=I.D/I.h ∧ k*cn k hk.1 hk.2 p.2=I.g := by
  intro k hk
  obtain ⟨hB,hf,hg⟩ := I.data_spec ha.1
  have hm : k^2=I.m := Real.sq_sqrt ha.2.2.2.1.le
  obtain ⟨p,⟨hp,hps,hpc⟩,up⟩ := signed_phase hk (s := I.z/I.h) (c := I.f) (by linarith)
  obtain ⟨q,⟨hq,hqs,hqc⟩,uq⟩ := signed_phase hk (s := I.D/I.h) (c := I.g) (by linarith)
  have hn : p≠q := by
    rintro rfl
    have := div_ne_zero ha.1 I.h_pos.ne'
    change I.f-I.g=I.C/I.h at hB
    rw [← hpc, ← hqc, sub_self] at hB
    exact this hB.symm
  exact ⟨(p,q),⟨hp,hq,hn,hps,hpc,hqs,hqc⟩,fun r ⟨hl,hr,_,h₁,h₂,h₃,h₄⟩ =>
    Prod.ext (up _ ⟨hl,h₁,h₂⟩) (uq _ ⟨hr,h₃,h₄⟩)⟩

end Trial
end SE2Inverse

namespace JacobiCore
variable (J : JacobiCore)

/-- Period extension for the recovered endpoint phase, retaining the wrap
exactly when the canonical terminal representative precedes the initial one. -/
theorem inverse_terminal (ψ v : ℝ) (n : ℕ) :
    let δ := SE2Inverse.forwardArc (4*J.K) ψ v
    let T := J.k*δ+n*J.physicalPeriod
    let u := J.toJacobiFull.terminalPhase ψ T
    J.s u=J.s v ∧ J.c u=J.c v ∧
    J.toJacobiFull.endpointW ψ (J.k*δ) =
      δ-J.eps v+J.eps ψ-(if v<ψ then 4*J.E else 0) := by
  intro δ T u
  let w : ℕ := if v<ψ then 1 else 0
  have hd : δ=v-ψ+(w:ℝ)*(4*J.K) := by
    dsimp [δ,SE2Inverse.forwardArc,w]; split_ifs <;> simp
  have hu : u=v+2*(↑(2*(n+w) : ℕ):ℝ)*J.K := by
    change ψ+(J.k*δ+n*(4*(J.k*J.K)))/J.k=_
    rw [hd]; push_cast; field_simp [J.k_pos.ne']; ring
  have hv : J.toJacobiFull.terminalPhase ψ (J.k*δ) = v+2*(↑(2*w : ℕ):ℝ)*J.K := by
    change ψ+J.k*δ/J.k=_
    rw [hd]; push_cast; field_simp [J.k_pos.ne']; ring
  refine ⟨?_,?_,?_⟩
  · rw [hu,J.s_shift_n]; simp [pow_mul]
  · rw [hu,J.c_shift_n]; simp [pow_mul]
  · unfold JacobiFull.endpointW; rw [hv]
    change J.k*δ/J.k + J.eps ψ - J.eps _ = _
    rw [J.epsilon_periods]
    dsimp [w]; split_ifs <;> push_cast <;> field_simp [J.k_pos.ne'] <;> ring

end JacobiCore

namespace SE2Inverse.Trial
open Real JacobiConcrete
variable (I : Trial)

/-- The guard on the inverse selects the principal terminal angle. -/
theorem terminal_angle_mem (ha : I.Admissible) (hθ : |I.θ|<π) :
    arctan I.z-I.θ ∈ Ioo (-(π/2)) (π/2) := by
  let a := arctan I.z
  have h₁ := arctan_mem_Ioo I.z
  have h₂ := abs_lt.mp hθ
  have hc : 0<cos (a-I.θ) := by
    have H : cos (a-I.θ)=(cos I.θ+I.z*sin I.θ)/I.h := by
      rw [cos_sub,show cos a=1/I.h from cos_arctan _,show sin a=I.z/I.h from sin_arctan _]; ring
    rw [H]; exact div_pos ha.2.1 I.h_pos
  constructor
  · by_contra! h
    have H := cos_nonpos_of_pi_div_two_le_of_le
      (by dsimp [a]; linarith : π/2 ≤ -(a-I.θ))
      (by dsimp [a]; linarith [h₁.1,h₂.2] : -(a-I.θ) ≤ π+π/2)
    rw [cos_neg] at H; exact hc.not_ge H
  · by_contra! h
    exact hc.not_ge (cos_nonpos_of_pi_div_two_le_of_le h (by dsimp [a]; linarith [h₁.2,h₂.1]))

/-- An admissible trial and an integer longitudinal intersection reconstruct
the actual spatial target and heading with the correct physical period count. -/
theorem reconstruct (ha : I.Admissible) (hθ : |I.θ|<π) :
    let k := √I.m
    let hk := I.modulus_mem ha
    let J := core k hk.1 hk.2
    let F := J.toJacobiFull
    ∃ ψ v, ψ ∈ Ico 0 (4*K k) ∧ v ∈ Ico 0 (4*K k) ∧ tan (F.rotationAngle ψ)=I.z ∧
      k*J.s ψ=I.z/I.h ∧ k*J.c ψ=I.f ∧ k*J.s v=I.D/I.h ∧ k*J.c v=I.g ∧
      ∀ n : ℕ, let δ := forwardArc (4*J.K) ψ v
               let Q := δ-J.eps v+J.eps ψ-(if v<ψ then 4*J.E else 0)
               let T := k*δ+n*J.physicalPeriod
               (I.A-Q)/J.driftLength=n →
               0<T ∧ J.periodCount T=n ∧ F.endpointX 1 ψ T=I.x ∧
               F.endpointY 1 ψ T=I.y ∧ F.endpointTheta ψ T=I.θ ∧
               (∀ t, F.endpointX 1 ψ t=I.x → F.endpointY 1 ψ t=I.y → t=T) := by
  intro k hk J F
  obtain ⟨⟨ψ,v⟩,⟨hψ,hv,hne,hps,hpc,hvs,hvc⟩,_⟩ := I.phases ha
  change k*J.s ψ=I.z/I.h at hps
  change k*J.c ψ=I.f at hpc
  change k*J.s v=I.D/I.h at hvs
  change k*J.c v=I.g at hvc
  let a := arctan I.z
  have hsa : sin a=I.z/I.h := sin_arctan _
  have hca : cos a=1/I.h := cos_arctan _
  have hsb : sin (a-I.θ)=I.D/I.h := by rw [sin_sub,hsa,hca]; unfold D; ring
  have hang : F.rotationAngle ψ=a := by
    change arcsin (k*J.s ψ)=a
    rw [hps,← hsa]; exact arcsin_sin (arctan_mem_Ioo _).1.le (arctan_mem_Ioo _).2.le
  have hA (t : ℝ) (hx : F.endpointX 1 ψ t=I.x) (hy : F.endpointY 1 ψ t=I.y) :
      F.endpointW ψ t=I.A := by
    obtain ⟨ex,ey⟩ := J.endpoint_components 1 ψ t
    rw [hang,one_mul] at ex ey
    have H : F.endpointW ψ t=I.x*sin a-I.y*cos a := by
      rw [← hx,← hy,ex,ey]
      linear_combination -(F.endpointW ψ t)*sin_sq_add_cos_sq a
    rw [H,hsa,hca]; unfold A; ring
  refine ⟨ψ,v,hψ,hv,by rw [hang]; exact tan_arctan _,hps,hpc,hvs,hvc,?_⟩
  intro n δ Q T hi
  obtain ⟨hs,hc,he⟩ := J.inverse_terminal ψ v n
  change F.endpointW ψ (k*δ)=Q at he
  change J.s (F.terminalPhase ψ T)=J.s v at hs
  change J.c (F.terminalPhase ψ T)=J.c v at hc
  have hδ : δ ∈ Ioo 0 (4*J.K) := forwardArc_range hψ hv (Ne.symm hne)
  obtain ⟨ht,hn,hw,hu⟩ := J.inverse_clock ψ δ I.A n hδ
  have hi' : (I.A-F.endpointW ψ (k*δ))/J.driftLength=n := by rw [he]; exact hi
  have hw' := hw.mp hi'
  change F.endpointW ψ T=I.A at hw'
  have hb : J.transverse ψ T=I.B := by
    change k*(J.c ψ - J.c (F.terminalPhase ψ T))=I.B
    rw [hc,mul_sub,hpc,hvc]; exact (I.data_spec ha.1).1
  obtain ⟨ex,ey⟩ := J.endpoint_components 1 ψ T
  change J.toJacobiFull.endpointW ψ T=I.A at hw'
  rw [hang,hsa,hca,one_mul,hb,hw'] at ex ey
  have hsq : I.h^2=1+I.z^2 := sq_sqrt (by positivity)
  have exy : I.A*(I.z/I.h)+I.B*(1/I.h)=I.x ∧
      -(I.A*(1/I.h))+I.B*(I.z/I.h)=I.y := by
    unfold A B C; constructor <;> field_simp [I.h_pos.ne'] <;> nlinarith only [congrArg (fun r : ℝ => I.x*r) hsq, congrArg (fun r : ℝ => I.y*r) hsq]
  refine ⟨ht,hn,ex.trans exy.1,ey.trans exy.2,?_,fun t hx hy => (hu hi' t).mp (hA t hx hy)⟩
  change F.rotationAngle ψ - arcsin (k*J.s (F.terminalPhase ψ T))=I.θ
  have hh := I.terminal_angle_mem ha hθ
  rw [hang,hs,hvs,← hsb,arcsin_sin hh.1.le hh.2.le]; ring

end SE2Inverse.Trial

namespace JacobiCore
open SE2Inverse
variable (J : JacobiCore)

/-- From an actual time recover the canonical terminal representative,
retaining the period index even across the phase cut. -/
theorem recover_arc {ψ t : ℝ} (hψ : ψ ∈ Ico 0 (4*J.K)) (ht : 0<t)
    (hθ : J.toJacobiFull.endpointTheta ψ t≠0) :
    let n := J.periodCount t
    ∃ v ∈ Ico 0 (4*J.K), v≠ψ ∧
      t=J.k*forwardArc (4*J.K) ψ v+n*J.physicalPeriod := by
  intro n
  let P := J.physicalPeriod
  have hp : 0<P := mul_pos (by norm_num) (mul_pos J.k_pos J.K_pos)
  have hlo : (n:ℝ)*P≤t := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg ht.le hp.le))
  have hhi : t<((n:ℝ)+1)*P := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have hne : t≠(n:ℝ)*P := by
    intro he
    have H := J.residual_pos_of_heading_ne_zero ψ t ht.le hθ
    change (n:ℝ)*J.driftLength < J.toJacobiFull.endpointW ψ t at H
    rw [he,J.longitudinal_period] at H
    exact lt_irrefl _ H
  let d := (t-n*P)/J.k
  have hd : 0<d := div_pos (sub_pos.mpr (lt_of_le_of_ne hlo hne.symm)) J.k_pos
  have hdp : d<4*J.K := by
    apply (div_lt_iff₀ J.k_pos).mpr
    change t<(↑n+1)*(4*(J.k*J.K)) at hhi
    change t-n*(4*(J.k*J.K))<4*J.K*J.k
    linarith
  have ht' : t=J.k*d+n*P := by dsimp [d]; field_simp [J.k_pos.ne']; ring
  by_cases h : ψ+d<4*J.K
  · refine ⟨ψ+d,⟨by linarith [hψ.1],h⟩,by linarith,?_⟩
    rwa [forwardArc,if_neg (by linarith : ¬ ψ+d<ψ),add_sub_cancel_left,add_zero]
  · have hv : ψ+d-4*J.K<ψ := by linarith
    refine ⟨ψ+d-4*J.K,⟨by linarith,by linarith [hψ.2]⟩,hv.ne,?_⟩
    simpa only [forwardArc,if_pos hv,show ψ+d-4*J.K-ψ+4*J.K=d by ring] using ht'

end JacobiCore

namespace SE2Inverse.Trial
open Real JacobiConcrete
variable (I : Trial)

/-- Every actual off-seam positive-sign source in the canonical initial
phase interval yields an admissible trial with the original squared modulus,
both canonical phase pairs and its actual nonnegative integer intersection. -/
theorem exhaust {k ψ t : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (ht : 0<t)
    (hψ : ψ ∈ Ico 0 (4*K k)) (hθ : I.θ≠0) :
    let J := core k hk.1 hk.2
    let F := J.toJacobiFull
    I.x=F.endpointX 1 ψ t → I.y=F.endpointY 1 ψ t →
    I.θ=F.endpointTheta ψ t → I.z=tan (F.rotationAngle ψ) → J.transverse ψ t ≠ 0 →
    I.Admissible ∧ I.m=k^2 ∧ ∃ v ∈ Ico 0 (4*K k),
      k*J.s ψ=I.z/I.h ∧ k*J.c ψ=I.f ∧ k*J.s v=I.D/I.h ∧ k*J.c v=I.g ∧
      let δ := forwardArc (4*J.K) ψ v
      let Q := δ-J.eps v+J.eps ψ-(if v<ψ then 4*J.E else 0)
      let n := J.periodCount t
      t=k*δ+n*J.physicalPeriod ∧ (I.A-Q)/J.driftLength=n := by
  intro J F hx hy hhead hz hoff
  let u := F.terminalPhase ψ t
  let a := F.rotationAngle ψ
  let b := F.rotationAngle u
  have hba : a-I.θ=b := by change I.θ=a-b at hhead; linarith
  have harg (p : ℝ) : F.rotationAngle p ∈ Ioo (-(π/2)) (π/2) := by
    have H := F.modulus_sine_mem p
    exact ⟨neg_pi_div_two_lt_arcsin.mpr H.1,arcsin_lt_pi_div_two.mpr H.2⟩
  have haz : arctan I.z=a := by rw [hz]; exact arctan_tan (harg ψ).1 (harg ψ).2
  have hsa : sin a=I.z/I.h := haz ▸ sin_arctan I.z
  have hca : cos a=1/I.h := haz ▸ cos_arctan I.z
  have hsb : sin b=I.D/I.h := by rw [← hba,sin_sub,hsa,hca]; unfold D; ring
  have hguard : 0<cos I.θ+I.z*sin I.θ := by
    have H : cos b=(cos I.θ+I.z*sin I.θ)/I.h := by
      rw [← hba,cos_sub,hsa,hca]; ring
    exact (div_pos_iff_of_pos_right I.h_pos).1 (H ▸ cos_pos_of_mem_Ioo (harg u))
  have hs₀ : k*J.s ψ=I.z/I.h := (F.sin_rotationAngle ψ).symm.trans hsa
  have hs₁ : k*J.s u=I.D/I.h := (F.sin_rotationAngle u).symm.trans hsb
  obtain ⟨ex,ey⟩ := J.endpoint_components 1 ψ t
  rw [← hx,one_mul] at ex
  rw [← hy,one_mul] at ey
  have hA : I.A=F.endpointW ψ t := by
    calc I.A=I.x*sin a-I.y*cos a := by rw [hsa,hca]; unfold A; ring
         _ = _ := by rw [ex,ey]; linear_combination (F.endpointW ψ t)*sin_sq_add_cos_sq a
  have hB : k*J.c ψ-k*J.c u=I.C/I.h := by
    have H : I.x*cos a+I.y*sin a=J.transverse ψ t := by
      rw [ex,ey]; linear_combination (J.transverse ψ t)*sin_sq_add_cos_sq a
    rw [hsa,hca] at H
    change _=k*(J.c ψ-J.c u) at H
    unfold C; linear_combination (norm := ring) -H
  have hC : I.C≠0 := by
    intro he
    apply hoff
    change k*(J.c ψ-J.c u)=0
    rw [mul_sub,hB,he,zero_div]
  have unit (v : ℝ) : (k*J.c v)^2+(k*J.s v)^2=k^2 := by
    linear_combination k^2*J.sc v
  obtain ⟨hf,hg,hm⟩ := (inverse_coordinates I.z I.D I.C I.h (k*J.c ψ) (k*J.c u) (k^2)
    (sq_sqrt (by positivity)) hC).1 ⟨hB,hs₀ ▸ unit ψ,hs₁ ▸ unit u⟩
  change k*J.c ψ=I.f at hf
  change k*J.c u=I.g at hg
  change k^2=I.m at hm
  have hpos := J.endpointW_strict ψ ht
  change F.endpointW ψ 0 < F.endpointW ψ t at hpos
  have hzero : F.endpointW ψ 0=0 := by simp [JacobiFull.endpointW,JacobiFull.terminalPhase]
  rw [hzero,← hA] at hpos
  refine ⟨⟨hC,hguard,(div_pos_iff_of_pos_right I.h_pos).1 hpos,hm ▸
    (show k^2∈Ioo (0:ℝ) 1 from ⟨sq_pos_of_pos hk.1,by nlinarith [hk.1,hk.2]⟩)⟩,hm.symm,?_⟩
  obtain ⟨v,hv,hne,htime⟩ := J.recover_arc hψ ht (hhead ▸ hθ)
  let n := J.periodCount t
  let δ := forwardArc (4*J.K) ψ v
  obtain ⟨hs,hc,he⟩ := J.inverse_terminal ψ v n
  change J.s (F.terminalPhase ψ (k*δ+n*J.physicalPeriod))=J.s v at hs
  change J.c (F.terminalPhase ψ (k*δ+n*J.physicalPeriod))=J.c v at hc
  change t=k*δ+n*J.physicalPeriod at htime
  rw [← htime] at hs hc
  refine ⟨v,hv,hs₀,hf,(congrArg (k*·) hs).symm.trans hs₁,(congrArg (k*·) hc).symm.trans hg,htime,?_⟩
  have H := (J.inverse_clock ψ δ I.A n (forwardArc_range hψ hv hne)).2.2.1
  have eq : F.endpointW ψ (k*δ+n*J.physicalPeriod)=I.A := htime ▸ hA.symm
  have hi := H.mpr eq
  change (I.A-F.endpointW ψ (k*δ))/J.driftLength=↑n at hi
  change F.endpointW ψ (k*δ)=_ at he
  rwa [he] at hi

end SE2Inverse.Trial

namespace JacobiCore
variable (J : JacobiCore)

theorem inverse_sign (ψ t x y θ : ℝ) :
    let F := J.toJacobiFull
    (F.endpointX (-1) ψ t=x ∧ F.endpointY (-1) ψ t=y ∧ F.endpointTheta ψ t=θ) ↔
    (F.endpointX 1 ψ t= -x ∧ F.endpointY 1 ψ t= -y ∧ F.endpointTheta ψ t=θ) := by
  intro F
  have hx : F.endpointX (-1) ψ t = -F.endpointX 1 ψ t := by unfold JacobiFull.endpointX; ring
  have hy : F.endpointY (-1) ψ t = -F.endpointY 1 ψ t := by unfold JacobiFull.endpointY; ring
  rw [hx,hy,neg_eq_iff_eq_neg,neg_eq_iff_eq_neg]

theorem inverse_endpoint_periodic (σ t : ℝ) :
    Function.Periodic (fun ψ => (J.toJacobiFull.endpointX σ ψ t,
      J.toJacobiFull.endpointY σ ψ t,J.toJacobiFull.endpointTheta ψ t)) (4*J.K) := by
  intro ψ
  let F := J.toJacobiFull
  let v := F.terminalPhase ψ t
  have shift (x : ℝ) : J.s (x+4*J.K)=J.s x ∧ J.c (x+4*J.K)=J.c x ∧
      J.eps (x+4*J.K)=J.eps x+4*J.E := by
    have H := J.s_shift_n 2 x
    have G := J.c_shift_n 2 x
    have E := J.epsilon_periods 2 x
    norm_num at H G E
    exact ⟨H,G,E⟩
  have hψ := shift ψ
  have hv := shift v
  have hp : F.terminalPhase (ψ+4*J.K) t = v+4*J.K := by
    change ψ+4*J.K+t/J.k=ψ+t/J.k+4*J.K; ring
  have a : F.rotationAngle (ψ+4*J.K)=F.rotationAngle ψ :=
    congrArg (fun s => Real.arcsin (J.k*s)) hψ.1
  have b : F.rotationAngle (F.terminalPhase (ψ+4*J.K) t)=F.rotationAngle v := by
    rw [hp]; exact congrArg (fun s => Real.arcsin (J.k*s)) hv.1
  have W : F.endpointW (ψ+4*J.K) t=F.endpointW ψ t := by
    unfold JacobiFull.endpointW; rw [hp]
    change t/J.k+J.eps (ψ+4*J.K)-J.eps (v+4*J.K)=t/J.k+J.eps ψ-J.eps v
    rw [hψ.2.2,hv.2.2]; ring
  have B : J.transverse (ψ+4*J.K) t=J.transverse ψ t := by
    unfold transverse
    rw [hp,hψ.2.1,hv.2.1]
  obtain ⟨X,Y⟩ := J.endpoint_components σ (ψ+4*J.K) t
  obtain ⟨X',Y'⟩ := J.endpoint_components σ ψ t
  change (_,_,F.rotationAngle (ψ+4*J.K)-F.rotationAngle (F.terminalPhase (ψ+4*J.K) t)) =
      (_,_,F.rotationAngle ψ-F.rotationAngle v)
  rw [X,Y,X',Y',a,b,W,B]

end JacobiCore

namespace SE2Inverse
open JacobiConcrete

/-- Canonical source representative on the positive rotating branch. -/
@[ext] structure Source where
  k : ℝ
  ψ : ℝ
  t : ℝ
  modulus_mem : k ∈ Ioo 0 1
  phase_mem : ψ ∈ Ico 0 (4*K k)
  time_pos : 0<t

def Source.hits (s : Source) (I : Trial) : Prop :=
  let J := core s.k s.modulus_mem.1 s.modulus_mem.2
  let F := J.toJacobiFull
  I.x=F.endpointX 1 s.ψ s.t ∧ I.y=F.endpointY 1 s.ψ s.t ∧
  I.θ=F.endpointTheta s.ψ s.t ∧ I.z=Real.tan (F.rotationAngle s.ψ) ∧ J.transverse s.ψ s.t≠0

theorem Trial.unique_source {I : Trial} (hθ : I.θ≠0) {s r : Source}
    (hs : s.hits I) (hr : r.hits I) : s=r := by
  obtain ⟨k,p,t,hk,hp,ht⟩ := s
  obtain ⟨l,q,u,hl,hq,hu⟩ := r
  obtain ⟨xs,ys,θs,zs,bs⟩ := hs
  obtain ⟨xr,yr,θr,zr,br⟩ := hr
  obtain ⟨ha,hm,_,_,hps,hpc,_⟩ := I.exhaust hk ht hp hθ xs ys θs zs bs
  obtain ⟨_,hlm,_,_,hqs,hqc,_⟩ := I.exhaust hl hu hq hθ xr yr θr zr br
  obtain rfl : k=l := by nlinarith [hk.1,hl.1]
  have H := signed_phase hk (s := I.z/I.h) (c := I.f) (by linarith [(I.data_spec ha.1).2.1])
  obtain rfl : p=q := H.unique ⟨hp,hps,hpc⟩ ⟨hq,hqs,hqc⟩
  let J := core k hk.1 hk.2
  let F := J.toJacobiFull
  have hx : F.endpointX 1 p t=F.endpointX 1 p u := xs.symm.trans xr
  have hy : F.endpointY 1 p t=F.endpointY 1 p u := ys.symm.trans yr
  obtain ⟨x₁,y₁⟩ := J.endpoint_components 1 p t
  obtain ⟨x₂,y₂⟩ := J.endpoint_components 1 p u
  rw [x₁,x₂,one_mul,one_mul] at hx
  rw [y₁,y₂,one_mul,one_mul] at hy
  have hw : F.endpointW p t=F.endpointW p u := by
    linear_combination Real.sin (F.rotationAngle p)*hx - Real.cos (F.rotationAngle p)*hy -
      (F.endpointW p t - F.endpointW p u)*Real.sin_sq_add_cos_sq (F.rotationAngle p)
  obtain rfl := (J.endpointW_strict p).injective hw
  rfl

end SE2Inverse

namespace SE2Inverse
open JacobiConcrete

/-- Scalar intersection defined only in terms of trial data and canonical phases. -/
def Trial.intersection (I : Trial) (n : ℕ) : Prop :=
  ∃ ha : I.Admissible, let k := √I.m
    let hk := I.modulus_mem ha
    let J := core k hk.1 hk.2
    ∃ ψ v, ψ ∈ Ico 0 (4*K k) ∧ v ∈ Ico 0 (4*K k) ∧
      k*J.s ψ=I.z/I.h ∧ k*J.c ψ=I.f ∧ k*J.s v=I.D/I.h ∧ k*J.c v=I.g ∧
      (I.A-(forwardArc (4*J.K) ψ v-J.eps v+J.eps ψ-(if v<ψ then 4*J.E else 0)))/J.driftLength=n

/-- Off the seam, the scalar equation in cell n is equivalent to existence of
exactly one canonical positive-sign rotating source in that actual cell. -/
theorem Trial.intersection_iff_unique (I : Trial) (n : ℕ) (hθ : I.θ≠0) (hbound : |I.θ|<Real.pi) :
    I.intersection n ↔ ∃! s : Source, s.hits I ∧
      (core s.k s.modulus_mem.1 s.modulus_mem.2).periodCount s.t=n := by
  constructor
  · rintro ⟨ha,p,q,hp,hq,hps,hpc,hqs,hqc,hi⟩
    let k := √I.m
    have hk := I.modulus_mem ha
    let J := core k hk.1 hk.2
    obtain ⟨ψ,v,hψ,hv,hz,h₁,h₂,h₃,h₄,hr⟩ := I.reconstruct ha hbound
    have hs := signed_phase hk (s := I.z/I.h) (c := I.f)
      (by rw [Real.sq_sqrt ha.2.2.2.1.le]; linarith [(I.data_spec ha.1).2.1])
    have hc := signed_phase hk (s := I.D/I.h) (c := I.g)
      (by rw [Real.sq_sqrt ha.2.2.2.1.le]; linarith [(I.data_spec ha.1).2.2])
    obtain rfl : p=ψ := hs.unique ⟨hp,hps,hpc⟩ ⟨hψ,h₁,h₂⟩
    obtain rfl : q=v := hc.unique ⟨hq,hqs,hqc⟩ ⟨hv,h₃,h₄⟩
    let δ := forwardArc (4*J.K) p q
    let T := k*δ+n*J.physicalPeriod
    obtain ⟨ht,hn,hx,hy,hθ',_⟩ := hr n hi
    let s : Source := ⟨k,p,T,hk,hp,ht⟩
    have hit : s.hits I := by
      refine ⟨hx.symm,hy.symm,hθ'.symm,hz.symm,?_⟩
      have h := (J.inverse_terminal p q n).2.1
      change J.c (J.toJacobiFull.terminalPhase p T)=J.c q at h
      change k*(J.c p-J.c (J.toJacobiFull.terminalPhase p T))≠0
      rw [h,mul_sub,hpc,hqc,(I.data_spec ha.1).1]
      exact div_ne_zero ha.1 I.h_pos.ne'
    exact ⟨s,⟨hit,hn⟩,fun r h => I.unique_source hθ h.1 hit⟩
  · rintro ⟨⟨k,p,t,hk,hp,ht⟩,⟨⟨hx,hy,hθ',hz,hoff⟩,hn⟩,_⟩
    obtain ⟨ha,hm,v,hv,hps,hpc,hvs,hvc,_,hi⟩ := I.exhaust hk ht hp hθ hx hy hθ' hz hoff
    have he : √I.m=k := by rw [hm,Real.sqrt_sq hk.1.le]
    subst k
    exact ⟨ha,p,v,hp,hv,hps,hpc,hvs,hvc,hi.trans (by exact_mod_cast hn)⟩

end SE2Inverse
