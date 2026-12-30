import SE2Conjugate.ZeroHeadingRayDrift
import SE2Conjugate.ZeroHeadingIndexBounds
import SE2Conjugate.ZeroWindingPhysical

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set

/-- Rounding and the integer threshold corrections cost a bounded number
of sources, including when both thresholds are integral. -/
private theorem floor_count_error {S M : ℝ} (s : 0 ≤ S) (m : S ≤ M) :
    let T := 2*⌊S⌋₊+2*⌊M⌋₊ - 2*(if (⌊S⌋₊:ℝ)=S then 1 else 0) - (if (⌊M⌋₊:ℝ)=M then 1 else 0)
    |((1+T:ℕ):ℝ)-4*S| ≤ 2*(M-S)+6 := by
  intro T
  have a : 1+T ≤ 1+2*⌊S⌋₊+2*⌊M⌋₊ := by dsimp [T]; omega
  have b : 2*⌊S⌋₊+2*⌊M⌋₊ ≤ (1+T)+2 := by dsimp [T]; split_ifs <;> omega
  have A : ((1+T:ℕ):ℝ) ≤ 1+2*(⌊S⌋₊:ℝ)+2*(⌊M⌋₊:ℝ) := by exact_mod_cast a
  have B : 2*(⌊S⌋₊:ℝ)+2*(⌊M⌋₊:ℝ) ≤ ((1+T:ℕ):ℝ)+2 := by exact_mod_cast b
  apply abs_le.mpr
  constructor <;> linarith [Nat.floor_le s,Nat.floor_le (s.trans m),Nat.lt_floor_add_one S,Nat.lt_floor_add_one M]

/-- At fixed absolute horizontal direction cosine, the physical count differs
from distance divided by K−E by a constant depending only on the direction. -/
theorem physical_zero_ray_count {ν : ℝ} (hν : ν ∈ Ioo (0:ℝ) 1) :
    ∃ C R : ℝ, 0<C ∧ 0<R ∧ ∀ x y ρ : ℝ, x≠0 → y≠0 → R≤ρ →
      ρ^2=(|y|/2)^2+(|x|/2)^2 → (|x|/2)/ρ=ν →
      ∃ N : ℕ, {z | Winding.physicalWindingSource x y 0 0 z}.encard=(N:ℕ∞) ∧
        |(N:ℝ)-2*ρ/(K ν-Floquet.E ν)| ≤ C := by
  obtain ⟨B,R,hB,hR,cap⟩ := ray_reciprocal_drift_bound hν
  refine ⟨2*(B+1)+6,R,by positivity,hR,?_⟩
  intro x y ρ hx hy large rad direction
  let u := |y|/2
  let v := |x|/2
  have hu : 0<u := half_pos (abs_pos.mpr hy)
  have hv : 0<v := half_pos (abs_pos.mpr hx)
  have hp := hR.trans_le large
  have radius : sqrt (u^2+v^2)=ρ := by rw [←rad,sqrt_sq hp.le]
  let S := ρ/(2*(K ν-Floquet.E ν))
  let M := inverseMaximum u v
  obtain ⟨_,pos,deficit⟩ := threshold_direction_deficit hu hv hp rad
  change v/ρ=ν at direction
  rw [direction] at pos deficit
  have bound := cap ρ _ large pos.le deficit
  have high := inverse_maximum_radius_cap hu hv
  dsimp only at high
  rw [radius] at high
  have low := inverse_maximum_central_le hu hv
  dsimp only at low
  rw [radius,direction] at low
  change S≤M at low
  have gap : M-S≤B+1 := by dsimp [M,S];linarith only [high,bound]
  have sp : 0≤S := div_nonneg hp.le (by
    have := (full ν hν.1 hν.2).E_lt_K
    simp only [full_K,full_E] at this
    positivity)
  have count := physical_zero_count hx hy
  dsimp only at count
  change sqrt ((|y|/2)^2+(|x|/2)^2)=ρ at radius
  rw [radius,direction] at count
  let T := 2*⌊S⌋₊+2*⌊M⌋₊ - 2*(if (⌊S⌋₊:ℝ)=S then 1 else 0) - (if (⌊M⌋₊:ℝ)=M then 1 else 0)
  refine ⟨1+T, by simpa only [Nat.cast_add,Nat.cast_one] using count, ?_⟩
  have err := floor_count_error sp low
  change |((1+T:ℕ):ℝ)-4*S| ≤ 2*(M-S)+6 at err
  have leading : 2*ρ/(K ν-Floquet.E ν)=4*S := by dsimp [S];simp only [div_eq_mul_inv,mul_inv_rev];ring
  rw [leading]
  linarith

/-- The manuscript ray law for a unit spatial direction off both axes. -/
theorem physical_zero_farfield {a b : ℝ} (ha : a≠0) (hb : b≠0) (unit : a^2+b^2=1) :
    ∃ C R₀ : ℝ, 0<C ∧ 0<R₀ ∧ ∀ R : ℝ, R₀≤R →
      ∃ N : ℕ, {z | Winding.physicalWindingSource (R*a) (R*b) 0 0 z}.encard=(N:ℕ∞) ∧
        |(N:ℝ)-R/(K |a|-Floquet.E |a|)| ≤ C ∧
        |(N:ℝ)-4*R/Floquet.length (abs a)| ≤ C := by
  have hn : |a|∈Ioo (0:ℝ) 1 := ⟨abs_pos.mpr ha,by nlinarith [sq_abs a,sq_pos_of_ne_zero hb,abs_nonneg a]⟩
  obtain ⟨C,R₀,hC,hR,H⟩ := physical_zero_ray_count hn
  refine ⟨C,2*R₀,hC,by positivity,?_⟩
  intro R large
  have hp : 0<R := by linarith
  have rad : (R/2)^2=(|R*b|/2)^2+(|R*a|/2)^2 := by
    simp only [abs_mul,abs_of_pos hp,div_pow,mul_pow,sq_abs]
    linear_combination -(R^2/4)*unit
  have dir : (|R*a|/2)/(R/2)=|a| := by rw [abs_mul,abs_of_pos hp];field_simp
  obtain ⟨N,card,bound⟩ := H (R*a) (R*b) (R/2) (mul_ne_zero hp.ne' ha)
    (mul_ne_zero hp.ne' hb) (by linarith) rad dir
  rw [show 2*(R/2)=R by ring] at bound
  refine ⟨N,card,bound,?_⟩
  rwa [show 4*R/Floquet.length |a|=R/(K |a|-Floquet.E |a|) by
    unfold Floquet.length; simp only [div_eq_mul_inv,mul_inv_rev];ring]

end SE2Inverse.ZeroHeading
