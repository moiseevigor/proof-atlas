import SE2Conjugate.LongitudinalLevel
import SE2Conjugate.PhysicalMultiplicity

noncomputable section
namespace SE2Inverse.Trial.Frame
open Real Set JacobiConcrete
open scoped ContDiff
abbrev Plane := ℝ × ℝ

/-- Cartesian target with prescribed longitudinal and transverse components
at principal half-angle v. -/
def trial (θ A : ℝ) (p : Plane) : Trial :=
  ⟨A*sin p.1+p.2*cos p.1, p.2*sin p.1-A*cos p.1, θ, tan p.1⟩

theorem coordinates (θ A : ℝ) {p : Plane} (hv : p.1 ∈ Ioo (-(π/2)) (π/2)) :
    (trial θ A p).A=A ∧ (trial θ A p).B=p.2 := by
  let T := trial θ A p
  have iv : arctan T.z=p.1 := arctan_tan hv.1 hv.2
  have S : T.z/T.h=sin p.1 := iv ▸ (sin_arctan T.z).symm
  have C : 1/T.h=cos p.1 := iv ▸ (cos_arctan T.z).symm
  have unit := sin_sq_add_cos_sq p.1
  change T.A=A ∧ T.B=p.2
  constructor
  · change (T.x*T.z-T.y)/T.h=A
    rw [show (T.x*T.z-T.y)/T.h=T.x*(T.z/T.h)-T.y*(1/T.h) by ring,S,C]
    dsimp [T,trial];linear_combination A*unit
  · change (T.x+T.y*T.z)/T.h=p.2
    rw [show (T.x+T.y*T.z)/T.h=T.x*(1/T.h)+T.y*(T.z/T.h) by ring,S,C]
    dsimp [T,trial];linear_combination p.2*unit

theorem admissible_at_positive {θ A B : ℝ} {p : Plane}
    (hv : p.1 ∈ Ioo (-(π/2)) (π/2)) (ha : (trial θ A p).Admissible) (hb : 0<B) :
    (trial θ B p).Admissible := by
  let I := trial θ A p
  let J := trial θ B p
  have hh : I.h=J.h := rfl
  have hc : I.C=J.C := by
    have e := (coordinates θ A hv).2.trans (coordinates θ B hv).2.symm
    change I.C/I.h=J.C/J.h at e
    rw [hh] at e
    exact (div_left_inj' J.h_pos.ne').mp e
  have hm : I.m=J.m := by unfold m; rw [hc];rfl
  have hA := (coordinates θ B hv).1
  change (J.x*J.z-J.y)/J.h=B at hA
  refine ⟨hc ▸ ha.1,ha.2.1,?_,hm ▸ ha.2.2.2⟩
  exact (div_pos_iff_of_pos_right J.h_pos).mp (lt_of_lt_of_eq hb hA.symm)

def level (θ A : ℝ) (p : Plane) := (trial θ A p).slopeLevel (tan p.1)

theorem level_smooth {θ A : ℝ} {p : Plane} (hv : p.1 ∈ Ioo (-(π/2)) (π/2))
    (ha : (trial θ A p).Admissible) : ContDiffAt ℝ 2 (level θ A) p := by
  let w := fun q : Plane => (tan q.1,(trial θ A q).x,(trial θ A q).y,θ)
  have sw : ContDiffAt ℝ 2 w p := by
    dsimp [w,trial]; simp only [tan_eq_sin_div_cos]
    fun_prop (disch := exact (cos_pos_of_mem_Ioo hv).ne')
  have reg : ContDiffAt ℝ 2 coordinateLevel (w p) :=
    (coordinate_level_smooth (w:=w p) ha).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)
  exact reg.comp p sw

/-- Two positive reference displacements give smooth affine coefficients
for the physical level at every admissible displacement on the slice. -/
theorem affine_representation {θ A : ℝ} {p : Plane} (hv : p.1 ∈ Ioo (-(π/2)) (π/2))
    (ha : (trial θ A p).Admissible) :
    let f := fun q => level θ 2 q-level θ 1 q
    let g := fun q => level θ 1 q-f q
    ContDiffAt ℝ 2 f p ∧ ContDiffAt ℝ 2 g p ∧ level θ A p=A*f p+g p := by
  classical
  have h1 := admissible_at_positive hv ha (by norm_num : (0:ℝ)<1)
  have h2 := admissible_at_positive hv ha (by norm_num : (0:ℝ)<2)
  have s1 := level_smooth hv h1
  have s2 := level_smooth hv h2
  refine ⟨s2.sub s1,s1.sub (s2.sub s1),?_⟩
  have diff (a : ℝ) (h : (trial θ a p).Admissible) :
      level θ a p-level θ 1 p=(a-1)/Seam.cellDrift (trial θ 1 p).m := by
    have r := physical_level_longitudinal_difference h h1 rfl rfl
      ((coordinates θ a hv).2.trans (coordinates θ 1 hv).2.symm)
    rw [(coordinates θ a hv).1,(coordinates θ 1 hv).1] at r
    change (if h : (trial θ a p).Admissible then (trial θ a p).physicalLevel h else 0) -
      (if h : (trial θ 1 p).Admissible then (trial θ 1 p).physicalLevel h else 0) = _
    simpa only [dif_pos h,dif_pos h1] using r
  have e := diff A ha
  have d := diff 2 h2
  linear_combination e-(A-1)*d

end SE2Inverse.Trial.Frame
