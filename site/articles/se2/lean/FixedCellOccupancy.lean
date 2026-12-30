import SE2Conjugate.FixedCellSourceFiber

noncomputable section
namespace SE2Inverse.RayProfile
open Real Set Filter JacobiConcrete JacobiConcrete.Seam Boundary
open scoped Topology

abbrev ArmSigns := Bool × Bool
def armSign (i : Bool) : ℝ := if i then 1 else -1
def armCenter (a b : ℝ) (i : ArmSigns) := armSign i.1*cos a-armSign i.2*cos b
def armWrap (a b : ℝ) (i : ArmSigns) : ℝ :=
  if armSign i.1=armSign i.2 then (if 0<armSign i.1*(a-b) then 1 else 0) else 1/2

theorem signed_arm_geometry {a b : ℝ} (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (generic : cos a≠cos b) :
    Function.Injective (armCenter a b) ∧ ∀ i, armCenter a b i≠0 ∧ |armCenter a b i|<2 := by
  have P := cos_pos_of_mem_Ioo pa
  have Q := cos_pos_of_mem_Ioo pb
  have small : cos a+cos b<2 := by
    rcases lt_or_gt_of_ne generic with h|h <;> linarith [cos_le_one a,cos_le_one b]
  constructor
  · rintro ⟨u,v⟩ ⟨w,z⟩ h
    cases u <;> cases v <;> cases w <;> cases z <;> norm_num [armCenter,armSign] at h ⊢ <;> grind
  · rintro ⟨u,v⟩
    cases u <;> cases v <;> simp only [armCenter,armSign,Bool.false_eq_true,if_false,if_true,
      neg_one_mul,one_mul,abs_lt] <;> constructor <;> grind

/-- Each positive shifted level occupies every sufficiently small neighborhood
of its signed cut exactly once, with the full bounded-chart conditions. -/
theorem signed_arm_occupancy {a b : ℝ} (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (generic : cos a≠cos b) (n : ℕ) (i : ArmSigns)
    (jp : 0<(n:ℝ)+armWrap a b i) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ R : ℝ in atTop,
      ∃! z : ℝ, |z-armCenter a b i|<ε ∧ z∈rayRootCell a b R n := by
  let x := armCenter a b i
  let u := armSign i.1
  let v := armSign i.2
  let j := (n:ℝ)+armWrap a b i
  obtain ⟨nx,interior⟩ := (signed_arm_geometry pa pb generic).2 i
  have sq (t : Bool) : armSign t^2=1 := by cases t <;> norm_num [armSign]
  have unit : modulus (sin a^2) (sin b^2) x=1 := by
    have H := ray_unit_factor (a:=a) (b:=b) (x:=x) nx
    have zero : (x^2-(cos a-cos b)^2)*(x^2-(cos a+cos b)^2)=0 := by
      obtain ⟨p,q⟩ := i
      cases p <;> cases q <;> dsimp [x,armCenter,armSign] <;> ring
    rw [zero,mul_eq_zero] at H
    exact sub_eq_zero.mp (H.resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 nx)))
  have sine {c : ℝ} (p : c∈Ioo (-(π/2)) (π/2)) : |sin c|<1 := by
    nlinarith [sq_abs (sin c),sin_sq_add_cos_sq c,sq_pos_of_pos (cos_pos_of_mem_Ioo p),abs_nonneg (sin c)]
  have trans : modulusSlope (sin a^2) (sin b^2) x≠0 := by
    dsimp only [x,armCenter]
    rw [signed_cut_modulus_slope (sq i.1) (sq i.2) nx]
    have nz (t : Bool) : armSign t≠0 := by cases t <;> norm_num [armSign]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (nz _) (cos_pos_of_mem_Ioo pa).ne'))
      (mul_ne_zero (nz _) (cos_pos_of_mem_Ioo pb).ne')) nx
  obtain ⟨g,g0,dg,roots,_⟩ := fixed_cell_implicit_branch (u:=u) (v:=v) (j:=j) nx (sine pa) (sine pb) unit trans
  have inv : Tendsto (fun R : ℝ => 1/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have lim : Tendsto (fun R : ℝ => g (1/R)) atTop (𝓝 x) := by change g 0=x at g0;rw [←g0];exact dg.continuousAt.tendsto.comp inv
  have phys := signed_cut_physical_iff n pa pb (sq i.1) (sq i.2) nx jp
  have graph := (lim.prodMk_nhds inv).eventually phys
  obtain ⟨δ,dp,unique⟩ := fixed_cell_cut_unique n pa pb (sq i.1) (sq i.2) nx jp
  filter_upwards [Ioo_mem_nhdsGT dp] with ε ep
  have close := lim.eventually (Metric.ball_mem_nhds x ep.1)
  filter_upwards [close,unique,inv.eventually roots,graph,lim.eventually_ne nx,
    lim.abs.eventually (Iio_mem_nhds interior),eventually_gt_atTop (0:ℝ)] with R near one root matchRoot nz bound rp
  change dist (g (1/R)) x<ε at near
  rw [Real.dist_eq] at near
  have h := (matchRoot (one_div_pos.mpr rp)).mp root
  simp only [one_div_one_div] at h
  refine ⟨g (1/R),⟨near,bound.le,nz,h⟩,?_⟩
  intro z hz
  exact one.unique ⟨hz.1.trans ep.2,hz.2.2.2⟩ ⟨near.trans ep.2,h⟩
end SE2Inverse.RayProfile
