import SE2Conjugate.FixedCellConfinement

noncomputable section
namespace SE2Inverse.RayProfile
open Real Set Filter JacobiConcrete
open scoped Topology

/-- Canonical positive rotating sources hitting the stated ray target in cell n. -/
def raySourceCell (a b R : ℝ) (n : ℕ) : Set Source := {s |
  let J := core s.k s.modulus_mem.1 s.modulus_mem.2
  let F := J.toJacobiFull
  F.endpointX 1 s.ψ s.t=R*sin a ∧ F.endpointY 1 s.ψ s.t= -R*cos a ∧
  F.endpointTheta s.ψ s.t=a-b ∧ J.periodCount s.t=n}

def sourceOffset (s : Source) : ℝ :=
  (core s.k s.modulus_mem.1 s.modulus_mem.2).transverse s.ψ s.t

def rayRootCell (a b R : ℝ) (n : ℕ) : Set ℝ := {x |
  |x|≤2 ∧ x≠0 ∧ ∃ h : (trial a b R x).Admissible, (trial a b R x).physicalLevel h=n}

/-- A physical source determines its unique transverse chart coordinate.
Generic principal angles exclude zero transverse displacement, even in cell zero. -/
theorem ray_source_offset_chart {a b R : ℝ} {n : ℕ} {s : Source}
    (rp : 0<R) (pa : a∈Ioo (-(π/2)) (π/2)) (pb : b∈Ioo (-(π/2)) (π/2))
    (generic : cos a≠cos b) (data : s∈raySourceCell a b R n) :
    |sourceOffset s|<2 ∧ sourceOffset s≠0 ∧ s.hits (trial a b R (sourceOffset s)) := by
  let J := core s.k s.modulus_mem.1 s.modulus_mem.2
  let F := J.toJacobiFull
  let w := F.rotationAngle s.ψ
  let v := F.terminalPhase s.ψ s.t
  let W := F.endpointW s.ψ s.t
  let B := sourceOffset s
  change F.endpointX 1 s.ψ s.t=_ ∧ F.endpointY 1 s.ψ s.t=_ ∧ F.endpointTheta s.ψ s.t=_ ∧ _ at data
  obtain ⟨hx,hy,hd,_⟩ := data
  obtain ⟨xx,yy⟩ := J.endpoint_components 1 s.ψ s.t
  change F.endpointX 1 s.ψ s.t=1*(W*sin w+B*cos w) at xx
  change F.endpointY 1 s.ψ s.t=1*(-(W*cos w)+B*sin w) at yy
  rw [hx,one_mul] at xx
  rw [hy,one_mul] at yy
  have C : R*cos (a-w)=W := by rw [cos_sub];linear_combination sin w*xx-cos w*yy+W*sin_sq_add_cos_sq w
  have S : R*sin (a-w)=B := by rw [sin_sub];linear_combination cos w*xx+sin w*yy+B*sin_sq_add_cos_sq w
  have positive := J.endpointW_strict s.ψ s.time_pos
  change F.endpointW s.ψ 0<W at positive
  have zero : F.endpointW s.ψ 0=0 := by simp [JacobiFull.endpointW,JacobiFull.terminalPhase]
  rw [zero,←C] at positive
  have cospos := (mul_pos_iff_of_pos_left rp).mp positive
  have wp : w∈Icc (-(π/2)) (π/2) := ⟨neg_pi_div_two_le_arcsin _,arcsin_le_pi_div_two _⟩
  have half : |a-w|≤π/2 := by
    by_contra! beyond
    have cap : |a-w|≤π+π/2 := abs_le.mpr ⟨by linarith [pa.1,wp.2,pi_pos],by linarith [pa.2,wp.1,pi_pos]⟩
    exact cospos.not_ge (cos_abs (a-w) ▸ cos_nonpos_of_pi_div_two_le_of_le beyond.le cap)
  have theta : arcsin (B/R)=a-w := by
    rw [←S,mul_div_cancel_left₀ _ rp.ne'];exact arcsin_sin (abs_le.mp half).1 (abs_le.mp half).2
  have neq : B≠0 := by
    intro eq
    rw [eq,zero_div,arcsin_zero] at theta
    have wa : w=a := by linarith
    change w-F.rotationAngle v=a-b at hd
    have vb : F.rotationAngle v=b := by linarith
    have cc : J.c s.ψ=J.c v := by
      change J.k*(J.c s.ψ-J.c v)=0 at eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left J.k_pos.ne')
    have sa := F.sin_rotationAngle s.ψ
    have sb := F.sin_rotationAngle v
    change sin w=J.k*J.s s.ψ at sa
    rw [wa] at sa
    rw [vb] at sb
    have ss : (J.s s.ψ)^2=(J.s v)^2 := by
      have h := J.sc s.ψ
      rw [cc] at h;linarith [J.sc v]
    have sinEq : sin a^2=sin b^2 := by rw [sa,sb,mul_pow,mul_pow,ss];rfl
    apply generic
    exact (sq_eq_sq₀ (cos_pos_of_mem_Ioo pa).le (cos_pos_of_mem_Ioo pb).le).mp (by linarith [sin_sq_add_cos_sq a,sin_sq_add_cos_sq b])
  refine ⟨(J.transverse_bound ..).trans_lt (by linarith [J.k_lt_one]),neq,hx.symm,hy.symm,hd.symm,?_,neq⟩
  change tan (a-arcsin (B/R))=tan w
  rw [theta];ring_nf
/-- The actual endpoint fiber in a given cell is in bijection with all
bounded nonzero transverse roots, simultaneously for every cell at large radius. -/
theorem ray_source_root_bijection {a b : ℝ} (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (generic : cos a≠cos b) :
    ∀ᶠ R : ℝ in atTop, ∀ n : ℕ, BijOn sourceOffset (raySourceCell a b R n) (rayRootCell a b R n) := by
  have head : a-b≠0 := sub_ne_zero.mpr fun eq => generic (congrArg cos eq)
  have short : |a-b|<π := abs_lt.mpr ⟨by linarith [pa.1,pb.2],by linarith [pa.2,pb.1]⟩
  have near : ∀ᶠ w : ℝ in 𝓝 0, a-arcsin w∈Ioo (-(π/2)) (π/2) :=
    (continuous_const.sub continuous_arcsin).continuousAt
       (Ioo_mem_nhds (by simpa using pa.1) (by simpa using pa.2))
  obtain ⟨δ,dp,ball⟩ := Metric.mem_nhds_iff.mp near
  have shrink : Tendsto (fun R : ℝ => 2/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [shrink.eventually (Iio_mem_nhds dp),eventually_gt_atTop (2:ℝ)] with R sm big
  intro n
  have rp : 0<R := by linarith
  have coord {x : ℝ} (bound : |x|≤2) (nx : x≠0) : (trial a b R x).B=x := by
    have small : |x/R|<δ := by rw [abs_div,abs_of_pos rp];exact (div_le_div_of_nonneg_right bound rp.le).trans_lt sm
    exact (ray_trial_coordinates (b:=b) rp (bound.trans_lt big) nx
      (ball (show x/R∈Metric.ball 0 δ by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using small))).1
  have chart := fun {s : Source} (hs : s∈raySourceCell a b R n) => ray_source_offset_chart rp pa pb generic hs
  constructor
  · intro s hs
    obtain ⟨bound,nz,hit⟩ := chart hs
    let T := trial a b R (sourceOffset s)
    have one : ∃! r : Source, r.hits T ∧ (core r.k r.modulus_mem.1 r.modulus_mem.2).periodCount r.t=n :=
      ⟨s,⟨hit,hs.2.2.2⟩,fun r h => T.unique_source head h.1 hit⟩
    have inter := (T.intersection_iff_unique n head short).mpr one
    have h := inter.choose
    exact ⟨bound.le,nz,h,(T.intersection_iff_level h n).mp inter⟩
  constructor
  · intro s hs r hr eq
    have hit := (chart hs).2.2
    rw [eq] at hit
    exact Trial.unique_source head hit (chart hr).2.2
  · intro x hx
    obtain ⟨bound,nz,h,level⟩ := hx
    let T := trial a b R x
    obtain ⟨s,⟨hit,cell⟩,_⟩ := (T.intersection_iff_unique n head short).mp ((T.intersection_iff_level h n).mpr level)
    have hs : s∈raySourceCell a b R n := ⟨hit.1.symm,hit.2.1.symm,hit.2.2.1.symm,cell⟩
    obtain ⟨cap,ne,hit'⟩ := chart hs
    have same : trial a b R (sourceOffset s)=trial a b R x := by
      have z := hit'.2.2.2.1.trans hit.2.2.2.1.symm
      change tan (movingAngle a R (sourceOffset s))=tan (movingAngle a R x) at z
      unfold trial;rw [z]
    exact ⟨s,hs,(coord cap.le ne).symm.trans ((congrArg Trial.B same).trans (coord bound nz))⟩

/-- Root counts transfer to the endpoint fiber without multiplicity loss. -/
theorem ray_source_root_ncard {a b : ℝ} (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (generic : cos a≠cos b) :
    ∀ᶠ R : ℝ in atTop, ∀ n : ℕ, (raySourceCell a b R n).ncard=(rayRootCell a b R n).ncard :=
  (ray_source_root_bijection pa pb generic).mono fun _ H n => (H n).ncard_eq
/-- The opposite spatial sign cannot hit a ray target below y = −2:
the longitudinal contribution to its y-coordinate is nonnegative. -/
theorem ray_negative_source_excluded {a R : ℝ} (far : 2<R*cos a) (s : Source) :
    let F := (core s.k s.modulus_mem.1 s.modulus_mem.2).toJacobiFull
    F.endpointY (-1) s.ψ s.t≠ -R*cos a := by
  intro F eq
  let J := core s.k s.modulus_mem.1 s.modulus_mem.2
  let w := F.rotationAngle s.ψ
  let B := J.transverse s.ψ s.t
  have pos := J.endpointW_strict s.ψ s.time_pos
  change F.endpointW s.ψ 0<F.endpointW s.ψ s.t at pos
  have zero : F.endpointW s.ψ 0=0 := by simp [JacobiFull.endpointW,JacobiFull.terminalPhase]
  have wp : w∈Icc (-(π/2)) (π/2) := ⟨neg_pi_div_two_le_arcsin _,arcsin_le_pi_div_two _⟩
  have nonneg := mul_nonneg (zero ▸ pos.le) (cos_nonneg_of_mem_Icc wp)
  have byBound : |B*sin w|≤2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_sin_le_one w) (abs_nonneg B)).trans (by
      rw [mul_one];exact (J.transverse_bound ..).trans (by linarith [J.k_lt_one]))
  have ey := (J.endpoint_components (-1) s.ψ s.t).2
  change F.endpointY (-1) s.ψ s.t= -1*(-(F.endpointW s.ψ s.t*cos w)+B*sin w) at ey
  linarith [(abs_le.mp byBound).2]

end SE2Inverse.RayProfile
