import SE2Conjugate.RayProfile
import SE2Conjugate.PhysicalMultiplicity
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

noncomputable section
namespace SE2Inverse.RayProfile
open Real Set Filter JacobiConcrete
open scoped Topology ContDiff

/-- At fixed transverse coordinate, slope, and heading only the longitudinal
term of the physical level changes. -/
theorem longitudinal_difference {T U : Trial} (ta : T.Admissible) (ua : U.Admissible)
    (z : T.z=U.z) (heading : T.θ=U.θ) (trans : T.C=U.C) :
    T.physicalLevel ta-U.physicalLevel ua=(T.A-U.A)/Seam.cellDrift T.m := by
  have H : T.h=U.h := by simp only [Trial.h,z]
  have D : T.D=U.D := by simp only [Trial.D,z,heading]
  have M : T.m=U.m := by simp only [Trial.m,z,D,trans]
  have F : T.f=U.f := by simp only [Trial.f,z,D,trans,H]
  have G : T.g=U.g := by simp only [Trial.g,z,D,trans,H]
  obtain ⟨a,b,gap,sa,ca,sb,cb,E⟩ := T.residual_lifts ta
  simp only [z,H,D,M,F,G] at sa ca sb cb
  rw [M] at E
  have Q := U.residual_of_lifts ua gap sa ca sb cb
  unfold Trial.physicalLevel
  rw [M,E,Q];ring

/-- Trial with prescribed longitudinal and transverse coordinates. -/
def boundedTrial (θ z B A : ℝ) : Trial :=
  let h := √(1+z^2)
  ⟨(B+A*z)/h,(B*z-A)/h,θ,z⟩

theorem bounded_coordinates (θ z B A : ℝ) :
    (boundedTrial θ z B A).B=B ∧ (boundedTrial θ z B A).A=A := by
  have h : 0<√(1+z^2) := by positivity
  have hh := sq_sqrt (by positivity : 0≤1+z^2)
  dsimp [boundedTrial,Trial.B,Trial.A,Trial.C,Trial.h]
  constructor <;> field_simp [h.ne'] <;> nlinarith only [congrArg (fun t : ℝ => A*t) hh,congrArg (fun t : ℝ => B*t) hh]

def localAngle (a : ℝ) (p : ℝ×ℝ) := a-arcsin (p.1*p.2)
def localModulus (a b : ℝ) (p : ℝ×ℝ) := modulus (sin (localAngle a p)^2) (sin (localAngle b p)^2) p.1
def boundedRay (a b A : ℝ) (p : ℝ×ℝ) :=
  boundedTrial (a-b) (tan (localAngle a p)) p.1 A
def boundedLevel (a b A : ℝ) (p : ℝ×ℝ) :=
  let T := boundedRay a b A p
  T.slopeLevel T.z

theorem bounded_modulus {a b A : ℝ} {p : ℝ×ℝ} (nx : p.1≠0)
    (pa : localAngle a p∈Ioo (-(π/2)) (π/2)) :
    (boundedRay a b A p).m=localModulus a b p := by
  let T := boundedRay a b A p
  have B : T.B=p.1 := (bounded_coordinates ..).1
  have C : T.C≠0 := by intro eq;exact nx (B.symm.trans (by simp [Trial.B,eq]))
  have ang : arctan T.z=localAngle a p := arctan_tan pa.1 pa.2
  have M := (Trial.Chart.curve_at_slope T C).symm
  have tr := (Trial.Chart.transverse_at_slope T).trans B
  rw [ang] at tr M
  refine M.trans ?_
  unfold Trial.Chart.curve Trial.Chart.initial
  rw [tr];simp only [Trial.Chart.sine,show 2*localAngle a p/2=localAngle a p by ring,sub_zero]
  have term : localAngle a p-T.θ=localAngle b p := by dsimp [localAngle,T,boundedRay,boundedTrial];ring
  rw [term];unfold localModulus modulus;field_simp [nx];ring

theorem bounded_admissible {a b A : ℝ} {p : ℝ×ℝ} (pos : 0<A) (nx : p.1≠0)
    (pa : localAngle a p∈Ioo (-(π/2)) (π/2)) (pb : 0<cos (localAngle b p))
    (hm : localModulus a b p∈Ioo (0:ℝ) 1) : (boundedRay a b A p).Admissible := by
  let T := boundedRay a b A p
  obtain ⟨B,L⟩ := bounded_coordinates (a-b) (tan (localAngle a p)) p.1 A
  change T.B=_ at B
  change T.A=_ at L
  change T.Admissible
  refine ⟨fun eq => nx (B.symm.trans (by simp [Trial.B,eq])),?_,?_,bounded_modulus nx pa ▸ hm⟩
  · have eq : localAngle b p=localAngle a p-(a-b) := by unfold localAngle;ring
    rw [eq,cos_sub] at pb
    change 0<cos (a-b)+tan (localAngle a p)*sin (a-b)
    have ca := cos_pos_of_mem_Ioo pa
    rw [tan_eq_sin_div_cos]
    apply (mul_pos_iff_of_pos_right ca).mp
    field_simp [ca.ne'];linarith
  · exact (div_pos_iff_of_pos_right T.h_pos).mp (L ▸ pos : 0<T.A)

def extension (a b : ℝ) (p : ℝ×ℝ) :=
  p.2*boundedLevel a b 1 p+
    (√(1-(p.1*p.2)^2)-p.2)*(boundedLevel a b 2 p-boundedLevel a b 1 p)

private theorem local_data {a b x : ℝ} (nx : x≠0) (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (hm : modulus (sin a^2) (sin b^2) x∈Ioo (0:ℝ) 1) :
    ∀ᶠ p : ℝ×ℝ in 𝓝 (x,0), p.1≠0 ∧ localAngle a p∈Ioo (-(π/2)) (π/2) ∧
      0<cos (localAngle b p) ∧ localModulus a b p∈Ioo (0:ℝ) 1 ∧ |p.1*p.2|<1 := by
  have ang (c : ℝ) : Continuous (localAngle c) := by unfold localAngle;fun_prop
  have m : ContinuousAt (localModulus a b) (x,0) := by
    unfold localModulus modulus;fun_prop (disch := exact pow_ne_zero 2 nx)
  have cond : Continuous fun p : ℝ×ℝ => |p.1*p.2| := by fun_prop
  filter_upwards [continuous_fst.continuousAt.eventually_ne nx,
      (ang a).continuousAt (Ioo_mem_nhds (by simpa [localAngle] using pa.1) (by simpa [localAngle] using pa.2)),
      ((continuous_cos.comp (ang b)).continuousAt (Ioi_mem_nhds (by simpa [localAngle] using cos_pos_of_mem_Ioo pb))),
      m (Ioo_mem_nhds (by simpa [localModulus,localAngle] using hm.1) (by simpa [localModulus,localAngle] using hm.2)),
      cond.continuousAt (Iio_mem_nhds (by simp : |x*0|<(1:ℝ)))] with p h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

theorem ray_extension_smooth {a b x : ℝ} (nx : x≠0) (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (hm : modulus (sin a^2) (sin b^2) x∈Ioo (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (extension a b) (x,0) := by
  obtain ⟨n,A,B,M,_⟩ := (local_data nx pa pb hm).self_of_nhds
  have smooth (c : ℝ) (hc : 0<c) : ContDiffAt ℝ ∞ (boundedLevel a b c) (x,0) := by
    have adm := bounded_admissible hc n A B M
    have ang : ContDiffAt ℝ ∞ (localAngle a) (x,0) := by
      have mul : ContDiffAt ℝ ∞ (fun q : ℝ×ℝ => q.1*q.2) (x,0) := contDiffAt_fst.mul contDiffAt_snd
      have arcs := (contDiffAt_arcsin (n:=∞) (by norm_num : x*0≠ -1) (by norm_num : x*0≠1)).comp (x,0) mul
      exact (contDiffAt_const (c:=a)).sub arcs
    have slope : ContDiffAt ℝ ∞ (fun p => tan (localAngle a p)) (x,0) :=
      (contDiffAt_tan.mpr (cos_pos_of_mem_Ioo A).ne').comp _ ang
    apply Trial.level_chart_regularity (T:=boundedRay a b c) adm
    all_goals first | intro v;exact incomplete_integrals_smooth ((boundedRay a b c (x,0)).modulus_mem adm)
                    | dsimp only [boundedRay,boundedTrial]; fun_prop (disch := positivity)
  unfold extension
  fun_prop (disch := first | exact smooth 1 (by norm_num) | exact smooth 2 (by norm_num) | norm_num)

private theorem match_coordinates {T U : Trial} (z : T.z=U.z) (ang : T.θ=U.θ)
    (B : T.B=U.B) : T.C=U.C ∧ T.m=U.m := by
  have hh : T.h=U.h := by simp [Trial.h,z]
  have C : T.C=U.C := by
    change T.C/T.h=U.C/U.h at B
    rw [hh] at B
    exact (div_left_inj' U.h_pos.ne').mp B
  exact ⟨C,by simp only [Trial.m,Trial.D,z,ang,C]⟩

private theorem affine_level {T U : Trial} (ua : U.Admissible) (z : T.z=U.z) (ang : T.θ=U.θ)
    (B : T.B=U.B) (pos : 0<T.A) :
    T.slopeLevel T.z-U.slopeLevel U.z=(T.A-U.A)/Seam.cellDrift U.m := by
  obtain ⟨C,M⟩ := match_coordinates z ang B
  have ta : T.Admissible := ⟨C.trans_ne ua.1,by simpa only [z,ang] using ua.2.1,
    (div_pos_iff_of_pos_right T.h_pos).mp pos,M ▸ ua.2.2.2⟩
  simpa only [Trial.slopeLevel,dif_pos ta,dif_pos ua,M] using longitudinal_difference ta ua z ang C

theorem bounded_unit_increment {a b : ℝ} {p : ℝ×ℝ} (nx : p.1≠0)
    (pa : localAngle a p∈Ioo (-(π/2)) (π/2)) (pb : 0<cos (localAngle b p))
    (hm : localModulus a b p∈Ioo (0:ℝ) 1) :
    boundedLevel a b 2 p-boundedLevel a b 1 p=1/Seam.cellDrift (localModulus a b p) := by
  have base := bounded_admissible (by norm_num : (0:ℝ)<1) nx pa pb hm
  let z := tan (localAngle a p)
  obtain ⟨B,L⟩ := bounded_coordinates (a-b) z p.1 1
  obtain ⟨B',L'⟩ := bounded_coordinates (a-b) z p.1 2
  have eq := affine_level (T:=boundedRay a b 2 p) base rfl rfl (B'.trans B.symm) (show 0<(boundedRay a b 2 p).A by change 0<(boundedTrial _ z _ _).A;rw [L'];norm_num)
  change _=(_-_)/_ at eq
  rw [show (boundedRay a b 2 p).A=2 from L',show (boundedRay a b 1 p).A=1 from L,
      bounded_modulus nx pa] at eq
  norm_num at eq
  simpa [boundedLevel,one_div] using eq

theorem ray_extension_zero {a b x : ℝ} (nx : x≠0) (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : 0<cos b) (hm : modulus (sin a^2) (sin b^2) x∈Ioo (0:ℝ) 1) :
    extension a b (x,0)=height (sin a^2) (sin b^2) x := by
  have inc := bounded_unit_increment (p:=(x,0)) nx (by simpa [localAngle] using pa)
    (by simpa [localAngle] using pb) (by simpa [localModulus,localAngle] using hm)
  simpa [extension,height,localModulus,localAngle] using inc

theorem ray_extension_slice {a b x R : ℝ} (hR : 0<R) (nx : x≠0)
    (pa : localAngle a (x,1/R)∈Ioo (-(π/2)) (π/2)) (pb : 0<cos (localAngle b (x,1/R)))
    (hm : localModulus a b (x,1/R)∈Ioo (0:ℝ) 1) (inside : |x*(1/R)|<1) :
    extension a b (x,1/R)=normalizedLevel a b R x := by
  let p := (x,1/R)
  let U := boundedRay a b 1 p
  let T := trial a b R x
  have fr : x*(1/R)=x/R := by ring
  have radius : |x|<R := by rw [fr,abs_div,abs_of_pos hR,div_lt_one hR] at inside;exact inside
  have angle : localAngle a p=movingAngle a R x := by dsimp [localAngle,movingAngle,p];rw [fr]
  obtain ⟨B,L,_⟩ := ray_trial_coordinates (b:=b) hR radius nx (angle ▸ pa)
  change T.B=x at B
  change T.A=_ at L
  obtain ⟨Bu,Lu⟩ := bounded_coordinates (a-b) (tan (localAngle a p)) x 1
  change U.B=x at Bu
  change U.A=1 at Lu
  have adm := bounded_admissible (by norm_num : (0:ℝ)<1) (p:=p) nx pa pb hm
  have root : 0<√(1-(x/R)^2) := by
    rw [fr] at inside
    exact sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr inside) (by linarith [abs_nonneg (x/R)] : 0<1+abs (x/R)),sq_abs (x/R)])
  have eq := affine_level (T:=T) (U:=U) adm (congrArg tan angle.symm) rfl (B.trans Bu.symm) (L ▸ mul_pos hR root)
  have inc := bounded_unit_increment (p:=p) nx pa pb hm
  rw [show U.m=localModulus a b p from bounded_modulus nx pa,Lu,L] at eq
  change T.slopeLevel T.z-boundedLevel a b 1 p=_ at eq
  change 1/R*boundedLevel a b 1 p+(√(1-(x*(1/R))^2)-1/R)*(_-_)=T.slopeLevel T.z/R
  rw [fr,inc,show T.slopeLevel T.z=_ from (sub_eq_iff_eq_add.mp eq)]
  field_simp [hR.ne'];ring

def transverseJet (a b : ℝ) (j : ℕ) (p : ℝ×ℝ) :=
  iteratedDeriv j (fun u => extension a b (u,p.2)) p.1

theorem ray_jet_continuous {a b x : ℝ} (nx : x≠0) (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (hm : modulus (sin a^2) (sin b^2) x∈Ioo (0:ℝ) 1) (j : ℕ) :
    ContinuousAt (transverseJet a b j) (x,0) :=
  (Trial.partial_jet_smooth (ray_extension_smooth nx pa pb hm) j).continuousAt

private theorem zero_germ {a b x : ℝ} (nx : x≠0) (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (hm : modulus (sin a^2) (sin b^2) x∈Ioo (0:ℝ) 1) :
    (fun u => extension a b (u,0)) =ᶠ[𝓝 x] height (sin a^2) (sin b^2) := by
  have cmp : Tendsto (fun u : ℝ => (u,(0:ℝ))) (𝓝 x) (𝓝 (x,0)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [cmp.eventually (local_data nx pa pb hm)] with u h
  exact ray_extension_zero h.1 pa (cos_pos_of_mem_Ioo pb) (by simpa [localModulus,localAngle] using h.2.2.2.1)

theorem ray_derivative_limit {ι : Type*} {l : Filter ι} {X R : ι → ℝ} {a b x : ℝ}
    (hR : Tendsto R l atTop) (hx : Tendsto X l (𝓝 x)) (nx : x≠0)
    (pa : a∈Ioo (-(π/2)) (π/2)) (pb : b∈Ioo (-(π/2)) (π/2))
    (hm : modulus (sin a^2) (sin b^2) x∈Ioo (0:ℝ) 1) (j : ℕ) :
    Tendsto (fun i => iteratedDeriv j (normalizedLevel a b (R i)) (X i)) l
      (𝓝 (iteratedDeriv j (height (sin a^2) (sin b^2)) x)) := by
  have inv := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop hR
  have pair := hx.prodMk_nhds inv
  have limit := (ray_jet_continuous nx pa pb hm j).tendsto.comp pair
  have atZero := (zero_germ nx pa pb hm).iteratedDeriv_eq j
  change transverseJet a b j (x,0)=_ at atZero
  rw [←atZero]
  apply limit.congr'
  have data := local_data nx pa pb hm
  filter_upwards [hR.eventually_gt_atTop 0,pair.eventually (eventually_eventually_nhds.mpr data)] with i hi near
  have line : Tendsto (fun u : ℝ => (u,1/R i)) (𝓝 (X i)) (𝓝 (X i,1/R i)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [line.eventually near] with u hu
  exact ray_extension_slice hi hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2

theorem ray_compact_derivatives {a b : ℝ} (pa : a∈Ioo (-(π/2)) (π/2)) (pb : b∈Ioo (-(π/2)) (π/2))
    {K : Set ℝ} (compact : IsCompact K)
    (regular : ∀ x∈K, x≠0 ∧ modulus (sin a^2) (sin b^2) x∈Ioo (0:ℝ) 1) (j : ℕ) :
    TendstoUniformlyOn (fun R => iteratedDeriv j (normalizedLevel a b R))
      (iteratedDeriv j (height (sin a^2) (sin b^2))) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact compact).mp
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  obtain ⟨nz,hm⟩ := regular x hx
  have S : Tendsto (fun p : ℝ×ℝ => p.2) (atTop ×ˢ 𝓝[K] x) (𝓝 x) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have lim := ray_derivative_limit tendsto_fst S nz pa pb hm j
  have Z := (zero_germ nz pa pb hm).iteratedDeriv j
  have C := (ray_jet_continuous nz pa pb hm j).comp (f:=fun u : ℝ => (u,(0:ℝ))) (continuousAt_id.prodMk continuousAt_const)
  have hc : ContinuousAt (iteratedDeriv j (height (sin a^2) (sin b^2))) x := C.congr Z
  exact ((hc.tendsto.comp S).prodMk_nhds lim).mono_right (nhds_le_uniformity _)

private theorem drift_sign {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) : 0<Seam.cellDrift m ∧ 0<deriv Seam.cellDrift m := by
  have hk : √m∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr hm.1,by simpa using sqrt_lt_sqrt hm.1.le hm.2⟩
  have lo := (full _ hk.1 hk.2).E_lt_K
  rw [full_E,full_K] at lo
  have he : 0<Floquet.E (√m) := by simpa only [full_E] using (full _ hk.1 hk.2).E_pos
  exact ⟨mul_pos (by norm_num) (sub_pos.mpr lo),(Seam.drift_derivative hm).deriv ▸ div_pos (by positivity) (sub_pos.mpr hm.2)⟩

theorem ray_stationary_test {u v x : ℝ} (nx : x≠0) (hm : modulus u v x∈Ioo (0:ℝ) 1) :
    deriv (height u v) x=0 ↔ x^2=|v-u| := by
  let m := modulus u v x
  have D := (Seam.drift_derivative hm).differentiableAt.hasDerivAt
  have L := drift_sign hm
  have F := ((hasDerivAt_const m (1:ℝ)).div D L.1.ne').comp x (ray_first_derivative u v nx)
  have e : deriv (height u v) x=(-deriv Seam.cellDrift m/Seam.cellDrift m^2)*modulusSlope u v x :=
    F.deriv.trans (by ring)
  rw [e,mul_eq_zero,or_iff_right (div_ne_zero (neg_ne_zero.mpr L.2.ne') (pow_ne_zero 2 L.1.ne'))]
  unfold modulusSlope
  constructor
  · intro h
    field_simp [nx] at h
    apply (sq_eq_sq₀ (sq_nonneg x) (abs_nonneg _)).mp
    rw [sq_abs];nlinarith only [h]
  · intro eq
    rw [←sq_abs (v-u),←eq];field_simp [nx];ring

theorem ray_interior_exclusion {a b : ℝ} (pa : a∈Ioo (-(π/2)) (π/2)) (pb : b∈Ioo (-(π/2)) (π/2))
    {K : Set ℝ} (compact : IsCompact K)
    (regular : ∀ x∈K, x≠0 ∧ modulus (sin a^2) (sin b^2) x∈Ioo (0:ℝ) 1)
    (away : ∀ x∈K, x^2≠|sin b^2-sin a^2|) :
    ∀ᶠ R in atTop, ∀ x∈K, deriv (normalizedLevel a b R) x≠0 := by
  rcases K.eq_empty_or_nonempty with rfl|nonempty
  · simp
  let h := height (sin a^2) (sin b^2)
  have cont : ContinuousOn (fun x => |deriv h x|) K := by
    intro x hx
    obtain ⟨nz,hm⟩ := regular x hx
    have C := (ray_jet_continuous nz pa pb hm 1).comp (f:=fun u : ℝ => (u,(0:ℝ))) (continuousAt_id.prodMk continuousAt_const)
    have Z := (zero_germ nz pa pb hm).iteratedDeriv 1
    have V : ContinuousAt (iteratedDeriv 1 h) x := C.congr Z
    simpa only [iteratedDeriv_one] using V.abs.continuousWithinAt
  obtain ⟨y,hy,minimal⟩ := compact.exists_isMinOn nonempty cont
  have pos : 0 < abs (deriv h y) := abs_pos.mpr (fun z => away y hy ((ray_stationary_test (regular y hy).1 (regular y hy).2).mp z))
  have U := Metric.tendstoUniformlyOn_iff.mp (ray_compact_derivatives pa pb compact regular 1) _ pos
  filter_upwards [U] with R ur
  intro x hx eq
  have near := ur x hx
  simp only [iteratedDeriv_one,eq,Real.dist_eq,sub_zero] at near
  exact (not_lt_of_ge (minimal hx)) near

/-- A smooth stationary branch in reciprocal radius, unique in a neighborhood of each limiting peak. -/
theorem ray_peak_branch {a b x : ℝ} (nx : x≠0) (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (hm : modulus (sin a^2) (sin b^2) x∈Ioo (0:ℝ) 1)
    (peak : x^2=|sin b^2-sin a^2|) :
    ∃ g : ℝ→ℝ, g 0=x ∧ DifferentiableAt ℝ g 0 ∧
      ∀ᶠ p : ℝ×ℝ in 𝓝 (x,0), (transverseJet a b 1 p=0 ↔ g p.2=p.1) ∧ transverseJet a b 2 p<0 := by
  have floor := (ray_floor nx).2.mpr peak
  have ha := floor ▸ hm
  obtain ⟨_,curv⟩ := ray_profile_curvature nx peak ha
  have neg := drift_sign ha
  have down : deriv (deriv (height (sin a^2) (sin b^2))) x<0 := by rw [curv];exact div_neg_of_neg_of_pos (by linarith [neg.2]) (sq_pos_of_pos neg.1)
  have Z := (zero_germ nx pa pb hm).iteratedDeriv_eq 1
  have zero : transverseJet a b 1 (x,0)=0 := Z.trans (by rw [iteratedDeriv_one];exact (ray_stationary_test nx hm).mpr peak)
  have W := (zero_germ nx pa pb hm).iteratedDeriv_eq 2
  change transverseJet a b 2 (x,0)=_ at W
  have two : transverseJet a b 2 (x,0)<0 := W ▸ (by simpa only [show 2=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero] using down)
  let G (q : ℝ×ℝ) := transverseJet a b 1 (q.2,q.1)
  let D := fderiv ℝ G (0,x)
  have sm : ContDiffAt ℝ ∞ (transverseJet a b 1) (x,0) := Trial.partial_jet_smooth (ray_extension_smooth nx pa pb hm) 1
  have sw : ContDiffAt ℝ ∞ (fun q : ℝ×ℝ => (q.2,q.1)) (0,x) := by fun_prop
  have gs := sm.comp (0,x) sw
  have Gs : ContDiffAt ℝ ∞ G (0,x) := gs
  have H := Gs.hasStrictFDerivAt (by simp)
  have col := H.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x (0:ℝ)).prodMk (hasDerivAt_id' x))
  have d : D (0,1)=transverseJet a b 2 (x,0) := by
    rw [← show deriv (fun v => G (0,v)) x=D (0,1) from col.deriv]
    simp only [G,transverseJet,show 2=1+1 by rfl,iteratedDeriv_succ]
  have inv : (D.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (D (0,1)) (d ▸ two.ne)),?_⟩
    ext;change 1*D (0,1)=D (0,1);rw [one_mul]
  let g := H.implicitFunctionOfProdDomain inv
  have matchG := H.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv
  refine ⟨g,matchG.self_of_nhds.mp rfl,(H.hasStrictFDerivAt_implicitFunctionOfProdDomain inv).differentiableAt,?_⟩
  have swap : Tendsto (fun p : ℝ×ℝ => (p.2,p.1)) (𝓝 (x,0)) (𝓝 (0,x)) := continuousAt_snd.prodMk continuousAt_fst
  filter_upwards [swap.eventually matchG,(ray_jet_continuous nx pa pb hm 2) (Iio_mem_nhds two)] with p e neg
  change (transverseJet a b 1 p=transverseJet a b 1 (x,0) ↔ g p.2=p.1) at e
  exact ⟨zero ▸ e,neg⟩

private theorem match_near {a b x : ℝ} (nx : x≠0) (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (hm : modulus (sin a^2) (sin b^2) x∈Ioo (0:ℝ) 1) :
    ∀ᶠ p : ℝ×ℝ in 𝓝 (x,0), ∀ R>0, p.2=1/R → ∀ j,
      transverseJet a b j p=iteratedDeriv j (normalizedLevel a b R) p.1 := by
  filter_upwards [eventually_eventually_nhds.mpr (local_data nx pa pb hm)] with p near
  intro R hi eq j
  have line : Tendsto (fun u : ℝ => (u,p.2)) (𝓝 p.1) (𝓝 p) := tendsto_id.prodMk_nhds tendsto_const_nhds
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [line.eventually near] with u hu
  rw [eq] at hu ⊢
  exact ray_extension_slice hi hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2

theorem ray_finite_peak {a b x : ℝ} (nx : x≠0) (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (hm : modulus (sin a^2) (sin b^2) x∈Ioo (0:ℝ) 1)
    (peak : x^2=|sin b^2-sin a^2|) :
    ∃ (g : ℝ→ℝ) (lo hi C : ℝ), g 0=x ∧ DifferentiableAt ℝ g 0 ∧ x∈Ioo lo hi ∧
      ∀ᶠ R in atTop, let u := g (1/R)
        u∈Ioo lo hi ∧ (∀ v∈Ioo lo hi, deriv (normalizedLevel a b R) v=0 ↔ v=u) ∧
        deriv (deriv (normalizedLevel a b R)) u<0 ∧
        abs (R*normalizedLevel a b R u-R*height (sin a^2) (sin b^2) x)≤C := by
  obtain ⟨g,g0,dg,branch⟩ := ray_peak_branch nx pa pb hm peak
  have both := branch.and (match_near nx pa pb hm)
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp both
  obtain ⟨lo,hi,inside,small⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  let value (s : ℝ) := extension a b (g s,s)
  have D : DifferentiableAt ℝ value 0 := by
    have sm := (ray_extension_smooth nx pa pb hm).differentiableAt (by simp)
    rw [←g0] at sm
    have path : DifferentiableAt ℝ (fun s : ℝ => (g s,s)) 0 := dg.prodMk differentiableAt_id
    have composed := sm.comp (f:=fun s : ℝ => (g s,s)) 0 path
    exact composed
  obtain ⟨C,bd⟩ := D.hasDerivAt.isBigO_sub.bound
  have v0 : value 0=height (sin a^2) (sin b^2) x := by
    dsimp [value];rw [g0];exact (zero_germ nx pa pb hm).eq_of_nhds
  have inv : Tendsto (fun R : ℝ => 1/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have gnear := (dg.continuousAt.tendsto.comp inv)
  rw [g0] at gnear
  refine ⟨g,lo,hi,C,g0,dg,inside,?_⟩
  filter_upwards [inv.eventually hV,inv.eventually bd,gnear.eventually (Ioo_mem_nhds inside.1 inside.2),
    eventually_gt_atTop (0:ℝ)] with R rv norm gu pos
  let u := g (1/R)
  have atU := sub (show (u,1/R)∈U ×ˢ V from ⟨small gu,rv⟩)
  have comp (j : ℕ) := atU.2 R pos rfl j
  refine ⟨gu,?_,?_,?_⟩
  · intro v hv
    have atV := sub (show (v,1/R)∈U ×ˢ V from ⟨small hv,rv⟩)
    have E := atV.2 R pos rfl 1
    rw [iteratedDeriv_one] at E
    exact E ▸ (atV.1.1.trans eq_comm)
  · have E := comp 2
    rw [show 2=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one] at E
    exact E ▸ atU.1.2
  · have eq : value (1/R)=normalizedLevel a b R u := comp 0
    simp only [v0,sub_zero,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr pos)] at norm
    rw [eq] at norm
    rw [←mul_sub,abs_mul,abs_of_pos pos]
    calc R*|normalizedLevel a b R u-height (sin a^2) (sin b^2) x| ≤ R*(C*(1/R)) := mul_le_mul_of_nonneg_left norm pos.le
         _ = C := by field_simp

/-- Bounding the first elliptic integrand by a constant suffices for the tail estimate. -/
theorem ray_drift_ratio_bound {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    0<Seam.cellDrift m/deriv Seam.cellDrift m ∧
      Seam.cellDrift m/deriv Seam.cellDrift m≤π*√(1-m) := by
  let k := √m
  have kk : k^2=m := sq_sqrt hm.1.le
  have hk : k∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr hm.1,by simpa using sqrt_lt_sqrt hm.1.le hm.2⟩
  have r := sub_pos.mpr hm.2
  have hp := sqrt_pos.mpr r
  have E : 1≤Floquet.E k := completeSecond_ge_one hk
  have H := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (a:=(0:ℝ)) (b:=π/2) (by positivity)
    ((weight_continuous k hk.1 hk.2).intervalIntegrable _ _)
    (intervalIntegrable_const (c:=1/√(1-m))) (fun t _ => by
      apply one_div_le_one_div_of_le hp
      change √(1-m)≤√(1-k^2*sin t^2)
      rw [kk];apply sqrt_le_sqrt;nlinarith [mul_le_mul_of_nonneg_left (sin_sq_le_one t) hm.1.le])
  have Kcap : K k≤(π/2)/√(1-m) := by
    simpa [K,firstIntegral,intervalIntegral.integral_const,div_eq_mul_inv] using H
  have cap := (le_div_iff₀ hp).mp Kcap
  have pos := drift_sign hm
  refine ⟨div_pos pos.1 pos.2,(div_le_iff₀ pos.2).mpr ?_⟩
  rw [(Seam.drift_derivative hm).deriv]
  change 4*(K k-Floquet.E k)≤π*√(1-m)*(2*Floquet.E k/(1-m))
  rw [←mul_div_assoc,le_div_iff₀ r]
  calc 4*(K k-Floquet.E k)*(1-m) ≤ 4*K k*(1-m) := by nlinarith [mul_nonneg (by linarith : 0≤Floquet.E k) r.le]
       _ = 4*(K k*√(1-m))*√(1-m) := by linear_combination -4*K k*sq_sqrt r.le
       _ ≤ 4*(π/2)*√(1-m) := by gcongr
       _ ≤ π*√(1-m)*(2*Floquet.E k) := by nlinarith [mul_le_mul_of_nonneg_left E (mul_nonneg pi_pos.le hp.le)]

theorem ray_drift_ratio_limit : Tendsto (fun m => Seam.cellDrift m/deriv Seam.cellDrift m)
    (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have N : ∀ᶠ m in 𝓝[<] (1:ℝ), m∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have H : ContinuousAt (fun m : ℝ => π*√(1-m)) 1 := by fun_prop
  exact squeeze_zero' (N.mono fun _ h => (ray_drift_ratio_bound h).1.le)
    (N.mono fun _ h => (ray_drift_ratio_bound h).2) (by simpa using H.continuousWithinAt.tendsto (s:=Iio 1))

open SignType in
theorem ray_tail_slope {P m : ℝ→ℝ} {x c p d : ℝ} (hp : HasDerivAt P p x)
    (hd : HasDerivAt m d x) (hm : m x∈Ioo (0:ℝ) 1)
    (dominates : abs p * (Seam.cellDrift (m x)/deriv Seam.cellDrift (m x))<P x*|d|) :
    sign (deriv (fun u => P u/Seam.cellDrift (m u)-c) x)= -sign d := by
  have L := drift_sign hm
  have F := (hp.div ((Seam.drift_derivative hm).differentiableAt.hasDerivAt.comp x hd) L.1.ne').sub_const c
  change sign (deriv (fun u => (P / (Seam.cellDrift ∘ m)) u - c) x)=_
  rw [F.deriv];simp only [Function.comp_apply]
  rw [←mul_div_assoc,div_lt_iff₀ L.2] at dominates
  rcases le_or_gt 0 d with ge|lt
  · have nz : 0<d := by
      by_contra! h
      rw [le_antisymm h ge,abs_zero,mul_zero,zero_mul] at dominates
      exact dominates.not_ge (mul_nonneg (abs_nonneg _) L.1.le)
    rw [abs_of_pos nz] at dominates
    have H : p*Seam.cellDrift (m x)<P x*(deriv Seam.cellDrift (m x)*d) := by
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self p) L.1.le]
    rw [sign_neg (div_neg_of_neg_of_pos (sub_neg.mpr H) (sq_pos_of_pos L.1)),sign_pos nz]
  · rw [abs_of_neg lt] at dominates
    have H : P x*(deriv Seam.cellDrift (m x)*d)<p*Seam.cellDrift (m x) := by
      nlinarith [mul_le_mul_of_nonneg_right (neg_le_abs p) L.1.le]
    rw [sign_pos (div_pos (sub_pos.mpr H) (sq_pos_of_pos L.1)),sign_neg lt,neg_neg]

theorem ray_tail_neighborhood {a b x : ℝ} {edge : ℝ→ℝ} (limit : Tendsto edge atTop (𝓝 x))
    (nx : x≠0) (sa : abs (sin a)<1) (sb : abs (sin b)<1)
    (unit : modulus (sin a^2) (sin b^2) x=1) :
    ∃ δ>0, ∃ sMax<1, ∃ mc>sMax^2, ∃ γ>0, ∀ᶠ R in atTop, ∀ z, abs (z-edge R)<δ →
      abs (sin (movingAngle a R z))<sMax ∧ abs (sin (movingAngle b R z))<sMax ∧
      mc<movingModulus a b R z ∧ γ<abs (deriv (movingModulus a b R) z) := by
  let m := localModulus a b
  let sMax := (1+max (abs (sin a)) (abs (sin b)))/2
  have maxlt := max_lt sa sb
  have lt : sMax<1 := by dsimp [sMax];linarith
  have pos : 0≤sMax := by dsimp [sMax];positivity
  have sl : sMax^2<1 := by nlinarith [mul_pos (sub_pos.mpr lt) (by linarith : 0<1+sMax)]
  let mc := (sMax^2+1)/2
  have lower : sMax^2<mc := by dsimp [mc];linarith
  have upper : mc<1 := by dsimp [mc];linarith
  have angle (c : ℝ) : ContDiffAt ℝ ∞ (localAngle c) (x,0) := by
    have mul : ContDiffAt ℝ ∞ (fun p : ℝ×ℝ => p.1*p.2) (x,0) := contDiffAt_fst.mul contDiffAt_snd
    have arcs := (contDiffAt_arcsin (n:=∞) (by norm_num : x*0≠ -1) (by norm_num : x*0≠1)).comp (x,0) mul
    exact (contDiffAt_const (c:=c)).sub arcs
  have smooth : ContDiffAt ℝ ∞ m (x,0) := by
    have A := angle a
    have B := angle b
    change ContDiffAt ℝ ∞ (fun p : ℝ×ℝ => modulus (sin (localAngle a p)^2) (sin (localAngle b p)^2) p.1) (x,0)
    unfold modulus;fun_prop (disch := exact pow_ne_zero 2 nx)
  let J (p : ℝ×ℝ) := deriv (fun u => m (u,p.2)) p.1
  have cj : ContinuousAt J (x,0) := by simpa only [iteratedDeriv_one] using (Trial.partial_jet_smooth smooth 1).continuousAt
  have j0 : J (x,0)=modulusSlope (sin a^2) (sin b^2) x := by
    simpa [J,m,localModulus,localAngle] using (ray_first_derivative (sin a^2) (sin b^2) nx).deriv
  have nonzero : J (x,0)≠0 := by
    rw [j0];intro h
    unfold modulusSlope at h;field_simp [nx] at h
    have peak : x^2=|sin b^2-sin a^2| := by
      apply (sq_eq_sq₀ (sq_nonneg x) (abs_nonneg _)).mp;rw [sq_abs];nlinarith only [h]
    have eq := (ray_floor nx).2.mpr peak
    rw [unit] at eq
    have sq {t : ℝ} (h : abs t<1) : t^2<1 := by nlinarith [sq_abs t,mul_pos (sub_pos.mpr h) (by linarith [abs_nonneg t] : 0<1+abs t)]
    exact (max_lt (sq sa) (sq sb)).ne eq.symm
  let γ := abs (J (x,0))/2
  have gp : 0<γ := half_pos (abs_pos.mpr nonzero)
  have ja : ∀ᶠ p in 𝓝 (x,(0:ℝ)), γ<abs (J p) := cj.abs (Ioi_mem_nhds (half_lt_self (abs_pos.mpr nonzero)))
  have S (c : ℝ) (h : abs (sin c)<sMax) :
      ∀ᶠ p in 𝓝 (x,(0:ℝ)), abs (sin (localAngle c p))<sMax :=
    (continuous_sin.continuousAt.comp (angle c).continuousAt).abs (Iio_mem_nhds (by simpa [localAngle] using h))
  have A := S a (by dsimp [sMax];linarith [le_max_left (abs (sin a)) (abs (sin b))])
  have B := S b (by dsimp [sMax];linarith [le_max_right (abs (sin a)) (abs (sin b))])
  have M : ∀ᶠ p in 𝓝 (x,(0:ℝ)), mc<m p := smooth.continuousAt (Ioi_mem_nhds (show mc<m (x,0) by simpa [m,localModulus,localAngle,unit] using upper))
  let l := (atTop : Filter ℝ) ×ˢ 𝓝 (0:ℝ)
  have inv : Tendsto (fun R : ℝ => 1/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have move : Tendsto (fun p : ℝ×ℝ => (p.2+edge p.1,1/p.1)) l (𝓝 (x,0)) := by
    have E := (tendsto_snd (f:=atTop) (g:=𝓝 (0:ℝ))).add (limit.comp tendsto_fst)
    simpa only [l,Function.comp_def,zero_add] using E.prodMk_nhds (inv.comp tendsto_fst)
  obtain ⟨U,uR,V,v0,cover⟩ := mem_prod_iff.mp (move.eventually (A.and (B.and (M.and ja))))
  obtain ⟨δ,dp,ball⟩ := Metric.mem_nhds_iff.mp v0
  refine ⟨δ,dp,sMax,lt,mc,lower,γ,gp,?_⟩
  filter_upwards [uR] with R hr
  intro z hz
  have mem : z-edge R∈V := ball (by simpa [Metric.mem_ball,Real.dist_eq] using hz)
  have H := cover (show (R,z-edge R)∈U ×ˢ V from ⟨hr,mem⟩)
  change abs (sin (localAngle a (z-edge R+edge R,1/R)))<_ ∧ _ at H
  simp only [sub_add_cancel] at H
  have E : (fun u => m (u,1/R))=movingModulus a b R := by
    funext u;simp only [m,movingModulus,localModulus,localAngle,movingAngle,one_div,←div_eq_mul_inv]
  rw [←E]
  simpa only [J,localAngle,movingAngle,one_div,←div_eq_mul_inv] using H

theorem ray_four_tail_neighborhoods {a b σ τ : ℝ} (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (generic : sin a^2≠sin b^2)
    (hs : σ∈({-1,1}:Set ℝ)) (ht : τ∈({-1,1}:Set ℝ)) :
    ∃ δ>0, ∃ sMax<1, ∃ mc>sMax^2, ∃ γ>0, ∀ᶠ R in atTop, ∀ z, abs (z-cut a b R σ τ)<δ →
      abs (sin (movingAngle a R z))<sMax ∧ abs (sin (movingAngle b R z))<sMax ∧
      mc<movingModulus a b R z ∧ γ<abs (deriv (movingModulus a b R) z) := by
  let x := σ*cos a-τ*cos b
  have ca := cos_pos_of_mem_Ioo pa
  have cb := cos_pos_of_mem_Ioo pb
  have bound {t : ℝ} (c : 0<cos t) : abs (sin t)<1 := by
    nlinarith [sq_abs (sin t),abs_nonneg (sin t),sq_pos_of_pos c,sin_sq_add_cos_sq t]
  have ne : cos a≠cos b := by
    intro eq;apply generic
    nlinarith [sin_sq_add_cos_sq a,sin_sq_add_cos_sq b,congrArg (·^2) eq]
  have nx : x≠0 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hs ht
    dsimp [x]
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> intro H <;> apply ne <;> linarith
  apply ray_tail_neighborhood (x:=x) (ray_endpoint_limit (σ*cos a-τ*cos b) (σ*sin a-τ*sin b)) nx (bound ca) (bound cb)
  have f := ray_unit_factor (a:=a) (b:=b) nx
  have Z : (x^2-(cos a-cos b)^2)*(x^2-(cos a+cos b)^2)=0 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hs ht
    dsimp [x]
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (f.trans Z)).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 nx)))

end SE2Inverse.RayProfile
