import SE2Conjugate.FixedCellCutSource

noncomputable section
namespace SE2Inverse.RayProfile
open Real Set Filter JacobiConcrete JacobiConcrete.Seam
open scoped Topology

/-- The full-cell longitudinal drift increases with the squared modulus. -/
theorem fixed_cell_drift_strict : StrictMonoOn cellDrift (Ioo (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun m hm => (drift_derivative hm).continuousAt.continuousWithinAt
  · intro m h
    have hm := interior_subset h
    rw [(drift_derivative hm).deriv]
    have e := completeSecond_ge_one (show sqrt m ∈ Ioo (0:ℝ) 1 from ⟨sqrt_pos.2 hm.1,by simpa using sqrt_lt_sqrt hm.1.le hm.2⟩)
    exact div_pos (by change 0<2*Floquet.E (sqrt m);linarith) (sub_pos.mpr hm.2)

/-- On a closed interior angle strip, zero wrap and zero cell level impose
a uniform upper bound on the longitudinal displacement. -/
theorem zero_wrap_longitudinal_bound {S : ℝ} (hs : 0≤S) (hs1 : S<1) :
    ∃ B : ℝ, ∀ T : Trial, ∀ h : T.Admissible, |T.θ|<π →
      |T.z/T.h|≤S → |T.D/T.h|≤S →
      Trial.tailCoefficient T.f T.g T.θ=0 → T.physicalLevel h=0 → T.A≤B := by
  let c := (1+S^2)/2
  have sq : S^2<1 := by nlinarith [mul_pos (sub_pos.mpr hs1) (show 0<1+S by linarith)]
  have hc : c∈Ioo (0:ℝ) 1 := ⟨by dsimp [c];positivity,by dsimp [c];linarith⟩
  obtain ⟨C,cpos,strip⟩ := short_uniform_strip hs (show S^2<c by dsimp [c];linarith) hc.2.le
  refine ⟨max (cellDrift c) (2*C),?_⟩
  intro T h head s t wrap level
  by_cases small : T.m≤c
  · obtain ⟨lo,hi⟩ := T.residual_range h
    have eq := (div_eq_iff (lo.trans hi).ne').mp level
    exact (show T.A≤cellDrift c by linarith [fixed_cell_drift_strict.monotoneOn h.2.2.2 hc small]).trans (le_max_left ..)
  · have domain : T.m∈Icc c 1 := ⟨le_of_not_ge small,h.2.2.2.2.le⟩
    have bound (z : ℝ) {y : ℝ} (hy : |y|≤S) : |cosineSign z*shortIntegral y T.m|≤C := by
      rw [abs_mul];simp only [cosineSign];split <;> simpa using (strip T.m domain y (abs_le.mp hy)).1
    obtain ⟨_,F,G⟩ := T.data_spec h.1
    have ns {u v : ℝ} (eq : u^2+v^2=T.m) (sv : |v|≤S) : u≠0 := by
      intro z
      have vv := sq_le_sq' (abs_le.mp sv).1 (abs_le.mp sv).2
      rw [z] at eq
      dsimp [c] at small
      nlinarith
    have f := ns F s
    have g := ns G t
    have residual := T.physical_tail_formula h head f g
    rw [level,wrap,sub_zero,eq_comm,div_eq_zero_iff] at residual
    have nonzero := (T.residual_range h).1.trans (T.residual_range h).2
    have eq := residual.resolve_right nonzero.ne'
    exact (show T.A≤2*C by linarith [(abs_le.mp (bound T.f s)).1,(abs_le.mp (bound T.g t)).2]).trans (le_max_right ..)

/-- Along a ray with principal endpoint angles, no bounded transverse
trial with zero wrap can hit cell zero once the radius is large enough. -/
theorem ray_zero_wrap_exclusion {a b : ℝ}
    (pa : a∈Ioo (-(π/2)) (π/2)) (pb : b∈Ioo (-(π/2)) (π/2)) :
    ∀ᶠ R : ℝ in atTop, ∀ x : ℝ, |x|≤2 → x≠0 →
      ∀ h : (trial a b R x).Admissible,
      Trial.tailCoefficient (trial a b R x).f (trial a b R x).g (a-b)=0 →
      (trial a b R x).physicalLevel h≠0 := by
  have sine {c : ℝ} (hc : c∈Ioo (-(π/2)) (π/2)) : |sin c|<1 := by
    nlinarith [sq_abs (sin c),sin_sq_add_cos_sq c,sq_pos_of_pos (cos_pos_of_mem_Ioo hc),abs_nonneg (sin c)]
  let S := (1+max |sin a| |sin b|)/2
  have mx := max_lt (sine pa) (sine pb)
  have ss : 0≤S := by dsimp [S];positivity
  have st : S<1 := by dsimp [S];linarith
  obtain ⟨B,limit⟩ := zero_wrap_longitudinal_bound ss st
  have angle (c : ℝ) : Continuous (fun w : ℝ => c-arcsin w) := continuous_const.sub continuous_arcsin
  have ang (c : ℝ) (hc : |sin c|<S) : ∀ᶠ w : ℝ in 𝓝 0, |sin (c-arcsin w)|<S := by
    apply ((continuous_sin.comp (angle c)).abs.continuousAt (x:=0)).eventually_lt continuousAt_const
    simpa using hc
  have near := (ang a (by dsimp [S];linarith [le_max_left |sin a| |sin b|])).and
    ((ang b (by dsimp [S];linarith [le_max_right |sin a| |sin b|])).and
    ((angle a).continuousAt (x:=0) (Ioo_mem_nhds (by simpa using pa.1) (by simpa using pa.2))))
  obtain ⟨δ,dp,ball⟩ := Metric.mem_nhds_iff.mp near
  have shrink : Tendsto (fun R : ℝ => 2/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [shrink.eventually (Iio_mem_nhds dp),eventually_gt_atTop (max 4 (B+1))] with R sm big
  intro x bound nx h wrap level
  have large := (le_max_left ..).trans_lt big
  have rp : 0<R := by linarith
  have slim : |x/R|<δ := by rw [abs_div,abs_of_pos rp];exact (div_le_div_of_nonneg_right bound rp.le).trans_lt sm
  obtain ⟨sa,sb,principal⟩ := ball (show x/R∈Metric.ball 0 δ by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using slim)
  let T := trial a b R x
  have angA : arctan T.z=movingAngle a R x := arctan_tan principal.1 principal.2
  have angB : movingAngle b R x=movingAngle a R x-T.θ := by dsimp [T,trial,movingAngle];ring
  have lo : T.z/T.h=sin (movingAngle a R x) := angA ▸ (sin_arctan T.z).symm
  have hi : T.D/T.h=sin (movingAngle b R x) := by
    rw [angB,←angA,sin_sub,sin_arctan,cos_arctan];unfold Trial.D Trial.h;ring
  have le := limit T h (abs_lt.mpr ⟨by change -π<a-b;linarith [pa.1,pb.2],by change a-b<π;linarith [pa.2,pb.1]⟩)
    (lo ▸ sa.le) (hi ▸ sb.le) wrap level
  have est := fixed_cell_longitudinal (b:=b) (by linarith : 2<R) bound nx principal
  have cap : 4/R≤1 := (div_le_iff₀ rp).mpr (by linarith)
  change T.A≤B at le
  change |T.A-R|≤4/R at est
  linarith [(abs_le.mp (est.trans cap)).1,(le_max_right 4 (B+1)).trans_lt big]
end SE2Inverse.RayProfile
