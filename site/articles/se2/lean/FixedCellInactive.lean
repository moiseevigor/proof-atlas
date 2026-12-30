import SE2Conjugate.FixedCellOccupancy

noncomputable section
namespace SE2Inverse.RayProfile
open Real Set Filter JacobiConcrete JacobiConcrete.Seam Boundary
open scoped Topology

private def cutF (a b : ℝ) (p : ℝ×ℝ) :=
  (p.1^2+sin (localAngle b p)^2-sin (localAngle a p)^2)/(2*p.1)

private theorem sign_stable {X : Type*} {l : Filter X} {f : X → ℝ} {w u : ℝ}
    (h : Tendsto f l (𝓝 (u*w))) (hw : 0<w) (hu : u^2=1) :
    ∀ᶠ i in l, f i≠0 ∧ cosineSign (f i)=u := by
  rcases sq_eq_one_iff.mp hu with rfl|rfl
  · filter_upwards [h.eventually (Ioi_mem_nhds (by simpa using hw : 0<1*w))] with i hi
    exact ⟨hi.ne',if_pos hi⟩
  · filter_upwards [h.eventually (Iio_mem_nhds (by linarith : -1*w<0))] with i hi
    exact ⟨hi.ne,if_neg hi.le.not_gt⟩

/-- Around a generic signed cut the physical wrap coefficient stabilizes
jointly in offset and inverse radius, also for the zero-coefficient arm. -/
theorem signed_arm_wrap_stable {a b : ℝ} (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (generic : cos a≠cos b) (i : ArmSigns) :
    ∀ᶠ p : ℝ×ℝ in 𝓝 (armCenter a b i,0), 0<p.2 →
      let t := trial a b (1/p.2) p.1
      Trial.tailCoefficient t.f t.g (a-b)=armWrap a b i := by
  let x := armCenter a b i
  let u := armSign i.1
  let v := armSign i.2
  have sq (j : Bool) : armSign j^2=1 := by cases j <;> norm_num [armSign]
  have nx := ((signed_arm_geometry pa pb generic).2 i).1
  have coord : cutF a b (x,0)=u*cos a := by
    have hu := sq i.1
    have hv := sq i.2
    dsimp [cutF,localAngle,x,armCenter,u]
    apply (div_eq_iff (mul_ne_zero (by norm_num) nx)).2
    simp only [mul_zero,arcsin_zero,sub_zero,armCenter]
    nlinarith only [sin_sq_add_cos_sq a,sin_sq_add_cos_sq b,
      congrArg (fun z => z*cos a^2) hu,congrArg (fun z => z*cos b^2) hv]
  have A (c : ℝ) : Continuous (localAngle c) := by unfold localAngle;fun_prop
  have F : ContinuousAt (cutF a b) (x,0) := by unfold cutF;fun_prop (disch := exact mul_ne_zero (by norm_num) nx)
  have fsign := sign_stable (coord ▸ F.tendsto) (cos_pos_of_mem_Ioo pa) (sq i.1)
  have G := F.sub (continuousAt_fst (p:=(x,(0:ℝ))))
  have gzero : cutF a b (x,0)-x=v*cos b := by rw [coord];change u*cos a-(u*cos a-v*cos b)=v*cos b;ring
  have limitG : Tendsto (fun p : ℝ×ℝ => cutF a b p-p.1) (𝓝 (x,0)) (𝓝 (v*cos b)) := by rw [←gzero];exact G.tendsto
  have gsign := sign_stable limitG (cos_pos_of_mem_Ioo pb) (sq i.2)
  have ins : Continuous (fun p : ℝ×ℝ => |p.1*p.2|) := by fun_prop
  filter_upwards [fsign,gsign,continuousAt_fst.eventually_ne nx,
    (A a).continuousAt (Ioo_mem_nhds (by simpa [localAngle] using pa.1) (by simpa [localAngle] using pa.2)),
    ins.continuousAt (Iio_mem_nhds (by simp : |x*0|<(1:ℝ)))] with p fs gs pz angle small
  change |p.1*p.2|<1 at small
  change localAngle a p∈Ioo (-(π/2)) (π/2) at angle
  intro sp
  let R := 1/p.2
  let t := trial a b R p.1
  have rp : 0<R := one_div_pos.mpr sp
  have inv : 1/R=p.2 := one_div_one_div _
  have div : p.1/R=p.1*p.2 := by rw [←inv];ring
  have inside : |p.1|<R := by rwa [←div,abs_div,abs_of_pos rp,div_lt_one rp] at small
  have eqA (c : ℝ) : movingAngle c R p.1=localAngle c p := by simp [movingAngle,localAngle,div]
  have principal : movingAngle a R p.1∈Ioo (-(π/2)) (π/2) := (eqA a) ▸ angle
  obtain ⟨B,L,mcalc⟩ := ray_trial_coordinates (b:=b) rp inside pz principal
  change t.B=p.1 at B
  have cn : t.C≠0 := by intro e;apply pz;rw [←B];simp [Trial.B,e]
  have angle0 : arctan t.z=localAngle a p := (arctan_tan principal.1 principal.2).trans (eqA a)
  have angle1 : localAngle a p-t.θ=localAngle b p := by dsimp [t,trial,localAngle];ring
  obtain ⟨fg,F2,G2⟩ := Trial.Chart.angle_circles t cn
  rw [B] at fg
  rw [angle0] at F2
  rw [angle0,angle1] at G2
  have g : t.g=t.f-p.1 := by linarith
  have f : t.f=cutF a b p := by
    unfold cutF;apply (eq_div_iff (mul_ne_zero (by norm_num) pz)).2
    rw [g] at G2;nlinarith only [F2,G2]
  rw [f] at g
  change Trial.tailCoefficient t.f t.g (a-b)=armWrap a b i
  unfold Trial.tailCoefficient
  rw [f,g,fs.2,gs.2];rfl

theorem signed_arm_zero_empty {a b : ℝ} (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (generic : cos a≠cos b) (i : ArmSigns) (zero : armWrap a b i=0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ R : ℝ in atTop, ∀ z∈rayRootCell a b R 0, ε≤|z-armCenter a b i| := by
  have near := signed_arm_wrap_stable pa pb generic i
  rw [nhds_prod_eq] at near
  obtain ⟨U,hU,V,hV,cover⟩ := mem_prod_iff.mp near
  obtain ⟨δ,dp,ball⟩ := Metric.mem_nhds_iff.mp hU
  have inv : Tendsto (fun R : ℝ => 1/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [Ioo_mem_nhdsGT dp] with ε ep
  filter_upwards [inv.eventually hV,eventually_gt_atTop (0:ℝ),ray_zero_wrap_exclusion pa pb] with R rv rp exclude
  rintro z ⟨bound,nz,h,level⟩
  by_contra! close
  have hit := cover (show (z,1/R)∈U×ˢV from ⟨ball (show dist z (armCenter a b i)<δ from Real.dist_eq .. ▸ close.trans ep.2),rv⟩)
  have no := exclude z bound nz h (by simpa only [one_div_one_div,zero] using hit (one_div_pos.mpr rp))
  exact no (by simpa using level)
end SE2Inverse.RayProfile
