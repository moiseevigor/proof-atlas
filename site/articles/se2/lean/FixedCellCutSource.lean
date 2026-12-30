import SE2Conjugate.FixedCellArm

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

private theorem cut_coordinates {a b u v x : ℝ} (ux : u^2=1) (vx : v^2=1)
    (cutEq : x=u*cos a-v*cos b) (nx : x≠0) :
    cutF a b (x,0)=u*cos a ∧ modulus (sin a^2) (sin b^2) x=1 := by
  have P : (u*cos a)^2=cos a^2 := by rw [mul_pow,ux,one_mul]
  have Q : (v*cos b)^2=cos b^2 := by rw [mul_pow,vx,one_mul]
  have diff : sin b^2-sin a^2=x*(u*cos a+v*cos b) := by
    rw [cutEq];nlinarith only [sin_sq_add_cos_sq a,sin_sq_add_cos_sq b,P,Q]
  constructor
  · simp [cutF,localAngle]
    apply (div_eq_iff (mul_ne_zero (by norm_num) nx)).2
    nlinarith only [diff,congrArg (fun z => x*z) cutEq]
  · unfold modulus
    rw [diff,mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 nx),cutEq]
    nlinarith only [P,Q,sin_sq_add_cos_sq a,sin_sq_add_cos_sq b]

/-- On a neighborhood of the limiting signed cut, every positive-radius
zero is admissible and counts in the indicated physical cell, and conversely. -/
theorem signed_cut_physical_iff {a b u v : ℝ} (n : ℕ)
    (pa : a∈Ioo (-(π/2)) (π/2)) (pb : b∈Ioo (-(π/2)) (π/2)) (hu : u^2=1) (hv : v^2=1)
    (nx : u*cos a-v*cos b≠0) :
    let x := u*cos a-v*cos b
    let j := (n:ℝ)+(if u=v then (if 0<u*(a-b) then 1 else 0) else 1/2)
    0<j → ∀ᶠ p : ℝ×ℝ in 𝓝 (x,0), 0<p.2 →
      (armEquation a b u v j p=0 ↔
        ∃ h : (trial a b (1/p.2) p.1).Admissible, (trial a b (1/p.2) p.1).physicalLevel h=n) := by
  intro x j jp
  have coord := cut_coordinates hu hv (x:=x) rfl nx
  have A (c : ℝ) : Continuous (localAngle c) := by unfold localAngle;fun_prop
  have F : ContinuousAt (cutF a b) (x,0) := by unfold cutF;fun_prop (disch := exact mul_ne_zero (by norm_num) nx)
  have fsign := sign_stable (coord.1 ▸ F.tendsto) (cos_pos_of_mem_Ioo pa) hu
  have G := F.sub (continuousAt_fst (p:=(x,(0:ℝ))))
  have gzero : cutF a b (x,0)-x=v*cos b := by rw [coord.1];dsimp [x];ring
  have limitG : Tendsto (fun p : ℝ×ℝ => cutF a b p-p.1) (𝓝 (x,0)) (𝓝 (v*cos b)) := by rw [←gzero];exact G.tendsto
  have gsign := sign_stable limitG (cos_pos_of_mem_Ioo pb) hv
  have M : ContinuousAt (localModulus a b) (x,0) := by
    unfold localModulus modulus;fun_prop (disch := exact pow_ne_zero 2 nx)
  have m1 : localModulus a b (x,0)=1 := by simpa [localModulus,localAngle] using coord.2
  have ins : Continuous (fun p : ℝ×ℝ => |p.1*p.2|) := by fun_prop
  filter_upwards [fsign,gsign,continuousAt_fst.eventually_ne nx,
    (A a).continuousAt (Ioo_mem_nhds (by simpa [localAngle] using pa.1) (by simpa [localAngle] using pa.2)),
    ((continuous_cos.comp (A b)).continuousAt (x:=(x,(0:ℝ)))) (Ioi_mem_nhds (by simpa [localAngle] using cos_pos_of_mem_Ioo pb)),
    M (Ioi_mem_nhds (by rw [m1];norm_num : 0<localModulus a b (x,0))),
    ins.continuousAt (Iio_mem_nhds (by simp : |x*0|<(1:ℝ)))] with p fs gs pz angle cosb mpos small
  change |p.1*p.2|<1 at small
  change localAngle a p∈Ioo (-(π/2)) (π/2) at angle
  change 0<cos (localAngle b p) at cosb
  change 0<localModulus a b p at mpos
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
  change t.A=_ at L
  have cm : t.m=localModulus a b p := by simpa [movingModulus,localModulus,eqA] using mcalc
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
  have ad (low : localModulus a b p<1) : t.Admissible := by
    refine ⟨cn,?_,?_,cm ▸ ⟨mpos,low⟩⟩
    · rw [←angle1,cos_sub] at cosb
      have cp := cos_pos_of_mem_Ioo angle
      change 0<cos t.θ+tan (movingAngle a R p.1)*sin t.θ
      rw [eqA,tan_eq_sin_div_cos]
      apply (mul_pos_iff_of_pos_right cp).mp
      field_simp [cp.ne'];linarith
    · have h : 0<1-(p.1/R)^2 := by
        rw [div];nlinarith [sq_abs (p.1*p.2),mul_pos (sub_pos.mpr small) (show 0<1+|p.1*p.2| by positivity)]
      exact (div_pos_iff_of_pos_right t.h_pos).mp (L ▸ mul_pos rp (sqrt_pos.mpr h) : 0<t.A)
  have matchLevel (h : t.Admissible) : armEquation a b u v j p=0 ↔ t.physicalLevel h=n := by
    have H := physical_arm_equation (u:=u) (v:=v) (n:=n) jp rp inside pz principal
      (abs_lt.mpr ⟨by linarith [pa.1,pb.2],by linarith [pa.2,pb.1]⟩) h
    rw [inv] at H
    exact H (f ▸ fs.1) (g ▸ gs.1) (f ▸ fs.2) (g ▸ gs.2) (by unfold Trial.tailCoefficient;rw [f,g,fs.2,gs.2];rfl)
  constructor
  · intro root
    have e := (arm_equation_iff (a:=a) (b:=b) (u:=u) (v:=v) jp sp small).mp root
    exact ⟨ad e.1,(matchLevel (ad e.1)).mp root⟩
  · rintro ⟨h,lev⟩
    exact (matchLevel h).mpr lev
/-- Each nonzero signed cut of positive shifted level has exactly one nearby
physical transverse root at every sufficiently large radius. -/
theorem fixed_cell_cut_unique {a b u v : ℝ} (n : ℕ)
    (pa : a∈Ioo (-(π/2)) (π/2)) (pb : b∈Ioo (-(π/2)) (π/2)) (hu : u^2=1) (hv : v^2=1)
    (nx : u*cos a-v*cos b≠0) :
    let x := u*cos a-v*cos b
    let j := (n:ℝ)+(if u=v then (if 0<u*(a-b) then 1 else 0) else 1/2)
    0<j → ∃ δ>0, ∀ᶠ R : ℝ in atTop, ∃! z : ℝ, |z-x|<δ ∧
      ∃ h : (trial a b R z).Admissible, (trial a b R z).physicalLevel h=n := by
  intro x j jp
  have cosA := cos_pos_of_mem_Ioo pa
  have cosB := cos_pos_of_mem_Ioo pb
  have sine {c : ℝ} (h : 0<cos c) : |sin c|<1 := by
    nlinarith [sq_abs (sin c),sin_sq_add_cos_sq c,sq_pos_of_pos h,abs_nonneg (sin c)]
  have trans : modulusSlope (sin a^2) (sin b^2) x≠0 := by
    rw [signed_cut_modulus_slope hu hv nx]
    have U : u≠0 := by rintro rfl;norm_num at hu
    have V : v≠0 := by rintro rfl;norm_num at hv
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero U cosA.ne')) (mul_ne_zero V cosB.ne')) nx
  obtain ⟨g,g0,dg,roots,uniq⟩ := fixed_cell_implicit_branch (j:=j) nx (sine cosA) (sine cosB)
    (cut_coordinates hu hv (x:=x) rfl nx).2 trans (u:=u) (v:=v)
  have near := (signed_cut_physical_iff n pa pb hu hv nx jp).and uniq
  rw [nhds_prod_eq] at near
  obtain ⟨U,hU,V,hV,cover⟩ := mem_prod_iff.mp near
  obtain ⟨δ,dp,ball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨δ,dp,?_⟩
  have inv : Tendsto (fun R : ℝ => 1/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have close := (dg.continuousAt.tendsto.comp inv).eventually (Metric.ball_mem_nhds (g 0) dp)
  rw [g0] at close
  filter_upwards [inv.eventually roots,inv.eventually hV,close,eventually_gt_atTop (0:ℝ)] with R root rv gc rp
  change dist (g (1/R)) x<δ at gc
  rw [Real.dist_eq] at gc
  have equiv (z : ℝ) (hz : |z-x|<δ) : (∃ h : (trial a b R z).Admissible,
      (trial a b R z).physicalLevel h=n) ↔ g (1/R)=z := by
    have H := cover (show (z,1/R)∈U×ˢV from ⟨ball (show dist z x<δ from Real.dist_eq z x ▸ hz),rv⟩)
    simpa only [one_div_one_div] using (H.1 (one_div_pos.mpr rp)).symm.trans H.2
  exact ⟨g (1/R),⟨gc,(equiv _ gc).mpr rfl⟩,fun z hz => ((equiv z hz.1).mp hz.2).symm⟩
end SE2Inverse.RayProfile
