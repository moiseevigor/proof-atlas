import SE2Conjugate.RayCutResidue

noncomputable section
namespace SE2Inverse.RayProfile
open Real Set Filter JacobiConcrete.Seam
open scoped Topology

private theorem sign_near {X : Type*} {l : Filter X} {f : X → ℝ} {w σ : ℝ}
    (h : Tendsto f l (𝓝 (σ*w))) (hw : 0<w) (hs : σ∈({-1,1}:Set ℝ)) :
    ∀ᶠ i in l, f i≠0 ∧ cosineSign (f i)=σ := by
  simp only [mem_insert_iff,mem_singleton_iff] at hs
  rcases hs with rfl|rfl
  · have neg : (-1:ℝ)*w<0 := by linarith
    filter_upwards [h.eventually (Iio_mem_nhds neg)] with i hi
    exact ⟨ne_of_lt hi,if_neg (not_lt.mpr (le_of_lt hi))⟩
  · have pos : (1:ℝ)*w>0 := by linarith
    filter_upwards [h.eventually (Ioi_mem_nhds pos)] with i hi
    exact ⟨ne_of_gt hi,if_pos hi⟩

private theorem strict_sine {v : ℝ} (h : 0<cos v) : |sin v|<1 := by
  nlinarith [sq_abs (sin v),sq_pos_of_pos h,sin_sq_add_cos_sq v,
    abs_le.mpr ⟨neg_one_le_sin v,sin_le_one v⟩]

/-- At fixed radius every admissible approach to a regular cut has the
one-sided physical level limit once its unit-modulus numerator is positive. -/
theorem ray_cut_level_limit {a b R σ τ : ℝ} (hR : 2<R)
    (hs : σ∈({-1,1}:Set ℝ)) (ht : τ∈({-1,1}:Set ℝ))
    (head : |a-b|<π) :
    let x := cut a b R σ τ
    let s := sin (movingAngle a R x)
    let t := sin (movingAngle b R x)
    x≠0 → |x|<R → movingAngle a R x ∈ Ioo (-(π/2)) (π/2) →
    0<cos (movingAngle b R x) →
    0<R*√(1-(x/R)^2)+σ*shortIntegral s 1-τ*shortIntegral t 1 →
    ∀ {X : Type*} {l : Filter X} (B : X → ℝ) (_approach : Tendsto B l (𝓝 x))
      (adm : ∀ i, (trial a b R (B i)).Admissible),
      Tendsto (fun i => (trial a b R (B i)).physicalLevel (adm i)) l
        (𝓝[>] (-(if σ=τ then (if 0<σ*(a-b) then 1 else 0) else 1/2):ℝ)) := by
  intro x s t nx inside pa pb pos X l B approach adm
  let T := trial a b R x
  let U := fun i => trial a b R (B i)
  have ca := cos_pos_of_mem_Ioo pa
  have rad : 0<R := by linarith
  obtain ⟨trans,long,modu⟩ := ray_trial_coordinates (b:=b) rad inside nx pa
  have cne : T.C≠0 := by
    intro eq
    exact nx (trans.symm.trans (by change T.B=0; simp [Trial.B,eq]))
  have unit : T.m=1 := modu.trans ((ray_moving_unit_roots hR inside nx).mpr ⟨σ,hs,τ,ht,rfl⟩)
  have ang : arctan T.z=movingAngle a R x := arctan_tan pa.1 pa.2
  have ang2 : movingAngle a R x-T.θ=movingAngle b R x := by dsimp [T,trial,movingAngle];ring
  have S : T.z/T.h=s := by change _=sin _;rw [←ang]; exact (sin_arctan _).symm
  have V : T.D/T.h=t := by
    change _=sin _; rw [←ang2,←ang,sin_sub,sin_arctan,cos_arctan]; unfold Trial.D Trial.h;ring
  have Z : Tendsto (fun i => (U i).z) l (𝓝 T.z) := by
    have H : Tendsto (fun i => movingAngle a R (B i)) l (𝓝 (movingAngle a R x)) :=
      tendsto_const_nhds.sub (continuous_arcsin.continuousAt.tendsto.comp (approach.div_const R))
    exact (continuousAt_tan.mpr ca.ne').tendsto.comp H
  have H : Tendsto (fun i => (U i).h) l (𝓝 T.h) :=
    (tendsto_const_nhds.add (Z.pow 2)).sqrt
  have C : Tendsto (fun i => (U i).C) l (𝓝 T.C) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul Z)
  have D : Tendsto (fun i => (U i).D) l (𝓝 T.D) :=
    (Z.mul tendsto_const_nhds).sub tendsto_const_nhds
  have A : Tendsto (fun i => (U i).A) l (𝓝 T.A) :=
    ((tendsto_const_nhds.mul Z).sub tendsto_const_nhds).div H T.h_pos.ne'
  have den := (tendsto_const_nhds (x:=(2:ℝ))).mul C
  have d0 : 2*T.C≠0 := mul_ne_zero (by norm_num) cne
  have den2 := den.mul H
  have d1 := mul_ne_zero d0 T.h_pos.ne'
  have diff := (D.pow 2).sub (Z.pow 2)
  have numer := (C.pow 2).add diff
  have F : Tendsto (fun i => (U i).f) l (𝓝 T.f) := numer.div den2 d1
  have G : Tendsto (fun i => (U i).g) l (𝓝 T.g) := (diff.sub (C.pow 2)).div den2 d1
  have M : Tendsto (fun i => (U i).m) l (𝓝 T.m) :=
    ((Z.pow 2).add ((numer.div den d0).pow 2)).div (tendsto_const_nhds.add (Z.pow 2))
      (by positivity : 1+T.z^2≠0)
  rw [unit] at M
  have M' : Tendsto (fun i => (U i).m) l (𝓝[<] (1:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨M,Eventually.of_forall fun i => (adm i).2.2.2.2⟩
  obtain ⟨f,g⟩ := ray_cut_signed_cosines hR hs ht nx pa
  change T.f=_ at f
  change T.g=_ at g
  rw [f] at F
  rw [g] at G
  let c : ℝ := if σ=τ then (if 0<σ*(a-b) then 1 else 0) else 1/2
  have signs : ∀ᶠ i in l, |(U i).θ|<π ∧ (U i).f≠0 ∧ (U i).g≠0 ∧
      cosineSign (U i).f=σ ∧ cosineSign (U i).g=τ ∧
      Trial.tailCoefficient (U i).f (U i).g (U i).θ=c := by
    filter_upwards [sign_near F ca hs,sign_near G pb ht] with i fi gi
    exact ⟨head,fi.1,gi.1,fi.2,gi.2,by unfold Trial.tailCoefficient; rw [fi.2,gi.2]; rfl⟩
  have sa := strict_sine ca
  have sb := strict_sine pb
  have zz := Z.div H T.h_pos.ne'
  have dd := D.div H T.h_pos.ne'
  rw [S] at zz
  rw [V] at dd
  apply (Trial.physical_tail_asymptotic U adm ⟨sa,sb⟩ A zz dd M' signs).2
  rw [signed_short_at_one sa,signed_short_at_one sb] at pos
  exact long.symm ▸ pos
/-- For strict limiting angles and a nonzero limiting cut, every admissible
approach to the moving endpoint gives the stated limit for all large radii. -/
theorem ray_eventual_cut_level_limit {a b σ τ : ℝ}
    (pa : a∈Ioo (-(π/2)) (π/2)) (pb : b∈Ioo (-(π/2)) (π/2))
    (hs : σ∈({-1,1}:Set ℝ)) (ht : τ∈({-1,1}:Set ℝ))
    (generic : σ*cos a-τ*cos b≠0) :
    ∀ᶠ R : ℝ in atTop, ∀ {X : Type*} {l : Filter X} (B : X → ℝ)
      (_approach : Tendsto B l (𝓝 (cut a b R σ τ)))
      (adm : ∀ i, (trial a b R (B i)).Admissible),
      Tendsto (fun i => (trial a b R (B i)).physicalLevel (adm i)) l
        (𝓝[>] (-(if σ=τ then (if 0<σ*(a-b) then 1 else 0) else 1/2):ℝ)) := by
  let x := fun R => cut a b R σ τ
  have hx : Tendsto x atTop (𝓝 (σ*cos a-τ*cos b)) := ray_endpoint_limit _ _
  have small : Tendsto (fun R => x R/R) atTop (𝓝 0) :=
    hx.div_atTop (show Tendsto (fun R : ℝ => R) atTop atTop from tendsto_id)
  have angle (c : ℝ) : Tendsto (fun R => movingAngle c R (x R)) atTop (𝓝 c) := by
    simpa [movingAngle,Function.comp_def] using
      (tendsto_const_nhds (x:=c)).sub (continuous_arcsin.continuousAt.tendsto.comp small)
  have head : |a-b|<π := abs_lt.mpr ⟨by linarith [pa.1,pb.2],by linarith [pa.2,pb.1]⟩
  have positive := ray_cut_residue_positive a b σ τ
    (strict_sine (cos_pos_of_mem_Ioo pa)) (strict_sine (cos_pos_of_mem_Ioo pb))
  filter_upwards [eventually_gt_atTop (2:ℝ),hx.eventually_ne generic,
    (angle a).eventually (Ioo_mem_nhds pa.1 pa.2),(angle b).eventually (Ioo_mem_nhds pb.1 pb.2),
    small.abs.eventually (Iio_mem_nhds (by norm_num : |(0:ℝ)|<1)),positive] with R rad nx ma mb sm pos
  have hR : 0<R := by linarith
  have inside : |x R|<R := by
    change |x R/R|<1 at sm
    rw [abs_div,abs_of_pos hR,div_lt_one hR] at sm
    exact sm
  intro X l B approach adm
  exact ray_cut_level_limit rad hs ht head nx inside ma (cos_pos_of_mem_Ioo mb) pos B approach adm
/-- A common radius threshold works for all four cuts of a generic ray. -/
theorem ray_four_cut_level_limits {a b : ℝ} (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (generic : cos a≠cos b) :
    ∀ᶠ R : ℝ in atTop, ∀ σ∈({-1,1}:Set ℝ), ∀ τ∈({-1,1}:Set ℝ),
      ∀ {X : Type*} {l : Filter X} (B : X → ℝ) (_approach : Tendsto B l (𝓝 (cut a b R σ τ)))
        (adm : ∀ i, (trial a b R (B i)).Admissible),
      Tendsto (fun i => (trial a b R (B i)).physicalLevel (adm i)) l
        (𝓝[>] (-(if σ=τ then (if 0<σ*(a-b) then 1 else 0) else 1/2):ℝ)) := by
  have P := cos_pos_of_mem_Ioo pa
  have Q := cos_pos_of_mem_Ioo pb
  have one : (1:ℝ)∈({-1,1}:Set ℝ) := by simp
  have neg : (-1:ℝ)∈({-1,1}:Set ℝ) := by simp
  have diff := sub_ne_zero.mpr generic
  filter_upwards [ray_eventual_cut_level_limit pa pb neg neg (by intro h; apply diff; linarith),
    ray_eventual_cut_level_limit pa pb neg one (by linarith),
    ray_eventual_cut_level_limit pa pb one neg (by linarith),
    ray_eventual_cut_level_limit pa pb one one (by simpa using diff)] with R mm mp pm pp
  intro σ hs τ ht X l B approach adm
  simp only [mem_insert_iff,mem_singleton_iff] at hs ht
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
  · exact mm B approach adm
  · exact mp B approach adm
  · exact pm B approach adm
  · exact pp B approach adm
end SE2Inverse.RayProfile
