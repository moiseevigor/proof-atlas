import SE2Conjugate.ZeroHeadingReducedFamily

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter
open scoped Topology ContDiff

/-- Solve the vertical coordinate for amplitude with (k,V,W) free. The
remaining horizontal coordinate is a smooth scalar family in these variables. -/
theorem fold_vertical_coordinates {k η σ : ℝ} (hk : k∈Ioo (0:ℝ) 1) {n : ℕ} (hn : 0<n)
    (hs : σ≠0) (hz : cos η=0) (ha : sin (criticalAmplitude n k)≠0) :
    let A := criticalAmplitude n k
    let V := (reducedHorizontal n σ η ((k,A),0)).2
    let t : HeadingData := ((k,V),0)
    ∃ a : HeadingData → ℝ, a t=A ∧ ContDiffAt ℝ ∞ a t ∧
      ContDiffAt ℝ ∞ (fun w : HeadingData => (reducedHorizontal n σ η ((w.1.1,a w),w.2)).1) t ∧
      (∀ᶠ w in 𝓝 t, (reducedHorizontal n σ η ((w.1.1,a w),w.2)).2=w.1.2) ∧
      ∀ᶠ p : HeadingData×ℝ in 𝓝 (t,A),
        (reducedHorizontal n σ η ((p.1.1.1,p.2),p.1.2)).2=p.1.1.2 ↔ a p.1=p.2 := by
  intro A V t
  let G := fun p : HeadingData×ℝ =>
    (reducedHorizontal n σ η ((p.1.1.1,p.2),p.1.2)).2-p.1.1.2
  have sm := reduced_horizontal_smooth hk ha hz n σ
  have pack : ContDiffAt ℝ ∞ (fun p : HeadingData×ℝ => ((p.1.1.1,p.2),p.1.2)) (t,A) := by fun_prop
  have Gs : ContDiffAt ℝ ∞ G (t,A) := (sm.comp (t,A) pack).snd.sub (by fun_prop)
  have G0 : G (t,A)=0 := sub_self _
  let L := fderiv ℝ G (t,A)
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  obtain ⟨strip,positive,zero⟩ := criticalAmplitude_spec hk one
  have va := real_cell_root_v_rate hk one (Ioo_subset_Icc_self strip) positive zero
  have se : sin η ≠ 0 := by intro h;simpa [hz,h] using sin_sq_add_cos_sq η
  let s := -σ*(-1:ℝ)^n*sin η
  have sn : s≠0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs) (pow_ne_zero _ (by norm_num))) se
  have slice : (fun b => G (t,b)) = fun b => s*cellV n k b-V := by
    funext b
    change (reducedHorizontal n σ η ((k,b),0)).2-V=_
    rw [show (reducedHorizontal n σ η ((k,b),0)).2=_ from congrArg Prod.snd ((reduced_heading_slice (A:=b) (k:=k) hz n σ).1)]
    dsimp [s];ring
  have dy : L (0,1)≠0 := by
    have d := (Gs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (l:=G)
      (f:=fun b : ℝ => (t,b)) A ((hasDerivAt_const A t).prodMk (hasDerivAt_id' A))
    have v := ((va.2.1.differentiableAt.hasDerivAt.const_mul s).sub_const V)
    have D : HasDerivAt (fun b => G (t,b)) (s*deriv (cellV n k) A) A := slice ▸ v
    exact (d.unique D).trans_ne (mul_ne_zero sn va.2.2.ne')
  have inv : (L.comp (ContinuousLinearMap.inr ℝ HeadingData ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L (0,1)) dy),?_⟩
    ext;change 1*L (0,1)=L (0,1);rw [one_mul]
  let a := Gs.implicitFunction (by decide) inv
  have atCenter : a t=A := Gs.implicitFunction_apply_self (by decide) inv
  have sa := Gs.contDiffAt_implicitFunction (by decide) inv
  have m : ContDiffAt ℝ ∞ (fun w : HeadingData => ((w.1.1,a w),w.2)) t :=
    ((by fun_prop : ContDiffAt ℝ ∞ (fun w : HeadingData => w.1.1) t).prodMk sa).prodMk contDiffAt_snd
  have sc : ContDiffAt ℝ ∞ (reducedHorizontal n σ η) ((t.1.1,a t),t.2) := atCenter ▸ sm
  refine ⟨a,atCenter,sa,(sc.comp (g:=reducedHorizontal n σ η) t m).fst,?_,?_⟩
  · filter_upwards [Gs.eventually_apply_implicitFunction (by decide) inv] with w eq
    exact sub_eq_zero.mp (eq.trans G0)
  · filter_upwards [Gs.eventually_apply_eq_iff_implicitFunction (by decide) inv] with p eq
    rw [G0] at eq
    exact sub_eq_zero.symm.trans eq

/-- Actual endpoint realization for freely varying (k,V,W). The two recovered
angles and the remaining horizontal coordinate are jointly smooth. -/
theorem fold_coordinate_realization {k η σ : ℝ} (hk : k∈Ioo (0:ℝ) 1) {n : ℕ} (hn : 0<n)
    (hs : σ≠0) (hz : cos η=0) (ha : sin (criticalAmplitude n k)≠0) :
    let A := criticalAmplitude n k
    let V := (reducedHorizontal n σ η ((k,A),0)).2
    let t : HeadingData := ((k,V),0)
    ∃ a b U : HeadingData → ℝ, a t=A ∧ b t=η ∧
      ContDiffAt ℝ ∞ a t ∧ ContDiffAt ℝ ∞ b t ∧ ContDiffAt ℝ ∞ U t ∧
      ∀ᶠ w in 𝓝 t, fullCellChart n σ w.1.1 (a w) (b w)=((U w,w.1.2),w.2) := by
  intro A V t
  obtain ⟨a,atCenter,sa,sU,hit,_⟩ := fold_vertical_coordinates hk hn hs hz ha
  change a t=A at atCenter
  change ContDiffAt ℝ ∞ a t at sa
  let b := fun w : HeadingData => midpointFromHeading n w.1.1 (a w) η w.2
  have Kd : ContDiffAt ℝ ∞ (fun w : HeadingData => w.1.1) t := by fun_prop
  have pack := (Kd.prodMk sa).prodMk contDiffAt_snd
  have mb : ContDiffAt ℝ ∞ b t := by
    have H := midpoint_heading_smooth hk ha hz n
    apply ContDiffAt.comp (g:=fun z : HeadingData => midpointFromHeading n z.1.1 z.1.2 η z.2) t _ pack
    rw [atCenter];exact H
  have D : ContinuousAt (fun w : HeadingData => headingSlope n w.1.1 (a w) η) t := by
    have ck := Kd.continuousAt
    have ca := sa.continuousAt
    have nz : speed t.1.1 (a t)≠0 := by rw [atCenter];exact (speed_pos k hk.1 hk.2 A).ne'
    unfold headingSlope speed
    fun_prop (disch := exact nz)
  have dn : headingSlope n t.1.1 (a t) η≠0 := by rw [atCenter];exact heading_slope_ne_zero hk ha hz n
  have rat := (continuousAt_snd (p:=t)).div D dn
  have small := rat.abs.eventually_lt_const (show |t.2/headingSlope n t.1.1 (a t) η|<1 by simp [t])
  have dom := Kd.continuousAt (Ioo_mem_nhds hk.1 hk.2)
  have non := ((continuous_sin.continuousAt.comp sa.continuousAt).eventually_ne
    (show sin (a t)≠0 by rw [atCenter];exact ha))
  refine ⟨a,b,_,atCenter,by simp [b,t,midpointFromHeading],sa,mb,sU,?_⟩
  filter_upwards [hit,small,dom,non] with w hV hw hk' ha'
  apply Prod.ext
  · exact Prod.ext rfl hV
  · exact (midpoint_heading_inverse hk' ha' hz n σ).1 _ hw.le

end SE2Inverse.ZeroHeading
