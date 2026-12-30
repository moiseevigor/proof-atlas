import SE2Conjugate.JointLevelCurvature

noncomputable section
namespace JacobiConcrete.FirstCaustic
open Real Set
open scoped Topology

private abbrev Params := ℝ×ℝ×ℝ
private def slope (t : Params) (X : ℝ) := deriv (fixedTargetLevel t.2.1 t.2.2 t.1 X) 0

/-- Subtracting the quadratic at two stationary targets cancels its constant term. -/
theorem critical_root_difference {m p q X Y : ℝ} (hm : m∈Ioo 0 1)
    (sep : cos p-cos q≠0) (hn : normalizedLength m≠0)
    (hx : deriv (fixedTargetLevel p q m X) 0=0) (hy : deriv (fixedTargetLevel p q m Y) 0=0) :
    let c := centralCoefficients p q m
    (X-Y)*(c.2.1+m*c.2.2*(X+Y))=0 := by
  intro c
  have P (u : ℝ) (hu : deriv (fixedTargetLevel p q m u) 0=0) :
      c.1+c.2.1*u+m*c.2.2*u^2=0 := by
    have e := fixed_target_polynomial (p:=p) (q:=q) hm sep hn u
    rw [hu,mul_zero] at e
    exact e.symm
  linear_combination P X hx-P Y hy

private theorem tube {P : Set (ℝ×ℝ)} (hc : IsCompact P) {S : Params → Prop}
    (h : ∀ y∈P, ∀ᶠ z in 𝓝 (0,y), S z) : ∀ᶠ m : ℝ in 𝓝 0, ∀ y∈P, S (m,y) := by
  have near (y) (hy : y∈P) : {x | S x} ∈ (𝓝 (0:ℝ)) ×ˢ (𝓝 y) := by rw [←nhds_prod_eq];exact h y hy
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp (hc.mem_prod_nhdsSet_of_forall near)
  filter_upwards [hU] with m hm using fun y hy => hUV ⟨hm,subset_of_mem_nhdsSet hV hy⟩

/-- One unit of radius in the inner scaled target coordinate works at all
phase pairs of a compact set, including when the quadratic becomes linear. -/
theorem compact_inner_root_isolation {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (adm : ∀ y∈P, 0<cos y.1-cos y.2 ∧ 0<sin (y.2-y.1)) :
    ∀ᶠ m : ℝ in 𝓝 0, ∀ y∈P, 0<m →
      ∀ X, |X-innerTargetFormula (m,y)|<1 →
      (deriv (fixedTargetLevel y.1 y.2 m X) 0=0 ↔ X=innerTargetFormula (m,y)) := by
  apply tube hc (S:=fun t => 0<t.1 → ∀ X, |X-innerTargetFormula t|<1 →
    (slope t X=0 ↔ X=innerTargetFormula t))
  intro y hy
  let o : Params := (0,y)
  let c := fun t : Params => centralCoefficients t.2.1 t.2.2 t.1
  let b := fun t => (c t).2.1
  let g := fun t => t.1*(c t).2.2
  let D := fun t => b t+2*g t*innerTargetFormula t
  have ad := adm y hy
  have cr : ContinuousAt c o := (joint_critical_coefficients (w:=o) (by norm_num [o]) ad.1.ne').continuousAt
  have br : ContinuousAt b o := continuousAt_fst.comp (continuousAt_snd.comp cr)
  have gr : ContinuousAt g o := continuousAt_fst.mul (continuousAt_snd.comp (continuousAt_snd.comp cr))
  have xr : ContinuousAt innerTargetFormula o := (joint_critical_targets ad.1 ad.2).1.continuousAt
  have dr : ContinuousAt D o := by dsimp only [D];fun_prop
  have bn : b o≠0 := by
    change (centralCoefficients y.1 y.2 0).2.1≠0
    rw [(central_coefficients_limit _ _).1]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr pi_ne_zero) ad.2.ne') ad.1.ne'
  have gap : |g o| < |D o| := by simpa [D,g,o,b,c] using abs_pos.mpr bn
  have lr : ContinuousAt (fun t : Params => normalizedLength t.1) o :=
    (normalized_length_analytic (m:=o.1) (by norm_num [o])).continuousAt.comp (continuousAt_fst (p:=o))
  have sep : ContinuousAt (fun t : Params => cos t.2.1-cos t.2.2) o := by fun_prop
  filter_upwards [gr.abs.eventually_lt dr.abs gap,joint_target_stationarity ad.1 ad.2,
    lr.eventually_ne (normalized_length_at_zero.symm ▸ pi_ne_zero),sep.eventually_ne ad.1.ne',
    (continuousAt_fst (p:=o)).eventually (Iio_mem_nhds (show o.1<1 by norm_num [o]))] with t small st len hs one
  intro pos X near
  have root : slope t (innerTargetFormula t)=0 := (st pos).1
  refine ⟨fun hx => ?_,fun eq => eq ▸ root⟩
  have prod := critical_root_difference ⟨pos,one⟩ hs len hx root
  rcases mul_eq_zero.mp prod with same|other
  · exact sub_eq_zero.mp same
  · change b t+g t*(X+innerTargetFormula t)=0 at other
    have eq : D t= -(g t*(X-innerTargetFormula t)) := by dsimp only [D];linarith only [other]
    have bound : |D t| ≤ |g t| := by
      rw [eq,abs_neg,abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) near.le
    exact False.elim (small.not_ge bound)

/-- If the two explicit physical coordinates are distinct, they exhaust all
stationary targets. The classification is global in the target coordinate. -/
theorem critical_two_targets {m p q : ℝ} (hm : m∈Ioo 0 1) (hs : cos p-cos q≠0)
    (len : normalizedLength m≠0) (st : targetStationarity (m,p,q))
    (gn : (centralCoefficients p q m).2.2≠0)
    (distinct : m*innerTargetFormula (m,p,q)≠outerTargetFormula (m,p,q)) (A : ℝ) :
    deriv (fixedTargetLevel p q m (A/m)) 0=0 ↔
      A=m*innerTargetFormula (m,p,q) ∨ A=outerTargetFormula (m,p,q) := by
  let X := innerTargetFormula (m,p,q)
  let Y := outerTargetFormula (m,p,q)/m
  have rx : deriv (fixedTargetLevel p q m X) 0=0 := st.1
  have ry : deriv (fixedTargetLevel p q m Y) 0=0 := st.2 gn
  have xy : X≠Y := by
    intro eq
    exact distinct (by rw [show innerTargetFormula (m,p,q)=Y from eq];exact mul_div_cancel₀ _ hm.1.ne')
  constructor
  · intro root
    have split (t : ℝ) (rt : deriv (fixedTargetLevel p q m t) 0=0) :=
      mul_eq_zero.mp (critical_root_difference hm hs len root rt)
    rcases split X rx with h|fx
    · left;rw [mul_comm];exact (div_eq_iff hm.1.ne').mp (sub_eq_zero.mp h)
    rcases split Y ry with h|fy
    · right;exact (div_left_inj' hm.1.ne').mp (sub_eq_zero.mp h)
    · exfalso
      let g := (centralCoefficients p q m).2.2
      have prod : (m*g)*(X-Y)=0 := by linear_combination fx-fy
      exact xy (sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (mul_ne_zero hm.1.ne' gn)))
  · rintro (eq|eq)
    · rw [eq,mul_comm m,mul_div_cancel_right₀ _ hm.1.ne'];exact rx
    · exact eq ▸ ry

/-- Uniform physical separation, global enumeration, and hence a uniform
isolation radius for both targets over compact opposite-cosine phase sets. -/
theorem compact_two_target_classification {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (adm : ∀ y∈P, 0<cos y.1-cos y.2 ∧ 0<sin (y.2-y.1) ∧ cos y.1*cos y.2<0) :
    ∃ r : ℝ, 0<r ∧ ∀ᶠ m : ℝ in 𝓝 0, ∀ y∈P, 0<m →
      let X := m*innerTargetFormula (m,y)
      let Y := outerTargetFormula (m,y)
      2*r < Y-X ∧ (∀ A, deriv (fixedTargetLevel y.1 y.2 m (A/m)) 0=0 ↔ A=X ∨ A=Y) ∧
        ∀ A, |A-Y|<r → (deriv (fixedTargetLevel y.1 y.2 m (A/m)) 0=0 ↔ A=Y) := by
  rcases P.eq_empty_or_nonempty with hP|hne
  · subst P;exact ⟨1,by norm_num,Filter.Eventually.of_forall (by simp)⟩
  let limit := fun y : ℝ×ℝ => outerScale y.1 y.2
  have cont : ContinuousOn limit P := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    dsimp only [limit,outerScale];fun_prop (disch := exact (adm y hy).2.2.ne)
  obtain ⟨a,ha,minimal⟩ := hc.exists_isMinOn hne cont
  have positive : 0<limit a := div_pos_of_neg_of_neg (neg_lt_zero.mpr (adm a ha).2.1) (adm a ha).2.2
  let r := limit a/4
  have rp : 0<r := div_pos positive (by norm_num)
  refine ⟨r,rp,?_⟩
  let result := fun t : Params =>
    let X := t.1*innerTargetFormula t
    let Y := outerTargetFormula t
    2*r < Y-X ∧ (∀ A, slope t (A/t.1)=0 ↔ A=X ∨ A=Y) ∧
      ∀ A, |A-Y|<r → (slope t (A/t.1)=0 ↔ A=Y)
  apply tube hc (S:=fun t => 0<t.1 → result t)
  intro y hy
  let o : Params := (0,y)
  let G := fun t : Params => outerTargetFormula t-t.1*innerTargetFormula t
  let g := fun t : Params => (centralCoefficients t.2.1 t.2.2 t.1).2.2
  have ad := adm y hy
  have roots := joint_critical_targets ad.1 ad.2.1
  have gr : ContinuousAt G o := (roots.2 ad.2.2).continuousAt.sub (continuousAt_fst.mul roots.1.continuousAt)
  have g0 : G o=limit y := by
    change outerTargetFormula (0,y)-0*_=_
    rw [zero_mul,sub_zero];exact (analytic_outer_target ad.1 ad.2.2 ad.2.1).2.1
  have gap : 2*r<G o := by
    rw [g0];have le : limit a ≤ limit y := minimal hy
    dsimp only [r];linarith
  have cr : ContinuousAt g o := continuousAt_snd.comp (continuousAt_snd.comp
    (joint_critical_coefficients (w:=o) (by norm_num [o]) ad.1.ne').continuousAt)
  have gn : g o≠0 := by
    change (centralCoefficients _ _ 0).2.2≠0
    rw [(central_coefficients_limit _ _).2]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr pi_ne_zero) ad.2.2.ne) ad.1.ne'
  have lr : ContinuousAt (fun t : Params => normalizedLength t.1) o :=
    (normalized_length_analytic (m:=o.1) (by norm_num [o])).continuousAt.comp (continuousAt_fst (p:=o))
  have hs : ContinuousAt (fun t : Params => cos t.2.1-cos t.2.2) o := by fun_prop
  filter_upwards [gr.eventually (Ioi_mem_nhds gap), cr.eventually_ne gn,
    joint_target_stationarity ad.1 ad.2.1,lr.eventually_ne (normalized_length_at_zero.symm ▸ pi_ne_zero),
    hs.eventually_ne ad.1.ne',(continuousAt_fst (p:=o)).eventually (Iio_mem_nhds (show o.1<1 by norm_num [o]))]
    with t sep ng st len hsep one
  intro pos
  let X := t.1*innerTargetFormula t
  let Y := outerTargetFormula t
  have spread : 2*r<Y-X := sep
  have diff : X≠Y := by intro eq;rw [eq,sub_self] at spread;linarith
  have allRoots := critical_two_targets ⟨pos,one⟩ hsep len (st pos) ng diff
  refine ⟨spread,allRoots,fun A near => ?_⟩
  rw [slope,allRoots]
  refine ⟨fun h => h.resolve_left ?_,Or.inr⟩
  intro eq
  change |A-Y|<r at near
  change A=X at eq
  rw [eq] at near
  have order := (abs_lt.mp near).1
  change -r<X-Y at order
  linarith

private def endpoints (y : ℝ×ℝ) := (y.1-y.2,y.1+y.2)

private theorem endpoints_admissible {y : ℝ×ℝ}
    (hy : y.1∈Ioo 0 π ∧ y.2∈Ioo 0 (π/2)) :
    0<cos (endpoints y).1-cos (endpoints y).2 ∧ 0<sin ((endpoints y).2-(endpoints y).1) := by
  obtain ⟨⟨ma,mb⟩,⟨ea,eb⟩⟩ := hy
  have sm := sin_pos_of_pos_of_lt_pi ma mb
  have se := sin_pos_of_pos_of_lt_pi ea (by linarith : y.2<π)
  dsimp only [endpoints]
  constructor
  · rw [cos_sub,cos_add];linarith [mul_pos sm se]
  · rw [show y.1+y.2-(y.1-y.2)=2*y.2 by ring]
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)


theorem inner_manuscript_isolation {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (ad : ∀ y∈P, y.1∈Ioo 0 π ∧ y.2∈Ioo 0 (π/2)) :
    ∀ᶠ m : ℝ in 𝓝 0, ∀ y∈P, 0<m →
      let p := y.1-y.2
      let q := y.1+y.2
      let X := innerTargetFormula (m,p,q)
      ∀ Z, |Z-criticalScale y.1 y.2|<1/2 →
        (deriv (fixedTargetLevel p q m Z) 0=0 ↔ Z=X) := by
  obtain ⟨C,E⟩ := compact_inner_target_expansion hc ad
  have H := compact_inner_root_isolation (hc.image (f:=endpoints) (by unfold endpoints;fun_prop))
    (fun z ⟨y,hy,eq⟩ => eq ▸ endpoints_admissible (ad y hy))
  have small : ∀ᶠ m : ℝ in 𝓝 0, C*|m|<1/2 := by
    have r : ContinuousAt (fun m : ℝ => C*|m|) 0 := by fun_prop
    exact r.eventually (Iio_mem_nhds (by norm_num : C*|(0:ℝ)|<1/2))
  filter_upwards [H,E,small] with m h e b
  intro y hy pos p q X Z hz
  apply h (endpoints y) ⟨y,hy,rfl⟩ pos Z
  have d := (e y hy).trans_lt b
  calc |Z-innerTargetFormula (m,endpoints y)| ≤
        |Z-criticalScale y.1 y.2|+|innerTargetFormula (m,endpoints y)-criticalScale y.1 y.2| :=
          abs_sub_le _ _ _ |>.trans_eq (by rw [abs_sub_comm (criticalScale y.1 y.2)])
       _ < 1 := by change |innerTargetFormula (m,endpoints y)-criticalScale y.1 y.2|<1/2 at d;linarith

theorem outer_manuscript_isolation {P : Set (ℝ×ℝ)} (hc : IsCompact P)
    (ad : ∀ y∈P, (y.1∈Ioo 0 π ∧ y.2∈Ioo 0 (π/2)) ∧ cos (y.1-y.2)*cos (y.1+y.2)<0) :
    ∃ r : ℝ, 0<r ∧ ∀ᶠ m : ℝ in 𝓝 0, ∀ y∈P, 0<m →
      let p := y.1-y.2
      let q := y.1+y.2
      let X := m*innerTargetFormula (m,p,q)
      let Y := outerTargetFormula (m,p,q)
      2*r < Y-X ∧ (∀ A, deriv (fixedTargetLevel p q m (A/m)) 0=0 ↔ A=X ∨ A=Y) ∧
        ∀ A, |A-outerScale p q|<r → (deriv (fixedTargetLevel p q m (A/m)) 0=0 ↔ A=Y) := by
  have dom y (hy : y∈P) := endpoints_admissible (ad y hy).1
  obtain ⟨R,rp,H⟩ := compact_two_target_classification (hc.image (f:=endpoints) (by unfold endpoints;fun_prop))
    (fun z ⟨y,hy,eq⟩ => eq ▸ ⟨(dom y hy).1,(dom y hy).2,(ad y hy).2⟩)
  obtain ⟨C,E⟩ := compact_outer_target_expansion hc ad
  have small : ∀ᶠ m : ℝ in 𝓝 0, C*|m|<R/2 := by
    have r : ContinuousAt (fun m : ℝ => C*|m|) 0 := by fun_prop
    exact r.eventually (Iio_mem_nhds (by simpa using half_pos rp : C*|(0:ℝ)|<R/2))
  refine ⟨R/2,half_pos rp,?_⟩
  filter_upwards [H,E,small] with m h e b
  intro y hy pos
  obtain ⟨spread,enum,unique⟩ := h (endpoints y) ⟨y,hy,rfl⟩ pos
  refine ⟨lt_trans (by linarith : 2*(R/2)<2*R) spread,enum,fun A ha => unique A ?_⟩
  let L := outerScale (y.1-y.2) (y.1+y.2)
  have d : |outerTargetFormula (m,endpoints y)-L|<R/2 := (e y hy).trans_lt b
  calc |A-outerTargetFormula (m,endpoints y)| ≤ |A-L|+|outerTargetFormula (m,endpoints y)-L| :=
          (abs_sub_le A L _).trans_eq (by rw [abs_sub_comm L])
       _ < R := by change |A-L|<R/2 at ha;linarith

end JacobiConcrete.FirstCaustic
