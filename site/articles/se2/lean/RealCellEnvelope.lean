import SE2Conjugate.RealCellCurvature
noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter
open scoped Topology ContDiff
private abbrev Plane := ℝ×ℝ
private abbrev Family := ℝ×Plane

private theorem family_smooth {w : Family} (hk : w.2.1∈Ioo 0 1) :
    ContDiffAt ℝ ∞ (fun z : Family => cellU z.1 z.2.1 z.2.2) w ∧
    ContDiffAt ℝ ∞ (fun z : Family => cellV z.1 z.2.1 z.2.2) w ∧
    ContDiffAt ℝ ∞ (fun z : Family => cellAlpha z.1 z.2.1 z.2.2) w := by
  obtain ⟨fa,ea⟩ := AnalyticElliptic.incomplete_analytic (w:=w.2) hk
  obtain ⟨fc,ec⟩ := AnalyticElliptic.incomplete_analytic (w:=(w.2.1,π/2)) hk
  have fixed : ContDiffAt ℝ ∞ (fun z : Family => (z.2.1,π/2)) w := by fun_prop
  have F : ContDiffAt ℝ ∞ (fun z : Family => firstIntegral z.2.1 z.2.2) w := by
    have base : ContDiffAt ℝ ∞ (fun p : Plane => firstIntegral p.1 p.2) w.2 := fa.contDiffAt
    exact base.comp w contDiffAt_snd
  have E : ContDiffAt ℝ ∞ (fun z : Family => secondIntegral z.2.1 z.2.2) w := by
    have base : ContDiffAt ℝ ∞ (fun p : Plane => secondIntegral p.1 p.2) w.2 := ea.contDiffAt
    exact base.comp w contDiffAt_snd
  have Kc : ContDiffAt ℝ ∞ (fun z : Family => K z.2.1) w := by
    have H := (show ContDiffAt ℝ ∞ (fun z : Plane => firstIntegral z.1 z.2) (w.2.1,π/2) from fc.contDiffAt).comp w fixed
    exact H
  have Ec : ContDiffAt ℝ ∞ (fun z : Family => Floquet.E z.2.1) w := by
    have H := (show ContDiffAt ℝ ∞ (fun z : Plane => secondIntegral z.1 z.2) (w.2.1,π/2) from ec.contDiffAt).comp w fixed
    exact H
  have Q : ContDiffAt ℝ ∞ (fun z : Family => cellQ z.1 z.2.1 z.2.2) w := (((contDiffAt_const.mul contDiffAt_fst).mul (Kc.sub Ec)).add F).sub E
  have En : ContDiffAt ℝ ∞ (fun z : Family => cellE z.1 z.2.1 z.2.2) w := ((contDiffAt_const.mul contDiffAt_fst).mul Ec).add E
  have S : ContDiffAt ℝ ∞ (fun z : Family => speed z.2.1 z.2.2) w := by
    unfold speed; fun_prop (disch := exact (radicand_pos w.2.1 hk.1 hk.2 w.2.2).ne')
  have den := (speed_pos w.2.1 hk.1 hk.2 w.2.2).ne'
  have gap : 1-w.2.1^2≠0 := by nlinarith [hk.1,hk.2]
  refine ⟨?_,?_,?_⟩
  · unfold cellU; fun_prop (disch := first | exact gap | exact den)
  · unfold cellV; fun_prop (disch := exact den)
  · unfold cellAlpha; fun_prop

def criticalSystem (z : Family) : Plane :=
  (cellV z.1 z.2.1 z.2.2,cellAlpha z.1 z.2.1 z.2.2)

/-- The critical curve and the vertical amplitude direction map to two
independent directions in the target-constraint plane. -/
theorem critical_system_regular {n k : ℝ} (hn : 1≤n) (hk : k∈Ioo 0 1) :
    let A := criticalAmplitude n k
    ((fderiv ℝ criticalSystem (n,k,A)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)).IsInvertible := by
  intro A
  let L := (fderiv ℝ criticalSystem (n,k,A)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)
  have maps := family_smooth (w:=(n,k,A)) hk
  have H : ContDiffAt ℝ ∞ criticalSystem (n,k,A) := maps.2.1.prodMk maps.2.2
  have d := (H.differentiableAt (by decide)).hasFDerivAt
  have M := (criticalAmplitude_smooth hk hn).differentiableAt (by decide)
  let t := deriv (criticalAmplitude n) k
  let r := deriv (criticalTarget n) k
  have moving := d.comp_hasDerivAt k ((hasDerivAt_const k n).prodMk ((hasDerivAt_id' k).prodMk M.hasDerivAt))
  have solutions : (fun x => cellAlpha n x (criticalAmplitude n x)) =ᶠ[𝓝 k] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with x hx using (criticalAmplitude_spec hx hn).2.2
  have za := (hasDerivAt_const k (0:ℝ)).congr_of_eventuallyEq solutions
  have col1 : L (1,t)=(r,0) := moving.unique ((critical_root_rates hk hn).2.differentiableAt.hasDerivAt.prodMk za)
  obtain ⟨strip,positive,zero⟩ := criticalAmplitude_spec hk hn
  have va := (real_cell_root_v_rate hk hn (Ioo_subset_Icc_self strip) positive zero).2.1
  have xa := real_cell_root_derivative hk zero
  have vertical := d.comp_hasDerivAt A ((hasDerivAt_const A n).prodMk ((hasDerivAt_const A k).prodMk (hasDerivAt_id' A)))
  let b := deriv (cellV n k) A
  let c := deriv (cellAlpha n k) A
  have col2 : L (0,1)=(b,c) := vertical.unique (va.differentiableAt.hasDerivAt.prodMk xa.differentiableAt.hasDerivAt)
  have rp : r≠0 := (critical_root_rates_positive hk hn).2.ne'
  have floor := real_cell_energy_floor hk hn strip.1.le
  have ep : 0<cellE n k (criticalAmplitude n k) := by nlinarith [neg_one_le_sin (criticalAmplitude n k),hk.1,hk.2]
  have cp : c≠0 := by
    rw [show c=_ from xa.deriv]; exact (div_pos (mul_pos ep positive) (mul_pos hk.1 (speed_pos k hk.1 hk.2 _))).ne'
  have surj : Function.Surjective L := by
    rintro ⟨u,v⟩
    refine ⟨((u-v/c*b)/r) • (1,t)+(v/c) • (0,1),?_⟩
    rw [map_add,map_smul,map_smul,col1,col2]
    ext <;> simp [smul_eq_mul] <;> field_simp [rp,cp]
    ring
  have inj := (LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mpr surj
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr surj),rfl⟩

def criticalModulusAt (v n : ℝ) : ℝ :=
  if h : 0<v ∧ 1≤n then ((criticalTarget_range h.2).surjOn h.1).choose else 0

def criticalPointAt (v n : ℝ) : Plane :=
  let k := criticalModulusAt v n
  (k,criticalAmplitude n k)

def criticalValue (v n : ℝ) : ℝ :=
  cellU n (criticalPointAt v n).1 (criticalPointAt v n).2

private theorem selected {n v : ℝ} (hn : 1≤n) (hv : 0<v) :
    let p := criticalPointAt v n
    p.1∈Ioo 0 1 ∧ p.2∈Ioo (-(π/2)) π ∧ criticalSystem (n,p)=(v,0) ∧
    ∀ z : Plane, z.1∈Ioo 0 1 → z.2∈Icc (-(π/2)) π → criticalSystem (n,z)=(v,0) → z=p := by
  intro p
  let k := criticalModulusAt v n
  have prop : k∈Ioo 0 1 ∧ criticalTarget n k=v := by
    dsimp only [k]
    simp only [criticalModulusAt,dif_pos (show 0<v ∧ 1≤n from ⟨hv,hn⟩)]
    exact ((criticalTarget_range hn).surjOn hv).choose_spec
  obtain ⟨strip,positive,zero⟩ := criticalAmplitude_spec prop.1 hn
  refine ⟨prop.1,strip,Prod.ext prop.2 zero,?_⟩
  rintro ⟨x,y⟩ hx hy eq
  have val : cellV n x y=v := congrArg Prod.fst eq
  have sol : cellAlpha n x y=0 := congrArg Prod.snd eq
  have spec := criticalAmplitude_spec hx hn
  have A := (real_cell_unique_root hx hn).unique ⟨hy,val.symm ▸ hv,sol⟩ ⟨Ioo_subset_Icc_self spec.1,spec.2⟩
  have modEq := (criticalTarget_range hn).injOn hx prop.1 (show criticalTarget n x=criticalTarget n k by
    change cellV n x (criticalAmplitude n x)=_; rw [←A];exact val.trans prop.2.symm)
  exact Prod.ext modEq (A.trans (congrArg (criticalAmplitude n) modEq))

/-- The selected physical root has a smooth local extension in the real
label, including at the boundary n=1 where equality is only needed on the right. -/
theorem critical_label_graph {n v : ℝ} (hn : 1≤n) (hv : 0<v) :
    ∃ g : ℝ → Plane, g n=criticalPointAt v n ∧ ContDiffAt ℝ ∞ g n ∧
      (∀ᶠ l in 𝓝 n, criticalSystem (l,g l)=(v,0)) ∧
      g =ᶠ[𝓝[Ici 1] n] criticalPointAt v := by
  let p := criticalPointAt v n
  have spec := selected hn hv
  have M := family_smooth (w:=(n,p)) spec.1
  have C : ContDiffAt ℝ ∞ criticalSystem (n,p) := M.2.1.prodMk M.2.2
  have inv := critical_system_regular hn spec.1
  let g := C.implicitFunction (by decide) inv
  have center : g n=p := C.implicitFunction_apply_self (by decide) inv
  have smooth : ContDiffAt ℝ ∞ g n := C.contDiffAt_implicitFunction (by decide) inv
  have level : ∀ᶠ l in 𝓝 n, criticalSystem (l,g l)=(v,0) := (C.eventually_apply_implicitFunction (by decide) inv).mono fun _ e => e.trans spec.2.2.1
  have inner : ∀ᶠ l in 𝓝 n, g l∈(Ioo 0 1) ×ˢ (Ioo (-(π/2)) π) :=
    smooth.continuousAt.tendsto ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (center.symm ▸ (show p∈_ ×ˢ _ from ⟨spec.1,spec.2.1⟩)))
  refine ⟨g,center,smooth,level,?_⟩
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds level,nhdsWithin_le_nhds inner] with l hl eq region
  exact (selected hl hv).2.2.2 _ region.1 (Ioo_subset_Icc_self region.2) eq

private theorem family_curve_rate {f : Family → ℝ} {g : ℝ → Plane} {n : ℝ}
    (h : DifferentiableAt ℝ f (n,g n)) (hg : DifferentiableAt ℝ g n) :
    let k := (g n).1
    let A := (g n).2
    HasDerivAt (fun l => f (l,g l))
      (deriv (fun l => f (l,k,A)) n + deriv (fun x => f (n,x,A)) k*(deriv g n).1 +
        deriv (fun y => f (n,k,y)) A*(deriv g n).2) n := by
  intro k A
  let L := fderiv ℝ f (n,g n)
  have dn := h.hasFDerivAt.comp_hasDerivAt n ((hasDerivAt_id' n).prodMk (hasDerivAt_const n (g n)))
  have dk := h.hasFDerivAt.comp_hasDerivAt k ((hasDerivAt_const k n).prodMk ((hasDerivAt_id' k).prodMk (hasDerivAt_const k A)))
  have da := h.hasFDerivAt.comp_hasDerivAt A ((hasDerivAt_const A n).prodMk ((hasDerivAt_const A k).prodMk (hasDerivAt_id' A)))
  have cn : L (1,0,0)=deriv (fun l => f (l,k,A)) n := dn.deriv.symm
  have ck : L (0,1,0)=deriv (fun x => f (n,x,A)) k := dk.deriv.symm
  have ca : L (0,0,1)=deriv (fun y => f (n,k,y)) A := da.deriv.symm
  apply (h.hasFDerivAt.comp_hasDerivAt n ((hasDerivAt_id' n).prodMk hg.hasDerivAt)).congr_deriv
  let w := deriv g n
  change L (1,w)=_
  rw [show ((1,w):Family)=(1,0,0)+w.1 • (0,1,0)+w.2 • (0,0,1) by ext <;> simp,map_add,map_add,map_smul,map_smul,cn,ck,ca]
  change _+w.2*_=_
  ring

/-- Exact derivative of the selected critical value on the half-line
of real labels. At label one the derivative is taken from the right. -/
theorem criticalValue_label_rate {n v : ℝ} (hn : 1≤n) (hv : 0<v) :
    let k := criticalModulusAt v n
    let A := criticalAmplitude n k
    let d := speed k A
    let B := d^3+k^2*cos A*cellE n k A*sin A
    let slope := 2*(K k-Floquet.E k)*√(1-k^2)*d^2/B
    HasDerivWithinAt (criticalValue v) slope (Ici 1) n ∧ 0<slope := by
  intro k A d B slope
  have spec := selected hn hv
  have hk : k∈Ioo 0 1 := spec.1
  obtain ⟨strip,positive,zero⟩ := criticalAmplitude_spec hk hn
  obtain ⟨g,center,smooth,level,eq⟩ := critical_label_graph hn hv
  have gc : (g n).1=k := congrArg Prod.fst center
  have ga : (g n).2=A := congrArg Prod.snd center
  have maps := family_smooth (w:=(n,g n)) (gc.symm ▸ hk)
  have curve := smooth.differentiableAt (by decide)
  have U := family_curve_rate (f:=fun z => cellU z.1 z.2.1 z.2.2) (maps.1.differentiableAt (by decide)) curve
  have V := family_curve_rate (f:=fun z => cellV z.1 z.2.1 z.2.2) (maps.2.1.differentiableAt (by decide)) curve
  have fixedV : (fun l => cellV l (g l).1 (g l).2) =ᶠ[𝓝 n] (fun _ => v) :=
    level.mono fun _ e => congrArg Prod.fst e
  have zv := (V.congr_of_eventuallyEq fixedV.symm).unique (hasDerivAt_const n v)
  dsimp only at U zv
  rw [gc,ga] at U zv
  have det := real_cell_restricted_determinant hk n A
  change cellAlpha n k A=0 at zero
  rw [zero,mul_zero,zero_div] at det
  have va : 0<deriv (cellV n k) A := (real_cell_root_v_rate hk hn (Ioo_subset_Icc_self strip) positive zero).2.2
  obtain ⟨quot,pos⟩ := critical_label_quotient hk hn
  change (_ - _)/deriv (cellV n k) A=slope at quot
  have num := (div_eq_iff va.ne').mp quot
  refine ⟨?_,pos⟩
  have derivU : HasDerivAt (fun l => cellU l (g l).1 (g l).2) slope n := by
    apply U.congr_deriv
    apply mul_right_cancel₀ va.ne'
    linear_combination num + deriv (cellU n k) A*zv - (deriv g n).1*det
  apply derivU.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ hn
  exact eq.mono fun l e => by simp only [criticalValue,e]

theorem criticalValue_strictMono {v : ℝ} (hv : 0<v) :
    StrictMonoOn (criticalValue v) (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro l hl; exact (criticalValue_label_rate hl hv).1.continuousWithinAt
  · intro l hl
    have H := criticalValue_label_rate (interior_subset hl) hv
    rw [(H.1.hasDerivAt (mem_interior_iff_mem_nhds.mp hl)).deriv]
    exact H.2

/-- A fixed target cannot belong to two real-label critical cells in the
physical strip. Equality identifies the label, modulus and amplitude. -/
theorem zero_count_critical_source_unique {v n m k l A C : ℝ} (hv : 0<v)
    (hn : 1≤n) (hm : 1≤m) (hk : k∈Ioo 0 1) (hl : l∈Ioo 0 1)
    (ha : A∈Icc (-(π/2)) π) (hc : C∈Icc (-(π/2)) π)
    (va : cellV n k A=v) (vc : cellV m l C=v)
    (za : cellAlpha n k A=0) (zc : cellAlpha m l C=0)
    (same : cellU n k A=cellU m l C) : n=m ∧ k=l ∧ A=C := by
  have P := (selected hn hv).2.2.2 (k,A) hk ha (Prod.ext va za)
  have Q := (selected hm hv).2.2.2 (l,C) hl hc (Prod.ext vc zc)
  have value : criticalValue v n=criticalValue v m := by
    unfold criticalValue; rw [←P,←Q];exact same
  have label := (criticalValue_strictMono hv).injOn hn hm value
  subst m
  have eq := P.trans Q.symm
  exact ⟨rfl,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

/-- At the inverse gluing endpoint s v = k and s α = d². A positive
target therefore forces both s and α to be strictly positive. -/
theorem zero_count_gluing_alpha {n k A : ℝ} (hk : k∈Ioo 0 1)
    (pos : 0<cellV n k A) (seam : cos A*speed k A-cellQ n k A*sin A=0) :
    0<sin A ∧ cellAlpha n k A=speed k A^2/sin A ∧ 0<cellAlpha n k A := by
  let c := cos A
  let s := sin A
  let d := speed k A
  let q := cellQ n k A
  let e := cellE n k A
  have dp : 0<d := speed_pos k hk.1 hk.2 A
  have circ : c^2+s^2=1 := by dsimp [c,s];linarith [sin_sq_add_cos_sq A]
  change c*d-q*s=0 at seam
  have sv : s*cellV n k A=k := by
    change s*(k*(s+q*c/d))=k
    field_simp [dp.ne'];linear_combination k*d*circ-k*c*seam
  have sp := (mul_pos_iff_of_pos_right pos).mp (sv.symm ▸ hk.1)
  have val : cellAlpha n k A=d^2/s := by
    apply (eq_div_iff sp.ne').mpr
    change (c*d*(q-e)+s*(d^2+e*q))*s=d^2
    linear_combination d^2*circ-(c*d+s*e)*seam
  exact ⟨sp,val,val.symm ▸ div_pos (sq_pos_of_pos dp) sp⟩

end SE2Inverse.ZeroHeading
