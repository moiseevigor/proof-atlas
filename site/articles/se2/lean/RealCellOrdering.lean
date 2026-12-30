import SE2Conjugate.ZeroHeadingLimits

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set

def cellQ (n k A : ℝ) := 2*n*(K k-Floquet.E k)+firstIntegral k A-secondIntegral k A
def cellE (n k A : ℝ) := 2*n*Floquet.E k+secondIntegral k A
def cellV (n k A : ℝ) := k*(sin A+cellQ n k A*cos A/speed k A)
def cellAlpha (n k A : ℝ) := cos A*speed k A*(cellQ n k A-cellE n k A)+
  sin A*((speed k A)^2+cellE n k A*cellQ n k A)

/-- A positive integrating factor removes the amplitude quarter cases.
In the physical interval the normalized derivative has the sign of the target v. -/
theorem real_cell_normalized_derivative {k : ℝ} (hk : k∈Ioo 0 1) (n A : ℝ) :
    HasDerivAt (fun x => cellAlpha n k x/speed k x)
      (cellE n k A*cellV n k A/(k*(speed k A)^2)) A := by
  let d := speed k A
  let c := cos A
  let s := sin A
  let q := cellQ n k A
  let e := cellE n k A
  let rate := -k^2*s*c/d
  have hd : 0<d := speed_pos k hk.1 hk.2 A
  have D := hasDerivAt_speed_amplitude k A hk.1 hk.2
  have F := hasDerivAt_firstIntegral k hk.1 hk.2 A
  have E := hasDerivAt_secondIntegral k A
  have Q : HasDerivAt (cellQ n k) (1/d-d) A :=
    ((F.const_add _).sub E)
  have Y : HasDerivAt (cellE n k) d A := E.const_add _
  have H := (((((Real.hasDerivAt_cos A).mul D).mul (Q.sub Y)).add
    ((Real.hasDerivAt_sin A).mul ((D.pow 2).add (Y.mul Q)))).div D hd.ne')
  apply H.congr_deriv
  change ((((-s*d+c*rate)*(q-e)+c*d*((1/d-d)-d))+
    (c*(d^2+e*q)+s*(2*d^1*rate+(d*q+e*(1/d-d)))))*d-
    (c*d*(q-e)+s*(d^2+e*q))*rate)/d^2=e*(k*(s+q*c/d))/(k*d^2)
  dsimp only [rate]
  have rad : d^2=1-k^2*s^2 := sq_sqrt (radicand_pos k hk.1 hk.2 A).le
  field_simp [hd.ne',hk.1.ne']
  ring_nf
  simp only [show d^4=(1-k^2*s^2)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,rad],rad]
  ring

private theorem cell_positive {k n A : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n) (ha : -(π/2)≤A) :
    0<cellQ n k A ∧ 0<cellE n k A := by
  let G := fun a => firstIntegral k a-secondIntegral k a
  have mono : Monotone G := by
    apply monotone_of_hasDerivAt_nonneg (fun a => (hasDerivAt_firstIntegral k hk.1 hk.2 a).sub (hasDerivAt_secondIntegral k a))
    intro a;exact sub_nonneg.mpr ((speed_le_one k a).trans (one_le_weight k hk.1 hk.2 a))
  have inc : Monotone (secondIntegral k) := monotone_of_hasDerivAt_nonneg (hasDerivAt_secondIntegral k)
    (fun a => (speed_pos k hk.1 hk.2 a).le)
  have negI (f : ℝ→ℝ) (even : ∀ x, f (-x)=f x) :
      (∫ x in (0:ℝ)..-(π/2), f x)= -(∫ x in (0:ℝ)..(π/2), f x) := by
    rw [←intervalIntegral.integral_symm]
    simpa [even] using (intervalIntegral.integral_comp_neg (f:=f) (a:=π/2) (b:=(0:ℝ))).symm
  have f : firstIntegral k (-(π/2))= -K k := negI _ (by intro x;simp [weight,speed])
  have e : secondIntegral k (-(π/2))= -Floquet.E k := negI _ (by intro x;simp [speed])
  have ep : 0<Floquet.E k := by simpa only [full_E] using (full k hk.1 hk.2).E_pos
  have gap : 0<K k-Floquet.E k := sub_pos.mpr (by simpa only [full_E,full_K] using (full k hk.1 hk.2).E_lt_K)
  have qmin := mono ha
  change firstIntegral k (-(π/2))-secondIntegral k (-(π/2))≤_ at qmin
  rw [f,e] at qmin
  have emin := inc ha
  rw [e] at emin
  dsimp [cellQ,cellE,G] at *
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hn) gap.le,mul_nonneg (sub_nonneg.mpr hn) ep.le]

private def boundaryRatio (n k A : ℝ) := cellQ n k A+speed k A*tan A

private theorem ratio_derivative {k A : ℝ} (hk : k∈Ioo 0 1) (n : ℝ) (hc : cos A≠0) :
    HasDerivAt (boundaryRatio n k) (speed k A/(cos A)^2) A := by
  have D := hasDerivAt_speed_amplitude k A hk.1 hk.2
  have Q : HasDerivAt (cellQ n k) (1/speed k A-speed k A) A :=
    (((hasDerivAt_firstIntegral k hk.1 hk.2 A).const_add _).sub (hasDerivAt_secondIntegral k A))
  apply (Q.add (D.mul (hasDerivAt_tan hc))).congr_deriv
  rw [tan_eq_sin_div_cos]
  have dr : (speed k A)^2=1-k^2*sin A^2 := sq_sqrt (radicand_pos k hk.1 hk.2 A).le
  field_simp [hc,(speed_pos k hk.1 hk.2 A).ne']
  linear_combination -(cos A)^2*dr

private theorem v_ratio {k A : ℝ} (hk : k∈Ioo 0 1) (n : ℝ) (hc : cos A≠0) :
    cellV n k A = (k*cos A/speed k A)*boundaryRatio n k A := by
  unfold cellV boundaryRatio;rw [tan_eq_sin_div_cos]
  field_simp [hc,(speed_pos k hk.1 hk.2 A).ne'];ring

/-- The positive-v component in the physical amplitude strip is an interval
bounded by one negative and one obtuse zero, for every real label n ≥ 1. -/
theorem real_cell_positive_interval {k n : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n) :
    ∃ L∈Ioo (-(π/2)) 0, ∃ R∈Ioo (π/2) π,
      cellV n k L=0 ∧ cellV n k R=0 ∧ ∀ A∈Icc (-(π/2)) π,
        0<cellV n k A ↔ A∈Ioo L R := by
  let V := cellV n k
  have C : Continuous V := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have Q := (((hasDerivAt_firstIntegral k hk.1 hk.2 x).const_add (2*n*(K k-Floquet.E k))).sub
      (hasDerivAt_secondIntegral k x)).continuousAt
    exact continuousAt_const.mul ((continuous_sin.continuousAt).add
      ((Q.mul continuous_cos.continuousAt).div (speed_continuous k).continuousAt (speed_pos k hk.1 hk.2 x).ne'))
  have left : V (-(π/2))<0 := by simp [V,cellV,hk.1]
  have mid : 0<V 0 := by
    have q := (cell_positive hk hn (A:=0) (by linarith [pi_pos])).1
    simpa [V,cellV] using mul_pos hk.1 (div_pos q (speed_pos k hk.1 hk.2 0))
  have quarter : 0<V (π/2) := by simp [V,cellV,hk.1]
  have right : V π<0 := by
    have q := (cell_positive hk hn (A:=π) (by linarith [pi_pos])).1
    simpa [V,cellV] using mul_neg_of_pos_of_neg hk.1 (div_neg_of_neg_of_pos (neg_neg_of_pos q) (speed_pos k hk.1 hk.2 π))
  obtain ⟨L,hL,zL⟩ := intermediate_value_Icc (by linarith [pi_pos] : -(π/2)≤0) C.continuousOn ⟨left.le,mid.le⟩
  obtain ⟨R,hR,zR⟩ := intermediate_value_Icc' (by linarith [pi_pos] : π/2≤π) C.continuousOn ⟨right.le,quarter.le⟩
  have l : L∈Ioo (-(π/2)) 0 := ⟨lt_of_le_of_ne hL.1 (by rintro rfl;linarith),lt_of_le_of_ne hL.2 (by rintro rfl;linarith)⟩
  have r : R∈Ioo (π/2) π := ⟨lt_of_le_of_ne hR.1 (by rintro rfl;linarith),lt_of_le_of_ne hR.2 (by rintro rfl;linarith)⟩
  have mono {I : Set ℝ} (conv : Convex ℝ I) (non : ∀ x∈I, cos x≠0) : StrictMonoOn (boundaryRatio n k) I := by
    apply strictMonoOn_of_deriv_pos conv
    · exact fun x hx => (ratio_derivative hk n (non x hx)).continuousAt.continuousWithinAt
    · intro x hx;have cx := non x (interior_subset hx)
      rw [(ratio_derivative hk n cx).deriv];exact div_pos (speed_pos k hk.1 hk.2 x) (sq_pos_of_ne_zero cx)
  have negcos (x : ℝ) (h : x∈Ioc (π/2) π) : cos x<0 := by
    have pos := cos_pos_of_mem_Ioo (show π-x∈Ioo (-(π/2)) (π/2) from ⟨by linarith [h.2,pi_pos],by linarith [h.1]⟩)
    simpa using pos
  have low := mono (convex_Ioo (-(π/2)) (π/2)) (fun x hx => (cos_pos_of_mem_Ioo hx).ne')
  have high := mono (convex_Ioc (π/2) π) (fun x hx => (negcos x hx).ne)
  have hl : L∈Ioo (-(π/2)) (π/2) := ⟨l.1,by linarith [l.2,pi_pos]⟩
  have hr : R∈Ioc (π/2) π := ⟨r.1,r.2.le⟩
  have zl : boundaryRatio n k L=0 := (mul_eq_zero.mp ((v_ratio hk n (cos_pos_of_mem_Ioo hl).ne').symm.trans zL)).resolve_left
    (div_pos (mul_pos hk.1 (cos_pos_of_mem_Ioo hl)) (speed_pos k hk.1 hk.2 L)).ne'
  have zr : boundaryRatio n k R=0 := (mul_eq_zero.mp ((v_ratio hk n (negcos R hr).ne).symm.trans zR)).resolve_left
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk.1 (negcos R hr)) (speed_pos k hk.1 hk.2 R)).ne
  refine ⟨L,l,R,r,zL,zR,?_⟩
  intro A h
  rcases eq_or_lt_of_le h.1 with edge|inner
  · subst A; exact iff_of_false (not_lt_of_gt left) (fun a => (not_lt_of_gt l.1) a.1)
  rcases lt_trichotomy A (π/2) with lo|eq|hi
  · have mem := show A∈Ioo (-(π/2)) (π/2) from ⟨inner,lo⟩
    rw [v_ratio hk n (cos_pos_of_mem_Ioo mem).ne',mul_pos_iff_of_pos_left (div_pos (mul_pos hk.1 (cos_pos_of_mem_Ioo mem)) (speed_pos k hk.1 hk.2 A)),←zl,low.lt_iff_lt hl mem]
    exact ⟨fun h => ⟨h,lo.trans r.1⟩,fun h => h.1⟩
  · subst A;exact iff_of_true quarter ⟨hl.2,r.1⟩
  · have mem := show A∈Ioc (π/2) π from ⟨hi,h.2⟩
    rw [v_ratio hk n (negcos A mem).ne,←neg_mul_neg (k*cos A/speed k A) _,mul_pos_iff_of_pos_left (neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk.1 (negcos A mem)) (speed_pos k hk.1 hk.2 A))),neg_pos,←zr,high.lt_iff_lt mem hr]
    exact ⟨fun h => ⟨hl.2.trans hi,h⟩,fun h => h.2⟩

private theorem boundary_alpha {k n A : ℝ} (hk : k∈Ioo 0 1) (zero : cellV n k A=0) :
    sin A*cellAlpha n k A=cellE n k A*cellQ n k A := by
  let c := cos A
  let s := sin A
  let d := speed k A
  let q := cellQ n k A
  let e := cellE n k A
  have circ : c^2+s^2=1 := by dsimp [c,s];linarith [sin_sq_add_cos_sq A]
  change k*(s+q*c/d)=0 at zero
  have Z := (mul_eq_zero.mp zero).resolve_left hk.1.ne'
  field_simp [show d≠0 from (speed_pos k hk.1 hk.2 A).ne'] at Z
  change s*(c*d*(q-e)+s*(d^2+e*q))=e*q
  linear_combination (s*d-c*e)*Z+e*q*circ

theorem real_cell_root_derivative {k n A : ℝ} (hk : k∈Ioo 0 1) (zero : cellAlpha n k A=0) :
    HasDerivAt (cellAlpha n k) (cellE n k A*cellV n k A/(k*speed k A)) A := by
  have H := (real_cell_normalized_derivative hk n A).mul (hasDerivAt_speed_amplitude k A hk.1 hk.2)
  have f : (fun x => cellAlpha n k x/speed k x)*(speed k) = cellAlpha n k := by
    funext x;exact div_mul_cancel₀ _ (speed_pos k hk.1 hk.2 x).ne'
  rw [f] at H
  apply H.congr_deriv
  simp only [zero,zero_div,zero_mul,add_zero]
  field_simp [hk.1.ne',(speed_pos k hk.1 hk.2 A).ne']

private theorem real_cell_increasing {k n L R : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n)
    (l : L∈Ioo (-(π/2)) 0) (_r : R∈Ioo (π/2) π)
    (positive : ∀ A∈Ioo L R, 0<cellV n k A) :
    StrictMonoOn (fun x => cellAlpha n k x/speed k x) (Icc L R) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc L R)
  · exact fun A _ => (real_cell_normalized_derivative hk n A).continuousAt.continuousWithinAt
  · intro A h
    rw [interior_Icc] at h
    have E := (cell_positive hk hn (l.1.trans h.1).le).2
    rw [(real_cell_normalized_derivative hk n A).deriv]
    exact div_pos (mul_pos E (positive A h)) (mul_pos hk.1 (sq_pos_of_pos (speed_pos k hk.1 hk.2 A)))

/-- There is precisely one positive-target root in the physical amplitude strip,
for every real label at least one. -/
theorem real_cell_unique_root {k n : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n) :
    ∃! A : ℝ, A∈Icc (-(π/2)) π ∧ 0<cellV n k A ∧ cellAlpha n k A=0 := by
  obtain ⟨L,l,R,r,zl,zr,region⟩ := real_cell_positive_interval hk hn
  let f := fun A => cellAlpha n k A/speed k A
  have order : L<R := by linarith [l.2,r.1,pi_pos]
  have strip (A) (h : A∈Icc L R) : A∈Icc (-(π/2)) π := ⟨l.1.le.trans h.1,h.2.trans r.2.le⟩
  have increasing := real_cell_increasing hk hn l r (fun A h => (region A (strip A (Ioo_subset_Icc_self h))).mpr h)
  have sign (A) (h : -(π/2)≤A) (z : cellV n k A=0) : 0<sin A*cellAlpha n k A := by
    rw [boundary_alpha hk z];obtain ⟨q,e⟩ := cell_positive hk hn h;exact mul_pos e q
  have left : f L<0 := by
    have H := sign L l.1.le zl
    have sl := sin_neg_of_neg_of_neg_pi_lt l.2 (by linarith [l.1,pi_pos])
    exact div_neg_of_neg_of_pos ((mul_pos_iff.mp H).resolve_left (by rintro ⟨p,_⟩;linarith) |>.2) (speed_pos k hk.1 hk.2 L)
  have right : 0<f R := by
    have H := sign R (by linarith [r.1,pi_pos]) zr
    have sr := sin_pos_of_pos_of_lt_pi (by linarith [r.1,pi_pos]) r.2
    exact div_pos ((mul_pos_iff_of_pos_left sr).mp H) (speed_pos k hk.1 hk.2 R)
  have cont : ContinuousOn f (Icc L R) := fun A _ => (real_cell_normalized_derivative hk n A).continuousAt.continuousWithinAt
  obtain ⟨A,hA,zA⟩ := intermediate_value_Icc order.le cont ⟨left.le,right.le⟩
  have inner : A∈Ioo L R := ⟨lt_of_le_of_ne hA.1 (by rintro rfl;linarith),lt_of_le_of_ne hA.2 (by rintro rfl;linarith)⟩
  have eqzero (x) : f x=0 ↔ cellAlpha n k x=0 := by simp [f,(speed_pos k hk.1 hk.2 x).ne']
  refine ⟨A,⟨strip A hA,(region A (strip A hA)).mpr inner,(eqzero A).mp zA⟩,?_⟩
  rintro B ⟨hB,vB,zB⟩
  exact increasing.injOn (Ioo_subset_Icc_self ((region B hB).mp vB)) hA (((eqzero B).mpr zB).trans zA.symm)

theorem real_cell_root_location {k n A : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n)
    (strip : A∈Icc (-(π/2)) π) (pos : 0<cellV n k A) (zero : cellAlpha n k A=0) :
    (0<A ↔ K k<2*Floquet.E k) ∧ (A=0 ↔ K k=2*Floquet.E k) ∧ (A<0 ↔ 2*Floquet.E k<K k) := by
  obtain ⟨L,l,R,r,_,_,region⟩ := real_cell_positive_interval hk hn
  have grow := real_cell_increasing hk hn l r (fun x hx => (region x
    ⟨(l.1.trans hx.1).le,(hx.2.trans r.2).le⟩).mpr hx)
  have Ain : A∈Icc L R := Ioo_subset_Icc_self ((region A strip).mp pos)
  have Oin : (0:ℝ)∈Icc L R := ⟨l.2.le,by linarith [r.1,pi_pos]⟩
  let f := fun x => cellAlpha n k x/speed k x
  have atA : f A=0 := by simp [f,zero]
  have atO : f 0=2*n*(K k-2*Floquet.E k) := by
    simp [f,cellAlpha,cellQ,cellE,speed,firstIntegral_zero,secondIntegral_zero];ring
  have lo : f 0<f A ↔ 0<A := grow.lt_iff_lt Oin Ain
  have hi : f A<f 0 ↔ A<0 := grow.lt_iff_lt Ain Oin
  have eq : f A=f 0 ↔ A=0 := ⟨grow.injOn Ain Oin,fun h => congrArg f h⟩
  rw [atA,atO] at lo hi eq
  have np : 0<2*n := by linarith
  rw [←lo,←hi,←eq]
  simp [mul_neg_iff,np,not_lt_of_gt np,np.ne',mul_pos_iff_of_pos_left np,eq_comm (a:=(0:ℝ)),sub_eq_zero]

/-- At the unique root, the four manuscript equalities and the derivative
sign follow directly from the positive target and the normalized slope. -/
theorem real_cell_root_identities {k n A : ℝ} (hk : k∈Ioo 0 1) (hn : 1≤n) (lo : -(π/2)≤A)
    (pos : 0<cellV n k A) (zero : cellAlpha n k A=0) :
    let s := sin A
    let c := cos A
    let d := speed k A
    let q := cellQ n k A
    let e := cellE n k A
    let D := c*d+e*s
    0<D ∧ q*D=d*(c*e-d*s) ∧ -(c*q)-d*s= -(d*e)/D ∧
      HasDerivAt (cellAlpha n k) (e^2/(d*D)) A ∧ c*d-q*s=d^2/D := by
  intro s c d q e D
  have circ : c^2+s^2=1 := by dsimp [c,s];linarith [sin_sq_add_cos_sq A]
  have hd : 0<d := speed_pos k hk.1 hk.2 A
  have he : 0<e := (cell_positive hk hn lo).2
  change c*d*(q-e)+s*(d^2+e*q)=0 at zero
  have factor : q*D=d*(c*e-d*s) := by dsimp [D];linear_combination zero
  have prod : (c*q+d*s)*D=d*e := by dsimp [D];linear_combination c*zero+d*e*circ
  have v : cellV n k A=k*(c*q+d*s)/d := by change k*(s+q*c/d)=_;field_simp [hd.ne'];ring
  have T : 0<c*q+d*s := by rw [v] at pos;exact (mul_pos_iff_of_pos_left hk.1).mp ((div_pos_iff_of_pos_right hd).mp pos)
  have PD : 0<D := (mul_pos_iff_of_pos_left T).mp (prod.symm ▸ mul_pos hd he)
  refine ⟨PD,factor,?_,?_,?_⟩
  · apply (eq_div_iff PD.ne').mpr;linear_combination -prod
  · apply (real_cell_root_derivative hk zero).congr_deriv
    change e*cellV n k A/(k*d)=_
    rw [v];field_simp [hd.ne',hk.1.ne',PD.ne'];linear_combination prod
  · apply (eq_div_iff PD.ne').mpr;dsimp [D];linear_combination -s*zero+d^2*circ

end SE2Inverse.ZeroHeading
