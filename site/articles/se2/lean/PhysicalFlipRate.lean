import SE2Conjugate.PhysicalLevelLifts
import SE2Conjugate.EndpointFlipSlopes

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real Set Filter JacobiConcrete
open scoped Topology ContDiff

theorem second_increment_unique (k : ℝ) {a b u v : ℝ}
    (gap : b-a∈Ioo 0 (2*π)) (span : v-u∈Ioo 0 (2*π))
    (ca : cos a=cos u) (sa : sin a=sin u) (cb : cos b=cos v) (sb : sin b=sin v) :
    secondIntegral k b-secondIntegral k a=secondIntegral k v-secondIntegral k u := by
  have A := Angle.cos_sin_inj ca sa
  have B := Angle.cos_sin_inj cb sb
  have angle : ((b-a : ℝ) : Angle)=((v-u : ℝ) : Angle) := by simp only [Angle.coe_sub,A,B]
  have : Fact (0 < 2*π) := ⟨two_pi_pos⟩
  have same := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=2*π) (a:=(0:ℝ))
    (x:=b-a) (y:=v-u) (by exact ⟨gap.1.le,by linarith [gap.2]⟩)
    (by exact ⟨span.1.le,by linarith [span.2]⟩)).mp angle
  obtain ⟨n,hn⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.mp A
  have fa : a=u+n•(2*π) := by rw [zsmul_eq_mul];linarith
  have fb : b=v+n•(2*π) := by rw [zsmul_eq_mul];linarith
  have per : Function.Periodic (speed k) (2*π) := by intro x;simp [speed]
  have arc (i j : ℝ) : secondIntegral k j-secondIntegral k i=∫ w in i..j,speed k w := by
    have H := intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
      ((speed_continuous k).intervalIntegrable 0 i) ((speed_continuous k).intervalIntegrable i j)
    unfold secondIntegral;linarith only [H]
  rw [arc,arc,fa,fb,←intervalIntegral.integral_comp_add_right]
  exact intervalIntegral.integral_congr (fun w _ => per.zsmul n w)

def regularLevelNumerator (m A s₀ c₀ d₀ s₁ c₁ d₁ W : ℝ) :=
  let χ := c₀*c₁
  let Γ := c₁*s₀*d₀-c₀*s₁*d₁
  let Λ := χ*(4*m-2-c₀^2-c₁^2)+2*(m*(1-m)-s₀*d₀*s₁*d₁)
  Λ-A*Γ-(χ*A-Γ)*W

theorem regular_rate_algebra {m A B L N' dm s₀ c₀ d₀ s₁ c₁ d₁ W : ℝ}
    (one : m<1) (nc₀ : c₀≠0) (nc₁ : c₁≠0) (Bval : c₀-c₁=B)
    (circle₀ : c₀^2+s₀^2=m) (circle₁ : c₁^2+s₁^2=m)
    (rot₀ : d₀^2+s₀^2=1) (rot₁ : d₁^2+s₁^2=1)
    (modulus : B*dm=A*c₀*c₁+c₀*s₁*d₁-c₁*s₀*d₀)
    (rate : L*N'= -(m*B)/(2*c₀*c₁)-dm/(2*(1-m))*(s₀*d₀/c₀-s₁*d₁/c₁+W)) :
    2*B*(1-m)*(L*N')=regularLevelNumerator m A s₀ c₀ d₀ s₁ c₁ d₁ W := by
  have H := critical_numerator_factor circle₀ circle₁ rot₀ rot₁
  rw [Bval] at H
  rw [rate]
  unfold regularLevelNumerator
  field_simp [nc₀,nc₁,show 1-m≠0 by linarith only [one]]
  linear_combination H - (c₁*s₀*d₀-c₀*s₁*d₁+c₀*c₁*W)*modulus

/-- The regular numerator uses the increment along any representatives
of the ordered forward arc. -/
theorem physical_regular_off_flip (I : Trial) {t a b : ℝ} (low : -(π/2)<t/2) (high : t/2<π/2)
    (adm : (angleTrial I t).Admissible) (nc₀ : (angleTrial I t).f ≠ 0)
    (nc₁ : (angleTrial I t).g ≠ 0) :
    let T := angleTrial I t
    let N := fun q => I.slopeLevel (angleTrial I q).z
    let k := sqrt T.m
    let L := Floquet.length k
    b-a∈Ioo 0 (2*π) →
    k*sin a=T.z/T.h → k*cos a=T.f → k*sin b=T.D/T.h → k*cos b=T.g →
    2*T.B*(1-T.m)*(L*deriv N t)=regularLevelNumerator T.m T.A
      (sin (t/2)) T.f (cos (t/2)) (sin (t/2-I.θ)) T.g (cos (t/2-I.θ))
      (secondIntegral k b-secondIntegral k a+4*N t*Floquet.E k) := by
  intro T N k L gap sa ca sb cb
  have coord := angle_trial_coordinates I low high
  obtain ⟨u,v,span,su,cu,sv,cv,rate⟩ := physical_level_rate I low high adm nc₀ nc₁
  have K : k≠0 := (T.modulus_mem adm).1.ne'
  have inc := second_increment_unique k gap span
    (mul_left_cancel₀ K (ca.trans cu.symm)) (mul_left_cancel₀ K ((sa.trans coord.1).trans su.symm))
    (mul_left_cancel₀ K (cb.trans cv.symm)) (mul_left_cancel₀ K ((sb.trans coord.2.1).trans sv.symm))
  rw [inc]
  obtain ⟨bf,f,g⟩ := angle_circles T adm.1
  rw [show arctan T.z=t/2 from arctan_tan low high] at f g
  apply regular_rate_algebra adm.2.2.2.2 nc₀ nc₁ bf f g (cos_sq_add_sin_sq _)
    (cos_sq_add_sin_sq _) (angle_modulus_rate I low high adm)
  have nl : L≠0 := ((T.residual_range adm).1.trans (T.residual_range adm).2).ne'
  let term := -(T.m*T.B)/(2*T.f*T.g)-deriv (fun q => (angleTrial I q).m) t/(2*(1-T.m))*
    ((sin (t/2)*cos (t/2)/T.f - sin (t/2-I.θ)*cos (t/2-I.θ)/T.g)+
      (secondIntegral k v-secondIntegral k u)+4*N t*Floquet.E k)
  have val : deriv N t=term/L := rate.deriv
  rw [val,mul_div_cancel₀ _ nl];dsimp only [term,T,angleTrial];ring

/-- The measured physical derivative on the entire admissible chart, including
a vanishing initial or terminal cosine. No signed cosine occurs in a denominator. -/
theorem physical_regular_rate (I : Trial) {t : ℝ} (low : -(π/2)<t/2) (high : t/2<π/2)
    (heading : sin I.θ≠0) (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I t
    let N := fun q => I.slopeLevel (angleTrial I q).z
    let k := sqrt T.m
    let L := Floquet.length k
    ∃ a b : ℝ, b-a∈Ioo 0 (2*π) ∧ k*sin a=T.z/T.h ∧ k*cos a=T.f ∧
      k*sin b=T.D/T.h ∧ k*cos b=T.g ∧
      2*T.B*(1-T.m)*(L*deriv N t)=regularLevelNumerator T.m T.A
        (sin (t/2)) T.f (cos (t/2)) (sin (t/2-I.θ)) T.g (cos (t/2-I.θ))
        (secondIntegral k b-secondIntegral k a+4*N t*Floquet.E k) := by
  classical
  intro T N k L
  let U := angleTrial I
  let κ := fun q => sqrt (U q).m
  have ct := cos_pos_of_mem_Ioo ⟨low,high⟩
  have cz : ContDiffAt ℝ 2 (fun q => (U q).z) t := by
    change ContDiffAt ℝ 2 (fun q : ℝ => tan (q/2)) t
    simp only [tan_eq_sin_div_cos];fun_prop (disch := exact ct.ne')
  obtain ⟨u,v,du,dv,lifts⟩ := physical_level_local_lifts (T:=U) adm
    (contDiffAt_const (c:=I.x)) (contDiffAt_const (c:=I.y)) (contDiffAt_const (c:=I.θ)) cz
  obtain ⟨_,gap,su,cu,sv,cv,_⟩ := lifts.self_of_nhds
  refine ⟨u t,v t,gap,su,cu,sv,cv,?_⟩
  have hk := T.modulus_mem adm
  have Nreg : ContDiffAt ℝ 2 N t := by
    apply level_chart_regularity (T:=U) adm (contDiffAt_const (c:=I.x))
      (contDiffAt_const (c:=I.y)) (contDiffAt_const (c:=I.θ)) cz
    intro w
    have H := incomplete_integrals_smooth (z:=(κ t,w)) hk
    exact ⟨H.1.of_le (by decide),H.2.of_le (by decide)⟩
  have cN := Nreg.continuousAt
  have cdN := (Nreg.derivWithin (m:=1) (by decide)).continuousAt
  have zcont := cz.continuousAt
  have cC : ContinuousAt (fun q => (U q).C) t := by
    change ContinuousAt (fun q => I.x+I.y*(U q).z) t;fun_prop (disch := exact cz.continuousAt)
  have cD : ContinuousAt (fun q => (U q).D) t := by
    change ContinuousAt (fun q => (U q).z*cos I.θ-sin I.θ) t;fun_prop (disch := exact cz.continuousAt)
  have ch : ContinuousAt (fun q => (U q).h) t := by unfold Trial.h;fun_prop (disch := exact cz.continuousAt)
  have nonzero : 2*(U t).C ≠ 0 := mul_ne_zero (by norm_num) adm.1
  have den := mul_ne_zero nonzero T.h_pos.ne'
  have cm : ContinuousAt (fun q => (U q).m) t := by unfold Trial.m;fun_prop (disch := first | exact nonzero | positivity)
  have ck : ContinuousAt κ t := cm.sqrt
  have cf : ContinuousAt (fun q => (U q).f) t := by unfold Trial.f;fun_prop (disch := exact den)
  have cg : ContinuousAt (fun q => (U q).g) t := by unfold Trial.g;fun_prop (disch := exact den)
  have cB : ContinuousAt (fun q => (U q).B) t := cC.div ch T.h_pos.ne'
  have cA : ContinuousAt (fun q => (U q).A) t := by
    change ContinuousAt (fun q => (I.x*(U q).z-I.y)/(U q).h) t
    fun_prop (disch := exact T.h_pos.ne')
  have econt (w : ℝ → ℝ) (cw : ContinuousAt w t) :
      ContinuousAt (fun q => secondIntegral (κ q) (w q)) t :=
    (incomplete_integrals_smooth hk (z:=(κ t,w t))).2.continuousAt.comp (f:=fun q => (κ q,w q)) (ck.prodMk cw)
  have cE := econt (fun _ => π/2) continuousAt_const
  have cF : ContinuousAt (fun q => firstIntegral (κ q) (π/2)) t := (incomplete_integrals_smooth hk (z:=(κ t,π/2))).1.continuousAt.comp (f:=fun q => (κ q,π/2))
    (ck.prodMk (continuousAt_const (y:=π/2)))
  have cL : ContinuousAt (fun q => Floquet.length (κ q)) t :=
    continuousAt_const.mul (cF.sub cE)
  let left := fun q => 2*(U q).B*(1-(U q).m)*(Floquet.length (κ q)*deriv N q)
  let right := fun q => regularLevelNumerator (U q).m (U q).A
    (sin (q/2)) (U q).f (cos (q/2)) (sin (q/2-I.θ)) (U q).g (cos (q/2-I.θ))
    (secondIntegral (κ q) (v q)-secondIntegral (κ q) (u q)+4*N q*Floquet.E (κ q))
  have CL : ContinuousAt left t := by unfold left;fun_prop
  have e₀ := econt u du.continuousAt
  have e₁ := econt v dv.continuousAt
  have CR : ContinuousAt right t := by dsimp only [right,regularLevelNumerator,Floquet.E];fun_prop
  change left t=right t
  apply tendsto_nhds_unique_of_eventuallyEq (l:=𝓝[≠] t) CL.continuousWithinAt CR.continuousWithinAt
  have angle : ∀ᶠ q in 𝓝 t, q/2∈Ioo (-(π/2)) (π/2) :=
    ((continuous_id.div_const (2:ℝ)).continuousAt) (Ioo_mem_nhds low high)
  obtain ⟨bad,_,spec⟩ := at_most_four_flip_slopes I heading
  let times := bad.image (fun z => 2*arctan z)
  have good : ∀ᶠ q in 𝓝[≠] t, q∉times := nhdsNE_le_cofinite t times.finite_toSet.compl_mem_cofinite
  filter_upwards [good,angle.filter_mono nhdsWithin_le_nhds,lifts.filter_mono nhdsWithin_le_nhds] with q ok aq h
  obtain ⟨ha,gap,su,cu,sv,cv,_⟩ := h
  have outside : (U q).z∉bad := by
    intro mem
    apply ok
    have eq : 2*arctan (U q).z=q := by rw [show arctan (U q).z=q/2 from arctan_tan aq.1 aq.2];ring
    exact Finset.mem_image.mpr ⟨_,mem,eq⟩
  have nonzero := not_or.mp (mt (spec (U q).z ha.1).mp outside)
  exact physical_regular_off_flip I aq.1 aq.2 ha nonzero.1 nonzero.2 gap su cu sv cv

/-- At a stationary modulus both endpoint cosines are nonzero and the
physical level has the sign of minus their product times B in its derivative. -/
theorem physical_rate_at_stationary_modulus (I : Trial) {t : ℝ} (low : -(π/2)<t/2)
    (high : t/2<π/2) (adm : (angleTrial I t).Admissible)
    (stationary : deriv (fun v => (angleTrial I v).m) t=0) :
    let T := angleTrial I t
    T.B*T.f*T.g*deriv (fun q => I.slopeLevel (angleTrial I q).z) t < 0 := by
  intro T
  have B : T.B≠0 := div_ne_zero adm.1 T.h_pos.ne'
  have M := angle_modulus_rate I low high adm
  dsimp only at M
  rw [stationary,mul_zero] at M
  obtain ⟨bf,f,g⟩ := angle_circles T adm.1
  rw [show arctan T.z=t/2 from arctan_tan low high] at f g
  change T.g^2+sin (t/2-I.θ)^2=T.m at g
  change 0=T.A*T.f*T.g+T.f*sin (t/2-I.θ)*cos (t/2-I.θ)-T.g*sin (t/2)*cos (t/2) at M
  have pair (a c : ℝ) (H : c^2+sin a^2=T.m) (zero : c=0) : sin a*cos a≠0 := by
    rw [zero,zero_pow (by decide : 2≠0),zero_add] at H
    exact mul_ne_zero (by intro h;rw [h] at H;nlinarith only [H,adm.2.2.2.1])
      (by intro h;have r:=sin_sq_add_cos_sq a;rw [h] at r;nlinarith only [H,r,adm.2.2.2.2])
  have cf : T.f≠0 := by
    intro h
    have hg : T.g≠0 := by intro h';apply B;rw [←bf,h,h'];ring
    have H := mul_ne_zero hg (pair _ _ f h)
    rw [h] at M
    apply H;linarith only [M]
  have cg : T.g≠0 := by
    intro h
    have H := mul_ne_zero cf (pair _ _ g h)
    rw [h] at M
    apply H;linarith only [M]
  obtain ⟨a,b,_,_,_,_,_,D⟩ := physical_level_rate I low high adm cf cg
  have h := D.deriv
  rw [stationary] at h
  let L := Floquet.length (sqrt T.m)
  have pos : 0<L := (T.residual_range adm).1.trans (T.residual_range adm).2
  change deriv (fun q => I.slopeLevel (angleTrial I q).z) t =
    (-(T.m*T.B)/(2*T.f*T.g)-0/_*_)/L at h
  rw [h,zero_div,zero_mul,sub_zero]
  have eq : T.B*T.f*T.g*(-(T.m*T.B)/(2*T.f*T.g)/L) = -(T.m*T.B^2)/(2*L) := by
    field_simp [cf,cg,pos.ne']
  rw [eq]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos adm.2.2.2.1 (sq_pos_of_ne_zero B))) (by positivity)

/-- The regular numerator detects precisely the stationary slopes, including flips. -/
theorem physical_regular_critical_iff (I : Trial) {t : ℝ} (low : -(π/2)<t/2)
    (high : t/2<π/2) (heading : sin I.θ≠0) (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I t
    let N := fun q => I.slopeLevel (angleTrial I q).z
    let k := sqrt T.m
    ∃ a b : ℝ, b-a∈Ioo 0 (2*π) ∧ k*sin a=T.z/T.h ∧ k*cos a=T.f ∧
      k*sin b=T.D/T.h ∧ k*cos b=T.g ∧
      (deriv N t=0 ↔ regularLevelNumerator T.m T.A (sin (t/2)) T.f (cos (t/2))
        (sin (t/2-I.θ)) T.g (cos (t/2-I.θ))
        (secondIntegral k b-secondIntegral k a+4*N t*Floquet.E k)=0) := by
  intro T N k
  obtain ⟨a,b,gap,sa,ca,sb,cb,rate⟩ := physical_regular_rate I low high heading adm
  refine ⟨a,b,gap,sa,ca,sb,cb,?_⟩
  have B : T.B≠0 := div_ne_zero adm.1 T.h_pos.ne'
  have one : 1-T.m≠0 := by linarith only [adm.2.2.2.2]
  have L : Floquet.length k≠0 := ((T.residual_range adm).1.trans (T.residual_range adm).2).ne'
  let Ψ := regularLevelNumerator T.m T.A (sin (t/2)) T.f (cos (t/2))
      (sin (t/2-I.θ)) T.g (cos (t/2-I.θ))
      (secondIntegral k b-secondIntegral k a+4*N t*Floquet.E k)
  change 2*T.B*(1-T.m)*(Floquet.length k*deriv N t)=Ψ at rate
  change deriv N t=0 ↔ Ψ=0
  rw [←rate]
  simp [mul_eq_zero,B,one,L]

end SE2Inverse.Trial.Chart
