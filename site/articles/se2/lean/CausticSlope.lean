import SE2Conjugate.OpenCell

noncomputable section
open Real Set
namespace JacobiFull
variable (J : JacobiFull)
local notation "A" => J.toJacobiData
local notation "B" => J.leftBracket 0

/-- The slope in the meridional endpoint chart of the first caustic. -/
def patchSlope (p : ℝ) := J.k/sqrt (1-J.k^2)*(A).a p*sqrt ((A).z p)

/-- On the positive-sine patch, the quotient of the two parametric endpoint
coordinates U=qD/d and V=k f₁ S/d is a function of scaled time alone. -/
theorem patch_slope_ratio {p τ : ℝ} (hp : p∈Icc J.p0 J.p1)
    (hz : J.J2 τ p=0) (hs : 0≤J.s τ) :
    (J.k*(A).f1 p*J.s τ/J.d p)/((A).q p*J.d τ/J.d p)=J.patchSlope p := by
  have hr := ((B).J2_eq_zero_iff hp τ).1 hz
  change J.s τ^2=(A).z p/(A).Dz p at hr
  have dz : 0<(A).Dz p := (B).Dz_pos_Icc hp
  have rad : 0<1-J.k^2 := by nlinarith [J.k_pos,J.k_lt_one]
  have z : 0≤(A).z p := (B).z_nonneg_Icc hp
  have sq : (J.s τ*sqrt (1-J.k^2))^2=(J.d τ*sqrt ((A).z p))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt rad.le,Real.sq_sqrt z]
    have eq := (eq_div_iff dz.ne').1 hr
    change J.s τ^2*(1-J.k^2+J.k^2*(A).z p)=(A).z p at eq
    linear_combination eq - (A).z p * J.sd τ
  have e := (sq_eq_sq₀ (mul_nonneg hs (Real.sqrt_nonneg _))
    (mul_nonneg (J.d_pos τ).le (Real.sqrt_nonneg _))).mp sq
  have q : (A).q p≠0 := ((B).q_pos p hp).ne'
  unfold patchSlope JacobiData.a
  field_simp [q,(J.d_pos p).ne',(J.d_pos τ).ne',(Real.sqrt_pos.mpr rad).ne']
  linear_combination J.k*(A).f1 p*e

theorem patch_a_increasing {p : ℝ} (hp : p∈Ioo J.p0 J.p1) :
    0<deriv (A).a p := by
  have q : 0<(A).q p := (B).q_pos p (Ioo_subset_Icc_self hp)
  have s : 0<J.s p := by simpa [leftBracket] using (B).s_sign p hp
  have d := J.d_pos p
  have a : 0<(A).a p := by simpa [leftBracket] using (B).σa_pos hp
  have eq : (A).a p= -J.c p-J.d p*J.s p/(A).q p := by
    unfold JacobiData.a JacobiData.f1 JacobiData.q; field_simp [show p-J.eps p≠0 from q.ne']; ring
  have lt : (A).a p< -J.c p := by linarith [div_pos (mul_pos d s) q]
  have c : J.c p<0 := by linarith
  rw [((A).hasDerivAt_a p q.ne' s.ne' d.ne').deriv,(A).a_deriv_form p q.ne' s.ne' d.ne']
  apply div_pos _ (mul_pos d s)
  have hk : 0<1-J.k^2 := by nlinarith [J.k_pos,J.k_lt_one]
  nlinarith [J.sc p,J.sd p,mul_pos (sq_pos_of_pos s) hk,
    mul_lt_mul_of_neg_left lt c, mul_nonneg (mul_nonneg (sq_nonneg J.k) (sq_nonneg (J.s p))) (sq_nonneg ((A).a p))]

theorem patch_log_slope {p : ℝ} (hp : p∈Ioo J.p0 J.p1) :
    HasDerivAt (fun x => log (J.patchSlope x)) (deriv (A).a p/(A).a p+(B).zp p/(2*(A).z p)) p ∧
    0<deriv J.patchSlope p := by
  have a : 0<(A).a p := by simpa [leftBracket] using (B).σa_pos hp
  have z : 0<(A).z p := (B).z_pos hp
  have dz : 0<(B).zp p := by simpa [leftBracket] using (B).ε_zp_pos hp
  have s := (B).s_ne hp
  have h := Ioo_subset_Icc_self hp
  have ad := ((A).hasDerivAt_a p ((B).q_pos _ h).ne' s (J.d_pos p).ne').differentiableAt.hasDerivAt
  have zd := (A).hasDerivAt_z p ((B).q_pos _ h).ne' ((B).eps_pos _ h).ne' s (J.d_pos p).ne'
  change HasDerivAt (A).z ((B).zp p) p at zd
  let c := J.k/sqrt (1-J.k^2)
  have cp : 0<c := div_pos J.k_pos (Real.sqrt_pos.mpr (by nlinarith [J.k_pos,J.k_lt_one]))
  have H := (ad.const_mul c).mul (zd.sqrt z.ne')
  change HasDerivAt J.patchSlope _ p at H
  have sq := Real.sqrt_pos.mpr z
  have val : 0<J.patchSlope p := mul_pos (mul_pos cp a) sq
  constructor
  · apply (H.log val.ne').congr_deriv
    unfold patchSlope; change _/(c*(A).a p*sqrt ((A).z p))=_
    field_simp [cp.ne',a.ne',z.ne',sq.ne']
    ring_nf
    simp [Real.sq_sqrt z.le]; ring
  · rw [H.deriv]
    have da := J.patch_a_increasing hp
    positivity

end JacobiFull

namespace JacobiFull
variable (J : JacobiFull)
local notation "A" => J.toJacobiData
local notation "B" => J.leftBracket 0

theorem patch_slope_continuous : ContinuousOn J.patchSlope (Icc J.p0 J.p1) := by
  intro p hp
  have ha := ((A).hasDerivAt_f1 p).continuousAt.div ((A).hasDerivAt_q p).continuousAt
    (show (A).q p≠0 from ((B).q_pos _ hp).ne')
  exact ((continuousWithinAt_const.mul ha.continuousWithinAt).mul
    (Real.continuous_sqrt.continuousAt.comp_continuousWithinAt ((B).continuousOn_z p hp)))


theorem patch_slope_range :
    StrictMonoOn J.patchSlope (Icc J.p0 J.p1) ∧
    J.patchSlope '' Icc J.p0 J.p1 = Icc 0 (J.patchSlope J.p1) := by
  have h : StrictMonoOn J.patchSlope (Icc J.p0 J.p1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) J.patch_slope_continuous
    rw [interior_Icc]
    exact fun p hp => (J.patch_log_slope hp).2
  have zero : J.patchSlope J.p0=0 := by
    unfold patchSlope JacobiData.a
    change _ * ((A).f1 (J.pL 0)/_) * _=0
    simp [J.f1_pL]
  exact ⟨h,(J.patch_slope_continuous.image_Icc_of_monotoneOn (show J.p0≤J.p1 from (B).p0_lt_p1.le) h.monotoneOn).trans (by rw [zero])⟩
end JacobiFull

namespace JacobiFull
variable (J : JacobiFull)
local notation "B" => J.leftBracket 0

private theorem patch_r_ends : (B).r J.p0=0 ∧ (B).r J.p1=1 := by
  change (B).r (B).p0=0 ∧ (B).r (B).p1=1
  exact ⟨(B).r_of_z_zero (by rw [(B).z_p0,show (B).ε=1 from rfl]; norm_num),
         (B).r_of_z_one (by rw [(B).z_p1,show (B).ε=1 from rfl]; norm_num)⟩

private theorem patch_r_pos {p : ℝ} (hp : p∈Ioo J.p0 J.p1) : 0<deriv (B).r p := by
  rw [((B).hasDerivAt_r hp).deriv]
  have z : 0<(B).zp p := by simpa [leftBracket] using (B).ε_zp_pos hp
  have k : 0<1-(B).k^2 := by nlinarith [(B).k_pos,(B).k_lt_one]
  exact div_pos (mul_pos k z) (sq_pos_of_pos ((B).Dz_pos' hp))

/-- The sheet's atlas coordinate is an order isomorphism all the way to
both seams. Its inverse is the time parameter P of the article. -/
def patchCoordinate : Icc J.p0 J.p1 ≃o Icc (0:ℝ) 1 := by
  let f (x : Icc J.p0 J.p1) : Icc (0:ℝ) 1 := ⟨(B).r x,(B).r_mem_Icc x.2⟩
  have mono : StrictMonoOn (B).r (Icc J.p0 J.p1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (B).continuousOn_r
    rw [interior_Icc]; exact fun p hp => J.patch_r_pos hp
  apply StrictMono.orderIsoOfSurjective f (fun x y h => mono x.2 y.2 h)
  intro x
  have surf := (B).continuousOn_r.image_Icc_of_monotoneOn (show J.p0≤J.p1 from (B).p0_lt_p1.le) mono.monotoneOn
  rw [J.patch_r_ends.1,J.patch_r_ends.2] at surf
  obtain ⟨p,hp,e⟩ := (show (x:ℝ)∈(B).r '' Icc J.p0 J.p1 by rw [surf]; exact x.2)
  exact ⟨⟨p,hp⟩,Subtype.ext e⟩

def patchTime (z : ℝ) : ℝ := J.patchCoordinate.symm (projIcc 0 1 zero_le_one z)

theorem patch_time_spec {z : ℝ} (hz : z∈Icc (0:ℝ) 1) :
    J.patchTime z∈Icc J.p0 J.p1 ∧ (B).r (J.patchTime z)=z := by
  unfold patchTime
  rw [projIcc_of_mem _ hz]
  exact ⟨Subtype.property _, congrArg Subtype.val (J.patchCoordinate.apply_symm_apply ⟨z,hz⟩)⟩

theorem patch_atlas_slope {z : ℝ} (hz : z∈Ioo (0:ℝ) 1) :
    0<deriv (fun w => J.patchSlope (J.patchTime w)) z := by
  have ⟨mem,e⟩ := J.patch_time_spec (Ioo_subset_Icc_self hz)
  have hp : J.patchTime z∈Ioo J.p0 J.p1 := by
    refine ⟨mem.1.lt_of_ne (fun h => ?_),mem.2.lt_of_ne (fun h => ?_)⟩
    · rw [← h,J.patch_r_ends.1] at e; exact hz.1.ne e
    · rw [h,J.patch_r_ends.2] at e; exact hz.2.ne' e
  have inv : Continuous J.patchTime :=
    continuous_subtype_val.comp (J.patchCoordinate.symm.continuous.comp (continuous_projIcc))
  have hr := ((B).hasDerivAt_r hp).differentiableAt.hasDerivAt
  have dr := J.patch_r_pos hp
  have dinv := HasDerivAt.of_local_left_inverse inv.continuousAt hr dr.ne'
    (Filter.Eventually.mono (Ioo_mem_nhds hz.1 hz.2) (fun w hw => (J.patch_time_spec (Ioo_subset_Icc_self hw)).2))
  have H := (J.patch_log_slope hp).2
  have dh := differentiableAt_of_deriv_ne_zero H.ne'
  exact (dh.hasDerivAt.comp z dinv).deriv ▸ mul_pos H (inv_pos.mpr dr)
end JacobiFull

namespace JacobiFull
variable (J : JacobiFull)

theorem upper_slope_factor :
    J.patchSlope J.p1=J.k/sqrt (1-J.k^2)*J.toJacobiData.a J.p1 := by
  let B := J.leftBracket 0
  have z : J.toJacobiData.z J.p1=1 := by
    change B.toJacobiData.z B.p1=1
    rw [B.z_p1,show B.ε=1 from rfl]; norm_num
  simp [patchSlope,z]

theorem upper_slope_sharp :
    J.patchSlope J.p1≤J.k/sqrt (1-J.k^2) ∧
    (J.patchSlope J.p1=J.k/sqrt (1-J.k^2) ↔ J.K≤2*J.E) := by
  let A := J.toJacobiData
  have cpos : 0<J.k/sqrt (1-J.k^2) := div_pos J.k_pos (sqrt_pos.mpr (by nlinarith [J.k_pos,J.k_lt_one]))
  have q : 0<A.q J.p1 := J.toJacobiInit.q_pos (J.p0_pos.trans J.p0_lt_p1)
  have f : A.a J.p1= -J.c J.p1-J.d J.p1*J.s J.p1/A.q J.p1 := by
    dsimp [A]; unfold JacobiData.a JacobiData.f1 JacobiData.q; field_simp [show J.p1-J.eps J.p1≠0 from q.ne']; ring
  have regime : J.p1<2*J.K ↔ 2*J.E<J.K := by simpa [p1] using J.eL_lt_iff 0
  rw [J.upper_slope_factor]
  by_cases hk : J.K≤2*J.E
  · have eq := le_antisymm J.p1_le (not_lt.mp (fun h => hk.not_gt (regime.mp h)))
    have s := J.s_even 1; have c := J.c_even 1
    norm_num at s c
    rw [eq,s,c] at f
    simp only [neg_neg,mul_zero,zero_div,sub_zero] at f
    change J.k/_*A.a J.p1≤_ ∧ (J.k/_*A.a J.p1=_ ↔ _)
    simp [eq,f,hk]
  · have hlt := regime.mpr (lt_of_not_ge hk)
    have hK := (J.pL_mem 0).1
    norm_num at hK
    change J.K<J.p0 at hK
    have hs := J.signed_s_pos 0 (p := J.p1) (by constructor <;> norm_num <;> linarith [J.p0_lt_p1])
    norm_num at hs
    have small : A.a J.p1<1 := by
      have := J.sc J.p1
      have := div_pos (mul_pos (J.d_pos J.p1) hs) q
      nlinarith [sq_nonneg (J.c J.p1+1)]
    have sub := mul_lt_mul_of_pos_left small cpos
    simp only [mul_one] at sub
    exact ⟨sub.le,iff_of_false sub.ne hk⟩
end JacobiFull

namespace JacobiConcrete
open Filter
open scoped Topology
/-- Upper meridional slope on the physical modulus interval. -/
def upperPatchSlope (k : ℝ) :=
  if h : k∈Ioo (0:ℝ) 1 then let J := full k h.1 h.2; J.patchSlope J.p1 else 0

theorem upper_slope_bound {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    0<upperPatchSlope k ∧ upperPatchSlope k≤k/sqrt (1-k^2) := by
  let J := full k hk.1 hk.2
  rw [upperPatchSlope,dif_pos hk]
  have zero : J.patchSlope J.p0=0 := by
    unfold JacobiFull.patchSlope JacobiData.a; change _*(J.toJacobiData.f1 (J.pL 0)/_)*_=0
    simp [J.f1_pL]
  exact ⟨zero ▸ J.patch_slope_range.1 (left_mem_Icc.mpr J.p0_lt_p1.le)
    (right_mem_Icc.mpr J.p0_lt_p1.le) J.p0_lt_p1,J.upper_slope_sharp.1⟩

theorem upper_slope_regime {k κ : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hκ : κ∈Ioo (0:ℝ) 1)
    (hc : K κ=2*secondIntegral κ (Real.pi/2)) :
    upperPatchSlope k=k/sqrt (1-k^2) ↔ k≤κ := by
  let J := full k hk.1 hk.2
  rw [upperPatchSlope,dif_pos hk]
  change J.patchSlope J.p1=J.k/sqrt (1-J.k^2) ↔ _
  rw [J.upper_slope_sharp.2]
  change K k≤2*J.E ↔ _
  rw [full_E]
  have eq : normalizedGap κ=0 := by simp [normalizedGap,← hc]
  have ord := gap_strictAnti.le_iff_ge hκ hk
  rw [eq] at ord
  simpa [normalizedGap,hk.1.le,not_le.mpr hk.1,div_nonneg_iff,sub_nonneg] using ord

theorem upper_slope_zero : Tendsto upperPatchSlope (𝓝[>] 0) (𝓝 0) := by
  have C : ContinuousAt (fun k : ℝ => k/sqrt (1-k^2)) 0 := by fun_prop (disch := norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0:ℝ)) (h := fun k : ℝ => k/sqrt (1-k^2)) tendsto_const_nhds
  · simpa using (C.continuousWithinAt (s := Ioi (0:ℝ))).tendsto
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with k lo hi
    exact (upper_slope_bound ⟨lo,hi⟩).1.le
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with k lo hi
    exact (upper_slope_bound ⟨lo,hi⟩).2
end JacobiConcrete

namespace JacobiConcrete
open Filter
open scoped Topology
/-- Cauchy's inequality at the upper seam: ab=1 and b is the inner
product of the unit vector (−cn,sn) with (1,dn/epsilon). -/
theorem upper_slope_lower {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    (k/sqrt (1-k^2))/sqrt 2 ≤ upperPatchSlope k := by
  let J := full k hk.1 hk.2
  let p := J.p1
  let A := J.toJacobiData
  have E : 1≤J.E := by change 1≤(full k hk.1 hk.2).E; rw [full_E]; exact completeSecond_ge_one hk
  have hK := (J.pL_mem 0).1
  norm_num at hK
  change J.K<J.p0 at hK
  have ek := J.eps_odd 0; norm_num at ek
  have es := J.toJacobiInit.eps_strictMono (hK.trans J.p0_lt_p1)
  rw [ek] at es
  have ep : 1<J.eps p := E.trans_lt es
  have d1 : J.d p≤1 := by nlinarith [J.sd p,mul_nonneg (sq_nonneg J.k) (sq_nonneg (J.s p))]
  let u := J.d p/J.eps p
  have up : 0<u := div_pos (J.d_pos p) (by linarith)
  have ul : u<1 := (div_lt_one (by linarith : 0<J.eps p)).2 (d1.trans_lt ep)
  have b : A.b p= -J.c p+u*J.s p := by
    dsimp [A,JacobiData.b,JacobiData.β1,u]; field_simp [show J.eps p≠0 by linarith]; ring
  have norm : A.b p^2+(J.s p+u*J.c p)^2=1+u^2 := by
    rw [b]; linear_combination (1+u^2)*J.sc p
  have bb : A.b p ≤ sqrt 2 := by
    have := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    nlinarith [sq_nonneg (J.s p+u*J.c p),Real.sqrt_nonneg (2:ℝ),mul_pos (sub_pos.mpr ul) (by linarith : 0<1+u)]
  let c := k/sqrt (1-k^2)
  have cp : 0<c := div_pos hk.1 (sqrt_pos.mpr (by nlinarith [hk.1,hk.2]))
  have H : upperPatchSlope k=c*A.a p := by
    rw [upperPatchSlope,dif_pos hk]; exact J.upper_slope_factor
  have ap : 0<A.a p := (mul_pos_iff_of_pos_left cp).mp (H ▸ (upper_slope_bound hk).1)
  have prod : A.a p*A.b p=1 := by
    let B := J.leftBracket 0
    change B.toJacobiData.z B.p1=1
    rw [B.z_p1,show B.ε=1 from rfl]; norm_num
  rw [H,div_le_iff₀ (sqrt_pos.mpr (by norm_num))]
  change c≤c*A.a p*sqrt 2
  have := mul_le_mul_of_nonneg_left bb ap.le
  rw [prod] at this
  simpa only [mul_assoc,mul_one] using mul_le_mul_of_nonneg_left this cp.le

theorem upper_slope_infty : Tendsto upperPatchSlope (𝓝[<] 1) atTop := by
  have rad : Tendsto (fun k : ℝ => sqrt (1-k^2)) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : ContinuousAt (fun k : ℝ => sqrt (1-k^2)) 1 := by fun_prop
      simpa using (h.continuousWithinAt (s := Iio (1:ℝ))).tendsto
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with k hi lo
      exact sqrt_pos.mpr (by change k<1 at hi; change 0<k at lo; nlinarith)
  have H := (tendsto_inv_nhdsGT_zero.comp rad).const_mul_atTop (show 0<(1/2:ℝ)/sqrt 2 by positivity)
  apply tendsto_atTop_mono' _ _ H
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1))] with k hi lo
  change 1/2<k at lo
  have hk : k∈Ioo (0:ℝ) 1 := ⟨by linarith,hi⟩
  apply le_trans _ (upper_slope_lower hk)
  change 1/2/sqrt 2*(sqrt (1-k^2))⁻¹ ≤ _
  rw [div_eq_mul_inv k]; rw [div_eq_mul_inv]
  calc
    _ = (1/2)*(sqrt (1-k^2))⁻¹/sqrt 2 := by ring
    _ ≤ _ := by gcongr
end JacobiConcrete

namespace JacobiFull
theorem patch_log_positive (J : JacobiFull) {p : ℝ} (hp : p∈Ioo J.p0 J.p1) :
    0<deriv (fun x => log (J.patchSlope x)) p := by
  let B := J.leftBracket 0
  have a : 0<J.toJacobiData.a p := by simpa [B,leftBracket] using B.σa_pos hp
  have z : 0<J.toJacobiData.z p := B.z_pos hp
  have dz : 0<B.zp p := by simpa [B,leftBracket] using B.ε_zp_pos hp
  rw [(J.patch_log_slope hp).1.deriv]
  exact add_pos (div_pos (J.patch_a_increasing hp) a) (div_pos dz (mul_pos (by norm_num) z))
end JacobiFull

namespace JacobiConcrete
theorem upper_slope_subcritical {κ : ℝ} (hκ : κ∈Ioo (0:ℝ) 1)
    (hc : K κ=2*secondIntegral κ (Real.pi/2)) :
    StrictMonoOn upperPatchSlope (Ioc 0 κ) := by
  intro x hx y hy h
  have x1 := hx.2.trans_lt hκ.2
  have y1 := hy.2.trans_lt hκ.2
  rw [(upper_slope_regime ⟨hx.1,x1⟩ hκ hc).2 hx.2,(upper_slope_regime ⟨hy.1,y1⟩ hκ hc).2 hy.2]
  have dy : 0<sqrt (1-y^2) := sqrt_pos.mpr (by nlinarith [hy.1])
  have le : sqrt (1-y^2) ≤ sqrt (1-x^2) := sqrt_le_sqrt (by nlinarith [mul_pos (sub_pos.mpr h) (add_pos hx.1 hy.1)])
  exact (div_le_div_of_nonneg_left hx.1.le dy le).trans_lt ((div_lt_div_iff_of_pos_right dy).2 h)
end JacobiConcrete
