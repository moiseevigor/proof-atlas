import SE2Conjugate.AngularThresholdAttained
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter Topology SE2Inverse.PairOrder

def angularThreshold (n : ℕ) (w : ℝ) :=
  sInf ((fun p : ℝ × ℝ => angularSlope n (sqrt p.1) p.2 w) '' angularDomain w)

theorem angular_threshold_least {n : ℕ} (hn : 0<n) {w : ℝ} (hw : 0<w) :
    (∃ x ∈ angularDomain w, angularSlope n (sqrt x.1) x.2 w=angularThreshold n w) ∧
    angularThreshold n w<w ∧ ∀ x ∈ angularDomain w, angularThreshold n w≤angularSlope n (sqrt x.1) x.2 w := by
  obtain ⟨x,hx,below,least⟩ := angular_threshold_attained hn hw
  let f := fun y : ℝ × ℝ => angularSlope n (sqrt y.1) y.2 w
  have H : IsLeast (f '' angularDomain w) (f x) := ⟨⟨x,hx,rfl⟩,by rintro _ ⟨y,hy,rfl⟩;exact least hy⟩
  have eqn : angularThreshold n w=f x := H.csInf_eq
  exact ⟨⟨x,hx,eqn.symm⟩,eqn ▸ below,fun y hy => eqn ▸ least hy⟩

theorem angular_threshold_strict_order {w : ℝ} (hw : 0<w) {i j : ℕ} (hi : 0 < i) (ij : i < j) :
    angularThreshold i w<angularThreshold j w :=
  angular_minimum_order hw ij (angular_threshold_least hi hw).2.2 (angular_threshold_least (hi.trans ij) hw).1

theorem angular_threshold_deficit {n : ℕ} (hn : 0<n) {w : ℝ} (hw : 0<w) :
    let Q := arcDrift (sqrt (w^2/(1+w^2))) (π/2)
    0<w-angularThreshold n w ∧ w-angularThreshold n w<w/(1+2*(n:ℝ)*Q) := by
  intro Q
  obtain ⟨⟨p,hp,eqn⟩,below,_⟩ := angular_threshold_least hn hw
  let h := w^2/(1+w^2)
  have f : h<p.1 := hp.1
  have hp0 : 0<h := div_pos (sq_pos_of_pos hw) (by positivity)
  have hl := f.trans (show p.1<1 from hp.2.1)
  have hk : sqrt h∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr hp0,by simpa using sqrt_lt_sqrt hp0.le hl⟩
  have gap : 0<Q := sub_pos.mpr (by simpa only [full_K,full_E,K] using (full _ hk.1 hk.2).E_lt_K)
  have ord := arc_drift_modulus_mono (A:=π/2) hk (angular_domain_bounds hw hp).1 (sqrt_le_sqrt f.le) (by positivity)
  obtain ⟨lo,up⟩ := angular_sublevel_drift hn hw below hp eqn.le
  have strong : 2*(n:ℝ)*Q<angularThreshold n w/(w-angularThreshold n w) :=
    (mul_le_mul_of_nonneg_left ord (by positivity)).trans_lt (lo.trans_lt up)
  have H := (lt_div_iff₀ (sub_pos.mpr below)).mp strong
  exact ⟨sub_pos.mpr below,(lt_div_iff₀ (show 0<1+2*(n:ℝ)*Q by positivity)).mpr (by linarith only [H])⟩

theorem angular_threshold_limit {w : ℝ} (hw : 0<w) : Tendsto (fun n => angularThreshold n w) atTop (𝓝 w) := by
  let h := w^2/(1+w^2)
  have hp : 0<h := div_pos (sq_pos_of_pos hw) (by positivity)
  have hl : h<1 := (div_lt_one (by positivity : 0<1+w^2)).mpr (by linarith)
  have hk : sqrt h∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr hp,by simpa using sqrt_lt_sqrt hp.le hl⟩
  let Q := arcDrift (sqrt h) (π/2)
  have gp : 0<Q := sub_pos.mpr (by simpa only [full_K,full_E,K] using (full _ hk.1 hk.2).E_lt_K)
  have den : Tendsto (fun n : ℕ => 1+2*(n:ℝ)*Q) atTop atTop := by
    simpa only [mul_assoc,mul_left_comm,mul_comm,add_comm] using
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (mul_pos (by norm_num : (0:ℝ)<2) gp)).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  have cap : Tendsto (fun n : ℕ => w/(1+2*(n:ℝ)*Q)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop den
  have H : Tendsto (fun n => w-angularThreshold n w) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cap
    · filter_upwards [eventually_gt_atTop 0] with n hn using (angular_threshold_deficit hn hw).1.le
    · filter_upwards [eventually_gt_atTop 0] with n hn using (angular_threshold_deficit hn hw).2.le
  simpa using (tendsto_const_nhds (x:=w)).sub H
end JacobiConcrete.HalfTurn
