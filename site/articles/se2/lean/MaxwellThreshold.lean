import SE2Conjugate.MaxwellBranch

noncomputable section
namespace JacobiConcrete
open Set Real Filter Topology

def maxwellWeight (n : ℕ) (k : ℝ) := k^2*(sin (maxwellAmplitude n k))^2

theorem maxwell_weight_formula (n : ℕ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    maxwellWeight n k=k^2/(1+(1-k^2)/(maxwellBranchScale n k)^2) := by
  let A := maxwellAmplitude n k
  let s := sin A
  let c := cos A
  let m := k^2
  let l := maxwellBranchScale n k
  have delta : 0<1-m := by dsimp [m]; nlinarith [hk.1,hk.2]
  have lp : 0<l := (maxwell_branch_positive n hk).2
  have prod : l*c= -sqrt (1-m)*s := by
    have hc : c≠0 := by
      intro eq
      have zero : l=0 := by change -sqrt (1-m)*(s/c)=0; rw [eq,div_zero,mul_zero]
      exact lp.ne' zero
    change -sqrt (1-m)*(s/c)*c=_
    field_simp [hc]
  have eq := congrArg (fun x : ℝ => x^2) prod
  change (l*c)^2=(-sqrt (1-m)*s)^2 at eq
  rw [mul_pow,mul_pow,neg_sq,sq_sqrt delta.le] at eq
  have circ : s^2+c^2=1 := sin_sq_add_cos_sq A
  have hD : 0<1+(1-m)/l^2 := by positivity
  change m*s^2=m/(1+(1-m)/l^2)
  apply (eq_div_iff hD.ne').2
  field_simp [lp.ne']
  linear_combination m*l^2*circ - m*eq

theorem maxwell_weight_strictMono (n : ℕ) : StrictMonoOn (maxwellWeight n) (Ioo (0:ℝ) 1) := by
  intro a ha b hb ab
  rw [maxwell_weight_formula n ha,maxwell_weight_formula n hb]
  have ma := (sq_lt_sq₀ ha.1.le hb.1.le).mpr ab
  have la := (maxwell_branch_positive n ha).2
  have lb := (maxwell_branch_positive n hb).2
  have ll := (sq_lt_sq₀ la.le lb.le).mpr (maxwell_scale_strictMono n ha hb ab)
  have da : 0<1-a^2 := by nlinarith [ha.1,ha.2]
  have db : 0<1-b^2 := by nlinarith [hb.1,hb.2]
  have dec : (1-b^2)/(maxwellBranchScale n b)^2 ≤ (1-a^2)/(maxwellBranchScale n a)^2 := by
    gcongr <;> first | positivity | linarith
  apply lt_of_lt_of_le (div_lt_div_of_pos_right ma (by positivity)) 
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

theorem maxwell_weight_threshold (n : ℕ) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    ∃! k, k∈Ioo (0:ℝ) 1 ∧ maxwellWeight n k=u := by
  let f := maxwellBranchScale n
  have cont : ContinuousOn (maxwellWeight n) (Ioo (0:ℝ) 1) := by
    intro k hk
    have A := (maxwell_amplitude_derivative n hk).continuousAt
    exact ((continuousAt_id.pow 2).mul ((continuous_sin.continuousAt.comp A).pow 2)).continuousWithinAt
  have left : Tendsto (maxwellWeight n) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun k : ℝ => k^2) (𝓝[>] 0) (𝓝 0) := by
      simpa [Pi.pow_def, Function.comp_def] using (continuousAt_id (x := (0:ℝ))).pow 2 |>.continuousWithinAt (s:=Ioi 0) |>.tendsto
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · exact Eventually.of_forall (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · exact Eventually.of_forall (fun k => mul_le_of_le_one_right (sq_nonneg k) (by nlinarith [sin_sq_add_cos_sq (maxwellAmplitude n k),sq_nonneg (cos (maxwellAmplitude n k))]))
  have right : Tendsto (maxwellWeight n) (𝓝[<] 1) (𝓝 1) := by
    have base : (1/2:ℝ)∈Ioo (0:ℝ) 1 := by constructor <;> norm_num
    have lp : 0<f (1/2) := (maxwell_branch_positive n base).2
    have k2 : Tendsto (fun x : ℝ => x^2) (𝓝[<] 1) (𝓝 1) := by
      simpa [Pi.pow_def, Function.comp_def] using ((continuousAt_id (x := (1:ℝ))).pow 2).continuousWithinAt (s:=Iio 1) |>.tendsto
    have lim : Tendsto (fun k : ℝ => (1-k^2)/(f k)^2) (𝓝[<] 1) (𝓝 0) := by
      have up := (tendsto_const_nhds (x := (1:ℝ))).sub k2 |>.div_const (f (1/2)^2)
      have up0 : Tendsto (fun k : ℝ => (1-k^2)/(f (1/2))^2) (𝓝[<] 1) (𝓝 0) := by simpa only [sub_self,zero_div] using up
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up0
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with k hk
        exact div_nonneg (by nlinarith [hk.1,hk.2]) (sq_nonneg _)
      · filter_upwards [Ioo_mem_nhdsLT base.2] with k hk
        have hI : k∈Ioo (0:ℝ) 1 := ⟨base.1.trans hk.1,hk.2⟩
        have inc : f (1/2)<f k := maxwell_scale_strictMono n base hI hk.1
        exact div_le_div_of_nonneg_left (by nlinarith [hI.1,hI.2]) (sq_pos_of_pos lp) (by nlinarith [mul_pos (sub_pos.mpr inc) (by linarith : 0<f k+f (1/2))])
    have rat := k2.div (tendsto_const_nhds (x := (1:ℝ)) |>.add lim) (by norm_num)
    apply (show Tendsto (fun x : ℝ => x^2/(1+(1-x^2)/(f x)^2)) (𝓝[<] 1) (𝓝 1) by simpa [Pi.div_def,Pi.add_def,Pi.sub_def] using rat).congr'
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with k hk using (maxwell_weight_formula n hk).symm
  have onto := isPreconnected_Ioo.intermediate_value_Ioo
    (le_principal_iff.mpr (Ioo_mem_nhdsGT zero_lt_one)) (le_principal_iff.mpr (Ioo_mem_nhdsLT zero_lt_one)) cont left right
  obtain ⟨k,hk,eq⟩ := onto hu
  exact ⟨k,⟨hk,eq⟩,fun x hx => (maxwell_weight_strictMono n).injOn hx.1 hk (hx.2.trans eq.symm)⟩

end JacobiConcrete
