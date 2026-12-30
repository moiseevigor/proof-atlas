import SE2Conjugate.LandenIntegral
import SE2Conjugate.FixedCellExponent

noncomputable section
namespace SE2Inverse.Boundary
open Real Set Filter JacobiConcrete JacobiConcrete.Seam
open scoped Topology

private def regularK (k : ℝ) := K k+log (1-k^2)/2

private theorem regularK_limit :
    Tendsto regularK (𝓝[<] (1:ℝ)) (𝓝 (driftEndpoint/4+1)) := by
  let l := 𝓝[<] (1:ℝ)
  have idlim : Tendsto (fun k : ℝ => k) l (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have sq : Tendsto (fun k : ℝ => k^2) l (𝓝 1) := by simpa using idlim.pow 2
  have dom : ∀ᶠ k : ℝ in l, k∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have square {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) : k^2∈Ioo (0:ℝ) 1 :=
    ⟨sq_pos_of_pos hk.1,by nlinarith [mul_pos (sub_pos.mpr hk.2) (show 0<1+k by linarith [hk.1])]⟩
  have side : Tendsto (fun k : ℝ => k^2) l (𝓝[<] (1:ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨sq,dom.mono fun k h => (square h).2⟩
  have Elim : Tendsto (fun k => Floquet.E k-1) l (𝓝 0) := by
    apply squeeze_zero' _ _ (by simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub sq).sqrt : Tendsto (fun k : ℝ => sqrt (1-k^2)) l (𝓝 0))
    · filter_upwards [dom] with k hk
      simpa [sqrt_sq hk.1.le] using (second_integral_error (square hk)).1
    · filter_upwards [dom] with k hk
      simpa [sqrt_sq hk.1.le] using (second_integral_error (square hk)).2
  have lim := ((drift_endpoint_limit.comp side).div_const 4).add (Elim.add (tendsto_const_nhds (x:=(1:ℝ))))
  simp only [zero_add] at lim
  apply lim.congr'
  filter_upwards [dom] with k hk
  dsimp [regularK,Function.comp_def,driftRemainder,cellDrift,Floquet.length]
  rw [sqrt_sq hk.1.le];ring

/-- Ascending Landen duplication determines the previously unevaluated
endpoint constant from its own finite limit. -/
theorem drift_endpoint_exact : driftEndpoint=8*log 2-4 := by
  let l := 𝓝[<] (1:ℝ)
  let F := driftEndpoint/4+1
  have dom : ∀ᶠ k : ℝ in l, k∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have idlim : Tendsto (fun k : ℝ => k) l (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have cp : ContinuousAt landenModulus 1 := by unfold landenModulus;fun_prop (disch := norm_num)
  have land : Tendsto landenModulus l (𝓝[<] (1:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by have h : landenModulus 1=1 := by norm_num [landenModulus]
              exact h ▸ cp.tendsto.comp idlim,dom.mono fun k hk => (landen_modulus_data hk).1.2⟩
  have tiny : Tendsto (fun k : ℝ => (1-k)*log (1-k^2)) l (𝓝 0) := by
    have root := ((tendsto_const_nhds (x:=(1:ℝ))).sub (idlim.pow 2)).sqrt
    apply squeeze_zero_norm' _ (by simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul root : Tendsto (fun k : ℝ => 2*sqrt (1-k^2)) l (𝓝 0))
    filter_upwards [dom] with k hk
    let d := 1-k^2
    have dr : d ∈ Ioc (0:ℝ) 1 := ⟨by dsimp [d];nlinarith [mul_pos (sub_pos.mpr hk.2) (show 0<1+k by linarith [hk.1])],by dsimp [d];nlinarith [sq_nonneg k]⟩
    have e := Trial.fixed_cell_log_envelope dr
    have sq := sq_sqrt dr.1.le
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (sub_pos.mpr hk.2)]
    change (1-k)*|log d| ≤ 2*sqrt d
    calc
      _ ≤ d*|log d| := mul_le_mul_of_nonneg_right (by dsimp [d];nlinarith [mul_pos hk.1 (sub_pos.mpr hk.2)]) (abs_nonneg _)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left e (sqrt_nonneg d),congrArg (fun z => z*|log d|) sq]
  have loglim := Real.continuousAt_log (x:=(2:ℝ)) (by norm_num)
  have two : Tendsto (fun k : ℝ => 1+k) l (𝓝 2) := by simpa only [one_add_one_eq_two] using (tendsto_const_nhds (x:=(1:ℝ))).add idlim
  have lim := ((two.mul regularK_limit).add (tiny.div_const 2)).sub ((tendsto_const_nhds (x:=(2:ℝ))).mul (loglim.tendsto.comp two))
  have eq : ∀ᶠ k : ℝ in l, (1+k)*regularK k+((1-k)*log (1-k^2))/2-2*log (1+k)=regularK (landenModulus k) := by
    filter_upwards [dom] with k hk
    have d : 0<1-k^2 := by nlinarith [mul_pos (sub_pos.mpr hk.2) (show 0<1+k by linarith [hk.1])]
    unfold regularK
    rw [landen_complete_first hk,(landen_modulus_data hk).2,log_div (pow_ne_zero _ d.ne') (pow_ne_zero _ (by linarith [hk.1])),log_pow,log_pow]
    ring
  have unique := tendsto_nhds_unique (lim.congr' eq) (regularK_limit.comp land)
  linarith

theorem fixed_cell_prefactor_value : exp (driftEndpoint/2)/2=8*exp (-2) := by
  rw [drift_endpoint_exact,show (8*log 2-4)/2=4*log 2+(-2) by ring,exp_add,
    show (4:ℝ)*log 2=log ((2:ℝ)^4) by rw [log_pow];norm_num,exp_log (by norm_num)]
  ring
end SE2Inverse.Boundary
