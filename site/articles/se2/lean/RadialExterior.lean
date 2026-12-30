import SE2Conjugate.SeparatrixRegularity

noncomputable section
namespace SE2Inverse.Separatrix
open Real Set

/-- A finite witness below the asymptotic line, including the parallel ray. -/
theorem height_lt_asymptotic_line {V w : ℝ} (hw : 0 < w) (large : 2+w^2 ≤ V) :
    height V w hw < w*V := by
  let p := parameter V w hw
  have root := (graph_root_unique V hw).choose_spec.1
  change 0<p ∧ V^2/p^2+w^2/(sinh p)^2=1 at root
  have hp := root.1
  have sp := sinh_pos_iff.mpr hp
  have D := root.2
  field_simp [sp.ne',hp.ne'] at D
  have bound := (le_abs_self V).trans_lt (parameter_bounds V hw).1
  change V<p at bound
  have hs := self_lt_sinh_iff.mpr hp
  have cs : sinh p < cosh p := by
    rw [sinh_eq,cosh_eq];linarith [exp_pos (-p)]
  have l : (1+w^2)*p^2 < (1+w^2)*(sinh p)^2 :=
    mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hs) (by positivity)
  have f : (2+w^2)*(sinh p)^2 < 2*(p*cosh p)*sinh p := by
    have a := mul_lt_mul_of_pos_right (show 2+w^2<2*p by linarith) (sq_pos_of_pos sp)
    nlinarith only [a,mul_pos (mul_pos hp sp) (sub_pos.mpr cs)]
  have sq : (p*cosh p-sinh p)^2 < (V*sinh p)^2 := by
    nlinarith only [D,l,f,congrArg (fun z : ℝ => p^2*z) (cosh_sq_sub_sinh_sq p)]
  change w*(p*cosh p/sinh p-1)<w*V
  apply mul_lt_mul_of_pos_left _ hw
  apply sub_lt_iff_lt_add.mpr
  apply (div_lt_iff₀ sp).mpr
  nlinarith only [sq,show 0≤V*sinh p by exact mul_nonneg (by nlinarith [sq_nonneg w]) sp.le]

def radialGap (b w : ℝ) (hw : 0<w) (V : ℝ) := b*V-height V w hw

theorem exterior_gap_rate {b w V : ℝ} (hw : 0<w) (hb : w≤b) (hV : 0≤V) :
    0 < deriv (radialGap b w hw) V := by
  have A := (height_analytic V hw).differentiableAt.hasFDerivAt.comp_hasDerivAt V
    ((hasDerivAt_id' V).prodMk (hasDerivAt_const V w))
  have D : DifferentiableAt ℝ (fun x => height x w hw) V := by
    simpa [Function.comp_def,heightAt,rootAt,hw,height] using A.differentiableAt
  have G := (((hasDerivAt_id' V).const_mul b).sub D.hasDerivAt).deriv
  change 0 < deriv (fun x => b*x-height x w hw) V
  change deriv (fun x => b*x-height x w hw) V = _ at G
  rw [G];linarith [(height_slope_bound hV hw).2]

/-- The gap has exactly one positive crossing, also when the ray is parallel
to the asymptote. It is positive precisely beyond that crossing. -/
theorem exterior_radial_crossing {b w : ℝ} (hw : 0<w) (hb : w≤b) :
    ∃ c : ℝ, 0<c ∧ radialGap b w hw c=0 ∧ 0<deriv (radialGap b w hw) c ∧
      ∀ V : ℝ, 0≤V → (radialGap b w hw V=0 ↔ V=c) ∧
        (0<radialGap b w hw V ↔ c<V) := by
  let g := radialGap b w hw
  have C : Continuous g := continuous_iff_continuousAt.mpr fun V => by
    have A := (height_analytic V hw).continuousAt.comp (f:=fun x : ℝ => (x,w))
      (continuous_id.continuousAt.prodMk (continuousAt_const (y:=w)))
    change ContinuousAt (fun x : ℝ => b*x-height x w hw) V
    have H : ContinuousAt (fun x => height x w hw) V := by
      simpa [Function.comp_def,heightAt,rootAt,hw,height] using A
    fun_prop
  have mono : StrictMonoOn g (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici _) C.continuousOn
    (fun V hV => exterior_gap_rate hw hb (by simpa [interior_Ici] using (interior_subset hV : V ∈ Ici 0)))
  let p := parameter 0 w hw
  have hp : 0<p := (graph_root_unique 0 hw).choose_spec.1.1
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope sinh cosh hp
    continuous_sinh.continuousOn (fun x _ => hasDerivAt_sinh x)
  simp only [sinh_zero,sub_zero] at eq
  have hcos := cosh_strictMonoOn ht.1.le hp.le ht.2
  have hprof : 0<profile p := by
    apply sub_pos.mpr ((one_lt_div (sinh_pos_iff.mpr hp)).mpr ?_)
    linarith [(div_lt_iff₀ hp).mp (eq ▸ hcos : sinh p/p<cosh p)]
  have start : g 0<0 := by
    change b*0-w*profile p<0
    linarith [mul_pos hw hprof]
  let T := 2+w^2
  have pos : 0<T := by dsimp [T];positivity
  have finish : 0<g T := sub_pos.mpr ((height_lt_asymptotic_line hw le_rfl).trans_le
    (mul_le_mul_of_nonneg_right hb pos.le))
  obtain ⟨c,hc,zero⟩ := intermediate_value_Icc pos.le C.continuousOn
    (show (0:ℝ)∈Icc (g 0) (g T) from ⟨start.le,finish.le⟩)
  have hc0 : 0<c := lt_of_le_of_ne hc.1 (by rintro rfl;linarith)
  refine ⟨c,hc0,zero,exterior_gap_rate hw hb hc0.le,?_⟩
  intro V hV
  change (g V=0 ↔ V=c) ∧ (0<g V ↔ c<V)
  rw [←zero]
  exact ⟨mono.eq_iff_eq hV hc0.le,mono.lt_iff_lt hc0.le hV⟩

end SE2Inverse.Separatrix
