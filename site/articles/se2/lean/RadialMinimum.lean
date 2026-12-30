import SE2Conjugate.RadialExterior
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace SE2Inverse.Separatrix
open Real Set

def raySlope (w : ℝ) (hw : 0<w) (V : ℝ) := height V w hw / V

private theorem height_cont (w : ℝ) (hw : 0<w) : Continuous (fun V => height V w hw) := by
  apply continuous_iff_continuousAt.mpr
  intro V
  have C := (height_analytic V hw).continuousAt.comp (f:=fun x : ℝ => (x,w))
    (continuous_id.continuousAt.prodMk continuousAt_const)
  simpa [Function.comp_def,heightAt,rootAt,hw,height] using C

private theorem height_zero_pos {w : ℝ} (hw : 0<w) : 0<height 0 w hw := by
  let p := parameter 0 w hw
  have hp : 0<p := (graph_root_unique 0 hw).choose_spec.1.1
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope sinh cosh hp
    continuous_sinh.continuousOn (fun x _ => hasDerivAt_sinh x)
  simp only [sinh_zero,sub_zero] at eq
  have lt := cosh_strictMonoOn ht.1.le hp.le ht.2
  apply mul_pos hw (sub_pos.mpr ((one_lt_div (sinh_pos_iff.mpr hp)).mpr ?_))
  linarith [(div_lt_iff₀ hp).mp (eq ▸ lt : sinh p/p<cosh p)]

/-- A global lower line complements the finite upper witness. -/
theorem ray_height_lower_line {w V : ℝ} (hw : 0<w) :
    w*(V-1)<height V w hw := by
  let p := parameter V w hw
  have hp : 0<p := (graph_root_unique V hw).choose_spec.1.1
  have sp := sinh_pos_iff.mpr hp
  have vp := (le_abs_self V).trans_lt (parameter_bounds V hw).1
  change V<p at vp
  apply mul_lt_mul_of_pos_left _ hw
  apply sub_lt_sub_right _ 1
  apply (lt_div_iff₀ sp).mpr
  exact (mul_lt_mul_of_pos_right vp sp).trans (mul_lt_mul_of_pos_left (sinh_lt_cosh p) hp)

/-- All points below a fixed slope strictly between zero and w lie in this finite interval. -/
theorem ray_slope_trap {w a V : ℝ} (hw : 0<w) (ha : 0<a) (haw : a<w)
    (hv : 0<V) (h : raySlope w hw V ≤ a) :
    V ∈ Icc (height 0 w hw / a) (w/(w-a)) := by
  have upper := (div_le_iff₀ hv).mp h
  have lower := ray_height_lower_line (V:=V) hw
  have mono := (height_strictMono hw).monotoneOn (a:=0) (b:=V) (le_refl (0:ℝ)) hv.le hv.le
  exact ⟨(div_le_iff₀ ha).mpr (by linarith),(le_div_iff₀ (sub_pos.mpr haw)).mpr (by linarith)⟩

theorem ray_slope_minimum {w : ℝ} (hw : 0<w) :
    ∃ c : ℝ, 0<c ∧ 0<raySlope w hw c ∧ raySlope w hw c<w ∧
      IsMinOn (raySlope w hw) (Ioi 0) c ∧ deriv (raySlope w hw) c=0 := by
  let T := 2+w^2
  have hT : 0<T := by dsimp [T];positivity
  let a := raySlope w hw T
  have H := height_zero_pos hw
  have above := height_strictMono hw (show (0:ℝ) ∈ Ici 0 from le_refl (0:ℝ)) hT.le hT
  have ha : 0<a := div_pos (H.trans above) hT
  have haw : a<w := (div_lt_iff₀ hT).mpr (height_lt_asymptotic_line hw le_rfl)
  let l := height 0 w hw/a
  let r := w/(w-a)
  have hl : 0<l := div_pos H ha
  have Tmem : T ∈ Icc l r := ray_slope_trap hw ha haw hT le_rfl
  have C : ContinuousOn (raySlope w hw) (Icc l r) :=
    (height_cont w hw).continuousOn.div continuous_id.continuousOn (fun x hx => (hl.trans_le hx.1).ne')
  obtain ⟨c,hc,minimal⟩ := isCompact_Icc.exists_isMinOn ⟨T,Tmem⟩ C
  have ca := minimal Tmem
  have hc0 := hl.trans_le hc.1
  have globalMin : IsMinOn (raySlope w hw) (Ioi 0) c := by
    intro x hx
    by_cases h : raySlope w hw x≤a
    · exact minimal (ray_slope_trap hw ha haw hx h)
    · exact ca.trans (le_of_not_ge h)
  exact ⟨c,hc0,div_pos (H.trans (height_strictMono hw (show (0:ℝ) ∈ Ici 0 from le_refl (0:ℝ))
    hc0.le hc0)) hc0,ca.trans_lt haw,globalMin,(globalMin.isLocalMin (Ioi_mem_nhds hc0)).deriv_eq_zero⟩

/-- The minimum value is the exact threshold for any positive radial gap.
Below it there are no boundary intersections either. -/
theorem ray_threshold {w : ℝ} (hw : 0<w) :
    ∃ c : ℝ, 0<c ∧ 0<raySlope w hw c ∧ raySlope w hw c<w ∧
      (∀ b : ℝ, (∃ V : ℝ, 0<V ∧ 0<radialGap b w hw V) ↔ raySlope w hw c<b) ∧
      (∀ b : ℝ, b<raySlope w hw c → ∀ V : ℝ, 0<V → radialGap b w hw V<0) ∧
      radialGap (raySlope w hw c) w hw c=0 := by
  obtain ⟨c,hc,pos,upper,mn,_⟩ := ray_slope_minimum hw
  refine ⟨c,hc,pos,upper,?_,?_,?_⟩
  · intro b
    constructor
    · rintro ⟨V,hV,g⟩
      exact (mn (show V∈Ioi 0 from hV)).trans_lt ((div_lt_iff₀ hV).mpr (sub_pos.mp g))
    · intro h
      exact ⟨c,hc,sub_pos.mpr ((div_lt_iff₀ hc).mp h)⟩
  · intro b hb V hv
    exact sub_neg.mpr ((lt_div_iff₀ hv).mp (hb.trans_le (mn (show V∈Ioi 0 from hv))))
  · unfold radialGap raySlope
    rw [div_mul_cancel₀ _ hc.ne',sub_self]

/-- Every intermediate slope meets the boundary on both sides of any minimizer. -/
theorem ray_two_intersections {w c b : ℝ} (hw : 0<w) (hc : 0<c)
    (pos : 0<raySlope w hw c) (hb : raySlope w hw c<b) (hbw : b<w) :
    ∃ L R : ℝ, 0<L ∧ L<c ∧ c<R ∧ radialGap b w hw L=0 ∧ radialGap b w hw R=0 := by
  let g := radialGap b w hw
  have C : Continuous g := (continuous_const.mul continuous_id).sub (height_cont w hw)
  have gc : 0<g c := sub_pos.mpr ((div_lt_iff₀ hc).mp hb)
  have g0 : g 0<0 := by simpa [g,radialGap] using (height_zero_pos hw)
  let T := max c (w/(w-b))+1
  have cT : c<T := by dsimp [T];linarith [le_max_left c (w/(w-b))]
  have beyond : w/(w-b)<T := by dsimp [T];linarith [le_max_right c (w/(w-b))]
  have gt : g T<0 := by
    by_contra! h
    have low : raySlope w hw T ≤ b := (div_le_iff₀ (hc.trans cT)).mpr (sub_nonneg.mp h)
    exact (not_le.mpr beyond) (ray_slope_trap hw (pos.trans hb) hbw (hc.trans cT) low).2
  obtain ⟨L,hL,zL⟩ := intermediate_value_Icc hc.le C.continuousOn ⟨g0.le,gc.le⟩
  obtain ⟨R,hR,zR⟩ := intermediate_value_Icc' cT.le C.continuousOn ⟨gt.le,gc.le⟩
  exact ⟨L,R,lt_of_le_of_ne hL.1 (by rintro rfl;linarith),
    lt_of_le_of_ne hL.2 (by rintro rfl;linarith),lt_of_le_of_ne hR.1 (by rintro rfl;linarith),zL,zR⟩

/-- A minimizing ray touches the actual separatrix graph at a unique separatrix
source. The radial gap itself has derivative zero at the contact. -/
theorem ray_threshold_contact {W : ℝ} (hW : W≠0) :
    ∃ c b : ℝ, 0<c ∧ 0<b ∧ b < |W| ∧
      IsMaxOn (radialGap b |W| (abs_pos.mpr hW)) (Ioi 0) c ∧
      radialGap b |W| (abs_pos.mpr hW) c=0 ∧
      deriv (radialGap b |W| (abs_pos.mpr hW)) c=0 ∧
      ∀ U V : ℝ, |U|=b*c → |V|=c → ∃! x : Source, x.reaches U V W := by
  let hw := abs_pos.mpr hW
  obtain ⟨c,hc,pos,upper,mn,_⟩ := ray_slope_minimum hw
  let b := raySlope |W| hw c
  have eq : b*c=height c |W| hw := div_mul_cancel₀ _ hc.ne'
  have zero : radialGap b |W| hw c=0 := sub_eq_zero.mpr eq
  have mx : IsMaxOn (radialGap b |W| hw) (Ioi 0) c := by
    intro V hV
    change radialGap b |W| hw V ≤ radialGap b |W| hw c
    rw [zero]
    exact sub_nonpos.mpr ((le_div_iff₀ hV).mp (mn hV))
  refine ⟨c,b,hc,pos,upper,mx,zero,(mx.isLocalMax (Ioi_mem_nhds hc)).deriv_eq_zero,?_⟩
  intro U V hU hV
  apply graph_source_unique hW
  rw [hU,eq,←hV]
  rcases le_or_gt 0 V with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h,height_even]

end SE2Inverse.Separatrix
