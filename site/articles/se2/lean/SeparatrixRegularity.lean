import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Prod
import SE2Conjugate.SeparatrixSource
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
namespace SE2Inverse.Separatrix
open Real Set Filter Topology ContDiff

def rootAt (z : ℝ × ℝ) := if h : 0<z.2 then parameter z.1 z.2 h else 0
def heightAt (z : ℝ × ℝ) := z.2*profile (rootAt z)

private theorem partial_time (V w : ℝ) {p : ℝ} (hp : 0<p) :
    HasDerivAt (level V w) (-2*(V^2/p^3+w^2*cosh p/(sinh p)^3)) p := by
  have sp := sinh_pos_iff.mpr hp
  apply (((hasDerivAt_const p (V^2)).div ((hasDerivAt_id' p).pow 2) (pow_ne_zero 2 hp.ne')).add
    ((hasDerivAt_const p (w^2)).div ((hasDerivAt_sinh p).pow 2) (pow_ne_zero 2 sp.ne'))).congr_deriv
  simp only [Pi.pow_apply]
  field_simp;ring

theorem root_analytic (V : ℝ) {w : ℝ} (hw : 0<w) : AnalyticAt ℝ rootAt (V,w) := by
  let p := parameter V w hw
  have root := (graph_root_unique V hw).choose_spec
  have hp : 0<p := root.1.1
  have hs := sinh_pos_iff.mpr hp
  let G := fun z : (ℝ×ℝ)×ℝ => level z.1.1 z.1.2 z.2
  have smooth : ContDiffAt ℝ ω G ((V,w),p) := by unfold G level;fun_prop (disch := positivity)
  have D := smooth.hasStrictFDerivAt (by decide)
  have P := D.hasFDerivAt.comp_hasDerivAt p (HasDerivAt.prodMk (hasDerivAt_const p (V,w)) (hasDerivAt_id' p))
  let L := fderiv ℝ G ((V,w),p)
  have col : L (0,1)= -2*(V^2/p^3+w^2*cosh p/(sinh p)^3) := P.unique (partial_time V w hp)
  have ne : L (0,1)≠0 := by rw [col]; have hc := cosh_pos p; positivity
  have inv : (L.comp (ContinuousLinearMap.inr ℝ (ℝ×ℝ) ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L (0,1)) ne),?_⟩
    ext; change 1*L (0,1)=L (0,1);rw [one_mul]
  let g := smooth.implicitFunction (by decide) inv
  have atp : g (V,w)=p := smooth.implicitFunction_apply_self _ inv
  have regular : ContDiffAt ℝ ω g (V,w) := smooth.contDiffAt_implicitFunction _ inv
  have gpos : ∀ᶠ z in 𝓝 (V,w), 0<g z := (continuousAt_const (y := (0:ℝ))).eventually_lt regular.continuousAt (atp ▸ hp)
  have wpos : ∀ᶠ z : ℝ×ℝ in 𝓝 (V,w), 0<z.2 := (continuousAt_const (y := (0:ℝ))).eventually_lt continuous_snd.continuousAt hw
  have same : rootAt =ᶠ[𝓝 (V,w)] g := by
    filter_upwards [gpos,wpos,smooth.eventually_apply_implicitFunction (by decide) inv] with z gz wz ez
    change level z.1 z.2 (g z)=level V w p at ez
    rw [rootAt,dif_pos wz]
    exact ((graph_root_unique z.1 wz).choose_spec.2 _ ⟨gz,ez.trans root.1.2⟩).symm
  exact regular.analyticAt.congr same.symm

theorem height_analytic (V : ℝ) {w : ℝ} (hw : 0<w) : AnalyticAt ℝ heightAt (V,w) := by
  have h := (root_analytic V hw).contDiffAt (n:=ω)
  have hp : 0<rootAt (V,w) := by simp only [rootAt,dif_pos hw];exact (graph_root_unique V hw).choose_spec.1.1
  have sp := sinh_pos_iff.mpr hp
  apply ContDiffAt.analyticAt
  unfold heightAt profile
  fun_prop (disch := first | exact sp.ne' | positivity)

theorem height_slope_bound {V w : ℝ} (hV : 0≤V) (hw : 0<w) :
    0≤deriv (fun v => height v w hw) V ∧ deriv (fun v => height v w hw) V<w := by
  let f := fun v => parameter v w hw
  let p := f V
  have root (v : ℝ) : level v w (f v)=1 := (graph_root_unique v hw).choose_spec.1.2
  have hp : 0<p := (graph_root_unique V hw).choose_spec.1.1
  have sp := sinh_pos_iff.mpr hp
  have J := (root_analytic V hw).differentiableAt.hasFDerivAt.comp_hasDerivAt V
    ((hasDerivAt_id' V).prodMk (hasDerivAt_const V w))
  have D : DifferentiableAt ℝ f V := by
    simpa [f,Function.comp_def,rootAt,hw] using J.differentiableAt
  let d := deriv f V
  have F : HasDerivAt f d V := D.hasDerivAt
  have sh : HasDerivAt (fun v => sinh (f v)) (cosh p*d) V := (hasDerivAt_sinh (f V)).comp V F
  have implicit := ((((hasDerivAt_id' V).pow 2).div (F.pow 2) (sq_pos_of_pos hp).ne').add
    ((hasDerivAt_const V (w^2)).div (sh.pow 2) (sq_pos_of_pos sp).ne'))
  have const : (fun v : ℝ => level v w (f v))=fun _ => 1 := funext root
  have dz := implicit.unique (show HasDerivAt (fun v => level v w (f v)) 0 V by rw [const];exact hasDerivAt_const _ _)
  let a := w^2/(sinh p)^2
  have A : 0<a := div_pos (sq_pos_of_pos hw) (sq_pos_of_pos sp)
  have eq : V^2/p^2+a=1 := root V
  have Ppos : 0<profile p := by
    have t (z : ℝ) := (((hasDerivAt_id' z).mul (hasDerivAt_cosh z)).sub (hasDerivAt_sinh z)).congr_deriv
      (show _=z*sinh z by ring)
    have mono := strictMonoOn_of_deriv_pos (convex_Ici (0:ℝ))
      (fun z _ => (t z).continuousAt.continuousWithinAt) (fun z hz => by
        have h : 0<z := by simpa only [interior_Ici,mem_Ioi] using hz
        rw [(t z).deriv];exact mul_pos h (sinh_pos_iff.mpr h))
    have v := mono (show (0:ℝ)∈Ici 0 from le_refl (0:ℝ)) hp.le hp
    apply sub_pos.mpr ((one_lt_div sp).mpr ?_)
    simpa using v
  have ident : d*(1+a*profile p)=V/p := by
    change (2*V^(2-1)*1*(p^2)-V^2*(2*p^(2-1)*d))/(p^2)^2+
      (0*(sinh p)^2-w^2*(2*(sinh p)^(2-1)*(cosh p*d)))/((sinh p)^2)^2=0 at dz
    rw [←eq];dsimp [a,profile]
    field_simp [sp.ne',hp.ne'] at dz ⊢
    apply mul_left_cancel₀ (show 2*p*sinh p≠0 by positivity)
    linear_combination -dz
  have vlt : V/p<1 := (div_lt_one hp).mpr ((le_abs_self V).trans_lt (parameter_bounds V hw).1)
  have coef := mul_pos A Ppos
  have dne : 0≤d := nonneg_of_mul_nonneg_left (ident ▸ div_nonneg hV hp.le) (by linarith : 0<1+a*profile p)
  have dlt : d<1 := by nlinarith only [ident,vlt,mul_nonneg dne coef.le]
  have H := (profile_rate hp).1.comp V F
  have answer : HasDerivAt (fun v => height v w hw) _ V := H.const_mul w
  rw [answer.deriv]
  have H0 := (profile_rate hp).2.1
  have H1 := (profile_rate hp).2.2
  have prod : (sinh p*cosh p-p)/(sinh p)^2*d<1 := by nlinarith only [H1,mul_nonneg H0.le (sub_nonneg.mpr dlt.le)]
  exact ⟨mul_nonneg hw.le (mul_nonneg H0.le dne),by nlinarith only [mul_pos hw (sub_pos.mpr prod)]⟩
theorem height_horizontal {w : ℝ} (hw : 0<w) :
    HasDerivAt (fun v => height v w hw) 0 0 := by
  let f := fun v => height v w hw
  have analytic := (height_analytic 0 hw).differentiableAt.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 w))
  have D : DifferentiableAt ℝ f 0 := by
    simpa [f, Function.comp_def, heightAt, rootAt, hw, height] using analytic.differentiableAt
  have even : (fun v => f (-v)) = f := funext (fun v => height_even v hw)
  have slope := deriv_comp_neg f 0
  rw [even, neg_zero] at slope
  have h : deriv f 0 = 0 := by linarith
  simpa only [h] using D.hasDerivAt

end SE2Inverse.Separatrix
