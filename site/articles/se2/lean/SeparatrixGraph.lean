import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic

noncomputable section
namespace SE2Inverse.Separatrix
open Real Set

def level (V w p : ℝ) := V^2/p^2+w^2/(sinh p)^2

theorem level_decreases (V : ℝ) {w : ℝ} (hw : 0<w) : StrictAntiOn (level V w) (Ioi 0) := by
  intro p hp q hq pq
  have P : 0<p := hp
  have S := sinh_pos_iff.mpr P
  have T := sinh_lt_sinh.mpr pq
  exact add_lt_add_of_le_of_lt
    (div_le_div_of_nonneg_left (sq_nonneg V) (sq_pos_of_pos P) (by nlinarith only [P,pq]))
    (div_lt_div_of_pos_left (sq_pos_of_pos hw) (sq_pos_of_pos S) (by nlinarith only [S,T]))

/-- An explicit finite bracket works also at V=0, where its lower endpoint is the root. -/
theorem graph_root_unique (V : ℝ) {w : ℝ} (hw : 0<w) :
    ∃! p : ℝ, 0<p ∧ level V w p=1 := by
  let a := arsinh w
  let b := sqrt (V^2+w^2)
  have ha : 0<a := arsinh_pos_iff.mpr hw
  have aw : a≤w := by simpa [a] using self_le_sinh_iff.mpr ha.le
  have wb : w≤b := (le_sqrt (by positivity) (by positivity)).mpr (by nlinarith [sq_nonneg V])
  have hb := hw.trans_le wb
  have sb := self_le_sinh_iff.mpr hb.le
  have start : 1≤level V w a := by
    unfold level a
    rw [sinh_arsinh,div_self (sq_pos_of_pos hw).ne']
    exact le_add_of_nonneg_left (by positivity)
  have finish : level V w b≤1 := by
    have comp : w^2/(sinh b)^2 ≤ w^2/b^2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hb) (by nlinarith only [sb,hb])
    unfold level
    calc _ ≤ V^2/b^2+w^2/b^2 := add_le_add le_rfl comp
         _ = 1 := by rw [←add_div,show b^2=V^2+w^2 from sq_sqrt (by positivity),div_self (by positivity)]
  have cont : ContinuousOn (level V w) (Icc a b) := by
    intro p hp
    have h := ha.trans_le hp.1
    unfold level
    fun_prop (disch := positivity)
  obtain ⟨p,hp,H⟩ := intermediate_value_Icc' (aw.trans wb) cont (show 1∈Icc _ _ from ⟨finish,start⟩)
  refine ⟨p,⟨ha.trans_le hp.1,H⟩,?_⟩
  intro q hq
  exact (level_decreases V hw).injOn hq.1 (ha.trans_le hp.1) (hq.2.trans H.symm)

def parameter (V : ℝ) (w : ℝ) (hw : 0<w) := Classical.choose (graph_root_unique V hw)
theorem parameter_even (V : ℝ) {w : ℝ} (hw : 0<w) :
    parameter (-V) w hw=parameter V w hw := by
  have a := (graph_root_unique (-V) hw).choose_spec
  have b := (graph_root_unique V hw).choose_spec
  have eq : level (-V) w (parameter (-V) w hw)=1 := a.1.2
  exact b.2 _ ⟨a.1.1,by simpa only [level,neg_sq] using eq⟩

def profile (p : ℝ) := p*cosh p/sinh p-1
def height (V w : ℝ) (hw : 0<w) := w*profile (parameter V w hw)

theorem height_even (V : ℝ) {w : ℝ} (hw : 0<w) : height (-V) w hw=height V w hw := by
  unfold height;rw [parameter_even]

theorem profile_rate {p : ℝ} (hp : 0<p) :
    let r := (sinh p*cosh p-p)/(sinh p)^2
    HasDerivAt profile r p ∧ 0<r ∧ r<1 := by
  intro r
  have sp := sinh_pos_iff.mpr hp
  have cs := cosh_sq_sub_sinh_sq p
  have der := ((((hasDerivAt_id' p).mul (hasDerivAt_cosh p)).div (hasDerivAt_sinh p) sp.ne').sub_const 1)
  refine ⟨der.congr_deriv ?_,div_pos ?_ (sq_pos_of_pos sp),?_⟩
  · dsimp [r];field_simp;linear_combination -p*cs
  · nlinarith only [self_lt_sinh_iff.mpr hp,mul_nonneg sp.le (sub_nonneg.mpr (one_le_cosh p))]
  · apply (div_lt_one (sq_pos_of_pos sp)).mpr
    have H := Real.add_one_lt_exp (show -2*p≠0 by linarith)
    rw [show -2*p= -p+-p by ring,exp_add] at H
    have diff : exp (-p)=cosh p-sinh p := by rw [Real.cosh_eq,Real.sinh_eq];ring
    rw [diff] at H
    nlinarith only [H,cs]

theorem height_strictMono {w : ℝ} (hw : 0<w) : StrictMonoOn (fun V => height V w hw) (Ici 0) := by
  have H : StrictMonoOn profile (Ioi 0) := strictMonoOn_of_deriv_pos (convex_Ioi (0:ℝ))
    (fun p hp => (profile_rate hp).1.continuousAt.continuousWithinAt)
    (fun p hp => by have h := profile_rate (interior_subset hp : p ∈ Ioi (0:ℝ));rw [h.1.deriv];exact h.2.1)
  intro x hx y hy xy
  have px := (graph_root_unique x hw).choose_spec.1
  have py := (graph_root_unique y hw).choose_spec.1
  let a := parameter x w hw
  let b := parameter y w hw
  change 0<a ∧ level x w a=1 at px
  change 0<b ∧ level y w b=1 at py
  have xx : x^2<y^2 := by nlinarith only [show 0≤x from hx,xy]
  have larger : 1<level y w a := by
    rw [←px.2];unfold level;exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_right xx (sq_pos_of_pos px.1)) le_rfl
  have lt : a<b := by
    by_contra! h
    have le := (level_decreases y hw).antitoneOn py.1 px.1 h
    linarith [py.2]
  exact mul_lt_mul_of_pos_left (H px.1 py.1 lt) hw

/-- The implicit parameter has a certified bracket for any V, including zero. -/
theorem parameter_bounds (V : ℝ) {w : ℝ} (hw : 0<w) :
    let p := parameter V w hw
    |V| < p ∧ arsinh w ≤ p ∧ p ≤ sqrt (V^2+w^2) := by
  intro p
  have H := (graph_root_unique V hw).choose_spec.1
  change 0<p ∧ V^2/p^2+w^2/(sinh p)^2=1 at H
  have S := sinh_pos_iff.mpr H.1
  have term := div_pos (sq_pos_of_pos hw) (sq_pos_of_pos S)
  have v := (div_lt_one (sq_pos_of_pos H.1)).mp (by linarith only [H.2,term] : V^2/p^2<1)
  have w0 := (div_le_one (sq_pos_of_pos S)).mp (by linarith only [H.2,div_nonneg (sq_nonneg V) (sq_nonneg p)] : w^2/(sinh p)^2≤1)
  have sw : w≤sinh p := by nlinarith only [hw,S,w0]
  have comp : w^2/(sinh p)^2≤w^2/p^2 :=
    div_le_div_of_nonneg_left (sq_nonneg w) (sq_pos_of_pos H.1) (by nlinarith only [self_le_sinh_iff.mpr H.1.le,H.1])
  have total : 1≤(V^2+w^2)/p^2 := by rw [add_div];linarith only [H.2,comp]
  refine ⟨?_,sinh_le_sinh.mp (by simpa only [sinh_arsinh] using sw : sinh (arsinh w) ≤ sinh p),?_⟩
  · nlinarith only [sq_abs V,H.1,abs_nonneg V,v]
  · apply (le_sqrt H.1.le (by positivity)).mpr
    exact (one_le_div (sq_pos_of_pos H.1)).mp total

end SE2Inverse.Separatrix
