import SE2Conjugate.SeparatrixRegularity
import Mathlib.Analysis.SpecialFunctions.Artanh
noncomputable section
namespace SE2Inverse.Separatrix
open Real Set

/-- At the comparison point the separatrix parameter is exactly artanh r. -/
theorem barrier_reference_height {r h z d : ℝ} (hr : r∈Ioo (0:ℝ) 1) (hh : 0<h)
    (hd : 0<d) (speed : d^2=1-r^2) (unit : z^2+h^2=1) :
    let w := r*h/d
    height (z*artanh r) w (div_pos (mul_pos hr.1 hh) hd) = h*(artanh r-r)/d := by
  intro w
  have inside : r ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hr.1],hr.2⟩
  have rt : sqrt (1-r^2)=d := by rw [← speed,sqrt_sq hd.le]
  have sp := sinh_artanh inside
  have cp := cosh_artanh inside
  rw [rt] at sp cp
  have hp := artanh_pos hr
  have hw : 0<w := div_pos (mul_pos hr.1 hh) hd
  have leq : level (z*artanh r) w (artanh r)=1 := by
    unfold level w
    rw [sp]
    convert unit using 1
    congr 1 <;> field_simp [hd.ne',hr.1.ne',hp.ne']
  have root := (graph_root_unique (z*artanh r) hw).choose_spec.2 _ ⟨hp,leq⟩
  unfold height profile
  rw [show parameter (z*artanh r) w hw=artanh r from root.symm,sp,cp]
  dsimp [w]; field_simp [hd.ne',hr.1.ne']

/-- From a nonnegative reference abscissa, the graph rises by at most
w times any nonnegative upper bound on the increase of absolute abscissa. -/
theorem barrier_height_increment {V A δ w : ℝ} (hw : 0<w) (ha : 0≤A)
    (hd : 0≤δ) (bound : |V|≤A+δ) :
    height V w hw ≤ height A w hw+w*δ := by
  have even : height V w hw = height |V| w hw := by
    rcases abs_choice V with h | h <;> rw [h]
    exact (height_even V hw).symm
  rw [even]
  have mono := (height_strictMono hw).monotoneOn (abs_nonneg V) (add_nonneg ha hd) bound
  apply mono.trans
  rcases hd.eq_or_lt with e | pos
  · simp [← e]
  have diff (x : ℝ) : DifferentiableAt ℝ (fun v => height v w hw) x := by
    have path : DifferentiableAt ℝ (fun t : ℝ => (t,w)) x := by fun_prop
    have D := (height_analytic x hw).differentiableAt.comp (f:=fun t : ℝ => (t,w)) x path
    simpa [Function.comp_def,heightAt,rootAt,hw,height] using D
  obtain ⟨c,hc,rate⟩ := exists_deriv_eq_slope (fun v => height v w hw) (show A<A+δ by linarith)
    (fun x _ => (diff x).continuousAt.continuousWithinAt) (fun x _ => (diff x).differentiableWithinAt)
  have lt := (height_slope_bound (ha.trans hc.1.le) hw).2
  rw [rate,add_sub_cancel_left] at lt
  linarith [(div_lt_iff₀ pos).mp lt]
end SE2Inverse.Separatrix
