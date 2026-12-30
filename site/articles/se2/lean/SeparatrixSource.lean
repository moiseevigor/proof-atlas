import SE2Conjugate.SeparatrixGraph
import Mathlib.Analysis.SpecialFunctions.Artanh

noncomputable section
namespace SE2Inverse.Separatrix
open Real Set

/-- The two sign choices, half-time and midpoint phase in the paper. -/
@[ext] structure Source where
  s₁ : ℝ
  s₂ : ℝ
  p : ℝ
  τ : ℝ

def Source.reaches (x : Source) (U V W : ℝ) :=
  x.s₁^2=1 ∧ x.s₂^2=1 ∧ 0<x.p ∧
  U=x.s₂*((x.p-tanh x.p)*cosh x.p)/cosh x.τ ∧
  V= -x.s₁*x.s₂*x.p*tanh x.τ ∧ W= -x.s₁*sinh x.p/cosh x.τ

private theorem numerator_positive {p : ℝ} (hp : 0<p) : 0<p*cosh p-sinh p := by
  let f (z : ℝ) := z*cosh z-sinh z
  have der (z : ℝ) : HasDerivAt f (z*sinh z) z :=
    (((hasDerivAt_id' z).mul (hasDerivAt_cosh z)).sub (hasDerivAt_sinh z)).congr_deriv (by ring)
  have mono := strictMonoOn_of_deriv_pos (convex_Ici (0:ℝ))
    (fun z _ => (der z).continuousAt.continuousWithinAt) (fun z hz => by
      have pos : 0<z := by simpa only [interior_Ici,mem_Ioi] using hz
      rw [(der z).deriv];exact mul_pos pos (sinh_pos_iff.mpr pos))
  simpa [f] using mono (show (0:ℝ)∈Ici 0 from le_refl (0:ℝ)) hp.le hp

private theorem positive_profile {p : ℝ} (hp : 0<p) : 0<profile p := by
  unfold profile;apply sub_pos.mpr
  apply (one_lt_div (sinh_pos_iff.mpr hp)).mpr
  linarith only [numerator_positive hp]

private theorem numerator (p : ℝ) (hp : 0<p) :
    (p-tanh p)*cosh p=sinh p*profile p := by
  unfold profile;rw [tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos p).ne',(sinh_pos_iff.mpr hp).ne']

private theorem unit_abs {x : ℝ} (h : x^2=1) : abs x=1 := by
  rcases sq_eq_one_iff.mp h with rfl|rfl <;> norm_num

private theorem forced {x : Source} {U V W : ℝ} (R : x.reaches U V W) :
    let a := sinh x.p/cosh x.τ
    abs W=a ∧ abs U=a*profile x.p ∧ level V (abs W) x.p=1 := by
  obtain ⟨s1,s2,hp,u,v,w⟩ := R
  have a0 := div_pos (sinh_pos_iff.mpr hp) (cosh_pos x.τ)
  have wabs : abs W=sinh x.p/cosh x.τ := by
    rw [w,abs_div,abs_mul,abs_neg,unit_abs s1,one_mul,
      abs_of_pos (sinh_pos_iff.mpr hp),abs_of_pos (cosh_pos _)]
  refine ⟨wabs,?_,?_⟩
  · rw [u,numerator x.p hp,abs_div,abs_mul,unit_abs s2,one_mul,
      abs_of_pos (mul_pos (sinh_pos_iff.mpr hp) (positive_profile hp)),abs_of_pos (cosh_pos _)];ring
  · unfold level
    rw [v,wabs,tanh_eq_sinh_div_cosh]
    field_simp [hp.ne',(sinh_pos_iff.mpr hp).ne',(cosh_pos x.τ).ne']
    simp only [s1,s2,one_mul]
    nlinarith only [cosh_sq_sub_sinh_sq x.τ]

/-- Every solution of the signed endpoint equations is on the scalar graph. -/
theorem source_on_graph {x : Source} {U V W : ℝ} (hw : W≠0) (R : x.reaches U V W) :
    abs U=height V (abs W) (abs_pos.mpr hw) := by
  obtain ⟨w,u,l⟩ := forced R
  have eq := (graph_root_unique V (abs_pos.mpr hw)).choose_spec.2 x.p ⟨R.2.2.1,l⟩
  change x.p=parameter V (abs W) (abs_pos.mpr hw) at eq
  unfold height
  rw [←eq,w,u]

/-- On the scalar graph, the root gives the half-time and the target
determines both signs and the midpoint phase, including when V=0. -/
theorem graph_source_unique {U V W : ℝ} (hw : W≠0)
    (graph : abs U=height V (abs W) (abs_pos.mpr hw)) : ∃! x : Source, x.reaches U V W := by
  let w := abs W
  have w0 : 0<w := abs_pos.mpr hw
  let p := parameter V w w0
  have root := (graph_root_unique V w0).choose_spec
  have hp : 0<p := root.1.1
  have S := sinh_pos_iff.mpr hp
  have G : abs U=w*profile p := graph
  have u0 : 0<abs U := G ▸ mul_pos w0 (positive_profile hp)
  let a := -W/w
  let b := U/abs U
  have A : a^2=1 := by dsimp [a,w];rw [div_pow,neg_sq,sq_abs,div_self (sq_pos_of_ne_zero hw).ne']
  have B : b^2=1 := by dsimp [b];rw [div_pow,sq_abs,div_self (sq_pos_of_ne_zero (abs_pos.mp u0)).ne']
  let t := -a*b*V/p
  have ht : t^2=V^2/p^2 := by dsimp [t];rw [div_pow,mul_pow,mul_pow,neg_sq,A,B];ring
  have e : V^2/p^2+w^2/(sinh p)^2=1 := root.1.2
  have dom : t ∈ Ioo (-1) 1 := by
    have H := div_pos (sq_pos_of_pos w0) (sq_pos_of_pos S)
    constructor <;> nlinarith only [H,e,ht]
  let τ := artanh t
  have T : tanh τ=t := tanh_artanh dom
  have ratio : sinh p/cosh τ=w := by
    have r : 1-t^2=(w/sinh p)^2 := by rw [ht,div_pow]; linarith only [e]
    rw [show cosh τ=_ from cosh_artanh dom,r,sqrt_sq (div_pos w0 S).le]
    field_simp
  have Acoord : -a*w=W := by dsimp [a];field_simp
  have Bcoord : b*abs U=U := by dsimp [b];field_simp
  refine ⟨⟨a,b,p,τ⟩,⟨A,B,hp,?_,?_,?_⟩,?_⟩
  · change U=b*((p-tanh p)*cosh p)/cosh τ
    rw [numerator p hp,←Bcoord,G]
    linear_combination -b*profile p*ratio
  · change V= -a*b*p*tanh τ
    rw [T];change V= -a*b*p*(-a*b*V/p)
    rw [show -a*b*p*(-a*b*V/p)=a^2*b^2*V by field_simp [hp.ne'],A,B];ring
  · change W= -a*sinh p/cosh τ
    rw [mul_div_assoc,ratio,Acoord]
  · intro y Y
    obtain ⟨yw,yu,yl⟩ := forced Y
    obtain ⟨_,_,yp,yU,yV,yW⟩ := Y
    have py : y.p=p := root.2 _ ⟨yp,yl⟩
    rw [py] at yw yU yV yW
    change w=sinh p/cosh y.τ at yw
    rw [mul_div_assoc,←yw] at yW
    have ay : y.s₁=a := by
      apply (mul_right_cancel₀ w0.ne');linarith only [Acoord,yW] 
    rw [numerator p hp,show y.s₂*(sinh p*profile p)/cosh y.τ=y.s₂*(sinh p/cosh y.τ)*profile p by ring,←yw,mul_assoc,←G] at yU
    have by' : y.s₂=b := by exact (mul_right_cancel₀ u0.ne' (yU.symm.trans Bcoord.symm))
    rw [ay,by'] at yV
    have ty : tanh y.τ=t := by
      dsimp [t];apply (eq_div_iff hp.ne').mpr
      rw [yV];linear_combination -(b^2)*p*tanh y.τ*A-p*tanh y.τ*B
    exact Source.ext ay by' py (tanh_injective (ty.trans T.symm))
theorem graph_iff_unique_source {U V W : ℝ} (hw : W≠0) :
    abs U=height V (abs W) (abs_pos.mpr hw) ↔ ∃! x : Source, x.reaches U V W := by
  refine ⟨graph_source_unique hw,?_⟩
  rintro ⟨x,hx,_⟩
  exact source_on_graph hw hx

end SE2Inverse.Separatrix
