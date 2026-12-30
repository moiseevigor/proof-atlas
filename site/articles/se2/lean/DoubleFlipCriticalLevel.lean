import SE2Conjugate.DoubleFlipCriticalLimit

noncomputable section
namespace DoubleFlip
open JacobiConcrete Real Set Filter
open scoped Topology

/-- On any compact family, every positive zero of the circle critical numerator
has level above one once the angular scale is sufficiently small. -/
theorem critical_level_above_one (P : Set (ℝ×ℝ)) (compact : IsCompact P)
    (dom : ∀ p∈P, p.1∈Ioo (0:ℝ) 1) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ p∈P, ∀ A : ℝ, 0<t → 0<A → circleNumerator (t,p) A=0 →
      1<(A-coneResidual (t,p))/coneLength (t,p) := by
  let K := P ×ˢ Icc (0:ℝ) 1
  let Z := fun w : ℝ×((ℝ×ℝ)×ℝ) => (w.1,w.2.1)
  let a := fun w : ℝ×((ℝ×ℝ)×ℝ) => w.1*w.2.2*(coneResidual (Z w)+coneLength (Z w))
  let C := fun w : ℝ×((ℝ×ℝ)×ℝ) => physicalCritical (Z w)
  let F := fun w : ℝ×((ℝ×ℝ)×ℝ) => C w 0+C w 1*a w+C w 2*(a w)^2
  have uniform : ∀ᶠ t in 𝓝 0, ∀ w∈K, 0<F (t,w) := by
    apply (compact.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro w hw
    have hm := dom w.1 hw.1
    have cz : ContinuousAt Z (0,w) := by unfold Z; fun_prop
    obtain ⟨cc,cq,cl,_⟩ := physical_critical_continuity (z:=(0,w.1)) hm
    change ContinuousAt physicalCritical (Z (0,w)) at cc
    have cC : ContinuousAt C (0,w) := ContinuousAt.comp (g:=physicalCritical) (f:=Z) cc cz
    have cA : ContinuousAt a (0,w) := (continuousAt_fst.mul (continuousAt_snd.comp continuousAt_snd)).mul
      ((cq.comp (f:=Z) cz).add (cl.comp (f:=Z) cz))
    have ev (i : Fin 3) : ContinuousAt (fun x => C x i) (0,w) := continuousAt_pi.mp cC i
    have cf : ContinuousAt F (0,w) := ((ev 0).add ((ev 1).mul cA)).add ((ev 2).mul (cA.pow 2))
    have base : 0<F (0,w) := by
      simp only [F,a,C,Z,zero_mul,mul_zero,add_zero,physicalCritical]
      rw [critical_coefficients_at_zero hm.2.le]
      norm_num only [Matrix.cons_val_zero,zero_pow,OfNat.ofNat_ne_zero,mul_zero,add_zero]
      linarith [hm.2]
    exact continuousAt_const.eventually_lt cf base
  filter_upwards [uniform] with t bound
  intro p hp A ht hA root
  let z : ConePoint := (t,p)
  have hm := dom p hp
  have hl := (physical_critical_continuity (z:=z) hm).2.2.2
  by_contra! h
  have upper : A≤coneResidual z+coneLength z := by
    have h' := (div_le_iff₀ hl).mp h
    linarith
  let B := coneResidual z+coneLength z
  have bp : 0<B := hA.trans_le upper
  have v : A/B∈Icc (0:ℝ) 1 := ⟨div_nonneg hA.le bp.le,(div_le_one bp).mpr upper⟩
  have pos := bound (p,A/B) ⟨hp,v⟩
  have drift : a (t,(p,A/B))=t*A := by
    change t*(A/B)*B=t*A
    field_simp
  change 0<physicalCritical z 0+physicalCritical z 1*a (t,(p,A/B))+
    physicalCritical z 2*(a (t,(p,A/B)))^2 at pos
  rw [drift] at pos
  have eq := physical_critical_identity hm.1 ht.ne' p.2 (t*A)
  change circleNumerator z (t*A/t)/p.1=_ at eq
  rw [mul_div_cancel_left₀ A ht.ne',root,zero_div] at eq
  exact (ne_of_gt pos) eq.symm

end DoubleFlip
