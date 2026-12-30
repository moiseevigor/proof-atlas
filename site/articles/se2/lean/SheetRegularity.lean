import SE2Conjugate.CellEndpointOrder
import SE2Conjugate.CovectorChart

noncomputable section
open Set Real
namespace JacobiCore
variable (J : JacobiCore)

/-- The midpoint phase is a transverse direction at every interior point
of the first determinant sheet, including the critical modulus. -/
theorem first_sheet_phase_partial {p τ : ℝ} (hp : p∈Ioo J.toJacobiFull.p0 J.toJacobiFull.p1)
    (hz : J.toJacobiFull.J2 τ p=0) :
    let A := J.toJacobiData
    HasDerivAt (fun x => J.toJacobiFull.J2 x p)
      (2*J.s τ*J.c τ*J.d τ*(A.α p-A.β p)) τ ∧
      2*J.s τ*J.c τ*J.d τ*(A.α p-A.β p) ≠ 0 := by
  intro A
  let B := J.toJacobiFull.leftBracket 0
  have hp' : p∈Ioo B.p0 B.p1 := hp
  have hr := (B.J2_eq_zero_iff (Ioo_subset_Icc_self hp') τ).1 hz
  change J.s τ^2=B.r p at hr
  have hs : J.s τ ≠ 0 := by intro h; simpa [h,← hr] using B.r_pos hp'
  have hc : J.c τ ≠ 0 := by
    intro h; have := J.sc τ; rw [h] at this; nlinarith [B.r_lt_one hp']
  have D := B.alpha_sub_beta (Ioo_subset_Icc_self hp')
  have hd : A.α p-A.β p ≠ 0 := D.trans_ne
    (mul_ne_zero (B.ell_pos_Icc (Ioo_subset_Icc_self hp')).ne' (B.Dz_pos_Icc (Ioo_subset_Icc_self hp')).ne')
  constructor
  · apply ((((J.hs τ).pow 2).const_mul (A.α p)).add (((J.hc τ).pow 2).const_mul (A.β p))).congr_deriv
    ring
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs) hc) (J.d_pos τ).ne') hd

/-- At the Maxwell edge, fixing the midpoint phase leaves a simple zero
in the scaled-time coordinate. -/
theorem first_sheet_lower_partial {τ : ℝ} (hz : J.toJacobiFull.J2 τ J.toJacobiFull.p0=0) :
    CellEndpointOrder.Simple (fun x => J.toJacobiFull.J2 τ x) J.toJacobiFull.p0 := by
  let F := J.toJacobiFull
  let B := F.leftBracket 0
  have he : B.ε=1 := rfl
  have hr := (B.J2_eq_zero_iff B.Icc_mem_p0 τ).1 hz
  have h0 : B.r B.p0=0 := B.r_of_z_zero (by rw [B.z_p0,he]; norm_num)
  change J.s τ^2=B.r B.p0 at hr
  have hs : J.s τ^2=0 := hr.trans h0
  have hc : J.c τ^2=1 := by linarith [J.sc τ]
  have eq : (fun x => F.J2 τ x)=J.toJacobiData.β := by
    funext x; change _*J.s τ^2+_*J.c τ^2=_; simp only [hs,hc,mul_zero,mul_one,zero_add]; rfl
  rw [show (fun x => J.toJacobiFull.J2 τ x)=_ from eq]
  exact CellEndpointOrder.outer J 0 _ (Or.inl rfl)

/-- At the upper edge the other coefficient is simple except at the
collision K=2E, where the edge is at p=2K. -/
theorem first_sheet_upper_partial {τ : ℝ} (hk : J.K≠2*J.E)
    (hz : J.toJacobiFull.J2 τ J.toJacobiFull.p1=0) :
    CellEndpointOrder.Simple (fun x => J.toJacobiFull.J2 τ x) J.toJacobiFull.p1 := by
  let F := J.toJacobiFull
  let B := F.leftBracket 0
  have he : B.ε=1 := rfl
  have hr := (B.J2_eq_zero_iff B.Icc_mem_p1 τ).1 hz
  have h1 : B.r B.p1=1 := B.r_of_z_one (by rw [B.z_p1,he]; norm_num)
  change J.s τ^2=B.r B.p1 at hr
  have hs : J.s τ^2=1 := hr.trans h1
  have hc : J.c τ^2=0 := by linarith [J.sc τ]
  have eq : (fun x => F.J2 τ x)=J.toJacobiData.α := by
    funext x; change _*J.s τ^2+_*J.c τ^2=_; simp only [hs,hc,mul_zero,mul_one,add_zero]; rfl
  rw [show (fun x => J.toJacobiFull.J2 τ x)=_ from eq]
  exact CellEndpointOrder.inner J 0 hk _ (Or.inl rfl)

theorem first_sheet_nonzero_partial {p τ : ℝ} (hp : p∈Icc J.toJacobiFull.p0 J.toJacobiFull.p1)
    (hz : J.toJacobiFull.J2 τ p=0)
    (ordinary : ¬(J.K=2*J.E ∧ p=2*J.K ∧ J.c τ=0)) :
    deriv (fun x => J.toJacobiFull.J2 x p) τ≠0 ∨ deriv (J.toJacobiFull.J2 τ) p≠0 := by
  let F := J.toJacobiFull
  rcases hp.1.eq_or_lt with rfl|hlo
  · obtain ⟨_,v,hn,H⟩ := J.first_sheet_lower_partial hz
    exact Or.inr (H.deriv.symm ▸ hn)
  rcases hp.2.eq_or_lt with rfl|hhi
  · have hk : J.K≠2*J.E := by
      intro h; apply ordinary
      have eq := (F.eL_eq_eR_iff 0).2 h
      have hl := F.eL_le 0; have hr := F.eR_ge 0
      have hp1 : F.p1=2*J.K := by
        change F.eL 0=2*F.K; norm_num at hl hr; linarith
      let B := F.leftBracket 0
      have H := (B.J2_eq_zero_iff B.Icc_mem_p1 τ).1 hz
      have h1 : B.r B.p1=1 := B.r_of_z_one (by rw [B.z_p1,show B.ε=1 from rfl]; norm_num)
      change J.s τ^2=B.r B.p1 at H
      exact ⟨h,hp1,by nlinarith [J.sc τ,H.trans h1]⟩
    obtain ⟨_,v,hn,H⟩ := J.first_sheet_upper_partial hk hz
    exact Or.inr (H.deriv.symm ▸ hn)
  obtain ⟨H,hn⟩ := J.first_sheet_phase_partial ⟨hlo,hhi⟩ hz
  exact Or.inl (H.deriv.symm ▸ hn)

end JacobiCore

namespace JacobiConcrete.AmplitudeChart
abbrev SheetPoint := ℝ × ℝ × ℝ
private def sheetInput (v : SheetPoint) : V3 := ![v.2.2*(v.1-v.2.1),v.2.2*v.2.1,v.2.2]

/-- Joint midpoint determinant in coordinates (τ,p,k), extended off the
open rotating chart using its amplitude-coordinate extension. -/
def sheetJ (v : SheetPoint) :=
  let z := inverseSource (sheetInput v)
  midpointJ v.2.2 (sin (z 0)) (cos (z 0)) (speed v.2.2 (z 0)) (sin (z 1)) (cos (z 1))
    v.2.1 (secondIntegral v.2.2 (z 0))

theorem sheetJ_eq (k τ p : ℝ) (hk : k∈Ioo (0:ℝ) 1) :
    sheetJ (τ,p,k)=(full k hk.1 hk.2).J2 τ p := by
  have he : inverseSource (sheetInput (τ,p,k))= ![amplitude k hk.1 hk.2 p,amplitude k hk.1 hk.2 τ,k] := by
    rw [inverseSource, dif_pos (show 0 < (sheetInput (τ,p,k)) 2 ∧ (sheetInput (τ,p,k)) 2 < 1 from hk)]
    change ![amplitude k hk.1 hk.2 ((k*p)/k),amplitude k hk.1 hk.2 ((k*p+k*(τ-p))/k),k] = _
    rw [show (k*p)/k=p by field_simp [hk.1.ne'], show (k*p+k*(τ-p))/k=τ by field_simp [hk.1.ne']; ring]
  unfold sheetJ; rw [he]
  exact midpointJ_eq k hk.1 hk.2 τ p

theorem sheetJ_diff (v : SheetPoint) (hk : v.2.2∈Ioo (0:ℝ) 1) : DifferentiableAt ℝ sheetJ v := by
  let z (x : SheetPoint) := inverseSource (sheetInput x)
  have dy : DifferentiableAt ℝ sheetInput v := by
    apply differentiableAt_pi.mpr
    intro i; fin_cases i <;> simp [sheetInput] <;> fun_prop
  have dz : DifferentiableAt ℝ z v := (inverse_source_strict _ hk.1 hk.2).differentiableAt.comp v dy
  have d0 : DifferentiableAt ℝ (fun x => z x 0) v := (differentiableAt_pi.mp dz) 0
  have d1 : DifferentiableAt ℝ (fun x => z x 1) v := (differentiableAt_pi.mp dz) 1
  have dk : DifferentiableAt ℝ (fun x : SheetPoint => x.2.2) v := by fun_prop
  have de : DifferentiableAt ℝ (fun x : SheetPoint => secondIntegral x.2.2 (z x 0)) v :=
    by
    exact (hasStrictFDerivAt_secondIntegral v.2.2 (z v 0) hk.1 hk.2).differentiableAt.comp v (dk.prodMk d0)
  have dd : DifferentiableAt ℝ (fun x : SheetPoint => speed x.2.2 (z x 0)) v := by
    unfold speed
    apply DifferentiableAt.sqrt
    · fun_prop
    · exact (radicand_pos _ hk.1 hk.2 _).ne'
  change DifferentiableAt ℝ (fun x : SheetPoint => midpointJ x.2.2 (sin (z x 0)) (cos (z x 0)) (speed x.2.2 (z x 0)) (sin (z x 1)) (cos (z x 1)) x.2.1 (secondIntegral x.2.2 (z x 0))) v
  unfold midpointJ
  fun_prop

theorem first_sheet_regular {k τ p : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hp : p∈Icc (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1)
    (hz : sheetJ (τ,p,k)=0) (ordinary : ¬(K k=2*secondIntegral k (π/2) ∧ p=2*K k ∧ cn k hk.1 hk.2 τ=0)) :
    fderiv ℝ sheetJ (τ,p,k) ≠ 0 := by
  let J := core k hk.1 hk.2
  rw [sheetJ_eq _ _ _ hk] at hz
  have hcrit : ¬(J.K=2*J.E ∧ p=2*J.K ∧ J.c τ=0) := by
    change ¬(K k=2*(full k hk.1 hk.2).E ∧ _)
    rwa [full_E]
  have h := J.first_sheet_nonzero_partial hp hz hcrit
  have hd := sheetJ_diff (τ,p,k) hk
  intro zero
  have slice (g : ℝ → SheetPoint) (x : ℝ) (hg : DifferentiableAt ℝ g x) (eq : g x=(τ,p,k)) :
      deriv (sheetJ ∘ g) x=0 := by
    change fderiv ℝ (sheetJ ∘ g) x 1 = 0
    rw [fderiv_comp _ (eq ▸ hd) hg,eq,zero]; rfl
  rcases h with h|h
  · apply h
    have := slice (fun x => (x,p,k)) τ (by fun_prop) rfl
    simp only [Function.comp_def,sheetJ_eq _ _ _ hk] at this
    exact this
  · apply h
    have := slice (fun x => (τ,x,k)) p (by fun_prop) rfl
    simp only [Function.comp_def,sheetJ_eq _ _ _ hk] at this
    exact this
end JacobiConcrete.AmplitudeChart
