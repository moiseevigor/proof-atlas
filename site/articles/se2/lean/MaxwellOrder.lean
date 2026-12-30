import SE2Conjugate.MaxwellJoin
import SE2Conjugate.MaxwellCanonical

noncomputable section
namespace JacobiConcrete
open Set Real

/-- Raising the period raises the long branch at fixed modulus. Its unique
intersection with the decreasing critical radius therefore moves left. -/
theorem transition_modulus_strictAnti {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    StrictAnti (fun n => (maxwellTransition n α)^2) := by
  intro i j ij
  let s := sin α
  let c := cos α
  let a := maxwellTransition i α
  let b := maxwellTransition j α
  obtain ⟨da,ea,_⟩ := maxwell_long_equation i ha
  obtain ⟨db,eb,_⟩ := maxwell_long_equation j ha
  change a^2 ∈ Ioo (s^2) 1 at da
  change b^2 ∈ Ioo (s^2) 1 at db
  let f := fun m : ℝ => 2*s*c/sqrt (m-s^2)
  change Seam.longRadius i s (a^2)=f (a^2) at ea
  change Seam.longRadius j s (b^2)=f (b^2) at eb
  have sp : 0<s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have cp : 0<c := cos_pos_of_mem_Ioo ⟨by linarith [ha.1,pi_pos],ha.2⟩
  have ka := (maxwell_transition_spec i ha).1
  have kb := (maxwell_transition_spec j ha).1
  change a ∈ Ioo (0:ℝ) 1 at ka
  change b ∈ Ioo (0:ℝ) 1 at kb
  by_contra! order
  change a^2≤b^2 at order
  have dec : f (b^2)≤f (a^2) := div_le_div_of_nonneg_left (by positivity)
    (sqrt_pos.mpr (sub_pos.mpr da.1)) (sqrt_le_sqrt (by linarith))
  have inc : Seam.longRadius i s (a^2)≤Seam.longRadius i s (b^2) := by
    rcases order.lt_or_eq with lt|eq
    · have h := Seam.long_increasing sp i
          (show a∈Ioo s 1 from ⟨(sq_lt_sq₀ sp.le ka.1.le).mp da.1,ka.2⟩)
          (show b∈Ioo s 1 from ⟨(sq_lt_sq₀ sp.le kb.1.le).mp db.1,kb.2⟩)
          ((sq_lt_sq₀ ka.1.le kb.1.le).mp lt)
      simpa [Seam.longRadius,Seam.cellDrift,sqrt_sq kb.1.le,sqrt_sq ka.1.le] using h.le
    · rw [eq]
  have drift : 0<Seam.cellDrift (b^2) := by
    rw [Seam.cellDrift,sqrt_sq kb.1.le]
    have h := (full b kb.1 kb.2).E_lt_K
    rw [full_E,full_K] at h
    exact mul_pos (by norm_num) (sub_pos.mpr h)
  have raise : Seam.longRadius i s (b^2)<Seam.longRadius j s (b^2) := by
    unfold Seam.longRadius
    exact sub_lt_sub_right (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ ij) drift) _
  linarith

theorem transition_radius_strictMono {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    StrictMono (fun n => maxwellTransitionRadius n α) := by
  intro i j ij
  obtain ⟨ki,wi⟩ := maxwell_transition_spec i ha
  obtain ⟨kj,wj⟩ := maxwell_transition_spec j ha
  obtain ⟨_,ei⟩ := maxwell_threshold_radius i ha ki wi
  obtain ⟨dj,ej⟩ := maxwell_threshold_radius j ha kj wj
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have cp := cos_pos_of_mem_Ioo (show α∈Ioo (-(π/2)) (π/2) from ⟨by linarith [ha.1,pi_pos],ha.2⟩)
  change maxwellRayRadius i α (maxwellTransition i α) < maxwellRayRadius j α (maxwellTransition j α)
  rw [ei,ej]
  exact div_lt_div_of_pos_left (by positivity) (sqrt_pos.mpr (sub_pos.mpr dj))
    (sqrt_lt_sqrt (sub_nonneg.mpr dj.le) (sub_lt_sub_right (transition_modulus_strictAnti ha ij) _))

/-- For a prescribed radius above 2 sin α the selected squared modulus
makes the critical-radius equation hold identically. -/
def raySelectedModulus (α R : ℝ) :=
  sin α^2+(2*sin α*cos α/R)^2

def rayCenterLevel (α R : ℝ) :=
  let m := raySelectedModulus α R
  (R+2*Seam.shortIntegral (sin α) m)/Seam.cellDrift m-1

private theorem selected_bounds {α R : ℝ} (ha : α∈Ioo 0 (π/2)) (hr : 2*sin α<R) :
    let k := sqrt (raySelectedModulus α R)
    0<sin α ∧ 0<cos α ∧ 0<R ∧ 0<k ∧ sin α<k ∧ k<1 ∧ k^2=raySelectedModulus α R := by
  let s := sin α
  let c := cos α
  let m := raySelectedModulus α R
  let k := sqrt m
  have sp : 0<s := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have cp : 0<c := cos_pos_of_mem_Ioo ⟨by linarith [ha.1,pi_pos],ha.2⟩
  change 2*s<R at hr
  have rp : 0<R := by linarith
  let h := 2*s*c/R
  have hp : 0<h := by dsimp [h]; positivity
  have hc : h<c := (div_lt_iff₀ rp).mpr (by nlinarith [mul_pos (sub_pos.mpr hr) cp])
  have sq : s^2+c^2=1 := sin_sq_add_cos_sq α
  have form : m=s^2+h^2 := rfl
  have mp : s^2 < m := by rw [form]; linarith [sq_pos_of_pos hp]
  have ml : m<1 := by rw [form]; nlinarith [(sq_lt_sq₀ hp.le cp.le).mpr hc]
  have mpos := (sq_nonneg s).trans_lt mp
  have kk : k^2=m := sq_sqrt mpos.le
  have kp : 0<k := sqrt_pos.mpr mpos
  have sk : s<k := (sq_lt_sq₀ sp.le kp.le).mp (kk.symm ▸ mp)
  have kl : k<1 := by nlinarith [kk,ml,sq_nonneg (k-1)]
  exact ⟨sp,cp,rp,kp,sk,kl,kk⟩

theorem ray_eligible_iff_level {α R : ℝ} (ha : α∈Ioo 0 (π/2))
    (hr : 2*sin α<R) (n : ℕ) :
    maxwellTransitionRadius n α<R ↔ (n:ℝ)<rayCenterLevel α R := by
  let s := sin α
  let c := cos α
  let m := raySelectedModulus α R
  let k := sqrt m
  let a := maxwellTransition n α
  obtain ⟨sp,cp,rp,kp,sk,kl,kk⟩ := selected_bounds ha hr
  change 0<s at sp
  change 0<c at cp
  let h := 2*s*c/R
  have hp : 0<h := div_pos (mul_pos (mul_pos (by norm_num) sp) cp) rp
  have form : m=s^2+h^2 := rfl
  change k^2=m at kk
  have ka := (maxwell_transition_spec n ha).1
  change a∈Ioo (0:ℝ) 1 at ka
  obtain ⟨da,ea,_⟩ := maxwell_long_equation n ha
  change a^2∈Ioo (s^2) 1 at da
  have sa := (sq_lt_sq₀ sp.le ka.1.le).mp da.1
  let f := fun u : ℝ => 2*s*c/sqrt (u^2-s^2)
  have dest : f k=R := by
    dsimp [f]; rw [kk,form,add_sub_cancel_left,sqrt_sq hp.le]
    dsimp [h]; field_simp
  have meet := (maxwell_threshold_radius n ha ka (maxwell_transition_spec n ha).2).2
  change maxwellTransitionRadius n α=f a at meet
  change Seam.longRadius n s (a^2)=f a at ea
  have rev : StrictAntiOn f (Ioo s 1) := by
    intro x hx y hy xy
    exact div_lt_div_of_pos_left (by positivity) (sqrt_pos.mpr (sub_pos.mpr ((sq_lt_sq₀ sp.le (sp.trans hx.1).le).mpr hx.1)))
      (sqrt_lt_sqrt (sub_nonneg.mpr ((sq_le_sq₀ sp.le (sp.trans hx.1).le).mpr hx.1.le))
        (sub_lt_sub_right ((sq_lt_sq₀ (sp.trans hx.1).le (sp.trans hy.1).le).mpr xy) _))
  have inc : StrictMonoOn (fun u => Seam.longRadius n s (u^2)) (Ioo s 1) := by
    intro x hx y hy xy
    simpa [Seam.longRadius,Seam.cellDrift,sqrt_sq (sp.trans hx.1).le,sqrt_sq (sp.trans hy.1).le] using Seam.long_increasing sp n hx hy xy
  have ak : a∈Ioo s 1 := ⟨sa,ka.2⟩
  have ik : k∈Ioo s 1 := ⟨sk,kl⟩
  have equiv : maxwellTransitionRadius n α<R ↔ Seam.longRadius n s m<R := by
    rw [meet,←dest,←kk]
    constructor
    · intro lt
      have ka' := (rev.lt_iff_gt ak ik).mp lt
      exact ((inc ik ak ka').trans_eq ea).trans lt
    · intro lt
      apply (rev.lt_iff_gt ak ik).mpr
      by_contra! order
      have le := inc.monotoneOn ak ik order
      have down := rev.antitoneOn ak ik order
      change Seam.longRadius n s (a^2)≤Seam.longRadius n s (k^2) at le
      linarith
  have drift : 0<Seam.cellDrift m := by
    have e := (full k kp kl).E_lt_K
    rw [full_E,full_K] at e
    exact mul_pos (by norm_num) (sub_pos.mpr e)
  rw [equiv]
  change ((n:ℝ)+1)*Seam.cellDrift m-2*Seam.shortIntegral s m<R ↔ _<(R+2*Seam.shortIntegral s m)/Seam.cellDrift m-1
  rw [lt_sub_iff_add_lt,lt_div_iff₀ drift]
  constructor <;> intro H <;> linarith

/-- The selected level in the ceiling formula equals the manuscript expression
with the first and second incomplete elliptic integrals at arctan(s/h). -/
theorem ray_center_integral {α R : ℝ} (ha : α∈Ioo 0 (π/2)) (hr : 2*sin α<R) :
    let s := sin α
    let h := 2*s*cos α/R
    let k := sqrt (raySelectedModulus α R)
    let θ := arctan (s/h)
    rayCenterLevel α R=(R+2*(firstIntegral k θ-secondIntegral k θ))/Floquet.length k-1 := by
  intro s h k θ
  obtain ⟨sp,cp,rp,kp,sk,kl,kk⟩ := selected_bounds ha hr
  change 0<s at sp
  change 0<k at kp
  change s<k at sk
  change k<1 at kl
  change k^2=raySelectedModulus α R at kk
  have hp : 0<h := div_pos (mul_pos (mul_pos (by norm_num) sp) cp) rp
  have sum : k^2=s^2+h^2 := kk
  have root : sqrt (1+(s/h)^2)=k/h := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (div_pos kp hp).le).mp
    rw [sq_sqrt (by positivity)]
    field_simp
    linarith
  have angle : θ=arcsin (s/k) := by
    rw [show θ=arctan (s/h) from rfl,arctan_eq_arcsin,root]
    congr 1
    field_simp
  have diff := Seam.short_eq_difference (show k∈Ioo (0:ℝ) 1 from ⟨kp,kl⟩) (show |s|<k by simpa [abs_of_pos sp] using sk)
  change Seam.shortIntegral s (k^2)=firstIntegral k (arcsin (s/k))-secondIntegral k (amplitude k kp kl (firstIntegral k (arcsin (s/k)))) at diff
  rw [amplitude_integral,kk,←angle] at diff
  change (R+2*Seam.shortIntegral s (raySelectedModulus α R))/Floquet.length k-1=_
  rw [diff]

theorem ray_ceiling_count {α R : ℝ} (ha : α∈Ioo 0 (π/2)) (hr : 2*sin α<R) :
    (⋃ n,offRayCell n α R).encard=2*(⌈rayCenterLevel α R⌉₊ : ℕ) := by
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  rw [off_ray_total_count ha (by linarith)]
  have eq : {n : ℕ | maxwellTransitionRadius n α<R}=Iio ⌈rayCenterLevel α R⌉₊ := by
    ext n
    exact (ray_eligible_iff_level ha hr n).trans Nat.lt_ceil.symm
  rw [eq,Set.ncard_Iio_nat]

end JacobiConcrete
