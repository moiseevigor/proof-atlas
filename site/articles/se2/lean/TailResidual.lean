import SE2Conjugate.AmplitudeResidual
import SE2Conjugate.ShortIntegral

noncomputable section
namespace JacobiConcrete.Seam
open Real Set

private def displacementPrimitive (k a : ℝ) := firstIntegral k a - secondIntegral k a

private theorem primitive_odd (k a : ℝ) :
    displacementPrimitive k (-a) = -displacementPrimitive k a := by
  have neg_integral (f : ℝ → ℝ) (even : ∀ x, f (-x) = f x) :
      (∫ x in (0:ℝ)..-a, f x) = -(∫ x in (0:ℝ)..a, f x) := by
    rw [← intervalIntegral.integral_symm]
    simpa [even] using (intervalIntegral.integral_comp_neg (f := f) (a := a) (b := (0:ℝ))).symm
  unfold displacementPrimitive firstIntegral secondIntegral
  rw [neg_integral (weight k) (by intro x; simp [weight,speed]),
      neg_integral (speed k) (by intro x; simp [speed])]
  ring

private theorem primitive_shift {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    displacementPrimitive k (a+π) = displacementPrimitive k a + cellDrift (k^2)/2 := by
  have shift (f : ℝ → ℝ) (cf : Continuous f) (per : Function.Periodic f π) (x : ℝ) :
      (∫ t in (0:ℝ)..x+π, f t) = (∫ t in (0:ℝ)..x, f t)+(∫ t in (0:ℝ)..π, f t) := by
    simpa using per.intervalIntegral_add_eq_add 0 x cf.intervalIntegrable
  have P (x : ℝ) : displacementPrimitive k (x+π)=displacementPrimitive k x+displacementPrimitive k π := by
    unfold displacementPrimitive firstIntegral secondIntegral
    rw [shift _ (weight_continuous k hk.1 hk.2) (by intro t; simp [weight,speed]),
      shift _ (speed_continuous k) (by intro t; simp [speed])]
    ring
  have H := P (-(π/2))
  rw [show -(π/2)+π=π/2 by ring,primitive_odd] at H
  rw [P]; congr 1
  unfold cellDrift Floquet.length
  rw [sqrt_sq hk.1.le]
  change displacementPrimitive k π = 4*displacementPrimitive k (π/2)/2
  linarith

private theorem principal_short {k s : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hs : |s|<k) :
    displacementPrimitive k (arcsin (s/k))=shortIntegral s (k^2) := by
  rw [short_eq_difference hk hs]
  change _ = firstIntegral k _ - secondIntegral k (amplitude k _ _ (firstIntegral k _))
  rw [amplitude_integral]; rfl

/-- A signed cosine selects a unique lift in the interval (-π/2,3π/2). -/
def shortLift (k s c : ℝ) := if 0<c then arcsin (s/k) else π-arcsin (s/k)

private theorem lift_data {k s c : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (circle : c^2+s^2=k^2) (hc : c≠0) :
    let a := shortLift k s c
    k*sin a=s ∧ k*cos a=c ∧ -(π/2)<a ∧ a<3*π/2 := by
  have hs : |s|<k := (sq_lt_sq.mp (by nlinarith [sq_pos_of_ne_zero hc] : s^2<k^2)).trans_eq (abs_of_pos hk.1)
  have lo := (lt_div_iff₀ hk.1).2 (by linarith [(abs_lt.mp hs).1] : (-1:ℝ)*k<s)
  have hi := (div_lt_iff₀ hk.1).2 (by linarith [(abs_lt.mp hs).2] : s<1*k)
  have sa : k*sin (arcsin (s/k))=s := by rw [sin_arcsin lo.le hi.le]; field_simp [hk.1.ne']
  have ca := mul_nonneg hk.1.le (cos_arcsin_nonneg (s/k))
  have sq : (k*cos (arcsin (s/k)))^2=c^2 := by
    have h := sin_sq_add_cos_sq (arcsin (s/k))
    have h' := congrArg (fun x : ℝ => k^2*x) h
    have H := congrArg (fun x : ℝ => x^2) sa
    change k^2*(sin (arcsin (s/k))^2+cos (arcsin (s/k))^2)=k^2*1 at h'
    change (k*sin (arcsin (s/k)))^2=s^2 at H
    nlinarith
  have al := (neg_pi_div_two_lt_arcsin).2 lo
  have au := (arcsin_lt_pi_div_two).2 hi
  simp only [shortLift]
  split_ifs with h
  · exact ⟨sa,by rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e <;> linarith,al,by linarith [pi_pos]⟩
  · rw [sin_pi_sub,cos_pi_sub,mul_neg]
    exact ⟨sa,by rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e <;> linarith,by linarith [pi_pos],by linarith⟩

end JacobiConcrete.Seam

namespace JacobiConcrete.Seam
open Real Set

/-- Sign of the nonvanishing cosine coordinate. -/
def cosineSign (c : ℝ) : ℝ := if 0<c then 1 else -1

private theorem lift_primitive {k s c : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hs : |s|<k) :
    displacementPrimitive k (shortLift k s c) =
      (1-cosineSign c)*cellDrift (k^2)/4 + cosineSign c*shortIntegral s (k^2) := by
  unfold shortLift cosineSign
  split_ifs
  · rw [principal_short hk hs]; ring
  · rw [show π-arcsin (s/k) = -arcsin (s/k)+π by ring,primitive_shift hk,primitive_odd,
      principal_short hk hs]; ring

/-- Forward arcs between the two signed lifts include their exact full wrap. -/
theorem signed_arc {k s t f g : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hs : |s|<k) (ht : |t|<k) :
    let a := shortLift k s f
    let b := shortLift k t g
    let wrap : ℝ := if b<a then 1 else 0
    arcDisplacement k a (b+wrap*(2*π)) =
      (wrap+(cosineSign f-cosineSign g)/4)*cellDrift (k^2) +
      cosineSign g*shortIntegral t (k^2)-cosineSign f*shortIntegral s (k^2) := by
  dsimp only
  change displacementPrimitive k _ - displacementPrimitive k _ = _
  split_ifs
  · rw [one_mul,show shortLift k t g+2*π=(shortLift k t g+π)+π by ring,
      primitive_shift hk,primitive_shift hk,lift_primitive hk hs,lift_primitive hk ht]; ring
  · rw [zero_mul,add_zero,lift_primitive hk hs,lift_primitive hk ht]; ring

end JacobiConcrete.Seam

namespace SE2Inverse.Trial
open Real Set JacobiConcrete JacobiConcrete.Seam

/-- The actual residual of any admissible trial away from a zero endpoint cosine,
expressed by the two signed short integrals and an explicit wrap coefficient. -/
theorem physical_short_residual (I : Trial) (ha : I.Admissible) (hf : I.f≠0) (hg : I.g≠0) :
    let k := √I.m
    let s := I.z/I.h
    let t := I.D/I.h
    let a := shortLift k s I.f
    let b := shortLift k t I.g
    let wrap : ℝ := if b<a then 1 else 0
    I.residual ha = (wrap+(cosineSign I.f-cosineSign I.g)/4)*cellDrift I.m +
      cosineSign I.g*shortIntegral t I.m-cosineSign I.f*shortIntegral s I.m := by
  intro k s t a b w
  have hk := I.modulus_mem ha
  have sq : k^2=I.m := sq_sqrt ha.2.2.2.1.le
  obtain ⟨fg,F,G⟩ := I.data_spec ha.1
  have cs : I.f^2+s^2=k^2 := F.trans sq.symm
  have ct : I.g^2+t^2=k^2 := G.trans sq.symm
  obtain ⟨sa,ca,al,au⟩ := lift_data hk cs hf
  obtain ⟨sb,cb,bl,bu⟩ := lift_data hk ct hg
  change k*sin a=s at sa; change k*cos a=I.f at ca
  change k*sin b=t at sb; change k*cos b=I.g at cb
  change -(π/2)<a at al; change a<3*π/2 at au
  change -(π/2)<b at bl; change b<3*π/2 at bu
  have ne : a≠b := by
    intro eq
    rw [eq,cb] at ca
    have nonzero : I.B≠0 := div_ne_zero ha.1 I.h_pos.ne'
    apply nonzero; linarith
  have physical : I.residual ha = arcDisplacement k a (b+w*(2*π)) := by
    refine I.residual_of_lifts ha ?_ sa ca ?_ ?_
    all_goals dsimp only [w]; split_ifs with h
    · simp only [one_mul]; constructor <;> linarith
    · simp only [zero_mul,add_zero]; constructor <;> linarith [lt_of_le_of_ne (le_of_not_gt h) ne]
    · simpa using sb
    · simpa using sb
    · simpa using cb
    · simpa using cb
  have strict {c v : ℝ} (e : c^2+v^2=k^2) (nc : c≠0) : |v|<k :=
    (sq_lt_sq.mp (by nlinarith [sq_pos_of_ne_zero nc] : v^2<k^2)).trans_eq (abs_of_pos hk.1)
  have arc := signed_arc (f:=I.f) (g:=I.g) hk (strict cs hf) (strict ct hg)
  dsimp only at arc
  rw [sq] at arc
  exact physical.trans arc
end SE2Inverse.Trial

namespace SE2Inverse.Trial
open Real Set JacobiConcrete.Seam

/-- The drift coefficient is determined by the two cosine signs and the principal heading. -/
def tailCoefficient (f g θ : ℝ) : ℝ :=
  if cosineSign f = cosineSign g then (if 0 < cosineSign f * θ then 1 else 0) else 1/2

theorem short_wrap_coefficient (I : Trial) (ha : I.Admissible) (hθ : |I.θ| < π)
    (hf : I.f ≠ 0) (hg : I.g ≠ 0) :
    let k := √I.m
    let s := I.z/I.h
    let t := I.D/I.h
    let w : ℝ := if shortLift k t I.g < shortLift k s I.f then 1 else 0
    w + (cosineSign I.f-cosineSign I.g)/4 = tailCoefficient I.f I.g I.θ := by
  intro k s t w
  have hk : 0<k := (I.modulus_mem ha).1
  have hm : k^2=I.m := sq_sqrt ha.2.2.2.1.le
  obtain ⟨_,F,G⟩ := I.data_spec ha.1
  have inside {c x : ℝ} (H : c^2+x^2=I.m) (hc : c≠0) : x/k∈Ioo (-1:ℝ) 1 := by
    have hx : |x| < k := (sq_lt_sq.mp (by nlinarith [sq_pos_of_ne_zero hc] : x^2<k^2)).trans_eq (abs_of_pos hk)
    exact ⟨(lt_div_iff₀ hk).2 (by linarith [(abs_lt.mp hx).1]),
      (div_lt_iff₀ hk).2 (by linarith [(abs_lt.mp hx).2])⟩
  have S : s/k∈Ioo (-1:ℝ) 1 := inside F hf
  have T : t/k∈Ioo (-1:ℝ) 1 := inside G hg
  have A := arctan_mem_Ioo I.z
  have B := I.terminal_angle_mem ha hθ
  have sa : sin (arctan I.z)=s := sin_arctan _
  have sb : sin (arctan I.z-I.θ)=t := by
    rw [sin_sub,sa,show cos (arctan I.z)=1/I.h from cos_arctan _]
    dsimp [s,t,D]; ring
  have forward : arcsin (t/k)<arcsin (s/k) ↔ 0<I.θ := by
    rw [strictMonoOn_arcsin.lt_iff_lt (Ioo_subset_Icc_self T) (Ioo_subset_Icc_self S),
        div_lt_div_iff_of_pos_right hk,←sb,←sa,
        strictMonoOn_sin.lt_iff_lt (Ioo_subset_Icc_self B) (Ioo_subset_Icc_self A)]
    constructor <;> intro H <;> linarith
  have backward : arcsin (s/k)<arcsin (t/k) ↔ I.θ<0 := by
    rw [strictMonoOn_arcsin.lt_iff_lt (Ioo_subset_Icc_self S) (Ioo_subset_Icc_self T),
        div_lt_div_iff_of_pos_right hk,←sa,←sb,
        strictMonoOn_sin.lt_iff_lt (Ioo_subset_Icc_self A) (Ioo_subset_Icc_self B)]
    constructor <;> intro H <;> linarith
  have U := arcsin_lt_pi_div_two.mpr S.2
  have V := arcsin_lt_pi_div_two.mpr T.2
  dsimp only [w,shortLift,tailCoefficient,cosineSign]
  by_cases f : 0<I.f <;> by_cases g : 0<I.g
  · simp [f,g,forward]
  · have H : ¬π-arcsin (t/k)<arcsin (s/k) := by linarith
    norm_num [f,g,H]
  · have H : arcsin (t/k)<π-arcsin (s/k) := by linarith
    norm_num [f,g,H]
  · simp [f,g,sub_lt_sub_iff_left,backward]

/-- Equation (tail) of the inversion-counts manuscript for every strict-cosine
admissible trial with principal heading. -/
theorem physical_tail_formula (I : Trial) (ha : I.Admissible) (hθ : |I.θ|<π)
    (hf : I.f≠0) (hg : I.g≠0) :
    I.physicalLevel ha =
      (I.A+cosineSign I.f*shortIntegral (I.z/I.h) I.m
        -cosineSign I.g*shortIntegral (I.D/I.h) I.m)/cellDrift I.m
        -tailCoefficient I.f I.g I.θ := by
  have residual := I.physical_short_residual ha hf hg
  have coeff := I.short_wrap_coefficient ha hθ hf hg
  dsimp only at residual coeff
  rw [coeff] at residual
  have pos := I.residual_range ha
  have nonzero := (pos.1.trans pos.2).ne'
  rw [physicalLevel,residual]
  field_simp [nonzero]; ring
end SE2Inverse.Trial
