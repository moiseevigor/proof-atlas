import SE2Conjugate.OscillatingOctantProper
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

noncomputable section
namespace JacobiConcrete.Winding
open Real Set AmplitudeChart

def windingOctant (u v w : ℝ) : Set V3 :=
  {x | Real.sign (x 0)=u ∧ Real.sign (x 1)=v ∧ Real.sign (x 2)=w}

private theorem oriented_sign {u x : ℝ} (unit : u^2=1) :
    Real.sign x=u ↔ 0<u*x := by
  rcases sq_eq_one_iff.mp unit with rfl|rfl <;>
    rcases lt_trichotomy x 0 with hx|rfl|hx <;>
    simp_all [Real.sign_of_neg,Real.sign_of_pos] <;> constructor <;> intro H <;> linarith

/-- Every sign octant is a nonempty convex open region. -/
theorem oscillating_octant_convex {u v w : ℝ} (hu : u^2=1) (hv : v^2=1) (hw : w^2=1) :
    (windingOctant u v w).Nonempty ∧ Convex ℝ (windingOctant u v w) ∧ IsOpen (windingOctant u v w) := by
  have eq : windingOctant u v w={x : V3 | 0<u*x 0} ∩ ({x : V3 | 0<v*x 1} ∩ {x : V3 | 0<w*x 2}) := by
    ext x;exact (oriented_sign hu).and ((oriented_sign hv).and (oriented_sign hw))
  rw [eq]
  have cv (s : ℝ) (i : Fin 3) : Convex ℝ {x : V3 | 0<s*x i} := by
    intro x hx y hy a b ha hb ab
    change 0<s*x i at hx
    change 0<s*y i at hy
    change 0<s*(a*x i+b*y i)
    rcases eq_or_lt_of_le ha with z|pos
    · have h : b=1 := by linarith
      rw [←z,h,zero_mul,one_mul,zero_add];exact hy
    · nlinarith only [mul_pos pos hx,mul_nonneg hb hy.le]
  have op (s : ℝ) (i : Fin 3) : IsOpen {x : V3 | 0<s*x i} :=
    isOpen_lt continuous_const (continuous_const.mul (continuous_apply i))
  refine ⟨⟨![u,v,w],?_,?_,?_⟩,(cv u 0).inter ((cv v 1).inter (cv w 2)),(op u 0).inter ((op v 1).inter (op w 2))⟩
  · change 0<u*u;nlinarith
  · change 0<v*v;nlinarith
  · change 0<w*w;nlinarith

/-- Properness and local invertibility imply a finite covering of the
actual octant. Local invertibility is the explicit geometric input. -/
theorem oscillating_octant_covering {σ u v w : ℝ} (hs : σ^2=1) (hu : u^2=1)
    (hv : v^2=1) (hw : w^2=1) (n : ℕ) (hn : 0<n) :
    let O := windingOctant u v w
    let F := windingCellMap σ n 0 (2*π) O
    IsLocalHomeomorph F → IsCoveringMap F ∧ Function.Surjective F ∧
      ∀ t, (F ⁻¹' {t}).Finite := by
  intro O F loc
  have off : ∀ x∈O, ∀ i, x i≠0 := by
    intro x hx i
    obtain ⟨a,b,c⟩ := hx
    fin_cases i
    · change x 0≠0;intro z;rw [z,Real.sign_zero] at a;nlinarith
    · change x 1≠0;intro z;rw [z,Real.sign_zero] at b;nlinarith
    · change x 2≠0;intro z;rw [z,Real.sign_zero] at c;nlinarith
  have prop := oscillating_octant_proper hs n hn 0 (2*π) O off
  have fin (t : O) : (F ⁻¹' {t}).Finite := by
    apply (prop.isCompact_preimage (isCompact_singleton (x:=t))).finite
    apply IsDiscrete.of_openPartialHomeomorph F subset_rfl
    intro x _
    obtain ⟨e,he,eq⟩ := loc x
    exact ⟨e,he,eq.symm⟩
  have cover : IsCoveringMap F := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    apply prop.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun t _ => fin t)
    simpa [←isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] using loc
  have shape := oscillating_octant_convex hu hv hw
  let : ContractibleSpace O := shape.2.1.contractibleSpace shape.1
  have closed := oscillating_octant_closed_image hs hu hv hw n hn
  have clopen : IsClopen (range F) := ⟨closed.2,by simpa only [image_univ] using loc.isOpenMap univ isOpen_univ⟩
  exact ⟨cover,Set.range_eq_univ.mp (clopen.eq_univ closed.1),fin⟩

private theorem chart_signs {σ : ℝ} (hs : σ^2=1) (n : ℕ) (hn : 0<n) {z : V3}
    (dom : z∈windingCell n 0 (2*π)) :
    let X := oscillatingAmplitudeChart σ z
    Real.sign (X 0)=(-1:ℝ)^n*Real.sign (cos (z 1)) ∧
    Real.sign (X 1)= -σ*(-1:ℝ)^n*Real.sign (sin (z 1)) ∧
    Real.sign (X 2)= -σ*Real.sign (z 0-n*π) := by
  obtain ⟨off,_,hk⟩ := dom
  let k := z 2
  let ρ := z 0-n*π
  let p := first 0 z
  let τ := first 1 z
  let X := oscillatingAmplitudeChart σ z
  have ord := firstIntegral_strictMono k hk.1 hk.2
  have f : p=firstIntegral k ρ+2*n*K k := by
    apply (amplitude_strictMono k hk.1 hk.2).injective
    rw [amplitude_half_turns hk,amplitude_integral]
    change amplitude k _ _ (firstIntegral k (z 0))=_
    rw [amplitude_integral];dsimp [ρ];ring
  have residual : p-2*n*K k=firstIntegral k ρ := by rw [f];ring
  have negK := integral_half_shift hk (-(π/2))
  rw [show -(π/2)+π=π/2 by ring] at negK
  change K k=firstIntegral k (-(π/2))+2*K k at negK
  have band : |p-2*n*K k|<K k := by
    rw [residual,abs_lt]
    obtain ⟨p1,p2⟩ := abs_lt.mp off
    exact ⟨by linarith [ord (show -(π/2)<ρ from p1)],ord p2⟩
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have kp : 0<K k := (core k hk.1 hk.2).K_pos
  have pp : 0<p := by nlinarith [(abs_lt.mp band).1,mul_le_mul_of_nonneg_right one kp.le]
  have hit := oscillating_amplitude_endpoint σ z hk
  have H := oscillating_octant_coordinates hk hs n pp band hit
  have C : (core k hk.1 hk.2).c τ=cos (z 1) := by
    change cos (amplitude k _ _ (firstIntegral k (z 1)))=_;rw [amplitude_integral]
  have S : (core k hk.1 hk.2).s τ=sin (z 1) := by
    change sin (amplitude k _ _ (firstIntegral k (z 1)))=_;rw [amplitude_integral]
  have A : amplitude k hk.1 hk.2 (p-2*n*K k)=ρ := by rw [residual,amplitude_integral]
  exact ⟨H.2.2.1.trans (congrArg (fun t => (-1:ℝ)^n*Real.sign t) C),
    H.2.2.2.1.trans (congrArg (fun t => -σ*(-1:ℝ)^n*Real.sign t) S),
    H.2.2.2.2.trans (congrArg (fun t => -σ*Real.sign t) A)⟩

private theorem phase_interval {c s η : ℝ} (hc : c^2=1) (hs : s^2=1) (hη : η∈Icc 0 (2*π)) :
    Real.sign (cos η)=c ∧ Real.sign (sin η)=s ↔
      (if s=1 then η else 2*π-η)∈Ioo (if c=1 then 0 else π/2) (if c=1 then π/2 else π) := by
  let t := if s=1 then η else 2*π-η
  have tmem : t∈Icc 0 (2*π) := by dsimp [t];split <;> constructor <;> linarith [hη.1,hη.2]
  have tc : cos t=cos η := by dsimp [t];split <;> simp [cos_sub]
  have ts : sin t=s*sin η := by
    rcases sq_eq_one_iff.mp hs with H|H
    · simp [t,H]
    · simp [t,H,show (-1:ℝ)≠1 by norm_num,sin_sub]
  have tsPos : 0<sin t ↔ t∈Ioo 0 π := by
    constructor
    · intro P
      constructor
      · exact lt_of_le_of_ne tmem.1 (by intro Z;rw [←Z,sin_zero] at P;exact P.false)
      · by_contra! L
        have N := sin_nonpos_of_nonpos_of_neg_pi_le (show t-2*π≤0 by linarith [tmem.2]) (show -π≤t-2*π by linarith)
        rw [sin_sub_two_pi] at N;linarith
    · intro H;exact sin_pos_of_pos_of_lt_pi H.1 H.2
  rw [oriented_sign hs,←ts,tsPos,←tc,oriented_sign hc]
  change _ ↔ t∈_
  have pm : π/2∈Icc (0:ℝ) π := ⟨pi_div_two_pos.le,by linarith [pi_pos]⟩
  rcases sq_eq_one_iff.mp hc with H|H
  · simp only [H,if_true,one_mul]
    constructor
    · rintro ⟨pos,ht⟩
      exact ⟨ht.1,(strictAntiOn_cos.lt_iff_gt pm ⟨ht.1.le,ht.2.le⟩).mp (cos_pi_div_two ▸ pos)⟩
    · rintro ⟨lo,hi⟩
      exact ⟨cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hi⟩,lo,by linarith [pi_pos]⟩
  · simp only [H,neg_one_mul,neg_pos,show (-1:ℝ)≠1 by norm_num,if_false]
    constructor
    · rintro ⟨neg,ht⟩
      exact ⟨(strictAntiOn_cos.lt_iff_gt ⟨ht.1.le,ht.2.le⟩ pm).mp (by rwa [cos_pi_div_two]),ht.2⟩
    · rintro ⟨lo,hi⟩
      exact ⟨cos_neg_of_pi_div_two_lt_of_lt lo (by linarith [pi_pos]),by linarith [pi_pos],hi⟩

/-- In unwrapped amplitude coordinates the true preimage of a sign
octant in a positive cell is a convex rectangular region. -/
theorem oscillating_octant_source_convex {σ u v w : ℝ} (hs : σ^2=1) (hu : u^2=1)
    (hv : v^2=1) (hw : w^2=1) (n : ℕ) (hn : 0<n) :
    Convex ℝ (windingCell n 0 (2*π) ∩ oscillatingAmplitudeChart σ ⁻¹' windingOctant u v w) := by
  let e := (-1:ℝ)^n
  let c := e*u
  let s := -σ*e*v
  let g := -σ*w
  have ee : e^2=1 := neg_one_pow_sq n
  have cc : c^2=1 := by dsimp [c];rw [mul_pow,ee,hu,one_mul]
  have ss : s^2=1 := by dsimp [s];rw [mul_pow,mul_pow,neg_sq,hs,ee,hv];norm_num
  have gg : g^2=1 := by dsimp [g];rw [mul_pow,neg_sq,hs,hw,one_mul]
  let T := fun η : ℝ => if s=1 then η else 2*π-η
  let I := Ioo (if c=1 then 0 else π/2) (if c=1 then π/2 else π)
  have region (z : V3) :
      z∈windingCell n 0 (2*π) ∩ oscillatingAmplitudeChart σ ⁻¹' windingOctant u v w ↔
      (z 0-n*π)∈Ioo (-(π/2)) (π/2) ∧ z 1∈Icc 0 (2*π) ∧ z 2∈Ioo 0 1 ∧
      0<g*(z 0-n*π) ∧ T (z 1)∈I := by
    have reduce (dom : z∈windingCell n 0 (2*π)) :
        oscillatingAmplitudeChart σ z∈windingOctant u v w ↔ 0<g*(z 0-n*π) ∧ T (z 1)∈I := by
      obtain ⟨a,b,d⟩ := chart_signs hs n hn dom
      change _=u ∧ _=v ∧ _=w ↔ _
      rw [a,b,d,←oriented_sign gg,←phase_interval cc ss dom.2.1]
      dsimp [c,s,g,e] at *
      constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> refine ⟨?_,?_,?_⟩ <;> grind only
    constructor
    · rintro ⟨dom,hit⟩
      exact ⟨abs_lt.mp dom.1,dom.2.1,dom.2.2,(reduce dom).mp hit⟩
    · rintro ⟨a,b,k,rest⟩
      have dom : z∈windingCell n 0 (2*π) := ⟨abs_lt.mpr a,b,k⟩
      exact ⟨dom,(reduce dom).mpr rest⟩
  intro x hx y hy a b ha hb ab
  obtain ⟨x₀,x₁,x₂,xg,xt⟩ := (region x).mp hx
  obtain ⟨y₀,y₁,y₂,yg,yt⟩ := (region y).mp hy
  apply (region _).mpr
  have shift : (a • x+b • y) 0-n*π=a*(x 0-n*π)+b*(y 0-n*π) := by
    change a*x 0+b*y 0-n*π=_;linear_combination (n:ℝ)*π*ab
  have turn : T ((a • x+b • y) 1)=a*T (x 1)+b*T (y 1) := by
    dsimp [T];split
    · rfl
    · linear_combination -2*π*ab
  rw [shift,turn]
  refine ⟨convex_Ioo _ _ x₀ y₀ ha hb ab,convex_Icc _ _ x₁ y₁ ha hb ab,
    convex_Ioo _ _ x₂ y₂ ha hb ab,?_,convex_Ioo _ _ xt yt ha hb ab⟩
  have pos := (convex_Ioi (0:ℝ) : Convex ℝ _ ) xg yg ha hb ab
  change 0<a*(g*(x 0-n*π))+b*(g*(y 0-n*π)) at pos
  linarith only [pos]

/-- Lifting the identity on the convex octant produces a global section.
On a connected source, uniqueness of lifts makes it a two-sided inverse. -/
theorem oscillating_octant_one_sheet {σ u v w : ℝ} (hs : σ^2=1) (hu : u^2=1)
    (hv : v^2=1) (hw : w^2=1) (n : ℕ) (hn : 0<n) :
    let O := windingOctant u v w
    let F := windingCellMap σ n 0 (2*π) O
    IsLocalHomeomorph F → ∀ t, ∃! z, F z=t := by
  intro O F loc
  let D := windingCell n 0 (2*π) ∩ oscillatingAmplitudeChart σ ⁻¹' O
  have connected := (oscillating_octant_source_convex hs hu hv hw n hn).isPreconnected
  let : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp connected
  have shape := oscillating_octant_convex hu hv hw
  let : ContractibleSpace O := shape.2.1.contractibleSpace shape.1
  let : LocallyPathConnectedSpace O := shape.2.1.locallyPathConnectedSpace
  obtain ⟨cover,onto,_⟩ := oscillating_octant_covering hs hu hv hw n hn loc
  intro t
  obtain ⟨z,hz⟩ := onto t
  change F z=t at hz
  obtain ⟨g,⟨atT,sectionEq⟩,_⟩ := cover.existsUnique_continuousMap_lifts (ContinuousMap.id O) t z hz
  have proj (y : O) : F (g y)=y := congrFun sectionEq y
  have inv : (g ∘ F)=id := cover.eq_of_comp_eq (g.continuous.comp loc.continuous) continuous_id
    (funext fun x => proj (F x)) z (show g (F z)=z by rw [hz,atT])
  exact ⟨z,hz,fun j hj => by simpa [Function.comp_apply,hj,atT] using (congrFun inv j).symm⟩

end JacobiConcrete.Winding
