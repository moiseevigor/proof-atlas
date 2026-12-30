import SE2Conjugate.OscillatingOctantUnique
import SE2Conjugate.OscillatingWinding

noncomputable section
namespace JacobiConcrete.Winding
open Real Set AmplitudeChart

/-- A canonical midpoint in one Jacobi period represents the initial phase
τ-p modulo 4K. The travel time is 2p. -/
def windingCellSource (σ U V W : ℝ) (n : ℕ) (s : ℝ×ℝ×ℝ) : Prop :=
  ∃ hk : s.1∈Ioo (0:ℝ) 1,
    let J := core s.1 hk.1 hk.2
    s.2.1∈Ico 0 (4*J.K) ∧ 0<s.2.2 ∧ |s.2.2-2*n*J.K|<J.K ∧
    oscillatingChart J σ (s.2.1-s.2.2) s.2.2=(U,V,W)

private theorem full_turn {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    amplitude k hk.1 hk.2 (4*K k)=2*π := by
  have H := amplitude_half_turns hk 0 2
  rw [amplitude_zero,zero_add,zero_add] at H
  convert H using 2 <;> norm_num

private theorem cell_band {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1) (n : ℕ) :
    |A-n*π|<π/2 ↔ |firstIntegral k A-2*n*K k|<K k := by
  let ρ := A-n*π
  have f : firstIntegral k A=firstIntegral k ρ+2*n*K k := by
    apply (amplitude_strictMono k hk.1 hk.2).injective
    rw [amplitude_half_turns hk,amplitude_integral,amplitude_integral]
    dsimp [ρ];ring
  have negK := integral_half_shift hk (-(π/2))
  rw [show -(π/2)+π=π/2 by ring] at negK
  change K k=firstIntegral k (-(π/2))+2*K k at negK
  have lo : firstIntegral k (-(π/2))= -K k := by linarith
  rw [f,add_sub_cancel_right,abs_lt,abs_lt,←lo]
  exact ((firstIntegral_strictMono k hk.1 hk.2).lt_iff_lt.and
    (firstIntegral_strictMono k hk.1 hk.2).lt_iff_lt).symm

private theorem physical_chart_hit {k τ p U V W σ : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hit : oscillatingChart (core k hk.1 hk.2) σ (τ-p) p=(U,V,W)) :
    let z : V3 := ![amplitude k hk.1 hk.2 p,amplitude k hk.1 hk.2 τ,k]
    oscillatingAmplitudeChart σ z=![U,V,W] := by
  intro z
  have H := oscillating_amplitude_endpoint σ z hk
  dsimp only at H
  rw [show first 0 z=p from integral_amplitude ..,show first 1 z=τ from integral_amplitude ..] at H
  have eq := H.symm.trans hit
  ext i;fin_cases i
  · exact congrArg Prod.fst eq
  · exact congrArg (fun y : ℝ×ℝ×ℝ => y.2.1) eq
  · exact congrArg (fun y : ℝ×ℝ×ℝ => y.2.2) eq

theorem oscillating_open_octant_sources {σ U V W : ℝ} (hs : σ^2=1)
    (u : U≠0) (v : V≠0) (w : W≠0) (n : ℕ) (hn : 0<n) :
    ∃! s, windingCellSource σ U V W n s := by
  have unit {x : ℝ} (h : x≠0) : (sign x)^2=1 := by
    rcases lt_or_gt_of_ne h with a|a
    · rw [sign_of_neg a];norm_num
    · rw [sign_of_pos a];norm_num
  let O := windingOctant (sign U) (sign V) (sign W)
  let t : O := ⟨![U,V,W],rfl,rfl,rfl⟩
  let D := windingCell n 0 (2*π) ∩ oscillatingAmplitudeChart σ ⁻¹' O
  let F := windingCellMap σ n 0 (2*π) O
  obtain ⟨z,hz,uniq⟩ := oscillating_octant_unique hs (unit u) (unit v) (unit w) n hn t
  have val : oscillatingAmplitudeChart σ z=![U,V,W] := congrArg Subtype.val hz
  obtain ⟨off,mid,hk⟩ := z.property.1
  let k := z.val 2
  let p := first 0 z.val
  let τ := first 1 z.val
  have band := (cell_band hk n).mp off
  have kp : 0<K k := (core k hk.1 hk.2).K_pos
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have pp : 0<p := by change 0<firstIntegral k (z.val 0); linarith [(abs_lt.mp band).1,mul_le_mul_of_nonneg_right one kp.le]
  have high : z.val 1<2*π := by
    apply lt_of_le_of_ne mid.2
    intro eq
    apply v
    have H := congrFun val (1:Fin 3)
    change (-σ*_/_)*sin (z.val 1)=V at H
    simpa [eq] using H.symm
  have ap := amplitude_strictMono k hk.1 hk.2
  have invτ : amplitude k hk.1 hk.2 τ=z.val 1 := amplitude_integral ..
  have phase : τ∈Ico 0 (4*K k) := by
    constructor
    · apply ap.le_iff_le.mp;rw [amplitude_zero,invτ];exact mid.1
    · apply ap.lt_iff_lt.mp;rw [invτ,full_turn hk];exact high
  have hit := oscillating_amplitude_endpoint σ z.val hk
  dsimp only at hit
  rw [val] at hit
  refine ⟨(k,τ,p),⟨hk,phase,pp,band,hit⟩,?_⟩
  rintro ⟨j,b,a⟩ ⟨hj,phase',_,band',hit'⟩
  let y : V3 := ![amplitude j hj.1 hj.2 a,amplitude j hj.1 hj.2 b,j]
  have out : oscillatingAmplitudeChart σ y=![U,V,W] := physical_chart_hit hj hit'
  have cell : y∈windingCell n 0 (2*π) := by
    have aj := amplitude_strictMono j hj.1 hj.2
    refine ⟨(cell_band hj n).mpr ?_,⟨?_,?_⟩,hj⟩
    · change |firstIntegral j (amplitude j _ _ a)-_|<_;rwa [integral_amplitude]
    · change 0≤amplitude j _ _ b;exact (amplitude_zero j hj.1 hj.2).symm.le.trans (aj.monotone phase'.1)
    · change amplitude j _ _ b≤2*π;rw [←full_turn hj];exact (aj phase'.2).le
  let y' : D := ⟨y,cell,show oscillatingAmplitudeChart σ y∈O from out ▸ t.property⟩
  have same := congrArg Subtype.val (uniq y' (Subtype.ext out))
  change y=z.val at same
  have coord := congrArg (fun x : V3 => (x 2,first 1 x,first 0 x)) same
  change (j,firstIntegral j (amplitude j _ _ b),firstIntegral j (amplitude j _ _ a))=(k,τ,p) at coord
  simpa only [integral_amplitude] using coord

/-- One canonical source per positive cell for every target in the
finite-heading chart with nonzero W and at least one nonzero spatial coordinate. -/
theorem oscillating_physical_cell_unique {σ U V W : ℝ} (hs : σ^2=1)
    (space : U≠0 ∨ V≠0) (w : W≠0) (n : ℕ) (hn : 0<n) :
    ∃! s, windingCellSource σ U V W n s := by
  by_cases u : U=0
  · subst U
    exact oscillating_uzero_unique_source W (space.resolve_left (by simp)) hs n hn
  by_cases v : V=0
  · subst V
    exact oscillating_vzero_unique_source u hs n hn
  exact oscillating_open_octant_sources hs u v w n hn

/-- Regularity is measured in the same local parameters for the physical
source coordinates (initial phase, travel time, modulus) and the target. -/
theorem oscillating_physical_cell_regular {σ U V W : ℝ} (hs : σ^2=1)
    {n : ℕ} (hn : 0<n) {s : ℝ×ℝ×ℝ} (source : windingCellSource σ U V W n s) :
    ∃ hk : s.1∈Ioo (0:ℝ) 1,
      let a := amplitude s.1 hk.1 hk.2
      let z : V3 := ![a s.2.2,a s.2.1,s.1]
      oscillatingSourceChart z=![s.2.1-s.2.2,2*s.2.2,s.1] ∧
      oscillatingAmplitudeChart σ z=![U,V,W] ∧
      (jacobian oscillatingSourceChart z).det≠0 ∧ (jacobian (oscillatingAmplitudeChart σ) z).det<0 := by
  obtain ⟨hk,_,_,band,hit⟩ := source
  refine ⟨hk,?_⟩
  intro a z
  have off : |a s.2.2-n*π|<π/2 := by
    apply (cell_band hk n).mpr
    dsimp [a];rwa [integral_amplitude]
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have high : π/2≤a s.2.2 := by linarith [(abs_lt.mp off).1,mul_le_mul_of_nonneg_right one pi_pos.le]
  have ca : cos (a s.2.2)≠0 := by
    rw [show a s.2.2=(a s.2.2-n*π)+n*π by ring,cos_add_nat_mul_pi]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (cos_pos_of_mem_Ioo (abs_lt.mp off)).ne'
  refine ⟨?_,physical_chart_hit hk hit,(oscillating_source_jacobian z hk).2,
    oscillating_jacobian_neg σ s.1 (a s.2.2) (a s.2.1) hk high ca hs⟩
  unfold oscillatingSourceChart
  rw [show first 0 z=s.2.2 from integral_amplitude ..,show first 1 z=s.2.1 from integral_amplitude ..]
  rfl

/-- Among all integer translates of the principal heading interval, the
lifted heading of this source belongs exactly to the translate indexed by -σn. -/
theorem oscillating_physical_cell_winding {σ : ℤ} (sign : σ=1 ∨ σ= -1)
    {n : ℕ} {U V W : ℝ} {s : ℝ×ℝ×ℝ} (source : windingCellSource σ U V W n s) :
    ∃ hk : s.1∈Ioo (0:ℝ) 1, ∀ ℓ : ℤ,
      let a := amplitude s.1 hk.1 hk.2
      (∃ θ∈Ioo (-π) π, (σ:ℝ)*(a (s.2.1-s.2.2)-a (s.2.1+s.2.2))=θ+(ℓ:ℝ)*(2*π)) ↔
      ℓ= -σ*(n:ℤ) := by
  obtain ⟨hk,_,_,band,_⟩ := source
  refine ⟨hk,?_⟩
  intro ℓ a
  let r := s.2.2-2*n*K s.1
  let θ := (σ:ℝ)*(a (s.2.1-r)-a (s.2.1+r))
  have small := oscillating_residual_range hk s.2.1 (r:=r) band
  have inside : θ∈Ioo (-π) π := by
    rcases sign with h|h <;> dsimp only [θ] <;> rw [h] <;> norm_num <;>
      constructor <;> linarith [small.1,small.2]
  have p : 2*(n:ℝ)*K s.1+r=s.2.2 := by dsimp [r];ring
  have iff' (b : ℝ) (hb : b∈Ioo (-π) π) := oscillating_winding_iff hk n s.2.1 (r:=r) band hb sign ℓ
  constructor
  · rintro ⟨b,hb,h⟩
    have H := iff' b hb
    dsimp only at H
    rw [p] at H
    exact (H.mp h).2
  · intro label
    have H := iff' θ inside
    dsimp only at H
    rw [p] at H
    exact ⟨θ,inside,H.mpr ⟨rfl,label⟩⟩

/-- The positive-cell lemma in initial phase, travel time and modulus.
The midpoint is represented in [0,4K), so each phase class is counted once. -/
theorem oscillating_positive_cell {σ : ℤ} (orientation : σ=1 ∨ σ= -1) {U V W : ℝ}
    (space : U≠0 ∨ V≠0) (w : W≠0) (n : ℕ) (hn : 0<n) :
    ∃! y : V3, windingCellSource σ U V W n (y 2,y 0+y 1/2,y 1/2) ∧
      ∃ hk : y 2∈Ioo (0:ℝ) 1,
        let a := amplitude (y 2) hk.1 hk.2
        let z : V3 := ![a (y 1/2),a (y 0+y 1/2),y 2]
        oscillatingSourceChart z=y ∧ oscillatingAmplitudeChart σ z=![U,V,W] ∧
        (jacobian oscillatingSourceChart z).det≠0 ∧ (jacobian (oscillatingAmplitudeChart σ) z).det<0 ∧
        ∀ ℓ : ℤ, (∃ θ∈Ioo (-π) π, (σ:ℝ)*(a (y 0)-a (y 0+y 1))=θ+(ℓ:ℝ)*(2*π)) ↔ ℓ= -σ*(n:ℤ) := by
  have sign : (σ:ℝ)^2=1 := by rcases orientation with h|h <;> rw [h] <;> norm_num
  obtain ⟨s,source,unique⟩ := oscillating_physical_cell_unique sign space w n hn
  let y : V3 := ![s.2.1-s.2.2,2*s.2.2,s.1]
  have half : y 1/2=s.2.2 := by change 2*s.2.2/2=_;ring
  have mid : y 0+y 1/2=s.2.1 := by rw [half];exact sub_add_cancel ..
  have last : y 0+y 1=s.2.1+s.2.2 := by change s.2.1-s.2.2+2*s.2.2=_;ring
  refine ⟨y,⟨by rw [mid,half];exact source,?_⟩,?_⟩
  · obtain ⟨hk,src,hit,reg,neg⟩ := oscillating_physical_cell_regular sign hn source
    obtain ⟨_,label⟩ := oscillating_physical_cell_winding orientation source
    refine ⟨hk,?_⟩
    dsimp only
    rw [mid,half,last]
    exact ⟨src,hit,reg,neg,label⟩
  · rintro x ⟨h,_⟩
    have eq := unique _ h
    have k := congrArg Prod.fst eq
    have m := congrArg (fun t : ℝ×ℝ×ℝ => t.2.1) eq
    have p := congrArg (fun t : ℝ×ℝ×ℝ => t.2.2) eq
    change x 0+x 1/2=s.2.1 at m
    change x 1/2=s.2.2 at p
    ext i;fin_cases i
    · change x 0=s.2.1-s.2.2;linarith
    · change x 1=2*s.2.2;linarith
    · exact k

/-- For a nonzero winding, count simultaneously over all oscillating cells,
both orientations and their canonical phase representatives. -/
theorem oscillating_nonzero_winding_count {U V W : ℝ} (space : U≠0 ∨ V≠0) (w : W≠0)
    {ℓ : ℤ} (nonzero : ℓ≠0) :
    ∃! q : ℤ×ℕ×(ℝ×ℝ×ℝ),
      let σ := q.1
      let n := q.2.1
      let s := q.2.2
      (σ=1 ∨ σ= -1) ∧ windingCellSource σ U V W n s ∧
        ∃ hk : s.1∈Ioo (0:ℝ) 1, ∃ θ∈Ioo (-π) π,
          let a := amplitude s.1 hk.1 hk.2
          (σ:ℝ)*(a (s.2.1-s.2.2)-a (s.2.1+s.2.2))=θ+(ℓ:ℝ)*(2*π) := by
  let σ := -ℓ.sign
  have orient : σ=1 ∨ σ= -1 := by
    rcases lt_or_gt_of_ne nonzero with h|h
    · simp [σ,Int.sign_eq_neg_one_of_neg h]
    · simp [σ,Int.sign_eq_one_of_pos h]
  have sq : (σ:ℝ)^2=1 := by rcases orient with h|h <;> rw [h] <;> norm_num
  have label : ℓ= -σ*(ℓ.natAbs:ℤ) := by
    dsimp [σ];rw [neg_neg,Int.natCast_natAbs]
    rcases lt_or_gt_of_ne nonzero with h|h
    · simp [Int.sign_eq_neg_one_of_neg h,abs_of_neg h]
    · simp [Int.sign_eq_one_of_pos h,abs_of_pos h]
  obtain ⟨s,source,unique⟩ := oscillating_physical_cell_unique sq space w ℓ.natAbs (Int.natAbs_pos.mpr nonzero)
  obtain ⟨hk,wind⟩ := oscillating_physical_cell_winding orient source
  refine ⟨(σ,ℓ.natAbs,s),⟨orient,source,hk,(wind ℓ).mpr label⟩,?_⟩
  rintro ⟨sign,n,j⟩ ⟨hs,hj,k,b,hb,lift⟩
  have src := hj
  obtain ⟨_,_,_,band,_⟩ := src
  change |j.2.2-2*n*K j.1|<K j.1 at band
  have eq := oscillating_winding_cell_unique k n (j.2.1-j.2.2) (2*j.2.2) b
    (by simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] using band) hb hs nonzero
  have sum : j.2.1-j.2.2+2*j.2.2=j.2.1+j.2.2 := by ring
  rw [sum] at eq
  obtain ⟨rfl,rfl⟩ := eq lift
  exact Prod.ext rfl (Prod.ext rfl (unique j hj))

end JacobiConcrete.Winding
