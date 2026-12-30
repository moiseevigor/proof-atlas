import SE2Conjugate.OscillatingOctantMargins
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

noncomputable section
namespace JacobiConcrete.Winding
open Real Set AmplitudeChart

/-- Finite cell in unwrapped amplitude, midpoint amplitude and modulus. -/
def windingCell (n : ℕ) (l h : ℝ) : Set V3 :=
  {z | |z 0-n*π|<π/2 ∧ z 1∈Icc l h ∧ z 2∈Ioo 0 1}

private theorem chart_continuous (n : ℕ) (l h σ : ℝ) :
    ContinuousOn (oscillatingAmplitudeChart σ) (windingCell n l h) := by
  intro z hz
  obtain ⟨off,_,hk⟩ := hz
  have cp := cos_pos_of_mem_Ioo (abs_lt.mp off)
  have ca : cos (z 0)≠0 := by
    have eq : z 0=z 0-n*π+n*π := by ring
    conv_lhs => rw [eq,cos_add_nat_mul_pi]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) cp.ne'
  have df : DifferentiableAt ℝ (oscillatingAmplitudeChart σ) z := by
    have dF := (first_strict 0 z hk.1 hk.2).differentiableAt
    have dE := (second_strict 0 z hk.1 hk.2).differentiableAt
    have den := mul_ne_zero hk.1.ne' ca
    have r0 := (radicand_pos (z 2) hk.1 hk.2 (z 0)).ne'
    have r1 := (radicand_pos (z 2) hk.1 hk.2 (z 1)).ne'
    apply differentiableAt_pi.mpr
    intro i; fin_cases i
    · change DifferentiableAt ℝ (fun x : V3 => (first 0 x-second 0 x)/x 2*(cos (x 1)/cos (x 0))) z
      fun_prop (disch := first | assumption | exact hk.1.ne')
    · change DifferentiableAt ℝ (fun x : V3 => -σ*(x 2^2*cos (x 0)*sin (x 0)+speed (x 2) (x 0)*(first 0 x-second 0 x))/(x 2*cos (x 0))*sin (x 1)) z
      unfold speed; fun_prop (disch := assumption)
    · change DifferentiableAt ℝ (fun x : V3 => -σ*tan (x 0)*speed (x 2) (x 1)) z
      simp only [speed,tan_eq_sin_div_cos];fun_prop (disch := assumption)
  exact df.continuousAt.continuousWithinAt

/-- The closed envelope is common to every source above a target rectangle. -/
theorem oscillating_cell_envelope {m M σ : ℝ} (hm : 0<m) (hM : m≤M) (hs : σ^2=1)
    (n : ℕ) (hn : 0<n) (l h : ℝ) :
    ∃ B : Set V3, IsCompact B ∧ B⊆windingCell n l h ∧
      ∀ z∈windingCell n l h, (∀ i, |oscillatingAmplitudeChart σ z i|∈Icc m M) → z∈B := by
  obtain ⟨ε,ep,b,b1,r,r1,bounds⟩ := oscillating_octant_uniform_margins hm hM n hn
  let L : V3 := ![n*π-r,l,ε]
  let R : V3 := ![n*π+r,h,b]
  refine ⟨Icc L R,isCompact_Icc,?_,?_⟩
  · intro z hz
    have lo : n*π-r≤z 0 := hz.1 0
    have hi : z 0≤n*π+r := hz.2 0
    exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,⟨hz.1 1,hz.2 1⟩,
      ⟨ep.trans_le (hz.1 2),lt_of_le_of_lt (hz.2 2) b1⟩⟩
  · intro z hz box
    obtain ⟨off,mid,hk⟩ := hz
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
    have H := bounds hk hs pp band hit (box 0) (box 1) (box 2)
    have offset : |ρ|≤r := by
      have t := H.2.1.2
      change |amplitude k _ _ (p-2*n*K k)|≤r at t
      rwa [residual,amplitude_integral] at t
    obtain ⟨a,c⟩ := abs_le.mp offset
    dsimp [ρ] at a c
    constructor
    · intro i;fin_cases i
      · change n*π-r≤z 0;linarith
      · exact mid.1
      · exact H.1.1
    · intro i;fin_cases i
      · change z 0≤n*π+r;linarith
      · exact mid.2
      · exact H.1.2

/-- In a positive winding cell the inverse image of every compact set
of targets off the coordinate planes is compact. -/
theorem oscillating_octant_compact_preimage {σ : ℝ} (hs : σ^2=1) (n : ℕ) (hn : 0<n)
    (l h : ℝ) (T : Set V3) (compact : IsCompact T) (off : ∀ x∈T, ∀ i, x i≠0) :
    IsCompact (windingCell n l h ∩ oscillatingAmplitudeChart σ ⁻¹' T) := by
  rcases T.eq_empty_or_nonempty with empty|ne
  · simp [empty]
  let small := fun x : V3 => min |x 0| (min |x 1| |x 2|)
  let large := fun x : V3 => max |x 0| (max |x 1| |x 2|)
  have cs : Continuous small := by dsimp [small];fun_prop
  have cl : Continuous large := by dsimp [large];fun_prop
  obtain ⟨u,hu,low⟩ := compact.exists_isMinOn ne cs.continuousOn
  obtain ⟨v,hv,high⟩ := compact.exists_isMaxOn ne cl.continuousOn
  have box {x} (hx : x∈T) (i : Fin 3) : |x i|∈Icc (small u) (large v) := by
    constructor
    · apply (low hx).trans
      dsimp [small];fin_cases i <;> simp
    · apply le_trans _ (high hx)
      dsimp [large];fin_cases i <;> simp
  have hm : 0<small u := lt_min (abs_pos.mpr (off u hu 0))
    (lt_min (abs_pos.mpr (off u hu 1)) (abs_pos.mpr (off u hu 2)))
  obtain ⟨B,hB,inside,all⟩ := oscillating_cell_envelope hm ((box hu 0).1.trans (box hu 0).2) hs n hn l h
  have eq : windingCell n l h ∩ oscillatingAmplitudeChart σ ⁻¹' T=B ∩ oscillatingAmplitudeChart σ ⁻¹' T :=
    Set.ext (fun z => ⟨fun hz => ⟨all z hz.1 (box hz.2),hz.2⟩,fun hz => ⟨inside hz.1,hz.2⟩⟩)
  rw [eq]
  exact hB.of_isClosed_subset (((chart_continuous n l h σ).mono inside).preimage_isClosed_of_isClosed
    hB.isClosed compact.isClosed) inter_subset_left

/-- Actual endpoint map of the cell restricted to a chosen target region. -/
def windingCellMap (σ : ℝ) (n : ℕ) (l h : ℝ) (O : Set V3) :
    ↥(windingCell n l h ∩ oscillatingAmplitudeChart σ ⁻¹' O) → O :=
  fun z => ⟨oscillatingAmplitudeChart σ z.val,z.property.2⟩

/-- The finite-cell endpoint map is proper over each target octant. -/
theorem oscillating_octant_proper {σ : ℝ} (hs : σ^2=1) (n : ℕ) (hn : 0<n)
    (l h : ℝ) (O : Set V3) (off : ∀ x∈O, ∀ i, x i≠0) :
    IsProperMap (windingCellMap σ n l h O) := by
  let f := oscillatingAmplitudeChart σ
  let D := windingCell n l h ∩ f ⁻¹' O
  let F := windingCellMap σ n l h O
  apply isProperMap_iff_isCompact_preimage.mpr
  constructor
  · have c : Continuous (fun z : D => f z.val) :=
      continuousOn_iff_continuous_domRestrict.mp ((chart_continuous n l h σ).mono inter_subset_left)
    exact c.subtype_mk _
  · intro T hT
    let B : Set V3 := Subtype.val '' T
    have cap : IsCompact B := hT.image continuous_subtype_val
    have sub : B⊆O := by rintro x ⟨v,_,rfl⟩;exact v.property
    have comp := oscillating_octant_compact_preimage hs n hn l h B cap (fun x hx => off x (sub hx))
    apply Subtype.isCompact_iff.mpr
    change IsCompact (Subtype.val '' (F ⁻¹' T))
    have eq : Subtype.val '' (F ⁻¹' T)=windingCell n l h ∩ f ⁻¹' B := by
      ext z
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨v.property.1,⟨F v,hv,rfl⟩⟩
      · rintro ⟨hz,t,ht,eq⟩
        have hO : f z∈O := eq ▸ t.property
        let v : D := ⟨z,hz,hO⟩
        have same : F v=t := Subtype.ext eq.symm
        exact ⟨v,show F v∈T from same ▸ ht,rfl⟩
    rwa [eq]

/-- Each prescribed octant has a nonempty, relatively closed image
for the actual endpoint map in a positive cell. -/
theorem oscillating_octant_closed_image {σ u v w : ℝ} (hs : σ^2=1)
    (hu : u^2=1) (hv : v^2=1) (hw : w^2=1) (n : ℕ) (hn : 0<n) :
    let O : Set V3 := {x | Real.sign (x 0)=u ∧ Real.sign (x 1)=v ∧ Real.sign (x 2)=w}
    let F := windingCellMap σ n 0 (2*π) O
    (range F).Nonempty ∧ IsClosed (range F) := by
  intro O F
  have off : ∀ x∈O, ∀ i, x i≠0 := by
    intro x hx i
    obtain ⟨a,b,c⟩ := hx
    fin_cases i
    · intro z;change x 0=0 at z;rw [z,Real.sign_zero] at a; nlinarith
    · intro z;change x 1=0 at z;rw [z,Real.sign_zero] at b; nlinarith
    · intro z;change x 2=0 at z;rw [z,Real.sign_zero] at c; nlinarith
  have proper := oscillating_octant_proper hs n hn 0 (2*π) O off
  refine ⟨?_,by simpa only [image_univ] using proper.isClosedMap univ isClosed_univ⟩
  let k : ℝ := 1/2
  have hk : k∈Ioo (0:ℝ) 1 := by constructor <;> norm_num [k]
  have quarter : π/4∈Ioo (0:ℝ) (π/2) := ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  obtain ⟨τ,p,phase,pp,band,_,_,_,sx,sy,sw⟩ :=
    oscillating_octant_realization hk hs hu hv hw quarter quarter n hn
  let z : V3 := ![amplitude k hk.1 hk.2 p,amplitude k hk.1 hk.2 τ,k]
  have ap := amplitude_strictMono k hk.1 hk.2
  have a0 := amplitude_zero k hk.1 hk.2
  have a4 : amplitude k hk.1 hk.2 (4*K k)=2*π := by
    have H := amplitude_half_turns hk 0 2
    rw [a0,zero_add,zero_add] at H
    convert H using 2 <;> norm_num
  let X := oscillatingChart (core k hk.1 hk.2) σ (τ-p) p
  have offset := (oscillating_octant_coordinates hk hs n pp band (U:=X.1) (V:=X.2.1) (W:=X.2.2) rfl).1
  have A : amplitude k hk.1 hk.2 p=amplitude k hk.1 hk.2 (p-2*n*K k)+n*π := by
    convert amplitude_half_turns hk (p-2*n*K k) n using 2;ring
  have dom : z∈windingCell n 0 (2*π) := by
    refine ⟨?_,⟨?_,?_⟩,hk⟩
    · change |amplitude k _ _ p-n*π|<π/2;rw [A,add_sub_cancel_right];exact abs_lt.mpr offset
    · change 0≤amplitude k _ _ τ;exact a0.symm.le.trans (ap.monotone phase.1)
    · change amplitude k _ _ τ≤2*π;rw [←a4];exact (ap phase.2).le
  have hit := oscillating_amplitude_endpoint σ z hk
  dsimp only at hit
  rw [show first 0 z=p from integral_amplitude ..,show first 1 z=τ from integral_amplitude ..] at hit
  have mem : oscillatingAmplitudeChart σ z∈O := by
    refine ⟨?_,?_,?_⟩
    · exact (congrArg (fun q : ℝ×ℝ×ℝ => Real.sign q.1) hit).symm.trans sx
    · exact (congrArg (fun q : ℝ×ℝ×ℝ => Real.sign q.2.1) hit).symm.trans sy
    · exact (congrArg (fun q : ℝ×ℝ×ℝ => Real.sign q.2.2) hit).symm.trans sw
  exact ⟨F ⟨z,dom,mem⟩,⟨⟨z,dom,mem⟩,rfl⟩⟩

end JacobiConcrete.Winding
