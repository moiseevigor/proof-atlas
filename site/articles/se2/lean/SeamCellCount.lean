import SE2Conjugate.SeamUpper
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Analysis.Asymptotics.Lemmas
noncomputable section
open Real Set
open scoped Classical
namespace JacobiConcrete.Seam

private def level (D : Set ℝ) (f : ℝ → ℝ) (R : ℝ) := {m | m∈D ∧ f m=R}

private theorem level_card {D V : Set ℝ} {f : ℝ → ℝ} (h : BijOn f D V) (R : ℝ) :
    (level D f R).encard = if R∈V then 1 else 0 := by
  classical
  split_ifs with hR
  · obtain ⟨x,hx,he⟩ := h.surjOn hR
    have e : level D f R={x} := by
      ext y
      exact ⟨fun hy => h.injOn hy.1 hx (hy.2.trans he.symm), fun hy => (mem_singleton_iff.mp hy) ▸ ⟨hx,he⟩⟩
    simp [e]
  · have e : level D f R=∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hR (hx.2 ▸ h.mapsTo hx.1)
    simp [e]

private def joinPoint (s R : ℝ) (n : ℕ) : Set (Bool × ℝ) :=
  if joinRadius n s=R then {(true,s^2)} else ∅

/-- A modulus in the open interval carries its branch tag. At the closed
lower endpoint the two phases agree and only the long tag represents it. -/
def cellParameters (s R : ℝ) (n : ℕ) : Set (Bool × ℝ) :=
  (Prod.mk false '' level (Ioo (s^2) 1) (shortRadius n s) R ∪
    Prod.mk true '' level (Ioo (s^2) 1) (longRadius n s) R) ∪ joinPoint s R n

private theorem parameters_card (s R : ℝ) (n : ℕ) :
    (cellParameters s R n).encard = (level (Ioo (s^2) 1) (shortRadius n s) R).encard +
      (level (Ioo (s^2) 1) (longRadius n s) R).encard + (if joinRadius n s=R then 1 else 0) := by
  classical
  have tags (A B : Set ℝ) : Disjoint (Prod.mk false '' A) (Prod.mk true '' B) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,e⟩
    cases e
  have inj (b : Bool) : Function.Injective (Prod.mk b : ℝ → Bool × ℝ) := fun _ _ h => congrArg Prod.snd h
  unfold cellParameters joinPoint
  split_ifs with h
  · rw [encard_union_eq,encard_union_eq (tags _ _),(inj false).encard_image,(inj true).encard_image,encard_singleton]
    refine disjoint_left.mpr ?_
    rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) he
    · cases mem_singleton_iff.mp he
    · have eq := congrArg Prod.snd (mem_singleton_iff.mp he)
      exact hx.1.1.ne (by simpa using eq.symm)
  · simp [encard_union_eq (tags _ _),(inj false).encard_image,(inj true).encard_image]

/-- The two open zero-index ranges meet at a single closed join and leave
the finite limiting radius 2Q unattained. -/
theorem zero_parameter_count {s : ℝ} (hs : 0<s) (hs1 : s<1) (R : ℝ) :
    (cellParameters s R 0).encard = if 2*(artanh s-s)<R then 1 else 0 := by
  rw [parameters_card,level_card (zero_short_range hs hs1),level_card (long_range hs hs1 0)]
  have hdom : s^2 < 1 := by nlinarith
  obtain ⟨m,hm⟩ := nonempty_Ioo.mpr hdom
  have H := (zero_short_range hs hs1).mapsTo hm
  have hQ := H.1.trans H.2
  simp only [mem_Ioo,mem_Ioi]
  split_ifs <;> first | rfl | norm_num
  all_goals exfalso; grind

private theorem split_level {a c b R : ℝ} {f : ℝ → ℝ} (hc : c∈Ioo a b) :
    (level (Ioo a b) f R).encard = (level (Ioo a c) f R).encard +
      (if f c=R then 1 else 0) + (level (Ioo c b) f R).encard := by
  classical
  let C : Set ℝ := if f c=R then {c} else ∅
  have parts : level (Ioo a b) f R=(level (Ioo a c) f R ∪ C) ∪ level (Ioo c b) f R := by
    ext x; simp only [level,mem_ofPred_eq,mem_Ioo,mem_union,C]
    split_ifs <;> simp only [mem_singleton_iff,notMem_empty,or_false] <;> grind
  have dis1 : Disjoint (level (Ioo a c) f R) C := by
    apply disjoint_left.mpr; intro x hx hC
    dsimp [C] at hC; split_ifs at hC <;> simp_all [level]
  have dis2 : Disjoint (level (Ioo a c) f R ∪ C) (level (Ioo c b) f R) := by
    refine disjoint_left.mpr ?_
    rintro x (hx|hC) hy
    · exact lt_asymm hx.1.2 hy.1.1
    · dsimp [C] at hC; split_ifs at hC <;> simp_all [level]
  rw [parts,encard_union_eq dis2,encard_union_eq dis1]
  dsimp [C]; split_ifs <;> simp

theorem positive_parameter_count {s c : ℝ} (hs : 0<s) (hs1 : s<1) {n : ℕ} (hn : 0<n)
    (hc : c∈Ioo (s^2) 1) (hmin : IsMinOn (shortRadius n s) (Ioo (s^2) 1) c) (R : ℝ) :
    (cellParameters s R n).encard =
      if R<shortRadius n s c then 0 else if R=shortRadius n s c then 1 else 2 := by
  obtain ⟨z,hz,hzm,left,right⟩ := positive_short_ranges hs hs1 hn
  have eq := minimum_unique hs hs1 n hz hc hzm hmin
  subst z
  have H := minimum_below_join hs hs1 hn hc hmin
  change shortRadius n s c < joinRadius n s at H
  rw [parameters_card,split_level hc,level_card left,level_card right,level_card (long_range hs hs1 n)]
  simp only [mem_Ioo,mem_Ioi]
  split_ifs <;> first | rfl | norm_num
  all_goals exfalso; grind

private theorem tag_iff (s R m : ℝ) (n : ℕ) (b : Bool) :
    (b,m)∈cellParameters s R n ↔
      (m∈Ioo (s^2) 1 ∧ (if b then longRadius n s m else shortRadius n s m)=R) ∨
      (m=s^2 ∧ b=true ∧ joinRadius n s=R) := by
  cases b <;> simp [cellParameters,joinPoint,level,Set.mem_image]; grind

private def phase (s k : ℝ) (b : Bool) := if b then quarterPhase s k else 2*K k-quarterPhase s k
private def clock (k ψ : ℝ) (n : ℕ) := k*(4*K k-2*ψ)+n*(4*(k*K k))

/-- The actual modulus, normalized initial phase and positive physical
travel time, tested against the endpoint rather than the branch formulas. -/
def cellSources (s R : ℝ) (n : ℕ) : Set (ℝ × ℝ × ℝ) := {p |
  ∃ hk : p.1∈Ioo (0:ℝ) 1,
    let J := core p.1 hk.1 hk.2
    let ψ := p.2.1
    let t := p.2.2
    (ψ∈Ico 0 (4*J.K) ∧ 0<t ∧ J.periodCount t=n ∧ J.transverse ψ t=0 ∧
     J.toJacobiFull.endpointTheta ψ t=2*arcsin s) ∧ J.radius 1 ψ t=R}

private theorem radius_tag {k s : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hs : 0<s) (hsk : s<k)
    (n : ℕ) (b : Bool) :
    let J := core k hk.1 hk.2
    J.radius 1 (phase s k b) (clock k (phase s k b) n) =
      (if b then longRadius n s (k^2) else shortRadius n s (k^2)) := by
  obtain ⟨hl,hr⟩ := radii_via_integral hk hs hsk n
  cases b
  · change _=shortRadius n s (k^2)
    unfold shortRadius cellDrift; rw [sqrt_sq hk.1.le]; exact hr
  · change _=longRadius n s (k^2)
    unfold longRadius cellDrift; rw [sqrt_sq hk.1.le]; exact hl


private theorem join_eq {s : ℝ} (hs : 0<s) (hs1 : s<1) (n : ℕ) :
    let J := core s hs hs1
    J.radius 1 (phase s s true) (clock s (phase s s true) n) = joinRadius n s := by
  have E := collision_radius ⟨hs,hs1⟩ n
  have D : (core s hs hs1).driftLength=Floquet.length s := by
    change 4*(K s-(full s hs hs1).E)=_
    rw [full_E]; rfl
  exact E.trans (congrArg ((n+1/2 : ℝ)*·) D)

def decode (s : ℝ) (n : ℕ) (p : Bool × ℝ) : ℝ × ℝ × ℝ :=
  let k := √p.2
  let ψ := phase s k p.1
  (k,ψ,clock k ψ n)

private theorem classify {s k ψ t R : ℝ} (hs : 0<s) (hs1 : s<1) (hk : k∈Ioo (0:ℝ) 1) (n : ℕ) :
    (k,ψ,t)∈cellSources s R n ↔
      ∃ b : Bool, (b,k^2)∈cellParameters s R n ∧ ψ=phase s k b ∧ t=clock k ψ n := by
  let J := core k hk.1 hk.2
  constructor
  · rintro ⟨_,H,hr⟩
    have hz := H.2.2.2.1
    have hθ := H.2.2.2.2
    have hne : J.toJacobiFull.endpointTheta ψ t≠0 := by
      rw [hθ]; exact (mul_pos (by norm_num) (arcsin_pos.mpr hs)).ne'
    have h2 := (J.seam_half_heading ψ t hz hne).2.2
    have ha : J.toJacobiFull.rotationAngle ψ=arcsin s := by linarith
    have hsin := congrArg sin ha
    rw [J.toJacobiFull.sin_rotationAngle,sin_arcsin (by linarith) hs1.le] at hsin
    have hsk : s≤k := by
      change k*J.s ψ=s at hsin
      rw [← hsin]; simpa using mul_le_mul_of_nonneg_left ((le_abs_self _).trans (J.abs_s_le_one ψ)) hk.1.le
    obtain ⟨hc,ht⟩ := (source_cases hk hs hsk n ψ t).1 H
    have time : t=clock k ψ n := ht
    rcases hsk.eq_or_lt with rfl | lt
    · have eq := (quarter_spec hk hs le_rfl).2.2.mpr rfl
      have hp : ψ=phase s s true := by
        change ψ=quarterPhase s s; rcases hc with h|h
        · exact h
        · rw [h,eq]; ring
      refine ⟨true,(tag_iff _ _ _ _ _).2 (Or.inr ⟨rfl,rfl,?_⟩),hp,time⟩
      rw [← join_eq hs hs1 n,← hp,← time]; exact hr
    · obtain ⟨b,hb⟩ : ∃ b : Bool, ψ=phase s k b := hc.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
      refine ⟨b,(tag_iff _ _ _ _ _).2 (Or.inl ⟨⟨by nlinarith [sq_lt_sq' (by linarith : -k<s) lt],by nlinarith [hk.1,hk.2]⟩,?_⟩),hb,time⟩
      rw [← radius_tag hk hs lt n b,← hb,← time]; exact hr
  · rintro ⟨b,hb,hp,ht⟩
    have T := (tag_iff _ _ _ _ _).1 hb
    have hsk : s≤k := by
      rcases T with ⟨h,_⟩|⟨h,_,_⟩
      · nlinarith [h.1,hk.1]
      · nlinarith [hk.1]
    refine ⟨hk,(source_cases hk hs hsk n ψ t).2 ⟨?_,ht⟩,?_⟩
    · cases b; exact Or.inr hp; exact Or.inl hp
    · rcases T with ⟨h,hR⟩ | ⟨h,rfl,hR⟩
      · have lt : s<k := by nlinarith [h.1,hk.1]
        rw [ht,hp]; exact (radius_tag hk hs lt n b).trans hR
      · have eq : k=s := by nlinarith [hk.1,hs]
        subst k; rw [ht,hp]; exact (join_eq hs hs1 n).trans hR

theorem parameter_source_bijection {s : ℝ} (hs : 0<s) (hs1 : s<1) (R : ℝ) (n : ℕ) :
    BijOn (decode s n) (cellParameters s R n) (cellSources s R n) := by
  have dom {b : Bool} {m : ℝ} (h : (b,m)∈cellParameters s R n) :
      s^2 ≤ m ∧ m<1 := by
    rcases (tag_iff _ _ _ _ _).1 h with ⟨H,_⟩|⟨rfl,_,_⟩
    · exact ⟨H.1.le,H.2⟩
    · exact ⟨le_rfl,by nlinarith⟩
  have root {m : ℝ} (h : s^2 ≤ m ∧ m<1) : √m∈Ioo (0:ℝ) 1 :=
    ⟨sqrt_pos.mpr ((sq_pos_of_pos hs).trans_le h.1),by simpa using sqrt_lt_sqrt ((sq_nonneg s).trans h.1) h.2⟩
  constructor
  · rintro ⟨b,m⟩ h
    apply (classify hs hs1 (root (dom h)) n).2
    exact ⟨b,by rwa [sq_sqrt ((sq_nonneg s).trans (dom h).1)],rfl,rfl⟩
  constructor
  · rintro ⟨b,m⟩ h ⟨d,v⟩ hv he
    have H := congrArg Prod.fst he
    change √m=√v at H
    have e : m=v := (sq_sqrt ((sq_nonneg s).trans (dom h).1)).symm.trans
      ((congrArg (fun x : ℝ => x^2) H).trans (sq_sqrt ((sq_nonneg s).trans (dom hv).1)))
    subst v
    have P := congrArg (fun p : ℝ×ℝ×ℝ => p.2.1) he
    change phase s (√m) b=phase s (√m) d at P
    have hk := root (dom h)
    rcases (dom h).1.eq_or_lt with E|E
    · have joinTag {j : Bool} (hj : (j,m)∈cellParameters s R n) : j=true := by
        rcases (tag_iff _ _ _ _ _).1 hj with ⟨hh,_⟩|⟨_,hh,_⟩
        · exact (hh.1.ne E).elim
        · exact hh
      rw [joinTag h,joinTag hv]
    · have lt : s<√m := by nlinarith [sq_sqrt ((sq_nonneg s).trans E.le),hk.1]
      have ne : quarterPhase s (√m) ≠ K (√m) := fun hh => lt.ne ((quarter_spec hk hs lt.le).2.2.mp hh)
      cases b <;> cases d <;> try rfl
      all_goals exfalso; apply ne; simp [phase] at P; linarith
  · rintro ⟨k,ψ,t⟩ h
    have hk := h.choose
    obtain ⟨b,hb,hp,ht⟩ := (classify hs hs1 hk n).1 h
    refine ⟨(b,k^2),hb,?_⟩
    simp only [decode,sqrt_sq hk.1.le]
    rw [← hp,← ht]

theorem source_parameter_card {s : ℝ} (hs : 0<s) (hs1 : s<1) (R : ℝ) (n : ℕ) :
    (cellSources s R n).encard=(cellParameters s R n).encard := by
  have h := parameter_source_bijection hs hs1 R n
  rw [← h.image_eq,h.injOn.encard_image]

theorem zero_source_count {s : ℝ} (hs : 0<s) (hs1 : s<1) (R : ℝ) :
    (cellSources s R 0).encard=if 2*(artanh s-s)<R then 1 else 0 := by
  rw [source_parameter_card hs hs1,zero_parameter_count hs hs1]

theorem positive_source_count {s c : ℝ} (hs : 0<s) (hs1 : s<1) {n : ℕ} (hn : 0<n)
    (hc : c∈Ioo (s^2) 1) (hmin : IsMinOn (shortRadius n s) (Ioo (s^2) 1) c) (R : ℝ) :
    (cellSources s R n).encard=
      if R<shortRadius n s c then 0 else if R=shortRadius n s c then 1 else 2 := by
  rw [source_parameter_card hs hs1,positive_parameter_count hs hs1 hn hc hmin]

def threshold (n : ℕ) (s : ℝ) := sInf (shortRadius n s '' Ioo (s^2) 1)

theorem threshold_attained {s : ℝ} (hs : 0<s) (hs1 : s<1) {n : ℕ} (hn : 0<n) :
    ∃ c∈Ioo (s^2) 1, IsMinOn (shortRadius n s) (Ioo (s^2) 1) c ∧ threshold n s=shortRadius n s c := by
  obtain ⟨c,⟨hc,hmin⟩,_⟩ := exists_unique_minimum hs hs1 hn
  refine ⟨c,hc,hmin,IsLeast.csInf_eq ⟨⟨c,hc,rfl⟩,?_⟩⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hmin hy

private theorem cells_disjoint (s R : ℝ) {n j : ℕ} (hne : n≠j) :
    Disjoint (cellSources s R n) (cellSources s R j) := by
  refine disjoint_left.mpr ?_
  rintro p ⟨hk,H,_⟩ ⟨_,J,_⟩
  exact hne (H.2.2.1.symm.trans J.2.2.1)

private theorem tier_count {s R : ℝ} {D : Set ℕ} (hd : D.Finite) (k : ℕ)
    (h : ∀ n∈D, (cellSources s R n).encard=k) :
    (⋃ n∈D,cellSources s R n).encard = k*D.ncard := by
  rw [hd.encard_biUnion (fun _ _ _ _ hij => cells_disjoint s R hij),
    finsum_mem_congr rfl h,finsum_mem_eq_finite_toFinset_sum _ hd]
  simp [mul_comm,Set.ncard_eq_toFinset_card D hd]

/-- The cardinality formula for all positive-time canonical rotating
sources on the positive half-heading ray; the integer period count is
recovered from each source's physical time. -/
theorem seam_count {s : ℝ} (hs : 0<s) (hs1 : s<1) (R : ℝ) :
    (⋃ n,cellSources s R n).encard = (if 2*(artanh s-s)<R then 1 else 0) +
      2*({n : ℕ | 0<n ∧ threshold n s<R}.ncard : ℕ) +
      ({n : ℕ | 0<n ∧ threshold n s=R}.ncard : ℕ) := by
  classical
  let B := {n : ℕ | 0<n ∧ threshold n s<R}
  let E := {n : ℕ | 0<n ∧ threshold n s=R}
  let U (D : Set ℕ) := ⋃ n∈D,cellSources s R n
  have count {n : ℕ} (hn : 0<n) : (cellSources s R n).encard =
      if R<threshold n s then 0 else if R=threshold n s then 1 else 2 := by
    obtain ⟨c,hc,hmin,eq⟩ := threshold_attained hs hs1 hn
    rw [eq,positive_source_count hs hs1 hn hc hmin]
  have finite : {n : ℕ | 0<n ∧ threshold n s≤R}.Finite := by
    apply (finite_cells hs hs1 (R := R)).subset
    rintro n ⟨hn,hR⟩
    obtain ⟨c,hc,hmin,eq⟩ := threshold_attained hs hs1 hn
    exact ⟨hn,c,hc,hmin,eq ▸ hR⟩
  have bCard : (U B).encard = 2*B.ncard := by
    apply tier_count (finite.subset fun n (h : n∈B) => ⟨h.1,h.2.le⟩) 2
    intro n hn
    rw [count hn.1,if_neg hn.2.asymm,if_neg hn.2.ne']
    rfl
  have eCard : (U E).encard = E.ncard := by
    have H := tier_count (s := s) (R := R) (finite.subset fun n (h : n∈E) => ⟨h.1,h.2.le⟩) 1 (by
      intro n hn
      rw [count hn.1,hn.2]; simp)
    simpa [U] using H
  have cover : (⋃ n,cellSources s R n)=(cellSources s R 0 ∪ U B) ∪ U E := by
    ext p
    simp only [U,mem_iUnion,mem_union]
    constructor
    · rintro ⟨n,h⟩
      rcases Nat.eq_zero_or_pos n with rfl|hn
      · exact Or.inl (Or.inl h)
      rcases lt_trichotomy (threshold n s) R with hb|he|hx
      · exact Or.inl (Or.inr ⟨n,⟨hn,hb⟩,h⟩)
      · exact Or.inr ⟨n,⟨hn,he⟩,h⟩
      · exact (encard_ne_zero_of_mem h (by rw [count hn,if_pos hx])).elim
    · rintro ((h|⟨n,_,h⟩)|⟨n,_,h⟩)
      · exact ⟨0,h⟩
      · exact ⟨n,h⟩
      · exact ⟨n,h⟩
  have dis0 {D : Set ℕ} (h : ∀ n∈D, 0<n) : Disjoint (cellSources s R 0) (U D) := by
    simp only [U,disjoint_iUnion_right]
    exact fun n hn => cells_disjoint s R (h n hn).ne
  have disBE : Disjoint (U B) (U E) := by
    simp only [U,disjoint_iUnion_left,disjoint_iUnion_right]
    intro i hi j hj
    apply cells_disjoint
    rintro rfl
    exact hj.2.ne hi.2
  rw [cover,encard_union_eq (disjoint_union_left.mpr ⟨dis0 (fun n (h : n∈E) => h.1),disBE⟩),
    encard_union_eq (dis0 (fun n (h : n∈B) => h.1)),zero_source_count hs hs1,bCard,eCard]

/-- Uniform error bound on the positive half-heading ray. -/
theorem count_error_bound {s R : ℝ} (hs : 0<s) (hs1 : s<1) (hR : 0≤R) :
    |((⋃ n,cellSources s R n).ncard : ℝ)-2*R/Floquet.length s| ≤ 4 := by
  let L := Floquet.length s
  have hL : 0<L := by
    have H := (full s hs hs1).E_lt_K
    rw [full_E,full_K] at H
    exact mul_pos (by norm_num) (sub_pos.mpr H)
  have hQ : 0≤artanh s-s := by
    rw [← short_at_one hs hs1]
    exact intervalIntegral.integral_nonneg hs.le (fun x _ => by unfold shortDensity; positivity)
  let M := ⌊R/L⌋₊
  let B := {n : ℕ | 0<n ∧ threshold n s<R}
  let E := {n : ℕ | 0<n ∧ threshold n s=R}
  have bounds {n : ℕ} (hn : 0<n) :
      n*L+2*(artanh s-s)<threshold n s ∧ threshold n s<(n+1/2 : ℝ)*L := by
    obtain ⟨c,hc,hmin,he⟩ := threshold_attained hs hs1 hn
    rw [he]; exact minimum_bounds hs hs1 hn hc hmin
  have lM : (M:ℝ) ≤ R/L := Nat.floor_le (div_nonneg hR hL.le)
  have uM : R/L < (M:ℝ)+1 := Nat.lt_floor_add_one _
  have sub : B∪E ⊆ Ioc 0 M := by
    rintro n (hn|hn)
    all_goals
      refine ⟨hn.1,Nat.le_floor ((le_div_iff₀ hL).mpr ?_)⟩
      have H := (bounds hn.1).1
      first | linarith [show threshold n s<R from hn.2] | linarith [show threshold n s=R from hn.2]
  have F := (Set.finite_Ioc 0 M).subset sub
  have hd : Disjoint B E := disjoint_left.mpr fun _ hb he => hb.2.ne he.2
  have high := ncard_le_ncard sub (Set.finite_Ioc 0 M)
  rw [ncard_union_eq hd (F.subset subset_union_left) (F.subset subset_union_right),ncard_Ioc_nat,Nat.sub_zero] at high
  have low : (Ioo 0 M : Set ℕ) ⊆ B := by
    intro n hn
    refine ⟨hn.1,((bounds hn.1).2).trans_le ?_⟩
    apply (le_div_iff₀ hL).mp
    have h : (n:ℝ)+1 ≤ M := by exact_mod_cast hn.2
    linarith
  have lo := ncard_le_ncard low (F.subset subset_union_left)
  rw [ncard_Ioo_nat,Nat.sub_zero] at lo
  let N := (if 2*(artanh s-s)<R then 1 else 0)+2*B.ncard+E.ncard
  have C : (⋃ n,cellSources s R n).encard=(N:ℕ) := by
    rw [seam_count hs hs1]
    dsimp [N,B,E]; split_ifs <;> push_cast <;> rfl
  have Nval : (⋃ n,cellSources s R n).ncard=N := by
    rw [ncard_def,C]; simp
  have hN : N ≤ 2*M+1 ∧ 2*M ≤ N+2 := by dsimp [N]; split_ifs <;> omega
  have top : (N:ℝ) ≤ 2*(M:ℝ)+1 := by exact_mod_cast hN.1
  have bot : 2*(M:ℝ) ≤ (N:ℝ)+2 := by exact_mod_cast hN.2
  rw [Nval,abs_le,mul_div_assoc]
  change -4 ≤ (N:ℝ)-2*(R/L) ∧ (N:ℝ)-2*(R/L) ≤ 4
  constructor <;> linarith

open Asymptotics Filter in
theorem seam_count_asymptotic {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    (fun R : ℝ => ((⋃ n,cellSources s R n).ncard : ℝ)-2*R/Floquet.length s)
      =O[atTop] (fun _ : ℝ => (1:ℝ)) := by
  apply isBigO_iff.mpr
  refine ⟨4,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  simpa [Real.norm_eq_abs] using count_error_bound hs hs1 hR

theorem ray_coordinates {k ψ t s R : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hs : 0<s) (hR : 0≤R) (ht : 0<t)
    (hz : (core k hk.1 hk.2).transverse ψ t=0)
    (hθ : (full k hk.1 hk.2).endpointTheta ψ t=2*arcsin s) :
    let J := core k hk.1 hk.2
    let F := J.toJacobiFull
    J.radius 1 ψ t=R ↔
      F.endpointX 1 ψ t=R*sin (arcsin s) ∧ F.endpointY 1 ψ t= -(R*cos (arcsin s)) := by
  intro J F
  change F.endpointTheta ψ t=2*arcsin s at hθ
  have hn : F.endpointTheta ψ t≠0 := by rw [hθ]; exact (mul_pos (by norm_num) (arcsin_pos.mpr hs)).ne'
  have H := (J.seam_half_heading ψ t hz hn).2.2
  change F.endpointTheta ψ t=2*F.rotationAngle ψ at H
  have ha : F.rotationAngle ψ=arcsin s := by linarith
  obtain ⟨X,Y⟩ := J.endpoint_components 1 ψ t
  change F.endpointX 1 ψ t=_ at X
  change F.endpointY 1 ψ t=_ at Y
  rw [hz,ha] at X Y
  simp only [zero_mul,add_zero,one_mul] at X Y
  have hW := J.endpointW_strict ψ ht
  have h0 : F.endpointW ψ 0=0 := by simp [JacobiFull.endpointW,JacobiFull.terminalPhase]
  change F.endpointW ψ 0 < F.endpointW ψ t at hW
  rw [h0] at hW
  have sq := J.radius_sq 1 ψ t (by norm_num)
  rw [hz] at sq
  have hr : 0≤J.radius 1 ψ t := sqrt_nonneg _
  have eq : J.radius 1 ψ t=F.endpointW ψ t := by nlinarith
  constructor
  · intro h
    have W : F.endpointW ψ t=R := eq.symm.trans h
    change F.endpointX 1 ψ t=F.endpointW ψ t*sin (arcsin s) at X
    change F.endpointY 1 ψ t= -(F.endpointW ψ t*cos (arcsin s)) at Y
    rw [W] at X Y
    exact ⟨X,Y⟩
  · rintro ⟨hx,hy⟩
    change √((F.endpointX 1 ψ t)^2+(F.endpointY 1 ψ t)^2)=R
    rw [hx,hy,neg_sq,mul_pow,mul_pow,← mul_add,sin_sq_add_cos_sq,mul_one,sqrt_sq hR]

theorem seam_finite {s : ℝ} (hs : 0<s) (hs1 : s<1) (R : ℝ) :
    (⋃ n,cellSources s R n).Finite := by
  let N : ℕ := (if 2*(artanh s-s)<R then 1 else 0)+
    2*({n : ℕ | 0<n ∧ threshold n s<R}.ncard)+({n : ℕ | 0<n ∧ threshold n s=R}.ncard)
  apply finite_of_encard_eq_coe (k := N)
  rw [seam_count hs hs1]
  dsimp [N]; split_ifs <;> push_cast <;> rfl

end JacobiConcrete.Seam
