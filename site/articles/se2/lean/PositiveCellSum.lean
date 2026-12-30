import SE2Conjugate.InverseCellMaximum

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter Topology

/-- Admissible moduli approach one. Their left indices approach one half. -/
theorem inverse_maximum_half_le {u v : ℝ} (hu : 0<u) (hv : 0<v) : 1/2 ≤ inverseMaximum u v := by
  let f := fun k : ℝ => k^4-(1+u^2+v^2)*k^2+v^2
  have neg : f 1<0 := by dsimp [f];nlinarith [sq_pos_of_pos hu]
  have cont : ContinuousAt f 1 := by dsimp [f];fun_prop
  have near : ∀ᶠ k in 𝓝[<] (1:ℝ), f k<0 := (cont.continuousWithinAt (s:=Iio 1)).tendsto.eventually_lt_const neg
  obtain ⟨B,hB⟩ := complementary_index_bounded hu hv true
  have bounded : BddAbove (complementaryIndex true u v '' inverseModuli u v) :=
    ⟨B,fun _ ⟨k,hk,e⟩ => e ▸ (le_abs_self _).trans (hB k hk.1 hk.2)⟩
  apply le_of_tendsto (complementary_index_limit hu hv true)
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num),near] with k hk l
  have ad := (exact_threshold hu hv hk.1 hk.2).mp ((angular_feasibility hv hk.1 hk.2).mpr l.le)
  exact le_csSup bounded ⟨k,⟨hk,ad⟩,rfl⟩

theorem complementary_cells_disjoint {u v σ ρ : ℝ} (hu : 0<u) (hv : 0<v) (hs : σ^2=1)
    (hr : ρ^2=1) {n m : ℕ} (diff : n≠m) :
    Disjoint (integerCellSources u v σ ρ n) (integerCellSources u v σ ρ m) := by
  apply disjoint_left.mpr
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
  obtain rfl := (complementary_source_bijection hu hv hs hr).1 eq
  exact diff (ha.symm.trans hb)

def positiveCellSources (u v σ ρ : ℝ) :=
  ⋃ n : ℕ, ⋃ (_ : 0<n), integerCellSources u v σ ρ n

/-- Exactly the positive integer labels below M contribute two points.
When M is integral the last label contributes one. -/
theorem positive_cells_floor_count {u v σ ρ : ℝ} (hu : 0<u) (hv : 0<v) (hs : σ^2=1) (hr : ρ^2=1) :
    let M := inverseMaximum u v
    let N := ⌊M⌋₊
    (positiveCellSources u v σ ρ).encard = ((2*N - (if (N:ℝ)=M then 1 else 0) : ℕ) : ℕ∞) := by
  intro M N
  let C := integerCellSources u v σ ρ
  let P := fun j : ℕ => ⋃ n∈Ioc 0 j, C n
  have Mpos : 0<M := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (inverse_maximum_half_le hu hv)
  have last : (N:ℝ)≤M := Nat.floor_le Mpos.le
  have step (j : ℕ) : P (j+1)=P j ∪ C (j+1) := by
    ext x; simp only [P,mem_iUnion,mem_union,mem_Ioc]
    constructor
    · rintro ⟨n,⟨pos,upper⟩,mem⟩
      rcases Nat.lt_or_eq_of_le upper with small|rfl
      · exact Or.inl ⟨n,⟨pos,by omega⟩,mem⟩
      · exact Or.inr mem
    · rintro (⟨n,⟨pos,upper⟩,mem⟩|mem)
      · exact ⟨n,⟨pos,by omega⟩,mem⟩
      · exact ⟨j+1,⟨by omega,le_rfl⟩,mem⟩
  have dis (j : ℕ) : Disjoint (P j) (C (j+1)) := by
    simp only [P,disjoint_iUnion_left]
    exact fun n hn => complementary_cells_disjoint hu hv hs hr (by have := hn.2;omega)
  have empty : P 0=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [P,mem_iUnion] at hx
    obtain ⟨n,hn,_⟩ := hx
    exact hn.1.not_ge hn.2
  have pair (j : ℕ) (bound : (j:ℝ)<M) : (P j).encard=2*j := by
    induction j with
    | zero => simp [empty]
    | succ j ih =>
      have prev : (j:ℝ)<M := by push_cast at bound;linarith
      rw [step,encard_union_eq (dis j),ih prev]
      have card := inverse_maximum_source_count hu hv hs hr (n:=j+1) (by omega)
      change (C (j+1)).encard=_ at card
      rw [if_pos bound] at card
      rw [card];push_cast;ring
  have cover : positiveCellSources u v σ ρ=P N := by
    ext x; simp only [positiveCellSources,P,mem_iUnion,mem_Ioc]
    constructor
    · rintro ⟨n,pos,h⟩
      by_cases good : n≤N
      · exact ⟨n,⟨pos,good⟩,h⟩
      have gt : M<(n:ℝ) := lt_of_not_ge (fun e => good (Nat.le_floor e))
      have count := inverse_maximum_source_count hu hv hs hr (n:=n) pos
      change M<(n:ℝ) at gt
      change (C n).encard = (if (n:ℝ)<M then 2 else if (n:ℝ)=M then 1 else 0) at count
      exact False.elim (encard_ne_zero_of_mem h (by simpa only [if_neg gt.not_gt,if_neg gt.ne'] using count))
    · rintro ⟨n,⟨pos,_⟩,h⟩;exact ⟨n,pos,h⟩
  rw [cover]
  by_cases hit : (N:ℝ)=M
  · rw [if_pos hit]
    cases eq : N with
    | zero => rw [eq] at hit;norm_num at hit;linarith
    | succ j =>
      have bound : (j:ℝ)<M := by rw [←hit,eq];push_cast;linarith
      have atLast := inverse_maximum_source_count hu hv hs hr (n:=j+1) (by omega)
      change (C (j+1)).encard=_ at atLast
      have same : ((j+1:ℕ):ℝ)=M := eq ▸ hit
      rw [if_neg same.not_lt,if_pos same] at atLast
      rw [step,encard_union_eq (dis j),pair j bound,atLast]
      rw [show 2*(j+1)-1=2*j+1 by omega];push_cast; rfl
  · simp only [if_neg hit,Nat.sub_zero,Nat.cast_mul,Nat.cast_ofNat]
    exact pair N (lt_of_le_of_ne last hit)

/-- The only complementary sources omitted from the floor count have label zero. -/
theorem complementary_fiber_split {u v σ ρ : ℝ} (hu : 0<u) (hv : 0<v) (hs : σ^2=1) (hr : ρ^2=1) :
    ComplementaryFiber (σ*u) (ρ*v)=integerCellSources u v σ ρ 0 ∪ positiveCellSources u v σ ρ ∧
    Disjoint (integerCellSources u v σ ρ 0) (positiveCellSources u v σ ρ) := by
  constructor
  · rw [←(complementary_source_bijection hu hv hs hr).2]
    ext x
    simp only [positiveCellSources,mem_range,mem_union,mem_iUnion]
    constructor
    · rintro ⟨a,rfl⟩
      rcases Nat.eq_zero_or_pos a.n with h|h
      · exact Or.inl ⟨a,h,rfl⟩
      · exact Or.inr ⟨a.n,h,a,rfl,rfl⟩
    · rintro (⟨a,_,eq⟩|⟨n,_,a,_,eq⟩) <;> exact ⟨a,eq⟩
  · simp only [positiveCellSources,disjoint_iUnion_right]
    exact fun n hn => complementary_cells_disjoint hu hv hs hr hn.ne

end SE2Inverse.ZeroHeading
