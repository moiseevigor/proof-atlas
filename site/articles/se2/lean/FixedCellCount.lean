import SE2Conjugate.FixedCellInactive

noncomputable section
namespace SE2Inverse.RayProfile
open Real Set Filter JacobiConcrete
open scoped Topology

def occupiedArms (a b : ℝ) (n : ℕ) : Set ArmSigns := {i | 0<(n:ℝ)+armWrap a b i}

theorem occupied_arms_card {a b : ℝ} (ab : a≠b) (n : ℕ) :
    (occupiedArms a b n).ncard=if n=0 then 3 else 4 := by
  cases n with
  | zero =>
    simp only [if_true]
    apply Set.ncard_eq_three.mpr
    rcases lt_or_gt_of_ne ab with h|h
    · refine ⟨(false,false),(true,false),(false,true),by decide,by decide,by decide,?_⟩
      ext ⟨p,q⟩
      cases p <;> cases q <;> norm_num [occupiedArms,armWrap,armSign] <;> grind
    · refine ⟨(true,true),(true,false),(false,true),by decide,by decide,by decide,?_⟩
      ext ⟨p,q⟩
      cases p <;> cases q <;> norm_num [occupiedArms,armWrap,armSign] <;> grind
  | succ n =>
    have all : occupiedArms a b (n+1)=univ := by
      apply eq_univ_of_forall
      intro i
      unfold occupiedArms armWrap
      simp only [mem_ofPred_eq,Nat.cast_add,Nat.cast_one]
      split_ifs <;> positivity
    rw [all,Set.ncard_univ,Nat.card_eq_fintype_card];simp [ArmSigns]

/-- At every sufficiently large radius each occupied signed cut contributes
one distinct root, and the four disjoint cut neighborhoods exhaust the chart. -/
theorem fixed_cell_root_count {a b : ℝ} (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (generic : cos a≠cos b) (n : ℕ) :
    ∀ᶠ R : ℝ in atTop, (rayRootCell a b R n).ncard=if n=0 then 3 else 4 := by
  classical
  let A := occupiedArms a b n
  let c := armCenter a b
  let S := rayRootCell a b
  have centers := (signed_arm_geometry pa pb generic).1
  have sep (i j : ArmSigns) : ∀ᶠ ε : ℝ in 𝓝[>] 0, i≠j → 2*ε < |c i-c j| := by
    by_cases same : i=j
    · exact Eventually.of_forall fun _ h => False.elim (h same)
    have pos := abs_pos.mpr (sub_ne_zero.mpr (centers.ne same))
    filter_upwards [Ioo_mem_nhdsGT (half_pos pos)] with ε ep
    exact fun _ => by dsimp [c];linarith [ep.2]
  have localCount (i : ArmSigns) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ R : ℝ in atTop,
      (i∈A → ∃! z : ℝ, |z-c i|<ε ∧ z∈S R n) ∧ (i∉A → ∀ z∈S R n, ε≤|z-c i|) := by
    by_cases active : i∈A
    · exact (signed_arm_occupancy pa pb generic n i active).mono fun _ e =>
        e.mono fun _ one => ⟨fun _ => one,fun h => False.elim (h active)⟩
    have nonneg : 0≤armWrap a b i := by unfold armWrap;split_ifs <;> norm_num
    have fail : ¬0<(n:ℝ)+armWrap a b i := active
    have nz : n=0 := by exact_mod_cast (show (n:ℝ)=0 by linarith [Nat.cast_nonneg (α:=ℝ) n])
    subst n
    have wrap : armWrap a b i=0 := by simp only [Nat.cast_zero,zero_add] at fail;linarith
    exact (signed_arm_zero_empty pa pb generic i wrap).mono fun _ e =>
      e.mono fun _ none => ⟨fun h => False.elim (active h),fun _ => none⟩
  have sepAll := eventually_all.mpr fun i => eventually_all.mpr (sep i)
  have both := ((eventually_all.mpr localCount).and sepAll).and (self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε∈Ioi 0)
  obtain ⟨ε,⟨localR,separate⟩,ep⟩ := both.exists
  filter_upwards [eventually_all.mpr localR,ray_fixed_cell_confinement n ep pa] with R cover confine
  let f (i : ArmSigns) : ℝ := if h : i∈A then ((cover i).1 h).exists.choose else 0
  have spec (i : ArmSigns) (h : i∈A) : |f i-c i|<ε ∧ f i∈S R n := by
    simpa [f,h] using ((cover i).1 h).exists.choose_spec
  have bij : BijOn f A (S R n) := by
    refine ⟨fun i h => (spec i h).2,?_,?_⟩
    · intro i hi j hj eq
      by_contra neg
      have lo := separate i j neg
      have a1 := abs_lt.mp (spec i hi).1
      have a2 := abs_lt.mp (spec j hj).1
      exact (not_lt_of_ge (by rw [abs_le];constructor <;> linarith : |c i-c j|≤2*ε)) lo
    · intro z hz
      obtain ⟨bound,nz,h,level⟩ := hz
      have pack : z∈S R n := ⟨bound,nz,h,level⟩
      obtain ⟨u,v,hu,hv,near⟩ := confine z bound nz h level
      have sign (w : ℝ) (hw : w^2=1) : ∃ t : Bool, armSign t=w := by
        rcases sq_eq_one_iff.mp hw with rfl|rfl
        · exact ⟨true,rfl⟩
        · exact ⟨false,rfl⟩
      obtain ⟨p,rfl⟩ := sign u hu
      obtain ⟨q,rfl⟩ := sign v hv
      let i : ArmSigns := (p,q)
      change |z-c i|<ε at near
      have active : i∈A := by by_contra no;exact near.not_ge ((cover i).2 no z pack)
      exact ⟨i,active,((cover i).1 active).unique (spec _ active) ⟨near,pack⟩⟩
  exact bij.ncard_eq.symm.trans (occupied_arms_card (fun e => generic (congrArg cos e)) n)

/-- Generic principal rays eventually have three canonical rotating sources
in cell zero and four in each fixed positive cell. -/
theorem fixed_cell_source_count {a b : ℝ} (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (generic : cos a≠cos b) (n : ℕ) :
    ∀ᶠ R : ℝ in atTop, (raySourceCell a b R n).ncard=if n=0 then 3 else 4 := by
  filter_upwards [ray_source_root_ncard pa pb generic,fixed_cell_root_count pa pb generic n] with R transfer count
  exact (transfer n).trans count
end SE2Inverse.RayProfile
