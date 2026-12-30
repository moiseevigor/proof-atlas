import SE2Conjugate.FoldLevelShape
noncomputable section
namespace SE2Inverse
open Real Set

/-- A level below both endpoint values has zero, one quadratic, or two
simple roots. Only the curvature at stationary points is constrained. -/
theorem fold_level_root_count {g : ℝ → ℝ} {a b h : ℝ} (ab : a≤b) (co : ContinuousOn g (Icc a b))
    (curv : ∀ t∈Ioo a b, deriv g t=0 → 0<deriv (deriv g) t) (ha : h<g a) (hb : h<g b) :
    ∃ m∈Icc a b, IsMinOn g (Icc a b) m ∧
      (h<g m → {t∈Icc a b | g t=h}=∅) ∧
      (h=g m → {t∈Icc a b | g t=h}={m} ∧ deriv g m=0 ∧ 0<deriv (deriv g) m) ∧
      (g m<h → ∃ l r, a<l ∧ l<m ∧ m<r ∧ r<b ∧ {t∈Icc a b | g t=h}={l,r} ∧
        deriv g l≠0 ∧ deriv g r≠0) := by
  obtain ⟨m,hm,low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab) co
  have interior {t} (ht : t∈Icc a b) (eq : g t=h) : t∈Ioo a b := by
    exact ⟨lt_of_le_of_ne ht.1 (fun e => ha.ne (e ▸ eq.symm)),lt_of_le_of_ne ht.2 (fun e => hb.ne (e ▸ eq.symm))⟩
  have uniqueMin {x y : ℝ} (hx : x∈Icc a b) (hy : y∈Icc a b) (xy : x<y)
      (ex : g x=g m) (ey : g y=g m) : False := by
    obtain ⟨z,xz,zy⟩ := exists_between xy
    have mid := fold_level_between co curv hx.1 hy.2 xz zy
    rw [ex,ey,max_self] at mid
    exact mid.not_ge (low (show z∈Icc a b from ⟨hx.1.trans xz.le,zy.le.trans hy.2⟩))
  refine ⟨m,hm,low,?_,?_,?_⟩
  · intro below
    apply eq_empty_iff_forall_notMem.mpr
    rintro t ⟨ht,eq⟩
    exact below.not_ge ((low ht).trans_eq eq)
  · intro eq
    have inside := interior hm eq.symm
    have stat := (low.isLocalMin (Icc_mem_nhds inside.1 inside.2)).deriv_eq_zero
    refine ⟨?_,stat,curv _ inside stat⟩
    ext t
    constructor
    · rintro ⟨ht,e⟩
      rcases lt_trichotomy t m with lt|same|gt
      · exact (uniqueMin ht hm lt (e.trans eq) rfl).elim
      · exact same
      · exact (uniqueMin hm ht gt rfl (e.trans eq)).elim
    · rintro rfl;exact ⟨hm,eq.symm⟩
  · intro below
    obtain ⟨l,hl,el⟩ := intermediate_value_Icc' hm.1 (co.mono (Icc_subset_Icc le_rfl hm.2))
      (show h∈Icc (g m) (g a) from ⟨below.le,ha.le⟩)
    obtain ⟨r,hr,er⟩ := intermediate_value_Icc hm.2 (co.mono (Icc_subset_Icc hm.1 le_rfl))
      (show h∈Icc (g m) (g b) from ⟨below.le,hb.le⟩)
    have li : l∈Icc a b := ⟨hl.1,hl.2.trans hm.2⟩
    have ri : r∈Icc a b := ⟨hm.1.trans hr.1,hr.2⟩
    have lm := lt_of_le_of_ne hl.2 (fun e => below.ne (e ▸ el))
    have mr := lt_of_le_of_ne hr.1 (fun e => below.ne (e.symm ▸ er))
    have lr := lm.trans mr
    have none3 {x y z : ℝ} (x0 : a≤x) (z1 : z≤b) (xy : x<y) (yz : y<z)
        (ex : g x=h) (ey : g y=h) (ez : g z=h) : False := by
      have mid := fold_level_between co curv x0 z1 xy yz
      rw [ex,ey,ez,max_self] at mid
      exact mid.false
    refine ⟨l,r,(interior li el).1,lm,mr,(interior ri er).2,?_,
      fold_level_regular co curv (interior li el) hm (el.symm ▸ below),
      fold_level_regular co curv (interior ri er) hm (er.symm ▸ below)⟩
    ext t
    constructor
    · rintro ⟨ht,et⟩
      rcases lt_trichotomy t l with lt|eq|gt
      · exact (none3 ht.1 ri.2 lt lr et el er).elim
      · simp [eq]
      rcases lt_trichotomy t r with lt|eq|right
      · exact (none3 li.1 ri.2 gt lt el et er).elim
      · simp [eq]
      · exact (none3 li.1 ht.2 lr right el er et).elim
    · rintro (rfl|h')
      · exact ⟨li,el⟩
      · obtain rfl := mem_singleton_iff.mp h';exact ⟨ri,er⟩
end SE2Inverse
