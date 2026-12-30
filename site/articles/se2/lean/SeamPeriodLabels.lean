import Init

namespace SE2Inverse.SeamLabels

/-- Distinct positive seam periods and distinct Maxwell periods occupy disjoint
even and odd labels below the same strict cutoff. Zero is reserved. -/
theorem period_label_capacity {cutoff : Nat} {seam maxwell : List Nat}
    (hs : seam.Nodup) (hm : maxwell.Nodup)
    (bounds : ∀ n ∈ seam, 0 < n ∧ 2*n < cutoff)
    (oddBound : ∀ n ∈ maxwell, 2*n+1 < cutoff) (pos : 0 < cutoff) :
    1 + seam.length + maxwell.length ≤ cutoff := by
  let even := seam.map (fun n => 2*n)
  let odd := maxwell.map (fun n => 2*n+1)
  have he : even.Nodup := List.pairwise_map.mpr (hs.imp (by intro a b h; omega))
  have ho : odd.Nodup := List.pairwise_map.mpr (hm.imp (by intro a b h; omega))
  have both : (even ++ odd).Nodup := by
    refine List.nodup_append.mpr ⟨he,ho,?_⟩
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    omega
  have limits {x} (hx : x ∈ even ++ odd) : 0 < x ∧ x < cutoff := by
    rcases List.mem_append.mp hx with e | o
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp e
      obtain ⟨_,_⟩ := bounds i hi
      constructor <;> omega
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp o
      exact ⟨by omega, oddBound i hi⟩
  have distinct : (0 :: (even ++ odd)).Nodup :=
    List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl 0 (limits h).1,both⟩
  have sub : 0 :: (even ++ odd) ⊆ List.range cutoff := by
    intro x hx
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hx with rfl | h
    · exact pos
    · exact (limits h).2
  have count := distinct.length_le_of_subset sub
  simp [even,odd] at count
  omega

/-- Arithmetic of the signed ray count: equality at a seam minimum weighs one,
a strict crossing weighs two, and an eligible Maxwell period weighs two. -/
theorem weighted_seam_bound {cutoff base : Nat} {below equal maxwell : List Nat}
    (hs : (below ++ equal).Nodup) (hm : maxwell.Nodup)
    (bounds : ∀ n ∈ below ++ equal, 0 < n ∧ 2*n < cutoff)
    (oddBound : ∀ n ∈ maxwell, 2*n+1 < cutoff) (pos : 0 < cutoff) (hbase : base ≤ 1) :
    base + 2*below.length + equal.length + 2*maxwell.length ≤ 2*cutoff-1 := by
  have cap := period_label_capacity hs hm bounds oddBound pos
  rw [List.length_append] at cap
  omega

end SE2Inverse.SeamLabels
