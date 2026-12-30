import SE2Conjugate.SheetLevels

noncomputable section
namespace SE2Inverse.Trial.Sheet
open Real Set JacobiConcrete

/-- At a maximizing slope, both physical half-cell tests read off the component
maximum. A positive left cell numbered n+1 has level n. -/
theorem maximum_half_cells (I : Trial) {z : ℝ} (ha : ({I with z:=z}).Admissible)
    (heading : I.θ≠0) (bound : |I.θ|<π) {s : Source} (hit : s.hits {I with z:=z})
    (maximizes : IsMaxOn I.slopeLevel (connectedComponentIn I.slopeDomain z) z) (n : ℕ) :
    let M := sSup (I.slopeLevel '' connectedComponentIn I.slopeDomain z)
    let p := s.t/(2*s.k)
    let L := K s.k
    (p∈Ioo ((2*n+1)*L) ((2*n+2)*L) ↔ M=n ∧ 2*L<arc {I with z:=z} ha) ∧
    (p∈Ioo (2*n*L) ((2*n+1)*L) ↔ M=n ∧ arc {I with z:=z} ha<2*L) := by
  have hz : z∈I.slopeDomain := ha
  have attained : IsGreatest (I.slopeLevel '' connectedComponentIn I.slopeDomain z) (I.slopeLevel z) :=
    ⟨mem_image_of_mem _ (mem_connectedComponentIn hz),by rintro _ ⟨u,hu,rfl⟩; exact maximizes hu⟩
  simpa only [attained.csSup_eq,Trial.slopeLevel,dif_pos ha] using
    bracket_levels {I with z:=z} ha heading bound hit n

/-- Two hits in the same kind of half-cell at maximizing slopes of one
component must have the same cell index, even if the slopes differ. -/
theorem same_type_sheet_index (I : Trial) {u v : ℝ}
    (hu : ({I with z:=u}).Admissible) (hv : ({I with z:=v}).Admissible)
    (heading : I.θ≠0) (bound : |I.θ|<π) {s t : Source}
    (hitU : s.hits {I with z:=u}) (hitV : t.hits {I with z:=v})
    (maxU : IsMaxOn I.slopeLevel (connectedComponentIn I.slopeDomain u) u)
    (maxV : IsMaxOn I.slopeLevel (connectedComponentIn I.slopeDomain v) v)
    (same : connectedComponentIn I.slopeDomain u = connectedComponentIn I.slopeDomain v)
    (n j : ℕ)
    (brackets :
      (s.t/(2*s.k)∈Ioo ((2*n+1)*K s.k) ((2*n+2)*K s.k) ∧
       t.t/(2*t.k)∈Ioo ((2*j+1)*K t.k) ((2*j+2)*K t.k)) ∨
      (s.t/(2*s.k)∈Ioo (2*n*K s.k) ((2*n+1)*K s.k) ∧
       t.t/(2*t.k)∈Ioo (2*j*K t.k) ((2*j+1)*K t.k))) : n=j := by
  obtain ⟨ul,ur⟩ := maximum_half_cells I hu heading bound hitU maxU n
  obtain ⟨vl,vr⟩ := maximum_half_cells I hv heading bound hitV maxV j
  have eq : (n:ℝ)=j := by
    rcases brackets with ⟨h,k⟩|⟨h,k⟩
    · simp only [← (ul.mp h).1,← (vl.mp k).1,same]
    · simp only [← (ur.mp h).1,← (vr.mp k).1,same]
  exact_mod_cast eq

/-- At a common target, if both source slopes maximize their components and
the right maximum is strictly greater, the right index is at least the left index. -/
theorem ordered_sheet_incidence (I : Trial) {u v : ℝ}
    (hu : ({I with z:=u}).Admissible) (hv : ({I with z:=v}).Admissible)
    (heading : I.θ≠0) (bound : |I.θ|<π) {s t : Source}
    (leftHit : s.hits {I with z:=u}) (rightHit : t.hits {I with z:=v})
    (leftMax : IsMaxOn I.slopeLevel (connectedComponentIn I.slopeDomain u) u)
    (rightMax : IsMaxOn I.slopeLevel (connectedComponentIn I.slopeDomain v) v)
    (ordered : sSup (I.slopeLevel '' connectedComponentIn I.slopeDomain u) <
               sSup (I.slopeLevel '' connectedComponentIn I.slopeDomain v))
    (n j : ℕ)
    (left : s.t/(2*s.k)∈Ioo ((2*n+1)*K s.k) ((2*n+2)*K s.k))
    (right : t.t/(2*t.k)∈Ioo (2*j*K t.k) ((2*j+1)*K t.k)) :
    n+1≤j := by
  rw [((maximum_half_cells I hu heading bound leftHit leftMax n).1.mp left).1,
      ((maximum_half_cells I hv heading bound rightHit rightMax j).2.mp right).1] at ordered
  exact_mod_cast ordered

end SE2Inverse.Trial.Sheet
