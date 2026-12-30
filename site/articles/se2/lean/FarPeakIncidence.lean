import SE2Conjugate.RayDerivatives
import SE2Conjugate.SheetLevels

noncomputable section
namespace SE2Inverse.RayProfile
open Real Set Filter JacobiConcrete
open scoped Topology

/-- A signed limiting peak persists as a locally unique stationary maximum.
Its unnormalized physical height has bounded error relative to R/L*. -/
theorem signed_peak_height {a b x : ℝ} (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (nx : x≠0) (peak : x^2=|sin b^2-sin a^2|) :
    ∃ (B : ℝ→ℝ) (C : ℝ), Tendsto B atTop (𝓝 x) ∧ ∀ᶠ R in atTop,
      (∀ᶠ v in 𝓝 (B R), deriv (normalizedLevel a b R) v=0 ↔ v=B R) ∧
      deriv (normalizedLevel a b R) (B R)=0 ∧ deriv (deriv (normalizedLevel a b R)) (B R)<0 ∧
      |(trial a b R (B R)).slopeLevel (trial a b R (B R)).z -
        R/Seam.cellDrift (max (sin a^2) (sin b^2))| ≤ C := by
  have lt1 {t : ℝ} (h : t∈Ioo (-(π/2)) (π/2)) : sin t^2<1 := by
    nlinarith [sin_sq_add_cos_sq t,sq_pos_of_pos (cos_pos_of_mem_Ioo h)]
  have pos : 0<max (sin a^2) (sin b^2) := by
    by_contra! h
    obtain ⟨hl,hr⟩ := max_le_iff.mp h
    have e : sin a^2=0 := hl.antisymm (sq_nonneg _)
    have f : sin b^2=0 := hr.antisymm (sq_nonneg _)
    simp [e,f,nx] at peak
  have hm := (ray_floor (u:=sin a^2) (v:=sin b^2) nx).2.mpr peak
  have valid : max (sin a^2) (sin b^2)∈Ioo (0:ℝ) 1 := ⟨pos,max_lt (lt1 pa) (lt1 pb)⟩
  have ok := hm ▸ valid
  have height_eq := (ray_height_maximum nx valid ok).2.mpr peak
  obtain ⟨g,l,h,C,g0,dg,_,event⟩ := ray_finite_peak nx pa pb ok peak
  have inv : Tendsto (fun R : ℝ => 1/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨fun R => g (1/R),C,g0 ▸ dg.continuousAt.tendsto.comp inv,?_⟩
  filter_upwards [event,eventually_gt_atTop (0:ℝ)] with R e rp
  obtain ⟨inside,uniq,curv,err⟩ := e
  refine ⟨Filter.mem_of_superset (Ioo_mem_nhds inside.1 inside.2) (fun v hv => uniq v hv),
    (uniq _ inside).mpr rfl,curv,?_⟩
  simpa only [normalizedLevel,mul_div_cancel₀ _ rp.ne',height_eq,mul_one_div] using err

/-- Both stationary branches have the same leading height. Whenever their
cell indices are the integer heights or one greater, the difference is
bounded uniformly in radius, with either assignment of sheet types. -/
theorem far_peak_index_gap {a b : ℝ} (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (generic : sin a^2≠sin b^2) :
    ∃ (l r : ℝ→ℝ) (C : ℝ), ∀ᶠ R in atTop,
      l R<0 ∧ 0<r R ∧
      deriv (normalizedLevel a b R) (l R)=0 ∧ deriv (normalizedLevel a b R) (r R)=0 ∧
      deriv (deriv (normalizedLevel a b R)) (l R)<0 ∧ deriv (deriv (normalizedLevel a b R)) (r R)<0 ∧
      ∀ n j : ℕ, let L := (trial a b R (l R)).slopeLevel (trial a b R (l R)).z
                 let H := (trial a b R (r R)).slopeLevel (trial a b R (r R)).z
                 L≤n → (n:ℝ)≤L+1 → H≤j → (j:ℝ)≤H+1 → |(n:ℝ)-j|≤C := by
  let x := sqrt |sin b^2-sin a^2|
  have xp : 0<x := sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr generic.symm))
  have sq : x^2=|sin b^2-sin a^2| := sq_sqrt (abs_nonneg _)
  obtain ⟨l,A,tl,el⟩ := signed_peak_height pa pb (neg_ne_zero.mpr xp.ne') (by simpa using sq : (-x)^2=_)
  obtain ⟨r,B,tr,er⟩ := signed_peak_height pa pb xp.ne' sq
  refine ⟨l,r,A+B+1,?_⟩
  filter_upwards [el,er,tl.eventually (Iio_mem_nhds (neg_lt_zero.mpr xp)),tr.eventually (Ioi_mem_nhds xp)] with R hl hr ls rs
  refine ⟨ls,rs,hl.2.1,hr.2.1,hl.2.2.1,hr.2.2.1,?_⟩
  intro n j L H nlo nhi jlo jhi
  obtain ⟨l1,l2⟩ := abs_le.mp hl.2.2.2
  obtain ⟨r1,r2⟩ := abs_le.mp hr.2.2.2
  dsimp only [L,H] at *
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Physical hits in either open half-cell, numbered as in the manuscript. -/
def peakCellHit (T : Trial) (n : ℕ) : Prop :=
  ∃ (s : Source), s.hits T ∧
    ((s.t/(2*s.k)∈Ioo (2*n*K s.k) ((2*n+1)*K s.k)) ∨
     ∃ m : ℕ, n=m+1 ∧ s.t/(2*s.k)∈Ioo ((2*m+1)*K s.k) ((2*m+2)*K s.k))

private theorem hit_offset {T : Trial} (ha : T.Admissible) (heading : T.θ≠0)
    (bound : |T.θ|<π) {n : ℕ} (hit : peakCellHit T n) :
    T.slopeLevel T.z≤n ∧ (n:ℝ)≤T.slopeLevel T.z+1 := by
  obtain ⟨s,hs,right|⟨m,rfl,left⟩⟩ := hit
  · have eq := ((Trial.Sheet.bracket_levels T ha heading bound hs n).2.mp right).1
    simp [Trial.slopeLevel,ha,eq]
  · have eq := ((Trial.Sheet.bracket_levels T ha heading bound hs m).1.mp left).1
    simp [Trial.slopeLevel,ha,eq]

theorem far_physical_cell_gap {a b : ℝ} (pa : a∈Ioo (-(π/2)) (π/2))
    (pb : b∈Ioo (-(π/2)) (π/2)) (generic : sin a^2≠sin b^2) :
    ∃ (l r : ℝ→ℝ) (C : ℝ), ∀ᶠ R in atTop,
      l R<0 ∧ 0<r R ∧
      deriv (normalizedLevel a b R) (l R)=0 ∧ deriv (normalizedLevel a b R) (r R)=0 ∧
      deriv (deriv (normalizedLevel a b R)) (l R)<0 ∧ deriv (deriv (normalizedLevel a b R)) (r R)<0 ∧
      ∀ n j : ℕ, let T := trial a b R (l R); let U := trial a b R (r R)
                 T.Admissible → U.Admissible → peakCellHit T n → peakCellHit U j → |(n:ℝ)-j|≤C := by
  have heading : a-b≠0 := sub_ne_zero.mpr (fun e => generic (e ▸ rfl))
  have bound : |a-b|<π := abs_lt.mpr ⟨by linarith [pa.1,pb.2],by linarith [pa.2,pb.1]⟩
  obtain ⟨l,r,C,event⟩ := far_peak_index_gap pa pb generic
  refine ⟨l,r,C,?_⟩
  filter_upwards [event] with R h
  obtain ⟨ls,rs,lc,rc,ld,rd,gap⟩ := h
  refine ⟨ls,rs,lc,rc,ld,rd,?_⟩
  intro n j T U ht hu left right
  have A := hit_offset ht heading bound left
  have B := hit_offset hu heading bound right
  exact gap n j A.1 A.2 B.1 B.2

end SE2Inverse.RayProfile
