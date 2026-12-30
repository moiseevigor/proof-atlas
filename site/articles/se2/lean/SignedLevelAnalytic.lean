import SE2Conjugate.SignedLevelModel
import SE2Conjugate.AnalyticElliptic

noncomputable section
namespace SE2Inverse.SignedBranch
open Real Set JacobiConcrete
open scoped ContDiff

theorem signed_level_analytic (long : Bool) (n : ℕ) {r m : ℝ}
    (hr : 0<r) (hm : m∈Ioo r 1) :
    ContDiffAt ℝ ω (fun p : ℝ×ℝ => scalarLevel long n p.1 p.2) (r,m) := by
  let p : ℝ×ℝ := (r,m)
  have mp := hr.trans hm.1
  have Kd : ContDiffAt ℝ ω (fun z : ℝ×ℝ => sqrt z.2) p :=
    contDiffAt_snd.sqrt mp.ne'
  have ratio : ContDiffAt ℝ ω (fun z : ℝ×ℝ => z.1/z.2) p :=
    contDiffAt_fst.div contDiffAt_snd mp.ne'
  have pos := div_pos hr mp
  have small : r/m<1 := (div_lt_one mp).mpr hm.1
  have low := sqrt_pos.mpr pos
  have high : sqrt (r/m)<1 := by simpa using sqrt_lt_sqrt pos.le small
  have arc : ContDiffAt ℝ ω arcsin (sqrt (r/m)) := contDiffAt_arcsin (by linarith) high.ne
  have A : ContDiffAt ℝ ω (fun z : ℝ×ℝ => arcsin (sqrt (z.1/z.2))) p :=
    (arc.comp p (ratio.sqrt pos.ne') : ContDiffAt ℝ ω (arcsin ∘ (fun z : ℝ×ℝ => sqrt (z.1/z.2))) p)
  let angle (z : ℝ×ℝ) := if long then π-arcsin (sqrt (z.1/z.2)) else arcsin (sqrt (z.1/z.2))
  have C : ContDiffAt ℝ ω angle p := by
    cases long
    · exact A
    · exact contDiffAt_const.sub A
  have kp : sqrt m∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr mp,by simpa using sqrt_lt_sqrt mp.le hm.2⟩
  have ell (f : ℝ×ℝ → ℝ) (hf : ContDiffAt ℝ ω f p) :
      ContDiffAt ℝ ω (fun z => firstIntegral (sqrt z.2) (f z)-secondIntegral (sqrt z.2) (f z)) p := by
    obtain ⟨F,E⟩ := AnalyticElliptic.incomplete_analytic (w:=(sqrt m,f p)) kp
    exact (F.contDiffAt.comp p (Kd.prodMk hf)).sub (E.contDiffAt.comp p (Kd.prodMk hf))
  exact ((contDiffAt_snd.sub contDiffAt_fst).sqrt (sub_pos.mpr hm.1).ne').mul
    ((contDiffAt_const.mul (ell _ contDiffAt_const)).add (ell angle C))

end SE2Inverse.SignedBranch
