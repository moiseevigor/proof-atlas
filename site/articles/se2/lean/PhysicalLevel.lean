import SE2Conjugate.CompactSlope
import SE2Conjugate.SeamUpper

noncomputable section
namespace SE2Inverse.Trial
open Set Real Filter JacobiConcrete
open scoped Topology
variable (I : Trial)

/-- Canonical circle coordinates determine one forward displacement for every
admissible slope, whether or not its level is an integer. -/
def residual (ha : I.Admissible) : ℝ :=
  let p := (I.phases ha).exists.choose
  let hk := I.modulus_mem ha
  let J := core (√I.m) hk.1 hk.2
  J.toJacobiFull.endpointW p.1 (J.k*forwardArc (4*J.K) p.1 p.2)

def physicalLevel (ha : I.Admissible) := (I.A-I.residual ha)/Seam.cellDrift I.m

theorem residual_range (ha : I.Admissible) :
    I.residual ha ∈ Ioo 0 (Seam.cellDrift I.m) := by
  let p := (I.phases ha).exists.choose
  obtain ⟨hp,hq,hn,_⟩ := (I.phases ha).exists.choose_spec
  let hk := I.modulus_mem ha
  let J := core (√I.m) hk.1 hk.2
  let δ := forwardArc (4*J.K) p.1 p.2
  have hd : δ ∈ Ioo 0 (4*J.K) := forwardArc_range hp hq hn.symm
  have d : J.driftLength=Seam.cellDrift I.m := by
    change 4*(K _-(full _ hk.1 hk.2).E)=_
    rw [full_E]; rfl
  have lo := J.endpointW_strict p.1 (mul_pos J.k_pos hd.1)
  have hi := J.endpointW_strict p.1 (show J.k*δ<J.physicalPeriod by
    have := mul_lt_mul_of_pos_left hd.2 J.k_pos
    change J.k*δ<4*(J.k*J.K); linarith)
  have per := J.longitudinal_period p.1 1
  simp only [Nat.cast_one,one_mul,d] at per
  rw [per] at hi
  change J.toJacobiFull.endpointW p.1 0 < I.residual ha at lo
  have zero : J.toJacobiFull.endpointW p.1 0=0 := by simp [JacobiFull.endpointW,JacobiFull.terminalPhase]
  exact ⟨zero ▸ lo,hi⟩

theorem physical_level_bounds {ell : ℝ} (ha : I.Admissible) (level : ell≤I.physicalLevel ha) :
    ell*Seam.cellDrift I.m ≤ I.A-I.residual ha ∧
    I.A-I.residual ha < I.A ∧ I.A ≤ √(I.x^2+I.y^2) := by
  have q := I.residual_range ha
  refine ⟨(le_div_iff₀ (q.1.trans q.2)).mp level,by linarith [q.1],?_⟩
  apply (div_le_iff₀ I.h_pos).mpr
  have sqr := sq_sqrt (by positivity : 0≤I.x^2+I.y^2)
  have sqh : I.h^2=1+I.z^2 := sq_sqrt (by positivity)
  have bound : (I.x*I.z-I.y)^2 ≤ (√(I.x^2+I.y^2)*I.h)^2 := by
    rw [mul_pow,sqr,sqh]; nlinarith [sq_nonneg (I.x+I.y*I.z)]
  exact le_of_sq_le_sq bound (mul_nonneg (sqrt_nonneg _) I.h_pos.le)

theorem physical_modulus_cap (ell R : ℝ) (he : 0<ell) :
    ∃ M ∈ Ioo (0:ℝ) 1, ∀ T : Trial, ∀ ha : T.Admissible,
      √(T.x^2+T.y^2)≤R → ell≤T.physicalLevel ha → T.m<M := by
  have ev := Seam.drift_upper_limit.eventually_gt_atTop (R/ell)
  obtain ⟨b,hb,hlarge⟩ := (mem_nhdsLT_iff_exists_Ioo_subset (a := (1:ℝ))).mp ev
  obtain ⟨M,hl,hr⟩ := exists_between (max_lt (show b<1 from hb) zero_lt_one)
  refine ⟨M,⟨(le_max_right _ _).trans_lt hl,hr⟩,?_⟩
  intro T ha rad level
  by_contra! h
  have gt := hlarge (show T.m ∈ Ioo b 1 from ⟨((le_max_left _ _).trans_lt hl).trans_le h,ha.2.2.2.2⟩)
  change R/ell < Seam.cellDrift T.m at gt
  have le := T.physical_level_bounds ha level
  have huge := (div_lt_iff₀ he).mp gt
  linarith [le.1,le.2.1,le.2.2]

theorem physical_half_heading (ha : I.Admissible) (heading : |I.θ|<π) :
    |sin (I.θ/2)|≤√I.m := by
  let p := (I.phases ha).exists.choose
  obtain ⟨_,_,_,hp,_,hq,_⟩ := (I.phases ha).exists.choose_spec
  let hk := I.modulus_mem ha
  let J := core (√I.m) hk.1 hk.2
  let F := J.toJacobiFull
  let δ := forwardArc (4*J.K) p.1 p.2
  have term := (J.inverse_terminal p.1 p.2 0).1
  simp only [Nat.cast_zero,zero_mul,add_zero] at term
  change J.s (F.terminalPhase p.1 (J.k*δ))=J.s p.2 at term
  have sa : sin (arctan I.z)=I.z/I.h := sin_arctan _
  have sb : sin (arctan I.z-I.θ)=I.D/I.h := by
    rw [sin_sub,sa,show cos (arctan I.z)=1/I.h from cos_arctan _]; unfold D; ring
  change √I.m*J.s p.1=I.z/I.h at hp
  change √I.m*J.s p.2=I.D/I.h at hq
  have b := I.terminal_angle_mem ha heading
  have eq : F.endpointTheta p.1 (J.k*δ)=I.θ := by
    change arcsin (√I.m*J.s p.1)-arcsin (√I.m*J.s (F.terminalPhase p.1 (J.k*δ)))=I.θ
    rw [term,hp,hq,←sa,←sb,arcsin_sin (arctan_mem_Ioo _).1.le (arctan_mem_Ioo _).2.le,
      arcsin_sin b.1.le b.2.le]; ring
  exact eq ▸ half_heading_modulus F p.1 (J.k*δ)

theorem physical_displacement_floor {ell : ℝ} (he : 0<ell) (ha : I.Admissible)
    (heading : |I.θ|<π) (hs : 0 < abs (sin (I.θ/2))) (level : ell≤I.physicalLevel ha) :
    0<ell*Floquet.length (abs (sin (I.θ/2))) ∧ ell*Floquet.length (abs (sin (I.θ/2)))<I.A := by
  have hk := I.modulus_mem ha
  have le := I.physical_half_heading ha heading
  have hc : |sin (I.θ/2)| ∈ Ioo (0:ℝ) 1 := ⟨hs,le.trans_lt hk.2⟩
  have mono : StrictMonoOn Floquet.length (Ioo (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact fun u hu => (Floquet.length_derivative hu).1.continuousAt.continuousWithinAt
    · exact fun u hu => (Floquet.length_derivative (interior_subset hu)).2
  have lo := (full _ hc.1 hc.2).E_lt_K
  rw [full_E,full_K] at lo
  have b := I.physical_level_bounds ha level
  exact ⟨mul_pos he (mul_pos (by norm_num) (sub_pos.mpr lo)),
    ((mul_le_mul_of_nonneg_left (mono.monotoneOn hc hk le) he.le).trans b.1).trans_lt b.2.1⟩

/-- On the admissible domain the real-valued inverse level agrees exactly
with the earlier existential definition of an integer intersection. -/
theorem intersection_iff_level (ha : I.Admissible) (n : ℕ) :
    I.intersection n ↔ I.physicalLevel ha=n := by
  let p := (I.phases ha).exists.choose
  obtain ⟨hp,hq,hn,hps,hpc,hqs,hqc⟩ := (I.phases ha).exists.choose_spec
  let hk := I.modulus_mem ha
  let J := core (√I.m) hk.1 hk.2
  have dr : J.driftLength=Seam.cellDrift I.m := by
    change 4*(K _-(full _ hk.1 hk.2).E)=_
    rw [full_E]; rfl
  have formula := (J.inverse_terminal p.1 p.2 0).2.2
  change I.residual ha=_ at formula
  unfold physicalLevel
  rw [formula,←dr]
  constructor
  · rintro ⟨_,u,v,hu,hv,us,uc,vs,vc,eq⟩
    have huq := signed_phase hk (s := I.z/I.h) (c := I.f)
      (by rw [Real.sq_sqrt ha.2.2.2.1.le]; linarith [(I.data_spec ha.1).2.1])
    have hvq := signed_phase hk (s := I.D/I.h) (c := I.g)
      (by rw [Real.sq_sqrt ha.2.2.2.1.le]; linarith [(I.data_spec ha.1).2.2])
    obtain rfl : u=p.1 := huq.unique ⟨hu,us,uc⟩ ⟨hp,hps,hpc⟩
    obtain rfl : v=p.2 := hvq.unique ⟨hv,vs,vc⟩ ⟨hq,hqs,hqc⟩
    exact eq
  · exact fun eq => ⟨ha,p.1,p.2,hp,hq,hps,hpc,hqs,hqc,eq⟩

/-- The extension is used solely to express continuity on the open domain. -/
def slopeLevel (z : ℝ) : ℝ := by
  classical
  exact if h : ({I with z:=z}).Admissible then ({I with z:=z}).physicalLevel h else 0

theorem compact_physical_superlevel {ell : ℝ} (he : 0<ell)
    (heading : |I.θ|<π) (hs : sin I.θ≠0)
    (seam : I.x*cos (I.θ/2)+I.y*sin (I.θ/2)≠0)
    (cont : ContinuousOn I.slopeLevel {z | ({I with z:=z}).Admissible}) :
    IsCompact {z | ({I with z:=z}).Admissible ∧ ell≤I.slopeLevel z} := by
  classical
  let S := {z | ({I with z:=z}).Admissible ∧ ell≤I.slopeLevel z}
  by_cases ne : S.Nonempty
  · obtain ⟨z,hz⟩ := ne
    have hh : 0 < abs (sin (I.θ/2)) := by
      apply abs_pos.mpr
      intro eq
      apply hs
      rw [show I.θ=2*(I.θ/2) by ring,sin_two_mul,eq]; ring
    have atSlope {u : ℝ} (adm : ({I with z:=u}).Admissible) :
        I.slopeLevel u=({I with z:=u}).physicalLevel adm := by simp [slopeLevel,adm]
    have zl := hz.2
    rw [atSlope hz.1] at zl
    have pos := (({I with z:=z}).physical_displacement_floor he hz.1 heading hh zl).1
    obtain ⟨M,hM,cap⟩ := physical_modulus_cap ell (√(I.x^2+I.y^2)) he
    apply I.compact_slope_superlevel I.slopeLevel ell _ M pos hM.2 hs seam cont
    intro u adm level
    rw [atSlope adm] at level
    exact ⟨(({I with z:=u}).physical_displacement_floor he adm heading hh level).2.le,
      (cap _ adm le_rfl level).le⟩
  · change IsCompact S
    rw [Set.not_nonempty_iff_eq_empty.mp ne]
    exact isCompact_empty

end SE2Inverse.Trial
