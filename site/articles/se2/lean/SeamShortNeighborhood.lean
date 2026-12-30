import SE2Conjugate.SeamCuspNeighborhood

noncomputable section
namespace JacobiConcrete
open Set Real Filter

def actualPeriodWindow (n : ℕ) : Set (ℝ×ℝ×ℝ) :=
  {z | ⌊z.2.2/(4*(z.1*K z.1))⌋₊=n}

/-- The interior short branch lies strictly inside its actual period in time. -/
theorem short_period_window_nhds (n : ℕ) {s m : ℝ} (hs : 0<s) (hm : m∈Ioo (s^2) 1) :
    actualPeriodWindow n∈nhds (Seam.decode s n (false,m)) := by
  let k := sqrt m
  have above : s<k := (lt_sqrt hs.le).mpr hm.1
  have hk : k∈Ioo (0:ℝ) 1 := ⟨hs.trans above,by simpa [k] using sqrt_lt_sqrt ((sq_nonneg s).trans hm.1.le) hm.2⟩
  let u := Seam.quarterPhase s k
  let z := Seam.decode s n (false,m)
  have q := (Seam.quarter_spec hk hs above.le).1
  change u∈Ioc 0 (K k) at q
  let den := 4*(k*K k)
  have pos : 0<den := mul_pos (by norm_num) (mul_pos hk.1 (K_pos k hk.1 hk.2))
  have ck : ContinuousAt (fun v : ℝ×ℝ×ℝ => K v.1) z :=
    ContinuousAt.comp (g:=fun v : ℝ×ℝ => firstIntegral v.1 v.2)
      (firstIntegral_joint_continuousAt k (π/2) hk.1 hk.2) (f:=fun v : ℝ×ℝ×ℝ => (v.1,π/2))
      (continuous_fst.continuousAt.prodMk continuousAt_const)
  have cs : ContinuousAt (fun v : ℝ×ℝ×ℝ => v.2.2/(4*(v.1*K v.1))) z :=
    (continuous_snd.comp continuous_snd).continuousAt.div
      (continuousAt_const.mul (continuous_fst.continuousAt.mul ck)) pos.ne'
  have band : z.2.2/(4*(z.1*K z.1))∈Ioo (n:ℝ) (n+1) := by
    change (k*(4*K k-2*(2*K k-u))+(n:ℝ)*den)/den∈Ioo (n:ℝ) (n+1)
    refine ⟨(lt_div_iff₀ pos).mpr ?_,(div_lt_iff₀ pos).mpr ?_⟩ <;> dsimp [den]
    · nlinarith [mul_pos hk.1 q.1]
    · nlinarith [mul_pos hk.1 (show 0<2*K k-u by linarith [q.1,q.2])]
  filter_upwards [cs (Ioo_mem_nhds band.1 band.2)] with v h
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans h.1.le)).mpr ⟨h.1.le,h.2⟩

private theorem off_actual_period (n : ℕ) {α R : ℝ} {z} (hz : z∈offRayCell n α R) :
    z∈actualPeriodWindow n := by
  obtain ⟨⟨k,τ⟩,src,rfl⟩ := hz
  have hk : k∈Ioo (0:ℝ) 1 := src.choose
  let J := core k hk.1 hk.2
  let p := J.toJacobiFull.toJacobiPeriodic.pM n
  let den := 4*(k*J.K)
  have dp : 0<den := mul_pos (by norm_num) (mul_pos hk.1 J.K_pos)
  obtain ⟨lo,hi⟩ := (J.toJacobiFull.toJacobiPeriodic.pM_spec n).1
  change (2*(n:ℝ)+1)*J.K<p at lo
  change p<(2*(n:ℝ)+2)*J.K at hi
  simp only [actualPeriodWindow,mem_ofPred_eq,maxwellInitial,dif_pos hk]
  change ⌊2*k*p/den⌋₊=n
  have low : (n:ℝ)<2*k*p/den := (lt_div_iff₀ dp).mpr (by dsimp [den]; nlinarith [mul_pos hk.1 (sub_pos.mpr lo),mul_pos hk.1 J.K_pos])
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans low.le)).mpr
    ⟨low.le,(div_lt_iff₀ dp).mpr (by dsimp [den]; nlinarith [mul_pos hk.1 (sub_pos.mpr hi)])⟩

/-- On radii near the short minimum the entire physical ray fiber in this
period consists precisely of its seam sources. -/
theorem short_physical_partition {n : ℕ} (hn : 0<n) {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    ∀ᶠ R in nhds (Seam.threshold n (sin α)), 0<R →
      physicalRayFiber α R ∩ actualPeriodWindow n=Seam.cellSources (sin α) R n := by
  filter_upwards [short_minimum_off_exclusion hn ha] with R off
  intro hr
  rw [physical_ray_partition ha hr]
  ext z
  constructor
  · rintro ⟨h,win⟩
    rcases h with seam|other
    · obtain ⟨j,hj⟩ := mem_iUnion.mp seam
      have per := hj.choose_spec.1.2.2.1
      change ⌊z.2.2/(4*(z.1*K z.1))⌋₊=j at per
      exact per.symm.trans win ▸ hj
    · obtain ⟨j,hj⟩ := mem_iUnion.mp other
      have idx : j=n := (off_actual_period j hj).symm.trans win
      subst j
      obtain ⟨v,hv,_⟩ := hj
      rw [off hr] at hv
      exact hv.elim
  · exact fun h => ⟨Or.inl (mem_iUnion.mpr ⟨n,h⟩),h.choose_spec.1.2.2.1⟩

private theorem short_threshold_pos {n : ℕ} {s : ℝ} (sp : 0<s) (sl : s<1) (hn : 0<n) :
    0<Seam.threshold n s := by
  obtain ⟨c,hc,mn,eq⟩ := Seam.threshold_attained sp sl hn
  have L := (full s sp sl).E_lt_K
  rw [full_E,full_K] at L
  have len : 0<Floquet.length s := mul_pos (by norm_num) (sub_pos.mpr L)
  have q : 0≤artanh s-s := by
    rw [← Seam.short_at_one sp sl]
    exact intervalIntegral.integral_nonneg sp.le (fun x _ => by unfold Seam.shortDensity; positivity)
  rw [eq]
  exact lt_trans (add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast hn) len) (by linarith))
      (Seam.minimum_bounds sp sl hn hc mn).1

/-- The full physical fiber in the period neighborhood of a short minimum
has zero, one and two sources just below, at and just above its radius. -/
theorem short_physical_local_count {n : ℕ} (hn : 0<n) {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    let s := sin α
    let S := Seam.threshold n s
    ∃ c ∈ Ioo (s^2) 1, Seam.shortRadius n s c=S ∧
      actualPeriodWindow n∈nhds (Seam.decode s n (false,c)) ∧
      ∀ᶠ R in nhds S, (physicalRayFiber α R ∩ actualPeriodWindow n).encard=
        if R<S then 0 else if R=S then 1 else 2 := by
  intro s S
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have sl := (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1,pi_pos]) le_rfl ha.2).trans_eq sin_pi_div_two
  obtain ⟨c,hc,mn,eq⟩ := Seam.threshold_attained sp sl hn
  have pos : 0<S := short_threshold_pos sp sl hn
  refine ⟨c,hc,eq.symm,short_period_window_nhds n sp hc,?_⟩
  filter_upwards [short_physical_partition hn ha,Ioi_mem_nhds pos] with R part hr
  rw [part hr,Seam.positive_source_count sp sl hn hc mn R,← eq]

theorem short_decode_continuous (n : ℕ) {s c : ℝ} (hs : 0<s) (hc : c∈Ioo (s^2) 1) :
    ContinuousAt (fun m => Seam.decode s n (false,m)) c := by
  let k := sqrt c
  have above : s<k := (lt_sqrt hs.le).mpr hc.1
  have hk : k∈Ioo (0:ℝ) 1 := ⟨hs.trans above,by simpa [k] using sqrt_lt_sqrt ((sq_nonneg s).trans hc.1.le) hc.2⟩
  have integral (g : ℝ → ℝ) (hg : ContinuousAt g c) :
      ContinuousAt (fun m => firstIntegral (sqrt m) (g m)) c :=
    ContinuousAt.comp (g:=fun v : ℝ×ℝ => firstIntegral v.1 v.2)
      (firstIntegral_joint_continuousAt k (g c) hk.1 hk.2) (f:=fun m => (sqrt m,g m))
      (continuous_sqrt.continuousAt.prodMk hg)
  have ck : ContinuousAt (fun m => K (sqrt m)) c := integral _ continuousAt_const
  have cu : ContinuousAt (fun m => Seam.quarterPhase s (sqrt m)) c :=
    integral _ (continuous_arcsin.continuousAt.comp (continuousAt_const.div continuous_sqrt.continuousAt hk.1.ne'))
  have phase := (continuousAt_const.mul ck : ContinuousAt (fun m => 2*K (sqrt m)) c).sub cu
  exact continuous_sqrt.continuousAt.prodMk (phase.prodMk
    ((continuous_sqrt.continuousAt.mul ((continuousAt_const.mul ck).sub (continuousAt_const.mul phase))).add
      (continuousAt_const.mul (continuousAt_const.mul (continuous_sqrt.continuousAt.mul ck)))))

/-- All short-fold sources of the selected period concentrate at the physical
minimum in every prescribed neighborhood of that source. -/
theorem short_fold_concentration {s c : ℝ} (hs : 0<s) (hs1 : s<1) {n : ℕ} (hn : 0<n)
    (hc : c∈Ioo (s^2) 1) (mn : IsMinOn (Seam.shortRadius n s) (Ioo (s^2) 1) c)
    {U : Set (ℝ×ℝ×ℝ)} (hU : U∈nhds (Seam.decode s n (false,c))) :
    ∀ᶠ R in nhds (Seam.shortRadius n s c), Seam.cellSources s R n ⊆ U := by
  let f := Seam.shortRadius n s
  have pre := short_decode_continuous n hs hc hU
  obtain ⟨a,b,⟨ac,cb⟩,inside⟩ := mem_nhds_iff_exists_Ioo_subset.mp pre
  obtain ⟨l,hl,lc⟩ := exists_between (max_lt hc.1 ac)
  obtain ⟨r,cr,hr⟩ := exists_between (lt_min hc.2 cb)
  obtain ⟨d,hd,z,down,up⟩ := Seam.minimum_branches hs hs1 hn
  have crit := (mn.isLocalMin (Ioo_mem_nhds hc.1 hc.2)).deriv_eq_zero
  obtain rfl : d=c := (Seam.radius_slope_increasing hs hs1 n).injOn hd hc (z.trans crit.symm)
  have ll : s^2<l := (le_max_left _ _).trans_lt hl
  have rr : r<1 := hr.trans_le (min_le_left _ _)
  have low : f d<f l := down ⟨ll,lc.le⟩ ⟨hd.1,le_rfl⟩ lc
  have high : f d<f r := up ⟨le_rfl,hd.2⟩ ⟨cr.le,rr⟩ cr
  have join : f d<Seam.joinRadius n s := Seam.minimum_below_join hs hs1 hn hd mn
  filter_upwards [Iio_mem_nhds low,Iio_mem_nhds high,Iio_mem_nhds join] with R lo hi below
  change R<Seam.joinRadius n s at below
  intro x hx
  obtain ⟨q,tag,rfl⟩ := (Seam.parameter_source_bijection hs hs1 R n).surjOn hx
  rcases tag with (⟨m,⟨dom,val⟩,rfl⟩|⟨m,⟨dom,val⟩,rfl⟩)|edge
  · have lm : l<m := by
      by_contra! h
      exact lo.not_ge (val ▸ down.antitoneOn ⟨dom.1,h.trans lc.le⟩ ⟨ll,lc.le⟩ h)
    have mr : m<r := by
      by_contra! h
      exact hi.not_ge (val ▸ up.monotoneOn ⟨cr.le,rr⟩ ⟨cr.le.trans h,dom.2⟩ h)
    exact inside ⟨((le_max_right _ _).trans_lt hl).trans lm,mr.trans (hr.trans_le (min_le_right _ _))⟩
  · exact False.elim (below.not_ge (show Seam.joinRadius n s<R from val ▸ (Seam.long_range hs hs1 n).mapsTo dom).le)
  · change q∈(if Seam.joinRadius n s=R then {(true,s^2)} else (∅ : Set (Bool×ℝ))) at edge
    simp [below.ne'] at edge

/-- The count persists after shrinking the physical period neighborhood
by any neighborhood of the minimizing source. -/
theorem short_fold_neighborhood_count {n : ℕ} (hn : 0<n) {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    let s := sin α
    let S := Seam.threshold n s
    ∃ c ∈ Ioo (s^2) 1, Seam.shortRadius n s c=S ∧
      ∀ U ∈ nhds (Seam.decode s n (false,c)), ∀ᶠ R in nhds S,
        (physicalRayFiber α R ∩ actualPeriodWindow n ∩ U).encard=
          if R<S then 0 else if R=S then 1 else 2 := by
  intro s S
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have sl := (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1,pi_pos]) le_rfl ha.2).trans_eq sin_pi_div_two
  obtain ⟨c,hc,rad,_,count⟩ := short_physical_local_count hn ha
  obtain ⟨d,hd,mn,eq⟩ := Seam.threshold_attained sp sl hn
  have minc : IsMinOn (Seam.shortRadius n s) (Ioo (s^2) 1) c := by
    intro x hx
    change Seam.shortRadius n s c≤Seam.shortRadius n s x
    rw [rad,eq]; exact mn hx
  refine ⟨c,hc,rad,?_⟩
  intro U hU
  have limit := short_fold_concentration sp sl hn hc minc hU
  rw [rad] at limit
  have positive : 0<S := short_threshold_pos sp sl hn
  filter_upwards [count,short_physical_partition hn ha,limit,Ioi_mem_nhds positive] with R card part sub hr
  rw [part hr] at card ⊢
  rwa [inter_eq_left.mpr sub]

end JacobiConcrete
