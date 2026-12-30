import SE2Conjugate.DilationReconstruction

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter
open scoped Topology ContDiff

/-- Acute signed sources at the dilated endpoint, in modulus-amplitude coordinates. -/
def dilationSources (U V w ν ε s : ℝ) : Set (ℝ×ℝ) :=
  {p | p.1∈Ioo (0:ℝ) 1 ∧ p.2∈Ioo (0:ℝ) (π/2) ∧ angleRatio w p.1 p.2<1 ∧
    signedU ε w p.1 p.2 (s*ν)=s*U ∧ signedV ε w p.1 p.2 (s*ν)=s*V}

private theorem unique_at_offset {U V w ν ε s x : ℝ} (hu : 0<U) (hw : 0<w) (hs : 0<s)
    (hz : 0<V-ε*(1/s)*x) {p : ℝ×ℝ} (hp : p∈dilationSources U V w ν ε s)
    (off : offset w p.1 p.2=x) :
    ∃! q : ℝ×ℝ, q.1∈Ioo (0:ℝ) 1 ∧ q.2∈Ioo (0:ℝ) (π/2) ∧ angleRatio w q.1 q.2<1 ∧
      offset w q.1 q.2=x ∧ signedU ε w q.1 q.2 (s*ν)=s*U ∧ signedV ε w q.1 q.2 (s*ν)=s*V := by
  obtain ⟨hk,ha,inside,u,v⟩ := hp
  refine ⟨p,⟨hk,ha,inside,off,u,v⟩,?_⟩
  have P := dilation_source_inverse hu hw hs hk ha inside u v
  rw [off] at P
  rintro q ⟨jk,ja,inj,eqn,uj,vj⟩
  have Q := dilation_source_inverse hu hw hs jk ja inj uj vj
  rw [eqn] at Q
  exact Prod.ext ((Q hz).1.trans (P hz).1.symm) ((Q hz).2.trans (P hz).2.symm)

private theorem dilation_eventually_admissible {U V w x ε : ℝ} (hu : 0<U) (hv : 0<V)
    (hx : x∈Ioo (0:ℝ) 1) (hm : dilationMu U V w x∈Ioo (0:ℝ) 1) :
    ∀ᶠ p in 𝓝 ((0,x) : ℝ×ℝ), 0<V-ε*p.1*p.2 ∧
      dilationMu U (V-ε*p.1*p.2) w p.2∈Ioo (0:ℝ) 1 := by
  let z := fun p : ℝ×ℝ => V-ε*p.1*p.2
  let m := fun p : ℝ×ℝ => dilationMu U (z p) w p.2
  let base : ℝ×ℝ := (0,x)
  have z0 : z base=V := by simp [z,base]
  have mm : m base=dilationMu U V w x := by dsimp only [m]; rw [z0]
  have zc : ContinuousAt z base := by unfold z; fun_prop
  have den : 0<U^2*x^2+V^2 := by positivity
  have xpos := hx.1
  have sig : 0<dilationSigma U V x := by unfold dilationSigma; positivity
  have sigc : ContinuousAt (fun p : ℝ×ℝ => dilationSigma U (z p) p.2) base := by
    unfold dilationSigma; fun_prop (disch := simpa [base,z] using den.ne')
  have mc : ContinuousAt m base := by
    unfold m dilationMu
    apply ContinuousAt.div
    · fun_prop
    · exact continuousAt_const.mul sigc
    · simpa only [z0] using mul_ne_zero (show (1+w^2:ℝ)≠0 by positivity) sig.ne'
  have hz : ∀ᶠ p in 𝓝 base, 0<z p := zc.eventually (lt_mem_nhds (z0.symm ▸ hv))
  have hmu : ∀ᶠ p in 𝓝 base, m p∈Ioo (0:ℝ) 1 := mc (isOpen_Ioo.mem_nhds (mm.symm ▸ hm))
  exact hz.and hmu

private theorem window_source_count {U V w ν ε s t : ℝ} {O : Set ℝ}
    (hu : 0<U) (hw : 0<w) (hs : 0<s) (ht : t∈O) (inside : O⊆Ioo (0:ℝ) 1)
    (root : dilationResidual U V w ν ε (1/s,t)=0)
    (localization : ∀ y∈O, (dilationResidual U V w ν ε (1/s,y)=0 ↔ t=y) ∧
      0<V-ε*(1/s)*y ∧ dilationMu U (V-ε*(1/s)*y) w y∈Ioo (0:ℝ) 1) :
    ∃! p : ℝ×ℝ, p∈dilationSources U V w ν ε s ∧ offset w p.1 p.2∈O := by
  obtain ⟨_,zt,mt⟩ := localization t ht
  obtain ⟨p,⟨hk,ha,ad,off,u,v⟩,uniq⟩ :=
    (dilation_root_iff_unique_source hu hw hs (inside ht) zt mt).mp root
  refine ⟨p,⟨⟨hk,ha,ad,u,v⟩,off ▸ ht⟩,?_⟩
  rintro q ⟨hq,oq⟩
  obtain ⟨only,hz,hm⟩ := localization (offset w q.1 q.2) oq
  have yr := (dilation_root_iff_unique_source hu hw hs (inside oq) hz hm).mpr
    (unique_at_offset hu hw hs hz hq rfl)
  exact uniq q ⟨hq.1,hq.2.1,hq.2.2.1,(only.mp yr).symm,hq.2.2.2⟩

/-- A graph valid near (0,x) lies in a fixed open window at large scale.
Any prescribed open window can be used as an outer bound. -/
private theorem graph_window_at_infinity {x : ℝ} {g : ℝ → ℝ} {G : ℝ×ℝ → Prop}
    {Z : ℝ → ℝ → Prop} {W : Set ℝ} (op : IsOpen W) (xw : x∈W)
    (g0 : g 0=x) (cont : ContinuousAt g 0)
    (zeros : ∀ᶠ t in 𝓝 0, Z t (g t)) (joint : ∀ᶠ p in 𝓝 ((0,x) : ℝ×ℝ), G p) :
    ∃ O : Set ℝ, IsOpen O ∧ x∈O ∧ O⊆W ∧ ∀ᶠ s in atTop,
      g (1/s)∈O ∧ Z (1/s) (g (1/s)) ∧ ∀ y∈O, G (1/s,y) := by
  obtain ⟨T,B,ot,zt,ob,xb,rect⟩ := mem_nhds_prod_iff'.mp joint
  let O := B ∩ W
  have oo : IsOpen O := ob.inter op
  have xo : x∈O := ⟨xb,xw⟩
  refine ⟨O,oo,xo,inter_subset_right,?_⟩
  have go : ∀ᶠ t in 𝓝 0, g t∈O := cont (oo.mem_nhds (g0.symm ▸ xo))
  have inv : Tendsto (fun s : ℝ => 1/s) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ))
  filter_upwards [inv (ot.mem_nhds zt),inv go,inv zeros] with s st gs zr
  exact ⟨gs,zr,fun y hy => rect (a:=(1/s,y)) ⟨st,hy.1⟩⟩

/-- In an arbitrarily small open window about a simple limiting root, exactly
one signed source exists at every sufficiently large scale. -/
theorem dilation_local_source_count {U V w ν ε x : ℝ} (hu : 0<U) (hv : 0<V) (hw : 0<w)
    (hn : 0<ν) (hx : x∈Ioo (0:ℝ) 1) {W : Set ℝ} (op : IsOpen W) (xw : x∈W) :
    let R := sqrt (U^2+V^2)
    let L := limitingModulus (U/R) (V/R) w
    L x∈Ioo (0:ℝ) 1 → 2*ν*completeGap (L x)=R/sqrt (1+w^2) → deriv L x≠0 →
    ∃ O : Set ℝ, IsOpen O ∧ x∈O ∧ O⊆W ∧ ∀ᶠ s in atTop,
      ∃! p : ℝ×ℝ, p∈dilationSources U V w ν ε s ∧ offset w p.1 p.2∈O := by
  intro R L hm root simple
  obtain ⟨g,g0,analytic,zeros,graph⟩ := dilation_local_branch (ε:=ε) hu hv hn hx hm root simple
  let good := fun p : ℝ×ℝ =>
    (dilationResidual U V w ν ε p=0 ↔ g p.1=p.2) ∧
    0<V-ε*p.1*p.2 ∧ dilationMu U (V-ε*p.1*p.2) w p.2∈Ioo (0:ℝ) 1
  have joint : ∀ᶠ p in 𝓝 ((0,x) : ℝ×ℝ), good p :=
    graph.and (dilation_eventually_admissible (ε:=ε) hu hv hx (by
      rwa [show dilationMu U V w x=L x from (dilation_zero_scale hu hv hx.1).1]))
  let Z := fun t y : ℝ => dilationResidual U V w ν ε (t,y)=0
  obtain ⟨O,oo,xo,sub,large⟩ := graph_window_at_infinity (Z:=Z) (G:=good)
    (op.inter isOpen_Ioo) (show x∈W∩Ioo (0:ℝ) 1 from ⟨xw,hx⟩) g0 analytic.continuousAt zeros joint
  refine ⟨O,oo,xo,fun _ h => (sub h).1,?_⟩
  filter_upwards [large,eventually_gt_atTop (0:ℝ)] with s h hs
  exact window_source_count hu hw hs h.1 (fun _ hy => (sub hy).2) h.2.1 h.2.2

/-- Above the threshold, the complete acute source set for a selected sign
is eventually a pair; the two sources have distinct, ordered offsets. -/
theorem dilation_eventual_two_sources {U V w ν m ε : ℝ} (hu : 0<U) (hv : 0<V)
    (hw : 0<w) (hn : 1≤ν) (hm : m∈Ioo (0:ℝ) 1) (sector : w*V<U)
    (root : 2*ν*completeGap m=sqrt (U^2+V^2)/sqrt (1+w^2))
    (above : targetThreshold U V w<m) (sign : ε^2=1) :
    ∀ᶠ s in atTop, ∃ p q : ℝ×ℝ,
      offset w p.1 p.2 < offset w q.1 q.2 ∧ dilationSources U V w ν ε s={p,q} := by
  let ρ := sqrt (U^2+V^2)
  have pos : 0<ρ := sqrt_pos.mpr (by positivity)
  have N := (dilation_zero_scale (w:=w) hu hv (show (0:ℝ)<1 by norm_num)).2
  have A : V/ρ*w<U/ρ := by field_simp [pos]; linarith
  obtain ⟨L,R,bl,lr,ru,_,roots,dl,dr⟩ :=
    dilation_limiting_roots (div_pos hu pos) (div_pos hv pos) hw N A above hm.2
  have lp : 0<L := lt_trans (div_pos (mul_pos (div_pos hv pos) hw) (div_pos hu pos)) bl
  have rp := lp.trans lr
  have hl := (roots L lp).mpr (Or.inl rfl)
  have hr := (roots R rp).mpr (Or.inr rfl)
  let c := (L+R)/2
  have lc : L<c := by dsimp [c]; linarith
  have cr : c<R := by dsimp [c]; linarith
  obtain ⟨O,lopen,lo,below,left⟩ := dilation_local_source_count (ε:=ε) hu hv hw
    (zero_lt_one.trans_le hn) ⟨lp,lr.trans ru⟩ isOpen_Iio lc (hl.symm ▸ hm) (hl.symm ▸ root) dl
  obtain ⟨P,ropen,rr,aboveC,right⟩ := dilation_local_source_count (ε:=ε) hu hv hw
    (zero_lt_one.trans_le hn) ⟨rp,ru⟩ isOpen_Ioi cr (hr.symm ▸ hm) (hr.symm ▸ root) dr
  obtain ⟨l,r,lb,less,_,rc,conf⟩ := dilation_two_root_confinement hu hv hw hn hm sector root above
  have lpos : 0<l := (div_pos (mul_pos hw hv) hu).trans lb
  have mem (t : ℝ) (tp : 0<t) (eqn : limitingModulus (U/ρ) (V/ρ) w t=m) : t∈O∪P := by
    rcases (roots t tp).mp eqn with rfl|rfl
    · exact Or.inl lo
    · exact Or.inr rr
  obtain ⟨S,_,cover⟩ := conf (O∪P) (lopen.union ropen)
    (mem l lpos ((rc l lpos).mpr (Or.inl rfl)))
    (mem r (lpos.trans less) ((rc r (lpos.trans less)).mpr (Or.inr rfl)))
  filter_upwards [left,right,eventually_ge_atTop S] with s ls rs large
  obtain ⟨p,⟨hp,op⟩,up⟩ := ls
  obtain ⟨q,⟨hq,pq⟩,uq⟩ := rs
  refine ⟨p,q,lt_trans (below op) (aboveC pq),?_⟩
  ext j
  constructor
  · intro hj
    obtain ⟨hk,ha,inside,u,v⟩ := hj
    rcases cover s large ε j.1 j.2 sign hk ha inside u v with h|h
    · exact Or.inl (up j ⟨⟨hk,ha,inside,u,v⟩,h⟩)
    · exact Or.inr (uq j ⟨⟨hk,ha,inside,u,v⟩,h⟩)
  · rintro (rfl|eqn)
    · exact hp
    · exact (show j=q from eqn) ▸ hq

/-- One sufficiently large scale threshold suffices for both signs. -/
theorem dilation_two_sources_both_signs {U V w ν m : ℝ} (hu : 0<U) (hv : 0<V)
    (hw : 0<w) (hn : 1≤ν) (hm : m∈Ioo (0:ℝ) 1) (sector : w*V<U)
    (root : 2*ν*completeGap m=sqrt (U^2+V^2)/sqrt (1+w^2))
    (above : targetThreshold U V w<m) :
    ∃ S>0, ∀ s≥S, ∀ ε : ℝ, ε^2=1 →
      ∃ p q : ℝ×ℝ, offset w p.1 p.2 < offset w q.1 q.2 ∧ dilationSources U V w ν ε s={p,q} := by
  have plus := dilation_eventual_two_sources (ε:=1) hu hv hw hn hm sector root above (by norm_num)
  have minus := dilation_eventual_two_sources (ε:=-1) hu hv hw hn hm sector root above (by norm_num)
  obtain ⟨S,large⟩ := eventually_atTop.1 (plus.and minus)
  refine ⟨max S 1,zero_lt_one.trans_le (le_max_right ..),?_⟩
  intro s hs ε sign
  rcases sq_eq_one_iff.mp sign with rfl|rfl
  · exact (large s ((le_max_left S 1).trans hs)).1
  · exact (large s ((le_max_left S 1).trans hs)).2

end JacobiConcrete.HalfTurn
