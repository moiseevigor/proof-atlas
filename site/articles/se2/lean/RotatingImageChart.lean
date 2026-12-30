import SE2Conjugate.SeparatrixRegularity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UnitInterval

noncomputable section
namespace SE2Inverse.Separatrix
open Real Set Topology ContDiff

abbrev TargetTriple := (ℝ × ℝ) × ℝ

/-- Coordinates are ((U,V),W). The two multipliers choose the signs of U and W. -/
def strictRegion (a b : ℝ) : Set TargetTriple :=
  {x | 0<b*x.2 ∧ heightAt (x.1.2,b*x.2)<a*x.1.1}

/-- Free Euclidean coordinates are ((V, log |W|), log gap). -/
def fromLogCoordinates (a b : ℝ) (y : TargetTriple) : TargetTriple :=
  ((a*(heightAt (y.1.1,exp y.1.2)+exp y.2),y.1.1),b*exp y.1.2)

def toLogCoordinates (a b : ℝ) (x : TargetTriple) : TargetTriple :=
  ((x.1.2,log (b*x.2)),log (a*x.1.1-heightAt (x.1.2,b*x.2)))

private theorem twice_sign {a : ℝ} (h : a^2=1) (u : ℝ) : a*(a*u)=u := by
  rw [← mul_assoc,← sq,h,one_mul]

theorem signed_region_coordinates (a b : ℝ) (ha : a^2=1) (hb : b^2=1) :
    (∀ y, fromLogCoordinates a b y ∈ strictRegion a b ∧
      toLogCoordinates a b (fromLogCoordinates a b y)=y) ∧
    ∀ x∈strictRegion a b, fromLogCoordinates a b (toLogCoordinates a b x)=x := by
  constructor
  · intro y
    simp [fromLogCoordinates,toLogCoordinates,strictRegion,twice_sign ha,twice_sign hb,exp_pos]
  · intro x hx
    have H : 0<b*x.2 ∧ heightAt (x.1.2,b*x.2)<a*x.1.1 := hx
    simp [fromLogCoordinates,toLogCoordinates,exp_log H.1,exp_log (sub_pos.mpr H.2),
      twice_sign ha,twice_sign hb]

theorem signed_region_chart_analytic (a b : ℝ) :
    (∀ y, AnalyticAt ℝ (fromLogCoordinates a b) y) ∧
    ∀ x∈strictRegion a b, AnalyticAt ℝ (toLogCoordinates a b) x := by
  constructor
  · intro y
    have H := (height_analytic y.1.1 (exp_pos y.1.2)).contDiffAt (n:=ω)
    have C : ContDiffAt ℝ ω (fun v : TargetTriple => (v.1.1,exp v.1.2)) y := by fun_prop
    have A := H.comp y C
    apply ContDiffAt.analyticAt
    unfold fromLogCoordinates
    exact (((contDiffAt_const.mul (A.add (by fun_prop))).prodMk (by fun_prop)).prodMk (by fun_prop))
  · intro x hx
    have H : 0<b*x.2 ∧ heightAt (x.1.2,b*x.2)<a*x.1.1 := hx
    have C : ContDiffAt ℝ ω (fun v : TargetTriple => (v.1.2,b*v.2)) x := by fun_prop
    have A := ((height_analytic x.1.2 H.1).contDiffAt (n:=ω)).comp x C
    have gap : ContDiffAt ℝ ω (fun v : TargetTriple => a*v.1.1-heightAt (v.1.2,b*v.2)) x :=
      (by fun_prop : ContDiffAt ℝ ω (fun v : TargetTriple => a*v.1.1) x).sub A
    apply ContDiffAt.analyticAt
    unfold toLogCoordinates
    exact ((by fun_prop : ContDiffAt ℝ ω (fun v : TargetTriple => v.1.2) x).prodMk
      ((by fun_prop : ContDiffAt ℝ ω (fun v : TargetTriple => b*v.2) x).log H.1.ne')).prodMk
      (gap.log (sub_pos.mpr H.2).ne')

def signedRegionHomeomorph (a b : ℝ) (ha : a^2=1) (hb : b^2=1) :
    TargetTriple ≃ₜ strictRegion a b where
  toFun y := ⟨fromLogCoordinates a b y,((signed_region_coordinates a b ha hb).1 y).1⟩
  invFun x := toLogCoordinates a b x
  left_inv y := ((signed_region_coordinates a b ha hb).1 y).2
  right_inv x := Subtype.ext ((signed_region_coordinates a b ha hb).2 x x.2)
  continuous_toFun := (continuous_iff_continuousAt.mpr fun y =>
    ((signed_region_chart_analytic a b).1 y).continuousAt).subtype_mk _
  continuous_invFun := continuous_iff_continuousAt.mpr fun x =>
    ((signed_region_chart_analytic a b).2 x x.2).continuousAt.comp continuous_subtype_val.continuousAt

private theorem height_positive (V : ℝ) {w : ℝ} (hw : 0<w) : 0<height V w hw := by
  let p := parameter V w hw
  have hp : 0<p := (graph_root_unique V hw).choose_spec.1.1
  obtain ⟨c,hc,rate⟩ := exists_hasDerivAt_eq_slope sinh cosh hp
    continuous_sinh.continuousOn (fun t _ => hasDerivAt_sinh t)
  simp only [sinh_zero,sub_zero] at rate
  have less : cosh c < cosh p := cosh_strictMonoOn hc.1.le hp.le hc.2
  change 0<w*(p*cosh p/sinh p-1)
  apply mul_pos hw (sub_pos.mpr ((one_lt_div (sinh_pos_iff.mpr hp)).mpr ?_))
  linarith [(div_lt_iff₀ hp).mp (rate ▸ less : sinh p/p<cosh p)]

/-- Membership agrees with the manuscript's absolute-value inequality and the
two ordinary sign conditions. -/
theorem signed_region_iff (a b : ℝ) (ha : a^2=1) (hb : b^2=1) (x : TargetTriple) :
    x ∈ strictRegion a b ↔ 0<a*x.1.1 ∧ 0<b*x.2 ∧ heightAt (x.1.2,|x.2|)< |x.1.1| := by
  have mag (s t : ℝ) (hs : s^2=1) (ht : 0<s*t) : |t|=s*t := by
    have H := abs_of_pos ht
    simpa [abs_mul,show |s|=1 from (sq_eq_one_iff.mp hs).elim (fun e => by simp [e]) (fun e => by simp [e])] using H
  constructor
  · intro hx
    obtain ⟨hw,h⟩ := hx
    have pos := height_positive x.1.2 hw
    change 0<height x.1.2 (b*x.2) hw at pos
    have pos' : 0<heightAt (x.1.2,b*x.2) := by simpa [heightAt,rootAt,hw,height] using pos
    have hu := pos'.trans h
    exact ⟨hu,hw,by rwa [mag b _ hb hw,mag a _ ha hu]⟩
  · rintro ⟨hu,hw,h⟩
    exact ⟨hw,by rwa [mag b _ hb hw,mag a _ ha hu] at h⟩

def multiplier (positive : Bool) : ℝ := if positive then 1 else -1

private theorem multiplier_sq (s : Bool) : multiplier s^2=1 := by cases s <;> norm_num [multiplier]

theorem strict_region_partition (x : TargetTriple) :
    (x.2≠0 ∧ heightAt (x.1.2,|x.2|)< |x.1.1|) ↔
      ∃! s : Bool × Bool, x ∈ strictRegion (multiplier s.1) (multiplier s.2) := by
  have char (s : Bool × Bool) := signed_region_iff _ _ (multiplier_sq s.1) (multiplier_sq s.2) x
  constructor
  · rintro ⟨hw,h⟩
    have H := height_positive x.1.2 (abs_pos.mpr hw)
    have hpos : 0<heightAt (x.1.2,|x.2|) := by simpa [heightAt,rootAt,abs_pos.mpr hw,height] using H
    have sign_unique (v : ℝ) (hv : v≠0) : ∃! s, 0<multiplier s*v := by
      rcases lt_or_gt_of_ne hv with neg | pos
      · exact ⟨false,by simpa [multiplier] using neg,fun s hs => by cases s <;> simp [multiplier] at hs ⊢ <;> linarith⟩
      · exact ⟨true,by simpa [multiplier] using pos,fun s hs => by cases s <;> simp [multiplier] at hs ⊢ <;> linarith⟩
    obtain ⟨a,ha,ua⟩ := sign_unique _ (abs_pos.mp (hpos.trans h))
    obtain ⟨b,hb,ub⟩ := sign_unique _ hw
    refine ⟨(a,b),(char _).mpr ⟨ha,hb,h⟩,?_⟩
    intro s hs
    have C := (char s).mp hs
    exact Prod.ext (ua _ C.1) (ub _ C.2.1)
  · rintro ⟨s,hs,_⟩
    have C := (char s).mp hs
    exact ⟨right_ne_zero_of_mul C.2.1.ne',C.2.2⟩

theorem signed_region_open (a b : ℝ) : IsOpen (strictRegion a b) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨hw,h⟩ := hx
  have B : Continuous (fun t : TargetTriple => b*t.2) := by fun_prop
  have U : Continuous (fun t : TargetTriple => a*t.1.1) := by fun_prop
  have C : Continuous (fun t : TargetTriple => (t.1.2,b*t.2)) := by fun_prop
  have A := (height_analytic x.1.2 hw).continuousAt.comp (f:=fun t : TargetTriple => (t.1.2,b*t.2)) C.continuousAt
  exact ((continuousAt_const (y := (0:ℝ))).eventually_lt B.continuousAt hw).and
    (A.eventually_lt U.continuousAt h)

theorem signed_region_connected (a b : ℝ) (ha : a^2=1) (hb : b^2=1) :
    IsConnected (strictRegion a b) := by
  let e := signedRegionHomeomorph a b ha hb
  let f (v : TargetTriple) : TargetTriple := e v
  have C : Continuous f := continuous_subtype_val.comp e.continuous
  have image : f '' univ = strictRegion a b := by
    ext x
    exact ⟨fun ⟨v,_,h⟩ => h ▸ (e v).2,fun hx =>
      ⟨e.symm ⟨x,hx⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩⟩
  rw [← image]
  exact isConnected_univ.image f C.continuousOn

/-- Translation along a line in chart coordinates preserves the time slice. -/
private def translateInterval (d : TargetTriple) : unitInterval × TargetTriple ≃ₜ unitInterval × TargetTriple where
  toFun v := (v.1,v.2+(v.1:ℝ) • d)
  invFun v := (v.1,v.2-(v.1:ℝ) • d)
  left_inv v := by simp
  right_inv v := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def regionIsotopy (a b : ℝ) (ha : a^2=1) (hb : b^2=1) (x y : strictRegion a b) :
    unitInterval × strictRegion a b ≃ₜ unitInterval × strictRegion a b :=
  let e := signedRegionHomeomorph a b ha hb
  let c := (Homeomorph.refl unitInterval).prodCongr e
  (c.symm.trans (translateInterval (e.symm y-e.symm x))).trans c

theorem region_isotopy_endpoints (a b : ℝ) (ha : a^2=1) (hb : b^2=1) (x y : strictRegion a b) :
    (∀ v, (regionIsotopy a b ha hb x y v).1=v.1) ∧
    (∀ z, regionIsotopy a b ha hb x y (0,z)=(0,z)) ∧ regionIsotopy a b ha hb x y (1,x)=(1,y) := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro z
    change ((0:unitInterval),(signedRegionHomeomorph a b ha hb)
      ((signedRegionHomeomorph a b ha hb).symm z+(0:ℝ) • _))=_
    simp
  · change ((1:unitInterval),(signedRegionHomeomorph a b ha hb)
      ((signedRegionHomeomorph a b ha hb).symm x+(1:ℝ) • _))=_
    simp

/-- Postcomposing a proper endpoint map with this isotopy gives a proper
homotopy on the entire closed time interval. -/
theorem region_homotopy_proper {X : Type*} [TopologicalSpace X]
    (a b : ℝ) (ha : a^2=1) (hb : b^2=1) (x y : strictRegion a b)
    {f : X → strictRegion a b} (hf : IsProperMap f) :
    IsProperMap (fun v : unitInterval × X => (regionIsotopy a b ha hb x y (v.1,f v.2)).2) :=
  isProperMap_snd_of_compactSpace.comp ((regionIsotopy a b ha hb x y).isProperMap.comp (isProperMap_id.prodMap hf))

end SE2Inverse.Separatrix
