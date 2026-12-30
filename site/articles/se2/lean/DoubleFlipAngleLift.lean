import SE2Conjugate.DoubleFlipSmoothCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace DoubleFlip
open Real Set Filter
open scoped Topology

/-- Use the signed sine as a local denominator at a cosine flip. -/
def lowerAngle (s c : ℝ) := -π/2 + arctan (c/(-s))
def upperAngle (s c : ℝ) := π/2 - arctan (c/s)

private theorem unit_chart {s c K : ℝ} (hs : 0<s) (hk : 0<K) (circle : c^2+s^2=K^2) :
    K*cos (arctan (c/s))=s ∧ K*sin (arctan (c/s))=c := by
  have rad : sqrt (1+(c/s)^2)=K/s := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (div_nonneg hk.le hs.le)).mp
    rw [sq_sqrt (by positivity)]
    field_simp [hs.ne']; linarith
  rw [cos_arctan,sin_arctan,rad]
  constructor <;> field_simp [hk.ne',hs.ne']

/-- The selected lifts realize both signed circle coordinates and the
forward arc, including at a zero of either cosine. -/
theorem signed_angle_lifts {s₀ c₀ s₁ c₁ K : ℝ} (h₀ : s₀<0) (h₁ : 0<s₁) (hk : 0<K)
    (left : c₀^2+s₀^2=K^2) (right : c₁^2+s₁^2=K^2) :
    let l := lowerAngle s₀ c₀
    let r := upperAngle s₁ c₁
    r-l∈Ioo 0 (2*π) ∧ K*sin l=s₀ ∧ K*cos l=c₀ ∧ K*sin r=s₁ ∧ K*cos r=c₁ := by
  have L := unit_chart (neg_pos.mpr h₀) hk (by simpa using left : c₀^2+(-s₀)^2=K^2)
  have R := unit_chart h₁ hk right
  have lo := arctan_mem_Ioo (c₀/(-s₀))
  have hi := arctan_mem_Ioo (c₁/s₁)
  dsimp only [lowerAngle,upperAngle]
  refine ⟨⟨by linarith [lo.1,hi.1,lo.2,hi.2],by linarith [lo.1,hi.1]⟩,?_,?_,?_,?_⟩
  all_goals simp only [neg_div,sin_add,cos_add,sin_sub,cos_sub,sin_neg,cos_neg,sin_pi_div_two,
    cos_pi_div_two,zero_mul,one_mul,neg_mul,add_zero,zero_add,sub_zero,zero_sub] at *
  all_goals linarith [L.1,L.2,R.1,R.2]

def movingLower (k κ a t w : ℝ) :=
  lowerAngle (shiftedSine (initialLeftSine k κ t) (t^2*w/2)) (t*scaledLeftCosine k κ a t w)
def movingUpper (k κ a t w : ℝ) :=
  upperAngle (shiftedSine (initialRightSine k κ t) (t^2*w/2))
    (t*(scaledLeftCosine k κ a t w-scaledWidth k κ a t w))

/-- The first scale derivatives of the endpoint lifts are the signed
cosine profiles divided by the limiting modulus. -/
theorem moving_angle_rates {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (κ a w : ℝ)
    (hb : circleWidth k a w≠0) :
    let C := leftCosineProfile k (sqrt (1-k^2)) κ a w
    HasDerivAt (fun t => movingLower k κ a t w) (C/k) 0 ∧
    HasDerivAt (fun t => movingUpper k κ a t w) (-(C-circleWidth k a w)/k) 0 := by
  let C := fun t => scaledLeftCosine k κ a t w
  let B := fun t => scaledWidth k κ a t w
  let s := fun t => shiftedSine (initialLeftSine k κ t) (t^2*w/2)
  let r := fun t => shiftedSine (initialRightSine k κ t) (t^2*w/2)
  have sc := (moving_circle_smooth (k:=fun _ : ℝ => k) (κ:=fun _ => κ) (a:=fun _ => a)
    (t:=id) (w:=fun _ => w) contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_id
    contDiffAt_const hk rfl hb).1
  have cv : C 0=leftCosineProfile k (sqrt (1-k^2)) κ a w :=
    tendsto_nhds_unique sc.continuousAt (moving_left_cosine_limit k κ a w hb)
  have bv : B 0=circleWidth k a w := (scaled_rotation_bounds k κ a 0 w).1
  have sl : s 0= -k := by simp [s,shiftedSine,initialLeftSine]
  have sr : r 0=k := by simp [r,shiftedSine,initialRightSine]
  have sb : ContinuousAt B 0 := by unfold B scaledWidth;fun_prop [continuous_sinc]
  have cs : ContinuousAt s 0 := by unfold s shiftedSine initialLeftSine circleSpeed;fun_prop
  have cr : ContinuousAt r 0 := by unfold r shiftedSine initialRightSine circleSpeed;fun_prop
  have slope (f : ℝ → ℝ) (cf : ContinuousAt f 0) : HasDerivAt (fun t => t*f t) (f 0) 0 := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply (cf.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have nz : t ≠ 0 := ht
    simp [slope,field,nz]
  have lower := (slope (fun t => C t/(-s t)) (sc.continuousAt.div cs.neg (by rw [sl];simpa using hk.1.ne'))).arctan
  have upper := (slope (fun t => (C t-B t)/r t) ((sc.continuousAt.sub sb).div cr (sr.trans_ne hk.1.ne'))).arctan
  have eqL : (fun t => movingLower k κ a t w) = fun t => -π/2+arctan (t*(C t/(-s t))) := by
    funext t; simp [movingLower,lowerAngle,C,s,mul_div_assoc]
  have eqR : (fun t => movingUpper k κ a t w) = fun t => π/2-arctan (t*((C t-B t)/r t)) := by
    funext t; simp [movingUpper,upperAngle,C,B,r,mul_div_assoc]
  rw [eqL,eqR]
  constructor
  · apply (lower.const_add (-π/2)).congr_deriv
    simp [sl,cv]
  · apply (upper.const_sub (π/2)).congr_deriv
    simp [sr,cv,bv]; ring

end DoubleFlip
