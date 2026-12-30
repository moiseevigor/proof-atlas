import SE2Conjugate.DoubleFlipMovingWidth

noncomputable section
namespace DoubleFlip
open Real Set Filter
open scoped Topology

def initialLeftSine (k κ t : ℝ) := -k*cos ((1-κ)*t)
def initialRightSine (k κ t : ℝ) := k*cos ((1+κ)*t)
def circleSpeed (s : ℝ) := sqrt (1-s^2)
def shiftedSine (s φ : ℝ) := s*cos φ+circleSpeed s*sin φ

/-- Difference of endpoint sine squares divided by t², extended to zero. -/
def scaledSquareDifference (k κ t w : ℝ) :=
  let l := initialLeftSine k κ t
  let r := initialRightSine k κ t
  (-4)*k^2*κ*sinc (2*t)*sinc (2*κ*t)*cos (t^2*w)+
    (r*circleSpeed r-l*circleSpeed l)*w*sinc (t^2*w)

def scaledLeftCosine (k κ a t w : ℝ) :=
  let b := scaledWidth k κ a t w
  (b+scaledSquareDifference k κ t w/b)/2

private theorem central_squares (k κ t : ℝ) :
    initialRightSine k κ t^2-initialLeftSine k κ t^2 =
      -k^2*sin (2*t)*sin (2*κ*t) := by
  unfold initialRightSine initialLeftSine
  rw [show (1+κ)*t=t+κ*t by ring,show (1-κ)*t=t-κ*t by ring,
    show 2*κ*t=2*(κ*t) by ring,cos_add,cos_sub,sin_two_mul,sin_two_mul]; ring

private theorem sin_factor (v : ℝ) : sin v=v*sinc v := by
  by_cases h : v=0
  · simp [h]
  · rw [sinc_of_ne_zero h]; field_simp

theorem moving_sine_squares {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (κ t w : ℝ) :
    let l := initialLeftSine k κ t
    let r := initialRightSine k κ t
    let φ := t^2*w/2
    shiftedSine r φ^2-shiftedSine l φ^2=t^2*scaledSquareDifference k κ t w := by
  intro l r φ
  have sq {z : ℝ} : (k*cos z)^2≤1 := by
    have hc : cos z^2≤1 := by nlinarith only [sin_sq_add_cos_sq z,sq_nonneg (sin z)]
    rw [mul_pow]; nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hc),hk.1,hk.2]
  have dl : circleSpeed l^2=1-l^2 := sq_sqrt (sub_nonneg.mpr (by simpa [l,initialLeftSine] using (sq (z:=(1-κ)*t))))
  have dr : circleSpeed r^2=1-r^2 := sq_sqrt (sub_nonneg.mpr sq)
  have trig : shiftedSine r φ^2-shiftedSine l φ^2=
      (r^2-l^2)*cos (2*φ)+(r*circleSpeed r-l*circleSpeed l)*sin (2*φ) := by
    unfold shiftedSine; rw [cos_two_mul',sin_two_mul]
    linear_combination sin φ^2*(dr-dl)
  rw [trig,central_squares,show 2*φ=t^2*w by dsimp [φ]; ring,
    sin_factor (2*t),sin_factor (2*κ*t),sin_factor (t^2*w)]
  unfold scaledSquareDifference; dsimp only [r,l]; ring

/-- The two circle equations and their signed cosine difference determine
the left endpoint cosine even when one endpoint cosine vanishes. -/
theorem moving_left_cosine {k κ a t w c₀ c₁ m' : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (ht : t≠0) (hb : scaledWidth k κ a t w≠0)
    (width : c₀-c₁=t*scaledWidth k κ a t w)
    (left : c₀^2+shiftedSine (initialLeftSine k κ t) (t^2*w/2)^2=m')
    (right : c₁^2+shiftedSine (initialRightSine k κ t) (t^2*w/2)^2=m') :
    c₀=t*scaledLeftCosine k κ a t w := by
  have h := moving_sine_squares hk κ t w
  dsimp only at h
  have eq : (c₀+c₁)*(c₀-c₁)=t^2*scaledSquareDifference k κ t w := by
    linear_combination left-right+h
  rw [width] at eq
  unfold scaledLeftCosine
  field_simp [hb]
  apply mul_left_cancel₀ ht
  linear_combination eq + t*scaledWidth k κ a t w*width

/-- The finite-angle scaled left cosine converges to the manuscript
profile everywhere its limiting width is nonzero. -/
theorem moving_left_cosine_limit (k κ a w : ℝ) (hb : circleWidth k a w≠0) :
    Tendsto (fun t => scaledLeftCosine k κ a t w) (𝓝 0)
      (𝓝 (leftCosineProfile k (sqrt (1-k^2)) κ a w)) := by
  have bw := (scaled_rotation_bounds k κ a 0 w).1
  have nz := bw.trans_ne hb
  have contB : Continuous (fun t => scaledWidth k κ a t w) := by
    unfold scaledWidth; fun_prop (disch := assumption) [continuous_sinc]
  have contD : Continuous (fun t => scaledSquareDifference k κ t w) := by
    unfold scaledSquareDifference initialLeftSine initialRightSine circleSpeed
    fun_prop (disch := assumption) [continuous_sinc]
  have cont : ContinuousAt (fun t => scaledLeftCosine k κ a t w) 0 :=
    (contB.continuousAt.add (contD.continuousAt.div contB.continuousAt nz)).div_const 2
  have val : scaledLeftCosine k κ a 0 w=leftCosineProfile k (sqrt (1-k^2)) κ a w := by
    simp [scaledLeftCosine,bw,leftCosineProfile,cosineDifference,scaledSquareDifference,
      initialLeftSine,initialRightSine,circleSpeed]
    ring
  exact val ▸ cont.tendsto

/-- The extension of the squared-modulus correction (m'−k²)/t². -/
def scaledModulus (k κ a t w : ℝ) :=
  let l := initialLeftSine k κ t
  let d := circleSpeed l
  let C := scaledLeftCosine k κ a t w
  C^2-(k*(1-κ)*sinc ((1-κ)*t))^2+
    (d^2-l^2)*(t*w/2*sinc (t^2*w/2))^2+l*d*w*sinc (t^2*w)

theorem moving_modulus_identity {k κ a t w c₀ c₁ m' : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (ht : t≠0) (hb : scaledWidth k κ a t w≠0)
    (width : c₀-c₁=t*scaledWidth k κ a t w)
    (left : c₀^2+shiftedSine (initialLeftSine k κ t) (t^2*w/2)^2=m')
    (right : c₁^2+shiftedSine (initialRightSine k κ t) (t^2*w/2)^2=m') :
    m'=k^2+t^2*scaledModulus k κ a t w := by
  let l := initialLeftSine k κ t
  let r := t^2*w/2
  have C := moving_left_cosine hk ht hb width left right
  have diff : shiftedSine l r^2-l^2=(circleSpeed l^2-l^2)*sin r^2+
      l*circleSpeed l*sin (2*r) := by
    unfold shiftedSine; rw [sin_two_mul]; linear_combination l^2*(sin_sq_add_cos_sq r)
  have circ : l^2+(k*((1-κ)*t)*sinc ((1-κ)*t))^2=k^2 := by
    rw [show k*((1-κ)*t)*sinc ((1-κ)*t)=k*sin ((1-κ)*t) by rw [sin_factor]; ring]
    unfold l initialLeftSine
    linear_combination k^2*(sin_sq_add_cos_sq ((1-κ)*t))
  change c₀^2+shiftedSine l r^2=m' at left
  rw [C] at left
  rw [show 2*r=t^2*w by dsimp [r]; ring,sin_factor r,sin_factor (t^2*w)] at diff
  dsimp only [r] at diff
  unfold scaledModulus
  change m'=k^2+t^2*(_- _+(circleSpeed l^2-l^2)*_+l*circleSpeed l*w*sinc (t^2*w))
  linear_combination -left+diff+circ

theorem moving_modulus_limit (k κ a w : ℝ) (hb : circleWidth k a w≠0) :
    Tendsto (fun t => scaledModulus k κ a t w) (𝓝 0)
      (𝓝 (modulusProfile k (sqrt (1-k^2)) κ a w)) := by
  have c := moving_left_cosine_limit k κ a w hb
  let R := fun t => scaledModulus k κ a t w-scaledLeftCosine k κ a t w^2
  have right : R=fun t =>
      -(k*(1-κ)*sinc ((1-κ)*t))^2+
      ((circleSpeed (initialLeftSine k κ t))^2-(initialLeftSine k κ t)^2)*
        (t*w/2*sinc (t^2*w/2))^2+initialLeftSine k κ t*circleSpeed (initialLeftSine k κ t)*w*sinc (t^2*w) := by
    funext t; dsimp [R,scaledModulus]; ring
  have cr : Continuous R := by rw [right]; unfold initialLeftSine circleSpeed; fun_prop [continuous_sinc]
  have h := (c.pow 2).add (cr.tendsto 0)
  have val : leftCosineProfile k (sqrt (1-k^2)) κ a w^2+R 0=modulusProfile k (sqrt (1-k^2)) κ a w := by
    rw [right]; simp [modulusProfile,initialLeftSine,circleSpeed]; ring
  rw [←val]
  apply h.congr
  intro t; dsimp [R]; ring

end DoubleFlip
