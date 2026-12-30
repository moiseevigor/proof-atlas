import SE2Conjugate.FoldPositive

noncomputable section
namespace SE2Fold

/-- Scaled logarithmic derivatives of U² and H². The columns use
(k,A), where A is amplitude. The first entry carries a factor Dz,
and the second carries ab. Powers of d and s clear the denominators. -/
def projectionColumn (m a b c dm dmOverDelta dmOverMDelta dc ld ls lq le : ℝ) : ℝ × ℝ :=
  let Z := 1-m+m*a*b
  let da := (a+c)*(ld+ls-lq)-dc
  let db := (b+c)*(ld+ls-le)-dc
  (2*Z*(lq-ld)-Z*dmOverDelta-(dm*(a*b-1)+m*(da*b+a*db)), a*b*dmOverMDelta+3*b*da+a*db)

def modulusColumn (m a b c ss dd : ℝ) :=
  let A := a+c
  let B := b+c
  let T := dd*A*B
  projectionColumn m a b c (2*m*(1-m)*T) (2*m*T) (2*T) 0
    (-m*(1-m)*ss*A*B) 0 (m*A^2*(B*c-dd)) ((1-m)*B^2*dd)

def amplitudeColumn (m a b c ss dd : ℝ) :=
  projectionColumn m a b c 0 0 0 (-dd*ss)
    (-m*ss*c) (dd*c) (-m*ss*(a+c)) (dd*(b+c))

/-- The extra factor in the determinant is the sum of two positive
quantities on the fundamental patch, since b>a and -c>a>0. -/
def projectionFactor (m a b c s : ℝ) :=
  (b-a)*(1-m)*s^2+b*(-c)*(-c-a)

theorem projection_factorization (m a b c s d : ℝ)
    (circle : s^2=1-c^2) (speed : d^2=1-m+m*c^2) :
    let K := modulusColumn m a b c (s^2) (d^2)
    let A := amplitudeColumn m a b c (s^2) (d^2)
    K.1*A.2-A.1*K.2= -2*m*d^2*projectionFactor m a b c s*Q a b c s m := by
  dsimp [modulusColumn,amplitudeColumn,projectionColumn,projectionFactor,Q]
  rw [circle,speed]
  ring

theorem projection_factor_pos {m a b c s : ℝ} (hm : m<1)
    (ha : 0<a) (hag : a< -c) (hb : -c<b) (hs : 0<s) : 0<projectionFactor m a b c s := by
  unfold projectionFactor
  have ba := sub_pos.mpr (hag.trans hb)
  have g := ha.trans hag
  have bb := g.trans hb
  have := sub_pos.mpr hag; have := sub_pos.mpr hm
  positivity

/-- A scaled relative derivative. The scale is fixed at the evaluation point. -/
def Relative (f : ℝ → ℝ) (x n rate : ℝ) := HasDerivAt f (f x*rate/n) x

private theorem relative_mul {f g : ℝ → ℝ} {x n r t : ℝ}
    (a : Relative f x n r) (b : Relative g x n t) :
    Relative (fun z => f z*g z) x n (r+t) := by
  apply (HasDerivAt.mul a b).congr_deriv; dsimp; ring

private theorem relative_div {f g : ℝ → ℝ} {x n r t : ℝ} (hn : n≠0)
    (a : Relative f x n r) (b : Relative g x n t) (ng : g x≠0) :
    Relative (fun z => f z/g z) x n (r-t) := by
  apply (HasDerivAt.div a b ng).congr_deriv; dsimp; field_simp [hn,ng]

private theorem relative_sq {f : ℝ → ℝ} {x n r : ℝ} (a : Relative f x n r) :
    Relative (fun z => f z^2) x n (2*r) := by
  apply (HasDerivAt.pow a 2).congr_deriv; dsimp; ring

private theorem relative_cube {f : ℝ → ℝ} {x n r : ℝ} (a : Relative f x n r) :
    Relative (fun z => f z^3) x n (3*r) := by
  apply (HasDerivAt.pow a 3).congr_deriv; dsimp; ring

def coordA (c d s q : ℝ) := -c-d*s/q
def coordB (c d s e : ℝ) := -c+d*s/e
def coordZ (m a b : ℝ) := 1-m+m*a*b
def squareU (m a b d q : ℝ) := (q/d)^2*((1-m)/coordZ m a b)
def squareH (m a b : ℝ) := m/(1-m)*a^3*b

/-- Apply the quotient rule once to both squared observables. This chain rule
uses the actual derivatives of the Jacobi inputs in an arbitrary direction. -/
theorem square_projection_rates {m c s d q e : ℝ → ℝ} {x n dm dc ld ls lq le : ℝ}
    (hn : n≠0) (hm : m x≠0) (hδ : 1-m x≠0) (hd : d x≠0) (hq : q x≠0) (he : e x≠0)
    (M : HasDerivAt m (dm/n) x) (C : HasDerivAt c (dc/n) x)
    (S : Relative s x n ls) (D : Relative d x n ld) (Qr : Relative q x n lq) (E : Relative e x n le) :
    let a := fun z => coordA (c z) (d z) (s z) (q z)
    let b := fun z => coordB (c z) (d z) (s z) (e z)
    let Z := fun z => coordZ (m z) (a z) (b z)
    let K := projectionColumn (m x) (a x) (b x) (c x) dm (dm/(1-m x)) (dm/(m x*(1-m x))) dc ld ls lq le
    a x≠0 → b x≠0 → Z x≠0 →
    Relative (fun z => squareU (m z) (a z) (b z) (d z) (q z)) x n (K.1/Z x) ∧
    Relative (fun z => squareH (m z) (a z) (b z)) x n (K.2/(a x*b x)) := by
  intro a b Z K ha hb hZ
  let da := (a x+c x)*(ld+ls-lq)-dc
  let db := (b x+c x)*(ld+ls-le)-dc
  let dz := dm*(a x*b x-1)+m x*(da*b x+a x*db)
  have DA : HasDerivAt a (da/n) x := by
    apply (C.neg.sub (relative_div hn (relative_mul D S) Qr hq : HasDerivAt _ _ _)).congr_deriv
    dsimp [da,a,coordA]; ring
  have DB : HasDerivAt b (db/n) x := by
    apply (C.neg.add (relative_div hn (relative_mul D S) E he : HasDerivAt _ _ _)).congr_deriv
    dsimp [db,b,coordB]; ring
  have de := (hasDerivAt_const x (1:ℝ)).sub M
  have DZ : HasDerivAt Z (dz/n) x := by
    apply (de.add ((M.mul DA).mul DB)).congr_deriv
    dsimp [dz]; ring
  have mz : Relative m x n (dm/m x) := M.congr_deriv (by rw [mul_div_cancel₀ _ hm] <;> try ring)
  have rz : Relative Z x n (dz/Z x) := DZ.congr_deriv (by field_simp [hn,hZ])
  have ra : Relative a x n (da/a x) := DA.congr_deriv (by field_simp [hn,ha])
  have rb : Relative b x n (db/b x) := DB.congr_deriv (by field_simp [hn,hb])
  have rd : Relative (fun z => 1-m z) x n (-dm/(1-m x)) := de.congr_deriv (by dsimp; field_simp [hn,hδ]; ring)
  constructor
  · have R := relative_mul (relative_sq (relative_div hn Qr D hd)) (relative_div hn rd rz hZ)
    apply (R : HasDerivAt _ _ _).congr_deriv
    change squareU _ _ _ _ _ * _ / n = squareU _ _ _ _ _ * (K.1/Z x) / n
    congr 2
    change 2*(lq-ld)+(-dm/(1-m x)-dz/Z x)=
      (2*Z x*(lq-ld)-Z x*(dm/(1-m x))-dz)/Z x
    field_simp [hZ,hδ]; ring
  · have R := relative_mul (relative_mul (relative_div hn mz rd hδ) (relative_cube ra)) rb
    apply (R : HasDerivAt _ _ _).congr_deriv
    change squareH _ _ _ * _ / n = squareH _ _ _ * (K.2/(a x*b x)) / n
    congr 2
    change dm/m x-(-dm/(1-m x))+3*(da/a x)+db/b x=
      (a x*b x*(dm/(m x*(1-m x)))+3*b x*da+a x*db)/(a x*b x)
    field_simp [hm,hδ,ha,hb]; ring

end SE2Fold
