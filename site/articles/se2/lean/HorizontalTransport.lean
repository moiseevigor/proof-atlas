import SE2Conjugate.PathReversal
import SE2Conjugate.RawWindingFiber

noncomputable section
namespace JacobiConcrete.PathReversal
open Real Set

/-- Raw momenta and positive time at a specified real lift of the heading. -/
abbrev LiftFiber (x y θ : ℝ) := {z // Winding.physicalWindingSource x y θ 0 z}

private def path {x y θ : ℝ} (a : LiftFiber x y θ) : ℝ → State :=
  Classical.choose a.property.2.2

private theorem path_spec {x y θ : ℝ} (a : LiftFiber x y θ) :
    (∀ t, HasDerivAt (path a) (hamiltonianField (path a t)) t) ∧
    path a 0=![0,0,0,a.val 0,a.val 1,a.val 2] ∧
    path a (a.val 3) 0=x ∧ path a (a.val 3) 1=y ∧ path a (a.val 3) 2=θ+ (0:ℤ)*(2*π) :=
  Classical.choose_spec a.property.2.2

private def reversedTuple (f : ℝ → State) (T : ℝ) : Fin 4 → ℝ :=
  ![-f T 3,-f T 4,-f T 5,T]

private theorem speed_conserved {f : ℝ → State}
    (flow : ∀ t, HasDerivAt f (hamiltonianField (f t)) t) (T : ℝ) :
    f T 3^2+f T 4^2=f 0 3^2+f 0 4^2 := by
  have rate (t : ℝ) : HasDerivAt (fun s => f s 3^2+f s 4^2) 0 t := by
    have a : HasDerivAt (fun s => f s 3) (-f t 4*f t 5) t := hasDerivAt_pi.mp (flow t) 3
    have b : HasDerivAt (fun s => f s 4) (f t 3*f t 5) t := hasDerivAt_pi.mp (flow t) 4
    apply ((a.pow 2).add (b.pow 2)).congr_deriv
    ring
  exact is_const_of_deriv_eq_zero (fun t => (rate t).differentiableAt) (fun t => (rate t).deriv) T 0

private def reverseSource {x y θ X Y Θ : ℝ} (hx : X= -(cos θ*x+sin θ*y))
    (hy : Y=sin θ*x-cos θ*y) (ht : Θ= -θ) (a : LiftFiber x y θ) : LiftFiber X Y Θ := by
  let f := path a
  let T := a.val 3
  refine ⟨reversedTuple f T,?_⟩
  obtain ⟨flow,init,ax,ay,angle⟩ := path_spec a
  change ∀ t, HasDerivAt f (hamiltonianField (f t)) t at flow
  change f 0 = _ at init
  change f T 0=x at ax
  change f T 1=y at ay
  have atθ : f T 2=θ := by change f T 2 = θ+ (0:ℤ)*(2*π) at angle; simpa only [Int.cast_zero,zero_mul,add_zero] using angle
  have ep := reverse_endpoint f T (by simp [init]) (by simp [init]) (by simp [init])
  refine ⟨?_,a.property.2.1,reversePath f T,fun t => reverse_solves (flow _),?_,?_,?_,?_⟩
  · have H := speed_conserved flow T
    simpa [reversedTuple,init,a.property.1] using H
  · ext i;fin_cases i <;> simp [reversePath,fromTerminal,reversedTuple]
  · simpa [reversedTuple,atθ,ax,ay,hx] using ep.2.2.2.1
  · simpa [reversedTuple,atθ,ax,ay,hy] using ep.2.2.2.2.1
  · simpa [reversedTuple,atθ,ht] using ep.2.2.2.2.2

private theorem reverseSource_inverse {x y θ X Y Θ : ℝ}
    (hx : X= -(cos θ*x+sin θ*y)) (hy : Y=sin θ*x-cos θ*y) (ht : Θ= -θ)
    (gx : x= -(cos Θ*X+sin Θ*Y)) (gy : y=sin Θ*X-cos Θ*Y) (gt : θ= -Θ)
    (a : LiftFiber x y θ) :
    reverseSource gx gy gt (reverseSource hx hy ht a)=a := by
  let b := reverseSource hx hy ht a
  let f := path a
  let T := a.val 3
  obtain ⟨flow,init,_⟩ := path_spec a
  obtain ⟨back,start,_⟩ := path_spec b
  change ∀ t, HasDerivAt f (hamiltonianField (f t)) t at flow
  change ∀ t, HasDerivAt (path b) (hamiltonianField (path b t)) t at back
  change path b 0 = _ at start
  change f 0 = _ at init
  have initial : path b 0=reversePath f T 0 := by
    rw [start]
    ext i;fin_cases i <;> simp [b,reverseSource,reversedTuple,reversePath,fromTerminal,f,T]
  have same := hamiltonian_unique back (fun t => reverse_solves (flow (T-t)))
    (b:=T) initial ⟨a.property.2.1.le,le_rfl⟩
  apply Subtype.ext
  change reversedTuple (path b) T = a.val
  ext i
  fin_cases i <;> simp [reversedTuple,same,reversePath,fromTerminal,init,T]

/-- Inverting the endpoint pairs the actual initial momenta and preserves
positive travel time, even when the path witness was chosen independently. -/
def inverseLiftEquiv (x y θ : ℝ) :
    LiftFiber x y θ ≃ LiftFiber (-(cos θ*x+sin θ*y)) (sin θ*x-cos θ*y) (-θ) := by
  have gx : x= -(cos (-θ)*(-(cos θ*x+sin θ*y))+sin (-θ)*(sin θ*x-cos θ*y)) := by
    simp only [cos_neg,sin_neg];linear_combination -x*(sin_sq_add_cos_sq θ)
  have gy : y= sin (-θ)*(-(cos θ*x+sin θ*y))-cos (-θ)*(sin θ*x-cos θ*y) := by
    simp only [cos_neg,sin_neg];linear_combination -y*(sin_sq_add_cos_sq θ)
  exact ⟨reverseSource rfl rfl rfl,reverseSource gx gy (neg_neg θ).symm,
    fun a => reverseSource_inverse _ _ _ _ _ _ a,fun a => reverseSource_inverse _ _ _ _ _ _ a⟩

theorem inverseLiftEquiv_time (x y θ : ℝ) (a : LiftFiber x y θ) :
    ((inverseLiftEquiv x y θ) a).val 3 = a.val 3 := rfl

/-- The nonzero transverse component of the inverse unit direction has
magnitude |sin θ|; the component in the terminal body frame vanishes. -/
theorem horizontal_boundary_direction {s : ℝ} (hs : s^2=1) (θ : ℝ) :
    |s*sin θ|=|sin θ| ∧
    (s*sin θ)*cos (-θ)-(-s*cos θ)*sin (-θ)=0 := by
  constructor
  · rcases sq_eq_one_iff.mp hs with rfl|rfl <;> simp
  · simp only [cos_neg,sin_neg];ring

/-- The bijection at a horizontal target preserves each individual arrival time. -/
theorem horizontal_time_pairing (s R θ : ℝ) :
    ∃ e : LiftFiber (s*R) 0 θ ≃ LiftFiber (-s*R*cos θ) (s*R*sin θ) (-θ),
      ∀ a, (e a).val 3 = a.val 3 := by
  rw [← show -(cos θ*(s*R)+sin θ*0)= -s*R*cos θ by ring,
      ← show sin θ*(s*R)-cos θ*0=s*R*sin θ by ring]
  exact ⟨inverseLiftEquiv ..,inverseLiftEquiv_time (s*R) 0 θ⟩

/-- The horizontal and terminal-body boundary fibers have equal cardinality
at each radius; this transport does not require the asymptotic count. -/
theorem horizontal_boundary_count (s R θ : ℝ) :
    {z | Winding.physicalWindingSource (s*R) 0 θ 0 z}.encard =
      {z | Winding.physicalWindingSource (-s*R*cos θ) (s*R*sin θ) (-θ) 0 z}.encard := by
  exact Set.encard_congr (horizontal_time_pairing s R θ).choose

end JacobiConcrete.PathReversal
