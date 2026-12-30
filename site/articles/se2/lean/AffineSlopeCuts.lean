import SE2Conjugate.OffSeamBounds

noncomputable section
namespace SE2Inverse.Trial
open Set Real Polynomial
variable (I : Trial)

/-- Constant and linear coefficients in each of the seven possible cuts. -/
def cutLines : List (ℝ×ℝ) :=
  let c := cos I.θ
  let s := sin I.θ
  [(I.x,I.y),(c,s),(-I.y,I.x),
   (I.x-1-c,I.y-s),(I.x-1+c,I.y+s),
   (I.x+1-c,I.y-s),(I.x+1+c,I.y+s)]

/-- The two quadratic factors already split over the reals, without taking
a discriminant: the terminal angle comes from a rotation of (1,z). -/
theorem affine_cut_product (z : ℝ) :
    I.cutPolynomial.eval z=(I.cutLines.map (fun p => p.1+p.2*z)).prod := by
  let c := cos I.θ
  let s := sin I.θ
  let C := I.x+I.y*z
  let D := z*c-s
  let H := c+z*s
  have rot : D^2+H^2=1+z^2 := by
    dsimp [D,H,c,s]
    linear_combination (1+z^2)*sin_sq_add_cos_sq I.θ
  have lo : C^2+D^2-z^2-2*C=(C-1-H)*(C-1+H) := by linarith only [rot]
  have hi : C^2+D^2-z^2+2*C=(C+1-H)*(C+1+H) := by linarith only [rot]
  simp only [cutPolynomial,eval_mul,eval_add,eval_C,eval_X,eval_sub,eval_pow,eval_ofNat]
  change C*H*(I.x*z-I.y)*(C^2+D^2-z^2-2*C)*(C^2+D^2-z^2+2*C)=_
  rw [lo,hi]
  simp only [cutLines,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  dsimp only [C,H,c,s]
  ring

/-- Only nonconstant affine factors contribute a candidate; using a finset
also collapses coincident candidate slopes. -/
def cutSlopes : Finset ℝ :=
  ((I.cutLines.filter (fun p => p.2≠0)).map (fun p => -p.1/p.2)).toFinset

theorem degenerate_cut_empty (flat : ((0:ℝ),(0:ℝ))∈I.cutLines) (z : ℝ) :
    ¬({I with z:=z}).Admissible := by
  intro h
  have nz := admissible_not_cut _ h
  change I.cutPolynomial.eval z≠0 at nz
  apply nz
  rw [I.affine_cut_product,List.prod_eq_zero_iff]
  exact List.mem_map.mpr ⟨_,flat,by simp⟩

theorem affine_cut_roots (regular : ((0:ℝ),(0:ℝ))∉I.cutLines) :
    (↑I.cutSlopes : Set ℝ)={z : ℝ | I.cutPolynomial.eval z=0} := by
  ext z
  change z∈I.cutSlopes ↔ I.cutPolynomial.eval z=0
  rw [I.affine_cut_product,List.prod_eq_zero_iff]
  simp only [cutSlopes,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨p,⟨hp,hs⟩,hz⟩
    exact ⟨p,hp,by rw [←hz]; field_simp [hs]; ring⟩
  · rintro ⟨p,hp,hz⟩
    have hs : p.2≠0 := by
      intro eq
      have h0 : p.1=0 := by simpa [eq] using hz
      have both : p=((0:ℝ),(0:ℝ)) := Prod.ext h0 eq
      exact regular (both ▸ hp)
    exact ⟨p,⟨hp,hs⟩,(div_eq_iff hs).mpr (by linarith)⟩

/-- The explicit finite list suffices for the interval sign test. -/
theorem admissible_between_affine_cuts {S : Set ℝ}
    (conn : IsPreconnected S) (avoid : Disjoint S (↑I.cutSlopes : Set ℝ))
    {a b : ℝ} (ha : a∈S) (hb : b∈S) :
    ({I with z:=a}).Admissible ↔ ({I with z:=b}).Admissible := by
  by_cases flat : ((0:ℝ),(0:ℝ))∈I.cutLines
  · simp [I.degenerate_cut_empty flat]
  apply I.admissible_on_cut_interval conn _ ha hb
  intro z hz eq
  apply Set.disjoint_left.mp avoid hz
  rw [I.affine_cut_roots flat]
  exact eq

/-- Test the interval to the right of a cut at its midpoint, or one unit to
the right of the cut if there is no successor. -/
def rightTest (C : Finset ℝ) (a : ℝ) :=
  let U := C.filter fun b => a<b
  if h : U.Nonempty then (a+U.min' h)/2 else a+1

def leftTest (C : Finset ℝ) := if h : C.Nonempty then C.min' h-1 else 0

def testSlopes := insert (leftTest I.cutSlopes) (I.cutSlopes.image (rightTest I.cutSlopes))

theorem test_count : I.testSlopes.card≤8 := by
  have hc : I.cutSlopes.card≤7 := by
    apply (List.toFinset_card_le _).trans
    rw [List.length_map]
    exact (List.length_filter_le ..).trans_eq (by rfl : I.cutLines.length=7)
  exact (Finset.card_insert_le ..).trans (by have := Finset.card_image_le (f:=rightTest I.cutSlopes) (s:=I.cutSlopes); omega)

/-- Every non-cut slope shares an interval with one of the explicit tests.
Admissibility is constant on that entire interval. -/
theorem finite_sign_tests (z : ℝ) (hz : z∉I.cutSlopes) :
    ∃ p∈I.testSlopes, ∃ S : Set ℝ, IsPreconnected S ∧ z∈S ∧ p∈S ∧
      ∀ a∈S, ({I with z:=a}).Admissible ↔ ({I with z:=p}).Admissible := by
  classical
  let C := I.cutSlopes
  have finish (p : ℝ) (hp : p∈I.testSlopes) (S : Set ℝ) (conn : IsPreconnected S)
      (zi : z∈S) (pi : p∈S) (avoid : Disjoint S (↑C : Set ℝ)) :
      ∃ p∈I.testSlopes, ∃ S : Set ℝ, IsPreconnected S ∧ z∈S ∧ p∈S ∧
        ∀ a∈S, ({I with z:=a}).Admissible ↔ ({I with z:=p}).Admissible :=
    ⟨p,hp,S,conn,zi,pi,fun _ ha => I.admissible_between_affine_cuts conn avoid ha pi⟩
  let B := C.filter fun b => b<z
  by_cases hb : B.Nonempty
  · let a := B.max' hb
    have mem := Finset.mem_filter.mp (B.max'_mem hb)
    change a∈C ∧ a<z at mem
    have pred (b : ℝ) (h : b∈C) (h' : b<z) : b≤a := B.le_max' b (Finset.mem_filter.mpr ⟨h,h'⟩)
    have sample : rightTest C a∈I.testSlopes := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ mem.1)
    let U := C.filter fun b => a<b
    by_cases hu : U.Nonempty
    · let b := U.min' hu
      have mb := Finset.mem_filter.mp (U.min'_mem hu)
      change b∈C ∧ a<b at mb
      have succ' (x : ℝ) (h : x∈C) (ax : a<x) : b≤x := U.min'_le x (Finset.mem_filter.mpr ⟨h,ax⟩)
      have zb : z<b := by
        rcases lt_trichotomy b z with h|h|h
        · exact False.elim (mb.2.not_ge (pred b mb.1 h))
        · exact False.elim (hz (h ▸ mb.1))
        · exact h
      apply finish _ sample (Ioo a b) isPreconnected_Ioo ⟨mem.2,zb⟩
      · change a<rightTest C a ∧ rightTest C a<b
        have mid : rightTest C a=(a+b)/2 := dif_pos hu
        rw [mid]; constructor <;> linarith [mb.2]
      · exact Set.disjoint_left.mpr fun x hx hc => hx.2.not_ge (succ' x hc hx.1)
    · apply finish _ sample (Ioi a) isPreconnected_Ioi mem.2
      · change a<rightTest C a
        rw [show rightTest C a=a+1 from dif_neg hu]; linarith
      · exact Set.disjoint_left.mpr fun x hx hc => hu ⟨x,Finset.mem_filter.mpr ⟨hc,hx⟩⟩
  · have sample : leftTest C∈I.testSlopes := Finset.mem_insert_self ..
    by_cases hc : C.Nonempty
    · let b := C.min' hc
      have mb : b∈C := C.min'_mem hc
      have zb : z<b := by
        rcases lt_trichotomy b z with h|h|h
        · exact False.elim (hb ⟨b,Finset.mem_filter.mpr ⟨mb,h⟩⟩)
        · exact False.elim (hz (h ▸ mb))
        · exact h
      apply finish _ sample (Iio b) isPreconnected_Iio zb
      · change leftTest C<b; rw [show leftTest C=b-1 from dif_pos hc]; linarith
      · exact Set.disjoint_left.mpr fun x hx hm => hx.not_ge (C.min'_le x hm)
    · exact finish _ sample univ isPreconnected_univ (mem_univ _) (mem_univ _)
        (Set.disjoint_left.mpr fun x _ hx => hc ⟨x,hx⟩)

theorem admissible_test_iff :
    (∃ z, ({I with z:=z}).Admissible) ↔ ∃ p∈I.testSlopes, ({I with z:=p}).Admissible := by
  constructor
  · rintro ⟨z,hz⟩
    have regular : ((0:ℝ),(0:ℝ))∉I.cutLines := fun h => I.degenerate_cut_empty h z hz
    have nz : z∉I.cutSlopes := by
      change z∉(↑I.cutSlopes : Set ℝ)
      rw [I.affine_cut_roots regular]
      exact admissible_not_cut _ hz
    obtain ⟨p,hp,S,_,hin,_,test⟩ := I.finite_sign_tests z nz
    exact ⟨p,hp,(test z hin).mp hz⟩
  · rintro ⟨p,_,hp⟩; exact ⟨p,hp⟩

/-- Example with a repeated cut at zero and a nonzero constant factor. -/
theorem right_angle_domain (z : ℝ) :
    (Trial.mk (1/2) 0 (π/2) z).Admissible ↔ z∈Ioo (1/2 : ℝ) (3/2) := by
  refine (admissible_factor_signs (Trial.mk (1/2) 0 (π/2) z)).trans ?_
  simp only [C,D,zero_mul,add_zero,cos_pi_div_two,sin_pi_div_two,mul_zero,
    zero_sub,neg_sq,one_pow,mul_one,zero_add,sub_zero,Set.mem_Ioo]
  constructor
  · rintro ⟨_,zp,_,h⟩
    rcases mul_neg_iff.mp h with h|h
    · nlinarith only [h.1,h.2]
    · constructor
      · by_contra! hz
        nlinarith [(sq_le_sq₀ zp.le (by norm_num : (0:ℝ)≤1/2)).mpr hz,h.1]
      · by_contra! hz
        nlinarith [(sq_le_sq₀ (by norm_num : (0:ℝ)≤3/2) zp.le).mpr hz,h.2]
  · rintro ⟨lo,hi⟩
    refine ⟨by norm_num,by linarith,by linarith,?_⟩
    apply mul_neg_of_neg_of_pos
    · nlinarith [(sq_lt_sq₀ (by norm_num : (0:ℝ)≤1/2) (by linarith : 0≤z)).mpr lo]
    · nlinarith [(sq_lt_sq₀ (by linarith : 0≤z) (by norm_num : (0:ℝ)≤3/2)).mpr hi]

end SE2Inverse.Trial
