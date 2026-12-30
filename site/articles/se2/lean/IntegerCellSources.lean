import SE2Conjugate.RealCellFoldCount
import SE2Conjugate.ZeroHeadingReconstruction

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set

private theorem principal_mem {u v k : ℝ} (hu : 0<u) (hv : 0<v) (hk : k∈Ioo 0 1) (b : Bool) :
    complementaryAngle b u v k ∈ Ioo (-(π/2)) π := by
  let h := sqrt (1-k^2)
  let a := arcsin (v*h/(k*sqrt (u^2+h^2)))
  let φ := arctan (u/h)
  have hh : 0<h := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
  have ap : 0<a := arcsin_pos.mpr (div_pos (mul_pos hv hh) (mul_pos hk.1 (sqrt_pos.mpr (by positivity))))
  have ah : a≤π/2 := arcsin_le_pi_div_two _
  have fp : 0<φ := arctan_pos.mpr (div_pos hu hh)
  have fh : φ<π/2 := arctan_lt_pi_div_two _
  cases b
  · change -(π/2)<π-a-φ ∧ π-a-φ<π
    constructor <;> linarith [pi_pos]
  · change -(π/2)<a-φ ∧ a-φ<π
    constructor <;> linarith [pi_pos]

private theorem strip_representative {u v k A : ℝ} (hu : 0<u) (hv : 0<v)
    (hk : k∈Ioo 0 1) (hA : A∈Icc (-(π/2)) π)
    (angle : sin A+u/sqrt (1-k^2)*cos A=v/k) :
    ∃ b, A=complementaryAngle b u v k ∧ (k^2=thresholdSquared u v → b=true) := by
  have ad := (exact_threshold hu hv hk.1 hk.2).mp ⟨A,angle⟩
  obtain ⟨j,hj⟩ := (complementary_angles hu hv hk.1 hk.2 ad A).mp angle
  have reduce (b : Bool) (eq : A=complementaryAngle b u v k+2*j*π) :
      A=complementaryAngle b u v k := by
    obtain ⟨lo,hi⟩ := principal_mem hu hv hk b
    rcases lt_trichotomy j 0 with neg|rfl|pos
    · have h : (j:ℝ)≤ -1 := by exact_mod_cast (show j≤ -1 by omega)
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show (j:ℝ)+1≤0 by linarith) pi_pos.le,hA.1]
    · simpa using eq
    · have h : (1:ℝ)≤j := by exact_mod_cast (show 1≤j by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr h) pi_pos.le,hA.2]
  rcases hj with L|R
  · exact ⟨true,reduce true L,fun _ => rfl⟩
  · have eq := reduce false R
    by_cases edge : k^2=thresholdSquared u v
    · exact ⟨true,eq.trans ((complementary_gluing hu hv hk.1 hk.2 ad).mpr edge).symm,fun _ => rfl⟩
    · exact ⟨false,eq,fun h => False.elim (edge h)⟩

def labelPoint {u v : ℝ} (a : ComplementaryLabel u v) :=
  (a.k,complementaryAngle a.left u v a.k)

/-- The closed strip represents each integer-cell label once, including at the glued angle. -/
theorem integer_cell_coordinates {u v : ℝ} (hu : 0<u) (hv : 0<v) (n : ℕ) :
    BijOn labelPoint {a : ComplementaryLabel u v | a.n=n} (physicalFiber n u v) := by
  constructor
  · intro a ha
    change a.n=n at ha
    let A := complementaryAngle a.left u v a.k
    have angle := (complementary_angles hu hv a.modulus.1 a.modulus.2 a.admissible A).mpr
      (show ∃ j : ℤ, _ from ⟨0,by cases he : a.left <;> simp [A,complementaryAngle,he]⟩)
    have coords := (complementary_index a.modulus.1 a.modulus.2 n).mpr ⟨ha ▸ a.index_eq,angle⟩
    exact ⟨⟨a.modulus,Ioo_subset_Icc_self (principal_mem hu hv a.modulus a.left),coords.2.symm⟩,coords.1.symm⟩
  constructor
  · intro a ha b hb eq
    obtain ⟨k,hk,m,i,ad,idx,g⟩ := a
    obtain ⟨l,hl,t,j,bd,jdx,f⟩ := b
    change m=n at ha
    change t=n at hb
    subst m; subst t
    obtain ⟨rfl,same⟩ := Prod.mk.inj eq
    have sides := ((complementary_time_identification hu hv hk n n i j ad).mp
      (congrArg (fun A => 2*k*complementaryTime k A n) same)).2
    have ij := sides.elim id fun edge => (g edge).trans (f edge).symm
    subst j;rfl
  · rintro ⟨k,A⟩ ⟨⟨hk,hA,V⟩,U⟩
    have H := (complementary_index (u:=u) (v:=v) (A:=A) hk.1 hk.2 n).mp ⟨U.symm,V.symm⟩
    obtain ⟨b,eq,glued⟩ := strip_representative hu hv hk hA H.2
    have ad := (exact_threshold hu hv hk.1 hk.2).mp ⟨A,H.2⟩
    change A=complementaryAngle b u v k at eq
    subst A
    exact ⟨⟨k,hk,n,b,ad,H.1,glued⟩,rfl,rfl⟩

/-- Raw initial momenta and positive travel time for one complementary cell. -/
def integerCellSources (u v σ ρ : ℝ) (n : ℕ) :=
  (fun a : ComplementaryLabel u v => a.source σ ρ) '' {a | a.n=n}

theorem integer_cell_source_count {u v σ ρ : ℝ} (hu : 0<u) (hv : 0<v)
    (hs : σ^2=1) (hr : ρ^2=1) {n : ℕ} (hn : 1≤n) :
    (integerCellSources u v σ ρ n).encard =
      if u<criticalValue v n then 0 else if u=criticalValue v n then 1 else 2 := by
  have inj := (complementary_source_bijection hu hv hs hr).1
  have bij := integer_cell_coordinates hu hv n
  rw [integerCellSources,inj.injOn.encard_image,←bij.injOn.encard_image,bij.image_eq]
  exact zero_count_positive_cell (by exact_mod_cast hn) hv u

end SE2Inverse.ZeroHeading
