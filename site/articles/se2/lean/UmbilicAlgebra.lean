import SE2Conjugate.UmbilicCubic

noncomputable section
namespace JacobiConcrete.Umbilic
open MvPolynomial
abbrev Plane := MvPolynomial (Fin 2) ℝ
private abbrev X₁ : Plane := X 0
private abbrev X₂ : Plane := X 1
def gradientIdeal (ratio : ℝ) : Ideal Plane :=
  Ideal.span {X₁*X₂,X₂^2+C ratio*X₁^2}

def normalPolynomial (v : Fin 4 → ℝ) : Plane :=
  C (v 0)+C (v 1)*X₁+C (v 2)*X₂+C (v 3)*X₁^2

private theorem normal_zero {l : ℝ} {v : Fin 4 → ℝ} (mem : normalPolynomial v∈gradientIdeal l) : v=0 := by
  obtain ⟨H,G,eq⟩ := Ideal.mem_span_pair.mp mem
  have E : H*X₁*X₂ + G*X₂*X₂ + C l*G*X₁*X₁ =
      C (v 0)+C (v 1)*X₁+C (v 2)*X₂+C (v 3)*X₁*X₁ := by
    unfold normalPolynomial at eq
    linear_combination eq
  let e (i : Fin 2) := Finsupp.single i (1:ℕ)
  have C0 := congrArg (coeff (0 : Fin 2 →₀ ℕ)) E
  have C1 := congrArg (coeff (e 0)) E
  have C2 := congrArg (coeff (e 1)) E
  have C11 := congrArg (coeff (e 0+e 0)) E
  have C22 := congrArg (coeff (e 1+e 1)) E
  simp [X₁,X₂,coeff_mul_X',Finsupp.mem_support_iff,e,coeff_C_mul] at C0 C1 C2 C11 C22
  simp [←C0] at C1 C2
  simp [←C0,←C1,←C2] at C11 C22
  rw [C22,mul_zero] at C11
  ext i
  fin_cases i
  · exact C0.symm
  · exact C1.symm
  · exact C2.symm
  · exact C11.symm

/-- The four displayed monomials give unique coordinates in the quotient. -/
theorem jacobi_normal_form {l : ℝ} (hl : l≠0) (p : Plane) :
    ∃! v : Fin 4 → ℝ, p-normalPolynomial v∈gradientIdeal l := by
  let I := gradientIdeal l
  let π := Ideal.Quotient.mk I
  let x := π X₁
  let y := π X₂
  let scalar : ℝ →+* Plane ⧸ I := π.comp C
  have xy : x*y=0 := by
    change π X₁*π X₂=0; rw [←map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have yy : y^2+scalar l*x^2=0 := by
    change π X₂^2+π (C l)*π X₁^2=0
    rw [←map_pow,←map_pow,←map_mul,←map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have xxy : x^2*y=0 := by linear_combination x*xy
  have inv : scalar l⁻¹*scalar l=1 := by rw [←map_mul,inv_mul_cancel₀ hl,map_one]
  have xxx : x^3=0 := by linear_combination (scalar l⁻¹*x)*yy-(scalar l⁻¹*y)*xy-x^3*inv
  let coordValue := fun v : Fin 4 → ℝ => scalar (v 0)+scalar (v 1)*x+scalar (v 2)*y+scalar (v 3)*x^2
  have norm (v : Fin 4 → ℝ) : π (normalPolynomial v)=coordValue v := by
    simp [normalPolynomial,coordValue,x,y,scalar]
  have existsCoord (q : Plane) : ∃ v,π q=coordValue v := by
    induction q using MvPolynomial.induction_on with
    | C r =>
      exact ⟨![r,0,0,0],by simp [coordValue,scalar]⟩
    | add f g hf hg =>
      obtain ⟨u,hu⟩ := hf; obtain ⟨v,hv⟩ := hg
      exact ⟨u+v,by rw [map_add,hu,hv]; simp [coordValue]; ring⟩
    | mul_X f i hf =>
      obtain ⟨v,hv⟩ := hf
      rw [map_mul,hv]
      fin_cases i
      · refine ⟨![0,v 0,0,v 1],?_⟩
        change coordValue v*x=_
        simp [coordValue]
        linear_combination scalar (v 2)*xy+scalar (v 3)*xxx
      · refine ⟨![0,0,v 0,-(l*v 2)],?_⟩
        change coordValue v*y=_
        simp [coordValue]
        linear_combination scalar (v 1)*xy+scalar (v 2)*yy+scalar (v 3)*xxy
  obtain ⟨v,hv⟩ := existsCoord p
  have mem : p-normalPolynomial v∈I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (p-normalPolynomial v)=0
    rw [map_sub,norm,hv,sub_self]
  refine ⟨v,mem,?_⟩
  intro u hu
  have sub : normalPolynomial (u-v)=(p-normalPolynomial v)-(p-normalPolynomial u) := by
    simp [normalPolynomial]; ring
  have H := normal_zero (v:=u-v) (l:=l) (sub ▸ I.sub_mem mem hu)
  exact sub_eq_zero.mp H

/-- Homogeneous cubic at the critical modulus in the manuscript variables. -/
def binaryPolynomial (k : ℝ) : Plane := C (a k)*X₁^2*X₂+C (b k/3)*X₂^3

theorem cubic_gradient_ideal {k : ℝ} (hk : k∈Set.Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k) :
    Ideal.span {pderiv 0 (binaryPolynomial k),pderiv 1 (binaryPolynomial k)}=gradientIdeal (a k/b k) := by
  have e : 1<K k := by linarith [completeSecond_ge_one hk]
  have h : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have g : 0<(K k)^2-1 := by nlinarith
  have kp := hk.1
  have ep : 0<K k := by linarith
  have ap : 0<a k := by unfold a; positivity
  have bp : 0<b k := by unfold b; positivity
  let r := C (2*a k) * (X₁*X₂)
  let s := C (b k) * (X₂^2+C (a k/b k)*X₁^2)
  have p0 : pderiv 0 (binaryPolynomial k)=r := by
    simp [binaryPolynomial,pderiv_mul,pderiv_pow,X₁,X₂,r,map_ofNat]
    ring
  have p1 : pderiv 1 (binaryPolynomial k)=s := by
    have B : C (b k/3)*3=(C (b k):Plane) := by
      rw [show (3:Plane)=C (3:ℝ) from (map_ofNat C 3).symm,←map_mul]; congr 1; ring
    have A : (C (b k):Plane)*C (a k/b k)=C (a k) := by rw [←map_mul]; field_simp [bp.ne']
    simp [binaryPolynomial,pderiv_mul,pderiv_pow,X₁,X₂,s,mul_add]
    linear_combination X₂^2*B-X₁^2*A
  rw [p0,p1]
  let I := gradientIdeal (a k/b k)
  let H := Ideal.span ({r,s}:Set Plane)
  have xy : X₁*X₂∈I := Ideal.subset_span (by simp)
  have yy : X₂^2+C (a k/b k)*X₁^2∈I := Ideal.subset_span (by simp)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro z (h|h)
    · exact h ▸ I.mul_mem_left _ xy
    · exact (Set.mem_singleton_iff.mp h) ▸ I.mul_mem_left _ yy
  · apply Ideal.span_le.mpr
    have hr : r∈H := Ideal.subset_span (by simp)
    have hs : s∈H := Ideal.subset_span (by simp)
    have cancel (t : ℝ) (ht : t≠0) (q : Plane) : C t⁻¹*(C t*q)=q := by rw [←mul_assoc,←map_mul,inv_mul_cancel₀ ht,map_one,one_mul]
    rintro z (h|h)
    · subst z
      rw [←cancel (2*a k) (by positivity) (X₁*X₂)]
      exact H.mul_mem_left _ hr
    · obtain rfl := Set.mem_singleton_iff.mp h
      rw [←cancel (b k) bp.ne' (X₂^2+C (a k/b k)*X₁^2)]
      exact H.mul_mem_left _ hs

def cubicIdeal (k : ℝ) : Ideal Plane :=
  Ideal.span {pderiv 0 (binaryPolynomial k),pderiv 1 (binaryPolynomial k)}

theorem critical_jacobi_coordinates {k : ℝ} (hk : k∈Set.Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k)
    (p : Plane) : ∃! v : Fin 4 → ℝ, p-normalPolynomial v∈cubicIdeal k := by
  unfold cubicIdeal
  rw [cubic_gradient_ideal hk crit]
  have e : 0<K k := by linarith [completeSecond_ge_one hk]
  have h : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have g : 0<(K k)^2-1 := by nlinarith [completeSecond_ge_one hk]
  have kp := hk.1
  apply jacobi_normal_form
  unfold a b
  positivity

def parameterPolynomial (k : ℝ) : Plane :=
  C (-(a k/d k))*X₁^2 + C (c k/2)*X₂^2

/-- In the actual polynomial quotient the parameter has a positive x²
coordinate, independent of the constant and the two linear classes. -/
theorem parameter_class_independent {k : ℝ} (hk : k∈Set.Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k) :
    let γ := k/(2*Real.sqrt (1-k^2)*((K k)^2-1))
    0<γ ∧ parameterPolynomial k-normalPolynomial ![0,0,0,γ]∈cubicIdeal k ∧
    ∀ r s t : ℝ, parameterPolynomial k-normalPolynomial ![r,s,t,0]∉cubicIdeal k := by
  intro γ
  obtain ⟨pos,red⟩ := parameter_reduction hk crit
  change 0<γ at pos
  have B : 0<b k := by
    have e : 0<K k := by linarith [completeSecond_ge_one hk]
    have h : 0<1-k^2 := by nlinarith [hk.1,hk.2]
    have g : 0<(K k)^2-1 := by nlinarith [completeSecond_ge_one hk]
    have kp := hk.1
    unfold b; positivity
  have eq := red 1 0
  change -(a k/d k)*1^2+c k/2*0^2=γ*1^2+c k/(2*b k)*(a k*1^2+b k*0^2) at eq
  simp only [one_pow,zero_pow (by decide : 2≠0),mul_one,mul_zero,add_zero] at eq
  have co : -(a k/d k)=γ+c k/2*(a k/b k) := by
    rw [eq]; ring
  have poly : parameterPolynomial k-normalPolynomial ![0,0,0,γ]=
      C (c k/2)*(X₂^2+C (a k/b k)*X₁^2) := by
    simp [parameterPolynomial,normalPolynomial,co]; ring
  have mem : parameterPolynomial k-normalPolynomial ![0,0,0,γ]∈cubicIdeal k := by
    rw [poly,cubicIdeal,cubic_gradient_ideal hk crit]
    exact (gradientIdeal _).mul_mem_left _ (Ideal.subset_span (by simp))
  refine ⟨pos,mem,?_⟩
  intro r s t other
  have E := (critical_jacobi_coordinates hk crit (parameterPolynomial k)).unique mem other
  have h := congrFun E 3
  exact pos.ne' h

theorem dehomogenized_cubic (k y : ℝ) :
    eval (![1,y]:Fin 2 → ℝ) (binaryPolynomial k)=(generatingCubic k).toPoly.eval y := by
  simp [binaryPolynomial,generatingCubic,Cubic.toPoly,X₁,X₂]; ring

private def quartic (w : Fin 5 → ℝ) : Plane :=
  C (w 0)*X₁^4+C (w 1)*X₁^3*X₂+C (w 2)*X₁^2*X₂^2+C (w 3)*X₁*X₂^3+C (w 4)*X₂^4

private theorem quartic_injective : Function.Injective quartic := by
  intro u v eq
  let axis : Plane →+* Polynomial ℝ := eval₂Hom Polynomial.C (![Polynomial.X,1]:Fin 2 → Polynomial ℝ)
  let univ := fun w : Fin 5 → ℝ => Polynomial.C (w 0)*Polynomial.X^4+Polynomial.C (w 1)*Polynomial.X^3+
    Polynomial.C (w 2)*Polynomial.X^2+Polynomial.C (w 3)*Polynomial.X+Polynomial.C (w 4)
  have reduce (w) : axis (quartic w)=univ w := by simp [axis,quartic,univ,X₁,X₂]
  have E := congrArg axis eq
  rw [reduce,reduce] at E
  have coeff (n : ℕ) := congrArg (fun p : Polynomial ℝ => p.coeff n) E
  ext i
  fin_cases i
  all_goals first
    | simpa [univ,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C] using coeff 4
    | simpa [univ,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C] using coeff 3
    | simpa [univ,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C] using coeff 2
    | simpa [univ,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C] using coeff 1
    | simpa [univ,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C] using coeff 0

def canonicalCubic : Plane := X₁^2*X₂+X₂^3

def quarticCombination (v : Fin 5 → ℝ) : Plane :=
  let fx := pderiv 0 canonicalCubic
  let fy := pderiv 1 canonicalCubic
  C (v 0)*X₁^2*fx+C (v 1)*X₁*X₂*fx+C (v 2)*X₂^2*fx+C (v 3)*X₁^2*fy+C (v 4)*X₂^2*fy

/-- The five quartics from the two partial derivatives give unique
coordinates for every homogeneous quartic in the displayed monomial basis. -/
theorem quartic_jet_basis (w : Fin 5 → ℝ) :
    ∃! v : Fin 5 → ℝ, quarticCombination v=
      C (w 0)*X₁^4+C (w 1)*X₁^3*X₂+C (w 2)*X₁^2*X₂^2+C (w 3)*X₁*X₂^3+C (w 4)*X₂^4 := by
  let rows := fun v : Fin 5 → ℝ => (![v 3,2*v 0,2*v 1+3*v 3+v 4,2*v 2,3*v 4]:Fin 5 → ℝ)
  have expand (v) : quarticCombination v=quartic (rows v) := by
    simp [quarticCombination,canonicalCubic,quartic,rows,X₁,X₂,pderiv_mul,pderiv_pow,map_ofNat]; ring
  let inverse := fun q : Fin 5 → ℝ => (![q 1/2,(q 2-3*q 0-q 4/3)/2,q 3/2,q 0,q 4/3]:Fin 5 → ℝ)
  have right (q) : rows (inverse q)=q := by ext i; fin_cases i <;> simp [rows,inverse] <;> ring
  have left (q) : inverse (rows q)=q := by ext i; fin_cases i <;> simp [rows,inverse] <;> ring
  change ∃! v,quarticCombination v=quartic w
  refine ⟨inverse w,by change quarticCombination (inverse w)=_; rw [expand,right],?_⟩
  intro v hv
  change quarticCombination v=quartic w at hv
  rw [expand] at hv
  rw [←quartic_injective hv,left]

end JacobiConcrete.Umbilic
