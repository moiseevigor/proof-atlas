import SE2Conjugate.ZeroHeadingFullChart

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set

/-- All three coordinate curves of the central endpoint for positive midpoint
sine. The U column in the modulus direction vanishes precisely at K=2E. -/
theorem central_endpoint_columns {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (n : ℕ) :
    let q := 2*(n:ℝ)*(K k-Floquet.E k)
    let e := 2*(n:ℝ)*Floquet.E k
    let h := sqrt (1-k^2)
    let s := -(-1:ℝ)^n
    HasDerivAt (fun A => fullCellChart n 1 k A (π/2)) ((0,s*k),0) 0 ∧
    HasDerivAt (fun l => fullCellChart n 1 l 0 (π/2)) ((k*(e-q)/h,s*(q+k*(k*e/h^2))),0) k ∧
    HasDerivAt (fun η => fullCellChart n 1 k 0 η) ((0,0),0) (π/2) := by
  intro q e h s
  have rad : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have hp : h≠0 := (sqrt_pos.mpr rad).ne'
  have H : HasDerivAt (fun x : ℝ => sqrt (1-x^2)) (-k/h) k := by
    apply (((hasDerivAt_id' k).pow 2).const_sub 1 |>.sqrt rad.ne').congr_deriv
    dsimp [h];ring
  have Q : HasDerivAt (fun l => 2*(n:ℝ)*(K l-Floquet.E l)) (k*e/h^2) k := by
    have D := (Floquet.length_derivative hk).1.const_mul ((n:ℝ)/2)
    convert D using 1 <;> try rfl
    · funext l;unfold Floquet.length;ring
    · dsimp [e,h];rw [sq_sqrt rad.le];ring
  have qA := (real_cell_integral_rates hk (n:ℝ) 0).2.2.1
  have dA := hasDerivAt_speed_amplitude k 0 hk.1 hk.2
  have vA := real_cell_v_amplitude_rate hk (n:ℝ) 0
  have sp : speed k 0=1 := by simp [speed]
  have sh : speed k (π/2)=h := by simp [speed,h]
  have QA : HasDerivAt (cellQ (n:ℝ) k) 0 0 := by simpa using qA
  have DA : HasDerivAt (speed k) 0 0 := by simpa using dA
  have VA : HasDerivAt (cellV (n:ℝ) k) k 0 := by simpa [sp] using vA
  have UA := ((QA.mul_const h).div DA (sp ▸ one_ne_zero))
  have DB := hasDerivAt_speed_amplitude k (π/2) hk.1 hk.2
  constructor
  · simpa [fullCellChart,s,sh,sp] using ((UA.prodMk (VA.const_mul s)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ)))
  constructor
  · have U := H.mul Q
    have V := ((hasDerivAt_id' k).mul Q).const_mul s
    have U' : -k/h*q+h*(k*e/h^2)=k*(e-q)/h := by field_simp [hp];ring
    have U₂ := U.congr_deriv U'
    simpa [fullCellChart,speed,cellQ,cellV,q,s,firstIntegral_zero,secondIntegral_zero,mul_comm] using
      ((U₂.prodMk V).prodMk (hasDerivAt_const k (0:ℝ)))
  · simpa [fullCellChart,cellV,cellQ,s,sp,firstIntegral_zero,secondIntegral_zero,q] using
      (((DB.const_mul q).prodMk ((hasDerivAt_sin (π/2)).const_mul (s*(k*q)))).prodMk
        (hasDerivAt_const (π/2) (0:ℝ)))

end SE2Inverse.ZeroHeading
