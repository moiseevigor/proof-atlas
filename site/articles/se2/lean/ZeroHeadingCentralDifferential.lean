import SE2Conjugate.ZeroHeadingCentralColumns

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set

abbrev CellCoordinates := (ℝ×ℝ)×ℝ

def cellMap (n : ℕ) (σ : ℝ) (z : CellCoordinates) :=
  fullCellChart n σ z.1.1 z.1.2 z.2

theorem cell_map_differentiable {z : CellCoordinates} (hk : z.1.1∈Ioo (0:ℝ) 1) (n : ℕ) (σ : ℝ) :
    DifferentiableAt ℝ (cellMap n σ) z := by
  let k := z.1.1
  let A := z.1.2
  have pair₀ : DifferentiableAt ℝ (fun w : CellCoordinates => w.1) z := by fun_prop
  have F : DifferentiableAt ℝ (fun w : CellCoordinates => firstIntegral w.1.1 w.1.2) z := (hasStrictFDerivAt_firstIntegral k A hk.1 hk.2).differentiableAt.comp (g:=fun t : ℝ×ℝ => firstIntegral t.1 t.2) z pair₀
  have E : DifferentiableAt ℝ (fun w : CellCoordinates => secondIntegral w.1.1 w.1.2) z := (hasStrictFDerivAt_secondIntegral k A hk.1 hk.2).differentiableAt.comp (g:=fun t : ℝ×ℝ => secondIntegral t.1 t.2) z pair₀
  have pair : DifferentiableAt ℝ (fun w : CellCoordinates => w.1.1) z := by fun_prop
  have Kd := (hasDerivAt_K k hk.1 hk.2).differentiableAt.comp z pair
  have Ed := (hasDerivAt_completeSecond k hk.1 hk.2).differentiableAt.comp z pair
  have Q : DifferentiableAt ℝ (fun w : CellCoordinates => cellQ n w.1.1 w.1.2) z :=
    ((Kd.sub Ed).const_mul (2*(n:ℝ)) |>.add F).sub E
  have speedD (f : CellCoordinates → ℝ) (hf : DifferentiableAt ℝ f z) :
      DifferentiableAt ℝ (fun w => speed w.1.1 (f w)) z := by
    unfold speed
    fun_prop (disch := exact (radicand_pos k hk.1 hk.2 (f z)).ne')
  have dA := speedD (fun w => w.1.2) (by fun_prop)
  have dη := speedD Prod.snd differentiableAt_snd
  have nz := (speed_pos k hk.1 hk.2 A).ne'
  unfold cellMap fullCellChart cellV
  fun_prop (disch := assumption)

/-- The differential on an arbitrary joint variation in modulus, amplitude
and midpoint angle. -/
theorem central_endpoint_differential {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (n : ℕ) (w : CellCoordinates) :
    let q := 2*(n:ℝ)*(K k-Floquet.E k)
    let e := 2*(n:ℝ)*Floquet.E k
    let h := sqrt (1-k^2)
    let s := -(-1:ℝ)^n
    fderiv ℝ (cellMap n 1) ((k,0),π/2) w =
      ((w.1.1*(k*(e-q)/h),w.1.1*(s*(q+k*(k*e/h^2)))+w.1.2*(s*k)),0) := by
  intro q e h s
  let D := fderiv ℝ (cellMap n 1) ((k,0),π/2)
  have diff := (cell_map_differentiable (z:=((k,0),π/2)) hk n 1).hasFDerivAt
  obtain ⟨A,Kd,B⟩ := central_endpoint_columns hk n
  have cA : D ((0,1),0)=((0,s*k),0) := (diff.comp_hasDerivAt (l:=cellMap n 1) (f:=fun x : ℝ => ((k,x),π/2)) 0
    (((hasDerivAt_const (0:ℝ) k).prodMk (hasDerivAt_id' 0)).prodMk (hasDerivAt_const 0 (π/2)))).unique A
  have cK : D ((1,0),0)=((k*(e-q)/h,s*(q+k*(k*e/h^2))),0) :=
    (diff.comp_hasDerivAt (l:=cellMap n 1) (f:=fun x : ℝ => ((x,0),π/2)) k (((hasDerivAt_id' k).prodMk (hasDerivAt_const k (0:ℝ))).prodMk (hasDerivAt_const k (π/2)))).unique Kd
  have cB : D ((0,0),1)=0 := (diff.comp_hasDerivAt (l:=cellMap n 1) (f:=fun x : ℝ => ((k,0),x)) (π/2)
    (((hasDerivAt_const (π/2) k).prodMk (hasDerivAt_const (π/2) (0:ℝ))).prodMk (hasDerivAt_id' (π/2)))).unique B
  have split : w=w.1.1 • (((1,0),0):CellCoordinates)+w.1.2 • (((0,1),0):CellCoordinates)+w.2 • (((0,0),1):CellCoordinates) := by
    ext <;> simp
  change D w=_
  rw [congrArg D split,map_add,map_add,map_smul,map_smul,map_smul,cA,cK,cB]
  ext <;> simp [smul_eq_mul]

end SE2Inverse.ZeroHeading
