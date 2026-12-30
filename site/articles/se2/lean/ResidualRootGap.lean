import SE2Conjugate.ResidualRadius
import SE2Conjugate.ArticleExtension

noncomputable section
namespace SE2Inverse.Trial.Chart
open Real Set JacobiConcrete

/-- Twice the middle Bernstein coefficient avoids division by two. -/
def quadraticControls (c b a l u : ℝ) : Prop :=
  0<c+b*l+a*l^2 ∧ 0<2*c+b*(l+u)+2*a*l*u ∧ 0<c+b*u+a*u^2

private theorem controls_positive {c b a l u z : ℝ} (C : quadraticControls c b a l u)
    (left : l≤z) (right : z<u) : 0<c+b*z+a*z^2 := by
  let t := (z-l)/(u-l)
  have length := sub_pos.mpr (left.trans_lt right)
  have nonneg : 0≤t := div_nonneg (sub_nonneg.mpr left) length.le
  have one : t≤1 := (div_le_one length).mpr (by linarith)
  have atZ : l+(u-l)*t=z := by unfold t;field_simp [length.ne'];ring
  obtain ⟨A,B,D⟩ := C
  have P := se2_quadratic_positive (c+b*l+a*l^2) ((b+2*a*l)*(u-l)) (a*(u-l)^2)
    t nonneg one A (by linarith only [B]) (by linarith only [D])
  rw [←atZ]; convert P using 1;ring

/-- The gap test works unchanged for a linear or constant polynomial and
when the leading interval straddles zero. The upper endpoint belongs to the tail. -/
theorem bernstein_root_alternatives {c b a l u z : ℝ}
    (test : u≤l ∨ quadraticControls c b a l u ∨ quadraticControls (-c) (-b) (-a) l u)
    (root : c+b*z+a*z^2=0) : z<l ∨ u≤z := by
  by_contra! h
  rcases test with overlap | pos | neg
  · linarith only [overlap,h.1,h.2]
  · linarith only [controls_positive pos h.1 h.2,root]
  · linarith only [controls_positive neg h.1 h.2,root]

/-- Classify a physical critical root from the signed gap test and the
two cutoff bounds. No square-root or division by a quadratic coefficient
is used to assign a branch. -/
theorem recorded_root_alternatives (I : Trial) {t : ℝ} (lo : -(π/2)<t/2)
    (hi : t/2<π/2) (l τ μ gap : ℝ) (heading : sin I.θ≠0) (adm : (angleTrial I t).Admissible) :
    let T := angleTrial I t
    let N := fun q => I.slopeLevel (angleTrial I q).z
    let q := sin (t/2)*cos (t/2)
    let p := sin (t/2-I.θ)*cos (t/2-I.θ)
    let χ := T.f*T.g
    let r := (T.f+T.g)*(1-2*T.m+T.f^2+T.g^2)/(q+p)
    let g := q+T.f*r
    let h := r^2+1-2*T.m+T.f^2+χ+T.g^2
    let z := T.A/T.B
    let β := 4*Floquet.E (sqrt T.m)/Seam.cellDrift T.m
    let ω := (forwardSecondIncrement T adm-β*T.residual adm)/T.B
    let m := T.m
    let u := T.f+T.g
    let α := χ*(h+m)+m*(m-r^2)
    let δ := (2*χ+m)*g-2*m*u*r
    let ε := χ^2-m*(T.f^2+T.g^2)
    CubicTailBound (ω*α-m*(2*g+u*r))
      (ω*δ+β*α+χ*(h-m)+m*(m-u^2+r^2))
      (ω*ε+β*δ+(2*χ-m)*g+m*u*r) (β*ε+χ^2) τ →
      (τ≤l ∨ quadraticControls (h-g*ω) (-g*(β-1)-χ*ω) (-χ*β) l τ ∨
        quadraticControls (-(h-g*ω)) (-(-g*(β-1)-χ*ω)) (-(-χ*β)) l τ) →
      (∃ e∈ResidualPartition.recorded, ∃ s∈e.2.leaves e.1, ![T.m,μ,gap]∈s) →
      let k := sqrt T.m
      let v₀ := μ-gap/2
      let v₁ := μ+gap/2
      k*sin v₀=T.z/T.h → k*cos v₀=T.f → k*sin v₁=T.D/T.h → k*cos v₁=T.g →
      T.B*l≤T.residual adm+Seam.cellDrift T.m/2 →
      0≤z → q+p≠0 → shortArcPolynomial h g χ ω β z=0 →
      deriv (deriv N) t<0 ∨ (N t<1/2 ∧ Count.radius I<Seam.cellDrift T.m) := by
  intro T N q p χ r g h z β ω m u α δ ε cert controls mem k v₀ v₁ sa ca sb cb cutoff zp nz root
  have bp := (recorded_arc_caps I (t:=t) (μ:=μ) (δ:=gap) adm mem sa ca sb cb).1
  have polynomial : h-g*ω+(-g*(β-1)-χ*ω)*z+(-χ*β)*z^2=0 := by
    unfold shortArcPolynomial at root; linarith only [root]
  rcases bernstein_root_alternatives controls polynomial with low | high
  · right
    apply ((recorded_low_level_reduction I (μ:=μ) (δ:=gap) lo hi adm mem sa ca sb cb zp).1).mpr
    change I.slopeLevel T.z<1/2
    have level : I.slopeLevel T.z=T.physicalLevel adm := by unfold Trial.slopeLevel;exact dif_pos adm
    rw [level]
    apply (div_lt_iff₀ ((T.residual_range adm).1.trans (T.residual_range adm).2)).mpr
    have upper := mul_lt_mul_of_pos_left low bp
    have axis : T.B*z=T.A := by dsimp only [z];field_simp [show T.B≠0 from bp.ne']
    rw [axis] at upper
    linarith only [upper,cutoff]
  · exact Or.inl (short_arc_tail_curvature I lo hi τ heading adm cert bp nz root high)

end SE2Inverse.Trial.Chart
