import SE2Conjugate.RightInterior
import SE2Conjugate.RightCellRatio

noncomputable section
namespace SE2Fold.RightFace.Interior

/-- In Jacobi coordinates the two normalized margins follow directly from
e>2, the ratio bound, and the product condition on the right bracket. -/
theorem signed_coordinate_negative {g s d m e q : ℝ} (hg : 0<g) (hg1 : g<1)
    (hs : s≠0) (hd : 0<d) (hm : 0<m) (hm1 : m<1)
    (unit : s^2=1-g^2) (dn : d^2=1-m*s^2)
    (e2 : 2<e) (q0 : 0<q) (ratio : (1-m)*q/(m*e)<1/2) :
    let ρ := |s| * d
    let a := g+ρ/q
    let b := g-ρ/e
    0<b → a*b≤1 → Q a b (-g) s m<0 := by
  intro ρ a b b0 ab
  let x := ρ/q/g
  let w := ρ/e/g
  have he : 0<e := by linarith
  have hρ : 0<ρ := mul_pos (abs_pos.mpr hs) hd
  have hx : 0<x := div_pos (div_pos hρ q0) hg
  have hw : 0<w := div_pos (div_pos hρ he) hg
  have gw : g*w=ρ/e := by dsimp [w];field_simp
  have gx : g*x=ρ/q := by dsimp [x];field_simp
  have ca : g*(1+x)=a := by dsimp [a];rw [mul_add,mul_one,gx]
  have cb : g*(1-w)=b := by dsimp [b];rw [mul_sub,mul_one,gw]
  have w1 : w<1 := by rw [←cb] at b0; exact sub_pos.mp (pos_of_mul_pos_right b0 hg.le)
  have rg : 2*(1-m)*w<m*x := by
    have H := (div_lt_iff₀ (mul_pos hm he)).mp ratio
    change 2*(1-m)*(ρ/e/g)<m*(ρ/q/g)
    field_simp [he,q0,hg]
    nlinarith only [H]
  have margin : m*(1-g^2)^2≤1-g^2-4*g^2*w^2 := by
    have square : ρ^2=(1-g^2)*(1-m*(1-g^2)) := by dsimp [ρ];rw [mul_pow,sq_abs,dn,unit]
    have small : 2*(g*w)<ρ := by
      rw [gw,mul_div_assoc',div_lt_iff₀ he]; nlinarith [mul_pos hρ (sub_pos.mpr e2)]
    nlinarith only [square,mul_nonneg (sub_nonneg.mpr small.le) (add_nonneg hρ.le (mul_nonneg (by norm_num : (0:ℝ)≤2) (mul_nonneg hg.le hw.le)))]
  have product : g^2*(1+x)*(1-w)≤1 := by
    calc g^2*(1+x)*(1-w) = (g*(1+x))*(g*(1-w)) := by ring
         _ ≤ 1 := by rwa [ca,cb]
  rw [←ca,←cb]
  exact normalized_sheet_negative hg hg1 hm hm1 hx hw w1 unit rg margin product
open JacobiConcrete

/-- Only the two right-bracket inequalities remain as hypotheses; the
cellwise ratio, sign ranges and epsilon margin follow from the Jacobi data. -/
theorem physical_bracket_negative {k : ℝ} (hk : 0<k) (hk1 : k<1)
    (n : ℕ) (hn : 0<n) (u : ℝ) (hu : u ∈ Set.Ioo 0 (K k)) :
    let J := core k hk hk1
    let p := 2*(n:ℝ)*J.K+u
    let g := |J.c p|
    let ρ := |J.s p| * J.d p
    let a := g+ρ/(p-J.eps p)
    let b := g-ρ/J.eps p
    0<b → a*b≤1 → Q a b (-g) (J.s p) (k^2)<0 := by
  intro J p g ρ a b
  have B := RightCell.physical_cell_bounds hk hk1 n hn u hu
  have C : J.c p≠0 := by
    dsimp [p];rw [add_comm,J.c_shift_n]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (J.c_pos u ⟨hu.1.le,hu.2⟩).ne'
  have S : J.s p≠0 := by
    dsimp [p];rw [add_comm,J.s_shift_n]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (J.s_pos_of_mem_Ioc ⟨hu.1,hu.2.le⟩).ne'
  have G : g^2=J.c p^2 := sq_abs _
  have unit : J.s p^2=1-g^2 := by rw [G];linarith [J.sc p]
  have g0 : 0<g := abs_pos.mpr C
  have g1 : g<1 := by nlinarith [sq_pos_of_ne_zero S]
  have hp : 0<p := by dsimp [p];exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) J.K_pos.le) hu.1
  have q0 := (full k hk hk1).toJacobiInit.q_pos hp
  exact signed_coordinate_negative g0 g1 S (J.d_pos p) (sq_pos_of_pos hk)
    (by nlinarith : k^2<1) unit (J.sd p) B.1 q0 B.2
end SE2Fold.RightFace.Interior
