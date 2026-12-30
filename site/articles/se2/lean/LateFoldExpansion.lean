import SE2Conjugate.FoldCertificate
import SE2Conjugate.Monotone
import SE2Conjugate.Riccati

noncomputable section
namespace SE2Fold.Late
open Set Real
set_option maxHeartbeats 1500000

def linearCoeff (g m : ℝ) := 4*g*(1-g^2)*(1-m+m*g^2)

/-- The eleven higher-degree monomials after extracting the square of the scale. -/
def remainder (h g m u v : ℝ) :=
  (-3*g*m)*h^3*u^3*v^2 +
  (-6*g^2*m)*h^2*u^3*v +
  (-3*g^3*m)*h*u^3 +
  (g*m)*h^3*u^2*v^3 +
  (9*g^2*m - 5*m + 3)*h^2*u^2*v^2 +
  (3*g*(5*g^2*m - 4*m + 2))*h*u^2*v +
  (7*g^4*m - 8*g^2*m + 4*g^2 + m - 1)*u^2 +
  (-g^2*m - m + 1)*h^2*u*v^3 +
  (-g*(6*g^2*m - 5*m + 3))*h*u*v^2 +
  (-3*(3*g^4*m - 4*g^2*m + 2*g^2 + m - 1))*u*v +
  (g*(m - 1))*h*v^3

theorem scaled_polynomial {s g : ℝ} (unit : s^2=1-g^2) (m h u v : ℝ) :
    Q (g-h*u) (g+h*v) (-g) s m =
      h*linearCoeff g m*u + h^2*remainder h g m u v := by
  unfold Q linearCoeff remainder; rw [unit]; ring

/-- Translated epsilon uniquely separates the cell drift from the bounded residual. -/
theorem cell_drifts (J : JacobiCore) (n : ℕ) (σ : ℝ) :
    J.eps (σ+2*n*J.K)=2*n*J.E+J.eps σ ∧
    (σ+2*n*J.K)-J.eps (σ+2*n*J.K)=2*n*(J.K-J.E)+(σ-J.eps σ) := by
  suffices h : J.eps (σ+2*n*J.K)=2*n*J.E+J.eps σ by exact ⟨h,by rw [h];ring⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,show σ+2*((n:ℝ)+1)*J.K=(σ+2*n*J.K)+2*J.K by ring,J.eps_shift,ih];ring

theorem residual_bounds (J : JacobiCore) {σ : ℝ} (dom : σ∈Icc (-J.K) J.K) :
    |σ-J.eps σ|≤J.K-J.E ∧ |J.eps σ|≤J.E := by
  have negK : J.eps (-J.K)= -J.E := by
    have H := J.eps_shift (-J.K)
    rw [show -J.K+2*J.K=J.K by ring] at H
    change J.E=_ at H; linarith
  have q := J.toJacobiFull.q_monotone
  have lo := q dom.1
  have hi := q dom.2
  change -J.K-J.eps (-J.K) ≤ σ-J.eps σ at lo
  change σ-J.eps σ ≤ J.K-J.E at hi
  rw [negK] at lo
  exact ⟨abs_le.mpr ⟨by linarith,hi⟩,abs_le.mpr ⟨negK ▸ J.eps_strictMono.monotone dom.1,J.eps_strictMono.monotone dom.2⟩⟩

def physicalQ (J : JacobiCore) (p : ℝ) :=
  let F := J.toJacobiFull.toJacobiData
  Q (F.a p) (F.b p) (J.c p) (J.s p) (J.k^2)

theorem physical_reduction (J : JacobiCore) (p : ℝ) (hq : p-J.eps p≠0) (he : J.eps p≠0) :
    physicalQ J p=Q (-J.c p - J.s p*J.d p/(p-J.eps p))
      (-J.c p + J.s p*J.d p/J.eps p) (J.c p) (J.s p) (J.k^2) := by
  have a : J.toJacobiFull.toJacobiData.a p= -J.c p-J.s p*J.d p/(p-J.eps p) := by
    change (J.c p*(J.eps p-p)-J.d p*J.s p)/(p-J.eps p)=_
    field_simp [hq];ring
  have b : J.toJacobiFull.toJacobiData.b p= -J.c p+J.s p*J.d p/J.eps p := by
    change -(J.c p*J.eps p-J.d p*J.s p)/J.eps p=_
    field_simp [he];ring
  dsimp only [physicalQ];rw [a,b]

/-- All denominators use a positive extension outside the physical range
so the scaled error is continuous on a single compact parameter box. -/
def errorValue (D E m : ℝ) (v : Fin 5 → ℝ) :=
  let h := v 0
  let g := v 1
  let r := v 2
  let δ := v 3
  let η := v 4
  let A := max D (2*D+h*δ)
  let B := max E (2*E+h*η)
  remainder h g m (r/A) (r/B) - linearCoeff g m*r*δ/(2*D*A)

theorem error_continuous {D E : ℝ} (hD : 0<D) (hE : 0<E) (m : ℝ) :
    Continuous (errorValue D E m) := by
  have rem : Continuous (fun w : Fin 5 → ℝ => remainder (w 0) (w 1) m (w 2) (w 3)) := by
    unfold remainder; fun_prop
  have A (v : Fin 5 → ℝ) : max D (2*D+v 0*v 3)≠0 := (hD.trans_le (le_max_left _ _)).ne'
  have B (v : Fin 5 → ℝ) : max E (2*E+v 0*v 4)≠0 := (hE.trans_le (le_max_left _ _)).ne'
  have cr := rem.comp (f := fun v : Fin 5 → ℝ => ![v 0,v 1,v 2/max D (2*D+v 0*v 3),v 2/max E (2*E+v 0*v 4),0])
    (by fun_prop (disch := first | apply A | apply B))
  change Continuous (fun v : Fin 5 → ℝ => remainder (v 0) (v 1) m (v 2/max D (2*D+v 0*v 3)) (v 2/max E (2*E+v 0*v 4)) - _)
  apply Continuous.sub _ _
  · exact cr
  ·
    unfold linearCoeff
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x; exact mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ)≠0) hD.ne') (A x)

theorem error_identity {s g m r δ η h D E : ℝ} (unit : s^2=1-g^2)
    (hD : 0<D) (_hE : 0<E) (A : D≤2*D+h*δ) (B : E≤2*E+h*η) :
    Q (g-h*(r/(2*D+h*δ))) (g+h*(r/(2*E+h*η))) (-g) s m
      -h*(linearCoeff g m*r/(2*D)) =
      h^2*errorValue D E m ![h,g,r,δ,η] := by
  rw [scaled_polynomial unit]
  simp [errorValue,max_eq_right A,max_eq_right B]
  field_simp [hD.ne',(hD.trans_le A).ne'];ring

def leading (J : JacobiCore) (p : ℝ) :=
  2*(J.s p)^3*J.d p*(-J.c p)*(1-J.k^2+J.k^2*(J.c p)^2)/(J.K-J.E)

theorem leading_identity (J : JacobiCore) (p : ℝ) :
    leading J p=linearCoeff (-J.c p) (J.k^2)*(J.s p*J.d p)/(2*(J.K-J.E)) := by
  unfold leading linearCoeff
  rw [neg_sq,show 1-J.c p^2=J.s p^2 by linarith [J.sc p]]
  field_simp [ (sub_pos.mpr J.E_lt_K).ne' ];ring

theorem uniform_remainder (J : JacobiCore) : ∃ C>0, ∀ n : ℕ, 0<n → ∀ σ ∈ Icc (-J.K) J.K,
    let p := σ+2*n*J.K
    |physicalQ J p-leading J p/n|≤ C/(n:ℝ)^2 := by
  let D := J.K-J.E
  let E := J.E
  have hD : 0<D := sub_pos.mpr J.E_lt_K
  have hE : 0<E := J.E_pos
  let M := 1+D+E
  let box := Icc (fun _ : Fin 5 => -M) (fun _ : Fin 5 => M)
  obtain ⟨C,bound⟩ := (show IsCompact box from isCompact_Icc).exists_bound_of_continuousOn
    (error_continuous hD hE (J.k^2)).continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  intro n hn σ dom p
  let N := (n:ℝ)
  let h := 1/N
  let δ := σ-J.eps σ
  let η := J.eps σ
  let g := -J.c p
  let r := J.s p*J.d p
  have hN : 1≤N := by dsimp [N]; exact_mod_cast (show 1≤n by omega)
  have pos : 0<N := by linarith
  have hp : 0<h := by dsimp [h];positivity
  have h1 : h≤1 := (div_le_one pos).mpr hN
  obtain ⟨dlim,elim⟩ := residual_bounds J dom
  have hd : |δ|≤D := dlim
  have he : |η|≤E := elim
  have scaled {a b : ℝ} (ab : |a|≤b) : b≤2*b+h*a := by
    have I := mul_le_mul_of_nonneg_right h1 (abs_nonneg a)
    have L := mul_le_mul_of_nonneg_left (neg_abs_le a) hp.le
    linarith
  have A := scaled hd
  have B := scaled he
  have Dp := hD.trans_le A
  have Ep := hE.trans_le B
  obtain ⟨ec,qc⟩ := cell_drifts J n σ
  have qeq : p-J.eps p=N*(2*D+h*δ) := by rw [show p-J.eps p=2*N*D+δ from qc];dsimp [h];field_simp
  have eeq : J.eps p=N*(2*E+h*η) := by rw [show J.eps p=2*N*E+η from ec];dsimp [h];field_simp
  have U : r/(p-J.eps p)=h*(r/(2*D+h*δ)) := by rw [qeq];dsimp [h];rw [div_mul_eq_div_div_swap];ring
  have V : r/J.eps p=h*(r/(2*E+h*η)) := by rw [eeq];dsimp [h];rw [div_mul_eq_div_div_swap];ring
  have eq := error_identity (m := J.k^2) (r := r) (s := J.s p) (g := g)
    (by dsimp [g]; rw [neg_sq];linarith [J.sc p]) hD hE A B
  have phys := physical_reduction J p (qeq ▸ (mul_pos pos Dp).ne') (eeq ▸ (mul_pos pos Ep).ne')
  change physicalQ J p=Q (g-r/(p-J.eps p)) (g+r/J.eps p) (J.c p) (J.s p) (J.k^2) at phys
  rw [show -g=J.c p by dsimp [g];ring] at eq
  rw [U,V] at phys
  rw [←phys,←leading_identity] at eq
  have rlim : |r|≤1 := by
    simpa [r,abs_mul] using mul_le_mul (J.abs_s_le_one p) (J.abs_d_le_one p) (abs_nonneg _) zero_le_one
  have gl : |g|≤1 := by simpa [g] using J.abs_c_le_one p
  have inside : ![h,g,r,δ,η]∈box := by
    have aux (i : Fin 5) : |(![h,g,r,δ,η] : Fin 5 → ℝ) i| ≤ M := by
      fin_cases i <;>
        dsimp [M] <;> first | rw [abs_of_pos hp]; linarith | linarith
    exact ⟨fun i => (abs_le.mp (aux i)).1,fun i => (abs_le.mp (aux i)).2⟩
  have bnd := bound _ inside
  rw [Real.norm_eq_abs] at bnd
  change |physicalQ J p-leading J p/N|≤ (|C|+1)/N^2
  rw [show leading J p/N=h*leading J p by dsimp [h];ring,eq,abs_mul,abs_of_nonneg (sq_nonneg h)]
  calc
    _ ≤ h^2*(|C|+1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) (sq_nonneg _)
    _ = _ := by dsimp [h];ring

theorem leading_period (J : JacobiCore) (n : ℕ) (σ : ℝ) :
    leading J (σ+2*n*J.K)=leading J σ := by
  let e := (-1:ℝ)^n
  have sq : e^2=1 := by dsimp [e]; rw [←pow_mul,mul_comm,pow_mul]; norm_num
  unfold leading
  rw [J.s_shift_n,J.c_shift_n,J.d_shift_n]
  change 2*(e*_)^3*_*(-(e*_))*(1-_+_*(e*_)^2)/_=_
  rw [mul_pow,mul_pow,sq,one_mul]
  have four : e^3*e=1 := by calc
    _ = e^2*e^2 := by ring
    _ = 1 := by rw [sq];norm_num
  congr 1
  linear_combination -2*(J.s σ)^3*J.d σ*J.c σ*(1-J.k^2+J.k^2*(J.c σ)^2)*four

theorem leading_sides (J : JacobiCore) {σ : ℝ} (h : σ∈Ioo (-J.K) J.K) :
    (σ<0 → 0<leading J σ) ∧ (0<σ → leading J σ<0) := by
  have m : 0<1-J.k^2 := by nlinarith [J.k_pos,J.k_lt_one]
  have F : 0<1-J.k^2+J.k^2*(J.c σ)^2 := by positivity
  have D := sub_pos.mpr J.E_lt_K
  have d := J.d_pos σ
  constructor
  · intro hn
    have dom : -σ∈Ioo (0:ℝ) J.K := ⟨neg_pos.mpr hn,by linarith [h.1]⟩
    have s := J.s_pos_of_mem_Ioc ⟨dom.1,dom.2.le⟩
    rw [J.s_neg] at s
    have c := J.c_pos (-σ) ⟨dom.1.le,dom.2⟩
    have shift := J.c_shift (-σ)
    rw [show -σ+2*J.K=2*J.K-σ by ring,J.c_reflect] at shift
    have cs : J.s σ<0 := by linarith
    have cc : J.c σ>0 := by linarith
    unfold leading; rw [show 2*J.s σ^3*J.d σ*(-J.c σ)=2*(-J.s σ)^3*J.d σ*J.c σ by ring];positivity
  · intro hp
    have s := J.s_pos_of_mem_Ioc ⟨hp,h.2.le⟩
    have c := J.c_pos σ ⟨hp.le,h.2⟩
    unfold leading
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (neg_lt_zero.mpr c)) F) D

theorem uniform_sign (J : JacobiCore) {S : Set ℝ} (compact : IsCompact S)
    (dom : ∀ σ∈S, σ∈Ioo (-J.K) J.K ∧ σ≠0) :
    ∃ N : ℕ, ∀ n≥N, ∀ σ∈S,
      (σ<0 → 0<physicalQ J (σ+2*n*J.K)) ∧ (0<σ → physicalQ J (σ+2*n*J.K)<0) := by
  by_cases ne : S.Nonempty
  · have cont : Continuous (leading J) := by
      have cs : Continuous J.s := continuous_iff_continuousAt.mpr (fun x => (J.hs x).continuousAt)
      have cc : Continuous J.c := continuous_iff_continuousAt.mpr (fun x => (J.hc x).continuousAt)
      have cd : Continuous J.d := continuous_iff_continuousAt.mpr (fun x => (J.hd x).continuousAt)
      unfold leading;fun_prop
    obtain ⟨s,hs,minimal⟩ := compact.exists_isMinOn ne cont.abs.continuousOn
    have hpos : 0 < |leading J s| := by
      apply abs_pos.mpr
      obtain ⟨d,hn⟩ := dom s hs
      rcases lt_or_gt_of_ne hn with h|h
      · exact ((leading_sides J d).1 h).ne'
      · exact ((leading_sides J d).2 h).ne
    obtain ⟨C,hC,bound⟩ := uniform_remainder J
    obtain ⟨N,hN⟩ := exists_nat_gt (C/|leading J s|)
    refine ⟨N,?_⟩
    intro n hn σ hσ
    have nbig := hN.trans_le (show (N:ℝ)≤n by exact_mod_cast hn)
    have np : (0:ℝ)<n := (div_pos hC hpos).trans nbig
    have ds := dom σ hσ
    have b := bound n (by exact_mod_cast np) σ (Ioo_subset_Icc_self ds.1)
    dsimp only at b
    rw [leading_period] at b
    have lower := minimal hσ
    have scale := (div_lt_iff₀ hpos).mp nbig
    have strict := lt_of_lt_of_le scale (mul_le_mul_of_nonneg_left lower np.le)
    have small : C/(n:ℝ)^2 < |leading J σ|/n := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos np) np]
      nlinarith only [mul_lt_mul_of_pos_right strict np]
    have close := b.trans_lt small
    constructor
    · intro neg
      rw [abs_of_pos ((leading_sides J ds.1).1 neg)] at close
      linarith [(abs_lt.mp close).1]
    · intro pos
      rw [abs_of_neg ((leading_sides J ds.1).2 pos),neg_div] at close
      linarith [(abs_lt.mp close).2]
  · exact ⟨0,fun _ _ σ hs => (ne ⟨σ,hs⟩).elim⟩

end SE2Fold.Late
