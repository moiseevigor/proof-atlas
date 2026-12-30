import SE2Conjugate.FoldScalar
import SE2Conjugate.FoldPhysicalRates
import SE2Conjugate.FoldPencil
import SE2Conjugate.FoldPositive
noncomputable section
namespace SE2Fold.Scalar

theorem homogeneous_eq (s c m e q f b : ℝ) (he : e≠0) (hq : q≠0) :
    homogeneous s c m e q f b=q^4*e^4*SE2Fold.Q (f/q) (b/e) c s m := by
  unfold homogeneous SE2Fold.Q
  field_simp [he,hq]; ring

end SE2Fold.Scalar

namespace JacobiConcrete.PhysicalFold
open Real Set FixedArgument FoldShear FoldPencil SE2Fold.Scalar
theorem half_time_identity (t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hp : 0<halfTime t k) :
    let p := halfTime t k
    let J := full k hk.1 hk.2
    let data := J.toJacobiData
    s p k*d p k*(alpha t k-(1-k^2)*beta t k)*sheetNumerator t k =
      -(1-k^2)^2*(data.q p)^4*(J.eps p)^4*SE2Fold.Q (data.a p) (data.b p) (J.c p) (J.s p) (k^2) := by
  intro p J data
  let S := s p k
  let C := c p k
  let D := d p k
  let E := e p k
  let q := p-E
  let f := -C*q-D*S
  let g := C*E-D*S
  have V := jacobi_values p hk
  have sv : S=J.s p := V.1
  have cv : C=J.c p := V.2.1
  have dv : D=J.d p := V.2.2.1
  have ev : E=J.eps p := V.2.2.2
  have qv : q=data.q p := by dsimp only [q,JacobiData.q]; rw [ev]
  have eqA : alpha t k=(1-k^2)*S*(C*D*(q-E)+S*(D^2+E*q)) := by
    dsimp only [alpha,q,p,S,C,D,E]; ring
  have eqB : beta t k=f*g := by dsimp only [beta,f,g,q,p,S,C,D,E]; ring
  have fa : f/q=data.a p := by
    change (-C*(p-E)-D*S)/(p-E)=(J.c p*(J.eps p-p)-J.d p*J.s p)/(p-J.eps p)
    rw [sv,cv,dv,ev]; ring
  have gb : -g/E=data.b p := by
    change -(C*E-D*S)/E= -(J.c p*J.eps p-J.d p*J.s p)/J.eps p
    rw [cv,ev,dv,sv]
  have hc : C^2+S^2=1 := by rw [cv,sv]; exact J.sc p
  have hd : D^2+k^2*S^2=1 := by rw [dv,sv,J.sd]; change 1-k^2*J.s p^2+k^2*J.s p^2=1; ring
  have rates := physical_coefficient_rates t hk
  dsimp only at rates
  rw [(coefficient_rates t hk).1.deriv,(coefficient_rates t hk).2.deriv] at rates
  have R := residual_zero S C D (k^2) E q hc hd
  change S*D*(_-(1-k^2)*(f*g))*(2*_*(_-(f*g))*g-S*(_*bScaled S C D (k^2) E q-(f*g)*aScaled S C D (k^2) E q))= _ at R
  rw [←eqA,←eqB,←rates.1,←rates.2] at R
  have he : E≠0 := ev ▸ (J.toJacobiInit.eps_pos hp).ne'
  have hq : q≠0 := qv ▸ (J.toJacobiInit.q_pos hp).ne'
  rw [homogeneous_eq _ _ _ _ _ _ _ he hq,fa,gb] at R
  change S*D*(alpha t k-(1-k^2)*beta t k)*sheetNumerator t k=_
  rw [←qv,←ev,←cv,←sv]
  convert R using 1
  · dsimp only [sheetNumerator,g,S,C,D,E,p]; ring
  · ring

private theorem open_sheet_factors (ψ t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (root : reduced ψ t k=0)
    (interior : halfTime t k∈Ioo (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1) :
    let p := halfTime t k
    let τ := ψ+p
    let h := alpha t k-beta t k
    0<s p k ∧ 0<d p k ∧ 0<d τ k ∧ 0<delta τ p k ∧ h≠0 ∧ s τ k≠0 := by
  intro p τ h
  let J := full k hk.1 hk.2
  let Kc := core k hk.1 hk.2
  have V (z : ℝ) := jacobi_values z hk
  have H := (Kc.first_sheet_phase_partial interior ((reduced_eq ψ t hk).symm.trans root)).2
  have hn : h≠0 := by
    intro eq
    dsimp only [h,alpha,beta,s,c,d,e] at eq
    simp only [amp_eq _ hk] at eq
    change Kc.toJacobiData.α p-Kc.toJacobiData.β p=0 at eq
    exact H (by rw [eq,mul_zero])
  have nz : 0<delta τ p k :=  by
    unfold delta; rw [(V τ).1,(V p).1]; exact JacobiCore.Addition.delta_pos Kc τ p
  have hp : p∈Ioo J.K (2*J.K) := ⟨J.p0_mem.1.trans interior.1,interior.2.trans_le J.p1_le⟩
  have ss := J.signed_s_pos 0 (p:=p) (by simpa using hp)
  have sn : 0<s p k := by rw [(V p).1]; change 0<J.s p; simpa using ss
  have st : s τ k≠0 := by
    intro ht
    have e : Kc.s τ=0 := ((V τ).1).symm.trans ht
    exact H (by rw [e]; ring)
  exact ⟨sn, speed_pos k hk.1 hk.2 _,speed_pos k hk.1 hk.2 _,nz,hn,st⟩

theorem physical_fold_identity (ψ t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (root : reduced ψ t k=0)
    (interior : halfTime t k∈Ioo (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1) :
    let p := halfTime t k
    let τ := ψ+p
    let J := full k hk.1 hk.2
    let data := J.toJacobiData
    let h := alpha t k-beta t k
    deriv (heading ψ t) k * deriv (fun z => reduced z t k) ψ -
        deriv (fun z => heading z t k) ψ * deriv (reduced ψ t) k =
      -2*(1-k^2)*(data.q p)^4*(J.eps p)^4*s τ k*SE2Fold.Q (data.a p) (data.b p) (J.c p) (J.s p) (k^2) /
      (s p k*d p k*d τ k*delta τ p k*h^2) := by
  intro p τ J data h
  obtain ⟨sp,dp,dt,δ,hn,_⟩ := open_sheet_factors ψ t hk root interior
  have den := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero sp.ne' dp.ne') dt.ne') δ.ne') (pow_ne_zero 2 hn)
  have hm : 1-k^2≠0 := by nlinarith [hk.1,hk.2]
  have Z := cleared_sheet_kernel ψ t hk root interior
  have E := half_time_identity t hk (J.p0_pos.trans interior.1)
  apply (eq_div_iff den).mpr
  apply mul_right_cancel₀ hm
  calc
    _ = 2*s τ k*(s p k*d p k*(alpha t k-(1-k^2)*beta t k)*sheetNumerator t k) := by
      convert Z using 1 <;> ring
    _ = _ := by rw [E]; ring

/-- The nonzero signed phase determines the sign of the physical kernel derivative. -/
theorem signed_first_sheet (ψ t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (root : reduced ψ t k=0)
    (interior : halfTime t k∈Ioo (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1) :
    0 < (-s (ψ+halfTime t k) k) *
      (deriv (heading ψ t) k * deriv (fun z => reduced z t k) ψ -
        deriv (fun z => heading z t k) ψ * deriv (reduced ψ t) k) := by
  let J := full k hk.1 hk.2
  let p := halfTime t k
  let τ := ψ+p
  let h := alpha t k-beta t k
  obtain ⟨sp,dp,dt,δ,hn,st⟩ := open_sheet_factors ψ t hk root interior
  have hp := J.p0_pos.trans interior.1
  have qpos := J.toJacobiInit.q_pos hp
  have epos := J.toJacobiInit.eps_pos hp
  have Qpos := (open_and_edge_Q_positive hk).1 p interior
  have mpos : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have den := mul_pos (mul_pos (mul_pos (mul_pos sp dp) dt) δ) (sq_pos_of_ne_zero hn)
  rw [physical_fold_identity ψ t hk root interior]
  have pos := div_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) mpos)
    (pow_pos qpos 4)) (pow_pos epos 4)) (sq_pos_of_ne_zero st)) Qpos) den
  exact lt_of_lt_of_eq pos (by dsimp only [p,τ,J,h]; ring)

end JacobiConcrete.PhysicalFold
