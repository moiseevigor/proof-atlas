import SE2Conjugate.FoldShear
import SE2Conjugate.SheetRegularity
noncomputable section
namespace JacobiConcrete.FoldPencil
open Real Set FixedArgument FoldShear

/-- After the phase-column shear the heading numerator has just two terms. -/
theorem heading_algebra (k p e s c d S C D L : ℝ)
    (hL : L=1-k^2*S^2*s^2) (nz : L≠0) (hk : k≠0) (hm : 1-k^2≠0) :
    let m := k^2
    let g := e-(1-m)*p
    let s₀ := (S*c*d-s*C*D)/L
    let c₀ := (C*c+S*D*s*d)/L
    let d₀ := (D*d+m*S*C*s*c)/L
    let s₁ := (S*c*d+s*C*D)/L
    let c₁ := (C*c-S*D*s*d)/L
    let d₁ := (D*d-m*S*C*s*c)/L
    (s₀*d₀-s₁*d₁+(2*g-2*m*S^2*s*c*d/L)*c₁)/(1-m)
      -(-g+m*S*s*s₀)*(k*(c₀-c₁))/(k*(1-m))+2*p*c₁ =
        2*C*(e*c-s*d*D^2)/((1-m)*L)-2*p*S*D*s*d/L := by
  dsimp only
  field_simp [nz,hk,hm]
  rw [hL]; ring

/-- Removing the common phase velocity leaves an affine pencil in sn². -/
def pencil (t k r : ℝ) :=
  let p := halfTime t k
  let sd := s p k*d p k
  2*(1-r)*(alpha t k-beta t k)*(e p k*c p k-sd)/(1-k^2) -
    k*sd*(alphaRate t k*r+betaRate t k*(1-r))

private theorem pencil_algebra (k p e s c d S C D L A B a b : ℝ)
    (nz : L≠0) (hk : k≠0) (hm : 1-k^2≠0)
    (cs : C^2=1-S^2) (ds : D^2=1-k^2*S^2) :
    (2*C*(e*c-s*d*D^2)/((1-k^2)*L)-2*p*S*D*s*d/L)*(2*S*C*D*(A-B)) -
      (2*k*S*D*s*d/L)*(a*S^2+b*C^2+2*S*C*(A-B)*(k^2*S*C/(k*(1-k^2))-(p/k)*D)) =
      2*S*D/L*(2*(1-S^2)*(A-B)*(e*c-s*d)/(1-k^2)-k*s*d*(a*S^2+b*(1-S^2))) := by
  field_simp [nz,hk,hm]
  ring_nf
  simp only [cs]
  ring_nf
  rw [show D^3=(1-k^2*S^2)*D by rw [←ds]; ring]
  ring

theorem physical_pencil (ψ t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    let p := halfTime t k
    let τ := ψ+p
    kernelRational τ t k=2*s τ k*d τ k/delta τ p k*pencil t k (s τ k^2) := by
  intro p τ
  let J := core k hk.1 hk.2
  have V (z : ℝ) := jacobi_values z hk
  have nz : delta τ p k≠0 := by
    unfold delta; rw [(V τ).1,(V p).1]; exact (JacobiCore.Addition.delta_pos J τ p).ne'
  have hm : 1-k^2≠0 := by nlinarith [hk.1,hk.2]
  have cs : c τ k^2=1-s τ k^2 := by linarith [sin_sq_add_cos_sq (amp τ k)]
  have ds : d τ k^2=1-k^2*s τ k^2 := speed_sq k _ hk.1 hk.2
  have H := heading_algebra k p (e p k) (s p k) (c p k) (d p k) (s τ k) (c τ k) (d τ k)
    (delta τ p k) rfl nz hk.1.ne' hm
  let L := delta τ p k
  have T : k*(sideC (-1) τ p k-sideC 1 τ p k)=2*k*s τ k*d τ k*s p k*d p k/L := by
    unfold sideC; dsimp only [L]; ring
  unfold kernelRational
  dsimp only
  change _*(phaseRate (τ-p) t k)-_*(jacobianRemainder (τ-p) t k)=_
  have X : (sideS (-1) τ p k*sideD (-1) τ p k-sideS 1 τ p k*sideD 1 τ p k+
      gammaDifference τ p k*sideC 1 τ p k)/(1-k^2)-
      (-gamma p k+k^2*s τ k*s p k*sideS (-1) τ p k)*(k*(sideC (-1) τ p k-sideC 1 τ p k))/(k*(1-k^2))+
      2*p*sideC 1 τ p k = 2*c τ k*(e p k*c p k-s p k*d p k*d τ k^2)/((1-k^2)*L)-2*p*s τ k*d τ k*s p k*d p k/L := by
    simpa only [sideS,sideC,sideD,gammaDifference,gamma,L,neg_one_mul,one_mul,neg_mul,sub_eq_add_neg,neg_neg] using H
  change _*(phaseRate (τ-p) t k)-(k*(sideC (-1) τ p k-sideC 1 τ p k))*(jacobianRemainder (τ-p) t k)=_
  rw [X,T]
  unfold phaseRate jacobianRemainder pencil
  simp only [show halfTime t k=p from rfl,sub_add_cancel]
  simpa only [mul_assoc] using pencil_algebra k p (e p k) (s p k) (c p k) (d p k) (s τ k) (c τ k) (d τ k) L (alpha t k) (beta t k) (alphaRate t k) (betaRate t k) nz hk.1.ne' hm cs ds

def sheetNumerator (t k : ℝ) :=
  let p := halfTime t k
  let A := alpha t k
  let B := beta t k
  2*A*(A-B)*(e p k*c p k-s p k*d p k)
    -k*s p k*d p k*(1-k^2)*(A*betaRate t k-B*alphaRate t k)

theorem weighted_values {A B r : ℝ} (z : A*r+B*(1-r)=0) :
    (A-B)*r= -B ∧ (A-B)*(1-r)=A := by
  constructor
  · linear_combination z
  · linear_combination -z

theorem sheet_evaluation (t k r : ℝ) (hm : 1-k^2≠0)
    (root : alpha t k*r+beta t k*(1-r)=0) :
    (alpha t k-beta t k)*(1-k^2)*pencil t k r=sheetNumerator t k := by
  unfold pencil sheetNumerator
  dsimp only
  field_simp [hm]
  obtain ⟨left,right⟩ := weighted_values root
  linear_combination 2*(alpha t k-beta t k)*(e (halfTime t k) k*c (halfTime t k) k-
    s (halfTime t k) k*d (halfTime t k) k)*right -
    k*s (halfTime t k) k*d (halfTime t k) k*(1-k^2)*(alphaRate t k*left+betaRate t k*right)

theorem physical_sheet_value (ψ t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (root : reduced ψ t k=0)
    (interior : halfTime t k∈Ioo (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1) :
    let τ := ψ+halfTime t k
    let L := delta τ (halfTime t k) k
    deriv (heading ψ t) k * deriv (fun z => reduced z t k) ψ -
        deriv (fun z => heading z t k) ψ * deriv (reduced ψ t) k =
      2*s τ k*d τ k*sheetNumerator t k/(L*(alpha t k-beta t k)*(1-k^2)) := by
  intro τ L
  let p := halfTime t k
  let J := core k hk.1 hk.2
  have hz : J.toJacobiFull.J2 τ p=0 := (reduced_eq ψ t hk).symm.trans root
  have H := (J.first_sheet_phase_partial interior hz).2
  have h : alpha t k-beta t k≠0 := by
    intro eq
    unfold alpha beta s c d e at eq
    simp only [amp_eq _ hk] at eq
    change J.toJacobiData.α p-J.toJacobiData.β p=0 at eq
    exact H (by rw [eq,mul_zero])
  have hm : 1-k^2≠0 := by nlinarith [hk.1,hk.2]
  have C : c τ k^2=1-s τ k^2 := by linarith [sin_sq_add_cos_sq (amp τ k)]
  change alpha t k*s τ k^2+beta t k*c τ k^2=0 at root
  rw [C] at root
  have val := sheet_evaluation t k _ hm root
  have eq : pencil t k (s τ k^2)=sheetNumerator t k/((alpha t k-beta t k)*(1-k^2)) := by
    apply (eq_div_iff (mul_ne_zero h hm)).mpr; rw [←val]; ring
  rw [kernel_normal_form ψ t hk,physical_pencil ψ t hk]
  change 2*s τ k*d τ k/L*pencil t k (s τ k^2)=_
  rw [eq]; simp only [div_eq_mul_inv,mul_inv_rev]; ring

/-- Clearing the manuscript prefactor reduces the last certificate comparison
to half-time data. This identity does not assume the proposed polynomial Q. -/
theorem cleared_sheet_kernel (ψ t : ℝ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (root : reduced ψ t k=0)
    (interior : halfTime t k∈Ioo (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1) :
    let p := halfTime t k
    let τ := ψ+p
    let h := alpha t k-beta t k
    let v := deriv (heading ψ t) k * deriv (fun z => reduced z t k) ψ -
        deriv (fun z => heading z t k) ψ * deriv (reduced ψ t) k
    v*(s p k*d p k*d τ k*delta τ p k*h^2)*(1-k^2)=
      2*s τ k*(s p k*d p k)*(alpha t k-(1-k^2)*beta t k)*sheetNumerator t k := by
  intro p τ h v
  let J := core k hk.1 hk.2
  have H := (J.first_sheet_phase_partial interior ((reduced_eq ψ t hk).symm.trans root)).2
  have hn : h≠0 := by
    intro eq
    dsimp only [h,alpha,beta,s,c,d,e] at eq
    simp only [amp_eq _ hk] at eq
    change J.toJacobiData.α p-J.toJacobiData.β p=0 at eq
    exact H (by rw [eq,mul_zero])
  have nz : delta τ p k≠0 := by
    unfold delta; rw [(jacobi_values τ hk).1,(jacobi_values p hk).1]; exact (JacobiCore.Addition.delta_pos J τ p).ne'
  have hm : 1-k^2≠0 := by nlinarith [hk.1,hk.2]
  have C : c τ k^2=1-s τ k^2 := by linarith [sin_sq_add_cos_sq (amp τ k)]
  have ds : d τ k^2=1-k^2*s τ k^2 := speed_sq k _ hk.1 hk.2
  have z := root
  change alpha t k*s τ k^2+beta t k*c τ k^2=0 at z
  rw [C] at z
  have D : d τ k^2*h=alpha t k-(1-k^2)*beta t k := by
    rw [ds]; dsimp only [h]; linear_combination -(k^2)*z
  have V : v=2*s τ k*d τ k*sheetNumerator t k/(delta τ p k*h*(1-k^2)) :=
    physical_sheet_value ψ t hk root interior
  rw [V,←D]; field_simp [nz,hn,hm]

end JacobiConcrete.FoldPencil
