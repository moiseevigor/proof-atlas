import SE2Conjugate.AngularSourceClock
import SE2Conjugate.HalfAngleAtlas

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- Lift the signed sine and cosine to a real Jacobi phase and evaluate
the actual half-angle endpoint after precisely n completed periods. -/
theorem angular_signed_source {k A w h z su sv sw : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (ha : A∈Ioo (0:ℝ) (π/2)) (n : ℕ) (u2 : su^2=1) (v2 : sv^2=1) (w2 : sw^2=1)
    (circle : z^2+h^2=1) (heading : k*sin A*h=w*speed k A) :
    let J := core k hk.1 hk.2
    let q := 2*(n:ℝ)*(K k-secondIntegral k (π/2))+(firstIntegral k A-secondIntegral k A)
    ∃ ψ t : ℝ, 0<t ∧ J.periodCount t=n ∧ J.halfAngleTarget su ψ t =
      ((su*(q*sqrt (1-k^2*z^2)/speed k A),sv*(k*z*(cos A*q+speed k A*sin A)/speed k A)),sw*w) := by
  intro J q
  let p := firstIntegral k A+2*(n:ℝ)*K k
  let j := (-1:ℝ)^n
  have j2 : j^2=1 := by dsimp [j]; rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  let S := -j*su*sv*z
  let C := -j*sw*h
  have ss : S^2=z^2 := by simp [S,mul_pow,j2,u2,v2]
  have cc : C^2=h^2 := by simp [C,mul_pow,j2,w2]
  have unit : (k*S)^2+(k*C)^2=k^2 := by rw [mul_pow k S,mul_pow k C,ss,cc,←mul_add,circle,mul_one]
  obtain ⟨τ,⟨_,hs,hc⟩,_⟩ := signed_phase hk unit
  have sine := mul_left_cancel₀ hk.1.ne' hs
  have cosine := mul_left_cancel₀ hk.1.ne' hc
  obtain ⟨time,per,amp,drift⟩ := angular_source_clock hk ha n
  have sP : sn k hk.1 hk.2 p=j*sin A := by rw [sn,amp,sin_add_nat_mul_pi]
  have cP : cn k hk.1 hk.2 p=j*cos A := by rw [cn,amp,cos_add_nat_mul_pi]
  have dP : dn k hk.1 hk.2 p=speed k A := by rw [dn,amp,speed,sin_add_nat_mul_pi,mul_pow,show ((-1:ℝ)^n)^2=1 from j2,one_mul];rfl
  have dτ : dn k hk.1 hk.2 τ=sqrt (1-k^2*z^2) := by
    change sqrt (1-k^2*(sn k hk.1 hk.2 τ)^2)=_
    rw [sine,ss]
  refine ⟨τ-p,2*k*p,time,per,?_⟩
  rw [show 2*k*p=2*J.k*p from rfl,J.half_angle_atlas]
  change ((su*((p-epsilon k hk.1 hk.2 p)*dn k hk.1 hk.2 τ/dn k hk.1 hk.2 p),
    su*(k*(cn k hk.1 hk.2 p*(epsilon k hk.1 hk.2 p-p)-dn k hk.1 hk.2 p*sn k hk.1 hk.2 p)*sn k hk.1 hk.2 τ/dn k hk.1 hk.2 p)),
    -k*sn k hk.1 hk.2 p*cn k hk.1 hk.2 τ/dn k hk.1 hk.2 p)=_
  have rev : epsilon k hk.1 hk.2 p-p= -q := by change p-epsilon k hk.1 hk.2 p=q at drift;linarith
  change p-epsilon k hk.1 hk.2 p=q at drift
  rw [drift,rev,dP,cP,sP,dτ,sine,cosine]
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · change su*(k*(j*cos A*(-q)-speed k A*(j*sin A))*S/speed k A)=_
      dsimp only [S]
      ring_nf
      simp only [u2,j2,mul_one,one_mul]
  · change -k*(j*sin A)*C/speed k A=sw*w
    dsimp only [C]
    apply (div_eq_iff (speed_pos k hk.1 hk.2 A).ne').mpr
    calc
      _ = sw*(j^2*(k*sin A*h)) := by ring
      _ = _ := by rw [j2,one_mul,heading];ring
end JacobiConcrete.HalfTurn
