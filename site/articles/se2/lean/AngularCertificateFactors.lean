import SE2Conjugate.AngularSliceRange
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

/-- At w=3/4 the squared sine coordinate r gives the positive factors
used by the interval residual without evaluating an inverse angle. -/
theorem certificate_factors {m a : ℝ} (mem : (m,a)∈angularDomain (3/4)) :
    let k := sqrt m
    let r := (k*sin a)^2
    let z := sliceZ k a (3/4)
    9/25<r ∧ r<m ∧ sqrt r=k*sin a ∧ sqrt (m-r)=k*cos a ∧
      speed k a=sqrt (1-r) ∧ z=5/4*sqrt (r-9/25)/sqrt r ∧
      sqrt (1-m*z^2)=sqrt (1-m+9/16*m*(1/r-1)) := by
  intro k r z
  obtain ⟨hk,ha,dom⟩ := angular_domain_bounds (by norm_num : (0:ℝ)<3/4) mem
  have K : k^2=m := sq_sqrt (by have := mem.1;norm_num at this;linarith)
  have sa := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have ca := cos_pos_of_mem_Ioo (show a∈Ioo (-(π/2)) (π/2) from ⟨by linarith [ha.1,pi_pos],ha.2⟩)
  have sp := mul_pos hk.1 sa
  have cp := mul_pos hk.1 ca
  have rpos : 0<r := sq_pos_of_pos sp
  have diff : m-r=(k*cos a)^2 := by
    rw [←K];dsimp [r];nlinarith only [congrArg (fun x : ℝ => k^2*x) (sin_sq_add_cos_sq a)]
  have lo : 9/25<r := by convert dom using 1 <;> norm_num
  have rt : sqrt r=k*sin a := sqrt_sq sp.le
  have d : speed k a=sqrt (1-r) := by dsimp [speed,r];rw [mul_pow]
  have zpos : 0<z := (angular_denominator_bound hk ha (by norm_num : (0:ℝ)<3/4) dom).1
  have ds : speed k a^2=1-r := by dsimp only [r];rw [mul_pow];exact sq_sqrt (radicand_pos k hk.1 hk.2 a).le
  have zsq : z^2=1-9/16*(1-r)/r := by
    have H := sq_sqrt (sqrt_pos.mp zpos).le
    change z^2=1-((3/4)*speed k a/(k*sin a))^2 at H
    rw [H,div_pow,mul_pow,ds];dsimp only [r];ring
  have rhspos : 0≤5/4*sqrt (r-9/25)/sqrt r := by positivity
  have zs : z=5/4*sqrt (r-9/25)/sqrt r := by
    apply (sq_eq_sq₀ zpos.le rhspos).mp
    rw [zsq,div_pow,mul_pow,sq_sqrt (sub_pos.mpr lo).le,sq_sqrt rpos.le]
    field_simp [rpos.ne'];ring
  refine ⟨lo,sub_pos.mp (diff ▸ sq_pos_of_pos cp),rt,by rw [diff,sqrt_sq cp.le],d,zs,?_⟩
  rw [zsq];congr 1;field_simp [rpos.ne'];ring
end JacobiConcrete.HalfTurn
