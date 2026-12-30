import SE2Conjugate.UmbilicCoordinates

noncomputable section
namespace JacobiConcrete.Umbilic
open Real Set Filter AmplitudeChart
open scoped Topology ContDiff

private theorem factor_vanishing {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a 0) (hz : f 0=0) :
    ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧ g 0=a ∧ ∀ t, f t=t*g t := by
  let g := Function.update (fun t => (f t-f 0)/(t-0)) 0 a
  refine ⟨g,h.continuousAt_div,Function.update_self ..,?_⟩
  intro t
  by_cases ht : t=0
  · simp [ht,hz]
  · simp [g,hz,ht]; field_simp

/-- At the critical phase both trigonometric factors vanish. Their first
derivatives suffice to recover the heading quadratic along a curved path. -/
theorem heading_along_curve {k r s : ℝ} {A B m : ℝ → ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (pa : A 0=π) (pb : B 0=π/2) (pm : m 0=k)
    (ha : HasDerivAt A r 0) (hb : HasDerivAt B s 0) (hm : ContinuousAt m 0) :
    ∃ G : ℝ → ℝ, ContinuousAt G 0 ∧ G 0= -k*r*s ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (geometricTarget (m t) (A t) (B t)).2=t^2*G t := by
  have sa : HasDerivAt (fun t => sin (A t)) (-r) 0 := by simpa [pa] using ha.sin
  have cb : HasDerivAt (fun t => cos (B t)) (-s) 0 := by simpa [pb] using hb.cos
  obtain ⟨f,cf,f0,F⟩ := factor_vanishing sa (by simp [pa])
  obtain ⟨g,cg,g0,G⟩ := factor_vanishing cb (by simp [pb])
  have speed0 : speed (m 0) (A 0)=1 := by simp [speed,pa]
  have sp : ContinuousAt (fun t => speed (m t) (A t)) 0 := by
    have := ha.continuousAt
    unfold speed; fun_prop
  refine ⟨fun t => -(m t)*f t*g t/speed (m t) (A t),
    ((hm.neg.mul cf).mul cg).div sp (speed0 ▸ one_ne_zero),by simp [speed,pa,pm,f0,g0],?_⟩
  filter_upwards [hm (isOpen_Ioo.mem_nhds (pm ▸ hk))] with t ht
  rw [geometric_target_components ht]
  change -(m t)*sin (A t)*cos (B t)/speed (m t) (A t)=_
  rw [F t,G t]; ring

/-- Subtracting the pure regular square is a smooth invertible target change. -/
def shear (c v : ℝ) (q : V3) : V3 := ![q 0-c*(q 1-v)^2,q 1,q 2]

theorem regular_square_shear (c v : ℝ) :
    ContDiff ℝ ∞ (shear c v) ∧ Function.LeftInverse (shear (-c) v) (shear c v) ∧
    Function.RightInverse (shear (-c) v) (shear c v) := by
  have cancel (d : ℝ) (q : V3) : shear (-d) v (shear d v q)=q := by
    ext i; fin_cases i <;> simp [shear]
  refine ⟨contDiff_pi.mpr ?_,cancel c,?_⟩
  · intro i; fin_cases i <;> dsimp [shear] <;> fun_prop
  · intro q; simpa using cancel (-c) q

theorem regular_frame {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k)
    (z x y : ℝ) :
    let a : V3 := ![π,π/2,k]
    let w := k*(1-k^2)*y
    let v : V3 := ![z/k-K k*y,x,w]
    fderiv ℝ (regularCoordinates k) a v=![z,x,w] := by
  intro a w v
  let D := fderiv ℝ physicalV a
  have sm := (physicalV_smooth (y:=a) hk).differentiableAt (by simp)
  have ja : HasDerivAt (fun t : ℝ => (![t,π/2,k] : V3)) ![1,0,0] π := by
    apply hasDerivAt_pi.mpr; intro i; fin_cases i
    exacts [hasDerivAt_id' _,hasDerivAt_const _ _,hasDerivAt_const _ _]
  have jb : HasDerivAt (fun t : ℝ => (![π,t,k] : V3)) ![0,1,0] (π/2) := by
    apply hasDerivAt_pi.mpr; intro i; fin_cases i
    exacts [hasDerivAt_const _ _,hasDerivAt_id' _,hasDerivAt_const _ _]
  have jk : HasDerivAt (fun t : ℝ => (![π,π/2,t] : V3)) ![0,0,1] k := by
    apply hasDerivAt_pi.mpr; intro i; fin_cases i
    exacts [hasDerivAt_const _ _,hasDerivAt_const _ _,hasDerivAt_id' _]
  have da := (HasFDerivAt.comp_hasDerivAt (l:=physicalV) π sm.hasFDerivAt ja).deriv
  have db := (HasFDerivAt.comp_hasDerivAt (l:=physicalV) (π/2) sm.hasFDerivAt jb).deriv
  have dk := (HasFDerivAt.comp_hasDerivAt (l:=physicalV) k sm.hasFDerivAt jk).deriv
  obtain ⟨_,_,_,frame⟩ := critical_regular_coordinate hk crit
  have eval := frame z x y
  have split : v=(z/k-K k*y) • (![1,0,0] : V3)+x • (![0,1,0] : V3)+w • (![0,0,1] : V3) := by
    ext i; fin_cases i <;> simp [v]
  let L : V3 →L[ℝ] V3 := ContinuousLinearMap.pi ![D,coord 1,coord 2]
  have der : HasFDerivAt (regularCoordinates k) L a := by
    apply hasFDerivAt_pi.mpr; intro i; fin_cases i
    exacts [sm.hasFDerivAt.sub_const _,(coord 1).hasFDerivAt,(coord 2).hasFDerivAt]
  rw [der.fderiv]
  ext i; fin_cases i
  · change D v=z
    rw [split,map_add,map_add,map_smul,map_smul,map_smul]
    change deriv (physicalV ∘ fun t => ![t,π/2,k]) π*(z/k-K k*y)+
      deriv (physicalV ∘ fun t => ![π,t,k]) (π/2)*x+
      deriv (physicalV ∘ fun t => ![π,π/2,t]) k*w=z at eval
    rw [da,db,dk] at eval
    exact (by simpa only [smul_eq_mul,mul_comm] using eval)
  · rfl
  · rfl

/-- The inverse image of a straight line in the exact regular chart has the
manuscript tangent. The heading quadratic is evaluated on that inverse image. -/
theorem straightened_heading {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k)
    (z x y : ℝ) :
    let a : V3 := ![π,π/2,k]
    let w := k*(1-k^2)*y
    ∃ γ : ℝ → V3, γ 0=a ∧ HasDerivAt γ ![z/k-K k*y,x,w] 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), regularCoordinates k (γ t)=regularCoordinates k a+t • ![z,x,w]) ∧
      ∃ G : ℝ → ℝ, ContinuousAt G 0 ∧ G 0=K k*k*x*y-z*x ∧
        ∀ᶠ t in 𝓝 (0:ℝ), (geometricTarget (γ t 2) (γ t 0) (γ t 1)).2=t^2*G t := by
  intro a w
  let v : V3 := ![z/k-K k*y,x,w]
  let q : V3 := ![z,x,w]
  obtain ⟨e,he,ha,hi,_⟩ := critical_regular_chart hk crit
  change a∈e.source at ha
  change ContDiffAt ℝ ∞ (e.symm : V3 → V3) (e a) at hi
  have sm : ContDiffAt ℝ ∞ (e : V3 → V3) a := he ▸ regular_coordinates_smooth k (y:=a) hk
  have ev : fderiv ℝ (e : V3 → V3) a v=q := he ▸ regular_frame hk crit z x y
  let p := fun t : ℝ => a+t • v
  let l := fun t : ℝ => e a+t • q
  have line (b d : V3) : HasDerivAt (fun t : ℝ => b+t • d) d 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add b)
  have p0 : p 0=a := by simp [p]
  have l0 : l 0=e a := by simp [l]
  have dp : HasDerivAt p v 0 := line a v
  have dl : HasDerivAt l q 0 := line (e a) q
  have ep : HasDerivAt ((e : V3 → V3) ∘ p) q 0 := by
    rw [←ev]
    exact HasFDerivAt.comp_hasDerivAt_of_eq _ (sm.differentiableAt (by simp)).hasFDerivAt dp p0.symm
  let I := fderiv ℝ (e.symm : V3 → V3) (e a)
  have di := (hi.differentiableAt (by simp)).hasFDerivAt
  have ip : HasDerivAt ((e.symm : V3 → V3) ∘ ((e : V3 → V3) ∘ p)) (I q) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq _ di ep (by simp [p0])
  have same : p =ᶠ[𝓝 0] (e.symm : V3 → V3) ∘ ((e : V3 → V3) ∘ p) := by
    filter_upwards [dp.continuousAt (e.open_source.mem_nhds (p0 ▸ ha))] with t ht
    exact (e.left_inv ht).symm
  have vel : I q=v := (ip.congr_of_eventuallyEq same).unique dp
  let γ := (e.symm : V3 → V3) ∘ l
  have dγ : HasDerivAt γ v 0 := vel ▸ HasFDerivAt.comp_hasDerivAt_of_eq _ di dl l0.symm
  have γ0 : γ 0=a := by simp only [γ,Function.comp_apply,l0,e.left_inv ha]
  refine ⟨γ,γ0,dγ,?_,?_⟩
  · filter_upwards [dl.continuousAt (e.open_target.mem_nhds (l0 ▸ e.map_source ha))] with t ht
    rw [←he]; exact e.right_inv ht
  · obtain ⟨G,cG,G0,form⟩ := heading_along_curve hk (congrFun γ0 0) (congrFun γ0 1)
      (congrFun γ0 2) ((hasDerivAt_pi.mp dγ) 0) ((hasDerivAt_pi.mp dγ) 1)
      (((hasDerivAt_pi.mp dγ) 2).continuousAt)
    refine ⟨G,cG,?_,form⟩
    rw [G0]; change -k*(z/k-K k*y)*x=_; field_simp [hk.1.ne']; ring

end JacobiConcrete.Umbilic
