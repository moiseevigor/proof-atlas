import SE2Conjugate.ExteriorPeriods

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- The angular deficit bound holds at every actual exterior source. -/
theorem exterior_angular_deficit {k A B : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hp : 0≤firstIntegral k A) :
    let T := Umbilic.geometricTarget k A B
    let b := |T.1.1| / |T.1.2|
    let w := |T.2|
    let n := ⌊firstIntegral k A/(2*K k)⌋₊
    0<b → b<w → 0<w-b ∧ w-b<w/(1+2*(n:ℝ)*completeGap (w^2/(1+w^2))) := by
  intro T b w n hb ext
  have wp := hb.trans ext
  let m := w^2/(1+w^2)
  have mp : 0<m := div_pos (sq_pos_of_pos wp) (by positivity)
  have ml : m<1 := (div_lt_one (by positivity : 0<1+w^2)).mpr (by linarith)
  have sk := sqrt_pos.mpr mp
  have sl : sqrt m<1 := by simpa using sqrt_lt_sqrt mp.le ml
  have gap : 0<completeGap m := sub_pos.mpr (by simpa only [full_K,full_E,completeGap,E] using (full _ sk sl).E_lt_K)
  have dif := sub_pos.mpr ext
  have h := exterior_period_bound (B:=B) hk hp hb ext
  change (n:ℝ)<b/(2*(w-b)*completeGap m) at h
  have H := (lt_div_iff₀ (by positivity : 0<2*(w-b)*completeGap m)).mp h
  exact ⟨dif,(lt_div_iff₀ (show 0<1+2*(n:ℝ)*completeGap m by positivity)).mpr (by linarith only [H])⟩
open Filter Topology

/-- At fixed heading every sequence of realized exterior slopes, one per
sufficiently large actual period, converges to the heading magnitude. -/
theorem exterior_realized_slopes_tendsto {w : ℝ} (hw : 0<w) (b : ℕ → ℝ)
    (realized : ∀ᶠ n in atTop, ∃ k A B : ℝ, k∈Ioo (0:ℝ) 1 ∧ 0≤firstIntegral k A ∧
      let T := Umbilic.geometricTarget k A B
      |T.2|=w ∧ |T.1.1|/|T.1.2|=b n ∧ ⌊firstIntegral k A/(2*K k)⌋₊=n ∧ 0<b n ∧ b n<w) :
    Tendsto b atTop (𝓝 w) := by
  let m := w^2/(1+w^2)
  have mp : 0<m := div_pos (sq_pos_of_pos hw) (by positivity)
  have ml : m<1 := (div_lt_one (by positivity : 0<1+w^2)).mpr (by linarith)
  have sk := sqrt_pos.mpr mp
  have sl : sqrt m<1 := by simpa using sqrt_lt_sqrt mp.le ml
  have gap : 0<completeGap m := sub_pos.mpr (by simpa only [full_K,full_E,completeGap,E] using (full _ sk sl).E_lt_K)
  have den : Tendsto (fun n : ℕ => 1+2*(n:ℝ)*completeGap m) atTop atTop := by
    simpa only [mul_assoc,mul_left_comm,mul_comm,add_comm] using
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (mul_pos (by norm_num : (0:ℝ)<2) gap)).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  have cap : Tendsto (fun n : ℕ => w/(1+2*(n:ℝ)*completeGap m)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop den
  have bounds : ∀ᶠ n in atTop, 0<w-b n ∧ w-b n<w/(1+2*(n:ℝ)*completeGap m) := by
    filter_upwards [realized] with n hn
    obtain ⟨k,A,B,hk,hp,head,ratio,per,pos,ext⟩ := hn
    have H := exterior_angular_deficit (B:=B) hk hp
    dsimp only at H head ratio
    rw [head,ratio,per] at H
    exact H pos ext
  have lim : Tendsto (fun n => w-b n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cap
      (bounds.mono (fun _ h => h.1.le)) (bounds.mono (fun _ h => h.2.le))
  simpa using (tendsto_const_nhds (x:=w)).sub lim

end JacobiConcrete.HalfTurn
