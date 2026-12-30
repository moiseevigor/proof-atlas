import SE2Conjugate.BarrierGraphComparison

noncomputable section
namespace SE2Inverse.Separatrix
open Real Set

/-- A single strict factor, 1-rz, suffices even at zero transverse phase. -/
theorem barrier_margin {V r z h d D q : ℝ} (hr : r∈Ioo (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1)
    (hh : 0<h) (hd : 0<d) (hq : 0≤q) (hD : h≤D) (speed : d^2=1-r^2)
    (unit : z^2+h^2=1) (gap : artanh r-r<q) (bound : |V|≤z*(r+q)) :
    let w := r*h/d
    (q-(artanh r-r))*h*(1-r*z)/d ≤ q*D/d-height V w (div_pos (mul_pos hr.1 hh) hd) ∧
      height V w (div_pos (mul_pos hr.1 hh) hd) < q*D/d := by
  intro w
  have hw : 0<w := div_pos (mul_pos hr.1 hh) hd
  let Q := artanh r-r
  have pos : 0<q-Q := sub_pos.mpr gap
  have anchor := barrier_reference_height hr hh hd speed unit
  have upper := barrier_height_increment hw (mul_nonneg hz.1 (artanh_pos hr).le)
    (mul_nonneg hz.1 pos.le) (V:=V) (show |V|≤z*artanh r+z*(q-Q) by
      convert bound using 1; dsimp [Q]; ring)
  change height V w hw ≤ height (z*artanh r) w hw+w*(z*(q-Q)) at upper
  rw [anchor] at upper
  have raw := (mul_le_mul_of_nonneg_right upper hd.le)
  change height V w hw*d ≤ (h*Q/d+r*h/d*(z*(q-Q)))*d at raw
  have cancel : (h*Q/d+r*h/d*(z*(q-Q)))*d=h*Q+r*h*z*(q-Q) := by field_simp
  rw [cancel] at raw
  have margin : (q-Q)*h*(1-r*z)/d ≤ q*D/d-height V w hw := by
    rw [le_sub_iff_add_le,le_div_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne']
    nlinarith only [raw,mul_le_mul_of_nonneg_left hD hq]
  have rz : r*z<1 := (mul_le_mul_of_nonneg_left hz.2 hr.1.le).trans_lt (by simpa using hr.2)
  exact ⟨margin,sub_pos.mp (lt_of_lt_of_le (div_pos (mul_pos (mul_pos pos hh) (sub_pos.mpr rz)) hd) margin)⟩
end SE2Inverse.Separatrix
