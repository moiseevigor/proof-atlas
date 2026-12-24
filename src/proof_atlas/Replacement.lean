set_option maxRecDepth 4096
namespace SurveyOverlap

theorem possible (n a b r t : Nat) (ha : a ≤ n) (hb : b ≤ n) (_hr : r ≤ n) :
    (∃ p l g z x y : Nat, p+l+g+z+r=n ∧ p+l+x=a ∧ p+g+y=b ∧ x≤r ∧ y≤r ∧ l+g=t) ↔
    a ≤ b+t+r ∧ b ≤ a+t+r ∧ t+r ≤ n ∧ t ≤ a+b ∧ t+a+b ≤ 2*n ∧ (r > 0 ∨ t%2=(a+b)%2) := by
  constructor
  · rintro ⟨p,l,g,z,x,y,h1,h2,h3,h4,h5,h6⟩
    omega
  · rintro ⟨h1,h2,h3,h4,h5,h6⟩
    let p := min (min a b) (min (n-r-t) ((a+b-t)/2))
    have bounds : p ≤ a ∧ p ≤ b ∧ p+r+t ≤ n ∧ 2*p+t ≤ a+b ∧ a+b ≤ 2*p+t+2*r := by
      unfold p
      omega
    let l := min (min t (a-p)) (t+p+r-b)
    have losses : l ≤ t ∧ l+p ≤ a ∧ a ≤ l+p+r ∧ p+t ≤ b+l ∧ b+l ≤ p+t+r := by
      unfold l
      omega
    exact ⟨p,l,t-l,n-r-t-p,a-p-l,b-p-(t-l),by omega⟩

theorem net (n a b r : Nat) (d : Int) (ha : a ≤ n) (hb : b ≤ n) (hr : r ≤ n) :
    (∃ p l g z x y : Nat, p+l+g+z+r=n ∧ p+l+x=a ∧ p+g+y=b ∧ x≤r ∧ y≤r ∧ (g:Int)-l=d) ↔
    (↑(b-r) : Int) - ↑(min a (n-r)) ≤ d ∧ d ≤ (↑(min b (n-r)) : Int) - ↑(a-r) := by
  constructor
  · rintro ⟨p,l,g,z,x,y,h1,h2,h3,h4,h5,h6⟩
    omega
  · rintro ⟨hl,hu⟩
    let u := max (a-r) ((↑(b-r) : Int)-d).toNat
    let v := ((u:Int)+d).toNat
    have bounds : a-r ≤ u ∧ u ≤ min a (n-r) ∧ b-r ≤ v ∧ v ≤ min b (n-r) ∧ (v:Int)-u = d := by
      unfold v u
      omega
    let p := min u v
    exact ⟨p,u-p,v-p,n-r-max u v,a-u,b-v,by unfold p; omega⟩

theorem unchanged (n a b r : Nat) (ha : a ≤ n) (hb : b ≤ n) (hr : r ≤ n) :
    (∃ p z x y : Nat, p+z+r=n ∧ p+x=a ∧ p+y=b ∧ x≤r ∧ y≤r) ↔
    max (a-b) (b-a) ≤ r := by
  constructor
  · rintro ⟨p,z,x,y,h1,h2,h3,h4,h5⟩
    omega
  · intro h
    let p := min (min a b) (n-r)
    exact ⟨p,n-r-p,a-p,b-p,by unfold p; omega⟩

theorem joint (n a b r l g : Nat) :
    (∃ p z x y : Nat, p+l+g+z+r=n ∧ p+l+x=a ∧ p+g+y=b ∧ x≤r ∧ y≤r) ↔
    l+g+r ≤ n ∧ l ≤ a ∧ g ≤ b ∧ l+b ≤ n ∧ g+a ≤ n ∧ a+g ≤ b+l+r ∧ b+l ≤ a+g+r := by
  constructor
  · rintro ⟨p,z,x,y,h1,h2,h3,h4,h5⟩
    omega
  · intro h
    let p := min (min (a-l) (b-g)) (n-r-l-g)
    exact ⟨p,n-r-l-g-p,a-p-l,b-p-g,by unfold p; omega⟩

end SurveyOverlap
