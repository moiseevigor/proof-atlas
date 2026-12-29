-- The height and the slope of the arch, as polynomials with integer inputs.
def arch (h x : Int) : Int := 16 * h * (x * (1 - x)) * (x * (1 - x))

def slope (h x : Int) : Int := 32 * h * (x * (1 - x)) * (1 - 2 * x)

theorem leftEnd (h : Int) : And (arch h 0 = 0) (slope h 0 = 0) := by simp [arch, slope]

theorem rightEnd (h : Int) : And (arch h 1 = 0) (slope h 1 = 0) := by simp [arch, slope]

theorem flatEnds (h : Int) :
    (arch h 0 = 0 ∧ slope h 0 = 0) ∧ (arch h 1 = 0 ∧ slope h 1 = 0) :=
  And.intro (leftEnd h) (rightEnd h)
