import Mathlib

/-!
# Linear recurrences for greedy blocks of shifted harmonic sums

Clark Kimberling, OEIS A225918 (2013). For shift h, the first endpoint is 1
and the initial threshold is 1, as in the worked example. Each later block
starts immediately after the preceding endpoint and ends at the first integer
where its mass strictly exceeds the preceding threshold. The tail of the
shifted harmonic series diverges, so such an endpoint always exists.

The function a is indexed from zero here. Its value at n is the source's
term at index n+1. The table specifies coefficients for shifts 0 through 4
and asks for existence of a linear recurrence for the other three shifts.
Source: https://oeis.org/A225918 (OEIS Foundation, CC BY-SA 4.0).
Credit: @RoaringRagnar
-/

namespace OMA.S_oeis_a225918

def mass (h x y : ℕ) : ℚ := harmonic (y+h) - harmonic (x+h)

noncomputable def blocks (h : ℕ) : ℕ → ℕ × ℚ
  | 0 => (1, 1)
  | n+1 =>
    let (x, t) := blocks h n
    let y := sInf {k : ℕ | t < mass h x k}
    (y, mass h x y)

noncomputable def a (h n : ℕ) : ℤ := (blocks h n).1

/-- The coefficients are constant and indexed from the oldest term. -/
def linearlyRecurrent (h : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ c : Fin d → ℚ, ∀ n : ℕ,
    (a h (n+d) : ℚ) = ∑ i : Fin d, c i * (a h (n+i.val) : ℚ)

theorem main :
    (∀ h ≤ 2, ∀ n, a h (n+2) = 4*a h (n+1) - 3*a h n) ∧
    (∀ n, a 3 (n+5) = 3*a 3 (n+4) - a 3 (n+2) - a 3 n) ∧
    (∀ n, a 4 (n+4) = 4*a 4 (n+3) - 4*a 4 (n+2) + 3*a 4 (n+1) - 2*a 4 n) ∧
    (∀ h, 5 ≤ h → h ≤ 7 → linearlyRecurrent h) := by
  sorry

end OMA.S_oeis_a225918
