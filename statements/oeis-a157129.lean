import Mathlib

/-!
# Maiga's gcd conjecture for Kolakoski-(2,4), OEIS A157129

Sources: https://oeis.org/A157129 (Shallit's 2024 uniform morphism),
https://oeis.org/A284796 (one-based positions of the symbol 1), and
https://oeis.org/A284793 (Dekking's uniform morphism and coding).
Letters are numbered a = 0, b = 1, etc.; a word is indexed from zero.
-/
namespace OMA.S_oeis_a157129

/-- The nth letter of a length-three substitution fixed point starting at a.
The substitutions below both map a to a word beginning with a. -/
def letter {q : ℕ} (sub : Fin q → Fin 3 → Fin q) (a : Fin q) (n : ℕ) : Fin q :=
  if n = 0 then a else sub (letter sub a (n/3)) ⟨n%3, by omega⟩
termination_by n
decreasing_by omega

def shallit : Fin 8 → Fin 3 → Fin 8 :=
  ![![0,1,2], ![3,0,1], ![4,5,6], ![7,2,3],
    ![2,3,0], ![1,4,5], ![6,7,2], ![3,0,1]]

def dekking : Fin 5 → Fin 3 → Fin 5 :=
  ![![0,1,2], ![3,4,1], ![0,1,0], ![1,2,3], ![4,1,2]]

/-- A157129(n+1) in Shallit's coding. -/
def kol (n : ℕ) : ℕ :=
  if (letter shallit 0 n).val % 4 < 2 then 1 else 2

/-- A284793(j) = 1 at a one-based position j precisely for letters a,d. -/
def mark : ℕ → Bool
  | 0 => false
  | j+1 => let x := letter dekking 0 j; decide (x = 0 ∨ x = 3)

/-- The zero-based indices 2k and 2k+1 both select one-based
term k+1 of A284796, implementing the source's ceiling of n/2. -/
theorem main : ∀ k : ℕ, ∀ r : Fin 2,
    kol (2*k+r.val) = Nat.gcd (Nat.nth (fun j => mark j = true) k) 2 := by
  sorry

end OMA.S_oeis_a157129
