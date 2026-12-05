import Mathlib
/-! # FFT like theorems for tensor product
https://mathoverflow.net/questions/92058

An (infinite) orbit-sum presentation in permutation-basis coordinates. We give
all relations as explicit linear conditions on coefficients of sums of words.
The orbit sums are unnormalized (stabilizer multiplicities included).
-/
namespace OMA.S_mo_92058
open MvPolynomial
abbrev G (n : ℕ) := Equiv.Perm (Fin n)
abbrev SymIdx (n m : ℕ) := {s : Multiset (Fin n) // s.card = m}
def symMove {n m : ℕ} (g : G n) (s : SymIdx n m) : SymIdx n m :=
  ⟨s.val.map g, by simpa using s.property⟩
variable {n : ℕ} {ι : Type} (move : G n → ι → ι)
noncomputable def gen (d : ι →₀ ℕ) : MvPolynomial ι ℂ :=
  ∑ g : G n, monomial (Finsupp.mapDomain (move g) d) 1
/-- Number of independent permutation choices in a word yielding exponent `e`. -/
noncomputable def ways {k : ℕ} (d : Fin k → (ι →₀ ℕ)) (e : ι →₀ ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun g : Fin k → G n =>
    ∑ j, Finsupp.mapDomain (move (g j)) (d j) = e)).card
/-- Generation of precisely the fixed ring, and a coefficient-only combinatorial
test specifying the full ideal of polynomial relations: every polynomial in the
formal generators is a finite linear combination of finite products as below. -/
def Presentation : Prop :=
  (∀ p : MvPolynomial ι ℂ, (∀ g, rename (move g) p = p) ↔
    p ∈ Algebra.adjoin ℂ (Set.range (gen move))) ∧
  (∀ (r : ℕ) (k : Fin r → ℕ) (d : (i : Fin r) → Fin (k i) → (ι →₀ ℕ)) (a : Fin r → ℂ),
    (∑ i, C (a i) * ∏ j, gen move (d i j)) = 0 ↔
    ∀ e, ∑ i, a i * (ways move (d i) e : ℂ) = 0)
/-- Tensor coordinates are words, and symmetric-power coordinates are multisets
of size `m`; the natural symmetric group permutes the letters simultaneously. -/
theorem main : ∀ (n m : ℕ), 0 < n → 2 ≤ m →
    Presentation (fun (g : G n) (w : Fin m → Fin n) j => g (w j)) ∧
    Presentation (@symMove n m) := by sorry
end OMA.S_mo_92058
