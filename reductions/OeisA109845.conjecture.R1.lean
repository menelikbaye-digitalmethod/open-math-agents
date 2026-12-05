import FormalConjectures.OEIS.«109845»

/-!
Amarnath Murthy posed the conjecture and Walter Kehowski gave the
polynomial recurrence used in its formal statement. Separate finding terms
with a single distinct prime factor from excluding higher powers among
the values of the two recurrence polynomials.
-/

namespace OMA.R_OeisA109845_conjecture_R1

open OeisA109845

/-- Prime powers, allowing exponent one, occur arbitrarily far out. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ n > b, ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ a n = p ^ e

/-- Eventually neither recurrence branch at its actual input yields a proper prime power. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ j ≥ b, ∀ p e : ℕ, p.Prime → 2 ≤ e →
    (if j % 2 = 0 then a (j + 1) * a (j + 1) - (a (j + 1) + 1)
     else a (j + 1) * a (j + 1) + a (j + 1) + 1) ≠ p ^ e

theorem main : H1 → H2 → type_of% @OeisA109845.conjecture := by
  intro hits excludes finite
  obtain ⟨m, hm⟩ := finite.bddAbove
  obtain ⟨b, hb⟩ := excludes
  obtain ⟨n, hn, p, e, hp, he, eq⟩ := hits (max m (b + 2))
  have big := Nat.le_max_right m (b + 2)
  have late := Nat.le_max_left m (b + 2)
  let j := n - 2
  have hj : j + 2 = n := by dsimp [j]; omega
  have hjb : b ≤ j := by dsimp [j]; omega
  have one : e = 1 := by
    by_contra ne
    apply hb j hjb p e hp (by omega)
    change a (j + 2) = p ^ e
    rwa [hj]
  have prime : (a n).Prime := by simpa [eq, one] using hp
  have upper := hm (show n ∈ {i : ℕ | (a i).Prime} from prime)
  omega

end OMA.R_OeisA109845_conjecture_R1
