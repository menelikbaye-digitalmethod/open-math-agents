import FormalConjectures.OEIS.«167918»

/-!
Eva-Maria Zschorn introduced the sequence. Separate recurrence at prime
power divisors from synchronization at coprime moduli. Both hypotheses
apply only to divisibility patterns witnessed by a starting adjacent sum.
This formulation does not require bounded prime gaps.
-/

namespace OMA.R_OeisA167918_conjecture_infinite_R2

open OeisA167918

/-- Each prime power appearing in an adjacent sum reappears arbitrarily late. -/
def H1 : Prop :=
  ∀ p e n : ℕ, p.Prime → 0 < e → p ^ e ∣ S n →
    ∀ b : ℕ, ∃ k > b, p ^ e ∣ S k

/-- Two coprime divisibility conditions that have occurred together and each
recur unboundedly can be synchronized again beyond any prescribed index. -/
def H2 : Prop :=
  ∀ u v n : ℕ, 1 < u → 1 < v → u.Coprime v → u * v ∣ S n →
    (∀ b : ℕ, ∃ k > b, u ∣ S k) → (∀ b : ℕ, ∃ k > b, v ∣ S k) →
    ∀ b : ℕ, ∃ k > b, u * v ∣ S k

theorem main : H1 → H2 → type_of% @OeisA167918.conjecture_infinite := by
  intro localRec synchronize n _
  have hp : (P n).Prime :=
    Nat.nth_mem_of_infinite (p := Nat.Prime)
      (fun h => Nat.not_bddAbove_setOfPred_prime h.bddAbove) _
  have sumPos : 0 < S n := by
    unfold S
    have := hp.pos
    omega
  have recur : ∀ d : ℕ, d ∣ S n → ∀ b : ℕ, ∃ k > b, d ∣ S k := by
    apply Nat.recOnPosPrimePosCoprime
    · intro p e prime pos h
      exact localRec p e n prime pos h
    · intro h
      simp at h
      omega
    · intro _ b
      exact ⟨b + 1, by omega, one_dvd _⟩
    · intro u v hu hv cop iu iv h
      exact synchronize u v n hu hv cop h
        (iu ((dvd_mul_right u v).trans h)) (iv ((dvd_mul_left v u).trans h))
  exact recur (S n) (dvd_refl _) n

end OMA.R_OeisA167918_conjecture_infinite_R2
