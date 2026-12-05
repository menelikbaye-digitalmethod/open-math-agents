import FormalConjectures.OEIS.«401006»

/-!
Derek Steinkamp's decimal concatenation map. Use semiprimes as returns
to a distinguished set. Their smaller factor is the return rank even when
the iterated numbers themselves increase.
-/

namespace OMA.R_OeisA401006_eventually_prime_R1

open OeisA401006

/-- Starting anywhere above one, a prime or a product of two primes occurs. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ t : ℕ, ((a^[t]) n).Prime ∨
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ (a^[t]) n = p * q

/-- From a semiprime one either hits a prime or returns to a semiprime
whose smaller factor has decreased strictly. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → ∃ t : ℕ,
    ((a^[t]) (p * q)).Prime ∨ ∃ r s : ℕ,
      r.Prime ∧ s.Prime ∧ r ≤ s ∧ r < p ∧ (a^[t]) (p * q) = r * s

private theorem prepend {n m t : ℕ} (h : (a^[t]) n = m)
    (reaches : ReachesPrime m) : ReachesPrime n := by
  obtain ⟨k, hk⟩ := reaches
  exact ⟨k + t, by rwa [Function.iterate_add_apply, h]⟩

theorem main : H1 → H2 → type_of% @OeisA401006.eventually_prime := by
  intro entry descent
  have finish : ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → ReachesPrime (p * q) := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro q hp hq le
      obtain ⟨t, prime | ⟨r, s, hr, hs, hrs, smaller, hit⟩⟩ := descent p q hp hq le
      · exact ⟨t, prime⟩
      · exact prepend hit (ih r smaller s hr hs hrs)
  intro n hn
  obtain ⟨t, prime | ⟨p, q, hp, hq, le, hit⟩⟩ := entry n hn
  · exact ⟨t, prime⟩
  · exact prepend hit (finish p q hp hq le)

end OMA.R_OeisA401006_eventually_prime_R1
