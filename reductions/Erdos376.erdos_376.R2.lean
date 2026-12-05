import FormalConjectures.ErdosProblems.«376»

/-! Reduction of Erdős Problem 376 along the known two-prime theorem of Erdős, Graham, Ruzsa,
and Straus.  H1 is that pairwise prime-input theorem.  H2 is the genuinely missing simultaneous
lifting core: convert pairwise coprimality inputs into one infinite family of indices whose
central binomial coefficients avoid each of the prime divisors `3`, `5`, and `7`.  H3 is the
finite arithmetic transfer from simultaneous nondivisibility to coprimality with `105`. -/

namespace OMA.R_Erdos376_erdos_376_R2

/-- Known two-prime input: for odd primes `p` and `q`, infinitely many central binomial
coefficients are coprime to `p * q`. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → Odd p → q.Prime → Odd q →
    {n : ℕ | n.centralBinom.Coprime (p * q)}.Infinite

/-- Simultaneous lifting core: the pairwise prime inputs can be lifted to one infinite family
whose central binomial coefficients avoid all three primes `3`, `5`, and `7`. -/
def H2 : Prop :=
  (∀ p q : ℕ, p.Prime → Odd p → q.Prime → Odd q →
    {n : ℕ | n.centralBinom.Coprime (p * q)}.Infinite) →
  ∃ S : Set ℕ, S.Infinite ∧ ∀ n ∈ S,
    ¬ (3 : ℕ) ∣ n.centralBinom ∧
    ¬ (5 : ℕ) ∣ n.centralBinom ∧
    ¬ (7 : ℕ) ∣ n.centralBinom

/-- Arithmetic transfer: simultaneous nondivisibility by `3`, `5`, and `7` gives coprimality
with `105`, and the resulting infinite family is exactly the required set of indices. -/
def H3 : Prop :=
  (∃ S : Set ℕ, S.Infinite ∧ ∀ n ∈ S,
    ¬ (3 : ℕ) ∣ n.centralBinom ∧
    ¬ (5 : ℕ) ∣ n.centralBinom ∧
    ¬ (7 : ℕ) ∣ n.centralBinom) →
  {n : ℕ | n.centralBinom.Coprime 105}.Infinite

theorem main : H1 → H2 → H3 → type_of% @Erdos376.erdos_376 := by
  intro h1 h2 h3
  exact h3 (h2 h1)

end OMA.R_Erdos376_erdos_376_R2
