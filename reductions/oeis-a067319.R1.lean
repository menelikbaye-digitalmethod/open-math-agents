import OMAStatements.S_oeis_a067319

-- Reduction oeis-a067319.R1 of A067319: n with phi(n) ^ phi(n) + 1 prime, granting that there
-- are only five Fermat primes.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a067319_R1

/-- Granting the Fermat-prime hypothesis, nothing outside the nine listed numbers qualifies
(the open core). If phi(n) ^ phi(n) + 1 is prime then phi(n) must be a power of 2, which makes
the value a Fermat number, so the hypothesis pins the possibilities down. -/
def H1 : Prop :=
  (∀ k : ℕ, (2 ^ (2 ^ k) + 1).Prime → k ≤ 4) →
    ∀ n : ℕ, (0 < n ∧ (n.totient ^ n.totient + 1).Prime) → (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12)

/-- Each of the nine listed numbers does qualify (a finite check: their totients are 1, 2 and 4,
giving the primes 2, 5 and 257). -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12) → (0 < n ∧ (n.totient ^ n.totient + 1).Prime)

set_option maxRecDepth 100000 in
lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, ?_⟩ <;> decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a067319.main := by
  intro h1 h2 hf
  ext n
  simp only [_root_.OMA.S_oeis_a067319.S, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 hf n h, fun h => h2 n h⟩

end OMA.R_oeis_a067319_R1
