import OMAStatements.S_oeis_a321084

/-!
# Reduction R1 for oeis-a321084

The prime-to-congruence direction is Fermat's little theorem, proved here: `S n ≥ 2` for
`n > 0` (the first term is `2 ^ (2 - 1)`), so `q = 1 + S n` is an odd prime and
`2 ^ (q - 1) = 2 ^ S n ≡ 1 [MOD q]`.
The converse is split by whether `q` is squarefree: `H1` says a base-2 Fermat
pseudoprime of this shape is squarefree, `H2` handles the squarefree case.
-/

namespace OMA.R_oeis_a321084_R1

open OMA.S_oeis_a321084

/-- The congruence forces `1 + S n` to be squarefree. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 2 ^ S n ≡ 1 [MOD 1 + S n] → Squarefree (1 + S n)

/-- In the squarefree case the congruence forces `1 + S n` to be prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Squarefree (1 + S n) → 2 ^ S n ≡ 1 [MOD 1 + S n] → Nat.Prime (1 + S n)

theorem two_le_S (n : ℕ) (hn : 0 < n) : 2 ≤ S n := by
  unfold S
  have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
  have := Finset.single_le_sum (f := fun i => 2 ^ (Nat.nth Nat.Prime i - 1))
    (fun _ _ => Nat.zero_le _) h0
  simp only [Nat.nth_prime_zero_eq_two] at this
  simpa using this

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a321084.main := by
  intro h1 h2 n hn
  constructor
  · intro hp
    have hS := two_le_S n hn
    have hne : (2 : ℕ) ≠ 1 + S n := by omega
    have hcop : Nat.Coprime 2 (1 + S n) := (Nat.coprime_primes Nat.prime_two hp).mpr hne
    have := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at this
    have e : 1 + S n - 1 = S n := by omega
    rwa [e] at this
  · intro hc
    exact h2 n hn (h1 n hn hc) hc

end OMA.R_oeis_a321084_R1
