import OMAStatements.S_oeis_a069567

-- Reduction oeis-a069567.R1 of A069567: Smaller of two consecutive primes which are anagrams of each other.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a069567: Ormiston pairs from consecutive primes in admissible tuples

Infinitely many Ormiston pairs (consecutive primes that are decimal anagrams) follow from the
Maynard–Tao method in the form of Banks–Freiberg–Turnage-Butterbaugh, *Consecutive primes in tuples*,
Acta Arith. 167 (2015), Theorem 1 (arXiv 1311.7003). That theorem states: for `m ≥ 2` and `k ≥ k_m`, if
`b₁, …, b_k` are distinct integers with `{x + b_j}` admissible and `g ≥ 1` is coprime to `b₁ ⋯ b_k`,
then for some `h₁, …, h_m` among the `b_j` there are infinitely many `n` with `g n + h₁, …, g n + h_m`
consecutive primes. Here `k_m` depends only on `m`.

* `H1` is that theorem for `m = 2`, with the threshold `k₂` existentially quantified. It is a published
  theorem, not a conjecture, but formalizing it means formalizing the Maynard–Tao sieve.
* `H2` is elementary: for every `K` there is an admissible family of at least `K` numbers, all with the same
  number `d` of decimal digits, pairwise digit-permutations of each other, with product coprime to `10`.
  One construction concatenates `r` distinct `w`-digit odd multiples of `Q = ∏_{p ≤ K, p ∤ 10} p`, each prime
  to `5`, in different orders (`r! ≥ K`). Every member is divisible by each prime `p ≤ K` other than `2, 5`,
  so `x = 1` (or `x = 0` for `p = 2, 5`) witnesses admissibility at small `p`, and pigeonhole covers `p > K`
  when the family has exactly `K` members.

With `g = 10 ^ d`, `10^d n + h₁` and `10^d n + h₂` have digit lists `digits h₁ ++ digits n` and
`digits h₂ ++ digits n`, which are permutations of each other. So every such `n` gives an Ormiston pair.
-/

namespace OMA.R_oeis_a069567_R1

open OMA.S_oeis_a069567

/-- Banks–Freiberg–Turnage-Butterbaugh (Acta Arith. 167 (2015)), Theorem 1 with `m = 2`; the last
hypothesis says `{x + b : b ∈ B}` is admissible. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (B : Finset ℕ) (g : ℕ), K ≤ B.card → 0 < g → Nat.Coprime g (∏ b ∈ B, b) →
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, ¬ p ∣ ∏ b ∈ B, (x + b)) →
      ∃ h₁ ∈ B, ∃ h₂ ∈ B, h₁ < h₂ ∧ {n : ℕ | IsConsecPrimes (g * n + h₁) (g * n + h₂)}.Infinite

/-- Arbitrarily large admissible families of `d`-digit numbers that are digit-permutations of each other,
with product coprime to `10`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ (d : ℕ) (B : Finset ℕ), K ≤ B.card ∧ (∀ b ∈ B, (Nat.digits 10 b).length = d) ∧
    (∀ b ∈ B, ∀ b' ∈ B, (Nat.digits 10 b).Perm (Nat.digits 10 b')) ∧
    Nat.Coprime (10 ^ d) (∏ b ∈ B, b) ∧ (∀ p : ℕ, p.Prime → ∃ x : ℕ, ¬ p ∣ ∏ b ∈ B, (x + b))

lemma digits_shift {d h n : ℕ} (hh : (Nat.digits 10 h).length = d) :
    Nat.digits 10 (10 ^ d * n + h) = Nat.digits 10 h ++ Nat.digits 10 n := by
  rw [Nat.digits_append_digits (by norm_num : 0 < 10), hh, add_comm]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069567.main := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h1
  obtain ⟨d, B, hcard, hlen, hperm, hcop, hadm⟩ := h2 K
  obtain ⟨h₁, hh₁, h₂, hh₂, -, hinf⟩ := hK B (10 ^ d) hcard (by positivity) hcop hadm
  have hinj : Set.InjOn (fun n : ℕ => 10 ^ d * n + h₁)
      {n : ℕ | IsConsecPrimes (10 ^ d * n + h₁) (10 ^ d * n + h₂)} := by
    intro x _ y _ hxy
    have hpos : 0 < 10 ^ d := by positivity
    have : 10 ^ d * x = 10 ^ d * y := by simpa using hxy
    exact Nat.eq_of_mul_eq_mul_left hpos this
  refine (hinf.image hinj).mono ?_
  rintro _ ⟨n, hn, rfl⟩
  refine ⟨10 ^ d * n + h₂, hn, ?_⟩
  show (Nat.digits 10 (10 ^ d * n + h₁)).Perm (Nat.digits 10 (10 ^ d * n + h₂))
  rw [digits_shift (hlen h₁ hh₁), digits_shift (hlen h₂ hh₂)]
  exact (hperm h₁ hh₁ h₂ hh₂).append_right _

end OMA.R_oeis_a069567_R1
