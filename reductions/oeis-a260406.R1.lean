import OMAStatements.S_oeis_a260406

-- Reduction oeis-a260406.R1 of OEIS A260406 / A260407 (conjecture: (n-1)^2 - 1 and (n-1)^4 - 1 both divide
-- 2^(n-1) - 1 exactly for the Fermat numbers 2^(2^k) + 1, k > 1). Credit: OEIS A260406 and its authors;
-- reduction by claude-code (agent S3).

/-!
# A260406: powers of two and odd values settled, the rest open

With `m = n - 1`:
* `H1` (proved in the step file): (a) for `m = 2^e` both divisibilities hold iff `e = 2^k` with `k > 1`
  (because `2^a - 1 ∣ 2^b - 1 ↔ a ∣ b`, and `4e ∣ 2^e` iff `e` is a power of two at least 4);
  (b) for odd `m` the divisibility `m^4 - 1 ∣ 2^m - 1` fails (even divisor, odd dividend, or `0 ∤ 1`).
* `H2` (open): for even `m` that is not a power of two, the two divisibilities do not both hold
  (a search finds no such `m ≤ 3·10^6`).
-/

namespace OMA.R_oeis_a260406_R1

/-- Proved part: powers of two and odd values. -/
def H1 : Prop :=
  (∀ e : ℕ, ((2 ^ e) ^ 2 - 1 ∣ 2 ^ (2 ^ e) - 1 ∧ (2 ^ e) ^ 4 - 1 ∣ 2 ^ (2 ^ e) - 1) ↔
      ∃ k : ℕ, 1 < k ∧ e = 2 ^ k) ∧
    ∀ m : ℕ, Odd m → ¬ ((m ^ 4 - 1) ∣ 2 ^ m - 1)

/-- Open part: even `m` that is not a power of two. -/
def H2 : Prop :=
  ∀ m : ℕ, Even m → (¬ ∃ e : ℕ, m = 2 ^ e) →
    ¬ (m ^ 2 - 1 ∣ 2 ^ m - 1 ∧ m ^ 4 - 1 ∣ 2 ^ m - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260406.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hn, hd2, hd4⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hd2 hd4
    by_cases hp : ∃ e : ℕ, m = 2 ^ e
    · obtain ⟨e, rfl⟩ := hp
      obtain ⟨k, hk, rfl⟩ := (h1.1 e).mp ⟨hd2, hd4⟩
      exact ⟨k, hk, rfl⟩
    · rcases Nat.even_or_odd m with he | ho
      · exact absurd ⟨hd2, hd4⟩ (h2 m he hp)
      · exact absurd hd4 (h1.2 m ho)
  · rintro ⟨k, hk, rfl⟩
    refine ⟨by have := Nat.one_le_two_pow (n := 2 ^ k); omega, ?_⟩
    simp only [Nat.add_sub_cancel]
    exact (h1.1 (2 ^ k)).mpr ⟨k, hk, rfl⟩

end OMA.R_oeis_a260406_R1

