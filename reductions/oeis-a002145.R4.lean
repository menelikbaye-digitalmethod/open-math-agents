
import OMAStatements.S_oeis_a002145
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Reduction oeis-a002145.R4 of A002145

Binary formulation.  If every `e ≡ 2 (mod 4)`, `e ≥ 66`, is a sum of two primes each `≡ 1 (mod 4)`,
then the target follows: for a prime `p ≡ 3 (mod 4)` with `p ≥ 71` take the first summand `5`, so
`p - 5 ≡ 2 (mod 4)` and `p - 5 ≥ 66`; the binary representation of `p - 5` gives the other two
summands.  The finitely many `p < 71` are checked directly.

`Hfin` is the finite part `66 ≤ e ≤ 2400`, exactly the range covered by base-64 certificates in the
earlier note of @Gallium71; `Htail` is the remaining infinite statement.
-/

namespace OMA.R_oeis_a002145_R4

open OMA.S_oeis_a002145

/-- Finite part: all `e ≡ 2 (mod 4)` in `[66, 2400]` are sums of two primes `≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ e : ℕ, 66 ≤ e → e ≤ 2400 → e % 4 = 2 →
    ∃ r ∈ Finset.range (e + 1), ∃ s ∈ Finset.range (e + 1),
      r.Prime ∧ s.Prime ∧ r % 4 = 1 ∧ s % 4 = 1 ∧ e = r + s

/-- Tail: all `e ≡ 2 (mod 4)` above `2400` are sums of two primes `≡ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ e : ℕ, 2400 < e → e % 4 = 2 →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r % 4 = 1 ∧ s % 4 = 1 ∧ e = r + s

/-- All primes `p ≡ 3 (mod 4)`, `23 ≤ p < 71`, are sums of three primes `≡ 1 (mod 4)`. -/
lemma small_case {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 3) (h23 : 23 ≤ p) (h71 : p < 71) :
    SumOfThreePrimesOneModFour p := by
  have hmem : p ∈ [23, 31, 43, 47, 59, 67] := by
    interval_cases p <;> solve | decide | (exfalso; norm_num at hp) | (exfalso; norm_num at h4)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 17, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002145.main := by
  intro h1 h2 n hn
  let P : ℕ → Prop := fun p => p.Prime ∧ p % 4 = 3
  have hInf : (Set.ofPred P).Infinite := by
    simpa [P, Set.ofPred, Nat.ModEq] using
      (Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 3) (by decide) (by decide))
  let p := Nat.nth P n
  have hmem : p.Prime ∧ p % 4 = 3 := Nat.nth_mem_of_infinite hInf n
  have hCount : Nat.count (fun p => p.Prime ∧ p % 4 = 3) 23 = 4 := by decide +kernel
  have hSize : 23 ≤ p := (Nat.count_le_iff_le_nth hInf).mp (by simpa [P, hCount] using hn)
  change SumOfThreePrimesOneModFour p
  by_cases hsmall : p < 71
  · exact small_case hmem.1 hmem.2 hSize hsmall
  · have hp5 : 66 ≤ p - 5 := by omega
    have he4 : (p - 5) % 4 = 2 := by
      have h1 : p = 4 * (p / 4) + 3 := by
        have := Nat.div_add_mod p 4
        omega
      have h2 : p - 5 = 4 * (p / 4 - 1) + 2 := by omega
      rw [h2]
      omega
    have hsum : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r % 4 = 1 ∧ s % 4 = 1 ∧ p - 5 = r + s := by
      by_cases hb : p - 5 ≤ 2400
      · obtain ⟨r, hr, s, hs, hpr, hps, hr4, hs4, heq⟩ := h1 (p - 5) hp5 hb he4
        exact ⟨r, s, hpr, hps, hr4, hs4, heq⟩
      · exact h2 (p - 5) (by omega) he4
    obtain ⟨r, s, hpr, hps, hr4, hs4, heq⟩ := hsum
    exact ⟨5, r, s, by decide, hpr, hps, by decide, hr4, hs4, by omega⟩

end OMA.R_oeis_a002145_R4
