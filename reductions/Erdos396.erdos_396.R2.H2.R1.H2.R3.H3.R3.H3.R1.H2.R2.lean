import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H3_R1
import Mathlib

/-!
Separate the primes by whether a full period of J base-p digits fits into
the progression. The short-period exception has small *absolute* density,
so it can be deleted from any set supplied by the large-prime estimate.

For the first estimate, write h=k+1 and D=floor(log_p T). Multiplication
by M permutes residues mod p^D. A bad residue has at most h choices in its
units place and at most (p+1)/2 choices at each other place. Its frequency
in a length-T progression is therefore at most 2h/p (2/3)^(D-1).
Group primes with j <= D < 2j for j=J,2J,4J,... . They lie in (y,y^2]
and their reciprocals sum to at most 6, by the elementary binomial bound
on each dyadic interval. The resulting loss is at most 54h(2/3)^J.
The second estimate only deals with primes beyond this polynomial cutoff.
Above sqrt(n) its sole constraint is the explicit cofactor bound.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H3_R1_H2_R2
open Finset

/-- Exceptional progression elements having an entirely low digit prefix. -/
def H1 : Prop := ∀ k B M T : ℕ, 2 ≤ B → k < B → k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ E : Finset ℕ, E.card ≤ T / B ∧ ∀ t < T, ∀ p : ℕ, p.Prime → B < p →
      p ^ (100 * (k + 1) * B) ≤ T →
      (M * (t + 1) - 1) % p ≤ k →
      (∀ s : ℕ, p ^ (s + 1) ≤ T → 2 * (((M * (t + 1) - 1) / p ^ s) % p) < p) →
      t ∈ E

/-- Sieve the large prime divisors. Above the square root only the size of
the cofactor matters. Below it test the digits after the units place. -/
def H2 : Prop := ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ 2 * k < B ∧
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ U : Finset ℕ, U ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) + T / B < U.card ∧
      ∀ t ∈ U, ∀ p : ℕ, p.Prime → B < p → T < p ^ (100 * (k + 1) * B) →
        let n := M * (t + 1) - 1
        n % p ≤ k → p ≤ 2 * (n / p) ∧
          (p * p ≤ n → ∃ s : ℕ, p ≤ 2 * (((n / p) / p ^ s) % p))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H3_R1.H2 := by
  intro small large _ _ _ _ k
  obtain ⟨B, hB, hBk, pick⟩ := large k
  have hkB : k < B := by omega
  refine ⟨B, hB, hkB, ?_⟩
  intro M hM hMf
  obtain ⟨T, U, hU, hcount, tail⟩ := pick M hM hMf
  obtain ⟨E, hE, cover⟩ := small k B M T hB hkB hM hMf
  refine ⟨T, U \ E, fun t ht => hU (mem_sdiff.mp ht).1, ?_, ?_⟩
  · have hdel : U.card ≤ (U \ E).card + E.card := card_le_card_sdiff_add_card
    omega
  intro t ht p hp hBp i hi hlast
  obtain ⟨htU, htE⟩ := mem_sdiff.mp ht
  have hlow := hlast.le.trans hi
  by_cases hshort : p ^ (100 * (k + 1) * B) ≤ T
  · by_contra! hbad
    exact htE (cover t (mem_range.mp (hU htU)) p hp hBp hshort hlow (fun s _ => hbad s))
  · let n := M * (t + 1) - 1
    obtain ⟨hsize, hmid⟩ := tail t htU p hp hBp (lt_of_not_ge hshort) hlow
    by_cases hsq : p * p ≤ n
    · obtain ⟨s, hs⟩ := hmid hsq
      exact ⟨s+1, by simpa [n, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm] using hs⟩
    · have hquot : n / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (lt_of_not_ge hsq)
      exact ⟨1, by simpa [n, Nat.mod_eq_of_lt hquot] using hsize⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H3_R1_H2_R2
