import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2

-- Credit: @Oceanswave

/-!
# Natural-Density Equivalence & Dyadic-Scale Modulo-6 Normalization for Collatz Sparsity

`CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R2.H2` asks that for every `b % 6 = 5` and
`c > 0`, there exists `X > b` such that `c * Bad(X) ^ 2 < X`, where `Bad(X)` counts odd
non-multiples-of-3 `< X` failing positive lower **dyadic** predecessor density along `2 ^ k`.

This reduction normalizes the target in three simultaneous ways:
1. Replaces the dyadic predecessor-density condition (`2 ^ k`) with standard lower **natural**
   predecessor density over all `[0, N)`, via the exact equivalence `H1`.
2. Eliminates the congruence condition `b % 6 = 5` and rewrites `m % 2 = 1 ∧ ¬ 3 ∣ m` explicitly
   as `m % 6 = 1 ∨ m % 6 = 5`.
3. Restricts the scale `X` to dyadic scales `X = 2 ^ j` (`B < 2 ^ j`), eliminating `Finset.filter`
   over undecidable predicates in favor of finite-subset quantification:
* `H1`: **Dyadic-to-Natural Positive Lower Density Equivalence**: for every predicate
  `P : ℕ → Prop`, having positive lower density along dyadic intervals `[0, 2 ^ k)` is equivalent
  to having positive lower natural density along all intervals `[0, N)`.
* `H2`: **Dyadic-Scale Sub-Square-Root Natural-Density Sparsity**: for every `c > 0` and `B`,
  there exists `j` with `B < 2 ^ j` such that every finite set `S ⊆ [0, 2 ^ j)` of targets
  `m ≡ 1, 5 (mod 6)` failing positive lower natural predecessor density satisfies
  `c * S.card ^ 2 < 2 ^ j`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2_H2_R1

/-- Equivalence of positive lower dyadic density and positive lower natural density for any
predicate `P : ℕ → Prop`. -/
def H1 : Prop :=
  ∀ P : ℕ → Prop,
    (∃ d k₀ : ℕ, 0 < d ∧ ∀ k : ℕ, k₀ ≤ k →
      ∃ S : Finset ℕ, (∀ n ∈ S, n < 2 ^ k ∧ P n) ∧ 2 ^ k ≤ d * S.card) ↔
    (∃ d N₀ : ℕ, 0 < d ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ S : Finset ℕ, (∀ n ∈ S, n < N ∧ P n) ∧ N ≤ d * S.card)

/-- Dyadic-scale sub-square-root sparsity of `m ≡ 1, 5 (mod 6)` targets failing positive lower
natural Collatz predecessor density. -/
def H2 : Prop :=
  ∀ c B : ℕ, 0 < c → ∃ j : ℕ, B < 2 ^ j ∧
    ∀ S : Finset ℕ,
      (∀ m ∈ S, m < 2 ^ j ∧ (m % 6 = 1 ∨ m % 6 = 5) ∧
        ¬ ∃ d N₀ : ℕ, 0 < d ∧ ∀ N : ℕ, N₀ ≤ N →
          ∃ T : Finset ℕ, (∀ n ∈ T, n < N ∧ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = m) ∧
            N ≤ d * T.card) →
      c * S.card ^ 2 < 2 ^ j

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2.H2 := by
  classical
  intro h1 h2 b _ c hc
  obtain ⟨j, hjB, hj⟩ := h2 c b hc
  refine ⟨2 ^ j, hjB, ?_⟩
  apply hj
  intro m hm
  rw [Finset.mem_filter, Finset.mem_range] at hm
  rcases hm with ⟨hm_lt, hm_odd, hm_not3, hm_notdyad⟩
  have hm_mod3 : m % 3 ≠ 0 := by
    intro h0
    exact hm_not3 (Nat.dvd_iff_mod_eq_zero.mpr h0)
  refine ⟨hm_lt, by omega, ?_⟩
  intro hnat
  obtain ⟨d, k₀, hd, hk⟩ :=
    (h1 (fun n => ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = m)).mpr hnat
  refine hm_notdyad ⟨d, k₀, hd, fun k hk' => ?_⟩
  obtain ⟨T, hT, hcard⟩ := hk k hk'
  refine le_trans hcard (Nat.mul_le_mul_left d (Finset.card_le_card ?_))
  intro n hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hT n hn).1, (hT n hn).2⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2_H2_R1
