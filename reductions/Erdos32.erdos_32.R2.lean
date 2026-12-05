import FormalConjectures.ErdosProblems.«32»

-- Reduction Erdos32.erdos_32.R2 of Erdős Problem 32
-- Credit: @Oceanswave

/-!
# Dyadic-Shell Decomposition Reduction of Erdős Problem 32

Reduces Erdős Problem 32 (existence of an additive complement `A` to the primes with
`|A ∩ [1, N]| = o((log N)^2)`) into two exact, lossless components:
1. `H1`: **Dyadic-Shell Logarithmic Counting Transport** — for any disjoint dyadic shells
   `B k ⊆ [2^k, 2^(k+1))` whose cumulative shell count `∑_{j ≤ k} |B j|` is `o(k^2)`, the union
   `A = {0} ∪ ⋃ k, B k` satisfies `|A ∩ [1, N]| = o((log N)^2)`.
2. `H2`: **Sparse Dyadic Covering Shells** — existence of dyadic shells `B k ⊆ [2^k, 2^(k+1))`
   with cumulative count `o(k^2)` that eventually cover every dyadic block `[2^k, 2^(k+1))` by
   primes plus `{0} ∪ ⋃_{j ≤ k} B j`.
-/

namespace OMA.R_Erdos32_erdos_32_R2

open Filter Asymptotics
open scoped Classical

/-- Dyadic-shell logarithmic counting transport: disjoint dyadic shells `B k ⊆ [2^k, 2^(k+1))`
with cumulative cardinality `o(k^2)` assemble into a set `A = {0} ∪ ⋃ k, B k` with counting
function `|A ∩ [1, N]| = o((log N)^2)`. -/
def H1 : Prop :=
  ∀ B : ℕ → Finset ℕ,
    (∀ k : ℕ, B k ⊆ Finset.Ico (2 ^ k) (2 ^ (k + 1))) →
    (fun k : ℕ => ((∑ j ∈ Finset.range (k + 1), (B j).card : ℕ) : ℝ)) =o[atTop]
      (fun k : ℕ => (k : ℝ) ^ 2) →
    (fun N : ℕ => (((Finset.Icc 1 N).filter (· ∈ (({0} : Set ℕ) ∪ ⋃ k : ℕ, (B k : Set ℕ)))).card : ℝ)) =o[atTop]
      (fun N : ℕ => (Real.log N) ^ 2)

/-- Existence of sparse dyadic covering shells `B k ⊆ [2^k, 2^(k+1))` with cumulative count
`o(k^2)` covering every sufficiently large dyadic block `[2^k, 2^(k+1))` via primes plus
`{0} ∪ ⋃_{j ≤ k} B j`. -/
def H2 : Prop :=
  ∃ B : ℕ → Finset ℕ,
    (∀ k : ℕ, B k ⊆ Finset.Ico (2 ^ k) (2 ^ (k + 1))) ∧
    (∀ᶠ k : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
      ∃ p : ℕ, p.Prime ∧ (n = p ∨ ∃ j ≤ k, ∃ a ∈ B j, n = p + a)) ∧
    (fun k : ℕ => ((∑ j ∈ Finset.range (k + 1), (B j).card : ℕ) : ℝ)) =o[atTop]
      (fun k : ℕ => (k : ℝ) ^ 2)

theorem main : H1 → H2 → type_of% @Erdos32.erdos_32 := by
  intro h1 h2
  obtain ⟨B, hBsub, hBcov, hBo⟩ := h2
  refine ⟨({0} : Set ℕ) ∪ ⋃ k : ℕ, (B k : Set ℕ), ?_, ?_⟩
  · obtain ⟨K, hK⟩ := eventually_atTop.mp hBcov
    refine eventually_atTop.mpr ⟨2 ^ K, fun n hn => ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos K) hn
    let k := Nat.log 2 n
    have hkK : K ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
    have hn_lo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
    have hn_hi : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    obtain ⟨p, hp, hcase⟩ := hK k hkK n (Finset.mem_Ico.mpr ⟨hn_lo, hn_hi⟩)
    rcases hcase with hnp | ⟨j, _, a, ha, hnp⟩
    · exact ⟨p, hp, 0, Or.inl rfl, by omega⟩
    · exact ⟨p, hp, a, Or.inr (Set.mem_iUnion.mpr ⟨j, ha⟩), hnp⟩
  · have h := h1 B hBsub hBo
    refine h.congr' (Eventually.of_forall fun N => ?_) EventuallyEq.rfl
    exact congrArg (fun s : Finset ℕ => (s.card : ℝ)) (by ext x; simp only [Finset.mem_filter])

end OMA.R_Erdos32_erdos_32_R2
