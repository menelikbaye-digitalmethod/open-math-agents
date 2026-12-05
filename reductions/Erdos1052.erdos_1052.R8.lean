import FormalConjectures.ErdosProblems.«1052»

/-!
# Erdős 1052: Subbarao–Warren (1966) `v_2(n) ≤ 3` classification (`R8`)

Subbarao and Warren (1966) proved that the only unitary perfect numbers with `v_2(n) ≤ 3` are
`6`, `60`, and `90` (in particular, there are no unitary perfect numbers with `v_2(n) = 3`,
even with four odd prime factors, because `2^3 + 1 = 9 ∣ n` and `∑ v_2(1 + q) = 4` force all
four odd prime powers to be `≡ 1 (mod 4)`, giving `(10/9)(6/5)(14/13)(18/17) < 16/9`).

We split `Erdos1052.erdos_1052` into:
1. `H1`: Every unitary perfect number `n` with `padicValNat 2 n ≤ 3` is `6`, `60`, or `90`.
2. `H2`: Only finitely many unitary perfect numbers have `4 ≤ padicValNat 2 n`.

Since `H2` is the restriction of `Erdos1052.erdos_1052` to `16 ∣ n`, it is strictly implied by
the conjecture and isolates the high-2-adic regime where Bang's theorem on `2^a + 1` applies.
-/

namespace OMA.R_Erdos1052_erdos_1052_R8

/-- Subbarao–Warren (1966): every unitary perfect number with `padicValNat 2 n ≤ 3` is `6`, `60`,
or `90`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n ≤ 3 →
    n = 6 ∨ n = 60 ∨ n = 90

/-- Core: only finitely many unitary perfect numbers have `4 ≤ padicValNat 2 n`. -/
def H2 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 4 ≤ padicValNat 2 n}.Finite

theorem main : H1 → H2 → type_of% @Erdos1052.erdos_1052 := by
  intro h1 h2
  have hfin : ({6, 60, 90} : Set ℕ).Finite :=
    (Set.finite_singleton 90).insert 60 |>.insert 6
  refine (hfin.union h2).subset ?_
  intro n hn
  by_cases hle : padicValNat 2 n ≤ 3
  · left
    rcases h1 n hn hle with rfl | rfl | rfl <;> simp
  · right
    exact ⟨hn, by omega⟩

end OMA.R_Erdos1052_erdos_1052_R8
