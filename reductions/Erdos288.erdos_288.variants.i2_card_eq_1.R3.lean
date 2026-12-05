import FormalConjectures.ErdosProblems.«288»

/-!
An interval solution with right endpoint b has singleton denominator d dividing
L = lcm(1,...,b). For large b, two primes above 3b/4 force d to grow, hence the
left endpoint is at most b/2. Every prime in (b/3,b] then divides d: multiplying
the interval sum by p leaves one of 1, 1/2, 3/2 modulo p. Let U be their product.
For P the product from (b/2,b], terms before the left endpoint vanish modulo P
after clearing denominators. This fixes v = L/d modulo P in terms of b alone.
The prime number theorem gives L/U < P eventually. The one possible residue
must therefore be a positive divisor of L no larger than L/U.

The remaining endpoint question uses a single explicit residue for each b.
The earlier denominator criterion is due to dk8827, and the earlier use of
forced upper primes to perturbedmuffin. See the [problem](https://www.erdosproblems.com/288).
-/

namespace OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3

/-- Smallness and a residue class for the complementary divisor. -/
def H1 : Prop :=
  ∃ B : ℕ+, ∀ a b d n : ℕ+, a ≤ b →
    (∑ j ∈ Set.Icc a b, (j⁻¹ : ℚ)) + (d⁻¹ : ℚ) = n →
    let L := (Finset.Icc 1 (b : ℕ)).lcm id
    let P := ∏ p ∈ (Finset.Ioc ((b : ℕ) / 2) (b : ℕ)).filter Nat.Prime, p
    let U := ∏ p ∈ (Finset.Ioc ((b : ℕ) / 3) (b : ℕ)).filter Nat.Prime, p
    let A := ∑ j ∈ Finset.Icc 1 (b : ℕ), L / j
    ∃ v : ℕ, 0 < v ∧ L = v * (d : ℕ) ∧
      (B ≤ b → v < P ∧ U * v ≤ L ∧ Nat.ModEq P v ((P - 1) * A))

/-- Bound the endpoints whose explicit residue is a sufficiently small divisor. -/
def H2 : Prop :=
  ∃ K : ℕ+, ∀ b : ℕ+,
    let L := (Finset.Icc 1 (b : ℕ)).lcm id
    let P := ∏ p ∈ (Finset.Ioc ((b : ℕ) / 2) (b : ℕ)).filter Nat.Prime, p
    let U := ∏ p ∈ (Finset.Ioc ((b : ℕ) / 3) (b : ℕ)).filter Nat.Prime, p
    let A := ∑ j ∈ Finset.Icc 1 (b : ℕ), L / j
    let s := ((P - 1) * A) % P
    0 < s → s ∣ L → U * s ≤ L → b ≤ K

section Proof

theorem main : H1 → H2 → type_of% @Erdos288.erdos_288.variants.i2_card_eq_1 := by
  classical
  rintro ⟨B, hB⟩ ⟨K, hK⟩
  let lcmTo (b : ℕ+) := (Finset.Icc 1 (b : ℕ)).lcm id
  let cap (b : ℕ+) : ℕ+ := ⟨lcmTo b + 1, Nat.zero_lt_succ _⟩
  refine ((Set.finite_Icc (⊥ : ℕ+) (max B K)).biUnion fun b _ =>
    ((Set.finite_Icc (⊥ : ℕ+) b).prod (Set.finite_Icc (⊥ : ℕ+) b)).prod
      (Set.finite_Icc (⊥ : ℕ+) (cap b))).subset ?_
  rintro ⟨⟨a, b⟩, d⟩ ⟨hab, n, hn⟩
  let P := ∏ p ∈ (Finset.Ioc ((b : ℕ) / 2) (b : ℕ)).filter Nat.Prime, p
  let U := ∏ p ∈ (Finset.Ioc ((b : ℕ) / 3) (b : ℕ)).filter Nat.Prime, p
  let A := ∑ j ∈ Finset.Icc 1 (b : ℕ), lcmTo b / j
  obtain ⟨v, hv, hL, hlarge⟩ := hB a b d n hab hn
  change lcmTo b = v * (d : ℕ) at hL
  change B ≤ b → v < P ∧ U * v ≤ lcmTo b ∧ Nat.ModEq P v ((P - 1) * A) at hlarge
  have hb : b ≤ max B K := by
    by_cases h : B ≤ b
    · obtain ⟨hsmall, hUv, hmod⟩ := hlarge h
      have hs : v = ((P - 1) * A) % P :=
        (Nat.mod_eq_of_lt hsmall).symm.trans hmod
      have bound := hK b
      change 0 < ((P - 1) * A) % P → ((P - 1) * A) % P ∣ lcmTo b →
        U * (((P - 1) * A) % P) ≤ lcmTo b → b ≤ K at bound
      rw [← hs] at bound
      exact le_trans (bound hv ⟨(d : ℕ), hL⟩ hUv) (le_max_right _ _)
    · exact le_trans (le_of_lt (lt_of_not_ge h)) (le_max_left _ _)
  have hd : d ≤ cap b := by
    change (d : ℕ) ≤ lcmTo b + 1
    rw [hL]
    exact (Nat.le_mul_of_pos_left _ hv).trans (Nat.le_succ _)
  exact Set.mem_iUnion₂.mpr ⟨b, ⟨bot_le, hb⟩,
    ⟨⟨⟨bot_le, hab⟩, ⟨bot_le, le_rfl⟩⟩, ⟨bot_le, hd⟩⟩⟩

end Proof

end OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3
