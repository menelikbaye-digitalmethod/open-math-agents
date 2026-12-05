import FormalConjectures.ErdosProblems.«17»

-- Reduction Erdos17.erdos_17.R3 of Erdős Problem 17.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos17_erdos_17_R3

/-- A short-variable variant of Zhi-Wei Sun’s Conjecture 1.4 (arXiv:0803.3737) on
the prime-plus-twice-triangular
representation. This covers the odd deficits near a prime endpoint. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ m ≥ M, ∀ t : ℕ, 3 ≤ t → t ≤ m ^ 6 → Odd t →
    ∃ j r : ℕ, j ≤ m ∧ r.Prime ∧ t = j * (j + 1) + r

/-- Quantitative prime tuples: a bounded admissible family has a
simultaneous backward prime translate in the given height window. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ m ≥ M, ∀ A : Fin (m + 1) → ℕ,
    (∀ j, A j ≤ m * (m + 1)) →
    (∀ q : ℕ, q.Prime → ∃ c : ZMod q, ∀ j, (A j : ZMod q) ≠ c) →
    ∃ p : ℕ, m ^ 6 < p ∧ p ≤ 2 ^ (m ^ 2) ∧ ∀ j, (p - A j).Prime

/-- In the bulk, an even difference has a witness with a smaller
prime bounded by a cubic logarithm of the scale. -/
def H3 : Prop :=
  ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ, Even n → n ≤ 2 ^ (m ^ 2) →
    ∃ r : ℕ, r.Prime ∧ (n + r).Prime ∧ r ≤ m ^ 6

theorem pronic_admissible (q : ℕ) (hq : q.Prime) :
    ∃ c : ZMod q, ∀ k : ℕ, ((k * (k + 1) : ℕ) : ZMod q) ≠ c := by
  let : Fact q.Prime := ⟨hq⟩
  let f (x : ZMod q) := x * (x + 1)
  have hni : ¬ Function.Injective f := by
    intro hi
    have heq : f (-1) = f 0 := by simp [f]
    have hz := hi heq
    simp at hz
  have hns : ¬ Function.Surjective f := fun hs => hni (Finite.injective_iff_surjective.mpr hs)
  obtain ⟨c, hc⟩ := not_forall.mp hns
  refine ⟨c, fun k hk => hc ⟨k, ?_⟩⟩
  simpa [f] using hk

theorem main : H1 → H2 → H3 → type_of% @Erdos17.erdos_17 := by
  rintro ⟨K, hcover⟩ ⟨L, htuple⟩ ⟨B, hbulk⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  let m := max (max K L) (max B (N + 3))
  have hmK : K ≤ m := by dsimp [m]; omega
  have hmL : L ≤ m := by dsimp [m]; omega
  have hmB : B ≤ m := by dsimp [m]; omega
  have hmN : N + 3 ≤ m := by dsimp [m]; omega
  let A (j : Fin (m + 1)) := j.val * (j.val + 1)
  obtain ⟨p, hlo, hhi, hprimes⟩ := htuple m hmL A (by
    intro j
    have hj : j.val ≤ m := by omega
    exact Nat.mul_le_mul hj (by omega)) (by
    intro q hq
    obtain ⟨c, hc⟩ := pronic_admissible q hq
    exact ⟨c, fun j => hc j.val⟩)
  have hpow : m ≤ m ^ 6 := Nat.le_self_pow (by decide) m
  have hp : p.Prime := by simpa [A] using hprimes ⟨0, by omega⟩
  refine ⟨p, ⟨hp, ?_⟩, by omega⟩
  intro n hn hnle
  by_cases hfar : m ^ 6 ≤ p - n
  · obtain ⟨r, hr, hnr, hsmall⟩ := hbulk m hmB n hn (by omega)
    exact ⟨n + r, r, hnr, hr, by omega, by omega, by omega⟩
  · obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hn
    have hodd : Odd (p - n) := ⟨a - b, by omega⟩
    obtain ⟨j, r, hj, hr, heq⟩ := hcover m hmK (p - n) (by omega) (by omega) hodd
    have hprime := hprimes ⟨j, by omega⟩
    change (p - j * (j + 1)).Prime at hprime
    exact ⟨p - j * (j + 1), r, hprime, hr, by omega, by omega, by omega⟩

end OMA.R_Erdos17_erdos_17_R3
