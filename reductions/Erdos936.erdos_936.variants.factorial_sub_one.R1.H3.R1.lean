import OMAReductions.R_Erdos936_erdos_936_variants_factorial_sub_one_R1
import Mathlib.NumberTheory.Primorial

-- Reduction Erdos936.erdos_936.variants.factorial_sub_one.R1.H3.R1 of step Erdos936.erdos_936.variants.factorial_sub_one.R1.H3
-- Credit: @tox5tox5

/-!
# The factorial-minus-one abc estimate from the abc conjecture

The step asks for one constant `C` with `(n!)² ≤ C (primorial n · rad (n! - 1))³` for all `n`.
For `n ≥ 2` this is the abc conjecture at `ε = 1/2` for the coprime triples `(1, n! - 1, n!)`.
For `n ≤ 1` both sides are explicit (`n! = 1`, and the radical of `0` is the empty product).

* `H1` (the hard part): the abc conjecture in its constant form. This is the statement of
  `ABC.abc.variants.lt_constant_mul`, with the radical written out as the product of the prime
  factors. It is word for word `H1` of `Erdos936.erdos_936.variants.factorial_add_one.R1.H3.R1`.
* `H2` (elementary): the radical is submultiplicative (word for word `H2` of that reduction).
* `H3` (elementary): the radical of `n!` is at most the primorial of `n` (word for word `H3` of
  that reduction).

Proof of `main`: abc at `ε = 1/2` gives `n! < K · rad ((n! - 1) · n!) ^ (3/2)`. By `H2` and `H3`,
`rad ((n! - 1) · n!) ≤ primorial n · rad (n! - 1)`. Squaring gives the bound with `C = ⌈K²⌉ + 1`,
and this `C` also covers `n ≤ 1`.
-/

namespace OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1

/-- The abc conjecture, constant form (the statement of `ABC.abc.variants.lt_constant_mul`, with
the radical written out). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)

/-- The radical is submultiplicative. -/
def H2 : Prop :=
  ∀ x y : ℕ, x ≠ 0 → y ≠ 0 →
    ∏ p ∈ (x * y).primeFactors, p ≤ (∏ p ∈ x.primeFactors, p) * ∏ p ∈ y.primeFactors, p

/-- The radical of `n!` is at most the primorial of `n`. -/
def H3 : Prop :=
  ∀ n : ℕ, ∏ p ∈ n.factorial.primeFactors, p ≤ primorial n

lemma pairwise_of_sum (A B : ℕ) (hAB : A.Coprime B) :
    ({A, B, A + B} : Set ℕ).Pairwise Nat.Coprime := by
  have h1 : A.Coprime (A + B) := Nat.coprime_self_add_right.mpr hAB
  have h2 : B.Coprime (A + B) := Nat.coprime_add_self_right.mpr hAB.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | assumption
    | exact Nat.Coprime.symm (by assumption)

theorem main : H1 → H2 → H3 → OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1.H3 := by
  intro habc hmul hfac
  obtain ⟨K, hK⟩ := habc (1 / 2) (by norm_num)
  refine ⟨⌈K ^ 2⌉₊ + 1, fun n => ?_⟩
  show n.factorial ^ 2 ≤
    (⌈K ^ 2⌉₊ + 1) * (primorial n * ∏ p ∈ (n.factorial - 1).primeFactors, p) ^ 3
  have hX : 0 < primorial n * ∏ p ∈ (n.factorial - 1).primeFactors, p := by
    refine Nat.mul_pos ?_ (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    unfold primorial
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h1 : n.factorial = 1 := by interval_cases n <;> rfl
    have hX1 := Nat.one_le_pow 3 _ hX
    rw [h1] at hX1 ⊢
    calc 1 ^ 2 = 1 * 1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul (by omega) hX1
  have hF2 : 2 ≤ n.factorial := le_trans hn (Nat.self_le_factorial n)
  have hcop : ({1, n.factorial - 1, n.factorial} : Set ℕ).Pairwise Nat.Coprime := by
    have := pairwise_of_sum 1 (n.factorial - 1) (Nat.coprime_one_left _)
    rwa [show 1 + (n.factorial - 1) = n.factorial by omega] at this
  have hCK := hK 1 (n.factorial - 1) n.factorial one_pos (by omega) (by omega) hcop (by omega)
  have hrad : ∏ p ∈ (1 * (n.factorial - 1) * n.factorial).primeFactors, p ≤
      primorial n * ∏ p ∈ (n.factorial - 1).primeFactors, p := by
    rw [one_mul]
    calc _ ≤ (∏ p ∈ (n.factorial - 1).primeFactors, p) * ∏ p ∈ n.factorial.primeFactors, p :=
          hmul _ _ (by omega) (by omega)
      _ ≤ (∏ p ∈ (n.factorial - 1).primeFactors, p) * primorial n :=
          Nat.mul_le_mul_left _ (hfac n)
      _ = _ := Nat.mul_comm _ _
  set r : ℝ := ((∏ p ∈ (1 * (n.factorial - 1) * n.factorial).primeFactors, p : ℕ) : ℝ) with hr
  set P : ℕ := primorial n with hP
  set R : ℕ := ∏ p ∈ (n.factorial - 1).primeFactors, p with hR
  set F : ℕ := n.factorial with hF
  have hr0 : 0 ≤ r := by positivity
  have hF0 : (0 : ℝ) < F := by exact_mod_cast (by omega : 0 < F)
  have hrPR : r ≤ (P : ℝ) * R := by rw [hr]; exact_mod_cast hrad
  have hrp : (r ^ (1 + 1 / 2 : ℝ)) ^ 2 = r ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0, ← Real.rpow_natCast]
    norm_num
  have hF2' : (F : ℝ) ^ 2 < K ^ 2 * r ^ 3 := by
    have := pow_lt_pow_left₀ hCK hF0.le (by norm_num : (2 : ℕ) ≠ 0)
    rwa [mul_pow, hrp] at this
  have hK2 : K ^ 2 ≤ ((⌈K ^ 2⌉₊ : ℕ) : ℝ) + 1 := by linarith [Nat.le_ceil (K ^ 2)]
  have hlt : ((F ^ 2 : ℕ) : ℝ) < (((⌈K ^ 2⌉₊ + 1) * (P * R) ^ 3 : ℕ) : ℝ) := by
    push_cast
    calc (F : ℝ) ^ 2 < K ^ 2 * r ^ 3 := hF2'
      _ ≤ K ^ 2 * ((P : ℝ) * R) ^ 3 := by gcongr
      _ ≤ (((⌈K ^ 2⌉₊ : ℕ) : ℝ) + 1) * ((P : ℝ) * R) ^ 3 :=
          mul_le_mul_of_nonneg_right hK2 (by positivity)
  exact_mod_cast hlt.le

end OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1
