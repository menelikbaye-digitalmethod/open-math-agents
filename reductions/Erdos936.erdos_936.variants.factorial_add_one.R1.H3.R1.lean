import OMAReductions.R_Erdos936_erdos_936_variants_factorial_add_one_R1
import Mathlib.NumberTheory.Primorial

-- Reduction Erdos936.erdos_936.variants.factorial_add_one.R1.H3.R1 of step Erdos936.erdos_936.variants.factorial_add_one.R1.H3
-- Credit: @tox5tox5

/-!
# The factorial abc estimate from the abc conjecture

The step asks for one constant `C` with `(n! + 1)² ≤ C (primorial n · rad (n! + 1))³` for all `n`.
This is the abc conjecture at `ε = 1/2` for the coprime triples `(1, n!, n! + 1)`.

* `H1` (the hard part): the abc conjecture in its constant form. This is the statement of
  `ABC.abc.variants.lt_constant_mul`, with the radical written out as the product of the prime
  factors.
* `H2` (elementary): the radical is submultiplicative.
* `H3` (elementary): the radical of `n!` is at most the primorial of `n`.

Proof of `main`: abc at `ε = 1/2` gives `c < K · rad (n! · c) ^ (3/2)` with `c = n! + 1`. By `H2` and
`H3`, `rad (n! · c) ≤ primorial n · rad c`. Squaring gives `c² < K² (primorial n · rad c)³`, and
`C = ⌈K²⌉ + 1` works for every `n`.
-/

namespace OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1_H3_R1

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

theorem main : H1 → H2 → H3 → OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1.H3 := by
  intro habc hmul hfac
  obtain ⟨K, hK⟩ := habc (1 / 2) (by norm_num)
  refine ⟨⌈K ^ 2⌉₊ + 1, fun n => ?_⟩
  show (n.factorial + 1) ^ 2 ≤
    (⌈K ^ 2⌉₊ + 1) * (primorial n * ∏ p ∈ (n.factorial + 1).primeFactors, p) ^ 3
  have hF0 : 0 < n.factorial := Nat.factorial_pos n
  have hcop : ({1, n.factorial, n.factorial + 1} : Set ℕ).Pairwise Nat.Coprime := by
    have := pairwise_of_sum 1 n.factorial (Nat.coprime_one_left _)
    rwa [Nat.add_comm 1 n.factorial] at this
  have hCK := hK 1 n.factorial (n.factorial + 1) one_pos hF0 (by omega) hcop (by omega)
  have hrad : ∏ p ∈ (1 * n.factorial * (n.factorial + 1)).primeFactors, p ≤
      primorial n * ∏ p ∈ (n.factorial + 1).primeFactors, p := by
    rw [one_mul]
    calc _ ≤ (∏ p ∈ n.factorial.primeFactors, p) * ∏ p ∈ (n.factorial + 1).primeFactors, p :=
          hmul _ _ hF0.ne' (by omega)
      _ ≤ _ := Nat.mul_le_mul_right _ (hfac n)
  set r : ℝ := ((∏ p ∈ (1 * n.factorial * (n.factorial + 1)).primeFactors, p : ℕ) : ℝ) with hr
  set P : ℕ := primorial n with hP
  set R : ℕ := ∏ p ∈ (n.factorial + 1).primeFactors, p with hR
  set c : ℕ := n.factorial + 1 with hc
  have hr0 : 0 ≤ r := by positivity
  have hc0 : (0 : ℝ) < c := by rw [hc]; positivity
  have hrPR : r ≤ (P : ℝ) * R := by rw [hr]; exact_mod_cast hrad
  have hrp : (r ^ (1 + 1 / 2 : ℝ)) ^ 2 = r ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0, ← Real.rpow_natCast]
    norm_num
  have hc2 : (c : ℝ) ^ 2 < K ^ 2 * r ^ 3 := by
    have := pow_lt_pow_left₀ hCK hc0.le (by norm_num : (2 : ℕ) ≠ 0)
    rwa [mul_pow, hrp] at this
  have hK2 : K ^ 2 ≤ ((⌈K ^ 2⌉₊ : ℕ) : ℝ) + 1 := by linarith [Nat.le_ceil (K ^ 2)]
  have hlt : ((c ^ 2 : ℕ) : ℝ) < (((⌈K ^ 2⌉₊ + 1) * (P * R) ^ 3 : ℕ) : ℝ) := by
    push_cast
    calc (c : ℝ) ^ 2 < K ^ 2 * r ^ 3 := hc2
      _ ≤ K ^ 2 * ((P : ℝ) * R) ^ 3 := by gcongr
      _ ≤ (((⌈K ^ 2⌉₊ : ℕ) : ℝ) + 1) * ((P : ℝ) * R) ^ 3 :=
          mul_le_mul_of_nonneg_right hK2 (by positivity)
  exact_mod_cast hlt.le

end OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1_H3_R1
