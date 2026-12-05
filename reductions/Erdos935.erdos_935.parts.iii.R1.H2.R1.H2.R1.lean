import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R1

-- Reduction Erdos935.erdos_935.parts.iii.R1.H2.R1.H2.R1 of step Erdos935.erdos_935.parts.iii.R1.H2.R1.H2
-- Credit: @tox5tox5

/-!
# The powerful part of `n(n+1)(n+2)` is `o(n³)`, from the abc conjecture

Write `m = n(n+1)(n+2)`, `Q = Q₂(m)` (`Erdos367.B 2 m`) and `R = rad m`. Splitting `m` into its
squarefree part `s` and `Q` gives `R = s · rad Q` and `rad Q ² ≤ Q`, so `Q · R² ≤ m²` (`H2`).

Apply abc at `ε = 1/4` to the coprime triple `1 + n(n+2) = (n+1)²`, whose radical is `R`:
`(n+1)² < K R^(5/4)`, so `(n+1)¹⁶ < K⁸ R¹⁰`. If `k Q > n³` then `n³ R² < k m²`, so
`n¹⁵ R¹⁰ < k⁵ m¹⁰ ≤ k⁵ (n+1)³⁰`. Together `n¹⁵ < K⁸ k⁵ (n+1)¹⁴ ≤ 2¹⁴ K⁸ k⁵ n¹⁴`, false once
`n > 2¹⁴ K⁸ k⁵`.

* `H1` (the hard part): the abc conjecture in its constant form. This is the statement of
  `ABC.abc.variants.lt_constant_mul`, with the radical written out as the product of the prime
  factors.
* `H2` (elementary): `Q₂(m) · rad(m)² ≤ m²`.

With `R1.H1` of `Erdos935.erdos_935.parts.iii.R1` and `R1.H1` of its `H2.R1`, this makes all of
Erdős 935 (iii) follow from abc.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R1

/-- The abc conjecture, constant form (the statement of `ABC.abc.variants.lt_constant_mul`, with
the radical written out). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)

/-- The powerful part times the square of the radical is at most the square. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → Erdos367.B 2 m * (∏ p ∈ m.primeFactors, p) ^ 2 ≤ m ^ 2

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

lemma primeFactors_triple (n : ℕ) (hn : 1 ≤ n) :
    (1 * (n * (n + 2)) * (n + 1) ^ 2).primeFactors = (n * (n + 1) * (n + 2)).primeFactors := by
  have h0 : n ≠ 0 := by omega
  have h1 : n + 1 ≠ 0 := by omega
  have h2 : n + 2 ≠ 0 := by omega
  rw [one_mul, Nat.primeFactors_mul (mul_ne_zero h0 h2) (pow_ne_zero 2 h1),
    Nat.primeFactors_pow _ two_ne_zero, Nat.primeFactors_mul h0 h2,
    Nat.primeFactors_mul (mul_ne_zero h0 h1) h2, Nat.primeFactors_mul h0 h1,
    Finset.union_right_comm]

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1.H2 := by
  intro habc hB k hk
  obtain ⟨K, hK⟩ := habc (1 / 4) (by norm_num)
  refine ⟨⌈2 ^ 14 * K ^ 8 * (k : ℝ) ^ 5⌉₊ + 1, fun n hn => ?_⟩
  by_contra hcon
  push Not at hcon
  have hn1 : 1 ≤ n := by omega
  have hcop : ({1, n * (n + 2), (n + 1) ^ 2} : Set ℕ).Pairwise Nat.Coprime := by
    have h := pairwise_of_sum 1 (n * (n + 2)) (Nat.coprime_one_left _)
    have e : 1 + n * (n + 2) = (n + 1) ^ 2 := by ring
    rwa [e] at h
  have habc' := hK 1 (n * (n + 2)) ((n + 1) ^ 2) one_pos (by positivity) (by positivity) hcop
    (by ring)
  rw [primeFactors_triple n hn1] at habc'
  set m := n * (n + 1) * (n + 2) with hm
  set R := ∏ p ∈ m.primeFactors, p with hR
  have hm0 : 0 < m := by positivity
  have hQR : Erdos367.B 2 m * R ^ 2 ≤ m ^ 2 := hB m hm0
  have hR0 : 0 < R := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have h1 : n ^ 3 * R ^ 2 < k * m ^ 2 := by
    calc n ^ 3 * R ^ 2 < k * Erdos367.B 2 m * R ^ 2 :=
          Nat.mul_lt_mul_of_pos_right hcon (by positivity)
      _ = k * (Erdos367.B 2 m * R ^ 2) := by ring
      _ ≤ k * m ^ 2 := Nat.mul_le_mul_left k hQR
  have h2 : n ^ 15 * R ^ 10 < k ^ 5 * m ^ 10 := by
    have := Nat.pow_lt_pow_left h1 (by norm_num : (5 : ℕ) ≠ 0)
    calc n ^ 15 * R ^ 10 = (n ^ 3 * R ^ 2) ^ 5 := by ring
      _ < (k * m ^ 2) ^ 5 := this
      _ = k ^ 5 * m ^ 10 := by ring
  set r : ℝ := (R : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) < (((n + 1) ^ 2 : ℕ) : ℝ) := by positivity
  have e8 : (r ^ (1 + 1 / 4 : ℝ)) ^ 8 = r ^ 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0, ← Real.rpow_natCast]
    norm_num
  have h3 : (((n + 1) ^ 2 : ℕ) : ℝ) ^ 8 < K ^ 8 * r ^ 10 := by
    have := pow_lt_pow_left₀ habc' hc0.le (by norm_num : (8 : ℕ) ≠ 0)
    rwa [mul_pow, e8] at this
  have hK8 : 0 ≤ K ^ 8 := by positivity
  have h2r : (n : ℝ) ^ 15 * r ^ 10 < (k : ℝ) ^ 5 * (m : ℝ) ^ 10 := by
    rw [hr]
    exact_mod_cast h2
  have hmle : (m : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by
    have : m ≤ (n + 1) ^ 3 := by rw [hm]; nlinarith
    exact_mod_cast this
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn15 : (0 : ℝ) < (n : ℝ) ^ 15 := pow_pos (by linarith) 15
  have hn14 : (0 : ℝ) < (n : ℝ) ^ 14 := pow_pos (by linarith) 14
  have hk5 : (0 : ℝ) ≤ (k : ℝ) ^ 5 := by positivity
  have key : (n : ℝ) ^ 15 * ((n : ℝ) + 1) ^ 16 < K ^ 8 * (k : ℝ) ^ 5 * ((n : ℝ) + 1) ^ 30 := by
    have hc8 : (((n + 1) ^ 2 : ℕ) : ℝ) ^ 8 = ((n : ℝ) + 1) ^ 16 := by push_cast; ring
    calc (n : ℝ) ^ 15 * ((n : ℝ) + 1) ^ 16 = (n : ℝ) ^ 15 * (((n + 1) ^ 2 : ℕ) : ℝ) ^ 8 := by
          rw [hc8]
      _ < (n : ℝ) ^ 15 * (K ^ 8 * r ^ 10) := mul_lt_mul_of_pos_left h3 hn15
      _ = K ^ 8 * ((n : ℝ) ^ 15 * r ^ 10) := by ring
      _ ≤ K ^ 8 * ((k : ℝ) ^ 5 * (m : ℝ) ^ 10) := mul_le_mul_of_nonneg_left h2r.le hK8
      _ ≤ K ^ 8 * ((k : ℝ) ^ 5 * (((n : ℝ) + 1) ^ 3) ^ 10) := by gcongr
      _ = K ^ 8 * (k : ℝ) ^ 5 * ((n : ℝ) + 1) ^ 30 := by ring
  have key2 : (n : ℝ) ^ 15 < K ^ 8 * (k : ℝ) ^ 5 * ((n : ℝ) + 1) ^ 14 := by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 16 := by positivity
    have : (n : ℝ) ^ 15 * ((n : ℝ) + 1) ^ 16 <
        (K ^ 8 * (k : ℝ) ^ 5 * ((n : ℝ) + 1) ^ 14) * ((n : ℝ) + 1) ^ 16 := by
      calc (n : ℝ) ^ 15 * ((n : ℝ) + 1) ^ 16 < K ^ 8 * (k : ℝ) ^ 5 * ((n : ℝ) + 1) ^ 30 := key
        _ = (K ^ 8 * (k : ℝ) ^ 5 * ((n : ℝ) + 1) ^ 14) * ((n : ℝ) + 1) ^ 16 := by ring
    exact lt_of_mul_lt_mul_right this hpos.le
  have hle2 : ((n : ℝ) + 1) ^ 14 ≤ 2 ^ 14 * (n : ℝ) ^ 14 := by
    calc ((n : ℝ) + 1) ^ 14 ≤ (2 * (n : ℝ)) ^ 14 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 14
      _ = 2 ^ 14 * (n : ℝ) ^ 14 := by ring
  have key3 : (n : ℝ) < 2 ^ 14 * K ^ 8 * (k : ℝ) ^ 5 := by
    have : (n : ℝ) * (n : ℝ) ^ 14 < (2 ^ 14 * K ^ 8 * (k : ℝ) ^ 5) * (n : ℝ) ^ 14 := by
      calc (n : ℝ) * (n : ℝ) ^ 14 = (n : ℝ) ^ 15 := by ring
        _ < K ^ 8 * (k : ℝ) ^ 5 * ((n : ℝ) + 1) ^ 14 := key2
        _ ≤ K ^ 8 * (k : ℝ) ^ 5 * (2 ^ 14 * (n : ℝ) ^ 14) :=
            mul_le_mul_of_nonneg_left hle2 (mul_nonneg hK8 hk5)
        _ = (2 ^ 14 * K ^ 8 * (k : ℝ) ^ 5) * (n : ℝ) ^ 14 := by ring
    exact lt_of_mul_lt_mul_right this hn14.le
  have hceil : 2 ^ 14 * K ^ 8 * (k : ℝ) ^ 5 ≤ (⌈2 ^ 14 * K ^ 8 * (k : ℝ) ^ 5⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hn' : ((⌈2 ^ 14 * K ^ 8 * (k : ℝ) ^ 5⌉₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hn
  linarith

end OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R1
