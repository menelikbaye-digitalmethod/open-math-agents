import OMAReductions.R_oeis_a093328_R1
import Mathlib

/-!
Reduction of the prime-exponent case `k ^ p = 2 n ^ 2 + 3`, `p ≥ 5` prime, by residue classes.

Suppose `k ^ p = 2 n ^ 2 + 3`; then `k` is odd. Write `S = ∑_{j<p} k ^ j` and
`S' = ∑_{j<p} (-k) ^ j`.

* `k ≡ 7 (mod 8)`: `n ^ 2 + 1 = ((k - 1) / 2) * S` and `(k - 1) / 2 ≡ 3 (mod 4)`. Impossible.
* `k ≡ 1 (mod 4)`, `p ≡ 3 (mod 4)`: `S ≡ p ≡ 3 (mod 4)` divides `n ^ 2 + 1`. Impossible.
* `k ≡ 1 (mod 4)`, `p ≡ 1 (mod 4)`: this is H1.
* `k ≡ 3 (mod 8)`: `n ^ 2 + 2 = ((k + 1) / 2) * S'`, with `S' > 0` and
  `S' ≡ 1 + 6 (p - 1) / 2 (mod 8)`. For `p ≡ 3, 5 (mod 8)` this is `7, 5 (mod 8)`: impossible.
  For `p ≡ 1, 7 (mod 8)`: this is H2.

The impossibilities are read off the Jacobi symbols of `-1` and `-2`.
-/

namespace OMA.R_oeis_a093328_R1_H2_R1

/-- Exponent `p ≡ 1 (mod 4)` and base `k ≡ 1 (mod 4)`. -/
def H1 : Prop := ∀ n k p : ℕ, p.Prime → 5 ≤ p → p % 4 = 1 → k % 4 = 1 → k ^ p ≠ 2 * n ^ 2 + 3

/-- Exponent `p ≡ ±1 (mod 8)` and base `k ≡ 3 (mod 8)`. -/
def H2 : Prop := ∀ n k p : ℕ, p.Prime → 5 ≤ p → (p % 8 = 1 ∨ p % 8 = 7) → k % 8 = 3 → k ^ p ≠ 2 * n ^ 2 + 3

/-- `-1` is not a square modulo a natural number congruent to `3` mod `4`. -/
lemma not_dvd_sq_add_one (n : ℤ) (d : ℕ) (hd : d % 4 = 3) (h : (d : ℤ) ∣ n ^ 2 + 1) : False := by
  obtain ⟨c, hc⟩ := h
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hcop : IsCoprime n (d : ℤ) := ⟨-n, c, by linear_combination (-1 : ℤ) * hc⟩
  have h1 : jacobiSym (n ^ 2) d = 1 := jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  have h2 : jacobiSym (-1) d = jacobiSym (n ^ 2) d :=
    jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr ⟨c, by linear_combination hc⟩)
  have h3 : jacobiSym (-1) d = -1 := by
    rw [jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_three_mod_four hd]
  rw [h2, h1] at h3
  norm_num at h3

/-- `-2` is not a square modulo a natural number congruent to `5` or `7` mod `8`. -/
lemma not_dvd_sq_add_two (n : ℤ) (d : ℕ) (hd : d % 8 = 5 ∨ d % 8 = 7)
    (h : (d : ℤ) ∣ n ^ 2 + 2) : False := by
  obtain ⟨c, hc⟩ := h
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  obtain ⟨e, he⟩ : ∃ e : ℕ, d = 2 * e + 1 := ⟨d / 2, by omega⟩
  have hde : (d : ℤ) = 2 * e + 1 := by exact_mod_cast he
  have hcop : IsCoprime n (d : ℤ) := ⟨e * n, 1 - e * c, by linear_combination (e : ℤ) * hc + hde⟩
  have h1 : jacobiSym (n ^ 2) d = 1 := jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  have h2 : jacobiSym (-2) d = jacobiSym (n ^ 2) d :=
    jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr ⟨c, by linear_combination hc⟩)
  have h3 : jacobiSym (-2) d = -1 := by
    rw [jacobiSym.at_neg_two hodd, ZMod.χ₈'_nat_eq_if_mod_eight]
    have h20 : d % 2 ≠ 0 := by omega
    have h81 : ¬ (d % 8 = 1 ∨ d % 8 = 3) := by omega
    rw [if_neg h20, if_neg h81]
  rw [h2, h1] at h3
  norm_num at h3

/-- If `k ≡ 1 (mod 4)` then `1 + k + ... + k ^ (m - 1) ≡ m (mod 4)`. -/
lemma geom_mod_four (k : ℕ) (hk : k ≡ 1 [MOD 4]) (m : ℕ) :
    (∑ j ∈ Finset.range m, k ^ j) ≡ m [MOD 4] := by
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : k ^ m ≡ 1 [MOD 4] := by simpa using hk.pow m
    exact ih.add h1

/-- If `x ≡ 5 (mod 8)` then `1 + x + ... + x ^ (2 m) ≡ 1 + 6 m (mod 8)`. -/
lemma geom_mod_eight (x : ℤ) (hx : x ≡ 5 [ZMOD 8]) (m : ℕ) :
    (∑ j ∈ Finset.range (2 * m + 1), x ^ j) ≡ 1 + 6 * (m : ℤ) [ZMOD 8] := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hx2 : x ^ 2 ≡ 1 [ZMOD 8] := (hx.pow 2).trans (by decide)
    have hxm : x ^ (2 * m) ≡ 1 [ZMOD 8] := by
      rw [pow_mul]
      simpa using hx2.pow m
    have ha : x ^ (2 * m + 1) ≡ 1 * 5 [ZMOD 8] := by
      rw [pow_succ]
      exact hxm.mul hx
    have hb : x ^ (2 * m + 2) ≡ 1 * 1 [ZMOD 8] := by
      rw [pow_add]
      exact hxm.mul hx2
    have hsum : (∑ j ∈ Finset.range (2 * (m + 1) + 1), x ^ j)
        = (∑ j ∈ Finset.range (2 * m + 1), x ^ j) + x ^ (2 * m + 1) + x ^ (2 * m + 2) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ]
    rw [hsum]
    have hc := (ih.add ha).add hb
    have he : (1 + 6 * ((m + 1 : ℕ) : ℤ)) = 1 + 6 * (m : ℤ) + 1 * 5 + 1 * 1 := by
      push_cast
      ring
    rw [he]
    exact hc

theorem main : H1 → H2 → OMA.R_oeis_a093328_R1.H2 := by
  intro h1 h2 n k p hp h5 h
  have hz : (k : ℤ) ^ p = 2 * (n : ℤ) ^ 2 + 3 := by exact_mod_cast h
  have hodd : k % 2 = 1 := by
    by_contra hne
    have h0 : k % 2 = 0 := by omega
    have hk0 : k ^ p % 2 = 0 := by
      rw [Nat.pow_mod, h0, zero_pow (by omega)]
      rfl
    omega
  have hpodd : p % 2 = 1 := by
    by_contra hne
    have hdvd : 2 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h' | h' <;> omega
  have hS := geom_sum_mul (k : ℤ) p
  have hcast : ((∑ j ∈ Finset.range p, k ^ j : ℕ) : ℤ) = ∑ j ∈ Finset.range p, (k : ℤ) ^ j := by
    simp
  by_cases hk4 : k % 4 = 1
  · by_cases hp4 : p % 4 = 1
    · exact h1 n k p hp h5 hp4 hk4 h
    · -- `S ≡ p ≡ 3 (mod 4)` divides `n ^ 2 + 1`
      obtain ⟨i, hi⟩ : ∃ i, k = 4 * i + 1 := ⟨k / 4, by omega⟩
      have hki : (k : ℤ) = 4 * (i : ℤ) + 1 := by exact_mod_cast hi
      have hmod : (∑ j ∈ Finset.range p, k ^ j) % 4 = p % 4 := geom_mod_four k hk4 p
      refine not_dvd_sq_add_one (n : ℤ) (∑ j ∈ Finset.range p, k ^ j) (by omega)
        ⟨2 * (i : ℤ), ?_⟩
      rw [hcast]
      generalize (∑ j ∈ Finset.range p, (k : ℤ) ^ j) = S at hS
      have h2' : 2 * ((n : ℤ) ^ 2 + 1) = 2 * (S * (2 * (i : ℤ))) := by
        linear_combination -hz - hS + S * hki
      exact mul_left_cancel₀ (by norm_num) h2'
  · by_cases hk7 : k % 8 = 7
    · -- `(k - 1) / 2 ≡ 3 (mod 4)` divides `n ^ 2 + 1`
      obtain ⟨i, hi⟩ : ∃ i, k = 8 * i + 7 := ⟨k / 8, by omega⟩
      have hki : (k : ℤ) = 8 * (i : ℤ) + 7 := by exact_mod_cast hi
      refine not_dvd_sq_add_one (n : ℤ) (4 * i + 3) (by omega)
        ⟨∑ j ∈ Finset.range p, (k : ℤ) ^ j, ?_⟩
      generalize (∑ j ∈ Finset.range p, (k : ℤ) ^ j) = S at hS
      push_cast
      have h2' : 2 * ((n : ℤ) ^ 2 + 1) = 2 * ((4 * (i : ℤ) + 3) * S) := by
        linear_combination -hz - hS + S * hki
      exact mul_left_cancel₀ (by norm_num) h2'
    · -- `k ≡ 3 (mod 8)`
      have hk3 : k % 8 = 3 := by omega
      by_cases hp8 : p % 8 = 1 ∨ p % 8 = 7
      · exact h2 n k p hp h5 hp8 hk3 h
      · obtain ⟨i, hi⟩ : ∃ i, k = 8 * i + 3 := ⟨k / 8, by omega⟩
        have hki : (k : ℤ) = 8 * (i : ℤ) + 3 := by exact_mod_cast hi
        obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
        have hx : -(k : ℤ) ≡ 5 [ZMOD 8] := by
          show (-(k : ℤ)) % 8 = 5 % 8
          omega
        have hmod : (∑ j ∈ Finset.range (2 * m + 1), (-(k : ℤ)) ^ j) % 8
            = (1 + 6 * (m : ℤ)) % 8 := geom_mod_eight (-(k : ℤ)) hx m
        rw [← hm] at hmod
        have hT := geom_sum_mul (-(k : ℤ)) p
        have hneg : (-(k : ℤ)) ^ p = -(k : ℤ) ^ p := Odd.neg_pow (Nat.odd_iff.mpr hpodd) _
        generalize (∑ j ∈ Finset.range p, (-(k : ℤ)) ^ j) = T at hT hmod
        have hprod : (n : ℤ) ^ 2 + 2 = T * (4 * (i : ℤ) + 2) := by
          have h2' : 2 * ((n : ℤ) ^ 2 + 2) = 2 * (T * (4 * (i : ℤ) + 2)) := by
            linear_combination -hz + hneg + hT + T * hki
          exact mul_left_cancel₀ (by norm_num) h2'
        have hpos : 0 < T := by
          by_contra hle
          have hle' : T ≤ 0 := not_lt.mp hle
          have hnn : (0 : ℤ) ≤ 4 * (i : ℤ) + 2 := by positivity
          have hsq : (0 : ℤ) ≤ (n : ℤ) ^ 2 := by positivity
          nlinarith [mul_nonneg (neg_nonneg.mpr hle') hnn]
        have hd : ((T.toNat : ℕ) : ℤ) = T := Int.toNat_of_nonneg hpos.le
        have hm4 : m % 4 = 1 ∨ m % 4 = 2 := by omega
        have hT8 : T % 8 = 5 ∨ T % 8 = 7 := by
          obtain ⟨a, ha⟩ : ∃ a, m = 4 * a + m % 4 := ⟨m / 4, by omega⟩
          have haz : (m : ℤ) = 4 * (a : ℤ) + ((m % 4 : ℕ) : ℤ) := by exact_mod_cast ha
          rcases hm4 with h4 | h4 <;> rw [h4] at haz <;> rw [haz] at hmod <;> push_cast at hmod
          · right
            have he : (1 + 6 * (4 * (a : ℤ) + 1)) = 7 + 8 * (3 * (a : ℤ)) := by ring
            rw [he, Int.add_mul_emod_self_left] at hmod
            exact hmod
          · left
            have he : (1 + 6 * (4 * (a : ℤ) + 2)) = 5 + 8 * (3 * (a : ℤ) + 1) := by ring
            rw [he, Int.add_mul_emod_self_left] at hmod
            exact hmod
        have hd8 : ((T.toNat : ℕ) : ℤ) % 8 = 5 ∨ ((T.toNat : ℕ) : ℤ) % 8 = 7 := by
          rw [hd]
          exact hT8
        refine not_dvd_sq_add_two (n : ℤ) T.toNat ?_ ⟨4 * (i : ℤ) + 2, ?_⟩
        · generalize T.toNat = d at hd8
          omega
        · rw [hd]
          exact hprod

end OMA.R_oeis_a093328_R1_H2_R1
