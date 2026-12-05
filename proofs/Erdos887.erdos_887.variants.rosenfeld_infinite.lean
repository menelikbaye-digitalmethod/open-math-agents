import FormalConjectures.ErdosProblems.«887»

-- Problem: Erdős Problem 887 — rosenfeld infinite (shorter proof)
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/887.lean:58 (declaration Erdos887.erdos_887.variants.rosenfeld_infinite)
-- Credit: @mariabitsch, proof written by Claude Opus 5.5

/-!
# Infinitely many `n` with four divisors in `(√n, √n + 100 n^(1/4))`

Take `n = (x²-1)(x²-4)(x²-16)(x²-49)` with `x = k + 64`, split into eight linear factors in `k`.
Four ways of grouping them, `n = d e`, give `e < d < e + 100 (k+57)²`. By `OMA.W`, each such `d`
lies in the window, because `e ≤ √n < d` and `(k+57)² ≤ n^(1/4)`. Every polynomial inequality has
nonnegative coefficients in `k`, so `ring_nf; omega` proves it.
-/

open Finset Real

lemma OMA.W (n d e M : ℕ) (h : n = d * e) (h1 : e < d) (h2 : d < e + 100 * M) (hM : M ^ 4 ≤ n) :
    d ∈ {d ∈ Ioo ⌊√(n:ℝ)⌋₊ ⌈√(n:ℝ) + 100 * (n:ℝ)^((1:ℝ)/4)⌉₊ | d ∣ n} := by
  simp only [mem_filter, mem_Ioo, Nat.floor_lt (sqrt_nonneg _), Nat.lt_ceil]
  have := (le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num : (0:ℝ) < 4)).2
    (show (M : ℝ) ^ (4:ℝ) ≤ n by norm_cast)
  have : (e:ℝ) ≤ √n := le_sqrt_of_sq_le (by exact_mod_cast (by nlinarith : e^2 ≤ n))
  refine ⟨⟨(sqrt_lt' (Nat.cast_pos.2 (by omega))).2 (by exact_mod_cast (by nlinarith : n < d^2)), ?_⟩, h ▸ dvd_mul_right d e⟩
  have : (d:ℝ) < e + 100 * M := by exact_mod_cast h2
  rw [one_div]
  linarith

theorem OMA.solution : type_of% @Erdos887.erdos_887.variants.rosenfeld_infinite := by
  refine ⟨100, by norm_num, Set.infinite_coe_iff.2 (Set.infinite_of_forall_exists_gt fun k =>
    ⟨(k+63)*(k+65)*(k+62)*(k+66)*((k+60)*(k+68)*(k+57)*(k+71)), ?_, by ring_nf; omega⟩)⟩
  have hM : ((k+57)^2)^4 ≤ (k+63)*(k+65)*(k+62)*(k+66)*((k+60)*(k+68)*(k+57)*(k+71)) := by ring_nf; omega
  have mA := OMA.W _ _ _ _ rfl (by ring_nf; omega) (by ring_nf; omega) hM
  have mB := OMA.W _ ((k+63)*(k+65)*(k+60)*(k+68)) ((k+62)*(k+66)*(k+57)*(k+71)) _ (by ring) (by ring_nf; omega) (by ring_nf; omega) hM
  have mC := OMA.W _ ((k+62)*(k+66)*(k+60)*(k+68)) ((k+63)*(k+65)*(k+57)*(k+71)) _ (by ring) (by ring_nf; omega) (by ring_nf; omega) hM
  have mD := OMA.W _ ((k+63)*(k+62)*(k+60)*(k+71)) ((k+65)*(k+66)*(k+68)*(k+57)) _ (by ring) (by ring_nf; omega) (by ring_nf; omega) hM
  refine (card_le_card (insert_subset_iff.2 ⟨mD, insert_subset_iff.2 ⟨mC, insert_subset_iff.2 ⟨mB, singleton_subset_iff.2 mA⟩⟩⟩)).trans' ?_
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair] <;> simp <;> ring_nf <;> omega
