import OMAStatements.S_oeis_a359493

namespace OMA.S_oeis_a359493

private def primeProduct (e : ℤ × ℤ) : ℚ := (2 : ℚ) ^ e.1 * (3 : ℚ) ^ e.2

private def subtractExponents (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.1, a.2 - b.2)

private theorem product_subtract (a b : ℤ × ℤ) :
    primeProduct (subtractExponents a b) = primeProduct a / primeProduct b := by
  simp only [primeProduct, subtractExponents]
  rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0),
    mul_div_mul_comm]

private def exponentRow : ℕ → List (ℤ × ℤ) → List (ℤ × ℤ)
  | 0, row => row
  | steps + 1, row => exponentRow steps (List.zipWith subtractExponents row row.tail)

private theorem ratioRow_map (steps : ℕ) (row : List (ℤ × ℤ)) :
    ratioRow steps (row.map primeProduct) = (exponentRow steps row).map primeProduct := by
  induction steps generalizing row with
  | zero => rfl
  | succ steps ih =>
    rw [ratioRow, exponentRow, ← List.map_tail, List.zipWith_map]
    simpa only [List.map_zipWith, product_subtract] using
      ih (List.zipWith subtractExponents row row.tail)

-- Exponents of 2 and 3 for the divisors of 46656, in increasing order of their products.
private def witnessExponents : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (3, 0), (0, 2),
   (2, 1), (4, 0), (1, 2), (3, 1), (0, 3), (5, 0), (2, 2),
   (4, 1), (1, 3), (6, 0), (3, 2), (0, 4), (5, 1), (2, 3),
   (4, 2), (1, 4), (6, 1), (3, 3), (0, 5), (5, 2), (2, 4),
   (4, 3), (1, 5), (6, 2), (3, 4), (0, 6), (5, 3), (2, 5),
   (4, 4), (1, 6), (6, 3), (3, 5), (5, 4), (2, 6), (4, 5),
   (6, 4), (3, 6), (5, 5), (4, 6), (6, 5), (5, 6), (6, 6)]

private def witnessDivisors : List ℕ := witnessExponents.map (fun e => 2 ^ e.1 * 3 ^ e.2)

private def signedExponents : List (ℤ × ℤ) := witnessExponents.map (fun e => (e.1, e.2))

set_option maxRecDepth 4000 in
private theorem witness_complete : ∀ i j : Fin 7, 2 ^ i.val * 3 ^ j.val ∈ witnessDivisors := by
  decide

private theorem witness_divisor_set : (46656 : ℕ).divisors = witnessDivisors.toFinset := by
  have hsound : witnessDivisors.all (fun d => decide (d ∣ 46656)) = true := by decide
  ext d
  rw [Nat.mem_divisors, List.mem_toFinset]
  constructor
  · rintro ⟨hd, _⟩
    change d ∣ (2 : ℕ) ^ 6 * 3 ^ 6 at hd
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp ha
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hb
    exact witness_complete ⟨i, by omega⟩ ⟨j, by omega⟩
  · intro hd
    exact ⟨of_decide_eq_true (List.all_eq_true.mp hsound d hd), by decide⟩

set_option maxRecDepth 4000 in
private theorem witness_first_row : divisorRow 46656 = signedExponents.map primeProduct := by
  have hnodup : witnessDivisors.Nodup := by decide
  have hsorted : witnessDivisors.Pairwise (· ≤ ·) := by decide
  unfold divisorRow
  rw [witness_divisor_set, (List.toFinset_sort (r := (· ≤ ·)) hnodup).2 hsorted]
  simp only [witnessDivisors, signedExponents, List.map_map]
  apply congrArg (fun f : ℕ × ℕ → ℚ => witnessExponents.map f)
  funext e
  simp only [Function.comp_apply, primeProduct, zpow_natCast, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem witness_last_exponents : exponentRow 48 signedExponents = [(0, 0)] := by
  decide

private theorem witness_in_ratio_sequence : IsA359493 46656 := by
  refine ⟨by decide, ?_⟩
  change (ratioRow ((divisorRow 46656).length - 1) (divisorRow 46656)).head? = some 1
  rw [witness_first_row, List.length_map]
  change (ratioRow 48 (signedExponents.map primeProduct)).head? = some 1
  rw [ratioRow_map, witness_last_exponents]
  norm_num [primeProduct]

private theorem witness_abundant : Nat.Abundant 46656 := by
  let divisors : Finset ℕ := {23328, 15552, 11664}
  have hsubset : divisors ⊆ Nat.properDivisors 46656 := by
    intro d hd
    simp only [divisors, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> rw [Nat.mem_properDivisors] <;> decide
  change 46656 < ∑ d ∈ Nat.properDivisors 46656, d
  calc
    46656 < ∑ d ∈ divisors, d := by decide
    _ ≤ ∑ d ∈ Nat.properDivisors 46656, d := Finset.sum_le_sum_of_subset hsubset

end OMA.S_oeis_a359493

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a359493.main) := by
  intro h
  exact h 46656 ⟨⟨36, by decide, by decide⟩, OMA.S_oeis_a359493.witness_abundant⟩
    OMA.S_oeis_a359493.witness_in_ratio_sequence
