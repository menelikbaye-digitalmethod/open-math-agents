import OMAStatements.S_oeis_a198443

-- Credit: @gblacher2

namespace OMA.R_oeis_a198443_R1

open OMA.S_oeis_a198443

/-- Through 1023, check the first square strictly above the fifth power. -/
def H1 : Prop :=
  ∀ i : ℕ, i < 31 → ∀ x : ℕ, xs.getD i 0 ≤ x → x ≤ 1023 →
    ds.getD i 0 + x ^ 5 ≤ (Nat.sqrt (x ^ 5) + 1) ^ 2

/-- Above 1023, only nonsquare bases need this check. -/
def H2 : Prop :=
  ∀ i : ℕ, i < 31 → ∀ x : ℕ, xs.getD i 0 ≤ x → 1023 < x →
    (¬ ∃ k : ℕ, x = k ^ 2) →
    ds.getD i 0 + x ^ 5 ≤ (Nat.sqrt (x ^ 5) + 1) ^ 2

lemma record_bound (i : ℕ) (hi : i < 31) : ds.getD i 0 ≤ 657099024 := by
  interval_cases i <;> decide

lemma early_record_bound (i : ℕ) (hi : i < 31) :
    xs.getD i 0 ≤ 2500 → ds.getD i 0 ≤ 206370 := by
  interval_cases i <;> decide

lemma square_base (i k : ℕ) (hi : i < 31) (hx : xs.getD i 0 ≤ k ^ 2)
    (hk : 1023 < k ^ 2) :
    ds.getD i 0 + (k ^ 2) ^ 5 ≤ (Nat.sqrt ((k ^ 2) ^ 5) + 1) ^ 2 := by
  rw [show (k ^ 2) ^ 5 = (k ^ 5) ^ 2 by ring, Nat.sqrt_eq']
  rw [show (k ^ 5 + 1) ^ 2 = (k ^ 5) ^ 2 + (2 * k ^ 5 + 1) by ring]
  by_cases hlarge : 51 ≤ k
  · have hd := record_bound i hi
    have hp : (51 : ℕ) ^ 5 ≤ k ^ 5 := by gcongr
    norm_num at hp
    omega
  · have h50 : k ≤ 50 := by omega
    have hsq : k ^ 2 ≤ 2500 := calc
      k ^ 2 ≤ (50 : ℕ) ^ 2 := by gcongr
      _ = 2500 := by decide
    have hd := early_record_bound i hi (hx.trans hsq)
    have h32 : 32 ≤ k := by
      by_contra! h
      have h31 : k ≤ 31 := by omega
      have h31sq : k ^ 2 ≤ (31 : ℕ) ^ 2 := by gcongr
      norm_num at h31sq
      omega
    have hp : (32 : ℕ) ^ 5 ≤ k ^ 5 := by gcongr
    norm_num at hp
    omega

lemma gap_of_least_square {d x : ℕ} {y : ℤ}
    (hd : d + x ^ 5 ≤ (Nat.sqrt (x ^ 5) + 1) ^ 2)
    (hy : 0 < y ^ 2 - (x : ℤ) ^ 5) : (d : ℤ) ≤ y ^ 2 - (x : ℤ) ^ 5 := by
  have habs : (y.natAbs : ℤ) ^ 2 = y ^ 2 := by
    simp [Int.natCast_natAbs, sq_abs]
  have hy' : x ^ 5 < y.natAbs ^ 2 := by
    have hh : (x : ℤ) ^ 5 < (y.natAbs : ℤ) ^ 2 := by
      rw [habs]
      exact sub_pos.mp hy
    exact_mod_cast hh
  have hs : Nat.sqrt (x ^ 5) < y.natAbs := Nat.sqrt_lt'.mpr hy'
  have hm : (Nat.sqrt (x ^ 5) + 1) ^ 2 ≤ y.natAbs ^ 2 := by
    gcongr <;> omega
  have hnat := hd.trans hm
  have hint : (d : ℤ) + (x : ℤ) ^ 5 ≤ (y.natAbs : ℤ) ^ 2 := by exact_mod_cast hnat
  rw [habs] at hint
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a198443.main := by
  intro h1 h2 i hi x y hx hy
  apply gap_of_least_square _ hy
  by_cases hf : x ≤ 1023
  · exact h1 i hi x hx hf
  · by_cases hs : ∃ k : ℕ, x = k ^ 2
    · obtain ⟨k, rfl⟩ := hs
      exact square_base i k hi hx (by omega)
    · exact h2 i hi x hx (by omega) hs

end OMA.R_oeis_a198443_R1
