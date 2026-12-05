import OMAStatements.S_oeis_a249969

open OMA.S_oeis_a249969

-- Compare squares and products of consecutive integers modulo 100.
set_option maxRecDepth 2000 in
private lemma residues : ∀ x < 100, ∀ y < 100,
    let s := x ^ 2 % 100
    let t := (y ^ 2 % 100 + y) % 100
    s = t ∨ s < 10 ∧ (s + 30) % 100 = t → s = 0 ∨ s = 56 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a249969.main := by
  rintro k ⟨hk, m, hm⟩
  have bound := Nat.lt_base_pow_length_digits (b := 10) (m := k ^ 2) (by decide)
  rw [extend, Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_digits] at hm
  simp [Nat.ofDigits, pow_add] at hm
  generalize (Nat.digits 10 (k ^ 2)).length = L at *
  have last : ∀ i < 10, i * i % 10 = 5 → i = 5 := by decide
  obtain ⟨j, rfl⟩ : ∃ j, m = 10 * j + 5 :=
    ⟨m / 10, by have := last (m % 10) (by omega) (by rw [← Nat.mul_mod]; omega); omega⟩
  have eq : k ^ 2 + 10 ^ L * 3 = j ^ 2 + j := by nlinarith
  have h := residues (k % 100) (by omega) (j % 100) (by omega)
  simp only [← Nat.pow_mod, ← Nat.add_mod] at h
  apply h
  rcases L with _ | _ | l <;> simp_all [pow_add] <;> omega
