import OMAStatements.S_oeis_a235399

namespace OMA.R_oeis_a235399_R2

open OMA.S_oeis_a235399

def H1 : Prop := ∀ block : ℕ, 11 ≤ block → good (9 * block + 1)

def H2 : Prop := ∀ block : ℕ, 11 ≤ block → good (9 * block + 8)

theorem digit_sum_positive {value : ℕ} (positive : 0 < value) : 0 < digitSum value := by
  have nonempty : Nat.digits 10 value ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr positive.ne'
  have last_positive := Nat.getLast_digit_ne_zero 10 positive.ne'
  have lower := List.le_sum_of_mem (List.getLast_mem nonempty)
  unfold digitSum
  omega

theorem necessary_shape {value : ℕ} (member : good value) :
    value = 9 ∨ (1 < value ∧ (value % 9 = 1 ∨ value % 9 = 8)) := by
  obtain ⟨prime, is_prime, rfl⟩ := member
  by_cases is_three : prime = 3
  · subst prime
    exact Or.inl (by decide)
  by_cases is_two : prime = 2
  · subst prime
    exact Or.inr (by decide)
  have cube_large : 10 ≤ prime ^ 3 := by
    have prime_lower := is_prime.two_le
    exact (by decide : 10 ≤ 3 ^ 3).trans (Nat.pow_le_pow_left (by omega : 3 ≤ prime) 3)
  have units_positive : 0 < prime ^ 3 % 10 := by
    by_contra! zero
    have divides := Nat.dvd_of_mod_eq_zero (by omega : prime ^ 3 % 10 = 0)
    have even_prime := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 10).trans divides)
    rcases (Nat.dvd_prime is_prime).mp even_prime with impossible | equal <;> omega
  have higher_positive := digit_sum_positive (by omega : 0 < prime ^ 3 / 10)
  have sum_large : 1 < digitSum (prime ^ 3) := by
    unfold digitSum at higher_positive ⊢
    rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : prime ^ 3 ≠ 0), List.sum_cons]
    omega
  have remainder : prime % 3 ≠ 0 := by
    intro zero
    rcases (Nat.dvd_prime is_prime).mp (Nat.dvd_of_mod_eq_zero zero) with impossible | equal <;> omega
  have table : ∀ residue : Fin 9, residue.val % 3 ≠ 0 →
      residue.val ^ 3 % 9 = 1 ∨ residue.val ^ 3 % 9 = 8 := by decide
  have in_table := table ⟨prime % 9, Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd prime (by decide : 3 ∣ 9)] using remainder)
  change (prime % 9) ^ 3 % 9 = 1 ∨ (prime % 9) ^ 3 % 9 = 8 at in_table
  rw [← Nat.pow_mod] at in_table
  have digital : prime ^ 3 % 9 = digitSum (prime ^ 3) % 9 := Nat.modEq_nine_digits_sum _
  exact Or.inr ⟨sum_large, digital ▸ in_table⟩

theorem initial_witnesses (block : ℕ) (positive : 0 < block) (small : block ≤ 10) :
    good (9 * block + 1) ∧ good (9 * block + 8) := by
  interval_cases block
  · exact ⟨⟨7, by norm_num, by decide⟩, ⟨17, by norm_num, by decide⟩⟩
  · exact ⟨⟨13, by norm_num, by decide⟩, ⟨29, by norm_num, by decide⟩⟩
  · exact ⟨⟨19, by norm_num, by decide⟩, ⟨53, by norm_num, by decide⟩⟩
  · exact ⟨⟨139, by norm_num, by decide⟩, ⟨191, by norm_num, by decide⟩⟩
  · exact ⟨⟨157, by norm_num, by decide⟩, ⟨353, by norm_num, by decide⟩⟩
  · exact ⟨⟨829, by norm_num, by decide⟩, ⟨1259, by norm_num, by decide⟩⟩
  · exact ⟨⟨1753, by norm_num, by decide⟩, ⟨2129, by norm_num, by decide⟩⟩
  · exact ⟨⟨2659, by norm_num, by decide⟩, ⟨4289, by norm_num, by decide⟩⟩
  · exact ⟨⟨9619, by norm_num, by decide⟩, ⟨19379, by norm_num, by decide⟩⟩
  · exact ⟨⟨24019, by norm_num, by decide⟩, ⟨42239, by norm_num, by decide⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235399.main := by
  intro ones eights
  let enumerate (index : ℕ) :=
    if index < 2 then 8 + index else 9 * (index / 2) + 1 + 7 * (index % 2)
  have increasing : StrictMono enumerate := by
    apply strictMono_nat_of_lt_succ
    intro index
    dsimp [enumerate]
    split <;> split <;> omega
  have realized (index : ℕ) : good (enumerate index) := by
    by_cases small : index < 2
    · interval_cases index
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨3, by decide, by decide⟩
    have pair : good (9 * (index / 2) + 1) ∧ good (9 * (index / 2) + 8) := by
      by_cases early : index / 2 ≤ 10
      · exact initial_witnesses _ (by omega) early
      · exact ⟨ones _ (by omega), eights _ (by omega)⟩
    simp only [enumerate, if_neg small]
    by_cases even : index % 2 = 0
    · simpa [even] using pair.1
    · have odd_remainder : index % 2 = 1 := by omega
      simpa [odd_remainder, Nat.add_assoc] using pair.2
  have covers (value : ℕ) (member : good value) : value ∈ Set.range enumerate := by
    rcases necessary_shape member with special | ⟨lower, one | eight⟩
    · exact ⟨1, by simp [enumerate, special]⟩
    · refine ⟨2 * (value / 9), ?_⟩
      dsimp [enumerate]
      split <;> omega
    · by_cases first : value = 8
      · exact ⟨0, by simp [enumerate, first]⟩
      refine ⟨2 * (value / 9) + 1, ?_⟩
      dsimp [enumerate]
      split <;> omega
  have infinite : (Set.ofPred good).Infinite :=
    (Set.infinite_range_of_injective increasing.injective).mono
      (Set.range_subset_iff.mpr realized)
  have indexed (index : ℕ) : enumerate index = Nat.nth good index := by
    have same := Nat.nth_comp_of_strictMono (n := index) increasing covers
      (fun finite => (infinite finite).elim)
    rwa [Nat.nth_of_forall (fun other _ => realized other)] at same
  constructor
  · intro index large
    have recurrence : term index = term (index - 2) + 9 := by
      simp only [term, ← indexed]
      dsimp [enumerate]
      split <;> split <;> omega
    exact_mod_cast recurrence
  · intro index large
    rw [term, ← indexed]
    have later : ¬ index - 1 < 2 := by omega
    simp only [enumerate, if_neg later, predicted]
    push_cast
    rcases Nat.even_or_odd index with even | odd
    · rw [even.neg_one_pow]
      have := Nat.even_iff.mp even
      omega
    · rw [odd.neg_one_pow]
      have := Nat.odd_iff.mp odd
      omega

end OMA.R_oeis_a235399_R2
