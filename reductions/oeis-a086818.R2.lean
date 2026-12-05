import OMAStatements.S_oeis_a086818

namespace OMA.R_oeis_a086818_R2

open OMA.S_oeis_a086818

def H1 : Prop := ∀ candidate : ℕ, 111 < candidate → Squarefree candidate →
  4 ≤ (Nat.digits 10 candidate).count 1 →
  ∃ witness < candidate, Squarefree witness ∧ (Nat.digits 10 witness).count 1 = 3 ∧
    (∀ digit ∈ Nat.digits 10 witness, digit = 0 ∨ digit = 1) ∧
    (Nat.digits 10 candidate).count 0 < (Nat.digits 10 witness).count 0

def H2 : Prop := ∀ candidate : ℕ, 111 < candidate → Squarefree candidate →
  (Nat.digits 10 candidate).count 1 = 3 → (∃ digit ∈ Nat.digits 10 candidate, 2 ≤ digit) →
  ∃ witness < candidate, Squarefree witness ∧ (Nat.digits 10 witness).count 1 = 3 ∧
    (∀ digit ∈ Nat.digits 10 witness, digit = 0 ∨ digit = 1) ∧
    (Nat.digits 10 candidate).count 0 < (Nat.digits 10 witness).count 0

theorem prime_extension (previous : ℕ) : ∃ prime > previous, prime.Prime ∧
    (Nat.digits 10 previous : Multiset ℕ) ≤ (Nat.digits 10 prime : Multiset ℕ) := by
  let suffix := 1 + 10 * previous
  let modulus := 10 ^ (Nat.digits 10 suffix).length
  have coprime : suffix.Coprime 10 :=
    (Nat.coprime_add_mul_left_left 1 10 previous).mpr (by decide)
  obtain ⟨prime, larger, is_prime, congruence⟩ := Nat.forall_exists_prime_gt_and_modEq
    previous (q := modulus) (a := suffix) (pow_ne_zero _ (by decide)) (coprime.pow_right _)
  have suffix_lt : suffix < modulus := Nat.lt_base_pow_length_digits (by decide)
  have remainder : prime % modulus = suffix := calc
    prime % modulus = suffix % modulus := congruence
    _ = suffix := Nat.mod_eq_of_lt suffix_lt
  have split_prime : suffix + modulus * (prime / modulus) = prime := by
    simpa only [remainder] using Nat.mod_add_div prime modulus
  have decimal : Nat.digits 10 prime = (1 :: Nat.digits 10 previous) ++ Nat.digits 10 (prime / modulus) := by
    calc
      Nat.digits 10 prime = Nat.digits 10 (suffix + modulus * (prime / modulus)) :=
        congrArg (Nat.digits 10) split_prime.symm
      _ = Nat.digits 10 suffix ++ Nat.digits 10 (prime / modulus) :=
        (Nat.digits_append_digits (by decide : 0 < 10)).symm
      _ = _ := by rw [show Nat.digits 10 suffix = 1 :: Nat.digits 10 previous from
          Nat.digits_add 10 (by decide) 1 previous (by decide) (Or.inl (by decide))]
  refine ⟨prime, larger, is_prime, Multiset.le_iff_count.mpr fun digit => ?_⟩
  simp only [decimal, Multiset.coe_count, List.count_append, List.count_cons]
  omega

theorem next_spec (index : ℕ) : a index < a (index + 1) ∧ Squarefree (a (index + 1)) ∧
    (Nat.digits 10 (a index) : Multiset ℕ) ≤ (Nat.digits 10 (a (index + 1)) : Multiset ℕ) := by
  obtain ⟨prime, larger, primality, digits⟩ := prime_extension (a index)
  exact csInf_mem (s := {value : ℕ | a index < value ∧ Squarefree value ∧
    (Nat.digits 10 (a index) : Multiset ℕ) ≤ (Nat.digits 10 value : Multiset ℕ)})
    ⟨prime, larger, (Nat.prime_iff.mp primality).squarefree, digits⟩

private theorem next_le {index candidate : ℕ} (larger : a index < candidate) (free : Squarefree candidate)
    (digits : (Nat.digits 10 (a index) : Multiset ℕ) ≤ (Nat.digits 10 candidate : Multiset ℕ)) :
    a (index + 1) ≤ candidate := csInf_le' (s := {value : ℕ | a index < value ∧ Squarefree value ∧
      (Nat.digits 10 (a index) : Multiset ℕ) ≤ (Nat.digits 10 value : Multiset ℕ)}) ⟨larger, free, digits⟩

theorem increasing : StrictMono a := strictMono_nat_of_lt_succ fun index => (next_spec index).1

theorem term_squarefree (index : ℕ) : Squarefree (a index) := by
  cases index with
  | zero =>
    change Squarefree (3 * 37 : ℕ)
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 37)).mpr
      ⟨(Nat.prime_iff.mp (by norm_num : Nat.Prime 3)).squarefree,
       (Nat.prime_iff.mp (by norm_num : Nat.Prime 37)).squarefree⟩
  | succ index => exact (next_spec index).2.1

private theorem binary_length (digits : List ℕ) (binary : ∀ digit ∈ digits, digit = 0 ∨ digit = 1) :
    digits.length = digits.count 0 + digits.count 1 := by
  induction digits with
  | nil => simp
  | cons first rest induction =>
    have length_rest := induction fun digit member => binary digit (List.mem_cons_of_mem _ member)
    rcases binary first (by simp) with zero | one <;> subst first <;>
      simp <;> omega

private theorem covers_binary {source target : List ℕ} (binary : ∀ digit ∈ source, digit = 0 ∨ digit = 1)
    (zeros : source.count 0 ≤ target.count 0) (ones : source.count 1 ≤ target.count 1) :
    (source : Multiset ℕ) ≤ (target : Multiset ℕ) := by
  refine Multiset.le_iff_count.mpr fun digit => ?_
  simp only [Multiset.coe_count]
  by_cases zero : digit = 0
  · simpa [zero] using zeros
  by_cases one : digit = 1
  · simpa [one] using ones
  have absent : digit ∉ source := fun member => (binary digit member).elim zero one
  simp [List.count_eq_zero_of_not_mem absent]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086818.main := by
  intro four_ones other_digit index
  induction index with
  | zero =>
    change (Nat.digits 10 111).count 1 = 3 ∧ ∀ digit ∈ Nat.digits 10 111, digit = 0 ∨ digit = 1
    rw [show Nat.digits 10 111 = [1, 1, 1] by decide]
    simp
  | succ index prior =>
    let candidate := a (index + 1)
    obtain ⟨advance, free, contains⟩ := next_spec index
    have above : 111 < candidate := increasing (show 0 < index + 1 by omega)
    have zeros : (Nat.digits 10 (a index)).count 0 ≤ (Nat.digits 10 candidate).count 0 :=
      by simpa only [candidate, Multiset.coe_count] using Multiset.le_iff_count.mp contains 0
    have ones : 3 ≤ (Nat.digits 10 candidate).count 1 := by
      rw [← prior.1]
      simpa only [candidate, Multiset.coe_count] using Multiset.le_iff_count.mp contains 1
    by_contra failed
    change ¬ ((Nat.digits 10 candidate).count 1 = 3 ∧
      ∀ digit ∈ Nat.digits 10 candidate, digit = 0 ∨ digit = 1) at failed
    obtain ⟨witness, below, witness_free, witness_ones, witness_binary, more_zeros⟩ :
        ∃ witness < candidate, Squarefree witness ∧ (Nat.digits 10 witness).count 1 = 3 ∧
          (∀ digit ∈ Nat.digits 10 witness, digit = 0 ∨ digit = 1) ∧
          (Nat.digits 10 candidate).count 0 < (Nat.digits 10 witness).count 0 := by
      by_cases extra : 4 ≤ (Nat.digits 10 candidate).count 1
      · exact four_ones candidate above free extra
      have exactly : (Nat.digits 10 candidate).count 1 = 3 := by omega
      have nonbinary : ¬ ∀ digit ∈ Nat.digits 10 candidate, digit = 0 ∨ digit = 1 :=
        fun binary => failed ⟨exactly, binary⟩
      push Not at nonbinary
      obtain ⟨digit, member, nonzero, nonone⟩ := nonbinary
      exact other_digit candidate above free exactly ⟨digit, member, by omega⟩
    have longer : (Nat.digits 10 (a index)).length < (Nat.digits 10 witness).length := by
      rw [binary_length _ prior.2, binary_length _ witness_binary, prior.1, witness_ones]
      omega
    have larger : a index < witness := lt_of_not_ge fun short =>
      (not_lt_of_ge (Nat.le_length_digits_le 10 _ _ short)) longer
    have included := covers_binary prior.2 (zeros.trans more_zeros.le) (prior.1.trans witness_ones.symm).le
    exact (not_lt_of_ge (next_le larger witness_free included)) below

private theorem necessary_witness
    (shape : ∀ index : ℕ, (Nat.digits 10 (a index)).count 1 = 3 ∧
      ∀ digit ∈ Nat.digits 10 (a index), digit = 0 ∨ digit = 1)
    {candidate : ℕ} (above : 111 < candidate) (free : Squarefree candidate)
    (ones : 3 ≤ (Nat.digits 10 candidate).count 1)
    (bad : ¬ ((Nat.digits 10 candidate).count 1 = 3 ∧
      ∀ digit ∈ Nat.digits 10 candidate, digit = 0 ∨ digit = 1)) :
    ∃ witness < candidate, Squarefree witness ∧ (Nat.digits 10 witness).count 1 = 3 ∧
      (∀ digit ∈ Nat.digits 10 witness, digit = 0 ∨ digit = 1) ∧
      (Nat.digits 10 candidate).count 0 < (Nat.digits 10 witness).count 0 := by
  classical
  have reaches : ∃ index, candidate ≤ a index := ⟨candidate, increasing.id_le _⟩
  have at_cut := Nat.find_spec reaches
  have nonzero : Nat.find reaches ≠ 0 := by
    intro zero
    rw [zero] at at_cut
    exact (not_le_of_gt above) at_cut
  obtain ⟨index, cut⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
  have below : a index < candidate := lt_of_not_ge (Nat.find_min reaches (by omega : index < Nat.find reaches))
  have prior := shape index
  refine ⟨a index, below, term_squarefree _, prior.1, prior.2, ?_⟩
  by_contra! zeros
  have included := covers_binary prior.2 zeros (prior.1.le.trans ones)
  have next_below := next_le below free included
  rw [cut] at at_cut
  have equal : a (index + 1) = candidate := le_antisymm next_below at_cut
  exact bad (equal ▸ shape (index + 1))

theorem exact_criterion : (type_of% @OMA.S_oeis_a086818.main) ↔ H1 ∧ H2 := by
  constructor
  · intro shape
    constructor
    · intro candidate above free four
      exact necessary_witness shape above free (by omega) (fun good => by omega)
    · intro candidate above free exactly outside
      obtain ⟨digit, member, large⟩ := outside
      apply necessary_witness shape above free exactly.ge
      intro good
      rcases good.2 digit member with zero | one <;> omega
  · rintro ⟨four, other⟩
    exact main four other

end OMA.R_oeis_a086818_R2
