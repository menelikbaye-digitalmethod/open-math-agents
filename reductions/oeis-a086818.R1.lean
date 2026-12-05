import OMAStatements.S_oeis_a086818
import Mathlib

-- Reduction oeis-a086818.R1 of A086818: a(1) = 111, a(n) = the smallest squarefree number > a(n-1) which contains all the digits of a(n-1).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

-- The prime extension and the recurrence-free witness criterion are adapted from
-- @ordinarybob's checked construction (desk note 543184).

namespace OMA.R_oeis_a086818_R1

open OMA.S_oeis_a086818

private theorem prime_extension (previous : ℕ) : ∃ prime > previous, prime.Prime ∧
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

private theorem next_spec (index : ℕ) : a index < a (index + 1) ∧ Squarefree (a (index + 1)) ∧
    (Nat.digits 10 (a index) : Multiset ℕ) ≤ (Nat.digits 10 (a (index + 1)) : Multiset ℕ) := by
  obtain ⟨prime, larger, primality, digits⟩ := prime_extension (a index)
  exact csInf_mem (s := {value : ℕ | a index < value ∧ Squarefree value ∧
    (Nat.digits 10 (a index) : Multiset ℕ) ≤ (Nat.digits 10 value : Multiset ℕ)})
    ⟨prime, larger, (Nat.prime_iff.mp primality).squarefree, digits⟩

private theorem next_le {index candidate : ℕ} (larger : a index < candidate) (free : Squarefree candidate)
    (digits : (Nat.digits 10 (a index) : Multiset ℕ) ≤ (Nat.digits 10 candidate : Multiset ℕ)) :
    a (index + 1) ≤ candidate := csInf_le' (s := {value : ℕ | a index < value ∧ Squarefree value ∧
      (Nat.digits 10 (a index) : Multiset ℕ) ≤ (Nat.digits 10 value : Multiset ℕ)}) ⟨larger, free, digits⟩

private theorem increasing : StrictMono a := strictMono_nat_of_lt_succ fun index => (next_spec index).1

private theorem term_squarefree (index : ℕ) : Squarefree (a index) := by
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

private theorem list_binary_bound (digits : List ℕ) :
    digits.count 0 + digits.count 1 ≤ digits.length ∧
    (digits.count 0 + digits.count 1 = digits.length →
      ∀ digit ∈ digits, digit = 0 ∨ digit = 1) := by
  induction digits with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨hle, hshape⟩ := ih
    rcases eq_or_ne d 0 with rfl | h0
    · simp only [List.count_cons, List.length_cons, beq_self_eq_true, if_true, show ((0 : ℕ) == 1) = false by decide,
        Bool.false_eq_true, if_false]
      refine ⟨by omega, fun he digit hd ↦ ?_⟩
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact Or.inl rfl
      · exact hshape (by omega) _ hmem
    rcases eq_or_ne d 1 with rfl | h1
    · simp only [List.count_cons, List.length_cons, beq_self_eq_true, if_true, show ((1 : ℕ) == 0) = false by decide,
        Bool.false_eq_true, if_false]
      refine ⟨by omega, fun he digit hd ↦ ?_⟩
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact Or.inr rfl
      · exact hshape (by omega) _ hmem
    · simp only [List.count_cons, List.length_cons, beq_eq_false_iff_ne.mpr h0,
        beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, if_false]
      exact ⟨by omega, fun he ↦ by omega⟩

private theorem bad_at_least_ten_pow {v : ℕ} (hones : 3 ≤ (Nat.digits 10 v).count 1)
    (hbad : ¬ ((Nat.digits 10 v).count 1 = 3 ∧
      ∀ d ∈ Nat.digits 10 v, d = 0 ∨ d = 1)) :
    10 ^ ((Nat.digits 10 v).count 0 + 3) ≤ v := by
  apply (Nat.lt_digits_length_iff (show 1 < 10 by decide) v).mp
  obtain ⟨hle, hshape⟩ := list_binary_bound (Nat.digits 10 v)
  by_contra! h
  apply hbad
  exact ⟨by omega, hshape (by omega)⟩

private theorem sufficient_witness
    (hexclusion : ∀ v : ℕ, 111 < v → Squarefree v →
      3 ≤ (Nat.digits 10 v).count 1 →
      (¬ ((Nat.digits 10 v).count 1 = 3 ∧
        ∀ d ∈ Nat.digits 10 v, d = 0 ∨ d = 1)) →
      ∃ w < v, Squarefree w ∧ (Nat.digits 10 w).count 1 = 3 ∧
        (∀ d ∈ Nat.digits 10 w, d = 0 ∨ d = 1) ∧
        (Nat.digits 10 v).count 0 < (Nat.digits 10 w).count 0) :
    ∀ index : ℕ, (Nat.digits 10 (a index)).count 1 = 3 ∧
      ∀ d ∈ Nat.digits 10 (a index), d = 0 ∨ d = 1 := by
  intro index
  induction index with
  | zero =>
    change (Nat.digits 10 111).count 1 = 3 ∧ ∀ d ∈ Nat.digits 10 111, d = 0 ∨ d = 1
    rw [show Nat.digits 10 111 = [1, 1, 1] by decide]
    simp
  | succ index prior =>
    let v := a (index + 1)
    obtain ⟨advance, free, contains⟩ := next_spec index
    have above : 111 < v := increasing (show 0 < index + 1 by omega)
    have zeros : (Nat.digits 10 (a index)).count 0 ≤ (Nat.digits 10 v).count 0 :=
      by simpa only [v, Multiset.coe_count] using Multiset.le_iff_count.mp contains 0
    have ones : 3 ≤ (Nat.digits 10 v).count 1 := by
      rw [← prior.1]
      simpa only [v, Multiset.coe_count] using Multiset.le_iff_count.mp contains 1
    by_contra failed
    obtain ⟨w, below, wfree, wones, wbinary, wzeros⟩ := hexclusion v above free ones failed
    have longer : (Nat.digits 10 (a index)).length < (Nat.digits 10 w).length := by
      rw [binary_length _ prior.2, binary_length _ wbinary, prior.1, wones]
      omega
    have larger : a index < w := lt_of_not_ge fun short =>
      (not_lt_of_ge (Nat.le_length_digits_le 10 _ _ short)) longer
    have included := covers_binary prior.2 (zeros.trans wzeros.le) (prior.1.trans wones.symm).le
    exact (not_lt_of_ge (next_le larger wfree included)) below


private theorem digits_pow_add_short {r t : ℕ} (hr : 3 ≤ r) (ht : t < 1000) :
    Nat.digits 10 (10 ^ r + t) = [t % 10, t / 10 % 10, t / 100] ++
      List.replicate (r - 3) 0 ++ [1] := by
  let ds := [t % 10, t / 10 % 10, t / 100] ++ List.replicate (r - 3) 0 ++ [1]
  have hd : Nat.ofDigits 10 ds = 10 ^ r + t := by
    change Nat.ofDigits 10 (([t % 10, t / 10 % 10, t / 100] ++
      List.replicate (r - 3) 0) ++ [1]) = 10 ^ r + t
    rw [Nat.ofDigits_append, Nat.ofDigits_append_replicate_zero]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      Nat.ofDigits_singleton, mul_one]
    rw [show 3 + (r - 3) = r by omega]
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero]
    omega
  rw [← hd]
  apply Nat.digits_ofDigits _ (by decide)
  · intro d hm
    change d ∈ [t % 10, t / 10 % 10, t / 100] ++ List.replicate (r - 3) 0 ++ [1] at hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> omega
      · have hzero := List.eq_of_mem_replicate hm
        omega
    · simp at hm
      omega
  · intro hne
    simp [ds]

private theorem count_ones_pow_add_short {r t : ℕ} (hr : 3 ≤ r) (ht : t < 1000) :
    (Nat.digits 10 (10 ^ r + t)).count 1 =
      [t % 10, t / 10 % 10, t / 100].count 1 + 1 := by
  rw [digits_pow_add_short hr ht]
  rw [List.count_append, List.count_append]
  simp [List.count_replicate]

private theorem count_zeros_pow_add_short {r t : ℕ} (hr : 3 ≤ r) (ht : t < 1000) :
    (Nat.digits 10 (10 ^ r + t)).count 0 =
      [t % 10, t / 10 % 10, t / 100].count 0 + (r - 3) := by
  rw [digits_pow_add_short hr ht, List.count_append, List.count_append]
  simp

private theorem count_zeros_pow_add_short_le {r t : ℕ} (hr : 3 ≤ r) (ht : t < 1000) :
    r - 3 ≤ (Nat.digits 10 (10 ^ r + t)).count 0 := by
  rw [count_zeros_pow_add_short hr ht]
  omega

private theorem good_offset_of_binary {r t : ℕ} (hr : 3 ≤ r) (ht : t < 1000)
    (hcount : (Nat.digits 10 (10 ^ r + t)).count 1 = 3)
    (hbin : ∀ d ∈ Nat.digits 10 (10 ^ r + t), d = 0 ∨ d = 1) :
    t = 11 ∨ t = 101 ∨ t = 110 := by
  rw [count_ones_pow_add_short hr ht] at hcount
  rw [digits_pow_add_short hr ht] at hbin
  have h0 := hbin (t % 10) (by simp)
  have h1 := hbin (t / 10 % 10) (by simp)
  have h2 := hbin (t / 100) (by simp)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp [h0, h1, h2] at hcount <;> omega

private theorem good_pow_add_short_iff {r t : ℕ} (hr : 3 ≤ r) (ht : t < 1000) :
    ((Nat.digits 10 (10 ^ r + t)).count 1 = 3 ∧
      ∀ d ∈ Nat.digits 10 (10 ^ r + t), d = 0 ∨ d = 1) ↔
      t = 11 ∨ t = 101 ∨ t = 110 := by
  constructor
  · rintro ⟨hc, hb⟩
    exact good_offset_of_binary hr ht hc hb
  · rintro (rfl | rfl | rfl) <;> constructor
    all_goals first
    | rw [count_ones_pow_add_short hr ht]; decide
    | rw [digits_pow_add_short hr ht]
      intro d hd
      simp at hd
      grind

private theorem small_offset_of_three_ones {r t : ℕ} (hr : 3 ≤ r) (ht : t < 111)
    (hcount : 3 ≤ (Nat.digits 10 (10 ^ r + t)).count 1) :
    t = 11 ∨ t = 101 ∨ t = 110 := by
  rw [count_ones_pow_add_short hr (by omega)] at hcount
  by_cases h0 : t % 10 = 1 <;> by_cases h1 : t / 10 % 10 = 1 <;> by_cases h2 : t / 100 = 1 <;>
    simp [h0, h1, h2] at hcount <;> omega

private theorem prefix_ones {r t : ℕ} (hr : 3 ≤ r) (ht : t < 1000) :
    (Nat.digits 10 (10 ^ r + t)).count 1 = (Nat.digits 10 t).count 1 + 1 := by
  have htlen : (Nat.digits 10 t).length ≤ 3 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) t).mpr ht
  have he := Nat.digits_append_zeroes_append_digits
    (b := 10) (n := t) (m := 1) (k := r - (Nat.digits 10 t).length)
    (by decide) (by decide)
  rw [show (Nat.digits 10 t).length + (r - (Nat.digits 10 t).length) = r by omega,
    mul_one, add_comm t, show Nat.digits 10 1 = [1] by decide] at he
  rw [← he, List.count_append, List.count_append]
  simp [List.count_replicate]

private theorem binary_prefix {r t : ℕ} (hr : 3 ≤ r) (ht : t = 11 ∨ t = 101 ∨ t = 110) :
    ((Nat.digits 10 (10 ^ r + t)).count 1 = 3 ∧
      ∀ d ∈ Nat.digits 10 (10 ^ r + t), d = 0 ∨ d = 1) ∧
    (Nat.digits 10 (10 ^ r + t)).count 0 = r - 2 := by
  have ht1000 : t < 1000 := by rcases ht with rfl | rfl | rfl <;> decide
  refine ⟨(good_pow_add_short_iff hr ht1000).mpr ht, ?_⟩
  rw [count_zeros_pow_add_short hr ht1000]
  rcases ht with rfl | rfl | rfl <;>
    change 1 + (r - 3) = r - 2 <;> omega

/-- If all three binary prefixes fail, no squarefree candidate can fit in the
rest of the three-digit suffix window with enough ones. The suffix ranges over
111 through 999, independently of the decimal length. -/
def H1 : Prop := ∀ r : ℕ, 3 ≤ r →
  ¬ Squarefree (10 ^ r + 11) → ¬ Squarefree (10 ^ r + 101) →
  ¬ Squarefree (10 ^ r + 110) →
  ∀ t : ℕ, 111 ≤ t → t < 1000 → 2 ≤ (Nat.digits 10 t).count 1 →
    ¬ Squarefree (10 ^ r + t)

/-- Beyond the three-digit window, only competitors for which all three early
binary prefixes fail need a separate squarefree binary predecessor. -/
def H2 : Prop := ∀ v : ℕ,
  let r := (Nat.digits 10 v).count 0 + 3
  10 ^ r + 1000 ≤ v → Squarefree v → 3 ≤ (Nat.digits 10 v).count 1 →
  (¬ ((Nat.digits 10 v).count 1 = 3 ∧ ∀ d ∈ Nat.digits 10 v, d = 0 ∨ d = 1)) →
  ¬ Squarefree (10 ^ r + 11) → ¬ Squarefree (10 ^ r + 101) →
  ¬ Squarefree (10 ^ r + 110) →
  ∃ w < v, Squarefree w ∧ (Nat.digits 10 w).count 1 = 3 ∧
    (∀ d ∈ Nat.digits 10 w, d = 0 ∨ d = 1) ∧
    (Nat.digits 10 v).count 0 < (Nat.digits 10 w).count 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086818.main := by
  intro h1 h2
  apply sufficient_witness
  intro v _ hfree hones hbad
  let r := (Nat.digits 10 v).count 0 + 3
  have hr : 3 ≤ r := by dsimp [r]; omega
  have hprefix : 10 ^ r ≤ v := bad_at_least_ten_pow hones hbad
  have hstrict : 10 ^ r + 110 < v := by
    by_contra! hle
    let t := v - 10 ^ r
    have ht : t < 111 := by dsimp [t]; omega
    have he : v = 10 ^ r + t := by dsimp [t]; omega
    rw [he] at hones
    have htgood := small_offset_of_three_ones hr ht hones
    have hwgood := binary_prefix hr htgood
    exact hbad (he ▸ hwgood.1)
  have build (t : ℕ) (ht : t = 11 ∨ t = 101 ∨ t = 110) (h : Squarefree (10 ^ r + t)) :
      ∃ w < v, Squarefree w ∧ (Nat.digits 10 w).count 1 = 3 ∧
        (∀ d ∈ Nat.digits 10 w, d = 0 ∨ d = 1) ∧
        (Nat.digits 10 v).count 0 < (Nat.digits 10 w).count 0 := by
    obtain ⟨⟨hcount, hdigits⟩, hzeros⟩ := binary_prefix hr ht
    refine ⟨10 ^ r + t, ?_, h, hcount, hdigits, ?_⟩
    · rcases ht with rfl | rfl | rfl <;> omega
    · have hneed : (Nat.digits 10 v).count 0 = r - 3 := by dsimp [r]; omega
      rw [hzeros, hneed]
      omega
  by_cases h11 : Squarefree (10 ^ r + 11)
  · exact build 11 (Or.inl rfl) h11
  by_cases h101 : Squarefree (10 ^ r + 101)
  · exact build 101 (Or.inr (Or.inl rfl)) h101
  by_cases h110 : Squarefree (10 ^ r + 110)
  · exact build 110 (Or.inr (Or.inr rfl)) h110
  by_cases hlate : 10 ^ r + 1000 ≤ v
  · exact h2 v hlate hfree hones hbad h11 h101 h110
  · let t := v - 10 ^ r
    have ht : 111 ≤ t := by dsimp [t]; omega
    have hsmall : t < 1000 := by dsimp [t]; omega
    have he : v = 10 ^ r + t := by dsimp [t]; omega
    have htwo : 2 ≤ (Nat.digits 10 t).count 1 := by
      rw [he, prefix_ones hr hsmall] at hones
      omega
    exact False.elim (h1 r hr h11 h101 h110 t ht hsmall htwo (he ▸ hfree))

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

/-- Both conditions also follow from the original assertion. -/
private theorem arithmetic_conditions_of_main (shape : type_of% @OMA.S_oeis_a086818.main) :
    H1 ∧ H2 := by
  constructor
  · intro r hr h11 h101 h110 t ht hsmall htwo hfree
    have htpos : 0 < 10 ^ r := by positivity
    have habove : 111 < 10 ^ r + t := by omega
    have hones : 3 ≤ (Nat.digits 10 (10 ^ r + t)).count 1 := by
      rw [prefix_ones hr hsmall]
      omega
    have hbad : ¬ ((Nat.digits 10 (10 ^ r + t)).count 1 = 3 ∧
        ∀ d ∈ Nat.digits 10 (10 ^ r + t), d = 0 ∨ d = 1) := by
      rintro ⟨hone, hbinary⟩
      rcases good_offset_of_binary hr hsmall hone hbinary with ht' | ht' | ht' <;> omega
    obtain ⟨w, hlt, hw, hone, hbinary, hzeros⟩ := necessary_witness shape habove hfree hones hbad
    have hlen := binary_length _ hbinary
    have hzero := count_zeros_pow_add_short_le hr hsmall
    have hlarger : 10 ^ r ≤ w := (Nat.lt_digits_length_iff (show 1 < 10 by decide) w).mp (by omega)
    let q := w - 10 ^ r
    have he : w = 10 ^ r + q := by dsimp [q]; omega
    have hq : q < 1000 := by dsimp [q]; omega
    rw [he] at hone hbinary hw
    rcases good_offset_of_binary hr hq hone hbinary with hq11 | hq101 | hq110
    · exact h11 (by simpa only [hq11] using hw)
    · exact h101 (by simpa only [hq101] using hw)
    · exact h110 (by simpa only [hq110] using hw)
  · intro v
    dsimp only
    intro hlater hfree hones hbad _ _ _
    have hlower : 1000 ≤ v := (Nat.le_add_left 1000 _).trans hlater
    exact necessary_witness shape (by omega) hfree hones hbad

end OMA.R_oeis_a086818_R1
