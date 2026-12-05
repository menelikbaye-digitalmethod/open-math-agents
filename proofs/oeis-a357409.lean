import OMAStatements.S_oeis_a357409

open Finset

-- Problem: A357409: a(n) is the maximum number of positive numbers in a set of n consecutive positive or negative odd numbers such that the number of pairs that add to a power of 2 is maximal
-- Upstream: statements/oeis-a357409.lean (declaration OMA.S_oeis_a357409.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)

/-!
Disproof of the conjecture in OEIS A357409 (Thomas Scheuerle, Sep 26 2022):
a(n) = A274089(n) + 2^t - 1.
Counterexample: n = 57. There A274089(57) = 31 and t = 1, so the conjecture predicts 32. But
the 57 consecutive odd numbers -47, -45, ..., 65 have 146 pairs summing to a power of 2, no set
of 57 consecutive odd numbers has more, and 33 of these numbers are positive. So a(57) >= 33.
(In fact a(57) = 33, which is the value in the data of the OEIS entry itself.)

Proof of the bound 146. The sum of the members of index i < j of the set starting at s is
2(s + i + j), so a pair counts when s + i + j is a power of 2. The number of pairs i < j < 57
with i + j = c is at most g(c) = (c-1)/2 + 1 - max(0, c-56). For -110 <= s <= 110 only the powers
2^0, ..., 2^7 can occur, and the sum of g(2^e - s) over them is at most 146 (a finite check).
For s > 110 all pairs have the same sum, so there are at most 57; for s < -110 there are none.
AI-assisted (Claude).
-/

namespace OMA.P_oeis_a357409

open OMA.S_oeis_a357409

def Ffin (c : ℤ) : Finset (ℕ × ℕ) :=
  (range 57 ×ˢ range 57).filter
    (fun p => p.1 < p.2 ∧ (p.1 : ℤ) + (p.2 : ℤ) = c)

def g (c : ℤ) : ℕ := ((c - 1) / 2 + 1 - max 0 (c - 56)).toNat

lemma Ffin_card_le (c : ℤ) : (Ffin c).card ≤ g c := by
  have h : (Ffin c).card ≤ (Icc (max 0 (c - 56)) ((c - 1) / 2)).card := by
    apply card_le_card_of_injOn (fun p => (p.1 : ℤ))
    · intro p
      simp only [Ffin, mem_coe, mem_filter, mem_product, mem_range,
        mem_Icc]
      rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨max_le (by omega) (by omega), by omega⟩
    · intro p
      simp only [Ffin, coe_filter, mem_product, mem_range,
        Set.mem_ofPred_eq]
      intro h q h' hpq
      have hpq' : (p.1 : ℤ) = (q.1 : ℤ) := hpq
      exact Prod.ext (by omega) (by omega)
  rw [Int.card_Icc] at h
  exact h

set_option maxRecDepth 100000 in
lemma gsum_le : ∀ k : ℕ, k < 221 →
    ∑ e ∈ range 8, g (2 ^ e - ((k : ℤ) - 110)) ≤ 146 := by
  decide

lemma pair_le_mid (s : ℤ) (h1 : -110 ≤ s) (h2 : s ≤ 110) : pairCount s 57 ≤ 146 := by
  have hsub : {p : ℕ × ℕ | p.1 < p.2 ∧ p.2 < 57 ∧
      ∃ m : ℕ, (s + 2 * (p.1 : ℤ)) + (s + 2 * (p.2 : ℤ)) = 2 ^ m} ⊆
      (((range 8).biUnion (fun e => Ffin (2 ^ e - s)) : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)) := by
    intro p
    simp only [mem_coe, mem_biUnion, Ffin, mem_filter, mem_product,
      mem_range, Set.mem_ofPred_eq]
    obtain ⟨i, j⟩ := p
    rintro ⟨hij, hj, m, hm⟩
    simp only at hij hj hm ⊢
    obtain _ | k := m
    · rw [pow_zero] at hm
      omega
    · rw [pow_succ] at hm
      have hk : k < 8 := by
        by_contra hk
        have h8 : (2 : ℤ) ^ 8 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h8
        omega
      exact ⟨k, hk, ⟨by omega, hj⟩, hij, by omega⟩
  have hk : (s + 110).toNat < 221 := by omega
  have hs : (((s + 110).toNat : ℕ) : ℤ) - 110 = s := by omega
  have hg := gsum_le _ hk
  rw [hs] at hg
  calc pairCount s 57
      ≤ Set.ncard (((range 8).biUnion (fun e => Ffin (2 ^ e - s)) : Finset (ℕ × ℕ)) :
          Set (ℕ × ℕ)) := Set.ncard_le_ncard hsub (finite_toSet _)
    _ = ((range 8).biUnion (fun e => Ffin (2 ^ e - s))).card := Set.ncard_coe_finset _
    _ ≤ ∑ e ∈ range 8, (Ffin (2 ^ e - s)).card := card_biUnion_le
    _ ≤ ∑ e ∈ range 8, g (2 ^ e - s) := sum_le_sum (fun e _ => Ffin_card_le _)
    _ ≤ 146 := hg

lemma pair_le_high (s : ℤ) (h : 110 < s) : pairCount s 57 ≤ 146 := by
  have key : ∀ (i j i' j' m m' : ℕ), i < j → j < 57 → i' < j' → j' < 57 →
      (s + 2 * (i : ℤ)) + (s + 2 * (j : ℤ)) = 2 ^ m →
      (s + 2 * (i' : ℤ)) + (s + 2 * (j' : ℤ)) = 2 ^ m' → ¬ m < m' := by
    intro i j i' j' m m' hij hj hij' hj' hm hm' hlt
    have h2 : (2 : ℤ) ^ (m + 1) ≤ 2 ^ m' := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at h2
    omega
  have hle : pairCount s 57 ≤ Set.ncard ((range 57 : Finset ℕ) : Set ℕ) := by
    apply Set.ncard_le_ncard_of_injOn (fun p : ℕ × ℕ => p.1)
    · rintro ⟨i, j⟩ ⟨hij, hj, -⟩
      simp only at hij hj
      simp only [coe_range, Set.mem_Iio]
      omega
    · rintro ⟨i, j⟩ ⟨hij, hj, m, hm⟩ ⟨i', j'⟩ ⟨hij', hj', m', hm'⟩ heq
      simp only at hij hj hm hij' hj' hm' heq
      have e1 := key i j i' j' m m' hij hj hij' hj' hm hm'
      have e2 := key i' j' i j m' m hij' hj' hij hj hm' hm
      have e : m = m' := by omega
      subst e
      subst heq
      exact Prod.ext rfl (by simp only; omega)
  rw [Set.ncard_coe_finset, card_range] at hle
  omega

lemma pair_le_low (s : ℤ) (h : s < -110) : pairCount s 57 ≤ 146 := by
  have he : {p : ℕ × ℕ | p.1 < p.2 ∧ p.2 < 57 ∧
      ∃ m : ℕ, (s + 2 * (p.1 : ℤ)) + (s + 2 * (p.2 : ℤ)) = 2 ^ m} = ∅ := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hij, hj, m, hm⟩
    have hp : (0 : ℤ) < 2 ^ m := by positivity
    omega
  unfold pairCount
  rw [he, Set.ncard_empty]
  omega

lemma pair_le (s : ℤ) : pairCount s 57 ≤ 146 := by
  rcases lt_or_ge s (-110) with h | h
  · exact pair_le_low s h
  · rcases le_or_gt s 110 with h' | h'
    · exact pair_le_mid s h h'
    · exact pair_le_high s h'

def T : Finset (ℕ × ℕ) :=
  (range 57 ×ˢ range 57).filter
    (fun p => p.1 < p.2 ∧ (p.1 + p.2 = 48 ∨ p.1 + p.2 = 49 ∨ p.1 + p.2 = 51 ∨ p.1 + p.2 = 55 ∨
      p.1 + p.2 = 63 ∨ p.1 + p.2 = 79 ∨ p.1 + p.2 = 111))

set_option maxRecDepth 100000 in
lemma T_card : T.card = 146 := by
  decide

lemma pair_47 : 146 ≤ pairCount (-47) 57 := by
  have hsub : (T : Set (ℕ × ℕ)) ⊆ {p : ℕ × ℕ | p.1 < p.2 ∧ p.2 < 57 ∧
      ∃ m : ℕ, ((-47 : ℤ) + 2 * (p.1 : ℤ)) + (-47 + 2 * (p.2 : ℤ)) = 2 ^ m} := by
    intro p
    simp only [T, coe_filter, mem_product, mem_range,
      Set.mem_ofPred_eq]
    obtain ⟨i, j⟩ := p
    rintro ⟨⟨h1, h2⟩, h3, h4⟩
    simp only at h1 h2 h3 h4 ⊢
    refine ⟨h3, h2, ?_⟩
    rcases h4 with h | h | h | h | h | h | h
    · exact ⟨1, by norm_num; omega⟩
    · exact ⟨2, by norm_num; omega⟩
    · exact ⟨3, by norm_num; omega⟩
    · exact ⟨4, by norm_num; omega⟩
    · exact ⟨5, by norm_num; omega⟩
    · exact ⟨6, by norm_num; omega⟩
    · exact ⟨7, by norm_num; omega⟩
  have hfin : {p : ℕ × ℕ | p.1 < p.2 ∧ p.2 < 57 ∧
      ∃ m : ℕ, ((-47 : ℤ) + 2 * (p.1 : ℤ)) + (-47 + 2 * (p.2 : ℤ)) = 2 ^ m}.Finite := by
    apply Set.Finite.subset (finite_toSet (range 57 ×ˢ range 57))
    intro p
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio,
      Set.mem_ofPred_eq]
    rintro ⟨hij, hj, -⟩
    omega
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, T_card] at this
  exact this

lemma pos_le (s : ℤ) (n : ℕ) : posCount s n ≤ n := by
  have h : {i : ℕ | i < n ∧ 0 < s + 2 * (i : ℤ)} ⊆ ((range n : Finset ℕ) : Set ℕ) := by
    rintro i ⟨hi, -⟩
    simpa using hi
  have := Set.ncard_le_ncard h (finite_toSet _)
  rw [Set.ncard_coe_finset, card_range] at this
  exact this

lemma pos_47 : posCount (-47) 57 = 33 := by
  have h : {i : ℕ | i < 57 ∧ 0 < (-47 : ℤ) + 2 * (i : ℤ)} =
      ((Icc 24 56 : Finset ℕ) : Set ℕ) := by
    ext i
    simp only [Set.mem_ofPred_eq, coe_Icc, Set.mem_Icc]
    omega
  unfold posCount
  rw [h, Set.ncard_coe_finset]
  decide

lemma a57 : 33 ≤ a 57 := by
  unfold a
  apply le_csSup
  · refine ⟨57, ?_⟩
    rintro c ⟨s, -, -, rfl⟩
    exact pos_le s 57
  · exact ⟨-47, ⟨-24, by norm_num⟩, fun s' _ => (pair_le s').trans pair_47, pos_47⟩

lemma mult_pos (j : ℕ) : 1 ≤ mult j := by
  unfold mult
  split_ifs <;> omega

lemma mult_two (j : ℕ) (hj : j ≤ 31) (hn : j ∉ ({1, 2, 4, 8, 16} : Finset ℕ)) : mult j = 2 := by
  unfold mult
  rw [if_neg]
  rintro ⟨k, rfl⟩
  have hk : k < 5 := by
    by_contra hk
    have h5 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hn

lemma A57 : A274089 57 ≤ 31 := by
  unfold A274089
  apply Nat.sInf_le
  have h1 : ∑ j ∈ Icc 1 31, (if j ∈ ({1, 2, 4, 8, 16} : Finset ℕ) then 1 else 2) ≤
      ∑ j ∈ Icc 1 31, mult j := by
    apply sum_le_sum
    intro j hj
    split_ifs with h
    · exact mult_pos j
    · exact (mult_two j (Finset.mem_Icc.mp hj).2 h).ge
  have h2 : ∑ j ∈ Icc 1 31, (if j ∈ ({1, 2, 4, 8, 16} : Finset ℕ) then 1 else 2) = 57 := by
    decide
  show 57 ≤ ∑ j ∈ Icc 1 31, mult j
  omega

lemma t57 : t 57 ≤ 1 := by
  have hsub : {k : ℕ | 0 < k ∧ (2 : ℤ) ^ (2 * (k + 1) + 1) - 2 ^ (k + 1) - 1 ≤ ((57 : ℕ) : ℤ)} ⊆
      ({1} : Set ℕ) := by
    rintro k ⟨hk, h⟩
    by_contra hne
    have hk2 : 2 ≤ k := by
      simp only [Set.mem_singleton_iff] at hne
      omega
    have h8 : (2 : ℤ) ^ 3 ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have e : (2 : ℤ) ^ (2 * (k + 1) + 1) = 2 * (2 ^ (k + 1)) ^ 2 := by ring
    rw [e] at h
    norm_num at h8 h
    nlinarith
  have := Set.ncard_le_ncard hsub (Set.finite_singleton _)
  rw [Set.ncard_singleton] at this
  exact this

end OMA.P_oeis_a357409

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357409.main) := by
  intro h
  have h1 := h 57 (by norm_num)
  have h2 := OMA.P_oeis_a357409.a57
  have h3 := OMA.P_oeis_a357409.A57
  have h4 := OMA.P_oeis_a357409.t57
  have h5 : 2 ^ OMA.S_oeis_a357409.t 57 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) h4
  omega
