import OMAStatements.S_arxiv_2501_15978
import Mathlib

namespace OMA.S_arxiv_2501_15978

private lemma numFixed_add_support_card {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    numFixed σ + σ.support.card = n := by
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => σ j = j) σ.support := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1
    rw [Equiv.Perm.mem_support] at hx2
    exact hx2 hx1
  have hunion : (Finset.univ.filter fun j : Fin n => σ j = j) ∪ σ.support = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.Perm.mem_support, iff_true]
    exact eq_or_ne (σ x) x
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

private lemma involution_cycleType {n : ℕ} (τ : Equiv.Perm (Fin n)) (hτ : τ * τ = 1) :
    ∀ m ∈ τ.cycleType, m = 2 := by
  intro m hm
  have hgt : 1 < m := Equiv.Perm.one_lt_of_mem_cycleType hm
  have hdvd1 : m ∣ orderOf τ := Equiv.Perm.dvd_of_mem_cycleType hm
  have hpow : τ ^ 2 = 1 := by rw [sq, hτ]
  have hdvd2 : orderOf τ ∣ 2 := orderOf_dvd_of_pow_eq_one hpow
  have hdvd : m ∣ 2 := dvd_trans hdvd1 hdvd2
  have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma involution_support_card {n : ℕ} (τ : Equiv.Perm (Fin n)) (hτ : τ * τ = 1) :
    τ.support.card = 2 * τ.cycleType.card := by
  rw [← Equiv.Perm.sum_cycleType]
  have hrep : τ.cycleType = Multiset.replicate τ.cycleType.card 2 := by
    rw [Multiset.eq_replicate]
    exact ⟨rfl, involution_cycleType τ hτ⟩
  conv_lhs => rw [hrep]
  simp [mul_comm]

private lemma involution_sign {n : ℕ} (τ : Equiv.Perm (Fin n)) (hτ : τ * τ = 1) :
    Equiv.Perm.sign τ = (-1 : ℤˣ) ^ τ.cycleType.card := by
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType, involution_support_card τ hτ]
  have h3 : 2 * τ.cycleType.card + τ.cycleType.card = τ.cycleType.card + 2 * τ.cycleType.card := by
    omega
  rw [h3, pow_add, pow_mul]
  norm_num

private lemma multiset_sum_add_card_mod_two (s : Multiset ℕ) :
    (s.sum + s.card) % 2 = (s.filter Even).card % 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Multiset.filter_cons]
    split_ifs with ha
    · rw [Multiset.card_add, Multiset.card_singleton]
      rcases ha with ⟨r, rfl⟩
      omega
    · rw [zero_add]
      rw [Nat.not_even_iff_odd] at ha
      rcases ha with ⟨r, rfl⟩
      omega

private lemma neg_one_pow_eq_iff_mod_two {a b : ℕ} :
    (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b ↔ a % 2 = b % 2 := by
  constructor
  · intro h
    have hval := congrArg Units.val h
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hval
    have hev : ∀ k : ℕ, (-1 : ℤ) ^ (2 * k) = 1 := fun k => by rw [pow_mul]; norm_num
    have hodd : ∀ k : ℕ, (-1 : ℤ) ^ (2 * k + 1) = -1 := fun k => by
      rw [pow_succ, hev]; norm_num
    rcases Nat.even_or_odd a with ⟨ra, hra⟩ | ⟨ra, hra⟩ <;>
      rcases Nat.even_or_odd b with ⟨rb, hrb⟩ | ⟨rb, hrb⟩
    · omega
    · rw [hra, ← two_mul, hrb, hev, hodd] at hval
      norm_num at hval
    · rw [hra, hrb, ← two_mul, hev, hodd] at hval
      norm_num at hval
    · omega
  · intro h
    have ha : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
    have hb : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
    rw [ha, hb, h, pow_add, pow_add, pow_mul, pow_mul]
    norm_num

private lemma card_filter_even_cycleType {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ.cycleType.filter Even).card =
      ∑ i ∈ Finset.Icc 1 n, σ.partition.parts.count (2 * i) := by
  have hcount : ∀ i ∈ Finset.Icc 1 n,
      σ.partition.parts.count (2 * i) = σ.cycleType.count (2 * i) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Equiv.Perm.parts_partition, Multiset.count_add, Multiset.count_replicate]
    have hne : 1 ≠ 2 * i := by omega
    simp [hne]
  rw [Finset.sum_congr rfl hcount]
  have hsub : ∀ m ∈ σ.cycleType.filter Even, m ∈ (Finset.Icc 1 n).image (fun i => 2 * i) := by
    intro m hm
    rw [Multiset.mem_filter] at hm
    rcases hm with ⟨hm_ct, hm_even⟩
    have hgt : 1 < m := Equiv.Perm.one_lt_of_mem_cycleType hm_ct
    have hle : m ≤ n := by
      have h1 : m ≤ σ.cycleType.sum := Multiset.le_sum_of_mem hm_ct
      have h2 : σ.cycleType.sum ≤ Fintype.card (Fin n) := σ.sum_cycleType_le
      simpa using h1.trans h2
    rcases hm_even with ⟨r, rfl⟩
    rw [Finset.mem_image]
    refine ⟨r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hcard_eq : (σ.cycleType.filter Even).card =
      ∑ m ∈ (Finset.Icc 1 n).image (fun i => 2 * i), (σ.cycleType.filter Even).count m := by
    rw [← Multiset.toFinset_sum_count_eq (σ.cycleType.filter Even)]
    apply Finset.sum_subset
    · intro m hm
      rw [Multiset.mem_toFinset] at hm
      exact hsub m hm
    · intro m _ hm_not
      rw [Multiset.mem_toFinset] at hm_not
      exact Multiset.count_eq_zero.mpr hm_not
  rw [hcard_eq, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Multiset.count_filter_of_pos (even_two_mul i)]
  · intro a _ b _ hab
    dsimp only at hab
    omega

private lemma solution_aux : type_of% @OMA.S_arxiv_2501_15978.main := by
  intro n τR τG τB hR hG hB _
  set σ := τR * τG * τB
  set cR := τR.cycleType.card
  set cG := τG.cycleType.card
  set cB := τB.cycleType.card
  set E := ∑ i ∈ Finset.Icc 1 n, mu τR τG τB (2 * i)
  have hsign1 : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (cR + cG + cB) := by
    simp only [σ, map_mul, involution_sign τR hR, involution_sign τG hG, involution_sign τB hB,
      pow_add, cR, cG, cB]
  have hsign2 : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ E := by
    rw [Equiv.Perm.sign_of_cycleType, neg_one_pow_eq_iff_mod_two]
    rw [multiset_sum_add_card_mod_two, card_filter_even_cycleType]
    rfl
  have hmod : (cR + cG + cB) % 2 = E % 2 := by
    rw [← neg_one_pow_eq_iff_mod_two, ← hsign1, hsign2]
  have hfixR : (n : ℤ) - (numFixed τR : ℤ) = 2 * (cR : ℤ) := by
    have h1 := numFixed_add_support_card τR
    have h2 := involution_support_card τR hR
    omega
  have hfixG : (n : ℤ) - (numFixed τG : ℤ) = 2 * (cG : ℤ) := by
    have h1 := numFixed_add_support_card τG
    have h2 := involution_support_card τG hG
    omega
  have hfixB : (n : ℤ) - (numFixed τB : ℤ) = 2 * (cB : ℤ) := by
    have h1 := numFixed_add_support_card τB
    have h2 := involution_support_card τB hB
    omega
  have hLHS : 3 * (n : ℤ) - (k τR τG τB : ℤ) = 2 * ((cR + cG + cB : ℕ) : ℤ) := by
    unfold k
    push_cast
    linarith
  have hRHS : 2 * ∑ i ∈ Finset.Icc 1 n, (mu τR τG τB (2 * i) : ℤ) = 2 * (E : ℤ) := by
    simp [E]
  rw [hLHS, hRHS, Int.modEq_iff_dvd]
  have h2dvd : (2 : ℤ) ∣ (E : ℤ) - ((cR + cG + cB : ℕ) : ℤ) := by
    omega
  rcases h2dvd with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  linarith

end OMA.S_arxiv_2501_15978

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_15978.main :=
  OMA.S_arxiv_2501_15978.solution_aux
