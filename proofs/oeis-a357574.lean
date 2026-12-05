import OMAStatements.S_oeis_a357574

open OMA.S_oeis_a357574

namespace OEISA357574

private noncomputable def f (n : ℕ) (L : ℤ) : ℕ :=
  pairCount (2 * L + 1) n

private def powFinset (A B : ℤ) : Finset ℕ :=
  (Finset.range (B.toNat + 1)).filter fun m => A ≤ (2 : ℤ) ^ m ∧ (2 : ℤ) ^ m ≤ B

private def powCount (A B : ℤ) : ℕ :=
  (powFinset A B).card

private lemma mem_powFinset {A B : ℤ} {m : ℕ} :
    m ∈ powFinset A B ↔ A ≤ (2 : ℤ) ^ m ∧ (2 : ℤ) ^ m ≤ B := by
  simp only [powFinset, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro ⟨_, hB⟩
  have hlt : (m : ℤ) < (2 : ℤ) ^ m := by
    exact_mod_cast Nat.lt_two_pow_self (n := m)
  omega

private lemma powCount_ge_Icc {A B : ℤ} {a b : ℕ}
    (ha : A ≤ (2 : ℤ) ^ a) (hb : (2 : ℤ) ^ b ≤ B) :
    b + 1 - a ≤ powCount A B := by
  have hsub : Finset.Icc a b ⊆ powFinset A B := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [mem_powFinset]
    have h1 : (2 : ℤ) ^ a ≤ (2 : ℤ) ^ m := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hm.1
    have h2 : (2 : ℤ) ^ m ≤ (2 : ℤ) ^ b := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hm.2
    omega
  calc
    b + 1 - a = (Finset.Icc a b).card := (Nat.card_Icc a b).symm
    _ ≤ powCount A B := Finset.card_le_card hsub

private lemma powCount_le_Ico {A B : ℤ} {a b : ℕ}
    (ha : ∀ m < a, (2 : ℤ) ^ m < A) (hb : B < (2 : ℤ) ^ b) :
    powCount A B ≤ b - a := by
  have hsub : powFinset A B ⊆ Finset.Ico a b := by
    intro m hm
    rw [mem_powFinset] at hm
    rw [Finset.mem_Ico]
    constructor
    · by_contra hlt
      push Not at hlt
      have := ha m hlt
      omega
    · by_contra hge
      push Not at hge
      have hpow : (2 : ℤ) ^ b ≤ (2 : ℤ) ^ m := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hge
      omega
  calc
    powCount A B ≤ (Finset.Ico a b).card := Finset.card_le_card hsub
    _ = b - a := Nat.card_Ico a b

private lemma powCount_eq_of_le_one {A : ℤ} {b : ℕ} (hA : A ≤ 1) :
    powCount A ((2 : ℤ) ^ b - 1) = b := by
  have heq : powFinset A ((2 : ℤ) ^ b - 1) = Finset.range b := by
    ext m
    rw [mem_powFinset, Finset.mem_range]
    constructor
    · intro ⟨_, hle⟩
      by_contra hge
      push Not at hge
      have hpow : (2 : ℤ) ^ b ≤ (2 : ℤ) ^ m := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hge
      omega
    · intro hlt
      have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ m := by
        exact_mod_cast Nat.one_le_pow m 2 (by norm_num)
      have h2 : (2 : ℤ) ^ m < (2 : ℤ) ^ b := by
        exact_mod_cast Nat.pow_lt_pow_right (by norm_num) hlt
      omega
  rw [powCount, heq, Finset.card_range]

private lemma powCount_eq_zero_of_le_zero {A B : ℤ} (hB : B ≤ 0) :
    powCount A B = 0 := by
  rw [powCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro m hm
  rw [mem_powFinset] at hm
  have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ m := by
    exact_mod_cast Nat.one_le_pow m 2 (by norm_num)
  omega

private lemma powCount_le_one {A B : ℤ} (hB : B < 2 * A) :
    powCount A B ≤ 1 := by
  rw [powCount, Finset.card_le_one]
  intro m1 hm1 m2 hm2
  rw [mem_powFinset] at hm1 hm2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : m1 + 1 ≤ m2 := hlt
    have hpow : (2 : ℤ) ^ (m1 + 1) ≤ (2 : ℤ) ^ m2 := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hstep
    rw [pow_succ'] at hpow
    omega
  · have hstep : m2 + 1 ≤ m1 := hgt
    have hpow : (2 : ℤ) ^ (m2 + 1) ≤ (2 : ℤ) ^ m1 := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hstep
    rw [pow_succ'] at hpow
    omega

private lemma powCount_succ_two_mul {n : ℕ} (hn : 1 ≤ n) :
    powCount ((n : ℤ) + 1) (2 * (n : ℤ)) = 1 := by
  have hle : powCount ((n : ℤ) + 1) (2 * (n : ℤ)) ≤ 1 :=
    powCount_le_one (by omega)
  have hge : 1 ≤ powCount ((n : ℤ) + 1) (2 * (n : ℤ)) := by
    let m := Nat.log 2 (2 * n)
    have h1 : 2 ^ m ≤ 2 * n := Nat.pow_log_le_self 2 (by omega)
    have h2 : 2 * n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (2 * n)
    rw [pow_succ'] at h2
    have hmem : m ∈ powFinset ((n : ℤ) + 1) (2 * (n : ℤ)) := by
      rw [mem_powFinset]
      have h1' : (2 : ℤ) ^ m ≤ 2 * (n : ℤ) := by exact_mod_cast h1
      have h2' : 2 * (n : ℤ) < 2 * (2 : ℤ) ^ m := by exact_mod_cast h2
      omega
    exact Finset.one_le_card.mpr ⟨m, hmem⟩
  omega

private lemma powCount_split {A C B : ℤ} (hAC : A ≤ C) (hCB : C ≤ B + 1) :
    powCount A B = powCount A (C - 1) + powCount C B := by
  unfold powCount
  have hunion : powFinset A B = powFinset A (C - 1) ∪ powFinset C B := by
    ext m
    simp only [Finset.mem_union, mem_powFinset]
    omega
  have hdisj : Disjoint (powFinset A (C - 1)) (powFinset C B) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [mem_powFinset] at hm1 hm2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma odd_sum_pow_iff {L : ℤ} {i j : ℕ} :
    (∃ r : ℕ, (2 * L + 1 + 2 * (i : ℤ)) + (2 * L + 1 + 2 * (j : ℤ)) = (2 : ℤ) ^ r) ↔
      ∃ m : ℕ, 2 * L + (i : ℤ) + (j : ℤ) + 1 = (2 : ℤ) ^ m := by
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | zero =>
      simp only [pow_zero] at hr
      omega
    | succ m =>
      rw [pow_succ'] at hr
      exact ⟨m, by omega⟩
  · rintro ⟨m, hm⟩
    refine ⟨m + 1, ?_⟩
    rw [pow_succ']
    omega

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    s.card = (s.filter p).card + (s.filter fun x => ¬ p x).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2 h1.2

private lemma f_succ_same (n : ℕ) (L : ℤ) :
    f (n + 1) L = f n L + powCount (2 * L + (n : ℤ) + 1) (2 * L + 2 * (n : ℤ)) := by
  unfold f pairCount
  let P : ℕ × ℕ → Prop := fun p => p.1 < p.2 ∧
    ∃ r : ℕ, (2 * L + 1 + 2 * (p.1 : ℤ)) + (2 * L + 1 + 2 * (p.2 : ℤ)) = (2 : ℤ) ^ r
  classical
  let S := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter P
  let S1 := S.filter fun p => p.2 < n
  let S2 := S.filter fun p => ¬ p.2 < n
  have hpart : S.card = S1.card + S2.card := card_filter_add_not S (fun p => p.2 < n)
  have hS1 : S1 = (Finset.range n ×ˢ Finset.range n).filter P := by
    ext ⟨i, j⟩
    simp only [S1, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, P]
    constructor
    · rintro ⟨⟨⟨_, _⟩, hij, hr⟩, hjn⟩
      exact ⟨⟨by omega, hjn⟩, hij, hr⟩
    · rintro ⟨⟨hin, hjn⟩, hij, hr⟩
      exact ⟨⟨⟨by omega, by omega⟩, hij, hr⟩, hjn⟩
  have hS2 : S2.card = powCount (2 * L + (n : ℤ) + 1) (2 * L + 2 * (n : ℤ)) := by
    unfold powCount
    refine Finset.card_bij (fun p _ => Nat.log 2 (2 * L + (p.1 : ℤ) + (n : ℤ) + 1).toNat) ?_ ?_ ?_
    · intro ⟨i, j⟩ hmem
      simp only [S2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, P] at hmem
      obtain ⟨⟨⟨hin, hjn1⟩, hij, hr⟩, hjge⟩ := hmem
      have hjn : j = n := by omega
      subst j
      obtain ⟨m, hm⟩ := odd_sum_pow_iff.mp hr
      have htoNat : (2 * L + (i : ℤ) + (n : ℤ) + 1).toNat = 2 ^ m := by
        rw [hm]
        exact_mod_cast Int.toNat_natCast (2 ^ m)
      rw [htoNat, Nat.log_pow (by norm_num), mem_powFinset]
      omega
    · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
      simp only [S2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, P] at h1 h2
      obtain ⟨⟨⟨_, _⟩, _, hr1⟩, _⟩ := h1
      obtain ⟨⟨⟨_, _⟩, _, hr2⟩, _⟩ := h2
      have hj1 : j1 = n := by omega
      have hj2 : j2 = n := by omega
      subst j1; subst j2
      obtain ⟨m1, hm1⟩ := odd_sum_pow_iff.mp hr1
      obtain ⟨m2, hm2⟩ := odd_sum_pow_iff.mp hr2
      have htn1 : (2 * L + (i1 : ℤ) + (n : ℤ) + 1).toNat = 2 ^ m1 := by
        rw [hm1]; exact_mod_cast Int.toNat_natCast (2 ^ m1)
      have htn2 : (2 * L + (i2 : ℤ) + (n : ℤ) + 1).toNat = 2 ^ m2 := by
        rw [hm2]; exact_mod_cast Int.toNat_natCast (2 ^ m2)
      rw [htn1, htn2, Nat.log_pow (by norm_num), Nat.log_pow (by norm_num)] at heq
      subst heq
      have hi : i1 = i2 := by omega
      simp [hi]
    · intro m hm
      rw [mem_powFinset] at hm
      let i : ℕ := ((2 : ℤ) ^ m - (2 * L + (n : ℤ) + 1)).toNat
      have hi_eq : (i : ℤ) = (2 : ℤ) ^ m - (2 * L + (n : ℤ) + 1) := by
        exact Int.toNat_of_nonneg (by omega)
      have hin : i < n := by omega
      refine ⟨(i, n), ?_, ?_⟩
      · simp only [S2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, P]
        refine ⟨⟨⟨by omega, by omega⟩, hin, ?_⟩, by omega⟩
        exact odd_sum_pow_iff.mpr ⟨m, by omega⟩
      · have hsum : 2 * L + (i : ℤ) + (n : ℤ) + 1 = (2 : ℤ) ^ m := by omega
        have htn : (2 * L + (i : ℤ) + (n : ℤ) + 1).toNat = 2 ^ m := by
          rw [hsum]; exact_mod_cast Int.toNat_natCast (2 ^ m)
        rw [htn, Nat.log_pow (by norm_num)]
  show S.card = _
  rw [hpart, hS1, hS2]

private lemma f_succ_pred (n : ℕ) (L : ℤ) :
    f (n + 1) (L - 1) = f n L + powCount (2 * L) (2 * L + (n : ℤ) - 1) := by
  unfold f pairCount
  let P0 : ℕ × ℕ → Prop := fun p => p.1 < p.2 ∧
    ∃ r : ℕ, (2 * (L - 1) + 1 + 2 * (p.1 : ℤ)) + (2 * (L - 1) + 1 + 2 * (p.2 : ℤ)) = (2 : ℤ) ^ r
  let P1 : ℕ × ℕ → Prop := fun p => p.1 < p.2 ∧
    ∃ r : ℕ, (2 * L + 1 + 2 * (p.1 : ℤ)) + (2 * L + 1 + 2 * (p.2 : ℤ)) = (2 : ℤ) ^ r
  classical
  let S := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter P0
  let S1 := S.filter fun p => 0 < p.1
  let S2 := S.filter fun p => ¬ 0 < p.1
  have hpart : S.card = S1.card + S2.card := card_filter_add_not S (fun p => 0 < p.1)
  have hS1 : S1.card = ((Finset.range n ×ˢ Finset.range n).filter P1).card := by
    refine Finset.card_bij (fun p _ => (p.1 - 1, p.2 - 1)) ?_ ?_ ?_
    · intro ⟨i, j⟩ hmem
      simp only [S1, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, P0, P1] at hmem ⊢
      obtain ⟨⟨⟨hin, hjn⟩, hij, r, hr⟩, hi0⟩ := hmem
      refine ⟨⟨by omega, by omega⟩, by omega, r, ?_⟩
      have hi' : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
      have hj' : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
      omega
    · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
      simp only [S1, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, P0] at h1 h2
      have hfst : i1 - 1 = i2 - 1 := congrArg Prod.fst heq
      have hsnd : j1 - 1 = j2 - 1 := congrArg Prod.snd heq
      ext <;> omega
    · intro ⟨i, j⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, P1] at hmem
      obtain ⟨⟨hin, hjn⟩, hij, r, hr⟩ := hmem
      refine ⟨(i + 1, j + 1), ?_, by simp⟩
      simp only [S1, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, P0]
      refine ⟨⟨⟨by omega, by omega⟩, by omega, r, ?_⟩, by omega⟩
      push_cast
      omega
  have hS2 : S2.card = powCount (2 * L) (2 * L + (n : ℤ) - 1) := by
    unfold powCount
    refine Finset.card_bij (fun p _ => Nat.log 2 (2 * L + (p.2 : ℤ) - 1).toNat) ?_ ?_ ?_
    · intro ⟨i, j⟩ hmem
      simp only [S2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, P0] at hmem
      obtain ⟨⟨⟨_, hjn⟩, hij, hr⟩, hi0⟩ := hmem
      have hi : i = 0 := by omega
      subst hi
      obtain ⟨m, hm⟩ := odd_sum_pow_iff.mp hr
      have hsum : 2 * L + (j : ℤ) - 1 = (2 : ℤ) ^ m := by omega
      have htn : (2 * L + (j : ℤ) - 1).toNat = 2 ^ m := by
        rw [hsum]; exact_mod_cast Int.toNat_natCast (2 ^ m)
      rw [htn, Nat.log_pow (by norm_num), mem_powFinset]
      omega
    · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
      simp only [S2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, P0] at h1 h2
      obtain ⟨⟨⟨_, _⟩, _, hr1⟩, _⟩ := h1
      obtain ⟨⟨⟨_, _⟩, _, hr2⟩, _⟩ := h2
      have hi1 : i1 = 0 := by omega
      have hi2 : i2 = 0 := by omega
      subst hi1; subst hi2
      obtain ⟨m1, hm1⟩ := odd_sum_pow_iff.mp hr1
      obtain ⟨m2, hm2⟩ := odd_sum_pow_iff.mp hr2
      have hsum1 : 2 * L + (j1 : ℤ) - 1 = (2 : ℤ) ^ m1 := by omega
      have hsum2 : 2 * L + (j2 : ℤ) - 1 = (2 : ℤ) ^ m2 := by omega
      have htn1 : (2 * L + (j1 : ℤ) - 1).toNat = 2 ^ m1 := by
        rw [hsum1]; exact_mod_cast Int.toNat_natCast (2 ^ m1)
      have htn2 : (2 * L + (j2 : ℤ) - 1).toNat = 2 ^ m2 := by
        rw [hsum2]; exact_mod_cast Int.toNat_natCast (2 ^ m2)
      rw [htn1, htn2, Nat.log_pow (by norm_num), Nat.log_pow (by norm_num)] at heq
      subst heq
      have hj : j1 = j2 := by omega
      simp [hj]
    · intro m hm
      rw [mem_powFinset] at hm
      let j : ℕ := ((2 : ℤ) ^ m - (2 * L - 1)).toNat
      have hj_eq : (j : ℤ) = (2 : ℤ) ^ m - (2 * L - 1) := Int.toNat_of_nonneg (by omega)
      have hj1 : 1 ≤ j := by omega
      have hjn : j ≤ n := by omega
      refine ⟨(0, j), ?_, ?_⟩
      · simp only [S2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, P0]
        refine ⟨⟨⟨by omega, by omega⟩, by omega, ?_⟩, by omega⟩
        exact odd_sum_pow_iff.mpr ⟨m, by omega⟩
      · have hsum : 2 * L + (j : ℤ) - 1 = (2 : ℤ) ^ m := by omega
        have htn : (2 * L + (j : ℤ) - 1).toNat = 2 ^ m := by
          rw [hsum]; exact_mod_cast Int.toNat_natCast (2 ^ m)
        rw [htn, Nat.log_pow (by norm_num)]
  show S.card = _
  rw [hpart, hS1, hS2]

private lemma f_step_eq {n : ℕ} (hn : 1 ≤ n) (L : ℤ) :
    f n (L + 1) + powCount (2 * L + 2) (2 * L + (n : ℤ)) =
      f n L + powCount (2 * L + (n : ℤ) + 2) (2 * L + 2 * (n : ℤ)) := by
  have hR := f_succ_same n L
  have hL := f_succ_pred n (L + 1)
  simp only [add_sub_cancel_right] at hL
  have hA : powCount (2 * (L + 1)) (2 * (L + 1) + (n : ℤ) - 1) =
      powCount (2 * L + 2) (2 * L + (n : ℤ)) +
        powCount (2 * L + (n : ℤ) + 1) (2 * L + (n : ℤ) + 1) := by
    have heq : powCount (2 * (L + 1)) (2 * (L + 1) + (n : ℤ) - 1) =
        powCount (2 * L + 2) (2 * L + (n : ℤ) + 1) := by
      congr 1 <;> ring
    rw [heq]
    have hsp := powCount_split (A := 2 * L + 2) (C := 2 * L + (n : ℤ) + 1)
      (B := 2 * L + (n : ℤ) + 1) (by omega) (by omega)
    simpa [add_sub_cancel_right] using hsp
  have hB : powCount (2 * L + (n : ℤ) + 1) (2 * L + 2 * (n : ℤ)) =
      powCount (2 * L + (n : ℤ) + 1) (2 * L + (n : ℤ) + 1) +
        powCount (2 * L + (n : ℤ) + 2) (2 * L + 2 * (n : ℤ)) := by
    have hsp := powCount_split (A := 2 * L + (n : ℤ) + 1) (C := 2 * L + (n : ℤ) + 2)
      (B := 2 * L + 2 * (n : ℤ)) (by omega) (by omega)
    have heq : 2 * L + (n : ℤ) + 2 - 1 = 2 * L + (n : ℤ) + 1 := by ring
    rwa [heq] at hsp
  omega

private lemma f_one (L : ℤ) : f 1 L = 0 := by
  unfold f pairCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ⟨i, j⟩ hm
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hm
  omega

private lemma f_zero_eq {n : ℕ} (hn : 1 ≤ n) : f n 0 = n - 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact f_one 0
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hR := f_succ_same (m + 1) 0
      simp only [mul_zero, zero_add] at hR
      rw [powCount_succ_two_mul hm, ih hm] at hR
      omega

private lemma f_le_f_zero {n : ℕ} (hn : 1 ≤ n) {L : ℤ} (hL : 0 ≤ L) : f n L ≤ f n 0 := by
  rw [f_zero_eq hn]
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [f_one]
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hR := f_succ_same (m + 1) L
      have hpc : powCount (2 * L + ((m + 1 : ℕ) : ℤ) + 1) (2 * L + 2 * ((m + 1 : ℕ) : ℤ)) ≤ 1 :=
        powCount_le_one (by omega)
      have hih := ih hm
      omega

private lemma A129868_add (j : ℕ) : A129868 j + 2 ^ j + 1 = 2 ^ (2 * j + 1) := by
  unfold A129868
  have h1 : 2 ^ j < 2 ^ (2 * j + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

private lemma A129868_mono {j1 j2 : ℕ} (h : j1 ≤ j2) : A129868 j1 ≤ A129868 j2 := by
  induction j2, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have hm1 := A129868_add m
    have hm2 := A129868_add (m + 1)
    have hp1 : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by
      have : 2 * (m + 1) + 1 = 2 * m + 1 + 2 := by omega
      rw [this, pow_add]
      ring
    have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    have hlt : 2 ^ m < 2 ^ (2 * m + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega

private lemma two_pow_le_n {n k : ℕ} (hn : 1 ≤ n) (heven : Even n) (hk : 1 ≤ k)
    (hlo : A129868 (k - 1) < n) : 2 ^ k ≤ n := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · obtain ⟨q, rfl⟩ := heven
    omega
  · have hadd := A129868_add (k - 1)
    have hge : 2 ^ (2 * (k - 1) + 1) ≥ 2 ^ (k + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hp2 : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

private lemma mono_left_walk {g : ℤ → ℕ} {L0 : ℤ}
    (hstep : ∀ L : ℤ, L < L0 → g L ≤ g (L + 1)) : ∀ L : ℤ, L ≤ L0 → g L ≤ g L0 := by
  intro L hL
  obtain ⟨d, hd⟩ : ∃ d : ℕ, L0 - L = (d : ℤ) := ⟨(L0 - L).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  induction d generalizing L with
  | zero =>
    have : L = L0 := by omega
    rw [this]
  | succ d ih =>
    have h1 : g L ≤ g (L + 1) := hstep L (by omega)
    have h2 : g (L + 1) ≤ g L0 := ih (L + 1) (by omega) (by omega)
    exact le_trans h1 h2

private lemma mono_right_walk {g : ℤ → ℕ} {L0 : ℤ}
    (hstep : ∀ L : ℤ, L0 ≤ L → L ≤ -1 → g (L + 1) ≤ g L) :
    ∀ L : ℤ, L0 ≤ L → L ≤ 0 → g L ≤ g L0 := by
  intro L hlo hhi
  obtain ⟨d, hd⟩ : ∃ d : ℕ, L - L0 = (d : ℤ) := ⟨(L - L0).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  induction d generalizing L with
  | zero =>
    have : L = L0 := by omega
    rw [this]
  | succ d ih =>
    have h1 : g L ≤ g (L - 1) := by
      have := hstep (L - 1) (by omega) (by omega)
      simpa using this
    have h2 : g (L - 1) ≤ g L0 := ih (L - 1) (by omega) (by omega) (by omega)
    exact le_trans h1 h2

private lemma max_even_n {n k : ℕ} (hn : 1 ≤ n) (heven : Even n) (hk : 1 ≤ k)
    (hlo : A129868 (k - 1) < n) (hhi : n < A129868 k) :
    ∀ L : ℤ, f n L ≤ f n ((2 : ℤ) ^ (k - 1) - (n / 2 : ℕ)) := by
  obtain ⟨q, hq⟩ := heven
  have hnq : n = 2 * q := by omega
  have hndiv : n / 2 = q := by omega
  let L0 : ℤ := (2 : ℤ) ^ (k - 1) - (q : ℤ)
  have h2k : 2 ^ k ≤ n := two_pow_le_n hn ⟨q, hq⟩ hk hlo
  have hL0_le : L0 ≤ 0 := by
    have hpow : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ']
    have h2k' : (2 : ℤ) ^ k ≤ (n : ℤ) := by exact_mod_cast h2k
    omega
  have h2L0 : 2 * L0 + (n : ℤ) = (2 : ℤ) ^ k := by
    have hpow : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ']
    omega
  have hleft : ∀ L : ℤ, L < L0 → f n L ≤ f n (L + 1) := by
    intro L hL
    have heq := f_step_eq hn L
    suffices hpc : powCount (2 * L + 2) (2 * L + (n : ℤ)) ≤
        powCount (2 * L + (n : ℤ) + 2) (2 * L + 2 * (n : ℤ)) by omega
    let M : ℤ := 2 * L + (n : ℤ) + 1
    have hLneg : L ≤ -1 := by omega
    by_cases hM1 : M ≤ 1
    · have hz : powCount (2 * L + 2) (2 * L + (n : ℤ)) = 0 :=
        powCount_eq_zero_of_le_zero (by omega)
      omega
    · push Not at hM1
      have hMpos : 2 ≤ M := by omega
      have hMlt : M < (2 : ℤ) ^ k := by omega
      let j := Nat.log 2 (M - 1).toNat + 1
      have hj1 : 1 ≤ j := by omega
      have hM_gt : (2 : ℤ) ^ (j - 1) < M := by
        have h1 : 2 ^ (j - 1) ≤ (M - 1).toNat := by
          simpa [j] using Nat.pow_log_le_self 2 (by omega : (M - 1).toNat ≠ 0)
        have h1' : (2 : ℤ) ^ (j - 1) ≤ ((M - 1).toNat : ℤ) := by exact_mod_cast h1
        have htn : ((M - 1).toNat : ℤ) = M - 1 := Int.toNat_of_nonneg (by omega)
        omega
      have hM_le : M ≤ (2 : ℤ) ^ j := by
        have h2 : (M - 1).toNat < 2 ^ j := by
          simpa [j] using Nat.lt_pow_succ_log_self (by norm_num) (M - 1).toNat
        have h2' : ((M - 1).toNat : ℤ) < (2 : ℤ) ^ j := by exact_mod_cast h2
        have htn : ((M - 1).toNat : ℤ) = M - 1 := Int.toNat_of_nonneg (by omega)
        omega
      have hM_ne : M ≠ (2 : ℤ) ^ j := by
        have hev : Even ((2 : ℤ) ^ j) := by
          have hj' : j = (j - 1) + 1 := by omega
          rw [hj', pow_succ']
          exact ⟨(2 : ℤ) ^ (j - 1), by ring⟩
        obtain ⟨t, ht⟩ := hev
        omega
      have hM_lt : M < (2 : ℤ) ^ j := lt_of_le_of_ne hM_le hM_ne
      have hjk : j ≤ k := by
        by_contra hgt
        push Not at hgt
        have hk_le : k ≤ j - 1 := by omega
        have hp : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ (j - 1) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk_le
        omega
      have hD : powCount (2 * L + 2) (2 * L + (n : ℤ)) ≤ j := by
        have hle := powCount_le_Ico (A := 2 * L + 2) (B := 2 * L + (n : ℤ)) (a := 0) (b := j)
          (fun m hm => by omega) (by omega)
        omega
      have hU : j ≤ powCount (2 * L + (n : ℤ) + 2) (2 * L + 2 * (n : ℤ)) := by
        have hmono : A129868 (j - 1) ≤ A129868 (k - 1) := A129868_mono (by omega)
        have hadd := A129868_add (j - 1)
        have hexp : 2 * (j - 1) + 1 = 2 * j - 1 := by omega
        rw [hexp] at hadd
        have hn_ge : (2 : ℤ) ^ (2 * j - 1) - (2 : ℤ) ^ (j - 1) ≤ (n : ℤ) := by
          have : 2 ^ (2 * j - 1) ≤ n + 2 ^ (j - 1) := by omega
          have h' : ((2 ^ (2 * j - 1) : ℕ) : ℤ) ≤ ((n + 2 ^ (j - 1) : ℕ) : ℤ) := by exact_mod_cast this
          push_cast at h'
          omega
        have hge := powCount_ge_Icc (A := 2 * L + (n : ℤ) + 2) (B := 2 * L + 2 * (n : ℤ))
          (a := j) (b := 2 * j - 1) (by omega) (by omega)
        omega
      omega
  have hright : ∀ L : ℤ, L0 ≤ L → L ≤ -1 → f n (L + 1) ≤ f n L := by
    intro L hloL hhiL
    have heq := f_step_eq hn L
    suffices hpc : powCount (2 * L + (n : ℤ) + 2) (2 * L + 2 * (n : ℤ)) ≤
        powCount (2 * L + 2) (2 * L + (n : ℤ)) by omega
    let M : ℤ := 2 * L + (n : ℤ) + 1
    have hM_ge : (2 : ℤ) ^ k + 1 ≤ M := by omega
    have h2k_pos : (1 : ℤ) ≤ (2 : ℤ) ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
    let j := Nat.log 2 M.toNat
    have hMj1 : (2 : ℤ) ^ j ≤ M := by
      have h1 : 2 ^ j ≤ M.toNat := Nat.pow_log_le_self 2 (by omega)
      have h1' : (2 : ℤ) ^ j ≤ (M.toNat : ℤ) := by exact_mod_cast h1
      have htn : (M.toNat : ℤ) = M := Int.toNat_of_nonneg (by omega)
      omega
    have hMj2 : M < (2 : ℤ) ^ (j + 1) := by
      have h2 : M.toNat < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) M.toNat
      have h2' : (M.toNat : ℤ) < (2 : ℤ) ^ (j + 1) := by exact_mod_cast h2
      have htn : (M.toNat : ℤ) = M := Int.toNat_of_nonneg (by omega)
      omega
    have hkj : k ≤ j := by
      by_contra hlt
      push Not at hlt
      have hj1 : j + 1 ≤ k := by omega
      have hp : (2 : ℤ) ^ (j + 1) ≤ (2 : ℤ) ^ k := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hj1
      omega
    have hM_ne : M ≠ (2 : ℤ) ^ j := by
      have hev : Even ((2 : ℤ) ^ j) := by
        have hj' : j = (j - 1) + 1 := by omega
        rw [hj', pow_succ']
        exact ⟨(2 : ℤ) ^ (j - 1), by ring⟩
      obtain ⟨t, ht⟩ := hev
      omega
    have hM_gt : (2 : ℤ) ^ j < M := lt_of_le_of_ne hMj1 hM_ne.symm
    have hD : j + 1 ≤ powCount (2 * L + 2) (2 * L + (n : ℤ)) := by
      have hge := powCount_ge_Icc (A := 2 * L + 2) (B := 2 * L + (n : ℤ))
        (a := 0) (b := j) (by omega) (by omega)
      omega
    have hU : powCount (2 * L + (n : ℤ) + 2) (2 * L + 2 * (n : ℤ)) ≤ j + 1 := by
      have hmono : A129868 k ≤ A129868 j := A129868_mono hkj
      have hadd := A129868_add j
      have hn_lt : (n : ℤ) < (2 : ℤ) ^ (2 * j + 1) - (2 : ℤ) ^ j := by
        have : n + 2 ^ j < 2 ^ (2 * j + 1) := by omega
        have h' : ((n + 2 ^ j : ℕ) : ℤ) < ((2 ^ (2 * j + 1) : ℕ) : ℤ) := by exact_mod_cast this
        push_cast at h'
        omega
      have hpow_hi : (2 : ℤ) ^ (2 * j + 2) = 2 * (2 : ℤ) ^ (2 * j + 1) := by
        rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, pow_succ']
      have hpow_j1 : (2 : ℤ) ^ (j + 1) = 2 * (2 : ℤ) ^ j := by rw [pow_succ']
      have hpow_le : (2 : ℤ) ^ j ≤ (2 : ℤ) ^ (2 * j + 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ 2 * j + 1)
      have hle := powCount_le_Ico (A := 2 * L + (n : ℤ) + 2) (B := 2 * L + 2 * (n : ℤ))
        (a := j + 1) (b := 2 * j + 2)
        (fun m hm => by
          have hp : (2 : ℤ) ^ m ≤ (2 : ℤ) ^ j := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : m ≤ j)
          omega)
        (by omega)
      omega
    omega
  intro L
  rw [hndiv]
  change f n L ≤ f n L0
  by_cases h1 : L ≤ L0
  · exact mono_left_walk hleft L h1
  · by_cases h2 : L ≤ 0
    · exact mono_right_walk hright L (by omega) h2
    · exact le_trans (f_le_f_zero hn (by omega)) (mono_right_walk hright 0 hL0_le le_rfl)

private lemma max_odd_n_succ {n k : ℕ} (hn : 1 ≤ n) (heven : Even n) (hk : 1 ≤ k)
    (hlo : A129868 (k - 1) < n) (hhi : n < A129868 k) :
    ∀ L : ℤ, f (n + 1) L ≤ f (n + 1) ((2 : ℤ) ^ (k - 1) - (n / 2 : ℕ) - 1) := by
  obtain ⟨q, hq⟩ := heven
  have hnq : n = 2 * q := by omega
  have hndiv : n / 2 = q := by omega
  let L1 : ℤ := (2 : ℤ) ^ (k - 1) - (q : ℤ) - 1
  have h2k : 2 ^ k ≤ n := two_pow_le_n hn ⟨q, hq⟩ hk hlo
  have hL1_le : L1 ≤ -1 := by
    have hpow : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ']
    have h2k' : (2 : ℤ) ^ k ≤ (n : ℤ) := by exact_mod_cast h2k
    omega
  have h2L1 : 2 * L1 + (n : ℤ) + 2 = (2 : ℤ) ^ k := by
    have hpow : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ']
    omega
  have hleft : ∀ L : ℤ, L < L1 → f (n + 1) L ≤ f (n + 1) (L + 1) := by
    intro L hL
    have heq := f_step_eq (by omega : 1 ≤ n + 1) L
    suffices hpc : powCount (2 * L + 2) (2 * L + ((n + 1 : ℕ) : ℤ)) ≤
        powCount (2 * L + ((n + 1 : ℕ) : ℤ) + 2) (2 * L + 2 * ((n + 1 : ℕ) : ℤ)) by omega
    let M : ℤ := 2 * L + (n : ℤ) + 2
    have hLneg : L ≤ -2 := by omega
    by_cases hM1 : M ≤ 1
    · have hz : powCount (2 * L + 2) (2 * L + ((n + 1 : ℕ) : ℤ)) = 0 :=
        powCount_eq_zero_of_le_zero (by push_cast; omega)
      omega
    · push Not at hM1
      have hMlt : M < (2 : ℤ) ^ k := by omega
      let j := Nat.log 2 (M - 1).toNat + 1
      have hj1 : 1 ≤ j := by omega
      have hM_gt : (2 : ℤ) ^ (j - 1) < M := by
        have h1 : 2 ^ (j - 1) ≤ (M - 1).toNat := by
          simpa [j] using Nat.pow_log_le_self 2 (by omega : (M - 1).toNat ≠ 0)
        have h1' : (2 : ℤ) ^ (j - 1) ≤ ((M - 1).toNat : ℤ) := by exact_mod_cast h1
        have htn : ((M - 1).toNat : ℤ) = M - 1 := Int.toNat_of_nonneg (by omega)
        omega
      have hM_le : M ≤ (2 : ℤ) ^ j := by
        have h2 : (M - 1).toNat < 2 ^ j := by
          simpa [j] using Nat.lt_pow_succ_log_self (by norm_num) (M - 1).toNat
        have h2' : ((M - 1).toNat : ℤ) < (2 : ℤ) ^ j := by exact_mod_cast h2
        have htn : ((M - 1).toNat : ℤ) = M - 1 := Int.toNat_of_nonneg (by omega)
        omega
      have hjk : j ≤ k := by
        by_contra hgt
        push Not at hgt
        have hk_le : k ≤ j - 1 := by omega
        have hp : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ (j - 1) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk_le
        omega
      have hD : powCount (2 * L + 2) (2 * L + ((n + 1 : ℕ) : ℤ)) ≤ j := by
        have hle := powCount_le_Ico (A := 2 * L + 2) (B := 2 * L + ((n + 1 : ℕ) : ℤ))
          (a := 0) (b := j) (fun m hm => by omega) (by push_cast; omega)
        omega
      have hU : j ≤ powCount (2 * L + ((n + 1 : ℕ) : ℤ) + 2) (2 * L + 2 * ((n + 1 : ℕ) : ℤ)) := by
        rcases eq_or_lt_of_le hM_le with hMeq | hMltj
        · have hj_lt_k : j < k := by
            by_contra hge
            push Not at hge
            have hjk_eq : j = k := by omega
            subst hjk_eq
            omega
          have hadd := A129868_add (k - 1)
          have h2j_le : 2 ^ (2 * j) ≤ 2 ^ (2 * (k - 1)) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have hk1_le : 2 ^ (k - 1) ≤ 2 ^ (2 * (k - 1)) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have hpow2 : 2 ^ (2 * (k - 1) + 1) = 2 * 2 ^ (2 * (k - 1)) := by rw [pow_succ']
          have hnat : 2 ^ (2 * j) ≤ n := by omega
          have hz : (2 : ℤ) ^ (2 * j) ≤ (n : ℤ) + (2 : ℤ) ^ j := by
            have h' : (2 : ℤ) ^ (2 * j) ≤ (n : ℤ) := by exact_mod_cast hnat
            have h0 : (0 : ℤ) ≤ (2 : ℤ) ^ j := by positivity
            omega
          have hpowj1 : (2 : ℤ) ^ (j + 1) = 2 * (2 : ℤ) ^ j := by rw [pow_succ']
          have h2j_ge : (2 : ℤ) ^ j ≥ 2 := by
            have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
            exact_mod_cast this
          have hge := powCount_ge_Icc
            (A := 2 * L + ((n + 1 : ℕ) : ℤ) + 2) (B := 2 * L + 2 * ((n + 1 : ℕ) : ℤ))
            (a := j + 1) (b := 2 * j) (by push_cast; omega) (by push_cast; omega)
          omega
        · have hmono : A129868 (j - 1) ≤ A129868 (k - 1) := A129868_mono (by omega)
          have hadd := A129868_add (j - 1)
          have hexp : 2 * (j - 1) + 1 = 2 * j - 1 := by omega
          rw [hexp] at hadd
          have hn_ge : (2 : ℤ) ^ (2 * j - 1) - (2 : ℤ) ^ (j - 1) ≤ (n : ℤ) := by
            have : 2 ^ (2 * j - 1) ≤ n + 2 ^ (j - 1) := by omega
            have h' : ((2 ^ (2 * j - 1) : ℕ) : ℤ) ≤ ((n + 2 ^ (j - 1) : ℕ) : ℤ) := by exact_mod_cast this
            push_cast at h'
            omega
          have hge := powCount_ge_Icc
            (A := 2 * L + ((n + 1 : ℕ) : ℤ) + 2) (B := 2 * L + 2 * ((n + 1 : ℕ) : ℤ))
            (a := j) (b := 2 * j - 1) (by push_cast; omega) (by push_cast; omega)
          omega
      omega
  have hright : ∀ L : ℤ, L1 ≤ L → L ≤ -1 → f (n + 1) (L + 1) ≤ f (n + 1) L := by
    intro L hloL hhiL
    have heq := f_step_eq (by omega : 1 ≤ n + 1) L
    suffices hpc : powCount (2 * L + ((n + 1 : ℕ) : ℤ) + 2) (2 * L + 2 * ((n + 1 : ℕ) : ℤ)) ≤
        powCount (2 * L + 2) (2 * L + ((n + 1 : ℕ) : ℤ)) by omega
    let M : ℤ := 2 * L + (n : ℤ) + 2
    have hM_ge : (2 : ℤ) ^ k ≤ M := by omega
    have h2k_pos : (1 : ℤ) ≤ (2 : ℤ) ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
    let j := Nat.log 2 M.toNat
    have hMj1 : (2 : ℤ) ^ j ≤ M := by
      have h1 : 2 ^ j ≤ M.toNat := Nat.pow_log_le_self 2 (by omega)
      have h1' : (2 : ℤ) ^ j ≤ (M.toNat : ℤ) := by exact_mod_cast h1
      have htn : (M.toNat : ℤ) = M := Int.toNat_of_nonneg (by omega)
      omega
    have hMj2 : M < (2 : ℤ) ^ (j + 1) := by
      have h2 : M.toNat < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) M.toNat
      have h2' : (M.toNat : ℤ) < (2 : ℤ) ^ (j + 1) := by exact_mod_cast h2
      have htn : (M.toNat : ℤ) = M := Int.toNat_of_nonneg (by omega)
      omega
    have hkj : k ≤ j := by
      by_contra hlt
      push Not at hlt
      have hj1 : j + 1 ≤ k := by omega
      have hp : (2 : ℤ) ^ (j + 1) ≤ (2 : ℤ) ^ k := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hj1
      omega
    have hmono : A129868 k ≤ A129868 j := A129868_mono hkj
    have hadd := A129868_add j
    have hn_lt : (n : ℤ) < (2 : ℤ) ^ (2 * j + 1) - (2 : ℤ) ^ j := by
      have : n + 2 ^ j < 2 ^ (2 * j + 1) := by omega
      have h' : ((n + 2 ^ j : ℕ) : ℤ) < ((2 ^ (2 * j + 1) : ℕ) : ℤ) := by exact_mod_cast this
      push_cast at h'
      omega
    rcases eq_or_lt_of_le hMj1 with hMeq | hMgt
    · have hD : j ≤ powCount (2 * L + 2) (2 * L + ((n + 1 : ℕ) : ℤ)) := by
        have hge := powCount_ge_Icc (A := 2 * L + 2) (B := 2 * L + ((n + 1 : ℕ) : ℤ))
          (a := 0) (b := j - 1) (by omega) (by
            have hlt : (2 : ℤ) ^ (j - 1) < (2 : ℤ) ^ j := by
              exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega : j - 1 < j)
            push_cast
            omega)
        omega
      have hU : powCount (2 * L + ((n + 1 : ℕ) : ℤ) + 2) (2 * L + 2 * ((n + 1 : ℕ) : ℤ)) ≤ j := by
        have hle := powCount_le_Ico
          (A := 2 * L + ((n + 1 : ℕ) : ℤ) + 2) (B := 2 * L + 2 * ((n + 1 : ℕ) : ℤ))
          (a := j + 1) (b := 2 * j + 1)
          (fun m hm => by
            have hp : (2 : ℤ) ^ m ≤ (2 : ℤ) ^ j := by
              exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : m ≤ j)
            push_cast
            omega)
          (by push_cast; omega)
        omega
      omega
    · have hD : j + 1 ≤ powCount (2 * L + 2) (2 * L + ((n + 1 : ℕ) : ℤ)) := by
        have hge := powCount_ge_Icc (A := 2 * L + 2) (B := 2 * L + ((n + 1 : ℕ) : ℤ))
          (a := 0) (b := j) (by omega) (by push_cast; omega)
        omega
      have hU : powCount (2 * L + ((n + 1 : ℕ) : ℤ) + 2) (2 * L + 2 * ((n + 1 : ℕ) : ℤ)) ≤ j + 1 := by
        have hpow_hi : (2 : ℤ) ^ (2 * j + 2) = 2 * (2 : ℤ) ^ (2 * j + 1) := by
          rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, pow_succ']
        have hpow_j1 : (2 : ℤ) ^ (j + 1) = 2 * (2 : ℤ) ^ j := by rw [pow_succ']
        have hpow_le : (2 : ℤ) ^ j ≤ (2 : ℤ) ^ (2 * j + 1) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ 2 * j + 1)
        have hle := powCount_le_Ico
          (A := 2 * L + ((n + 1 : ℕ) : ℤ) + 2) (B := 2 * L + 2 * ((n + 1 : ℕ) : ℤ))
          (a := j + 1) (b := 2 * j + 2)
          (fun m hm => by
            have hp : (2 : ℤ) ^ m ≤ (2 : ℤ) ^ j := by
              exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : m ≤ j)
            push_cast
            omega)
          (by push_cast; omega)
        omega
      omega
  intro L
  rw [hndiv]
  change f (n + 1) L ≤ f (n + 1) L1
  by_cases h1 : L ≤ L1
  · exact mono_left_walk hleft L h1
  · by_cases h2 : L ≤ 0
    · exact mono_right_walk hright L (by omega) h2
    · exact le_trans (f_le_f_zero (by omega) (by omega))
        (mono_right_walk hright 0 (by omega) le_rfl)

open Classical in
private lemma a_eq_of_max {n : ℕ} {L0 : ℤ} (hmax : ∀ L : ℤ, f n L ≤ f n L0) :
    a n = f n L0 := by
  unfold a
  have hbdd : BddAbove {c | ∃ s : ℤ, Odd s ∧ pairCount s n = c} := by
    refine ⟨n * n, ?_⟩
    rintro c ⟨s, _, rfl⟩
    unfold pairCount
    calc
      ((Finset.range n ×ˢ Finset.range n).filter _).card
          ≤ (Finset.range n ×ˢ Finset.range n).card := Finset.card_filter_le _ _
      _ = n * n := by simp [Finset.card_product]
  have hne : {c | ∃ s : ℤ, Odd s ∧ pairCount s n = c}.Nonempty :=
    ⟨f n L0, 2 * L0 + 1, ⟨L0, rfl⟩, rfl⟩
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro c ⟨s, ⟨L, rfl⟩, rfl⟩
    exact hmax L
  · exact le_csSup hbdd ⟨2 * L0 + 1, ⟨L0, rfl⟩, rfl⟩

end OEISA357574

theorem OMA.solution : type_of% @OMA.S_oeis_a357574.main := by
  intro n k hn heven hk hlo hhi
  let L0 : ℤ := (2 : ℤ) ^ (k - 1) - (n / 2 : ℕ)
  have ha_n : a n = OEISA357574.f n L0 :=
    OEISA357574.a_eq_of_max (OEISA357574.max_even_n hn heven hk hlo hhi)
  have ha_n1 : a (n + 1) = OEISA357574.f (n + 1) (L0 - 1) :=
    OEISA357574.a_eq_of_max (OEISA357574.max_odd_n_succ hn heven hk hlo hhi)
  rw [ha_n1, ha_n, OEISA357574.f_succ_pred]
  have h2k : 2 ^ k ≤ n := OEISA357574.two_pow_le_n hn heven hk hlo
  obtain ⟨q, hq⟩ := heven
  have hndiv : n / 2 = q := by omega
  have hpow : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, pow_succ']
  have h2L0_le : 2 * L0 ≤ 1 := by
    have h2k' : (2 : ℤ) ^ k ≤ (n : ℤ) := by exact_mod_cast h2k
    change 2 * ((2 : ℤ) ^ (k - 1) - (n / 2 : ℕ)) ≤ 1
    rw [hndiv]
    omega
  have htop : 2 * L0 + (n : ℤ) - 1 = (2 : ℤ) ^ k - 1 := by
    change 2 * ((2 : ℤ) ^ (k - 1) - (n / 2 : ℕ)) + (n : ℤ) - 1 = (2 : ℤ) ^ k - 1
    rw [hndiv]
    omega
  rw [htop, OEISA357574.powCount_eq_of_le_one h2L0_le]
  omega
