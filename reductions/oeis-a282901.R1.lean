import OMAStatements.S_oeis_a282901

-- Reduction oeis-a282901.R1 of A282901: Number of permutations of 1,2,...,2n+1 obtainable via labeled chip-firing.
-- Credit: @mattk7
-- Reduces Hopkins-McConville-Propp Conjecture 26 (odd labeled chip-firing inversion bound)
-- via the exact Klivans-Liscio bottom diamond conservation law and the sort-inside-diamond
-- potential G(s) to two clean subgoals:
--   H1: base case at zero diamond budget (at most one arbitrary firing, then SortInsideD => inv <= 1)
--   H2: 1-Lipschitz bound of G(s) on non-(min,max) diamond moves.

namespace OMA.R_oeis_a282901_R1

open OMA.S_oeis_a282901

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
  let sf : (Fin (2 * m + 1) → ℤ) → ℤ → ℤ := fun a k =>
    (∑ i : Fin (2 * m + 1), max 0 (k - a i)) - ((2 * m + 1 : ℤ) * max 0 k)
  let fO : ℤ → ℤ := fun k =>
    if |k| < ((m - 1 : ℕ) : ℤ) then (((m - 1 : ℕ) : ℤ) - |k|) * (((m - 1 : ℕ) : ℤ) - |k| + 1) / 2 else 0
  let dF : (Fin (2 * m + 1) → ℤ) → ℤ → ℤ := fun a k => max 0 (sf a k - fO k)
  let rO : (Fin (2 * m + 1) → ℤ) → ℤ → ℤ := fun a k => max 0 (fO k - sf a k)
  let B2 : (Fin (2 * m + 1) → ℤ) → ℤ := fun a =>
    4 * dF a 0
      - ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (dF a k - dF a (k + 1)) ^ 2
      - 2 * ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), dF a k * (rO a (k - 1) + rO a (k + 1))
  let SD : (Fin (2 * m + 1) → ℤ) → (Fin (2 * m + 1) → ℤ) → Prop := fun a b =>
    ∃ i j : Fin (2 * m + 1), i < j ∧ a i = a j ∧ b i = a i - 1 ∧ b j = a j + 1 ∧
      (∀ k : Fin (2 * m + 1), k ≠ i → k ≠ j → b k = a k) ∧
      (fO (a i) ≤ sf a (a i) → (∀ k, a k = a i → i ≤ k) ∧ (∀ k, a k = a j → k ≤ j))
  ∀ s s' a : Fin (2 * m + 1) → ℤ,
    Relation.ReflTransGen Fires (fun _ => 0) s →
    B2 s = 0 →
    (s' = s ∨ Fires s s') →
    Relation.ReflTransGen SD s' a →
    Function.Injective a →
    inversionCount a ≤ 1

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
  let sf : (Fin (2 * m + 1) → ℤ) → ℤ → ℤ := fun a k =>
    (∑ i : Fin (2 * m + 1), max 0 (k - a i)) - ((2 * m + 1 : ℤ) * max 0 k)
  let fO : ℤ → ℤ := fun k =>
    if |k| < ((m - 1 : ℕ) : ℤ) then (((m - 1 : ℕ) : ℤ) - |k|) * (((m - 1 : ℕ) : ℤ) - |k| + 1) / 2 else 0
  let SD : (Fin (2 * m + 1) → ℤ) → (Fin (2 * m + 1) → ℤ) → Prop := fun a b =>
    ∃ i j : Fin (2 * m + 1), i < j ∧ a i = a j ∧ b i = a i - 1 ∧ b j = a j + 1 ∧
      (∀ k : Fin (2 * m + 1), k ≠ i → k ≠ j → b k = a k) ∧
      (fO (a i) ≤ sf a (a i) → (∀ k, a k = a i → i ≤ k) ∧ (∀ k, a k = a j → k ≤ j))
  ∀ s s' a' : Fin (2 * m + 1) → ℤ,
    Relation.ReflTransGen Fires (fun _ => 0) s →
    Fires s s' →
    ¬ SD s s' →
    Relation.ReflTransGen SD s' a' →
    Function.Injective a' →
    ∃ a : Fin (2 * m + 1) → ℤ,
      Relation.ReflTransGen SD s a ∧
      Function.Injective a ∧
      inversionCount a' ≤ inversionCount a + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282901.main := by
  intro h1 h2 n a hreach hinj
  by_cases hn0 : n = 0
  · subst hn0
    have hinv0 : inversionCount a = 0 := by
      simp only [inversionCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ij _
      omega
    omega
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    let sf : (Fin (2 * n + 1) → ℤ) → ℤ → ℤ := fun c k =>
      (∑ i : Fin (2 * n + 1), max 0 (k - c i)) - ((2 * n + 1 : ℤ) * max 0 k)
    let fT : ℕ → ℤ → ℤ := fun m k =>
      if |k| < (m : ℤ) then ((m : ℤ) - |k|) * ((m : ℤ) - |k| + 1) / 2 else 0
    let fO : ℤ → ℤ := fun k => fT (n - 1) k
    let dF : (Fin (2 * n + 1) → ℤ) → ℤ → ℤ := fun c k => max 0 (sf c k - fO k)
    let rO : (Fin (2 * n + 1) → ℤ) → ℤ → ℤ := fun c k => max 0 (fO k - sf c k)
    let B2 : (Fin (2 * n + 1) → ℤ) → ℤ := fun c =>
      4 * dF c 0
        - ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (dF c k - dF c (k + 1)) ^ 2
        - 2 * ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), dF c k * (rO c (k - 1) + rO c (k + 1))
    let SD : (Fin (2 * n + 1) → ℤ) → (Fin (2 * n + 1) → ℤ) → Prop := fun c d =>
      ∃ i j : Fin (2 * n + 1), i < j ∧ c i = c j ∧ d i = c i - 1 ∧ d j = c j + 1 ∧
        (∀ k : Fin (2 * n + 1), k ≠ i → k ≠ j → d k = c k) ∧
        (fO (c i) ≤ sf c (c i) → (∀ k, c k = c i → i ≤ k) ∧ (∀ k, c k = c j → k ≤ j))
    let cnt : (Fin (2 * n + 1) → ℤ) → ℤ → ℤ := fun c k =>
      ((Finset.univ.filter fun i : Fin (2 * n + 1) => c i = k).card : ℤ)
    -- Step 1: Basic properties of sf and cnt
    have hsf_zero : ∀ k : ℤ, sf (fun _ => 0) k = 0 := by
      intro k; simp [sf]
    have hsf_fires : ∀ {c d : Fin (2 * n + 1) → ℤ} {i j : Fin (2 * n + 1)},
        i < j → c i = c j → d i = c i - 1 → d j = c j + 1 →
        (∀ t, t ≠ i → t ≠ j → d t = c t) →
        ∀ k : ℤ, sf d k = sf c k + if k = c i then 1 else 0 := by
      intro c d i j hij heq hdi hdj hrest k
      have hne : i ≠ j := ne_of_lt hij
      have hstep_pt : max 0 (k - (c i - 1)) + max 0 (k - (c i + 1)) =
          max 0 (k - c i) + max 0 (k - c i) + if k = c i then 1 else 0 := by
        split_ifs <;> omega
      have hsplit : ∀ f : Fin (2 * n + 1) → ℤ,
          ∑ t : Fin (2 * n + 1), f t =
            f i + f j + ∑ t ∈ (Finset.univ.erase i).erase j, f t := by
        intro f
        have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hjmem]
        ring
      have hsum : (∑ t : Fin (2 * n + 1), max 0 (k - d t)) =
          (∑ t : Fin (2 * n + 1), max 0 (k - c t)) + if k = c i then 1 else 0 := by
        rw [hsplit (fun t => max 0 (k - d t)), hsplit (fun t => max 0 (k - c t))]
        have hrest_sum :
            ∑ t ∈ (Finset.univ.erase i).erase j, max 0 (k - d t) =
            ∑ t ∈ (Finset.univ.erase i).erase j, max 0 (k - c t) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have htj : t ≠ j := (Finset.mem_erase.mp ht).1
          have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          rw [hrest t hti htj]
        rw [hrest_sum, hdi, hdj, ← heq]
        linarith
      dsimp only [sf]
      linarith
    have hcnt_lap : ∀ (c : Fin (2 * n + 1) → ℤ) (k : ℤ),
        cnt c k = (if k = 0 then (2 * n + 1 : ℤ) else 0) +
          sf c (k - 1) + sf c (k + 1) - 2 * sf c k := by
      intro c k
      have hpt : ∀ x : ℤ,
          max 0 (k - 1 - x) + max 0 (k + 1 - x) - 2 * max 0 (k - x) =
          if x = k then 1 else 0 := fun x => by split_ifs <;> omega
      have hzero : max 0 (k - 1) + max 0 (k + 1) - 2 * max 0 k =
          if k = 0 then 1 else 0 := by split_ifs <;> omega
      have hsum :
          (∑ i : Fin (2 * n + 1), max 0 (k - 1 - c i)) +
          (∑ i : Fin (2 * n + 1), max 0 (k + 1 - c i)) -
          2 * (∑ i : Fin (2 * n + 1), max 0 (k - c i)) = cnt c k := by
        have h1 :
            (∑ i : Fin (2 * n + 1), max 0 (k - 1 - c i)) +
            (∑ i : Fin (2 * n + 1), max 0 (k + 1 - c i)) -
            2 * (∑ i : Fin (2 * n + 1), max 0 (k - c i)) =
            ∑ i : Fin (2 * n + 1), (max 0 (k - 1 - c i) + max 0 (k + 1 - c i) - 2 * max 0 (k - c i)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        rw [h1]
        simp_rw [hpt]
        simp [cnt, Finset.sum_boole]
      have hmul :
          ((2 * n + 1 : ℤ) * max 0 (k - 1)) + ((2 * n + 1 : ℤ) * max 0 (k + 1)) -
          2 * ((2 * n + 1 : ℤ) * max 0 k) =
          if k = 0 then (2 * n + 1 : ℤ) else 0 := by
        have : ((2 * n + 1 : ℤ) * max 0 (k - 1)) + ((2 * n + 1 : ℤ) * max 0 (k + 1)) -
            2 * ((2 * n + 1 : ℤ) * max 0 k) =
            (2 * n + 1 : ℤ) * (max 0 (k - 1) + max 0 (k + 1) - 2 * max 0 k) := by ring
        rw [this, hzero]
        split_ifs <;> ring
      dsimp only [sf]
      linarith
    -- Step 2: Properties of fT and fO
    have h2fT : ∀ (m : ℕ) (k : ℤ),
        2 * fT m k = if |k| < (m : ℤ) then ((m : ℤ) - |k|) * ((m : ℤ) - |k| + 1) else 0 := by
      intro m k
      dsimp only [fT]
      split_ifs with h
      · have heven : (2 : ℤ) ∣ ((m : ℤ) - |k|) * ((m : ℤ) - |k| + 1) := by
          rcases Int.even_or_odd ((m : ℤ) - |k|) with ⟨r, hr⟩ | ⟨r, hr⟩
          · refine ⟨r * ((m : ℤ) - |k| + 1), ?_⟩; rw [hr]; ring
          · refine ⟨((m : ℤ) - |k|) * (r + 1), ?_⟩; rw [hr]; ring
        exact Int.mul_ediv_cancel' heven
      · ring
    have hfT_nonneg : ∀ (m : ℕ) (k : ℤ), 0 ≤ fT m k := by
      intro m k
      have h := h2fT m k
      split_ifs at h with hlt
      · have : 0 ≤ ((m : ℤ) - |k|) * ((m : ℤ) - |k| + 1) := by nlinarith
        omega
      · omega
    have hfT_zero : ∀ (m : ℕ) {k : ℤ}, (m : ℤ) ≤ |k| → fT m k = 0 := by
      intro m k hk
      dsimp only [fT]
      rw [if_neg (by omega)]
    have hfT_lap : ∀ (m : ℕ) (k : ℤ),
        (if k = 0 then (2 * m + 1 : ℤ) else 0) +
          fT m (k - 1) + fT m (k + 1) - 2 * fT m k =
        if |k| ≤ (m : ℤ) then 1 else 0 := by
      intro m k
      have h1 := h2fT m (k - 1)
      have h2' := h2fT m (k + 1)
      have h0 := h2fT m k
      suffices h :
          2 * ((if k = 0 then (2 * m + 1 : ℤ) else 0) +
            fT m (k - 1) + fT m (k + 1) - 2 * fT m k) =
          2 * (if |k| ≤ (m : ℤ) then (1 : ℤ) else 0) by omega
      have hlhs :
          2 * ((if k = 0 then (2 * m + 1 : ℤ) else 0) +
            fT m (k - 1) + fT m (k + 1) - 2 * fT m k) =
          (if k = 0 then 2 * (2 * m + 1 : ℤ) else 0) +
            2 * fT m (k - 1) + 2 * fT m (k + 1) - 2 * (2 * fT m k) := by
        split_ifs <;> ring
      rw [hlhs, h1, h2', h0]
      by_cases hm : m = 0
      · subst hm
        simp only [Nat.cast_zero]
        rw [if_neg (not_lt.mpr (abs_nonneg (k - 1))),
            if_neg (not_lt.mpr (abs_nonneg (k + 1))),
            if_neg (not_lt.mpr (abs_nonneg k))]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · rw [if_neg hk0, if_neg (not_le.mpr (abs_pos.mpr hk0))]; ring
      · by_cases hk0 : k = 0
        · subst hk0
          simp only [zero_sub, zero_add, abs_neg, abs_one, abs_zero, ite_true]
          by_cases hm1eq : (m : ℤ) = 1
          · rw [hm1eq]; norm_num
          · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
            ring
        · rw [if_neg hk0]
          rcases lt_or_gt_of_ne hk0 with hneg | hpos
          · have habs : |k| = -k := abs_of_neg hneg
            have habsm : |k - 1| = -k + 1 := by rw [abs_of_neg (by omega)]; ring
            have habsp : |k + 1| = -(k + 1) := by rw [abs_of_nonpos (by omega)]
            rw [habs, habsm, habsp]
            by_cases hc1 : -k < (m : ℤ) - 1
            · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]; ring
            · by_cases hc2 : -k = (m : ℤ) - 1
              · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]; nlinarith
              · by_cases hc3 : -k = (m : ℤ)
                · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]; nlinarith
                · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
          · have habs : |k| = k := abs_of_pos hpos
            have habsm : |k - 1| = k - 1 := abs_of_nonneg (by omega)
            have habsp : |k + 1| = k + 1 := abs_of_pos (by omega)
            rw [habs, habsm, habsp]
            by_cases hc1 : k < (m : ℤ) - 1
            · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]; ring
            · by_cases hc2 : k = (m : ℤ) - 1
              · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]; nlinarith
              · by_cases hc3 : k = (m : ℤ)
                · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; nlinarith
                · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
    have hfO_lap : ∀ k : ℤ,
        (if k = 0 then (2 * n + 1 : ℤ) else 0) +
          fO (k - 1) + fO (k + 1) - 2 * fO k =
        (if k = 0 then 2 else 0) + if |k| < (n : ℤ) then 1 else 0 := by
      intro k
      have h := hfT_lap (n - 1) k
      have hmcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      dsimp only [fO]
      rw [hmcast] at h
      have hle : (|k| ≤ (n : ℤ) - 1) ↔ (|k| < (n : ℤ)) := by omega
      simp_rw [hle] at h
      by_cases hk0 : k = 0
      · subst hk0
        simp only [abs_zero, Nat.cast_pos, ite_true] at h ⊢
        rw [if_pos (by omega : 0 < n)] at h ⊢
        linarith
      · by_cases hlt : |k| < (n : ℤ)
        · simp only [hk0, hlt, ite_true, ite_false] at h ⊢; linarith
        · simp only [hk0, hlt, ite_false] at h ⊢; linarith
    have hfT_sub_fO : ∀ k : ℤ, fT n k - fO k = max 0 ((n : ℤ) - |k|) := by
      intro k
      have h1' := h2fT n k
      have h2' := h2fT (n - 1) k
      have hmcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      dsimp only [fO]
      rw [hmcast] at h2'
      suffices h : 2 * (fT n k - fT (n - 1) k) = 2 * max 0 ((n : ℤ) - |k|) by omega
      have : 2 * (fT n k - fT (n - 1) k) = 2 * fT n k - 2 * fT (n - 1) k := by ring
      rw [this, h1', h2']
      by_cases hlt1 : |k| < (n : ℤ) - 1
      · rw [if_pos (by omega), if_pos hlt1, max_eq_right (by omega)]; ring
      · by_cases hlt2 : |k| = (n : ℤ) - 1
        · rw [if_pos (by omega), if_neg (by omega), max_eq_right (by omega)]; nlinarith
        · rw [if_neg (by omega), if_neg (by omega), max_eq_left (by omega)]; ring
    -- Step 3: Site firing bounds and exact terminal counts
    have hsf_bounds : ∀ {c : Fin (2 * n + 1) → ℤ},
        Relation.ReflTransGen Fires (fun _ => 0) c →
        ∀ k : ℤ, 0 ≤ sf c k ∧ sf c k ≤ fT n k := by
      intro c hc
      induction hc with
      | refl =>
        intro k; rw [hsf_zero]; exact ⟨le_refl 0, hfT_nonneg n k⟩
      | @tail s b _ hstep ih =>
        rcases hstep with ⟨i, j, hij, heq, hbi, hbj, hrest⟩
        intro k
        rw [hsf_fires hij heq hbi hbj hrest k]
        by_cases hkv : k = s i
        · subst hkv
          rw [if_pos rfl]
          refine ⟨by linarith [(ih (s i)).1], ?_⟩
          have hge2 : (2 : ℤ) ≤ cnt s (s i) := by
            have hsub : ({i, j} : Finset (Fin (2 * n + 1))) ⊆
                Finset.univ.filter fun t => s t = s i := by
              intro t ht
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases ht with rfl | rfl
              · rfl
              · exact heq.symm
            have hle := Finset.card_le_card hsub
            rw [Finset.card_pair (ne_of_lt hij)] at hle
            dsimp only [cnt]
            exact_mod_cast hle
          have hlt : sf s (s i) < fT n (s i) := by
            by_contra hnot
            have heq_f : sf s (s i) = fT n (s i) := le_antisymm (ih (s i)).2 (not_lt.mp hnot)
            have hlap := hcnt_lap s (s i)
            have hflap := hfT_lap n (s i)
            have hm1 := (ih (s i - 1)).2
            have hp1 := (ih (s i + 1)).2
            have hle1 : (if |s i| ≤ (n : ℤ) then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> omega
            linarith
          omega
        · rw [if_neg hkv]; simpa using ih k
    have hsf_term : ∀ k : ℤ, sf a k = fT n k := by
      let r : ℤ → ℤ := fun k => fT n k - sf a k
      have hr_nonneg : ∀ k : ℤ, 0 ≤ r k := fun k => by
        dsimp [r]; linarith [(hsf_bounds hreach k).2]
      have hr_zero_out : ∀ k : ℤ, (n : ℤ) ≤ |k| → r k = 0 := fun k hk => by
        dsimp [r]
        have h0 := hfT_zero n hk
        have hb := hsf_bounds hreach k
        linarith
      have hc_le1 : ∀ k : ℤ, cnt a k ≤ 1 := by
        intro k
        have hcard : (Finset.univ.filter fun i : Fin (2 * n + 1) => a i = k).card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          intro x hx y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          exact hinj (hx.trans hy.symm)
        dsimp only [cnt]
        exact_mod_cast hcard
      have hr_subharm : ∀ k : ℤ, |k| ≤ (n : ℤ) → 2 * r k ≤ r (k - 1) + r (k + 1) := by
        intro k hk
        have hlap := hcnt_lap a k
        have hflap := hfT_lap n k
        rw [if_pos hk] at hflap
        have hc := hc_le1 k
        dsimp [r]; linarith
      have hr_zero : ∀ k : ℤ, r k = 0 := by
        by_contra hnot
        push Not at hnot
        obtain ⟨k0, hk0⟩ := hnot
        have hne_icc : (Finset.Icc (-(n : ℤ)) (n : ℤ)).Nonempty :=
          ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        obtain ⟨km, hkm_mem, hkm_max⟩ := Finset.exists_max_image _ r hne_icc
        have hMpos : 0 < r km := by
          have hk0_in : k0 ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
            by_contra hnot_in
            rw [Finset.mem_Icc] at hnot_in
            have hge : (n : ℤ) ≤ |k0| := by
              rcases lt_or_ge k0 0 with hlt | hge0
              · rw [abs_of_neg hlt]; omega
              · rw [abs_of_nonneg hge0]; omega
            exact hk0 (hr_zero_out k0 hge)
          have hpos0 : 0 < r k0 := lt_of_le_of_ne (hr_nonneg k0) (Ne.symm hk0)
          exact lt_of_lt_of_le hpos0 (hkm_max k0 hk0_in)
        let S := (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun k => r k = r km
        have hSne : S.Nonempty := ⟨km, Finset.mem_filter.mpr ⟨hkm_mem, rfl⟩⟩
        let kL := S.min' hSne
        have hkL_mem : kL ∈ S := Finset.min'_mem S hSne
        have hkL_icc : kL ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := (Finset.mem_filter.mp hkL_mem).1
        have hkL_eq : r kL = r km := (Finset.mem_filter.mp hkL_mem).2
        have hkL_abs : |kL| < (n : ℤ) := by
          by_contra hge
          have := hr_zero_out kL (not_lt.mp hge)
          linarith
        have hpred_mem : kL - 1 ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
          rw [Finset.mem_Icc] at hkL_icc ⊢; have := abs_lt.mp hkL_abs; omega
        have hsucc_mem : kL + 1 ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
          rw [Finset.mem_Icc] at hkL_icc ⊢; have := abs_lt.mp hkL_abs; omega
        have hpred_lt : r (kL - 1) < r km := by
          refine lt_of_le_of_ne (hkm_max (kL - 1) hpred_mem) ?_
          intro heq
          have hmemS : kL - 1 ∈ S := Finset.mem_filter.mpr ⟨hpred_mem, heq⟩
          have hmin := Finset.min'_le S (kL - 1) hmemS
          omega
        have hsucc_le : r (kL + 1) ≤ r km := hkm_max (kL + 1) hsucc_mem
        have hsub := hr_subharm kL (le_of_lt hkL_abs)
        linarith
      intro k
      have := hr_zero k
      dsimp [r] at this
      linarith
    -- Step 4: Exact Conservation Law for B2
    have hB2_zero : B2 (fun _ => 0) = 0 := by
      have hd0 : ∀ k : ℤ, dF (fun _ => 0) k = 0 := by
        intro k
        dsimp only [dF]
        rw [hsf_zero, zero_sub, max_eq_left_iff]
        have := hfT_nonneg (n - 1) k
        dsimp only [fO]; omega
      simp [B2, hd0]
    have hB2_step : ∀ {c d : Fin (2 * n + 1) → ℤ},
        Relation.ReflTransGen Fires (fun _ => 0) c →
        ∀ {i j : Fin (2 * n + 1)}, i < j → c i = c j → d i = c i - 1 → d j = c j + 1 →
        (∀ t, t ≠ i → t ≠ j → d t = c t) →
        B2 d = B2 c +
          2 * (if fO (c i) ≤ sf c (c i)
               then cnt c (c i) - 2
               else dF c (c i - 1) + dF c (c i + 1)) := by
      intro c d hc i j hij heq hdi hdj hrest
      set v : ℤ := c i
      have hsf_cd : ∀ k : ℤ, sf d k = sf c k + if k = v then 1 else 0 :=
        hsf_fires hij heq hdi hdj hrest
      have hd_reach : Relation.ReflTransGen Fires (fun _ => 0) d :=
        Relation.ReflTransGen.tail hc ⟨i, j, hij, heq, hdi, hdj, hrest⟩
      have hv_lt : |v| < (n : ℤ) := by
        by_contra hge
        have hsf_d := (hsf_bounds hd_reach v).2
        have hsf_c := (hsf_bounds hc v).1
        have hf0 := hfT_zero n (not_lt.mp hge)
        have hv1 := hsf_cd v
        rw [if_pos rfl] at hv1
        omega
      have hv_abs := abs_lt.mp hv_lt
      have hvm1_mem : v - 1 ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hv_mem : v ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hvp1_mem : v + 1 ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      by_cases hind : fO v ≤ sf c v
      · rw [if_pos hind]
        have hd_eq : ∀ k : ℤ, dF d k = dF c k + if k = v then 1 else 0 := by
          intro k; dsimp only [dF]; rw [hsf_cd k]
          by_cases hkv : k = v
          · subst hkv; rw [if_pos rfl]; omega
          · rw [if_neg hkv]; simp only [add_zero]
        have hro_eq : ∀ k : ℤ, rO d k = rO c k := by
          intro k; dsimp only [rO]; rw [hsf_cd k]
          by_cases hkv : k = v
          · subst hkv; rw [if_pos rfl]; omega
          · rw [if_neg hkv]; omega
        have hro_v : rO c v = 0 := by dsimp only [rO]; omega
        have hsum1 :
            (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (dF d k - dF d (k + 1)) ^ 2) -
            (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (dF c k - dF c (k + 1)) ^ 2) =
            2 * (2 * dF c v - dF c (v - 1) - dF c (v + 1) + 1) := by
          rw [← Finset.sum_sub_distrib]
          have hmem2 : v ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase (v - 1) :=
            Finset.mem_erase.mpr ⟨by omega, hv_mem⟩
          rw [← Finset.add_sum_erase _ _ hvm1_mem, ← Finset.add_sum_erase _ _ hmem2]
          have hrest0 :
              ∑ k ∈ ((Finset.Icc (-(n : ℤ)) (n : ℤ)).erase (v - 1)).erase v,
                ((dF d k - dF d (k + 1)) ^ 2 - (dF c k - dF c (k + 1)) ^ 2) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hkv : k ≠ v := (Finset.mem_erase.mp hk).1
            have hkm : k ≠ v - 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have hk1 : k + 1 ≠ v := by omega
            rw [hd_eq k, hd_eq (k + 1), if_neg hkv, if_neg hk1]; ring
          rw [hrest0, add_zero]
          have h_vm1 : v - 1 + 1 = v := by ring
          rw [h_vm1, hd_eq (v - 1), hd_eq v, hd_eq (v + 1),
              if_neg (by omega), if_pos rfl, if_neg (by omega)]
          ring
        have hsum2 :
            (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), dF d k * (rO d (k - 1) + rO d (k + 1))) -
            (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), dF c k * (rO c (k - 1) + rO c (k + 1))) =
            rO c (v - 1) + rO c (v + 1) := by
          rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hv_mem]
          have hrest0 :
              ∑ k ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase v,
                (dF d k * (rO d (k - 1) + rO d (k + 1)) -
                 dF c k * (rO c (k - 1) + rO c (k + 1))) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hkv : k ≠ v := (Finset.mem_erase.mp hk).1
            rw [hd_eq k, if_neg hkv, hro_eq, hro_eq]; ring
          rw [hrest0, add_zero, hd_eq v, if_pos rfl, hro_eq, hro_eq]; ring
        have hsplit : ∀ k : ℤ, dF c k - rO c k = sf c k - fO k := fun k => by
          dsimp only [dF, rO]; omega
        have hlap := hcnt_lap c v
        have hfolap := hfO_lap v
        rw [if_pos hv_lt] at hfolap
        have h0eq : dF d 0 = dF c 0 + if v = 0 then 1 else 0 := by
          rw [hd_eq 0]
          by_cases hv0 : v = 0
          · rw [if_pos hv0.symm, if_pos hv0]
          · rw [if_neg (Ne.symm hv0), if_neg hv0]
        have hs_m1 := hsplit (v - 1)
        have hs_0 := hsplit v
        have hs_p1 := hsplit (v + 1)
        dsimp only [B2]
        by_cases hv0 : v = 0
        · simp only [hv0, ite_true] at h0eq hlap hfolap hsum1 hsum2 hro_v hs_m1 hs_0 hs_p1 ⊢; linarith
        · simp only [hv0, ite_false] at h0eq hlap hfolap ⊢; linarith
      · rw [if_neg hind]
        have hd_eq : ∀ k : ℤ, dF d k = dF c k := by
          intro k; dsimp only [dF]; rw [hsf_cd k]
          by_cases hkv : k = v
          · subst hkv; rw [if_pos rfl]; omega
          · rw [if_neg hkv]; simp only [add_zero]
        have hro_eq : ∀ k : ℤ, rO d k = rO c k - if k = v then 1 else 0 := by
          intro k; dsimp only [rO]; rw [hsf_cd k]
          by_cases hkv : k = v
          · subst hkv; rw [if_pos rfl]; omega
          · rw [if_neg hkv]; simp only [add_zero, sub_zero]
        have hsum1 :
            ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (dF d k - dF d (k + 1)) ^ 2 =
            ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (dF c k - dF c (k + 1)) ^ 2 :=
          Finset.sum_congr rfl fun k _ => by rw [hd_eq k, hd_eq (k + 1)]
        have hsum2 :
            (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), dF d k * (rO d (k - 1) + rO d (k + 1))) -
            (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), dF c k * (rO c (k - 1) + rO c (k + 1))) =
            -(dF c (v - 1) + dF c (v + 1)) := by
          rw [← Finset.sum_sub_distrib]
          have hmem2 : v + 1 ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase (v - 1) :=
            Finset.mem_erase.mpr ⟨by omega, hvp1_mem⟩
          rw [← Finset.add_sum_erase _ _ hvm1_mem, ← Finset.add_sum_erase _ _ hmem2]
          have hrest0 :
              ∑ k ∈ ((Finset.Icc (-(n : ℤ)) (n : ℤ)).erase (v - 1)).erase (v + 1),
                (dF d k * (rO d (k - 1) + rO d (k + 1)) -
                 dF c k * (rO c (k - 1) + rO c (k + 1))) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hkp : k ≠ v + 1 := (Finset.mem_erase.mp hk).1
            have hkm : k ≠ v - 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have hk1 : k - 1 ≠ v := by omega
            have hk2 : k + 1 ≠ v := by omega
            rw [hd_eq k, hro_eq (k - 1), hro_eq (k + 1), if_neg hk1, if_neg hk2]; ring
          rw [hrest0, add_zero]
          rw [hd_eq (v - 1), hd_eq (v + 1),
              hro_eq (v - 1 - 1), hro_eq (v - 1 + 1),
              hro_eq (v + 1 - 1), hro_eq (v + 1 + 1),
              if_neg (by omega), if_pos (by ring), if_pos (by ring), if_neg (by omega)]
          ring
        dsimp only [B2]
        rw [hd_eq 0, hsum1]
        linarith
    have hB2_mono : ∀ {c d : Fin (2 * n + 1) → ℤ},
        Relation.ReflTransGen Fires (fun _ => 0) c → Fires c d →
        B2 c ≤ B2 d ∧ ∃ q : ℤ, 0 ≤ q ∧ B2 d = B2 c + 2 * q := by
      intro c d hc hstep
      rcases hstep with ⟨i, j, hij, heq, hdi, hdj, hrest⟩
      have h := hB2_step hc hij heq hdi hdj hrest
      by_cases hind : fO (c i) ≤ sf c (c i)
      · rw [if_pos hind] at h
        have hge2 : (2 : ℤ) ≤ cnt c (c i) := by
          have hsub : ({i, j} : Finset (Fin (2 * n + 1))) ⊆
              Finset.univ.filter fun t => c t = c i := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases ht with rfl | rfl
            · rfl
            · exact heq.symm
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair (ne_of_lt hij)] at hle
          dsimp only [cnt]
          exact_mod_cast hle
        exact ⟨by linarith, ⟨cnt c (c i) - 2, by omega, h⟩⟩
      · rw [if_neg hind] at h
        have hd1 : 0 ≤ dF c (c i - 1) := le_max_left _ _
        have hd2 : 0 ≤ dF c (c i + 1) := le_max_left _ _
        exact ⟨by linarith, ⟨dF c (c i - 1) + dF c (c i + 1), by omega, h⟩⟩
    have hB2_even : ∀ {c : Fin (2 * n + 1) → ℤ},
        Relation.ReflTransGen Fires (fun _ => 0) c →
        0 ≤ B2 c ∧ ∃ t : ℤ, B2 c = 2 * t := by
      intro c hc
      induction hc with
      | refl => rw [hB2_zero]; exact ⟨le_refl 0, 0, by ring⟩
      | tail hprev hstep ih =>
        obtain ⟨_, q, hq0, hqeq⟩ := hB2_mono hprev hstep
        obtain ⟨t, ht⟩ := ih.2
        exact ⟨by linarith, ⟨t + q, by linarith⟩⟩
    have hB2_bad : ∀ {c d : Fin (2 * n + 1) → ℤ},
        Relation.ReflTransGen Fires (fun _ => 0) c → Fires c d → ¬ SD c d →
        B2 c + 2 ≤ B2 d := by
      intro c d hc hstep hbad
      rcases hstep with ⟨i, j, hij, heq, hdi, hdj, hrest⟩
      have h := hB2_step hc hij heq hdi hdj hrest
      have hind : fO (c i) ≤ sf c (c i) := by
        by_contra hnot
        exact hbad ⟨i, j, hij, heq, hdi, hdj, hrest, fun h' => absurd h' hnot⟩
      have hnotmm : ¬ ((∀ k, c k = c i → i ≤ k) ∧ (∀ k, c k = c j → k ≤ j)) := by
        intro hmm
        exact hbad ⟨i, j, hij, heq, hdi, hdj, hrest, fun _ => hmm⟩
      have hge3 : (3 : ℤ) ≤ cnt c (c i) := by
        simp only [not_and_or, not_forall, not_le] at hnotmm
        obtain ⟨k, hkc, hklt⟩ | ⟨k, hkc, hkgt⟩ := hnotmm
        · have hsub : ({k, i, j} : Finset (Fin (2 * n + 1))) ⊆
              Finset.univ.filter fun t => c t = c i := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases ht with rfl | rfl | rfl
            · exact hkc
            · rfl
            · exact heq.symm
          have hcard3 : ({k, i, j} : Finset (Fin (2 * n + 1))).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hklt, ne_of_lt (lt_trans hklt hij)]),
                Finset.card_pair (ne_of_lt hij)]
          have hle := Finset.card_le_card hsub
          rw [hcard3] at hle
          dsimp only [cnt]
          exact_mod_cast hle
        · have hsub : ({k, i, j} : Finset (Fin (2 * n + 1))) ⊆
              Finset.univ.filter fun t => c t = c i := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases ht with rfl | rfl | rfl
            · exact hkc.trans heq.symm
            · rfl
            · exact heq.symm
          have hcard3 : ({k, i, j} : Finset (Fin (2 * n + 1))).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [ne_of_gt (lt_trans hij hkgt), ne_of_gt hkgt]),
                Finset.card_pair (ne_of_lt hij)]
          have hle := Finset.card_le_card hsub
          rw [hcard3] at hle
          dsimp only [cnt]
          exact_mod_cast hle
      rw [if_pos hind] at h
      linarith
    have hB2_term : B2 a = 2 * (n : ℤ) := by
      have hd : ∀ k : ℤ, dF a k = max 0 ((n : ℤ) - |k|) := by
        intro k
        dsimp only [dF]
        rw [hsf_term k, hfT_sub_fO k]
        exact max_eq_right (le_max_left _ _)
      have hro : ∀ k : ℤ, rO a k = 0 := by
        intro k
        dsimp only [rO]
        rw [hsf_term k, max_eq_left_iff]
        have := hfT_sub_fO k
        have : 0 ≤ max 0 ((n : ℤ) - |k|) := le_max_left _ _
        linarith
      dsimp only [B2]
      simp only [hro, add_zero, mul_zero, Finset.sum_const_zero, sub_zero]
      have hd0 : dF a 0 = (n : ℤ) := by rw [hd 0, abs_zero, sub_zero, max_eq_right (by omega)]
      have hsq : ∀ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (dF a k - dF a (k + 1)) ^ 2 = if k = (n : ℤ) then 0 else 1 := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [hd k, hd (k + 1)]
        by_cases hkn : k = (n : ℤ)
        · subst hkn
          rw [if_pos rfl, abs_of_nonneg (by omega : (0 : ℤ) ≤ n),
              abs_of_nonneg (by omega : (0 : ℤ) ≤ n + 1),
              max_eq_left (by omega), max_eq_left (by omega)]
          ring
        · rw [if_neg hkn]
          rcases lt_or_ge k 0 with hneg | hnn
          · rw [abs_of_neg hneg, abs_of_nonpos (by omega),
                max_eq_right (by omega), max_eq_right (by omega)]; ring
          · rw [abs_of_nonneg hnn, abs_of_nonneg (by omega),
                max_eq_right (by omega), max_eq_right (by omega)]; ring
      rw [Finset.sum_congr rfl hsq]
      have hsum_val :
          ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (if k = (n : ℤ) then (0 : ℤ) else 1) = 2 * (n : ℤ) := by
        have hn_mem : (n : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) :=
          Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩
        rw [← Finset.add_sum_erase _ _ hn_mem, if_pos rfl, zero_add]
        have h1' :
            ∑ k ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase (n : ℤ),
              (if k = (n : ℤ) then (0 : ℤ) else 1) =
            ∑ _k ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase (n : ℤ), (1 : ℤ) :=
          Finset.sum_congr rfl fun k hk => if_neg (Finset.mem_erase.mp hk).1
        rw [h1', Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : ((Finset.Icc (-(n : ℤ)) (n : ℤ)).erase (n : ℤ)).card = 2 * n := by
          rw [Finset.card_erase_of_mem hn_mem, Int.card_Icc]; omega
        exact_mod_cast hcard
      rw [hd0, hsum_val]
      ring
    -- Step 5: Induction on ReflTransGen Fires using H1 and H2
    have hkey : ∀ s : Fin (2 * n + 1) → ℤ,
        Relation.ReflTransGen Fires (fun _ => 0) s →
        ∀ t : Fin (2 * n + 1) → ℤ,
          Relation.ReflTransGen SD s t →
          Function.Injective t →
          2 * (inversionCount t : ℤ) ≤ max 2 (B2 s) := by
      intro s hs
      induction hs with
      | refl =>
        intro t hst ht_inj
        have ht1 := h1 n hn (fun _ => 0) (fun _ => 0) t .refl hB2_zero (Or.inl rfl) hst ht_inj
        rw [hB2_zero]
        omega
      | tail hprev hstep ih =>
        rename_i s0 s1
        intro t ht_sort ht_inj
        by_cases hsort : SD s0 s1
        · have hst0 : Relation.ReflTransGen SD s0 t := Relation.ReflTransGen.head hsort ht_sort
          have hle := ih t hst0 ht_inj
          have hmono := (hB2_mono hprev hstep).1
          exact le_trans hle (max_le_max_left 2 hmono)
        · have hjump := hB2_bad hprev hstep hsort
          obtain ⟨hnn, q, hq⟩ := hB2_even hprev
          by_cases hzero : B2 s0 = 0
          · have ht1 := h1 n hn s0 s1 t hprev hzero (Or.inr hstep) ht_sort ht_inj
            have hle2 : (2 : ℤ) ≤ max 2 (B2 s1) := le_max_left _ _
            omega
          · have hge2 : (2 : ℤ) ≤ B2 s0 := by omega
            obtain ⟨t0, ht0_sort, ht0_inj, ht_le⟩ :=
              h2 n hn s0 s1 t hprev hstep hsort ht_sort ht_inj
            have hih := ih t0 ht0_sort ht0_inj
            rw [max_eq_right hge2] at hih
            have hle_max : B2 s1 ≤ max 2 (B2 s1) := le_max_right _ _
            omega
    have hfinal := hkey a hreach a .refl hinj
    rw [hB2_term] at hfinal
    have hmax : max (2 : ℤ) (2 * (n : ℤ)) = 2 * (n : ℤ) := max_eq_right (by omega)
    rw [hmax] at hfinal
    omega

end OMA.R_oeis_a282901_R1
