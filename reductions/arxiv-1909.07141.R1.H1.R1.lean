import OMAReductions.R_arxiv_1909_07141_R1
import Mathlib.Tactic

/-!
# Reduction of `arxiv-1909.07141.R1.H1`: unconditional proof of `n = 2` and split of `n = 3` vs `n ≥ 4`

We prove the two-agent balanced-word quota theorem (`n = 2`, two cuts) unconditionally in Lean 4 via
a discrete cyclic-window telescoping identity and discrete intermediate value theorem, and split the
remaining `n ≥ 3` balanced-word quota problem into the three-agent four-cut case (`H1`) and the
general `n ≥ 4` case (`H2`).
-/

namespace OMA.R_arxiv_1909_07141_R1_H1_R1

/-- Three-agent balanced colored words admit four-cut partitions meeting all integer quotas. -/
def H1 : Prop := ∀ (N L : ℕ) (w : Fin L → Fin 3), 0 < N →
  let cnt (i : Fin 3) (j : Fin (L + 1)) :=
    (Finset.univ.filter fun h : Fin L => h.val < j.val ∧ w h = i).card
  (∀ i, cnt i (Fin.last L) = N) →
  ∀ (a : Fin 3 → ℕ), ∑ i, a i ≤ N →
    ∃ (q : Fin 6 → Fin (L + 1)) (o : Fin 5 → Fin 3),
      Monotone q ∧ q 0 = 0 ∧ q (Fin.last 5) = Fin.last L ∧
      ∀ i, a i ≤ ∑ j, if o j = i then
        cnt i (q j.succ) - cnt i (q j.castSucc) else 0

/-- Balanced colored words for `n ≥ 4` agents admit `(2n - 2)`-cut partitions meeting all integer quotas. -/
def H2 : Prop := ∀ (n : ℕ), 4 ≤ n → ∀ (N L : ℕ) (w : Fin L → Fin n), 0 < N →
  let cnt (i : Fin n) (j : Fin (L + 1)) :=
    (Finset.univ.filter fun h : Fin L => h.val < j.val ∧ w h = i).card
  (∀ i, cnt i (Fin.last L) = N) →
  ∀ (a : Fin n → ℕ), ∑ i, a i ≤ N →
    ∃ (q : Fin (2 * n - 2 + 2) → Fin (L + 1)) (o : Fin (2 * n - 2 + 1) → Fin n),
      Monotone q ∧ q 0 = 0 ∧ q (Fin.last _) = Fin.last L ∧
      ∀ i, a i ≤ ∑ j, if o j = i then
        cnt i (q j.succ) - cnt i (q j.castSucc) else 0

lemma prefix_step_two {L : ℕ} (w : Fin L → Fin 2) (m : ℕ) (hm : m < L) :
    ((Finset.univ.filter fun h : Fin L => h.val < m + 1 ∧ w h = 0).card =
        (Finset.univ.filter fun h : Fin L => h.val < m ∧ w h = 0).card + 1 ∧
      (Finset.univ.filter fun h : Fin L => h.val < m + 1 ∧ w h = 1).card =
        (Finset.univ.filter fun h : Fin L => h.val < m ∧ w h = 1).card) ∨
    ((Finset.univ.filter fun h : Fin L => h.val < m + 1 ∧ w h = 0).card =
        (Finset.univ.filter fun h : Fin L => h.val < m ∧ w h = 0).card ∧
      (Finset.univ.filter fun h : Fin L => h.val < m + 1 ∧ w h = 1).card =
        (Finset.univ.filter fun h : Fin L => h.val < m ∧ w h = 1).card + 1) := by
  let hmFin : Fin L := ⟨m, hm⟩
  have hfilter : ∀ i : Fin 2,
      (Finset.univ.filter fun h : Fin L => h.val < m + 1 ∧ w h = i) =
        if w hmFin = i then
          insert hmFin (Finset.univ.filter fun h : Fin L => h.val < m ∧ w h = i)
        else
          (Finset.univ.filter fun h : Fin L => h.val < m ∧ w h = i) := by
    intro i
    ext h
    by_cases hwi : w hmFin = i
    · simp only [if_pos hwi, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hw⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact Or.inr ⟨hlt', hw⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hlt', hw⟩)
        · exact ⟨Nat.lt_succ_self m, hwi⟩
        · exact ⟨Nat.lt_succ_of_lt hlt', hw⟩
    · simp only [if_neg hwi, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hw⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact ⟨hlt', hw⟩
        · exfalso; apply hwi; rw [← hw]; congr 1; exact Fin.ext heq.symm
      · rintro ⟨hlt', hw⟩
        exact ⟨Nat.lt_succ_of_lt hlt', hw⟩
  have hnotmem : ∀ i : Fin 2,
      hmFin ∉ (Finset.univ.filter fun h : Fin L => h.val < m ∧ w h = i) := by
    intro i hmem
    simp only [Finset.mem_filter] at hmem
    exact (Nat.lt_irrefl m) hmem.2.1
  have hval : w hmFin = 0 ∨ w hmFin = 1 := by
    rcases hk : w hmFin with ⟨v, hv⟩
    have hv01 : v = 0 ∨ v = 1 := by omega
    rcases hv01 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hval with h0 | h1
  · left
    have h1' : w hmFin ≠ 1 := by rw [h0]; decide
    refine ⟨?_, ?_⟩
    · rw [hfilter 0, if_pos h0, Finset.card_insert_of_notMem (hnotmem 0)]
    · rw [hfilter 1, if_neg h1']
  · right
    have h0' : w hmFin ≠ 0 := by rw [h1]; decide
    refine ⟨?_, ?_⟩
    · rw [hfilter 0, if_neg h0']
    · rw [hfilter 1, if_pos h1, Finset.card_insert_of_notMem (hnotmem 1)]

lemma prefix_sum_two {L : ℕ} (w : Fin L → Fin 2) (m : ℕ) (hm : m ≤ L) :
    (Finset.univ.filter fun h : Fin L => h.val < m ∧ w h = 0).card +
      (Finset.univ.filter fun h : Fin L => h.val < m ∧ w h = 1).card = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < L := Nat.lt_of_succ_le hm
    have ih' := ih (Nat.le_of_lt hm')
    rcases prefix_step_two w m hm' with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega

lemma prefix_mono_nat {L : ℕ} (w : Fin L → Fin 2) (i : Fin 2) {a b : ℕ} (hab : a ≤ b) :
    (Finset.univ.filter fun h : Fin L => h.val < a ∧ w h = i).card ≤
      (Finset.univ.filter fun h : Fin L => h.val < b ∧ w h = i).card := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact ⟨lt_of_lt_of_le hx.1 hab, hx.2⟩

lemma int_ivt_up {g : ℕ → ℤ} {v : ℤ} :
    ∀ M : ℕ, (∀ t < M, g (t + 1) ≤ g t + 1) → g 0 ≤ v → v ≤ g M → ∃ t ≤ M, g t = v := by
  intro M
  induction M with
  | zero =>
    intro _ h0 hM
    exact ⟨0, le_rfl, le_antisymm h0 hM⟩
  | succ M ih =>
    intro hstep h0 hM
    by_cases hv : v ≤ g M
    · obtain ⟨t, ht, hgt⟩ := ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht)) h0 hv
      exact ⟨t, Nat.le_succ_of_le ht, hgt⟩
    · have hstepM := hstep M (Nat.lt_succ_self M)
      exact ⟨M + 1, le_rfl, by omega⟩

lemma cyclic_window_sum {L K N : ℕ} (c0 : ℕ → ℕ)
    (hc0 : c0 0 = 0) (hKL : K ≤ L) (hcL : c0 L = N) :
    (∑ s ∈ Finset.range L,
      (if s + K ≤ L then (c0 (s + K) : ℤ) - (c0 s : ℤ)
       else (c0 (s + K - L) : ℤ) + (N : ℤ) - (c0 s : ℤ))) = (K : ℤ) * (N : ℤ) := by
  have hsplit_sum := Finset.sum_range_add
    (fun s => if s + K ≤ L then (c0 (s + K) : ℤ) - (c0 s : ℤ)
      else (c0 (s + K - L) : ℤ) + (N : ℤ) - (c0 s : ℤ)) (L - K) K
  rw [Nat.sub_add_cancel hKL] at hsplit_sum
  have h1 : ∑ s ∈ Finset.range (L - K),
      (if s + K ≤ L then (c0 (s + K) : ℤ) - (c0 s : ℤ)
       else (c0 (s + K - L) : ℤ) + (N : ℤ) - (c0 s : ℤ)) =
      (∑ s ∈ Finset.range (L - K), (c0 (K + s) : ℤ)) -
        (∑ s ∈ Finset.range (L - K), (c0 s : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' : s < L - K := Finset.mem_range.mp hs
    rw [if_pos (by omega), Nat.add_comm s K]
  have h2 : ∑ t ∈ Finset.range K,
      (if (L - K + t) + K ≤ L then (c0 ((L - K + t) + K) : ℤ) - (c0 (L - K + t) : ℤ)
       else (c0 ((L - K + t) + K - L) : ℤ) + (N : ℤ) - (c0 (L - K + t) : ℤ)) =
      (∑ t ∈ Finset.range K, ((c0 t : ℤ) + (N : ℤ))) -
        (∑ t ∈ Finset.range K, (c0 (L - K + t) : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t < K := Finset.mem_range.mp ht
    by_cases hzero : t = 0
    · subst hzero
      have heq1 : (L - K + 0) + K = L := by omega
      rw [if_pos (by omega), heq1, hcL, hc0]
      simp
    · rw [if_neg (by omega)]
      have heq2 : (L - K + t) + K - L = t := by omega
      rw [heq2]
  rw [hsplit_sum, h1, h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsumA : (∑ t ∈ Finset.range K, (c0 t : ℤ)) +
      (∑ s ∈ Finset.range (L - K), (c0 (K + s) : ℤ)) =
      ∑ u ∈ Finset.range L, (c0 u : ℤ) := by
    have hsA := Finset.sum_range_add (fun u => (c0 u : ℤ)) K (L - K)
    rw [Nat.add_sub_of_le hKL] at hsA
    exact hsA.symm
  have hsumB : (∑ s ∈ Finset.range (L - K), (c0 s : ℤ)) +
      (∑ t ∈ Finset.range K, (c0 (L - K + t) : ℤ)) =
      ∑ u ∈ Finset.range L, (c0 u : ℤ) := by
    have hsB := Finset.sum_range_add (fun u => (c0 u : ℤ)) (L - K) K
    rw [Nat.sub_add_cancel hKL] at hsB
    exact hsB.symm
  linarith

lemma cyclic_window_step {L K N : ℕ} (c0 : ℕ → ℕ)
    (hc0 : c0 0 = 0) (hcL : c0 L = N) (hKpos : 0 < K) (hKL : K < L)
    (hstep : ∀ m < L, c0 (m + 1) = c0 m ∨ c0 (m + 1) = c0 m + 1) :
    let f := fun s : ℕ =>
      if s + K ≤ L then (c0 (s + K) : ℤ) - (c0 s : ℤ)
      else (c0 (s + K - L) : ℤ) + (N : ℤ) - (c0 s : ℤ)
    f L = f 0 ∧ ∀ s < L, f (s + 1) ≤ f s + 1 := by
  intro f
  refine ⟨?_, ?_⟩
  · dsimp [f]
    rw [if_neg (by omega), if_pos (by omega)]
    have hLK : L + K - L = K := by omega
    rw [hLK, zero_add, hcL, hc0]
    omega
  · intro s hs
    have hsStep := hstep s hs
    dsimp [f]
    by_cases h1 : s + 1 + K ≤ L
    · rw [if_pos h1, if_pos (by omega)]
      have hskStep := hstep (s + K) (by omega)
      have heq : s + 1 + K = s + K + 1 := by omega
      rw [heq]
      rcases hsStep with hA | hA <;> rcases hskStep with hB | hB <;> omega
    · by_cases h2 : s + K ≤ L
      · have hEqL : s + K = L := by omega
        rw [if_neg h1, if_pos h2]
        have hrem : s + 1 + K - L = 1 := by omega
        rw [hrem, hEqL, hcL]
        have h0Step := hstep 0 (by omega)
        simp only [zero_add, hc0] at h0Step
        rcases hsStep with hA | hA <;> rcases h0Step with hB | hB <;> omega
      · rw [if_neg h1, if_neg h2]
        have hremStep := hstep (s + K - L) (by omega)
        have hremEq : s + 1 + K - L = (s + K - L) + 1 := by omega
        rw [hremEq]
        rcases hsStep with hA | hA <;> rcases hremStep with hB | hB <;> omega

lemma exists_cyclic_hit {L N a0 : ℕ} (c0 : ℕ → ℕ)
    (hc0 : c0 0 = 0) (hcL : c0 L = N) (hL : L = 2 * N)
    (ha0_pos : 0 < a0) (ha0_lt : a0 < N)
    (hstep : ∀ m < L, c0 (m + 1) = c0 m ∨ c0 (m + 1) = c0 m + 1) :
    ∃ s < L,
      (if s + 2 * a0 ≤ L then (c0 (s + 2 * a0) : ℤ) - (c0 s : ℤ)
       else (c0 (s + 2 * a0 - L) : ℤ) + (N : ℤ) - (c0 s : ℤ)) = (a0 : ℤ) := by
  let K := 2 * a0
  have hKpos : 0 < K := by omega
  have hKL : K < L := by omega
  let f : ℕ → ℤ := fun s =>
    if s + K ≤ L then (c0 (s + K) : ℤ) - (c0 s : ℤ)
    else (c0 (s + K - L) : ℤ) + (N : ℤ) - (c0 s : ℤ)
  have hsum : ∑ s ∈ Finset.range L, f s = (L : ℤ) * (a0 : ℤ) := by
    have h := cyclic_window_sum c0 hc0 (Nat.le_of_lt hKL) hcL
    dsimp [f]
    have hKN : (K : ℤ) * (N : ℤ) = (L : ℤ) * (a0 : ℤ) := by
      have : K * N = L * a0 := by rw [hL]; dsimp [K]; ring
      exact_mod_cast this
    linarith
  have hne : (Finset.range L).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hex_ge : ∃ s_hi < L, (a0 : ℤ) ≤ f s_hi := by
    by_contra hlt
    simp only [not_exists, not_and, not_le] at hlt
    have hsum_lt : ∑ s ∈ Finset.range L, f s < ∑ _s ∈ Finset.range L, (a0 : ℤ) :=
      Finset.sum_lt_sum_of_nonempty hne (fun s hs => hlt s (Finset.mem_range.mp hs))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
    linarith
  have hex_le : ∃ s_lo < L, f s_lo ≤ (a0 : ℤ) := by
    by_contra hgt
    simp only [not_exists, not_and, not_le] at hgt
    have hsum_gt : ∑ _s ∈ Finset.range L, (a0 : ℤ) < ∑ s ∈ Finset.range L, f s :=
      Finset.sum_lt_sum_of_nonempty hne (fun s hs => hgt s (Finset.mem_range.mp hs))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_gt
    linarith
  obtain ⟨hfL, hfstep⟩ := cyclic_window_step c0 hc0 hcL hKpos hKL hstep
  change f L = f 0 at hfL
  change ∀ s < L, f (s + 1) ≤ f s + 1 at hfstep
  by_cases hf0 : f 0 ≤ (a0 : ℤ)
  · obtain ⟨s_hi, hs_hi_lt, hs_hi⟩ := hex_ge
    obtain ⟨t, ht_le, hft⟩ := int_ivt_up s_hi
      (fun t ht => hfstep t (lt_trans ht hs_hi_lt)) hf0 hs_hi
    exact ⟨t, lt_of_le_of_lt ht_le hs_hi_lt, hft⟩
  · have hf0_gt : (a0 : ℤ) < f 0 := lt_of_not_ge hf0
    obtain ⟨s_lo, hs_lo_lt, hs_lo⟩ := hex_le
    have hfL_gt : (a0 : ℤ) < f (s_lo + (L - s_lo)) := by
      have heq : s_lo + (L - s_lo) = L := Nat.add_sub_of_le (Nat.le_of_lt hs_lo_lt)
      rw [heq, hfL]
      exact hf0_gt
    obtain ⟨t, ht_le, hft⟩ := int_ivt_up (L - s_lo)
      (fun t ht => hfstep (s_lo + t) (by omega))
      hs_lo (le_of_lt hfL_gt)
    have ht_lt : t < L - s_lo := by
      rcases eq_or_lt_of_le ht_le with rfl | hlt
      · linarith
      · exact hlt
    exact ⟨s_lo + t, by omega, hft⟩

lemma two_agent_word_quota :
    ∀ (N L : ℕ) (w : Fin L → Fin 2), 0 < N →
      let cnt (i : Fin 2) (j : Fin (L + 1)) :=
        (Finset.univ.filter fun h : Fin L => h.val < j.val ∧ w h = i).card
      (∀ i, cnt i (Fin.last L) = N) →
      ∀ (a : Fin 2 → ℕ), ∑ i, a i ≤ N →
        ∃ (q : Fin 4 → Fin (L + 1)) (o : Fin 3 → Fin 2),
          Monotone q ∧ q 0 = 0 ∧ q (Fin.last 3) = Fin.last L ∧
          ∀ i, a i ≤ ∑ j, if o j = i then
            cnt i (q j.succ) - cnt i (q j.castSucc) else 0 := by
  intro N L w hN cnt hbal a hsum
  have ha01 : a 0 + a 1 ≤ N := by simpa [Fin.sum_univ_two] using hsum
  let c0 : ℕ → ℕ := fun m => (Finset.univ.filter fun h : Fin L => h.val < m ∧ w h = 0).card
  let c1 : ℕ → ℕ := fun m => (Finset.univ.filter fun h : Fin L => h.val < m ∧ w h = 1).card
  have hc0_zero : c0 0 = 0 := by simp [c0]
  have hc1_zero : c1 0 = 0 := by simp [c1]
  have hc0_L : c0 L = N := by simpa [c0, cnt] using hbal 0
  have hc1_L : c1 L = N := by simpa [c1, cnt] using hbal 1
  have hL : L = 2 * N := by
    have h := prefix_sum_two w L le_rfl
    change c0 L + c1 L = L at h
    omega
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by
    intro ⟨v, hv⟩
    have hv01 : v = 0 ∨ v = 1 := by omega
    rcases hv01 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_cases ha0_zero : a 0 = 0
  · let q : Fin 4 → Fin (L + 1) := ![0, 0, 0, Fin.last L]
    let o : Fin 3 → Fin 2 := ![1, 1, 1]
    refine ⟨q, o, ?_, rfl, rfl, ?_⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [q, Fin.le_iff_val_le_val]
    · intro i
      rcases hfin2 i with rfl | rfl
      · simp [ha0_zero]
      · have hsum3 : (∑ j : Fin 3, if o j = 1 then cnt 1 (q j.succ) - cnt 1 (q j.castSucc) else 0) =
            (cnt 1 0 - cnt 1 0) + (cnt 1 0 - cnt 1 0) + (cnt 1 (Fin.last L) - cnt 1 0) := by
          rw [Fin.sum_univ_three]
          rfl
        rw [hsum3, hbal 1]
        have hcnt0 : cnt 1 0 = 0 := by simp [cnt]
        rw [hcnt0]
        omega
  · by_cases ha0_ge : N ≤ a 0
    · have ha0_eq : a 0 = N := by omega
      have ha1_zero : a 1 = 0 := by omega
      let q : Fin 4 → Fin (L + 1) := ![0, 0, 0, Fin.last L]
      let o : Fin 3 → Fin 2 := ![0, 0, 0]
      refine ⟨q, o, ?_, rfl, rfl, ?_⟩
      · intro x y hxy
        fin_cases x <;> fin_cases y <;> simp_all [q, Fin.le_iff_val_le_val]
      · intro i
        rcases hfin2 i with rfl | rfl
        · have hsum3 : (∑ j : Fin 3, if o j = 0 then cnt 0 (q j.succ) - cnt 0 (q j.castSucc) else 0) =
              (cnt 0 0 - cnt 0 0) + (cnt 0 0 - cnt 0 0) + (cnt 0 (Fin.last L) - cnt 0 0) := by
            rw [Fin.sum_univ_three]
            rfl
          rw [hsum3, hbal 0]
          have hcnt0 : cnt 0 0 = 0 := by simp [cnt]
          rw [hcnt0]
          omega
        · simp [ha1_zero]
    · have ha0_pos : 0 < a 0 := Nat.pos_of_ne_zero ha0_zero
      have ha0_lt : a 0 < N := Nat.lt_of_not_ge ha0_ge
      have hstep0 : ∀ m < L, c0 (m + 1) = c0 m ∨ c0 (m + 1) = c0 m + 1 := by
        intro m hm
        rcases prefix_step_two w m hm with ⟨h0, _⟩ | ⟨h0, _⟩
        · exact Or.inr h0
        · exact Or.inl h0
      obtain ⟨s, hs_lt, hhit⟩ := exists_cyclic_hit c0 hc0_zero hc0_L hL ha0_pos ha0_lt hstep0
      by_cases hsK : s + 2 * a 0 ≤ L
      · rw [if_pos hsK] at hhit
        let q0 : Fin (L + 1) := 0
        let q1 : Fin (L + 1) := ⟨s, by omega⟩
        let q2 : Fin (L + 1) := ⟨s + 2 * a 0, by omega⟩
        let q3 : Fin (L + 1) := Fin.last L
        let q : Fin 4 → Fin (L + 1) := ![q0, q1, q2, q3]
        let o : Fin 3 → Fin 2 := ![1, 0, 1]
        refine ⟨q, o, ?_, rfl, rfl, ?_⟩
        · intro x y hxy
          fin_cases x <;> fin_cases y <;> simp_all [q, q0, q1, q2, q3, Fin.le_iff_val_le_val] <;> omega
        · have hm01_s := prefix_sum_two w s (by omega)
          have hm01_sK := prefix_sum_two w (s + 2 * a 0) hsK
          change c0 s + c1 s = s at hm01_s
          change c0 (s + 2 * a 0) + c1 (s + 2 * a 0) = s + 2 * a 0 at hm01_sK
          have hmono0 : c0 s ≤ c0 (s + 2 * a 0) := prefix_mono_nat w 0 (by omega)
          have hmono1_a : c1 s ≤ c1 (s + 2 * a 0) := prefix_mono_nat w 1 (by omega)
          have hmono1_b : c1 (s + 2 * a 0) ≤ c1 L := prefix_mono_nat w 1 hsK
          intro i
          rcases hfin2 i with rfl | rfl
          · have hsum3 : (∑ j : Fin 3, if o j = 0 then cnt 0 (q j.succ) - cnt 0 (q j.castSucc) else 0) =
                0 + (c0 (s + 2 * a 0) - c0 s) + 0 := by
              rw [Fin.sum_univ_three]
              rfl
            rw [hsum3]
            omega
          · have hsum3 : (∑ j : Fin 3, if o j = 1 then cnt 1 (q j.succ) - cnt 1 (q j.castSucc) else 0) =
                (c1 s - c1 0) + 0 + (c1 L - c1 (s + 2 * a 0)) := by
              rw [Fin.sum_univ_three]
              rfl
            rw [hsum3]
            omega
      · rw [if_neg hsK] at hhit
        let t := s + 2 * a 0 - L
        have ht_le_s : t ≤ s := by dsimp [t]; omega
        have hs_le_L : s ≤ L := Nat.le_of_lt hs_lt
        let q0 : Fin (L + 1) := 0
        let q1 : Fin (L + 1) := ⟨t, by omega⟩
        let q2 : Fin (L + 1) := ⟨s, by omega⟩
        let q3 : Fin (L + 1) := Fin.last L
        let q : Fin 4 → Fin (L + 1) := ![q0, q1, q2, q3]
        let o : Fin 3 → Fin 2 := ![0, 1, 0]
        refine ⟨q, o, ?_, rfl, rfl, ?_⟩
        · intro x y hxy
          fin_cases x <;> fin_cases y <;> simp_all [q, q0, q1, q2, q3, Fin.le_iff_val_le_val] <;> omega
        · have hm01_t := prefix_sum_two w t (by omega)
          have hm01_s := prefix_sum_two w s hs_le_L
          change c0 t + c1 t = t at hm01_t
          change c0 s + c1 s = s at hm01_s
          have hhit_t : (c0 t : ℤ) + (N : ℤ) - (c0 s : ℤ) = (a 0 : ℤ) := hhit
          have hmono0_a : c0 t ≤ c0 s := prefix_mono_nat w 0 ht_le_s
          have hmono0_b : c0 s ≤ c0 L := prefix_mono_nat w 0 hs_le_L
          have hmono1_a : c1 t ≤ c1 s := prefix_mono_nat w 1 ht_le_s
          have ht_def : t + L = s + 2 * a 0 := by dsimp [t]; omega
          intro i
          rcases hfin2 i with rfl | rfl
          · have hsum3 : (∑ j : Fin 3, if o j = 0 then cnt 0 (q j.succ) - cnt 0 (q j.castSucc) else 0) =
                (c0 t - c0 0) + 0 + (c0 L - c0 s) := by
              rw [Fin.sum_univ_three]
              rfl
            rw [hsum3]
            omega
          · have hsum3 : (∑ j : Fin 3, if o j = 1 then cnt 1 (q j.succ) - cnt 1 (q j.castSucc) else 0) =
                0 + (c1 s - c1 t) + 0 := by
              rw [Fin.sum_univ_three]
              rfl
            rw [hsum3]
            omega

theorem main : H1 → H2 → OMA.R_arxiv_1909_07141_R1.H1 := by
  intro h1 h2 n hn
  obtain rfl | rfl | hn4 : n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
  · exact two_agent_word_quota
  · exact h1
  · exact h2 _ hn4

end OMA.R_arxiv_1909_07141_R1_H1_R1
