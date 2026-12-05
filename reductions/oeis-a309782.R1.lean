import OMAStatements.S_oeis_a309782

-- Reduction oeis-a309782.R1 of A309782: The sequence S is always extended with the smallest integer not yet present that begins with the sum of the two digits enclosing t
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a309782_R1

open OMA.S_oeis_a309782

private theorem prefixPow {s : ℕ} (hs : 0 < s) (k : ℕ) :
    decDigits s <+: decDigits (10 ^ k * s) := by
  simp only [decDigits]
  rw [Nat.digits_base_pow_mul (by decide) hs, List.reverse_append]
  exact ⟨(List.replicate k 0).reverse, rfl⟩

private theorem prefixAbove (s B : ℕ) : ∃ m > B, decDigits s <+: decDigits m := by
  cases s with
  | zero => exact ⟨B + 1, Nat.lt_succ_self B, by simp [decDigits]⟩
  | succ s =>
    have hpow : B < 10 ^ B := Nat.lt_pow_self (by decide)
    have hle : 10 ^ B ≤ 10 ^ B * s.succ := Nat.le_mul_of_pos_right _ (Nat.succ_pos s)
    exact ⟨10^B * s.succ, hpow.trans_le hle, prefixPow (Nat.succ_pos s) B⟩

private theorem prefixInfinite (s : ℕ) : {m : ℕ | 0 < m ∧ decDigits s <+: decDigits m}.Infinite := by
  intro h
  obtain ⟨B, hB⟩ := h.bddAbove
  obtain ⟨m, hmB, hm⟩ := prefixAbove s B
  exact (not_le_of_gt hmB) (hB (show m ∈ {m : ℕ | 0 < m ∧ decDigits s <+: decDigits m} from
    ⟨Nat.zero_le B |>.trans_lt hmB, hm⟩))

private theorem prefixUnused (s : ℕ) (l : List ℕ) :
    ∃ m, 0 < m ∧ m ∉ l ∧ decDigits s <+: decDigits m := by
  obtain ⟨m, hm, hnot⟩ := (prefixInfinite s).exists_notMem_finset l.toFinset
  exact ⟨m, hm.1, by simpa using hnot, hm.2⟩

private theorem nextSpec (l : List ℕ) :
    let s := l.getD (l.length - 2) 0 % 10 + (decDigits (l.getD (l.length - 1) 0)).headD 0
    0 < next l ∧ next l ∉ l ∧ decDigits s <+: decDigits (next l) := by
  let s := l.getD (l.length - 2) 0 % 10 + (decDigits (l.getD (l.length - 1) 0)).headD 0
  obtain ⟨m, hm⟩ := prefixUnused s l
  exact Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ decDigits s <+: decDigits m}) ⟨m, hm⟩

private theorem nextLe (l : List ℕ) {m : ℕ} (hm : 0 < m) (hnot : m ∉ l)
    (hpre : decDigits
      (l.getD (l.length - 2) 0 % 10 + (decDigits (l.getD (l.length - 1) 0)).headD 0)
      <+: decDigits m) : next l ≤ m := by
  unfold next
  exact Nat.sInf_le ⟨hm,hnot,hpre⟩

private theorem tabLength (k : ℕ) : (tab k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [tab, List.length_append, List.length_singleton, ih]

private theorem tabPrefix {i j : ℕ} (hij : i ≤ j) : tab i <+: tab j := by
  induction j, hij using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j hj ih => exact ih.trans ⟨[next (tab j)], rfl⟩

private theorem tabGetDPersist {i j t : ℕ} (hij : i ≤ j) (ht : t < i + 2) :
    (tab j).getD t 0 = (tab i).getD t 0 := by
  obtain ⟨l, hl⟩ := tabPrefix hij
  rw [← hl]
  exact List.getD_append _ _ _ _ (by simpa only [tabLength] using ht)

private theorem occursOfMemTab {m k : ℕ} (hm : m ∈ tab k) : ∃ n, 1 ≤ n ∧ a n = m := by
  obtain ⟨i, hi, him⟩ := List.mem_iff_getElem.mp hm
  have hi' : i < k + 2 := by simpa only [tabLength] using hi
  refine ⟨i + 1, by omega, ?_⟩
  have he : (tab (i + 1)).getD i 0 = (tab k).getD i 0 := by
    rcases le_total k (i + 1) with h | h
    · exact tabGetDPersist h hi'
    · exact (tabGetDPersist h (by omega)).symm
  simpa only [a, Nat.add_sub_cancel, he, List.getD_eq_getElem _ _ hi] using him


private theorem tabMemPersist {i j m : ℕ} (hij : i ≤ j) (hm : m ∈ tab i) : m ∈ tab j := by
  obtain ⟨l, hl⟩ := tabPrefix hij
  rw [← hl]
  exact List.mem_append_left _ hm

private theorem nextAtInjective : Function.Injective (fun k => next (tab k)) := by
  have key {i j : ℕ} (hij : i < j) : next (tab i) ≠ next (tab j) := by
    intro he
    have hmem : next (tab i) ∈ tab (i + 1) := by rw [tab]; simp
    exact (nextSpec (tab j)).2.1 (he ▸ tabMemPersist hij hmem)
  intro i j he
  exact le_antisymm (le_of_not_gt fun h => key h he.symm) (le_of_not_gt fun h => key h he)

private theorem fairness {m : ℕ} (hm : 0 < m)
    (hrequest : {k : ℕ | decDigits
      ((tab k).getD ((tab k).length - 2) 0 % 10 +
        (decDigits ((tab k).getD ((tab k).length - 1) 0)).headD 0) <+: decDigits m}.Infinite) :
    ∃ n, 1 ≤ n ∧ a n = m := by
  by_contra habsent
  have hmiss (k : ℕ) : m ∉ tab k := fun hmem => habsent (occursOfMemTab hmem)
  have himage := hrequest.image (f := fun k => next (tab k)) nextAtInjective.injOn
  apply himage
  apply (Set.finite_Iic m).subset
  rintro _ ⟨k, hk, rfl⟩
  exact nextLe (tab k) hm (hmiss k) hk


private theorem decDigitsNonempty {m : ℕ} (hm : 0 < m) : decDigits m ≠ [] := by
  exact List.reverse_ne_nil_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne')

private theorem leadingDigitBounds {m : ℕ} (hm : 0 < m) :
    1 ≤ (decDigits m).headD 0 ∧ (decDigits m).headD 0 ≤ 9 := by
  have hne := decDigitsNonempty hm
  have hd (l : List ℕ) (hl : l ≠ []) : l.headD 0 = l.head hl := by
    cases l with
    | nil => contradiction
    | cons x xs => rfl
  have h0 := Nat.getLast_digit_ne_zero 10 hm.ne'
  rw [List.getLast_eq_head_reverse] at h0
  have hpos : 0 < (decDigits m).headD 0 := by
    rw [hd _ hne]
    exact Nat.pos_of_ne_zero h0
  have hmem : (decDigits m).headD 0 ∈ Nat.digits 10 m := by
    rw [hd _ hne, ← List.mem_reverse]
    exact List.head_mem hne
  have hlt := Nat.digits_lt_base (by decide : 1 < 10) hmem
  omega

private theorem headD_eq_of_prefix {s m : ℕ} (hs : decDigits s ≠ [])
    (h : decDigits s <+: decDigits m) : (decDigits m).headD 0 = (decDigits s).headD 0 := by
  obtain ⟨l, hl⟩ := h
  rw [← hl]
  cases hd : decDigits s with
  | nil => exact (hs hd).elim
  | cons x xs => rfl

private theorem singleDigit {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) : decDigits d = [d] := by
  rw [decDigits, Nat.digits_of_lt 10 d (by omega) (by omega)]
  rfl

private theorem leadingDigitPrefix {m : ℕ} (hm : 0 < m) :
    ∃ d, 1 ≤ d ∧ d ≤ 9 ∧ decDigits d <+: decDigits m := by
  let d := (decDigits m).headD 0
  obtain ⟨hd1, hd9⟩ := leadingDigitBounds hm
  refine ⟨d, hd1, hd9, ?_⟩
  rw [singleDigit hd1 hd9]
  cases hd : decDigits m with
  | nil => exact (decDigitsNonempty hm hd).elim
  | cons x xs => exact ⟨xs, rfl⟩

private theorem smallHead {s : ℕ} (hs1 : 1 ≤ s) (hs18 : s ≤ 18) :
    (decDigits s).headD 0 = if s ≤ 9 then s else 1 := by
  by_cases hs9 : s ≤ 9
  · simp [singleDigit hs1 hs9, hs9]
  · interval_cases s <;> decide


private theorem aAt {k i : ℕ} (hi : i < k + 2) :
    a (i + 1) = (tab k).getD i 0 := by
  simp only [a, Nat.add_sub_cancel]
  rcases le_total (i + 1) k with h | h
  · exact (tabGetDPersist h (by omega)).symm
  · exact tabGetDPersist h hi

private theorem aNext (k : ℕ) : a (k + 3) = next (tab k) := by
  change a ((k + 2) + 1) = _
  rw [aAt (k := k + 1) (by omega), tab]
  rw [List.getD_append_right _ _ _ _ (by rw [tabLength]), tabLength, Nat.sub_self]
  rfl

private theorem getDPenultimate (k : ℕ) :
    (tab k).getD ((tab k).length - 2) 0 = a (k + 1) := by
  rw [tabLength, Nat.add_sub_cancel]
  exact (aAt (by omega)).symm

private theorem getDLast (k : ℕ) :
    (tab k).getD ((tab k).length - 1) 0 = a (k + 2) := by
  rw [tabLength]
  change (tab k).getD (k + 1) 0 = a ((k + 1) + 1)
  exact (aAt (by omega)).symm

private theorem tabPositive (k : ℕ) {m : ℕ} (hm : m ∈ tab k) : 0 < m := by
  induction k with
  | zero =>
    simp [tab] at hm
    rcases hm with rfl | rfl <;> decide
  | succ k ih =>
    rw [tab, List.mem_append, List.mem_singleton] at hm
    rcases hm with h | rfl
    · exact ih h
    · exact (nextSpec (tab k)).1

private theorem aPositive (i : ℕ) : 0 < a (i + 1) := by
  have hi : i < (tab i).length := by rw [tabLength]; omega
  rw [aAt (k := i) (by omega), List.getD_eq_getElem _ _ hi]
  exact tabPositive i (List.getElem_mem _)

/-- A uniformly long finite word obeying the independent digit counters must
    request every one-digit prefix. The first use of each counter is free. -/
def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ 9 → ∃ N : ℕ, ∀ s l : ℕ → ℕ,
    (∀ k < N, 1 ≤ s k ∧ s k ≤ 18) →
    (∀ k < N, l k < 10) →
    (∀ k, k + 2 < N →
      s (k + 2) = l k + (if s (k + 1) ≤ 9 then s (k + 1) else 1)) →
    (∀ i j, i < j → j < N → s i = s j →
      (∀ k, i < k → k < j → s k ≠ s i) →
      l j = (l i + 1) % 10) →
    ∃ k < N, s k = d

/-- Arbitrarily late, arbitrarily long windows with independent counters,
    despite the overlap between requests for prefix 1 and prefixes 10 to 18. -/
def H2 : Prop :=
  ∀ B N : ℕ, ∃ t ≥ B,
    let s := fun k : ℕ => a (k + 1) % 10 + (decDigits (a (k + 2))).headD 0
    let l := fun k : ℕ => a (k + 3) % 10
    ∀ i j, i < j → j < N → s (t + i) = s (t + j) →
      (∀ k, i < k → k < j → s (t + k) ≠ s (t + i)) →
      l (t + j) = (l (t + i) + 1) % 10

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309782.main := by
  intro h1 h2 m hm
  obtain ⟨d, hd1, hd9, hdm⟩ := leadingDigitPrefix hm
  obtain ⟨N, hN⟩ := h1 d hd1 hd9
  apply fairness hm
  intro hfinite
  obtain ⟨B, hB⟩ := hfinite.bddAbove
  obtain ⟨t, ht, hphase⟩ := h2 (B + 1) N
  let s := fun k : ℕ => a (k + 1) % 10 + (decDigits (a (k + 2))).headD 0
  let l := fun k : ℕ => a (k + 3) % 10
  have hsBounds (k : ℕ) : 1 ≤ s k ∧ s k ≤ 18 := by
    obtain ⟨hd1, hd9⟩ := leadingDigitBounds (m := a (k + 2)) (aPositive (k + 1))
    have hmod := Nat.mod_lt (a (k + 1)) (by decide : 0 < 10)
    dsimp only [s]
    omega
  have hsRule (k : ℕ) : s (k + 2) = l k + (if s (k + 1) ≤ 9 then s (k + 1) else 1) := by
    have hcompat : decDigits (s (k + 1)) <+: decDigits (a (k + 4)) := by
      rw [show k + 4 = (k + 1) + 3 by omega, aNext]
      simpa only [s, getDPenultimate, getDLast] using (nextSpec (tab (k + 1))).2.2
    have hlead := headD_eq_of_prefix
      (decDigitsNonempty (hsBounds (k + 1)).1) hcompat
    rw [smallHead (hsBounds (k + 1)).1 (hsBounds (k + 1)).2] at hlead
    change a (k + 3) % 10 + (decDigits (a (k + 4))).headD 0 = _
    rw [hlead]
  have hshift (k : ℕ) :
      s (t + (k + 2)) = l (t + k) +
        (if s (t + (k + 1)) ≤ 9 then s (t + (k + 1)) else 1) := by
    simpa only [Nat.add_assoc] using hsRule (t + k)
  obtain ⟨k, _, hk⟩ := hN (fun k => s (t + k)) (fun k => l (t + k))
    (fun k _ => hsBounds (t + k)) (fun k _ => Nat.mod_lt _ (by decide))
    (fun k _ => hshift k) hphase
  have hmember : t + k ∈ {j : ℕ | decDigits
      ((tab j).getD ((tab j).length - 2) 0 % 10 +
        (decDigits ((tab j).getD ((tab j).length - 1) 0)).headD 0) <+: decDigits m} := by
    simp only [Set.mem_ofPred_eq, getDPenultimate, getDLast]
    change decDigits (s (t + k)) <+: decDigits m
    rw [hk]
    exact hdm
  have := hB hmember
  omega

end OMA.R_oeis_a309782_R1
