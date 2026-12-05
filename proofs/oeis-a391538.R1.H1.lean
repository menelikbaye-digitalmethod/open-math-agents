import OMAReductions.R_oeis_a391538_R1

/-!
Reserve the largest coin. Partition the others into three groups with sums
at least the floor of one third of their total.
Each time a chest is selected, use one of its assigned coins.
The first selection of a chest with no assigned coins left receives the reserved coin.

The strategy for the 2025-coin game is due to Fabien Nießen and Silas Rathke.
https://www.mathekalender.de/wp/wp-content/uploads/2026/02/MK2025-Aufgaben-und-Loesungen.pdf
The six initial partitions and complementary pairs below give the bound for all n ≥ 5.
-/

namespace OMA.ChestGameLowerBound

open OMA.S_oeis_a391538

private def baseLabel (first second : Finset ℕ) (coin : ℕ) : Fin 3 :=
  if coin ∈ first then 0 else if coin ∈ second then 1 else 2

private theorem balanced (m : ℕ) (hm : 4 ≤ m) :
    ∃ label : ℕ → Fin 3, ∀ i,
      (m + 1) * m / 6 ≤ ∑ c ∈ (Finset.Icc 1 m).filter (fun c => label c = i), c := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      by_cases small : m ≤ 9
      · interval_cases m
        · exact ⟨baseLabel {3} {1, 2}, by decide⟩
        · exact ⟨baseLabel {5} {1, 4}, by decide⟩
        · exact ⟨baseLabel {1, 6} {2, 5}, by decide⟩
        · exact ⟨baseLabel {2, 7} {3, 6}, by decide⟩
        · exact ⟨baseLabel {4, 8} {5, 7}, by decide⟩
        · exact ⟨baseLabel {6, 9} {7, 8}, by decide⟩
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
        obtain ⟨old, hold⟩ := ih k (by omega) (by omega)
        let next (coin : ℕ) : Fin 3 :=
          if coin ≤ k then old coin
          else baseLabel {k + 1, k + 6} {k + 2, k + 5} coin
        let extra (i : Fin 3) : Finset ℕ := {k + 1 + i.val, k + 6 - i.val}
        refine ⟨next, fun i => ?_⟩
        have groups :
            (Finset.Icc 1 (k + 6)).filter (fun c => next c = i) =
              (Finset.Icc 1 k).filter (fun c => old c = i) ∪ extra i := by
          ext x
          by_cases hx : x ≤ k
          · have hi := i.isLt
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, next,
              if_pos hx, extra, Finset.mem_insert, Finset.mem_singleton]
            omega
          · fin_cases i <;>
              simp [next, hx, extra, baseLabel, Finset.mem_Icc] <;> split_ifs <;> omega
        have disjoint : Disjoint ((Finset.Icc 1 k).filter (fun c => old c = i)) (extra i) := by
          refine Finset.disjoint_left.mpr fun x hx hy => ?_
          have hx' := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
          have hi := i.isLt
          simp only [extra, Finset.mem_insert, Finset.mem_singleton] at hy
          omega
        have pairSum : (∑ c ∈ extra i, c) = 2 * k + 7 := by
          have hi := i.isLt
          have different : k + 1 + i.val ≠ k + 6 - i.val := by omega
          unfold extra
          rw [Finset.sum_insert (by simpa using different), Finset.sum_singleton]
          omega
        rw [groups, Finset.sum_union disjoint, pairSum]
        have difference : (k + 6 + 1) * (k + 6) = (k + 1) * k + 6 * (2 * k + 7) := by
          ring
        rw [difference]
        have previous := hold i
        omega

private theorem after_reaching (target : ℕ) (coins : Finset ℕ) (score : Fin 3 → ℕ)
    (reached : ∃ i, target ≤ score i) : CanForce target coins score := by
  revert score
  refine Finset.strongInductionOn (p := fun coins =>
    ∀ score : Fin 3 → ℕ, (∃ i, target ≤ score i) → CanForce target coins score) coins ?_
  intro coins ih score reached
  by_cases hempty : coins = ∅
  · subst coins
    exact CanForce.finish reached
  · obtain ⟨coin, available⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    refine CanForce.turn (fun _ => coin) (fun _ => available) fun i => ?_
    apply ih (coins.erase coin) (Finset.erase_ssubset available)
    obtain ⟨winner, hwin⟩ := reached
    refine ⟨winner, ?_⟩
    by_cases same : winner = i
    · subst winner
      simp only [Function.update_self]
      omega
    · simpa only [Function.update_of_ne same] using hwin

private theorem reserve (bonus threshold : ℕ) (label : ℕ → Fin 3)
    (rest : Finset ℕ) (score : Fin 3 → ℕ) (reserved : bonus ∉ rest)
    (covered : ∀ i, threshold ≤ score i + ∑ c ∈ rest.filter (fun c => label c = i), c) :
    CanForce (bonus + threshold) (insert bonus rest) score := by
  classical
  revert score reserved
  refine Finset.strongInductionOn (p := fun rest =>
    ∀ score : Fin 3 → ℕ, bonus ∉ rest →
      (∀ i, threshold ≤ score i + ∑ c ∈ rest.filter (fun c => label c = i), c) →
      CanForce (bonus + threshold) (insert bonus rest) score) rest ?_
  intro rest ih score reserved covered
  let assigned (i : Fin 3) := rest.filter (fun c => label c = i)
  let chooseCoin (i : Fin 3) : ℕ :=
    if h : (assigned i).Nonempty then h.choose else bonus
  have legal (i : Fin 3) : chooseCoin i ∈ insert bonus rest := by
    unfold chooseCoin
    split
    · rename_i h
      exact Finset.mem_insert_of_mem (Finset.mem_of_mem_filter _ h.choose_spec)
    · exact Finset.mem_insert_self _ _
  refine CanForce.turn chooseCoin legal fun i => ?_
  by_cases h : (assigned i).Nonempty
  · have available : h.choose ∈ rest := Finset.mem_of_mem_filter _ h.choose_spec
    have different : bonus ≠ h.choose := fun eq => reserved (eq.symm ▸ available)
    simp only [chooseCoin, dif_pos h, Finset.erase_insert_of_ne different]
    apply ih (rest.erase h.choose) (Finset.erase_ssubset available)
    · exact fun hb => reserved (Finset.mem_of_mem_erase hb)
    · intro j
      rw [Finset.filter_erase]
      by_cases same : j = i
      · subst j
        rw [Function.update_self]
        have mass := Finset.sum_erase_add (assigned i) (fun c => c) h.choose_spec
        have enough := covered i
        change threshold ≤ score i + ∑ c ∈ assigned i, c at enough
        change threshold ≤ score i + h.choose + ∑ c ∈ (assigned i).erase h.choose, c
        omega
      · rw [Function.update_of_ne same]
        have absent : h.choose ∉ assigned j := by
          intro member
          exact same ((Finset.mem_filter.mp member).2.symm.trans
            (Finset.mem_filter.mp h.choose_spec).2)
        change threshold ≤ score j + ∑ c ∈ (assigned j).erase h.choose, c
        rw [Finset.erase_eq_of_notMem absent]
        exact covered j
  · simp only [chooseCoin, dif_neg h]
    apply after_reaching
    refine ⟨i, ?_⟩
    rw [Function.update_self]
    have enough := covered i
    change threshold ≤ score i + ∑ c ∈ assigned i, c at enough
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, add_zero] at enough
    omega

theorem lower (n : ℕ) (hn : 4 < n) :
    CanForce (n + n * (n - 1) / 6) (Finset.Icc 1 n) (fun _ => 0) := by
  have size : 1 ≤ n := by omega
  obtain ⟨label, hl⟩ := balanced (n - 1) (by omega)
  rw [Nat.sub_add_cancel size] at hl
  have allCoins : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [allCoins]
  apply reserve n (n * (n - 1) / 6) label
  · rw [Finset.mem_Icc]
    omega
  · simpa using hl

end OMA.ChestGameLowerBound

theorem OMA.solution : OMA.R_oeis_a391538_R1.H1 := by
  intro n hn
  exact OMA.ChestGameLowerBound.lower n hn
