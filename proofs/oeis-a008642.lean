import OMAStatements.S_oeis_a008642

open Finset OMA.S_oeis_a008642

private theorem one_order (m : Multiset ℕ) : 1 ≤ orders m := by
  apply Finset.card_pos.mpr
  exact ⟨m.sort (· ≤ ·), List.mem_toFinset.mpr (List.mem_permutations'.mpr List.Perm.rfl)⟩

private theorem two_orders (a b : ℕ) (h : a ≠ b) :
    2 ≤ orders (([a, b] : List ℕ) : Multiset ℕ) := by
  let m : Multiset ℕ := ([a, b] : List ℕ)
  have hp : List.Perm [a, b] (m.sort (· ≤ ·)) :=
    Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq])
  have hq : List.Perm [b, a] (m.sort (· ≤ ·)) :=
    (List.Perm.swap a b []).trans hp
  have hn : ([a, b] : List ℕ) ≠ [b, a] := by
    intro e
    exact h (by simpa using congrArg List.head? e)
  have hs : ({[a, b], [b, a]} : Finset (List ℕ)) ⊆ (m.sort (· ≤ ·)).permutations'.toFinset := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    exact List.mem_toFinset.mpr (List.mem_permutations'.mpr
      (hl.elim (fun e => e ▸ hp) (fun e => e ▸ hq)))
  simpa [orders, m, hn] using Finset.card_le_card hs

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a008642.main) := by
  classical
  intro H
  obtain ⟨K, hK⟩ := H 3
  let k := max K 1
  have hk : 1 ≤ k := le_max_right _ _
  let n := 4 * k + 8 + 3
  have heq := hK k (le_max_left _ _)
  change restrictedCount k n - strictCount n = 2 at heq

  let a := 2 * k + 3
  let b := 2 * k + 5
  let c := 2 * k + 7
  have ha : 2 * k + 1 < a := by dsimp [a]; omega
  have hb : 2 * k + 1 < b := by dsimp [b]; omega
  have hc : 2 * k + 1 < c := by dsimp [c]; omega
  have hsmall : ¬ 2 * k + 1 < 3 := by omega
  have hsmall' : ¬ 2 * k + 1 < 1 := by omega
  have hab : a ≠ b := by dsimp [a, b]; omega
  have hac : a ≠ c := by dsimp [a, c]; omega
  let p : n.Partition := ⟨([a, b, 3] : List ℕ), by
    intro x hx
    simp [a, b] at hx
    omega, by simp [a, b, n]; omega⟩
  let q : n.Partition := ⟨([a, b, 1, 1, 1] : List ℕ), by
    intro x hx
    simp [a, b] at hx
    omega, by simp [a, b, n]; omega⟩
  let r : n.Partition := ⟨([a, c, 1] : List ℕ), by
    intro x hx
    simp [a, c] at hx
    omega, by simp [a, c, n]; omega⟩

  have hp : p ∈ Nat.Partition.odds n := by
    simp [Nat.Partition.odds, Nat.Partition.restricted, p, a, b, Nat.even_iff] <;> omega
  have hq : q ∈ Nat.Partition.odds n := by
    simp [Nat.Partition.odds, Nat.Partition.restricted, q, a, b, Nat.even_iff] <;> omega
  have hr : r ∈ Nat.Partition.odds n := by
    simp [Nat.Partition.odds, Nat.Partition.restricted, r, a, c, Nat.even_iff] <;> omega
  have hpq : p ≠ q := by
    intro e
    have h := congrArg (fun x : n.Partition => x.parts.card) e
    norm_num [p, q] at h
  have hqr : q ≠ r := by
    intro e
    have h := congrArg (fun x : n.Partition => x.parts.card) e
    norm_num [q, r] at h
  have hpr : p ≠ r := by
    intro e
    have hh : c ∈ r.parts := by simp [r]
    rw [← e] at hh
    simp [p, a, b, c] at hh
  have hp2 : 2 ≤ orders (largeParts k p) := by
    simpa [largeParts, p, ha, hb, hsmall] using two_orders a b hab
  have hq2 : 2 ≤ orders (largeParts k q) := by
    simpa [largeParts, q, ha, hb, hsmall'] using two_orders a b hab
  have hr2 : 2 ≤ orders (largeParts k r) := by
    simpa [largeParts, r, ha, hc, hsmall'] using two_orders a c hac
  let s : Finset n.Partition := {p, q, r}
  have hs : s ⊆ Nat.Partition.odds n := by
    intro x hx
    simp [s] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hsc : s.card = 3 := by simp [s, hpq, hqr, hpr]
  have hsum : 6 ≤ ∑ x ∈ s, orders (largeParts k x) := by
    calc
      6 = ∑ _x ∈ s, (2 : ℕ) := by simp [hsc]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        simp [s] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
  have hrest : ((Nat.Partition.odds n) \ s).card ≤
      ∑ x ∈ (Nat.Partition.odds n) \ s, orders (largeParts k x) := by
    calc
      _ = ∑ _x ∈ (Nat.Partition.odds n) \ s, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => one_order _)
  have hcSum := Finset.card_sdiff_add_card_eq_card hs
  have haSum := Finset.sum_sdiff (f := fun x => orders (largeParts k x)) hs
  have hEuler := Nat.Partition.card_odds_eq_card_distincts n
  unfold restrictedCount strictCount at heq
  omega