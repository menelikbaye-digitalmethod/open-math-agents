import OMAStatements.S_oeis_a244713

open OMA.S_oeis_a244713

private def q (k : ℕ) : Prop := 0 < k ∧ (k % 3 = 1 ∨ k % 27 = 0 ∨ k % 27 = 18)

private instance : DecidablePred q := fun _ => instDecidableAnd

private theorem hq : primRep = q := by
  funext k
  refine propext ⟨fun ⟨hk, x, y, hg, he⟩ => ⟨hk, ?_⟩, fun ⟨hk, h⟩ => ⟨hk, ?_⟩⟩
  · have := (by decide : ∀ a b : ZMod 27, (a ^ 2 + a * b - 2 * b ^ 2).val % 3 = 1 ∨
      (a ^ 2 + a * b - 2 * b ^ 2).val = 0 ∨ (a ^ 2 + a * b - 2 * b ^ 2).val = 18 ∨
      (a.val % 3 = 0 ∧ b.val % 3 = 0)) x y
    rw [show (x : ZMod 27) ^ 2 + x * y - 2 * y ^ 2 = k by
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod 27) he, ZMod.val_natCast] at this
    have h1 := ZMod.val_intCast (n := 27) x
    have h2 := ZMod.val_intCast (n := 27) y
    have : ¬ ((3 : ℤ) ∣ x ∧ 3 ∣ y) := fun ⟨a, b⟩ => by
      have := Int.dvd_coe_gcd a b; rw [hg] at this; omega
    omega
  · rcases h with h | h | h
    · obtain ⟨t, rfl⟩ : ∃ t, k = 3 * t + 1 := ⟨k / 3, by omega⟩
      exact ⟨t + 1, t, Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -1, by ring⟩, by push_cast; ring⟩
    · obtain ⟨t, rfl⟩ : ∃ t, k = 27 * t := ⟨k / 27, by omega⟩
      exact ⟨3 * t + 2, 3 * t - 1, Int.isCoprime_iff_gcd_eq_one.1 ⟨t, -(t + 1), by ring⟩, by push_cast; ring⟩
    · obtain ⟨t, rfl⟩ : ∃ t, k = 27 * t + 18 := ⟨k / 27, by omega⟩
      exact ⟨3 * t + 4, 3 * t + 1, Int.isCoprime_iff_gcd_eq_one.1 ⟨-t, t + 1, by ring⟩, by push_cast; ring⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a244713.main := by
  have hi : {k | q k}.Infinite :=
    Set.infinite_of_forall_exists_gt fun m => ⟨3 * m + 1, ⟨by omega, by omega⟩, by omega⟩
  have hc : ∀ k ≥ 1, Nat.count q (k + 27) = Nat.count q k + 11 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [show k + 1 + 27 = k + 27 + 1 by omega, Nat.count_succ q (k + 27), Nat.count_succ q k, ih]
      by_cases h : q k <;> simp [h, show q (k + 27) ↔ q k by unfold q; omega]
  have hs i : Nat.nth q (i + 11) = Nat.nth q i + 27 := by
    have hm : q _ := Nat.nth_mem_of_infinite hi i
    rw [← Nat.nth_count (p := q) (n := Nat.nth q i + 27) (by unfold q at *; omega), hc _ hm.1,
      Nat.count_nth_of_infinite hi]
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 13 := ⟨n - 13, by omega⟩
  unfold a
  rw [hq, show j + 13 - 1 - 1 = j + 11 by omega, show j + 13 - 11 - 1 = j + 1 by omega,
    show j + 13 - 12 - 1 = j by omega, show j + 13 - 1 = (j + 1) + 11 by omega, hs, hs]
  push_cast; ring
