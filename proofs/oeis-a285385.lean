import OMAStatements.S_oeis_a285385

-- Problem: A285385: positions of 1 in A285384; complement of A072939.
-- Upstream: formal-conjectures statements/oeis-a285385.lean:0 (declaration OMA.S_oeis_a285385.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Since phi(phi(0)) = 0101 and phi(phi(1)) = 1101, the fixed-point equations give
W(4i-3) = W(i), W(4i-2) = W(4i) = 1 and W(4i-1) = 0; in particular every even position holds 1.
Since psi(0) = 01 and psi(1) = 00, D(2i) = 0 and D(2i+1) = 1 - D(i). By strong induction
D(n) + W(n+2) = 1 for all n. Now let x be a position of 1. If W(x+1) = 1 then D(x-1) = 0 and
the next position is x+1. Otherwise D(x-1) = 1, x+1 is odd (even positions hold 1), so W(x+2) = 1
and the next position is x+2. Counting positions with `Nat.count` gives the claim. -/

namespace A285385Aux

open OMA.S_oeis_a285385

/-- Positions (from 1) of the letter 1. -/
def P (W : ℕ → ℕ) (m : ℕ) : Prop := 1 ≤ m ∧ W m = 1

instance (W : ℕ → ℕ) : DecidablePred (P W) := fun m => inferInstanceAs (Decidable (1 ≤ m ∧ W m = 1))

section

variable (W D : ℕ → ℕ)
    (hW1 : W 1 = 1)
    (hW : ∀ i : ℕ, 1 ≤ i →
      [W (4 * i - 3), W (4 * i - 2), W (4 * i - 1), W (4 * i)] = phi (phi [W i]))
    (hD : ∀ i : ℕ, [D (2 * i), D (2 * i + 1)] = psi [D i])

include hW in
theorem blk (i : ℕ) (hi : 1 ≤ i) :
    W (4 * i - 3) = (if W i = 0 then 0 else 1) ∧ W (4 * i - 2) = 1 ∧ W (4 * i - 1) = 0 ∧
      W (4 * i) = 1 := by
  have h := hW i hi
  by_cases hx : W i = 0
  · rw [hx, show phi (phi [0]) = [0, 1, 0, 1] by decide] at h
    simp only [List.cons.injEq, and_true] at h
    rw [if_pos hx]
    exact h
  · rw [show phi [W i] = [0, 1] by simp [phi, hx], show phi [0, 1] = [1, 1, 0, 1] by decide] at h
    simp only [List.cons.injEq, and_true] at h
    rw [if_neg hx]
    exact h

include hD in
theorem dprop (i : ℕ) : D (2 * i) = 0 ∧ D (2 * i + 1) = (if D i = 0 then 1 else 0) := by
  have h := hD i
  by_cases hx : D i = 0
  · rw [hx, show psi [0] = [0, 1] by decide] at h
    simp only [List.cons.injEq, and_true] at h
    rw [if_pos hx]
    exact h
  · rw [show psi [D i] = [0, 0] by simp [psi, hx]] at h
    simp only [List.cons.injEq, and_true] at h
    rw [if_neg hx]
    exact h

include hD in
theorem dle (n : ℕ) : D n ≤ 1 := by
  rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
  · have := (dprop D hD i).1
    omega
  · have := (dprop D hD i).2
    split_ifs at this <;> omega

include hW in
theorem wle (m : ℕ) (hm : 1 ≤ m) : W m ≤ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, i = (m + 3) / 4 := ⟨_, rfl⟩
  have hb := blk W hW i (by omega)
  rcases (by omega : m = 4 * i - 3 ∨ m = 4 * i - 2 ∨ m = 4 * i - 1 ∨ m = 4 * i) with h | h | h | h
  · have := hb.1
    rw [← h] at this
    split_ifs at this <;> omega
  · have := hb.2.1
    rw [← h] at this
    omega
  · have := hb.2.2.1
    rw [← h] at this
    omega
  · have := hb.2.2.2
    rw [← h] at this
    omega

include hW in
theorem even1 (m : ℕ) (hm : 1 ≤ m) : W (2 * m) = 1 := by
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · have := (blk W hW i (by omega)).2.2.2
    rw [show 2 * (2 * i) = 4 * i by ring]
    exact this
  · have := (blk W hW (i + 1) (by omega)).2.1
    rw [show 2 * (2 * i + 1) = 4 * (i + 1) - 2 by omega]
    exact this

include hW hD in
theorem key (n : ℕ) : D n + W (n + 2) = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
    · have h1 := (dprop D hD i).1
      have h2 := even1 W hW (i + 1) (by omega)
      rw [show 2 * (i + 1) = 2 * i + 2 by ring] at h2
      omega
    · rcases Nat.even_or_odd' i with ⟨l, rfl | rfl⟩
      · have h1 := (dprop D hD (2 * l)).2
        have h0 := (dprop D hD l).1
        rw [h0, if_pos rfl] at h1
        have h2 := (blk W hW (l + 1) (by omega)).2.2.1
        rw [show 4 * (l + 1) - 1 = 2 * (2 * l) + 1 + 2 by omega] at h2
        omega
      · have ih' := ih l (by omega)
        have e1 := (dprop D hD (2 * l + 1)).2
        have e2 := (dprop D hD l).2
        have e3 := (blk W hW (l + 2) (by omega)).1
        rw [show 4 * (l + 2) - 3 = 2 * (2 * l + 1) + 1 + 2 by omega] at e3
        rw [e1, e3, e2]
        have hdl := dle D hD l
        by_cases h0 : D l = 0
        · have hw : W (l + 2) = 1 := by omega
          simp [h0, hw]
        · have hw : W (l + 2) = 0 := by omega
          simp [h0, hw]

include hW1 hW hD in
theorem solve (n : ℕ) (hn : 1 ≤ n) :
    Nat.nth (P W) n = Nat.nth (P W) (n - 1) + D (Nat.nth (P W) (n - 1) - 1) + 1 := by
  have hinf : (Set.ofPred (P W)).Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨M, hM⟩
    have hmem : 2 * (M + 1) ∈ Set.ofPred (P W) := ⟨by omega, even1 W hW (M + 1) (by omega)⟩
    have := hM hmem
    omega
  obtain ⟨x, hx⟩ : ∃ x, x = Nat.nth (P W) (n - 1) := ⟨_, rfl⟩
  rw [← hx]
  have px : P W x := by
    rw [hx]
    exact Nat.nth_mem_of_infinite hinf (n - 1)
  have cx : Nat.count (P W) x = n - 1 := by
    rw [hx]
    exact Nat.count_nth_of_infinite hinf (n - 1)
  have hx1 : 1 ≤ x := px.1
  have hk := key W D hW hD (x - 1)
  rw [show x - 1 + 2 = x + 1 by omega] at hk
  have hc1 : Nat.count (P W) (x + 1) = n := by
    rw [Nat.count_succ, cx, if_pos px]
    omega
  by_cases hw : W (x + 1) = 1
  · have py : P W (x + 1) := ⟨by omega, hw⟩
    have h := Nat.nth_count py
    rw [hc1] at h
    rw [h]
    omega
  · have hw0 : W (x + 1) = 0 := by
      have := wle W hW (x + 1) (by omega)
      omega
    obtain ⟨t, ht⟩ : ∃ t, x + 1 = 2 * t + 1 := by
      rcases Nat.even_or_odd' (x + 1) with ⟨t, ht | ht⟩
      · exfalso
        have := even1 W hW t (by omega)
        rw [← ht] at this
        omega
      · exact ⟨t, ht⟩
    have hw2 : W (x + 2) = 1 := by
      have := even1 W hW (t + 1) (by omega)
      rw [show 2 * (t + 1) = x + 2 by omega] at this
      exact this
    have npy : ¬ P W (x + 1) := fun h => hw h.2
    have hc2 : Nat.count (P W) (x + 2) = n := by
      rw [show x + 2 = (x + 1) + 1 from rfl, Nat.count_succ, hc1, if_neg npy, Nat.add_zero]
    have py : P W (x + 2) := ⟨by omega, hw2⟩
    have h := Nat.nth_count py
    rw [hc2] at h
    rw [h]
    omega

end

end A285385Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a285385.main := by
  intro W D hW1 hW hD0 hD n hn
  exact A285385Aux.solve W D hW1 hW hD n hn
