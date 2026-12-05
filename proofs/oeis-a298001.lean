import OMAStatements.S_oeis_a298001
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

theorem OMA.solution : type_of% @OMA.S_oeis_a298001.main := by
  intro a b s v c d f o p t e n w
  have r : ∀ m, a (m+1+1) + b (m+1) = 2 * b (m+1+1) + 3*m+6 := fun m => by
    have h := e (m+1+1) (by omega)
    simp [d, f] at h
    omega
  have g : ∀ n, n + 3 ≤ b n := fun n => by simpa [o] using v.add_le_nat n 0
  have M : ∀ n, b n < b (n+1) := fun n => v n.lt_succ_self
  have K : ∀ n y J, b n < y → a J < y → y < a (J+1) → b (n+1) ≤ y := fun n y J h p q => by
    obtain ⟨k, rfl⟩ : y ∈ Set.range b := by
      by_contra u
      obtain ⟨i, h⟩ := (c y (by omega)).2 u
      have := @s.lt_iff_lt _ _ _ _ _ J i
      have := @s.lt_iff_lt _ _ _ _ _ i (J+1)
      omega
    exact v.monotone (v.lt_iff_lt.1 h)
  have S : ∀ n, ∃ j, b n = n+j+3 ∧ a (j+1) < b n ∧ b n < a (j+1+1) ∧
      ∀ k, n = k+1 → b n ≤ b k + 2 := by
    intro n
    induction' n using Nat.strong_induction_on with n I
    rcases n with _ | n
    · exact ⟨0, by omega, by simp [*], by have := r 0; simp [p, t] at this ⊢; omega, by simp⟩
    · obtain ⟨j, G, H, L, -⟩ := I n n.lt_succ_self
      have := M n
      by_cases F : b n + 1 = a (j+1+1)
      · have := r j
        have := r (j+1)
        have := g (j+1+1)
        have := M (j+1)
        have := M (j+1+1)
        obtain ⟨_, -, -, -, h⟩ := I (j+1+1) (by omega)
        have := h (j+1) rfl
        have := K n (b n + 2) (j+1+1) (by omega) (by omega) (by omega)
        have : a (j+1+1) ≠ b (n+1) := fun h => (c _ (by omega)).1 ⟨_, h⟩ ⟨_, rfl⟩
        exact ⟨j+1, by omega, by omega, by omega, fun k h => by cases h; omega⟩
      · have := K n (b n + 1) (j+1) (by omega) (by omega) (by omega)
        exact ⟨j, by omega, by omega, by omega, fun k h => by cases h; omega⟩
  have z := Real.sqrt_nonneg 13
  have x := Real.mul_self_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  have C : 3.605 ≤ √13 := by nlinarith
  have D : √13 ≤ 3.606 := by nlinarith
  have Y : ∀ k : ℝ, √13*√13*k = 13*k := fun k => by rw [x]
  have B : ∀ n : ℕ, 1.4 ≤ a (n+1+1) - (n+1+1)*((5+√13)/2) ∧
      a (n+1+1) - (n+1+1)*((5+√13)/2) ≤ 3.9 := by
    intro m
    induction' m using Nat.strong_induction_on with m I
    obtain ⟨j, G, H, L, N⟩ := S (m+1+1)
    have := N (m+1) rfl
    have := r m
    have := M (m+1)
    have := g (m+1)
    have E : j < m ∨ m = 0 ∧ j = 0 := by
      rcases j with _ | q
      · omega
      · have := r q
        have := g (q+1+1)
        have := M (q+1)
        omega
    obtain ⟨O, R⟩ : 4*m+12+j ≤ a (m+1+1) ∧ m+j+6 ≤ a (j+1+1) := by omega
    rify at O R
    constructor
    · rcases E with h | ⟨rfl, -⟩
      · have u := (I j h).2
        nlinarith [Y j]
      · norm_num at O ⊢
        linarith
    · rcases j with _ | q
      · have T : a (m+1+1) ≤ 4*m+12 := by omega
        rify at T
        nlinarith
      · have l := (I q (by omega)).1
        obtain ⟨P, Q⟩ : a (m+1+1) ≤ 4*m+14+q ∧ a (q+1+1) + 1 ≤ m+q+6 := by omega
        rify at P Q
        nlinarith [Y q]
  rcases n with _ | _ | k
  · omega
  · norm_num [f]
    linarith
  · have := (B k).2
    push_cast
    linarith
