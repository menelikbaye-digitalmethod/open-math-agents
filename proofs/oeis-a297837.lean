import OMAStatements.S_oeis_a297837
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

theorem OMA.solution : type_of% @OMA.S_oeis_a297837.main := by
  intro a b s v c d f o t e n w
  have r : ∀ m, a (m+1+1) + b m = 2 * b (m+1) + 4*m+8 := fun m => by
    have h := e (m+1+1) (by omega)
    simp [d, f] at h
    omega
  have g : ∀ n, n + 3 ≤ b n := fun n => by simpa [o] using v.add_le_nat n 0
  have M : ∀ n, b n < b (n+1) := fun n => v n.lt_succ_self
  have K : ∀ n y J, b n < y → a J < y → y < a (J+1) → b (n+1) ≤ y := fun n y J h p q => by
    obtain ⟨k, rfl⟩ := not_imp_comm.1 (c y (by omega)).2 fun ⟨i, h⟩ => by
      have := @s.lt_iff_lt _ _ _ _ _ J i
      have := @s.lt_iff_lt _ _ _ _ _ i (J+1)
      omega
    exact v.monotone (v.lt_iff_lt.1 h)
  have S : ∀ n, ∃ j, b n = n+j+3 ∧ a (j+1) < b n ∧ b n < a (j+1+1) ∧
      ∀ k, n = k+1 → b n ≤ b k + 1 + min j 1 := by
    intro n
    induction' n using Nat.strong_induction_on with n I
    rcases n with _ | n
    · exact ⟨0, by omega, by simp [*], by have := r 0; simp at this ⊢; omega, by simp⟩
    · obtain ⟨j, G, H, L, -⟩ := I n n.lt_succ_self
      have := M n
      by_cases F : b n + 1 = a (j+1+1)
      · have := r j
        have := r (j+1)
        have := g (j+1)
        have := M j
        have := M (j+1)
        obtain ⟨_, -, -, -, h⟩ := I (j+1) (by omega)
        have := h j rfl
        have := K n (b n + 2) (j+1+1) (by omega) (by omega) (by omega)
        have : b (n+1) ≠ a (j+1+1) := fun h => (c _ (by omega)).1 ⟨_, rfl⟩ ⟨_, h⟩
        exact ⟨j+1, by omega, by omega, by omega, fun k h => by cases h; omega⟩
      · have := K n (b n + 1) (j+1) (by omega) (by omega) (by omega)
        exact ⟨j, by omega, by omega, by omega, fun k h => by cases h; omega⟩
  have x := Real.mul_self_sqrt (Nat.ofNat_nonneg 5 : (0:ℝ) ≤ 5)
  have z : 0 ≤ √5 - 2 := by nlinarith [Real.sqrt_nonneg 5]
  have C : 2.2 ≤ √5 := by nlinarith
  have D : √5 ≤ 2.25 := by nlinarith
  have B : ∀ n, 1/2 ≤ a (n+1+1) - (3+√5)*(n+1+1) ∧ a (n+1+1) - (3+√5)*(n+1+1) ≤ 2.9 := by
    intro m
    induction' m using Nat.strong_induction_on with m I
    obtain ⟨j, G, H, L, N⟩ := S (m+1)
    have := N m rfl
    have := r m
    have := M m
    have E : j < m ∨ m = 0 ∧ j = 0 := by
      rcases j with _ | q
      · omega
      · have := r q
        have := g (q+1)
        have := M q
        omega
    have q : √5*√5*j = 5*j := by rw [x]
    constructor
    · obtain ⟨O, R⟩ : 5*m+13+j ≤ a (m+1+1) ∧ m+j+5 ≤ a (j+1+1) := by omega
      rify at O R
      rcases E with h | ⟨rfl, -⟩
      · have u := (I j h).2
        nlinarith
      · norm_num at O ⊢
        linarith
    · rcases j with _ | j
      · have P : a (m+1+1) ≤ 5*m+13 := by omega
        rify at P
        nlinarith
      · obtain ⟨P, Q⟩ : a (m+1+1) ≤ 5*m+15+j ∧ a (j+1+1) ≤ m+j+4 := by omega
        rify at P Q
        have l := (I j (by omega)).1
        push_cast at q
        nlinarith
  rcases n with _ | _ | k
  · omega
  · norm_num [f]
    linarith
  · have := (B k).2
    push_cast
    linarith
