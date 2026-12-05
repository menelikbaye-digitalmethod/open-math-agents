import OMAStatements.S_oeis_a055837

namespace A055837Sol

open OMA.S_oeis_a055837

def U (n : ℕ) (k : ℤ) : ℤ := if k < 0 then 0 else (T n k.toNat : ℤ)

theorem T_rec0 (m : ℕ) : T (m + 2) 0 = T (m + 1) 0 + T m 0 := by
  simp [T]

theorem T_recS (m k : ℕ) :
    T (m + 2) (k + 1) = T (m + 1) k + T (m + 1) (k + 1) + T m (k + 1) := by
  simp [T]

theorem U_neg (r : ℕ) (k : ℤ) (h : k < 0) : U r k = 0 := by
  simp [U, h]

theorem U_nat (r c : ℕ) : U r (c : ℤ) = (T r c : ℤ) := by
  simp [U]

theorem U_rec (m : ℕ) (k : ℤ) : U (m + 2) k = U (m + 1) (k - 1) + U (m + 1) k + U m k := by
  rcases lt_or_ge k 0 with h | h
  · have hz : ∀ r, U r k = 0 := fun r => U_neg r k h
    have hz' : ∀ r, U r (k - 1) = 0 := fun r => U_neg r (k - 1) (by omega)
    simp only [hz, hz']
    ring
  · obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le h
    cases c with
    | zero =>
      have e : ((0 : ℕ) : ℤ) - 1 < 0 := by norm_num
      rw [U_neg _ _ e, U_nat, U_nat, U_nat, T_rec0]
      push_cast
      ring
    | succ c =>
      have e : ((c + 1 : ℕ) : ℤ) - 1 = (c : ℤ) := by omega
      rw [e, U_nat, U_nat, U_nat, U_nat, T_recS]
      push_cast
      ring

theorem U0 (k : ℤ) : U 0 k = if k = 0 then 1 else 0 := by
  rcases lt_or_ge k 0 with h | h
  · rw [U_neg _ _ h, if_neg (by omega)]
  · obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [U_nat]
    cases c <;> simp [T]
    omega

theorem U1 (k : ℤ) : U 1 k = if k = 0 then 1 else 0 := by
  rcases lt_or_ge k 0 with h | h
  · rw [U_neg _ _ h, if_neg (by omega)]
  · obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [U_nat]
    cases c <;> simp [T]
    omega

theorem U2 (k : ℤ) : U 2 k = if k = 0 then 2 else if k = 1 then 1 else 0 := by
  have h := U_rec 0 k
  simp only [zero_add] at h
  rw [h, U1, U1, U0]
  split_ifs <;> omega

def E1P (n : ℕ) : Prop := ∀ k : ℤ,
  -((n : ℤ) + k) * U n k + (k + 1) * U n (k + 1)
    + (k - n) * U (n + 1) k + 3 * (k + 1) * U (n + 1) (k + 1) = 0

def E2P (n : ℕ) : Prop := ∀ k : ℤ,
  (k + n) * (2 * k - n + 3) * U n k + 5 * (k + 1) * (2 * k - n) * U n (k + 1)
    + (k - n) * (4 * k - 2 * n + 3) * U (n + 1) k = 0

theorem E1_step (n : ℕ) (h0 : E1P n) (h1 : E1P (n + 1)) : E1P (n + 2) := by
  intro k
  have A := h1 (k - 1)
  have B := h1 k
  have C := h0 k
  have r2 := U_rec n (k + 1)
  have r4 := U_rec (n + 1) (k + 1)
  rw [sub_add_cancel] at A
  rw [add_sub_cancel_right] at r2 r4
  push_cast at A B ⊢
  linear_combination A + B + C + (-k - (n : ℤ)) * U_rec n k
    + (1 + k) * r2 + (k - n - 2) * U_rec (n + 1) k + (3 + 3 * k) * r4

theorem E1_both (n : ℕ) : E1P n ∧ E1P (n + 1) := by
  induction n with
  | zero =>
    constructor <;> intro k <;>
      rcases (show k < -1 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 1 < k by omega)
        with h | rfl | rfl | rfl | h <;>
      norm_num [U0, U1, U2] <;> split_ifs <;> omega
  | succ n ih => exact ⟨ih.2, E1_step n ih.1 ih.2⟩

theorem E1_all (n : ℕ) : E1P n := (E1_both n).1

theorem E2_step (n : ℕ) (h0 : E2P n) (h1 : E2P (n + 1)) : E2P (n + 2) := by
  intro k
  have A := h1 (k - 1)
  have B := h1 k
  have C := h0 k
  have r2 := U_rec n (k + 1)
  have e1 := E1_all n k
  have e2 := E1_all (n + 1) (k - 1)
  have e3 := E1_all (n + 1) k
  rw [sub_add_cancel] at A e2
  rw [add_sub_cancel_right] at r2
  push_cast at A B e2 e3 ⊢
  let N : ℤ := (n : ℤ) + 2
  linear_combination A + B + C + (k + N - 2) * (2 * k - N) * U_rec n k
    + 5 * (k + 1) * (2 * k - N + 3) * r2
    + (k - N) * (4 * k - 2 * N + 3) * U_rec (n + 1) k + 5 * e1 + 2 * e2 - 5 * e3

theorem E2_both (n : ℕ) : E2P n ∧ E2P (n + 1) := by
  induction n with
  | zero =>
    constructor <;> intro k <;>
      rcases (show k < -1 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 1 < k by omega)
        with h | rfl | rfl | rfl | h <;>
      norm_num [U0, U1, U2] <;> split_ifs <;> omega
  | succ n ih => exact ⟨ih.2, E2_step n ih.1 ih.2⟩

theorem E2_all (n : ℕ) : E2P n := (E2_both n).1

theorem diag (m : ℕ) : a (m + 2) = U (2 * m + 7) ((m : ℤ) + 2) ∧ a (m + 1) = U (2 * m + 5) ((m : ℤ) + 1)
    ∧ a m = U (2 * m + 3) (m : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show ((m : ℤ) + 2) = ((m + 2 : ℕ) : ℤ) by omega, U_nat]
    simp only [a]
    rw [show 2 * (m + 2) + 3 = 2 * m + 7 by ring]
  · rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by omega, U_nat]
    simp only [a]
    rw [show 2 * (m + 1) + 3 = 2 * m + 5 by ring]
  · rw [U_nat]
    rfl

end A055837Sol

open A055837Sol

theorem OMA.solution : type_of% @OMA.S_oeis_a055837.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨d2, d1, d0⟩ := diag m
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, d2, d1, d0]
  push_cast
  have h0 := E1_all (2 * m + 3) (m : ℤ)
  have h1 := E2_all (2 * m + 3) (m : ℤ)
  have h2 := E2_all (2 * m + 4) (m : ℤ)
  have h3 := E1_all (2 * m + 4) ((m : ℤ) + 1)
  have h4 := E2_all (2 * m + 4) ((m : ℤ) + 1)
  have h5 := E1_all (2 * m + 5) (m : ℤ)
  have h6 := E2_all (2 * m + 5) (m : ℤ)
  have h7 := E2_all (2 * m + 5) ((m : ℤ) + 1)
  have h8 := E1_all (2 * m + 6) (m : ℤ)
  have h9 := E2_all (2 * m + 6) (m : ℤ)
  have h10 := E1_all (2 * m + 6) ((m : ℤ) + 1)
  have h11 := E2_all (2 * m + 6) ((m : ℤ) + 1)
  push_cast at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  simp only [add_assoc, Int.reduceAdd, Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have hD : ((540 + 540*(m : ℤ)) : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hD
  linear_combination (313200 + 541620*(m : ℤ) + 301320*(m : ℤ)^2 + 53460*(m : ℤ)^3) * h0
    + (20880 + 36108*(m : ℤ) + 20088*(m : ℤ)^2 + 3564*(m : ℤ)^3) * h1
    + (-187920 - 246672*(m : ℤ) - 104112*(m : ℤ)^2 - 14256*(m : ℤ)^3) * h2
    + (1044000 + 1875000*(m : ℤ) + 996000*(m : ℤ)^2 + 165000*(m : ℤ)^3) * h3
    + (104400 + 187500*(m : ℤ) + 99600*(m : ℤ)^2 + 16500*(m : ℤ)^3) * h4
    + (-613440 - 602000*(m : ℤ) - 194880*(m : ℤ)^2 - 20680*(m : ℤ)^3) * h5
    + (-69120 - 60800*(m : ℤ) - 17040*(m : ℤ)^2 - 1540*(m : ℤ)^3) * h6
    + (208800 + 375000*(m : ℤ) + 199200*(m : ℤ)^2 + 33000*(m : ℤ)^3) * h7
    + (81000 + 85950*(m : ℤ) + 26325*(m : ℤ)^2 + 2475*(m : ℤ)^3) * h8
    + (9000 + 9550*(m : ℤ) + 2925*(m : ℤ)^2 + 275*(m : ℤ)^3) * h9
    + (64800 + 120600*(m : ℤ) + 65700*(m : ℤ)^2 + 9900*(m : ℤ)^3) * h10
    + (3240 + 6030*(m : ℤ) + 3285*(m : ℤ)^2 + 495*(m : ℤ)^3) * h11
