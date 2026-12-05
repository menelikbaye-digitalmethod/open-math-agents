import OMAStatements.S_oeis_a273489
import Mathlib

namespace OeisA273489

open OMA.S_oeis_a273489

/-- `g a b` holds iff `a` and `b` have no common binary digit (equivalently `(a+b choose a)` is odd). -/
def g (a b : ℕ) : Bool := a &&& b == 0

/-- Closed form of rule 758 at time `t` on the cell with absolute coordinates `(X, Y)`. -/
def Φ' (t X Y : ℕ) : Bool :=
  if t < X + Y then false
  else if t = X + Y then true
  else if X % 2 = 0 ∧ Y % 2 = 0 then
    !decide (t - (X + Y) = 3 ∧ (X = 0 ∨ Y = 0) ∧ (X + Y) % 4 = 0 ∧ 4 ≤ X + Y)
  else if X % 2 = 1 ∧ Y % 2 = 1 then
    !(decide (t - (X + Y) = 1) && g ((X + 1) / 2) ((Y + 1) / 2))
  else
    !(g ((X + 1) / 2) ((Y + 1) / 2) && (decide (t - (X + Y) ≤ 2) ||
      (!g (X / 2 + 1) (Y / 2 + 1) && !decide ((min X Y = 0 ∧ max X Y % 4 = 1 ∧ 5 ≤ max X Y) ∨
        (min X Y = 1 ∧ max X Y % 4 = 0 ∧ 4 ≤ max X Y)))))

def Φ (t : ℕ) (x y : ℤ) : Bool := Φ' t x.natAbs y.natAbs

/-- Neighbour sum in absolute coordinates (the two neighbours across an axis both have abs 1). -/
def nb (t X Y : ℕ) : ℕ :=
  (Φ' t (X + 1) Y).toNat + (Φ' t (if X = 0 then 1 else X - 1) Y).toNat +
    (Φ' t X (Y + 1)).toNat + (Φ' t X (if Y = 0 then 1 else Y - 1)).toNat

/-! ### Part G: facts about `g` -/

lemma g_comm (a b : ℕ) : g a b = g b a := by
  unfold g; rw [Nat.land_comm]

lemma g_zero (b : ℕ) : g 0 b = true := by
  simp [g]

private lemma g_land_ee (a b : ℕ) : (2 * a) &&& (2 * b) = 2 * (a &&& b) := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 : (2 * a) / 2 = a := by omega
  have h2 : (2 * b) / 2 = b := by omega
  have h3 : (2 * (a &&& b)) / 2 = a &&& b := by omega
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i => rw [Nat.testBit_land]; simp only [Nat.testBit_succ, h1, h2, h3, Nat.testBit_land]

private lemma g_land_eo (a b : ℕ) : (2 * a) &&& (2 * b + 1) = 2 * (a &&& b) := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 : (2 * a) / 2 = a := by omega
  have h2 : (2 * b + 1) / 2 = b := by omega
  have h3 : (2 * (a &&& b)) / 2 = a &&& b := by omega
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i => rw [Nat.testBit_land]; simp only [Nat.testBit_succ, h1, h2, h3, Nat.testBit_land]

lemma g_ee (a b : ℕ) : g (2 * a) (2 * b) = g a b := by
  unfold g; rw [g_land_ee]; simp

lemma g_eo (a b : ℕ) : g (2 * a) (2 * b + 1) = g a b := by
  unfold g; rw [g_land_eo]; simp

lemma g_oe (a b : ℕ) : g (2 * a + 1) (2 * b) = g a b := by
  rw [g_comm, g_eo, g_comm]

lemma g_oo (a b : ℕ) : g (2 * a + 1) (2 * b + 1) = false := by
  have h : (2 * a + 1) &&& (2 * b + 1) ≠ 0 := by
    intro h
    have := congrArg (fun n => Nat.testBit n 0) h
    simp [Nat.testBit_zero] at this
  unfold g; simpa using h

lemma g_pascal (a b : ℕ) : g (a + 1) (b + 1) = xor (g a (b + 1)) (g (a + 1) b) := by
  induction' h : a + b using Nat.strong_induction_on with n ih generalizing a b
  obtain ⟨a', rfl | rfl⟩ := Nat.even_or_odd' a <;> obtain ⟨b', rfl | rfl⟩ := Nat.even_or_odd' b
  · rw [g_oo, g_eo, g_oe]; simp
  · have e : 2 * b' + 1 + 1 = 2 * (b' + 1) := by ring
    rw [e, g_oe, g_ee, g_oo]; simp
  · have e : 2 * a' + 1 + 1 = 2 * (a' + 1) := by ring
    rw [e, g_eo, g_ee, g_oo]; simp
  · have e1 : 2 * a' + 1 + 1 = 2 * (a' + 1) := by ring
    have e2 : 2 * b' + 1 + 1 = 2 * (b' + 1) := by ring
    rw [e1, e2, g_ee, g_oe, g_eo]
    exact ih (a' + b') (by omega) a' b' rfl

/-! ### Part S: the local rule holds for the closed form -/

lemma Φ'_comm (t X Y : ℕ) : Φ' t X Y = Φ' t Y X := by
  unfold Φ'
  rw [g_comm ((X + 1) / 2) ((Y + 1) / 2), g_comm (X / 2 + 1) (Y / 2 + 1),
    Nat.add_comm X Y, min_comm X Y, max_comm X Y]
  split_ifs <;> first | rfl | (exfalso; omega) | (simp [or_comm]; done) | (simp_all; done) | skip

private lemma see_g1 (b : ℕ) : g 1 b = decide (b % 2 = 0) := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, b = 2 * k ∨ b = 2 * k + 1 := ⟨b / 2, by omega⟩
  · have h := g_oe 0 k
    simp only [mul_zero, zero_add] at h
    rw [h, g_zero, decide_eq_true (by omega)]
  · have h := g_oo 0 k
    simp only [mul_zero, zero_add] at h
    rw [h, decide_eq_false (by omega)]

private lemma see_g1' (a : ℕ) : g a 1 = decide (a % 2 = 0) := by
  rw [g_comm, see_g1]

private lemma see_g0 (a : ℕ) : g a 0 = true := by
  rw [g_comm, g_zero]

private lemma see_c (t a b : ℕ) : Φ' t (2 * a) (2 * b) =
    (decide (2 * a + 2 * b ≤ t) &&
      !decide (t = 2 * a + 2 * b + 3 ∧ (a = 0 ∨ b = 0) ∧ (a + b) % 2 = 0 ∧ 2 ≤ a + b)) := by
  have e1 : 2 * a % 2 = 0 := by omega
  have e2 : 2 * b % 2 = 0 := by omega
  unfold Φ'
  simp only [e1, e2, and_self, ↓reduceIte]
  split_ifs with h1 h2
  · rw [decide_eq_false (by omega), Bool.false_and]
  · rw [decide_eq_true (by omega), decide_eq_false (by omega)]; rfl
  · rw [decide_eq_true (by omega : 2 * a + 2 * b ≤ t), Bool.true_and]
    congr 1
    simp only [decide_eq_decide]
    omega

private lemma see_n (t a b : ℕ) : Φ' t (2 * a + 1) (2 * b) =
    (decide (2 * a + 2 * b + 1 ≤ t) && (decide (t = 2 * a + 2 * b + 1) ||
      !(g (a + 1) b && (decide (t ≤ 2 * a + 2 * b + 3) || (!g (a + 1) (b + 1) &&
        !decide ((b = 0 ∧ a % 2 = 0 ∧ 2 ≤ a) ∨ (a = 0 ∧ b % 2 = 0 ∧ 2 ≤ b))))))) := by
  have h1 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
  have h2 : (2 * b + 1) / 2 = b := by omega
  have h3 : (2 * a + 1) / 2 + 1 = a + 1 := by omega
  have h4 : 2 * b / 2 + 1 = b + 1 := by omega
  have hE : ((min (2 * a + 1) (2 * b) = 0 ∧ max (2 * a + 1) (2 * b) % 4 = 1 ∧
      5 ≤ max (2 * a + 1) (2 * b)) ∨ (min (2 * a + 1) (2 * b) = 1 ∧
      max (2 * a + 1) (2 * b) % 4 = 0 ∧ 4 ≤ max (2 * a + 1) (2 * b))) ↔
      ((b = 0 ∧ a % 2 = 0 ∧ 2 ≤ a) ∨ (a = 0 ∧ b % 2 = 0 ∧ 2 ≤ b)) := by omega
  have h5 : decide (t - (2 * a + 1 + 2 * b) ≤ 2) = decide (t ≤ 2 * a + 2 * b + 3) := by
    simp only [decide_eq_decide]; omega
  unfold Φ'
  rw [h1, h2, h3, h4, h5]
  simp only [hE]
  split_ifs <;> simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> first
    | rfl | omega

private lemma see_m (t a b : ℕ) : Φ' t (2 * a) (2 * b + 1) =
    (decide (2 * a + 2 * b + 1 ≤ t) && (decide (t = 2 * a + 2 * b + 1) ||
      !(g a (b + 1) && (decide (t ≤ 2 * a + 2 * b + 3) || (!g (a + 1) (b + 1) &&
        !decide ((a = 0 ∧ b % 2 = 0 ∧ 2 ≤ b) ∨ (b = 0 ∧ a % 2 = 0 ∧ 2 ≤ a))))))) := by
  have e : 2 * b + 2 * a = 2 * a + 2 * b := by omega
  rw [Φ'_comm, see_n, g_comm (b + 1) a, g_comm (b + 1) (a + 1), e]

private lemma see_nb (t a b : ℕ) : nb t (2 * a) (2 * b) =
    (Φ' t (2 * a + 1) (2 * b)).toNat + (Φ' t (2 * (a - 1) + 1) (2 * b)).toNat +
      (Φ' t (2 * a) (2 * b + 1)).toNat + (Φ' t (2 * a) (2 * (b - 1) + 1)).toNat := by
  have hL : (if 2 * a = 0 then 1 else 2 * a - 1) = 2 * (a - 1) + 1 := by split <;> omega
  have hD : (if 2 * b = 0 then 1 else 2 * b - 1) = 2 * (b - 1) + 1 := by split <;> omega
  unfold nb
  rw [hL, hD]

private lemma see_sym (t X Y : ℕ)
    (h : Nat.testBit 758 ((Φ' t Y X).toNat + 2 * nb t Y X) = Φ' (t + 1) Y X) :
    Nat.testBit 758 ((Φ' t X Y).toNat + 2 * nb t X Y) = Φ' (t + 1) X Y := by
  have hn : nb t X Y = nb t Y X := by
    unfold nb
    rw [Φ'_comm t (X + 1) Y, Φ'_comm t (if X = 0 then 1 else X - 1) Y, Φ'_comm t X (Y + 1),
      Φ'_comm t X (if Y = 0 then 1 else Y - 1)]
    omega
  rw [hn, Φ'_comm t X Y, Φ'_comm (t + 1) X Y]
  exact h

private lemma see_00 (t : ℕ) : Nat.testBit 758 ((Φ' t (2 * 0) (2 * 0)).toNat +
    2 * nb t (2 * 0) (2 * 0)) = Φ' (t + 1) (2 * 0) (2 * 0) := by
  rw [see_nb]
  simp only [see_c, see_n, see_m, Nat.zero_sub, zero_add, see_g0, see_g1, g_zero]
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ 4 ≤ t) with h | h | h | h | h <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false, true_and, or_true] <;> decide

private lemma see_ax (t b : ℕ) (hb : 1 ≤ b) : Nat.testBit 758 ((Φ' t (2 * 0) (2 * b)).toNat +
    2 * nb t (2 * 0) (2 * b)) = Φ' (t + 1) (2 * 0) (2 * b) := by
  rw [see_nb]
  simp only [see_c, see_n, see_m, Nat.zero_sub, zero_add, Nat.sub_add_cancel hb, see_g1, g_zero]
  rcases (by omega : b % 2 = 0 ∨ b = 1 ∨ (b % 2 = 1 ∧ 3 ≤ b)) with hp | hp | hp <;>
  rcases (by omega : t + 2 ≤ 2 * b ∨ t + 1 = 2 * b ∨ t = 2 * b ∨ t = 2 * b + 1 ∨
    t = 2 * b + 2 ∨ t = 2 * b + 3 ∨ 2 * b + 4 ≤ t) with h | h | h | h | h | h | h <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false, true_and, true_or] <;> decide

private lemma see_gen (t a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.testBit 758 ((Φ' t (2 * a) (2 * b)).toNat + 2 * nb t (2 * a) (2 * b)) =
      Φ' (t + 1) (2 * a) (2 * b) := by
  rw [see_nb]
  simp only [see_c, see_n, see_m]
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, g_pascal]
  generalize g a b = c, g a (b + 1) = p, g (a + 1) b = q,
    decide ((b = 0 ∧ (a - 1) % 2 = 0 ∧ 2 ≤ a - 1) ∨ (a - 1 = 0 ∧ b % 2 = 0 ∧ 2 ≤ b)) = e,
    decide ((a = 0 ∧ (b - 1) % 2 = 0 ∧ 2 ≤ b - 1) ∨ (b - 1 = 0 ∧ a % 2 = 0 ∧ 2 ≤ a)) = f
  rcases (by omega : t + 2 ≤ 2 * a + 2 * b ∨ t + 1 = 2 * a + 2 * b ∨ t = 2 * a + 2 * b ∨
    t = 2 * a + 2 * b + 1 ∨ t = 2 * a + 2 * b + 2 ∨ t = 2 * a + 2 * b + 3 ∨
    2 * a + 2 * b + 4 ≤ t) with h | h | h | h | h | h | h <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> revert c p q e f <;> decide

lemma step_ee (t X Y : ℕ) (hX : X % 2 = 0) (hY : Y % 2 = 0) :
    Nat.testBit 758 ((Φ' t X Y).toNat + 2 * nb t X Y) = Φ' (t + 1) X Y := by
  obtain ⟨a, rfl⟩ : ∃ a, X = 2 * a := ⟨X / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, Y = 2 * b := ⟨Y / 2, by omega⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact see_00 t
  · exact see_ax t b hb
  · exact see_sym _ _ _ (see_ax t a ha)
  · exact see_gen t a b ha hb

private lemma soo_C (t a b : ℕ) :
    (t < 2 * a + 2 * b + 2 → Φ' t (2 * a + 1) (2 * b + 1) = false) ∧
    (t = 2 * a + 2 * b + 2 → Φ' t (2 * a + 1) (2 * b + 1) = true) ∧
    (2 * a + 2 * b + 2 < t → Φ' t (2 * a + 1) (2 * b + 1) =
      !(decide (t = 2 * a + 2 * b + 3) && g (a + 1) (b + 1))) := by
  have e1 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
  have e2 : (2 * b + 1 + 1) / 2 = b + 1 := by omega
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> unfold Φ'
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega), if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), e1, e2]
    congr 2
    exact decide_eq_decide.mpr (by omega)

private lemma soo_E (t a b : ℕ) :
    (t < 2 * a + 2 * b + 3 → Φ' t (2 * a + 2) (2 * b + 1) = false) ∧
    (2 * a + 2 * b + 3 ≤ t → (t = 2 * a + 2 * b + 3 ∨ g (a + 1) (b + 1) = false) →
      Φ' t (2 * a + 2) (2 * b + 1) = true) := by
  have e1 : (2 * a + 2 + 1) / 2 = a + 1 := by omega
  have e2 : (2 * b + 1 + 1) / 2 = b + 1 := by omega
  refine ⟨fun h => ?_, fun h1 h2 => ?_⟩ <;> unfold Φ'
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]
    by_cases ht : t = 2 * a + 2 * b + 3
    · rw [if_pos (by omega)]
    · have h2 := h2.resolve_left ht
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), e1, e2, h2]
      rfl

private lemma soo_W (t a b : ℕ) :
    (t < 2 * a + 2 * b + 1 → Φ' t (2 * a) (2 * b + 1) = false) ∧
    (t = 2 * a + 2 * b + 1 → Φ' t (2 * a) (2 * b + 1) = true) ∧
    (2 * a + 2 * b + 1 < t → t ≤ 2 * a + 2 * b + 3 → Φ' t (2 * a) (2 * b + 1) = !g a (b + 1)) ∧
    (2 * a + 2 * b + 3 < t → g (a + 1) (b + 1) = true → Φ' t (2 * a) (2 * b + 1) = true) := by
  have e1 : (2 * a + 1) / 2 = a := by omega
  have e2 : (2 * b + 1 + 1) / 2 = b + 1 := by omega
  have e3 : 2 * a / 2 + 1 = a + 1 := by omega
  have e4 : (2 * b + 1) / 2 + 1 = b + 1 := by omega
  refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩ <;> unfold Φ'
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega), if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), e1, e2,
      decide_eq_true (by omega : t - (2 * a + (2 * b + 1)) ≤ 2)]
    simp
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), e1, e2, e3, e4,
      h2, decide_eq_false (by omega : ¬ t - (2 * a + (2 * b + 1)) ≤ 2)]
    simp

private lemma soo_bit (e w n s : Bool) (h : (w && s || e && n) = true) :
    Nat.testBit 758 (true.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) = true := by
  revert h; cases e <;> cases w <;> cases n <;> cases s <;> decide

lemma step_oo (t X Y : ℕ) (hX : X % 2 = 1) (hY : Y % 2 = 1) :
    Nat.testBit 758 ((Φ' t X Y).toNat + 2 * nb t X Y) = Φ' (t + 1) X Y := by
  obtain ⟨a, rfl⟩ : ∃ a, X = 2 * a + 1 := ⟨X / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, Y = 2 * b + 1 := ⟨Y / 2, by omega⟩
  have hnb : nb t (2 * a + 1) (2 * b + 1) = (Φ' t (2 * a + 2) (2 * b + 1)).toNat +
      (Φ' t (2 * a) (2 * b + 1)).toNat + (Φ' t (2 * b + 2) (2 * a + 1)).toNat +
      (Φ' t (2 * b) (2 * a + 1)).toNat := by
    unfold nb
    rw [if_neg (by omega), if_neg (by omega), Φ'_comm t (2 * a + 1) (2 * b + 1 + 1),
      Φ'_comm t (2 * a + 1) (2 * b + 1 - 1), show 2 * a + 1 + 1 = 2 * a + 2 by omega,
      show 2 * a + 1 - 1 = 2 * a by omega, show 2 * b + 1 + 1 = 2 * b + 2 by omega,
      show 2 * b + 1 - 1 = 2 * b by omega]
  rw [hnb]
  obtain ⟨C1, C2, C3⟩ := soo_C t a b
  obtain ⟨D1, D2, D3⟩ := soo_C (t + 1) a b
  obtain ⟨E1, E2⟩ := soo_E t a b
  obtain ⟨N1, N2⟩ := soo_E t b a
  obtain ⟨W1, W2, W3, W4⟩ := soo_W t a b
  obtain ⟨S1, S2, S3, S4⟩ := soo_W t b a
  rw [g_comm (b + 1) (a + 1)] at N2 S4
  rw [g_comm b (a + 1)] at S3
  have hp := g_pascal a b
  rcases (by omega : t + 1 < 2 * a + 2 * b + 2 ∨ t + 1 = 2 * a + 2 * b + 2 ∨
      t = 2 * a + 2 * b + 2 ∨ t = 2 * a + 2 * b + 3 ∨ 2 * a + 2 * b + 4 ≤ t) with h | h | h | h | h
  · rw [C1 (by omega), D1 (by omega), E1 (by omega), W1 (by omega), N1 (by omega), S1 (by omega)]
    decide
  · rw [C1 (by omega), D2 (by omega), E1 (by omega), W2 (by omega), N1 (by omega), S2 (by omega)]
    decide
  · rw [C2 h, D3 (by omega), E1 (by omega), W3 (by omega) (by omega), N1 (by omega),
      S3 (by omega) (by omega), decide_eq_true (by omega : t + 1 = 2 * a + 2 * b + 3), hp]
    generalize g a (b + 1) = p
    generalize g (a + 1) b = q
    revert p q
    decide
  · rw [C3 (by omega), D3 (by omega), decide_eq_false (by omega : ¬ t + 1 = 2 * a + 2 * b + 3),
      E2 (by omega) (Or.inl (by omega)), W3 (by omega) (by omega),
      N2 (by omega) (Or.inl (by omega)), S3 (by omega) (by omega),
      decide_eq_true (by omega : t = 2 * a + 2 * b + 3), hp]
    generalize g a (b + 1) = p
    generalize g (a + 1) b = q
    revert p q
    decide
  · rw [C3 (by omega), D3 (by omega), decide_eq_false (by omega : ¬ t = 2 * a + 2 * b + 3),
      decide_eq_false (by omega : ¬ t + 1 = 2 * a + 2 * b + 3)]
    simp only [Bool.false_and, Bool.not_false]
    apply soo_bit
    cases hγ : g (a + 1) (b + 1)
    · rw [E2 (by omega) (Or.inr hγ), N2 (by omega) (Or.inr hγ)]
      simp
    · rw [W4 (by omega) hγ, S4 (by omega) hγ]
      simp

private lemma soe_rule (c : Bool) (n : ℕ) (hn : n ≤ 4) :
    Nat.testBit 758 (c.toNat + 2 * n) =
      if c then decide (n ≠ 1) else decide (1 ≤ n ∧ n ≤ 3) := by
  interval_cases n <;> cases c <;> decide

private lemma soe_ee (t X Y : ℕ) (hX : X % 2 = 0) (hY : Y % 2 = 0) :
    Φ' t X Y = (decide (X + Y ≤ t) &&
      !decide (t = X + Y + 3 ∧ (X = 0 ∨ Y = 0) ∧ (X + Y) % 4 = 0 ∧ 4 ≤ X + Y)) := by
  unfold Φ'
  by_cases h1 : t < X + Y
  · simp [h1]; try omega
  by_cases h2 : t = X + Y
  · subst h2; simp
  simp only [h1, h2, hX, hY, if_false, and_self, if_true]
  have h3 : X + Y ≤ t := by omega
  simp only [h3, decide_true, Bool.true_and]
  congr 2
  apply propext
  constructor <;> rintro ⟨h4, h5⟩ <;> exact ⟨by omega, h5⟩

private lemma soe_oo (t a c : ℕ) :
    Φ' t (2 * a + 1) (2 * c + 1) = (decide (2 * a + 2 * c + 2 ≤ t) &&
      !(decide (t = 2 * a + 2 * c + 3) && g (a + 1) (c + 1))) := by
  have e1 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
  have e2 : (2 * c + 1 + 1) / 2 = c + 1 := by omega
  unfold Φ'
  by_cases h1 : t < 2 * a + 1 + (2 * c + 1)
  · simp [h1]; try omega
  by_cases h2 : t = 2 * a + 1 + (2 * c + 1)
  · subst h2; simp; try omega
  have h3 : 2 * a + 2 * c + 2 ≤ t := by omega
  have h4 : ¬ ((2 * a + 1) % 2 = 0 ∧ (2 * c + 1) % 2 = 0) := by omega
  have h5 : (2 * a + 1) % 2 = 1 ∧ (2 * c + 1) % 2 = 1 := by omega
  rw [if_neg h1, if_neg h2, if_neg h4, if_pos h5]
  simp only [e1, e2, h3, decide_true, Bool.true_and]
  congr 3
  apply propext; omega

private lemma soe_self (t a b s : ℕ) (hs : s = 2 * a + 2 * b + 1) :
    Φ' t (2 * a + 1) (2 * b) = (decide (s ≤ t) &&
      (decide (t = s) || !(g (a + 1) b && (decide (t ≤ s + 2) ||
        (!g (a + 1) (b + 1) &&
          !decide ((b = 0 ∧ a % 2 = 0 ∧ 2 ≤ a) ∨ (a = 0 ∧ b % 2 = 0 ∧ 2 ≤ b))))))) := by
  subst hs
  have e1 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
  have e2 : (2 * b + 1) / 2 = b := by omega
  have e3 : (2 * a + 1) / 2 + 1 = a + 1 := by omega
  have e4 : 2 * b / 2 + 1 = b + 1 := by omega
  have e5 : ((min (2 * a + 1) (2 * b) = 0 ∧ max (2 * a + 1) (2 * b) % 4 = 1 ∧
      5 ≤ max (2 * a + 1) (2 * b)) ∨ (min (2 * a + 1) (2 * b) = 1 ∧
      max (2 * a + 1) (2 * b) % 4 = 0 ∧ 4 ≤ max (2 * a + 1) (2 * b))) ↔
      ((b = 0 ∧ a % 2 = 0 ∧ 2 ≤ a) ∨ (a = 0 ∧ b % 2 = 0 ∧ 2 ≤ b)) := by
    rcases Nat.lt_or_ge (2 * a + 1) (2 * b) with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; omega
    · rw [min_eq_right h, max_eq_left h]; omega
  unfold Φ'
  by_cases h1 : t < 2 * a + 1 + 2 * b
  · simp [h1]; try omega
  by_cases h2 : t = 2 * a + 1 + 2 * b
  · subst h2; simp; try omega
  have h3 : 2 * a + 2 * b + 1 ≤ t := by omega
  have h4 : ¬ ((2 * a + 1) % 2 = 0 ∧ 2 * b % 2 = 0) := by omega
  have h5 : ¬ ((2 * a + 1) % 2 = 1 ∧ 2 * b % 2 = 1) := by omega
  have h6 : ¬ t = 2 * a + 2 * b + 1 := by omega
  have h7 : (t - (2 * a + 1 + 2 * b) ≤ 2) ↔ t ≤ 2 * a + 2 * b + 1 + 2 := by omega
  rw [if_neg h1, if_neg h2, if_neg h4, if_neg h5]
  simp only [h6, e1, e2, e3, e4, e5, h7, h3, decide_true,
    decide_false, Bool.true_and, Bool.false_or]

private lemma soe_right (t a b s : ℕ) (hs : s = 2 * a + 2 * b + 1) :
    Φ' t (2 * a + 1 + 1) (2 * b) = (decide (s + 1 ≤ t) &&
      !(decide (t = s + 4) && decide (b = 0) && decide (a % 2 = 1))) := by
  rw [soe_ee t _ _ (by omega) (by omega), Bool.eq_iff_iff]
  simp only [← Bool.decide_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  omega

private lemma soe_left (t a b s : ℕ) (hs : s = 2 * a + 2 * b + 1) :
    Φ' t (2 * a) (2 * b) = (decide (s ≤ t + 1) && !(decide (t = s + 2) &&
      decide ((b = 0 ∧ a % 2 = 0 ∧ 2 ≤ a) ∨ (a = 0 ∧ b % 2 = 0 ∧ 2 ≤ b)))) := by
  rw [soe_ee t _ _ (by omega) (by omega), Bool.eq_iff_iff]
  simp only [← Bool.decide_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  omega

private lemma soe_up (t a b s : ℕ) (hs : s = 2 * a + 2 * b + 1) :
    Φ' t (2 * a + 1) (2 * b + 1) = (decide (s + 1 ≤ t) &&
      !(decide (t = s + 2) && g (a + 1) (b + 1))) := by
  rw [soe_oo]
  congr 2
  · subst hs; rfl
  · congr 2; subst hs; rfl

private lemma soe_down (t a b s : ℕ) (hs : s = 2 * a + 2 * b + 1) :
    Φ' t (2 * a + 1) (if 2 * b = 0 then 1 else 2 * b - 1) =
      if decide (b = 0) then (decide (s + 1 ≤ t) && !(decide (t = s + 2) && g (a + 1) (b + 1)))
      else (decide (s ≤ t + 1) && !(decide (t = s) && g (a + 1) b)) := by
  rcases b with _ | c
  · exact soe_up t a 0 s hs
  · rw [if_neg (by omega), show 2 * (c + 1) - 1 = 2 * c + 1 by omega, soe_oo]
    simp only [show decide (c + 1 = 0) = false from rfl]
    congr 2
    · subst hs; apply propext; omega
    · congr 2; subst hs; apply propext; omega

private lemma soe_core (t s : ℕ) (G H x z q : Bool) (hz : z = true → G = true)
    (hq : z = true → q = true → H = true) :
    Nat.testBit 758
      ((decide (s ≤ t) && (decide (t = s) || !(G && (decide (t ≤ s + 2) || (!H && !x))))).toNat +
        2 * ((decide (s + 1 ≤ t) && !(decide (t = s + 4) && z && q)).toNat +
          (decide (s ≤ t + 1) && !(decide (t = s + 2) && x)).toNat +
          (decide (s + 1 ≤ t) && !(decide (t = s + 2) && H)).toNat +
          (if z then (decide (s + 1 ≤ t) && !(decide (t = s + 2) && H))
            else (decide (s ≤ t + 1) && !(decide (t = s) && G))).toNat)) =
      (decide (s ≤ t + 1) && (decide (t + 1 = s) || !(G && (decide (t + 1 ≤ s + 2) || (!H && !x))))) := by
  revert hz hq
  rcases (by omega : t + 2 ≤ s ∨ t + 1 = s ∨ t = s ∨ t = s + 1 ∨ t = s + 2 ∨ t = s + 3 ∨
      t = s + 4 ∨ s + 5 ≤ t) with h | h | h | h | h | h | h | h
  all_goals simp (disch := omega) only [decide_eq_true, decide_eq_false]
  all_goals cases G <;> cases H <;> cases x <;> cases z <;> cases q <;> decide

lemma step_oe (t X Y : ℕ) (hX : X % 2 = 1) (hY : Y % 2 = 0) :
    Nat.testBit 758 ((Φ' t X Y).toNat + 2 * nb t X Y) = Φ' (t + 1) X Y := by
  obtain ⟨a, rfl⟩ : ∃ a, X = 2 * a + 1 := ⟨X / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, Y = 2 * b := ⟨Y / 2, by omega⟩
  have hs : 2 * a + 2 * b + 1 = 2 * a + 2 * b + 1 := rfl
  unfold nb
  rw [if_neg (show 2 * a + 1 ≠ 0 by omega), show 2 * a + 1 - 1 = 2 * a by omega,
    soe_right t a b _ hs, soe_left t a b _ hs, soe_up t a b _ hs, soe_down t a b _ hs,
    soe_self t a b _ hs, soe_self (t + 1) a b _ hs]
  apply soe_core
  · intro h
    rw [of_decide_eq_true h, g_comm, g_zero]
  · intro h1 h2
    obtain ⟨k, hk⟩ : ∃ k, a + 1 = 2 * (k + 1) := ⟨a / 2, by have := of_decide_eq_true h2; omega⟩
    rw [of_decide_eq_true h1, hk, show (0 : ℕ) + 1 = 2 * 0 + 1 from rfl, g_eo, g_comm, g_zero]

private lemma glue_nb_comm (t X Y : ℕ) : nb t X Y = nb t Y X := by
  unfold nb
  rw [Φ'_comm t (X + 1) Y, Φ'_comm t (if X = 0 then 1 else X - 1) Y, Φ'_comm t X (Y + 1),
    Φ'_comm t X (if Y = 0 then 1 else Y - 1)]
  omega

private lemma glue_step (t X Y : ℕ) :
    Nat.testBit 758 ((Φ' t X Y).toNat + 2 * nb t X Y) = Φ' (t + 1) X Y := by
  rcases Nat.mod_two_eq_zero_or_one X with hX | hX <;>
    rcases Nat.mod_two_eq_zero_or_one Y with hY | hY
  · exact step_ee t X Y hX hY
  · rw [Φ'_comm t X Y, glue_nb_comm, Φ'_comm (t + 1) X Y]
    exact step_oe t Y X hY hX
  · exact step_oe t X Y hX hY
  · exact step_oo t X Y hX hY

private lemma glue_abs_pair (f : ℕ → Bool) (x : ℤ) :
    (f (x + 1).natAbs).toNat + (f (x - 1).natAbs).toNat =
      (f (x.natAbs + 1)).toNat + (f (if x.natAbs = 0 then 1 else x.natAbs - 1)).toNat := by
  rcases lt_trichotomy x 0 with h | h | h
  · have h1 : (x + 1).natAbs = x.natAbs - 1 := by omega
    have h2 : (x - 1).natAbs = x.natAbs + 1 := by omega
    have h3 : ¬ x.natAbs = 0 := by omega
    rw [h1, h2, if_neg h3]; omega
  · subst h; simp
  · have h1 : (x + 1).natAbs = x.natAbs + 1 := by omega
    have h2 : (x - 1).natAbs = x.natAbs - 1 := by omega
    have h3 : ¬ x.natAbs = 0 := by omega
    rw [h1, h2, if_neg h3]

lemma Φ_step (t : ℕ) (x y : ℤ) :
    Nat.testBit 758 ((Φ t x y).toNat + 2 * ((Φ t (x + 1) y).toNat + (Φ t (x - 1) y).toNat +
      (Φ t x (y + 1)).toNat + (Φ t x (y - 1)).toNat)) = Φ (t + 1) x y := by
  have hx := glue_abs_pair (fun X => Φ' t X y.natAbs) x
  have hy := glue_abs_pair (fun Y => Φ' t x.natAbs Y) y
  simp only [Φ]
  have e : (Φ' t (x + 1).natAbs y.natAbs).toNat + (Φ' t (x - 1).natAbs y.natAbs).toNat +
      (Φ' t x.natAbs (y + 1).natAbs).toNat + (Φ' t x.natAbs (y - 1).natAbs).toNat =
      nb t x.natAbs y.natAbs := by
    unfold nb
    beta_reduce at hx hy
    omega
  rw [e]
  exact glue_step t _ _

lemma cell_eq (t : ℕ) (x y : ℤ) : cell 758 t x y = Φ t x y := by
  induction t generalizing x y with
  | zero =>
    simp only [cell, Φ, Φ']
    by_cases h : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have : 0 < x.natAbs + y.natAbs := by omega
      simp [h, this]
  | succ t ih =>
    simp only [cell, ih]
    exact Φ_step t x y

/-! ### Part C: counting -/

/-- `#{i, j ≥ 1 : i + j ≤ 2^m - 1, g (i+1) j ∧ g i (j+1)}`. -/
noncomputable def pcount (m : ℕ) : ℕ :=
  ((Finset.Icc 1 (2 ^ m) ×ˢ Finset.Icc 1 (2 ^ m)).filter
    (fun q => q.1 + q.2 ≤ 2 ^ m - 1 ∧ g (q.1 + 1) q.2 = true ∧ g q.1 (q.2 + 1) = true)).card

/-- Number of `(a, b) ∈ [0, N)²` with `f a b`. -/
private def p_cnt (N : ℕ) (f : ℕ → ℕ → Bool) : ℕ :=
  ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, if f a b = true then 1 else 0

private lemma p_sum_two_mul {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → M) :
    ∑ i ∈ Finset.range (2 * N), F i = ∑ i ∈ Finset.range N, (F (2 * i) + F (2 * i + 1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

private lemma p_cnt_congr {N : ℕ} {f f' : ℕ → ℕ → Bool}
    (h : ∀ a < N, ∀ b < N, f a b = f' a b) : p_cnt N f = p_cnt N f' := by
  unfold p_cnt
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [h a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb)]

/-- Split `[0, 2N)²` by the parities of the coordinates. -/
private lemma p_cnt_quad (N : ℕ) (f F00 F01 F10 F11 : ℕ → ℕ → Bool)
    (h00 : ∀ a b, f (2 * a) (2 * b) = F00 a b) (h01 : ∀ a b, f (2 * a) (2 * b + 1) = F01 a b)
    (h10 : ∀ a b, f (2 * a + 1) (2 * b) = F10 a b)
    (h11 : ∀ a b, f (2 * a + 1) (2 * b + 1) = F11 a b) :
    p_cnt (2 * N) f = p_cnt N F00 + p_cnt N F01 + p_cnt N F10 + p_cnt N F11 := by
  simp only [p_cnt, p_sum_two_mul, Finset.sum_add_distrib, h00, h01, h10, h11]
  ring

private lemma p_cnt_false (N : ℕ) : p_cnt N (fun _ _ => false) = 0 := by
  simp [p_cnt]

private lemma p_cnt_or (N : ℕ) (f h : ℕ → ℕ → Bool) (hd : ∀ a b, f a b = true → h a b = false) :
    p_cnt N (fun a b => f a b || h a b) = p_cnt N f + p_cnt N h := by
  simp only [p_cnt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hf : f a b = true
  · simp [hf, hd a b hf]
  · simp only [Bool.not_eq_true] at hf
    simp [hf]

private lemma p_dand {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (x : Bool) :
    (decide P && x) = (decide Q && x) := by
  rw [decide_eq_decide.mpr h]

private lemma p_g1 (a b : ℕ) : g (2 * a + 1 + 1) (2 * b + 1) = g (a + 1) b := by
  rw [show 2 * a + 1 + 1 = 2 * (a + 1) by ring, g_eo]

private lemma p_g2 (a b : ℕ) : g (2 * a + 1) (2 * b + 1 + 1) = g a (b + 1) := by
  rw [show 2 * b + 1 + 1 = 2 * (b + 1) by ring, g_oe]

private lemma p_s_two_mul (N : ℕ) :
    p_cnt (2 * N) (fun a b => decide (a + b < 2 * N) && g a b) =
      3 * p_cnt N (fun a b => decide (a + b < N) && g a b) := by
  rw [p_cnt_quad N _ (fun a b => decide (a + b < N) && g a b)
    (fun a b => decide (a + b < N) && g a b) (fun a b => decide (a + b < N) && g a b)
    (fun _ _ => false), p_cnt_false]
  · ring
  all_goals
    intro a b
    simp only [g_ee, g_eo, g_oe, g_oo, Bool.and_false]
    try exact p_dand (by omega) _

private lemma p_r_two_mul (N : ℕ) :
    p_cnt (2 * N) (fun a b => decide (a + b + 1 < 2 * N) && (g (a + 1) b && g a (b + 1))) =
      p_cnt N (fun a b => decide (a + b < N) && g a b) +
        p_cnt N (fun a b => decide (a + b + 1 < N) && (g (a + 1) b && g a (b + 1))) := by
  rw [p_cnt_quad N _ (fun a b => decide (a + b < N) && g a b) (fun _ _ => false) (fun _ _ => false)
    (fun a b => decide (a + b + 1 < N) && (g (a + 1) b && g a (b + 1))), p_cnt_false]
  · ring
  all_goals
    intro a b
    simp only [p_g1, p_g2, g_eo, g_oe, g_oo, Bool.and_false, Bool.false_and, Bool.and_self]
    try exact p_dand (by omega) _

private lemma p_p_two_mul (N : ℕ) :
    p_cnt (2 * N) (fun i j => decide (1 ≤ i ∧ 1 ≤ j ∧ i + j < 2 * N) && (g (i + 1) j && g i (j + 1))) =
      p_cnt N (fun a b => decide (1 ≤ a ∧ 1 ≤ b ∧ a + b < N) && g a b) +
        p_cnt N (fun a b => decide (a + b + 1 < N) && (g (a + 1) b && g a (b + 1))) := by
  rw [p_cnt_quad N _ (fun a b => decide (1 ≤ a ∧ 1 ≤ b ∧ a + b < N) && g a b) (fun _ _ => false)
    (fun _ _ => false) (fun a b => decide (a + b + 1 < N) && (g (a + 1) b && g a (b + 1))),
    p_cnt_false]
  · ring
  all_goals
    intro a b
    simp only [p_g1, p_g2, g_eo, g_oe, g_oo, Bool.and_false, Bool.false_and, Bool.and_self]
    try exact p_dand (by omega) _

/-- Removing the two axes from the triangle count. -/
private lemma p_s_split (N : ℕ) (hN : 1 ≤ N) :
    p_cnt N (fun a b => decide (a + b < N) && g a b) =
      p_cnt N (fun a b => decide (1 ≤ a ∧ 1 ≤ b ∧ a + b < N) && g a b) + (2 * N - 1) := by
  have hax : p_cnt N (fun a b => decide (a = 0 ∨ b = 0)) = 2 * N - 1 := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [p_cnt, Finset.sum_range_succ']
    simp
    omega
  rw [← hax, ← p_cnt_or]
  · refine p_cnt_congr fun a ha b hb => ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha'
    · simp [g_zero, hb]
    rcases Nat.eq_zero_or_pos b with rfl | hb'
    · rw [g_comm]; simp [g_zero, ha]
    have h1 : decide (a = 0 ∨ b = 0) = false := by simp; omega
    rw [h1, Bool.or_false]
    congr 1
    exact decide_eq_decide.mpr (by omega)
  · intro a b h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [decide_eq_false_iff_not]
    omega

private lemma p_s_pow (k : ℕ) : p_cnt (2 ^ k) (fun a b => decide (a + b < 2 ^ k) && g a b) = 3 ^ k := by
  induction k with
  | zero => simp only [pow_zero, p_cnt, Finset.sum_range_one, g_zero]; rfl
  | succ k ih => rw [pow_succ 2 k, mul_comm _ 2, p_s_two_mul, ih, pow_succ 3 k, mul_comm]

private lemma p_r_pow (k : ℕ) :
    2 * p_cnt (2 ^ k) (fun a b => decide (a + b + 1 < 2 ^ k) && (g (a + 1) b && g a (b + 1))) + 1 =
      3 ^ k := by
  induction k with
  | zero => simp [p_cnt]
  | succ k ih =>
    rw [pow_succ 2 k, mul_comm _ 2, p_r_two_mul, p_s_pow, pow_succ 3 k]
    generalize 3 ^ k = A at *
    omega

private lemma p_pcount_eq (m : ℕ) : pcount m = p_cnt (2 ^ m)
    (fun i j => decide (1 ≤ i ∧ 1 ≤ j ∧ i + j < 2 ^ m) && (g (i + 1) j && g i (j + 1))) := by
  have hN : 0 < 2 ^ m := by positivity
  unfold pcount p_cnt
  rw [← Finset.sum_product' (f := fun i j =>
    if (decide (1 ≤ i ∧ 1 ≤ j ∧ i + j < 2 ^ m) && (g (i + 1) j && g i (j + 1))) = true then 1 else 0),
    ← Finset.card_filter]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6, h7⟩
    exact ⟨⟨by omega, by omega⟩, ⟨h1, h3, by omega⟩, h6, h7⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4, h5⟩, h6, h7⟩
    exact ⟨⟨⟨h3, by omega⟩, h4, by omega⟩, by omega, h6, h7⟩

lemma pcount_formula (m : ℕ) (hm : 1 ≤ m) : 2 * pcount m + 2 ^ (m + 1) = 3 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hs := p_s_pow k
  have hr := p_r_pow k
  have hb := p_s_split (2 ^ k) Nat.one_le_two_pow
  have hp := p_p_two_mul (2 ^ k)
  rw [p_pcount_eq, show 2 ^ (k + 1) = 2 * 2 ^ k by ring, hp, show 2 ^ (k + 1 + 1) = 4 * 2 ^ k by ring,
    pow_succ 3 k]
  have hB : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  generalize 3 ^ k = A at *
  generalize 2 ^ k = B at *
  omega

private lemma c_F1 : ∀ m a b : ℕ, a + b + 1 = 2 ^ m → g a b = true := by
  intro m
  induction m with
  | zero =>
    intro a b h
    rw [pow_zero] at h
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    exact g_zero 0
  | succ m ih =>
    intro a b h
    rw [pow_succ] at h
    rcases Nat.even_or_odd' a with ⟨i, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' b with ⟨j, rfl | rfl⟩
    · omega
    · rw [g_eo]; exact ih i j (by omega)
    · rw [g_oe]; exact ih i j (by omega)
    · omega

private lemma c_F2 : ∀ m a b : ℕ, 1 ≤ a → 1 ≤ b → a + b = 2 ^ m → g a b = false := by
  intro m
  induction m with
  | zero => intro a b ha hb h; rw [pow_zero] at h; omega
  | succ m ih =>
    intro a b ha hb h
    rw [pow_succ] at h
    rcases Nat.even_or_odd' a with ⟨i, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' b with ⟨j, rfl | rfl⟩
    · rw [g_ee]; exact ih i j (by omega) (by omega) (by omega)
    · omega
    · omega
    · exact g_oo i j

private lemma c_g1 (b : ℕ) : g 1 b = decide (b % 2 = 0) := by
  rcases Nat.even_or_odd' b with ⟨c, rfl | rfl⟩
  · have h := g_oe 0 c
    rw [g_zero] at h
    rw [h]; exact (decide_eq_true (by omega)).symm
  · have h := g_oo 0 c
    rw [h]; exact (decide_eq_false (by omega)).symm

private lemma c_lt {T X Y : ℕ} (h : T < X + Y) : Φ' T X Y = false := by
  unfold Φ'; rw [if_pos h]

private lemma c_eq {T X Y : ℕ} (h : T = X + Y) : Φ' T X Y = true := by
  unfold Φ'; rw [if_neg (by omega), if_pos h]

private lemma c_ee {T X Y : ℕ} (h : X + Y < T) (hX : X % 2 = 0) (hY : Y % 2 = 0) :
    Φ' T X Y = !decide (T - (X + Y) = 3 ∧ (X = 0 ∨ Y = 0) ∧ (X + Y) % 4 = 0 ∧ 4 ≤ X + Y) := by
  unfold Φ'; rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hX, hY⟩]

private lemma c_oo {T X Y : ℕ} (h : X + Y < T) (hX : X % 2 = 1) (hY : Y % 2 = 1) :
    Φ' T X Y = !(decide (T - (X + Y) = 1) && g ((X + 1) / 2) ((Y + 1) / 2)) := by
  unfold Φ'; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨hX, hY⟩]

private lemma c_mx {T X Y : ℕ} (h : X + Y < T) (hp : (X + Y) % 2 = 1) :
    Φ' T X Y = !(g ((X + 1) / 2) ((Y + 1) / 2) && (decide (T - (X + Y) ≤ 2) ||
      (!g (X / 2 + 1) (Y / 2 + 1) && !decide ((min X Y = 0 ∧ max X Y % 4 = 1 ∧ 5 ≤ max X Y) ∨
        (min X Y = 1 ∧ max X Y % 4 = 0 ∧ 4 ≤ max X Y))))) := by
  unfold Φ'; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The ON cells on the positive `Y`-axis. -/
private lemma c_axis_pt (T P k : ℕ) (hT : T + 1 = 2 * P) (hP : P % 4 = 0) (hP4 : 4 ≤ P)
    (hk : 1 ≤ k) (hkT : k ≤ T) : Φ' T 0 k = true ↔ (k ≠ 1 ∧ k + 3 ≠ T ∧ k + 2 ≠ T) := by
  rcases Nat.lt_or_ge k T with h | h
  · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [c_ee (by omega) (by omega) (by omega)]
      simp
      omega
    · rw [c_mx (by omega) (by omega)]
      simp [g_zero, c_g1]
      omega
  · rw [c_eq (by omega)]
    simp
    omega

/-- The ON cells with both coordinates positive. -/
private lemma c_int_pt (m T a b : ℕ) (hT : T + 1 = 2 * 2 ^ m) (hP4 : 4 ≤ 2 ^ m)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Φ' T a b = true ↔ (a + b ≤ T ∧ a + b + 2 ≠ T ∧ ¬ ((a + b) % 2 = 1 ∧ 1 ≤ a / 2 ∧ 1 ≤ b / 2 ∧
      a / 2 + b / 2 + 3 ≤ 2 ^ m ∧ g (a / 2 + 1) (b / 2) = true ∧ g (a / 2) (b / 2 + 1) = true)) := by
  rcases lt_trichotomy T (a + b) with h | h | h
  · rw [c_lt h]; simp only [Bool.false_eq_true, false_iff]; rintro ⟨h1, -⟩; omega
  · rw [c_eq h]; simp only [true_iff]
    refine ⟨by omega, by omega, ?_⟩
    rintro ⟨-, -, -, h4, -⟩; omega
  rcases Nat.even_or_odd' a with ⟨i, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' b with ⟨j, rfl | rfl⟩
  · -- even, even
    rw [c_ee h (by omega) (by omega)]
    have hp : ¬ ((2 * i + 2 * j) % 2 = 1) := by omega
    simp only [hp, false_and, not_false_eq_true, and_true]
    simp
    omega
  · -- even, odd
    have e1 : (2 * i + 1) / 2 = i := by omega
    have e2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have e3 : 2 * i / 2 = i := by omega
    have e4 : (2 * j + 1) / 2 = j := by omega
    rw [c_mx h (by omega), e1, e2, e3, e4]
    by_cases h2 : T - (2 * i + (2 * j + 1)) ≤ 2
    · rw [c_F1 m i (j + 1) (by omega)]
      simp only [h2, decide_true, Bool.true_or, Bool.and_true, Bool.not_true, Bool.false_eq_true,
        false_iff]
      rintro ⟨-, h3, -⟩; omega
    · rw [decide_eq_false h2, Bool.false_or]
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        rw [g_comm i 1, g_comm (i + 1) 1, c_g1, c_g1]
        simp
        omega
      · have hx : decide ((min (2 * i) (2 * j + 1) = 0 ∧ max (2 * i) (2 * j + 1) % 4 = 1 ∧
            5 ≤ max (2 * i) (2 * j + 1)) ∨ (min (2 * i) (2 * j + 1) = 1 ∧
            max (2 * i) (2 * j + 1) % 4 = 0 ∧ 4 ≤ max (2 * i) (2 * j + 1))) = false := by
          simp only [decide_eq_false_iff_not]; omega
        rw [hx, g_pascal]
        generalize g i (j + 1) = u
        generalize g (i + 1) j = v
        cases u <;> cases v <;> simp <;> omega
  · -- odd, even
    have e1 : (2 * i + 1 + 1) / 2 = i + 1 := by omega
    have e2 : (2 * j + 1) / 2 = j := by omega
    have e3 : (2 * i + 1) / 2 = i := by omega
    have e4 : 2 * j / 2 = j := by omega
    rw [c_mx h (by omega), e1, e2, e3, e4]
    by_cases h2 : T - (2 * i + 1 + 2 * j) ≤ 2
    · rw [c_F1 m (i + 1) j (by omega)]
      simp only [h2, decide_true, Bool.true_or, Bool.and_true, Bool.not_true, Bool.false_eq_true,
        false_iff]
      rintro ⟨-, h3, -⟩; omega
    · rw [decide_eq_false h2, Bool.false_or]
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst hi
        rw [c_g1, c_g1]
        simp
        omega
      · have hx : decide ((min (2 * i + 1) (2 * j) = 0 ∧ max (2 * i + 1) (2 * j) % 4 = 1 ∧
            5 ≤ max (2 * i + 1) (2 * j)) ∨ (min (2 * i + 1) (2 * j) = 1 ∧
            max (2 * i + 1) (2 * j) % 4 = 0 ∧ 4 ≤ max (2 * i + 1) (2 * j))) = false := by
          simp only [decide_eq_false_iff_not]; omega
        rw [hx, g_pascal]
        generalize g i (j + 1) = u
        generalize g (i + 1) j = v
        cases u <;> cases v <;> simp <;> omega
  · -- odd, odd
    rw [c_oo h (by omega) (by omega)]
    have e1 : (2 * i + 1 + 1) / 2 = i + 1 := by omega
    have e2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    rw [e1, e2]
    have hp : ¬ ((2 * i + 1 + (2 * j + 1)) % 2 = 1) := by omega
    simp only [hp, false_and, not_false_eq_true, and_true]
    by_cases h1 : T - (2 * i + 1 + (2 * j + 1)) = 1
    · rw [c_F2 m (i + 1) (j + 1) (by omega) (by omega) (by omega)]
      simp
      omega
    · rw [decide_eq_false h1]
      simp
      omega

private lemma c_sum_Icc (T : ℕ) (f : ℤ → ℕ) :
    ∑ x ∈ Finset.Icc (-(T : ℤ)) T, f x = ∑ i ∈ Finset.range (2 * T + 1), f ((i : ℤ) - T) := by
  symm
  refine Finset.sum_nbij' (fun i => (i : ℤ) - T) (fun x => (x + T).toNat) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
  · intro x hx; simp only [Finset.mem_Icc] at hx; simp only [Finset.mem_range]; omega
  · intro i hi; simp only [Finset.mem_range] at hi; simp <;> omega
  · intro x hx; simp only [Finset.mem_Icc] at hx; simp <;> omega
  · intro i hi; rfl

private lemma c_fold (h : ℕ → ℕ) (T : ℕ) :
    ∑ x ∈ Finset.Icc (-(T : ℤ)) T, h x.natAbs = h 0 + 2 * ∑ X ∈ Finset.Icc 1 T, h X := by
  induction T with
  | zero => simp
  | succ T ih =>
    have e1 : Finset.Icc (-((T + 1 : ℕ) : ℤ)) ((T + 1 : ℕ) : ℤ) =
        insert (-((T : ℤ) + 1)) (insert ((T : ℤ) + 1) (Finset.Icc (-(T : ℤ)) T)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    have e2 : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [e1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, e2,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have e3 : (-((T : ℤ) + 1)).natAbs = T + 1 := by omega
    have e4 : ((T : ℤ) + 1).natAbs = T + 1 := by omega
    rw [e3, e4]; ring

private lemma c_onCount (T : ℕ) :
    onCount 758 T = 1 + 4 * ((Finset.Icc 1 T).filter (fun k => Φ' T 0 k = true)).card +
      4 * ((Finset.Icc 1 T ×ˢ Finset.Icc 1 T).filter (fun p => Φ' T p.1 p.2 = true)).card := by
  have h0 : onCount 758 T = ∑ x ∈ Finset.Icc (-(T : ℤ)) T, ∑ y ∈ Finset.Icc (-(T : ℤ)) T,
      (if Φ' T x.natAbs y.natAbs = true then 1 else 0) := by
    rw [onCount, c_sum_Icc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [c_sum_Icc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cell_eq, Φ]
  have hin : ∀ X : ℕ, ∑ y ∈ Finset.Icc (-(T : ℤ)) T, (if Φ' T X y.natAbs = true then 1 else 0) =
      (if Φ' T X 0 = true then 1 else 0) +
        2 * ∑ Y ∈ Finset.Icc 1 T, (if Φ' T X Y = true then 1 else 0) :=
    fun X => c_fold (fun Y => if Φ' T X Y = true then 1 else 0) T
  rw [h0, c_fold (fun X => ∑ y ∈ Finset.Icc (-(T : ℤ)) T,
    (if Φ' T X y.natAbs = true then 1 else 0)) T]
  simp only [hin]
  have hc : ∀ X ∈ Finset.Icc 1 T, (if Φ' T X 0 = true then 1 else 0) =
      (if Φ' T 0 X = true then 1 else 0) := fun X _ => by rw [Φ'_comm]
  have h00 : Φ' T 0 0 = true := by
    rcases Nat.eq_zero_or_pos T with hT | hT
    · exact c_eq (by omega)
    · rw [c_ee (by omega) rfl rfl]; simp
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_product, Finset.sum_add_distrib,
    Finset.sum_congr rfl hc, ← Finset.mul_sum, h00]
  simp only [if_true]
  ring

private lemma c_axis (T P : ℕ) (hT : T + 1 = 2 * P) (hP : P % 4 = 0) (hP4 : 4 ≤ P) :
    ((Finset.Icc 1 T).filter (fun k => Φ' T 0 k = true)).card + 3 = T := by
  have e : (Finset.Icc 1 T).filter (fun k => Φ' T 0 k = true) =
      Finset.Icc 2 (T - 4) ∪ Finset.Icc (T - 1) T := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨hk, h⟩
      have := (c_axis_pt T P k hT hP hP4 hk.1 hk.2).1 h
      omega
    · intro hk
      refine ⟨by omega, (c_axis_pt T P k hT hP hP4 (by omega) (by omega)).2 (by omega)⟩
  rw [e, Finset.card_union_of_disjoint, Nat.card_Icc, Nat.card_Icc]
  · omega
  · rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_Icc] at hk hk'
    omega

private lemma c_split {α : Type*} (s : Finset α) (p q : α → Prop) [DecidablePred p]
    [DecidablePred q] :
    (s.filter p).card = (s.filter (fun x => p x ∧ q x)).card +
      (s.filter (fun x => p x ∧ ¬ q x)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := s.filter p) q, Finset.filter_filter,
    Finset.filter_filter]

private lemma c_line (L s : ℕ) (hs1 : 1 ≤ s) (hs : s ≤ L + 1) :
    ((Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter (fun p : ℕ × ℕ => p.1 + p.2 = s)).card + 1 = s := by
  have : ((Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter (fun p : ℕ × ℕ => p.1 + p.2 = s)).card =
      (Finset.Icc 1 (s - 1)).card := by
    apply Finset.card_nbij' (fun p => p.1) (fun a => (a, s - a))
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq,
        Finset.coe_Icc, Set.mem_Icc] at hp ⊢
      omega
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq,
        Finset.coe_Icc, Set.mem_Icc] at ha ⊢
      omega
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hp
      exact Prod.ext rfl (by simp only; omega)
    · intro a ha
      rfl
  rw [this, Nat.card_Icc]; omega

private lemma c_tri (L : ℕ) : ∀ s, s ≤ L + 1 →
    2 * ((Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter (fun p : ℕ × ℕ => p.1 + p.2 ≤ s)).card + s =
      s * s := by
  intro s
  induction s with
  | zero =>
    intro _
    rw [Finset.card_eq_zero.mpr]
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    omega
  | succ s ih =>
    intro hs
    rw [c_split _ _ (fun p : ℕ × ℕ => p.1 + p.2 ≤ s)]
    have e1 : (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter
        (fun p : ℕ × ℕ => p.1 + p.2 ≤ s + 1 ∧ p.1 + p.2 ≤ s) =
        (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter (fun p : ℕ × ℕ => p.1 + p.2 ≤ s) :=
      Finset.filter_congr (fun p _ => by omega)
    have e2 : (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter
        (fun p : ℕ × ℕ => p.1 + p.2 ≤ s + 1 ∧ ¬ p.1 + p.2 ≤ s) =
        (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter (fun p : ℕ × ℕ => p.1 + p.2 = s + 1) :=
      Finset.filter_congr (fun p _ => by omega)
    rw [e1, e2]
    have h1 := ih (by omega)
    have h2 := c_line L (s + 1) (by omega) hs
    nlinarith

/-- The set counted by `q`: `pcount` without its two top diagonals. -/
private lemma c_pcount (m : ℕ) (hm : 2 ≤ m) :
    pcount m = ((Finset.Icc 1 (2 ^ m) ×ˢ Finset.Icc 1 (2 ^ m)).filter (fun q : ℕ × ℕ =>
      q.1 + q.2 + 3 ≤ 2 ^ m ∧ g (q.1 + 1) q.2 = true ∧ g q.1 (q.2 + 1) = true)).card +
      (2 ^ m - 3) := by
  have hP4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  rw [pcount, c_split _ _ (fun q : ℕ × ℕ => q.1 + q.2 + 3 ≤ 2 ^ m)]
  congr 1
  · apply congrArg
    apply Finset.filter_congr
    intro q _
    constructor
    · rintro ⟨⟨-, h2, h3⟩, h4⟩; exact ⟨h4, h2, h3⟩
    · rintro ⟨h4, h2, h3⟩; exact ⟨⟨by omega, h2, h3⟩, h4⟩
  · rw [Finset.filter_congr (q := fun q : ℕ × ℕ => q.1 + q.2 = 2 ^ m - 2)]
    · have := c_line (2 ^ m) (2 ^ m - 2) (by omega) (by omega)
      omega
    intro q hq
    simp only [Finset.mem_product, Finset.mem_Icc] at hq
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      by_contra hne
      have := c_F2 m (q.1 + 1) q.2 (by omega) (by omega) (by omega)
      rw [this] at h2
      exact absurd h2 (by simp)
    · intro h
      exact ⟨⟨by omega, c_F1 m _ _ (by omega), c_F1 m _ _ (by omega)⟩, by omega⟩

/-- The off cells with `τ ≥ 4` come in pairs `(2i, 2j+1)`, `(2i+1, 2j)`. -/
private lemma c_qcard (m T : ℕ) (hT : T + 1 = 2 * 2 ^ m) :
    ((Finset.Icc 1 T ×ˢ Finset.Icc 1 T).filter (fun p : ℕ × ℕ => (p.1 + p.2) % 2 = 1 ∧
      1 ≤ p.1 / 2 ∧ 1 ≤ p.2 / 2 ∧ p.1 / 2 + p.2 / 2 + 3 ≤ 2 ^ m ∧
      g (p.1 / 2 + 1) (p.2 / 2) = true ∧ g (p.1 / 2) (p.2 / 2 + 1) = true)).card =
    2 * ((Finset.Icc 1 (2 ^ m) ×ˢ Finset.Icc 1 (2 ^ m)).filter (fun q : ℕ × ℕ =>
      q.1 + q.2 + 3 ≤ 2 ^ m ∧ g (q.1 + 1) q.2 = true ∧ g q.1 (q.2 + 1) = true)).card := by
  rw [c_split _ _ (fun p : ℕ × ℕ => p.1 % 2 = 0), two_mul]
  congr 1
  · apply Finset.card_nbij' (fun p => (p.1 / 2, p.2 / 2)) (fun q => (2 * q.1, 2 * q.2 + 1))
    · rintro ⟨a, b⟩ hp
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hp ⊢
      obtain ⟨-, ⟨-, h1, h2, h3, h4, h5⟩, -⟩ := hp
      exact ⟨⟨⟨h1, by omega⟩, h2, by omega⟩, h3, h4, h5⟩
    · rintro ⟨i, j⟩ hq
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hq ⊢
      have e3 : 2 * i / 2 = i := by omega
      have e4 : (2 * j + 1) / 2 = j := by omega
      rw [e3, e4]
      obtain ⟨⟨⟨h1, -⟩, h2, -⟩, h3, h4, h5⟩ := hq
      exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ⟨by omega, h1, h2, h3, h4, h5⟩, by omega⟩
    · rintro ⟨a, b⟩ hp
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hp
      exact Prod.ext (by simp only; omega) (by simp only; omega)
    · rintro ⟨i, j⟩ -
      exact Prod.ext (by simp only; omega) (by simp only; omega)
  · apply Finset.card_nbij' (fun p => (p.1 / 2, p.2 / 2)) (fun q => (2 * q.1 + 1, 2 * q.2))
    · rintro ⟨a, b⟩ hp
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hp ⊢
      obtain ⟨-, ⟨-, h1, h2, h3, h4, h5⟩, -⟩ := hp
      exact ⟨⟨⟨h1, by omega⟩, h2, by omega⟩, h3, h4, h5⟩
    · rintro ⟨i, j⟩ hq
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hq ⊢
      have e3 : (2 * i + 1) / 2 = i := by omega
      have e4 : 2 * j / 2 = j := by omega
      rw [e3, e4]
      obtain ⟨⟨⟨h1, -⟩, h2, -⟩, h3, h4, h5⟩ := hq
      exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ⟨by omega, h1, h2, h3, h4, h5⟩, by omega⟩
    · rintro ⟨a, b⟩ hp
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hp
      exact Prod.ext (by simp only; omega) (by simp only; omega)
    · rintro ⟨i, j⟩ -
      exact Prod.ext (by simp only; omega) (by simp only; omega)

/-- Interior count: `2·I + T + 2·(T − 3) + 4·q = T²`. -/
private lemma c_int (m T : ℕ) (hm : 2 ≤ m) (hT : T + 1 = 2 * 2 ^ m) :
    2 * ((Finset.Icc 1 T ×ˢ Finset.Icc 1 T).filter (fun p => Φ' T p.1 p.2 = true)).card + T +
      2 * (T - 3) + 4 * ((Finset.Icc 1 (2 ^ m) ×ˢ Finset.Icc 1 (2 ^ m)).filter (fun q : ℕ × ℕ =>
      q.1 + q.2 + 3 ≤ 2 ^ m ∧ g (q.1 + 1) q.2 = true ∧ g q.1 (q.2 + 1) = true)).card = T * T := by
  have hP4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have htri := c_tri T T (by omega)
  rw [c_split _ _ (fun p : ℕ × ℕ => p.1 + p.2 + 2 ≠ T),
    c_split _ _ (fun p : ℕ × ℕ => ¬ ((p.1 + p.2) % 2 = 1 ∧
      1 ≤ p.1 / 2 ∧ 1 ≤ p.2 / 2 ∧ p.1 / 2 + p.2 / 2 + 3 ≤ 2 ^ m ∧
      g (p.1 / 2 + 1) (p.2 / 2) = true ∧ g (p.1 / 2) (p.2 / 2 + 1) = true))] at htri
  have e1 : (Finset.Icc 1 T ×ˢ Finset.Icc 1 T).filter
      (fun p : ℕ × ℕ => p.1 + p.2 ≤ T ∧ ¬ p.1 + p.2 + 2 ≠ T) =
      (Finset.Icc 1 T ×ˢ Finset.Icc 1 T).filter (fun p : ℕ × ℕ => p.1 + p.2 = T - 2) :=
    Finset.filter_congr (fun p _ => by omega)
  have e2 : (Finset.Icc 1 T ×ˢ Finset.Icc 1 T).filter
      (fun p : ℕ × ℕ => (p.1 + p.2 ≤ T ∧ p.1 + p.2 + 2 ≠ T) ∧ ¬ ((p.1 + p.2) % 2 = 1 ∧
      1 ≤ p.1 / 2 ∧ 1 ≤ p.2 / 2 ∧ p.1 / 2 + p.2 / 2 + 3 ≤ 2 ^ m ∧
      g (p.1 / 2 + 1) (p.2 / 2) = true ∧ g (p.1 / 2) (p.2 / 2 + 1) = true)) =
      (Finset.Icc 1 T ×ˢ Finset.Icc 1 T).filter (fun p => Φ' T p.1 p.2 = true) := by
    apply Finset.filter_congr
    intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    rw [c_int_pt m T p.1 p.2 hT hP4 hp.1.1 hp.2.1, and_assoc]
  have e3 : (Finset.Icc 1 T ×ˢ Finset.Icc 1 T).filter
      (fun p : ℕ × ℕ => (p.1 + p.2 ≤ T ∧ p.1 + p.2 + 2 ≠ T) ∧ ¬ ¬ ((p.1 + p.2) % 2 = 1 ∧
      1 ≤ p.1 / 2 ∧ 1 ≤ p.2 / 2 ∧ p.1 / 2 + p.2 / 2 + 3 ≤ 2 ^ m ∧
      g (p.1 / 2 + 1) (p.2 / 2) = true ∧ g (p.1 / 2) (p.2 / 2 + 1) = true)) =
      (Finset.Icc 1 T ×ˢ Finset.Icc 1 T).filter (fun p : ℕ × ℕ => (p.1 + p.2) % 2 = 1 ∧
      1 ≤ p.1 / 2 ∧ 1 ≤ p.2 / 2 ∧ p.1 / 2 + p.2 / 2 + 3 ≤ 2 ^ m ∧
      g (p.1 / 2 + 1) (p.2 / 2) = true ∧ g (p.1 / 2) (p.2 / 2 + 1) = true) := by
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨-, h⟩; exact not_not.mp h
    · intro h
      obtain ⟨h1, -, -, h4, -⟩ := id h
      exact ⟨⟨by omega, by omega⟩, not_not.mpr h⟩
  rw [e1, e2, e3, c_qcard m T hT] at htri
  have hl := c_line T (T - 2) (by omega) (by omega)
  omega

lemma count_closed (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℚ) = 2 * (4 : ℚ) ^ n - 4 * (3 : ℚ) ^ (n - 1) + 2 * (2 : ℚ) ^ n - 23 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  have hP4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hP : 2 ^ m % 4 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [pow_add]; norm_num
  obtain ⟨T, hT0⟩ : ∃ T, 2 ^ (m + 1) - 1 = T := ⟨_, rfl⟩
  have hT : T + 1 = 2 * 2 ^ m := by rw [pow_succ] at hT0; omega
  have hA := c_axis T (2 ^ m) hT hP hP4
  have hI := c_int m T hm hT
  have hpc := c_pcount m hm
  have hpf := pcount_formula m (by omega)
  obtain ⟨d, hd⟩ : ∃ d, T - 3 = d := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, 2 ^ m - 3 = e := ⟨_, rfl⟩
  rw [hd] at hI
  rw [he] at hpc
  have hd' : d + 3 = T := by omega
  have he' : e + 3 = 2 ^ m := by omega
  rw [a, hT0, c_onCount]
  generalize ((Finset.Icc 1 T).filter (fun k => Φ' T 0 k = true)).card = A at hA ⊢
  generalize ((Finset.Icc 1 T ×ˢ Finset.Icc 1 T).filter (fun p => Φ' T p.1 p.2 = true)).card
    = I at hI ⊢
  generalize ((Finset.Icc 1 (2 ^ m) ×ˢ Finset.Icc 1 (2 ^ m)).filter (fun q : ℕ × ℕ =>
      q.1 + q.2 + 3 ≤ 2 ^ m ∧ g (q.1 + 1) q.2 = true ∧ g q.1 (q.2 + 1) = true)).card = q
    at hI hpc
  generalize pcount m = pc at hpc hpf
  have qA : (A : ℚ) + 3 = T := by exact_mod_cast hA
  have qI : 2 * (I : ℚ) + T + 2 * d + 4 * q = T * T := by exact_mod_cast hI
  have qd : (d : ℚ) + 3 = T := by exact_mod_cast hd'
  have qe : (e : ℚ) + 3 = 2 ^ m := by exact_mod_cast he'
  have qpc : (pc : ℚ) = q + e := by exact_mod_cast hpc
  have qpf : 2 * (pc : ℚ) + 2 ^ (m + 1) = 3 ^ m + 1 := by exact_mod_cast hpf
  have qT : (T : ℚ) + 1 = 2 * 2 ^ m := by exact_mod_cast hT
  have htt : (T : ℚ) * T = 4 * ((2 : ℚ) ^ m * 2 ^ m) - 4 * 2 ^ m + 1 := by
    rw [show (T : ℚ) = 2 * 2 ^ m - 1 by linarith]; ring
  have e4 : (4 : ℚ) ^ (m + 1) = 4 * ((2 : ℚ) ^ m * 2 ^ m) := by
    rw [pow_succ, show (4 : ℚ) = 2 * 2 by norm_num, mul_pow]; ring
  have e2 : (2 : ℚ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  rw [e2] at qpf
  push_cast
  rw [e4, e2]
  linarith

/-! ### Part E: algebra from the closed form -/

lemma a_small : a 0 = 1 ∧ a 1 = 5 ∧ a 2 = 21 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

open PowerSeries in
lemma main_of_closed
    (h : ∀ n : ℕ, 3 ≤ n → (a n : ℚ) = 2 * (4 : ℚ) ^ n - 4 * (3 : ℚ) ^ (n - 1) + 2 * (2 : ℚ) ^ n - 23) :
    (∀ n : ℕ, 3 ≤ n → (a n : ℚ) = 2 * (4 : ℚ) ^ n - 4 * (3 : ℚ) ^ (n - 1) + 2 * (2 : ℚ) ^ n - 23) ∧
    (∀ n : ℕ, 7 ≤ n → (a n : ℚ) = 10 * a (n - 1) - 35 * a (n - 2) + 50 * a (n - 3) - 24 * a (n - 4)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) : PowerSeries ℚ) = 1 - 5 * X + 6 * X ^ 2 + 72 * X ^ 4 - 320 * X ^ 5 + 384 * X ^ 6) := by
  have h7 : ∀ n : ℕ, 7 ≤ n → (a n : ℚ) = 10 * a (n - 1) - 35 * a (n - 2) + 50 * a (n - 3) - 24 * a (n - 4) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have e1 := h (m + 7) (by omega)
    have e2 := h (m + 6) (by omega)
    have e3 := h (m + 5) (by omega)
    have e4 := h (m + 4) (by omega)
    have e5 := h (m + 3) (by omega)
    have i1 : m + 7 - 1 = m + 6 := by omega
    have i2 : m + 7 - 2 = m + 5 := by omega
    have i3 : m + 7 - 3 = m + 4 := by omega
    have i4 : m + 7 - 4 = m + 3 := by omega
    rw [i1, i2, i3, i4, e1, e2, e3, e4, e5]
    have j1 : m + 7 - 1 = m + 6 := by omega
    have j2 : m + 6 - 1 = m + 5 := by omega
    have j3 : m + 5 - 1 = m + 4 := by omega
    have j4 : m + 4 - 1 = m + 3 := by omega
    have j5 : m + 3 - 1 = m + 2 := by omega
    rw [j1, j2, j3, j4, j5]
    ring
  obtain ⟨s0, s1, s2⟩ := a_small
  have a3 : (a 3 : ℚ) = 85 := by rw [h 3 (by norm_num)]; norm_num
  have a4 : (a 4 : ℚ) = 413 := by rw [h 4 (by norm_num)]; norm_num
  have a5 : (a 5 : ℚ) = 1765 := by rw [h 5 (by norm_num)]; norm_num
  have a6 : (a 6 : ℚ) = 7325 := by rw [h 6 (by norm_num)]; norm_num
  have a0' : (a 0 : ℚ) = 1 := by rw [s0]; norm_num
  have a1' : (a 1 : ℚ) = 5 := by rw [s1]; norm_num
  have a2' : (a 2 : ℚ) = 21 := by rw [s2]; norm_num
  refine ⟨h, h7, ?_⟩
  have e : ((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) : PowerSeries ℚ)
      = 1 - C (10 : ℚ) * X + C (35 : ℚ) * X ^ 2 - C (50 : ℚ) * X ^ 3 + C (24 : ℚ) * X ^ 4 := by
    simp only [map_ofNat]; ring
  have e2 : (1 - 5 * X + 6 * X ^ 2 + 72 * X ^ 4 - 320 * X ^ 5 + 384 * X ^ 6 : PowerSeries ℚ)
      = 1 - C (5 : ℚ) * X ^ 1 + C (6 : ℚ) * X ^ 2 + C (72 : ℚ) * X ^ 4
        - C (320 : ℚ) * X ^ 5 + C (384 : ℚ) * X ^ 6 := by
    simp only [map_ofNat]; ring
  have e3 : PowerSeries.mk (fun n => (a n : ℚ)) * (1 - C (10 : ℚ) * X + C (35 : ℚ) * X ^ 2 - C (50 : ℚ) * X ^ 3 + C (24 : ℚ) * X ^ 4)
      = PowerSeries.mk (fun n => (a n : ℚ)) - C (10 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 1)
        + C (35 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 2)
        - C (50 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 3)
        + C (24 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 4) := by ring
  rw [e, e2, e3]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_one,
    coeff_C]
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;> simp [a0', a1', a2', a3, a4, a5, a6] <;> norm_num
  · have := h7 n hn
    simp only [show ¬ n = 0 by omega, if_false, show 1 ≤ n by omega, show 2 ≤ n by omega,
      show 3 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega,
      show ¬ n - 1 = 0 by omega, show ¬ n - 2 = 0 by omega, show ¬ n - 3 = 0 by omega,
      show ¬ n - 4 = 0 by omega, show ¬ n - 5 = 0 by omega, show ¬ n - 6 = 0 by omega,
      if_true, show ¬ n = 1 by omega, show ¬ n = 2 by omega,
      show ¬ n = 3 by omega, show ¬ n = 4 by omega, show ¬ n = 5 by omega,
      show ¬ n = 6 by omega]
    linarith

end OeisA273489

theorem OMA.solution : type_of% @OMA.S_oeis_a273489.main :=
  OeisA273489.main_of_closed OeisA273489.count_closed
