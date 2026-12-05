import OMAStatements.S_oeis_a175402

namespace OMA.R_oeis_a175402_R1

open OMA.S_oeis_a175402

/-- Large powers of a digit from 2 through 5 contain a zero after the leading digit. -/
def H1 : Prop := ∀ b e : ℕ, 2 ≤ b → b ≤ 5 → 87 ≤ e →
  0 ∈ (Nat.digits 10 (b ^ e)).reverse.tail

/-- The corresponding zero-digit question for bases 6 through 9. -/
def H2 : Prop := ∀ b e : ℕ, 6 ≤ b → b ≤ 9 → 87 ≤ e →
  0 ∈ (Nat.digits 10 (b ^ e)).reverse.tail

lemma fold_power (ds : List ℕ) (b : ℕ) : ds.foldl (· ^ ·) b = b ^ ds.prod := by
  induction ds generalizing b with
  | nil => simp
  | cons d ds ih => simp [ih, pow_mul]

lemma zero_step (n : ℕ) (h : 0 ∈ (Nat.digits 10 n).reverse.tail) : step n = 1 := by
  unfold step
  cases hds : (Nat.digits 10 n).reverse with
  | nil => simp [hds] at h
  | cons b ds =>
    simp only [hds, List.tail_cons] at h
    change ds.foldl (· ^ ·) b = 1
    rw [fold_power, List.prod_eq_zero h, pow_zero]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a175402.main := by
  intro h₁ h₂
  let cap (n : ℕ) := match (Nat.digits 10 n).reverse with
    | [] => 0
    | b :: ds => b ^ min 87 ds.prod
  have zero (b e : ℕ) (hb : 2 ≤ b) (hd : b < 10) (he : 87 ≤ e) :
      step (b ^ e) = 1 := by
    apply zero_step
    by_cases h : b ≤ 5
    · exact h₁ b e hb h he
    · exact h₂ b e (by omega) (by omega) he
  have simulate (n : ℕ) : step (step n) = step (cap n) ∧ (cap n < 10 → step n < 10) := by
    unfold step cap
    cases hs : (Nat.digits 10 n).reverse with
    | nil => simp
    | cons b ds =>
      have hb : b < 10 := Nat.digits_lt_base (by decide : 1 < 10)
        (List.mem_reverse.mp (hs ▸ List.mem_cons_self))
      change step (ds.foldl (· ^ ·) b) = step (b ^ min 87 ds.prod) ∧
        (b ^ min 87 ds.prod < 10 → ds.foldl (· ^ ·) b < 10)
      rw [fold_power]
      by_cases he : ds.prod ≤ 87
      · simp [min_eq_right he]
      · rw [min_eq_left (by omega)]
        by_cases h : 2 ≤ b
        · constructor
          · exact (zero b ds.prod h hb (by omega)).trans (zero b 87 h hb le_rfl).symm
          · have big : 10 ≤ b ^ 87 := le_trans (by decide : 10 ≤ 2 ^ 87)
                (Nat.pow_le_pow_left h 87)
            omega
        · have base : b = 0 ∨ b = 1 := by omega
          rcases base with rfl | rfl <;> simp [zero_pow (by omega : ds.prod ≠ 0)]
  have finiteTest : ∀ b : Fin 10, ∀ e : Fin 88,
      cap (cap (cap (b.val ^ e.val))) < 10 := by
    unfold cap
    decide +kernel
  constructor
  · intro n
    refine ⟨4, le_rfl, ?_⟩
    change step (step (step (step n))) < 10
    rw [(simulate n).1, (simulate (cap n)).1, (simulate (cap (cap n))).1]
    apply (simulate (cap (cap (cap n)))).2
    have init : ∃ (b : Fin 10) (e : Fin 88), cap n = b.val ^ e.val := by
      unfold cap
      cases hs : (Nat.digits 10 n).reverse with
      | nil => exact ⟨0, 1, rfl⟩
      | cons b ds =>
        exact ⟨⟨b, Nat.digits_lt_base (by decide : 1 < 10)
          (List.mem_reverse.mp (hs ▸ List.mem_cons_self))⟩,
          ⟨min 87 ds.prod, by omega⟩, rfl⟩
    obtain ⟨b,e,he⟩ := init
    rw [he]
    exact finiteTest b e
  · refine ⟨29, ?_⟩
    intro k hk
    interval_cases k <;> decide

end OMA.R_oeis_a175402_R1
