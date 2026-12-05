import OMAStatements.S_oeis_a085123

/-! Robert Israel's counterexample at OEIS A085123, as used in the original proof.
The allowed residues of a 7-smooth number form a multiplicatively closed set modulo 20.
The final two digits of any number with digit product 21 give an excluded residue. -/

namespace A085123

open OMA.S_oeis_a085123

private def allowed (r : ℕ) : Prop := r ∉ ([11,13,17,19] : List ℕ)

private theorem closed : ∀ a b : Fin 20, allowed a → allowed b → allowed (a.val * b.val % 20) := by
  unfold allowed
  decide

private theorem residue (k : ℕ) (h : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ 7) : allowed (k % 20) := by
  induction k using Nat.recOnMul with
  | zero => unfold allowed; decide
  | one => unfold allowed; decide
  | prime p hp =>
    have := h p hp dvd_rfl
    interval_cases p <;> unfold allowed <;> decide
  | mul a b ha hb =>
    rw [Nat.mul_mod]
    exact closed ⟨_, Nat.mod_lt a (by decide)⟩ ⟨_, Nat.mod_lt b (by decide)⟩
      (ha fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _))
      (hb fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _))

private theorem excluded {k : ℕ} (h : digitProd k = 21) : ¬ allowed (k % 20) := by
  have digit (x) (hx : x ∈ Nat.digits 10 k) : x = 1 ∨ x = 3 ∨ x = 7 := by
    have := Nat.digits_lt_base (by decide : 1 < 10) hx
    have hd := List.dvd_prod hx
    change x ∣ digitProd k at hd
    rw [h] at hd
    interval_cases x <;> first | decide | norm_num at hd
  rcases hl : Nat.digits 10 k with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp [digitProd, hl] at h
  · have := digit a (by simp [hl])
    simp [digitProd, hl] at h
    omega
  · have ha := digit a (by simp [hl])
    have hb := digit b (by simp [hl])
    have hk := Nat.ofDigits_digits 10 k
    simp only [hl, Nat.ofDigits_cons] at hk
    simp [allowed]
    omega

end A085123

open OMA.S_oeis_a085123 A085123 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a085123.main) := by
  intro h
  obtain ⟨k, hs, hd⟩ := h 21 ⟨by decide, fun p hp h => by
    change p ∣ 3 * 7 at h
    rcases hp.dvd_mul.mp h with h | h <;> have := Nat.le_of_dvd (by decide) h <;> omega⟩
  exact excluded hd (residue k hs.2)
