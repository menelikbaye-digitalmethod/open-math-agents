import OMAStatements.S_oeis_a091508

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a091508_R2

open OMA.S_oeis_a091508

private def dividesStep (n j : ℕ) : Prop := Nat.gcd (j + 2) (b n j) ≠ 1

private theorem odd_of_even_coprime {t x : ℕ} (ht : t % 2 = 0) (h : t.gcd x = 1) :
    x % 2 = 1 := by
  by_contra hx
  have hd : 2 ∣ t.gcd x := Nat.dvd_gcd (by omega) (by omega)
  omega

/-- Two consecutive even update times cannot both add if the intervening odd update adds. -/
private theorem division_in_four (n j : ℕ) : ∃ q ≤ 3, dividesStep n (j + q) := by
  by_contra h
  have hc (q : ℕ) (hq : q ≤ 3) : Nat.gcd (j + q + 2) (b n (j + q)) = 1 := by
    by_contra hq'
    exact h ⟨q, hq, hq'⟩
  have hadd (q : ℕ) (hq : q ≤ 3) : b n (j + q + 1) = b n (j + q) + (j + q + 2) := by
    rw [b, if_pos (hc q hq)]
  by_cases he : j % 2 = 0
  · have h₀ := odd_of_even_coprime (by omega) (hc 0 (by decide))
    have h₂ := odd_of_even_coprime (by omega) (hc 2 (by decide))
    have ha₀ := hadd 0 (by decide)
    have ha₁ := hadd 1 (by decide)
    simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at h₀ h₂ ha₀ ha₁
    omega
  · have h₁ := odd_of_even_coprime (by omega) (hc 1 (by decide))
    have h₃ := odd_of_even_coprime (by omega) (hc 3 (by decide))
    have ha₁ := hadd 1 (by decide)
    have ha₂ := hadd 2 (by decide)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h₁ h₃ ha₁ ha₂
    omega

private theorem update_upper (n j : ℕ) : b n (j + 1) ≤ b n j + (j + 2) := by
  rw [b]
  split
  · rfl
  · exact (Nat.div_le_self _ _).trans (Nat.le_add_right _ _)

private theorem divide_upper {n j : ℕ} (h : dividesStep n j) : 2 * b n (j + 1) ≤ b n j := by
  unfold dividesStep at h
  have hpos : 0 < (j + 2).gcd (b n j) := Nat.gcd_pos_of_pos_left _ (by omega)
  have htwo : 2 ≤ (j + 2).gcd (b n j) := by omega
  rw [b, if_neg h]
  calc
    2 * (b n j / (j + 2).gcd (b n j)) ≤ (j + 2).gcd (b n j) *
        (b n j / (j + 2).gcd (b n j)) := Nat.mul_le_mul_right _ htwo
    _ = b n j := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

private theorem four_upper (n j : ℕ) : 2 * b n (j + 4) ≤ b n j + 6 * (j + 5) := by
  obtain ⟨q, hq, hd⟩ := division_in_four n j
  have ha₀ := update_upper n j
  have ha₁ := update_upper n (j + 1)
  have ha₂ := update_upper n (j + 2)
  have ha₃ := update_upper n (j + 3)
  have hdiv := divide_upper hd
  interval_cases q <;>
    simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at ha₀ ha₁ ha₂ ha₃ hdiv <;> omega

private theorem linear_upper (n r : ℕ) : b n (4 * r) ≤ n + 6 * (4 * r + 1) := by
  induction r with
  | zero => simp [b]
  | succ r ih =>
    have h := four_upper n (4 * r)
    rw [show 4 * (r + 1) = 4 * r + 4 by omega]
    omega

/-- After time `4*n`, some division leaves a value at most five times its time index. -/
private theorem bounded_after_division (n : ℕ) :
    ∃ j : ℕ, dividesStep n j ∧ b n (j + 1) ≤ 5 * (j + 2) := by
  obtain ⟨q, hq, hd⟩ := division_in_four n (4 * n)
  refine ⟨4 * n + q, hd, ?_⟩
  have hlin := linear_upper n n
  have ha₀ := update_upper n (4 * n)
  have ha₁ := update_upper n (4 * n + 1)
  have ha₂ := update_upper n (4 * n + 2)
  have hdiv := divide_upper hd
  interval_cases q <;>
    simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at ha₀ ha₁ ha₂ hdiv ⊢ <;> omega

/-- A trajectory whose value is at most its time index eventually reaches `1`. -/
def H1 : Prop := ∀ n j : ℕ, 0 < n → b n j ≤ j + 1 → ∃ k ≥ j, b n k = 1

/-- From just after a division with value between one and five times the time index, the
trajectory eventually reaches a value at most its time index. -/
def H2 : Prop := ∀ n j : ℕ, 0 < n → Nat.gcd (j + 2) (b n j) ≠ 1 →
  j + 2 < b n (j + 1) → b n (j + 1) ≤ 5 * (j + 2) → ∃ k ≥ j + 1, b n k ≤ k + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a091508.main := by
  intro h₁ h₂ n hn
  obtain ⟨j, hd, hbounded⟩ := bounded_after_division n
  by_cases h : b n (j + 1) ≤ j + 2
  · obtain ⟨k, _, hk⟩ := h₁ n (j + 1) hn h
    exact ⟨k, hk⟩
  · obtain ⟨k, _, hk⟩ := h₂ n j hn hd (lt_of_not_ge h) hbounded
    obtain ⟨m, _, hm⟩ := h₁ n k hn hk
    exact ⟨m, hm⟩

end OMA.R_oeis_a091508_R2
