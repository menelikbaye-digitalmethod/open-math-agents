import OMAStatements.S_oeis_a136958
import Mathlib

/-!
# Reduction oeis-a136958.R1 (k and k^2 use only the digits 0, 4, 7, 8)

Proved here:
* a term k = 10 j with j nonzero gives the term j (stripping one trailing 0 from k
  and two from k^2), so by strong induction it suffices to treat terms with last
  digit nonzero;
* such a term ends in 8: last digit 4 or 7 makes k^2 end in 6 or 9;
* then k ends in 08, 48, 78 or 88, and 08 is impossible (k = 8 has 8^2 = 64, and
  otherwise k^2 ends in 64);
* Conjecture 1 follows from Conjecture 2, since 88 * 10^m and 878 * 10^m have no 4.
What is left: a term ending in 88 is 88 (H1), a term ending in 78 is 878 (H2), and
no term ends in 48 (H3). Checked by computer for all k below 10^18.
-/

namespace OMA.R_oeis_a136958_R1

/-- A term ending in 88 is 88 itself. -/
def H1 : Prop := ∀ k : ℕ, OMA.S_oeis_a136958.IsTerm k → k % 100 = 88 → k = 88

/-- A term ending in 78 is 878. -/
def H2 : Prop := ∀ k : ℕ, OMA.S_oeis_a136958.IsTerm k → k % 100 = 78 → k = 878

/-- No term ends in 48. -/
def H3 : Prop := ∀ k : ℕ, OMA.S_oeis_a136958.IsTerm k → k % 100 ≠ 48

theorem digits_ten_mul (m : ℕ) (hm : 0 < m) :
    Nat.digits 10 (10 * m) = 0 :: Nat.digits 10 m := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  congr 1
  · omega
  · congr 1
    omega

theorem uses_ten_mul (m : ℕ) (hm : 0 < m) :
    OMA.S_oeis_a136958.UsesDigits0478 (10 * m) ↔ OMA.S_oeis_a136958.UsesDigits0478 m := by
  unfold OMA.S_oeis_a136958.UsesDigits0478
  rw [digits_ten_mul m hm]
  simp

theorem uses_last (n : ℕ) (hn : 0 < n) (h : OMA.S_oeis_a136958.UsesDigits0478 n) :
    n % 10 = 0 ∨ n % 10 = 4 ∨ n % 10 = 7 ∨ n % 10 = 8 := by
  apply h
  rw [Nat.digits_def' (by norm_num) hn]
  exact List.mem_cons_self

theorem uses_div (n : ℕ) (hn : 0 < n) (h : OMA.S_oeis_a136958.UsesDigits0478 n) :
    OMA.S_oeis_a136958.UsesDigits0478 (n / 10) := by
  intro d hd
  apply h
  rw [Nat.digits_def' (by norm_num) hn]
  exact List.mem_cons_of_mem _ hd

theorem uses_second (n : ℕ) (hn : 10 ≤ n) (h : OMA.S_oeis_a136958.UsesDigits0478 n) :
    n / 10 % 10 = 0 ∨ n / 10 % 10 = 4 ∨ n / 10 % 10 = 7 ∨ n / 10 % 10 = 8 :=
  uses_last (n / 10) (by omega) (uses_div n (by omega) h)

theorem no_four_mul (m : ℕ) (c : ℕ) (hc : 0 < c) (h : 4 ∉ Nat.digits 10 c) :
    4 ∉ Nat.digits 10 (c * 10 ^ m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hp : 0 < c * 10 ^ m := Nat.mul_pos hc (by positivity)
    have e : c * 10 ^ (m + 1) = 10 * (c * 10 ^ m) := by ring
    rw [e, digits_ten_mul _ hp]
    simp only [List.mem_cons, not_or]
    exact ⟨by norm_num, ih⟩

theorem conj2 (h1 : H1) (h2 : H2) (h3 : H3) : ∀ k : ℕ, OMA.S_oeis_a136958.IsTerm k → k ≠ 0 →
    ∃ m : ℕ, k = 88 * 10 ^ m ∨ k = 878 * 10 ^ m := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hk0
    obtain ⟨ha, hb⟩ := hk
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hsq : 0 < k ^ 2 := by positivity
    by_cases h10 : k % 10 = 0
    · obtain ⟨j, rfl⟩ : 10 ∣ k := Nat.dvd_of_mod_eq_zero h10
      have hj : 0 < j := by omega
      have hj2 : 0 < 10 * j ^ 2 := by positivity
      have e : (10 * j) ^ 2 = 10 * (10 * j ^ 2) := by ring
      have tj : OMA.S_oeis_a136958.IsTerm j := by
        refine ⟨(uses_ten_mul j hj).1 ha, ?_⟩
        rw [e, uses_ten_mul _ hj2, uses_ten_mul _ (by positivity)] at hb
        exact hb
      obtain ⟨m, hm | hm⟩ := ih j (by omega) tj (by omega)
      · exact ⟨m + 1, Or.inl (by rw [hm]; ring)⟩
      · exact ⟨m + 1, Or.inr (by rw [hm]; ring)⟩
    · have l1 := uses_last k hkpos ha
      have l2 := uses_last (k ^ 2) hsq hb
      have pm : k ^ 2 % 10 = (k % 10) ^ 2 % 10 := Nat.pow_mod k 2 10
      have h8 : k % 10 = 8 := by
        rcases l1 with h | h | h | h
        · exact absurd h h10
        · rw [h] at pm; omega
        · rw [h] at pm; omega
        · exact h
      by_cases hk10 : k < 10
      · have : k = 8 := by omega
        subst this
        exfalso
        have := hb 6 (by norm_num)
        omega
      · have s1 := uses_second k (by omega) ha
        have pm2 : k ^ 2 % 100 = (k % 100) ^ 2 % 100 := Nat.pow_mod k 2 100
        have hk2 : 100 ≤ k ^ 2 := by nlinarith
        have s2 := uses_second (k ^ 2) (by omega) hb
        have c : k % 100 = 8 ∨ k % 100 = 48 ∨ k % 100 = 78 ∨ k % 100 = 88 := by omega
        rcases c with c | c | c | c
        · rw [c] at pm2
          omega
        · exact absurd c (h3 k ⟨ha, hb⟩)
        · exact ⟨0, Or.inr (by rw [h2 k ⟨ha, hb⟩ c]; norm_num)⟩
        · exact ⟨0, Or.inl (by rw [h1 k ⟨ha, hb⟩ c]; norm_num)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a136958.main := by
  intro h1 h2 h3
  refine ⟨?_, conj2 h1 h2 h3⟩
  intro k hk
  by_cases hk0 : k = 0
  · subst hk0
    simp
  obtain ⟨m, hm | hm⟩ := conj2 h1 h2 h3 k hk hk0
  · rw [hm]
    exact no_four_mul m 88 (by norm_num) (by norm_num)
  · rw [hm]
    exact no_four_mul m 878 (by norm_num) (by norm_num)

end OMA.R_oeis_a136958_R1
