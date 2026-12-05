import OMAStatements.S_oeis_a124000
import Mathlib.Tactic.Simproc.Factors

namespace OMA.A124000

abbrev Ω (m : ℕ) : ℕ := m.primeFactorsList.length

lemma Ω_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : Ω (a * b) = Ω a + Ω b := by
  simp [Ω, (Nat.perm_primeFactorsList_mul ha hb).length_eq]

lemma one_le_Ω {x : ℕ} (hx : 2 ≤ x) : 1 ≤ Ω x := by
  unfold Ω
  rcases h : x.primeFactorsList with _ | ⟨_, _⟩
  · rw [Nat.primeFactorsList_eq_nil] at h; omega
  · simp

lemma prime_of_Ω {x : ℕ} (hx : Ω x = 1) : x.Prime := by
  obtain ⟨r, hr⟩ := List.length_eq_one_iff.mp hx
  have h0 : x ≠ 0 := by rintro rfl; simp at hr
  have hp : r.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hr]; simp)
  have := Nat.prod_primeFactorsList h0
  rw [hr] at this; simp at this; rwa [← this]

lemma le_sq {n k : ℕ} (hn : 0 < n) (h : Ω (n.choose k) = 2) : n.choose k ≤ n ^ 2 := by
  obtain ⟨p, q, hpq⟩ := List.length_eq_two.mp h
  have h0 : n.choose k ≠ 0 := by intro h0; rw [h0] at hpq; simp at hpq
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
  have hprod := Nat.prod_primeFactorsList h0
  rw [hpq] at hprod; simp at hprod
  have key : ∀ r, r.Prime → r ∣ n.choose k → r ≤ n := fun r hr hd =>
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ (n.choose k).factorization r :=
        Nat.pow_le_pow_right hr.pos ((hr.dvd_iff_one_le_factorization h0).mp hd)
      _ ≤ n := Nat.pow_factorization_choose_le hn
  rw [← hprod, sq]
  exact Nat.mul_le_mul (key p hp ⟨q, hprod.symm⟩) (key q hq ⟨p, by rw [← hprod]; ring⟩)

lemma choose3_le {n k : ℕ} (h3 : 3 ≤ k) (hk : k + 3 ≤ n) : n.choose 3 ≤ n.choose k := by
  have aux : ∀ j, 3 + j ≤ n / 2 → n.choose 3 ≤ n.choose (3 + j) := fun j => by
    induction j with
    | zero => exact fun _ => le_rfl
    | succ j ih => exact fun hj => (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases hk2 : k ≤ n / 2
  · simpa [show 3 + (k - 3) = k by omega] using aux (k - 3) (by omega)
  · rw [← Nat.choose_symm (by omega : k ≤ n)]
    simpa [show 3 + (n - k - 3) = n - k by omega] using aux (n - k - 3) (by omega)

lemma two_case {n : ℕ} (hn : 4 ≤ n) (h : Ω (n.choose 2) = 2) :
    ∃ r, r.Prime ∧ (n.choose 2 = r * (2 * r + 1) ∨ n.choose 2 = r * (2 * r - 1)) := by
  rw [Nat.choose_two_right] at h ⊢
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' n
  · have e : 2 * a * (2 * a - 1) / 2 = a * (2 * a - 1) := by
      rw [show 2 * a * (2 * a - 1) = a * (2 * a - 1) * 2 by ring]; exact Nat.mul_div_cancel _ two_pos
    rw [e] at h ⊢; rw [Ω_mul (by omega) (by omega)] at h
    have := one_le_Ω (x := a) (by omega); have := one_le_Ω (x := 2 * a - 1) (by omega)
    exact ⟨a, prime_of_Ω (by omega), Or.inr rfl⟩
  · have e : (2 * a + 1) * (2 * a + 1 - 1) / 2 = a * (2 * a + 1) := by
      rw [show 2 * a + 1 - 1 = 2 * a by omega, show (2 * a + 1) * (2 * a) = a * (2 * a + 1) * 2 by ring]
      exact Nat.mul_div_cancel _ two_pos
    rw [e] at h ⊢; rw [Ω_mul (by omega) (by omega)] at h
    have := one_le_Ω (x := a) (by omega); have := one_le_Ω (x := 2 * a + 1) (by omega)
    exact ⟨a, prime_of_Ω (by omega), Or.inl rfl⟩

end OMA.A124000

open OMA.A124000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a124000.main := by
  intro n k hk hkn hΩ
  by_cases h2 : k = 2 ∨ k = n - 2
  · have e : n.choose k = n.choose 2 := h2.elim (· ▸ rfl) (· ▸ Nat.choose_symm (by omega))
    rw [e] at hΩ ⊢
    have h := two_case (by omega) hΩ
    refine ⟨fun h6 h10 => ?_, fun _ => h⟩
    obtain ⟨r, hr, hm | hm⟩ := h <;> rcases hr.eq_two_or_odd' with rfl | ho
    · exact absurd hm (by simpa using h10)
    · rw [hm]; exact ho.mul (by obtain ⟨t, rfl⟩ := ho; exact ⟨2 * t + 1, by ring⟩)
    · exact absurd hm (by simpa using h6)
    · rw [hm]; exact ho.mul (by obtain ⟨t, rfl⟩ := ho; exact ⟨2 * t, by omega⟩)
  · have h3 := choose3_le (n := n) (k := k) (by omega) (by omega)
    have hsq := le_sq (by omega) hΩ
    have hn : n ≤ 8 := by
      by_contra hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hd := Nat.descFactorial_eq_factorial_mul_choose (m + 3) 3
      simp [Nat.descFactorial, Nat.factorial] at hd; nlinarith
    have hk8 : k ≤ 8 := by omega
    obtain ⟨p, q, hpq⟩ := List.length_eq_two.mp hΩ
    interval_cases n <;> interval_cases k <;> (try omega) <;>
      simp [Nat.choose, Nat.primeFactorsList_ofNat] at hpq ⊢ <;> decide
