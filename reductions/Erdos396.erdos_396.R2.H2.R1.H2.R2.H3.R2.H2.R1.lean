import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2

/-! Square-root smoothness forces the first higher digit to carry when
(n < p^2) and (p > 2k). In the band (p^2 le n < p^3), the only
higher digits are the two given by Euclidean division. This leaves a
low-prime sieve followed by a finite two-digit test on its survivors. -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1

open Finset

private theorem first_digit_carries {n p i : ℕ} (hp : 0 < p) (hi : 2 * i < p)
    (hin : i ≤ n) (hd : p ∣ n - i) (hn : n < p ^ 2) (hs : p ^ 2 ≤ 2 * n) :
    p ≤ 2 * ((n / p) % p) := by
  have hi' : i < p := by omega
  have hrem : n % p = i := by
    calc
      n % p = (n - i + i) % p := by rw [Nat.sub_add_cancel hin]
      _ = i := by
        rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hd, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt hi']
  have hq : n / p < p :=
    (Nat.div_lt_iff_lt_mul hp).mpr (by simpa only [pow_two] using hn)
  rw [Nat.mod_eq_of_lt hq]
  by_contra! h
  have hmul := Nat.mul_le_mul_left p (show 2 * (n / p) + 1 ≤ p by omega)
  rw [← pow_two] at hmul
  have hdecomp : i + p * (n / p) = n := by
    simpa only [hrem] using Nat.mod_add_div n p
  nlinarith only [hmul.trans hs, hdecomp, hi]

private theorem two_digits_suffice {n p : ℕ} (hp : 0 < p) (hn : n < p ^ 3)
    (h : p ≤ 2 * ((n / p) % p) ∨ p ≤ 2 * (n / p / p)) :
    ∃ r : ℕ, p ≤ 2 * ((n / p ^ r) % p) := by
  rcases h with h | h
  · exact ⟨1, by simpa only [pow_one] using h⟩
  · have hq : n / p / p < p := by
      rw [Nat.div_div_eq_div_mul]
      exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < p * p)).mpr
        (by simpa only [pow_three, Nat.mul_assoc] using hn)
    exact ⟨2, by simpa only [pow_two, ← Nat.div_div_eq_div_mul, Nat.mod_eq_of_lt hq] using h⟩

/-- A positive fraction of the smooth windows pass all cube-root-range tests. -/
def H1 : Prop := ∀ k : ℕ, ∃ L B₀ : ℕ, 0 < L ∧ ∀ B ≥ B₀, 2 ≤ B → k < B →
    ∀ M : ℕ, k+1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ H : ℕ, ∀ m ≥ H,
      let smooth (t : ℕ) := ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1)
      let low (t : ℕ) := ∀ p : ℕ, p.Prime → B < p → p^3 ≤ M*(t+1)-1 → ∀ i ≤ k,
        p ∣ M*(t+1)-1-i → ∃ r : ℕ, p ≤ 2*(((M*(t+1)-1)/p^r)%p)
      ∃ J : Finset ℕ, J ⊆ range (4^m) ∧ (∀ t ∈ J, smooth t) ∧ (∀ t ∈ J, low t) ∧
        ∀ A : Finset ℕ, A ⊆ range (4^m) → (∀ t ∈ A, smooth t) → A.card ≤ L*J.card

/-- A positive fraction of the low-prime survivors pass the middle-band two-digit tests. -/
def H2 : Prop := ∀ k : ℕ, ∃ L B₀ : ℕ, 0 < L ∧ ∀ B ≥ B₀, 2 ≤ B → k < B →
    ∀ M : ℕ, k+1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ C : ℕ, 2 ≤ C → ∃ H : ℕ, ∀ m ≥ H,
      let smooth (t : ℕ) := ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1)
      let low (t : ℕ) := ∀ p : ℕ, p.Prime → B < p → p^3 ≤ M*(t+1)-1 → ∀ i ≤ k,
        p ∣ M*(t+1)-1-i → ∃ r : ℕ, p ≤ 2*(((M*(t+1)-1)/p^r)%p)
      ∃ I : Finset ℕ, I ⊆ range (4^m) ∧ (∀ t ∈ I, smooth t) ∧ (∀ t ∈ I, low t) ∧
        (∀ t ∈ I, let n := M*(t+1)-1
          ∀ p : ℕ, p.Prime → B < p → p < 2^(m-m/C) → p^2 ≤ n → n < p^3 →
            ∀ i ≤ k, p ∣ n-i → p ≤ 2*((n/p)%p) ∨ p ≤ 2*(n/p/p)) ∧
        ∀ A : Finset ℕ, A ⊆ range (4^m) → (∀ t ∈ A, smooth t) →
          (∀ t ∈ A, low t) → A.card ≤ L*I.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2.H2 := by
  intro lowFraction middleFraction k
  obtain ⟨L₁, B₁, hL₁, h₁⟩ := lowFraction k
  obtain ⟨L₂, B₂, hL₂, h₂⟩ := middleFraction k
  refine ⟨L₁ * L₂, max (2*k) (max B₁ B₂), Nat.mul_pos hL₁ hL₂, ?_⟩
  intro B hB₀ hB hk M hM hMprime C hC
  obtain ⟨H₁, hJ⟩ := h₁ B (by omega) hB hk M hM hMprime
  obtain ⟨H₂, hI⟩ := h₂ B (by omega) hB hk M hM hMprime C hC
  refine ⟨max H₁ H₂, fun m hm => ?_⟩
  obtain ⟨J, hJrange, hJsmooth, hJlow, hAJ⟩ := hJ m (by omega)
  obtain ⟨I, hIrange, hIsmooth, hIlow, hImiddle, hJI⟩ := hI m (by omega)
  refine ⟨I, hIrange, hIsmooth, ?_, ?_⟩
  · intro t ht p hp hpB hpCut i hi hd
    let n := M * (t + 1) - 1
    change p ∣ n - i at hd
    by_cases hcubed : p ^ 3 ≤ n
    · exact hIlow t ht p hp hpB hcubed i hi hd
    by_cases hsquared : p ^ 2 ≤ n
    · exact two_digits_suffice hp.pos (by omega)
        (hImiddle t ht p hp hpB hpCut hsquared (by omega) i hi hd)
    have hge : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    have hiN : i ≤ n := by dsimp [n]; omega
    have hi2 : 2 * i < p := by omega
    have hOne := first_digit_carries hp.pos hi2 hiN hd (lt_of_not_ge hsquared)
      (hIsmooth t ht p hp hpB i hi hd)
    exact ⟨1, by simpa only [pow_one] using hOne⟩
  · intro A hArange hAsmooth
    calc
      A.card ≤ L₁ * J.card := hAJ A hArange hAsmooth
      _ ≤ L₁ * (L₂ * I.card) := Nat.mul_le_mul_left _ (hJI J hJrange hJsmooth hJlow)
      _ = (L₁ * L₂) * I.card := (Nat.mul_assoc _ _ _).symm

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1
