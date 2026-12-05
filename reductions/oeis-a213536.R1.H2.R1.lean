import OMAReductions.R_oeis_a213536_R1

namespace OMA.R_oeis_a213536_R1_H2_R1

open OMA.S_oeis_a213536

private theorem recurrence {n : ℕ} (hn : 2 ≤ n) :
    a n = a (n - 1) + Nat.gcd (if n % 2 = 0 then n + 5 else n + 1) (a (n - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  rw [show j + 2 - 1 = j + 1 by omega, a]

private theorem difference_gcd {n : ℕ} (hn : 2 ≤ n) :
    d n = Nat.gcd (if n % 2 = 0 then n + 5 else n + 1) (a (n - 1)) := by
  unfold d
  rw [recurrence hn]
  omega

private theorem from_period {N T : ℕ} (hN : 2 ≤ N)
    (h : ∀ n, N ≤ n → d (n + T) = d n) :
    ∃ S : ℕ, ∀ n, N ≤ n → a (n + T) = a n + S := by
  have ha : Monotone a := monotone_nat_of_le_succ fun n => by
    cases n with
    | zero => decide
    | succ n =>
      rw [recurrence (show 2 ≤ n + 1 + 1 by omega), show n + 1 + 1 - 1 = n + 1 by omega]
      exact Nat.le_add_right _ _
  let S := a (N + T) - a N
  have h0 : a (N + T) = a N + S := by
    have he := ha (Nat.le_add_right N T)
    dsimp [S]
    omega
  refine ⟨S, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact h0
  | succ n hn ih =>
    have hA (m : ℕ) (hm : 2 ≤ m) : a m = a (m - 1) + d m := by
      have hl := ha (Nat.sub_le m 1)
      unfold d
      omega
    have hd := h (n + 1) (by omega)
    rw [hA (n + 1 + T) (by omega), hA (n + 1) (by omega), hd]
    rw [show n + 1 + T - 1 = n + T by omega, show n + 1 - 1 = n by omega, ih]
    omega

private theorem gcd_cross_prime {A B T S g p : ℕ} (hp : p.Prime)
    (hconst : ∀ k : ℕ, Nat.gcd (A + k * T) (B + k * S) = g)
    (hdiv : (p : ℤ) ∣ (T : ℤ) * B - (S : ℤ) * A) : p ∣ T := by
  by_contra hnot
  let inst : Fact p.Prime := ⟨hp⟩
  have hT : (T : ZMod p) ≠ 0 := fun h => hnot ((ZMod.natCast_eq_zero_iff T p).mp h)
  let k := (-(A : ZMod p) / (T : ZMod p)).val
  have hk : (k : ZMod p) = -(A : ZMod p) / (T : ZMod p) := ZMod.natCast_zmod_val _
  have hTA : (k : ZMod p) * (T : ZMod p) = -(A : ZMod p) := by
    rw [hk, div_mul_cancel₀ _ hT]
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiv
  push_cast at hc
  have hTB : ((B : ZMod p) + (k : ZMod p) * (S : ZMod p)) * (T : ZMod p) = 0 := by
    rw [add_mul, mul_right_comm (k : ZMod p) (S : ZMod p) (T : ZMod p), hTA]
    linear_combination hc
  have ha : p ∣ A + k * T := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hTA, add_neg_cancel]
  have hb : p ∣ B + k * S := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact (mul_eq_zero.mp hTB).resolve_right hT
  have hg : p ∣ g := hconst k ▸ Nat.dvd_gcd ha hb
  have h0 : p ∣ A := by
    have h := hg.trans (hconst 0 ▸ Nat.gcd_dvd_left (A + 0 * T) (B + 0 * S))
    simpa only [zero_mul, add_zero] using h
  have h1 : p ∣ A + T := by
    have h := hg.trans (hconst 1 ▸ Nat.gcd_dvd_left (A + 1 * T) (B + 1 * S))
    simpa only [one_mul] using h
  have hd := Nat.dvd_sub h1 h0
  rw [show A + T - A = T by omega] at hd
  exact hnot hd

private theorem period_prime_support {N T S : ℕ} (hN : 2 ≤ N) (he : Even T)
    (h : ∀ n, N ≤ n → a (n + T) = a n + S) :
    ∀ n, N + 1 ≤ n → ∀ p : ℕ, p.Prime →
      (p : ℤ) ∣ (T : ℤ) * a (n - 1) - (S : ℤ) * (if n % 2 = 0 then n + 5 else n + 1) → p ∣ T := by
  intro n hn p hp hd
  let A := if n % 2 = 0 then n + 5 else n + 1
  have shift (j : ℕ) (hj : N ≤ j) (k : ℕ) : a (j + k * T) = a j + k * S := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih, Nat.add_assoc]
  have same (k : ℕ) : Nat.gcd (A + k * T) (a (n - 1) + k * S) = d n := by
    have evenStep : (k * T) % 2 = 0 := by
      rw [Nat.mul_mod, Nat.even_iff.mp he, mul_zero, Nat.zero_mod]
    have parity : (n + k * T) % 2 = n % 2 := by rw [Nat.add_mod, evenStep, add_zero, Nat.mod_mod]
    have hEq : (if (n + k * T) % 2 = 0 then n + k * T + 5 else n + k * T + 1) = A + k * T := by
      unfold A
      rw [parity]
      split <;> omega
    have hPrev : n + k * T - 1 = n - 1 + k * T := by omega
    have hd' := difference_gcd (n := n + k * T) (by omega)
    rw [hEq, hPrev, shift (n - 1) (by omega)] at hd'
    rw [← hd']
    unfold d
    rw [hPrev, shift n (by omega), shift (n - 1) (by omega)]
    exact Nat.add_sub_add_right _ _ _
  exact gcd_cross_prime hp same hd

/-- Exclude an affine tail advancing by exactly twice its even shift. -/
def H1 : Prop := ∀ N T S : ℕ, 2 ≤ N → 0 < T → Even T → S = 2 * T →
  (∀ n, N ≤ n → a (n + T) = a n + S) →
  (∀ n, N + 1 ≤ n → ∀ p : ℕ, p.Prime →
    (p : ℤ) ∣ (T : ℤ) * a (n - 1) - (S : ℤ) * (if n % 2 = 0 then n + 5 else n + 1) → p ∣ T) → False

/-- Exclude all other affine tails with an even shift. -/
def H2 : Prop := ∀ N T S : ℕ, 2 ≤ N → 0 < T → Even T → S ≠ 2 * T →
  (∀ n, N ≤ n → a (n + T) = a n + S) →
  (∀ n, N + 1 ≤ n → ∀ p : ℕ, p.Prime →
    (p : ℤ) ∣ (T : ℤ) * a (n - 1) - (S : ℤ) * (if n % 2 = 0 then n + 5 else n + 1) → p ∣ T) → False

theorem main : H1 → H2 → OMA.R_oeis_a213536_R1.H2 := by
  rintro h1 h2 ⟨N, P, hP, hp⟩
  let M := max N 2
  have hM : 2 ≤ M := le_max_right _ _
  have hN : N ≤ M := le_max_left _ _
  have twice (n : ℕ) (hn : M ≤ n) : d (n + (P + P)) = d n := by
    rw [← Nat.add_assoc, hp (n + P) (by omega), hp n (by omega)]
  obtain ⟨S, hS⟩ := from_period hM twice
  have he : Even (P + P) := ⟨P, rfl⟩
  have hs := period_prime_support hM he hS
  by_cases h : S = 2 * (P + P)
  · exact h1 M (P + P) S hM (by omega) he h hS hs
  · exact h2 M (P + P) S hM (by omega) he h hS hs

end OMA.R_oeis_a213536_R1_H2_R1
