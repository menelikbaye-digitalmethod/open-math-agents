import OMAStatements.S_oeis_a333086
import Mathlib

open OMA.S_oeis_a333086
private abbrev rowN : ℕ := 5381684723742272612570
private abbrev coeff : ℕ := 8707748799751085288495
private abbrev modulus : ℕ := 1821895895860356790898731230
private lemma fl : ⌊(rowN : ℝ) * ((1 + Real.sqrt 5) / 2)⌋₊ = coeff := by
  apply (Nat.floor_eq_iff (by positivity)).2
  have h₁ : ((2 * (coeff : ℝ) - rowN) / rowN) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num [rowN, coeff])
  have h₂ : Real.sqrt 5 < ((2 * ((coeff : ℝ) + 1) - rowN) / rowN) := (Real.sqrt_lt' (by norm_num [rowN, coeff])).2 (by norm_num [rowN, coeff])
  constructor <;> norm_num [rowN, coeff] at * <;> linarith
private lemma ev (c : ℕ) : entry rowN c = Nat.fib (c+2)*coeff + (rowN-1)*Nat.fib (c+1) := by rw [entry, fl]
private lemma recE (n c : ℕ) : entry n (c+2) = entry n c + entry n (c+1) := by
  unfold entry
  rw [Nat.fib_add_two (n := c+2), Nat.fib_add_two (n := c+1)]
  ring
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, x, y => (1 < Nat.gcd x modulus) && scan k y (x+y)
private lemma scan_spec (c k : ℕ) (h : scan k (entry rowN c) (entry rowN (c+1)) = true) : ∀ i < k, 1 < (entry rowN (c+i)).gcd modulus := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [← recE] at h
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (c+1) h.2 i (by omega)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma base (i : ℕ) (hi : i < 720) : 1 < (entry rowN i).gcd modulus := by
  have hs : scan 720 (entry rowN 0) (entry rowN 1) = true := by rw [ev, ev]; decide +kernel
  simpa using scan_spec 0 720 hs i hi
private lemma shift (c j : ℕ) : entry rowN (c+j+1) = Nat.fib j * entry rowN c + Nat.fib (j+1) * entry rowN (c+1) := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp [recE]
  | more j h₀ h₁ =>
    rw [show c+(j+2)+1 = (c+j+1)+2 by omega, recE, h₀, show c+j+1+1 = c+(j+1)+1 by omega, h₁, Nat.fib_add_two (n := j+1), Nat.fib_add_two (n := j)]
    ring
private lemma per (d c : ℕ) (hd : d ∣ modulus) (hc : d ∣ entry rowN c) : d ∣ entry rowN (c+720) := by
  have hm : modulus ∣ Nat.fib 720 := by rw [Nat.fib_eq_fastFib]; decide +kernel
  change d ∣ entry rowN (c+719+1)
  rw [shift]
  exact dvd_add (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_left (hd.trans hm) _)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a333086.main) := by
  intro H
  have hp : IsPrimitive rowN := by
    intro c
    induction c with
    | zero => rw [ev, ev]; decide +kernel
    | succ c ih => rw [recE, Nat.coprime_add_self_right]; exact ih.symm
  apply H.2 rowN (by decide) hp
  apply (Set.finite_lt_nat 40).subset
  intro c hc
  change Nat.Prime (entry rowN c) at hc
  by_contra! hn
  have mono : Monotone (entry rowN) := by
    apply monotone_nat_of_le_succ
    intro j
    cases j with
    | zero => rw [ev, ev]; decide +kernel
    | succ j => rw [recE]; omega
  have big : modulus < entry rowN 40 := by rw [ev, Nat.fib_eq_fastFib]; decide +kernel
  let r := c % 720
  let d := (entry rowN r).gcd modulus
  have d1 : 1 < d := base r (Nat.mod_lt _ (by decide))
  have dm : d ∣ modulus := Nat.gcd_dvd_right _ _
  have allD (k : ℕ) : d ∣ entry rowN (r+720*k) := by
    induction k with
    | zero => simpa using Nat.gcd_dvd_left (entry rowN r) modulus
    | succ k ih => simpa [Nat.mul_succ, Nat.add_assoc] using per d _ dm ih
  have dd := allD (c/720)
  change d ∣ entry rowN (c%720+720*(c/720)) at dd
  rw [Nat.mod_add_div] at dd
  have dl := Nat.le_of_dvd (by decide : 0 < modulus) dm
  have db := big.trans_le (mono (by simpa using hn : 40 ≤ c))
  rcases hc.eq_one_or_self_of_dvd d dd with h | h <;> omega
