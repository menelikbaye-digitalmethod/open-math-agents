import OMAReductions.R_oeis_a248593_R1
import Mathlib

/-!
The conjectured range is verified for every input below 61, every input
with prime factors from {2, 3, 5}, and every power of a prime congruent to
1 or 4 modulo 5. For the smooth inputs at least 61, the witness is `60*n`.
For a power of a split prime `p`, the witness is `(p-1)*n`.
-/

namespace FibDivisibility

private theorem prime_dvd_fib_sub_one {p : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hmod : p % 5 = 1 ∨ p % 5 = 4) : p ∣ Nat.fib (p - 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt hp5) (Nat.le_of_dvd (by decide : 0 < 5) ((ZMod.natCast_eq_zero_iff 5 p).mp h))
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt (by omega : 2 < p))
      (Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hpSquare : IsSquare (p : ZMod 5) := by
    rw [← ZMod.natCast_mod p 5]
    rcases hmod with h | h
    · rw [h]
      exact ⟨1, by decide⟩
    · rw [h]
      exact ⟨2, by decide⟩
  have hs : IsSquare (5 : ZMod p) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p)
      (by decide) (by omega)).mp hpSquare
  obtain ⟨s, hs⟩ := hs
  have hs2 : s ^ 2 = (5 : ZMod p) := by simpa [pow_two] using hs.symm
  have hs0 : s ≠ 0 := by
    intro h
    exact h5 (by simpa [h] using hs2.symm)
  let α : ZMod p := (1 + s) / 2
  let β : ZMod p := (1 - s) / 2
  have ha : α ^ 2 = α + 1 := by
    dsimp [α]
    field_simp [h2]
    linear_combination hs2
  have hb : β ^ 2 = β + 1 := by
    dsimp [β]
    field_simp [h2]
    linear_combination hs2
  have hdiff : α - β = s := by
    dsimp [α, β]
    field_simp [h2]
    ring
  have ha0 : α ≠ 0 := by
    intro h
    simp [h] at ha
  have hb0 : β ≠ 0 := by
    intro h
    simp [h] at hb
  have formula (i : ℕ) : s * (Nat.fib i : ZMod p) = α ^ i - β ^ i := by
    induction i using Nat.twoStepInduction with
    | zero => simp
    | one => simpa using hdiff.symm
    | more i hi hsucc =>
      rw [Nat.fib_add_two, Nat.cast_add, mul_add, hi, hsucc,
        pow_succ α, pow_succ β, pow_add α i 2, pow_add β i 2, ha, hb]
      ring
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  apply (mul_eq_zero.mp ?_).resolve_left hs0
  rw [formula, ZMod.pow_card_sub_one_eq_one ha0, ZMod.pow_card_sub_one_eq_one hb0, sub_self]

theorem lift_fib_divisibility {p M k : ℕ} (hp : 1 < p) (hk : 0 < k) (hpM : p ∣ M)
    (hd : M ∣ Nat.fib k) : M * p ∣ Nat.fib (p * k) := by
  let d := Nat.fib (k - 1)
  have hkstep : Nat.fib (k + 1) = d + Nat.fib k := by
    have hf : Nat.fib (k - 1 + 2) = Nat.fib (k - 1) + Nat.fib (k - 1 + 1) := Nat.fib_add_two
    simpa [d, show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] using
      hf
  have first (j : ℕ) : Nat.fib ((j + 1) * k) =
      Nat.fib (j * k) * d + Nat.fib (j * k + 1) * Nat.fib k := by
    have he := Nat.fib_add (j * k) (k - 1)
    simpa [d, Nat.add_mul, show j * k + (k - 1) + 1 = j * k + k by omega,
      show k - 1 + 1 = k by omega] using he
  have second (j : ℕ) : Nat.fib ((j + 1) * k + 1) =
      Nat.fib (j * k) * Nat.fib k + Nat.fib (j * k + 1) * Nat.fib (k + 1) := by
    simpa [Nat.add_mul] using Nat.fib_add (j * k) k
  have hzero := Nat.modEq_zero_iff_dvd.mpr hd
  have hprev : Nat.fib (k + 1) ≡ d [MOD M] := by
    rw [hkstep]
    simpa using hzero.add_left d
  have nextEntry (j : ℕ) : Nat.fib (j * k + 1) ≡ d ^ j [MOD M] := by
    induction j with
    | zero => simp [Nat.ModEq]
    | succ j ih =>
      rw [second, pow_succ]
      simpa using ((hzero.mul_left (Nat.fib (j * k))).add (ih.mul hprev))
  have hbase : p ∣ Nat.fib k := hpM.trans hd
  have hscaled (j : ℕ) : Nat.fib (j * k + 1) * Nat.fib k ≡ d ^ j * Nat.fib k [MOD M * p] :=
    ((nextEntry j).mul_right' (Nat.fib k)).of_dvd (by
      exact Nat.mul_dvd_mul_left _ hbase)
  have mainEntry (j : ℕ) : Nat.fib ((j + 1) * k) ≡ (j + 1) * Nat.fib k * d ^ j [MOD M * p] := by
    induction j with
    | zero => simp [Nat.ModEq]
    | succ j ih =>
      rw [first (j + 1)]
      apply ((ih.mul_right d).add (hscaled (j + 1))).trans
      exact congrArg (fun x : ℕ => x % (M * p)) (by rw [pow_succ]; ring)
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
  have hfinal := mainEntry (p - 1)
  rw [hp1] at hfinal
  apply Nat.modEq_zero_iff_dvd.mp (hfinal.trans ?_)
  apply Nat.modEq_zero_iff_dvd.mpr
  have hprod : M * p ∣ p * Nat.fib k := by
    rw [mul_comm M p]
    exact Nat.mul_dvd_mul_left _ hd
  exact hprod.trans (dvd_mul_right _ _)

private theorem smooth_divides_fib_on_multiples {b r : ℕ} (hr : 0 < r)
    (hbase : b ∣ Nat.fib r) (n : ℕ) (hn : 0 < n)
    (hsmooth : ∀ q : ℕ, q.Prime → q ∣ n → q ∣ b) : b * n ∣ Nat.fib (r * n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simpa [h1] using hbase
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨s, hs⟩ := hqd
    have hq1 := hq.one_lt
    have hs0 : 0 < s := by
      by_contra! h
      simp [show s = 0 by omega] at hs
      omega
    have hsn : s < n := by
      rw [hs]
      simpa using Nat.mul_lt_mul_of_pos_right hq1 hs0
    have hm : b * s ∣ Nat.fib (r * s) := ih s hsn hs0 (fun p hp hpd =>
      hsmooth p hp (hpd.trans ⟨q, by rw [hs]; ring⟩))
    have hqm : q ∣ b * s := (hsmooth q hq ⟨s, hs⟩).trans (dvd_mul_right _ _)
    have hlift := lift_fib_divisibility hq1 (Nat.mul_pos hr hs0) hqm hm
    simpa [hs, mul_comm, mul_left_comm, mul_assoc] using hlift

private theorem pow_dvd_fib_at_prime_power_multiple {p k : ℕ}
    (hp : 1 < p) (hk : 0 < k) (hbase : p ∣ Nat.fib k) (e : ℕ) :
    p ^ (e + 1) ∣ Nat.fib (k * p ^ e) := by
  induction e with
  | zero => simpa using hbase
  | succ e ih =>
    have hpos : 0 < k * p ^ e := by positivity
    have hdiv : p ∣ p ^ (e + 1) := by
      simpa only [pow_one] using Nat.pow_dvd_pow p (show 1 ≤ e + 1 by omega)
    have hlift := lift_fib_divisibility hp hpos hdiv ih
    rw [show k * p ^ (e + 1) = p * (k * p ^ e) by rw [pow_succ]; ring]
    simpa only [pow_succ] using hlift

/-- A prime power satisfies the quadratic bound whenever its base divides
the Fibonacci number at index one less than the base. -/
theorem quadratic_witness_prime_power {p e : ℕ} (hp : 1 < p) (he : 0 < e)
    (hfib : p ∣ Nat.fib (p - 1)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ p ^ e * (p ^ e - 1) ∧ m + p ^ e ∣ Nat.fib m := by
  have hprev : 0 < p - 1 := by omega
  have hle : p ≤ p ^ e := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < p) he
  refine ⟨(p - 1) * p ^ e, by positivity, ?_, ?_⟩
  · rw [mul_comm (p - 1)]
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [show (p - 1) * p ^ e + p ^ e = p ^ (e + 1) by
      rw [pow_succ']; simpa [Nat.add_mul] using
        congrArg (fun a : ℕ => a * p ^ e) (Nat.sub_add_cancel hp.le)]
    exact pow_dvd_fib_at_prime_power_multiple hp hprev hfib e

/-- Exact witnesses for the indices below the fixed multiplier used below. -/
theorem quadratic_witness_small (n : ℕ) (hn : 0 < n) (hlt : n < 61)
    (hne : n ∉ ({1, 2, 3, 9} : Finset ℕ)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n * (n - 1) ∧ m + n ∣ Nat.fib m := by
  let w : List ℕ := [0, 0, 0, 0, 12, 16, 7, 27, 9, 0, 30, 28, 12, 8, 30, 14,
    18, 57, 19, 342, 18, 20, 24, 66, 12, 9, 27, 144, 60, 112, 35, 16, 24, 60,
    55, 20, 12, 40, 111, 24, 36, 88, 72, 80, 48, 10, 15, 72, 24, 224, 18, 50,
    54, 270, 72, 54, 33, 224, 18, 28, 12]
  have hcheck : ∀ i : Fin 61, 0 < i.val → i.val ∉ ({1, 2, 3, 9} : Finset ℕ) →
      let m := w[i.val]!
      0 < m ∧ m ≤ i.val * (i.val - 1) ∧ m + i.val ∣ Nat.fastFib m := by
    decide +kernel
  obtain ⟨hpos, hbound, hdvd⟩ := hcheck ⟨n, hlt⟩ hn hne
  refine ⟨w[n]!, hpos, hbound, ?_⟩
  simpa only [Nat.fastFib_eq] using hdvd

/-- The quadratic witness bound for every input whose prime factors all
belong to `{2, 3, 5}`, apart from the listed exceptions. -/
theorem quadratic_witness_235_smooth (n : ℕ) (hn : 0 < n)
    (hne : n ∉ ({1, 2, 3, 9} : Finset ℕ))
    (hsmooth : ∀ q : ℕ, q.Prime → q ∣ n → q ∣ 30) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n * (n - 1) ∧ m + n ∣ Nat.fib m := by
  by_cases hlt : n < 61
  · exact quadratic_witness_small n hn hlt hne
  have h30 : 30 ∣ Nat.fib 60 := by rw [Nat.fib_eq_fastFib]; decide +kernel
  have h61 : 61 ∣ Nat.fib 60 := by rw [Nat.fib_eq_fastFib]; decide +kernel
  have hp : Nat.Prime 61 := by decide
  have hcop : Nat.Coprime 61 n := hp.coprime_iff_not_dvd.mpr
    (fun h => (by decide : ¬ 61 ∣ 30) (hsmooth 61 hp h))
  have ha := smooth_divides_fib_on_multiples (r := 60) (by decide) h30 n hn hsmooth
  have hnd : n ∣ Nat.fib (60 * n) := (dvd_mul_left n 30).trans ha
  have hpd : 61 ∣ Nat.fib (60 * n) := h61.trans (Nat.fib_dvd _ _ (dvd_mul_right 60 n))
  refine ⟨60 * n, by positivity, ?_, ?_⟩
  · rw [mul_comm 60]
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [show 60 * n + n = 61 * n by omega]
    exact hcop.mul_dvd_of_dvd_of_dvd hpd hnd

/-- The conjectured bound holds for every positive power of a prime congruent
to either 1 or 4 modulo 5. -/
theorem quadratic_witness_split_prime_power {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hmod : p % 5 = 1 ∨ p % 5 = 4) :
    ∃ m : ℕ, 0 < m ∧ m ≤ p ^ e * (p ^ e - 1) ∧ m + p ^ e ∣ Nat.fib m := by
  have hp5 : 5 < p := by
    by_contra! h
    have h4 : p = 4 := by have := hp.two_le; omega
    subst p
    exact (by decide : ¬ Nat.Prime 4) hp
  exact quadratic_witness_prime_power hp.one_lt he
    (prime_dvd_fib_sub_one hp hp5 hmod)

end FibDivisibility

namespace OMA.R_oeis_a248593_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 0 < n → n ∉ ({1, 2, 3, 9} : Finset ℕ) →
    (n < 61 ∨ (∀ q : ℕ, q.Prime → q ∣ n → q ∣ 30) ∨
      ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n = p ^ e ∧ (p % 5 = 1 ∨ p % 5 = 4)) →
    ∃ m : ℕ, 0 < m ∧ m ≤ n * (n - 1) ∧ m + n ∣ Nat.fib m

def H2 : Prop := ∀ n : ℕ, 0 < n → n ∉ ({1, 2, 3, 9} : Finset ℕ) → 61 ≤ n →
    ¬ (∀ q : ℕ, q.Prime → q ∣ n → q ∣ 30) →
    ¬ (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n = p ^ e ∧ (p % 5 = 1 ∨ p % 5 = 4)) →
    ∃ m : ℕ, 0 < m ∧ m ≤ n * (n - 1) ∧ m + n ∣ Nat.fib m

theorem covered_cases : H1 := by
  intro n hn hne hs
  rcases hs with hsmall | hsmooth | ⟨p, e, hp, he, rfl, hmod⟩
  · exact FibDivisibility.quadratic_witness_small n hn hsmall hne
  · exact FibDivisibility.quadratic_witness_235_smooth n hn hne hsmooth
  · exact FibDivisibility.quadratic_witness_split_prime_power hp he hmod

theorem main : H1 → H2 → OMA.R_oeis_a248593_R1.H2 := by
  intro h₁ h₂ n hn hne
  by_cases hc : n < 61 ∨ (∀ q : ℕ, q.Prime → q ∣ n → q ∣ 30) ∨
      ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n = p ^ e ∧ (p % 5 = 1 ∨ p % 5 = 4)
  · exact h₁ n hn hne hc
  · exact h₂ n hn hne (Nat.le_of_not_gt (fun hl => hc (Or.inl hl)))
      (fun hs => hc (Or.inr (Or.inl hs))) (fun hp => hc (Or.inr (Or.inr hp)))

end OMA.R_oeis_a248593_R1_H2_R1
