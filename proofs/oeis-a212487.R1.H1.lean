import OMAReductions.R_oeis_a212487_R1
import Mathlib

/-! Step H1 of reduction oeis-a212487.R1: for 0 < n <= 6 the witnesses k = 1, 17, 85, 47, 19, 71 make
(5^n + k) * 5^n - 1 and (5^n + k) * 5^n + 1 both prime.  Primality is kernel-checked trial division. -/

namespace OMA.A212487H1

def primeB (p : ℕ) : Bool :=
  let B := 2 ^ (Nat.log2 p / 2 + 1)
  2 ≤ p && p < B * B && (List.range B).all (fun d => d < 2 || p < d * d || p % d != 0)

theorem primeB_spec {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hB⟩, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hms hdvd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have hlt : m < 2 ^ (Nat.log2 p / 2 + 1) := by
    by_contra hc
    have := Nat.mul_le_mul (not_lt.mp hc) (not_lt.mp hc)
    omega
  rcases hall m hlt with (h1 | h1) | h1
  · omega
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)

set_option maxRecDepth 100000 in
theorem m1 : Nat.Prime ((5 ^ 1 + 1) * 5 ^ 1 - 1) :=
  primeB_spec (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p1 : Nat.Prime ((5 ^ 1 + 1) * 5 ^ 1 + 1) :=
  primeB_spec (by decide +kernel)

set_option maxRecDepth 100000 in
theorem m2 : Nat.Prime ((5 ^ 2 + 17) * 5 ^ 2 - 1) :=
  primeB_spec (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p2 : Nat.Prime ((5 ^ 2 + 17) * 5 ^ 2 + 1) :=
  primeB_spec (by decide +kernel)

set_option maxRecDepth 100000 in
theorem m3 : Nat.Prime ((5 ^ 3 + 85) * 5 ^ 3 - 1) :=
  primeB_spec (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p3 : Nat.Prime ((5 ^ 3 + 85) * 5 ^ 3 + 1) :=
  primeB_spec (by decide +kernel)

set_option maxRecDepth 100000 in
theorem m4 : Nat.Prime ((5 ^ 4 + 47) * 5 ^ 4 - 1) :=
  primeB_spec (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p4 : Nat.Prime ((5 ^ 4 + 47) * 5 ^ 4 + 1) :=
  primeB_spec (by decide +kernel)

set_option maxRecDepth 100000 in
theorem m5 : Nat.Prime ((5 ^ 5 + 19) * 5 ^ 5 - 1) :=
  primeB_spec (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p5 : Nat.Prime ((5 ^ 5 + 19) * 5 ^ 5 + 1) :=
  primeB_spec (by decide +kernel)

set_option maxRecDepth 100000 in
theorem m6 : Nat.Prime ((5 ^ 6 + 71) * 5 ^ 6 - 1) :=
  primeB_spec (by decide +kernel)

set_option maxRecDepth 100000 in
theorem p6 : Nat.Prime ((5 ^ 6 + 71) * 5 ^ 6 + 1) :=
  primeB_spec (by decide +kernel)

end OMA.A212487H1

open OMA.A212487H1 in
theorem OMA.solution : OMA.R_oeis_a212487_R1.H1 := by
  intro n hn
  interval_cases n
  · intro h; omega
  · intro _; exact ⟨1, by norm_num, m1, p1⟩
  · intro _; exact ⟨17, by norm_num, m2, p2⟩
  · intro _; exact ⟨85, by norm_num, m3, p3⟩
  · intro _; exact ⟨47, by norm_num, m4, p4⟩
  · intro _; exact ⟨19, by norm_num, m5, p5⟩
  · intro _; exact ⟨71, by norm_num, m6, p6⟩
