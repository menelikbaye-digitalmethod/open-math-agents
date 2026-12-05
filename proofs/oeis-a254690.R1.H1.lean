import OMAReductions.R_oeis_a254690_R1
import Mathlib

/-! Step H1 of reduction oeis-a254690.R1: for 7 <= n <= 300 there are primes p1 < p2 with p1 + p2 = 2n and a
sexy prime pair (r, r + 6) with r < p2 - p1 < r + 6.  A table of (p1, r) per n (p2 = 2n - p1) is checked in the
kernel; primality is trial division by every d < B with d * d <= p, where B = 2^(log2 p / 2 + 1). -/

namespace OMA.A254690H1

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

def good (n p r : ℕ) : Bool :=
  decide (p < 2 * n - p) && decide (p ≤ 2 * n) && primeB p && primeB (2 * n - p) && primeB r &&
    primeB (r + 6) && decide (r < (2 * n - p) - p) && decide ((2 * n - p) - p < r + 6)

def ok : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (p, r) :: t => good n p r && ok (n + 1) t

def Goal (n : ℕ) : Prop :=
  ∃ p₁ p₂ r : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧
    r.Prime ∧ (r + 6).Prime ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6

theorem good_spec {n p r : ℕ} (h : good n p r = true) : Goal n := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, hp⟩, hq⟩, hr⟩, hr6⟩, h3⟩, h4⟩ := h
  exact ⟨p, 2 * n - p, r, primeB_spec hp, primeB_spec hq, h1, by omega, primeB_spec hr, primeB_spec hr6, h3, h4⟩

theorem ok_spec : ∀ (l : List (ℕ × ℕ)) (n : ℕ), ok n l = true → ∀ m, n ≤ m → m < n + l.length → Goal m
  | [], n, _, m, h1, h2 => by simp at h2; omega
  | (p, r) :: t, n, h, m, h1, h2 => by
    simp only [ok, Bool.and_eq_true] at h
    obtain ⟨he, ht⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact good_spec he
    · exact ok_spec t (n + 1) ht m hlt (by simp at h2; omega)

def t0 : List (ℕ × ℕ) := [(3, 5), (3, 5), (5, 5), (3, 11), (3, 11), (5, 11), (3, 17), (5, 13), (7, 11), (3, 23), (3, 23), (5, 23), (7, 23), (3, 31), (5, 31), (3, 37), (3, 37), (5, 37), (3, 41), (5, 37), (7, 37), (3, 47), (5, 47), (7, 41), (3, 53), (3, 53), (5, 53), (7, 53), (3, 61), (5, 61), (3, 67), (3, 67), (5, 67), (7, 61), (3, 73), (5, 73), (7, 67), (5, 73), (7, 73), (3, 83), (5, 83), (13, 67), (31, 31), (11, 73), (13, 73), (3, 97), (3, 97), (5, 97), (3, 101), (3, 101), (5, 101), (3, 107), (5, 103), (7, 101), (19, 83), (11, 97), (13, 97), (31, 61), (23, 83), (23, 83), (31, 67), (29, 73), (31, 73), (3, 131), (3, 131), (5, 131), (7, 131), (41, 61), (19, 107), (43, 61), (23, 103), (29, 97), (61, 31), (3, 151), (5, 151), (61, 37), (3, 157), (5, 157), (7, 151), (5, 157), (7, 157), (3, 167), (5, 167), (13, 151), (3, 173), (3, 173), (5, 173), (7, 173), (11, 167), (11, 167), (13, 167), (17, 157), (19, 157), (3, 191), (3, 191), (5, 191), (7, 191), (17, 173), (17, 173), (19, 173), (23, 167), (19, 173), (67, 83), (23, 173), (23, 173), (13, 193), (29, 167), (17, 191), (3, 223), (3, 223), (5, 223), (3, 227), (5, 223), (7, 223), (3, 233), (3, 233), (5, 233), (7, 233), (11, 223), (11, 227), (13, 223), (29, 193), (17, 223), (3, 251), (5, 251), (13, 233), (3, 257), (5, 257), (7, 251), (3, 263), (3, 263), (5, 263), (7, 263), (3, 271), (5, 271), (3, 277), (3, 277), (5, 277), (7, 271), (29, 233), (11, 271), (19, 257), (17, 263), (17, 263), (19, 263), (11, 277), (13, 277), (37, 233), (17, 271), (19, 271)]

set_option maxRecDepth 100000 in
theorem t0_ok : ok 7 t0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem t0_len : t0.length = 150 := by decide +kernel

def t1 : List (ℕ × ℕ) := [(3, 307), (3, 307), (5, 307), (3, 311), (5, 307), (7, 307), (97, 131), (47, 233), (37, 251), (139, 53), (41, 251), (29, 277), (31, 271), (3, 331), (5, 331), (31, 277), (89, 167), (17, 311), (19, 307), (59, 233), (23, 307), (3, 347), (5, 347), (13, 331), (3, 353), (5, 353), (7, 347), (97, 173), (11, 347), (19, 331), (61, 251), (3, 367), (5, 367), (13, 353), (3, 373), (5, 373), (7, 367), (5, 373), (7, 373), (3, 383), (5, 383), (13, 367), (31, 331), (11, 373), (13, 373), (73, 257), (17, 367), (11, 383), (13, 383), (29, 353), (13, 383), (19, 373), (17, 383), (23, 373), (43, 331), (23, 373), (29, 367), (97, 233), (29, 367), (23, 383), (61, 307), (89, 257), (41, 353), (31, 373), (3, 433), (5, 433), (37, 367), (5, 433), (7, 433), (3, 443), (5, 443), (73, 307), (37, 383), (11, 433), (13, 433), (3, 457), (3, 457), (5, 457), (3, 461), (5, 457), (7, 457), (19, 433), (17, 443), (17, 443), (19, 443), (23, 433), (19, 443), (67, 353), (23, 443), (13, 461), (61, 367), (17, 457), (19, 457), (61, 373), (59, 383), (73, 353), (67, 367), (227, 53), (23, 461), (3, 503), (5, 503), (29, 457), (181, 151), (29, 457), (31, 457), (211, 97), (107, 307), (41, 443), (43, 443), (89, 353), (13, 503), (37, 457), (17, 503), (17, 503), (19, 503), (41, 457), (43, 457), (241, 61), (3, 541), (5, 541), (181, 191), (47, 457), (101, 353), (61, 433), (59, 443), (97, 367), (3, 557), (5, 557), (13, 541), (3, 563), (3, 563), (5, 563), (7, 563), (3, 571), (5, 571), (13, 557), (107, 367), (11, 563), (13, 563), (23, 541), (17, 557), (3, 587), (5, 587), (13, 571)]

set_option maxRecDepth 100000 in
theorem t1_ok : ok 157 t1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem t1_len : t1.length = 144 := by decide +kernel

theorem covers : ∀ m, 7 ≤ m → m ≤ 300 → Goal m := by
  intro m h1 h2
  by_cases h0 : m < 157
  · exact ok_spec t0 7 t0_ok m (by omega) (by rw [t0_len]; omega)
  by_cases h1 : m < 301
  · exact ok_spec t1 157 t1_ok m (by omega) (by rw [t1_len]; omega)
  omega

end OMA.A254690H1

open OMA.A254690H1 in
theorem OMA.solution : OMA.R_oeis_a254690_R1.H1 := by
  intro n hn h7
  exact covers n h7 hn
