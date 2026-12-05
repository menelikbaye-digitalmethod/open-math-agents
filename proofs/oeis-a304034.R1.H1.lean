import OMAReductions.R_oeis_a304034_R1
import Mathlib

/-! Step H1 of reduction oeis-a304034.R1: for 11 < n <= 300 there are p prime and k, m > 0 with
s = 2^k + (1 + n % 2) * 3^m squarefree and n = p + s.  A table of (k, m) for n = 12..300 is checked in the kernel;
primality is trial division, squarefreeness is checked against d * d for 2 <= d < 15 (s < 225). -/

namespace OMA.A304034H1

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

def sqf (s : ℕ) : Bool :=
  0 < s && s < 225 && (List.range 15).all (fun d => d < 2 || s % (d * d) != 0)

theorem sqf_spec {s : ℕ} (h : sqf s = true) : Squarefree s := by
  simp only [sqf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h0, hb⟩, hall⟩ := h
  intro d hd
  rw [Nat.isUnit_iff]
  obtain ⟨c, hc⟩ := hd
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp only [Nat.mul_zero] at hc; omega
    · exact h
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp only [Nat.zero_mul] at hc; omega
    · exact h
  by_contra hne
  have hd2 : 2 ≤ d := by omega
  have hdd : d * d ≤ s := by rw [hc]; exact Nat.le_mul_of_pos_right _ hc0
  have hd15 : d < 15 := by
    by_contra hc'
    have := Nat.mul_le_mul (not_lt.mp hc') (not_lt.mp hc')
    omega
  rcases hall d hd15 with h1 | h1
  · omega
  · exact h1 (by rw [hc]; exact Nat.mul_mod_right _ _)

def good (n k m : ℕ) : Bool :=
  0 < k && 0 < m && 2 ^ k + (1 + n % 2) * 3 ^ m < n && sqf (2 ^ k + (1 + n % 2) * 3 ^ m) &&
    primeB (n - (2 ^ k + (1 + n % 2) * 3 ^ m))

def ok : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (k, m) :: t => good n k m && ok (n + 1) t

def Goal (n : ℕ) : Prop := ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
  Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m

theorem good_spec {n k m : ℕ} (h : good n k m = true) : Goal n := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hk, hm⟩, hs⟩, hq⟩, hp⟩ := h
  refine ⟨_, k, m, primeB_spec hp, hk, hm, sqf_spec hq, ?_⟩
  generalize 2 ^ k = a at hs ⊢
  generalize (1 + n % 2) * 3 ^ m = b at hs ⊢
  omega

theorem ok_spec : ∀ (l : List (ℕ × ℕ)) (n : ℕ), ok n l = true → ∀ m, n ≤ m → m < n + l.length → Goal m
  | [], n, _, m, h1, h2 => by simp at h2; omega
  | (k, j) :: t, n, h, m, h1, h2 => by
    simp only [ok, Bool.and_eq_true] at h
    obtain ⟨he, ht⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact good_spec he
    · exact ok_spec t (n + 1) ht m hlt (by simp at h2; omega)

def t0 : List (ℕ × ℕ) := [(1, 1), (2, 1), (1, 2), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (2, 1), (1, 1), (2, 1), (1, 2), (3, 1), (1, 3), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (2, 1), (2, 1), (1, 2), (2, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (2, 1), (1, 2), (3, 1), (2, 2), (2, 1), (1, 1), (2, 2), (1, 3), (2, 3), (2, 3), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (2, 1), (2, 1), (1, 2), (2, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 2), (2, 1), (1, 1), (3, 1), (1, 4), (2, 3), (1, 1), (2, 1), (1, 2), (3, 3), (2, 2), (2, 1), (1, 1), (2, 2), (1, 3), (3, 1), (2, 3), (2, 1), (1, 2), (2, 2), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 2), (3, 1), (2, 2), (2, 1), (1, 2), (2, 2), (1, 3), (3, 1), (2, 3), (2, 2), (1, 3), (2, 2), (1, 1), (3, 2), (2, 1), (2, 2), (1, 1), (2, 1), (1, 2), (3, 2), (2, 2), (2, 1), (1, 1), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (1, 2), (2, 1), (1, 2), (3, 1), (2, 2), (2, 2), (1, 1), (2, 3), (1, 1), (3, 2), (2, 1), (2, 1), (1, 2), (2, 1), (1, 1), (3, 1), (2, 1), (2, 3), (1, 3), (2, 1), (1, 1), (2, 4), (2, 1), (2, 2), (1, 1), (2, 1), (1, 2), (3, 2), (2, 2), (2, 1), (1, 1), (2, 2), (1, 3), (3, 1), (2, 3), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (2, 1), (2, 1), (1, 2), (2, 1), (1, 2), (3, 1), (2, 2), (2, 2), (1, 1), (2, 3), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 2), (2, 1), (1, 2), (3, 1), (2, 2), (2, 2), (1, 4), (2, 2), (1, 1), (3, 2), (2, 1), (2, 2), (1, 3), (2, 1), (1, 2), (3, 2), (2, 2), (2, 3), (1, 3), (2, 4), (1, 1), (3, 3), (2, 1), (2, 3), (1, 1), (2, 1), (1, 1), (3, 3), (2, 1), (2, 1), (1, 1), (2, 1), (1, 2), (3, 1), (2, 2), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (2, 1), (2, 1), (1, 2), (2, 1), (1, 2), (3, 1), (2, 2), (2, 2), (1, 1), (2, 3), (1, 3), (3, 2), (2, 3), (2, 1), (1, 1), (2, 2), (1, 4), (3, 1), (2, 4), (2, 1), (1, 1), (2, 3), (1, 3), (3, 1), (2, 3), (2, 1), (1, 1), (2, 4), (1, 1), (3, 1), (2, 1), (2, 1), (1, 2), (2, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 2), (2, 1), (1, 2), (3, 1), (2, 2), (2, 3), (1, 1), (2, 2), (1, 3)]

set_option maxRecDepth 100000 in
theorem t0_ok : ok 12 t0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem t0_len : t0.length = 289 := by decide +kernel

theorem covers : ∀ m, 12 ≤ m → m ≤ 300 → Goal m := by
  intro m h1 h2
  exact ok_spec t0 12 t0_ok m h1 (by rw [t0_len]; omega)

end OMA.A304034H1

open OMA.A304034H1 in
theorem OMA.solution : OMA.R_oeis_a304034_R1.H1 := by
  intro n h1 h2
  exact covers n (by omega) h1
