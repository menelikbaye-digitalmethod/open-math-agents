import OMAReductions.R_oeis_a304943_R1
import Mathlib

/-! Step H1 of reduction oeis-a304943.R1: for 1 < n <= 300 some positive tribonacci number t < n has n - t odd and
squarefree.  A table of indices k (n = 2..300) is checked in the kernel; squarefreeness of m <= 300 is checked by
m % (d * d) != 0 for 2 <= d < 18, which suffices since a prime p with p * p | m has p * p <= 300. -/

namespace OMA.A304943H1

open OMA.S_oeis_a304943

def sqf (m : ℕ) : Bool := (List.range 18).all (fun d => d < 2 || m % (d * d) != 0)

theorem sqf_spec {m : ℕ} (hm0 : 0 < m) (hm : m ≤ 300) (h : sqf m = true) : Squarefree m := by
  simp only [sqf, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hdvd
  have h2 := hx.two_le
  have hle : x * x ≤ m := Nat.le_of_dvd hm0 hdvd
  have hlt : x < 18 := by
    by_contra hc
    have := Nat.mul_le_mul (not_lt.mp hc) (not_lt.mp hc)
    omega
  rcases h x hlt with h1 | h1
  · omega
  · first | exact h1 (Nat.mod_eq_zero_of_dvd hdvd) | exact h1 hdvd

def good (n k : ℕ) : Bool :=
  0 < trib k && trib k < n && (n - trib k) % 2 == 1 && sqf (n - trib k)

def Goal (n : ℕ) : Prop := ∃ k : ℕ, 0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k)

theorem good_spec {n k : ℕ} (hn : n ≤ 300) (h : good n k = true) : Goal n := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨k, h1, h2, ?_, sqf_spec (by omega) (by omega) h4⟩
  first | exact Nat.odd_iff.mpr h3 | exact h3 | exact Nat.odd_iff.mpr (by omega)

def ok : ℕ → List ℕ → Bool
  | _, [] => true
  | n, k :: t => good n k && ok (n + 1) t

theorem ok_spec : ∀ (l : List ℕ) (n : ℕ), ok n l = true → ∀ m, n ≤ m → m < n + l.length → m ≤ 300 → Goal m
  | [], n, _, m, h1, h2, _ => by simp at h2; omega
  | k :: t, n, h, m, h1, h2, h3 => by
    simp only [ok, Bool.and_eq_true] at h
    obtain ⟨he, ht⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact good_spec h3 he
    · exact ok_spec t (n + 1) ht m hlt (by simp at h2; omega) h3

def t0 : List ℕ := [2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 6, 8, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 7, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 6, 5, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 7, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 6, 8, 2, 4, 7, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 6, 8, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 6, 5, 2]

set_option maxRecDepth 100000 in
theorem t0_ok : ok 2 t0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem t0_len : t0.length = 299 := by decide +kernel

end OMA.A304943H1

open OMA.A304943H1 in
theorem OMA.solution : OMA.R_oeis_a304943_R1.H1 := by
  intro n hn h1
  exact ok_spec t0 2 t0_ok n (by omega) (by rw [t0_len]; omega) hn
