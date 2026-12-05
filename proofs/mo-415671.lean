import OMAStatements.S_mo_415671
import Mathlib

open OMA.S_mo_415671

theorem OMA.cop6_415671 (x : ℕ) (h1 : 1 ≤ x) (h9 : x ≤ 9) (h : Nat.Coprime 6 x) :
    x = 1 ∨ x = 5 ∨ x = 7 := by
  interval_cases x <;> first | omega | (exfalso; revert h; decide)

theorem OMA.not36_415671 : ¬ Matchable 36 := by
  rintro ⟨f, hb, hc⟩
  have hcard : (36 : ℕ).divisors.card = 9 := by decide +kernel
  have m6 : (6 : ℕ) ∈ (36 : ℕ).divisors := by decide +kernel
  have m12 : (12 : ℕ) ∈ (36 : ℕ).divisors := by decide +kernel
  have m18 : (18 : ℕ) ∈ (36 : ℕ).divisors := by decide +kernel
  have m36 : (36 : ℕ) ∈ (36 : ℕ).divisors := by decide +kernel
  have r : ∀ d, d ∈ (36 : ℕ).divisors → 1 ≤ f d ∧ f d ≤ 9 := by
    intro d hd
    have h1 := hb.mapsTo (Finset.mem_coe.2 hd)
    rw [hcard] at h1
    simpa using h1
  have i : ∀ x y, x ∈ (36 : ℕ).divisors → y ∈ (36 : ℕ).divisors → f x = f y → x = y :=
    fun x y hx hy h => hb.injOn (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) h
  have k6 := OMA.cop6_415671 (f 6) (r 6 m6).1 (r 6 m6).2 (hc 6 m6)
  have k12 := OMA.cop6_415671 (f 12) (r 12 m12).1 (r 12 m12).2
    (Nat.Coprime.coprime_dvd_left (by norm_num) (hc 12 m12))
  have k18 := OMA.cop6_415671 (f 18) (r 18 m18).1 (r 18 m18).2
    (Nat.Coprime.coprime_dvd_left (by norm_num) (hc 18 m18))
  have k36 := OMA.cop6_415671 (f 36) (r 36 m36).1 (r 36 m36).2
    (Nat.Coprime.coprime_dvd_left (by norm_num) (hc 36 m36))
  have n1 : f 6 ≠ f 12 := fun h => by have := i 6 12 m6 m12 h; omega
  have n2 : f 6 ≠ f 18 := fun h => by have := i 6 18 m6 m18 h; omega
  have n3 : f 6 ≠ f 36 := fun h => by have := i 6 36 m6 m36 h; omega
  have n4 : f 12 ≠ f 18 := fun h => by have := i 12 18 m12 m18 h; omega
  have n5 : f 12 ≠ f 36 := fun h => by have := i 12 36 m12 m36 h; omega
  have n6 : f 18 ≠ f 36 := fun h => by have := i 18 36 m18 m36 h; omega
  omega

def OMA.g54 (d : ℕ) : ℕ :=
  if d = 1 then 6 else if d = 2 then 3 else if d = 3 then 2 else if d = 6 then 1
  else if d = 9 then 4 else if d = 18 then 5 else if d = 27 then 8 else 7

theorem OMA.yes54_415671 : Matchable 54 := by
  have hcard : (54 : ℕ).divisors.card = 8 := by decide +kernel
  have h1 : ∀ d ∈ (54 : ℕ).divisors, OMA.g54 d ∈ Finset.Icc 1 8 := by decide +kernel
  have h2 : ∀ x ∈ (54 : ℕ).divisors, ∀ y ∈ (54 : ℕ).divisors,
      OMA.g54 x = OMA.g54 y → x = y := by decide +kernel
  have h3 : ∀ y ∈ Finset.Icc 1 8, ∃ d ∈ (54 : ℕ).divisors, OMA.g54 d = y := by decide +kernel
  have h4 : ∀ d ∈ (54 : ℕ).divisors, Nat.Coprime d (OMA.g54 d) := by decide +kernel
  refine ⟨OMA.g54, ⟨?_, ?_, ?_⟩, h4⟩
  · intro d hd
    rw [hcard]
    exact Finset.mem_coe.2 (h1 d (Finset.mem_coe.1 hd))
  · intro x hx y hy h
    exact h2 x (Finset.mem_coe.1 hx) y (Finset.mem_coe.1 hy) h
  · intro y hy
    rw [hcard] at hy
    obtain ⟨d, hd, e⟩ := h3 y (Finset.mem_coe.1 hy)
    exact ⟨d, Finset.mem_coe.2 hd, e⟩

theorem OMA.solution : type_of% @OMA.S_mo_415671.main :=
  ⟨OMA.not36_415671, OMA.yes54_415671⟩
