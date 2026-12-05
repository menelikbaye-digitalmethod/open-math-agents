import FormalConjectures.OEIS.«229969»
import Mathlib

/-!
The two tails use different fixed first summands. For n ≡ 3 mod 5 and
x = 3, the twin midpoint is 6yz ≡ −y² mod 5, so the twin conditions
force 5 ∣ y and 5 ∣ z once both twins exceed 5. Choosing x = 6 in
that residue class avoids this restriction. All n from 5 through 318
are handled by a finite table whose entries are checked in Lean.
-/

namespace OMA.R_OeisA229969_conjecture_4_R2

private lemma prime_of_trial (p : ℕ) (h : (Nat.ble 2 p &&
    (List.range' 2 p.sqrt).all (fun d => p % d != 0)) = true) : p.Prime := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, hdiv⟩ := h
  by_contra hn
  have hmin : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hle : p.minFac ≤ p.sqrt := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hn)
  have hmem : p.minFac ∈ List.range' 2 p.sqrt :=
    List.mem_range'_1.mpr ⟨hmin.two_le, by omega⟩
  have havoid := List.all_eq_true.mp hdiv _ hmem
  simp [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)] at havoid

set_option maxRecDepth 64000 in
set_option maxHeartbeats 15000000 in
private lemma checked_prefix (n : ℕ) (hn : 4 < n) (bound : n ≤ 318) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (x = 3 ∨ x = 6) ∧
      (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime := by
  let table : Array (ℕ × ℕ) := #[
    (3, 1), (3, 1), (3, 1), (6, 1), (3, 1), (3, 2), (3, 1), (3, 3), (3, 5),
    (3, 1), (3, 8), (3, 1), (3, 3), (6, 2), (6, 9), (3, 2), (3, 1), (3, 1),
    (6, 1), (3, 2), (3, 2), (6, 1), (3, 1), (3, 5), (3, 1), (3, 3), (3, 2),
    (3, 6), (6, 1), (3, 1), (3, 3), (3, 1), (3, 1), (6, 5), (6, 9), (3, 2),
    (3, 2), (3, 1), (3, 5), (3, 1), (3, 18), (3, 11), (6, 8), (3, 20), (3, 1),
    (3, 8), (3, 1), (3, 3), (6, 21), (3, 6), (3, 2), (3, 1), (3, 14), (6, 15),
    (3, 11), (3, 2), (3, 6), (3, 1), (3, 15), (3, 11), (3, 3), (3, 23), (3, 6),
    (3, 30), (3, 20), (3, 3), (3, 26), (3, 6), (3, 5), (3, 1), (3, 23), (3, 1),
    (3, 3), (6, 5), (3, 5), (3, 9), (3, 1), (3, 21), (3, 15), (3, 21), (3, 5),
    (3, 5), (3, 9), (3, 15), (3, 9), (3, 2), (3, 1), (3, 14), (3, 5), (3, 11),
    (3, 9), (3, 2), (3, 6), (3, 20), (3, 1), (3, 8), (3, 2), (3, 15), (6, 1),
    (3, 1), (3, 9), (3, 21), (3, 1), (3, 5), (3, 11), (3, 3), (3, 1), (3, 5),
    (6, 95), (3, 1), (3, 2), (3, 6), (3, 3), (3, 5), (3, 5), (3, 5), (3, 5),
    (3, 3), (3, 95), (3, 2), (3, 3), (3, 2), (3, 11), (6, 1), (3, 2), (3, 65),
    (3, 48), (3, 3), (3, 90), (3, 29), (3, 15), (3, 3), (3, 15), (6, 2), (3, 1),
    (3, 2), (3, 1), (3, 1), (3, 5), (3, 2), (6, 30), (3, 6), (3, 1), (3, 15),
    (3, 5), (3, 3), (3, 1), (3, 9), (3, 30), (3, 2), (3, 33), (3, 8), (3, 11),
    (6, 5), (3, 35), (3, 29), (3, 2), (3, 11), (3, 5), (3, 26), (3, 23), (3, 2),
    (3, 8), (3, 5), (3, 26), (3, 15), (3, 3), (3, 6), (3, 35), (3, 1), (3, 5),
    (3, 1), (3, 33), (3, 5), (3, 1), (3, 14), (3, 1), (3, 3), (3, 140), (3, 5),
    (3, 9), (3, 1), (3, 3), (6, 11), (3, 11), (3, 18), (3, 3), (3, 5), (3, 105),
    (3, 2), (3, 20), (3, 1), (3, 36), (3, 35), (3, 14), (3, 2), (3, 56), (3, 3),
    (3, 5), (3, 5), (3, 3), (3, 35), (3, 6), (6, 2), (3, 1), (3, 3), (3, 5),
    (3, 6), (6, 75), (3, 44), (3, 14), (3, 18), (3, 1), (3, 5), (3, 1), (3, 3),
    (3, 1), (3, 41), (3, 5), (3, 1), (3, 8), (3, 41), (3, 5), (3, 95), (3, 2),
    (3, 5), (3, 2), (3, 11), (6, 1), (3, 5), (3, 9), (3, 21), (3, 3), (3, 20),
    (3, 15), (3, 5), (3, 3), (3, 1), (3, 35), (3, 36), (3, 53), (3, 1), (3, 3),
    (3, 65), (3, 21), (3, 20), (3, 1), (3, 1), (3, 5), (3, 6), (3, 2), (3, 11),
    (3, 3), (3, 15), (3, 6), (3, 5), (3, 5), (3, 39), (3, 105), (3, 14), (3, 2),
    (3, 8), (3, 95), (3, 20), (3, 2), (3, 9), (3, 6), (3, 1), (3, 5), (3, 1),
    (3, 5), (3, 2), (3, 14), (3, 65), (3, 6), (3, 2), (3, 15), (3, 1), (6, 95),
    (3, 20), (3, 2), (3, 2), (3, 1), (3, 120), (3, 5), (3, 44), (3, 1), (3, 21),
    (3, 35), (3, 2), (3, 53), (3, 6), (3, 39), (3, 30), (3, 2), (3, 2), (3, 15),
    (3, 1), (3, 20), (3, 11), (3, 44), (3, 21), (3, 3), (3, 5), (3, 11), (3, 54),
    (3, 2), (3, 8), (3, 90), (3, 39), (3, 8), (3, 1), (3, 1), (3, 65)
  ]
  let trial (p : ℕ) := Nat.ble 2 p && (List.range' 2 p.sqrt).all (fun d => p % d != 0)
  let valid (i : ℕ) : Prop :=
    let pair := table.getD i (0, 0)
    let x := pair.1
    let y := pair.2
    let z := i + 5 - x - y
    0 < y ∧ 0 < z ∧ x + y + z = i + 5 ∧ (x = 3 ∨ x = 6) ∧
      trial (2 * y + 1) = true ∧
      trial (2 * x * y * z - 1) = true ∧ trial (2 * x * y * z + 1) = true
  have chunk0 : ∀ i : Fin 25, valid (i.val) := by decide +kernel
  have chunk1 : ∀ i : Fin 25, valid (25 + i.val) := by decide +kernel
  have chunk2 : ∀ i : Fin 25, valid (50 + i.val) := by decide +kernel
  have chunk3 : ∀ i : Fin 25, valid (75 + i.val) := by decide +kernel
  have chunk4 : ∀ i : Fin 25, valid (100 + i.val) := by decide +kernel
  have chunk5 : ∀ i : Fin 25, valid (125 + i.val) := by decide +kernel
  have chunk6 : ∀ i : Fin 25, valid (150 + i.val) := by decide +kernel
  have chunk7 : ∀ i : Fin 25, valid (175 + i.val) := by decide +kernel
  have chunk8 : ∀ i : Fin 25, valid (200 + i.val) := by decide +kernel
  have chunk9 : ∀ i : Fin 25, valid (225 + i.val) := by decide +kernel
  have chunk10 : ∀ i : Fin 25, valid (250 + i.val) := by decide +kernel
  have chunk11 : ∀ i : Fin 25, valid (275 + i.val) := by decide +kernel
  have chunk12 : ∀ i : Fin 14, valid (300 + i.val) := by decide +kernel
  have certificate (i : Fin 314) : valid i.val := by
    let j := i.val
    have hj : j < 314 := i.isLt
    by_cases h0 : j < 25
    · exact chunk0 ⟨j, h0⟩
    by_cases h1 : j < 50
    · have e : 25 + (j - 25) = j := by omega
      simpa only [e] using chunk1 ⟨j - 25, by omega⟩
    by_cases h2 : j < 75
    · have e : 50 + (j - 50) = j := by omega
      simpa only [e] using chunk2 ⟨j - 50, by omega⟩
    by_cases h3 : j < 100
    · have e : 75 + (j - 75) = j := by omega
      simpa only [e] using chunk3 ⟨j - 75, by omega⟩
    by_cases h4 : j < 125
    · have e : 100 + (j - 100) = j := by omega
      simpa only [e] using chunk4 ⟨j - 100, by omega⟩
    by_cases h5 : j < 150
    · have e : 125 + (j - 125) = j := by omega
      simpa only [e] using chunk5 ⟨j - 125, by omega⟩
    by_cases h6 : j < 175
    · have e : 150 + (j - 150) = j := by omega
      simpa only [e] using chunk6 ⟨j - 150, by omega⟩
    by_cases h7 : j < 200
    · have e : 175 + (j - 175) = j := by omega
      simpa only [e] using chunk7 ⟨j - 175, by omega⟩
    by_cases h8 : j < 225
    · have e : 200 + (j - 200) = j := by omega
      simpa only [e] using chunk8 ⟨j - 200, by omega⟩
    by_cases h9 : j < 250
    · have e : 225 + (j - 225) = j := by omega
      simpa only [e] using chunk9 ⟨j - 225, by omega⟩
    by_cases h10 : j < 275
    · have e : 250 + (j - 250) = j := by omega
      simpa only [e] using chunk10 ⟨j - 250, by omega⟩
    by_cases h11 : j < 300
    · have e : 275 + (j - 275) = j := by omega
      simpa only [e] using chunk11 ⟨j - 275, by omega⟩
    have e : 300 + (j - 300) = j := by omega
    simpa only [e] using chunk12 ⟨j - 300, by omega⟩
  have hv : valid (n - 5) := certificate ⟨n - 5, by omega⟩
  have he : n - 5 + 5 = n := by omega
  dsimp only [valid] at hv
  rw [he] at hv
  obtain ⟨hy, hz, hsum, hx, hlin, hlo, hhi⟩ := hv
  exact ⟨_, _, _, hy, hz, hsum, hx,
    prime_of_trial _ hlin, prime_of_trial _ hlo, prime_of_trial _ hhi⟩

/-- Outside the constrained residue class, use the prime patterns for x = 3. -/
def H1 : Prop :=
  ∀ n : ℕ, 318 < n → n % 5 ≠ 3 →
    ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧
      (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧
      (6 * y * (n - 3 - y) + 1).Prime

/-- In the constrained residue class, use the prime patterns for x = 6. -/
def H2 : Prop :=
  ∀ n : ℕ, 318 < n → n % 5 = 3 →
    ∃ y : ℕ, 0 < y ∧ y < n - 6 ∧
      (2 * y + 1).Prime ∧ (12 * y * (n - 6 - y) - 1).Prime ∧
      (12 * y * (n - 6 - y) + 1).Prime

theorem main : H1 → H2 → type_of% @OeisA229969.conjecture_4 := by
  intro outside inside n hn
  by_cases bound : n ≤ 318
  · exact checked_prefix n hn bound
  by_cases residue : n % 5 = 3
  · obtain ⟨y, hpos, hlt, hlin, hlo, hhi⟩ := inside n (by omega) residue
    exact ⟨6, y, n - 6 - y, hpos, by omega, by omega, Or.inr rfl, hlin, hlo, hhi⟩
  · obtain ⟨y, hpos, hlt, hlin, hlo, hhi⟩ := outside n (by omega) residue
    exact ⟨3, y, n - 3 - y, hpos, by omega, by omega, Or.inl rfl, hlin, hlo, hhi⟩

end OMA.R_OeisA229969_conjecture_4_R2
