import OMAReductions.R_OeisA236998_conjecture_3_R1
import Mathlib.Tactic

/-!
Any even complement that works at an odd m works at every 2^j*m by doubling.
Only odd m without such a complement need additional representations.
H1 handles m itself. H2 supplies an even complement at 2*m via an odd
complement at m with a factor of two in the square condition. This sufficient
condition is stronger than asking only for an unrestricted witness at 2*m.
The initial even interval is proved below with an explicit witness table.
-/

namespace OMA.R_OeisA236998_conjecture_3_R1_H2_R1

/-- An odd core with no even complement needs an ordinary odd complement. -/
def H1 : Prop :=
  ∀ m : ℕ, 401 < m → Odd m →
    (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient)) →
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((m - b) * b.totient)

/-- A second representation on the same odd cores seeds the entire doubled tower. -/
def H2 : Prop :=
  ∀ m : ℕ, 401 < m → Odd m →
    (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient)) →
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient)

theorem double_even {m b : ℕ} (hb : 0 < b) (hlt : b < m) (he : 2 ∣ b)
    (h : IsSquare ((m - b) * b.totient)) :
    ∃ c : ℕ, 0 < c ∧ c < 2 * m ∧ 2 ∣ c ∧ IsSquare ((2 * m - c) * c.totient) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨2 * b, by omega, by omega, dvd_mul_right 2 b, 2 * z, ?_⟩
  rw [← Nat.mul_sub_left_distrib, Nat.totient_mul_of_prime_of_dvd Nat.prime_two he]
  calc _ = 4 * ((m - b) * b.totient) := by ring
       _ = _ := by rw [hz]; ring

set_option maxRecDepth 4096 in
theorem small_even (n : ℕ) (hn : 401 < n) (hle : n ≤ 802) (he : 2 ∣ n) :
    ∃ b : ℕ, 0 < b ∧ b < n ∧ 2 ∣ b ∧ IsSquare ((n - b) * b.totient) := by
  -- Entry m-201 is half of the complement for n=2m.
  let halves : Array ℕ := #[
    1, 52, 34, 4, 5, 6, 126, 12, 40, 199, 15, 91, 85, 114, 19, 16, 
    17, 26, 57, 20, 41, 72, 27, 24, 63, 64, 2, 3, 13, 14, 39, 43, 
    8, 18, 10, 40, 12, 38, 95, 15, 160, 73, 1, 19, 76, 4, 5, 6, 
    128, 7, 104, 9, 29, 47, 75, 11, 32, 2, 3, 91, 117, 20, 63, 8, 
    40, 10, 69, 12, 26, 74, 15, 22, 48, 146, 19, 51, 108, 35, 36, 38, 
    65, 39, 27, 163, 42, 41, 53, 32, 1, 34, 2, 3, 5, 6, 50, 40, 
    8, 23, 10, 55, 12, 102, 156, 15, 17, 64, 7, 14, 9, 58, 66, 18, 
    117, 106, 21, 27, 219, 30, 107, 59, 32, 80, 34, 81, 37, 2, 3, 28, 
    40, 74, 11, 8, 108, 10, 35, 12, 48, 88, 1, 51, 121, 4, 5, 6, 
    45, 52, 77, 148, 60, 56, 27, 64, 128, 16, 17, 32, 210, 20, 65, 110, 
    41, 24, 2, 3, 76, 72, 92, 30, 8, 7, 10, 9, 12, 224, 37, 15, 
    217, 84, 29, 19, 81, 22, 140, 60, 25, 66, 144, 27, 26, 102, 28, 54, 
    1, 151, 34, 4, 5, 6, 36, 76, 40
  ]
  let seed (m : ℕ) := 2 * (halves[m - 201]?.getD 0)
  let check (m : ℕ) :=
    let b := seed m
    let x := (2 * m - b) * b.totient
    decide (0 < b ∧ b < 2 * m ∧ x = x.sqrt * x.sqrt)
  have cert : (List.range' 201 201).all check = true := by
    dsimp only [check, seed, halves]
    decide +kernel
  obtain ⟨m, rfl⟩ := he
  have hm : m ∈ List.range' 201 201 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  let b := seed m
  let x := (2 * m - b) * b.totient
  have h := List.all_eq_true.mp cert m hm
  change decide (0 < b ∧ b < 2 * m ∧ x = x.sqrt * x.sqrt) = true at h
  obtain ⟨hb, hlt, hx⟩ := of_decide_eq_true h
  exact ⟨b, hb, hlt, dvd_mul_right 2 _, x.sqrt, hx⟩

theorem even_tower (h2 : H2)
    (n : ℕ) : 401 < n → 2 ∣ n →
    ∃ b : ℕ, 0 < b ∧ b < n ∧ 2 ∣ b ∧ IsSquare ((n - b) * b.totient) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn he
    by_cases hsmall : n ≤ 802
    · exact small_even n hn hsmall he
    obtain ⟨m, rfl⟩ := he
    have hm : 401 < m := by omega
    by_cases hme : 2 ∣ m
    · obtain ⟨b, hb, hlt, hd, hs⟩ := ih m (by omega) hm hme
      exact double_even hb hlt hd hs
    by_cases hex : ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient)
    · obtain ⟨b, hb, hlt, hd, hs⟩ := hex
      exact double_even hb hlt hd hs
    obtain ⟨b, hb, hlt, ho, hs⟩ := h2 m hm (Nat.odd_iff.mpr (by omega)) hex
    refine ⟨2 * b, by omega, by omega, dvd_mul_right 2 b, ?_⟩
    rwa [← Nat.mul_sub_left_distrib, Nat.totient_two_mul_of_odd ho]

theorem cover (h1 : H1) (h2 : H2) (n : ℕ) (hn : 401 < n) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ IsSquare (k * (n - k).totient) := by
  suffices sol : ∃ b : ℕ, 0 < b ∧ b < n ∧ IsSquare ((n - b) * b.totient) by
    obtain ⟨b, hb, hlt, hs⟩ := sol
    refine ⟨n - b, by omega, by omega, ?_⟩
    rwa [show n - (n - b)=b by omega]
  by_cases he : 2 ∣ n
  · obtain ⟨b, hb, hlt, _, hs⟩ := even_tower h2 n hn he
    exact ⟨b, hb, hlt, hs⟩
  by_cases hex : ∃ b : ℕ, 0 < b ∧ b < n ∧ 2 ∣ b ∧ IsSquare ((n - b) * b.totient)
  · obtain ⟨b, hb, hlt, _, hs⟩ := hex
    exact ⟨b, hb, hlt, hs⟩
  obtain ⟨b, hb, hlt, _, hs⟩ := h1 n hn (Nat.odd_iff.mpr (by omega)) hex
  exact ⟨b, hb, hlt, hs⟩

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_3_R1.H2 := by
  intro h1 h2 n _ _ _ _ _ _ hn
  exact cover h1 h2 n hn

end OMA.R_OeisA236998_conjecture_3_R1_H2_R1
