import OMAStatements.S_oeis_a087707
import Mathlib

-- Reduction oeis-a087707.R1 (iterating x to 5/3 ceil(x) reaches an integer above n)
-- Credit: @PieLord757

/-!
# Reduction oeis-a087707.R1

Write g(k) = (5k + 2) / 3 (natural division), the ceiling of 5k/3. Proved here:
* for a natural number n, the (j+1)-th iterate of f at n is 5/3 * g^j(n), so f^(j+1)(n) is an
  integer above n as soon as 3 divides g^j(n);
* g^j(729 q + r) = 5^j 3^(6-j) q + g^j(r) for j at most 6, so whether 3 divides g^j(n) for
  j < 6 depends only on n mod 729;
* a kernel check over the 729 residues: for every residue outside the 64 listed below some
  g^j(r) with j < 6 is divisible by 3, so the conjecture holds for 665 of the 729 classes.
What is left: the 64 classes mod 729 where none of g^0(n), ..., g^5(n) is divisible by 3,
split by n mod 3 (H1: n = 1 mod 3, H2: n = 2 mod 3). Checked by computer for n < 20000
(at most 21 steps are needed there).
-/

namespace OMA.R_oeis_a087707_R1

/-- The 32 open classes mod 729 with n = 1 mod 3. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 729 ∈ ({10, 49, 64, 121, 130, 136, 145, 163, 175, 184, 253, 256, 325, 334, 346, 364,
    373, 379, 388, 445, 460, 499, 535, 550, 568, 577, 589, 649, 661, 670, 688, 703} : Finset ℕ) →
  ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n

/-- The 32 open classes mod 729 with n = 2 mod 3. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 729 ∈ ({17, 29, 38, 107, 110, 179, 188, 200, 218, 227, 233, 242, 299, 314, 353, 389,
    404, 422, 431, 443, 503, 515, 524, 542, 557, 593, 632, 647, 704, 713, 719, 728} : Finset ℕ) →
  ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n

theorem ceil_g (k : ℕ) : ⌈(5 / 3 : ℚ) * (k : ℚ)⌉ = (((5 * k + 2) / 3 : ℕ) : ℤ) := by
  have h1 : 5 * k ≤ 3 * ((5 * k + 2) / 3) := by omega
  have h2 : 3 * ((5 * k + 2) / 3) < 5 * k + 3 := by omega
  have h1' : (5 : ℚ) * k ≤ 3 * (((5 * k + 2) / 3 : ℕ) : ℚ) := by exact_mod_cast h1
  have h2' : (3 : ℚ) * (((5 * k + 2) / 3 : ℕ) : ℚ) < 5 * k + 3 := by exact_mod_cast h2
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  constructor <;> linarith

theorem iter_f (n : ℕ) : ∀ m : ℕ,
    OMA.S_oeis_a087707.f^[m + 1] (n : ℚ) =
      5 / 3 * (((fun k : ℕ => (5 * k + 2) / 3)^[m] n : ℕ) : ℚ) := by
  intro m
  induction m with
  | zero => simp [OMA.S_oeis_a087707.f]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp only [OMA.S_oeis_a087707.f, ceil_g, Int.cast_natCast]

theorem iter_ge (n : ℕ) : ∀ j : ℕ, n ≤ (fun k : ℕ => (5 * k + 2) / 3)^[j] n := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    omega

theorem iter_periodic (q r : ℕ) : ∀ j : ℕ, j ≤ 6 →
    (fun k : ℕ => (5 * k + 2) / 3)^[j] (729 * q + r) =
      5 ^ j * 3 ^ (6 - j) * q + (fun k : ℕ => (5 * k + 2) / 3)^[j] r := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have key1 : 5 ^ j * 3 ^ (6 - j) * q = 3 * (5 ^ j * 3 ^ (6 - (j + 1)) * q) := by
      have e : 6 - j = (6 - (j + 1)) + 1 := by omega
      rw [e, pow_succ]
      ring
    have key2 : 5 ^ (j + 1) * 3 ^ (6 - (j + 1)) * q = 5 * (5 ^ j * 3 ^ (6 - (j + 1)) * q) := by
      ring
    rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply', key1, key2]
    generalize 5 ^ j * 3 ^ (6 - (j + 1)) * q = A
    generalize (fun k : ℕ => (5 * k + 2) / 3)^[j] r = B
    omega

theorem check :
    ∀ r < 729,
      r ∈ ({10, 49, 64, 121, 130, 136, 145, 163, 175, 184, 253, 256, 325, 334, 346, 364,
        373, 379, 388, 445, 460, 499, 535, 550, 568, 577, 589, 649, 661, 670, 688, 703} :
          Finset ℕ) ∨
      r ∈ ({17, 29, 38, 107, 110, 179, 188, 200, 218, 227, 233, 242, 299, 314, 353, 389,
        404, 422, 431, 443, 503, 515, 524, 542, 557, 593, 632, 647, 704, 713, 719, 728} :
          Finset ℕ) ∨
      ∃ j < 6, (fun k : ℕ => (5 * k + 2) / 3)^[j] r % 3 = 0 := by
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087707.main := by
  intro h1 h2 n hn
  rcases check (n % 729) (Nat.mod_lt _ (by norm_num)) with h | h | ⟨j, hj, hdiv⟩
  · exact h1 n hn h
  · exact h2 n hn h
  · have hn' : n = 729 * (n / 729) + n % 729 := (Nat.div_add_mod n 729).symm
    have hp := iter_periodic (n / 729) (n % 729) j (by omega)
    rw [← hn'] at hp
    have h3 : 3 ∣ (fun k : ℕ => (5 * k + 2) / 3)^[j] n := by
      rw [hp]
      have : 3 ∣ 3 ^ (6 - j) := dvd_pow_self 3 (by omega)
      exact dvd_add (Dvd.dvd.mul_right (Dvd.dvd.mul_left this _) _) (Nat.dvd_of_mod_eq_zero hdiv)
    obtain ⟨t, ht⟩ := h3
    have hge := iter_ge n j
    refine ⟨j + 1, ?_, ?_⟩
    · rw [iter_f, ht]
      have : (5 / 3 : ℚ) * ((3 * t : ℕ) : ℚ) = ((5 * t : ℕ) : ℚ) := by push_cast; ring
      rw [this, Rat.den_natCast]
    · rw [iter_f, ht]
      have h4 : n < 5 * t := by omega
      have h5 : (n : ℚ) < (5 * t : ℕ) := by exact_mod_cast h4
      push_cast at h5 ⊢
      linarith

end OMA.R_oeis_a087707_R1
