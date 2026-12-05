import OMAStatements.S_oeis_a071387
import Mathlib

/-!
# Reduction oeis-a071387.R1 (Carmichael's totient conjecture)

Every x with 252 not dividing x, or with 8 dividing x but 5 not dividing x,
has an explicit partner y with the same totient:
* x odd: y = 2x;
* x = 2z with z odd: y = z;
* x = 2z, z even, 3 not dividing z: y = 3z;
* x = 6w, w even, 3 not dividing w: y = 4w;
* x = 36v, 7 not dividing v: y = 42v;
* x = 72s, 5 not dividing s: y = 90s.
What is left: 252 divides x with 4 exactly dividing x (H1), and 2520 divides x (H2).
-/

namespace OMA.R_oeis_a071387_R1

/-- The case 252 divides x but 8 does not. -/
def H1 : Prop := ∀ x : ℕ, 1 ≤ x → 252 ∣ x → ¬ 8 ∣ x →
  ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x

/-- The case 2520 divides x. -/
def H2 : Prop := ∀ x : ℕ, 1 ≤ x → 2520 ∣ x →
  ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x

theorem tot_dvd {p n : ℕ} (hp : p.Prime) (h : p ∣ n) :
    Nat.totient (p * n) = p * Nat.totient n :=
  Nat.totient_mul_of_prime_of_dvd hp h

theorem tot_ndvd {p n : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) :
    Nat.totient (p * n) = (p - 1) * Nat.totient n := by
  rw [Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hp).2 h), Nat.totient_prime hp]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a071387.main := by
  intro h1 h2 x hx
  have p2 : Nat.Prime 2 := Nat.prime_two
  have p3 : Nat.Prime 3 := Nat.prime_three
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  by_cases c1 : 2 ∣ x
  swap
  · refine ⟨2 * x, by omega, by omega, ?_⟩
    have a := tot_ndvd p2 c1
    omega
  obtain ⟨z, rfl⟩ := c1
  by_cases c2 : 2 ∣ z
  swap
  · refine ⟨z, by omega, by omega, ?_⟩
    have a := tot_ndvd p2 c2
    omega
  by_cases c3 : 3 ∣ z
  swap
  · refine ⟨3 * z, by omega, by omega, ?_⟩
    have a := tot_ndvd p3 c3
    have b := tot_dvd p2 c2
    omega
  obtain ⟨w, rfl⟩ := c3
  have hw2 : 2 ∣ w := by omega
  by_cases c4 : 3 ∣ w
  swap
  · refine ⟨4 * w, by omega, by omega, ?_⟩
    have n3 : ¬ 3 ∣ 2 * w := by omega
    have a := tot_dvd p2 (show 2 ∣ 2 * w from dvd_mul_right 2 w)
    have b := tot_ndvd p3 n3
    have e1 : 4 * w = 2 * (2 * w) := by ring
    have e2 : 2 * (3 * w) = 3 * (2 * w) := by ring
    rw [e1, e2]
    omega
  obtain ⟨v, rfl⟩ : 6 ∣ w := by omega
  by_cases c5 : 7 ∣ v
  swap
  · refine ⟨42 * v, by omega, by omega, ?_⟩
    have n7 : ¬ 7 ∣ 6 * v := by omega
    have a := tot_ndvd p7 n7
    have b := tot_dvd p2 (show 2 ∣ 18 * v by omega)
    have c := tot_dvd p3 (show 3 ∣ 6 * v by omega)
    have e1 : 42 * v = 7 * (6 * v) := by ring
    have e2 : 2 * (3 * (6 * v)) = 2 * (18 * v) := by ring
    have e3 : 18 * v = 3 * (6 * v) := by ring
    rw [e1, e2]
    rw [e3] at b ⊢
    omega
  by_cases c6 : 2 ∣ v
  swap
  · exact h1 _ hx (by omega) (by omega)
  obtain ⟨s, rfl⟩ := c6
  by_cases c7 : 5 ∣ s
  · exact h2 _ hx (by omega)
  refine ⟨90 * s, by omega, by omega, ?_⟩
  have n5 : ¬ 5 ∣ 18 * s := by omega
  have a := tot_ndvd p5 n5
  have b := tot_dvd p2 (show 2 ∣ 36 * s by omega)
  have c := tot_dvd p2 (show 2 ∣ 18 * s by omega)
  have e1 : 90 * s = 5 * (18 * s) := by ring
  have e2 : 2 * (3 * (6 * (2 * s))) = 2 * (36 * s) := by ring
  have e3 : 36 * s = 2 * (18 * s) := by ring
  rw [e1, e2]
  rw [e3] at b ⊢
  omega

end OMA.R_oeis_a071387_R1
