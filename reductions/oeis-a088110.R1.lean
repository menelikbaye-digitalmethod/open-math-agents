import OMAStatements.S_oeis_a088110

/-!
Reduction oeis-a088110.R1 of A088110 (`2^n + n` and `2^n - n` both noncomposite).

For `n >= 8` both numbers exceed 7. If `n` is even then `2 | 2^n + n`. For `p` in `{3, 5, 7}` the
residues of `2^n` modulo `p` depend only on `n mod 12` (since `2^12 = 1 mod 105`), so whether
`p | 2^n + n` or `p | 2^n - n` depends only on `n mod 420`. A kernel computation shows that only
30 of the 420 classes of `n mod 420` avoid all of these divisibilities; every other `n >= 8` is
excluded from the set outright. The surviving classes are split, in increasing order, into H1 to H4.
-/

namespace OMA.R_oeis_a088110_R1

open OMA.S_oeis_a088110

/-- Finitely many terms in the first quarter of the 30 surviving classes mod 420. -/
def H1 : Prop := {n : ℕ | n ∈ S ∧ n % 420 ∈ ([9, 21, 39, 45, 51, 75, 81] : List ℕ)}.Finite

/-- Finitely many terms in the second quarter of the 30 surviving classes mod 420. -/
def H2 : Prop := {n : ℕ | n ∈ S ∧ n % 420 ∈ ([105, 129, 135, 159, 165, 171, 189, 201] : List ℕ)}.Finite

/-- Finitely many terms in the third quarter of the 30 surviving classes mod 420. -/
def H3 : Prop := {n : ℕ | n ∈ S ∧ n % 420 ∈ ([219, 231, 249, 255, 261, 285, 291] : List ℕ)}.Finite

/-- Finitely many terms in the fourth quarter of the 30 surviving classes mod 420. -/
def H4 : Prop := {n : ℕ | n ∈ S ∧ n % 420 ∈ ([315, 339, 345, 369, 375, 381, 399, 411] : List ℕ)}.Finite

lemma nc_ndvd {m p : ℕ} (hm : m = 1 ∨ m.Prime) (hp : 2 ≤ p) (hpm : p < m) : ¬ p ∣ m := by
  intro h
  rcases hm with hm | hm
  · rw [hm] at h
    have := Nat.le_of_dvd one_pos h
    omega
  · rcases (Nat.dvd_prime hm).mp h with h | h <;> omega

lemma pow105 (n : ℕ) : 2 ^ n % 105 = 2 ^ (n % 12) % 105 := by
  conv_lhs => rw [← Nat.div_add_mod n 12, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod]
  norm_num

lemma powp (n p : ℕ) (hp : p ∣ 105) : 2 ^ n % p = 2 ^ (n % 420 % 12) % p := by
  have h12 : n % 420 % 12 = n % 12 := Nat.mod_mod_of_dvd n (by norm_num)
  rw [h12, ← Nat.mod_mod_of_dvd (2 ^ n) hp, pow105, Nat.mod_mod_of_dvd _ hp]

lemma big (n : ℕ) (hn : 8 ≤ n) : n + 8 < 2 ^ n := by
  have h1 := Nat.lt_two_pow_self (n := n - 4)
  have h2 : 2 ^ n = 2 ^ (n - 4) * 16 := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
    congr 1
    omega
  omega

lemma facts (n : ℕ) (hn : 8 ≤ n) (hS : n ∈ S) (p : ℕ) (hp : p ∣ 105) (hp2 : 2 ≤ p) (hp7 : p ≤ 7) :
    (2 ^ (n % 420 % 12) + n % 420) % p ≠ 0 ∧ 2 ^ (n % 420 % 12) % p ≠ n % 420 % p := by
  obtain ⟨h1, h2⟩ := hS
  have hb := big n hn
  have hp420 : p ∣ 420 := dvd_trans hp (by norm_num)
  constructor
  · intro h
    apply nc_ndvd h1 hp2 (by omega)
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, powp n p hp, ← Nat.mod_mod_of_dvd n hp420, ← Nat.add_mod]
    exact h
  · intro h
    apply nc_ndvd h2 hp2 (by omega)
    apply (Nat.modEq_iff_dvd' (by omega)).mp
    show n % p = 2 ^ n % p
    rw [powp n p hp, h, Nat.mod_mod_of_dvd n hp420]

lemma odd_of (n : ℕ) (hn : 8 ≤ n) (hS : n ∈ S) : n % 420 % 2 = 1 := by
  obtain ⟨h1, -⟩ := hS
  have hb := big n hn
  by_contra h
  apply nc_ndvd h1 (le_refl 2) (by omega)
  have he : 2 ∣ n := by omega
  exact dvd_add (dvd_pow_self 2 (by omega)) he

set_option maxRecDepth 100000 in
lemma chk : (List.range 420).filter (fun c => c % 2 == 1 && [3, 5, 7].all (fun p => (2 ^ (c % 12) + c) % p != 0 && 2 ^ (c % 12) % p != c % p)) =
    ([9, 21, 39, 45, 51, 75, 81] : List ℕ) ++ ([105, 129, 135, 159, 165, 171, 189, 201] : List ℕ) ++
    ([219, 231, 249, 255, 261, 285, 291] : List ℕ) ++ ([315, 339, 345, 369, 375, 381, 399, 411] : List ℕ) := by
  decide +kernel

lemma mem (n : ℕ) (hn : 8 ≤ n) (hS : n ∈ S) :
    n % 420 ∈ ([9, 21, 39, 45, 51, 75, 81] : List ℕ) ++ ([105, 129, 135, 159, 165, 171, 189, 201] : List ℕ) ++
    ([219, 231, 249, 255, 261, 285, 291] : List ℕ) ++ ([315, 339, 345, 369, 375, 381, 399, 411] : List ℕ) := by
  rw [← chk, List.mem_filter]
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩
  have f3 := facts n hn hS 3 (by norm_num) (by norm_num) (by norm_num)
  have f5 := facts n hn hS 5 (by norm_num) (by norm_num) (by norm_num)
  have f7 := facts n hn hS 7 (by norm_num) (by norm_num) (by norm_num)
  have ho := odd_of n hn hS
  simp [ho] at f3 f5 f7 ⊢
  exact ⟨f3, f5, f7⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a088110.main := by
  intro h1 h2 h3 h4
  apply Set.Finite.subset (((((Set.finite_Iio 8).union h1).union h2).union h3).union h4)
  intro n hS
  by_cases hn : n < 8
  · left; left; left; left; exact hn
  have hm := mem n (by omega) hS
  simp only [List.mem_append] at hm
  rcases hm with ((hm | hm) | hm) | hm
  · left; left; left; right; exact ⟨hS, hm⟩
  · left; left; right; exact ⟨hS, hm⟩
  · left; right; exact ⟨hS, hm⟩
  · right; exact ⟨hS, hm⟩

end OMA.R_oeis_a088110_R1
