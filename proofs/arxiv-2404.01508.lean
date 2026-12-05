import OMAStatements.S_arxiv_2404_01508

-- Problem: A Complete Congruence System for the Erdos-Straus Conjecture (arXiv:2404.01508),
-- Theorems 3, 4 and 10.
-- Credit: @marcusbuffett
--
-- Theorem 3: residues of odd n coprime to 3 modulo 24 are checked case by case.
-- Theorem 4: 4/p = 1/(duv) + 1/(dup) + 1/(dvp) is equivalent to 4duv = p + u + v, that is
-- u (4dv - 1) = p + v; take n = v, and conversely u = (p + n)/(4dn - 1).
-- Theorem 10: with M = (2N+2)!, every m in [4(M - N - 1) + 1, 4(M - N - 1) + N] satisfies
-- Erdos-Straus: even m and m = 4k + 3 by the classical identities, and m = 4k + 1 with
-- d = M - k in [1, N + 1] by 4/m = 1/M + 2d/(mM) + (2d - 1)/(mM), where 2d and 2d - 1 divide M.

namespace OMA.P_arxiv_2404_01508
open OMA.S_arxiv_2404_01508

theorem thm3 (n : ℕ) (ho : Odd n) (_h5 : 5 ≤ n) (h3 : ¬ 3 ∣ n) : n ^ 2 ≡ 1 [MOD 24] := by
  have h2 : n % 2 = 1 := Nat.odd_iff.mp ho
  have h3' : n % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  unfold Nat.ModEq
  rw [Nat.pow_mod]
  have hlt : n % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have e2 : n % 24 % 2 = 1 := by omega
  have e3 : n % 24 % 3 ≠ 0 := by omega
  generalize n % 24 = r at hlt e2 e3 ⊢
  interval_cases r <;> simp_all

theorem key_eq (p d u v : ℕ) (hp : 0 < p) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) :
    ((4 : ℚ) / p = 1 / (d * u * v) + 1 / (d * u * p) + 1 / (d * v * p)) ↔
      (4 * d * u * v : ℚ) = p + u + v := by
  have hp' : (p : ℚ) ≠ 0 := by positivity
  have hd' : (d : ℚ) ≠ 0 := by positivity
  have hu' : (u : ℚ) ≠ 0 := by positivity
  have hv' : (v : ℚ) ≠ 0 := by positivity
  have hne : (d * u * v * p : ℚ) ≠ 0 := by positivity
  have hR : (4 : ℚ) / p - (1 / (d * u * v) + 1 / (d * u * p) + 1 / (d * v * p)) =
      (d * u * v) * (4 * d * u * v - (p + u + v)) / (d * u * v * (d * u * v * p)) := by
    field_simp
    ring
  rw [← sub_eq_zero, hR, div_eq_zero_iff]
  have hduv : (d * u * v : ℚ) ≠ 0 := by positivity
  have hden : (d * u * v * (d * u * v * p) : ℚ) ≠ 0 := by positivity
  constructor
  · rintro (h | h)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hduv
      · exact sub_eq_zero.mp h
    · exact absurd h hden
  · intro h; left; rw [h, sub_self, mul_zero]

theorem thm4 (p d : ℕ) (hp : 0 < p) (hd : 0 < d) :
    HasTypeBSolution p d ↔ ∃ n : ℕ, 0 < n ∧ ((4 * d * n : ℤ) - 1) ∣ ((p : ℤ) + n) := by
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    have h' := (key_eq p d u v hp hd hu hv).mp h
    refine ⟨v, hv, u, ?_⟩
    have : (4 * d * u * v : ℤ) = p + u + v := by exact_mod_cast h'
    linear_combination -this
  · rintro ⟨n, hn, c, hc⟩
    have hpos : (0 : ℤ) < 4 * d * n - 1 := by
      have : (1 : ℤ) ≤ d := by exact_mod_cast hd
      have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hcpos : 0 < c := by
      have : (0 : ℤ) < p + n := by positivity
      rw [hc] at this
      exact pos_of_mul_pos_right this hpos.le
    refine ⟨c.toNat, n, by omega, hn, ?_⟩
    rw [key_eq p d c.toNat n hp hd (by omega) hn]
    have hct : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg hcpos.le
    have : (4 * d * (c.toNat : ℕ) * n : ℤ) = p + (c.toNat : ℕ) + n := by
      rw [hct]; linear_combination -hc
    exact_mod_cast this

theorem es_even (j : ℕ) (hj : 0 < j) : EgyptianOrder3 (2 * j) := by
  refine ⟨j, 2 * j, 2 * j, hj, by omega, by omega, ?_⟩
  have : (j : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem es_three (k : ℕ) : EgyptianOrder3 (4 * k + 3) := by
  refine ⟨k + 1, 2 * (4 * k + 3) * (k + 1), 2 * (4 * k + 3) * (k + 1), by omega, by positivity,
    by positivity, ?_⟩
  have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (4 * (k : ℚ) + 3) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem es_one (k d M a b : ℕ) (hd : 0 < d) (hk : k + d = M) (ha : M = 2 * d * a)
    (hb : M = (2 * d - 1) * b) : EgyptianOrder3 (4 * k + 1) := by
  have hM : 0 < M := by omega
  have hapos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h] at ha; omega
    · exact h
  have hbpos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h] at hb; omega
    · exact h
  refine ⟨M, (4 * k + 1) * a, (4 * k + 1) * b, hM, by positivity, by positivity, ?_⟩
  have hkQ : (k : ℚ) + d = M := by exact_mod_cast hk
  have haQ : (M : ℚ) = 2 * d * a := by exact_mod_cast ha
  have hd1 : ((2 * d - 1 : ℕ) : ℚ) = 2 * d - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hbQ : (M : ℚ) = (2 * d - 1) * b := by
    rw [← hd1]; exact_mod_cast hb
  have hM' : (M : ℚ) ≠ 0 := by positivity
  have ha' : (a : ℚ) ≠ 0 := by positivity
  have hb' : (b : ℚ) ≠ 0 := by positivity
  have hm' : (4 * (k : ℚ) + 1) ≠ 0 := by positivity
  have hR : (4 : ℚ) / (4 * k + 1 : ℕ) - (1 / (M : ℕ) + 1 / ((4 * k + 1) * a : ℕ) + 1 / ((4 * k + 1) * b : ℕ)) =
      (4 * M * a * b - ((4 * k + 1) * a * b + M * b + M * a)) / ((4 * k + 1) * M * a * b) := by
    push_cast
    field_simp
  rw [← sub_eq_zero, hR, div_eq_zero_iff]
  left
  linear_combination (-4 * a * b) * hkQ - b * haQ - a * hbQ

theorem thm10 (N : ℕ) : ∃ m : ℕ, 0 < m ∧ ∀ i < N, EgyptianOrder3 (m + i) := by
  set M := (2 * N + 2).factorial with hMdef
  have hM : 2 * N + 2 ≤ M := Nat.self_le_factorial _
  refine ⟨4 * (M - (N + 1)) + 1, by omega, ?_⟩
  intro i hi
  set m := 4 * (M - (N + 1)) + 1 + i with hm
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨j, hj⟩ := he
    have : m = 2 * j := by omega
    rw [this]; exact es_even j (by omega)
  · have h4 : m % 4 = 1 ∨ m % 4 = 3 := by
      have := Nat.odd_iff.mp ho; omega
    rcases h4 with h1 | h3
    · set k := m / 4
      set d := M - k
      have hmk : m = 4 * k + 1 := by omega
      have hd1 : 1 ≤ d := by omega
      have hdN : d ≤ N + 1 := by omega
      obtain ⟨a, ha⟩ : 2 * d ∣ M := Nat.dvd_factorial (by omega) (by omega)
      obtain ⟨b, hb⟩ : 2 * d - 1 ∣ M := Nat.dvd_factorial (by omega) (by omega)
      rw [hmk]
      exact es_one k d M a b (by omega) (by omega) ha hb
    · have : m = 4 * (m / 4) + 3 := by omega
      rw [this]; exact es_three _

theorem main_proof :
    (∀ n : ℕ, Odd n → 5 ≤ n → ¬ 3 ∣ n → n ^ 2 ≡ 1 [MOD 24]) ∧
    (∀ p d : ℕ, 0 < p → 0 < d →
      (HasTypeBSolution p d ↔
        ∃ n : ℕ, 0 < n ∧ ((4 * d * n : ℤ) - 1) ∣ ((p : ℤ) + n))) ∧
    (∀ N : ℕ, ∃ m : ℕ, 0 < m ∧ ∀ i < N, EgyptianOrder3 (m + i)) :=
  ⟨thm3, thm4, thm10⟩

end OMA.P_arxiv_2404_01508


theorem OMA.solution : type_of% @OMA.S_arxiv_2404_01508.main :=
  OMA.P_arxiv_2404_01508.main_proof
