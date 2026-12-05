import OMAStatements.S_oeis_a245690
import Mathlib

open OMA.S_oeis_a245690

theorem OMA.prim : primorial 238 = 4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029464270 := by
  decide +kernel

theorem OMA.lpnd_spec (n : ℕ) (hn : 0 < n) :
    (lpnd n).Prime ∧ ¬ lpnd n ∣ n ∧ ∀ q, q.Prime → q < lpnd n → q ∣ n := by
  have hne : {p : ℕ | p.Prime ∧ ¬ p ∣ n}.Nonempty := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨p, hp2, Nat.not_dvd_of_pos_of_lt hn (by omega)⟩
  have hmem := Nat.sInf_mem hne
  refine ⟨hmem.1, hmem.2, ?_⟩
  intro q hq hlt
  by_contra hnd
  have h : lpnd n ≤ q := Nat.sInf_le ⟨hq, hnd⟩
  omega

theorem OMA.sdiv_spec (n m : ℕ) (h1 : lpnd n < m) (h2 : m ∣ n) :
    lpnd n < sdiv n ∧ sdiv n ∣ n ∧ sdiv n ≤ m := by
  have hmem : sdiv n ∈ {d : ℕ | lpnd n < d ∧ d ∣ n} := Nat.sInf_mem ⟨m, h1, h2⟩
  exact ⟨hmem.1, hmem.2, Nat.sInf_le ⟨h1, h2⟩⟩

theorem OMA.L1 (n p m : ℕ) (hp : lpnd n = p) (h1 : p < m) (h2 : m ≤ p + 5) (h3 : 6 ≤ p)
    (hm : m ∣ n) : a n ≠ 6 := by
  obtain ⟨s1, s2, s3⟩ := OMA.sdiv_spec n m (by rw [hp]; exact h1) hm
  rw [hp] at s1
  unfold a
  rw [hp]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt s1
  rw [hj]
  have h : (p + j + 1) % p = j + 1 := by
    rw [Nat.add_assoc, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [h]
  omega

theorem OMA.small (n p : ℕ) (hp : lpnd n = p) (hpr : p.Prime) (h7 : 7 ≤ p) (h239 : p < 239)
    (hmin : ∀ q, q.Prime → q < p → q ∣ n) : a n ≠ 6 := by
  have hcases : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨ p = 83 ∨ p = 89 ∨ p = 97 ∨ p = 101 ∨ p = 103 ∨ p = 107 ∨ p = 109 ∨ p = 113 ∨ p = 127 ∨ p = 131 ∨ p = 137 ∨ p = 139 ∨ p = 149 ∨ p = 151 ∨ p = 157 ∨ p = 163 ∨ p = 167 ∨ p = 173 ∨ p = 179 ∨ p = 181 ∨ p = 191 ∨ p = 193 ∨ p = 197 ∨ p = 199 ∨ p = 211 ∨ p = 223 ∨ p = 227 ∨ p = 229 ∨ p = 233 := by
    interval_cases p <;> first | omega | exact absurd hpr (by norm_num)
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.L1 n 7 (2 * 5) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 5 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 11 (2 * 7) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 7 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 13 (2 * 7) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 7 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 17 (3 * 7) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 3 (by norm_num) (by norm_num)) (hmin 7 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 19 (3 * 7) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 3 (by norm_num) (by norm_num)) (hmin 7 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 23 (2 * 13) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 13 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 29 (2 * 3 * 5) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 3 (by norm_num) (by norm_num))) (hmin 5 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 31 (3 * 11) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 3 (by norm_num) (by norm_num)) (hmin 11 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 37 (2 * 19) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 19 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 41 (2 * 3 * 7) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 3 (by norm_num) (by norm_num))) (hmin 7 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 43 (2 * 23) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 23 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 47 (3 * 17) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 3 (by norm_num) (by norm_num)) (hmin 17 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 53 (5 * 11) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 5 (by norm_num) (by norm_num)) (hmin 11 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 59 (2 * 31) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 31 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 61 (2 * 31) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 31 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 67 (3 * 23) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 3 (by norm_num) (by norm_num)) (hmin 23 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 71 (2 * 37) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 37 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 73 (2 * 37) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 37 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 79 (2 * 41) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 41 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 83 (5 * 17) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 5 (by norm_num) (by norm_num)) (hmin 17 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 89 (7 * 13) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 7 (by norm_num) (by norm_num)) (hmin 13 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 97 (2 * 3 * 17) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 3 (by norm_num) (by norm_num))) (hmin 17 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 101 (2 * 3 * 17) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 3 (by norm_num) (by norm_num))) (hmin 17 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 103 (3 * 5 * 7) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 3 (by norm_num) (by norm_num)) (hmin 5 (by norm_num) (by norm_num))) (hmin 7 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 107 (2 * 5 * 11) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 5 (by norm_num) (by norm_num))) (hmin 11 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 109 (2 * 5 * 11) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 5 (by norm_num) (by norm_num))) (hmin 11 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 113 (2 * 3 * 19) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 3 (by norm_num) (by norm_num))) (hmin 19 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 127 (3 * 43) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 3 (by norm_num) (by norm_num)) (hmin 43 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 131 (7 * 19) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 7 (by norm_num) (by norm_num)) (hmin 19 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 137 (2 * 3 * 23) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 3 (by norm_num) (by norm_num))) (hmin 23 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 139 (3 * 47) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 3 (by norm_num) (by norm_num)) (hmin 47 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 149 (2 * 7 * 11) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 7 (by norm_num) (by norm_num))) (hmin 11 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 151 (2 * 7 * 11) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 7 (by norm_num) (by norm_num))) (hmin 11 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 157 (2 * 79) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 79 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 163 (3 * 5 * 11) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 3 (by norm_num) (by norm_num)) (hmin 5 (by norm_num) (by norm_num))) (hmin 11 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 167 (2 * 5 * 17) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 5 (by norm_num) (by norm_num))) (hmin 17 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 173 (2 * 3 * 29) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 3 (by norm_num) (by norm_num))) (hmin 29 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 179 (2 * 7 * 13) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 7 (by norm_num) (by norm_num))) (hmin 13 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 181 (2 * 7 * 13) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 7 (by norm_num) (by norm_num))) (hmin 13 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 191 (2 * 97) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 97 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 193 (2 * 97) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 97 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 197 (3 * 67) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 3 (by norm_num) (by norm_num)) (hmin 67 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 199 (3 * 67) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 3 (by norm_num) (by norm_num)) (hmin 67 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 211 (3 * 71) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 3 (by norm_num) (by norm_num)) (hmin 71 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 223 (2 * 113) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 113 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 227 (2 * 5 * 23) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 5 (by norm_num) (by norm_num))) (hmin 23 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 229 (2 * 5 * 23) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num)) (hmin 5 (by norm_num) (by norm_num))) (hmin 23 (by norm_num) (by norm_num)))
  · exact OMA.L1 n 233 (5 * 47) hp (by norm_num) (by norm_num) (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 5 (by norm_num) (by norm_num)) (hmin 47 (by norm_num) (by norm_num)))

theorem OMA.prim_dvd (n p : ℕ) (h : 239 ≤ p) (hmin : ∀ q, q.Prime → q < p → q ∣ n) :
    primorial 238 ∣ n := by
  unfold primorial
  apply Finset.prod_primes_dvd
  · intro q hq
    exact Nat.prime_iff.mp (Finset.mem_filter.mp hq).2
  · intro q hq
    have h1 := Finset.mem_filter.mp hq
    have h2 := Finset.mem_range.mp h1.1
    exact hmin q h1.2 (by omega)

theorem OMA.d245 (d : ℕ) (h1 : 239 < d) (h2 : d ≤ 2 * 3 * 41) (h3 : d % 239 = 6) : d = 245 := by
  omega

theorem OMA.lower (n : ℕ) (hn : 3 ≤ n) (ha : a n = 6) : 7 * primorial 238 ≤ n := by
  have hn0 : 0 < n := by omega
  obtain ⟨hpr, hnd, hmin⟩ := OMA.lpnd_spec n hn0
  generalize hp : lpnd n = p at hpr hnd hmin
  rcases Nat.lt_or_ge p 7 with h7 | h7
  · exfalso
    have hp6 : p ≠ 6 := by
      rintro rfl
      exact absurd hpr (by norm_num)
    have hlt : a n < p := by
      unfold a
      rw [hp]
      exact Nat.mod_lt _ hpr.pos
    omega
  rcases Nat.lt_or_ge p 239 with h239 | h239
  · exact absurd ha (OMA.small n p hp hpr h7 h239 hmin)
  have hQ : primorial 238 ∣ n := OMA.prim_dvd n p h239 hmin
  rcases Nat.eq_or_lt_of_le h239 with h | h
  · subst h
    have h246 : 2 * 3 * 41 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (hmin 2 (by norm_num) (by norm_num))
        (hmin 3 (by norm_num) (by norm_num))) (hmin 41 (by norm_num) (by norm_num))
    obtain ⟨s1, s2, s3⟩ := OMA.sdiv_spec n (2 * 3 * 41) (by rw [hp]; norm_num) h246
    rw [hp] at s1
    unfold a at ha
    rw [hp] at ha
    have hs : sdiv n = 245 := OMA.d245 _ s1 s3 ha
    rw [hs] at s2
    have h49 : 49 ∣ n := dvd_trans (by norm_num) s2
    have hl := Nat.lcm_dvd hQ h49
    rw [OMA.prim] at hl ⊢
    have hlcm : Nat.lcm 4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029464270 49 = 7 * 4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029464270 := by norm_num
    rw [hlcm] at hl
    exact Nat.le_of_dvd hn0 hl
  · have h239d : 239 ∣ n := hmin 239 (by norm_num) h
    have hl := Nat.lcm_dvd hQ h239d
    rw [OMA.prim] at hl ⊢
    have hlcm : Nat.lcm 4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029464270 239 = 239 * 4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029464270 := by norm_num
    rw [hlcm] at hl
    exact le_trans (Nat.mul_le_mul_right _ (by norm_num)) (Nat.le_of_dvd hn0 hl)

theorem OMA.dvd_prim (q : ℕ) (hq : q.Prime) (h : q < 239) : q ∣ primorial 238 := by
  unfold primorial
  exact Finset.dvd_prod_of_mem (fun p => p)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩)

theorem OMA.af : a (7 * primorial 238) = 6 := by
  have hpos : 0 < 7 * primorial 238 := by
    have := primorial_pos 238
    omega
  obtain ⟨hpr, hnd, hmin⟩ := OMA.lpnd_spec (7 * primorial 238) hpos
  have hle : lpnd (7 * primorial 238) ≤ 239 := by
    unfold lpnd
    apply Nat.sInf_le
    refine ⟨by norm_num, ?_⟩
    rw [OMA.prim]
    norm_num
  have hge : 239 ≤ lpnd (7 * primorial 238) := by
    by_contra hlt
    apply hnd
    exact Dvd.dvd.mul_left (OMA.dvd_prim _ hpr (by omega)) 7
  have hp : lpnd (7 * primorial 238) = 239 := by omega
  have h245 : 245 ∣ 7 * primorial 238 := by
    rw [OMA.prim]
    norm_num
  obtain ⟨s1, s2, s3⟩ := OMA.sdiv_spec (7 * primorial 238) 245 (by rw [hp]; norm_num) h245
  rw [hp] at s1
  have hs : sdiv (7 * primorial 238) = 245 := by
    generalize sdiv (7 * primorial 238) = d at s1 s2 s3
    rw [OMA.prim] at s2
    interval_cases d <;> first | rfl | exact absurd s2 (by norm_num)
  unfold a
  rw [hs, hp]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a245690.main) := by
  intro h
  have hleast : IsLeast {n | 3 ≤ n ∧ a n = 6} (7 * primorial 238) :=
    ⟨⟨by have := primorial_pos 238; omega, OMA.af⟩, fun n hn => OMA.lower n hn.1 hn.2⟩
  obtain ⟨⟨m, hm⟩, _⟩ := h 6 (by norm_num) _ hleast
  rcases Nat.lt_or_ge m 239 with hlt | hge
  · have h1 : primorial m ≤ primorial 238 := primorial_mono (by omega)
    have h2 := primorial_pos 238
    omega
  · have h1 : 239 ∣ primorial m := by
      unfold primorial
      exact Finset.dvd_prod_of_mem (fun p => p)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by norm_num⟩)
    rw [← hm, OMA.prim] at h1
    exact absurd h1 (by norm_num)
