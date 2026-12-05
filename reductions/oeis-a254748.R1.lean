import OMAStatements.S_oeis_a254748
import Mathlib

/-! Reduction oeis-a254748.R1 of A254748: perfect numbers have no superdivisor.

Write `d = n / k` for a divisor `k` of `n > 1`. Proved here, for every `n > 1` (perfect or not):
`d = 1` is never a superdivisor quotient (it would force `n + 1 ∣ 2`), and an even `d` never is
(modulo `d + n`, where `n ≡ -d`, the first and third conditions give `d + n ∣ 2 d`, hence `d = n`,
and then `2 n ∣ n ^ n + n` fails for even `n`). Also proved: for `n = 2^(p-1) (2^p - 1)` with
`q = 2^p - 1` prime, the only odd divisor `d > 1` is `q`, and it is not a superdivisor quotient:
for odd `p` put `x = 2^(p-1)`, `M = x + 1`; then `M ∣ q + n`, `q ≡ -3`, `n ≡ 3 (mod M)`, and the
conditions give `3^x ≡ 3 (mod M)`, so the Jacobi symbol satisfies `(3|M)^x = (3|M)`, while
quadratic reciprocity (`M ≡ 1 mod 4`, `M ≡ 2 mod 3`) gives `(3|M) = -1` and `x` is even.
What remains: `H1`, that there is no odd perfect number (this is forced: for odd `n` the divisor
`k = 1` is always a superdivisor), and `H2`, the Euclid-Euler theorem for even perfect numbers. -/

namespace OMA.R_oeis_a254748_R1

/-- There is no odd perfect number. -/
def H1 : Prop := ∀ n : ℕ, OMA.S_oeis_a254748.IsPerfect n → Even n

/-- Euclid-Euler: an even perfect number is `2^(p-1) (2^p - 1)` with `2^p - 1` prime. -/
def H2 : Prop := ∀ n : ℕ, OMA.S_oeis_a254748.IsPerfect n → Even n →
  ∃ p : ℕ, (2 ^ p - 1).Prime ∧ n = 2 ^ (p - 1) * (2 ^ p - 1)

lemma not_one (n : ℕ) (hn : 1 < n) (h2 : (1 + n) ∣ 1 ^ n + 1) : False := by
  have h : 1 + n ≤ 1 ^ n + 1 := Nat.le_of_dvd (by positivity) h2
  simp at h
  omega

lemma two_mul_dvd (n d : ℕ) (hd : Even d) (h1 : (d + n) ∣ d ^ d + n) (h3 : (d + n) ∣ n ^ d + d) :
    (d + n) ∣ 2 * d := by
  have e1 : ((d : ℤ) + n) ∣ (d : ℤ) ^ d + n := by exact_mod_cast h1
  have e3 : ((d : ℤ) + n) ∣ (n : ℤ) ^ d + d := by exact_mod_cast h3
  have e0 : ((n : ℤ) - (-(d : ℤ))) ∣ (n : ℤ) ^ d - (-(d : ℤ)) ^ d := sub_dvd_pow_sub_pow _ _ _
  rw [Even.neg_pow hd] at e0
  have e0' : ((d : ℤ) + n) ∣ (n : ℤ) ^ d - (d : ℤ) ^ d := by
    have : (n : ℤ) - (-(d : ℤ)) = (d : ℤ) + n := by ring
    rwa [this] at e0
  have key : ((d : ℤ) + n) ∣ 2 * (d : ℤ) := by
    have h := dvd_add (dvd_sub (dvd_sub e3 e0') e1) (dvd_refl ((d : ℤ) + n))
    have : (n : ℤ) ^ d + d - ((n : ℤ) ^ d - (d : ℤ) ^ d) - ((d : ℤ) ^ d + n) + ((d : ℤ) + n)
        = 2 * (d : ℤ) := by ring
    rwa [this] at h
  exact_mod_cast key

lemma not_even (n d : ℕ) (hn : 1 < n) (hdn : d ∣ n) (hd0 : 0 < d) (hd : Even d)
    (h1 : (d + n) ∣ d ^ d + n) (h3 : (d + n) ∣ n ^ d + d) : False := by
  have h2d := two_mul_dvd n d hd h1 h3
  have hle : d + n ≤ 2 * d := Nat.le_of_dvd (by omega) h2d
  have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
  have hdn' : d = n := by omega
  subst hdn'
  obtain ⟨j, hj⟩ := hd
  have hpow : (d + d) ∣ d ^ d := by
    have hsplit : d ^ d = d * d ^ (d - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h2 : 2 ∣ d ^ (d - 1) := by
      have : 2 ∣ d := ⟨j, by omega⟩
      exact dvd_pow this (by omega)
    obtain ⟨c, hc⟩ := h2
    rw [hsplit, hc]
    exact ⟨c, by ring⟩
  have hdd : (d + d) ∣ d := (Nat.dvd_add_right hpow).mp h1
  have := Nat.le_of_dvd (by omega) hdd
  omega

lemma jac_three (x : ℕ) (hx4 : x % 4 = 0) (hx3 : x % 3 = 1) :
    jacobiSym 3 (x + 1) = -1 := by
  have hrec : jacobiSym ((x + 1 : ℕ) : ℤ) 3 = jacobiSym ((3 : ℕ) : ℤ) (x + 1) :=
    jacobiSym.quadratic_reciprocity_one_mod_four (by omega) (by decide)
  have h3 : jacobiSym ((x + 1 : ℕ) : ℤ) 3 = -1 := by
    rw [jacobiSym.mod_left]
    have h2 : (((x + 1 : ℕ) : ℤ) % ((3 : ℕ) : ℤ)) = 2 := by omega
    rw [h2]
    first | decide | norm_num | rfl
  have h4 : jacobiSym ((3 : ℕ) : ℤ) (x + 1) = -1 := by rw [← hrec]; exact h3
  simpa using h4

lemma mers (x q : ℕ) (hq : q + 1 = 2 * x) (hx4 : x % 4 = 0) (hx3 : x % 3 = 1)
    (c1 : q + x * q ∣ q ^ q + x * q) (c2 : q + x * q ∣ q ^ (x * q) + q) : False := by
  have hM : (x + 1) ∣ q + x * q := ⟨q, by ring⟩
  have z1 : ((q ^ q + x * q : ℕ) : ZMod (x + 1)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hM.trans c1)
  have z2 : ((q ^ (x * q) + q : ℕ) : ZMod (x + 1)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hM.trans c2)
  have hx : (x : ZMod (x + 1)) = -1 := by
    have h : ((x + 1 : ℕ) : ZMod (x + 1)) = 0 := ZMod.natCast_self _
    push_cast at h
    linear_combination h
  have hqz : (q : ZMod (x + 1)) = -3 := by
    have h : ((q + 1 : ℕ) : ZMod (x + 1)) = ((2 * x : ℕ) : ZMod (x + 1)) := by rw [hq]
    push_cast at h
    linear_combination h + 2 * hx
  push_cast at z1 z2
  rw [hqz, hx] at z1
  rw [hqz] at z2
  have hqodd : Odd q := by rw [Nat.odd_iff]; omega
  have hxeven : Even x := by rw [Nat.even_iff]; omega
  rw [Odd.neg_pow hqodd] at z1
  rw [Even.neg_pow (hxeven.mul_right q)] at z2
  have e1 : (3 : ZMod (x + 1)) ^ q = 3 := by linear_combination -z1
  have e2 : (3 : ZMod (x + 1)) ^ (x * q) = 3 := by linear_combination z2
  have e3 : (3 : ZMod (x + 1)) ^ x = 3 := by
    rw [mul_comm, pow_mul, e1] at e2
    exact e2
  have hmod : ((3 : ℤ) ^ x) % ((x + 1 : ℕ) : ℤ) = 3 % ((x + 1 : ℕ) : ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    push_cast
    exact e3
  have hJ : jacobiSym ((3 : ℤ) ^ x) (x + 1) = jacobiSym 3 (x + 1) := by
    rw [jacobiSym.mod_left ((3 : ℤ) ^ x) (x + 1), hmod, ← jacobiSym.mod_left]
  rw [jacobiSym.pow_left, jac_three x hx4 hx3, Even.neg_one_pow hxeven] at hJ
  norm_num at hJ

lemma mersenne_case (p d : ℕ) (hprime : (2 ^ p - 1).Prime) (hd : d ∣ 2 ^ (p - 1) * (2 ^ p - 1))
    (ho : Odd d) (hd1 : 1 < d)
    (c1 : d + 2 ^ (p - 1) * (2 ^ p - 1) ∣ d ^ d + 2 ^ (p - 1) * (2 ^ p - 1))
    (c2 : d + 2 ^ (p - 1) * (2 ^ p - 1) ∣ d ^ (2 ^ (p - 1) * (2 ^ p - 1)) + d) : False := by
  have hc2 : Nat.Coprime d 2 := by
    first
      | exact Nat.coprime_two_right_iff_odd.mpr ho
      | exact ho.coprime_two_right
      | (rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
         rcases ho with ⟨t, rfl⟩
         omega)
  have hc : Nat.Coprime d (2 ^ (p - 1)) := Nat.Coprime.pow_right _ hc2
  have hdq : d ∣ 2 ^ p - 1 := by
    first
      | exact hc.dvd_of_dvd_mul_left hd
      | exact (Nat.Coprime.dvd_mul_left hc).mp hd
      | exact hc.dvd_of_dvd_mul_right hd
  have hdeq : d = 2 ^ p - 1 :=
    ((Nat.Prime.eq_one_or_self_of_dvd hprime d hdq).resolve_left (by omega))
  subst hdeq
  rcases Nat.even_or_odd' p with ⟨j, rfl | rfl⟩
  · -- p = 2 j
    rcases j with _ | _ | j
    · norm_num at hprime
    · norm_num at c1
    · have hdv : 2 ^ (j + 2) - 1 ∣ 2 ^ (2 * (j + 2)) - 1 := by
        have hsq0 : 2 ^ (2 * (j + 2)) = 2 ^ (j + 2) * 2 ^ (j + 2) := by ring
        have hpos0 : 0 < 2 ^ (j + 2) := by positivity
        obtain ⟨c, hc⟩ : ∃ c, 2 ^ (j + 2) = c + 1 := ⟨2 ^ (j + 2) - 1, by omega⟩
        rw [hsq0, hc]
        refine ⟨c + 2, ?_⟩
        have e : (c + 1) * (c + 1) = (c + 1 - 1) * (c + 2) + 1 := by
          simp only [Nat.add_sub_cancel]
          ring
        omega
      have h4 : 4 ≤ 2 ^ (j + 2) := by
        have : 2 ^ 2 ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      have hsq : 2 ^ (2 * (j + 2)) = 2 ^ (j + 2) * 2 ^ (j + 2) := by ring
      rcases Nat.Prime.eq_one_or_self_of_dvd hprime _ hdv with h | h
      · omega
      · rw [hsq] at h
        have hlt : 2 ^ (j + 2) < 2 ^ (j + 2) * 2 ^ (j + 2) := by nlinarith
        obtain ⟨b, hb⟩ : ∃ b, b = 2 ^ (j + 2) * 2 ^ (j + 2) := ⟨_, rfl⟩
        rw [← hb] at h hlt
        omega
  · -- p = 2 j + 1
    rcases j with _ | j
    · norm_num at hprime
    · have hp1 : 2 * (j + 1) + 1 - 1 = 2 * (j + 1) := by omega
      rw [hp1] at c1 c2
      have hpos : 0 < 2 ^ (2 * (j + 1)) := by positivity
      have hpow : 2 ^ (2 * (j + 1) + 1) = 2 * 2 ^ (2 * (j + 1)) := by ring
      have hx4 : 2 ^ (2 * (j + 1)) % 4 = 0 := by
        have : 2 ^ (2 * (j + 1)) = 4 * 2 ^ (2 * j) := by ring
        rw [this]
        exact Nat.mul_mod_right 4 _
      have hx3 : 2 ^ (2 * (j + 1)) % 3 = 1 := by
        rw [pow_mul, Nat.pow_mod]
        norm_num
      exact mers (2 ^ (2 * (j + 1))) (2 ^ (2 * (j + 1) + 1) - 1) (by omega) hx4 hx3 c1 c2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254748.main := by
  intro h1 h2 n hperf k hk hsup
  have hn : 1 < n := hperf.1
  have hkn : k ∣ n := Nat.dvd_of_mem_divisors hk
  have hdn : n / k ∣ n := Nat.div_dvd_of_dvd hkn
  have hd0 : 0 < n / k :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hkn) (Nat.pos_of_dvd_of_pos hkn (by omega))
  obtain ⟨c1, c2, c3⟩ := hsup
  have heven : Even n := h1 n hperf
  rcases Nat.even_or_odd (n / k) with he | ho
  · exact not_even n (n / k) hn hdn hd0 he c1 c3
  · by_cases hone : n / k = 1
    · rw [hone] at c2
      exact not_one n hn c2
    · obtain ⟨p, hprime, hnp⟩ := h2 n hperf heven
      have hd1 : 1 < n / k := by omega
      obtain ⟨d, hd⟩ : ∃ d, d = n / k := ⟨_, rfl⟩
      rw [← hd] at hdn ho hd1 c1 c2
      subst hnp
      exact mersenne_case p d hprime hdn ho hd1 c1 c2

end OMA.R_oeis_a254748_R1
