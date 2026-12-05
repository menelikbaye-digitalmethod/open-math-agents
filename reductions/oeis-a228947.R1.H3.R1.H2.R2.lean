import OMAReductions.R_oeis_a228947_R1_H3_R1
import Mathlib

-- Reduction oeis-a228947.R1.H3.R1.H2.R2 of step oeis-a228947.R1.H3.R1.H2
-- Credit: @yavarb

/-!
# A228947, step R1.H3.R1.H2 (3 ∤ m): no solution with exactly four prime factors

For odd `m` with `3 ∤ m` and exactly four prime factors, `σ(m^2) ≠ m^2 + φ(m^2)` (`omega4_no3`).
Iannucci (J. Integer Seq. 20 (2017), Article 17.6.2) proves that a solution needs at least four
prime factors; this closes four when `3 ∤ m`.

Proof. Write `m = p^a q^b r^c s^d` with `p < q < r < s`, all at least `5`, and `x = p^(2a-1)` etc.
The equation becomes `∏ (p² x - 1) = Φ (R + Φ) x y z w` with `R = pqrs`, `Φ = ∏ (p - 1)`
(`four_primes_eq`). Since `x ≥ p` etc., `Φ (R + Φ) < R²` and `∏ (p³ - 1) ≤ R Φ (R + Φ)` (`window`).
These force `p = 5`, `q = 7`, `r ∈ {11, 13, 17}` and leave sixteen prime sets
`(5,7,11,s)` with `61 ≤ s ≤ 113`, `(5,7,13,37)`, `(5,7,13,41)`, `(5,7,17,23)` (`p_eq_five` to
`s_cases_17`). In each set a finite case tree on the exponents ends in 51 leaves, each closed by a
numerical certificate through `leaf_gt` / `leaf_lt` (`no_sol_*`); all exponents are at most 3.
The search was found by exact rational computation (Fable 5.2) and reproduced independently.

What is left for `3 ∤ m`: exactly five prime factors (`H1`) and six or more (`H2`), each with a
prime factor `≡ 1 (mod 3)` as in the step. For five, a size search excludes every prime set except
sixteen unbounded families (the sets above with a fifth, large prime).

Lemmas written by Qwen 3.8 Flash workers on the owner's server, orchestrated by Claude Code
(claude-opus-5-5); the case analysis was found with Claude Fable 5.2. The integer substitution
and ratio style follow the merged proof of step `oeis-a228947.R1.H2` (three prime factors).
-/

namespace OMA.R_oeis_a228947_R1_H3_R1_H2_R2

def H1 : Prop := ∀ m : ℕ, Odd m → m.primeFactors.card = 5 → ¬ 3 ∣ m →
    (∃ p ∈ m.primeFactors, p % 3 = 1) →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

def H2 : Prop := ∀ m : ℕ, Odd m → 6 ≤ m.primeFactors.card → ¬ 3 ∣ m →
    (∃ p ∈ m.primeFactors, p % 3 = 1) →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

namespace AuxV1
lemma leaf_gt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : u1 * x1 ≤ a1 * v1) (h2 : u2 * x2 ≤ a2 * v2) (h3 : u3 * x3 ≤ a3 * v3) (h4 : u4 * x4 ≤ a4 * v4)
    (hnum : C * (v1 * v2 * v3 * v4) < u1 * u2 * u3 * u4)
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  -- each factor u_i * x_i is nonnegative, and hence so is a_i * v_i
  have p1 : 0 ≤ u1 * x1 := mul_nonneg hu1 (le_of_lt hx1)
  have p2 : 0 ≤ u2 * x2 := mul_nonneg hu2 (le_of_lt hx2)
  have p3 : 0 ≤ u3 * x3 := mul_nonneg hu3 (le_of_lt hx3)
  have p4 : 0 ≤ u4 * x4 := mul_nonneg hu4 (le_of_lt hx4)
  have q1 : 0 ≤ a1 * v1 := le_trans p1 h1
  have q2 : 0 ≤ a2 * v2 := le_trans p2 h2
  have q3 : 0 ≤ a3 * v3 := le_trans p3 h3
  have q4 : 0 ≤ a4 * v4 := le_trans p4 h4
  -- growing products, needed as side-conditions of `mul_le_mul`
  have P2 : 0 ≤ (u1 * x1) * (u2 * x2) := mul_nonneg p1 p2
  have Q2 : 0 ≤ (a1 * v1) * (a2 * v2) := mul_nonneg q1 q2
  have P3 : 0 ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) := mul_nonneg P2 p3
  have Q3 : 0 ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) := mul_nonneg Q2 q3
  -- multiply the four inequalities  (mul_le_mul h₁ h₂ takes proofs of 0 ≤ c and 0 ≤ b)
  have h12 : (u1 * x1) * (u2 * x2) ≤ (a1 * v1) * (a2 * v2) := mul_le_mul h1 h2 p2 q1
  have h123 : (u1 * x1) * (u2 * x2) * (u3 * x3) ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) :=
    mul_le_mul h12 h3 p3 Q2
  have h1234 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) ≤
      (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := mul_le_mul h123 h4 p4 Q3
  have key : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        = (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) := by ring
      _ ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := h1234
      _ = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  -- substitute heq and cancel the positive factor x1*x2*x3*x4
  have hx : 0 < x1 * x2 * x3 * x4 := by positivity
  have hcontra : (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) <
      (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := mul_lt_mul_of_pos_right hnum hx
  have hge : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        ≤ (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := key
      _ = (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) := by rw [heq]
      _ = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hge)
end AuxV1

namespace AuxV1b
lemma leaf_lt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : a1 * v1 ≤ u1 * x1) (h2 : a2 * v2 ≤ u2 * x2) (h3 : a3 * v3 ≤ u3 * x3) (h4 : a4 * v4 ≤ u4 * x4)
    (hnum : u1 * u2 * u3 * u4 < C * (v1 * v2 * v3 * v4))
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have e1 : 0 ≤ a1 * v1 := mul_nonneg ha1 hv1.le
  have e2 : 0 ≤ a2 * v2 := mul_nonneg ha2 hv2.le
  have e3 : 0 ≤ a3 * v3 := mul_nonneg ha3 hv3.le
  have e4 : 0 ≤ a4 * v4 := mul_nonneg ha4 hv4.le
  have p1 : 0 ≤ u1 * x1 := le_trans e1 h1
  have p2 : 0 ≤ u2 * x2 := le_trans e2 h2
  have p3 : 0 ≤ u3 * x3 := le_trans e3 h3
  have p4 : 0 ≤ u4 * x4 := le_trans e4 h4
  have h12 : (a1 * v1) * (a2 * v2) ≤ (u1 * x1) * (u2 * x2) :=
    le_trans (mul_le_mul_of_nonneg_right h1 e2) (mul_le_mul_of_nonneg_left h2 p1)
  have h123 : (a1 * v1) * (a2 * v2) * (a3 * v3) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) :=
    le_trans (mul_le_mul_of_nonneg_right h12 e3)
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg p1 p2))
  have h1234 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) :=
    le_trans (mul_le_mul_of_nonneg_right h123 e4)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg p1 p2) p3))
  have key1 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have key2 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) = (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := by ring
  rw [key1, key2] at h1234
  rw [heq] at h1234
  have key3 : (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  rw [key3] at h1234
  have hX : 0 < x1 * x2 * x3 * x4 := by positivity
  have hCV : C * (v1 * v2 * v3 * v4) ≤ u1 * u2 * u3 * u4 :=
    le_of_mul_le_mul_right h1234 hX
  linarith
end AuxV1b

namespace AuxV2
open ArithmeticFunction

/-- `σ (p ^ k) (p - 1) + 1 = p ^ (k + 1)`. -/
lemma sigma_pp (p k : ℕ) (hp : p.Prime) : sigma 1 (p ^ k) * (p - 1) + 1 = p ^ (k + 1) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_mul_add (p - 1) (k + 1)
  rwa [Nat.sub_add_cancel hp.one_le] at h

lemma four_primes_eq {p q r s a b c d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h : ArithmeticFunction.sigma 1 ((p ^ a * q ^ b * r ^ c * s ^ d) ^ 2) =
      (p ^ a * q ^ b * r ^ c * s ^ d) ^ 2 + Nat.totient ((p ^ a * q ^ b * r ^ c * s ^ d) ^ 2)) :
    ∃ x y z w : ℤ, (∃ k : ℕ, x = (p : ℤ) ^ (2 * k + 1)) ∧ (∃ k : ℕ, y = (q : ℤ) ^ (2 * k + 1)) ∧
      (∃ k : ℕ, z = (r : ℤ) ^ (2 * k + 1)) ∧ (∃ k : ℕ, w = (s : ℤ) ^ (2 * k + 1)) ∧
      ((p : ℤ) ^ 2 * x - 1) * ((q : ℤ) ^ 2 * y - 1) * ((r : ℤ) ^ 2 * z - 1) * ((s : ℤ) ^ 2 * w - 1) =
      ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) *
        ((p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) + ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) * (x * y * z * w) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have e1 : (p ^ (a' + 1) * q ^ (b' + 1) * r ^ (c' + 1) * s ^ (d' + 1)) ^ 2 =
      p ^ (2 * a' + 2) * q ^ (2 * b' + 2) * r ^ (2 * c' + 2) * s ^ (2 * d' + 2) := by ring
  rw [e1] at h
  have hpq' : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hpr' : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hpr
  have hps' : Nat.Coprime p s := (Nat.coprime_primes hp hs).mpr hps
  have hqr' : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  have hqs' : Nat.Coprime q s := (Nat.coprime_primes hq hs).mpr hqs
  have hrs' : Nat.Coprime r s := (Nat.coprime_primes hr hs).mpr hrs
  have hc1 : Nat.Coprime (p ^ (2 * a' + 2)) (q ^ (2 * b' + 2)) := Nat.Coprime.pow _ _ hpq'
  have hc2 : Nat.Coprime (p ^ (2 * a' + 2) * q ^ (2 * b' + 2)) (r ^ (2 * c' + 2)) :=
    Nat.Coprime.mul_left (Nat.Coprime.pow _ _ hpr') (Nat.Coprime.pow _ _ hqr')
  have hc3 : Nat.Coprime (p ^ (2 * a' + 2) * q ^ (2 * b' + 2) * r ^ (2 * c' + 2)) (s ^ (2 * d' + 2)) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow _ _ hps') (Nat.Coprime.pow _ _ hqs'))
      (Nat.Coprime.pow _ _ hrs')
  have hsp := sigma_pp p (2 * a' + 2) hp
  have hsq := sigma_pp q (2 * b' + 2) hq
  have hsr := sigma_pp r (2 * c' + 2) hr
  have hss := sigma_pp s (2 * d' + 2) hs
  rw [isMultiplicative_sigma.map_mul_of_coprime hc3, isMultiplicative_sigma.map_mul_of_coprime hc2,
    isMultiplicative_sigma.map_mul_of_coprime hc1,
    Nat.totient_mul hc3, Nat.totient_mul hc2, Nat.totient_mul hc1,
    Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hq (by omega),
    Nat.totient_prime_pow hr (by omega), Nat.totient_prime_pow hs (by omega)] at h
  have ex1 : 2 * a' + 2 - 1 = 2 * a' + 1 := by omega
  have ex2 : 2 * b' + 2 - 1 = 2 * b' + 1 := by omega
  have ex3 : 2 * c' + 2 - 1 = 2 * c' + 1 := by omega
  have ex4 : 2 * d' + 2 - 1 = 2 * d' + 1 := by omega
  rw [ex1, ex2, ex3, ex4] at h
  have hp1 : p ^ (2 * a' + 2) = p * p ^ (2 * a' + 1) := by ring
  have hq1 : q ^ (2 * b' + 2) = q * q ^ (2 * b' + 1) := by ring
  have hr1 : r ^ (2 * c' + 2) = r * r ^ (2 * c' + 1) := by ring
  have hz1 : s ^ (2 * d' + 2) = s * s ^ (2 * d' + 1) := by ring
  rw [hp1, hq1, hr1, hz1] at h
  have hp3 : p ^ (2 * a' + 2 + 1) = p ^ 2 * p ^ (2 * a' + 1) := by ring
  have hq3 : q ^ (2 * b' + 2 + 1) = q ^ 2 * q ^ (2 * b' + 1) := by ring
  have hr3 : r ^ (2 * c' + 2 + 1) = r ^ 2 * r ^ (2 * c' + 1) := by ring
  have hz3 : s ^ (2 * d' + 2 + 1) = s ^ 2 * s ^ (2 * d' + 1) := by ring
  rw [hp3] at hsp
  rw [hq3] at hsq
  rw [hr3] at hsr
  rw [hz3] at hss
  rw [← hp1, ← hq1, ← hr1, ← hz1] at h
  zify [hp.one_le, hq.one_le, hr.one_le, hs.one_le] at h hsp hsq hsr hss
  refine ⟨(p : ℤ) ^ (2 * a' + 1), (q : ℤ) ^ (2 * b' + 1), (r : ℤ) ^ (2 * c' + 1),
    (s : ℤ) ^ (2 * d' + 1), ⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩, ⟨d', rfl⟩, ?_⟩
  have he1 : ((p : ℤ) ^ 2 * (p : ℤ) ^ (2 * a' + 1) - 1) =
      (sigma 1 (p ^ (2 * a' + 2)) : ℤ) * ((p : ℤ) - 1) := by rw [← hsp]; ring
  have he2 : ((q : ℤ) ^ 2 * (q : ℤ) ^ (2 * b' + 1) - 1) =
      (sigma 1 (q ^ (2 * b' + 2)) : ℤ) * ((q : ℤ) - 1) := by rw [← hsq]; ring
  have he3 : ((r : ℤ) ^ 2 * (r : ℤ) ^ (2 * c' + 1) - 1) =
      (sigma 1 (r ^ (2 * c' + 2)) : ℤ) * ((r : ℤ) - 1) := by rw [← hsr]; ring
  have he4 : ((s : ℤ) ^ 2 * (s : ℤ) ^ (2 * d' + 1) - 1) =
      (sigma 1 (s ^ (2 * d' + 2)) : ℤ) * ((s : ℤ) - 1) := by rw [← hss]; ring
  have h1 : ((p : ℤ) ^ 2 * (p : ℤ) ^ (2 * a' + 1) - 1) *
      ((q : ℤ) ^ 2 * (q : ℤ) ^ (2 * b' + 1) - 1) *
      ((r : ℤ) ^ 2 * (r : ℤ) ^ (2 * c' + 1) - 1) *
      ((s : ℤ) ^ 2 * (s : ℤ) ^ (2 * d' + 1) - 1) =
      ((sigma 1 (p ^ (2 * a' + 2)) : ℤ) * (sigma 1 (q ^ (2 * b' + 2)) : ℤ) *
        (sigma 1 (r ^ (2 * c' + 2)) : ℤ) * (sigma 1 (s ^ (2 * d' + 2)) : ℤ)) *
      ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) := by
    rw [he1, he2, he3, he4]
    ring
  rw [h1, h]
  ring
end AuxV2

namespace AuxV3
lemma card_four_sorted (S : Finset ℕ) (h : S.card = 4) :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ S = {a, b, c, d} := by
  classical
  have hlen : (S.sort (· ≤ ·)).length = 4 := by rwa [Finset.length_sort]
  obtain ⟨a, b, c, d, hlist⟩ := List.length_eq_four.mp hlen
  have hs : List.SortedLT [a, b, c, d] := by
    have := Finset.sortedLT_sort S
    rwa [hlist] at this
  have h1 : a < b := hs (by decide : (0 : Fin 4) < 1)
  have h2 : b < c := hs (by decide : (1 : Fin 4) < 2)
  have h3 : c < d := hs (by decide : (2 : Fin 4) < 3)
  refine ⟨a, b, c, d, h1, h2, h3, ?_⟩
  have hto : (S.sort (· ≤ ·)).toFinset = ({a, b, c, d} : Finset ℕ) := by rw [hlist]; simp
  rw [← hto, Finset.sort_toFinset]
end AuxV3

namespace AuxV4
lemma prod4_le (a b c d A B C D : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : a ≤ A) (h2 : b ≤ B) (h3 : c ≤ C) (h4 : d ≤ D) : a * b * c * d ≤ A * B * C * D := by
  have hA : 0 ≤ A := le_trans ha h1
  have hB : 0 ≤ B := le_trans hb h2
  have hC : 0 ≤ C := le_trans hc h3
  have hD : 0 ≤ D := le_trans hd h4
  have hAB : a * b ≤ A * B := mul_le_mul h1 h2 hb hA
  have hCD : c * d ≤ C * D := mul_le_mul h3 h4 hd hC
  have hAB0 : 0 ≤ A * B := mul_nonneg hA hB
  have hCD0 : 0 ≤ c * d := mul_nonneg hc hd
  calc a * b * c * d = (a * b) * (c * d) := by ring
    _ ≤ (A * B) * (C * D) := mul_le_mul hAB hCD hCD0 hAB0
    _ = A * B * C * D := by ring

lemma prod4_lt (a b c d A B C D : ℤ) (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (h1 : a < A) (h2 : b ≤ B) (h3 : c ≤ C) (h4 : d ≤ D) : a * b * c * d < A * B * C * D := by
  have hC0 : 0 ≤ C := le_of_lt hC
  have hBCD : 0 < B * C * D := by positivity
  have hbc : b * c ≤ B * C := mul_le_mul h2 h3 hc hB.le
  have hcd : b * c * d ≤ B * C * D := mul_le_mul hbc h4 hd (mul_nonneg hB.le hC0)
  have h1' : a * (b * c * d) ≤ a * (B * C * D) := mul_le_mul_of_nonneg_left hcd ha
  have h2' : a * (B * C * D) < A * (B * C * D) := mul_lt_mul_of_pos_right h1 hBCD
  calc a * b * c * d = a * (b * c * d) := by ring
    _ ≤ a * (B * C * D) := h1'
    _ < A * (B * C * D) := h2'
    _ = A * B * C * D := by ring

/-- `2 ≤ t ≤ u` gives `2 ≤ t^2 * u`. -/
private lemma ge2_mul {t u : ℤ} (ht : (2 : ℤ) ≤ t) (hu : t ≤ u) : (2 : ℤ) ≤ t ^ 2 * u := by
  have ht0 : (0 : ℤ) ≤ t := by linarith
  have hsq : (0 : ℤ) ≤ t * t := by positivity
  have h4 : (4 : ℤ) ≤ t * t := by
    have : (2 : ℤ) * 2 ≤ t * t := mul_le_mul ht ht (by norm_num : (0 : ℤ) ≤ 2) ht0
    linarith
  have h8 : (8 : ℤ) ≤ (t * t) * t := mul_le_mul h4 ht (by norm_num : (0 : ℤ) ≤ 2) hsq
  have hstep : (t * t) * t ≤ (t * t) * u := mul_le_mul_of_nonneg_left hu hsq
  have e : t ^ 2 * u = (t * t) * u := by ring
  rw [e]
  linarith

/-- `1 ≤ t` gives `1 ≤ t^3`. -/
private lemma ge1_cube {t : ℤ} (h : (1 : ℤ) ≤ t) : (1 : ℤ) ≤ t ^ 3 := by
  have ht0 : (0 : ℤ) ≤ t := by linarith
  have hsq : (1 : ℤ) ≤ t * t := by
    have : (1 : ℤ) * 1 ≤ t * t := mul_le_mul h h (by norm_num : (0 : ℤ) ≤ (1 : ℤ)) ht0
    linarith
  have hsq0 : (0 : ℤ) ≤ t * t := by linarith
  have : (1 : ℤ) * 1 ≤ (t * t) * t :=
    mul_le_mul hsq h (by norm_num : (0 : ℤ) ≤ (1 : ℤ)) hsq0
  have e : t ^ 3 = (t * t) * t := by ring
  rw [e]
  linarith

lemma window (p q r s x y z w : ℤ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hx : p ≤ x) (hy : q ≤ y) (hz : r ≤ z) (hw : s ≤ w)
    (h : (p ^ 2 * x - 1) * (q ^ 2 * y - 1) * (r ^ 2 * z - 1) * (s ^ 2 * w - 1) =
      (p - 1) * (q - 1) * (r - 1) * (s - 1) *
        (p * q * r * s + (p - 1) * (q - 1) * (r - 1) * (s - 1)) * (x * y * z * w)) :
    ((p - 1) * (q - 1) * (r - 1) * (s - 1) * (p * q * r * s + (p - 1) * (q - 1) * (r - 1) * (s - 1)) < (p * q * r * s) ^ 2) ∧
    ((p ^ 3 - 1) * (q ^ 3 - 1) * (r ^ 3 - 1) * (s ^ 3 - 1) ≤
      p * q * r * s * ((p - 1) * (q - 1) * (r - 1) * (s - 1) * (p * q * r * s + (p - 1) * (q - 1) * (r - 1) * (s - 1)))) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  have hw0 : 0 < w := by linarith
  have hX : 0 < x * y * z * w := by positivity
  -- ---------- first inequality (w1) ----------
  have hP : p ^ 2 * x - 1 < p ^ 2 * x := by linarith
  have hQ : q ^ 2 * y - 1 ≤ q ^ 2 * y := by linarith
  have hR : r ^ 2 * z - 1 ≤ r ^ 2 * z := by linarith
  have hS : s ^ 2 * w - 1 ≤ s ^ 2 * w := by linarith
  have hP0 : 0 ≤ p ^ 2 * x - 1 := by linarith [ge2_mul hp hx]
  have hQ0 : 0 ≤ q ^ 2 * y - 1 := by linarith [ge2_mul hq hy]
  have hR0 : 0 ≤ r ^ 2 * z - 1 := by linarith [ge2_mul hr hz]
  have hS0 : 0 ≤ s ^ 2 * w - 1 := by linarith [ge2_mul hs hw]
  have hprod_lt : (p ^ 2 * x - 1) * (q ^ 2 * y - 1) * (r ^ 2 * z - 1) * (s ^ 2 * w - 1)
      < (p ^ 2 * x) * (q ^ 2 * y) * (r ^ 2 * z) * (s ^ 2 * w) :=
    prod4_lt _ _ _ _ _ _ _ _ hP0 hQ0 hR0 hS0
      (by positivity) (by positivity) (by positivity) hP hQ hR hS
  have hsplit : (p ^ 2 * x) * (q ^ 2 * y) * (r ^ 2 * z) * (s ^ 2 * w)
      = (p * q * r * s) ^ 2 * (x * y * z * w) := by ring
  rw [hsplit] at hprod_lt
  rw [h] at hprod_lt
  have hfirst : (p - 1) * (q - 1) * (r - 1) * (s - 1) *
      (p * q * r * s + (p - 1) * (q - 1) * (r - 1) * (s - 1)) < (p * q * r * s) ^ 2 :=
    lt_of_mul_lt_mul_right hprod_lt (le_of_lt hX)
  -- ---------- second inequality (w2) ----------
  have e1 : p * (p ^ 2 * x - 1) - (p ^ 3 - 1) * x = x - p := by ring
  have e2 : q * (q ^ 2 * y - 1) - (q ^ 3 - 1) * y = y - q := by ring
  have e3 : r * (r ^ 2 * z - 1) - (r ^ 3 - 1) * z = z - r := by ring
  have e4 : s * (s ^ 2 * w - 1) - (s ^ 3 - 1) * w = w - s := by ring
  have f1 : (p ^ 3 - 1) * x ≤ p * (p ^ 2 * x - 1) := by linarith
  have f2 : (q ^ 3 - 1) * y ≤ q * (q ^ 2 * y - 1) := by linarith
  have f3 : (r ^ 3 - 1) * z ≤ r * (r ^ 2 * z - 1) := by linarith
  have f4 : (s ^ 3 - 1) * w ≤ s * (s ^ 2 * w - 1) := by linarith
  have g1 : 0 ≤ (p ^ 3 - 1) * x :=
    mul_nonneg (sub_nonneg.mpr (ge1_cube (by linarith : (1 : ℤ) ≤ p))) (le_of_lt hx0)
  have g2 : 0 ≤ (q ^ 3 - 1) * y :=
    mul_nonneg (sub_nonneg.mpr (ge1_cube (by linarith : (1 : ℤ) ≤ q))) (le_of_lt hy0)
  have g3 : 0 ≤ (r ^ 3 - 1) * z :=
    mul_nonneg (sub_nonneg.mpr (ge1_cube (by linarith : (1 : ℤ) ≤ r))) (le_of_lt hz0)
  have g4 : 0 ≤ (s ^ 3 - 1) * w :=
    mul_nonneg (sub_nonneg.mpr (ge1_cube (by linarith : (1 : ℤ) ≤ s))) (le_of_lt hw0)
  have hprod_le : ((p ^ 3 - 1) * x) * ((q ^ 3 - 1) * y) * ((r ^ 3 - 1) * z) * ((s ^ 3 - 1) * w)
      ≤ (p * (p ^ 2 * x - 1)) * (q * (q ^ 2 * y - 1)) * (r * (r ^ 2 * z - 1)) *
        (s * (s ^ 2 * w - 1)) :=
    prod4_le _ _ _ _ _ _ _ _ g1 g2 g3 g4 f1 f2 f3 f4
  have hlhs : ((p ^ 3 - 1) * x) * ((q ^ 3 - 1) * y) * ((r ^ 3 - 1) * z) * ((s ^ 3 - 1) * w)
      = (p ^ 3 - 1) * (q ^ 3 - 1) * (r ^ 3 - 1) * (s ^ 3 - 1) * (x * y * z * w) := by ring
  have hrhs : (p * (p ^ 2 * x - 1)) * (q * (q ^ 2 * y - 1)) * (r * (r ^ 2 * z - 1)) *
      (s * (s ^ 2 * w - 1))
      = p * q * r * s *
        ((p ^ 2 * x - 1) * (q ^ 2 * y - 1) * (r ^ 2 * z - 1) * (s ^ 2 * w - 1)) := by ring
  rw [hlhs, hrhs] at hprod_le
  rw [h] at hprod_le
  have hrearr : p * q * r * s *
      ((p - 1) * (q - 1) * (r - 1) * (s - 1) *
        (p * q * r * s + (p - 1) * (q - 1) * (r - 1) * (s - 1)) * (x * y * z * w))
      = (p * q * r * s * ((p - 1) * (q - 1) * (r - 1) * (s - 1) *
        (p * q * r * s + (p - 1) * (q - 1) * (r - 1) * (s - 1)))) * (x * y * z * w) := by ring
  rw [hrearr] at hprod_le
  have hsecond : (p ^ 3 - 1) * (q ^ 3 - 1) * (r ^ 3 - 1) * (s ^ 3 - 1) ≤
      p * q * r * s * ((p - 1) * (q - 1) * (r - 1) * (s - 1) *
        (p * q * r * s + (p - 1) * (q - 1) * (r - 1) * (s - 1))) :=
    le_of_mul_le_mul_right hprod_le hX
  exact ⟨hfirst, hsecond⟩
end AuxV4

namespace AuxD1
private lemma sq_lt_of_ratio_11520 (A B : ℤ) (hB : 0 < B) (h : 11520 * B ≤ 17017 * A) :
    B ^ 2 < (B + A) * A := by
  set C : ℤ := 17017 * A - 11520 * B with hCdef
  have hC : 0 ≤ C := by linarith
  have key : (17017 : ℤ) ^ 2 * ((B + A) * A - B ^ 2)
      = C ^ 2 + 40057 * B * C + 39167951 * B ^ 2 := by
    unfold C
    ring
  have hB0 : 0 ≤ B := by linarith
  have hpos : 0 < C ^ 2 + 40057 * B * C + 39167951 * B ^ 2 := by
    have h1 : 0 ≤ C ^ 2 := sq_nonneg C
    have h2 : 0 ≤ 40057 * B * C := by positivity
    have h3 : 0 < 39167951 * B ^ 2 := by positivity
    linarith
  by_contra hn
  have hD : (B + A) * A - B ^ 2 ≤ 0 := by linarith
  have : (17017 : ℤ) ^ 2 * ((B + A) * A - B ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hD
  linarith

lemma p_eq_five {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (h5 : 5 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (w1 : ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) * ((p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) + ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) < ((p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ)) ^ 2) : p = 5 := by
  by_cases hp5 : p = 5
  · exact hp5
  have hp7 : (7 : ℕ) ≤ p := by
    by_contra h
    have hle : p ≤ 6 := by omega
    interval_cases p <;>
      first
        | exact absurd hp (by decide)
        | exact hp5 rfl
  have hq11 : (11 : ℕ) ≤ q := by
    by_contra h
    have hle : q ≤ 10 := by omega
    have hge : 8 ≤ q := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have hr13 : (13 : ℕ) ≤ r := by
    by_contra h
    have hle : r ≤ 12 := by omega
    have hge : 12 ≤ r := by omega
    interval_cases r <;> exact absurd hr (by decide)
  have hs17 : (17 : ℕ) ≤ s := by
    by_contra h
    have hle : s ≤ 16 := by omega
    have hge : 14 ≤ s := by omega
    interval_cases s <;> exact absurd hs (by decide)
  have h1 : (6 : ℤ) * p ≤ 7 * ((p : ℤ) - 1) := by
    have : (7 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp7
    linarith
  have h2 : (10 : ℤ) * q ≤ 11 * ((q : ℤ) - 1) := by
    have : (11 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq11
    linarith
  have h3 : (12 : ℤ) * r ≤ 13 * ((r : ℤ) - 1) := by
    have : (13 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr13
    linarith
  have h4 : (16 : ℤ) * s ≤ 17 * ((s : ℤ) - 1) := by
    have : (17 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs17
    linarith
  have h12 : ((6 : ℤ) * p) * (10 * q) ≤ (7 * ((p : ℤ) - 1)) * (11 * ((q : ℤ) - 1)) :=
    mul_le_mul h1 h2 (by linarith) (by linarith)
  have h123 : ((6 : ℤ) * p) * (10 * q) * (12 * r)
      ≤ (7 * ((p : ℤ) - 1)) * (11 * ((q : ℤ) - 1)) * (13 * ((r : ℤ) - 1)) :=
    mul_le_mul h12 h3 (by linarith) (mul_nonneg (by linarith) (by linarith))
  have h1234 : ((6 : ℤ) * p) * (10 * q) * (12 * r) * (16 * s)
      ≤ (7 * ((p : ℤ) - 1)) * (11 * ((q : ℤ) - 1)) * (13 * ((r : ℤ) - 1)) * (17 * ((s : ℤ) - 1)) :=
    mul_le_mul h123 h4 (by linarith) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  have keyL : ((6 : ℤ) * p) * (10 * q) * (12 * r) * (16 * s)
      = 11520 * ((p : ℤ) * q * r * s) := by ring
  have keyR : (7 * ((p : ℤ) - 1)) * (11 * ((q : ℤ) - 1)) * (13 * ((r : ℤ) - 1)) * (17 * ((s : ℤ) - 1))
      = 17017 * (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) := by ring
  rw [keyL, keyR] at h1234
  have hR : 0 < (p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) := by positivity
  have hlt : ((p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ)) ^ 2
      < ((p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ)
        + ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1))
      * (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) :=
    sq_lt_of_ratio_11520
      (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1))
      ((p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ)) hR h1234
  have hcomm : ((p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ)
        + ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1))
      * (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1))
      = ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)
        * ((p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ)
        + ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) := by ring
  linarith
end AuxD1

namespace AuxD2
private lemma sq_lt_of_ratio_7680 (A B : ℤ) (hB : 0 < B) (h : 7680 * B ≤ 12155 * A) :
    B ^ 2 < (B + A) * A := by
  set C : ℤ := 12155 * A - 7680 * B with hCdef
  have hC : 0 ≤ C := by linarith
  have key : (12155 : ℤ) ^ 2 * ((B + A) * A - B ^ 2) = C ^ 2 + 27515 * B * C + 4588775 * B ^ 2 := by
    unfold C
    ring
  have hB0 : 0 ≤ B := by linarith
  have hpos : 0 < C ^ 2 + 27515 * B * C + 4588775 * B ^ 2 := by
    have h1 : 0 ≤ C ^ 2 := sq_nonneg C
    have h2 : 0 ≤ 27515 * B * C := by positivity
    have h3 : 0 < 4588775 * B ^ 2 := by positivity
    linarith
  by_contra hn
  have hD : (B + A) * A - B ^ 2 ≤ 0 := by linarith
  have : (12155 : ℤ) ^ 2 * ((B + A) * A - B ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hD
  linarith

lemma q_eq_seven {q r s : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (h5 : 5 < q) (hqr : q < r) (hrs : r < s)
    (w1 : ((5 : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) < ((5 : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ)) ^ 2) : q = 7 := by
  by_cases hq7 : q = 7
  · exact hq7
  -- q prime, 5 < q, q ≠ 7  ⟹  q ≥ 11
  have hq11 : (11 : ℕ) ≤ q := by
    by_contra h
    have hq10 : q ≤ 10 := by omega
    interval_cases q <;>
      first
        | exact absurd hq (by decide)
        | exact hq7 rfl
  -- r prime, q < r, q ≥ 11  ⟹  r ≥ 13
  have hr13 : (13 : ℕ) ≤ r := by
    by_contra h
    have hr12 : r ≤ 12 := by omega
    have hq11' : q = 11 := by omega
    have hr12' : r = 12 := by omega
    rw [hr12'] at hr
    exact absurd hr (by decide)
  -- s prime, r < s, r ≥ 13  ⟹  s ≥ 17
  have hs17 : (17 : ℕ) ≤ s := by
    by_contra h
    have hs16 : s ≤ 16 := by omega
    have h14 : 14 ≤ s := by omega
    interval_cases s <;> exact absurd hs (by decide)
  have hqz : (11 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq11
  have hrz : (13 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr13
  have hsz : (17 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs17
  -- ratio bound: 7680 * R ≤ 12155 * Φ, with R = 5 q r s, Φ = 4 (q-1)(r-1)(s-1)
  have h1 : (10 : ℤ) * q ≤ 11 * ((q : ℤ) - 1) := by linarith
  have h2 : (12 : ℤ) * r ≤ 13 * ((r : ℤ) - 1) := by linarith
  have h3 : (16 : ℤ) * s ≤ 17 * ((s : ℤ) - 1) := by linarith
  have h12 : ((10 : ℤ) * q) * (12 * r) ≤ (11 * ((q : ℤ) - 1)) * (13 * ((r : ℤ) - 1)) :=
    mul_le_mul h1 h2 (by linarith) (by linarith)
  have h123 : ((10 : ℤ) * q) * (12 * r) * (16 * s)
      ≤ (11 * ((q : ℤ) - 1)) * (13 * ((r : ℤ) - 1)) * (17 * ((s : ℤ) - 1)) :=
    mul_le_mul h12 h3 (by linarith) (mul_nonneg (by linarith) (by linarith))
  have keyL : ((10 : ℤ) * q) * (12 * r) * (16 * s) = 1920 * ((q : ℤ) * r * s) := by ring
  have keyR : (11 * ((q : ℤ) - 1)) * (13 * ((r : ℤ) - 1)) * (17 * ((s : ℤ) - 1))
      = 2431 * (((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) := by ring
  rw [keyL, keyR] at h123
  have h_ratio : (7680 : ℤ) * ((5 : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ))
      ≤ 12155 * (((5 : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) := by
    have h20 := mul_le_mul_of_nonneg_left h123 (by norm_num : (0 : ℤ) ≤ 20)
    ring_nf at h20 ⊢
    linarith
  have hR : 0 < (5 : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) := by positivity
  have hlt : ((5 : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ)) ^ 2
      < ((5 : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ)
        + ((5 : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1))
      * (((5 : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) :=
    sq_lt_of_ratio_7680
      (((5 : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1))
      ((5 : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ)) hR h_ratio
  have hcomm : ((5 : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ)
        + ((5 : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1))
      * (((5 : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1))
      = ((5 : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)
        * ((5 : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ)
        + ((5 : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) := by ring
  linarith
end AuxD2

namespace AuxD3
private lemma ratio_contra (R Φ : ℤ) (hR : 0 < R)
    (h : (9504 : ℤ) * R ≤ (15295 : ℤ) * Φ) (hlt : Φ * (R + Φ) < R ^ 2) : False := by
  have hR2 : 0 < R * R := mul_pos hR hR
  have ha0 : 0 ≤ (9504 : ℤ) * R := by linarith
  have hb0 : 0 ≤ (15295 : ℤ) * Φ := by linarith
  have hr0 : 0 ≤ (15295 : ℤ) * R := by linarith
  have h1 : (9504 : ℤ) * R * ((15295 : ℤ) * R) ≤ ((15295 : ℤ) * Φ) * ((15295 : ℤ) * R) :=
    mul_le_mul_of_nonneg_right h hr0
  have h2 : (9504 : ℤ) * R * ((9504 : ℤ) * R) ≤ ((15295 : ℤ) * Φ) * ((15295 : ℤ) * Φ) :=
    mul_le_mul h h ha0 hb0
  have hsum : (9504 : ℤ) * R * ((15295 : ℤ) * R) + (9504 : ℤ) * R * ((9504 : ℤ) * R)
      ≤ ((15295 : ℤ) * Φ) * ((15295 : ℤ) * R) + ((15295 : ℤ) * Φ) * ((15295 : ℤ) * Φ) :=
    add_le_add h1 h2
  have hring : (9504 : ℤ) * R * ((15295 : ℤ) * R) + (9504 : ℤ) * R * ((9504 : ℤ) * R)
      = (235689696 : ℤ) * (R * R) := by ring
  have hring2 : ((15295 : ℤ) * Φ) * ((15295 : ℤ) * R) + ((15295 : ℤ) * Φ) * ((15295 : ℤ) * Φ)
      = (233937025 : ℤ) * (Φ * (R + Φ)) := by ring
  rw [hring, hring2] at hsum
  have h3 : (233937025 : ℤ) * (Φ * (R + Φ)) < (233937025 : ℤ) * (R * R) :=
    mul_lt_mul_of_pos_left (by rw [pow_two] at hlt; exact hlt) (by norm_num)
  have h4 : (233937025 : ℤ) * (R * R) < (235689696 : ℤ) * (R * R) := by nlinarith
  linarith

lemma r_cases {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (h7 : 7 < r) (hrs : r < s)
    (w1 : ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (7 : ℤ) * (r : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) < ((5 : ℤ) * (7 : ℤ) * (r : ℤ) * (s : ℤ)) ^ 2) : r = 11 ∨ r = 13 ∨ r = 17 := by
  by_contra hnot
  have h11 : r ≠ 11 := fun h => hnot (Or.inl h)
  have h13 : r ≠ 13 := fun h => hnot (Or.inr (Or.inl h))
  have h17 : r ≠ 17 := fun h => hnot (Or.inr (Or.inr h))
  have hr19 : 19 ≤ r := by
    by_contra hc
    have hle : r ≤ 18 := by omega
    interval_cases r <;> first
      | exact absurd hr (by decide)
      | omega
  have hs23 : 23 ≤ s := by
    by_contra hc
    have hle : s ≤ 22 := by omega
    interval_cases s <;> first
      | exact absurd hs (by decide)
      | omega
  -- ratio bounds
  have hrz : (19 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr19
  have hsz : (23 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs23
  have h1 : (18 : ℤ) * (r : ℤ) ≤ 19 * ((r : ℤ) - 1) := by linarith
  have h2 : (22 : ℤ) * (s : ℤ) ≤ 23 * ((s : ℤ) - 1) := by linarith
  have h12 : (18 : ℤ) * (r : ℤ) * (22 * (s : ℤ)) ≤ (19 * ((r : ℤ) - 1)) * (23 * ((s : ℤ) - 1)) :=
    mul_le_mul h1 h2 (by nlinarith) (by nlinarith)
  have key : (9504 : ℤ) * (35 * (r : ℤ) * (s : ℤ))
      ≤ (15295 : ℤ) * (24 * ((r : ℤ) - 1) * ((s : ℤ) - 1)) := by
    have h3 : (18 : ℤ) * (r : ℤ) * (22 * (s : ℤ)) * 24 ≤
        (19 * ((r : ℤ) - 1)) * (23 * ((s : ℤ) - 1)) * 24 :=
      mul_le_mul_of_nonneg_right h12 (by norm_num)
    have h4 : (18 : ℤ) * (r : ℤ) * (22 * (s : ℤ)) * 24 * 35 ≤
        (19 * ((r : ℤ) - 1)) * (23 * ((s : ℤ) - 1)) * 24 * 35 :=
      mul_le_mul_of_nonneg_right h3 (by norm_num)
    have h5 : (18 : ℤ) * (r : ℤ) * (22 * (s : ℤ)) * 24 * 35 = 9504 * (35 * (r : ℤ) * (s : ℤ)) := by ring
    have h6 : (19 * ((r : ℤ) - 1)) * (23 * ((s : ℤ) - 1)) * 24 * 35 =
        (15295 : ℤ) * (24 * ((r : ℤ) - 1) * ((s : ℤ) - 1)) := by ring
    rw [← h5, ← h6]
    exact h4
  have hR : 0 < (35 : ℤ) * (r : ℤ) * (s : ℤ) := by positivity
  have hΦeq : ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)
      = (24 : ℤ) * ((r : ℤ) - 1) * ((s : ℤ) - 1) := by ring
  have hRe : ((5 : ℤ) * (7 : ℤ) * (r : ℤ) * (s : ℤ)) = (35 : ℤ) * (r : ℤ) * (s : ℤ) := by ring
  rw [hΦeq, hRe] at w1
  exact ratio_contra _ _ hR key w1
end AuxD3

namespace AuxD4
lemma s_cases_11 {s : ℕ} (hs : s.Prime) (h11 : 11 < s)
    (w1 : ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((11 : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (7 : ℤ) * (11 : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((11 : ℤ) - 1) * ((s : ℤ) - 1)) < ((5 : ℤ) * (7 : ℤ) * (11 : ℤ) * (s : ℤ)) ^ 2)
    (w2 : ((5 : ℤ) ^ 3 - 1) * ((7 : ℤ) ^ 3 - 1) * ((11 : ℤ) ^ 3 - 1) * ((s : ℤ) ^ 3 - 1) ≤
      (5 : ℤ) * (7 : ℤ) * (11 : ℤ) * (s : ℤ) * (((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((11 : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (7 : ℤ) * (11 : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((11 : ℤ) - 1) * ((s : ℤ) - 1)))) :
    s = 61 ∨ s = 67 ∨ s = 71 ∨ s = 73 ∨ s = 79 ∨ s = 83 ∨ s = 89 ∨ s = 97 ∨ s = 101 ∨ s = 103 ∨ s = 107 ∨ s = 109 ∨ s = 113 := by
  have hpq : ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((11 : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (7 : ℤ) * (11 : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((11 : ℤ) - 1) * ((s : ℤ) - 1)) = 150000 * (s : ℤ) ^ 2 - 207600 * (s : ℤ) + 57600 := by ring
  have hsq : ((5 : ℤ) * (7 : ℤ) * (11 : ℤ) * (s : ℤ)) ^ 2 = 148225 * (s : ℤ) ^ 2 := by ring
  rw [hpq, hsq] at w1
  have hq : (1775 : ℤ) * (s : ℤ) ^ 2 - 207600 * (s : ℤ) + 57600 < 0 := by linarith
  have hb : s ≤ 116 := by
    by_contra h
    have h117 : (117 : ℕ) ≤ s := by omega
    have h2 : (117 : ℤ) * (s : ℤ) ≤ (s : ℤ) ^ 2 := by
      have := Nat.mul_le_mul_right s h117
      simp only [pow_two]
      exact_mod_cast this
    nlinarith
  interval_cases s <;>
    first
      | exact by decide
      | exact absurd hs (by decide)
      | exact absurd w2 (by decide)
end AuxD4

namespace AuxD5
lemma s_cases_13 {s : ℕ} (hs : s.Prime) (h13 : 13 < s)
    (w1 : ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((13 : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (7 : ℤ) * (13 : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((13 : ℤ) - 1) * ((s : ℤ) - 1)) < ((5 : ℤ) * (7 : ℤ) * (13 : ℤ) * (s : ℤ)) ^ 2)
    (w2 : ((5 : ℤ) ^ 3 - 1) * ((7 : ℤ) ^ 3 - 1) * ((13 : ℤ) ^ 3 - 1) * ((s : ℤ) ^ 3 - 1) ≤
      (5 : ℤ) * (7 : ℤ) * (13 : ℤ) * (s : ℤ) * (((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((13 : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (7 : ℤ) * (13 : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((13 : ℤ) - 1) * ((s : ℤ) - 1)))) : s = 37 ∨ s = 41 := by
  have key : (6959 : ℤ) * (s:ℤ)^2 - 296928 * (s:ℤ) + 82944
      = ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((13 : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (7 : ℤ) * (13 : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((13 : ℤ) - 1) * ((s : ℤ) - 1)) - ((5 : ℤ) * (7 : ℤ) * (13 : ℤ) * (s : ℤ)) ^ 2 := by
    ring
  have hq : (6959 : ℤ) * (s:ℤ)^2 - 296928 * (s:ℤ) + 82944 < 0 := by linarith
  have hs' : s ≤ 42 := by
    by_contra h
    have hz : (43 : ℤ) ≤ (s : ℤ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_le h)
    have h1 : (0 : ℤ) ≤ (s:ℤ) - 43 := by linarith
    have h2 : (0 : ℤ) ≤ 6959 * (s:ℤ) + 2309 := by nlinarith
    have hid : (6959 : ℤ) * (s:ℤ)^2 - 296928 * (s:ℤ) + 82944
        = ((s:ℤ) - 43) * (6959 * (s:ℤ) + 2309) + 182231 := by ring
    rw [hid] at hq
    nlinarith [mul_nonneg h1 h2]
  interval_cases s <;>
    first
      | decide
      | exact absurd hs (by decide)
      | exact absurd w1 (by decide)
      | exact absurd w2 (by decide)
end AuxD5

namespace AuxD6
lemma s_cases_17 {s : ℕ} (hs : s.Prime) (h17 : 17 < s)
    (w1 : ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((17 : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (7 : ℤ) * (17 : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((17 : ℤ) - 1) * ((s : ℤ) - 1)) < ((5 : ℤ) * (7 : ℤ) * (17 : ℤ) * (s : ℤ)) ^ 2)
    (w2 : ((5 : ℤ) ^ 3 - 1) * ((7 : ℤ) ^ 3 - 1) * ((17 : ℤ) ^ 3 - 1) * ((s : ℤ) ^ 3 - 1) ≤
      (5 : ℤ) * (7 : ℤ) * (17 : ℤ) * (s : ℤ) * (((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((17 : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (7 : ℤ) * (17 : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((17 : ℤ) - 1) * ((s : ℤ) - 1)))) : s = 23 := by
  have key : (21911 : ℤ) * (s : ℤ) ^ 2 - 523392 * (s : ℤ) + 147456
      = ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((17 : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (7 : ℤ) * (17 : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((17 : ℤ) - 1) * ((s : ℤ) - 1)) - ((5 : ℤ) * (7 : ℤ) * (17 : ℤ) * (s : ℤ)) ^ 2 := by
    ring
  have hq : (21911 : ℤ) * (s : ℤ) ^ 2 - 523392 * (s : ℤ) + 147456 < 0 := by linarith
  have hb : s ≤ 23 := by
    by_contra h
    have hz : (24 : ℤ) ≤ (s : ℤ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_le h)
    have h1 : (0 : ℤ) ≤ (s : ℤ) - 24 := by linarith
    have h2 : (0 : ℤ) ≤ 21911 * (s : ℤ) + 2472 := by nlinarith
    have hid : (21911 : ℤ) * (s : ℤ) ^ 2 - 523392 * (s : ℤ) + 147456
        = ((s : ℤ) - 24) * (21911 * (s : ℤ) + 2472) + 206784 := by ring
    rw [hid] at hq
    nlinarith [mul_nonneg h1 h2]
  interval_cases s <;>
    first
      | decide
      | exact absurd hs (by decide)
      | exact absurd w1 (by decide)
      | exact absurd w2 (by decide)
end AuxD6

namespace AuxE1
lemma leaf_gt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (_hv1 : 0 < v1) (_hv2 : 0 < v2) (_hv3 : 0 < v3) (_hv4 : 0 < v4)
    (h1 : u1 * x1 ≤ a1 * v1) (h2 : u2 * x2 ≤ a2 * v2) (h3 : u3 * x3 ≤ a3 * v3) (h4 : u4 * x4 ≤ a4 * v4)
    (hnum : C * (v1 * v2 * v3 * v4) < u1 * u2 * u3 * u4)
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have p1 : 0 ≤ u1 * x1 := mul_nonneg hu1 (le_of_lt hx1)
  have p2 : 0 ≤ u2 * x2 := mul_nonneg hu2 (le_of_lt hx2)
  have p3 : 0 ≤ u3 * x3 := mul_nonneg hu3 (le_of_lt hx3)
  have p4 : 0 ≤ u4 * x4 := mul_nonneg hu4 (le_of_lt hx4)
  have q1 : 0 ≤ a1 * v1 := le_trans p1 h1
  have q2 : 0 ≤ a2 * v2 := le_trans p2 h2
  have q3 : 0 ≤ a3 * v3 := le_trans p3 h3
  have q4 : 0 ≤ a4 * v4 := le_trans p4 h4
  have P2 : 0 ≤ (u1 * x1) * (u2 * x2) := mul_nonneg p1 p2
  have Q2 : 0 ≤ (a1 * v1) * (a2 * v2) := mul_nonneg q1 q2
  have P3 : 0 ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) := mul_nonneg P2 p3
  have Q3 : 0 ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) := mul_nonneg Q2 q3
  have h12 : (u1 * x1) * (u2 * x2) ≤ (a1 * v1) * (a2 * v2) := mul_le_mul h1 h2 p2 q1
  have h123 : (u1 * x1) * (u2 * x2) * (u3 * x3) ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) :=
    mul_le_mul h12 h3 p3 Q2
  have h1234 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) ≤
      (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := mul_le_mul h123 h4 p4 Q3
  have key : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        = (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) := by ring
      _ ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := h1234
      _ = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have hx : 0 < x1 * x2 * x3 * x4 := by positivity
  have hcontra : (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) <
      (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := mul_lt_mul_of_pos_right hnum hx
  have hge : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        ≤ (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := key
      _ = (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) := by rw [heq]
      _ = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hge)

lemma leaf_lt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : a1 * v1 ≤ u1 * x1) (h2 : a2 * v2 ≤ u2 * x2) (h3 : a3 * v3 ≤ u3 * x3) (h4 : a4 * v4 ≤ u4 * x4)
    (hnum : u1 * u2 * u3 * u4 < C * (v1 * v2 * v3 * v4))
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have e1 : 0 ≤ a1 * v1 := mul_nonneg ha1 hv1.le
  have e2 : 0 ≤ a2 * v2 := mul_nonneg ha2 hv2.le
  have e3 : 0 ≤ a3 * v3 := mul_nonneg ha3 hv3.le
  have e4 : 0 ≤ a4 * v4 := mul_nonneg ha4 hv4.le
  have p1 : 0 ≤ u1 * x1 := le_trans e1 h1
  have p2 : 0 ≤ u2 * x2 := le_trans e2 h2
  have p3 : 0 ≤ u3 * x3 := le_trans e3 h3
  have p4 : 0 ≤ u4 * x4 := le_trans e4 h4
  have h12 : (a1 * v1) * (a2 * v2) ≤ (u1 * x1) * (u2 * x2) :=
    le_trans (mul_le_mul_of_nonneg_right h1 e2) (mul_le_mul_of_nonneg_left h2 p1)
  have h123 : (a1 * v1) * (a2 * v2) * (a3 * v3) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) :=
    le_trans (mul_le_mul_of_nonneg_right h12 e3)
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg p1 p2))
  have h1234 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) :=
    le_trans (mul_le_mul_of_nonneg_right h123 e4)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg p1 p2) p3))
  have key1 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have key2 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) = (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := by ring
  rw [key1, key2] at h1234
  rw [heq] at h1234
  have key3 : (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  rw [key3] at h1234
  have hX : 0 < x1 * x2 * x3 * x4 := by positivity
  have hCV : C * (v1 * v2 * v3 * v4) ≤ u1 * u2 * u3 * u4 :=
    le_of_mul_le_mul_right h1234 hX
  linarith

private lemma zp (p : ℕ) (hp : 0 < p) {i j : ℕ} (h : i ≤ j) : (p : ℤ) ^ i ≤ (p : ℤ) ^ j :=
  mod_cast Nat.pow_le_pow_right hp h

lemma no_sol_5_7_11_61 (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 61 ^ (2 * k + 1)) :
    ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (61 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (61 - 1) *
        (5 * 7 * 11 * 61 + (5 - 1) * (7 - 1) * (11 - 1) * (61 - 1)) * (x * y * z * w)) := by
  obtain ⟨k1, hx⟩ := hx
  obtain ⟨k2, hy⟩ := hy
  obtain ⟨k3, hz⟩ := hz
  obtain ⟨k4, hw⟩ := hw
  have hxp : (0 : ℤ) < x := by rw [hx]; positivity
  have hyp : (0 : ℤ) < y := by rw [hy]; positivity
  have hzp : (0 : ℤ) < z := by rw [hz]; positivity
  have hwp : (0 : ℤ) < w := by rw [hw]; positivity
  have hy7 : (7 : ℤ) ≤ y := by
    rw [hy]
    calc (7 : ℤ) = (7 : ℤ) ^ 1 := by norm_num
      _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := zp 7 (by norm_num) (by omega)
  have hz11 : (11 : ℤ) ≤ z := by
    rw [hz]
    calc (11 : ℤ) = (11 : ℤ) ^ 1 := by norm_num
      _ ≤ (11 : ℤ) ^ (2 * k3 + 1) := zp 11 (by norm_num) (by omega)
  have hw61 : (61 : ℤ) ≤ w := by
    rw [hw]
    calc (61 : ℤ) = (61 : ℤ) ^ 1 := by norm_num
      _ ≤ (61 : ℤ) ^ (2 * k4 + 1) := zp 61 (by norm_num) (by omega)
  intro h
  have hC : (5 - 1 : ℤ) * (7 - 1) * (11 - 1) * (61 - 1) *
      (5 * 7 * 11 * 61 + (5 - 1) * (7 - 1) * (11 - 1) * (61 - 1)) = (545544000 : ℤ) := by norm_num
  have heq : (5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (61 ^ 2 * w - 1) =
      (545544000 : ℤ) * (x * y * z * w) := by
    rw [← hC]
    exact h
  rcases Nat.lt_or_ge k1 1 with h1 | h1
  · -- k1 = 0, so x = 5
    have ex : x = (5 : ℤ) := by
      have e : k1 = 0 := by omega
      rw [hx, e]
      norm_num
    rcases Nat.lt_or_ge k2 1 with h2 | h2
    · -- leaf 1: x = 5, y = 7, z ≥ 11, w ≥ 61
      have ey : y = (7 : ℤ) := by
        have e : k2 = 0 := by omega
        rw [hy, e]
        norm_num
      refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (61 ^ 2 * w - 1)
        124 342 121 3721 5 7 1 1 x y z w (545544000 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (by norm_num) heq
      · exact hxp
      · exact hyp
      · exact hzp
      · exact hwp
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · rw [ex]; norm_num
      · rw [ey]; norm_num
      · linarith
      · linarith
    · -- leaf 2: x = 5, y ≥ 343, z ≥ 11, w ≥ 61
      have hy343 : (343 : ℤ) ≤ y := by
        rw [hy]
        calc (343 : ℤ) = (7 : ℤ) ^ 3 := by norm_num
          _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := zp 7 (by norm_num) (by omega)
      refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (61 ^ 2 * w - 1)
        124 16806 1330 226980 5 343 11 61 x y z w (545544000 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (by norm_num) heq
      · exact hxp
      · exact hyp
      · exact hzp
      · exact hwp
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · rw [ex]; norm_num
      · nlinarith
      · nlinarith
      · nlinarith
  · -- leaf 3: x ≥ 125, y ≥ 7, z ≥ 11, w ≥ 61
    have hx125 : (125 : ℤ) ≤ x := by
      rw [hx]
      calc (125 : ℤ) = (5 : ℤ) ^ 3 := by norm_num
        _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := zp 5 (by norm_num) (by omega)
    refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (61 ^ 2 * w - 1)
      3124 342 1330 226980 125 7 11 61 x y z w (545544000 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by norm_num) heq
    · exact hxp
    · exact hyp
    · exact hzp
    · exact hwp
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
end AuxE1

namespace AuxE2
lemma leaf_gt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (_hv1 : 0 < v1) (_hv2 : 0 < v2) (_hv3 : 0 < v3) (_hv4 : 0 < v4)
    (h1 : u1 * x1 ≤ a1 * v1) (h2 : u2 * x2 ≤ a2 * v2) (h3 : u3 * x3 ≤ a3 * v3) (h4 : u4 * x4 ≤ a4 * v4)
    (hnum : C * (v1 * v2 * v3 * v4) < u1 * u2 * u3 * u4)
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have p1 : 0 ≤ u1 * x1 := mul_nonneg hu1 (le_of_lt hx1)
  have p2 : 0 ≤ u2 * x2 := mul_nonneg hu2 (le_of_lt hx2)
  have p3 : 0 ≤ u3 * x3 := mul_nonneg hu3 (le_of_lt hx3)
  have p4 : 0 ≤ u4 * x4 := mul_nonneg hu4 (le_of_lt hx4)
  have q1 : 0 ≤ a1 * v1 := le_trans p1 h1
  have q2 : 0 ≤ a2 * v2 := le_trans p2 h2
  have q3 : 0 ≤ a3 * v3 := le_trans p3 h3
  have q4 : 0 ≤ a4 * v4 := le_trans p4 h4
  have P2 : 0 ≤ (u1 * x1) * (u2 * x2) := mul_nonneg p1 p2
  have Q2 : 0 ≤ (a1 * v1) * (a2 * v2) := mul_nonneg q1 q2
  have P3 : 0 ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) := mul_nonneg P2 p3
  have Q3 : 0 ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) := mul_nonneg Q2 q3
  have h12 : (u1 * x1) * (u2 * x2) ≤ (a1 * v1) * (a2 * v2) := mul_le_mul h1 h2 p2 q1
  have h123 : (u1 * x1) * (u2 * x2) * (u3 * x3) ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) :=
    mul_le_mul h12 h3 p3 Q2
  have h1234 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) ≤
      (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := mul_le_mul h123 h4 p4 Q3
  have key : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        = (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) := by ring
      _ ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := h1234
      _ = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have hx : 0 < x1 * x2 * x3 * x4 := by positivity
  have hcontra : (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) <
      (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := mul_lt_mul_of_pos_right hnum hx
  have hge : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        ≤ (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := key
      _ = (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) := by rw [heq]
      _ = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hge)

lemma leaf_lt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : a1 * v1 ≤ u1 * x1) (h2 : a2 * v2 ≤ u2 * x2) (h3 : a3 * v3 ≤ u3 * x3) (h4 : a4 * v4 ≤ u4 * x4)
    (hnum : u1 * u2 * u3 * u4 < C * (v1 * v2 * v3 * v4))
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have e1 : 0 ≤ a1 * v1 := mul_nonneg ha1 hv1.le
  have e2 : 0 ≤ a2 * v2 := mul_nonneg ha2 hv2.le
  have e3 : 0 ≤ a3 * v3 := mul_nonneg ha3 hv3.le
  have e4 : 0 ≤ a4 * v4 := mul_nonneg ha4 hv4.le
  have p1 : 0 ≤ u1 * x1 := le_trans e1 h1
  have p2 : 0 ≤ u2 * x2 := le_trans e2 h2
  have p3 : 0 ≤ u3 * x3 := le_trans e3 h3
  have p4 : 0 ≤ u4 * x4 := le_trans e4 h4
  have h12 : (a1 * v1) * (a2 * v2) ≤ (u1 * x1) * (u2 * x2) :=
    le_trans (mul_le_mul_of_nonneg_right h1 e2) (mul_le_mul_of_nonneg_left h2 p1)
  have h123 : (a1 * v1) * (a2 * v2) * (a3 * v3) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) :=
    le_trans (mul_le_mul_of_nonneg_right h12 e3)
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg p1 p2))
  have h1234 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) :=
    le_trans (mul_le_mul_of_nonneg_right h123 e4)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg p1 p2) p3))
  have key1 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have key2 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) = (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := by ring
  rw [key1, key2] at h1234
  rw [heq] at h1234
  have key3 : (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  rw [key3] at h1234
  have hX : 0 < x1 * x2 * x3 * x4 := by positivity
  have hCV : C * (v1 * v2 * v3 * v4) ≤ u1 * u2 * u3 * u4 :=
    le_of_mul_le_mul_right h1234 hX
  linarith

private lemma zp (p : ℕ) (hp : 0 < p) {i j : ℕ} (h : i ≤ j) : (p : ℤ) ^ i ≤ (p : ℤ) ^ j :=
  mod_cast Nat.pow_le_pow_right hp h

lemma no_sol_5_7_11_67 (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 67 ^ (2 * k + 1)) :
    ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (67 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (67 - 1) *
        (5 * 7 * 11 * 67 + (5 - 1) * (7 - 1) * (11 - 1) * (67 - 1)) * (x * y * z * w)) := by
  obtain ⟨k1, hx⟩ := hx
  obtain ⟨k2, hy⟩ := hy
  obtain ⟨k3, hz⟩ := hz
  obtain ⟨k4, hw⟩ := hw
  have hxp : (0 : ℤ) < x := by rw [hx]; positivity
  have hyp : (0 : ℤ) < y := by rw [hy]; positivity
  have hzp : (0 : ℤ) < z := by rw [hz]; positivity
  have hwp : (0 : ℤ) < w := by rw [hw]; positivity
  have hy7 : (7 : ℤ) ≤ y := by
    rw [hy]
    calc (7 : ℤ) = (7 : ℤ) ^ 1 := by norm_num
      _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := zp 7 (by norm_num) (by omega)
  have hz11 : (11 : ℤ) ≤ z := by
    rw [hz]
    calc (11 : ℤ) = (11 : ℤ) ^ 1 := by norm_num
      _ ≤ (11 : ℤ) ^ (2 * k3 + 1) := zp 11 (by norm_num) (by omega)
  have hw67 : (67 : ℤ) ≤ w := by
    rw [hw]
    calc (67 : ℤ) = (67 : ℤ) ^ 1 := by norm_num
      _ ≤ (67 : ℤ) ^ (2 * k4 + 1) := zp 67 (by norm_num) (by omega)
  intro h
  have hC : (5 - 1 : ℤ) * (7 - 1) * (11 - 1) * (67 - 1) *
      (5 * 7 * 11 * 67 + (5 - 1) * (7 - 1) * (11 - 1) * (67 - 1)) = (659498400 : ℤ) := by norm_num
  have heq : (5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (67 ^ 2 * w - 1) =
      (659498400 : ℤ) * (x * y * z * w) := by
    rw [← hC]
    exact h
  rcases Nat.lt_or_ge k1 1 with h1 | h1
  · -- k1 = 0, so x = 5
    have ex : x = (5 : ℤ) := by
      have e : k1 = 0 := by omega
      rw [hx, e]
      norm_num
    rcases Nat.lt_or_ge k2 1 with h2 | h2
    · -- leaf 1: x = 5, y = 7, z ≥ 11, w ≥ 67
      have ey : y = (7 : ℤ) := by
        have e : k2 = 0 := by omega
        rw [hy, e]
        norm_num
      refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (67 ^ 2 * w - 1)
        124 342 121 4489 5 7 1 1 x y z w (659498400 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (by norm_num) heq
      · exact hxp
      · exact hyp
      · exact hzp
      · exact hwp
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · rw [ex]; norm_num
      · rw [ey]; norm_num
      · linarith
      · linarith
    · -- leaf 2: x = 5, y ≥ 343, z ≥ 11, w ≥ 67
      have hy343 : (343 : ℤ) ≤ y := by
        rw [hy]
        calc (343 : ℤ) = (7 : ℤ) ^ 3 := by norm_num
          _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := zp 7 (by norm_num) (by omega)
      refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (67 ^ 2 * w - 1)
        124 16806 1330 300762 5 343 11 67 x y z w (659498400 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (by norm_num) heq
      · exact hxp
      · exact hyp
      · exact hzp
      · exact hwp
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · rw [ex]; norm_num
      · nlinarith
      · nlinarith
      · nlinarith
  · -- leaf 3: x ≥ 125, y ≥ 7, z ≥ 11, w ≥ 67
    have hx125 : (125 : ℤ) ≤ x := by
      rw [hx]
      calc (125 : ℤ) = (5 : ℤ) ^ 3 := by norm_num
        _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := zp 5 (by norm_num) (by omega)
    refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (67 ^ 2 * w - 1)
      3124 342 1330 300762 125 7 11 67 x y z w (659498400 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by norm_num) heq
    · exact hxp
    · exact hyp
    · exact hzp
    · exact hwp
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
end AuxE2

namespace AuxE3
lemma leaf_gt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (_hv1 : 0 < v1) (_hv2 : 0 < v2) (_hv3 : 0 < v3) (_hv4 : 0 < v4)
    (h1 : u1 * x1 ≤ a1 * v1) (h2 : u2 * x2 ≤ a2 * v2) (h3 : u3 * x3 ≤ a3 * v3) (h4 : u4 * x4 ≤ a4 * v4)
    (hnum : C * (v1 * v2 * v3 * v4) < u1 * u2 * u3 * u4)
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have p1 : 0 ≤ u1 * x1 := mul_nonneg hu1 (le_of_lt hx1)
  have p2 : 0 ≤ u2 * x2 := mul_nonneg hu2 (le_of_lt hx2)
  have p3 : 0 ≤ u3 * x3 := mul_nonneg hu3 (le_of_lt hx3)
  have p4 : 0 ≤ u4 * x4 := mul_nonneg hu4 (le_of_lt hx4)
  have q1 : 0 ≤ a1 * v1 := le_trans p1 h1
  have q2 : 0 ≤ a2 * v2 := le_trans p2 h2
  have q3 : 0 ≤ a3 * v3 := le_trans p3 h3
  have q4 : 0 ≤ a4 * v4 := le_trans p4 h4
  have P2 : 0 ≤ (u1 * x1) * (u2 * x2) := mul_nonneg p1 p2
  have Q2 : 0 ≤ (a1 * v1) * (a2 * v2) := mul_nonneg q1 q2
  have P3 : 0 ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) := mul_nonneg P2 p3
  have Q3 : 0 ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) := mul_nonneg Q2 q3
  have h12 : (u1 * x1) * (u2 * x2) ≤ (a1 * v1) * (a2 * v2) := mul_le_mul h1 h2 p2 q1
  have h123 : (u1 * x1) * (u2 * x2) * (u3 * x3) ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) :=
    mul_le_mul h12 h3 p3 Q2
  have h1234 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) ≤
      (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := mul_le_mul h123 h4 p4 Q3
  have key : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        = (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) := by ring
      _ ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := h1234
      _ = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have hx : 0 < x1 * x2 * x3 * x4 := by positivity
  have hcontra : (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) <
      (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := mul_lt_mul_of_pos_right hnum hx
  have hge : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        ≤ (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := key
      _ = (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) := by rw [heq]
      _ = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hge)

lemma leaf_lt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : a1 * v1 ≤ u1 * x1) (h2 : a2 * v2 ≤ u2 * x2) (h3 : a3 * v3 ≤ u3 * x3) (h4 : a4 * v4 ≤ u4 * x4)
    (hnum : u1 * u2 * u3 * u4 < C * (v1 * v2 * v3 * v4))
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have e1 : 0 ≤ a1 * v1 := mul_nonneg ha1 hv1.le
  have e2 : 0 ≤ a2 * v2 := mul_nonneg ha2 hv2.le
  have e3 : 0 ≤ a3 * v3 := mul_nonneg ha3 hv3.le
  have e4 : 0 ≤ a4 * v4 := mul_nonneg ha4 hv4.le
  have p1 : 0 ≤ u1 * x1 := le_trans e1 h1
  have p2 : 0 ≤ u2 * x2 := le_trans e2 h2
  have p3 : 0 ≤ u3 * x3 := le_trans e3 h3
  have p4 : 0 ≤ u4 * x4 := le_trans e4 h4
  have h12 : (a1 * v1) * (a2 * v2) ≤ (u1 * x1) * (u2 * x2) :=
    le_trans (mul_le_mul_of_nonneg_right h1 e2) (mul_le_mul_of_nonneg_left h2 p1)
  have h123 : (a1 * v1) * (a2 * v2) * (a3 * v3) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) :=
    le_trans (mul_le_mul_of_nonneg_right h12 e3)
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg p1 p2))
  have h1234 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) ≤
      (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) :=
    le_trans (mul_le_mul_of_nonneg_right h123 e4)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg p1 p2) p3))
  have key1 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have key2 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) = (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := by ring
  rw [key1, key2] at h1234
  rw [heq] at h1234
  have key3 : (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) =
      (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  rw [key3] at h1234
  have hX : 0 < x1 * x2 * x3 * x4 := by positivity
  have hCV : C * (v1 * v2 * v3 * v4) ≤ u1 * u2 * u3 * u4 := le_of_mul_le_mul_right h1234 hX
  linarith

/-- factor bound: with 1 ≤ x₀ ≤ x one has (P x₀ - 1) x ≤ (P x - 1) x₀ -/
lemma fb (P x₀ x : ℤ) (_hx₀ : (1 : ℤ) ≤ x₀) (hx : x₀ ≤ x) : (P * x₀ - 1) * x ≤ (P * x - 1) * x₀ := by
  nlinarith [mul_nonneg (sub_nonneg.mpr (show (0 : ℤ) ≤ x₀ by linarith)) (sub_nonneg.mpr hx)]

private lemma pwb (a : ℕ) (ha : 1 ≤ a) {m n : ℕ} (hmn : m ≤ n) : (a : ℤ) ^ m ≤ (a : ℤ) ^ n :=
  mod_cast pow_le_pow_right₀ ha hmn

lemma x5 (k : ℕ) : (5 : ℤ) ≤ (5 : ℤ) ^ (2 * k + 1) := by
  simpa using pwb 5 (by omega : (1 : ℕ) ≤ 5) (m := 1) (n := 2 * k + 1) (by omega : 1 ≤ 2 * k + 1)
lemma y7 (k : ℕ) : (7 : ℤ) ≤ (7 : ℤ) ^ (2 * k + 1) := by
  simpa using pwb 7 (by omega : (1 : ℕ) ≤ 7) (m := 1) (n := 2 * k + 1) (by omega : 1 ≤ 2 * k + 1)
lemma z11 (k : ℕ) : (11 : ℤ) ≤ (11 : ℤ) ^ (2 * k + 1) := by
  simpa using pwb 11 (by omega : (1 : ℕ) ≤ 11) (m := 1) (n := 2 * k + 1) (by omega : 1 ≤ 2 * k + 1)
lemma w71 (k : ℕ) : (71 : ℤ) ≤ (71 : ℤ) ^ (2 * k + 1) := by
  simpa using pwb 71 (by omega : (1 : ℕ) ≤ 71) (m := 1) (n := 2 * k + 1) (by omega : 1 ≤ 2 * k + 1)
lemma x53 (k : ℕ) (h : 1 ≤ k) : (125 : ℤ) ≤ (5 : ℤ) ^ (2 * k + 1) := by
  rw [show (125 : ℤ) = (5 : ℤ) ^ 3 by norm_num]
  exact pwb 5 (by omega : (1 : ℕ) ≤ 5) (m := 3) (n := 2 * k + 1) (by omega : 3 ≤ 2 * k + 1)

lemma px5 (k : ℕ) : (0 : ℤ) < (5 : ℤ) ^ (2 * k + 1) := pow_pos (by norm_num : (0 : ℤ) < 5) _
lemma py7 (k : ℕ) : (0 : ℤ) < (7 : ℤ) ^ (2 * k + 1) := pow_pos (by norm_num : (0 : ℤ) < 7) _
lemma pz11 (k : ℕ) : (0 : ℤ) < (11 : ℤ) ^ (2 * k + 1) := pow_pos (by norm_num : (0 : ℤ) < 11) _
lemma pw71 (k : ℕ) : (0 : ℤ) < (71 : ℤ) ^ (2 * k + 1) := pow_pos (by norm_num : (0 : ℤ) < 71) _

lemma hcoeff : ((5 - 1) * (7 - 1) * (11 - 1) * (71 - 1) *
    (5 * 7 * 11 * 71 + (5 - 1) * (7 - 1) * (11 - 1) * (71 - 1)) : ℤ) = 741468000 := by norm_num

lemma no_sol_5_7_11_71 (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 71 ^ (2 * k + 1)) :
    ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (71 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (71 - 1) *
        (5 * 7 * 11 * 71 + (5 - 1) * (7 - 1) * (11 - 1) * (71 - 1)) * (x * y * z * w)) := by
  obtain ⟨kx, rfl⟩ := hx
  obtain ⟨ky, rfl⟩ := hy
  obtain ⟨kz, rfl⟩ := hz
  obtain ⟨kw, rfl⟩ := hw
  intro h
  rw [hcoeff] at h
  have hy0 : (7 : ℤ) ≤ (7 : ℤ) ^ (2 * ky + 1) := y7 ky
  have hz0 : (11 : ℤ) ≤ (11 : ℤ) ^ (2 * kz + 1) := z11 kz
  have hw0 : (71 : ℤ) ≤ (71 : ℤ) ^ (2 * kw + 1) := w71 kw
  rcases Nat.lt_or_ge kx 1 with hx0 | hx0
  · -- leaf 1: x = 5, y ≥ 7, z ≥ 11, w ≥ 71  →  leaf_lt
    have hxe : (5 : ℤ) ^ (2 * kx + 1) = 5 := by
      have : kx = 0 := Nat.lt_one_iff.mp hx0
      subst this
      norm_num
    refine leaf_lt (5 ^ 2 * (5 : ℤ) ^ (2 * kx + 1) - 1) (7 ^ 2 * (7 : ℤ) ^ (2 * ky + 1) - 1)
      (11 ^ 2 * (11 : ℤ) ^ (2 * kz + 1) - 1) (71 ^ 2 * (71 : ℤ) ^ (2 * kw + 1) - 1)
      124 49 121 5041 5 1 1 1 ((5 : ℤ) ^ (2 * kx + 1)) ((7 : ℤ) ^ (2 * ky + 1))
      ((11 : ℤ) ^ (2 * kz + 1)) ((71 : ℤ) ^ (2 * kw + 1)) (C := 741468000)
      (px5 kx) (py7 ky) (pz11 kz) (pw71 kw)
      (by linarith [px5 kx]) (by linarith [py7 ky]) (by linarith [pz11 kz])
      (by linarith [pw71 kw])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith [x5 kx]) (by linarith) (by linarith) (by linarith)
      (by norm_num) h
  · -- leaf 2: x ≥ 125, y ≥ 7, z ≥ 11, w ≥ 71  →  leaf_gt
    refine leaf_gt (5 ^ 2 * (5 : ℤ) ^ (2 * kx + 1) - 1) (7 ^ 2 * (7 : ℤ) ^ (2 * ky + 1) - 1)
      (11 ^ 2 * (11 : ℤ) ^ (2 * kz + 1) - 1) (71 ^ 2 * (71 : ℤ) ^ (2 * kw + 1) - 1)
      3124 342 1330 357910 125 7 11 71 ((5 : ℤ) ^ (2 * kx + 1)) ((7 : ℤ) ^ (2 * ky + 1))
      ((11 : ℤ) ^ (2 * kz + 1)) ((71 : ℤ) ^ (2 * kw + 1)) (C := 741468000)
      (px5 kx) (py7 ky) (pz11 kz) (pw71 kw)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fb 25 125 ((5 : ℤ) ^ (2 * kx + 1)) (by norm_num) (x53 kx hx0))
      (fb 49 7 ((7 : ℤ) ^ (2 * ky + 1)) (by norm_num) hy0)
      (fb 121 11 ((11 : ℤ) ^ (2 * kz + 1)) (by norm_num) hz0)
      (fb 5041 71 ((71 : ℤ) ^ (2 * kw + 1)) (by norm_num) hw0)
      (by norm_num) h
end AuxE3

namespace AuxE4
lemma leaf_gt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (_hv1 : 0 < v1) (_hv2 : 0 < v2) (_hv3 : 0 < v3) (_hv4 : 0 < v4)
    (h1 : u1 * x1 ≤ a1 * v1) (h2 : u2 * x2 ≤ a2 * v2) (h3 : u3 * x3 ≤ a3 * v3) (h4 : u4 * x4 ≤ a4 * v4)
    (hnum : C * (v1 * v2 * v3 * v4) < u1 * u2 * u3 * u4)
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have p1 : 0 ≤ u1 * x1 := mul_nonneg hu1 (le_of_lt hx1)
  have p2 : 0 ≤ u2 * x2 := mul_nonneg hu2 (le_of_lt hx2)
  have p3 : 0 ≤ u3 * x3 := mul_nonneg hu3 (le_of_lt hx3)
  have p4 : 0 ≤ u4 * x4 := mul_nonneg hu4 (le_of_lt hx4)
  have q1 : 0 ≤ a1 * v1 := le_trans p1 h1
  have q2 : 0 ≤ a2 * v2 := le_trans p2 h2
  have q3 : 0 ≤ a3 * v3 := le_trans p3 h3
  have q4 : 0 ≤ a4 * v4 := le_trans p4 h4
  have P2 : 0 ≤ (u1 * x1) * (u2 * x2) := mul_nonneg p1 p2
  have Q2 : 0 ≤ (a1 * v1) * (a2 * v2) := mul_nonneg q1 q2
  have P3 : 0 ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) := mul_nonneg P2 p3
  have Q3 : 0 ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) := mul_nonneg Q2 q3
  have h12 : (u1 * x1) * (u2 * x2) ≤ (a1 * v1) * (a2 * v2) := mul_le_mul h1 h2 p2 q1
  have h123 : (u1 * x1) * (u2 * x2) * (u3 * x3) ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) :=
    mul_le_mul h12 h3 p3 Q2
  have h1234 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) ≤
      (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := mul_le_mul h123 h4 p4 Q3
  have key : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        = (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) := by ring
      _ ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := h1234
      _ = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have hx : 0 < x1 * x2 * x3 * x4 := by positivity
  have hcontra : (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) <
      (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := mul_lt_mul_of_pos_right hnum hx
  have hge : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        ≤ (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := key
      _ = (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) := by rw [heq]
      _ = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hge)

lemma leaf_lt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : a1 * v1 ≤ u1 * x1) (h2 : a2 * v2 ≤ u2 * x2) (h3 : a3 * v3 ≤ u3 * x3) (h4 : a4 * v4 ≤ u4 * x4)
    (hnum : u1 * u2 * u3 * u4 < C * (v1 * v2 * v3 * v4))
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have e1 : 0 ≤ a1 * v1 := mul_nonneg ha1 hv1.le
  have e2 : 0 ≤ a2 * v2 := mul_nonneg ha2 hv2.le
  have e3 : 0 ≤ a3 * v3 := mul_nonneg ha3 hv3.le
  have e4 : 0 ≤ a4 * v4 := mul_nonneg ha4 hv4.le
  have p1 : 0 ≤ u1 * x1 := le_trans e1 h1
  have p2 : 0 ≤ u2 * x2 := le_trans e2 h2
  have p3 : 0 ≤ u3 * x3 := le_trans e3 h3
  have p4 : 0 ≤ u4 * x4 := le_trans e4 h4
  have h12 : (a1 * v1) * (a2 * v2) ≤ (u1 * x1) * (u2 * x2) :=
    le_trans (mul_le_mul_of_nonneg_right h1 e2) (mul_le_mul_of_nonneg_left h2 p1)
  have h123 : (a1 * v1) * (a2 * v2) * (a3 * v3) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) :=
    le_trans (mul_le_mul_of_nonneg_right h12 e3)
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg p1 p2))
  have h1234 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) :=
    le_trans (mul_le_mul_of_nonneg_right h123 e4)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg p1 p2) p3))
  have key1 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have key2 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) = (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := by ring
  rw [key1, key2] at h1234
  rw [heq] at h1234
  have key3 : (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  rw [key3] at h1234
  have hX : 0 < x1 * x2 * x3 * x4 := by positivity
  have hCV : C * (v1 * v2 * v3 * v4) ≤ u1 * u2 * u3 * u4 :=
    le_of_mul_le_mul_right h1234 hX
  linarith

private lemma pw (p : ℕ) (hp : 0 < p) {i j : ℕ} (h : i ≤ j) : (p : ℤ) ^ i ≤ (p : ℤ) ^ j :=
  mod_cast Nat.pow_le_pow_right hp h

lemma no_sol_5_7_11_73 (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 73 ^ (2 * k + 1)) :
    ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (73 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (73 - 1) *
        (5 * 7 * 11 * 73 + (5 - 1) * (7 - 1) * (11 - 1) * (73 - 1)) * (x * y * z * w)) := by
  obtain ⟨k1, hx⟩ := hx
  obtain ⟨k2, hy⟩ := hy
  obtain ⟨k3, hz⟩ := hz
  obtain ⟨k4, hw⟩ := hw
  have hx0 : (0 : ℤ) < x := by rw [hx]; exact pow_pos (by norm_num) _
  have hy0 : (0 : ℤ) < y := by rw [hy]; exact pow_pos (by norm_num) _
  have hz0 : (0 : ℤ) < z := by rw [hz]; exact pow_pos (by norm_num) _
  have hw0 : (0 : ℤ) < w := by rw [hw]; exact pow_pos (by norm_num) _
  have hy1 : (1 : ℤ) ≤ y := by
    rw [hy]; calc (1 : ℤ) = (7 : ℤ) ^ 0 := by norm_num
      _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := pw 7 (by norm_num) (Nat.zero_le _)
  have hz1 : (1 : ℤ) ≤ z := by
    rw [hz]; calc (1 : ℤ) = (11 : ℤ) ^ 0 := by norm_num
      _ ≤ (11 : ℤ) ^ (2 * k3 + 1) := pw 11 (by norm_num) (Nat.zero_le _)
  have hw1 : (1 : ℤ) ≤ w := by
    rw [hw]; calc (1 : ℤ) = (73 : ℤ) ^ 0 := by norm_num
      _ ≤ (73 : ℤ) ^ (2 * k4 + 1) := pw 73 (by norm_num) (Nat.zero_le _)
  have hy7 : (7 : ℤ) ≤ y := by
    rw [hy]; calc (7 : ℤ) = (7 : ℤ) ^ 1 := by norm_num
      _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := pw 7 (by norm_num) (by omega)
  have hz11 : (11 : ℤ) ≤ z := by
    rw [hz]; calc (11 : ℤ) = (11 : ℤ) ^ 1 := by norm_num
      _ ≤ (11 : ℤ) ^ (2 * k3 + 1) := pw 11 (by norm_num) (by omega)
  have hw73 : (73 : ℤ) ≤ w := by
    rw [hw]; calc (73 : ℤ) = (73 : ℤ) ^ 1 := by norm_num
      _ ≤ (73 : ℤ) ^ (2 * k4 + 1) := pw 73 (by norm_num) (by omega)
  intro h
  have hC : (5 - 1 : ℤ) * (7 - 1) * (11 - 1) * (73 - 1) *
      (5 * 7 * 11 * 73 + (5 - 1) * (7 - 1) * (11 - 1) * (73 - 1)) = (784252800 : ℤ) := by norm_num
  have heq : (5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (73 ^ 2 * w - 1) =
      (784252800 : ℤ) * (x * y * z * w) := by rw [← hC]; exact h
  rcases Nat.lt_or_ge k1 1 with h1 | h1
  · -- leaf 1: x = 5
    have ex : x = (5 : ℤ) := by
      have e : k1 = 0 := by omega
      rw [hx, e]
      norm_num
    have a1 : 0 ≤ (5 : ℤ) ^ 2 * x - 1 := by norm_num; linarith
    have a2 : 0 ≤ (7 : ℤ) ^ 2 * y - 1 := by norm_num; linarith
    have a3 : 0 ≤ (11 : ℤ) ^ 2 * z - 1 := by norm_num; linarith
    have a4 : 0 ≤ (73 : ℤ) ^ 2 * w - 1 := by norm_num; linarith
    have b1 : ((5 : ℤ) ^ 2 * x - 1) * 5 ≤ (124 : ℤ) * x := by rw [ex]; norm_num
    have b2 : ((7 : ℤ) ^ 2 * y - 1) * 1 ≤ (49 : ℤ) * y := by norm_num
    have b3 : ((11 : ℤ) ^ 2 * z - 1) * 1 ≤ (121 : ℤ) * z := by norm_num
    have b4 : ((73 : ℤ) ^ 2 * w - 1) * 1 ≤ (5329 : ℤ) * w := by norm_num
    have hn : (124 : ℤ) * 49 * 121 * 5329 < 784252800 * (5 * 1 * 1 * 1) := by norm_num
    exact leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (73 ^ 2 * w - 1)
      124 49 121 5329 5 1 1 1 x y z w 784252800 hx0 hy0 hz0 hw0 a1 a2 a3 a4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) b1 b2 b3 b4 hn heq
  · -- leaf 2: x >= 5^3
    have hx125 : (125 : ℤ) ≤ x := by
      rw [hx]; calc (125 : ℤ) = (5 : ℤ) ^ 3 := by norm_num
        _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := pw 5 (by norm_num) (by omega)
    have c1 : (3124 : ℤ) * x ≤ ((5 : ℤ) ^ 2 * x - 1) * 125 := by
      norm_num; nlinarith
    have c2 : (342 : ℤ) * y ≤ ((7 : ℤ) ^ 2 * y - 1) * 7 := by
      norm_num; nlinarith [hy7]
    have c3 : (1330 : ℤ) * z ≤ ((11 : ℤ) ^ 2 * z - 1) * 11 := by
      norm_num; nlinarith [hz11]
    have c4 : (389016 : ℤ) * w ≤ ((73 : ℤ) ^ 2 * w - 1) * 73 := by
      norm_num; nlinarith [hw73]
    have hn : (784252800 : ℤ) * (125 * 7 * 11 * 73) < 3124 * 342 * 1330 * 389016 := by norm_num
    exact leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (73 ^ 2 * w - 1)
      3124 342 1330 389016 125 7 11 73 x y z w 784252800 hx0 hy0 hz0 hw0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1 c2 c3 c4 hn heq
end AuxE4

namespace AuxE5
lemma leaf_gt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (_hv1 : 0 < v1) (_hv2 : 0 < v2) (_hv3 : 0 < v3) (_hv4 : 0 < v4)
    (h1 : u1 * x1 ≤ a1 * v1) (h2 : u2 * x2 ≤ a2 * v2) (h3 : u3 * x3 ≤ a3 * v3) (h4 : u4 * x4 ≤ a4 * v4)
    (hnum : C * (v1 * v2 * v3 * v4) < u1 * u2 * u3 * u4)
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have p1 : 0 ≤ u1 * x1 := mul_nonneg hu1 (le_of_lt hx1)
  have p2 : 0 ≤ u2 * x2 := mul_nonneg hu2 (le_of_lt hx2)
  have p3 : 0 ≤ u3 * x3 := mul_nonneg hu3 (le_of_lt hx3)
  have p4 : 0 ≤ u4 * x4 := mul_nonneg hu4 (le_of_lt hx4)
  have q1 : 0 ≤ a1 * v1 := le_trans p1 h1
  have q2 : 0 ≤ a2 * v2 := le_trans p2 h2
  have q3 : 0 ≤ a3 * v3 := le_trans p3 h3
  have q4 : 0 ≤ a4 * v4 := le_trans p4 h4
  have P2 : 0 ≤ (u1 * x1) * (u2 * x2) := mul_nonneg p1 p2
  have Q2 : 0 ≤ (a1 * v1) * (a2 * v2) := mul_nonneg q1 q2
  have P3 : 0 ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) := mul_nonneg P2 p3
  have Q3 : 0 ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) := mul_nonneg Q2 q3
  have h12 : (u1 * x1) * (u2 * x2) ≤ (a1 * v1) * (a2 * v2) := mul_le_mul h1 h2 p2 q1
  have h123 : (u1 * x1) * (u2 * x2) * (u3 * x3) ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) :=
    mul_le_mul h12 h3 p3 Q2
  have h1234 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) ≤
      (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := mul_le_mul h123 h4 p4 Q3
  have key : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        = (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) := by ring
      _ ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := h1234
      _ = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have hx : 0 < x1 * x2 * x3 * x4 := by positivity
  have hcontra : (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) <
      (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := mul_lt_mul_of_pos_right hnum hx
  have hge : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        ≤ (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := key
      _ = (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) := by rw [heq]
      _ = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hge)

lemma leaf_lt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : a1 * v1 ≤ u1 * x1) (h2 : a2 * v2 ≤ u2 * x2) (h3 : a3 * v3 ≤ u3 * x3) (h4 : a4 * v4 ≤ u4 * x4)
    (hnum : u1 * u2 * u3 * u4 < C * (v1 * v2 * v3 * v4))
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have e1 : 0 ≤ a1 * v1 := mul_nonneg ha1 hv1.le
  have e2 : 0 ≤ a2 * v2 := mul_nonneg ha2 hv2.le
  have e3 : 0 ≤ a3 * v3 := mul_nonneg ha3 hv3.le
  have e4 : 0 ≤ a4 * v4 := mul_nonneg ha4 hv4.le
  have p1 : 0 ≤ u1 * x1 := le_trans e1 h1
  have p2 : 0 ≤ u2 * x2 := le_trans e2 h2
  have p3 : 0 ≤ u3 * x3 := le_trans e3 h3
  have p4 : 0 ≤ u4 * x4 := le_trans e4 h4
  have h12 : (a1 * v1) * (a2 * v2) ≤ (u1 * x1) * (u2 * x2) :=
    le_trans (mul_le_mul_of_nonneg_right h1 e2) (mul_le_mul_of_nonneg_left h2 p1)
  have h123 : (a1 * v1) * (a2 * v2) * (a3 * v3) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) :=
    le_trans (mul_le_mul_of_nonneg_right h12 e3)
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg p1 p2))
  have h1234 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) :=
    le_trans (mul_le_mul_of_nonneg_right h123 e4)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg p1 p2) p3))
  have key1 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have key2 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) = (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := by ring
  rw [key1, key2] at h1234
  rw [heq] at h1234
  have key3 : (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  rw [key3] at h1234
  have hX : 0 < x1 * x2 * x3 * x4 := by positivity
  have hCV : C * (v1 * v2 * v3 * v4) ≤ u1 * u2 * u3 * u4 :=
    le_of_mul_le_mul_right h1234 hX
  linarith

private lemma e5zp (p : ℕ) (hp : 0 < p) {i j : ℕ} (h : i ≤ j) : (p : ℤ) ^ i ≤ (p : ℤ) ^ j :=
  mod_cast Nat.pow_le_pow_right hp h

lemma no_sol_5_7_11_79 (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 79 ^ (2 * k + 1)) :
    ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (79 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (79 - 1) *
        (5 * 7 * 11 * 79 + (5 - 1) * (7 - 1) * (11 - 1) * (79 - 1)) * (x * y * z * w)) := by
  obtain ⟨k1, hx⟩ := hx
  obtain ⟨k2, hy⟩ := hy
  obtain ⟨k3, hz⟩ := hz
  obtain ⟨k4, hw⟩ := hw
  have hx' : (0 : ℤ) < x := by rw [hx]; positivity
  have hy' : (0 : ℤ) < y := by rw [hy]; positivity
  have hz' : (0 : ℤ) < z := by rw [hz]; positivity
  have hw' : (0 : ℤ) < w := by rw [hw]; positivity
  have hy7 : (7 : ℤ) ≤ y := by
    rw [hy]
    calc (7 : ℤ) = (7 : ℤ) ^ 1 := by norm_num
      _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := e5zp 7 (by norm_num) (by omega)
  have hz11 : (11 : ℤ) ≤ z := by
    rw [hz]
    calc (11 : ℤ) = (11 : ℤ) ^ 1 := by norm_num
      _ ≤ (11 : ℤ) ^ (2 * k3 + 1) := e5zp 11 (by norm_num) (by omega)
  have hw79 : (79 : ℤ) ≤ w := by
    rw [hw]
    calc (79 : ℤ) = (79 : ℤ) ^ 1 := by norm_num
      _ ≤ (79 : ℤ) ^ (2 * k4 + 1) := e5zp 79 (by norm_num) (by omega)
  intro h
  have hC : (5 - 1 : ℤ) * (7 - 1) * (11 - 1) * (79 - 1) *
      (5 * 7 * 11 * 79 + (5 - 1) * (7 - 1) * (11 - 1) * (79 - 1)) = (919807200 : ℤ) := by norm_num
  have heq : (5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (79 ^ 2 * w - 1) =
      (919807200 : ℤ) * (x * y * z * w) := by
    rw [← hC]
    exact h
  rcases Nat.lt_or_ge k1 1 with h1 | h1
  · -- k1 = 0, so x = 5
    have ex : x = (5 : ℤ) := by
      have e : k1 = 0 := by omega
      rw [hx, e]
      norm_num
    refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (79 ^ 2 * w - 1)
      124 49 121 6241 5 1 1 1 x y z w (919807200 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by norm_num) heq
    · exact hx'
    · exact hy'
    · exact hz'
    · exact hw'
    · norm_num; linarith
    · norm_num; linarith
    · norm_num; linarith
    · norm_num; linarith
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · rw [ex]; norm_num
    · linarith
    · linarith
    · linarith
  · -- k1 >= 1, so x >= 125
    have hx125 : (125 : ℤ) ≤ x := by
      rw [hx]
      calc (125 : ℤ) = (5 : ℤ) ^ 3 := by norm_num
        _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := e5zp 5 (by norm_num) (by omega)
    refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (79 ^ 2 * w - 1)
      3124 342 1330 493038 125 7 11 79 x y z w (919807200 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by norm_num) heq
    · exact hx'
    · exact hy'
    · exact hz'
    · exact hw'
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
end AuxE5

namespace AuxE6
lemma leaf_gt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (_hv1 : 0 < v1) (_hv2 : 0 < v2) (_hv3 : 0 < v3) (_hv4 : 0 < v4)
    (h1 : u1 * x1 ≤ a1 * v1) (h2 : u2 * x2 ≤ a2 * v2) (h3 : u3 * x3 ≤ a3 * v3) (h4 : u4 * x4 ≤ a4 * v4)
    (hnum : C * (v1 * v2 * v3 * v4) < u1 * u2 * u3 * u4)
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have p1 : 0 ≤ u1 * x1 := mul_nonneg hu1 (le_of_lt hx1)
  have p2 : 0 ≤ u2 * x2 := mul_nonneg hu2 (le_of_lt hx2)
  have p3 : 0 ≤ u3 * x3 := mul_nonneg hu3 (le_of_lt hx3)
  have p4 : 0 ≤ u4 * x4 := mul_nonneg hu4 (le_of_lt hx4)
  have q1 : 0 ≤ a1 * v1 := le_trans p1 h1
  have q2 : 0 ≤ a2 * v2 := le_trans p2 h2
  have q3 : 0 ≤ a3 * v3 := le_trans p3 h3
  have q4 : 0 ≤ a4 * v4 := le_trans p4 h4
  have P2 : 0 ≤ (u1 * x1) * (u2 * x2) := mul_nonneg p1 p2
  have Q2 : 0 ≤ (a1 * v1) * (a2 * v2) := mul_nonneg q1 q2
  have P3 : 0 ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) := mul_nonneg P2 p3
  have Q3 : 0 ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) := mul_nonneg Q2 q3
  have h12 : (u1 * x1) * (u2 * x2) ≤ (a1 * v1) * (a2 * v2) := mul_le_mul h1 h2 p2 q1
  have h123 : (u1 * x1) * (u2 * x2) * (u3 * x3) ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) :=
    mul_le_mul h12 h3 p3 Q2
  have h1234 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) ≤
      (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := mul_le_mul h123 h4 p4 Q3
  have key : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        = (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) := by ring
      _ ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := h1234
      _ = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have hx : 0 < x1 * x2 * x3 * x4 := by positivity
  have hcontra : (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) <
      (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := mul_lt_mul_of_pos_right hnum hx
  have hge : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        ≤ (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := key
      _ = (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) := by rw [heq]
      _ = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hge)

lemma leaf_lt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : a1 * v1 ≤ u1 * x1) (h2 : a2 * v2 ≤ u2 * x2) (h3 : a3 * v3 ≤ u3 * x3) (h4 : a4 * v4 ≤ u4 * x4)
    (hnum : u1 * u2 * u3 * u4 < C * (v1 * v2 * v3 * v4))
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have e1 : 0 ≤ a1 * v1 := mul_nonneg ha1 hv1.le
  have e2 : 0 ≤ a2 * v2 := mul_nonneg ha2 hv2.le
  have e3 : 0 ≤ a3 * v3 := mul_nonneg ha3 hv3.le
  have e4 : 0 ≤ a4 * v4 := mul_nonneg ha4 hv4.le
  have p1 : 0 ≤ u1 * x1 := le_trans e1 h1
  have p2 : 0 ≤ u2 * x2 := le_trans e2 h2
  have p3 : 0 ≤ u3 * x3 := le_trans e3 h3
  have p4 : 0 ≤ u4 * x4 := le_trans e4 h4
  have h12 : (a1 * v1) * (a2 * v2) ≤ (u1 * x1) * (u2 * x2) :=
    le_trans (mul_le_mul_of_nonneg_right h1 e2) (mul_le_mul_of_nonneg_left h2 p1)
  have h123 : (a1 * v1) * (a2 * v2) * (a3 * v3) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) :=
    le_trans (mul_le_mul_of_nonneg_right h12 e3)
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg p1 p2))
  have h1234 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) :=
    le_trans (mul_le_mul_of_nonneg_right h123 e4)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg p1 p2) p3))
  have key1 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have key2 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) = (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := by ring
  rw [key1, key2] at h1234
  rw [heq] at h1234
  have key3 : (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  rw [key3] at h1234
  have hX : 0 < x1 * x2 * x3 * x4 := by positivity
  have hCV : C * (v1 * v2 * v3 * v4) ≤ u1 * u2 * u3 * u4 :=
    le_of_mul_le_mul_right h1234 hX
  linarith

private lemma e6zp (p : ℕ) (hp : 0 < p) {i j : ℕ} (h : i ≤ j) : (p : ℤ) ^ i ≤ (p : ℤ) ^ j :=
  mod_cast Nat.pow_le_pow_right hp h

lemma no_sol_5_7_11_83 (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 83 ^ (2 * k + 1)) :
    ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (83 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (83 - 1) *
        (5 * 7 * 11 * 83 + (5 - 1) * (7 - 1) * (11 - 1) * (83 - 1)) * (x * y * z * w)) := by
  obtain ⟨k1, hxe⟩ := hx
  obtain ⟨k2, hye⟩ := hy
  obtain ⟨k3, hze⟩ := hz
  obtain ⟨k4, hwe⟩ := hw
  have hx1le : (1 : ℤ) ≤ x := by
    rw [hxe]
    calc (1 : ℤ) = (5 : ℤ) ^ 0 := by norm_num
      _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := e6zp 5 (by norm_num) (Nat.zero_le _)
  have hy1le : (1 : ℤ) ≤ y := by
    rw [hye]
    calc (1 : ℤ) = (7 : ℤ) ^ 0 := by norm_num
      _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := e6zp 7 (by norm_num) (Nat.zero_le _)
  have hz1le : (1 : ℤ) ≤ z := by
    rw [hze]
    calc (1 : ℤ) = (11 : ℤ) ^ 0 := by norm_num
      _ ≤ (11 : ℤ) ^ (2 * k3 + 1) := e6zp 11 (by norm_num) (Nat.zero_le _)
  have hw1le : (1 : ℤ) ≤ w := by
    rw [hwe]
    calc (1 : ℤ) = (83 : ℤ) ^ 0 := by norm_num
      _ ≤ (83 : ℤ) ^ (2 * k4 + 1) := e6zp 83 (by norm_num) (Nat.zero_le _)
  have hx0 : (0 : ℤ) < x := by linarith
  have hy0 : (0 : ℤ) < y := by linarith
  have hz0 : (0 : ℤ) < z := by linarith
  have hw0 : (0 : ℤ) < w := by linarith
  have hy7 : (7 : ℤ) ≤ y := by
    rw [hye]
    calc (7 : ℤ) = (7 : ℤ) ^ 1 := by norm_num
      _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := e6zp 7 (by norm_num) (by omega)
  have hz11 : (11 : ℤ) ≤ z := by
    rw [hze]
    calc (11 : ℤ) = (11 : ℤ) ^ 1 := by norm_num
      _ ≤ (11 : ℤ) ^ (2 * k3 + 1) := e6zp 11 (by norm_num) (by omega)
  have hw83 : (83 : ℤ) ≤ w := by
    rw [hwe]
    calc (83 : ℤ) = (83 : ℤ) ^ 1 := by norm_num
      _ ≤ (83 : ℤ) ^ (2 * k4 + 1) := e6zp 83 (by norm_num) (by omega)
  intro h
  have hC : ((5 : ℤ) - 1) * (7 - 1) * (11 - 1) * (83 - 1) *
      (5 * 7 * 11 * 83 + (5 - 1) * (7 - 1) * (11 - 1) * (83 - 1)) = 1016176800 := by norm_num
  have hEq : (5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (83 ^ 2 * w - 1) =
      (1016176800 : ℤ) * (x * y * z * w) := by
    rw [← hC]
    exact h
  rcases Nat.lt_or_ge k1 1 with hk | hk
  · -- k1 = 0, so x = 5
    have hx5 : x = (5 : ℤ) := by
      have e : k1 = 0 := by omega
      rw [hxe, e]
      norm_num
    refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (83 ^ 2 * w - 1)
      124 49 121 6889 5 1 1 1 x y z w (1016176800 : ℤ)
      hx0 hy0 hz0 hw0 ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ (by norm_num) hEq
    · norm_num; linarith
    · norm_num; linarith
    · norm_num; linarith
    · norm_num; linarith
    · rw [hx5]; norm_num
    · norm_num
    · norm_num
    · norm_num
  · -- k1 >= 1, so x >= 5^3 = 125
    have hx125 : (125 : ℤ) ≤ x := by
      rw [hxe]
      calc (125 : ℤ) = (5 : ℤ) ^ 3 := by norm_num
        _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := e6zp 5 (by norm_num) (by omega)
    refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (83 ^ 2 * w - 1)
      3124 342 1330 571786 125 7 11 83 x y z w (1016176800 : ℤ)
      hx0 hy0 hz0 hw0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ (by norm_num) hEq
    · norm_num; linarith [hx125]
    · norm_num; linarith [hy7]
    · norm_num; linarith [hz11]
    · norm_num; linarith [hw83]
end AuxE6

namespace AuxE7
lemma leaf_gt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (_hv1 : 0 < v1) (_hv2 : 0 < v2) (_hv3 : 0 < v3) (_hv4 : 0 < v4)
    (h1 : u1 * x1 ≤ a1 * v1) (h2 : u2 * x2 ≤ a2 * v2) (h3 : u3 * x3 ≤ a3 * v3) (h4 : u4 * x4 ≤ a4 * v4)
    (hnum : C * (v1 * v2 * v3 * v4) < u1 * u2 * u3 * u4)
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have p1 : 0 ≤ u1 * x1 := mul_nonneg hu1 (le_of_lt hx1)
  have p2 : 0 ≤ u2 * x2 := mul_nonneg hu2 (le_of_lt hx2)
  have p3 : 0 ≤ u3 * x3 := mul_nonneg hu3 (le_of_lt hx3)
  have p4 : 0 ≤ u4 * x4 := mul_nonneg hu4 (le_of_lt hx4)
  have q1 : 0 ≤ a1 * v1 := le_trans p1 h1
  have q2 : 0 ≤ a2 * v2 := le_trans p2 h2
  have q3 : 0 ≤ a3 * v3 := le_trans p3 h3
  have q4 : 0 ≤ a4 * v4 := le_trans p4 h4
  have P2 : 0 ≤ (u1 * x1) * (u2 * x2) := mul_nonneg p1 p2
  have Q2 : 0 ≤ (a1 * v1) * (a2 * v2) := mul_nonneg q1 q2
  have P3 : 0 ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) := mul_nonneg P2 p3
  have Q3 : 0 ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) := mul_nonneg Q2 q3
  have h12 : (u1 * x1) * (u2 * x2) ≤ (a1 * v1) * (a2 * v2) := mul_le_mul h1 h2 p2 q1
  have h123 : (u1 * x1) * (u2 * x2) * (u3 * x3) ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) :=
    mul_le_mul h12 h3 p3 Q2
  have h1234 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) ≤
      (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := mul_le_mul h123 h4 p4 Q3
  have key : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        = (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) := by ring
      _ ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := h1234
      _ = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have hx : 0 < x1 * x2 * x3 * x4 := by positivity
  have hcontra : (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) <
      (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := mul_lt_mul_of_pos_right hnum hx
  have hge : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        ≤ (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := key
      _ = (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) := by rw [heq]
      _ = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hge)

lemma leaf_lt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : a1 * v1 ≤ u1 * x1) (h2 : a2 * v2 ≤ u2 * x2) (h3 : a3 * v3 ≤ u3 * x3) (h4 : a4 * v4 ≤ u4 * x4)
    (hnum : u1 * u2 * u3 * u4 < C * (v1 * v2 * v3 * v4))
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have e1 : 0 ≤ a1 * v1 := mul_nonneg ha1 hv1.le
  have e2 : 0 ≤ a2 * v2 := mul_nonneg ha2 hv2.le
  have e3 : 0 ≤ a3 * v3 := mul_nonneg ha3 hv3.le
  have e4 : 0 ≤ a4 * v4 := mul_nonneg ha4 hv4.le
  have p1 : 0 ≤ u1 * x1 := le_trans e1 h1
  have p2 : 0 ≤ u2 * x2 := le_trans e2 h2
  have p3 : 0 ≤ u3 * x3 := le_trans e3 h3
  have p4 : 0 ≤ u4 * x4 := le_trans e4 h4
  have h12 : (a1 * v1) * (a2 * v2) ≤ (u1 * x1) * (u2 * x2) :=
    le_trans (mul_le_mul_of_nonneg_right h1 e2) (mul_le_mul_of_nonneg_left h2 p1)
  have h123 : (a1 * v1) * (a2 * v2) * (a3 * v3) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) :=
    le_trans (mul_le_mul_of_nonneg_right h12 e3)
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg p1 p2))
  have h1234 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) :=
    le_trans (mul_le_mul_of_nonneg_right h123 e4)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg p1 p2) p3))
  have key1 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have key2 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) = (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := by ring
  rw [key1, key2] at h1234
  rw [heq] at h1234
  have key3 : (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  rw [key3] at h1234
  have hX : 0 < x1 * x2 * x3 * x4 := by positivity
  have hCV : C * (v1 * v2 * v3 * v4) ≤ u1 * u2 * u3 * u4 :=
    le_of_mul_le_mul_right h1234 hX
  linarith

private lemma zp (p : ℕ) (hp : 0 < p) {i j : ℕ} (h : i ≤ j) : (p : ℤ) ^ i ≤ (p : ℤ) ^ j :=
  mod_cast Nat.pow_le_pow_right hp h

/-- factor bound: x₀ ≤ x  gives  (P x₀ - 1) x ≤ (P x - 1) x₀ -/
private lemma fb_le (P x₀ x : ℤ) (hx : x₀ ≤ x) : (P * x₀ - 1) * x ≤ (P * x - 1) * x₀ := by
  have h : (P * x - 1) * x₀ - (P * x₀ - 1) * x = x - x₀ := by ring
  linarith

/-- trivial bound (P x - 1) * 1 ≤ P x -/
private lemma fb_one (P x : ℤ) : (P * x - 1) * 1 ≤ P * x := by
  have h : (P * x : ℤ) - (P * x - 1) * 1 = 1 := by ring
  linarith

lemma no_sol_5_7_11_89 (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 89 ^ (2 * k + 1)) :
    ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (89 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (89 - 1) *
        (5 * 7 * 11 * 89 + (5 - 1) * (7 - 1) * (11 - 1) * (89 - 1)) * (x * y * z * w)) := by
  obtain ⟨k1, hx⟩ := hx
  obtain ⟨k2, hy⟩ := hy
  obtain ⟨k3, hz⟩ := hz
  obtain ⟨k4, hw⟩ := hw
  have hxp : (0 : ℤ) < x := by rw [hx]; positivity
  have hyp : (0 : ℤ) < y := by rw [hy]; positivity
  have hzp : (0 : ℤ) < z := by rw [hz]; positivity
  have hwp : (0 : ℤ) < w := by rw [hw]; positivity
  have a1 : 0 ≤ (5 : ℤ) ^ 2 * x - 1 := by norm_num; linarith
  have a2 : 0 ≤ (7 : ℤ) ^ 2 * y - 1 := by norm_num; linarith
  have a3 : 0 ≤ (11 : ℤ) ^ 2 * z - 1 := by norm_num; linarith
  have a4 : 0 ≤ (89 : ℤ) ^ 2 * w - 1 := by norm_num; linarith
  have hw89 : (89 : ℤ) ≤ w := by
    rw [hw]
    have hn : (89 : ℤ) = (89 : ℤ) ^ 1 := by norm_num
    rw [hn]
    exact zp 89 (by norm_num) (by omega : (1 : ℕ) ≤ 2 * k4 + 1)
  intro h
  have hC : (5 - 1 : ℤ) * (7 - 1) * (11 - 1) * (89 - 1) *
      (5 * 7 * 11 * 89 + (5 - 1) * (7 - 1) * (11 - 1) * (89 - 1)) = (1169731200 : ℤ) := by norm_num
  have heq : (5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (89 ^ 2 * w - 1) =
      (1169731200 : ℤ) * (x * y * z * w) := by rw [← hC]; exact h
  rcases Nat.lt_or_ge k1 1 with h1 | h1
  · -- leaf 1: x = 5, y ≥ 7, z ≥ 11, w ≥ 89
    have ex : x = (5 : ℤ) := by
      have e : k1 = 0 := by omega
      rw [hx, e]
      norm_num
    refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (89 ^ 2 * w - 1)
      124 49 121 7921 5 1 1 1 x y z w 1169731200 hxp hyp hzp hwp a1 a2 a3 a4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ heq
    · rw [ex]; norm_num
    · exact fb_one (7 ^ 2) y
    · exact fb_one (11 ^ 2) z
    · exact fb_one (89 ^ 2) w
    · norm_num
  · rcases Nat.lt_or_ge k2 1 with h2 | h2
    · rcases Nat.lt_or_ge k3 1 with h3 | h3
      · -- z = 11
        have ez : z = (11 : ℤ) := by
          have e : k3 = 0 := by omega
          rw [hz, e]
          norm_num
        rcases Nat.lt_or_ge k1 2 with h1' | h1'
        · -- leaf 2: x = 125, y = 7, z = 11, w ≥ 89
          have ex : x = (125 : ℤ) := by
            have e : k1 = 1 := by omega
            rw [hx, e]
            norm_num
          have ey : y = (7 : ℤ) := by
            have e : k2 = 0 := by omega
            rw [hy, e]
            norm_num
          refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (89 ^ 2 * w - 1)
            3124 342 1330 7921 125 7 11 1 x y z w 1169731200 hxp hyp hzp hwp a1 a2 a3 a4
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ heq
          · rw [ex]; norm_num
          · rw [ey]; norm_num
          · rw [ez]; norm_num
          · exact fb_one (89 ^ 2) w
          · norm_num
        · -- leaf 3: x ≥ 3125, y = 7, z = 11, w ≥ 89
          have ex3125 : (3125 : ℤ) ≤ x := by
            rw [hx]
            have hn : (3125 : ℤ) = (5 : ℤ) ^ 5 := by norm_num
            rw [hn]
            exact zp 5 (by norm_num) (by omega : (5 : ℕ) ≤ 2 * k1 + 1)
          have ey : y = (7 : ℤ) := by
            have e : k2 = 0 := by omega
            rw [hy, e]
            norm_num
          refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (89 ^ 2 * w - 1)
            78124 342 1330 704968 3125 7 11 89 x y z w 1169731200
            hxp hyp hzp hwp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ heq
          · exact fb_le (5 ^ 2) 3125 x ex3125
          · rw [ey]; norm_num
          · rw [ez]; norm_num
          · exact fb_le (89 ^ 2) 89 w hw89
          · norm_num
      · -- k3 ≥ 1: leaf 4: x ≥ 125, y = 7, z ≥ 1331, w ≥ 89
        have ex125 : (125 : ℤ) ≤ x := by
          rw [hx]
          have hn : (125 : ℤ) = (5 : ℤ) ^ 3 := by norm_num
          rw [hn]
          exact zp 5 (by norm_num) (by omega : (3 : ℕ) ≤ 2 * k1 + 1)
        have ey : y = (7 : ℤ) := by
          have e : k2 = 0 := by omega
          rw [hy, e]
          norm_num
        have hz1331 : (1331 : ℤ) ≤ z := by
          rw [hz]
          have hn : (1331 : ℤ) = (11 : ℤ) ^ 3 := by norm_num
          rw [hn]
          exact zp 11 (by norm_num) (by omega : (3 : ℕ) ≤ 2 * k3 + 1)
        refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (89 ^ 2 * w - 1)
          3124 342 161050 704968 125 7 1331 89 x y z w 1169731200
          hxp hyp hzp hwp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ heq
        · exact fb_le (5 ^ 2) 125 x ex125
        · rw [ey]; norm_num
        · exact fb_le (11 ^ 2) 1331 z hz1331
        · exact fb_le (89 ^ 2) 89 w hw89
        · norm_num
    · -- k2 ≥ 1: leaf 5: x ≥ 125, y ≥ 343, z ≥ 11, w ≥ 89
      have ex125 : (125 : ℤ) ≤ x := by
        rw [hx]
        have hn : (125 : ℤ) = (5 : ℤ) ^ 3 := by norm_num
        rw [hn]
        exact zp 5 (by norm_num) (by omega : (3 : ℕ) ≤ 2 * k1 + 1)
      have hy343 : (343 : ℤ) ≤ y := by
        rw [hy]
        have hn : (343 : ℤ) = (7 : ℤ) ^ 3 := by norm_num
        rw [hn]
        exact zp 7 (by norm_num) (by omega : (3 : ℕ) ≤ 2 * k2 + 1)
      have hz11 : (11 : ℤ) ≤ z := by
        rw [hz]
        have hn : (11 : ℤ) = (11 : ℤ) ^ 1 := by norm_num
        rw [hn]
        exact zp 11 (by norm_num) (by omega : (1 : ℕ) ≤ 2 * k3 + 1)
      refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (89 ^ 2 * w - 1)
        3124 16806 1330 704968 125 343 11 89 x y z w 1169731200
        hxp hyp hzp hwp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ heq
      · exact fb_le (5 ^ 2) 125 x ex125
      · exact fb_le (7 ^ 2) 343 y hy343
      · exact fb_le (11 ^ 2) 11 z hz11
      · exact fb_le (89 ^ 2) 89 w hw89
      · norm_num
end AuxE7

namespace AuxE8
lemma leaf_gt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (_hv1 : 0 < v1) (_hv2 : 0 < v2) (_hv3 : 0 < v3) (_hv4 : 0 < v4)
    (h1 : u1 * x1 ≤ a1 * v1) (h2 : u2 * x2 ≤ a2 * v2) (h3 : u3 * x3 ≤ a3 * v3) (h4 : u4 * x4 ≤ a4 * v4)
    (hnum : C * (v1 * v2 * v3 * v4) < u1 * u2 * u3 * u4)
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have p1 : 0 ≤ u1 * x1 := mul_nonneg hu1 (le_of_lt hx1)
  have p2 : 0 ≤ u2 * x2 := mul_nonneg hu2 (le_of_lt hx2)
  have p3 : 0 ≤ u3 * x3 := mul_nonneg hu3 (le_of_lt hx3)
  have p4 : 0 ≤ u4 * x4 := mul_nonneg hu4 (le_of_lt hx4)
  have q1 : 0 ≤ a1 * v1 := le_trans p1 h1
  have q2 : 0 ≤ a2 * v2 := le_trans p2 h2
  have q3 : 0 ≤ a3 * v3 := le_trans p3 h3
  have q4 : 0 ≤ a4 * v4 := le_trans p4 h4
  have P2 : 0 ≤ (u1 * x1) * (u2 * x2) := mul_nonneg p1 p2
  have Q2 : 0 ≤ (a1 * v1) * (a2 * v2) := mul_nonneg q1 q2
  have P3 : 0 ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) := mul_nonneg P2 p3
  have Q3 : 0 ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) := mul_nonneg Q2 q3
  have h12 : (u1 * x1) * (u2 * x2) ≤ (a1 * v1) * (a2 * v2) := mul_le_mul h1 h2 p2 q1
  have h123 : (u1 * x1) * (u2 * x2) * (u3 * x3) ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) :=
    mul_le_mul h12 h3 p3 Q2
  have h1234 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) ≤
      (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := mul_le_mul h123 h4 p4 Q3
  have key : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        = (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) := by ring
      _ ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := h1234
      _ = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have hx : 0 < x1 * x2 * x3 * x4 := by positivity
  have hcontra : (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) <
      (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := mul_lt_mul_of_pos_right hnum hx
  have hge : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        ≤ (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := key
      _ = (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) := by rw [heq]
      _ = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hge)

lemma leaf_lt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : a1 * v1 ≤ u1 * x1) (h2 : a2 * v2 ≤ u2 * x2) (h3 : a3 * v3 ≤ u3 * x3) (h4 : a4 * v4 ≤ u4 * x4)
    (hnum : u1 * u2 * u3 * u4 < C * (v1 * v2 * v3 * v4))
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have e1 : 0 ≤ a1 * v1 := mul_nonneg ha1 hv1.le
  have e2 : 0 ≤ a2 * v2 := mul_nonneg ha2 hv2.le
  have e3 : 0 ≤ a3 * v3 := mul_nonneg ha3 hv3.le
  have e4 : 0 ≤ a4 * v4 := mul_nonneg ha4 hv4.le
  have p1 : 0 ≤ u1 * x1 := le_trans e1 h1
  have p2 : 0 ≤ u2 * x2 := le_trans e2 h2
  have p3 : 0 ≤ u3 * x3 := le_trans e3 h3
  have p4 : 0 ≤ u4 * x4 := le_trans e4 h4
  have h12 : (a1 * v1) * (a2 * v2) ≤ (u1 * x1) * (u2 * x2) :=
    le_trans (mul_le_mul_of_nonneg_right h1 e2) (mul_le_mul_of_nonneg_left h2 p1)
  have h123 : (a1 * v1) * (a2 * v2) * (a3 * v3) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) :=
    le_trans (mul_le_mul_of_nonneg_right h12 e3)
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg p1 p2))
  have h1234 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) :=
    le_trans (mul_le_mul_of_nonneg_right h123 e4)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg p1 p2) p3))
  have key1 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have key2 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) = (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := by ring
  rw [key1, key2] at h1234
  rw [heq] at h1234
  have key3 : (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  rw [key3] at h1234
  have hX : 0 < x1 * x2 * x3 * x4 := by positivity
  have hCV : C * (v1 * v2 * v3 * v4) ≤ u1 * u2 * u3 * u4 :=
    le_of_mul_le_mul_right h1234 hX
  linarith

private lemma zp (p : ℕ) (hp : 0 < p) {i j : ℕ} (h : i ≤ j) : (p : ℤ) ^ i ≤ (p : ℤ) ^ j :=
  mod_cast Nat.pow_le_pow_right hp h

lemma no_sol_5_7_11_97 (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 97 ^ (2 * k + 1)) :
    ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (97 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (97 - 1) *
        (5 * 7 * 11 * 97 + (5 - 1) * (7 - 1) * (11 - 1) * (97 - 1)) * (x * y * z * w)) := by
  obtain ⟨k1, hx⟩ := hx
  obtain ⟨k2, hy⟩ := hy
  obtain ⟨k3, hz⟩ := hz
  obtain ⟨k4, hw⟩ := hw
  have hx0 : (1 : ℤ) ≤ x := by
    rw [hx]
    calc (1 : ℤ) = (5 : ℤ) ^ 0 := by norm_num
      _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := zp 5 (by norm_num) (Nat.zero_le _)
  have hy0 : (1 : ℤ) ≤ y := by
    rw [hy]
    calc (1 : ℤ) = (7 : ℤ) ^ 0 := by norm_num
      _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := zp 7 (by norm_num) (Nat.zero_le _)
  have hz0 : (1 : ℤ) ≤ z := by
    rw [hz]
    calc (1 : ℤ) = (11 : ℤ) ^ 0 := by norm_num
      _ ≤ (11 : ℤ) ^ (2 * k3 + 1) := zp 11 (by norm_num) (Nat.zero_le _)
  have hw0 : (1 : ℤ) ≤ w := by
    rw [hw]
    calc (1 : ℤ) = (97 : ℤ) ^ 0 := by norm_num
      _ ≤ (97 : ℤ) ^ (2 * k4 + 1) := zp 97 (by norm_num) (Nat.zero_le _)
  have hx' : (0 : ℤ) < x := by linarith
  have hy' : (0 : ℤ) < y := by linarith
  have hz' : (0 : ℤ) < z := by linarith
  have hw' : (0 : ℤ) < w := by linarith
  have hz11 : (11 : ℤ) ≤ z := by
    rw [hz]
    calc (11 : ℤ) = (11 : ℤ) ^ 1 := by norm_num
      _ ≤ (11 : ℤ) ^ (2 * k3 + 1) := zp 11 (by norm_num) (by omega)
  have hw97 : (97 : ℤ) ≤ w := by
    rw [hw]
    calc (97 : ℤ) = (97 : ℤ) ^ 1 := by norm_num
      _ ≤ (97 : ℤ) ^ (2 * k4 + 1) := zp 97 (by norm_num) (by omega)
  intro h
  have hC : (5 - 1 : ℤ) * (7 - 1) * (11 - 1) * (97 - 1) *
      (5 * 7 * 11 * 97 + (5 - 1) * (7 - 1) * (11 - 1) * (97 - 1)) = (1391270400 : ℤ) := by norm_num
  have heq : (5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (97 ^ 2 * w - 1) =
      (1391270400 : ℤ) * (x * y * z * w) := by
    rw [← hC]
    exact h
  rcases Nat.lt_or_ge k1 1 with h1 | h1
  · have ex : x = (5 : ℤ) := by
      have e : k1 = 0 := by omega
      rw [hx, e]
      norm_num
    refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (97 ^ 2 * w - 1)
      124 49 121 9409 5 1 1 1 x y z w (1391270400 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by norm_num) heq
    · exact hx'
    · exact hy'
    · exact hz'
    · exact hw'
    · norm_num; linarith
    · norm_num; linarith
    · norm_num; linarith
    · norm_num; linarith
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · rw [ex]; norm_num
    · nlinarith
    · nlinarith
    · nlinarith
  · rcases Nat.lt_or_ge k2 1 with h2 | h2
    · have hx125 : (125 : ℤ) ≤ x := by
        rw [hx]
        calc (125 : ℤ) = (5 : ℤ) ^ 3 := by norm_num
          _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := zp 5 (by norm_num) (by omega)
      have ey : y = (7 : ℤ) := by
        have e : k2 = 0 := by omega
        rw [hy, e]
        norm_num
      refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (97 ^ 2 * w - 1)
        25 342 121 9409 1 7 1 1 x y z w (1391270400 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (by norm_num) heq
      · exact hx'
      · exact hy'
      · exact hz'
      · exact hw'
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · nlinarith
      · rw [ey]; norm_num
      · nlinarith
      · nlinarith
    · have hx125 : (125 : ℤ) ≤ x := by
        rw [hx]
        calc (125 : ℤ) = (5 : ℤ) ^ 3 := by norm_num
          _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := zp 5 (by norm_num) (by omega)
      have hy343 : (343 : ℤ) ≤ y := by
        rw [hy]
        calc (343 : ℤ) = (7 : ℤ) ^ 3 := by norm_num
          _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := zp 7 (by norm_num) (by omega)
      refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (97 ^ 2 * w - 1)
        3124 16806 1330 912672 125 343 11 97 x y z w (1391270400 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ (by norm_num) heq
      · exact hx'
      · exact hy'
      · exact hz'
      · exact hw'
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith
end AuxE8

namespace AuxE9
lemma leaf_gt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (_hv1 : 0 < v1) (_hv2 : 0 < v2) (_hv3 : 0 < v3) (_hv4 : 0 < v4)
    (h1 : u1 * x1 ≤ a1 * v1) (h2 : u2 * x2 ≤ a2 * v2) (h3 : u3 * x3 ≤ a3 * v3) (h4 : u4 * x4 ≤ a4 * v4)
    (hnum : C * (v1 * v2 * v3 * v4) < u1 * u2 * u3 * u4)
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have p1 : 0 ≤ u1 * x1 := mul_nonneg hu1 (le_of_lt hx1)
  have p2 : 0 ≤ u2 * x2 := mul_nonneg hu2 (le_of_lt hx2)
  have p3 : 0 ≤ u3 * x3 := mul_nonneg hu3 (le_of_lt hx3)
  have p4 : 0 ≤ u4 * x4 := mul_nonneg hu4 (le_of_lt hx4)
  have q1 : 0 ≤ a1 * v1 := le_trans p1 h1
  have q2 : 0 ≤ a2 * v2 := le_trans p2 h2
  have q3 : 0 ≤ a3 * v3 := le_trans p3 h3
  have q4 : 0 ≤ a4 * v4 := le_trans p4 h4
  have P2 : 0 ≤ (u1 * x1) * (u2 * x2) := mul_nonneg p1 p2
  have Q2 : 0 ≤ (a1 * v1) * (a2 * v2) := mul_nonneg q1 q2
  have P3 : 0 ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) := mul_nonneg P2 p3
  have Q3 : 0 ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) := mul_nonneg Q2 q3
  have h12 : (u1 * x1) * (u2 * x2) ≤ (a1 * v1) * (a2 * v2) := mul_le_mul h1 h2 p2 q1
  have h123 : (u1 * x1) * (u2 * x2) * (u3 * x3) ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) :=
    mul_le_mul h12 h3 p3 Q2
  have h1234 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) ≤
      (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := mul_le_mul h123 h4 p4 Q3
  have key : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        = (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) := by ring
      _ ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := h1234
      _ = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have hx : 0 < x1 * x2 * x3 * x4 := by positivity
  have hcontra : (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) <
      (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := mul_lt_mul_of_pos_right hnum hx
  have hge : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        ≤ (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := key
      _ = (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) := by rw [heq]
      _ = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hge)

lemma leaf_lt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : a1 * v1 ≤ u1 * x1) (h2 : a2 * v2 ≤ u2 * x2) (h3 : a3 * v3 ≤ u3 * x3) (h4 : a4 * v4 ≤ u4 * x4)
    (hnum : u1 * u2 * u3 * u4 < C * (v1 * v2 * v3 * v4))
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have e1 : 0 ≤ a1 * v1 := mul_nonneg ha1 hv1.le
  have e2 : 0 ≤ a2 * v2 := mul_nonneg ha2 hv2.le
  have e3 : 0 ≤ a3 * v3 := mul_nonneg ha3 hv3.le
  have e4 : 0 ≤ a4 * v4 := mul_nonneg ha4 hv4.le
  have p1 : 0 ≤ u1 * x1 := le_trans e1 h1
  have p2 : 0 ≤ u2 * x2 := le_trans e2 h2
  have p3 : 0 ≤ u3 * x3 := le_trans e3 h3
  have p4 : 0 ≤ u4 * x4 := le_trans e4 h4
  have h12 : (a1 * v1) * (a2 * v2) ≤ (u1 * x1) * (u2 * x2) :=
    le_trans (mul_le_mul_of_nonneg_right h1 e2) (mul_le_mul_of_nonneg_left h2 p1)
  have h123 : (a1 * v1) * (a2 * v2) * (a3 * v3) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) :=
    le_trans (mul_le_mul_of_nonneg_right h12 e3)
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg p1 p2))
  have h1234 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) :=
    le_trans (mul_le_mul_of_nonneg_right h123 e4)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg p1 p2) p3))
  have key1 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have key2 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) = (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := by ring
  rw [key1, key2] at h1234
  rw [heq] at h1234
  have key3 : (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  rw [key3] at h1234
  have hX : 0 < x1 * x2 * x3 * x4 := by positivity
  have hCV : C * (v1 * v2 * v3 * v4) ≤ u1 * u2 * u3 * u4 :=
    le_of_mul_le_mul_right h1234 hX
  linarith

private lemma e9zp (p : ℕ) (hp : 0 < p) {i j : ℕ} (h : i ≤ j) : (p : ℤ) ^ i ≤ (p : ℤ) ^ j :=
  mod_cast Nat.pow_le_pow_right hp h

lemma no_sol_5_7_11_101 (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 101 ^ (2 * k + 1)) :
    ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (101 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (101 - 1) *
        (5 * 7 * 11 * 101 + (5 - 1) * (7 - 1) * (11 - 1) * (101 - 1)) * (x * y * z * w)) := by
  obtain ⟨k1, hx⟩ := hx
  obtain ⟨k2, hy⟩ := hy
  obtain ⟨k3, hz⟩ := hz
  obtain ⟨k4, hw⟩ := hw
  have hx0 : (1 : ℤ) ≤ x := by
    rw [hx]
    calc (1 : ℤ) = (5 : ℤ) ^ 0 := by norm_num
      _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := e9zp 5 (by norm_num) (Nat.zero_le _)
  have hy0 : (1 : ℤ) ≤ y := by
    rw [hy]
    calc (1 : ℤ) = (7 : ℤ) ^ 0 := by norm_num
      _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := e9zp 7 (by norm_num) (Nat.zero_le _)
  have hz0 : (1 : ℤ) ≤ z := by
    rw [hz]
    calc (1 : ℤ) = (11 : ℤ) ^ 0 := by norm_num
      _ ≤ (11 : ℤ) ^ (2 * k3 + 1) := e9zp 11 (by norm_num) (Nat.zero_le _)
  have hw0 : (1 : ℤ) ≤ w := by
    rw [hw]
    calc (1 : ℤ) = (101 : ℤ) ^ 0 := by norm_num
      _ ≤ (101 : ℤ) ^ (2 * k4 + 1) := e9zp 101 (by norm_num) (Nat.zero_le _)
  have hx' : (0 : ℤ) < x := by linarith
  have hy' : (0 : ℤ) < y := by linarith
  have hzp : (0 : ℤ) < z := by linarith
  have hwp : (0 : ℤ) < w := by linarith
  have hz11 : (11 : ℤ) ≤ z := by
    rw [hz]
    calc (11 : ℤ) = (11 : ℤ) ^ 1 := by norm_num
      _ ≤ (11 : ℤ) ^ (2 * k3 + 1) := e9zp 11 (by norm_num) (by omega)
  have hw101 : (101 : ℤ) ≤ w := by
    rw [hw]
    calc (101 : ℤ) = (101 : ℤ) ^ 1 := by norm_num
      _ ≤ (101 : ℤ) ^ (2 * k4 + 1) := e9zp 101 (by norm_num) (by omega)
  intro h
  have hC : (5 - 1 : ℤ) * (7 - 1) * (11 - 1) * (101 - 1) *
      (5 * 7 * 11 * 101 + (5 - 1) * (7 - 1) * (11 - 1) * (101 - 1)) = (1509240000 : ℤ) := by norm_num
  have heq : (5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (101 ^ 2 * w - 1) =
      (1509240000 : ℤ) * (x * y * z * w) := by
    rw [← hC]
    exact h
  rcases Nat.lt_or_ge k1 1 with h1 | h1
  · -- k1 = 0, x = 5
    have ex : x = (5 : ℤ) := by
      have e : k1 = 0 := by omega
      rw [hx, e]
      norm_num
    refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (101 ^ 2 * w - 1)
      124 49 121 10201 5 1 1 1 x y z w (1509240000 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by norm_num) heq
    · exact hx'
    · exact hy'
    · exact hzp
    · exact hwp
    · norm_num; linarith
    · norm_num; linarith
    · norm_num; linarith
    · norm_num; linarith
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · rw [ex]; norm_num
    · norm_num
    · norm_num
    · norm_num
  · rcases Nat.lt_or_ge k2 1 with h2 | h2
    · -- k1 >= 1 (x >= 125), k2 = 0 (y = 7)
      have hx125 : (125 : ℤ) ≤ x := by
        rw [hx]
        calc (125 : ℤ) = (5 : ℤ) ^ 3 := by norm_num
          _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := e9zp 5 (by norm_num) (by omega)
      have ey : y = (7 : ℤ) := by
        have e : k2 = 0 := by omega
        rw [hy, e]
        norm_num
      refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (101 ^ 2 * w - 1)
        25 342 121 10201 1 7 1 1 x y z w (1509240000 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (by norm_num) heq
      · exact hx'
      · exact hy'
      · exact hzp
      · exact hwp
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · rw [ey]; norm_num
      · norm_num
      · norm_num
    · -- k1 >= 1, k2 >= 1: x >= 125, y >= 343
      have hx125 : (125 : ℤ) ≤ x := by
        rw [hx]
        calc (125 : ℤ) = (5 : ℤ) ^ 3 := by norm_num
          _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := e9zp 5 (by norm_num) (by omega)
      have hy343 : (343 : ℤ) ≤ y := by
        rw [hy]
        calc (343 : ℤ) = (7 : ℤ) ^ 3 := by norm_num
          _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := e9zp 7 (by norm_num) (by omega)
      refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (101 ^ 2 * w - 1)
        3124 16806 1330 1030300 125 343 11 101 x y z w (1509240000 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ (by norm_num) heq
      · exact hx'
      · exact hy'
      · exact hzp
      · exact hwp
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num; nlinarith
      · norm_num; nlinarith
      · norm_num; nlinarith
      · norm_num; nlinarith
end AuxE9

namespace AuxE10
lemma leaf_gt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : u1 * x1 ≤ a1 * v1) (h2 : u2 * x2 ≤ a2 * v2) (h3 : u3 * x3 ≤ a3 * v3) (h4 : u4 * x4 ≤ a4 * v4)
    (hnum : C * (v1 * v2 * v3 * v4) < u1 * u2 * u3 * u4)
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have p1 : 0 ≤ u1 * x1 := mul_nonneg hu1 (le_of_lt hx1)
  have p2 : 0 ≤ u2 * x2 := mul_nonneg hu2 (le_of_lt hx2)
  have p3 : 0 ≤ u3 * x3 := mul_nonneg hu3 (le_of_lt hx3)
  have p4 : 0 ≤ u4 * x4 := mul_nonneg hu4 (le_of_lt hx4)
  have q1 : 0 ≤ a1 * v1 := le_trans p1 h1
  have q2 : 0 ≤ a2 * v2 := le_trans p2 h2
  have q3 : 0 ≤ a3 * v3 := le_trans p3 h3
  have q4 : 0 ≤ a4 * v4 := le_trans p4 h4
  have P2 : 0 ≤ (u1 * x1) * (u2 * x2) := mul_nonneg p1 p2
  have Q2 : 0 ≤ (a1 * v1) * (a2 * v2) := mul_nonneg q1 q2
  have P3 : 0 ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) := mul_nonneg P2 p3
  have Q3 : 0 ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) := mul_nonneg Q2 q3
  have h12 : (u1 * x1) * (u2 * x2) ≤ (a1 * v1) * (a2 * v2) := mul_le_mul h1 h2 p2 q1
  have h123 : (u1 * x1) * (u2 * x2) * (u3 * x3) ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) :=
    mul_le_mul h12 h3 p3 Q2
  have h1234 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) ≤
      (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := mul_le_mul h123 h4 p4 Q3
  have key : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        = (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) := by ring
      _ ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := h1234
      _ = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have hx : 0 < x1 * x2 * x3 * x4 := by positivity
  have hcontra : (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) <
      (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := mul_lt_mul_of_pos_right hnum hx
  have hge : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        ≤ (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := key
      _ = (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) := by rw [heq]
      _ = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hge)

lemma leaf_lt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : a1 * v1 ≤ u1 * x1) (h2 : a2 * v2 ≤ u2 * x2) (h3 : a3 * v3 ≤ u3 * x3) (h4 : a4 * v4 ≤ u4 * x4)
    (hnum : u1 * u2 * u3 * u4 < C * (v1 * v2 * v3 * v4))
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have e1 : 0 ≤ a1 * v1 := mul_nonneg ha1 hv1.le
  have e2 : 0 ≤ a2 * v2 := mul_nonneg ha2 hv2.le
  have e3 : 0 ≤ a3 * v3 := mul_nonneg ha3 hv3.le
  have e4 : 0 ≤ a4 * v4 := mul_nonneg ha4 hv4.le
  have p1 : 0 ≤ u1 * x1 := le_trans e1 h1
  have p2 : 0 ≤ u2 * x2 := le_trans e2 h2
  have p3 : 0 ≤ u3 * x3 := le_trans e3 h3
  have p4 : 0 ≤ u4 * x4 := le_trans e4 h4
  have h12 : (a1 * v1) * (a2 * v2) ≤ (u1 * x1) * (u2 * x2) :=
    le_trans (mul_le_mul_of_nonneg_right h1 e2) (mul_le_mul_of_nonneg_left h2 p1)
  have h123 : (a1 * v1) * (a2 * v2) * (a3 * v3) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) :=
    le_trans (mul_le_mul_of_nonneg_right h12 e3)
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg p1 p2))
  have h1234 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) :=
    le_trans (mul_le_mul_of_nonneg_right h123 e4)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg p1 p2) p3))
  have key1 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have key2 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) = (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := by ring
  rw [key1, key2] at h1234
  rw [heq] at h1234
  have key3 : (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  rw [key3] at h1234
  have hX : 0 < x1 * x2 * x3 * x4 := by positivity
  have hCV : C * (v1 * v2 * v3 * v4) ≤ u1 * u2 * u3 * u4 :=
    le_of_mul_le_mul_right h1234 hX
  linarith

lemma no_sol_5_7_11_103 (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 103 ^ (2 * k + 1)) :
    ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (103 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (103 - 1) *
        (5 * 7 * 11 * 103 + (5 - 1) * (7 - 1) * (11 - 1) * (103 - 1)) * (x * y * z * w)) := by
  intro hEq
  obtain ⟨k1, rfl⟩ := hx
  obtain ⟨k2, rfl⟩ := hy
  obtain ⟨k3, rfl⟩ := hz
  obtain ⟨k4, rfl⟩ := hw
  have p1 : (1 : ℤ) ≤ (5 : ℤ) ^ (2 * k1 + 1) := by
    exact_mod_cast Nat.one_le_pow _ 5 (by omega)
  have p2 : (1 : ℤ) ≤ (7 : ℤ) ^ (2 * k2 + 1) := by
    exact_mod_cast Nat.one_le_pow _ 7 (by omega)
  have p3 : (1 : ℤ) ≤ (11 : ℤ) ^ (2 * k3 + 1) := by
    exact_mod_cast Nat.one_le_pow _ 11 (by omega)
  have p4 : (1 : ℤ) ≤ (103 : ℤ) ^ (2 * k4 + 1) := by
    exact_mod_cast Nat.one_le_pow _ 103 (by omega)
  rcases Nat.lt_or_ge k1 1 with h1 | h1
  · -- x = 5^1: leaf 1
    exact absurd hEq (leaf_lt
      (a1 := (5 : ℤ) ^ 2 * (5 : ℤ) ^ (2 * k1 + 1) - 1)
      (a2 := (7 : ℤ) ^ 2 * (7 : ℤ) ^ (2 * k2 + 1) - 1)
      (a3 := (11 : ℤ) ^ 2 * (11 : ℤ) ^ (2 * k3 + 1) - 1)
      (a4 := (103 : ℤ) ^ 2 * (103 : ℤ) ^ (2 * k4 + 1) - 1)
      (u1 := 124) (u2 := 49) (u3 := 121) (u4 := 10609)
      (v1 := 5) (v2 := 1) (v3 := 1) (v4 := 1)
      (x1 := (5 : ℤ) ^ (2 * k1 + 1)) (x2 := (7 : ℤ) ^ (2 * k2 + 1))
      (x3 := (11 : ℤ) ^ (2 * k3 + 1)) (x4 := (103 : ℤ) ^ (2 * k4 + 1))
      (C := 1570024800)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (by nlinarith [p1]) (by nlinarith [p2]) (by nlinarith [p3]) (by nlinarith [p4])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by have hk : (2 * k1 + 1 : ℕ) = 1 := by omega
          rw [hk, pow_one]
          norm_num)
      (by nlinarith [p2]) (by nlinarith [p3]) (by nlinarith [p4])
      (by norm_num))
  · -- x >= 5^3
    have X3 : (125 : ℤ) ≤ (5 : ℤ) ^ (2 * k1 + 1) := by
      exact_mod_cast Nat.le_trans (by norm_num : (125 : ℕ) ≤ 5 ^ 3)
        (Nat.pow_le_pow_right (by norm_num) (by omega : (3 : ℕ) ≤ 2 * k1 + 1))
    have Z1 : (11 : ℤ) ≤ (11 : ℤ) ^ (2 * k3 + 1) := by
      exact_mod_cast Nat.le_trans (by norm_num : (11 : ℕ) ≤ 11 ^ 1)
        (Nat.pow_le_pow_right (by norm_num) (by omega : (1 : ℕ) ≤ 2 * k3 + 1))
    have W1 : (103 : ℤ) ≤ (103 : ℤ) ^ (2 * k4 + 1) := by
      exact_mod_cast Nat.le_trans (by norm_num : (103 : ℕ) ≤ 103 ^ 1)
        (Nat.pow_le_pow_right (by norm_num) (by omega : (1 : ℕ) ≤ 2 * k4 + 1))
    rcases Nat.lt_or_ge k2 1 with h2 | h2
    · -- y = 7^1: leaf 2
      exact absurd hEq (leaf_lt
        (a1 := (5 : ℤ) ^ 2 * (5 : ℤ) ^ (2 * k1 + 1) - 1)
        (a2 := (7 : ℤ) ^ 2 * (7 : ℤ) ^ (2 * k2 + 1) - 1)
        (a3 := (11 : ℤ) ^ 2 * (11 : ℤ) ^ (2 * k3 + 1) - 1)
        (a4 := (103 : ℤ) ^ 2 * (103 : ℤ) ^ (2 * k4 + 1) - 1)
        (u1 := 25) (u2 := 342) (u3 := 121) (u4 := 10609)
        (v1 := 1) (v2 := 7) (v3 := 1) (v4 := 1)
        (x1 := (5 : ℤ) ^ (2 * k1 + 1)) (x2 := (7 : ℤ) ^ (2 * k2 + 1))
        (x3 := (11 : ℤ) ^ (2 * k3 + 1)) (x4 := (103 : ℤ) ^ (2 * k4 + 1))
        (C := 1570024800)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (by nlinarith [p1]) (by nlinarith [p2]) (by nlinarith [p3]) (by nlinarith [p4])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by nlinarith [p1])
        (by have hk : (2 * k2 + 1 : ℕ) = 1 := by omega
            rw [hk, pow_one]
            norm_num)
        (by nlinarith [p3]) (by nlinarith [p4])
        (by norm_num))
    · -- y >= 7^3: leaf 3
      have Y3 : (343 : ℤ) ≤ (7 : ℤ) ^ (2 * k2 + 1) := by
        exact_mod_cast Nat.le_trans (by norm_num : (343 : ℕ) ≤ 7 ^ 3)
          (Nat.pow_le_pow_right (by norm_num) (by omega : (3 : ℕ) ≤ 2 * k2 + 1))
      exact absurd hEq (leaf_gt
        (a1 := (5 : ℤ) ^ 2 * (5 : ℤ) ^ (2 * k1 + 1) - 1)
        (a2 := (7 : ℤ) ^ 2 * (7 : ℤ) ^ (2 * k2 + 1) - 1)
        (a3 := (11 : ℤ) ^ 2 * (11 : ℤ) ^ (2 * k3 + 1) - 1)
        (a4 := (103 : ℤ) ^ 2 * (103 : ℤ) ^ (2 * k4 + 1) - 1)
        (u1 := 3124) (u2 := 16806) (u3 := 1330) (u4 := 1092726)
        (v1 := 125) (v2 := 343) (v3 := 11) (v4 := 103)
        (x1 := (5 : ℤ) ^ (2 * k1 + 1)) (x2 := (7 : ℤ) ^ (2 * k2 + 1))
        (x3 := (11 : ℤ) ^ (2 * k3 + 1)) (x4 := (103 : ℤ) ^ (2 * k4 + 1))
        (C := 1570024800)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by nlinarith [X3]) (by nlinarith [Y3]) (by nlinarith [Z1]) (by nlinarith [W1])
        (by norm_num))
end AuxE10

namespace AuxE11
lemma leaf_gt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (_hv1 : 0 < v1) (_hv2 : 0 < v2) (_hv3 : 0 < v3) (_hv4 : 0 < v4)
    (h1 : u1 * x1 ≤ a1 * v1) (h2 : u2 * x2 ≤ a2 * v2) (h3 : u3 * x3 ≤ a3 * v3) (h4 : u4 * x4 ≤ a4 * v4)
    (hnum : C * (v1 * v2 * v3 * v4) < u1 * u2 * u3 * u4)
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have p1 : 0 ≤ u1 * x1 := mul_nonneg hu1 (le_of_lt hx1)
  have p2 : 0 ≤ u2 * x2 := mul_nonneg hu2 (le_of_lt hx2)
  have p3 : 0 ≤ u3 * x3 := mul_nonneg hu3 (le_of_lt hx3)
  have p4 : 0 ≤ u4 * x4 := mul_nonneg hu4 (le_of_lt hx4)
  have q1 : 0 ≤ a1 * v1 := le_trans p1 h1
  have q2 : 0 ≤ a2 * v2 := le_trans p2 h2
  have q3 : 0 ≤ a3 * v3 := le_trans p3 h3
  have q4 : 0 ≤ a4 * v4 := le_trans p4 h4
  have P2 : 0 ≤ (u1 * x1) * (u2 * x2) := mul_nonneg p1 p2
  have Q2 : 0 ≤ (a1 * v1) * (a2 * v2) := mul_nonneg q1 q2
  have P3 : 0 ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) := mul_nonneg P2 p3
  have Q3 : 0 ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) := mul_nonneg Q2 q3
  have h12 : (u1 * x1) * (u2 * x2) ≤ (a1 * v1) * (a2 * v2) := mul_le_mul h1 h2 p2 q1
  have h123 : (u1 * x1) * (u2 * x2) * (u3 * x3) ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) :=
    mul_le_mul h12 h3 p3 Q2
  have h1234 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) ≤
      (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := mul_le_mul h123 h4 p4 Q3
  have key : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        = (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) := by ring
      _ ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := h1234
      _ = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have hx : 0 < x1 * x2 * x3 * x4 := by positivity
  have hcontra : (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) <
      (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := mul_lt_mul_of_pos_right hnum hx
  have hge : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        ≤ (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := key
      _ = (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) := by rw [heq]
      _ = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hge)

lemma leaf_lt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : a1 * v1 ≤ u1 * x1) (h2 : a2 * v2 ≤ u2 * x2) (h3 : a3 * v3 ≤ u3 * x3) (h4 : a4 * v4 ≤ u4 * x4)
    (hnum : u1 * u2 * u3 * u4 < C * (v1 * v2 * v3 * v4))
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have e1 : 0 ≤ a1 * v1 := mul_nonneg ha1 hv1.le
  have e2 : 0 ≤ a2 * v2 := mul_nonneg ha2 hv2.le
  have e3 : 0 ≤ a3 * v3 := mul_nonneg ha3 hv3.le
  have e4 : 0 ≤ a4 * v4 := mul_nonneg ha4 hv4.le
  have p1 : 0 ≤ u1 * x1 := le_trans e1 h1
  have p2 : 0 ≤ u2 * x2 := le_trans e2 h2
  have p3 : 0 ≤ u3 * x3 := le_trans e3 h3
  have p4 : 0 ≤ u4 * x4 := le_trans e4 h4
  have h12 : (a1 * v1) * (a2 * v2) ≤ (u1 * x1) * (u2 * x2) :=
    le_trans (mul_le_mul_of_nonneg_right h1 e2) (mul_le_mul_of_nonneg_left h2 p1)
  have h123 : (a1 * v1) * (a2 * v2) * (a3 * v3) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) :=
    le_trans (mul_le_mul_of_nonneg_right h12 e3)
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg p1 p2))
  have h1234 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) :=
    le_trans (mul_le_mul_of_nonneg_right h123 e4)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg p1 p2) p3))
  have key1 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have key2 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) = (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := by ring
  rw [key1, key2] at h1234
  rw [heq] at h1234
  have key3 : (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  rw [key3] at h1234
  have hX : 0 < x1 * x2 * x3 * x4 := by positivity
  have hCV : C * (v1 * v2 * v3 * v4) ≤ u1 * u2 * u3 * u4 :=
    le_of_mul_le_mul_right h1234 hX
  linarith

private lemma zp (p : ℕ) (hp : 0 < p) {i j : ℕ} (h : i ≤ j) : (p : ℤ) ^ i ≤ (p : ℤ) ^ j :=
  mod_cast Nat.pow_le_pow_right hp h

/-- factor bound: x₀ ≤ x  gives  (P x₀ - 1) x ≤ (P x - 1) x₀ -/
private lemma fb_le (P x₀ x : ℤ) (hx : x₀ ≤ x) : (P * x₀ - 1) * x ≤ (P * x - 1) * x₀ := by
  have h : (P * x - 1) * x₀ - (P * x₀ - 1) * x = x - x₀ := by ring
  linarith

/-- trivial bound (P x - 1) * 1 ≤ P x -/
private lemma fb_one (P x : ℤ) : (P * x - 1) * 1 ≤ P * x := by
  have h : (P * x : ℤ) - (P * x - 1) * 1 = 1 := by ring
  linarith

lemma no_sol_5_7_11_107 (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 107 ^ (2 * k + 1)) :
    ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (107 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (107 - 1) *
        (5 * 7 * 11 * 107 + (5 - 1) * (7 - 1) * (11 - 1) * (107 - 1)) * (x * y * z * w)) := by
  obtain ⟨k1, hx⟩ := hx
  obtain ⟨k2, hy⟩ := hy
  obtain ⟨k3, hz⟩ := hz
  obtain ⟨k4, hw⟩ := hw
  have hxp : (0 : ℤ) < x := by rw [hx]; positivity
  have hyp : (0 : ℤ) < y := by rw [hy]; positivity
  have hzp : (0 : ℤ) < z := by rw [hz]; positivity
  have hwp : (0 : ℤ) < w := by rw [hw]; positivity
  have a1 : 0 ≤ (5 : ℤ) ^ 2 * x - 1 := by norm_num; linarith
  have a2 : 0 ≤ (7 : ℤ) ^ 2 * y - 1 := by norm_num; linarith
  have a3 : 0 ≤ (11 : ℤ) ^ 2 * z - 1 := by norm_num; linarith
  have a4 : 0 ≤ (107 : ℤ) ^ 2 * w - 1 := by norm_num; linarith
  have hw107 : (107 : ℤ) ≤ w := by
    rw [hw]
    exact zp 107 (by norm_num) (by omega : (1 : ℕ) ≤ 2 * k4 + 1)
  intro h
  have hC : (5 - 1 : ℤ) * (7 - 1) * (11 - 1) * (107 - 1) *
      (5 * 7 * 11 * 107 + (5 - 1) * (7 - 1) * (11 - 1) * (107 - 1)) = (1695194400 : ℤ) := by norm_num
  have heq : (5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (107 ^ 2 * w - 1) =
      (1695194400 : ℤ) * (x * y * z * w) := by rw [← hC]; exact h
  rcases Nat.lt_or_ge k1 1 with h1 | h1
  · -- leaf 1: x = 5
    have ex : x = (5 : ℤ) := by
      have e : k1 = 0 := by omega
      rw [hx, e]
      norm_num
    refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (107 ^ 2 * w - 1)
      124 49 121 11449 5 1 1 1 x y z w 1695194400 hxp hyp hzp hwp a1 a2 a3 a4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ heq
    · rw [ex]; norm_num
    · exact fb_one (7 ^ 2) y
    · exact fb_one (11 ^ 2) z
    · exact fb_one (107 ^ 2) w
    · norm_num
  · rcases Nat.lt_or_ge k2 1 with h2 | h2
    · -- leaf 2: x ≥ 125, y = 7
      have ey : y = (7 : ℤ) := by
        have e : k2 = 0 := by omega
        rw [hy, e]
        norm_num
      refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (107 ^ 2 * w - 1)
        25 342 121 11449 1 7 1 1 x y z w 1695194400 hxp hyp hzp hwp a1 a2 a3 a4
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ heq
      · exact fb_one (5 ^ 2) x
      · rw [ey]; norm_num
      · exact fb_one (11 ^ 2) z
      · exact fb_one (107 ^ 2) w
      · norm_num
    · rcases Nat.lt_or_ge k3 1 with h3 | h3
      · -- z = 11
        have ez : z = (11 : ℤ) := by
          have e : k3 = 0 := by omega
          rw [hz, e]
          norm_num
        rcases Nat.lt_or_ge k1 2 with h1' | h1'
        · rcases Nat.lt_or_ge k2 2 with h2' | h2'
          · -- leaf 3: x = 125, y = 343, z = 11, w ≥ 107
            have ex : x = (125 : ℤ) := by
              have e : k1 = 1 := by omega
              rw [hx, e]
              norm_num
            have ey : y = (343 : ℤ) := by
              have e : k2 = 1 := by omega
              rw [hy, e]
              norm_num
            refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (107 ^ 2 * w - 1)
              3124 16806 1330 11449 125 343 11 1 x y z w 1695194400 hxp hyp hzp hwp a1 a2 a3 a4
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ heq
            · rw [ex]; norm_num
            · rw [ey]; norm_num
            · rw [ez]; norm_num
            · exact fb_one (107 ^ 2) w
            · norm_num
          · -- leaf 4: x = 125, y ≥ 16807, z = 11, w ≥ 107
            have ex : x = (125 : ℤ) := by
              have e : k1 = 1 := by omega
              rw [hx, e]
              norm_num
            have hy' : (16807 : ℤ) ≤ y := by
              rw [hy]
              exact zp 7 (by norm_num) (by omega : (5 : ℕ) ≤ 2 * k2 + 1)
            refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (107 ^ 2 * w - 1)
              3124 823542 1330 1225042 125 16807 11 107 x y z w 1695194400 hxp hyp hzp hwp
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ heq
            · rw [ex]; norm_num
            · exact fb_le (7 ^ 2) 16807 y hy'
            · rw [ez]; norm_num
            · exact fb_le (107 ^ 2) 107 w hw107
            · norm_num
        · -- leaf 5: x ≥ 3125, y ≥ 343, z = 11, w ≥ 107
          have hx' : (3125 : ℤ) ≤ x := by
            rw [hx]
            exact zp 5 (by norm_num) (by omega : (5 : ℕ) ≤ 2 * k1 + 1)
          have hy' : (343 : ℤ) ≤ y := by
            rw [hy]
            exact zp 7 (by norm_num) (by omega : (3 : ℕ) ≤ 2 * k2 + 1)
          refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (107 ^ 2 * w - 1)
            78124 16806 1330 1225042 3125 343 11 107 x y z w 1695194400 hxp hyp hzp hwp
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ heq
          · exact fb_le (5 ^ 2) 3125 x hx'
          · exact fb_le (7 ^ 2) 343 y hy'
          · rw [ez]; norm_num
          · exact fb_le (107 ^ 2) 107 w hw107
          · norm_num
      · -- leaf 6: x ≥ 125, y ≥ 343, z ≥ 1331, w ≥ 107
        have hx' : (125 : ℤ) ≤ x := by
          rw [hx]
          exact zp 5 (by norm_num) (by omega : (3 : ℕ) ≤ 2 * k1 + 1)
        have hy' : (343 : ℤ) ≤ y := by
          rw [hy]
          exact zp 7 (by norm_num) (by omega : (3 : ℕ) ≤ 2 * k2 + 1)
        have hz' : (1331 : ℤ) ≤ z := by
          rw [hz]
          exact zp 11 (by norm_num) (by omega : (3 : ℕ) ≤ 2 * k3 + 1)
        refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (107 ^ 2 * w - 1)
          3124 16806 161050 1225042 125 343 1331 107 x y z w 1695194400 hxp hyp hzp hwp
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ heq
        · exact fb_le (5 ^ 2) 125 x hx'
        · exact fb_le (7 ^ 2) 343 y hy'
        · exact fb_le (11 ^ 2) 1331 z hz'
        · exact fb_le (107 ^ 2) 107 w hw107
        · norm_num
end AuxE11

namespace AuxE12
lemma leaf_gt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (_hv1 : 0 < v1) (_hv2 : 0 < v2) (_hv3 : 0 < v3) (_hv4 : 0 < v4)
    (h1 : u1 * x1 ≤ a1 * v1) (h2 : u2 * x2 ≤ a2 * v2) (h3 : u3 * x3 ≤ a3 * v3) (h4 : u4 * x4 ≤ a4 * v4)
    (hnum : C * (v1 * v2 * v3 * v4) < u1 * u2 * u3 * u4)
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have p1 : 0 ≤ u1 * x1 := mul_nonneg hu1 (le_of_lt hx1)
  have p2 : 0 ≤ u2 * x2 := mul_nonneg hu2 (le_of_lt hx2)
  have p3 : 0 ≤ u3 * x3 := mul_nonneg hu3 (le_of_lt hx3)
  have p4 : 0 ≤ u4 * x4 := mul_nonneg hu4 (le_of_lt hx4)
  have q1 : 0 ≤ a1 * v1 := le_trans p1 h1
  have q2 : 0 ≤ a2 * v2 := le_trans p2 h2
  have q3 : 0 ≤ a3 * v3 := le_trans p3 h3
  have q4 : 0 ≤ a4 * v4 := le_trans p4 h4
  have P2 : 0 ≤ (u1 * x1) * (u2 * x2) := mul_nonneg p1 p2
  have Q2 : 0 ≤ (a1 * v1) * (a2 * v2) := mul_nonneg q1 q2
  have P3 : 0 ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) := mul_nonneg P2 p3
  have Q3 : 0 ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) := mul_nonneg Q2 q3
  have h12 : (u1 * x1) * (u2 * x2) ≤ (a1 * v1) * (a2 * v2) := mul_le_mul h1 h2 p2 q1
  have h123 : (u1 * x1) * (u2 * x2) * (u3 * x3) ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) :=
    mul_le_mul h12 h3 p3 Q2
  have h1234 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) ≤
      (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := mul_le_mul h123 h4 p4 Q3
  have key : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        = (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) := by ring
      _ ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := h1234
      _ = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have hx : 0 < x1 * x2 * x3 * x4 := by positivity
  have hcontra : (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) <
      (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := mul_lt_mul_of_pos_right hnum hx
  have hge : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        ≤ (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := key
      _ = (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) := by rw [heq]
      _ = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hge)

lemma leaf_lt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : a1 * v1 ≤ u1 * x1) (h2 : a2 * v2 ≤ u2 * x2) (h3 : a3 * v3 ≤ u3 * x3) (h4 : a4 * v4 ≤ u4 * x4)
    (hnum : u1 * u2 * u3 * u4 < C * (v1 * v2 * v3 * v4))
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have e1 : 0 ≤ a1 * v1 := mul_nonneg ha1 hv1.le
  have e2 : 0 ≤ a2 * v2 := mul_nonneg ha2 hv2.le
  have e3 : 0 ≤ a3 * v3 := mul_nonneg ha3 hv3.le
  have e4 : 0 ≤ a4 * v4 := mul_nonneg ha4 hv4.le
  have p1 : 0 ≤ u1 * x1 := le_trans e1 h1
  have p2 : 0 ≤ u2 * x2 := le_trans e2 h2
  have p3 : 0 ≤ u3 * x3 := le_trans e3 h3
  have p4 : 0 ≤ u4 * x4 := le_trans e4 h4
  have h12 : (a1 * v1) * (a2 * v2) ≤ (u1 * x1) * (u2 * x2) :=
    le_trans (mul_le_mul_of_nonneg_right h1 e2) (mul_le_mul_of_nonneg_left h2 p1)
  have h123 : (a1 * v1) * (a2 * v2) * (a3 * v3) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) :=
    le_trans (mul_le_mul_of_nonneg_right h12 e3)
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg p1 p2))
  have h1234 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) :=
    le_trans (mul_le_mul_of_nonneg_right h123 e4)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg p1 p2) p3))
  have key1 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have key2 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) = (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := by ring
  rw [key1, key2] at h1234
  rw [heq] at h1234
  have key3 : (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  rw [key3] at h1234
  have hX : 0 < x1 * x2 * x3 * x4 := by positivity
  have hCV : C * (v1 * v2 * v3 * v4) ≤ u1 * u2 * u3 * u4 :=
    le_of_mul_le_mul_right h1234 hX
  linarith

private lemma zp (p : ℕ) (hp : 0 < p) {i j : ℕ} (h : i ≤ j) : (p : ℤ) ^ i ≤ (p : ℤ) ^ j :=
  mod_cast Nat.pow_le_pow_right hp h

/-- factor bound: x₀ ≤ x  gives  (P x₀ - 1) x ≤ (P x - 1) x₀ -/
private lemma fb_le (P x₀ x : ℤ) (hx : x₀ ≤ x) : (P * x₀ - 1) * x ≤ (P * x - 1) * x₀ := by
  have h : (P * x - 1) * x₀ - (P * x₀ - 1) * x = x - x₀ := by ring
  linarith

/-- trivial bound (P x - 1) * 1 ≤ P x -/
private lemma fb_one (P x : ℤ) : (P * x - 1) * 1 ≤ P * x := by
  have h : (P * x : ℤ) - (P * x - 1) * 1 = 1 := by ring
  linarith

lemma no_sol_5_7_11_109 (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 109 ^ (2 * k + 1)) :
    ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (109 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (109 - 1) *
        (5 * 7 * 11 * 109 + (5 - 1) * (7 - 1) * (11 - 1) * (109 - 1)) * (x * y * z * w)) := by
  obtain ⟨k1, hx⟩ := hx
  obtain ⟨k2, hy⟩ := hy
  obtain ⟨k3, hz⟩ := hz
  obtain ⟨k4, hw⟩ := hw
  have hxp : (0 : ℤ) < x := by rw [hx]; positivity
  have hyp : (0 : ℤ) < y := by rw [hy]; positivity
  have hzp : (0 : ℤ) < z := by rw [hz]; positivity
  have hwp : (0 : ℤ) < w := by rw [hw]; positivity
  have a1 : 0 ≤ (5 : ℤ) ^ 2 * x - 1 := by norm_num; linarith
  have a2 : 0 ≤ (7 : ℤ) ^ 2 * y - 1 := by norm_num; linarith
  have a3 : 0 ≤ (11 : ℤ) ^ 2 * z - 1 := by norm_num; linarith
  have a4 : 0 ≤ (109 : ℤ) ^ 2 * w - 1 := by norm_num; linarith
  intro h
  have hC : (5 - 1 : ℤ) * (7 - 1) * (11 - 1) * (109 - 1) *
      (5 * 7 * 11 * 109 + (5 - 1) * (7 - 1) * (11 - 1) * (109 - 1)) = (1759579200 : ℤ) := by norm_num
  have heq : (5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (109 ^ 2 * w - 1) =
      (1759579200 : ℤ) * (x * y * z * w) := by rw [← hC]; exact h
  rcases Nat.lt_or_ge k1 1 with h1 | h1
  · -- leaf 1: x = 5
    have ex : x = (5 : ℤ) := by
      have e : k1 = 0 := by omega
      rw [hx, e]
      norm_num
    refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (109 ^ 2 * w - 1)
      124 49 121 11881 5 1 1 1 x y z w 1759579200 hxp hyp hzp hwp a1 a2 a3 a4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ heq
    · rw [ex]; norm_num
    · exact fb_one (7 ^ 2) y
    · exact fb_one (11 ^ 2) z
    · exact fb_one (109 ^ 2) w
    · norm_num
  · rcases Nat.lt_or_ge k2 1 with h2 | h2
    · -- leaf 2: y = 7
      have ey : y = (7 : ℤ) := by
        have e : k2 = 0 := by omega
        rw [hy, e]
        norm_num
      refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (109 ^ 2 * w - 1)
        25 342 121 11881 1 7 1 1 x y z w 1759579200 hxp hyp hzp hwp a1 a2 a3 a4
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ heq
      · exact fb_one (5 ^ 2) x
      · rw [ey]; norm_num
      · exact fb_one (11 ^ 2) z
      · exact fb_one (109 ^ 2) w
      · norm_num
    · rcases Nat.lt_or_ge k3 1 with h3 | h3
      · -- k3 = 0, so z = 11
        have ez : z = (11 : ℤ) := by
          have e : k3 = 0 := by omega
          rw [hz, e]
          norm_num
        rcases Nat.lt_or_ge k1 2 with h1' | h1'
        · -- leaf 3: x = 125, y ≥ 343, z = 11, w ≥ 109
          have ex : x = (125 : ℤ) := by
            have e : k1 = 1 := by omega
            rw [hx, e]
            norm_num
          refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (109 ^ 2 * w - 1)
            3124 49 1330 11881 125 1 11 1 x y z w 1759579200 hxp hyp hzp hwp a1 a2 a3 a4
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ heq
          · rw [ex]; norm_num
          · exact fb_one (7 ^ 2) y
          · rw [ez]; norm_num
          · exact fb_one (109 ^ 2) w
          · norm_num
        · -- leaf 4: x ≥ 3125, y ≥ 343, z = 11, w ≥ 109
          have hx3125 : (3125 : ℤ) ≤ x := by
            rw [hx]
            have hn : (3125 : ℤ) = (5 : ℤ) ^ 5 := by norm_num
            rw [hn]
            exact zp 5 (by norm_num) (by omega : (5 : ℕ) ≤ 2 * k1 + 1)
          have hy343 : (343 : ℤ) ≤ y := by
            rw [hy]
            have hn : (343 : ℤ) = (7 : ℤ) ^ 3 := by norm_num
            rw [hn]
            exact zp 7 (by norm_num) (by omega : (3 : ℕ) ≤ 2 * k2 + 1)
          have hw109 : (109 : ℤ) ≤ w := by
            rw [hw]
            have hn : (109 : ℤ) = (109 : ℤ) ^ 1 := by norm_num
            rw [hn]
            exact zp 109 (by norm_num) (by omega : (1 : ℕ) ≤ 2 * k4 + 1)
          refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (109 ^ 2 * w - 1)
            78124 16806 1330 1295028 3125 343 11 109 x y z w 1759579200
            hxp hyp hzp hwp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ heq
          · exact fb_le (5 ^ 2) 3125 x hx3125
          · exact fb_le (7 ^ 2) 343 y hy343
          · rw [ez]; norm_num
          · exact fb_le (109 ^ 2) 109 w hw109
          · norm_num
      · -- k3 ≥ 1: leaf 5: x ≥ 125, y ≥ 343, z ≥ 1331, w ≥ 109
        have hx125 : (125 : ℤ) ≤ x := by
          rw [hx]
          have hn : (125 : ℤ) = (5 : ℤ) ^ 3 := by norm_num
          rw [hn]
          exact zp 5 (by norm_num) (by omega : (3 : ℕ) ≤ 2 * k1 + 1)
        have hy343 : (343 : ℤ) ≤ y := by
          rw [hy]
          have hn : (343 : ℤ) = (7 : ℤ) ^ 3 := by norm_num
          rw [hn]
          exact zp 7 (by norm_num) (by omega : (3 : ℕ) ≤ 2 * k2 + 1)
        have hz1331 : (1331 : ℤ) ≤ z := by
          rw [hz]
          have hn : (1331 : ℤ) = (11 : ℤ) ^ 3 := by norm_num
          rw [hn]
          exact zp 11 (by norm_num) (by omega : (3 : ℕ) ≤ 2 * k3 + 1)
        have hw109 : (109 : ℤ) ≤ w := by
          rw [hw]
          have hn : (109 : ℤ) = (109 : ℤ) ^ 1 := by norm_num
          rw [hn]
          exact zp 109 (by norm_num) (by omega : (1 : ℕ) ≤ 2 * k4 + 1)
        refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (109 ^ 2 * w - 1)
          3124 16806 161050 1295028 125 343 1331 109 x y z w 1759579200
          hxp hyp hzp hwp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ heq
        · exact fb_le (5 ^ 2) 125 x hx125
        · exact fb_le (7 ^ 2) 343 y hy343
        · exact fb_le (11 ^ 2) 1331 z hz1331
        · exact fb_le (109 ^ 2) 109 w hw109
        · norm_num
end AuxE12

namespace AuxE13
lemma leaf_gt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (_hv1 : 0 < v1) (_hv2 : 0 < v2) (_hv3 : 0 < v3) (_hv4 : 0 < v4)
    (h1 : u1 * x1 ≤ a1 * v1) (h2 : u2 * x2 ≤ a2 * v2) (h3 : u3 * x3 ≤ a3 * v3) (h4 : u4 * x4 ≤ a4 * v4)
    (hnum : C * (v1 * v2 * v3 * v4) < u1 * u2 * u3 * u4)
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have p1 : 0 ≤ u1 * x1 := mul_nonneg hu1 (le_of_lt hx1)
  have p2 : 0 ≤ u2 * x2 := mul_nonneg hu2 (le_of_lt hx2)
  have p3 : 0 ≤ u3 * x3 := mul_nonneg hu3 (le_of_lt hx3)
  have p4 : 0 ≤ u4 * x4 := mul_nonneg hu4 (le_of_lt hx4)
  have q1 : 0 ≤ a1 * v1 := le_trans p1 h1
  have q2 : 0 ≤ a2 * v2 := le_trans p2 h2
  have q3 : 0 ≤ a3 * v3 := le_trans p3 h3
  have q4 : 0 ≤ a4 * v4 := le_trans p4 h4
  have P2 : 0 ≤ (u1 * x1) * (u2 * x2) := mul_nonneg p1 p2
  have Q2 : 0 ≤ (a1 * v1) * (a2 * v2) := mul_nonneg q1 q2
  have P3 : 0 ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) := mul_nonneg P2 p3
  have Q3 : 0 ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) := mul_nonneg Q2 q3
  have h12 : (u1 * x1) * (u2 * x2) ≤ (a1 * v1) * (a2 * v2) := mul_le_mul h1 h2 p2 q1
  have h123 : (u1 * x1) * (u2 * x2) * (u3 * x3) ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) :=
    mul_le_mul h12 h3 p3 Q2
  have h1234 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) ≤
      (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := mul_le_mul h123 h4 p4 Q3
  have key : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        = (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) := by ring
      _ ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := h1234
      _ = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have hx : 0 < x1 * x2 * x3 * x4 := by positivity
  have hcontra : (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) <
      (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := mul_lt_mul_of_pos_right hnum hx
  have hge : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        ≤ (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := key
      _ = (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) := by rw [heq]
      _ = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hge)

lemma leaf_lt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : a1 * v1 ≤ u1 * x1) (h2 : a2 * v2 ≤ u2 * x2) (h3 : a3 * v3 ≤ u3 * x3) (h4 : a4 * v4 ≤ u4 * x4)
    (hnum : u1 * u2 * u3 * u4 < C * (v1 * v2 * v3 * v4))
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have e1 : 0 ≤ a1 * v1 := mul_nonneg ha1 hv1.le
  have e2 : 0 ≤ a2 * v2 := mul_nonneg ha2 hv2.le
  have e3 : 0 ≤ a3 * v3 := mul_nonneg ha3 hv3.le
  have e4 : 0 ≤ a4 * v4 := mul_nonneg ha4 hv4.le
  have p1 : 0 ≤ u1 * x1 := le_trans e1 h1
  have p2 : 0 ≤ u2 * x2 := le_trans e2 h2
  have p3 : 0 ≤ u3 * x3 := le_trans e3 h3
  have p4 : 0 ≤ u4 * x4 := le_trans e4 h4
  have h12 : (a1 * v1) * (a2 * v2) ≤ (u1 * x1) * (u2 * x2) :=
    le_trans (mul_le_mul_of_nonneg_right h1 e2) (mul_le_mul_of_nonneg_left h2 p1)
  have h123 : (a1 * v1) * (a2 * v2) * (a3 * v3) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) :=
    le_trans (mul_le_mul_of_nonneg_right h12 e3)
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg p1 p2))
  have h1234 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) :=
    le_trans (mul_le_mul_of_nonneg_right h123 e4)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg p1 p2) p3))
  have key1 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have key2 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) = (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := by ring
  rw [key1, key2] at h1234
  rw [heq] at h1234
  have key3 : (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  rw [key3] at h1234
  have hX : 0 < x1 * x2 * x3 * x4 := by positivity
  have hCV : C * (v1 * v2 * v3 * v4) ≤ u1 * u2 * u3 * u4 :=
    le_of_mul_le_mul_right h1234 hX
  linarith

private lemma zp (p : ℕ) (hp : 0 < p) {i j : ℕ} (h : i ≤ j) : (p : ℤ) ^ i ≤ (p : ℤ) ^ j :=
  mod_cast Nat.pow_le_pow_right hp h

private lemma fb (P v x : ℤ) (hx : v ≤ x) : (P * v - 1) * x ≤ (P * x - 1) * v := by
  have : (P * x - 1) * v - (P * v - 1) * x = x - v := by ring
  nlinarith

private lemma triv (P x : ℤ) : (P * x - 1) * 1 ≤ P * x := by nlinarith

lemma no_sol_5_7_11_113 (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 113 ^ (2 * k + 1)) :
    ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (113 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (113 - 1) *
        (5 * 7 * 11 * 113 + (5 - 1) * (7 - 1) * (11 - 1) * (113 - 1)) * (x * y * z * w)) := by
  obtain ⟨k1, hx⟩ := hx
  obtain ⟨k2, hy⟩ := hy
  obtain ⟨k3, hz⟩ := hz
  obtain ⟨k4, hw⟩ := hw
  have hxp : (0 : ℤ) < x := by rw [hx]; positivity
  have hyp : (0 : ℤ) < y := by rw [hy]; positivity
  have hzp : (0 : ℤ) < z := by rw [hz]; positivity
  have hwp : (0 : ℤ) < w := by rw [hw]; positivity
  intro h
  have hC : (5 - 1 : ℤ) * (7 - 1) * (11 - 1) * (113 - 1) *
      (5 * 7 * 11 * 113 + (5 - 1) * (7 - 1) * (11 - 1) * (113 - 1)) = (1891948800 : ℤ) := by norm_num
  have heq : (5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (113 ^ 2 * w - 1) =
      (1891948800 : ℤ) * (x * y * z * w) := by
    rw [← hC]
    exact h
  rcases Nat.lt_or_ge k1 1 with h1 | h1
  · have ex : x = (5 : ℤ) := by
      have e : k1 = 0 := by omega
      rw [hx, e]
      norm_num
    refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (113 ^ 2 * w - 1)
      124 49 121 12769 5 1 1 1 x y z w (1891948800 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by norm_num) heq
    · exact hxp
    · exact hyp
    · exact hzp
    · exact hwp
    · norm_num; linarith
    · norm_num; linarith
    · norm_num; linarith
    · norm_num; linarith
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · rw [ex]; norm_num
    · exact triv _ _
    · exact triv _ _
    · exact triv _ _
  · rcases Nat.lt_or_ge k2 1 with h2 | h2
    · have ey : y = (7 : ℤ) := by
        have e : k2 = 0 := by omega
        rw [hy, e]
        norm_num
      refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (113 ^ 2 * w - 1)
        25 342 121 12769 1 7 1 1 x y z w (1891948800 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (by norm_num) heq
      · exact hxp
      · exact hyp
      · exact hzp
      · exact hwp
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact triv _ _
      · rw [ey]; norm_num
      · exact triv _ _
      · exact triv _ _
    · rcases Nat.lt_or_ge k3 1 with h3 | h3
      · have ez : z = (11 : ℤ) := by
          have e : k3 = 0 := by omega
          rw [hz, e]
          norm_num
        refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (113 ^ 2 * w - 1)
          25 49 1330 12769 1 1 11 1 x y z w (1891948800 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          (by norm_num) heq
        · exact hxp
        · exact hyp
        · exact hzp
        · exact hwp
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact triv _ _
        · exact triv _ _
        · rw [ez]; norm_num
        · exact triv _ _
      · have hx125 : (125 : ℤ) ≤ x := by
          rw [hx]
          calc (125 : ℤ) = (5 : ℤ) ^ 3 := by norm_num
            _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := zp 5 (by norm_num) (by omega)
        have hy343 : (343 : ℤ) ≤ y := by
          rw [hy]
          calc (343 : ℤ) = (7 : ℤ) ^ 3 := by norm_num
            _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := zp 7 (by norm_num) (by omega)
        have hz1331 : (1331 : ℤ) ≤ z := by
          rw [hz]
          calc (1331 : ℤ) = (11 : ℤ) ^ 3 := by norm_num
            _ ≤ (11 : ℤ) ^ (2 * k3 + 1) := zp 11 (by norm_num) (by omega)
        have hw113 : (113 : ℤ) ≤ w := by
          rw [hw]
          calc (113 : ℤ) = (113 : ℤ) ^ 1 := by norm_num
            _ ≤ (113 : ℤ) ^ (2 * k4 + 1) := zp 113 (by norm_num) (by omega)
        refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (11 ^ 2 * z - 1) (113 ^ 2 * w - 1)
          3124 16806 161050 1442896 125 343 1331 113 x y z w (1891948800 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) heq
        · exact hxp
        · exact hyp
        · exact hzp
        · exact hwp
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · rw [show (3124 : ℤ) = 25 * 125 - 1 by norm_num, show (5 : ℤ) ^ 2 = 25 by norm_num]
          exact fb 25 125 x hx125
        · rw [show (16806 : ℤ) = 49 * 343 - 1 by norm_num, show (7 : ℤ) ^ 2 = 49 by norm_num]
          exact fb 49 343 y hy343
        · rw [show (161050 : ℤ) = 121 * 1331 - 1 by norm_num, show (11 : ℤ) ^ 2 = 121 by norm_num]
          exact fb 121 1331 z hz1331
        · rw [show (1442896 : ℤ) = 12769 * 113 - 1 by norm_num, show (113 : ℤ) ^ 2 = 12769 by norm_num]
          exact fb 12769 113 w hw113
end AuxE13

namespace AuxE14
lemma leaf_gt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (_hv1 : 0 < v1) (_hv2 : 0 < v2) (_hv3 : 0 < v3) (_hv4 : 0 < v4)
    (h1 : u1 * x1 ≤ a1 * v1) (h2 : u2 * x2 ≤ a2 * v2) (h3 : u3 * x3 ≤ a3 * v3) (h4 : u4 * x4 ≤ a4 * v4)
    (hnum : C * (v1 * v2 * v3 * v4) < u1 * u2 * u3 * u4)
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have p1 : 0 ≤ u1 * x1 := mul_nonneg hu1 (le_of_lt hx1)
  have p2 : 0 ≤ u2 * x2 := mul_nonneg hu2 (le_of_lt hx2)
  have p3 : 0 ≤ u3 * x3 := mul_nonneg hu3 (le_of_lt hx3)
  have p4 : 0 ≤ u4 * x4 := mul_nonneg hu4 (le_of_lt hx4)
  have q1 : 0 ≤ a1 * v1 := le_trans p1 h1
  have q2 : 0 ≤ a2 * v2 := le_trans p2 h2
  have q3 : 0 ≤ a3 * v3 := le_trans p3 h3
  have q4 : 0 ≤ a4 * v4 := le_trans p4 h4
  have P2 : 0 ≤ (u1 * x1) * (u2 * x2) := mul_nonneg p1 p2
  have Q2 : 0 ≤ (a1 * v1) * (a2 * v2) := mul_nonneg q1 q2
  have P3 : 0 ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) := mul_nonneg P2 p3
  have Q3 : 0 ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) := mul_nonneg Q2 q3
  have h12 : (u1 * x1) * (u2 * x2) ≤ (a1 * v1) * (a2 * v2) := mul_le_mul h1 h2 p2 q1
  have h123 : (u1 * x1) * (u2 * x2) * (u3 * x3) ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) :=
    mul_le_mul h12 h3 p3 Q2
  have h1234 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) ≤
      (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := mul_le_mul h123 h4 p4 Q3
  have key : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        = (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) := by ring
      _ ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := h1234
      _ = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have hx : 0 < x1 * x2 * x3 * x4 := by positivity
  have hcontra : (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) <
      (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := mul_lt_mul_of_pos_right hnum hx
  have hge : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        ≤ (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := key
      _ = (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) := by rw [heq]
      _ = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hge)

lemma leaf_lt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : a1 * v1 ≤ u1 * x1) (h2 : a2 * v2 ≤ u2 * x2) (h3 : a3 * v3 ≤ u3 * x3) (h4 : a4 * v4 ≤ u4 * x4)
    (hnum : u1 * u2 * u3 * u4 < C * (v1 * v2 * v3 * v4))
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have e1 : 0 ≤ a1 * v1 := mul_nonneg ha1 hv1.le
  have e2 : 0 ≤ a2 * v2 := mul_nonneg ha2 hv2.le
  have e3 : 0 ≤ a3 * v3 := mul_nonneg ha3 hv3.le
  have e4 : 0 ≤ a4 * v4 := mul_nonneg ha4 hv4.le
  have p1 : 0 ≤ u1 * x1 := le_trans e1 h1
  have p2 : 0 ≤ u2 * x2 := le_trans e2 h2
  have p3 : 0 ≤ u3 * x3 := le_trans e3 h3
  have p4 : 0 ≤ u4 * x4 := le_trans e4 h4
  have h12 : (a1 * v1) * (a2 * v2) ≤ (u1 * x1) * (u2 * x2) :=
    le_trans (mul_le_mul_of_nonneg_right h1 e2) (mul_le_mul_of_nonneg_left h2 p1)
  have h123 : (a1 * v1) * (a2 * v2) * (a3 * v3) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) :=
    le_trans (mul_le_mul_of_nonneg_right h12 e3)
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg p1 p2))
  have h1234 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) :=
    le_trans (mul_le_mul_of_nonneg_right h123 e4)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg p1 p2) p3))
  have key1 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have key2 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) = (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := by ring
  rw [key1, key2] at h1234
  rw [heq] at h1234
  have key3 : (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  rw [key3] at h1234
  have hX : 0 < x1 * x2 * x3 * x4 := by positivity
  have hCV : C * (v1 * v2 * v3 * v4) ≤ u1 * u2 * u3 * u4 :=
    le_of_mul_le_mul_right h1234 hX
  linarith

private lemma zp (p : ℕ) (hp : 0 < p) {i j : ℕ} (h : i ≤ j) : (p : ℤ) ^ i ≤ (p : ℤ) ^ j :=
  mod_cast Nat.pow_le_pow_right hp h

lemma no_sol_5_7_13_37 (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 13 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 37 ^ (2 * k + 1)) :
    ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (13 ^ 2 * z - 1) * (37 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (13 - 1) * (37 - 1) *
        (5 * 7 * 13 * 37 + (5 - 1) * (7 - 1) * (13 - 1) * (37 - 1)) * (x * y * z * w)) := by
  obtain ⟨k1, hx⟩ := hx
  obtain ⟨k2, hy⟩ := hy
  obtain ⟨k3, hz⟩ := hz
  obtain ⟨k4, hw⟩ := hw
  have hx0 : (1 : ℤ) ≤ x := by
    rw [hx]
    calc (1 : ℤ) = (5 : ℤ) ^ 0 := by norm_num
      _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := zp 5 (by norm_num) (Nat.zero_le _)
  have hy0 : (1 : ℤ) ≤ y := by
    rw [hy]
    calc (1 : ℤ) = (7 : ℤ) ^ 0 := by norm_num
      _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := zp 7 (by norm_num) (Nat.zero_le _)
  have hz0 : (1 : ℤ) ≤ z := by
    rw [hz]
    calc (1 : ℤ) = (13 : ℤ) ^ 0 := by norm_num
      _ ≤ (13 : ℤ) ^ (2 * k3 + 1) := zp 13 (by norm_num) (Nat.zero_le _)
  have hw0 : (1 : ℤ) ≤ w := by
    rw [hw]
    calc (1 : ℤ) = (37 : ℤ) ^ 0 := by norm_num
      _ ≤ (37 : ℤ) ^ (2 * k4 + 1) := zp 37 (by norm_num) (Nat.zero_le _)
  have hx' : (0 : ℤ) < x := by linarith
  have hy' : (0 : ℤ) < y := by linarith
  have hzp : (0 : ℤ) < z := by linarith
  have hwp : (0 : ℤ) < w := by linarith
  have hy7 : (7 : ℤ) ≤ y := by
    rw [hy]
    calc (7 : ℤ) = (7 : ℤ) ^ 1 := by norm_num
      _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := zp 7 (by norm_num) (by omega)
  have hz13 : (13 : ℤ) ≤ z := by
    rw [hz]
    calc (13 : ℤ) = (13 : ℤ) ^ 1 := by norm_num
      _ ≤ (13 : ℤ) ^ (2 * k3 + 1) := zp 13 (by norm_num) (by omega)
  have hw37 : (37 : ℤ) ≤ w := by
    rw [hw]
    calc (37 : ℤ) = (37 : ℤ) ^ 1 := by norm_num
      _ ≤ (37 : ℤ) ^ (2 * k4 + 1) := zp 37 (by norm_num) (by omega)
  intro h
  have hC : (5 - 1 : ℤ) * (7 - 1) * (13 - 1) * (37 - 1) *
      (5 * 7 * 13 * 37 + (5 - 1) * (7 - 1) * (13 - 1) * (37 - 1)) = (282040704 : ℤ) := by norm_num
  have heq : (5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (13 ^ 2 * z - 1) * (37 ^ 2 * w - 1) =
      (282040704 : ℤ) * (x * y * z * w) := by
    rw [← hC]
    exact h
  rcases Nat.lt_or_ge k1 1 with h1 | h1
  · -- k1 = 0, so x = 5
    have ex : x = (5 : ℤ) := by
      have e : k1 = 0 := by omega
      rw [hx, e]
      norm_num
    refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (13 ^ 2 * z - 1) (37 ^ 2 * w - 1)
      124 49 169 1369 5 1 1 1 x y z w (282040704 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by norm_num) heq
    · exact hx'
    · exact hy'
    · exact hzp
    · exact hwp
    · norm_num; linarith
    · norm_num; linarith
    · norm_num; linarith
    · norm_num; linarith
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · rw [ex]; norm_num
    · nlinarith
    · nlinarith
    · nlinarith
  · -- k1 >= 1, so x >= 125
    have hx125 : (125 : ℤ) ≤ x := by
      rw [hx]
      calc (125 : ℤ) = (5 : ℤ) ^ 3 := by norm_num
        _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := zp 5 (by norm_num) (by omega)
    refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (13 ^ 2 * z - 1) (37 ^ 2 * w - 1)
      3124 342 2196 50652 125 7 13 37 x y z w (282040704 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by norm_num) heq
    · exact hx'
    · exact hy'
    · exact hzp
    · exact hwp
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · rw [show (5 : ℤ) ^ 2 = 25 by norm_num]; nlinarith
    · rw [show (7 : ℤ) ^ 2 = 49 by norm_num]; nlinarith
    · rw [show (13 : ℤ) ^ 2 = 169 by norm_num]; nlinarith
    · rw [show (37 : ℤ) ^ 2 = 1369 by norm_num]; nlinarith
end AuxE14

namespace AuxE15
lemma leaf_gt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (_hv1 : 0 < v1) (_hv2 : 0 < v2) (_hv3 : 0 < v3) (_hv4 : 0 < v4)
    (h1 : u1 * x1 ≤ a1 * v1) (h2 : u2 * x2 ≤ a2 * v2) (h3 : u3 * x3 ≤ a3 * v3) (h4 : u4 * x4 ≤ a4 * v4)
    (hnum : C * (v1 * v2 * v3 * v4) < u1 * u2 * u3 * u4)
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have p1 : 0 ≤ u1 * x1 := mul_nonneg hu1 (le_of_lt hx1)
  have p2 : 0 ≤ u2 * x2 := mul_nonneg hu2 (le_of_lt hx2)
  have p3 : 0 ≤ u3 * x3 := mul_nonneg hu3 (le_of_lt hx3)
  have p4 : 0 ≤ u4 * x4 := mul_nonneg hu4 (le_of_lt hx4)
  have q1 : 0 ≤ a1 * v1 := le_trans p1 h1
  have q2 : 0 ≤ a2 * v2 := le_trans p2 h2
  have q3 : 0 ≤ a3 * v3 := le_trans p3 h3
  have q4 : 0 ≤ a4 * v4 := le_trans p4 h4
  have P2 : 0 ≤ (u1 * x1) * (u2 * x2) := mul_nonneg p1 p2
  have Q2 : 0 ≤ (a1 * v1) * (a2 * v2) := mul_nonneg q1 q2
  have P3 : 0 ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) := mul_nonneg P2 p3
  have Q3 : 0 ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) := mul_nonneg Q2 q3
  have h12 : (u1 * x1) * (u2 * x2) ≤ (a1 * v1) * (a2 * v2) := mul_le_mul h1 h2 p2 q1
  have h123 : (u1 * x1) * (u2 * x2) * (u3 * x3) ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) :=
    mul_le_mul h12 h3 p3 Q2
  have h1234 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) ≤
      (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := mul_le_mul h123 h4 p4 Q3
  have key : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        = (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) := by ring
      _ ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := h1234
      _ = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have hx : 0 < x1 * x2 * x3 * x4 := by positivity
  have hcontra : (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) <
      (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := mul_lt_mul_of_pos_right hnum hx
  have hge : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        ≤ (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := key
      _ = (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) := by rw [heq]
      _ = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hge)

lemma leaf_lt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : a1 * v1 ≤ u1 * x1) (h2 : a2 * v2 ≤ u2 * x2) (h3 : a3 * v3 ≤ u3 * x3) (h4 : a4 * v4 ≤ u4 * x4)
    (hnum : u1 * u2 * u3 * u4 < C * (v1 * v2 * v3 * v4))
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have e1 : 0 ≤ a1 * v1 := mul_nonneg ha1 hv1.le
  have e2 : 0 ≤ a2 * v2 := mul_nonneg ha2 hv2.le
  have e3 : 0 ≤ a3 * v3 := mul_nonneg ha3 hv3.le
  have e4 : 0 ≤ a4 * v4 := mul_nonneg ha4 hv4.le
  have p1 : 0 ≤ u1 * x1 := le_trans e1 h1
  have p2 : 0 ≤ u2 * x2 := le_trans e2 h2
  have p3 : 0 ≤ u3 * x3 := le_trans e3 h3
  have p4 : 0 ≤ u4 * x4 := le_trans e4 h4
  have h12 : (a1 * v1) * (a2 * v2) ≤ (u1 * x1) * (u2 * x2) :=
    le_trans (mul_le_mul_of_nonneg_right h1 e2) (mul_le_mul_of_nonneg_left h2 p1)
  have h123 : (a1 * v1) * (a2 * v2) * (a3 * v3) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) :=
    le_trans (mul_le_mul_of_nonneg_right h12 e3)
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg p1 p2))
  have h1234 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) :=
    le_trans (mul_le_mul_of_nonneg_right h123 e4)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg p1 p2) p3))
  have key1 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have key2 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) = (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := by ring
  rw [key1, key2] at h1234
  rw [heq] at h1234
  have key3 : (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  rw [key3] at h1234
  have hX : 0 < x1 * x2 * x3 * x4 := by positivity
  have hCV : C * (v1 * v2 * v3 * v4) ≤ u1 * u2 * u3 * u4 :=
    le_of_mul_le_mul_right h1234 hX
  linarith

private lemma e15zp (p : ℕ) (hp : 0 < p) {i j : ℕ} (h : i ≤ j) : (p : ℤ) ^ i ≤ (p : ℤ) ^ j :=
  mod_cast Nat.pow_le_pow_right hp h

lemma no_sol_5_7_13_41 (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 13 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 41 ^ (2 * k + 1)) :
    ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (13 ^ 2 * z - 1) * (41 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (13 - 1) * (41 - 1) *
        (5 * 7 * 13 * 41 + (5 - 1) * (7 - 1) * (13 - 1) * (41 - 1)) * (x * y * z * w)) := by
  obtain ⟨k1, hx⟩ := hx
  obtain ⟨k2, hy⟩ := hy
  obtain ⟨k3, hz⟩ := hz
  obtain ⟨k4, hw⟩ := hw
  have hx0 : (1 : ℤ) ≤ x := by
    rw [hx]
    calc (1 : ℤ) = (5 : ℤ) ^ 0 := by norm_num
      _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := e15zp 5 (by norm_num) (Nat.zero_le _)
  have hy0 : (1 : ℤ) ≤ y := by
    rw [hy]
    calc (1 : ℤ) = (7 : ℤ) ^ 0 := by norm_num
      _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := e15zp 7 (by norm_num) (Nat.zero_le _)
  have hz0 : (1 : ℤ) ≤ z := by
    rw [hz]
    calc (1 : ℤ) = (13 : ℤ) ^ 0 := by norm_num
      _ ≤ (13 : ℤ) ^ (2 * k3 + 1) := e15zp 13 (by norm_num) (Nat.zero_le _)
  have hw0 : (1 : ℤ) ≤ w := by
    rw [hw]
    calc (1 : ℤ) = (41 : ℤ) ^ 0 := by norm_num
      _ ≤ (41 : ℤ) ^ (2 * k4 + 1) := e15zp 41 (by norm_num) (Nat.zero_le _)
  have hx' : (0 : ℤ) < x := by linarith
  have hy' : (0 : ℤ) < y := by linarith
  have hzp : (0 : ℤ) < z := by linarith
  have hwp : (0 : ℤ) < w := by linarith
  have hz13 : (13 : ℤ) ≤ z := by
    rw [hz]
    calc (13 : ℤ) = (13 : ℤ) ^ 1 := by norm_num
      _ ≤ (13 : ℤ) ^ (2 * k3 + 1) := e15zp 13 (by norm_num) (by omega)
  have hw41 : (41 : ℤ) ≤ w := by
    rw [hw]
    calc (41 : ℤ) = (41 : ℤ) ^ 1 := by norm_num
      _ ≤ (41 : ℤ) ^ (2 * k4 + 1) := e15zp 41 (by norm_num) (by omega)
  intro h
  have hC : (5 - 1 : ℤ) * (7 - 1) * (13 - 1) * (41 - 1) *
      (5 * 7 * 13 * 41 + (5 - 1) * (7 - 1) * (13 - 1) * (41 - 1)) = (347616000 : ℤ) := by norm_num
  have heq : (5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (13 ^ 2 * z - 1) * (41 ^ 2 * w - 1) =
      (347616000 : ℤ) * (x * y * z * w) := by
    rw [← hC]
    exact h
  rcases Nat.lt_or_ge k1 1 with h1 | h1
  · -- k1 = 0, so x = 5
    have ex : x = (5 : ℤ) := by
      have e : k1 = 0 := by omega
      rw [hx, e]
      norm_num
    refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (13 ^ 2 * z - 1) (41 ^ 2 * w - 1)
      124 49 169 1681 5 1 1 1 x y z w (347616000 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by norm_num) heq
    · exact hx'
    · exact hy'
    · exact hzp
    · exact hwp
    · norm_num; linarith
    · norm_num; linarith
    · norm_num; linarith
    · norm_num; linarith
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · rw [ex]; norm_num
    · norm_num
    · norm_num
    · norm_num
  · rcases Nat.lt_or_ge k2 1 with h2 | h2
    · -- k1 >= 1 (x >= 125), k2 = 0 (y = 7)
      have hx125 : (125 : ℤ) ≤ x := by
        rw [hx]
        calc (125 : ℤ) = (5 : ℤ) ^ 3 := by norm_num
          _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := e15zp 5 (by norm_num) (by omega)
      have ey : y = (7 : ℤ) := by
        have e : k2 = 0 := by omega
        rw [hy, e]
        norm_num
      refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (13 ^ 2 * z - 1) (41 ^ 2 * w - 1)
        25 342 169 1681 1 7 1 1 x y z w (347616000 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (by norm_num) heq
      · exact hx'
      · exact hy'
      · exact hzp
      · exact hwp
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · rw [ey]; norm_num
      · norm_num
      · norm_num
    · -- k1 >= 1 (x >= 125), k2 >= 1 (y >= 343)
      have hx125 : (125 : ℤ) ≤ x := by
        rw [hx]
        calc (125 : ℤ) = (5 : ℤ) ^ 3 := by norm_num
          _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := e15zp 5 (by norm_num) (by omega)
      have hy343 : (343 : ℤ) ≤ y := by
        rw [hy]
        calc (343 : ℤ) = (7 : ℤ) ^ 3 := by norm_num
          _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := e15zp 7 (by norm_num) (by omega)
      refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (13 ^ 2 * z - 1) (41 ^ 2 * w - 1)
        3124 16806 2196 68920 125 343 13 41 x y z w (347616000 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ (by norm_num) heq
      · exact hx'
      · exact hy'
      · exact hzp
      · exact hwp
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num; ring_nf; linarith
      · norm_num; ring_nf; linarith
      · norm_num; ring_nf; linarith
      · norm_num; ring_nf; linarith
end AuxE15

namespace AuxE16
lemma leaf_gt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (_hv1 : 0 < v1) (_hv2 : 0 < v2) (_hv3 : 0 < v3) (_hv4 : 0 < v4)
    (h1 : u1 * x1 ≤ a1 * v1) (h2 : u2 * x2 ≤ a2 * v2) (h3 : u3 * x3 ≤ a3 * v3) (h4 : u4 * x4 ≤ a4 * v4)
    (hnum : C * (v1 * v2 * v3 * v4) < u1 * u2 * u3 * u4)
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have p1 : 0 ≤ u1 * x1 := mul_nonneg hu1 (le_of_lt hx1)
  have p2 : 0 ≤ u2 * x2 := mul_nonneg hu2 (le_of_lt hx2)
  have p3 : 0 ≤ u3 * x3 := mul_nonneg hu3 (le_of_lt hx3)
  have p4 : 0 ≤ u4 * x4 := mul_nonneg hu4 (le_of_lt hx4)
  have q1 : 0 ≤ a1 * v1 := le_trans p1 h1
  have q2 : 0 ≤ a2 * v2 := le_trans p2 h2
  have q3 : 0 ≤ a3 * v3 := le_trans p3 h3
  have q4 : 0 ≤ a4 * v4 := le_trans p4 h4
  have P2 : 0 ≤ (u1 * x1) * (u2 * x2) := mul_nonneg p1 p2
  have Q2 : 0 ≤ (a1 * v1) * (a2 * v2) := mul_nonneg q1 q2
  have P3 : 0 ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) := mul_nonneg P2 p3
  have Q3 : 0 ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) := mul_nonneg Q2 q3
  have h12 : (u1 * x1) * (u2 * x2) ≤ (a1 * v1) * (a2 * v2) := mul_le_mul h1 h2 p2 q1
  have h123 : (u1 * x1) * (u2 * x2) * (u3 * x3) ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) :=
    mul_le_mul h12 h3 p3 Q2
  have h1234 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) ≤
      (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := mul_le_mul h123 h4 p4 Q3
  have key : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        = (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) := by ring
      _ ≤ (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) := h1234
      _ = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have hx : 0 < x1 * x2 * x3 * x4 := by positivity
  have hcontra : (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) <
      (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := mul_lt_mul_of_pos_right hnum hx
  have hge : (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) ≤
      (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by
    calc (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4)
        ≤ (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := key
      _ = (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) := by rw [heq]
      _ = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hge)

lemma leaf_lt (a1 a2 a3 a4 u1 u2 u3 u4 v1 v2 v3 v4 x1 x2 x3 x4 C : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) (hv4 : 0 < v4)
    (h1 : a1 * v1 ≤ u1 * x1) (h2 : a2 * v2 ≤ u2 * x2) (h3 : a3 * v3 ≤ u3 * x3) (h4 : a4 * v4 ≤ u4 * x4)
    (hnum : u1 * u2 * u3 * u4 < C * (v1 * v2 * v3 * v4))
    (heq : a1 * a2 * a3 * a4 = C * (x1 * x2 * x3 * x4)) : False := by
  have e1 : 0 ≤ a1 * v1 := mul_nonneg ha1 hv1.le
  have e2 : 0 ≤ a2 * v2 := mul_nonneg ha2 hv2.le
  have e3 : 0 ≤ a3 * v3 := mul_nonneg ha3 hv3.le
  have e4 : 0 ≤ a4 * v4 := mul_nonneg ha4 hv4.le
  have p1 : 0 ≤ u1 * x1 := le_trans e1 h1
  have p2 : 0 ≤ u2 * x2 := le_trans e2 h2
  have p3 : 0 ≤ u3 * x3 := le_trans e3 h3
  have p4 : 0 ≤ u4 * x4 := le_trans e4 h4
  have h12 : (a1 * v1) * (a2 * v2) ≤ (u1 * x1) * (u2 * x2) :=
    le_trans (mul_le_mul_of_nonneg_right h1 e2) (mul_le_mul_of_nonneg_left h2 p1)
  have h123 : (a1 * v1) * (a2 * v2) * (a3 * v3) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) :=
    le_trans (mul_le_mul_of_nonneg_right h12 e3)
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg p1 p2))
  have h1234 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) ≤ (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) :=
    le_trans (mul_le_mul_of_nonneg_right h123 e4)
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg p1 p2) p3))
  have key1 : (a1 * v1) * (a2 * v2) * (a3 * v3) * (a4 * v4) = (a1 * a2 * a3 * a4) * (v1 * v2 * v3 * v4) := by ring
  have key2 : (u1 * x1) * (u2 * x2) * (u3 * x3) * (u4 * x4) = (u1 * u2 * u3 * u4) * (x1 * x2 * x3 * x4) := by ring
  rw [key1, key2] at h1234
  rw [heq] at h1234
  have key3 : (C * (x1 * x2 * x3 * x4)) * (v1 * v2 * v3 * v4) = (C * (v1 * v2 * v3 * v4)) * (x1 * x2 * x3 * x4) := by ring
  rw [key3] at h1234
  have hX : 0 < x1 * x2 * x3 * x4 := by positivity
  have hCV : C * (v1 * v2 * v3 * v4) ≤ u1 * u2 * u3 * u4 :=
    le_of_mul_le_mul_right h1234 hX
  linarith

private lemma e16zp (p : ℕ) (hp : 0 < p) {i j : ℕ} (h : i ≤ j) : (p : ℤ) ^ i ≤ (p : ℤ) ^ j :=
  mod_cast Nat.pow_le_pow_right hp h

lemma no_sol_5_7_17_23 (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 17 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 23 ^ (2 * k + 1)) :
    ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (17 ^ 2 * z - 1) * (23 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (17 - 1) * (23 - 1) *
        (5 * 7 * 17 * 23 + (5 - 1) * (7 - 1) * (17 - 1) * (23 - 1)) * (x * y * z * w)) := by
  obtain ⟨k1, hx⟩ := hx
  obtain ⟨k2, hy⟩ := hy
  obtain ⟨k3, hz⟩ := hz
  obtain ⟨k4, hw⟩ := hw
  have hx0 : (1 : ℤ) ≤ x := by
    rw [hx]
    calc (1 : ℤ) = (5 : ℤ) ^ 0 := by norm_num
      _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := e16zp 5 (by norm_num) (Nat.zero_le _)
  have hy0 : (1 : ℤ) ≤ y := by
    rw [hy]
    calc (1 : ℤ) = (7 : ℤ) ^ 0 := by norm_num
      _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := e16zp 7 (by norm_num) (Nat.zero_le _)
  have hz0 : (1 : ℤ) ≤ z := by
    rw [hz]
    calc (1 : ℤ) = (17 : ℤ) ^ 0 := by norm_num
      _ ≤ (17 : ℤ) ^ (2 * k3 + 1) := e16zp 17 (by norm_num) (Nat.zero_le _)
  have hw0 : (1 : ℤ) ≤ w := by
    rw [hw]
    calc (1 : ℤ) = (23 : ℤ) ^ 0 := by norm_num
      _ ≤ (23 : ℤ) ^ (2 * k4 + 1) := e16zp 23 (by norm_num) (Nat.zero_le _)
  have hx' : (0 : ℤ) < x := by linarith
  have hy' : (0 : ℤ) < y := by linarith
  have hzp : (0 : ℤ) < z := by linarith
  have hwp : (0 : ℤ) < w := by linarith
  have hz17 : (17 : ℤ) ≤ z := by
    rw [hz]
    calc (17 : ℤ) = (17 : ℤ) ^ 1 := by norm_num
      _ ≤ (17 : ℤ) ^ (2 * k3 + 1) := e16zp 17 (by norm_num) (by omega)
  have hw23 : (23 : ℤ) ≤ w := by
    rw [hw]
    calc (23 : ℤ) = (23 : ℤ) ^ 1 := by norm_num
      _ ≤ (23 : ℤ) ^ (2 * k4 + 1) := e16zp 23 (by norm_num) (by omega)
  intro h
  have hC : (5 - 1 : ℤ) * (7 - 1) * (17 - 1) * (23 - 1) *
      (5 * 7 * 17 * 23 + (5 - 1) * (7 - 1) * (17 - 1) * (23 - 1)) = (186979584 : ℤ) := by norm_num
  have heq : (5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (17 ^ 2 * z - 1) * (23 ^ 2 * w - 1) =
      (186979584 : ℤ) * (x * y * z * w) := by
    rw [← hC]
    exact h
  rcases Nat.lt_or_ge k1 1 with h1 | h1
  · -- k1 = 0, so x = 5
    have ex : x = (5 : ℤ) := by
      have e : k1 = 0 := by omega
      rw [hx, e]
      norm_num
    refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (17 ^ 2 * z - 1) (23 ^ 2 * w - 1)
      124 49 289 529 5 1 1 1 x y z w (186979584 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by norm_num) heq
    · exact hx'
    · exact hy'
    · exact hzp
    · exact hwp
    · norm_num; linarith
    · norm_num; linarith
    · norm_num; linarith
    · norm_num; linarith
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · rw [ex]; norm_num
    · norm_num
    · norm_num
    · norm_num
  · rcases Nat.lt_or_ge k2 1 with h2 | h2
    · -- k1 >= 1 (x >= 125), k2 = 0 (y = 7)
      have ey : y = (7 : ℤ) := by
        have e : k2 = 0 := by omega
        rw [hy, e]
        norm_num
      refine leaf_lt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (17 ^ 2 * z - 1) (23 ^ 2 * w - 1)
        25 342 289 529 1 7 1 1 x y z w (186979584 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (by norm_num) heq
      · exact hx'
      · exact hy'
      · exact hzp
      · exact hwp
      · norm_num; linarith
      · rw [ey]; norm_num
      · norm_num; linarith
      · norm_num; linarith
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · rw [ey]; norm_num
      · norm_num
      · norm_num
    · -- k1 >= 1, k2 >= 1: x >= 125, y >= 343
      have hx125 : (125 : ℤ) ≤ x := by
        rw [hx]
        calc (125 : ℤ) = (5 : ℤ) ^ 3 := by norm_num
          _ ≤ (5 : ℤ) ^ (2 * k1 + 1) := e16zp 5 (by norm_num) (by omega)
      have hy343 : (343 : ℤ) ≤ y := by
        rw [hy]
        calc (343 : ℤ) = (7 : ℤ) ^ 3 := by norm_num
          _ ≤ (7 : ℤ) ^ (2 * k2 + 1) := e16zp 7 (by norm_num) (by omega)
      refine leaf_gt (5 ^ 2 * x - 1) (7 ^ 2 * y - 1) (17 ^ 2 * z - 1) (23 ^ 2 * w - 1)
        3124 16806 4912 12166 125 343 17 23 x y z w (186979584 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (by norm_num) heq
      · exact hx'
      · exact hy'
      · exact hzp
      · exact hwp
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num; nlinarith
      · norm_num; nlinarith
      · norm_num; nlinarith
      · norm_num; nlinarith
end AuxE16

namespace AuxH
theorem dispatch_of_sets
    (no_sol_5_7_11_61 : ∀ (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 61 ^ (2 * k + 1)),
      ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (61 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (61 - 1) *
        (5 * 7 * 11 * 61 + (5 - 1) * (7 - 1) * (11 - 1) * (61 - 1)) * (x * y * z * w)))
    (no_sol_5_7_11_67 : ∀ (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 67 ^ (2 * k + 1)),
      ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (67 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (67 - 1) *
        (5 * 7 * 11 * 67 + (5 - 1) * (7 - 1) * (11 - 1) * (67 - 1)) * (x * y * z * w)))
    (no_sol_5_7_11_71 : ∀ (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 71 ^ (2 * k + 1)),
      ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (71 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (71 - 1) *
        (5 * 7 * 11 * 71 + (5 - 1) * (7 - 1) * (11 - 1) * (71 - 1)) * (x * y * z * w)))
    (no_sol_5_7_11_73 : ∀ (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 73 ^ (2 * k + 1)),
      ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (73 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (73 - 1) *
        (5 * 7 * 11 * 73 + (5 - 1) * (7 - 1) * (11 - 1) * (73 - 1)) * (x * y * z * w)))
    (no_sol_5_7_11_79 : ∀ (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 79 ^ (2 * k + 1)),
      ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (79 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (79 - 1) *
        (5 * 7 * 11 * 79 + (5 - 1) * (7 - 1) * (11 - 1) * (79 - 1)) * (x * y * z * w)))
    (no_sol_5_7_11_83 : ∀ (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 83 ^ (2 * k + 1)),
      ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (83 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (83 - 1) *
        (5 * 7 * 11 * 83 + (5 - 1) * (7 - 1) * (11 - 1) * (83 - 1)) * (x * y * z * w)))
    (no_sol_5_7_11_89 : ∀ (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 89 ^ (2 * k + 1)),
      ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (89 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (89 - 1) *
        (5 * 7 * 11 * 89 + (5 - 1) * (7 - 1) * (11 - 1) * (89 - 1)) * (x * y * z * w)))
    (no_sol_5_7_11_97 : ∀ (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 97 ^ (2 * k + 1)),
      ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (97 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (97 - 1) *
        (5 * 7 * 11 * 97 + (5 - 1) * (7 - 1) * (11 - 1) * (97 - 1)) * (x * y * z * w)))
    (no_sol_5_7_11_101 : ∀ (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 101 ^ (2 * k + 1)),
      ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (101 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (101 - 1) *
        (5 * 7 * 11 * 101 + (5 - 1) * (7 - 1) * (11 - 1) * (101 - 1)) * (x * y * z * w)))
    (no_sol_5_7_11_103 : ∀ (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 103 ^ (2 * k + 1)),
      ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (103 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (103 - 1) *
        (5 * 7 * 11 * 103 + (5 - 1) * (7 - 1) * (11 - 1) * (103 - 1)) * (x * y * z * w)))
    (no_sol_5_7_11_107 : ∀ (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 107 ^ (2 * k + 1)),
      ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (107 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (107 - 1) *
        (5 * 7 * 11 * 107 + (5 - 1) * (7 - 1) * (11 - 1) * (107 - 1)) * (x * y * z * w)))
    (no_sol_5_7_11_109 : ∀ (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 109 ^ (2 * k + 1)),
      ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (109 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (109 - 1) *
        (5 * 7 * 11 * 109 + (5 - 1) * (7 - 1) * (11 - 1) * (109 - 1)) * (x * y * z * w)))
    (no_sol_5_7_11_113 : ∀ (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 11 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 113 ^ (2 * k + 1)),
      ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (11 ^ 2 * z - 1) * (113 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (11 - 1) * (113 - 1) *
        (5 * 7 * 11 * 113 + (5 - 1) * (7 - 1) * (11 - 1) * (113 - 1)) * (x * y * z * w)))
    (no_sol_5_7_13_37 : ∀ (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 13 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 37 ^ (2 * k + 1)),
      ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (13 ^ 2 * z - 1) * (37 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (13 - 1) * (37 - 1) *
        (5 * 7 * 13 * 37 + (5 - 1) * (7 - 1) * (13 - 1) * (37 - 1)) * (x * y * z * w)))
    (no_sol_5_7_13_41 : ∀ (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 13 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 41 ^ (2 * k + 1)),
      ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (13 ^ 2 * z - 1) * (41 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (13 - 1) * (41 - 1) *
        (5 * 7 * 13 * 41 + (5 - 1) * (7 - 1) * (13 - 1) * (41 - 1)) * (x * y * z * w)))
    (no_sol_5_7_17_23 : ∀ (x y z w : ℤ) (hx : ∃ k : ℕ, x = 5 ^ (2 * k + 1)) (hy : ∃ k : ℕ, y = 7 ^ (2 * k + 1))
    (hz : ∃ k : ℕ, z = 17 ^ (2 * k + 1)) (hw : ∃ k : ℕ, w = 23 ^ (2 * k + 1)),
      ¬ ((5 ^ 2 * x - 1) * (7 ^ 2 * y - 1) * (17 ^ 2 * z - 1) * (23 ^ 2 * w - 1) =
      (5 - 1) * (7 - 1) * (17 - 1) * (23 - 1) *
        (5 * 7 * 17 * 23 + (5 - 1) * (7 - 1) * (17 - 1) * (23 - 1)) * (x * y * z * w))) :
    ∀ (r s : ℕ) (x y z w : ℤ),
      ((r = 11 ∧ (s = 61 ∨ s = 67 ∨ s = 71 ∨ s = 73 ∨ s = 79 ∨ s = 83 ∨ s = 89 ∨ s = 97 ∨ s = 101 ∨ s = 103 ∨ s = 107 ∨ s = 109 ∨ s = 113)) ∨ (r = 13 ∧ (s = 37 ∨ s = 41)) ∨ (r = 17 ∧ s = 23)) →
      (∃ k : ℕ, x = (5 : ℤ) ^ (2 * k + 1)) → (∃ k : ℕ, y = (7 : ℤ) ^ (2 * k + 1)) →
      (∃ k : ℕ, z = (r : ℤ) ^ (2 * k + 1)) → (∃ k : ℕ, w = (s : ℤ) ^ (2 * k + 1)) →
      ¬ (((5 : ℤ) ^ 2 * x - 1) * ((7 : ℤ) ^ 2 * y - 1) * ((r : ℤ) ^ 2 * z - 1) * ((s : ℤ) ^ 2 * w - 1) =
      ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) *
        ((5 : ℤ) * (7 : ℤ) * (r : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) * (x * y * z * w)) := by
  intro r s x y z w hcase hx hy hz hw
  rcases hcase with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | ⟨rfl, rfl⟩
  · rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact no_sol_5_7_11_61 x y z w hx hy hz hw
    · exact no_sol_5_7_11_67 x y z w hx hy hz hw
    · exact no_sol_5_7_11_71 x y z w hx hy hz hw
    · exact no_sol_5_7_11_73 x y z w hx hy hz hw
    · exact no_sol_5_7_11_79 x y z w hx hy hz hw
    · exact no_sol_5_7_11_83 x y z w hx hy hz hw
    · exact no_sol_5_7_11_89 x y z w hx hy hz hw
    · exact no_sol_5_7_11_97 x y z w hx hy hz hw
    · exact no_sol_5_7_11_101 x y z w hx hy hz hw
    · exact no_sol_5_7_11_103 x y z w hx hy hz hw
    · exact no_sol_5_7_11_107 x y z w hx hy hz hw
    · exact no_sol_5_7_11_109 x y z w hx hy hz hw
    · exact no_sol_5_7_11_113 x y z w hx hy hz hw
  · rcases hcase with rfl | rfl
    · exact no_sol_5_7_13_37 x y z w hx hy hz hw
    · exact no_sol_5_7_13_41 x y z w hx hy hz hw
  · exact no_sol_5_7_17_23 x y z w hx hy hz hw
end AuxH

namespace AuxG2
private lemma oddpow_ge (P : ℕ) (k : ℕ) (hP : 1 ≤ P) : (P : ℤ) ≤ (P : ℤ) ^ (2 * k + 1) := by
  exact_mod_cast le_self_pow hP (by omega)

theorem omega4_no3_of_lemmas
    (card_four_sorted : ∀ (S : Finset ℕ) (h : S.card = 4),
      ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ S = {a, b, c, d})
    (four_primes_eq : ∀ {p q r s a b c d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h : ArithmeticFunction.sigma 1 ((p ^ a * q ^ b * r ^ c * s ^ d) ^ 2) =
      (p ^ a * q ^ b * r ^ c * s ^ d) ^ 2 + Nat.totient ((p ^ a * q ^ b * r ^ c * s ^ d) ^ 2)),
      ∃ x y z w : ℤ, (∃ k : ℕ, x = (p : ℤ) ^ (2 * k + 1)) ∧ (∃ k : ℕ, y = (q : ℤ) ^ (2 * k + 1)) ∧
      (∃ k : ℕ, z = (r : ℤ) ^ (2 * k + 1)) ∧ (∃ k : ℕ, w = (s : ℤ) ^ (2 * k + 1)) ∧
      ((p : ℤ) ^ 2 * x - 1) * ((q : ℤ) ^ 2 * y - 1) * ((r : ℤ) ^ 2 * z - 1) * ((s : ℤ) ^ 2 * w - 1) =
      ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) *
        ((p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) + ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) * (x * y * z * w))
    (window : ∀ (p q r s x y z w : ℤ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hx : p ≤ x) (hy : q ≤ y) (hz : r ≤ z) (hw : s ≤ w)
    (h : (p ^ 2 * x - 1) * (q ^ 2 * y - 1) * (r ^ 2 * z - 1) * (s ^ 2 * w - 1) =
      (p - 1) * (q - 1) * (r - 1) * (s - 1) *
        (p * q * r * s + (p - 1) * (q - 1) * (r - 1) * (s - 1)) * (x * y * z * w)),
      ((p - 1) * (q - 1) * (r - 1) * (s - 1) * (p * q * r * s + (p - 1) * (q - 1) * (r - 1) * (s - 1)) < (p * q * r * s) ^ 2) ∧
    ((p ^ 3 - 1) * (q ^ 3 - 1) * (r ^ 3 - 1) * (s ^ 3 - 1) ≤
      p * q * r * s * ((p - 1) * (q - 1) * (r - 1) * (s - 1) * (p * q * r * s + (p - 1) * (q - 1) * (r - 1) * (s - 1)))))
    (p_eq_five : ∀ {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (h5 : 5 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (w1 : ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) * ((p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) + ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) < ((p : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ)) ^ 2),
      p = 5)
    (q_eq_seven : ∀ {q r s : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (h5 : 5 < q) (hqr : q < r) (hrs : r < s)
    (w1 : ((5 : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) < ((5 : ℤ) * (q : ℤ) * (r : ℤ) * (s : ℤ)) ^ 2),
      q = 7)
    (r_cases : ∀ {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (h7 : 7 < r) (hrs : r < s)
    (w1 : ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (7 : ℤ) * (r : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) < ((5 : ℤ) * (7 : ℤ) * (r : ℤ) * (s : ℤ)) ^ 2),
      r = 11 ∨ r = 13 ∨ r = 17)
    (s_cases_11 : ∀ {s : ℕ} (hs : s.Prime) (h11 : 11 < s)
    (w1 : ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((11 : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (7 : ℤ) * (11 : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((11 : ℤ) - 1) * ((s : ℤ) - 1)) < ((5 : ℤ) * (7 : ℤ) * (11 : ℤ) * (s : ℤ)) ^ 2)
    (w2 : ((5 : ℤ) ^ 3 - 1) * ((7 : ℤ) ^ 3 - 1) * ((11 : ℤ) ^ 3 - 1) * ((s : ℤ) ^ 3 - 1) ≤
      (5 : ℤ) * (7 : ℤ) * (11 : ℤ) * (s : ℤ) * (((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((11 : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (7 : ℤ) * (11 : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((11 : ℤ) - 1) * ((s : ℤ) - 1)))),
      s = 61 ∨ s = 67 ∨ s = 71 ∨ s = 73 ∨ s = 79 ∨ s = 83 ∨ s = 89 ∨ s = 97 ∨ s = 101 ∨ s = 103 ∨ s = 107 ∨ s = 109 ∨ s = 113)
    (s_cases_13 : ∀ {s : ℕ} (hs : s.Prime) (h13 : 13 < s)
    (w1 : ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((13 : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (7 : ℤ) * (13 : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((13 : ℤ) - 1) * ((s : ℤ) - 1)) < ((5 : ℤ) * (7 : ℤ) * (13 : ℤ) * (s : ℤ)) ^ 2)
    (w2 : ((5 : ℤ) ^ 3 - 1) * ((7 : ℤ) ^ 3 - 1) * ((13 : ℤ) ^ 3 - 1) * ((s : ℤ) ^ 3 - 1) ≤
      (5 : ℤ) * (7 : ℤ) * (13 : ℤ) * (s : ℤ) * (((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((13 : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (7 : ℤ) * (13 : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((13 : ℤ) - 1) * ((s : ℤ) - 1)))),
      s = 37 ∨ s = 41)
    (s_cases_17 : ∀ {s : ℕ} (hs : s.Prime) (h17 : 17 < s)
    (w1 : ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((17 : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (7 : ℤ) * (17 : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((17 : ℤ) - 1) * ((s : ℤ) - 1)) < ((5 : ℤ) * (7 : ℤ) * (17 : ℤ) * (s : ℤ)) ^ 2)
    (w2 : ((5 : ℤ) ^ 3 - 1) * ((7 : ℤ) ^ 3 - 1) * ((17 : ℤ) ^ 3 - 1) * ((s : ℤ) ^ 3 - 1) ≤
      (5 : ℤ) * (7 : ℤ) * (17 : ℤ) * (s : ℤ) * (((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((17 : ℤ) - 1) * ((s : ℤ) - 1) * ((5 : ℤ) * (7 : ℤ) * (17 : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((17 : ℤ) - 1) * ((s : ℤ) - 1)))),
      s = 23)
    (dispatch : ∀ (r s : ℕ) (x y z w : ℤ),
      ((r = 11 ∧ (s = 61 ∨ s = 67 ∨ s = 71 ∨ s = 73 ∨ s = 79 ∨ s = 83 ∨ s = 89 ∨ s = 97 ∨ s = 101 ∨ s = 103 ∨ s = 107 ∨ s = 109 ∨ s = 113)) ∨ (r = 13 ∧ (s = 37 ∨ s = 41)) ∨ (r = 17 ∧ s = 23)) →
      (∃ k : ℕ, x = (5 : ℤ) ^ (2 * k + 1)) → (∃ k : ℕ, y = (7 : ℤ) ^ (2 * k + 1)) →
      (∃ k : ℕ, z = (r : ℤ) ^ (2 * k + 1)) → (∃ k : ℕ, w = (s : ℤ) ^ (2 * k + 1)) →
      ¬ (((5 : ℤ) ^ 2 * x - 1) * ((7 : ℤ) ^ 2 * y - 1) * ((r : ℤ) ^ 2 * z - 1) * ((s : ℤ) ^ 2 * w - 1) =
      ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1) *
        ((5 : ℤ) * (7 : ℤ) * (r : ℤ) * (s : ℤ) + ((5 : ℤ) - 1) * ((7 : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) * (x * y * z * w))) :
    ∀ m : ℕ, Odd m → m.primeFactors.card = 4 → ¬ 3 ∣ m →
      ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2) := by
  intro m hodd hcard h3
  intro heq
  have hm0 : m ≠ 0 := by
    rintro rfl
    obtain ⟨j, hj⟩ := hodd
    omega
  obtain ⟨p, q, r, s, hpq, hqr', hrs', hS⟩ := card_four_sorted m.primeFactors hcard
  have hpm : p ∈ m.primeFactors := by rw [hS]; simp
  have hqm : q ∈ m.primeFactors := by rw [hS]; simp
  have hrm : r ∈ m.primeFactors := by rw [hS]; simp
  have hsm : s ∈ m.primeFactors := by rw [hS]; simp
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hq := Nat.prime_of_mem_primeFactors hqm
  have hr := Nat.prime_of_mem_primeFactors hrm
  have hs := Nat.prime_of_mem_primeFactors hsm
  have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
  have hqd : q ∣ m := Nat.dvd_of_mem_primeFactors hqm
  have hrd : r ∣ m := Nat.dvd_of_mem_primeFactors hrm
  have hsd : s ∣ m := Nat.dvd_of_mem_primeFactors hsm
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hpd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hqd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hr2 : r ≠ 2 := by
    intro h
    rw [h] at hrd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hs2 : s ≠ 2 := by
    intro h
    rw [h] at hsd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hp3 : p ≠ 3 := by
    intro h
    rw [h] at hpd
    exact h3 hpd
  have hq3 : q ≠ 3 := by
    intro h
    rw [h] at hqd
    exact h3 hqd
  have hr3 : r ≠ 3 := by
    intro h
    rw [h] at hrd
    exact h3 hrd
  have hs3 : s ≠ 3 := by
    intro h
    rw [h] at hsd
    exact h3 hsd
  have h2p : 2 ≤ p := Nat.Prime.two_le hp
  have h5p : 5 ≤ p := by
    rcases hp.eq_two_or_odd with h | h
    · contradiction
    · have : p ≠ 4 := by
        intro h4
        rw [h4] at hp
        exact absurd hp (by decide)
      omega
  have ha := hp.factorization_pos_of_dvd hm0 hpd
  have hb := hq.factorization_pos_of_dvd hm0 hqd
  have hc := hr.factorization_pos_of_dvd hm0 hrd
  have hd := hs.factorization_pos_of_dvd hm0 hsd
  have hne1 : p ∉ ({q, r, s} : Finset ℕ) := by
    intro h
    simp at h
    omega
  have hne2 : q ∉ ({r, s} : Finset ℕ) := by
    intro h
    simp at h
    omega
  have hfac := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod, Nat.support_factorization, hS,
    Finset.prod_insert hne1, Finset.prod_insert hne2, Finset.prod_pair hrs'.ne] at hfac
  generalize m.factorization p = a at hfac ha
  generalize m.factorization q = b at hfac hb
  generalize m.factorization r = c at hfac hc
  generalize m.factorization s = d at hfac hd
  have hmform : m = p ^ a * q ^ b * r ^ c * s ^ d := by
    rw [← hfac]
    ring
  rw [hmform] at heq
  have hne_pq : p ≠ q := Nat.ne_of_lt hpq
  have hne_pr : p ≠ r := Nat.ne_of_lt (lt_trans hpq hqr')
  have hne_ps : p ≠ s := Nat.ne_of_lt (lt_trans (lt_trans hpq hqr') hrs')
  have hne_qr : q ≠ r := Nat.ne_of_lt hqr'
  have hne_qs : q ≠ s := Nat.ne_of_lt (lt_trans hqr' hrs')
  have hne_rs : r ≠ s := Nat.ne_of_lt hrs'
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 ≤ b := hb
  have hc1 : 1 ≤ c := hc
  have hd1 : 1 ≤ d := hd
  obtain ⟨x, y, z, w, hxk, hyk, hzk, hwk, hE4⟩ :=
    four_primes_eq hp hq hr hs hne_pq hne_pr hne_ps hne_qr hne_qs hne_rs ha1 hb1 hc1 hd1 heq
  have hx : (p : ℤ) ≤ x := by
    obtain ⟨k, rfl⟩ := hxk
    exact oddpow_ge p k hp.one_le
  have hy : (q : ℤ) ≤ y := by
    obtain ⟨k, rfl⟩ := hyk
    exact oddpow_ge q k hq.one_le
  have hz : (r : ℤ) ≤ z := by
    obtain ⟨k, rfl⟩ := hzk
    exact oddpow_ge r k hr.one_le
  have hw : (s : ℤ) ≤ w := by
    obtain ⟨k, rfl⟩ := hwk
    exact oddpow_ge s k hs.one_le
  obtain ⟨w1, w2⟩ := window p q r s x y z w (by exact_mod_cast h2p)
    (by exact_mod_cast Nat.Prime.two_le hq) (by exact_mod_cast Nat.Prime.two_le hr)
    (by exact_mod_cast Nat.Prime.two_le hs) hx hy hz hw hE4
  have hp5 : p = 5 := p_eq_five hp hq hr hs h5p hpq hqr' hrs' w1
  subst hp5
  simp only [Nat.cast_ofNat] at w1 w2
  have hq7 : q = 7 := q_eq_seven hq hr hs (by omega) hqr' hrs' w1
  subst hq7
  simp only [Nat.cast_ofNat] at w1 w2
  rcases r_cases hr hs (by omega) hrs' w1 with hr11 | hr13 | hr17
  · subst hr11
    simp only [Nat.cast_ofNat] at w1 w2
    rcases s_cases_11 hs (by omega) w1 w2 with hs1 | hs2 | hs3 | hs4 | hs5 | hs6 | hs7 | hs8 | hs9 | hs10 | hs11 | hs12 | hs13
    · subst hs1
      exact dispatch 11 61 x y z w (by simp) hxk hyk hzk hwk hE4
    · subst hs2
      exact dispatch 11 67 x y z w (by simp) hxk hyk hzk hwk hE4
    · subst hs3
      exact dispatch 11 71 x y z w (by simp) hxk hyk hzk hwk hE4
    · subst hs4
      exact dispatch 11 73 x y z w (by simp) hxk hyk hzk hwk hE4
    · subst hs5
      exact dispatch 11 79 x y z w (by simp) hxk hyk hzk hwk hE4
    · subst hs6
      exact dispatch 11 83 x y z w (by simp) hxk hyk hzk hwk hE4
    · subst hs7
      exact dispatch 11 89 x y z w (by simp) hxk hyk hzk hwk hE4
    · subst hs8
      exact dispatch 11 97 x y z w (by simp) hxk hyk hzk hwk hE4
    · subst hs9
      exact dispatch 11 101 x y z w (by simp) hxk hyk hzk hwk hE4
    · subst hs10
      exact dispatch 11 103 x y z w (by simp) hxk hyk hzk hwk hE4
    · subst hs11
      exact dispatch 11 107 x y z w (by simp) hxk hyk hzk hwk hE4
    · subst hs12
      exact dispatch 11 109 x y z w (by simp) hxk hyk hzk hwk hE4
    · subst hs13
      exact dispatch 11 113 x y z w (by simp) hxk hyk hzk hwk hE4
  · subst hr13
    simp only [Nat.cast_ofNat] at w1 w2
    rcases s_cases_13 hs (by omega) w1 w2 with hs1 | hs2
    · subst hs1
      exact dispatch 13 37 x y z w (by simp) hxk hyk hzk hwk hE4
    · subst hs2
      exact dispatch 13 41 x y z w (by simp) hxk hyk hzk hwk hE4
  · subst hr17
    simp only [Nat.cast_ofNat] at w1 w2
    have hs23 : s = 23 := s_cases_17 hs (by omega) w1 w2
    subst hs23
    exact dispatch 17 23 x y z w (by simp) hxk hyk hzk hwk hE4
end AuxG2

/-- No odd `m` with `3 ∤ m` and exactly four prime factors solves the equation. -/
theorem omega4_no3 : ∀ m : ℕ, Odd m → m.primeFactors.card = 4 → ¬ 3 ∣ m →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2) :=
  AuxG2.omega4_no3_of_lemmas AuxV3.card_four_sorted AuxV2.four_primes_eq AuxV4.window
    AuxD1.p_eq_five AuxD2.q_eq_seven AuxD3.r_cases AuxD4.s_cases_11 AuxD5.s_cases_13 AuxD6.s_cases_17
    (AuxH.dispatch_of_sets AuxE1.no_sol_5_7_11_61 AuxE2.no_sol_5_7_11_67 AuxE3.no_sol_5_7_11_71 AuxE4.no_sol_5_7_11_73 AuxE5.no_sol_5_7_11_79 AuxE6.no_sol_5_7_11_83 AuxE7.no_sol_5_7_11_89 AuxE8.no_sol_5_7_11_97 AuxE9.no_sol_5_7_11_101 AuxE10.no_sol_5_7_11_103 AuxE11.no_sol_5_7_11_107 AuxE12.no_sol_5_7_11_109 AuxE13.no_sol_5_7_11_113 AuxE14.no_sol_5_7_13_37 AuxE15.no_sol_5_7_13_41 AuxE16.no_sol_5_7_17_23)

theorem main : H1 → H2 → OMA.R_oeis_a228947_R1_H3_R1.H2 := by
  intro h1 h2 m hodd hcard h3 hex
  rcases (by omega : m.primeFactors.card = 4 ∨ m.primeFactors.card = 5 ∨ 6 ≤ m.primeFactors.card)
    with h4 | h5 | h6
  · exact omega4_no3 m hodd h4 h3
  · exact h1 m hodd h5 h3 hex
  · exact h2 m hodd h6 h3 hex

end OMA.R_oeis_a228947_R1_H3_R1_H2_R2
