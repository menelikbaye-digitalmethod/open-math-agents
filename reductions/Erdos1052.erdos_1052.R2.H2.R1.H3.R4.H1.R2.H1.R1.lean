import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R4.H1.R2.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H3.R4.H1.R2.H1
-- Credit: @trevorm7

/-!
# Quadratic Core-Leaf Collapse, Unconditional Tightened Mersenne Bounds, and 3-adic LTE for `R2.H1`

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H3.R4.H1.R2.H1` (odd-exponent finiteness for seed-coupled
multi-prime odd powerful cores `c` with `exists q in c.primeFactors, q < 29 * Omega(c)`) into two
sharp, disjoint regimes (`H1` for `not (3 | c)` and `H2` for `3 | c`) via three unified engines:

1. **Unconditional Tightened Mersenne-Root Bounds (One Single `beta` Function):**
   Using the least-odd-prime-factor condition `g p = d` together with the squarefree-shift condition
   `not (d ^ 2 | p + 1)` from `hbal` (`R5_base`, `R7_basic`, `R13_basic`, `R31_no61`, `R61`, `R127`),
   one unified `beta` establishes `beta 5 = 4 / 3`, `beta 7 <= 64 / 51`, `beta 31 <= 256 / 243`,
   and `beta 127 <= 127 / 126` for *every* odd powerful core `c`, automatically dropping each
   Mersenne root factor to `1` whenever `3 | c`, `7 | c`, `31 | c`, or `127 | c`.
2. **Quadratic Core-Leaf Collapse (Fiberwise `L_c(q) = P_q union Q_q`):**
   For each core prime `q >= 5`, `child_cases_self` partitions `q`-leaves into power-of-2 leaves
   `r + 1 = q * 2 ^ t` and quadratic leaves `2 * q ^ 2 <= r + 1`:
   - When `not (3 | c)`, every `r in S \ {3}` satisfies `r % 3 = 1`, locking the parity of `t`
     so power-of-2 leaves quadruple (`4 * r + 3 <= r'`), yielding an exponent-independent bound
     `3q / (3q - 4)` (if `q % 3 = 1`) or `3q / (3q - 2)` (if `q % 3 = 2`), while quadratic leaves
     contribute at most `(q ^ 2 / (q ^ 2 - 1)) ^ e_q`. This closes **100%** of all `not (3 | c)`
     cores with exact quadratic weight below threshold directly into `Finset.range 20` and slashes
     the linear prime threshold by > 4x from `29 * Omega(c)` down to `7 * Omega(c)`.
   - When `3 | c`, non-3 power-of-2 leaves still double (`q / (q - 2)`, independent of `e_q`) and
     quadratic leaves contribute at most `(q ^ 2 / (q ^ 2 - 1)) ^ e_q`.
3. **3-adic Lifting-the-Exponent (`3 ^ k | a -> 3 ^ (k + 1) | 2 ^ a + 1`) for `3 | c`:**
   For every `3 | c` core, `3 ^ (c.factorization 3)` cannot divide `a`, and the remaining `3`-leaf
   budget satisfies `L_c(3).card <= c.factorization 3 - 1 - v_3(a)`. Thus whenever `3 ^ (e_3 - 1) | a`
   (zero `3`-leaves) or `3 ^ (e_3 - 2) | a` (at most one `3`-leaf, bounded by `beta 5 = 4 / 3`,
   which holds unconditionally whenever `c.factorization 3 = 2`), all low-weight cores close into
   `Finset.range 20`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R2_H1_R1

open scoped BigOperators

section RationalBounds

private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)
    (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private theorem B_anti {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
  have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem step_ge {c t p : ℕ} {x y : ℚ} (ht : 2 ≤ t) (hpt : t ≤ p)
    (hx : x ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hy : (1 + 1 / (c : ℚ)) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ≤ y) :
    (1 + 1 / (c : ℚ)) * x ≤ y :=
  (mul_le_mul_of_nonneg_left (hx.trans (B_anti ht hpt)) (by positivity)).trans hy

private theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ r ∈ P.filter (fun r => g r ∉ P), β r := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hrP, hrmin⟩ : ∃ r ∈ P, ∀ p ∈ P, r ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgr : g r ∉ P := fun h => absurd (hrmin _ h) (not_le.mpr (hlt r hrP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase r → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase r) (by rw [Finset.card_erase_of_mem hrP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hrL : r ∈ P.filter (fun r => g r ∉ P) := Finset.mem_filter.mpr ⟨hrP, hgr⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun r => g r ∉ P)).erase r, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hr0 : (0 : ℚ) ≤ 1 + 1 / (r : ℚ) := by positivity
    have key : (1 + 1 / (r : ℚ)) * ∏ x ∈ (P.erase r).filter (fun x => g x ∉ P.erase r), β x ≤
        β r * ∏ x ∈ (P.filter (fun r => g r ∉ P)).erase r, β x := by
      by_cases hpar : ∃ p ∈ P, g p = r
      · obtain ⟨p, hpP, hpr⟩ := hpar
        have hpne : p ≠ r := by
          intro h
          have := hlt p hpP (hpr ▸ hrP)
          omega
        have hset : (P.erase r).filter (fun x => g x ∉ P.erase r) =
            insert p ((P.filter (fun r => g r ∉ P)).erase r) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxr, hxP⟩, hx⟩
            by_cases hgx : g x = r
            · left
              exact (hinj p hpP x hxP (hpr ▸ hrP) (hpr.trans hgx.symm)).symm
            · right
              exact ⟨hxr, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxr, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpr h⟩
            · exact ⟨⟨hxr, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun r => g r ∉ P)).erase r := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpr ▸ hrP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpr ▸ hrP)
        rwa [hpr] at this
      · have hset : (P.erase r).filter (fun x => g x ∉ P.erase r) =
            (P.filter (fun r => g r ∉ P)).erase r := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxr, hxP⟩, hx⟩
            exact ⟨hxr, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxr, hxP, hx⟩
            exact ⟨⟨hxr, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ r hrP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (r : ℚ)) * ∏ p ∈ P.erase r, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hrP).symm
      _ ≤ (1 + 1 / (r : ℚ)) * ∏ x ∈ (P.erase r).filter (fun x => g x ∉ P.erase r), β x :=
          mul_le_mul_of_nonneg_left ih' hr0
      _ ≤ β r * ∏ x ∈ (P.filter (fun r => g r ∉ P)).erase r, β x := key
      _ = ∏ r ∈ P.filter (fun r => g r ∉ P), β r := Finset.mul_prod_erase _ β hrL

private theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a →
    (∀ r ∈ Q, a ≤ r) →
    (∀ r ∈ Q, ∀ r' ∈ Q, r < r' → 2 * r + 1 ≤ r') →
    ∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hrQ, hrmin⟩ : ∃ r ∈ Q, ∀ p ∈ Q, r ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have har : a ≤ r := hge r hrQ
    have ih' := ih (Q.erase r) (2 * r + 1) (by rw [Finset.card_erase_of_mem hrQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl r hrQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hrmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have har' : (a : ℚ) ≤ r := by exact_mod_cast har
    have hB0 : (0 : ℚ) ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hrQ]
    calc ((r : ℚ) + 1) / ((r : ℚ) - 1) * ∏ x ∈ Q.erase r, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) *
            ((((2 * r + 1 : ℕ) : ℚ) + 1) / (((2 * r + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((r : ℚ) + 1) / ((r : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem quad_tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 3 ≤ a →
    (∀ r ∈ Q, a ≤ r) →
    (∀ r ∈ Q, ∀ r' ∈ Q, r < r' → 4 * r + 3 ≤ r') →
    ∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤ (3 * (a : ℚ) + 3) / (3 * (a : ℚ) - 5) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (3 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hquad
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hrQ, hrmin⟩ : ∃ r ∈ Q, ∀ p ∈ Q, r ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have har : a ≤ r := hge r hrQ
    have ih' := ih (Q.erase r) (4 * r + 3) (by rw [Finset.card_erase_of_mem hrQ, hcard]; rfl)
      (by omega)
      (fun x hx => hquad r hrQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hrmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hquad x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (3 : ℚ) ≤ a := by exact_mod_cast ha
    have har' : (a : ℚ) ≤ r := by exact_mod_cast har
    have hB0 : (0 : ℚ) ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hrQ]
    calc ((r : ℚ) + 1) / ((r : ℚ) - 1) * ∏ x ∈ Q.erase r, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) *
            ((3 * ((4 * r + 3 : ℕ) : ℚ) + 3) / (3 * ((4 * r + 3 : ℕ) : ℚ) - 5)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ (3 * (r : ℚ) + 3) / (3 * (r : ℚ) - 5) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ (3 * (a : ℚ) + 3) / (3 * (a : ℚ) - 5) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem bernoulli_sub_one_div {m : ℕ} (hm : 2 ≤ m) :
    ∀ k : ℕ, 1 - (k : ℚ) / (m : ℚ) ≤ (1 - 1 / (m : ℚ)) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
    have hpos : (0 : ℚ) ≤ 1 - 1 / (m : ℚ) := by
      have : (1 : ℚ) / m ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_right ih hpos
    rw [pow_succ]
    have hstep : 1 - ((k + 1 : ℕ) : ℚ) / (m : ℚ) ≤ (1 - (k : ℚ) / (m : ℚ)) * (1 - 1 / (m : ℚ)) := by
      push_cast
      have hsq : (0 : ℚ) ≤ (k : ℚ) / (m : ℚ) * (1 / (m : ℚ)) := by positivity
      linarith [show (1 - (k : ℚ) / (m : ℚ)) * (1 - 1 / (m : ℚ)) =
          1 - ((k : ℚ) + 1) / (m : ℚ) + (k : ℚ) / (m : ℚ) * (1 / (m : ℚ)) by ring]
    exact hstep.trans hmul

private theorem bernoulli_inv_pow {m e : ℕ} (hm : 2 ≤ m) (hge : e + 1 ≤ m) :
    ((m : ℚ) / ((m : ℚ) - 1)) ^ e ≤ (m : ℚ) / ((m : ℚ) - e) := by
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hge' : (e : ℚ) + 1 ≤ m := by exact_mod_cast hge
  have hmpos : (0 : ℚ) < m := by linarith
  have hmme : (0 : ℚ) < (m : ℚ) - e := by linarith
  have hbern := bernoulli_sub_one_div hm e
  have hlhs : 1 - (e : ℚ) / (m : ℚ) = ((m : ℚ) - e) / (m : ℚ) := by field_simp
  have hbase : 1 - 1 / (m : ℚ) = ((m : ℚ) - 1) / (m : ℚ) := by field_simp
  rw [hlhs, hbase] at hbern
  have hdiv_pos : (0 : ℚ) < ((m : ℚ) - e) / (m : ℚ) := div_pos hmme hmpos
  have hrec : ((((m : ℚ) - 1) / (m : ℚ)) ^ e)⁻¹ ≤ (((m : ℚ) - e) / (m : ℚ))⁻¹ :=
    inv_anti₀ hdiv_pos hbern
  have heq1 : ((((m : ℚ) - 1) / (m : ℚ)) ^ e)⁻¹ = ((m : ℚ) / ((m : ℚ) - 1)) ^ e := by
    rw [← inv_pow, inv_div]
  have heq2 : (((m : ℚ) - e) / (m : ℚ))⁻¹ = (m : ℚ) / ((m : ℚ) - e) := inv_div _ _
  rwa [heq1, heq2] at hrec

private theorem exists_minOddFac :
    ∃ g : ℕ → ℕ, ∀ p : ℕ,
      g p ∣ p + 1 ∧
      (g p = 1 → ∃ k, p + 1 = 2 ^ k) ∧
      (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → g p ≤ c) := by
  refine ⟨fun p => Nat.minFac ((p + 1) / 2 ^ (p + 1).factorization 2), fun p => ?_⟩
  beta_reduce
  have hN : p + 1 ≠ 0 := by omega
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
  have hodvd : (p + 1) / 2 ^ (p + 1).factorization 2 ∣ p + 1 := Dvd.intro_left _ hmul
  refine ⟨(Nat.minFac_dvd _).trans hodvd, ?_, ?_, ?_⟩
  · intro h
    have h1 : (p + 1) / 2 ^ (p + 1).factorization 2 = 1 := Nat.minFac_eq_one_iff.mp h
    exact ⟨(p + 1).factorization 2, by rw [h1, mul_one] at hmul; exact hmul.symm⟩
  · intro h
    have ho1 : (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 :=
      fun h' => h (Nat.minFac_eq_one_iff.mpr h')
    refine ⟨Nat.minFac_prime ho1, fun h2 => ?_⟩
    have hd := Nat.minFac_dvd ((p + 1) / 2 ^ (p + 1).factorization 2)
    rw [h2] at hd
    exact Nat.not_dvd_ordCompl Nat.prime_two hN hd
  · intro c hc hc2 hcd
    apply Nat.minFac_le_of_dvd hc.two_le
    have h1 : c ∣ 2 ^ (p + 1).factorization 2 * ((p + 1) / 2 ^ (p + 1).factorization 2) := by
      rw [hmul]; exact hcd
    exact (Nat.Coprime.dvd_mul_left
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes hc Nat.prime_two).mpr hc2))).mp h1

private theorem mersenne_small {r k : ℕ} (hr : r.Prime) (hk : r + 1 = 2 ^ k) (hlt : r < 8191) :
    r = 3 ∨ r = 7 ∨ r = 31 ∨ r = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hr)

end RationalBounds

section ChildBoundsAndLTE

private theorem two_dvd_succ_of_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ p + 1 := by
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h hp2
  · omega

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 := two_dvd_succ_of_prime_ne_two hp hp2
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

private theorem child_cases_self {N d : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N)
    (hd : d.Prime) (hd2 : d ≠ 2) (hdN : d ∣ N)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ N → d ≤ r) :
    (∃ i, N = d * 2 ^ i) ∨ 2 * d * d ≤ N := by
  obtain ⟨k, rfl⟩ := hdN
  have hk0 : k ≠ 0 := by rintro rfl; simp at hN0
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  by_cases ho1 : k / 2 ^ k.factorization 2 = 1
  · left
    refine ⟨k.factorization 2, ?_⟩
    rw [ho1, mul_one] at hmul
    rw [hmul]
  · right
    have hq := Nat.minFac_prime ho1
    have hqo : (k / 2 ^ k.factorization 2).minFac ∣ k / 2 ^ k.factorization 2 := Nat.minFac_dvd _
    have hodd : ¬ 2 ∣ k / 2 ^ k.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hq2 : (k / 2 ^ k.factorization 2).minFac ≠ 2 := fun h => by
      have h' := hqo; rw [h] at h'; exact hodd h'
    have hok : k / 2 ^ k.factorization 2 ∣ k := Dvd.intro_left _ hmul
    have hopos : 0 < k / 2 ^ k.factorization 2 :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hk0 hmul.symm
    have hdq : d ≤ (k / 2 ^ k.factorization 2).minFac :=
      hmin _ hq hq2 ((hqo.trans hok).mul_left d)
    have hdo : d ≤ k / 2 ^ k.factorization 2 := hdq.trans (Nat.minFac_le hopos)
    have hcop2d : Nat.Coprime 2 d := (Nat.coprime_primes Nat.prime_two hd).mpr (Ne.symm hd2)
    have h2k : 2 ∣ k := (Nat.Coprime.dvd_mul_left hcop2d).mp hN
    have hcop : Nat.Coprime 2 (k / 2 ^ k.factorization 2) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h2o : 2 * (k / 2 ^ k.factorization 2) ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2k hok)
    calc 2 * d * d = d * (2 * d) := by ring
      _ ≤ d * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdo)
      _ ≤ d * k := Nat.mul_le_mul_left _ h2o

private theorem R5_base {p : ℕ} (hp : p.Prime) (h5 : 5 ∣ p + 1) : 19 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  have h10 : 10 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h10
  have hj2 : j < 2 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 10 * j - 1 := by omega
  interval_cases j; norm_num at hp

private theorem R7_basic {p : ℕ} (hp : p.Prime) (h7 : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h49 : ¬ 7 ^ 2 ∣ p + 1) (hne : p ≠ 13) : 181 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  have h14 : 14 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h14
  have hj13 : j < 13 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 14 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

private theorem R13_basic {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 13 ≤ r) : 103 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R31_no61 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (hne : p ≠ 61)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r) : 991 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi5 : i < 5 := by
      by_contra hc; have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> first | exact hne rfl | norm_num at hp
  · omega

private theorem R61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 61 ≤ r) : 487 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 127 ≤ r) : 32257 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 8 := by
      by_contra hc; have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem three_pow_dvd_two_pow_add_one :
    ∀ k a : ℕ, Odd a → 3 ^ k ∣ a → 3 ^ (k + 1) ∣ 2 ^ a + 1 := by
  intro k
  induction k with
  | zero =>
    intro a ha _
    simpa only [zero_add, pow_one, one_pow] using ha.nat_add_dvd_pow_add_pow 2 1
  | succ k ih =>
    intro a ha h3k1
    obtain ⟨m, rfl⟩ : ∃ m, a = 3 * m := (dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero k)) h3k1)
    have hm_odd : Odd m := by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | h
      · exfalso
        obtain ⟨u, hu⟩ := ha
        omega
      · exact h
    have h3k_m : 3 ^ k ∣ m := by
      rw [pow_succ'] at h3k1
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3)).mp h3k1
    have hprev : 3 ^ (k + 1) ∣ 2 ^ m + 1 := ih m hm_odd h3k_m
    have h3_prev : 3 ∣ 2 ^ m + 1 := (dvd_pow_self 3 (Nat.succ_ne_zero k)).trans hprev
    have h2m_mod : 2 ^ m % 3 = 2 := by omega
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have hsq : 2 ^ m ≤ (2 ^ m) ^ 2 := by nlinarith
    have hfactor : 2 ^ (3 * m) + 1 = (2 ^ m + 1) * ((2 ^ m) ^ 2 - 2 ^ m + 1) := by
      rw [mul_comm 3 m, pow_mul]
      zify [hsq]
      ring
    have h3_cofac : 3 ∣ (2 ^ m) ^ 2 - 2 ^ m + 1 := by
      obtain ⟨u, hu⟩ : ∃ u, 2 ^ m = 3 * u + 2 := ⟨2 ^ m / 3, by omega⟩
      refine ⟨3 * u ^ 2 + 3 * u + 1, ?_⟩
      have hsq' : 3 * u + 2 ≤ (3 * u + 2) ^ 2 := by nlinarith
      rw [hu]
      zify [hsq']
      ring
    rw [hfactor, pow_succ]
    exact mul_dvd_mul hprev h3_cofac

end ChildBoundsAndLTE

section CoreLeafCollapse

private theorem mem_S_of_dvd_lhs_multi {a c r : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hd : r ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        ∏ p ∈ S, (1 + p)) : r ∈ S := by
  rw [hbal] at hd
  have hcop2 : Nat.Coprime r (2 ^ (a + 1)) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right (a + 1)
  have hcopc : Nat.Coprime r c := hr.coprime_iff_not_dvd.mpr hrc
  have hdS : r ∣ ∏ p ∈ S, p := (hcop2.mul_right hcopc).dvd_of_dvd_mul_left hd
  obtain ⟨p, hpS, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hdS
  rwa [(Nat.prime_dvd_prime_iff_eq hr (hS p hpS).1).mp hrp]

private theorem no_sq_dvd_lhs_multi {a c r : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) :
    ¬ r ^ 2 ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        ∏ p ∈ S, (1 + p) := by
  intro hd
  rw [hbal] at hd
  have hcop2 : Nat.Coprime r (2 ^ (a + 1)) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right (a + 1)
  have hcopc : Nat.Coprime r c := hr.coprime_iff_not_dvd.mpr hrc
  have hdS : r ^ 2 ∣ ∏ p ∈ S, p := ((hcop2.mul_right hcopc).pow_left 2).dvd_of_dvd_mul_left hd
  have hsq : Squarefree (∏ p ∈ S, p) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun x hx y hy hxy =>
        Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS x hx).1 (hS y hy).1).mpr hxy))
      (fun x hx => (hS x hx).1.squarefree)
  exact hr.ne_one (Nat.isUnit_iff.mp (hsq r (by simpa only [sq] using hdS)))

private theorem child_mem_S_multi {a c r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hp : p ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hd : r ∣ p + 1) : r ∈ S := by
  have hd' : r ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  exact mem_S_of_dvd_lhs_multi hS hbal hr hr2 hrc (dvd_mul_of_dvd_right hd' _)

private theorem child_inj_multi {a c r p p' : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hp : p ∈ S) (hp' : p' ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hd : r ∣ p + 1) (hd' : r ∣ p' + 1) : p = p' := by
  by_contra hne
  apply no_sq_dvd_lhs_multi hS hbal hr hr2 hrc
  have hsub : ({p, p'} : Finset ℕ) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rw [Finset.mem_singleton.mp hx]; exact hp'
  have hprod : (1 + p) * (1 + p') ∣ ∏ x ∈ S, (1 + x) := by
    have := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x) hsub
    rwa [Finset.prod_pair hne] at this
  have hr2 : r ^ 2 ∣ (1 + p) * (1 + p') := by
    rw [pow_two]
    exact mul_dvd_mul (by rwa [add_comm]) (by rwa [add_comm])
  exact dvd_mul_of_dvd_right (hr2.trans hprod) _

private theorem seed_disjoint_child_multi {a c r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hseed : r ∣ 2 ^ a + 1)
    (hp : p ∈ S) : ¬ r ∣ p + 1 := by
  intro hd
  apply no_sq_dvd_lhs_multi hS hbal hr hr2 hrc
  have h1 : r ∣ (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    dvd_mul_of_dvd_left hseed _
  have h2 : r ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  rw [pow_two]
  exact mul_dvd_mul h1 h2

private theorem no_sq_dvd_shift_multi {a c r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hp : p ∈ S) : ¬ r ^ 2 ∣ p + 1 := by
  intro hd
  apply no_sq_dvd_lhs_multi hS hbal hr hr2 hrc
  have h2 : r ^ 2 ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ^ 2 ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  exact dvd_mul_of_dvd_right h2 _

private theorem core_leaf_prod_dvd_c {a c m : ℕ} {S Lc : Finset ℕ} {g : ℕ → ℕ}
    (hLc_sub : Lc ⊆ S) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hm_seed : m ∣ 2 ^ a + 1)
    (hm_cop2 : Nat.Coprime m (2 ^ (a + 1)))
    (hm_copS : Nat.Coprime m (∏ p ∈ S, p))
    (hLc : ∀ r ∈ Lc, (g r).Prime ∧ g r ≠ 2 ∧ g r ∣ c ∧ g r ∣ r + 1) :
    m * ∏ r ∈ Lc, g r ∣ c := by
  have hdvd1 : ∏ r ∈ Lc, g r ∣ ∏ r ∈ Lc, (1 + r) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun r hr => by
      have := (hLc r hr).2.2.2; rwa [add_comm]
  have hdvd2 : ∏ r ∈ Lc, g r ∣ ∏ p ∈ S, (1 + p) :=
    hdvd1.trans (Finset.prod_dvd_prod_of_subset Lc S (fun p => 1 + p) hLc_sub)
  have hdvd_lhs : m * ∏ r ∈ Lc, g r ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
      ∏ p ∈ S, (1 + p) :=
    mul_dvd_mul (dvd_mul_of_dvd_left hm_seed _) hdvd2
  have hdvd_rhs : m * ∏ r ∈ Lc, g r ∣ (2 ^ (a + 1) * ∏ p ∈ S, p) * c := by
    have hrhs : (2 ^ (a + 1) * ∏ p ∈ S, p) * c = 2 ^ (a + 1) * c * ∏ p ∈ S, p := by ring
    rwa [hrhs, ← hbal]
  have hcop_g : Nat.Coprime (∏ r ∈ Lc, g r) (2 ^ (a + 1) * ∏ p ∈ S, p) := by
    refine Nat.coprime_prod_left_iff.mpr fun r hr => ?_
    obtain ⟨hgp, hg2, hgc, _⟩ := hLc r hr
    have hc2 : Nat.Coprime (g r) (2 ^ (a + 1)) :=
      ((Nat.coprime_primes hgp Nat.prime_two).mpr hg2).pow_right (a + 1)
    have hcS : Nat.Coprime (g r) (∏ p ∈ S, p) :=
      Nat.coprime_prod_right_iff.mpr fun p hp =>
        (Nat.coprime_primes hgp (hS p hp).1).mpr fun heq => (hS p hp).2.2 (heq ▸ hgc)
    exact hc2.mul_right hcS
  exact ((hm_cop2.mul_right hm_copS).mul_left hcop_g).dvd_of_dvd_mul_left hdvd_rhs

private theorem fiber_card_le_fac {c q : ℕ} {Lc : Finset ℕ} {g : ℕ → ℕ}
    (hc0 : c ≠ 0) (hq : q.Prime) (hdvd : ∏ r ∈ Lc, g r ∣ c) :
    (Lc.filter (fun r => g r = q)).card ≤ c.factorization q := by
  have hsub : Lc.filter (fun r => g r = q) ⊆ Lc := Finset.filter_subset _ _
  have hqpow : q ^ (Lc.filter (fun r => g r = q)).card ∣ ∏ r ∈ Lc, g r := by
    have h1 : ∏ r ∈ Lc.filter (fun r => g r = q), g r = q ^ (Lc.filter (fun r => g r = q)).card := by
      rw [Finset.prod_congr rfl (fun r hr => (Finset.mem_filter.mp hr).2), Finset.prod_const]
    rw [← h1]
    exact Finset.prod_dvd_prod_of_subset _ _ g hsub
  have hqc : q ^ (Lc.filter (fun r => g r = q)).card ∣ c := hqpow.trans hdvd
  exact (hq.pow_dvd_iff_le_factorization hc0).mp hqc

private theorem not_three_pow_fac_dvd_a {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (h3c : 3 ∣ c) (ha_odd : Odd a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    ¬ 3 ^ c.factorization 3 ∣ a := by
  intro hd
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have h3seed : 3 ^ (c.factorization 3 + 1) ∣ 2 ^ a + 1 :=
    three_pow_dvd_two_pow_add_one (c.factorization 3) a ha_odd hd
  have hcop2 : Nat.Coprime (3 ^ (c.factorization 3 + 1)) (2 ^ (a + 1)) :=
    ((Nat.coprime_primes (by norm_num) Nat.prime_two).mpr (by norm_num)).pow _ _
  have hcopS : Nat.Coprime (3 ^ (c.factorization 3 + 1)) (∏ p ∈ S, p) := by
    refine Nat.Coprime.pow_left _ (Nat.coprime_prod_right_iff.mpr fun p hp => ?_)
    exact (Nat.coprime_primes (by norm_num) (hS p hp).1).mpr fun heq => (hS p hp).2.2 (heq ▸ h3c)
  have hdvd_c := core_leaf_prod_dvd_c (Lc := ∅) (g := id) (Finset.empty_subset S) hS hbal
    h3seed hcop2 hcopS (by simp)
  simp only [Finset.prod_empty, mul_one] at hdvd_c
  have hle := ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization hc0).mp hdvd_c
  omega

private theorem multi_balance_rat {a c : ℕ} {S : Finset ℕ} (hc0 : c ≠ 0)
    (hpos : ∀ p ∈ S, 0 < p)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    (1 + 1 / (2 : ℚ) ^ a) *
      (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) = 2 := by
  have hc_prod : c = ∏ q ∈ c.primeFactors, q ^ c.factorization q := by
    have h := Nat.prod_factorization_pow_eq_self hc0
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h.symm
  have hc_prodQ : (c : ℚ) = ∏ q ∈ c.primeFactors, (q : ℚ) ^ c.factorization q := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hc_prod
    push_cast at h
    exact h
  have hcast : ((2 : ℚ) ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + (q : ℚ) ^ c.factorization q)) *
      (∏ p ∈ S, (1 + (p : ℚ))) = 2 ^ (a + 1) * (c : ℚ) * ∏ p ∈ S, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hbal
    push_cast at h
    exact h
  have eprodS : ∏ p ∈ S, (1 + 1 / (p : ℚ)) = (∏ p ∈ S, (1 + (p : ℚ))) / ∏ p ∈ S, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp; ring
  have eprodC : ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) =
      (∏ q ∈ c.primeFactors, (1 + (q : ℚ) ^ c.factorization q)) / (c : ℚ) := by
    rw [hc_prodQ, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqp : (0 : ℚ) < (q : ℚ) ^ c.factorization q :=
      pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos) _
    field_simp; ring
  have hY : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcpos : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  rw [eprodS, eprodC]
  field_simp
  rw [pow_succ] at hcast
  linarith

private theorem unified_beta_exists {a c : ℕ} {S : Finset ℕ}
    (ha_odd : Odd a) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    ∃ β : ℕ → ℚ,
      β 3 = (if 3 ∣ c then 1 else 4 / 3) ∧
      β 5 = 4 / 3 ∧
      β 7 = (if 7 ∣ c then 1 else 64 / 51) ∧
      β 31 = (if 31 ∣ c then 1 else 256 / 243) ∧
      β 127 = (if 127 ∣ c then 1 else 127 / 126) ∧
      (∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) ∧
      (∀ p ∈ S, ∀ d ∈ S, d ∣ p + 1 →
        (∀ d' : ℕ, d'.Prime → d' ≠ 2 → d' ∣ p + 1 → d ≤ d') →
        (1 + 1 / (d : ℚ)) * β p ≤ β d) := by
  let β : ℕ → ℚ := fun p =>
    if p = 3 then (if 3 ∣ c then 1 else 4 / 3)
    else if p = 5 then 4 / 3
    else if p = 7 then (if 7 ∣ c then 1 else 64 / 51)
    else if p = 13 then 14 / 13 * (104 / 102)
    else if p = 31 then (if 31 ∣ c then 1 else 256 / 243)
    else if p = 61 then 62 / 61 * (488 / 486)
    else if p = 127 then (if 127 ∣ c then 1 else 127 / 126)
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = if 3 ∣ c then 1 else 4 / 3 := by simp [β]
  have b5 : β 5 = 4 / 3 := by simp [β]
  have b7 : β 7 = if 7 ∣ c then 1 else 64 / 51 := by simp [β]
  have b13 : β 13 = 14 / 13 * (104 / 102) := by simp [β]
  have b31 : β 31 = if 31 ∣ c then 1 else 256 / 243 := by simp [β]
  have b61 : β 61 = 62 / 61 * (488 / 486) := by simp [β]
  have b127 : β 127 = if 127 ∣ c then 1 else 127 / 126 := by simp [β]
  have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 7 → d ≠ 13 → d ≠ 31 → d ≠ 61 → d ≠ 127 →
      β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e3 e5 e7 e13 e31 e61 e127 => by
    dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e31, if_neg e61, if_neg e127]
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3, if_neg (hS 3 hp).2.2]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7, if_neg (hS 7 hp).2.2]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31, if_neg (hS 31 hp).2.2]; norm_num
    by_cases e61 : p = 61
    · subst e61; rw [b61]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127, if_neg (hS 127 hp).2.2]; norm_num
    rw [bd p e3 e5 e7 e13 e31 e61 e127]
    exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine ⟨β, b3, b5, b7, b31, b127, hB, ?_⟩
  intro p hp d hdS hd hmin
  by_cases e3 : d = 3
  · subst e3
    have h3c : ¬ 3 ∣ c := (hS 3 hdS).2.2
    have h3seed : 3 ∣ 2 ^ a + 1 := by
      simpa only [one_pow] using ha_odd.nat_add_dvd_pow_add_pow 2 1
    exact absurd hd (seed_disjoint_child_multi hS hbal (by norm_num) (by norm_num) h3c h3seed hp)
  by_cases e5 : d = 5
  · subst e5
    rw [b5]
    exact step_ge (t := 19) (by norm_num) (R5_base (hS p hp).1 hd) (hB p hp).2 (by norm_num)
  by_cases e7 : d = 7
  · subst e7
    rw [b7, if_neg (hS 7 hdS).2.2]
    by_cases hp13 : p = 13
    · subst hp13; rw [b13]; norm_num
    · have hge := R7_basic (hS p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
        (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) (hS 7 hdS).2.2 hp) hp13
      exact step_ge (t := 181) (by norm_num) hge (hB p hp).2 (by norm_num)
  by_cases e13 : d = 13
  · subst e13
    rw [b13]
    exact step_ge (t := 103) (by norm_num) (R13_basic (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
  by_cases e31 : d = 31
  · subst e31
    rw [b31, if_neg (hS 31 hdS).2.2]
    by_cases hp61 : p = 61
    · subst hp61; rw [b61]; norm_num
    · exact step_ge (t := 991) (by norm_num) (R31_no61 (hS p hp).1 hd hp61 hmin) (hB p hp).2 (by norm_num)
  by_cases e61 : d = 61
  · subst e61
    rw [b61]
    exact step_ge (t := 487) (by norm_num) (R61 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
  by_cases e127 : d = 127
  · subst e127
    rw [b127, if_neg (hS 127 hdS).2.2]
    exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
  rw [bd d e3 e5 e7 e13 e31 e61 e127]
  exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans
    (B_step (hS d hdS).1.two_le (two_mul_le (hS d hdS).1 (hS d hdS).2.1 (hS p hp).1 (hS p hp).2.1 hd))

private theorem quad_leaf_bound_q {q e : ℕ} {Qq : Finset ℕ} {β : ℕ → ℚ}
    (hq : q.Prime) (hq5 : 5 ≤ q) (hcard : Qq.card ≤ e)
    (hspec : ∀ r ∈ Qq, r.Prime ∧ r ≠ 2 ∧ q ∣ r + 1 ∧
      (∀ r' : ℕ, r'.Prime → r' ≠ 2 → r' ∣ r + 1 → q ≤ r') ∧
      0 ≤ β r ∧ β r ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1))
    (hnp2 : ∀ r ∈ Qq, ¬ ∃ t, r + 1 = q * 2 ^ t) :
    ∏ r ∈ Qq, β r ≤ ((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ e := by
  have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
  have hbase_ge1 : (1 : ℚ) ≤ (q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1) := by
    rw [one_le_div (by nlinarith)]; nlinarith
  have heach : ∀ r ∈ Qq, β r ≤ (q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1) := by
    intro r hr
    have h2 := two_dvd_succ_of_prime_ne_two (hspec r hr).1 (hspec r hr).2.1
    have hge2 : 2 * q * q ≤ r + 1 := by
      rcases child_cases_self (by omega) h2 hq (by omega) (hspec r hr).2.2.1 (hspec r hr).2.2.2.1 with h | h
      · exact absurd h (hnp2 r hr)
      · exact h
    have h1 := (hspec r hr).2.2.2.2.2
    have h2qq50 : 50 ≤ 2 * q * q := by nlinarith
    have h2' := B_anti (x := 2 * q * q - 1) (y := r) (by omega) (by omega)
    have h3' : (((2 * q * q - 1 : ℕ) : ℚ) + 1) / (((2 * q * q - 1 : ℕ) : ℚ) - 1) =
        (q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1) := by
      have hcast : ((2 * q * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) ^ 2 - 1 := by
        rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
      rw [hcast, div_eq_div_iff (by nlinarith) (by nlinarith)]
      ring
    exact h1.trans (h2'.trans (le_of_eq h3'))
  have h1 : ∏ r ∈ Qq, β r ≤ ∏ _r ∈ Qq, ((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) :=
    Finset.prod_le_prod (fun r hr => (hspec r hr).2.2.2.2.1) heach
  rw [Finset.prod_const] at h1
  exact h1.trans (pow_le_pow_right₀ hbase_ge1 hcard)

private theorem fiber_quad_bound_q {q e : ℕ} {Fq : Finset ℕ} {β : ℕ → ℚ}
    (hq : q.Prime) (hq5 : 5 ≤ q) (hcard : Fq.card ≤ e)
    (hspec : ∀ r ∈ Fq, r.Prime ∧ r ≠ 2 ∧ q ∣ r + 1 ∧
      (∀ r' : ℕ, r'.Prime → r' ≠ 2 → r' ∣ r + 1 → q ≤ r') ∧
      0 ≤ β r ∧ β r ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1))
    (hmod3 : ∀ r ∈ Fq, r % 3 ≠ 2) :
    ∏ r ∈ Fq, β r ≤
      (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ e) := by
  classical
  have hsplit := Finset.prod_filter_mul_prod_filter_not Fq (fun r => ∃ t, r + 1 = q * 2 ^ t) β
  set Pq := Fq.filter (fun r => ∃ t, r + 1 = q * 2 ^ t)
  set Qq := Fq.filter (fun r => ¬ ∃ t, r + 1 = q * 2 ^ t)
  have hq_mod3 : q % 3 = 1 ∨ q % 3 = 2 := by
    have h3 : ¬ 3 ∣ q := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp hd
      omega
    omega
  have hPq_step : ∀ r ∈ Pq, ∀ r' ∈ Pq, r < r' → 4 * r + 3 ≤ r' := by
    intro r hr r' hr' hlt
    obtain ⟨hrF, t, ht⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr'F, t', ht'⟩ := Finset.mem_filter.mp hr'
    have hrm1 : r % 3 = 1 := by
      have hrp := (hspec r hrF).1
      have hge := two_mul_le hq (by omega) hrp (hspec r hrF).2.1 (hspec r hrF).2.2.1
      have hne3 : r ≠ 3 := by omega
      have h3n : r % 3 ≠ 0 := fun h => hne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hrp).mp (Nat.dvd_of_mod_eq_zero h)).symm
      have := hmod3 r hrF
      omega
    have hr'm1 : r' % 3 = 1 := by
      have hrp := (hspec r' hr'F).1
      have hge := two_mul_le hq (by omega) hrp (hspec r' hr'F).2.1 (hspec r' hr'F).2.2.1
      have hne3 : r' ≠ 3 := by omega
      have h3n : r' % 3 ≠ 0 := fun h => hne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hrp).mp (Nat.dvd_of_mod_eq_zero h)).symm
      have := hmod3 r' hr'F
      omega
    have htt' : t < t' := by
      by_contra hcon
      have : 2 ^ t' ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    have hmod_pow : ∀ k : ℕ, 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.mul_mod, ih]
        by_cases hk : k % 2 = 0
        · rw [if_pos hk, if_neg (by omega)]
        · rw [if_neg hk, if_pos (by omega)]
    have hpar : t % 2 = t' % 2 := by
      have h1 : (q * 2 ^ t) % 3 = 2 := by rw [← ht]; omega
      have h2 : (q * 2 ^ t') % 3 = 2 := by rw [← ht']; omega
      rw [Nat.mul_mod, hmod_pow t] at h1
      rw [Nat.mul_mod, hmod_pow t'] at h2
      rcases hq_mod3 with hq1 | hq2
      · by_cases ht2 : t % 2 = 0 <;> by_cases ht'2 : t' % 2 = 0 <;> simp [hq1, ht2, ht'2] at h1 h2 <;> omega
      · by_cases ht2 : t % 2 = 0 <;> by_cases ht'2 : t' % 2 = 0 <;> simp [hq2, ht2, ht'2] at h1 h2 <;> omega
    have ht2le : t + 2 ≤ t' := by omega
    have hpow4 : 4 * 2 ^ t ≤ 2 ^ t' := by
      have : 2 ^ (t + 2) ≤ 2 ^ t' := Nat.pow_le_pow_right (by norm_num) ht2le
      rw [pow_add] at this
      linarith
    nlinarith
  have hPq_bound : ∏ r ∈ Pq, β r ≤
      if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2) := by
    have hle : ∏ r ∈ Pq, β r ≤ ∏ r ∈ Pq, (((r : ℚ) + 1) / ((r : ℚ) - 1)) :=
      Finset.prod_le_prod (fun r hr => (hspec r (Finset.mem_filter.mp hr).1).2.2.2.2.1)
        (fun r hr => (hspec r (Finset.mem_filter.mp hr).1).2.2.2.2.2)
    have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
    by_cases hq1 : q % 3 = 1
    · rw [if_pos hq1]
      have hmin : ∀ r ∈ Pq, 2 * q - 1 ≤ r := by
        intro r hr
        have hrF := (Finset.mem_filter.mp hr).1
        have := two_mul_le hq (by omega) (hspec r hrF).1 (hspec r hrF).2.1 (hspec r hrF).2.2.1
        omega
      have htb := quad_tail_bound _ Pq (2 * q - 1) rfl (by omega) hmin hPq_step
      refine hle.trans (htb.trans (le_of_eq ?_))
      have hcast : ((2 * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hcast, div_eq_div_iff (by linarith) (by linarith)]
      ring
    · rw [if_neg hq1]
      have hq2 : q % 3 = 2 := by omega
      have hmin : ∀ r ∈ Pq, 4 * q - 1 ≤ r := by
        intro r hr
        obtain ⟨hrF, t, ht⟩ := Finset.mem_filter.mp hr
        have hrp := (hspec r hrF).1
        have hge := two_mul_le hq (by omega) hrp (hspec r hrF).2.1 (hspec r hrF).2.2.1
        have hrm1 : r % 3 = 1 := by
          have hne3 : r ≠ 3 := by omega
          have h3n : r % 3 ≠ 0 := fun h => hne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hrp).mp (Nat.dvd_of_mod_eq_zero h)).symm
          have := hmod3 r hrF
          omega
        have ht2 : 2 ≤ t := by
          by_contra hlt
          interval_cases t
          · simp at ht; omega
          · simp at ht; omega
        have h4 : 4 ≤ 2 ^ t := by
          have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht2
          omega
        have h4q : q * 4 ≤ q * 2 ^ t := Nat.mul_le_mul_left q h4
        omega
      have htb := quad_tail_bound _ Pq (4 * q - 1) rfl (by omega) hmin hPq_step
      refine hle.trans (htb.trans (le_of_eq ?_))
      have hcast : ((4 * q - 1 : ℕ) : ℚ) = 4 * (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hcast, div_eq_div_iff (by linarith) (by linarith)]
      ring
  have hQq_bound := quad_leaf_bound_q hq hq5 ((Finset.card_filter_le _ _).trans hcard)
    (fun r hr => hspec r (Finset.mem_filter.mp hr).1)
    (fun r hr => (Finset.mem_filter.mp hr).2)
  rw [← hsplit]
  refine mul_le_mul hPq_bound hQq_bound
    (Finset.prod_nonneg fun r hr => (hspec r (Finset.mem_filter.mp hr).1).2.2.2.2.1) ?_
  have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
  split_ifs <;> exact div_nonneg (by linarith) (by linarith)

private theorem fiber_dbl_bound_q {q e : ℕ} {Fq : Finset ℕ} {β : ℕ → ℚ}
    (hq : q.Prime) (hq5 : 5 ≤ q) (hcard : Fq.card ≤ e)
    (hspec : ∀ r ∈ Fq, r.Prime ∧ r ≠ 2 ∧ q ∣ r + 1 ∧
      (∀ r' : ℕ, r'.Prime → r' ≠ 2 → r' ∣ r + 1 → q ≤ r') ∧
      0 ≤ β r ∧ β r ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1)) :
    ∏ r ∈ Fq, β r ≤
      ((q : ℚ) / ((q : ℚ) - 2)) * (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ e) := by
  classical
  have hsplit := Finset.prod_filter_mul_prod_filter_not Fq (fun r => ∃ t, r + 1 = q * 2 ^ t) β
  set Pq := Fq.filter (fun r => ∃ t, r + 1 = q * 2 ^ t)
  set Qq := Fq.filter (fun r => ¬ ∃ t, r + 1 = q * 2 ^ t)
  have hPq_bound : ∏ r ∈ Pq, β r ≤ (q : ℚ) / ((q : ℚ) - 2) := by
    have hle : ∏ r ∈ Pq, β r ≤ ∏ r ∈ Pq, (((r : ℚ) + 1) / ((r : ℚ) - 1)) :=
      Finset.prod_le_prod (fun r hr => (hspec r (Finset.mem_filter.mp hr).1).2.2.2.2.1)
        (fun r hr => (hspec r (Finset.mem_filter.mp hr).1).2.2.2.2.2)
    have hmin : ∀ r ∈ Pq, 2 * q - 1 ≤ r := by
      intro r hr
      have hrF := (Finset.mem_filter.mp hr).1
      have := two_mul_le hq (by omega) (hspec r hrF).1 (hspec r hrF).2.1 (hspec r hrF).2.2.1
      omega
    have hdbl : ∀ r ∈ Pq, ∀ r' ∈ Pq, r < r' → 2 * r + 1 ≤ r' := by
      intro r hr r' hr' hlt
      obtain ⟨_, t, ht⟩ := Finset.mem_filter.mp hr
      obtain ⟨_, t', ht'⟩ := Finset.mem_filter.mp hr'
      have htt' : t < t' := by
        by_contra hcon
        have : 2 ^ t' ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
        nlinarith
      have hpow2 : 2 * 2 ^ t ≤ 2 ^ t' := by
        have : 2 ^ (t + 1) ≤ 2 ^ t' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ'] at this
        linarith
      nlinarith
    have htb := tail_bound _ Pq (2 * q - 1) rfl (by omega) hmin hdbl
    refine hle.trans (htb.trans (le_of_eq ?_))
    have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
    have hcast : ((2 * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hcast, div_eq_div_iff (by linarith) (by linarith)]
    ring
  have hQq_bound := quad_leaf_bound_q hq hq5 ((Finset.card_filter_le _ _).trans hcard)
    (fun r hr => hspec r (Finset.mem_filter.mp hr).1)
    (fun r hr => (Finset.mem_filter.mp hr).2)
  rw [← hsplit]
  have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
  exact mul_le_mul hPq_bound hQq_bound
    (Finset.prod_nonneg fun r hr => (hspec r (Finset.mem_filter.mp hr).1).2.2.2.2.1)
    (div_nonneg (by linarith) (by linarith))

private theorem path_leaf_decomp {a c : ℕ} {S : Finset ℕ}
    (ha_odd : Odd a) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    ∃ (g : ℕ → ℕ) (β : ℕ → ℚ) (Lc : Finset ℕ),
      Lc ⊆ S ∧
      β 5 = 4 / 3 ∧
      (∀ p ∈ S, 0 < β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) ∧
      (∀ r ∈ Lc, (g r).Prime ∧ g r ≠ 2 ∧ g r ∣ c ∧ g r ∣ r + 1 ∧
        (∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ r + 1 → g r ≤ d)) ∧
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤
        (((if 3 ∣ c then (1 : ℚ) else 4 / 3) * (if 7 ∣ c then 1 else 64 / 51) *
          (if 31 ∣ c then 1 else 256 / 243) * (if 127 ∣ c then 1 else 127 / 126)) *
          (2048 / 2047)) * ∏ r ∈ Lc, β r := by
  obtain ⟨g, hg⟩ := exists_minOddFac
  obtain ⟨β, b3, b5, b7, b31, b127, hB, hstep⟩ := unified_beta_exists ha_odd hS hbal
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hβpos : ∀ p ∈ S, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ S, g p ∈ S → g p ≠ 1 := fun p _ h h1' => by
    have := (hS _ h).1; rw [h1'] at this; exact Nat.not_prime_one this
  have hpath := path_bound g β S.card S rfl hpos
    (fun p hp hgS => by
      have hc' := (hg p).2.2.1 (hg1 p hp hgS)
      have h2 := two_mul_le hc'.1 hc'.2 (hS p hp).1 (hS p hp).2.1 (hg p).1
      have := hc'.1.two_le; omega)
    (fun p hp p' hp' hgS heq => by
      have hc' := (hg p).2.2.1 (hg1 p hp hgS)
      exact child_inj_multi hS hbal hp hp' hc'.1 hc'.2 (hS _ hgS).2.2 (hg p).1 (heq ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp hgS => hstep p hp (g p) hgS (hg p).1 (hg p).2.2.2)
  set L := S.filter (fun r => g r ∉ S)
  have hLP : ∀ r ∈ L, r ∈ S := fun r hr => (Finset.mem_filter.mp hr).1
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not L (fun r => g r = 1) β
  set LM := L.filter (fun r => g r = 1)
  set Lc := L.filter (fun r => ¬ g r = 1)
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not LM (fun r => r < 8191) β
  have h1β : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 := by
    rw [b3, b7, b31, b127]; refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> norm_num
  have hLM_small : ∏ r ∈ LM.filter (fun r => r < 8191), β r ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : LM.filter (fun r => r < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro r hr
      obtain ⟨hrLM, hlt⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrL, hg1r⟩ := Finset.mem_filter.mp hrLM
      obtain ⟨k, hk⟩ := (hg r).2.1 hg1r
      have := mersenne_small (hS r (hLP r hrL)).1 hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hβpos i (hLP i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)).le)
      (fun i hi _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact h1β.1
        · exact h1β.2.1
        · exact h1β.2.2.1
        · exact h1β.2.2.2)
    have eprod : ∏ r ∈ ({3, 7, 31, 127} : Finset ℕ), β r = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]; ring
    rwa [eprod] at h
  have hLM_tail : ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r ≤ 2048 / 2047 := by
    have hmemT : ∀ r ∈ LM.filter (fun r => ¬ r < 8191), r ∈ LM ∧ 8191 ≤ r := fun r hr => by
      obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp hr; exact ⟨h1', by omega⟩
    have hle : ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r ≤
        ∏ r ∈ LM.filter (fun r => ¬ r < 8191), (((r : ℚ) + 1) / ((r : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun r hr => (hβpos r (hLP r (Finset.mem_filter.mp (hmemT r hr).1).1)).le)
        (fun r hr => (hB r (hLP r (Finset.mem_filter.mp (hmemT r hr).1).1)).2)
    have htb := tail_bound _ _ 8191 rfl (by norm_num) (fun r hr => (hmemT r hr).2)
      (fun r hr r' hr' hlt => by
        obtain ⟨k, hk⟩ := (hg r).2.1 (Finset.mem_filter.mp (hmemT r hr).1).2
        obtain ⟨k', hk'⟩ := (hg r').2.1 (Finset.mem_filter.mp (hmemT r' hr').1).2
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this; omega)
    exact hle.trans (htb.trans (by norm_num))
  have hLM_prod : ∏ r ∈ LM, β r ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    rw [← hsplit2]
    refine mul_le_mul hLM_small hLM_tail
      (Finset.prod_nonneg fun r hr => (hβpos r (hLP r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)).le)
      (by
        have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1β.1]
        have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1β.2.1]
        have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1β.2.2.1]
        have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1β.2.2.2]
        positivity)
  have hLc_sub : Lc ⊆ S := fun r hr => hLP r (Finset.mem_filter.mp hr).1
  have hLc_spec : ∀ r ∈ Lc, (g r).Prime ∧ g r ≠ 2 ∧ g r ∣ c ∧ g r ∣ r + 1 ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ r + 1 → g r ≤ d) := by
    intro r hr
    obtain ⟨hrL, hgne1⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrS, hgnS⟩ := Finset.mem_filter.mp hrL
    have hc' := (hg r).2.2.1 hgne1
    have hgc : g r ∣ c := by
      by_contra hndvd
      exact hgnS (child_mem_S_multi hS hbal hrS hc'.1 hc'.2 hndvd (hg r).1)
    exact ⟨hc'.1, hc'.2, hgc, (hg r).1, (hg r).2.2.2⟩
  have hβ_eq : β 3 * β 7 * β 31 * β 127 =
      (if 3 ∣ c then (1 : ℚ) else 4 / 3) * (if 7 ∣ c then 1 else 64 / 51) *
        (if 31 ∣ c then 1 else 256 / 243) * (if 127 ∣ c then 1 else 127 / 126) := by
    rw [b3, b7, b31, b127]
  have hL_prod : ∏ r ∈ L, β r ≤
      (((if 3 ∣ c then (1 : ℚ) else 4 / 3) * (if 7 ∣ c then 1 else 64 / 51) *
        (if 31 ∣ c then 1 else 256 / 243) * (if 127 ∣ c then 1 else 127 / 126)) *
        (2048 / 2047)) * ∏ r ∈ Lc, β r := by
    rw [← hsplit1, ← hβ_eq]
    exact mul_le_mul_of_nonneg_right hLM_prod
      (Finset.prod_nonneg fun r hr => (hβpos r (hLc_sub hr)).le)
  exact ⟨g, β, Lc, hLc_sub, b5, fun p hp => ⟨hβpos p hp, (hB p hp).2⟩, hLc_spec, hpath.trans hL_prod⟩

private theorem graham_core_not3 {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (h3c : ¬ 3 ∣ c) (ha20 : 20 ≤ a) (ha_odd : Odd a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hmod3 : ∀ p ∈ S, p % 3 ≠ 2)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) *
      ((4 / 3) * (if 7 ∣ c then 1 else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
        (if 127 ∣ c then 1 else 127 / 126) * (2048 / 2047)) := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  obtain ⟨g, β, Lc, hLc_sub, _, hβB, hLc_spec, hS_le⟩ := path_leaf_decomp ha_odd hS hbal
  have hLc_dvd : ∏ r ∈ Lc, g r ∣ c := by
    have h := core_leaf_prod_dvd_c (m := 1) hLc_sub hS hbal (one_dvd _)
      (Nat.coprime_one_left _) (Nat.coprime_one_left _)
      (fun r hr => ⟨(hLc_spec r hr).1, (hLc_spec r hr).2.1, (hLc_spec r hr).2.2.1, (hLc_spec r hr).2.2.2.1⟩)
    simpa only [one_mul] using h
  have hLc_fiber : ∏ r ∈ Lc, β r = ∏ q ∈ c.primeFactors, ∏ r ∈ Lc.filter (fun r => g r = q), β r := by
    symm
    exact Finset.prod_fiberwise_of_maps_to
      (fun r hr => Nat.mem_primeFactors.mpr ⟨(hLc_spec r hr).1, (hLc_spec r hr).2.2.1, hc0⟩) β
  have hLc_prod : ∏ r ∈ Lc, β r ≤ ∏ q ∈ c.primeFactors,
      (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) := by
    rw [hLc_fiber]
    refine Finset.prod_le_prod (fun q _ => Finset.prod_nonneg fun r hr => (hβB r (hLc_sub (Finset.mem_filter.mp hr).1)).1.le) ?_
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h => by
      have : 2 ∣ c := h ▸ Nat.dvd_of_mem_primeFactors hq
      obtain ⟨k, hk⟩ := hc_odd; omega
    have hq3 : q ≠ 3 := fun h => h3c (h ▸ Nat.dvd_of_mem_primeFactors hq)
    have hq5 : 5 ≤ q := by
      have := hqp.two_le
      by_contra hlt; interval_cases q <;> first | exact hq2 rfl | exact hq3 rfl | norm_num at hqp
    have hcard := fiber_card_le_fac hc0 hqp hLc_dvd
    refine fiber_quad_bound_q hqp hq5 hcard ?_ (fun r hr => hmod3 r (hLc_sub (Finset.mem_filter.mp hr).1))
    intro r hr
    obtain ⟨hrLc, hgr⟩ := Finset.mem_filter.mp hr
    have hrS := hLc_sub hrLc
    exact ⟨(hS r hrS).1, (hS r hrS).2.1, hgr ▸ (hLc_spec r hrLc).2.2.2.1,
      fun r' hr' hr'2 hr'd => hgr ▸ (hLc_spec r hrLc).2.2.2.2 r' hr' hr'2 hr'd,
      (hβB r hrS).1.le, (hβB r hrS).2⟩
  rw [if_neg h3c] at hS_le
  have hBpos : (0 : ℚ) ≤ ((4 / 3) * (if 7 ∣ c then 1 else 64 / 51) *
      (if 31 ∣ c then 1 else 256 / 243) * (if 127 ∣ c then 1 else 127 / 126)) * (2048 / 2047) := by
    split_ifs <;> norm_num
  have hS_bound : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤
      (((4 / 3) * (if 7 ∣ c then 1 else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
        (if 127 ∣ c then 1 else 127 / 126)) * (2048 / 2047)) *
        ∏ q ∈ c.primeFactors,
          (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
            (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) :=
    hS_le.trans (mul_le_mul_of_nonneg_left hLc_prod hBpos)
  have hEqQ := multi_balance_rat hc0 hpos hbal
  have hT2 : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 20 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha20
    linarith [one_div_le_one_div_of_le (by positivity) h2]
  have hcomb : (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
      (∏ q ∈ c.primeFactors,
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
          (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) =
      ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => by ring
  have hstep1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
      ((((4 / 3) * (if 7 ∣ c then 1 else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
        (if 127 ∣ c then 1 else 127 / 126)) * (2048 / 2047)) *
        ∏ q ∈ c.primeFactors,
          (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
            (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) := by
    calc (2 : ℚ)
        = ((1 + 1 / (2 : ℚ) ^ a) *
            ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
            ∏ p ∈ S, (1 + 1 / (p : ℚ)) := hEqQ.symm
      _ ≤ ((1 + 1 / (2 : ℚ) ^ 20) *
            ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
            ((((4 / 3) * (if 7 ∣ c then 1 else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
              (if 127 ∣ c then 1 else 127 / 126)) * (2048 / 2047)) *
              ∏ q ∈ c.primeFactors,
                (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
                  (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hT2 (Finset.prod_nonneg fun _ _ => by positivity))
            hS_bound
            (Finset.prod_nonneg fun _ _ => by positivity)
            (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
  have hrearr : (1 + 1 / (2 : ℚ) ^ 20) *
      (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
      ((((4 / 3) * (if 7 ∣ c then 1 else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
        (if 127 ∣ c then 1 else 127 / 126)) * (2048 / 2047)) *
        ∏ q ∈ c.primeFactors,
          (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
            (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) =
      (1 + 1 / (2 : ℚ) ^ 20) *
        (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
          (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
          (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) *
        ((4 / 3) * (if 7 ∣ c then 1 else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
          (if 127 ∣ c then 1 else 127 / 126) * (2048 / 2047)) := by
    rw [← hcomb]; ring
  linarith

private theorem quad_weight_lt_of_ge7 {c : ℕ}
    (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbig7 : ∀ q ∈ c.primeFactors, 7 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q) :
    (1 + 1 / (2 : ℚ) ^ 20) *
      (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) *
      ((4 / 3) * (if 7 ∣ c then 1 else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
        (if 127 ∣ c then 1 else 127 / 126) * (2048 / 2047)) < 2 := by
  let Ω := ∑ p ∈ c.primeFactors, c.factorization p
  let ω := c.primeFactors.card
  have h2ω_le : 2 * ω ≤ Ω := by
    calc 2 * ω = ∑ _p ∈ c.primeFactors, 2 := by simp [ω, mul_comm]
      _ ≤ ∑ p ∈ c.primeFactors, c.factorization p := Finset.sum_le_sum hc_pow
  have hΩ4 : 4 ≤ Ω := by omega
  have hω2 : 2 ≤ ω := hc_card
  -- 1. Core ratio bound <= 196 / 195
  have h1 : ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) ≤ 196 / 195 := by
    let N := 196 * Ω
    have hN_ge : 784 ≤ N := by omega
    have hN' : (784 : ℚ) ≤ N := by exact_mod_cast hN_ge
    have hbase : (1 : ℚ) ≤ (N : ℚ) / ((N : ℚ) - 1) := by rw [one_le_div (by linarith)]; linarith
    have heach : ∀ q ∈ c.primeFactors, 1 + 1 / ((q : ℚ) ^ c.factorization q) ≤ (N : ℚ) / ((N : ℚ) - 1) := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqge : 7 * Ω ≤ q := hbig7 q hq
      have hN_le : N ≤ q ^ c.factorization q := by
        have h1' : N ≤ (7 * Ω) ^ 2 := by
          have : 4 * Ω ≤ Ω ^ 2 := by nlinarith
          dsimp only [N]; nlinarith
        calc N ≤ (7 * Ω) ^ 2 := h1'
          _ ≤ q ^ 2 := Nat.pow_le_pow_left hqge 2
          _ ≤ q ^ c.factorization q := Nat.pow_le_pow_right hqp.pos (hc_pow q hq)
      have hN_le' : (N : ℚ) ≤ (q : ℚ) ^ c.factorization q := by exact_mod_cast hN_le
      have ha : 1 + 1 / ((q : ℚ) ^ c.factorization q) ≤ 1 + 1 / (N : ℚ) := by
        linarith [one_div_le_one_div_of_le (by linarith : (0 : ℚ) < N) hN_le']
      have hb : 1 + 1 / (N : ℚ) ≤ (N : ℚ) / ((N : ℚ) - 1) := by
        have e1 : 1 + 1 / (N : ℚ) = ((N : ℚ) + 1) / (N : ℚ) := by field_simp
        rw [e1, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      exact ha.trans hb
    have ha := Finset.prod_le_prod (fun _ _ => by positivity) heach
    rw [Finset.prod_const] at ha
    have hb : ((N : ℚ) / ((N : ℚ) - 1)) ^ ω ≤ ((N : ℚ) / ((N : ℚ) - 1)) ^ Ω :=
      pow_le_pow_right₀ hbase (by omega)
    have hc' : ((N : ℚ) / ((N : ℚ) - 1)) ^ Ω ≤ (N : ℚ) / ((N : ℚ) - Ω) :=
      bernoulli_inv_pow (by omega) (by omega)
    have hd : (N : ℚ) / ((N : ℚ) - Ω) = 196 / 195 := by
      have hNc : (N : ℚ) = 196 * (Ω : ℚ) := by dsimp only [N]; push_cast; rfl
      have hΩ' : (4 : ℚ) ≤ Ω := by exact_mod_cast hΩ4
      rw [hNc, div_eq_div_iff (by linarith) (by norm_num)]; ring
    exact ha.trans (hb.trans (hc'.trans (le_of_eq hd)))
  -- 2. Power-of-2 core-leaf factor <= 10 / 9
  have h2 : ∏ q ∈ c.primeFactors,
      (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) ≤ 10 / 9 := by
    let M := 10 * ω
    have hM' : (20 : ℚ) ≤ M := by exact_mod_cast (show 20 ≤ M by omega)
    have heach : ∀ q ∈ c.primeFactors,
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) ≤
          (M : ℚ) / ((M : ℚ) - 1) := by
      intro q hq
      have hqge : 7 * Ω ≤ q := hbig7 q hq
      have h4M : 4 * M ≤ 3 * q := by omega
      have hq' : (28 : ℚ) ≤ q := by exact_mod_cast (show 28 ≤ q by omega)
      have h4M' : 4 * (M : ℚ) ≤ 3 * (q : ℚ) := by exact_mod_cast h4M
      have hle4 : 3 * (q : ℚ) / (3 * (q : ℚ) - 4) ≤ (M : ℚ) / ((M : ℚ) - 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      have hle2 : 3 * (q : ℚ) / (3 * (q : ℚ) - 2) ≤ 3 * (q : ℚ) / (3 * (q : ℚ) - 4) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      split_ifs
      · exact hle4
      · exact hle2.trans hle4
    have ha : ∏ q ∈ c.primeFactors,
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) ≤
        ∏ _q ∈ c.primeFactors, ((M : ℚ) / ((M : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => by
        have hq' : (28 : ℚ) ≤ q := by exact_mod_cast (show 28 ≤ q by have := hbig7 q hq; omega)
        split_ifs <;> exact div_nonneg (by linarith) (by linarith)) heach
    rw [Finset.prod_const] at ha
    have hb : ((M : ℚ) / ((M : ℚ) - 1)) ^ ω ≤ (M : ℚ) / ((M : ℚ) - ω) :=
      bernoulli_inv_pow (by omega) (by omega)
    have hc' : (M : ℚ) / ((M : ℚ) - ω) = 10 / 9 := by
      have hMc : (M : ℚ) = 10 * (ω : ℚ) := by dsimp only [M]; push_cast; rfl
      have hω' : (2 : ℚ) ≤ ω := by exact_mod_cast hω2
      rw [hMc, div_eq_div_iff (by linarith) (by norm_num)]; ring
    exact ha.trans (hb.trans (le_of_eq hc'))
  -- 3. Quadratic core-leaf factor <= 196 / 195
  have h3 : ∏ q ∈ c.primeFactors, (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) ≤ 196 / 195 := by
    let N := 196 * Ω
    have hN' : (784 : ℚ) ≤ N := by exact_mod_cast (show 784 ≤ N by omega)
    have heach : ∀ q ∈ c.primeFactors,
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) ≤
          (((N : ℚ) / ((N : ℚ) - 1)) ^ c.factorization q) := by
      intro q hq
      have hqge : 7 * Ω ≤ q := hbig7 q hq
      have hNle : N ≤ q ^ 2 := by
        have : 4 * Ω ≤ Ω ^ 2 := by nlinarith
        dsimp only [N]; nlinarith
      have hNle' : (N : ℚ) ≤ (q : ℚ) ^ 2 := by exact_mod_cast hNle
      have hq' : (28 : ℚ) ≤ q := by exact_mod_cast (show 28 ≤ q by omega)
      have hbase : (q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1) ≤ (N : ℚ) / ((N : ℚ) - 1) := by
        rw [div_le_div_iff₀ (by nlinarith) (by linarith)]; nlinarith
      exact pow_le_pow_left₀ (div_nonneg (by nlinarith) (by nlinarith)) hbase _
    have ha : ∏ q ∈ c.primeFactors, (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) ≤
        ∏ q ∈ c.primeFactors, (((N : ℚ) / ((N : ℚ) - 1)) ^ c.factorization q) :=
      Finset.prod_le_prod (fun q hq => by
        have hq' : (28 : ℚ) ≤ q := by exact_mod_cast (show 28 ≤ q by have := hbig7 q hq; omega)
        exact pow_nonneg (div_nonneg (by nlinarith) (by nlinarith)) _) heach
    rw [Finset.prod_pow_eq_pow_sum] at ha
    have hb : ((N : ℚ) / ((N : ℚ) - 1)) ^ Ω ≤ (N : ℚ) / ((N : ℚ) - Ω) :=
      bernoulli_inv_pow (by omega) (by omega)
    have hc' : (N : ℚ) / ((N : ℚ) - Ω) = 196 / 195 := by
      have hNc : (N : ℚ) = 196 * (Ω : ℚ) := by dsimp only [N]; push_cast; rfl
      have hΩ' : (4 : ℚ) ≤ Ω := by exact_mod_cast hΩ4
      rw [hNc, div_eq_div_iff (by linarith) (by norm_num)]; ring
    exact ha.trans (hb.trans (le_of_eq hc'))
  have hprod_eq : (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) =
      (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
      (∏ q ∈ c.primeFactors, (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2))) *
      (∏ q ∈ c.primeFactors, (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hWle : (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) ≤ (196 / 195) * (10 / 9) * (196 / 195) := by
    rw [hprod_eq]
    have hp1 : 0 ≤ ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hp2 : 0 ≤ ∏ q ∈ c.primeFactors,
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) :=
      Finset.prod_nonneg fun q hq => by
        have hq' : (28 : ℚ) ≤ q := by exact_mod_cast (show 28 ≤ q by have := hbig7 q hq; omega)
        split_ifs <;> exact div_nonneg (by linarith) (by linarith)
    have hp3 : 0 ≤ ∏ q ∈ c.primeFactors, (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) :=
      Finset.prod_nonneg fun q hq => by
        have hq' : (28 : ℚ) ≤ q := by exact_mod_cast (show 28 ≤ q by have := hbig7 q hq; omega)
        exact pow_nonneg (div_nonneg (by nlinarith) (by nlinarith)) _
    exact mul_le_mul (mul_le_mul h1 h2 hp2 (by norm_num)) h3 hp3 (by norm_num)
  have hBM : (4 / 3 : ℚ) * (if 7 ∣ c then 1 else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
      (if 127 ∣ c then 1 else 127 / 126) * (2048 / 2047) ≤
      (4 / 3) * (64 / 51) * (256 / 243) * (127 / 126) * (2048 / 2047) := by
    have h7 : (if 7 ∣ c then (1 : ℚ) else 64 / 51) ≤ 64 / 51 := by split_ifs <;> norm_num
    have h31 : (if 31 ∣ c then (1 : ℚ) else 256 / 243) ≤ 256 / 243 := by split_ifs <;> norm_num
    have h127 : (if 127 ∣ c then (1 : ℚ) else 127 / 126) ≤ 127 / 126 := by split_ifs <;> norm_num
    have p7 : (0 : ℚ) ≤ if 7 ∣ c then 1 else 64 / 51 := by split_ifs <;> norm_num
    have p31 : (0 : ℚ) ≤ if 31 ∣ c then 1 else 256 / 243 := by split_ifs <;> norm_num
    have p127 : (0 : ℚ) ≤ if 127 ∣ c then 1 else 127 / 126 := by split_ifs <;> norm_num
    have s1 := mul_le_mul_of_nonneg_left h7 (by norm_num : (0 : ℚ) ≤ 4 / 3)
    have s2 := mul_le_mul s1 h31 p31 (by norm_num)
    have s3 := mul_le_mul s2 h127 p127 (by norm_num)
    exact mul_le_mul_of_nonneg_right s3 (by norm_num)
  have hWpos : 0 ≤ ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) :=
    Finset.prod_nonneg fun q hq => by
      have hq' : (28 : ℚ) ≤ q := by exact_mod_cast (show 28 ≤ q by have := hbig7 q hq; omega)
      have ha : (0 : ℚ) ≤ 1 + 1 / ((q : ℚ) ^ c.factorization q) := by positivity
      have hb : (0 : ℚ) ≤ if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2) := by
        split_ifs <;> exact div_nonneg (by linarith) (by linarith)
      have hc' : (0 : ℚ) ≤ ((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q :=
        pow_nonneg (div_nonneg (by nlinarith) (by nlinarith)) _
      exact mul_nonneg (mul_nonneg ha hb) hc'
  have hBMpos : (0 : ℚ) ≤ (4 / 3) * (if 7 ∣ c then 1 else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
      (if 127 ∣ c then 1 else 127 / 126) * (2048 / 2047) := by
    have p7 : (0 : ℚ) ≤ if 7 ∣ c then 1 else 64 / 51 := by split_ifs <;> norm_num
    have p31 : (0 : ℚ) ≤ if 31 ∣ c then 1 else 256 / 243 := by split_ifs <;> norm_num
    have p127 : (0 : ℚ) ≤ if 127 ∣ c then 1 else 127 / 126 := by split_ifs <;> norm_num
    positivity
  calc (1 + 1 / (2 : ℚ) ^ 20) *
        (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
          (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
          (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) *
        ((4 / 3) * (if 7 ∣ c then 1 else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
          (if 127 ∣ c then 1 else 127 / 126) * (2048 / 2047))
      ≤ (1 + 1 / (2 : ℚ) ^ 20) * ((196 / 195) * (10 / 9) * (196 / 195)) *
        ((4 / 3) * (64 / 51) * (256 / 243) * (127 / 126) * (2048 / 2047)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hWle (by positivity)) hBM hBMpos (by positivity)
    _ < 2 := by norm_num

private theorem graham_core_3dvd {a c v : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (h3c : 3 ∣ c) (ha20 : 20 ≤ a) (ha_odd : Odd a)
    (hv_dvd : 3 ^ v ∣ a) (hv_hi : c.factorization 3 ≤ v + 2)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      ((if c.factorization 3 ≤ v + 1 then (1 : ℚ) else 4 / 3) *
        ((1 + 1 / ((3 : ℚ) ^ c.factorization 3)) *
          ∏ q ∈ c.primeFactors.erase 3, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
            ((q : ℚ) / ((q : ℚ) - 2)) * (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q))) *
      ((if 7 ∣ c then (1 : ℚ) else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
        (if 127 ∣ c then 1 else 127 / 126) * (2048 / 2047)) := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  obtain ⟨g, β, Lc, hLc_sub, b5, hβB, hLc_spec, hS_le⟩ := path_leaf_decomp ha_odd hS hbal
  have h3seed : 3 ^ (v + 1) ∣ 2 ^ a + 1 := three_pow_dvd_two_pow_add_one v a ha_odd hv_dvd
  have hcop2 : Nat.Coprime (3 ^ (v + 1)) (2 ^ (a + 1)) :=
    ((Nat.coprime_primes (by norm_num) Nat.prime_two).mpr (by norm_num)).pow _ _
  have hcopS : Nat.Coprime (3 ^ (v + 1)) (∏ p ∈ S, p) :=
    Nat.Coprime.pow_left _ (Nat.coprime_prod_right_iff.mpr fun p hp =>
      (Nat.coprime_primes (by norm_num) (hS p hp).1).mpr fun heq => (hS p hp).2.2 (heq ▸ h3c))
  have h3Lc_dvd : 3 ^ (v + 1) * ∏ r ∈ Lc, g r ∣ c :=
    core_leaf_prod_dvd_c hLc_sub hS hbal h3seed hcop2 hcopS
      (fun r hr => ⟨(hLc_spec r hr).1, (hLc_spec r hr).2.1, (hLc_spec r hr).2.2.1, (hLc_spec r hr).2.2.2.1⟩)
  have hLc_dvd : ∏ r ∈ Lc, g r ∣ c := (dvd_mul_left _ _).trans h3Lc_dvd
  have h3_card : v + 1 + (Lc.filter (fun r => g r = 3)).card ≤ c.factorization 3 := by
    have hsub : Lc.filter (fun r => g r = 3) ⊆ Lc := Finset.filter_subset _ _
    have h3pow : 3 ^ (Lc.filter (fun r => g r = 3)).card ∣ ∏ r ∈ Lc, g r := by
      have h1 : ∏ r ∈ Lc.filter (fun r => g r = 3), g r = 3 ^ (Lc.filter (fun r => g r = 3)).card := by
        rw [Finset.prod_congr rfl (fun r hr => (Finset.mem_filter.mp hr).2), Finset.prod_const]
      rw [← h1]
      exact Finset.prod_dvd_prod_of_subset _ _ g hsub
    have htot : 3 ^ (v + 1 + (Lc.filter (fun r => g r = 3)).card) ∣ c := by
      rw [pow_add]
      exact (mul_dvd_mul_left _ h3pow).trans h3Lc_dvd
    exact ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization hc0).mp htot
  have h3_mem : 3 ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h3c, hc0⟩
  have hLc_fiber : ∏ r ∈ Lc, β r =
      (∏ r ∈ Lc.filter (fun r => g r = 3), β r) *
        ∏ q ∈ c.primeFactors.erase 3, ∏ r ∈ Lc.filter (fun r => g r = q), β r := by
    have h1 : ∏ r ∈ Lc, β r = ∏ q ∈ c.primeFactors, ∏ r ∈ Lc.filter (fun r => g r = q), β r := by
      symm
      exact Finset.prod_fiberwise_of_maps_to
        (fun r hr => Nat.mem_primeFactors.mpr ⟨(hLc_spec r hr).1, (hLc_spec r hr).2.2.1, hc0⟩) β
    rw [h1]
    exact (Finset.mul_prod_erase _ _ h3_mem).symm
  have h3_leaf : ∏ r ∈ Lc.filter (fun r => g r = 3), β r ≤
      if c.factorization 3 ≤ v + 1 then (1 : ℚ) else 4 / 3 := by
    by_cases h0 : c.factorization 3 ≤ v + 1
    · rw [if_pos h0]
      have hempty : Lc.filter (fun r => g r = 3) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      rw [hempty, Finset.prod_empty]
    · rw [if_neg h0]
      have hle1 : (Lc.filter (fun r => g r = 3)).card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hc0' | hc1'
      · rw [Finset.card_eq_zero.mp hc0', Finset.prod_empty]; norm_num
      · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hc1'
        have hr_mem : r ∈ Lc.filter (fun r => g r = 3) := by rw [hr]; simp
        obtain ⟨hrLc, hgr3⟩ := Finset.mem_filter.mp hr_mem
        have hrS := hLc_sub hrLc
        rw [hr, Finset.prod_singleton]
        by_cases hr5 : r = 5
        · subst hr5; exact le_of_eq b5
        · have h3r : 3 ∣ r + 1 := hgr3 ▸ (hLc_spec r hrLc).2.2.2.1
          have h2r := two_dvd_succ_of_prime_ne_two (hS r hrS).1 (hS r hrS).2.1
          have hr11 : 11 ≤ r := by
            have h6 : 6 ∣ r + 1 := by omega
            have := (hS r hrS).1.two_le
            omega
          exact ((hβB r hrS).2.trans (B_anti (x := 11) (by norm_num) hr11)).trans (by norm_num)
  have hno3_prod : ∏ q ∈ c.primeFactors.erase 3, ∏ r ∈ Lc.filter (fun r => g r = q), β r ≤
      ∏ q ∈ c.primeFactors.erase 3,
        ((q : ℚ) / ((q : ℚ) - 2)) * (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) := by
    refine Finset.prod_le_prod (fun q _ => Finset.prod_nonneg fun r hr => (hβB r (hLc_sub (Finset.mem_filter.mp hr).1)).1.le) ?_
    intro q hq
    obtain ⟨hq3, hqc⟩ := Finset.mem_erase.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqc
    have hq2 : q ≠ 2 := fun h => by
      have : 2 ∣ c := h ▸ Nat.dvd_of_mem_primeFactors hqc
      obtain ⟨k, hk⟩ := hc_odd; omega
    have hq5 : 5 ≤ q := by
      have := hqp.two_le
      by_contra hlt; interval_cases q <;> first | exact hq2 rfl | exact hq3 rfl | norm_num at hqp
    have hcard := fiber_card_le_fac hc0 hqp hLc_dvd
    refine fiber_dbl_bound_q hqp hq5 hcard ?_
    intro r hr
    obtain ⟨hrLc, hgr⟩ := Finset.mem_filter.mp hr
    have hrS := hLc_sub hrLc
    exact ⟨(hS r hrS).1, (hS r hrS).2.1, hgr ▸ (hLc_spec r hrLc).2.2.2.1,
      fun r' hr' hr'2 hr'd => hgr ▸ (hLc_spec r hrLc).2.2.2.2 r' hr' hr'2 hr'd,
      (hβB r hrS).1.le, (hβB r hrS).2⟩
  have hLc_prod : ∏ r ∈ Lc, β r ≤
      (if c.factorization 3 ≤ v + 1 then (1 : ℚ) else 4 / 3) *
        ∏ q ∈ c.primeFactors.erase 3,
          ((q : ℚ) / ((q : ℚ) - 2)) * (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) := by
    rw [hLc_fiber]
    refine mul_le_mul h3_leaf hno3_prod
      (Finset.prod_nonneg fun q _ => Finset.prod_nonneg fun r hr => (hβB r (hLc_sub (Finset.mem_filter.mp hr).1)).1.le)
      (by split_ifs <;> norm_num)
  rw [if_pos h3c, one_mul] at hS_le
  have hBpos : (0 : ℚ) ≤ ((if 7 ∣ c then (1 : ℚ) else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
      (if 127 ∣ c then 1 else 127 / 126)) * (2048 / 2047) := by
    split_ifs <;> norm_num
  have hS_bound : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤
      (((if 7 ∣ c then (1 : ℚ) else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
        (if 127 ∣ c then 1 else 127 / 126)) * (2048 / 2047)) *
        ((if c.factorization 3 ≤ v + 1 then (1 : ℚ) else 4 / 3) *
          ∏ q ∈ c.primeFactors.erase 3,
            ((q : ℚ) / ((q : ℚ) - 2)) * (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) :=
    hS_le.trans (mul_le_mul_of_nonneg_left hLc_prod hBpos)
  have hEqQ := multi_balance_rat hc0 hpos hbal
  have hT2 : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 20 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha20
    linarith [one_div_le_one_div_of_le (by positivity) h2]
  have hsig_split : ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) =
      (1 + 1 / ((3 : ℚ) ^ c.factorization 3)) *
        ∏ q ∈ c.primeFactors.erase 3, (1 + 1 / ((q : ℚ) ^ c.factorization q)) :=
    (Finset.mul_prod_erase _ _ h3_mem).symm
  have hcomb : (∏ q ∈ c.primeFactors.erase 3, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
      (∏ q ∈ c.primeFactors.erase 3,
        ((q : ℚ) / ((q : ℚ) - 2)) * (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) =
      ∏ q ∈ c.primeFactors.erase 3, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        ((q : ℚ) / ((q : ℚ) - 2)) * (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => by ring
  have hstep1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
      ((((if 7 ∣ c then (1 : ℚ) else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
        (if 127 ∣ c then 1 else 127 / 126)) * (2048 / 2047)) *
        ((if c.factorization 3 ≤ v + 1 then (1 : ℚ) else 4 / 3) *
          ∏ q ∈ c.primeFactors.erase 3,
            ((q : ℚ) / ((q : ℚ) - 2)) * (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q))) := by
    calc (2 : ℚ)
        = ((1 + 1 / (2 : ℚ) ^ a) *
            ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
            ∏ p ∈ S, (1 + 1 / (p : ℚ)) := hEqQ.symm
      _ ≤ ((1 + 1 / (2 : ℚ) ^ 20) *
            ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
            ((((if 7 ∣ c then (1 : ℚ) else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
              (if 127 ∣ c then 1 else 127 / 126)) * (2048 / 2047)) *
              ((if c.factorization 3 ≤ v + 1 then (1 : ℚ) else 4 / 3) *
                ∏ q ∈ c.primeFactors.erase 3,
                  ((q : ℚ) / ((q : ℚ) - 2)) * (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hT2 (Finset.prod_nonneg fun _ _ => by positivity))
            hS_bound
            (Finset.prod_nonneg fun _ _ => by positivity)
            (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
  have hrearr : (1 + 1 / (2 : ℚ) ^ 20) *
      (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
      ((((if 7 ∣ c then (1 : ℚ) else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
        (if 127 ∣ c then 1 else 127 / 126)) * (2048 / 2047)) *
        ((if c.factorization 3 ≤ v + 1 then (1 : ℚ) else 4 / 3) *
          ∏ q ∈ c.primeFactors.erase 3,
            ((q : ℚ) / ((q : ℚ) - 2)) * (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q))) =
      (1 + 1 / (2 : ℚ) ^ 20) *
        ((if c.factorization 3 ≤ v + 1 then (1 : ℚ) else 4 / 3) *
          ((1 + 1 / ((3 : ℚ) ^ c.factorization 3)) *
            ∏ q ∈ c.primeFactors.erase 3, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
              ((q : ℚ) / ((q : ℚ) - 2)) * (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q))) *
        ((if 7 ∣ c then (1 : ℚ) else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
          (if 127 ∣ c then 1 else 127 / 126) * (2048 / 2047)) := by
    rw [hsig_split, ← hcomb]; ring
  linarith

end CoreLeafCollapse

/-- Hypothesis 1: Odd-exponent finiteness for `not (3 | c)` heavy-weight cores, strictly sharpened
from `q < 29 * Omega(c)` down to `q < 7 * Omega(c)` and exact quadratic core-leaf weight `>= 2`
(eliminating all low-weight cores of arbitrary `Omega(c)` directly into `Finset.range 20`). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → ¬ 3 ∣ c →
    (∃ q ∈ c.primeFactors, q < 7 * ∑ p ∈ c.primeFactors, c.factorization p) →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) *
      ((4 / 3) * (if 7 ∣ c then 1 else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
        (if 127 ∣ c then 1 else 127 / 126) * (2048 / 2047)) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    {a : ℕ | 20 ≤ a ∧ Odd a ∧ ¬ 3 ∣ a ∧ (∃ q ∈ c.primeFactors, q ∣ 2 ^ a + 1) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧ 3 ∈ S ∧ (∀ p ∈ S, p % 3 ≠ 2) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → r ∣ σ → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) ∧
        σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
        (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p}.Finite

/-- Hypothesis 2: Odd-exponent finiteness for `3 | c` cores, sharpened by 3-adic LTE
(`not (3 ^ c.factorization 3 | a)`) and `3`-leaf budget elimination for `3 ^ (e_3 - 1) | a`
(zero `3`-leaves) and `3 ^ (e_3 - 2) | a` (at most one `3`-leaf, closing all low-weight `3^2 || c`
cores directly into `Finset.range 20`). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 3 ∣ c →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    let W := (1 + 1 / ((3 : ℚ) ^ c.factorization 3)) *
      ∏ q ∈ c.primeFactors.erase 3, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        ((q : ℚ) / ((q : ℚ) - 2)) * (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)
    let B := (if 7 ∣ c then (1 : ℚ) else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
      (if 127 ∣ c then 1 else 127 / 126) * (2048 / 2047)
    (c.factorization 3 = 2 → (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) * (4 / 3 * W) * B) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    {a : ℕ | 20 ≤ a ∧ Odd a ∧ ¬ 3 ^ c.factorization 3 ∣ a ∧
      (3 ^ (c.factorization 3 - 1) ∣ a → (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) * W * B) ∧
      (3 ^ (c.factorization 3 - 2) ∣ a → (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) * (4 / 3 * W) * B) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → r ∣ σ → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) ∧
        σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
        (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R2.H1 := by
  intro h1 h2 c hc_odd hc_pow hc_card _
  dsimp only
  intro hnosq
  by_cases h3c : 3 ∣ c
  · by_cases hheavy3 : c.factorization 3 = 2 →
        (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
          (4 / 3 * ((1 + 1 / ((3 : ℚ) ^ c.factorization 3)) *
            ∏ q ∈ c.primeFactors.erase 3, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
              ((q : ℚ) / ((q : ℚ) - 2)) * (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q))) *
          ((if 7 ∣ c then (1 : ℚ) else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
            (if 127 ∣ c then 1 else 127 / 126) * (2048 / 2047))
    · have hfin2 := h2 c hc_odd hc_pow hc_card h3c hheavy3 hnosq
      refine ((Finset.range 20).finite_toSet.union hfin2).subset fun a ha => ?_
      by_cases ha20 : a < 20
      · exact Or.inl (by simpa only [Finset.coe_range, Set.mem_Iio] using ha20)
      · push Not at ha20
        obtain ⟨_, ha_odd, _, _, S, hS4, hS, _, hforce, h2bal, hbal⟩ := ha
        have he3_ge2 : 2 ≤ c.factorization 3 :=
          hc_pow 3 (Nat.mem_primeFactors.mpr ⟨by norm_num, h3c, hc_odd.pos.ne'⟩)
        refine Or.inr ⟨ha20, ha_odd, not_three_pow_fac_dvd_a hc_odd h3c ha_odd hS hbal, ?_, ?_,
          S, hS4, hS, hforce, h2bal, hbal⟩
        · intro hdiv1
          have h := graham_core_3dvd (v := c.factorization 3 - 1) hc_odd h3c ha20 ha_odd hdiv1
            (by omega) hS hbal
          rw [if_pos (by omega), one_mul] at h
          exact h
        · intro hdiv2
          have h := graham_core_3dvd (v := c.factorization 3 - 2) hc_odd h3c ha20 ha_odd hdiv2
            (by omega) hS hbal
          rw [if_neg (by omega)] at h
          exact h
    · push Not at hheavy3
      obtain ⟨he3_eq2, hlight3⟩ := hheavy3
      refine (Finset.range 20).finite_toSet.subset fun a ha => ?_
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra ha20
      push Not at ha20
      obtain ⟨_, ha_odd, _, _, S, _, hS, _, _, _, hbal⟩ := ha
      have h := graham_core_3dvd (v := 0) hc_odd h3c ha20 ha_odd (by norm_num) (by omega) hS hbal
      rw [if_neg (by omega)] at h
      exact not_le.mpr hlight3 h
  · by_cases hheavy : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
        (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
          (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
          (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) *
        ((4 / 3) * (if 7 ∣ c then 1 else 64 / 51) * (if 31 ∣ c then 1 else 256 / 243) *
          (if 127 ∣ c then 1 else 127 / 126) * (2048 / 2047))
    · have hlt7 : ∃ q ∈ c.primeFactors, q < 7 * ∑ p ∈ c.primeFactors, c.factorization p := by
        by_contra hbig7
        push Not at hbig7
        exact absurd (quad_weight_lt_of_ge7 hc_pow hc_card hbig7) (not_lt.mpr hheavy)
      have hfin1 := h1 c hc_odd hc_pow hc_card h3c hlt7 hheavy hnosq
      refine ((Finset.range 20).finite_toSet.union hfin1).subset fun a ha => ?_
      by_cases ha20 : a < 20
      · exact Or.inl (by simpa only [Finset.coe_range, Set.mem_Iio] using ha20)
      · push Not at ha20
        obtain ⟨_, ha_odd, hqdiv, h3na, S, hS4, hS, hS3, hforce, h2bal, hbal⟩ := ha
        obtain ⟨h3S, hmod3⟩ := hS3 h3c
        exact Or.inr ⟨ha20, ha_odd, h3na h3c, hqdiv, S, hS4, h3S, hmod3, hS, hforce, h2bal, hbal⟩
    · refine (Finset.range 20).finite_toSet.subset fun a ha => ?_
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra ha20
      push Not at ha20
      obtain ⟨_, ha_odd, _, _, S, _, hS, hS3, _, _, hbal⟩ := ha
      obtain ⟨_, hmod3⟩ := hS3 h3c
      exact hheavy (graham_core_not3 hc_odd h3c ha20 ha_odd hS hmod3 hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R2_H1_R1
