import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R4.H1.R2.H3.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H3.R4.H1.R2.H3
-- Credit: @trevorm7

/-!
# Second-Step Generalized Graham Collapse of the Locked Large-Prime Slice `H3`

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H3.R4.H1.R2.H3` to just two ultra-rigid finite-core
families (`H1` and `H2`) by combining:
1. **Automatic Fermat-Factor Exclusion (`16 | a` and `a % 64 != 32`):** Every core prime satisfies
   `q >= 400 * Omega(c) >= 1600`, while every `2 (mod 3)` prime factor of `2 ^ a + 1` divides `c`.
   Since `17 | 2 ^ (8k+4) + 1`, `257 | 2 ^ (16k+8) + 1`, and `641 | 2 ^ (64k+32) + 1` are all primes
   `< 1600` congruent to `2 (mod 3)`, we automatically get `16 | a` and `a % 64 != 32` (and `48 <= a`
   outside `Finset.range 24`).
2. **Complete Elimination of 5 of 6 `3`-Parents (`p1 in {11, 23, 29, 41, 47}`):**
   - `p1 = 29`: `5 | 30` forces `5 in S`, colliding with `29` as a `3`-parent.
   - `p1 = 47, 41, 23, 11`: closed completely via `graham_master_multi` (`C = 400`, `a_min = 24`)
     and unified `child_cases_ge` lower bounds.
3. **Complete Elimination of `5 | sigma` and All Non-Accumulation `p1 = 5` Subcases:**
   - When `5 | sigma`, `not (5 | p + 1)` forces `beta 5 = 6 / 5`, `beta 3 = 8 / 5`, closing all 4
     subcases directly into `Finset.range 24`.
   - When `not (5 | sigma)`, `7 notin S` closes immediately, `7 in S` with `13, 19 notin S` closes
     completely, `{3, 5, 7, 13}` with `79 notin S` closes completely, and `{3, 5, 7, 19}` with
     `31 notin S` (including `{3, 5, 7, 19, 37, 127}`) closes completely.
4. **Two Surviving Ultra-Rigid Cores:**
   - `H1`: `{3, 5, 7, 13, 79} subseteq S` (base product `2048 / 1027 > 1.994`), forcing every
     additional prime `p in S` to satisfy `349 <= p` and `p % 3 = 1`.
   - `H2`: `{3, 5, 7, 19, 31} subseteq S` (base product `8192 / 4123 > 1.986`), forcing every
     additional prime `p in S` to satisfy `157 <= p` and `p % 3 = 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R2_H3_R1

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

private theorem bernoulli_sub_one_div {m : ℕ} (hm : 2 ≤ m) :
    ∀ k : ℕ, 1 - (k : ℚ) / (m : ℚ) ≤ (1 - 1 / (m : ℚ)) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
    have hpos : (0 : ℚ) ≤ 1 - 1 / (m : ℚ) := by
      have : (1 : ℚ) / m ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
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

section MultiCoreStructure

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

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

private theorem core_disjoint_child_multi {a c r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hcore : r ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))
    (hp : p ∈ S) : ¬ r ∣ p + 1 := by
  intro hd
  apply no_sq_dvd_lhs_multi hS hbal hr hr2 hrc
  have h1 : r ∣ (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    dvd_mul_of_dvd_right hcore _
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

private theorem S_abund_multi {a c : ℕ} {S A : Finset ℕ}
    (hc0 : c ≠ 0) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hA : A ⊆ S) : ∏ p ∈ A, (p + 1) < 2 * ∏ p ∈ A, p := by
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hc_le_σ : c ≤ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    have hprod := Nat.prod_factorization_pow_eq_self hc0
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    calc c = ∏ q ∈ c.primeFactors, q ^ c.factorization q := hprod.symm
      _ ≤ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
          Finset.prod_le_prod' fun q _ => Nat.le_add_left _ 1
  have hS1 : ∏ p ∈ S, (1 + p) = (∏ p ∈ S \ A, (p + 1)) * ∏ p ∈ A, (p + 1) := by
    rw [← Finset.prod_sdiff hA]
    congr 1 <;> exact Finset.prod_congr rfl fun p _ => add_comm 1 p
  have hS2 : ∏ p ∈ S, p = (∏ p ∈ S \ A, p) * ∏ p ∈ A, p := (Finset.prod_sdiff hA).symm
  rw [hS1, hS2] at hbal
  have hle : ∏ p ∈ S \ A, p ≤ ∏ p ∈ S \ A, (p + 1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have hYD : 0 < ∏ p ∈ S \ A, p :=
    Finset.prod_pos fun p hp => hpos p (Finset.mem_sdiff.mp hp).1
  have hXA : 0 < ∏ p ∈ A, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have h2ac : 2 ^ a * c < (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
    have h2apos : 0 < 2 ^ a := pow_pos (by decide) a
    calc 2 ^ a * c ≤ 2 ^ a * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
          Nat.mul_le_mul_left _ hc_le_σ
      _ < (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (lt_of_lt_of_le hcpos hc_le_σ)
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : 2 ^ (a + 1) * c * ((∏ p ∈ S \ A, p) * ∏ p ∈ A, p) ≤
      (2 ^ a * c) * ((∏ p ∈ S \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) := by
    rw [pow_succ]
    calc 2 ^ a * 2 * c * ((∏ p ∈ S \ A, p) * ∏ p ∈ A, p)
        = (2 ^ a * c) * ((∏ p ∈ S \ A, p) * (2 * ∏ p ∈ A, p)) := by ring
      _ ≤ (2 ^ a * c) * ((∏ p ∈ S \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hle hcon)
  have h2 : (2 ^ a * c) * ((∏ p ∈ S \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) <
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        ((∏ p ∈ S \ A, (p + 1)) * ∏ p ∈ A, (p + 1)) :=
    Nat.mul_lt_mul_of_pos_right h2ac (Nat.mul_pos (lt_of_lt_of_le hYD hle) hXA)
  omega

private theorem extra_prime_bound_of_abund {a c q : ℕ} {S T : Finset ℕ}
    (hc0 : c ≠ 0) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hT : T ⊆ S) (hqS : q ∈ S) (hqT : q ∉ T) :
    (q + 1) * ∏ p ∈ T, (p + 1) < 2 * (q * ∏ p ∈ T, p) := by
  have hsub : insert q T ⊆ S := Finset.insert_subset_iff.mpr ⟨hqS, hT⟩
  have h := S_abund_multi hc0 hS hbal hsub
  rwa [Finset.prod_insert hqT, Finset.prod_insert hqT] at h

private theorem core_leaf_budget {a c : ℕ} {S Lc : Finset ℕ} {g : ℕ → ℕ}
    (hc0 : c ≠ 0) (hLc_sub : Lc ⊆ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hLc : ∀ r ∈ Lc, (g r).Prime ∧ g r ≠ 2 ∧ g r ∣ c ∧ g r ∣ r + 1) :
    Lc.card ≤ ∑ q ∈ c.primeFactors, c.factorization q := by
  have hdvd1 : ∏ r ∈ Lc, g r ∣ ∏ r ∈ Lc, (1 + r) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun r hr => by
      have := (hLc r hr).2.2.2; rwa [add_comm]
  have hdvd2 : ∏ r ∈ Lc, g r ∣ ∏ p ∈ S, (1 + p) :=
    hdvd1.trans (Finset.prod_dvd_prod_of_subset Lc S (fun p => 1 + p) hLc_sub)
  have hdvd_rhs : ∏ r ∈ Lc, g r ∣ (2 ^ (a + 1) * ∏ p ∈ S, p) * c := by
    have hrhs : (2 ^ (a + 1) * ∏ p ∈ S, p) * c = 2 ^ (a + 1) * c * ∏ p ∈ S, p := by ring
    rw [hrhs, ← hbal]
    exact dvd_mul_of_dvd_right hdvd2 _
  have hcop : Nat.Coprime (∏ r ∈ Lc, g r) (2 ^ (a + 1) * ∏ p ∈ S, p) := by
    refine Nat.coprime_prod_left_iff.mpr fun r hr => ?_
    obtain ⟨hgp, hg2, hgc, _⟩ := hLc r hr
    have hc2 : Nat.Coprime (g r) (2 ^ (a + 1)) :=
      ((Nat.coprime_primes hgp Nat.prime_two).mpr hg2).pow_right (a + 1)
    have hcS : Nat.Coprime (g r) (∏ p ∈ S, p) :=
      Nat.coprime_prod_right_iff.mpr fun p hp =>
        (Nat.coprime_primes hgp (hS p hp).1).mpr fun heq => (hS p hp).2.2 (heq ▸ hgc)
    exact hc2.mul_right hcS
  have hdvd_c : ∏ r ∈ Lc, g r ∣ c := hcop.dvd_of_dvd_mul_left hdvd_rhs
  have hprod_ne0 : ∏ r ∈ Lc, g r ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr => (hLc r hr).1.ne_zero
  have hfac_le : ∀ q, (∏ r ∈ Lc, g r).factorization q ≤ c.factorization q :=
    (Nat.factorization_le_iff_dvd hprod_ne0 hc0).mpr hdvd_c
  have hsum_le : ∑ q ∈ c.primeFactors, (∏ r ∈ Lc, g r).factorization q ≤
      ∑ q ∈ c.primeFactors, c.factorization q :=
    Finset.sum_le_sum fun q _ => hfac_le q
  have hsum_eq : ∑ q ∈ c.primeFactors, (∏ r ∈ Lc, g r).factorization q = Lc.card := by
    have h1 : ∀ q, (∏ r ∈ Lc, g r).factorization q = ∑ r ∈ Lc, (g r).factorization q := fun q => by
      rw [Nat.factorization_prod (fun r hr => (hLc r hr).1.ne_zero), Finsupp.finsetSum_apply]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ r ∈ Lc, ∑ q ∈ c.primeFactors, (g r).factorization q = 1 := fun r hr => by
      obtain ⟨hgp, _, hgc, _⟩ := hLc r hr
      have hmem : g r ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hgp, hgc, hc0⟩
      rw [hgp.factorization]
      simp [Finsupp.single_apply, hmem]
    rw [Finset.sum_congr rfl h2]
    simp
  omega

private theorem core_ratio_bound {c C : ℕ}
    (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card) (hC2 : 2 ≤ C)
    (hbigc : ∀ q ∈ c.primeFactors, C * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q) :
    (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) ≤
      ((4 * C ^ 2 : ℕ) : ℚ) / (((4 * C ^ 2 : ℕ) : ℚ) - 1) := by
  let Ω := ∑ p ∈ c.primeFactors, c.factorization p
  have hsum : 2 * c.primeFactors.card ≤ Ω := by
    calc 2 * c.primeFactors.card = ∑ _p ∈ c.primeFactors, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ c.primeFactors, c.factorization p := Finset.sum_le_sum hc_pow
  have hΩ_ge4 : 4 ≤ Ω := by omega
  have hcard_le_Ω : c.primeFactors.card ≤ Ω := by omega
  let K := 4 * C ^ 2
  have hK_ge16 : 16 ≤ K := by
    have : 4 ≤ C ^ 2 := by nlinarith
    dsimp only [K]; omega
  let N := K * Ω
  have hN_ge64 : 64 ≤ N := by
    dsimp only [N]
    exact Nat.mul_le_mul hK_ge16 hΩ_ge4
  have hN' : (64 : ℚ) ≤ N := by exact_mod_cast hN_ge64
  have hbase_ge1 : (1 : ℚ) ≤ (N : ℚ) / ((N : ℚ) - 1) := by
    rw [one_le_div (by linarith)]; linarith
  have heach : ∀ q ∈ c.primeFactors,
      1 + 1 / ((q : ℚ) ^ c.factorization q) ≤ (N : ℚ) / ((N : ℚ) - 1) := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqge : C * Ω ≤ q := hbigc q hq
    have he2 : 2 ≤ c.factorization q := hc_pow q hq
    have hN_le_qe : N ≤ q ^ c.factorization q := by
      have h1' : N ≤ (C * Ω) ^ 2 := by
        dsimp only [N, K]
        have : 4 * Ω ≤ Ω ^ 2 := by nlinarith
        calc 4 * C ^ 2 * Ω = C ^ 2 * (4 * Ω) := by ring
          _ ≤ C ^ 2 * Ω ^ 2 := Nat.mul_le_mul_left _ this
          _ = (C * Ω) ^ 2 := by ring
      calc N ≤ (C * Ω) ^ 2 := h1'
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hqge 2
        _ ≤ q ^ c.factorization q := Nat.pow_le_pow_right hqp.pos he2
    have hN_le_qe' : (N : ℚ) ≤ (q : ℚ) ^ c.factorization q := by exact_mod_cast hN_le_qe
    have h1' : 1 + 1 / ((q : ℚ) ^ c.factorization q) ≤ 1 + 1 / (N : ℚ) := by
      linarith [one_div_le_one_div_of_le (by linarith : (0 : ℚ) < N) hN_le_qe']
    have h2' : 1 + 1 / (N : ℚ) ≤ (N : ℚ) / ((N : ℚ) - 1) := by
      have e1 : 1 + 1 / (N : ℚ) = ((N : ℚ) + 1) / (N : ℚ) := by field_simp
      rw [e1, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    exact h1'.trans h2'
  have h1' : ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) ≤
      ∏ _q ∈ c.primeFactors, ((N : ℚ) / ((N : ℚ) - 1)) :=
    Finset.prod_le_prod (fun _ _ => by positivity) heach
  rw [Finset.prod_const] at h1'
  have h2' : ((N : ℚ) / ((N : ℚ) - 1)) ^ c.primeFactors.card ≤ ((N : ℚ) / ((N : ℚ) - 1)) ^ Ω :=
    pow_le_pow_right₀ hbase_ge1 hcard_le_Ω
  have hΩ_lt_N : Ω + 1 ≤ N := by
    have : 16 * Ω ≤ N := Nat.mul_le_mul_right Ω hK_ge16
    omega
  have h3' : ((N : ℚ) / ((N : ℚ) - 1)) ^ Ω ≤ (N : ℚ) / ((N : ℚ) - Ω) :=
    bernoulli_inv_pow (by omega) hΩ_lt_N
  have h4' : (N : ℚ) / ((N : ℚ) - Ω) = (K : ℚ) / ((K : ℚ) - 1) := by
    have hNcast : (N : ℚ) = (K : ℚ) * (Ω : ℚ) := by dsimp only [N]; push_cast; rfl
    have hK' : (16 : ℚ) ≤ K := by exact_mod_cast hK_ge16
    have hΩ' : (4 : ℚ) ≤ Ω := by exact_mod_cast hΩ_ge4
    rw [hNcast, div_eq_div_iff (by nlinarith) (by linarith)]
    ring
  exact h1'.trans (h2'.trans (h3'.trans (le_of_eq h4')))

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

private theorem graham_master_multi {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha24 : 24 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hstep_sp : ∀ p ∈ S, ∀ d ∈ S, d ∣ p + 1 →
      (∀ d' : ℕ, d'.Prime → d' ≠ 2 → d' ∣ p + 1 → d ≤ d') →
      β d ≠ ((d : ℚ) + 1) / ((d : ℚ) - 1) → (1 + 1 / (d : ℚ)) * β p ≤ β d)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hfin : (1 + 1 / (2 : ℚ) ^ 24) * (640000 / 639999) *
      (((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * (400 / 399)) < 2) : False := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  set Ω := ∑ p ∈ c.primeFactors, c.factorization p
  have hΩ_ge4 : 4 ≤ Ω := by
    have hsum : 2 * c.primeFactors.card ≤ Ω := by
      calc 2 * c.primeFactors.card = ∑ _p ∈ c.primeFactors, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ c.primeFactors, c.factorization p := Finset.sum_le_sum hc_pow
    omega
  obtain ⟨g, hg⟩ := exists_minOddFac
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
      have hcc : ¬ g p ∣ c := (hS _ hgS).2.2
      exact child_inj_multi hS hbal hp hp' hc'.1 hc'.2 hcc (hg p).1 (heq ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp hgS => by
      have hc' := (hg p).2.2.1 (hg1 p hp hgS)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc'.1.two_le (two_mul_le hc'.1 hc'.2 (hS p hp).1 (hS p hp).2.1 (hg p).1))
      · exact hstep_sp p hp (g p) hgS (hg p).1 (hg p).2.2.2 hsp)
  set L := S.filter (fun r => g r ∉ S)
  have hLP : ∀ r ∈ L, r ∈ S := fun r hr => (Finset.mem_filter.mp hr).1
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not L (fun r => g r = 1) β
  set LM := L.filter (fun r => g r = 1)
  set Lc := L.filter (fun r => ¬ g r = 1)
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not LM (fun r => r < 8191) β
  have hLM_small : ∏ r ∈ LM.filter (fun r => r < 8191), β r ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : LM.filter (fun r => r < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro r hr
      obtain ⟨hrLM, hlt⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrL, hg1r⟩ := Finset.mem_filter.mp hrLM
      obtain ⟨k, hk⟩ := (hg r).2.1 hg1r
      have := mersenne_small (hS r (hLP r hrL)).1 hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hβpos i (hLP i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)).le)
      (fun i hi _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact h1.1
        · exact h1.2.1
        · exact h1.2.2.1
        · exact h1.2.2.2)
    have eprod : ∏ r ∈ ({3, 7, 31, 127} : Finset ℕ), β r = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [eprod] at h
  have hLM_tail : ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r ≤ 2048 / 2047 := by
    have hmemT : ∀ r ∈ LM.filter (fun r => ¬ r < 8191), r ∈ LM ∧ 8191 ≤ r := fun r hr => by
      obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp hr
      exact ⟨h1', by omega⟩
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
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hβprod_nonneg : (0 : ℚ) ≤ β 3 * β 7 * β 31 * β 127 := by
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2]
    positivity
  have hLM_prod : ∏ r ∈ LM, β r ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    rw [← hsplit2]
    refine mul_le_mul hLM_small hLM_tail ?_ hβprod_nonneg
    exact Finset.prod_nonneg fun r hr =>
      (hβpos r (hLP r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)).le
  have hLc_sub : Lc ⊆ S := fun r hr => hLP r (Finset.mem_filter.mp hr).1
  have hLc_spec : ∀ r ∈ Lc, (g r).Prime ∧ g r ≠ 2 ∧ g r ∣ c ∧ g r ∣ r + 1 := by
    intro r hr
    obtain ⟨hrL, hgne1⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrS, hgnS⟩ := Finset.mem_filter.mp hrL
    have hc' := (hg r).2.2.1 hgne1
    have hgc : g r ∣ c := by
      by_contra hndvd
      exact hgnS (child_mem_S_multi hS hbal hrS hc'.1 hc'.2 hndvd (hg r).1)
    exact ⟨hc'.1, hc'.2, hgc, (hg r).1⟩
  have hLc_card : Lc.card ≤ Ω := core_leaf_budget hc0 hLc_sub hS hbal hLc_spec
  set M := 400 * Ω
  have hM_ge1600 : 1600 ≤ M := by omega
  have hLc_each : ∀ r ∈ Lc, β r ≤ (M : ℚ) / ((M : ℚ) - 1) := by
    intro r hr
    have hrS : r ∈ S := hLc_sub hr
    obtain ⟨hgp, hg2, hgc, hgr⟩ := hLc_spec r hr
    have hg_geM : M ≤ g r := hbigc (g r) (Nat.mem_primeFactors.mpr ⟨hgp, hgc, hc0⟩)
    have h2g : 2 * g r ≤ r + 1 := two_mul_le hgp hg2 (hS r hrS).1 (hS r hrS).2.1 hgr
    have hrge : 2 * M - 1 ≤ r := by omega
    have h1' := (hB r hrS).2
    have h2' : (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
        (((2 * M - 1 : ℕ) : ℚ) + 1) / (((2 * M - 1 : ℕ) : ℚ) - 1) :=
      B_anti (by omega) hrge
    have h3' : (((2 * M - 1 : ℕ) : ℚ) + 1) / (((2 * M - 1 : ℕ) : ℚ) - 1) =
        (M : ℚ) / ((M : ℚ) - 1) := by
      have hcast : ((2 * M - 1 : ℕ) : ℚ) = 2 * (M : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hcast]
      have hM' : (1600 : ℚ) ≤ M := by exact_mod_cast hM_ge1600
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    exact h1'.trans (h2'.trans (le_of_eq h3'))
  have hLc_prod : ∏ r ∈ Lc, β r ≤ 400 / 399 := by
    have hM' : (1600 : ℚ) ≤ M := by exact_mod_cast hM_ge1600
    have hbase_ge1 : (1 : ℚ) ≤ (M : ℚ) / ((M : ℚ) - 1) := by
      rw [one_le_div (by linarith)]; linarith
    have h1' : ∏ r ∈ Lc, β r ≤ ∏ _r ∈ Lc, ((M : ℚ) / ((M : ℚ) - 1)) :=
      Finset.prod_le_prod (fun r hr => (hβpos r (hLc_sub hr)).le) hLc_each
    rw [Finset.prod_const] at h1'
    have h2' : ((M : ℚ) / ((M : ℚ) - 1)) ^ Lc.card ≤ ((M : ℚ) / ((M : ℚ) - 1)) ^ Ω :=
      pow_le_pow_right₀ hbase_ge1 hLc_card
    have h3' : ((M : ℚ) / ((M : ℚ) - 1)) ^ Ω ≤ (M : ℚ) / ((M : ℚ) - Ω) :=
      bernoulli_inv_pow (by omega) (by omega)
    have h4' : (M : ℚ) / ((M : ℚ) - Ω) = 400 / 399 := by
      have hMcast : (M : ℚ) = 400 * (Ω : ℚ) := by exact_mod_cast rfl
      have hΩ' : (4 : ℚ) ≤ Ω := by exact_mod_cast hΩ_ge4
      rw [hMcast, div_eq_div_iff (by nlinarith) (by norm_num)]
      ring
    exact h1'.trans (h2'.trans (h3'.trans (le_of_eq h4')))
  have hL_prod : ∏ r ∈ L, β r ≤
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * (400 / 399) := by
    rw [← hsplit1]
    refine mul_le_mul hLM_prod hLc_prod ?_ (by positivity)
    exact Finset.prod_nonneg fun r hr => (hβpos r (hLc_sub hr)).le
  have hσ_ratio_le : (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) ≤
      640000 / 639999 := by
    have h := core_ratio_bound (C := 400) hc_pow hc_card (by norm_num) hbigc
    exact h.trans (by norm_num)
  have hEqQ := multi_balance_rat hc0 hpos hbal
  have hT2 : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 24 := by
    have h2 : (2 : ℚ) ^ 24 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha24
    linarith [one_div_le_one_div_of_le (by positivity) h2]
  have hTmul : (1 + 1 / (2 : ℚ) ^ a) *
      (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) ≤
      (1 + 1 / (2 : ℚ) ^ 24) * (640000 / 639999) :=
    mul_le_mul hT2 hσ_ratio_le (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  have h2le : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 24) * (640000 / 639999) *
      (((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * (400 / 399)) := by
    calc (2 : ℚ)
        = ((1 + 1 / (2 : ℚ) ^ a) *
            ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
            ∏ p ∈ S, (1 + 1 / (p : ℚ)) := hEqQ.symm
      _ ≤ (1 + 1 / (2 : ℚ) ^ 24) * (640000 / 639999) *
            (((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * (400 / 399)) :=
          mul_le_mul hTmul (hpath.trans hL_prod)
            (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  linarith

private theorem multi_not_dvd_of_lt {c m p : ℕ} (hc0 : c ≠ 0)
    (hmin : ∀ q ∈ c.primeFactors, m ≤ q) (hp : p.Prime) (hlt : p < m) : ¬ p ∣ c :=
  fun hd => absurd (hmin p (Nat.mem_primeFactors.mpr ⟨hp, hd, hc0⟩)) (by omega)

private theorem core_prime_ge_1600 {c : ℕ}
    (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q) :
    ∀ q ∈ c.primeFactors, 1600 ≤ q := by
  have hΩ4 : 4 ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
    have : 2 * c.primeFactors.card ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
      calc 2 * c.primeFactors.card = ∑ _p ∈ c.primeFactors, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ c.primeFactors, c.factorization p := Finset.sum_le_sum hc_pow
    omega
  intro q hq
  have := hbigc q hq
  omega

end MultiCoreStructure

section OneStoneChildBounds

private theorem child_cases_ge {N d M : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N)
    (hd : d.Prime) (hd2 : d ≠ 2) (hdN : d ∣ N) (hnd2 : ¬ d ^ 2 ∣ N)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ d → r ∣ N → M ≤ r) :
    (∃ i, N = d * 2 ^ i) ∨ 2 * d * M ≤ N := by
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
    have hqd : (k / 2 ^ k.factorization 2).minFac ≠ d := fun h => by
      apply hnd2
      have hdk : d ∣ k := (h ▸ hqo).trans hok
      rw [pow_two]
      exact mul_dvd_mul_left d hdk
    have hMr : M ≤ (k / 2 ^ k.factorization 2).minFac :=
      hmin _ hq hq2 hqd ((hqo.trans hok).mul_left d)
    have hMo : M ≤ k / 2 ^ k.factorization 2 := hMr.trans (Nat.minFac_le hopos)
    have hcop2d : Nat.Coprime 2 d := (Nat.coprime_primes Nat.prime_two hd).mpr (Ne.symm hd2)
    have h2k : 2 ∣ k := (Nat.Coprime.dvd_mul_left hcop2d).mp hN
    have hcop : Nat.Coprime 2 (k / 2 ^ k.factorization 2) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h2o : 2 * (k / 2 ^ k.factorization 2) ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2k hok)
    calc 2 * d * M = d * (2 * M) := by ring
      _ ≤ d * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hMo)
      _ ≤ d * k := Nat.mul_le_mul_left _ h2o

private theorem child_cases_self {N d : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N)
    (hd : d.Prime) (hd2 : d ≠ 2) (hdN : d ∣ N)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ N → d ≤ r) :
    (∃ i, N = d * 2 ^ i) ∨ 2 * d * d ≤ N := by
  by_cases hd2' : d ^ 2 ∣ N
  · right
    have hcop : Nat.Coprime 2 (d ^ 2) :=
      ((Nat.coprime_primes Nat.prime_two hd).mpr (Ne.symm hd2)).pow_right 2
    have h2d2 : 2 * d ^ 2 ∣ N := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hN hd2'
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) h2d2
    linarith [show 2 * d * d = 2 * d ^ 2 by ring]
  · exact child_cases_ge hN0 hN hd hd2 hdN hd2' (fun r hr hr2 _ hrN => hmin r hr hr2 hrN)

private theorem two_dvd_succ_of_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ p + 1 := by
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h hp2
  · omega

private theorem mul3_dvd {a b c n : ℕ} (hab : Nat.Coprime a b) (habc : Nat.Coprime (a * b) c)
    (ha : a ∣ n) (hb : b ∣ n) (hc : c ∣ n) : a * b * c ∣ n :=
  habc.mul_dvd_of_dvd_of_dvd (hab.mul_dvd_of_dvd_of_dvd ha hb) hc

private theorem le_of_mul3_dvd {a b c p : ℕ} (hab : Nat.Coprime a b) (habc : Nat.Coprime (a * b) c)
    (ha : a ∣ p + 1) (hb : b ∣ p + 1) (hc : c ∣ p + 1) : a * b * c ≤ p + 1 :=
  Nat.le_of_dvd (Nat.succ_pos p) (mul3_dvd hab habc ha hb hc)

private theorem ge1279_of_dvd_1030 {p : ℕ} (hp : p.Prime) (h : 1030 ∣ p + 1) : 1279 ≤ p := by
  obtain ⟨k, hk⟩ := h
  rcases lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    have hp1029 : p = 1029 := by omega
    subst hp1029; exact absurd hp (by norm_num)
  · omega

private theorem ge3583_of_dvd_518 {p : ℕ} (hp : p.Prime) (h : 518 ∣ p + 1)
    (h3n : ¬ 3 ∣ p + 1) : 3583 ≤ p := by
  obtain ⟨j, hj⟩ := h
  rcases lt_or_ge j 7 with hj7 | hj7
  · have hj0 : 0 < j := by omega
    obtain rfl : p = 518 * j - 1 := by omega
    interval_cases j <;> first | (norm_num at hp; done) | (norm_num at h3n; done)
  · omega

private theorem ge1203_of_dvd_518 {p : ℕ} (hp : p.Prime) (h : 518 ∣ p + 1) : 1203 ≤ p := by
  obtain ⟨j, hj⟩ := h
  rcases lt_or_ge j 3 with hj3 | hj3
  · have hj0 : 0 < j := by omega
    obtain rfl : p = 518 * j - 1 := by omega
    interval_cases j <;> norm_num at hp
  · omega

private theorem R47 {p : ℕ} (hp : p.Prime) (hd : 47 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 47 ≤ r) : 751 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi4 : i < 4 := by
      by_contra hc; have : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R41 {p : ℕ} (hp : p.Prime) (hd : 41 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 41 ≤ r) : 163 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi2 : i < 2 := by
      by_contra hc; have : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R23 {p : ℕ} (hp : p.Prime) (hd : 23 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 23 ≤ r) : 367 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi4 : i < 4 := by
      by_contra hc; have : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R11 {p : ℕ} (hp : p.Prime) (hd : 11 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 11 ≤ r) : 43 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi2 : i < 2 := by
      by_contra hc; have : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R11_no43 {p : ℕ} (hp : p.Prime) (hd : 11 ∣ p + 1) (hne : p ≠ 43)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 11 ≤ r) : 241 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi5 : i < 5 := by
      by_contra hc; have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> first | exact hne rfl | norm_num at hp
  · omega

private theorem R43 {p : ℕ} (hp : p.Prime) (hd : 43 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 43 ≤ r) : 3697 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi7 : i < 7 := by
      by_contra hc; have : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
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

private theorem R61_no487 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) (hne : p ≠ 487)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 61 ≤ r) : 1951 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi5 : i < 5 := by
      by_contra hc; have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> first | exact hne rfl | norm_num at hp
  · omega

private theorem R487 {p : ℕ} (hp : p.Prime) (hd : 487 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 487 ≤ r) : 15583 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi5 : i < 5 := by
      by_contra hc; have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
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

private theorem R127_sf263 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1) (hnd2 : ¬ 127 ^ 2 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 127 → r ∣ p + 1 → 263 ≤ r) : 66801 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_ge (by omega) h2 (by norm_num) (by norm_num) hd hnd2 hmin with ⟨i, hi⟩ | h
  · have hi10 : i < 10 := by
      by_contra hc; have : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R103 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 103 ≤ r) : 823 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R103_no823 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1) (hne : p ≠ 823)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 103 ≤ r) : 13183 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi7 : i < 7 := by
      by_contra hc; have : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> first | exact hne rfl | norm_num at hp
  · omega

private theorem R823 {p : ℕ} (hp : p.Prime) (hd : 823 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 823 ≤ r) : 52671 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi6 : i < 6 := by
      by_contra hc; have : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R19_no37 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1) (hne : p ≠ 37)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 19 ≤ r) : 151 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> first | exact hne rfl | norm_num at hp
  · omega

private theorem R79 {p : ℕ} (hp : p.Prime) (hd : 79 ∣ p + 1) : 157 ≤ p := by
  have : 2 * 79 ≤ p + 1 := two_mul_le (by norm_num) (by norm_num) hp (by rintro rfl; omega) hd
  omega

private theorem R79_no157 {p : ℕ} (hp : p.Prime) (hd : 79 ∣ p + 1) (hne : p ≠ 157)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 79 ≤ r) : 631 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> first | exact hne rfl | norm_num at hp
  · omega

private theorem R157_no313 {p : ℕ} (hp : p.Prime) (hd : 157 ∣ p + 1) (hne : p ≠ 313)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 157 ≤ r) : 1255 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> first | exact hne rfl | norm_num at hp
  · omega

private theorem R313 {p : ℕ} (hp : p.Prime) (hd : 313 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 313 ≤ r) : 2503 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R223 {p : ℕ} (hp : p.Prime) (hd : 223 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 223 ≤ r) : 1783 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R37_no73 {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1) (hne : p ≠ 73)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 37 ≤ r) : 2737 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi7 : i < 7 := by
      by_contra hc; have : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> first | exact hne rfl | norm_num at hp
  · omega

private theorem R37_sf127 {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1) (hnd2 : ¬ 37 ^ 2 ∣ p + 1)
    (hne : p ≠ 73) (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 37 → r ∣ p + 1 → 127 ≤ r) : 9397 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_ge (by omega) h2 (by norm_num) (by norm_num) hd hnd2 hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 8 := by
      by_contra hc; have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> first | exact hne rfl | norm_num at hp
  · omega

private theorem R37_sf263 {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1) (hnd2 : ¬ 37 ^ 2 ∣ p + 1)
    (hne : p ≠ 73) (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 37 → r ∣ p + 1 → 263 ≤ r) : 19461 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_ge (by omega) h2 (by norm_num) (by norm_num) hd hnd2 hmin with ⟨i, hi⟩ | h
  · have hi10 : i < 10 := by
      by_contra hc; have : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> first | exact hne rfl | norm_num at hp
  · omega

private theorem R1777 {p : ℕ} (hp : p.Prime) (hd : 1777 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 1777 ≤ r) : 14215 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R13_no103 {p : ℕ} (hp : p.Prime) (h13 : 13 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) (h11 : ¬ 11 ∣ p + 1) (h17 : ¬ 17 ∣ p + 1)
    (h43 : ¬ 43 ∣ p + 1) (h169 : ¬ 13 ^ 2 ∣ p + 1) (hne : p ≠ 103) : 1663 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  have h26 : 26 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h26
  have hj64 : j < 64 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 26 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

private theorem R7_no13 {p : ℕ} (hp : p.Prime) (h7 : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1) (h49 : ¬ 7 ^ 2 ∣ p + 1) (hne : p ≠ 13) : 223 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  have h14 : 14 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h14
  have hj16 : j < 16 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 14 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

private theorem R7_no223_sf86_no61 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (hnd2 : ¬ 7 ^ 2 ∣ p + 1)
    (hne13 : p ≠ 13) (hne223 : p ≠ 223)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 7 → r ∣ p + 1 → 86 ≤ r) : 1203 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_ge (by omega) h2 (by norm_num) (by norm_num) hd hnd2 hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 8 := by
      by_contra hc; have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;>
      first | exact hne13 rfl | exact hne223 rfl | norm_num at hp
  · omega

private theorem R7_no1777_sf263 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (hnd2 : ¬ 7 ^ 2 ∣ p + 1)
    (hne13 : p ≠ 13) (hne223 : p ≠ 223) (hne1777 : p ≠ 1777)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 7 → r ≠ 127 → r ∣ p + 1 → 263 ≤ r) : 3583 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  by_cases h127 : 127 ∣ p + 1
  · have h1778 : 1778 ∣ p + 1 := mul3_dvd (by norm_num) (by norm_num) h2 hd h127
    obtain ⟨j, hj⟩ := h1778
    have hj3 : j < 3 := by omega
    have hj0 : 0 < j := by omega
    obtain rfl : p = 1778 * j - 1 := by omega
    interval_cases j <;> first | exact hne1777 rfl | norm_num at hp
  · rcases child_cases_ge (by omega) h2 (by norm_num) (by norm_num) hd hnd2
      (fun r hr hr2 hr7 hrN => hmin r hr hr2 hr7 (fun h => h127 (h ▸ hrN)) hrN) with ⟨i, hi⟩ | h
    · have hi9 : i < 9 := by
        by_contra hc; have : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
      interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;>
        first | exact hne13 rfl | exact hne223 rfl | norm_num at hp
    · omega

private theorem R5_base {p : ℕ} (hp : p.Prime) (h5 : 5 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1)
    (h25 : ¬ 5 ^ 2 ∣ p + 1) : 19 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  have h10 : 10 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h10
  have hj2 : j < 2 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 10 * j - 1 := by omega
  interval_cases j; norm_num at hp

private theorem R5_no19 {p : ℕ} (hp : p.Prime) (h5 : 5 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1)
    (h25 : ¬ 5 ^ 2 ∣ p + 1) (hne19 : p ≠ 19) : 79 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  have h10 : 10 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h10
  have hj8 : j < 8 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 10 * j - 1 := by omega
  interval_cases j <;> first | omega | norm_num at hp

private theorem R5_no79_no11 {p : ℕ} (hp : p.Prime) (h5 : 5 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1)
    (h11 : ¬ 11 ∣ p + 1) (h25 : ¬ 5 ^ 2 ∣ p + 1) (hne19 : p ≠ 19) (hne79 : p ≠ 79) : 139 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  have h10 : 10 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h10
  have hj14 : j < 14 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 10 * j - 1 := by omega
  interval_cases j <;> first | omega | norm_num at hp

private theorem R5_sf65 {p : ℕ} (hp : p.Prime) (h5 : 5 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1)
    (h25 : ¬ 5 ^ 2 ∣ p + 1) (hne19 : p ≠ 19) (hne79 : p ≠ 79)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ≠ 13 → r ∣ p + 1 → 65 ≤ r) : 669 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  by_cases h13 : 13 ∣ p + 1
  · have h130 : 130 ∣ p + 1 := mul3_dvd (by norm_num) (by norm_num) h2 h5 h13
    obtain ⟨j, hj⟩ := h130
    have hj6 : j < 6 := by omega
    have hj0 : 0 < j := by omega
    obtain rfl : p = 130 * j - 1 := by omega
    interval_cases j <;> first | omega | norm_num at hp
  · have hmin67 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ p + 1 → 67 ≤ r := by
      intro r hr hr2 hr5 hrN
      have h65 := hmin r hr hr2 hr5 (fun h => h13 (h ▸ hrN)) hrN
      by_contra hrlt
      interval_cases r <;> norm_num at hr
    rcases child_cases_ge (by omega) h2 (by norm_num) (by norm_num) h5 h25 hmin67 with ⟨i, hi⟩ | h
    · have hi8 : i < 8 := by
        by_contra hc; have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
      interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;>
        first | exact hne19 rfl | exact hne79 rfl | norm_num at hp
    · omega

private theorem R5_sf171 {p : ℕ} (hp : p.Prime) (h5 : 5 ∣ p + 1) (h25 : ¬ 5 ^ 2 ∣ p + 1)
    (hne19 : p ≠ 19) (hne79 : p ≠ 79)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ p + 1 → 171 ≤ r) : 1279 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_ge (by omega) h2 (by norm_num) (by norm_num) h5 h25 hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 8 := by
      by_contra hc; have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;>
      first | exact hne19 rfl | exact hne79 rfl | norm_num at hp
  · omega

end OneStoneChildBounds

section AutomaticFermatExclusions

private theorem fermat_dvd_of_mod {a m p : ℕ} (hmod : a % (2 * m) = m)
    (hdiv : p ∣ 2 ^ m + 1) : p ∣ 2 ^ a + 1 := by
  have ha : a = (2 * m) * (a / (2 * m)) + m := by
    have h := Nat.div_add_mod a (2 * m)
    rw [hmod] at h
    exact h.symm
  rw [ha]
  have hpow : 2 ^ ((2 * m) * (a / (2 * m)) + m) + 1 =
      (2 ^ m) ^ (2 * (a / (2 * m)) + 1) + 1 ^ (2 * (a / (2 * m)) + 1) := by
    rw [one_pow, ← pow_mul]
    congr 1
    ring
  rw [hpow]
  have hodd : Odd (2 * (a / (2 * m)) + 1) := ⟨a / (2 * m), by ring⟩
  exact hdiv.trans (hodd.nat_add_dvd_pow_add_pow (2 ^ m) 1)

private theorem fermat_lock {a c : ℕ} (hc0 : c ≠ 0)
    (h1600 : ∀ q ∈ c.primeFactors, 1600 ≤ q)
    (h4 : 4 ∣ a)
    (h2mod3 : ∀ p₀ ∈ (2 ^ a + 1).primeFactors, p₀ % 3 = 2 → p₀ ∣ c) :
    16 ∣ a ∧ a % 64 ≠ 32 := by
  have hne0 : 2 ^ a + 1 ≠ 0 := by positivity
  have h8 : 8 ∣ a := by
    by_contra h
    have hm : a % 8 = 4 := by omega
    have h17 : 17 ∣ 2 ^ a + 1 := fermat_dvd_of_mod (m := 4) hm (by norm_num)
    have h17c : 17 ∣ c := h2mod3 17 (Nat.mem_primeFactors.mpr ⟨by norm_num, h17, hne0⟩) (by norm_num)
    exact absurd (h1600 17 (Nat.mem_primeFactors.mpr ⟨by norm_num, h17c, hc0⟩)) (by omega)
  have h16 : 16 ∣ a := by
    by_contra h
    have hm : a % 16 = 8 := by omega
    have h257 : 257 ∣ 2 ^ a + 1 := fermat_dvd_of_mod (m := 8) hm (by norm_num)
    have h257c : 257 ∣ c := h2mod3 257 (Nat.mem_primeFactors.mpr ⟨by norm_num, h257, hne0⟩) (by norm_num)
    exact absurd (h1600 257 (Nat.mem_primeFactors.mpr ⟨by norm_num, h257c, hc0⟩)) (by omega)
  refine ⟨h16, fun hm => ?_⟩
  have h641 : 641 ∣ 2 ^ a + 1 := fermat_dvd_of_mod (m := 32) hm (by norm_num)
  have h641c : 641 ∣ c := h2mod3 641 (Nat.mem_primeFactors.mpr ⟨by norm_num, h641, hne0⟩) (by norm_num)
  exact absurd (h1600 641 (Nat.mem_primeFactors.mpr ⟨by norm_num, h641c, hc0⟩)) (by omega)

private theorem mod3_eq_one_of_ne_p1 {a c p1 p : ℕ} {S : Finset ℕ}
    (hc0 : c ≠ 0) (h1600 : ∀ q ∈ c.primeFactors, 1600 ≤ q)
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hp1S : p1 ∈ S) (h3p1 : 3 ∣ p1 + 1) (hpS : p ∈ S) (hp3 : p ≠ 3) (hpp1 : p ≠ p1) :
    p % 3 = 1 := by
  have h3c : ¬ 3 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have hp_prime := (hS p hpS).1
  have hne0 : p % 3 ≠ 0 := fun h => by
    have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp_prime).mp this).symm
  have hne2 : p % 3 ≠ 2 := fun h => by
    have h3p : 3 ∣ p + 1 := by omega
    exact hpp1 (child_inj_multi hS hbal hpS hp1S (by norm_num) (by norm_num) h3c h3p h3p1)
  omega

end AutomaticFermatExclusions

section ClosedBranchesPart1

private theorem kill_p1_29 {a c : ℕ} {S : Finset ℕ}
    (hc0 : c ≠ 0) (h1600 : ∀ q ∈ c.primeFactors, 1600 ≤ q)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (h29 : 29 ∈ S) : False := by
  have h5c : ¬ 5 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h3c : ¬ 3 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h5S : 5 ∈ S := child_mem_S_multi hS hbal h29 (by norm_num) (by norm_num) h5c (by norm_num)
  have heq : 5 = 29 := child_inj_multi hS hbal h5S h29 (by norm_num) (by norm_num) h3c
    (by norm_num) (by norm_num)
  omega

private theorem kill_p1_47 {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha24 : 24 ≤ a) (h47 : 47 ∈ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have h1600 := core_prime_ge_1600 hc_pow hc_card hbigc
  have h3c : ¬ 3 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 4 / 3 * (48 / 47 * (752 / 750))
    else if p = 47 then 48 / 47 * (752 / 750)
    else if p = 127 then 128 / 127 * (32258 / 32256)
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = 4 / 3 * (48 / 47 * (752 / 750)) := by simp [β]
  have b47 : β 47 = 48 / 47 * (752 / 750) := by simp [β]
  have b7 : β 7 = 4 / 3 := by dsimp [β]; norm_num
  have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
  have bd : ∀ d, d ≠ 3 → d ≠ 47 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
    fun d e3 e47 e127 => by dsimp [β]; rw [if_neg e3, if_neg e47, if_neg e127]
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e47 : p = 47
    · subst e47; rw [b47]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e47 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
  · intro p hp d _ hd hmin hne
    by_cases e3 : d = 3
    · subst e3
      obtain rfl : p = 47 := child_inj_multi hS hbal hp h47 (by norm_num) (by norm_num) h3c hd (by norm_num)
      rw [b3, b47]; norm_num
    by_cases e47 : d = 47
    · subst e47
      rw [b47]; exact step_ge (t := 751) (by norm_num) (R47 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
    by_cases e127 : d = 127
    · subst e127
      rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
    exact absurd (bd d e3 e47 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

private theorem kill_p1_41 {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha24 : 24 ≤ a) (h41 : 41 ∈ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have h1600 := core_prime_ge_1600 hc_pow hc_card hbigc
  have h3c : ¬ 3 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h7c : ¬ 7 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 4 / 3 * (42 / 41 * (164 / 162))
    else if p = 41 then 42 / 41 * (164 / 162)
    else if p = 7 then 8 / 7
    else if p = 127 then 128 / 127 * (32258 / 32256)
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = 4 / 3 * (42 / 41 * (164 / 162)) := by simp [β]
  have b41 : β 41 = 42 / 41 * (164 / 162) := by simp [β]
  have b7 : β 7 = 8 / 7 := by simp [β]
  have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
  have bd : ∀ d, d ≠ 3 → d ≠ 41 → d ≠ 7 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
    fun d e3 e41 e7 e127 => by dsimp [β]; rw [if_neg e3, if_neg e41, if_neg e7, if_neg e127]
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e41 : p = 41
    · subst e41; rw [b41]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e41 e7 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
  · intro p hp d _ hd hmin hne
    by_cases e3 : d = 3
    · subst e3
      obtain rfl : p = 41 := child_inj_multi hS hbal hp h41 (by norm_num) (by norm_num) h3c hd (by norm_num)
      rw [b3, b41]; norm_num
    by_cases e41 : d = 41
    · subst e41
      rw [b41]; exact step_ge (t := 163) (by norm_num) (R41 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
    by_cases e7 : d = 7
    · subst e7
      obtain rfl : p = 41 := child_inj_multi hS hbal hp h41 (by norm_num) (by norm_num) h7c hd (by norm_num)
      have := hmin 3 (by norm_num) (by norm_num) (by norm_num)
      omega
    by_cases e127 : d = 127
    · subst e127
      rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
    exact absurd (bd d e3 e41 e7 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

private theorem kill_p1_23 {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha24 : 24 ≤ a) (h23 : 23 ∈ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have h1600 := core_prime_ge_1600 hc_pow hc_card hbigc
  have h3c : ¬ 3 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h7c : ¬ 7 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h13c : ¬ 13 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  by_cases h7 : 7 ∈ S
  · by_cases h13 : 13 ∈ S
    · let β : ℕ → ℚ := fun p =>
        if p = 3 then 4 / 3 * (24 / 23 * (368 / 366))
        else if p = 23 then 24 / 23 * (368 / 366)
        else if p = 7 then 8 / 7 * (14 / 13 * (104 / 102))
        else if p = 13 then 14 / 13 * (104 / 102)
        else if p = 127 then 128 / 127 * (32258 / 32256)
        else ((p : ℚ) + 1) / ((p : ℚ) - 1)
      have b3 : β 3 = 4 / 3 * (24 / 23 * (368 / 366)) := by simp [β]
      have b23 : β 23 = 24 / 23 * (368 / 366) := by simp [β]
      have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 102)) := by simp [β]
      have b13 : β 13 = 14 / 13 * (104 / 102) := by simp [β]
      have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
      have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
      have bd : ∀ d, d ≠ 3 → d ≠ 23 → d ≠ 7 → d ≠ 13 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
        fun d e3 e23 e7 e13 e127 => by dsimp [β]; rw [if_neg e3, if_neg e23, if_neg e7, if_neg e13, if_neg e127]
      have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
        by_cases e23 : p = 23; · subst e23; rw [b23]; norm_num
        by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
        by_cases e13 : p = 13; · subst e13; rw [b13]; norm_num
        by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
        rw [bd p e3 e23 e7 e13 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
      refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
      · intro p hp d _ hd hmin hne
        by_cases e3 : d = 3
        · subst e3
          obtain rfl : p = 23 := child_inj_multi hS hbal hp h23 (by norm_num) (by norm_num) h3c hd (by norm_num)
          rw [b3, b23]; norm_num
        by_cases e23 : d = 23
        · subst e23
          rw [b23]; exact step_ge (t := 367) (by norm_num) (R23 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
        by_cases e7 : d = 7
        · subst e7
          obtain rfl : p = 13 := child_inj_multi hS hbal hp h13 (by norm_num) (by norm_num) h7c hd (by norm_num)
          rw [b7, b13]; norm_num
        by_cases e13 : d = 13
        · subst e13
          have hge : 103 ≤ p := by
            by_cases hp103 : p = 103
            · omega
            · have h11c : ¬ 11 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
              have h17c : ¬ 17 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
              have h43c : ¬ 43 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
              have h1663 := R13_no103 (hS p hp).1 hd
                (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
                (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
                (fun h => by have := hmin 7 (by norm_num) (by norm_num) h; omega)
                (fun h => by have := hmin 11 (by norm_num) (by norm_num) h; omega)
                (fun h => by
                  have h17S := child_mem_S_multi hS hbal hp (by norm_num) (by norm_num) h17c h
                  have := child_inj_multi hS hbal h17S h23 (by norm_num) (by norm_num) h3c (by norm_num) (by norm_num)
                  omega)
                (fun h => by
                  have h43S := child_mem_S_multi hS hbal hp (by norm_num) (by norm_num) h43c h
                  have h11S := child_mem_S_multi hS hbal h43S (by norm_num) (by norm_num) h11c (by norm_num)
                  have := child_inj_multi hS hbal h11S h23 (by norm_num) (by norm_num) h3c (by norm_num) (by norm_num)
                  omega)
                (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h13c hp) hp103
              omega
          rw [b13]; exact step_ge (t := 103) (by norm_num) hge (hB p hp).2 (by norm_num)
        by_cases e127 : d = 127
        · subst e127
          rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
        exact absurd (bd d e3 e23 e7 e13 e127) hne
      · rw [b3, b7, b31, b127]; norm_num
      · rw [b3, b7, b31, b127]; norm_num
    · let β : ℕ → ℚ := fun p =>
        if p = 3 then 4 / 3 * (24 / 23 * (368 / 366))
        else if p = 23 then 24 / 23 * (368 / 366)
        else if p = 7 then 8 / 7 * (224 / 222)
        else if p = 127 then 128 / 127 * (32258 / 32256)
        else ((p : ℚ) + 1) / ((p : ℚ) - 1)
      have b3 : β 3 = 4 / 3 * (24 / 23 * (368 / 366)) := by simp [β]
      have b23 : β 23 = 24 / 23 * (368 / 366) := by simp [β]
      have b7 : β 7 = 8 / 7 * (224 / 222) := by simp [β]
      have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
      have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
      have bd : ∀ d, d ≠ 3 → d ≠ 23 → d ≠ 7 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
        fun d e3 e23 e7 e127 => by dsimp [β]; rw [if_neg e3, if_neg e23, if_neg e7, if_neg e127]
      have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
        by_cases e23 : p = 23; · subst e23; rw [b23]; norm_num
        by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
        by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
        rw [bd p e3 e23 e7 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
      refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
      · intro p hp d _ hd hmin hne
        by_cases e3 : d = 3
        · subst e3
          obtain rfl : p = 23 := child_inj_multi hS hbal hp h23 (by norm_num) (by norm_num) h3c hd (by norm_num)
          rw [b3, b23]; norm_num
        by_cases e23 : d = 23
        · subst e23
          rw [b23]; exact step_ge (t := 367) (by norm_num) (R23 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
        by_cases e7 : d = 7
        · subst e7
          have hge := R7_no13 (hS p hp).1 hd
            (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
            (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
            (fun h => h13 (child_mem_S_multi hS hbal hp (by norm_num) (by norm_num) h13c h))
            (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h7c hp)
            (fun h => h13 (h ▸ hp))
          rw [b7]; exact step_ge (t := 223) (by norm_num) hge (hB p hp).2 (by norm_num)
        by_cases e127 : d = 127
        · subst e127
          rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
        exact absurd (bd d e3 e23 e7 e127) hne
      · rw [b3, b7, b31, b127]; norm_num
      · rw [b3, b7, b31, b127]; norm_num
  · let β : ℕ → ℚ := fun p =>
      if p = 3 then 4 / 3 * (24 / 23 * (368 / 366))
      else if p = 23 then 24 / 23 * (368 / 366)
      else if p = 7 then 1
      else if p = 127 then 128 / 127 * (32258 / 32256)
      else ((p : ℚ) + 1) / ((p : ℚ) - 1)
    have b3 : β 3 = 4 / 3 * (24 / 23 * (368 / 366)) := by simp [β]
    have b23 : β 23 = 24 / 23 * (368 / 366) := by simp [β]
    have b7 : β 7 = 1 := by simp [β]
    have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
    have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
    have bd : ∀ d, d ≠ 3 → d ≠ 23 → d ≠ 7 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
      fun d e3 e23 e7 e127 => by dsimp [β]; rw [if_neg e3, if_neg e23, if_neg e7, if_neg e127]
    have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
      by_cases e23 : p = 23; · subst e23; rw [b23]; norm_num
      by_cases e7 : p = 7; · subst e7; exact absurd hp h7
      by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
      rw [bd p e3 e23 e7 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
    refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
    · intro p hp d hdS hd hmin hne
      by_cases e3 : d = 3
      · subst e3
        obtain rfl : p = 23 := child_inj_multi hS hbal hp h23 (by norm_num) (by norm_num) h3c hd (by norm_num)
        rw [b3, b23]; norm_num
      by_cases e23 : d = 23
      · subst e23
        rw [b23]; exact step_ge (t := 367) (by norm_num) (R23 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
      by_cases e7 : d = 7
      · subst e7; exact absurd hdS h7
      by_cases e127 : d = 127
      · subst e127
        rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
      exact absurd (bd d e3 e23 e7 e127) hne
    · rw [b3, b7, b31, b127]; norm_num
    · rw [b3, b7, b31, b127]; norm_num

private theorem kill_p1_11_ge103_helper {a c p : ℕ} {S : Finset ℕ}
    (hc0 : c ≠ 0) (h1600 : ∀ q ∈ c.primeFactors, 1600 ≤ q)
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (h11 : 11 ∈ S) (hp : p ∈ S) (hd : 13 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 13 ≤ r) : 103 ≤ p := by
  by_cases hp103 : p = 103
  · omega
  · have h3c : ¬ 3 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
    have h13c : ¬ 13 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
    have h17c : ¬ 17 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
    by_cases h43 : 43 ∣ p + 1
    · have h2 := two_dvd_succ_of_prime_ne_two (hS p hp).1 (hS p hp).2.1
      have hle : 1118 ≤ p + 1 := le_of_mul3_dvd (by norm_num) (by norm_num) h2 hd h43
      linarith
    · have h1663 := R13_no103 (hS p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 11 (by norm_num) (by norm_num) h; omega)
        (fun h => by
          have h17S := child_mem_S_multi hS hbal hp (by norm_num) (by norm_num) h17c h
          have := child_inj_multi hS hbal h17S h11 (by norm_num) (by norm_num) h3c (by norm_num) (by norm_num)
          omega)
        h43 (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h13c hp) hp103
      omega

private theorem kill_p1_11 {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha24 : 24 ≤ a) (h11 : 11 ∈ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have h1600 := core_prime_ge_1600 hc_pow hc_card hbigc
  have h3c : ¬ 3 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h7c : ¬ 7 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h11c : ¬ 11 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h13c : ¬ 13 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h31c : ¬ 31 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  by_cases h7 : 7 ∈ S
  · by_cases h13 : 13 ∈ S
    · by_cases h31 : 31 ∈ S
      · by_cases h43 : 43 ∈ S
        · by_cases h61 : 61 ∈ S
          · let β : ℕ → ℚ := fun p =>
              if p = 3 then 4 / 3 * (12 / 11 * (44 / 43 * (3698 / 3696)))
              else if p = 11 then 12 / 11 * (44 / 43 * (3698 / 3696))
              else if p = 43 then 44 / 43 * (3698 / 3696)
              else if p = 7 then 8 / 7 * (14 / 13 * (104 / 102))
              else if p = 13 then 14 / 13 * (104 / 102)
              else if p = 31 then 32 / 31 * (62 / 61 * (488 / 486))
              else if p = 61 then 62 / 61 * (488 / 486)
              else if p = 127 then 128 / 127 * (32258 / 32256)
              else ((p : ℚ) + 1) / ((p : ℚ) - 1)
            have b3 : β 3 = 4 / 3 * (12 / 11 * (44 / 43 * (3698 / 3696))) := by simp [β]
            have b11 : β 11 = 12 / 11 * (44 / 43 * (3698 / 3696)) := by simp [β]
            have b43 : β 43 = 44 / 43 * (3698 / 3696) := by simp [β]
            have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 102)) := by simp [β]
            have b13 : β 13 = 14 / 13 * (104 / 102) := by simp [β]
            have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 486)) := by simp [β]
            have b61 : β 61 = 62 / 61 * (488 / 486) := by simp [β]
            have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
            have bd : ∀ d, d ≠ 3 → d ≠ 11 → d ≠ 43 → d ≠ 7 → d ≠ 13 → d ≠ 31 → d ≠ 61 → d ≠ 127 →
                β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e3 e11 e43 e7 e13 e31 e61 e127 => by
              dsimp [β]; rw [if_neg e3, if_neg e11, if_neg e43, if_neg e7, if_neg e13, if_neg e31, if_neg e61, if_neg e127]
            have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
              intro p hp
              by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
              by_cases e11 : p = 11; · subst e11; rw [b11]; norm_num
              by_cases e43 : p = 43; · subst e43; rw [b43]; norm_num
              by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
              by_cases e13 : p = 13; · subst e13; rw [b13]; norm_num
              by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
              by_cases e61 : p = 61; · subst e61; rw [b61]; norm_num
              by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
              rw [bd p e3 e11 e43 e7 e13 e31 e61 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
            refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
            · intro p hp d _ hd hmin hne
              by_cases e3 : d = 3
              · subst e3
                obtain rfl : p = 11 := child_inj_multi hS hbal hp h11 (by norm_num) (by norm_num) h3c hd (by norm_num)
                rw [b3, b11]; norm_num
              by_cases e11 : d = 11
              · subst e11
                obtain rfl : p = 43 := child_inj_multi hS hbal hp h43 (by norm_num) (by norm_num) h11c hd (by norm_num)
                rw [b11, b43]; norm_num
              by_cases e43 : d = 43
              · subst e43
                rw [b43]; exact step_ge (t := 3697) (by norm_num) (R43 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
              by_cases e7 : d = 7
              · subst e7
                obtain rfl : p = 13 := child_inj_multi hS hbal hp h13 (by norm_num) (by norm_num) h7c hd (by norm_num)
                rw [b7, b13]; norm_num
              by_cases e13 : d = 13
              · subst e13
                rw [b13]; exact step_ge (t := 103) (by norm_num)
                  (kill_p1_11_ge103_helper hc0 h1600 hS hbal h11 hp hd hmin) (hB p hp).2 (by norm_num)
              by_cases e31 : d = 31
              · subst e31
                obtain rfl : p = 61 := child_inj_multi hS hbal hp h61 (by norm_num) (by norm_num) h31c hd (by norm_num)
                rw [b31, b61]; norm_num
              by_cases e61 : d = 61
              · subst e61
                rw [b61]; exact step_ge (t := 487) (by norm_num) (R61 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
              by_cases e127 : d = 127
              · subst e127
                rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
              exact absurd (bd d e3 e11 e43 e7 e13 e31 e61 e127) hne
            · rw [b3, b7, b31, b127]; norm_num
            · rw [b3, b7, b31, b127]; norm_num
          · let β : ℕ → ℚ := fun p =>
              if p = 3 then 4 / 3 * (12 / 11 * (44 / 43 * (3698 / 3696)))
              else if p = 11 then 12 / 11 * (44 / 43 * (3698 / 3696))
              else if p = 43 then 44 / 43 * (3698 / 3696)
              else if p = 7 then 8 / 7 * (14 / 13 * (104 / 102))
              else if p = 13 then 14 / 13 * (104 / 102)
              else if p = 31 then 32 / 31 * (992 / 990)
              else if p = 127 then 128 / 127 * (32258 / 32256)
              else ((p : ℚ) + 1) / ((p : ℚ) - 1)
            have b3 : β 3 = 4 / 3 * (12 / 11 * (44 / 43 * (3698 / 3696))) := by simp [β]
            have b11 : β 11 = 12 / 11 * (44 / 43 * (3698 / 3696)) := by simp [β]
            have b43 : β 43 = 44 / 43 * (3698 / 3696) := by simp [β]
            have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 102)) := by simp [β]
            have b13 : β 13 = 14 / 13 * (104 / 102) := by simp [β]
            have b31 : β 31 = 32 / 31 * (992 / 990) := by simp [β]
            have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
            have bd : ∀ d, d ≠ 3 → d ≠ 11 → d ≠ 43 → d ≠ 7 → d ≠ 13 → d ≠ 31 → d ≠ 127 →
                β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e3 e11 e43 e7 e13 e31 e127 => by
              dsimp [β]; rw [if_neg e3, if_neg e11, if_neg e43, if_neg e7, if_neg e13, if_neg e31, if_neg e127]
            have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
              intro p hp
              by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
              by_cases e11 : p = 11; · subst e11; rw [b11]; norm_num
              by_cases e43 : p = 43; · subst e43; rw [b43]; norm_num
              by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
              by_cases e13 : p = 13; · subst e13; rw [b13]; norm_num
              by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
              by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
              rw [bd p e3 e11 e43 e7 e13 e31 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
            refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
            · intro p hp d _ hd hmin hne
              by_cases e3 : d = 3
              · subst e3
                obtain rfl : p = 11 := child_inj_multi hS hbal hp h11 (by norm_num) (by norm_num) h3c hd (by norm_num)
                rw [b3, b11]; norm_num
              by_cases e11 : d = 11
              · subst e11
                obtain rfl : p = 43 := child_inj_multi hS hbal hp h43 (by norm_num) (by norm_num) h11c hd (by norm_num)
                rw [b11, b43]; norm_num
              by_cases e43 : d = 43
              · subst e43
                rw [b43]; exact step_ge (t := 3697) (by norm_num) (R43 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
              by_cases e7 : d = 7
              · subst e7
                obtain rfl : p = 13 := child_inj_multi hS hbal hp h13 (by norm_num) (by norm_num) h7c hd (by norm_num)
                rw [b7, b13]; norm_num
              by_cases e13 : d = 13
              · subst e13
                rw [b13]; exact step_ge (t := 103) (by norm_num)
                  (kill_p1_11_ge103_helper hc0 h1600 hS hbal h11 hp hd hmin) (hB p hp).2 (by norm_num)
              by_cases e31 : d = 31
              · subst e31
                rw [b31]; exact step_ge (t := 991) (by norm_num)
                  (R31_no61 (hS p hp).1 hd (fun h => h61 (h ▸ hp)) hmin) (hB p hp).2 (by norm_num)
              by_cases e127 : d = 127
              · subst e127
                rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
              exact absurd (bd d e3 e11 e43 e7 e13 e31 e127) hne
            · rw [b3, b7, b31, b127]; norm_num
            · rw [b3, b7, b31, b127]; norm_num
        · let β : ℕ → ℚ := fun p =>
            if p = 3 then 4 / 3 * (12 / 11 * (242 / 240))
            else if p = 11 then 12 / 11 * (242 / 240)
            else if p = 7 then 8 / 7 * (14 / 13 * (104 / 102))
            else if p = 13 then 14 / 13 * (104 / 102)
            else if p = 127 then 128 / 127 * (32258 / 32256)
            else ((p : ℚ) + 1) / ((p : ℚ) - 1)
          have b3 : β 3 = 4 / 3 * (12 / 11 * (242 / 240)) := by simp [β]
          have b11 : β 11 = 12 / 11 * (242 / 240) := by simp [β]
          have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 102)) := by simp [β]
          have b13 : β 13 = 14 / 13 * (104 / 102) := by simp [β]
          have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
          have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
          have bd : ∀ d, d ≠ 3 → d ≠ 11 → d ≠ 7 → d ≠ 13 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
            fun d e3 e11 e7 e13 e127 => by dsimp [β]; rw [if_neg e3, if_neg e11, if_neg e7, if_neg e13, if_neg e127]
          have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
            intro p hp
            by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
            by_cases e11 : p = 11; · subst e11; rw [b11]; norm_num
            by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
            by_cases e13 : p = 13; · subst e13; rw [b13]; norm_num
            by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
            rw [bd p e3 e11 e7 e13 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
          refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
          · intro p hp d _ hd hmin hne
            by_cases e3 : d = 3
            · subst e3
              obtain rfl : p = 11 := child_inj_multi hS hbal hp h11 (by norm_num) (by norm_num) h3c hd (by norm_num)
              rw [b3, b11]; norm_num
            by_cases e11 : d = 11
            · subst e11
              rw [b11]; exact step_ge (t := 241) (by norm_num)
                (R11_no43 (hS p hp).1 hd (fun h => h43 (h ▸ hp)) hmin) (hB p hp).2 (by norm_num)
            by_cases e7 : d = 7
            · subst e7
              obtain rfl : p = 13 := child_inj_multi hS hbal hp h13 (by norm_num) (by norm_num) h7c hd (by norm_num)
              rw [b7, b13]; norm_num
            by_cases e13 : d = 13
            · subst e13
              rw [b13]; exact step_ge (t := 103) (by norm_num)
                (kill_p1_11_ge103_helper hc0 h1600 hS hbal h11 hp hd hmin) (hB p hp).2 (by norm_num)
            by_cases e127 : d = 127
            · subst e127
              rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
            exact absurd (bd d e3 e11 e7 e13 e127) hne
          · rw [b3, b7, b31, b127]; norm_num
          · rw [b3, b7, b31, b127]; norm_num
      · let β : ℕ → ℚ := fun p =>
          if p = 3 then 4 / 3 * (12 / 11 * (44 / 42))
          else if p = 11 then 12 / 11 * (44 / 42)
          else if p = 7 then 8 / 7 * (14 / 13 * (104 / 102))
          else if p = 13 then 14 / 13 * (104 / 102)
          else if p = 31 then 1
          else if p = 127 then 128 / 127 * (32258 / 32256)
          else ((p : ℚ) + 1) / ((p : ℚ) - 1)
        have b3 : β 3 = 4 / 3 * (12 / 11 * (44 / 42)) := by simp [β]
        have b11 : β 11 = 12 / 11 * (44 / 42) := by simp [β]
        have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 102)) := by simp [β]
        have b13 : β 13 = 14 / 13 * (104 / 102) := by simp [β]
        have b31 : β 31 = 1 := by simp [β]
        have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
        have bd : ∀ d, d ≠ 3 → d ≠ 11 → d ≠ 7 → d ≠ 13 → d ≠ 31 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
          fun d e3 e11 e7 e13 e31 e127 => by dsimp [β]; rw [if_neg e3, if_neg e11, if_neg e7, if_neg e13, if_neg e31, if_neg e127]
        have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          intro p hp
          by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
          by_cases e11 : p = 11; · subst e11; rw [b11]; norm_num
          by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
          by_cases e13 : p = 13; · subst e13; rw [b13]; norm_num
          by_cases e31 : p = 31; · subst e31; exact absurd hp h31
          by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
          rw [bd p e3 e11 e7 e13 e31 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
        refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
        · intro p hp d hdS hd hmin hne
          by_cases e3 : d = 3
          · subst e3
            obtain rfl : p = 11 := child_inj_multi hS hbal hp h11 (by norm_num) (by norm_num) h3c hd (by norm_num)
            rw [b3, b11]; norm_num
          by_cases e11 : d = 11
          · subst e11
            rw [b11]; exact step_ge (t := 43) (by norm_num) (R11 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
          by_cases e7 : d = 7
          · subst e7
            obtain rfl : p = 13 := child_inj_multi hS hbal hp h13 (by norm_num) (by norm_num) h7c hd (by norm_num)
            rw [b7, b13]; norm_num
          by_cases e13 : d = 13
          · subst e13
            rw [b13]; exact step_ge (t := 103) (by norm_num)
              (kill_p1_11_ge103_helper hc0 h1600 hS hbal h11 hp hd hmin) (hB p hp).2 (by norm_num)
          by_cases e31 : d = 31
          · subst e31; exact absurd hdS h31
          by_cases e127 : d = 127
          · subst e127
            rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
          exact absurd (bd d e3 e11 e7 e13 e31 e127) hne
        · rw [b3, b7, b31, b127]; norm_num
        · rw [b3, b7, b31, b127]; norm_num
    · let β : ℕ → ℚ := fun p =>
        if p = 3 then 4 / 3 * (12 / 11 * (44 / 42))
        else if p = 11 then 12 / 11 * (44 / 42)
        else if p = 7 then 8 / 7 * (224 / 222)
        else if p = 127 then 128 / 127 * (32258 / 32256)
        else ((p : ℚ) + 1) / ((p : ℚ) - 1)
      have b3 : β 3 = 4 / 3 * (12 / 11 * (44 / 42)) := by simp [β]
      have b11 : β 11 = 12 / 11 * (44 / 42) := by simp [β]
      have b7 : β 7 = 8 / 7 * (224 / 222) := by simp [β]
      have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
      have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
      have bd : ∀ d, d ≠ 3 → d ≠ 11 → d ≠ 7 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
        fun d e3 e11 e7 e127 => by dsimp [β]; rw [if_neg e3, if_neg e11, if_neg e7, if_neg e127]
      have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
        by_cases e11 : p = 11; · subst e11; rw [b11]; norm_num
        by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
        by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
        rw [bd p e3 e11 e7 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
      refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
      · intro p hp d _ hd hmin hne
        by_cases e3 : d = 3
        · subst e3
          obtain rfl : p = 11 := child_inj_multi hS hbal hp h11 (by norm_num) (by norm_num) h3c hd (by norm_num)
          rw [b3, b11]; norm_num
        by_cases e11 : d = 11
        · subst e11
          rw [b11]; exact step_ge (t := 43) (by norm_num) (R11 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
        by_cases e7 : d = 7
        · subst e7
          have hge := R7_no13 (hS p hp).1 hd
            (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
            (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
            (fun h => h13 (child_mem_S_multi hS hbal hp (by norm_num) (by norm_num) h13c h))
            (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h7c hp)
            (fun h => h13 (h ▸ hp))
          rw [b7]; exact step_ge (t := 223) (by norm_num) hge (hB p hp).2 (by norm_num)
        by_cases e127 : d = 127
        · subst e127
          rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
        exact absurd (bd d e3 e11 e7 e127) hne
      · rw [b3, b7, b31, b127]; norm_num
      · rw [b3, b7, b31, b127]; norm_num
  · let β : ℕ → ℚ := fun p =>
      if p = 3 then 4 / 3 * (12 / 11 * (44 / 42))
      else if p = 11 then 12 / 11 * (44 / 42)
      else if p = 7 then 1
      else if p = 127 then 128 / 127 * (32258 / 32256)
      else ((p : ℚ) + 1) / ((p : ℚ) - 1)
    have b3 : β 3 = 4 / 3 * (12 / 11 * (44 / 42)) := by simp [β]
    have b11 : β 11 = 12 / 11 * (44 / 42) := by simp [β]
    have b7 : β 7 = 1 := by simp [β]
    have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
    have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
    have bd : ∀ d, d ≠ 3 → d ≠ 11 → d ≠ 7 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
      fun d e3 e11 e7 e127 => by dsimp [β]; rw [if_neg e3, if_neg e11, if_neg e7, if_neg e127]
    have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
      by_cases e11 : p = 11; · subst e11; rw [b11]; norm_num
      by_cases e7 : p = 7; · subst e7; exact absurd hp h7
      by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
      rw [bd p e3 e11 e7 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
    refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
    · intro p hp d hdS hd hmin hne
      by_cases e3 : d = 3
      · subst e3
        obtain rfl : p = 11 := child_inj_multi hS hbal hp h11 (by norm_num) (by norm_num) h3c hd (by norm_num)
        rw [b3, b11]; norm_num
      by_cases e11 : d = 11
      · subst e11
        rw [b11]; exact step_ge (t := 43) (by norm_num) (R11 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
      by_cases e7 : d = 7
      · subst e7; exact absurd hdS h7
      by_cases e127 : d = 127
      · subst e127
        rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
      exact absurd (bd d e3 e11 e7 e127) hne
    · rw [b3, b7, b31, b127]; norm_num
    · rw [b3, b7, b31, b127]; norm_num

private theorem kill_p1_5_dvd_sigma {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha24 : 24 ≤ a) (h3 : 3 ∈ S) (h5 : 5 ∈ S)
    (h5sig : 5 ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have h1600 := core_prime_ge_1600 hc_pow hc_card hbigc
  have h3c : ¬ 3 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h5c : ¬ 5 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h7c : ¬ 7 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h13c : ¬ 13 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have hno5 : ∀ p ∈ S, ¬ 5 ∣ p + 1 :=
    fun p hp => core_disjoint_child_multi hS hbal (by norm_num) (by norm_num) h5c h5sig hp
  by_cases h7 : 7 ∈ S
  · by_cases h13 : 13 ∈ S
    · have h31 : 31 ∉ S := by
        intro h31
        have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
        have h := S_abund_multi hc0 hS hbal hsub; revert h; decide
      by_cases h103 : 103 ∈ S
      · have h127 : 127 ∉ S := by
          intro h127
          have hsub : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ S := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          have h := S_abund_multi hc0 hS hbal hsub; revert h; decide
        let β : ℕ → ℚ := fun p =>
          if p = 3 then 8 / 5 else if p = 5 then 6 / 5
          else if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822)))
          else if p = 13 then 14 / 13 * (104 / 103 * (824 / 822))
          else if p = 103 then 104 / 103 * (824 / 822)
          else if p = 31 then 1 else if p = 127 then 1
          else ((p : ℚ) + 1) / ((p : ℚ) - 1)
        have b3 : β 3 = 8 / 5 := by simp [β]
        have b5 : β 5 = 6 / 5 := by simp [β]
        have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822))) := by simp [β]
        have b13 : β 13 = 14 / 13 * (104 / 103 * (824 / 822)) := by simp [β]
        have b103 : β 103 = 104 / 103 * (824 / 822) := by simp [β]
        have b31 : β 31 = 1 := by simp [β]
        have b127 : β 127 = 1 := by simp [β]
        have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 7 → d ≠ 13 → d ≠ 103 → d ≠ 31 → d ≠ 127 →
            β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e3 e5 e7 e13 e103 e31 e127 => by
          dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e31, if_neg e127]
        have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          intro p hp
          by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
          by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
          by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
          by_cases e13 : p = 13; · subst e13; rw [b13]; norm_num
          by_cases e103 : p = 103; · subst e103; rw [b103]; norm_num
          by_cases e31 : p = 31; · subst e31; exact absurd hp h31
          by_cases e127 : p = 127; · subst e127; exact absurd hp h127
          rw [bd p e3 e5 e7 e13 e103 e31 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
        refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
        · intro p hp d hdS hd hmin hne
          by_cases e3 : d = 3
          · subst e3
            obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num)
            rw [b3, b5]; norm_num
          by_cases e5 : d = 5; · subst e5; exact absurd hd (hno5 p hp)
          by_cases e7 : d = 7
          · subst e7
            obtain rfl : p = 13 := child_inj_multi hS hbal hp h13 (by norm_num) (by norm_num) h7c hd (by norm_num)
            rw [b7, b13]; norm_num
          by_cases e13 : d = 13
          · subst e13
            obtain rfl : p = 103 := child_inj_multi hS hbal hp h103 (by norm_num) (by norm_num) h13c hd (by norm_num)
            rw [b13, b103]; norm_num
          by_cases e103 : d = 103
          · subst e103
            rw [b103]; exact step_ge (t := 823) (by norm_num) (R103 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
          by_cases e31 : d = 31; · subst e31; exact absurd hdS h31
          by_cases e127 : d = 127; · subst e127; exact absurd hdS h127
          exact absurd (bd d e3 e5 e7 e13 e103 e31 e127) hne
        · rw [b3, b7, b31, b127]; norm_num
        · rw [b3, b7, b31, b127]; norm_num
      · have h17c : ¬ 17 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
        have h43c : ¬ 43 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
        have h11c : ¬ 11 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
        let β : ℕ → ℚ := fun p =>
          if p = 3 then 8 / 5 else if p = 5 then 6 / 5
          else if p = 7 then 8 / 7 * (14 / 13 * (1664 / 1662))
          else if p = 13 then 14 / 13 * (1664 / 1662)
          else if p = 31 then 1
          else if p = 127 then 128 / 127 * (32258 / 32256)
          else ((p : ℚ) + 1) / ((p : ℚ) - 1)
        have b3 : β 3 = 8 / 5 := by simp [β]
        have b5 : β 5 = 6 / 5 := by simp [β]
        have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1662)) := by simp [β]
        have b13 : β 13 = 14 / 13 * (1664 / 1662) := by simp [β]
        have b31 : β 31 = 1 := by simp [β]
        have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
        have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 7 → d ≠ 13 → d ≠ 31 → d ≠ 127 →
            β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e3 e5 e7 e13 e31 e127 => by
          dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e31, if_neg e127]
        have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          intro p hp
          by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
          by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
          by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
          by_cases e13 : p = 13; · subst e13; rw [b13]; norm_num
          by_cases e31 : p = 31; · subst e31; exact absurd hp h31
          by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
          rw [bd p e3 e5 e7 e13 e31 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
        refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
        · intro p hp d hdS hd hmin hne
          by_cases e3 : d = 3
          · subst e3
            obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num)
            rw [b3, b5]; norm_num
          by_cases e5 : d = 5; · subst e5; exact absurd hd (hno5 p hp)
          by_cases e7 : d = 7
          · subst e7
            obtain rfl : p = 13 := child_inj_multi hS hbal hp h13 (by norm_num) (by norm_num) h7c hd (by norm_num)
            rw [b7, b13]; norm_num
          by_cases e13 : d = 13
          · subst e13
            have hge := R13_no103 (hS p hp).1 hd
              (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
              (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
              (fun h => by have := hmin 7 (by norm_num) (by norm_num) h; omega)
              (fun h => by have := hmin 11 (by norm_num) (by norm_num) h; omega)
              (fun h => by
                have h17S := child_mem_S_multi hS hbal hp (by norm_num) (by norm_num) h17c h
                have := child_inj_multi hS hbal h17S h5 (by norm_num) (by norm_num) h3c (by norm_num) (by norm_num)
                omega)
              (fun h => by
                have h43S := child_mem_S_multi hS hbal hp (by norm_num) (by norm_num) h43c h
                have h11S := child_mem_S_multi hS hbal h43S (by norm_num) (by norm_num) h11c (by norm_num)
                have := child_inj_multi hS hbal h11S h5 (by norm_num) (by norm_num) h3c (by norm_num) (by norm_num)
                omega)
              (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h13c hp)
              (fun h => h103 (h ▸ hp))
            rw [b13]; exact step_ge (t := 1663) (by norm_num) hge (hB p hp).2 (by norm_num)
          by_cases e31 : d = 31; · subst e31; exact absurd hdS h31
          by_cases e127 : d = 127
          · subst e127
            rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
          exact absurd (bd d e3 e5 e7 e13 e31 e127) hne
        · rw [b3, b7, b31, b127]; norm_num
        · rw [b3, b7, b31, b127]; norm_num
    · let β : ℕ → ℚ := fun p =>
        if p = 3 then 8 / 5 else if p = 5 then 6 / 5
        else if p = 7 then 8 / 7 * (224 / 222)
        else if p = 127 then 128 / 127 * (32258 / 32256)
        else ((p : ℚ) + 1) / ((p : ℚ) - 1)
      have b3 : β 3 = 8 / 5 := by simp [β]
      have b5 : β 5 = 6 / 5 := by simp [β]
      have b7 : β 7 = 8 / 7 * (224 / 222) := by simp [β]
      have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
      have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
      have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 7 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
        fun d e3 e5 e7 e127 => by dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e7, if_neg e127]
      have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
        by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
        by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
        by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
        rw [bd p e3 e5 e7 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
      refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
      · intro p hp d _ hd hmin hne
        by_cases e3 : d = 3
        · subst e3
          obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num)
          rw [b3, b5]; norm_num
        by_cases e5 : d = 5; · subst e5; exact absurd hd (hno5 p hp)
        by_cases e7 : d = 7
        · subst e7
          have hge := R7_no13 (hS p hp).1 hd
            (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
            (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
            (fun h => h13 (child_mem_S_multi hS hbal hp (by norm_num) (by norm_num) h13c h))
            (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h7c hp)
            (fun h => h13 (h ▸ hp))
          rw [b7]; exact step_ge (t := 223) (by norm_num) hge (hB p hp).2 (by norm_num)
        by_cases e127 : d = 127
        · subst e127
          rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
        exact absurd (bd d e3 e5 e7 e127) hne
      · rw [b3, b7, b31, b127]; norm_num
      · rw [b3, b7, b31, b127]; norm_num
  · let β : ℕ → ℚ := fun p =>
      if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then 1
      else if p = 127 then 128 / 127 * (32258 / 32256)
      else ((p : ℚ) + 1) / ((p : ℚ) - 1)
    have b3 : β 3 = 8 / 5 := by simp [β]
    have b5 : β 5 = 6 / 5 := by simp [β]
    have b7 : β 7 = 1 := by simp [β]
    have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
    have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
    have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 7 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
      fun d e3 e5 e7 e127 => by dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e7, if_neg e127]
    have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
      by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
      by_cases e7 : p = 7; · subst e7; exact absurd hp h7
      by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
      rw [bd p e3 e5 e7 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
    refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
    · intro p hp d hdS hd hmin hne
      by_cases e3 : d = 3
      · subst e3
        obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num)
        rw [b3, b5]; norm_num
      by_cases e5 : d = 5; · subst e5; exact absurd hd (hno5 p hp)
      by_cases e7 : d = 7; · subst e7; exact absurd hdS h7
      by_cases e127 : d = 127
      · subst e127
        rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
      exact absurd (bd d e3 e5 e7 e127) hne
    · rw [b3, b7, b31, b127]; norm_num
    · rw [b3, b7, b31, b127]; norm_num

end ClosedBranchesPart1

section ClosedBranchesPart2

private theorem R7_no223_sf67 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (hnd2 : ¬ 7 ^ 2 ∣ p + 1)
    (hne13 : p ≠ 13) (hne223 : p ≠ 223)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 7 → r ≠ 61 → r ∣ p + 1 → 67 ≤ r) : 853 ≤ p := by
  by_cases h61 : 61 ∣ p + 1
  · have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
    have hle : 854 ≤ p + 1 := le_of_mul3_dvd (by norm_num) (by norm_num) h2 hd h61
    linarith
  · by_contra hlt
    have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
    rcases child_cases_ge (by omega) h2 (by norm_num) (by norm_num) hd hnd2
      (fun r hr hr2 hr7 hrN => hmin r hr hr2 hr7 (fun h => h61 (h ▸ hrN)) hrN) with ⟨i, hi⟩ | h
    · have hi7 : i < 7 := by
        by_contra hc; have : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
      interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;>
        first | exact hne13 rfl | exact hne223 rfl | norm_num at hp
    · omega

private theorem kill_p1_5_no7 {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha24 : 24 ≤ a) (h5 : 5 ∈ S) (h7 : 7 ∉ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have h1600 := core_prime_ge_1600 hc_pow hc_card hbigc
  have h3c : ¬ 3 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h5c : ¬ 5 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 4 / 3 * (6 / 5 * (20 / 18))
    else if p = 5 then 6 / 5 * (20 / 18)
    else if p = 7 then 1
    else if p = 127 then 128 / 127 * (32258 / 32256)
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 18)) := by simp [β]
  have b5 : β 5 = 6 / 5 * (20 / 18) := by simp [β]
  have b7 : β 7 = 1 := by simp [β]
  have b31 : β 31 = 16 / 15 := by dsimp [β]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
  have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 7 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
    fun d e3 e5 e7 e127 => by dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e7, if_neg e127]
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7; · subst e7; exact absurd hp h7
    by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e7 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
  · intro p hp d hdS hd hmin hne
    by_cases e3 : d = 3
    · subst e3
      obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num)
      rw [b3, b5]; norm_num
    by_cases e5 : d = 5
    · subst e5
      have hge := R5_base (hS p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
        (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h5c hp)
      rw [b5]; exact step_ge (t := 19) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : d = 7; · subst e7; exact absurd hdS h7
    by_cases e127 : d = 127
    · subst e127
      rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
    exact absurd (bd d e3 e5 e7 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

private theorem kill_p1_5_no13_no19_deep {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha24 : 24 ≤ a) (h3 : 3 ∈ S) (h5 : 5 ∈ S) (h7 : 7 ∈ S)
    (h13 : 13 ∉ S)
    (h31 : 31 ∈ S) (h61 : 61 ∈ S) (h79 : 79 ∈ S) (h127 : 127 ∈ S) (h157 : 157 ∈ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have h1600 := core_prime_ge_1600 hc_pow hc_card hbigc
  have h3c : ¬ 3 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h5c : ¬ 5 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h7c : ¬ 7 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h31c : ¬ 31 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h61c : ¬ 61 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h79c : ¬ 79 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h157c : ¬ 157 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have hT8 : ({3, 5, 7, 31, 61, 79, 127, 157} : Finset ℕ) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hextra67 : ∀ q ∈ S, q ∉ ({3, 5, 7, 31, 61, 79, 127, 157} : Finset ℕ) → 67 ≤ q := by
    intro q hq hqT
    have hab := extra_prime_bound_of_abund hc0 hS hbal hT8 hq hqT
    have hP1 : ∏ p ∈ ({3, 5, 7, 31, 61, 79, 127, 157} : Finset ℕ), (p + 1) = 4 * 6 * 8 * 32 * 62 * 80 * 128 * 158 := by decide
    have hP2 : ∏ p ∈ ({3, 5, 7, 31, 61, 79, 127, 157} : Finset ℕ), p = 3 * 5 * 7 * 31 * 61 * 79 * 127 * 157 := by decide
    rw [hP1, hP2] at hab
    omega
  have h7_ge853 : ∀ p ∈ S, 7 ∣ p + 1 → 223 ∉ S →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 7 ≤ r) → 853 ≤ p := by
    intro p hp hd h223 hmin
    refine R7_no223_sf67 (hS p hp).1 hd
      (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h7c hp)
      (fun h => h13 (h ▸ hp)) (fun h => h223 (h ▸ hp)) ?_
    intro r hr hr2 hr7 hr61 hrN
    by_cases hrc : r ∣ c
    · have := h1600 r (Nat.mem_primeFactors.mpr ⟨hr, hrc, hc0⟩); omega
    · have hrS : r ∈ S := child_mem_S_multi hS hbal hp hr hr2 hrc hrN
      by_cases hrT : r ∈ ({3, 5, 7, 31, 61, 79, 127, 157} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hrT
        rcases hrT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have := hmin 3 (by norm_num) (by norm_num) hrN; omega
        · have := hmin 5 (by norm_num) (by norm_num) hrN; omega
        · exact absurd rfl hr7
        · obtain rfl : p = 61 := child_inj_multi hS hbal hp h61 (by norm_num) (by norm_num) h31c hrN (by norm_num)
          norm_num at hd
        · exact absurd rfl hr61
        · omega
        · omega
        · omega
      · exact hextra67 r hrS hrT
  by_cases h313 : 313 ∈ S
  · by_cases h223 : 223 ∈ S
    · by_cases h487 : 487 ∈ S
      · let β : ℕ → ℚ := fun p =>
          if p = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502)))))
          else if p = 5 then 6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))))
          else if p = 79 then 80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502)))
          else if p = 157 then 158 / 157 * (314 / 313 * (2504 / 2502))
          else if p = 313 then 314 / 313 * (2504 / 2502)
          else if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1782))
          else if p = 223 then 224 / 223 * (1784 / 1782)
          else if p = 31 then 32 / 31 * (62 / 61 * (488 / 487 * (15584 / 15582)))
          else if p = 61 then 62 / 61 * (488 / 487 * (15584 / 15582))
          else if p = 487 then 488 / 487 * (15584 / 15582)
          else if p = 127 then 128 / 127 * (32258 / 32256)
          else ((p : ℚ) + 1) / ((p : ℚ) - 1)
        have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))))) := by simp [β]
        have b5 : β 5 = 6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502)))) := by simp [β]
        have b79 : β 79 = 80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))) := by simp [β]
        have b157 : β 157 = 158 / 157 * (314 / 313 * (2504 / 2502)) := by simp [β]
        have b313 : β 313 = 314 / 313 * (2504 / 2502) := by simp [β]
        have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1782)) := by simp [β]
        have b223 : β 223 = 224 / 223 * (1784 / 1782) := by simp [β]
        have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 487 * (15584 / 15582))) := by simp [β]
        have b61 : β 61 = 62 / 61 * (488 / 487 * (15584 / 15582)) := by simp [β]
        have b487 : β 487 = 488 / 487 * (15584 / 15582) := by simp [β]
        have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
        have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 79 → d ≠ 157 → d ≠ 313 → d ≠ 7 → d ≠ 223 →
            d ≠ 31 → d ≠ 61 → d ≠ 487 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
          fun d e3 e5 e79 e157 e313 e7 e223 e31 e61 e487 e127 => by
            dsimp [β]
            rw [if_neg e3, if_neg e5, if_neg e79, if_neg e157, if_neg e313, if_neg e7, if_neg e223,
              if_neg e31, if_neg e61, if_neg e487, if_neg e127]
        have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          intro p hp
          by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
          by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
          by_cases e79 : p = 79; · subst e79; rw [b79]; norm_num
          by_cases e157 : p = 157; · subst e157; rw [b157]; norm_num
          by_cases e313 : p = 313; · subst e313; rw [b313]; norm_num
          by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
          by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
          by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
          by_cases e61 : p = 61; · subst e61; rw [b61]; norm_num
          by_cases e487 : p = 487; · subst e487; rw [b487]; norm_num
          by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
          rw [bd p e3 e5 e79 e157 e313 e7 e223 e31 e61 e487 e127]
          exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
        refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
        · intro p hp d _ hd hmin hne
          by_cases e3 : d = 3
          · subst e3; obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num); rw [b3, b5]; norm_num
          by_cases e5 : d = 5
          · subst e5; obtain rfl : p = 79 := child_inj_multi hS hbal hp h79 (by norm_num) (by norm_num) h5c hd (by norm_num); rw [b5, b79]; norm_num
          by_cases e79 : d = 79
          · subst e79; obtain rfl : p = 157 := child_inj_multi hS hbal hp h157 (by norm_num) (by norm_num) h79c hd (by norm_num); rw [b79, b157]; norm_num
          by_cases e157 : d = 157
          · subst e157; obtain rfl : p = 313 := child_inj_multi hS hbal hp h313 (by norm_num) (by norm_num) h157c hd (by norm_num); rw [b157, b313]; norm_num
          by_cases e313 : d = 313
          · subst e313; rw [b313]; exact step_ge (t := 2503) (by norm_num) (R313 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
          by_cases e7 : d = 7
          · subst e7; obtain rfl : p = 223 := child_inj_multi hS hbal hp h223 (by norm_num) (by norm_num) h7c hd (by norm_num); rw [b7, b223]; norm_num
          by_cases e223 : d = 223
          · subst e223; rw [b223]; exact step_ge (t := 1783) (by norm_num) (R223 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
          by_cases e31 : d = 31
          · subst e31; obtain rfl : p = 61 := child_inj_multi hS hbal hp h61 (by norm_num) (by norm_num) h31c hd (by norm_num); rw [b31, b61]; norm_num
          by_cases e61 : d = 61
          · subst e61; obtain rfl : p = 487 := child_inj_multi hS hbal hp h487 (by norm_num) (by norm_num) h61c hd (by norm_num); rw [b61, b487]; norm_num
          by_cases e487 : d = 487
          · subst e487; rw [b487]; exact step_ge (t := 15583) (by norm_num) (R487 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
          by_cases e127 : d = 127
          · subst e127; rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
          exact absurd (bd d e3 e5 e79 e157 e313 e7 e223 e31 e61 e487 e127) hne
        · rw [b3, b7, b31, b127]; norm_num
        · rw [b3, b7, b31, b127]; norm_num
      · let β : ℕ → ℚ := fun p =>
          if p = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502)))))
          else if p = 5 then 6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))))
          else if p = 79 then 80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502)))
          else if p = 157 then 158 / 157 * (314 / 313 * (2504 / 2502))
          else if p = 313 then 314 / 313 * (2504 / 2502)
          else if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1782))
          else if p = 223 then 224 / 223 * (1784 / 1782)
          else if p = 31 then 32 / 31 * (62 / 61 * (1952 / 1950))
          else if p = 61 then 62 / 61 * (1952 / 1950)
          else if p = 127 then 128 / 127 * (32258 / 32256)
          else ((p : ℚ) + 1) / ((p : ℚ) - 1)
        have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))))) := by simp [β]
        have b5 : β 5 = 6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502)))) := by simp [β]
        have b79 : β 79 = 80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))) := by simp [β]
        have b157 : β 157 = 158 / 157 * (314 / 313 * (2504 / 2502)) := by simp [β]
        have b313 : β 313 = 314 / 313 * (2504 / 2502) := by simp [β]
        have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1782)) := by simp [β]
        have b223 : β 223 = 224 / 223 * (1784 / 1782) := by simp [β]
        have b31 : β 31 = 32 / 31 * (62 / 61 * (1952 / 1950)) := by simp [β]
        have b61 : β 61 = 62 / 61 * (1952 / 1950) := by simp [β]
        have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
        have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 79 → d ≠ 157 → d ≠ 313 → d ≠ 7 → d ≠ 223 →
            d ≠ 31 → d ≠ 61 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
          fun d e3 e5 e79 e157 e313 e7 e223 e31 e61 e127 => by
            dsimp [β]
            rw [if_neg e3, if_neg e5, if_neg e79, if_neg e157, if_neg e313, if_neg e7, if_neg e223,
              if_neg e31, if_neg e61, if_neg e127]
        have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          intro p hp
          by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
          by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
          by_cases e79 : p = 79; · subst e79; rw [b79]; norm_num
          by_cases e157 : p = 157; · subst e157; rw [b157]; norm_num
          by_cases e313 : p = 313; · subst e313; rw [b313]; norm_num
          by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
          by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
          by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
          by_cases e61 : p = 61; · subst e61; rw [b61]; norm_num
          by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
          rw [bd p e3 e5 e79 e157 e313 e7 e223 e31 e61 e127]
          exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
        refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
        · intro p hp d _ hd hmin hne
          by_cases e3 : d = 3
          · subst e3; obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num); rw [b3, b5]; norm_num
          by_cases e5 : d = 5
          · subst e5; obtain rfl : p = 79 := child_inj_multi hS hbal hp h79 (by norm_num) (by norm_num) h5c hd (by norm_num); rw [b5, b79]; norm_num
          by_cases e79 : d = 79
          · subst e79; obtain rfl : p = 157 := child_inj_multi hS hbal hp h157 (by norm_num) (by norm_num) h79c hd (by norm_num); rw [b79, b157]; norm_num
          by_cases e157 : d = 157
          · subst e157; obtain rfl : p = 313 := child_inj_multi hS hbal hp h313 (by norm_num) (by norm_num) h157c hd (by norm_num); rw [b157, b313]; norm_num
          by_cases e313 : d = 313
          · subst e313; rw [b313]; exact step_ge (t := 2503) (by norm_num) (R313 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
          by_cases e7 : d = 7
          · subst e7; obtain rfl : p = 223 := child_inj_multi hS hbal hp h223 (by norm_num) (by norm_num) h7c hd (by norm_num); rw [b7, b223]; norm_num
          by_cases e223 : d = 223
          · subst e223; rw [b223]; exact step_ge (t := 1783) (by norm_num) (R223 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
          by_cases e31 : d = 31
          · subst e31; obtain rfl : p = 61 := child_inj_multi hS hbal hp h61 (by norm_num) (by norm_num) h31c hd (by norm_num); rw [b31, b61]; norm_num
          by_cases e61 : d = 61
          · subst e61; rw [b61]; exact step_ge (t := 1951) (by norm_num) (R61_no487 (hS p hp).1 hd (fun h => h487 (h ▸ hp)) hmin) (hB p hp).2 (by norm_num)
          by_cases e127 : d = 127
          · subst e127; rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
          exact absurd (bd d e3 e5 e79 e157 e313 e7 e223 e31 e61 e127) hne
        · rw [b3, b7, b31, b127]; norm_num
        · rw [b3, b7, b31, b127]; norm_num
    · let β : ℕ → ℚ := fun p =>
        if p = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502)))))
        else if p = 5 then 6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))))
        else if p = 79 then 80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502)))
        else if p = 157 then 158 / 157 * (314 / 313 * (2504 / 2502))
        else if p = 313 then 314 / 313 * (2504 / 2502)
        else if p = 7 then 8 / 7 * (854 / 852)
        else if p = 31 then 32 / 31 * (62 / 61 * (488 / 486))
        else if p = 61 then 62 / 61 * (488 / 486)
        else if p = 127 then 128 / 127 * (32258 / 32256)
        else ((p : ℚ) + 1) / ((p : ℚ) - 1)
      have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))))) := by simp [β]
      have b5 : β 5 = 6 / 5 * (80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502)))) := by simp [β]
      have b79 : β 79 = 80 / 79 * (158 / 157 * (314 / 313 * (2504 / 2502))) := by simp [β]
      have b157 : β 157 = 158 / 157 * (314 / 313 * (2504 / 2502)) := by simp [β]
      have b313 : β 313 = 314 / 313 * (2504 / 2502) := by simp [β]
      have b7 : β 7 = 8 / 7 * (854 / 852) := by simp [β]
      have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 486)) := by simp [β]
      have b61 : β 61 = 62 / 61 * (488 / 486) := by simp [β]
      have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
      have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 79 → d ≠ 157 → d ≠ 313 → d ≠ 7 →
          d ≠ 31 → d ≠ 61 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
        fun d e3 e5 e79 e157 e313 e7 e31 e61 e127 => by
          dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e79, if_neg e157, if_neg e313, if_neg e7, if_neg e31, if_neg e61, if_neg e127]
      have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
        by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
        by_cases e79 : p = 79; · subst e79; rw [b79]; norm_num
        by_cases e157 : p = 157; · subst e157; rw [b157]; norm_num
        by_cases e313 : p = 313; · subst e313; rw [b313]; norm_num
        by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
        by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
        by_cases e61 : p = 61; · subst e61; rw [b61]; norm_num
        by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
        rw [bd p e3 e5 e79 e157 e313 e7 e31 e61 e127]
        exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
      refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
      · intro p hp d _ hd hmin hne
        by_cases e3 : d = 3
        · subst e3; obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num); rw [b3, b5]; norm_num
        by_cases e5 : d = 5
        · subst e5; obtain rfl : p = 79 := child_inj_multi hS hbal hp h79 (by norm_num) (by norm_num) h5c hd (by norm_num); rw [b5, b79]; norm_num
        by_cases e79 : d = 79
        · subst e79; obtain rfl : p = 157 := child_inj_multi hS hbal hp h157 (by norm_num) (by norm_num) h79c hd (by norm_num); rw [b79, b157]; norm_num
        by_cases e157 : d = 157
        · subst e157; obtain rfl : p = 313 := child_inj_multi hS hbal hp h313 (by norm_num) (by norm_num) h157c hd (by norm_num); rw [b157, b313]; norm_num
        by_cases e313 : d = 313
        · subst e313; rw [b313]; exact step_ge (t := 2503) (by norm_num) (R313 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
        by_cases e7 : d = 7
        · subst e7; rw [b7]; exact step_ge (t := 853) (by norm_num) (h7_ge853 p hp hd h223 hmin) (hB p hp).2 (by norm_num)
        by_cases e31 : d = 31
        · subst e31; obtain rfl : p = 61 := child_inj_multi hS hbal hp h61 (by norm_num) (by norm_num) h31c hd (by norm_num); rw [b31, b61]; norm_num
        by_cases e61 : d = 61
        · subst e61; rw [b61]; exact step_ge (t := 487) (by norm_num) (R61 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
        by_cases e127 : d = 127
        · subst e127; rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
        exact absurd (bd d e3 e5 e79 e157 e313 e7 e31 e61 e127) hne
      · rw [b3, b7, b31, b127]; norm_num
      · rw [b3, b7, b31, b127]; norm_num
  · by_cases h223 : 223 ∈ S
    · let β : ℕ → ℚ := fun p =>
        if p = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (1256 / 1254))))
        else if p = 5 then 6 / 5 * (80 / 79 * (158 / 157 * (1256 / 1254)))
        else if p = 79 then 80 / 79 * (158 / 157 * (1256 / 1254))
        else if p = 157 then 158 / 157 * (1256 / 1254)
        else if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1782))
        else if p = 223 then 224 / 223 * (1784 / 1782)
        else if p = 31 then 32 / 31 * (62 / 61 * (488 / 486))
        else if p = 61 then 62 / 61 * (488 / 486)
        else if p = 127 then 128 / 127 * (32258 / 32256)
        else ((p : ℚ) + 1) / ((p : ℚ) - 1)
      have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (1256 / 1254)))) := by simp [β]
      have b5 : β 5 = 6 / 5 * (80 / 79 * (158 / 157 * (1256 / 1254))) := by simp [β]
      have b79 : β 79 = 80 / 79 * (158 / 157 * (1256 / 1254)) := by simp [β]
      have b157 : β 157 = 158 / 157 * (1256 / 1254) := by simp [β]
      have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1782)) := by simp [β]
      have b223 : β 223 = 224 / 223 * (1784 / 1782) := by simp [β]
      have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 486)) := by simp [β]
      have b61 : β 61 = 62 / 61 * (488 / 486) := by simp [β]
      have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
      have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 79 → d ≠ 157 → d ≠ 7 → d ≠ 223 →
          d ≠ 31 → d ≠ 61 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
        fun d e3 e5 e79 e157 e7 e223 e31 e61 e127 => by
          dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e79, if_neg e157, if_neg e7, if_neg e223, if_neg e31, if_neg e61, if_neg e127]
      have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
        by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
        by_cases e79 : p = 79; · subst e79; rw [b79]; norm_num
        by_cases e157 : p = 157; · subst e157; rw [b157]; norm_num
        by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
        by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
        by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
        by_cases e61 : p = 61; · subst e61; rw [b61]; norm_num
        by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
        rw [bd p e3 e5 e79 e157 e7 e223 e31 e61 e127]
        exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
      refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
      · intro p hp d _ hd hmin hne
        by_cases e3 : d = 3
        · subst e3; obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num); rw [b3, b5]; norm_num
        by_cases e5 : d = 5
        · subst e5; obtain rfl : p = 79 := child_inj_multi hS hbal hp h79 (by norm_num) (by norm_num) h5c hd (by norm_num); rw [b5, b79]; norm_num
        by_cases e79 : d = 79
        · subst e79; obtain rfl : p = 157 := child_inj_multi hS hbal hp h157 (by norm_num) (by norm_num) h79c hd (by norm_num); rw [b79, b157]; norm_num
        by_cases e157 : d = 157
        · subst e157; rw [b157]; exact step_ge (t := 1255) (by norm_num) (R157_no313 (hS p hp).1 hd (fun h => h313 (h ▸ hp)) hmin) (hB p hp).2 (by norm_num)
        by_cases e7 : d = 7
        · subst e7; obtain rfl : p = 223 := child_inj_multi hS hbal hp h223 (by norm_num) (by norm_num) h7c hd (by norm_num); rw [b7, b223]; norm_num
        by_cases e223 : d = 223
        · subst e223; rw [b223]; exact step_ge (t := 1783) (by norm_num) (R223 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
        by_cases e31 : d = 31
        · subst e31; obtain rfl : p = 61 := child_inj_multi hS hbal hp h61 (by norm_num) (by norm_num) h31c hd (by norm_num); rw [b31, b61]; norm_num
        by_cases e61 : d = 61
        · subst e61; rw [b61]; exact step_ge (t := 487) (by norm_num) (R61 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
        by_cases e127 : d = 127
        · subst e127; rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
        exact absurd (bd d e3 e5 e79 e157 e7 e223 e31 e61 e127) hne
      · rw [b3, b7, b31, b127]; norm_num
      · rw [b3, b7, b31, b127]; norm_num
    · let β : ℕ → ℚ := fun p =>
        if p = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (1256 / 1254))))
        else if p = 5 then 6 / 5 * (80 / 79 * (158 / 157 * (1256 / 1254)))
        else if p = 79 then 80 / 79 * (158 / 157 * (1256 / 1254))
        else if p = 157 then 158 / 157 * (1256 / 1254)
        else if p = 7 then 8 / 7 * (854 / 852)
        else if p = 31 then 32 / 31 * (62 / 61 * (488 / 486))
        else if p = 61 then 62 / 61 * (488 / 486)
        else if p = 127 then 128 / 127 * (32258 / 32256)
        else ((p : ℚ) + 1) / ((p : ℚ) - 1)
      have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (158 / 157 * (1256 / 1254)))) := by simp [β]
      have b5 : β 5 = 6 / 5 * (80 / 79 * (158 / 157 * (1256 / 1254))) := by simp [β]
      have b79 : β 79 = 80 / 79 * (158 / 157 * (1256 / 1254)) := by simp [β]
      have b157 : β 157 = 158 / 157 * (1256 / 1254) := by simp [β]
      have b7 : β 7 = 8 / 7 * (854 / 852) := by simp [β]
      have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 486)) := by simp [β]
      have b61 : β 61 = 62 / 61 * (488 / 486) := by simp [β]
      have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
      have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 79 → d ≠ 157 → d ≠ 7 →
          d ≠ 31 → d ≠ 61 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
        fun d e3 e5 e79 e157 e7 e31 e61 e127 => by
          dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e79, if_neg e157, if_neg e7, if_neg e31, if_neg e61, if_neg e127]
      have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
        by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
        by_cases e79 : p = 79; · subst e79; rw [b79]; norm_num
        by_cases e157 : p = 157; · subst e157; rw [b157]; norm_num
        by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
        by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
        by_cases e61 : p = 61; · subst e61; rw [b61]; norm_num
        by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
        rw [bd p e3 e5 e79 e157 e7 e31 e61 e127]
        exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
      refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
      · intro p hp d _ hd hmin hne
        by_cases e3 : d = 3
        · subst e3; obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num); rw [b3, b5]; norm_num
        by_cases e5 : d = 5
        · subst e5; obtain rfl : p = 79 := child_inj_multi hS hbal hp h79 (by norm_num) (by norm_num) h5c hd (by norm_num); rw [b5, b79]; norm_num
        by_cases e79 : d = 79
        · subst e79; obtain rfl : p = 157 := child_inj_multi hS hbal hp h157 (by norm_num) (by norm_num) h79c hd (by norm_num); rw [b79, b157]; norm_num
        by_cases e157 : d = 157
        · subst e157; rw [b157]; exact step_ge (t := 1255) (by norm_num) (R157_no313 (hS p hp).1 hd (fun h => h313 (h ▸ hp)) hmin) (hB p hp).2 (by norm_num)
        by_cases e7 : d = 7
        · subst e7; rw [b7]; exact step_ge (t := 853) (by norm_num) (h7_ge853 p hp hd h223 hmin) (hB p hp).2 (by norm_num)
        by_cases e31 : d = 31
        · subst e31; obtain rfl : p = 61 := child_inj_multi hS hbal hp h61 (by norm_num) (by norm_num) h31c hd (by norm_num); rw [b31, b61]; norm_num
        by_cases e61 : d = 61
        · subst e61; rw [b61]; exact step_ge (t := 487) (by norm_num) (R61 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
        by_cases e127 : d = 127
        · subst e127; rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
        exact absurd (bd d e3 e5 e79 e157 e7 e31 e61 e127) hne
      · rw [b3, b7, b31, b127]; norm_num
      · rw [b3, b7, b31, b127]; norm_num

private theorem kill_p1_5_no13_no19 {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha24 : 24 ≤ a) (h3 : 3 ∈ S) (h5 : 5 ∈ S) (h7 : 7 ∈ S)
    (h13 : 13 ∉ S) (h19 : 19 ∉ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have h1600 := core_prime_ge_1600 hc_pow hc_card hbigc
  have h3c : ¬ 3 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h5c : ¬ 5 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h7c : ¬ 7 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h11c : ¬ 11 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h13c : ¬ 13 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h31c : ¬ 31 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h7_ge223 : ∀ p ∈ S, 7 ∣ p + 1 → (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 7 ≤ r) → 223 ≤ p :=
    fun p hp hd hmin => R7_no13 (hS p hp).1 hd
      (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
      (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
      (fun h => h13 (child_mem_S_multi hS hbal hp (by norm_num) (by norm_num) h13c h))
      (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h7c hp)
      (fun h => h13 (h ▸ hp))
  have h5_ge79 : ∀ p ∈ S, 5 ∣ p + 1 → (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 5 ≤ r) → 79 ≤ p :=
    fun p hp hd hmin => R5_no19 (hS p hp).1 hd
      (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
      (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h5c hp)
      (fun h => h19 (h ▸ hp))
  by_cases h31 : 31 ∈ S
  · by_cases h61 : 61 ∈ S
    · by_cases h79 : 79 ∈ S
      · by_cases h127 : 127 ∈ S
        · by_cases h157 : 157 ∈ S
          · exact kill_p1_5_no13_no19_deep hc_odd hc_pow hc_card hbigc ha24 h3 h5 h7 h13 h31 h61 h79 h127 h157 hS hbal
          · let β : ℕ → ℚ := fun p =>
              if p = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (632 / 630)))
              else if p = 5 then 6 / 5 * (80 / 79 * (632 / 630))
              else if p = 79 then 80 / 79 * (632 / 630)
              else if p = 7 then 8 / 7 * (224 / 222)
              else if p = 31 then 32 / 31 * (62 / 61 * (488 / 486))
              else if p = 61 then 62 / 61 * (488 / 486)
              else if p = 127 then 128 / 127 * (32258 / 32256)
              else ((p : ℚ) + 1) / ((p : ℚ) - 1)
            have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (632 / 630))) := by simp [β]
            have b5 : β 5 = 6 / 5 * (80 / 79 * (632 / 630)) := by simp [β]
            have b79 : β 79 = 80 / 79 * (632 / 630) := by simp [β]
            have b7 : β 7 = 8 / 7 * (224 / 222) := by simp [β]
            have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 486)) := by simp [β]
            have b61 : β 61 = 62 / 61 * (488 / 486) := by simp [β]
            have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
            have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 79 → d ≠ 7 → d ≠ 31 → d ≠ 61 → d ≠ 127 →
                β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e3 e5 e79 e7 e31 e61 e127 => by
              dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e79, if_neg e7, if_neg e31, if_neg e61, if_neg e127]
            have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
              intro p hp
              by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
              by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
              by_cases e79 : p = 79; · subst e79; rw [b79]; norm_num
              by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
              by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
              by_cases e61 : p = 61; · subst e61; rw [b61]; norm_num
              by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
              rw [bd p e3 e5 e79 e7 e31 e61 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
            refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
            · intro p hp d _ hd hmin hne
              by_cases e3 : d = 3
              · subst e3; obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num); rw [b3, b5]; norm_num
              by_cases e5 : d = 5
              · subst e5; obtain rfl : p = 79 := child_inj_multi hS hbal hp h79 (by norm_num) (by norm_num) h5c hd (by norm_num); rw [b5, b79]; norm_num
              by_cases e79 : d = 79
              · subst e79; rw [b79]; exact step_ge (t := 631) (by norm_num) (R79_no157 (hS p hp).1 hd (fun h => h157 (h ▸ hp)) hmin) (hB p hp).2 (by norm_num)
              by_cases e7 : d = 7
              · subst e7; rw [b7]; exact step_ge (t := 223) (by norm_num) (h7_ge223 p hp hd hmin) (hB p hp).2 (by norm_num)
              by_cases e31 : d = 31
              · subst e31; obtain rfl : p = 61 := child_inj_multi hS hbal hp h61 (by norm_num) (by norm_num) h31c hd (by norm_num); rw [b31, b61]; norm_num
              by_cases e61 : d = 61
              · subst e61; rw [b61]; exact step_ge (t := 487) (by norm_num) (R61 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
              by_cases e127 : d = 127
              · subst e127; rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
              exact absurd (bd d e3 e5 e79 e7 e31 e61 e127) hne
            · rw [b3, b7, b31, b127]; norm_num
            · rw [b3, b7, b31, b127]; norm_num
        · let β : ℕ → ℚ := fun p =>
            if p = 3 then 4 / 3 * (6 / 5 * (80 / 79 * (158 / 156)))
            else if p = 5 then 6 / 5 * (80 / 79 * (158 / 156))
            else if p = 79 then 80 / 79 * (158 / 156)
            else if p = 7 then 8 / 7 * (224 / 222)
            else if p = 31 then 32 / 31 * (62 / 61 * (488 / 486))
            else if p = 61 then 62 / 61 * (488 / 486)
            else if p = 127 then 1
            else ((p : ℚ) + 1) / ((p : ℚ) - 1)
          have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 79 * (158 / 156))) := by simp [β]
          have b5 : β 5 = 6 / 5 * (80 / 79 * (158 / 156)) := by simp [β]
          have b79 : β 79 = 80 / 79 * (158 / 156) := by simp [β]
          have b7 : β 7 = 8 / 7 * (224 / 222) := by simp [β]
          have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 486)) := by simp [β]
          have b61 : β 61 = 62 / 61 * (488 / 486) := by simp [β]
          have b127 : β 127 = 1 := by simp [β]
          have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 79 → d ≠ 7 → d ≠ 31 → d ≠ 61 → d ≠ 127 →
              β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e3 e5 e79 e7 e31 e61 e127 => by
            dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e79, if_neg e7, if_neg e31, if_neg e61, if_neg e127]
          have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
            intro p hp
            by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
            by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
            by_cases e79 : p = 79; · subst e79; rw [b79]; norm_num
            by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
            by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
            by_cases e61 : p = 61; · subst e61; rw [b61]; norm_num
            by_cases e127 : p = 127; · subst e127; exact absurd hp h127
            rw [bd p e3 e5 e79 e7 e31 e61 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
          refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
          · intro p hp d hdS hd hmin hne
            by_cases e3 : d = 3
            · subst e3; obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num); rw [b3, b5]; norm_num
            by_cases e5 : d = 5
            · subst e5; obtain rfl : p = 79 := child_inj_multi hS hbal hp h79 (by norm_num) (by norm_num) h5c hd (by norm_num); rw [b5, b79]; norm_num
            by_cases e79 : d = 79
            · subst e79; rw [b79]; exact step_ge (t := 157) (by norm_num) (R79 (hS p hp).1 hd) (hB p hp).2 (by norm_num)
            by_cases e7 : d = 7
            · subst e7; rw [b7]; exact step_ge (t := 223) (by norm_num) (h7_ge223 p hp hd hmin) (hB p hp).2 (by norm_num)
            by_cases e31 : d = 31
            · subst e31; obtain rfl : p = 61 := child_inj_multi hS hbal hp h61 (by norm_num) (by norm_num) h31c hd (by norm_num); rw [b31, b61]; norm_num
            by_cases e61 : d = 61
            · subst e61; rw [b61]; exact step_ge (t := 487) (by norm_num) (R61 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
            by_cases e127 : d = 127; · subst e127; exact absurd hdS h127
            exact absurd (bd d e3 e5 e79 e7 e31 e61 e127) hne
          · rw [b3, b7, b31, b127]; norm_num
          · rw [b3, b7, b31, b127]; norm_num
      · let β : ℕ → ℚ := fun p =>
          if p = 3 then 4 / 3 * (6 / 5 * (140 / 138))
          else if p = 5 then 6 / 5 * (140 / 138)
          else if p = 7 then 8 / 7 * (224 / 222)
          else if p = 31 then 32 / 31 * (62 / 61 * (488 / 486))
          else if p = 61 then 62 / 61 * (488 / 486)
          else if p = 127 then 128 / 127 * (32258 / 32256)
          else ((p : ℚ) + 1) / ((p : ℚ) - 1)
        have b3 : β 3 = 4 / 3 * (6 / 5 * (140 / 138)) := by simp [β]
        have b5 : β 5 = 6 / 5 * (140 / 138) := by simp [β]
        have b7 : β 7 = 8 / 7 * (224 / 222) := by simp [β]
        have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 486)) := by simp [β]
        have b61 : β 61 = 62 / 61 * (488 / 486) := by simp [β]
        have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
        have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 7 → d ≠ 31 → d ≠ 61 → d ≠ 127 →
            β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e3 e5 e7 e31 e61 e127 => by
          dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e7, if_neg e31, if_neg e61, if_neg e127]
        have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          intro p hp
          by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
          by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
          by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
          by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
          by_cases e61 : p = 61; · subst e61; rw [b61]; norm_num
          by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
          rw [bd p e3 e5 e7 e31 e61 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
        refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
        · intro p hp d _ hd hmin hne
          by_cases e3 : d = 3
          · subst e3; obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num); rw [b3, b5]; norm_num
          by_cases e5 : d = 5
          · subst e5
            have hge := R5_no79_no11 (hS p hp).1 hd
              (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
              (fun h => by
                have h11S := child_mem_S_multi hS hbal hp (by norm_num) (by norm_num) h11c h
                have := child_inj_multi hS hbal h11S h5 (by norm_num) (by norm_num) h3c (by norm_num) (by norm_num)
                omega)
              (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h5c hp)
              (fun h => h19 (h ▸ hp)) (fun h => h79 (h ▸ hp))
            rw [b5]; exact step_ge (t := 139) (by norm_num) hge (hB p hp).2 (by norm_num)
          by_cases e7 : d = 7
          · subst e7; rw [b7]; exact step_ge (t := 223) (by norm_num) (h7_ge223 p hp hd hmin) (hB p hp).2 (by norm_num)
          by_cases e31 : d = 31
          · subst e31; obtain rfl : p = 61 := child_inj_multi hS hbal hp h61 (by norm_num) (by norm_num) h31c hd (by norm_num); rw [b31, b61]; norm_num
          by_cases e61 : d = 61
          · subst e61; rw [b61]; exact step_ge (t := 487) (by norm_num) (R61 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
          by_cases e127 : d = 127
          · subst e127; rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
          exact absurd (bd d e3 e5 e7 e31 e61 e127) hne
        · rw [b3, b7, b31, b127]; norm_num
        · rw [b3, b7, b31, b127]; norm_num
    · let β : ℕ → ℚ := fun p =>
        if p = 3 then 4 / 3 * (6 / 5 * (80 / 78))
        else if p = 5 then 6 / 5 * (80 / 78)
        else if p = 7 then 8 / 7 * (224 / 222)
        else if p = 31 then 32 / 31 * (992 / 990)
        else if p = 127 then 128 / 127 * (32258 / 32256)
        else ((p : ℚ) + 1) / ((p : ℚ) - 1)
      have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 78)) := by simp [β]
      have b5 : β 5 = 6 / 5 * (80 / 78) := by simp [β]
      have b7 : β 7 = 8 / 7 * (224 / 222) := by simp [β]
      have b31 : β 31 = 32 / 31 * (992 / 990) := by simp [β]
      have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
      have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 7 → d ≠ 31 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
        fun d e3 e5 e7 e31 e127 => by dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e7, if_neg e31, if_neg e127]
      have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
        by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
        by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
        by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
        by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
        rw [bd p e3 e5 e7 e31 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
      refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
      · intro p hp d _ hd hmin hne
        by_cases e3 : d = 3
        · subst e3; obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num); rw [b3, b5]; norm_num
        by_cases e5 : d = 5
        · subst e5; rw [b5]; exact step_ge (t := 79) (by norm_num) (h5_ge79 p hp hd hmin) (hB p hp).2 (by norm_num)
        by_cases e7 : d = 7
        · subst e7; rw [b7]; exact step_ge (t := 223) (by norm_num) (h7_ge223 p hp hd hmin) (hB p hp).2 (by norm_num)
        by_cases e31 : d = 31
        · subst e31; rw [b31]; exact step_ge (t := 991) (by norm_num) (R31_no61 (hS p hp).1 hd (fun h => h61 (h ▸ hp)) hmin) (hB p hp).2 (by norm_num)
        by_cases e127 : d = 127
        · subst e127; rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
        exact absurd (bd d e3 e5 e7 e31 e127) hne
      · rw [b3, b7, b31, b127]; norm_num
      · rw [b3, b7, b31, b127]; norm_num
  · let β : ℕ → ℚ := fun p =>
      if p = 3 then 4 / 3 * (6 / 5 * (80 / 78))
      else if p = 5 then 6 / 5 * (80 / 78)
      else if p = 7 then 8 / 7 * (224 / 222)
      else if p = 31 then 1
      else if p = 127 then 128 / 127 * (32258 / 32256)
      else ((p : ℚ) + 1) / ((p : ℚ) - 1)
    have b3 : β 3 = 4 / 3 * (6 / 5 * (80 / 78)) := by simp [β]
    have b5 : β 5 = 6 / 5 * (80 / 78) := by simp [β]
    have b7 : β 7 = 8 / 7 * (224 / 222) := by simp [β]
    have b31 : β 31 = 1 := by simp [β]
    have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
    have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 7 → d ≠ 31 → d ≠ 127 → β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) :=
      fun d e3 e5 e7 e31 e127 => by dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e7, if_neg e31, if_neg e127]
    have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
      by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
      by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
      by_cases e31 : p = 31; · subst e31; exact absurd hp h31
      by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
      rw [bd p e3 e5 e7 e31 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
    refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
    · intro p hp d hdS hd hmin hne
      by_cases e3 : d = 3
      · subst e3; obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num); rw [b3, b5]; norm_num
      by_cases e5 : d = 5
      · subst e5; rw [b5]; exact step_ge (t := 79) (by norm_num) (h5_ge79 p hp hd hmin) (hB p hp).2 (by norm_num)
      by_cases e7 : d = 7
      · subst e7; rw [b7]; exact step_ge (t := 223) (by norm_num) (h7_ge223 p hp hd hmin) (hB p hp).2 (by norm_num)
      by_cases e31 : d = 31; · subst e31; exact absurd hdS h31
      by_cases e127 : d = 127
      · subst e127; rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
      exact absurd (bd d e3 e5 e7 e31 e127) hne
    · rw [b3, b7, b31, b127]; norm_num
    · rw [b3, b7, b31, b127]; norm_num

private theorem kill_p1_5_13_no79 {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha24 : 24 ≤ a) (h3 : 3 ∈ S) (h5 : 5 ∈ S) (h7 : 7 ∈ S) (h13 : 13 ∈ S) (h79 : 79 ∉ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have h1600 := core_prime_ge_1600 hc_pow hc_card hbigc
  have h3c : ¬ 3 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h5c : ¬ 5 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h7c : ¬ 7 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h11c : ¬ 11 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h13c : ¬ 13 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h17c : ¬ 17 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h43c : ¬ 43 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h103c : ¬ 103 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have hT4 : ({3, 5, 7, 13} : Finset ℕ) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hextra65 : ∀ q ∈ S, q ∉ ({3, 5, 7, 13} : Finset ℕ) → 65 ≤ q := by
    intro q hq hqT
    have hab := extra_prime_bound_of_abund hc0 hS hbal hT4 hq hqT
    have hP1 : ∏ p ∈ ({3, 5, 7, 13} : Finset ℕ), (p + 1) = 4 * 6 * 8 * 14 := by decide
    have hP2 : ∏ p ∈ ({3, 5, 7, 13} : Finset ℕ), p = 3 * 5 * 7 * 13 := by decide
    rw [hP1, hP2] at hab; omega
  have h19 : 19 ∉ S := fun h => by have := hextra65 19 h (by decide); omega
  have h31 : 31 ∉ S := fun h => by have := hextra65 31 h (by decide); omega
  have h5_ge669 : ∀ p ∈ S, 5 ∣ p + 1 → (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 5 ≤ r) → 669 ≤ p := by
    intro p hp hd hmin
    refine R5_sf65 (hS p hp).1 hd
      (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
      (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h5c hp)
      (fun h => h19 (h ▸ hp)) (fun h => h79 (h ▸ hp)) ?_
    intro r hr hr2 hr5 hr13 hrN
    by_cases hrc : r ∣ c
    · have := h1600 r (Nat.mem_primeFactors.mpr ⟨hr, hrc, hc0⟩); omega
    · have hrS : r ∈ S := child_mem_S_multi hS hbal hp hr hr2 hrc hrN
      by_cases hrT : r ∈ ({3, 5, 7, 13} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hrT
        rcases hrT with rfl | rfl | rfl | rfl
        · have := hmin 3 (by norm_num) (by norm_num) hrN; omega
        · exact absurd rfl hr5
        · obtain rfl : p = 13 := child_inj_multi hS hbal hp h13 (by norm_num) (by norm_num) h7c hrN (by norm_num)
          norm_num at hd
        · exact absurd rfl hr13
      · exact hextra65 r hrS hrT
  by_cases h103 : 103 ∈ S
  · have hT5 : ({3, 5, 7, 13, 103} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hextra171 : ∀ q ∈ S, q ∉ ({3, 5, 7, 13, 103} : Finset ℕ) → 171 ≤ q := by
      intro q hq hqT
      have hab := extra_prime_bound_of_abund hc0 hS hbal hT5 hq hqT
      have hP1 : ∏ p ∈ ({3, 5, 7, 13, 103} : Finset ℕ), (p + 1) = 4 * 6 * 8 * 14 * 104 := by decide
      have hP2 : ∏ p ∈ ({3, 5, 7, 13, 103} : Finset ℕ), p = 3 * 5 * 7 * 13 * 103 := by decide
      rw [hP1, hP2] at hab; omega
    have h127 : 127 ∉ S := fun h => by have := hextra171 127 h (by decide); omega
    have h5_ge1279 : ∀ p ∈ S, 5 ∣ p + 1 → (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 5 ≤ r) → 1279 ≤ p := by
      intro p hp hd hmin
      by_cases h103p : 103 ∣ p + 1
      · have h2 := two_dvd_succ_of_prime_ne_two (hS p hp).1 (hS p hp).2.1
        exact ge1279_of_dvd_1030 (hS p hp).1 (mul3_dvd (by norm_num) (by norm_num) h2 hd h103p)
      · refine R5_sf171 (hS p hp).1 hd
          (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h5c hp)
          (fun h => h19 (h ▸ hp)) (fun h => h79 (h ▸ hp)) ?_
        intro r hr hr2 hr5 hrN
        by_cases hrc : r ∣ c
        · have := h1600 r (Nat.mem_primeFactors.mpr ⟨hr, hrc, hc0⟩); omega
        · have hrS : r ∈ S := child_mem_S_multi hS hbal hp hr hr2 hrc hrN
          by_cases hrT : r ∈ ({3, 5, 7, 13, 103} : Finset ℕ)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hrT
            rcases hrT with rfl | rfl | rfl | rfl | rfl
            · have := hmin 3 (by norm_num) (by norm_num) hrN; omega
            · exact absurd rfl hr5
            · obtain rfl : p = 13 := child_inj_multi hS hbal hp h13 (by norm_num) (by norm_num) h7c hrN (by norm_num)
              norm_num at hd
            · obtain rfl : p = 103 := child_inj_multi hS hbal hp h103 (by norm_num) (by norm_num) h13c hrN (by norm_num)
              norm_num at hd
            · exact absurd hrN h103p
          · exact hextra171 r hrS hrT
    by_cases h823 : 823 ∈ S
    · let β : ℕ → ℚ := fun p =>
        if p = 3 then 4 / 3 * (6 / 5 * (1280 / 1278))
        else if p = 5 then 6 / 5 * (1280 / 1278)
        else if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (52672 / 52670))))
        else if p = 13 then 14 / 13 * (104 / 103 * (824 / 823 * (52672 / 52670)))
        else if p = 103 then 104 / 103 * (824 / 823 * (52672 / 52670))
        else if p = 823 then 824 / 823 * (52672 / 52670)
        else if p = 31 then 1 else if p = 127 then 1
        else ((p : ℚ) + 1) / ((p : ℚ) - 1)
      have b3 : β 3 = 4 / 3 * (6 / 5 * (1280 / 1278)) := by simp [β]
      have b5 : β 5 = 6 / 5 * (1280 / 1278) := by simp [β]
      have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (52672 / 52670)))) := by simp [β]
      have b13 : β 13 = 14 / 13 * (104 / 103 * (824 / 823 * (52672 / 52670))) := by simp [β]
      have b103 : β 103 = 104 / 103 * (824 / 823 * (52672 / 52670)) := by simp [β]
      have b823 : β 823 = 824 / 823 * (52672 / 52670) := by simp [β]
      have b31 : β 31 = 1 := by simp [β]
      have b127 : β 127 = 1 := by simp [β]
      have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 7 → d ≠ 13 → d ≠ 103 → d ≠ 823 → d ≠ 31 → d ≠ 127 →
          β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e3 e5 e7 e13 e103 e823 e31 e127 => by
        dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e823, if_neg e31, if_neg e127]
      have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
        by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
        by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
        by_cases e13 : p = 13; · subst e13; rw [b13]; norm_num
        by_cases e103 : p = 103; · subst e103; rw [b103]; norm_num
        by_cases e823 : p = 823; · subst e823; rw [b823]; norm_num
        by_cases e31 : p = 31; · subst e31; exact absurd hp h31
        by_cases e127 : p = 127; · subst e127; exact absurd hp h127
        rw [bd p e3 e5 e7 e13 e103 e823 e31 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
      refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
      · intro p hp d hdS hd hmin hne
        by_cases e3 : d = 3
        · subst e3; obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num); rw [b3, b5]; norm_num
        by_cases e5 : d = 5
        · subst e5; rw [b5]; exact step_ge (t := 1279) (by norm_num) (h5_ge1279 p hp hd hmin) (hB p hp).2 (by norm_num)
        by_cases e7 : d = 7
        · subst e7; obtain rfl : p = 13 := child_inj_multi hS hbal hp h13 (by norm_num) (by norm_num) h7c hd (by norm_num); rw [b7, b13]; norm_num
        by_cases e13 : d = 13
        · subst e13; obtain rfl : p = 103 := child_inj_multi hS hbal hp h103 (by norm_num) (by norm_num) h13c hd (by norm_num); rw [b13, b103]; norm_num
        by_cases e103 : d = 103
        · subst e103; obtain rfl : p = 823 := child_inj_multi hS hbal hp h823 (by norm_num) (by norm_num) h103c hd (by norm_num); rw [b103, b823]; norm_num
        by_cases e823 : d = 823
        · subst e823; rw [b823]; exact step_ge (t := 52671) (by norm_num) (R823 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
        by_cases e31 : d = 31; · subst e31; exact absurd hdS h31
        by_cases e127 : d = 127; · subst e127; exact absurd hdS h127
        exact absurd (bd d e3 e5 e7 e13 e103 e823 e31 e127) hne
      · rw [b3, b7, b31, b127]; norm_num
      · rw [b3, b7, b31, b127]; norm_num
    · let β : ℕ → ℚ := fun p =>
        if p = 3 then 4 / 3 * (6 / 5 * (1280 / 1278))
        else if p = 5 then 6 / 5 * (1280 / 1278)
        else if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (13184 / 13182)))
        else if p = 13 then 14 / 13 * (104 / 103 * (13184 / 13182))
        else if p = 103 then 104 / 103 * (13184 / 13182)
        else if p = 31 then 1 else if p = 127 then 1
        else ((p : ℚ) + 1) / ((p : ℚ) - 1)
      have b3 : β 3 = 4 / 3 * (6 / 5 * (1280 / 1278)) := by simp [β]
      have b5 : β 5 = 6 / 5 * (1280 / 1278) := by simp [β]
      have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (13184 / 13182))) := by simp [β]
      have b13 : β 13 = 14 / 13 * (104 / 103 * (13184 / 13182)) := by simp [β]
      have b103 : β 103 = 104 / 103 * (13184 / 13182) := by simp [β]
      have b31 : β 31 = 1 := by simp [β]
      have b127 : β 127 = 1 := by simp [β]
      have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 7 → d ≠ 13 → d ≠ 103 → d ≠ 31 → d ≠ 127 →
          β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e3 e5 e7 e13 e103 e31 e127 => by
        dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e31, if_neg e127]
      have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
        by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
        by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
        by_cases e13 : p = 13; · subst e13; rw [b13]; norm_num
        by_cases e103 : p = 103; · subst e103; rw [b103]; norm_num
        by_cases e31 : p = 31; · subst e31; exact absurd hp h31
        by_cases e127 : p = 127; · subst e127; exact absurd hp h127
        rw [bd p e3 e5 e7 e13 e103 e31 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
      refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
      · intro p hp d hdS hd hmin hne
        by_cases e3 : d = 3
        · subst e3; obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num); rw [b3, b5]; norm_num
        by_cases e5 : d = 5
        · subst e5; rw [b5]; exact step_ge (t := 1279) (by norm_num) (h5_ge1279 p hp hd hmin) (hB p hp).2 (by norm_num)
        by_cases e7 : d = 7
        · subst e7; obtain rfl : p = 13 := child_inj_multi hS hbal hp h13 (by norm_num) (by norm_num) h7c hd (by norm_num); rw [b7, b13]; norm_num
        by_cases e13 : d = 13
        · subst e13; obtain rfl : p = 103 := child_inj_multi hS hbal hp h103 (by norm_num) (by norm_num) h13c hd (by norm_num); rw [b13, b103]; norm_num
        by_cases e103 : d = 103
        · subst e103; rw [b103]; exact step_ge (t := 13183) (by norm_num) (R103_no823 (hS p hp).1 hd (fun h => h823 (h ▸ hp)) hmin) (hB p hp).2 (by norm_num)
        by_cases e31 : d = 31; · subst e31; exact absurd hdS h31
        by_cases e127 : d = 127; · subst e127; exact absurd hdS h127
        exact absurd (bd d e3 e5 e7 e13 e103 e31 e127) hne
      · rw [b3, b7, b31, b127]; norm_num
      · rw [b3, b7, b31, b127]; norm_num
  · have h13_ge1663 : ∀ p ∈ S, 13 ∣ p + 1 → (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 13 ≤ r) → 1663 ≤ p :=
      fun p hp hd hmin => R13_no103 (hS p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by norm_num) h; omega)
        (fun h => by have := hmin 11 (by norm_num) (by norm_num) h; omega)
        (fun h => by
          have h17S := child_mem_S_multi hS hbal hp (by norm_num) (by norm_num) h17c h
          have := child_inj_multi hS hbal h17S h5 (by norm_num) (by norm_num) h3c (by norm_num) (by norm_num)
          omega)
        (fun h => by
          have h43S := child_mem_S_multi hS hbal hp (by norm_num) (by norm_num) h43c h
          have h11S := child_mem_S_multi hS hbal h43S (by norm_num) (by norm_num) h11c (by norm_num)
          have := child_inj_multi hS hbal h11S h5 (by norm_num) (by norm_num) h3c (by norm_num) (by norm_num)
          omega)
        (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h13c hp)
        (fun h => h103 (h ▸ hp))
    let β : ℕ → ℚ := fun p =>
      if p = 3 then 4 / 3 * (6 / 5 * (670 / 668))
      else if p = 5 then 6 / 5 * (670 / 668)
      else if p = 7 then 8 / 7 * (14 / 13 * (1664 / 1662))
      else if p = 13 then 14 / 13 * (1664 / 1662)
      else if p = 31 then 1
      else if p = 127 then 128 / 127 * (32258 / 32256)
      else ((p : ℚ) + 1) / ((p : ℚ) - 1)
    have b3 : β 3 = 4 / 3 * (6 / 5 * (670 / 668)) := by simp [β]
    have b5 : β 5 = 6 / 5 * (670 / 668) := by simp [β]
    have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1662)) := by simp [β]
    have b13 : β 13 = 14 / 13 * (1664 / 1662) := by simp [β]
    have b31 : β 31 = 1 := by simp [β]
    have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
    have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 7 → d ≠ 13 → d ≠ 31 → d ≠ 127 →
        β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e3 e5 e7 e13 e31 e127 => by
      dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e31, if_neg e127]
    have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
      by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
      by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
      by_cases e13 : p = 13; · subst e13; rw [b13]; norm_num
      by_cases e31 : p = 31; · subst e31; exact absurd hp h31
      by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
      rw [bd p e3 e5 e7 e13 e31 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
    refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
    · intro p hp d hdS hd hmin hne
      by_cases e3 : d = 3
      · subst e3; obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num); rw [b3, b5]; norm_num
      by_cases e5 : d = 5
      · subst e5; rw [b5]; exact step_ge (t := 669) (by norm_num) (h5_ge669 p hp hd hmin) (hB p hp).2 (by norm_num)
      by_cases e7 : d = 7
      · subst e7; obtain rfl : p = 13 := child_inj_multi hS hbal hp h13 (by norm_num) (by norm_num) h7c hd (by norm_num); rw [b7, b13]; norm_num
      by_cases e13 : d = 13
      · subst e13; rw [b13]; exact step_ge (t := 1663) (by norm_num) (h13_ge1663 p hp hd hmin) (hB p hp).2 (by norm_num)
      by_cases e31 : d = 31; · subst e31; exact absurd hdS h31
      by_cases e127 : d = 127
      · subst e127; rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
      exact absurd (bd d e3 e5 e7 e13 e31 e127) hne
    · rw [b3, b7, b31, b127]; norm_num
    · rw [b3, b7, b31, b127]; norm_num

private theorem kill_p1_5_19_no31 {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card)
    (hbigc : ∀ q ∈ c.primeFactors, 400 * (∑ p ∈ c.primeFactors, c.factorization p) ≤ q)
    (ha24 : 24 ≤ a) (h3 : 3 ∈ S) (h5 : 5 ∈ S) (h7 : 7 ∈ S) (h13 : 13 ∉ S)
    (h19 : 19 ∈ S) (h31 : 31 ∉ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : False := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have h1600 := core_prime_ge_1600 hc_pow hc_card hbigc
  have h3c : ¬ 3 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h5c : ¬ 5 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h7c : ¬ 7 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h13c : ¬ 13 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h19c : ¬ 19 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h37c : ¬ 37 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  have h127c : ¬ 127 ∣ c := multi_not_dvd_of_lt hc0 h1600 (by norm_num) (by omega)
  by_cases h37 : 37 ∈ S
  · have hT5 : ({3, 5, 7, 19, 37} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hextra86 : ∀ q ∈ S, q ∉ ({3, 5, 7, 19, 37} : Finset ℕ) → 86 ≤ q := by
      intro q hq hqT
      have hab := extra_prime_bound_of_abund hc0 hS hbal hT5 hq hqT
      have hP1 : ∏ p ∈ ({3, 5, 7, 19, 37} : Finset ℕ), (p + 1) = 4 * 6 * 8 * 20 * 38 := by decide
      have hP2 : ∏ p ∈ ({3, 5, 7, 19, 37} : Finset ℕ), p = 3 * 5 * 7 * 19 * 37 := by decide
      rw [hP1, hP2] at hab; omega
    have h73 : 73 ∉ S := fun h => by have := hextra86 73 h (by decide); omega
    by_cases h127 : 127 ∈ S
    · have hT6 : ({3, 5, 7, 19, 37, 127} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have hextra263 : ∀ q ∈ S, q ∉ ({3, 5, 7, 19, 37, 127} : Finset ℕ) → 263 ≤ q := by
        intro q hq hqT
        have hab := extra_prime_bound_of_abund hc0 hS hbal hT6 hq hqT
        have hP1 : ∏ p ∈ ({3, 5, 7, 19, 37, 127} : Finset ℕ), (p + 1) = 4 * 6 * 8 * 20 * 38 * 128 := by decide
        have hP2 : ∏ p ∈ ({3, 5, 7, 19, 37, 127} : Finset ℕ), p = 3 * 5 * 7 * 19 * 37 * 127 := by decide
        rw [hP1, hP2] at hab; omega
      have h223 : 223 ∉ S := fun h => by have := hextra263 223 h (by decide); omega
      by_cases h1777 : 1777 ∈ S
      · let β : ℕ → ℚ := fun p =>
          if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (38 / 37 * (19462 / 19460))))
          else if p = 5 then 6 / 5 * (20 / 19 * (38 / 37 * (19462 / 19460)))
          else if p = 19 then 20 / 19 * (38 / 37 * (19462 / 19460))
          else if p = 37 then 38 / 37 * (19462 / 19460)
          else if p = 7 then 8 / 7 * (1778 / 1777 * (14216 / 14214))
          else if p = 1777 then 1778 / 1777 * (14216 / 14214)
          else if p = 31 then 1
          else if p = 127 then 128 / 127
          else ((p : ℚ) + 1) / ((p : ℚ) - 1)
        have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (38 / 37 * (19462 / 19460)))) := by simp [β]
        have b5 : β 5 = 6 / 5 * (20 / 19 * (38 / 37 * (19462 / 19460))) := by simp [β]
        have b19 : β 19 = 20 / 19 * (38 / 37 * (19462 / 19460)) := by simp [β]
        have b37 : β 37 = 38 / 37 * (19462 / 19460) := by simp [β]
        have b7 : β 7 = 8 / 7 * (1778 / 1777 * (14216 / 14214)) := by simp [β]
        have b1777 : β 1777 = 1778 / 1777 * (14216 / 14214) := by simp [β]
        have b31 : β 31 = 1 := by simp [β]
        have b127 : β 127 = 128 / 127 := by simp [β]
        have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 19 → d ≠ 37 → d ≠ 7 → d ≠ 1777 → d ≠ 31 → d ≠ 127 →
            β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e3 e5 e19 e37 e7 e1777 e31 e127 => by
          dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e19, if_neg e37, if_neg e7, if_neg e1777, if_neg e31, if_neg e127]
        have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          intro p hp
          by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
          by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
          by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
          by_cases e37 : p = 37; · subst e37; rw [b37]; norm_num
          by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
          by_cases e1777 : p = 1777; · subst e1777; rw [b1777]; norm_num
          by_cases e31 : p = 31; · subst e31; exact absurd hp h31
          by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
          rw [bd p e3 e5 e19 e37 e7 e1777 e31 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
        refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
        · intro p hp d hdS hd hmin hne
          by_cases e3 : d = 3
          · subst e3; obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num); rw [b3, b5]; norm_num
          by_cases e5 : d = 5
          · subst e5; obtain rfl : p = 19 := child_inj_multi hS hbal hp h19 (by norm_num) (by norm_num) h5c hd (by norm_num); rw [b5, b19]; norm_num
          by_cases e19 : d = 19
          · subst e19; obtain rfl : p = 37 := child_inj_multi hS hbal hp h37 (by norm_num) (by norm_num) h19c hd (by norm_num); rw [b19, b37]; norm_num
          by_cases e37 : d = 37
          · subst e37
            have hge : 19461 ≤ p := by
              refine R37_sf263 (hS p hp).1 hd (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h37c hp)
                (fun h => h73 (h ▸ hp)) ?_
              intro r hr hr2 hr37 hrN
              by_cases hrc : r ∣ c
              · have := h1600 r (Nat.mem_primeFactors.mpr ⟨hr, hrc, hc0⟩); omega
              · have hrS : r ∈ S := child_mem_S_multi hS hbal hp hr hr2 hrc hrN
                by_cases hrT : r ∈ ({3, 5, 7, 19, 37, 127} : Finset ℕ)
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hrT
                  rcases hrT with rfl | rfl | rfl | rfl | rfl | rfl
                  · have := hmin 3 (by norm_num) (by norm_num) hrN; omega
                  · have := hmin 5 (by norm_num) (by norm_num) hrN; omega
                  · have := hmin 7 (by norm_num) (by norm_num) hrN; omega
                  · have := hmin 19 (by norm_num) (by norm_num) hrN; omega
                  · exact absurd rfl hr37
                  · obtain rfl : p = 1777 := child_inj_multi hS hbal hp h1777 (by norm_num) (by norm_num) h127c hrN (by norm_num)
                    norm_num at hd
                · exact hextra263 r hrS hrT
            rw [b37]; exact step_ge (t := 19461) (by norm_num) hge (hB p hp).2 (by norm_num)
          by_cases e7 : d = 7
          · subst e7; obtain rfl : p = 1777 := child_inj_multi hS hbal hp h1777 (by norm_num) (by norm_num) h7c hd (by norm_num); rw [b7, b1777]; norm_num
          by_cases e1777 : d = 1777
          · subst e1777; rw [b1777]; exact step_ge (t := 14215) (by norm_num) (R1777 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
          by_cases e31 : d = 31; · subst e31; exact absurd hdS h31
          by_cases e127 : d = 127
          · subst e127
            obtain rfl : p = 1777 := child_inj_multi hS hbal hp h1777 (by norm_num) (by norm_num) h127c hd (by norm_num)
            have := hmin 7 (by norm_num) (by norm_num) (by norm_num); omega
          exact absurd (bd d e3 e5 e19 e37 e7 e1777 e31 e127) hne
        · rw [b3, b7, b31, b127]; norm_num
        · rw [b3, b7, b31, b127]; norm_num
      · let β : ℕ → ℚ := fun p =>
          if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (38 / 37 * (9398 / 9396))))
          else if p = 5 then 6 / 5 * (20 / 19 * (38 / 37 * (9398 / 9396)))
          else if p = 19 then 20 / 19 * (38 / 37 * (9398 / 9396))
          else if p = 37 then 38 / 37 * (9398 / 9396)
          else if p = 7 then 8 / 7 * (3584 / 3582)
          else if p = 31 then 1
          else if p = 127 then 128 / 127 * (66802 / 66800)
          else ((p : ℚ) + 1) / ((p : ℚ) - 1)
        have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (38 / 37 * (9398 / 9396)))) := by simp [β]
        have b5 : β 5 = 6 / 5 * (20 / 19 * (38 / 37 * (9398 / 9396))) := by simp [β]
        have b19 : β 19 = 20 / 19 * (38 / 37 * (9398 / 9396)) := by simp [β]
        have b37 : β 37 = 38 / 37 * (9398 / 9396) := by simp [β]
        have b7 : β 7 = 8 / 7 * (3584 / 3582) := by simp [β]
        have b31 : β 31 = 1 := by simp [β]
        have b127 : β 127 = 128 / 127 * (66802 / 66800) := by simp [β]
        have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 19 → d ≠ 37 → d ≠ 7 → d ≠ 31 → d ≠ 127 →
            β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e3 e5 e19 e37 e7 e31 e127 => by
          dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e19, if_neg e37, if_neg e7, if_neg e31, if_neg e127]
        have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          intro p hp
          by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
          by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
          by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
          by_cases e37 : p = 37; · subst e37; rw [b37]; norm_num
          by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
          by_cases e31 : p = 31; · subst e31; exact absurd hp h31
          by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
          rw [bd p e3 e5 e19 e37 e7 e31 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
        refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
        · intro p hp d hdS hd hmin hne
          by_cases e3 : d = 3
          · subst e3; obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num); rw [b3, b5]; norm_num
          by_cases e5 : d = 5
          · subst e5; obtain rfl : p = 19 := child_inj_multi hS hbal hp h19 (by norm_num) (by norm_num) h5c hd (by norm_num); rw [b5, b19]; norm_num
          by_cases e19 : d = 19
          · subst e19; obtain rfl : p = 37 := child_inj_multi hS hbal hp h37 (by norm_num) (by norm_num) h19c hd (by norm_num); rw [b19, b37]; norm_num
          by_cases e37 : d = 37
          · subst e37
            have hge : 9397 ≤ p := by
              refine R37_sf127 (hS p hp).1 hd (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h37c hp)
                (fun h => h73 (h ▸ hp)) ?_
              intro r hr hr2 hr37 hrN
              by_cases hrc : r ∣ c
              · have := h1600 r (Nat.mem_primeFactors.mpr ⟨hr, hrc, hc0⟩); omega
              · have hrS : r ∈ S := child_mem_S_multi hS hbal hp hr hr2 hrc hrN
                by_cases hrT : r ∈ ({3, 5, 7, 19, 37, 127} : Finset ℕ)
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hrT
                  rcases hrT with rfl | rfl | rfl | rfl | rfl | rfl
                  · have := hmin 3 (by norm_num) (by norm_num) hrN; omega
                  · have := hmin 5 (by norm_num) (by norm_num) hrN; omega
                  · have := hmin 7 (by norm_num) (by norm_num) hrN; omega
                  · have := hmin 19 (by norm_num) (by norm_num) hrN; omega
                  · exact absurd rfl hr37
                  · omega
                · have := hextra263 r hrS hrT; omega
            rw [b37]; exact step_ge (t := 9397) (by norm_num) hge (hB p hp).2 (by norm_num)
          by_cases e7 : d = 7
          · subst e7
            have hge : 3583 ≤ p := by
              by_cases h37p : 37 ∣ p + 1
              · have h2 := two_dvd_succ_of_prime_ne_two (hS p hp).1 (hS p hp).2.1
                have h3n : ¬ 3 ∣ p + 1 := fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega
                exact ge3583_of_dvd_518 (hS p hp).1 (mul3_dvd (by norm_num) (by norm_num) h2 hd h37p) h3n
              · refine R7_no1777_sf263 (hS p hp).1 hd (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h7c hp)
                  (fun h => h13 (h ▸ hp)) (fun h => h223 (h ▸ hp)) (fun h => h1777 (h ▸ hp)) ?_
                intro r hr hr2 hr7 hr127 hrN
                by_cases hrc : r ∣ c
                · have := h1600 r (Nat.mem_primeFactors.mpr ⟨hr, hrc, hc0⟩); omega
                · have hrS : r ∈ S := child_mem_S_multi hS hbal hp hr hr2 hrc hrN
                  by_cases hrT : r ∈ ({3, 5, 7, 19, 37, 127} : Finset ℕ)
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at hrT
                    rcases hrT with rfl | rfl | rfl | rfl | rfl | rfl
                    · have := hmin 3 (by norm_num) (by norm_num) hrN; omega
                    · have := hmin 5 (by norm_num) (by norm_num) hrN; omega
                    · exact absurd rfl hr7
                    · obtain rfl : p = 37 := child_inj_multi hS hbal hp h37 (by norm_num) (by norm_num) h19c hrN (by norm_num)
                      norm_num at hd
                    · exact absurd hrN h37p
                    · exact absurd rfl hr127
                  · exact hextra263 r hrS hrT
            rw [b7]; exact step_ge (t := 3583) (by norm_num) hge (hB p hp).2 (by norm_num)
          by_cases e31 : d = 31; · subst e31; exact absurd hdS h31
          by_cases e127 : d = 127
          · subst e127
            have hge : 66801 ≤ p := by
              refine R127_sf263 (hS p hp).1 hd (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h127c hp) ?_
              intro r hr hr2 hr127 hrN
              by_cases hrc : r ∣ c
              · have := h1600 r (Nat.mem_primeFactors.mpr ⟨hr, hrc, hc0⟩); omega
              · have hrS : r ∈ S := child_mem_S_multi hS hbal hp hr hr2 hrc hrN
                by_cases hrT : r ∈ ({3, 5, 7, 19, 37, 127} : Finset ℕ)
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hrT
                  rcases hrT with rfl | rfl | rfl | rfl | rfl | rfl
                  · have := hmin 3 (by norm_num) (by norm_num) hrN; omega
                  · have := hmin 5 (by norm_num) (by norm_num) hrN; omega
                  · have := hmin 7 (by norm_num) (by norm_num) hrN; omega
                  · have := hmin 19 (by norm_num) (by norm_num) hrN; omega
                  · have := hmin 37 (by norm_num) (by norm_num) hrN; omega
                  · exact absurd rfl hr127
                · exact hextra263 r hrS hrT
            rw [b127]; exact step_ge (t := 66801) (by norm_num) hge (hB p hp).2 (by norm_num)
          exact absurd (bd d e3 e5 e19 e37 e7 e31 e127) hne
        · rw [b3, b7, b31, b127]; norm_num
        · rw [b3, b7, b31, b127]; norm_num
    · by_cases h223 : 223 ∈ S
      · let β : ℕ → ℚ := fun p =>
          if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (38 / 37 * (2738 / 2736))))
          else if p = 5 then 6 / 5 * (20 / 19 * (38 / 37 * (2738 / 2736)))
          else if p = 19 then 20 / 19 * (38 / 37 * (2738 / 2736))
          else if p = 37 then 38 / 37 * (2738 / 2736)
          else if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1782))
          else if p = 223 then 224 / 223 * (1784 / 1782)
          else if p = 31 then 1 else if p = 127 then 1
          else ((p : ℚ) + 1) / ((p : ℚ) - 1)
        have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (38 / 37 * (2738 / 2736)))) := by simp [β]
        have b5 : β 5 = 6 / 5 * (20 / 19 * (38 / 37 * (2738 / 2736))) := by simp [β]
        have b19 : β 19 = 20 / 19 * (38 / 37 * (2738 / 2736)) := by simp [β]
        have b37 : β 37 = 38 / 37 * (2738 / 2736) := by simp [β]
        have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1782)) := by simp [β]
        have b223 : β 223 = 224 / 223 * (1784 / 1782) := by simp [β]
        have b31 : β 31 = 1 := by simp [β]
        have b127 : β 127 = 1 := by simp [β]
        have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 19 → d ≠ 37 → d ≠ 7 → d ≠ 223 → d ≠ 31 → d ≠ 127 →
            β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e3 e5 e19 e37 e7 e223 e31 e127 => by
          dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e19, if_neg e37, if_neg e7, if_neg e223, if_neg e31, if_neg e127]
        have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          intro p hp
          by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
          by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
          by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
          by_cases e37 : p = 37; · subst e37; rw [b37]; norm_num
          by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
          by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
          by_cases e31 : p = 31; · subst e31; exact absurd hp h31
          by_cases e127 : p = 127; · subst e127; exact absurd hp h127
          rw [bd p e3 e5 e19 e37 e7 e223 e31 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
        refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
        · intro p hp d hdS hd hmin hne
          by_cases e3 : d = 3
          · subst e3; obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num); rw [b3, b5]; norm_num
          by_cases e5 : d = 5
          · subst e5; obtain rfl : p = 19 := child_inj_multi hS hbal hp h19 (by norm_num) (by norm_num) h5c hd (by norm_num); rw [b5, b19]; norm_num
          by_cases e19 : d = 19
          · subst e19; obtain rfl : p = 37 := child_inj_multi hS hbal hp h37 (by norm_num) (by norm_num) h19c hd (by norm_num); rw [b19, b37]; norm_num
          by_cases e37 : d = 37
          · subst e37; rw [b37]; exact step_ge (t := 2737) (by norm_num) (R37_no73 (hS p hp).1 hd (fun h => h73 (h ▸ hp)) hmin) (hB p hp).2 (by norm_num)
          by_cases e7 : d = 7
          · subst e7; obtain rfl : p = 223 := child_inj_multi hS hbal hp h223 (by norm_num) (by norm_num) h7c hd (by norm_num); rw [b7, b223]; norm_num
          by_cases e223 : d = 223
          · subst e223; rw [b223]; exact step_ge (t := 1783) (by norm_num) (R223 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
          by_cases e31 : d = 31; · subst e31; exact absurd hdS h31
          by_cases e127 : d = 127; · subst e127; exact absurd hdS h127
          exact absurd (bd d e3 e5 e19 e37 e7 e223 e31 e127) hne
        · rw [b3, b7, b31, b127]; norm_num
        · rw [b3, b7, b31, b127]; norm_num
      · let β : ℕ → ℚ := fun p =>
          if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (38 / 37 * (2738 / 2736))))
          else if p = 5 then 6 / 5 * (20 / 19 * (38 / 37 * (2738 / 2736)))
          else if p = 19 then 20 / 19 * (38 / 37 * (2738 / 2736))
          else if p = 37 then 38 / 37 * (2738 / 2736)
          else if p = 7 then 8 / 7 * (1204 / 1202)
          else if p = 31 then 1 else if p = 127 then 1
          else ((p : ℚ) + 1) / ((p : ℚ) - 1)
        have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (38 / 37 * (2738 / 2736)))) := by simp [β]
        have b5 : β 5 = 6 / 5 * (20 / 19 * (38 / 37 * (2738 / 2736))) := by simp [β]
        have b19 : β 19 = 20 / 19 * (38 / 37 * (2738 / 2736)) := by simp [β]
        have b37 : β 37 = 38 / 37 * (2738 / 2736) := by simp [β]
        have b7 : β 7 = 8 / 7 * (1204 / 1202) := by simp [β]
        have b31 : β 31 = 1 := by simp [β]
        have b127 : β 127 = 1 := by simp [β]
        have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 19 → d ≠ 37 → d ≠ 7 → d ≠ 31 → d ≠ 127 →
            β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e3 e5 e19 e37 e7 e31 e127 => by
          dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e19, if_neg e37, if_neg e7, if_neg e31, if_neg e127]
        have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          intro p hp
          by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
          by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
          by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
          by_cases e37 : p = 37; · subst e37; rw [b37]; norm_num
          by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
          by_cases e31 : p = 31; · subst e31; exact absurd hp h31
          by_cases e127 : p = 127; · subst e127; exact absurd hp h127
          rw [bd p e3 e5 e19 e37 e7 e31 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
        refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
        · intro p hp d hdS hd hmin hne
          by_cases e3 : d = 3
          · subst e3; obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num); rw [b3, b5]; norm_num
          by_cases e5 : d = 5
          · subst e5; obtain rfl : p = 19 := child_inj_multi hS hbal hp h19 (by norm_num) (by norm_num) h5c hd (by norm_num); rw [b5, b19]; norm_num
          by_cases e19 : d = 19
          · subst e19; obtain rfl : p = 37 := child_inj_multi hS hbal hp h37 (by norm_num) (by norm_num) h19c hd (by norm_num); rw [b19, b37]; norm_num
          by_cases e37 : d = 37
          · subst e37; rw [b37]; exact step_ge (t := 2737) (by norm_num) (R37_no73 (hS p hp).1 hd (fun h => h73 (h ▸ hp)) hmin) (hB p hp).2 (by norm_num)
          by_cases e7 : d = 7
          · subst e7
            have hge : 1203 ≤ p := by
              by_cases h37p : 37 ∣ p + 1
              · have h2 := two_dvd_succ_of_prime_ne_two (hS p hp).1 (hS p hp).2.1
                exact ge1203_of_dvd_518 (hS p hp).1 (mul3_dvd (by norm_num) (by norm_num) h2 hd h37p)
              · refine R7_no223_sf86_no61 (hS p hp).1 hd (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h7c hp)
                  (fun h => h13 (h ▸ hp)) (fun h => h223 (h ▸ hp)) ?_
                intro r hr hr2 hr7 hrN
                by_cases hrc : r ∣ c
                · have := h1600 r (Nat.mem_primeFactors.mpr ⟨hr, hrc, hc0⟩); omega
                · have hrS : r ∈ S := child_mem_S_multi hS hbal hp hr hr2 hrc hrN
                  by_cases hrT : r ∈ ({3, 5, 7, 19, 37} : Finset ℕ)
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at hrT
                    rcases hrT with rfl | rfl | rfl | rfl | rfl
                    · have := hmin 3 (by norm_num) (by norm_num) hrN; omega
                    · have := hmin 5 (by norm_num) (by norm_num) hrN; omega
                    · exact absurd rfl hr7
                    · obtain rfl : p = 37 := child_inj_multi hS hbal hp h37 (by norm_num) (by norm_num) h19c hrN (by norm_num)
                      norm_num at hd
                    · exact absurd hrN h37p
                  · exact hextra86 r hrS hrT
            rw [b7]; exact step_ge (t := 1203) (by norm_num) hge (hB p hp).2 (by norm_num)
          by_cases e31 : d = 31; · subst e31; exact absurd hdS h31
          by_cases e127 : d = 127; · subst e127; exact absurd hdS h127
          exact absurd (bd d e3 e5 e19 e37 e7 e31 e127) hne
        · rw [b3, b7, b31, b127]; norm_num
        · rw [b3, b7, b31, b127]; norm_num
  · let β : ℕ → ℚ := fun p =>
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (152 / 150)))
      else if p = 5 then 6 / 5 * (20 / 19 * (152 / 150))
      else if p = 19 then 20 / 19 * (152 / 150)
      else if p = 7 then 8 / 7 * (224 / 222)
      else if p = 31 then 1
      else if p = 127 then 128 / 127 * (32258 / 32256)
      else ((p : ℚ) + 1) / ((p : ℚ) - 1)
    have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (152 / 150))) := by simp [β]
    have b5 : β 5 = 6 / 5 * (20 / 19 * (152 / 150)) := by simp [β]
    have b19 : β 19 = 20 / 19 * (152 / 150) := by simp [β]
    have b7 : β 7 = 8 / 7 * (224 / 222) := by simp [β]
    have b31 : β 31 = 1 := by simp [β]
    have b127 : β 127 = 128 / 127 * (32258 / 32256) := by simp [β]
    have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 19 → d ≠ 7 → d ≠ 31 → d ≠ 127 →
        β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e3 e5 e19 e7 e31 e127 => by
      dsimp [β]; rw [if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e31, if_neg e127]
    have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
      by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
      by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
      by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
      by_cases e31 : p = 31; · subst e31; exact absurd hp h31
      by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
      rw [bd p e3 e5 e19 e7 e31 e127]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
    refine graham_master_multi hc_odd hc_pow hc_card hbigc ha24 hS hbal β hB ?_ ?_ ?_
    · intro p hp d hdS hd hmin hne
      by_cases e3 : d = 3
      · subst e3; obtain rfl : p = 5 := child_inj_multi hS hbal hp h5 (by norm_num) (by norm_num) h3c hd (by norm_num); rw [b3, b5]; norm_num
      by_cases e5 : d = 5
      · subst e5; obtain rfl : p = 19 := child_inj_multi hS hbal hp h19 (by norm_num) (by norm_num) h5c hd (by norm_num); rw [b5, b19]; norm_num
      by_cases e19 : d = 19
      · subst e19; rw [b19]; exact step_ge (t := 151) (by norm_num) (R19_no37 (hS p hp).1 hd (fun h => h37 (h ▸ hp)) hmin) (hB p hp).2 (by norm_num)
      by_cases e7 : d = 7
      · subst e7
        have hge := R7_no13 (hS p hp).1 hd
          (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
          (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
          (fun h => h13 (child_mem_S_multi hS hbal hp (by norm_num) (by norm_num) h13c h))
          (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h7c hp)
          (fun h => h13 (h ▸ hp))
        rw [b7]; exact step_ge (t := 223) (by norm_num) hge (hB p hp).2 (by norm_num)
      by_cases e31 : d = 31; · subst e31; exact absurd hdS h31
      by_cases e127 : d = 127
      · subst e127; rw [b127]; exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
      exact absurd (bd d e3 e5 e19 e7 e31 e127) hne
    · rw [b3, b7, b31, b127]; norm_num
    · rw [b3, b7, b31, b127]; norm_num

end ClosedBranchesPart2


/-- Hypothesis 1: First surviving ultra-rigid core (`{3, 5, 7, 13, 79} subseteq S`, base product
`2048 / 1027 > 1.994`), locked to `48 <= a`, `16 | a`, `a % 64 != 32`, `not (5 | sigma)`, and every
additional prime `p in S` satisfying `349 <= p` and `p % 3 = 1`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (∀ q ∈ c.primeFactors, 400 * ∑ p ∈ c.primeFactors, c.factorization p ≤ q) →
    (∃ q ∈ c.primeFactors, q % 24 = 17 ∧ Even (c.factorization q)) →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ¬ 5 ∣ σ →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    {a : ℕ | 48 ≤ a ∧ 16 ∣ a ∧ a % 64 ≠ 32 ∧
      (∃ q ∈ c.primeFactors, q ∣ 2 ^ a + 1 ∧ q % 24 = 17 ∧ Even (c.factorization q)) ∧
      (∀ p₀ ∈ (2 ^ a + 1).primeFactors, p₀ % 3 = 2 → p₀ ∣ c) ∧
      ∃ S : Finset ℕ, ({3, 5, 7, 13, 79} : Finset ℕ) ⊆ S ∧
        (∀ p ∈ S, p ∉ ({3, 5, 7, 13, 79} : Finset ℕ) → 349 ≤ p ∧ p % 3 = 1) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → r ∣ σ → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) ∧
        σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
        (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p}.Finite

/-- Hypothesis 2: Second surviving ultra-rigid core (`{3, 5, 7, 19, 31} subseteq S`, base product
`8192 / 4123 > 1.986`), locked to `48 <= a`, `16 | a`, `a % 64 != 32`, `not (5 | sigma)`, and every
additional prime `p in S` satisfying `157 <= p` and `p % 3 = 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (∀ q ∈ c.primeFactors, 400 * ∑ p ∈ c.primeFactors, c.factorization p ≤ q) →
    (∃ q ∈ c.primeFactors, q % 24 = 17 ∧ Even (c.factorization q)) →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ¬ 5 ∣ σ →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    {a : ℕ | 48 ≤ a ∧ 16 ∣ a ∧ a % 64 ≠ 32 ∧
      (∃ q ∈ c.primeFactors, q ∣ 2 ^ a + 1 ∧ q % 24 = 17 ∧ Even (c.factorization q)) ∧
      (∀ p₀ ∈ (2 ^ a + 1).primeFactors, p₀ % 3 = 2 → p₀ ∣ c) ∧
      ∃ S : Finset ℕ, ({3, 5, 7, 19, 31} : Finset ℕ) ⊆ S ∧
        (∀ p ∈ S, p ∉ ({3, 5, 7, 19, 31} : Finset ℕ) → 157 ≤ p ∧ p % 3 = 1) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → r ∣ σ → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) ∧
        σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
        (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R2.H3 := by
  intro h1 h2 c hc_odd hc_pow hc_card hbigc hexq
  dsimp only
  intro hnosq
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have h1600 := core_prime_ge_1600 hc_pow hc_card hbigc
  by_cases h5sig : 5 ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  · refine (Finset.range 24).finite_toSet.subset fun a ha => ?_
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra ha24
    push Not at ha24
    obtain ⟨_, _, _, _, S, _, h3S, ⟨p1, hp1_mem, hp1S⟩, hS, _, _, hbal⟩ := ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_mem
    rcases hp1_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact kill_p1_5_dvd_sigma hc_odd hc_pow hc_card hbigc ha24 h3S hp1S h5sig hS hbal
    · exact kill_p1_11 hc_odd hc_pow hc_card hbigc ha24 hp1S hS hbal
    · exact kill_p1_23 hc_odd hc_pow hc_card hbigc ha24 hp1S hS hbal
    · exact kill_p1_29 hc0 h1600 hS hbal hp1S
    · exact kill_p1_41 hc_odd hc_pow hc_card hbigc ha24 hp1S hS hbal
    · exact kill_p1_47 hc_odd hc_pow hc_card hbigc ha24 hp1S hS hbal
  · have hfin1 := h1 c hc_odd hc_pow hc_card hbigc hexq h5sig hnosq
    have hfin2 := h2 c hc_odd hc_pow hc_card hbigc hexq h5sig hnosq
    refine ((Finset.range 24).finite_toSet.union (hfin1.union hfin2)).subset fun a ha => ?_
    by_cases ha24 : a < 24
    · exact Or.inl (by simpa only [Finset.coe_range, Set.mem_Iio] using ha24)
    · push Not at ha24
      obtain ⟨_, h4a, hqdiv, h2mod3, S, _, h3S, ⟨p1, hp1_mem, hp1S⟩, hS, hforce, h2bal, hbal⟩ := ha
      obtain ⟨h16a, h64a⟩ := fermat_lock hc0 h1600 h4a h2mod3
      have ha48 : 48 ≤ a := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_mem
      rcases hp1_mem with rfl | rfl | rfl | rfl | rfl | rfl
      · by_cases h7 : 7 ∈ S
        · by_cases h13 : 13 ∈ S
          · by_cases h79 : 79 ∈ S
            · refine Or.inr (Or.inl ⟨ha48, h16a, h64a, hqdiv, h2mod3, S, ?_, ?_, hS, hforce, h2bal, hbal⟩)
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
              · intro p hp hpT
                have hT : ({3, 5, 7, 13, 79} : Finset ℕ) ⊆ S := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
                have hab := extra_prime_bound_of_abund hc0 hS hbal hT hp hpT
                have hP1 : ∏ x ∈ ({3, 5, 7, 13, 79} : Finset ℕ), (x + 1) = 4 * 6 * 8 * 14 * 80 := by decide
                have hP2 : ∏ x ∈ ({3, 5, 7, 13, 79} : Finset ℕ), x = 3 * 5 * 7 * 13 * 79 := by decide
                rw [hP1, hP2] at hab
                have hp3 : p ≠ 3 := fun h => hpT (by subst h; decide)
                have hp5 : p ≠ 5 := fun h => hpT (by subst h; decide)
                have hmod3 : p % 3 = 1 :=
                  mod3_eq_one_of_ne_p1 hc0 h1600 hS hbal hp1S (by norm_num) hp hp3 hp5
                have hge349 : 349 ≤ p := by
                  by_contra hlt
                  have hge342 : 342 ≤ p := by omega
                  interval_cases p <;> first | omega | exact absurd (hS _ hp).1 (by norm_num)
                exact ⟨hge349, hmod3⟩
            · exfalso; exact kill_p1_5_13_no79 hc_odd hc_pow hc_card hbigc ha24 h3S hp1S h7 h13 h79 hS hbal
          · by_cases h19 : 19 ∈ S
            · by_cases h31 : 31 ∈ S
              · refine Or.inr (Or.inr ⟨ha48, h16a, h64a, hqdiv, h2mod3, S, ?_, ?_, hS, hforce, h2bal, hbal⟩)
                · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
                · intro p hp hpT
                  have hT : ({3, 5, 7, 19, 31} : Finset ℕ) ⊆ S := by
                    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
                  have hab := extra_prime_bound_of_abund hc0 hS hbal hT hp hpT
                  have hP1 : ∏ x ∈ ({3, 5, 7, 19, 31} : Finset ℕ), (x + 1) = 4 * 6 * 8 * 20 * 32 := by decide
                  have hP2 : ∏ x ∈ ({3, 5, 7, 19, 31} : Finset ℕ), x = 3 * 5 * 7 * 19 * 31 := by decide
                  rw [hP1, hP2] at hab
                  have hp3 : p ≠ 3 := fun h => hpT (by subst h; decide)
                  have hp5 : p ≠ 5 := fun h => hpT (by subst h; decide)
                  have hmod3 : p % 3 = 1 :=
                    mod3_eq_one_of_ne_p1 hc0 h1600 hS hbal hp1S (by norm_num) hp hp3 hp5
                  have hge157 : 157 ≤ p := by
                    by_contra hlt
                    have hge152 : 152 ≤ p := by omega
                    interval_cases p <;> first | omega | exact absurd (hS _ hp).1 (by norm_num)
                  exact ⟨hge157, hmod3⟩
              · exfalso; exact kill_p1_5_19_no31 hc_odd hc_pow hc_card hbigc ha24 h3S hp1S h7 h13 h19 h31 hS hbal
            · exfalso; exact kill_p1_5_no13_no19 hc_odd hc_pow hc_card hbigc ha24 h3S hp1S h7 h13 h19 hS hbal
        · exfalso; exact kill_p1_5_no7 hc_odd hc_pow hc_card hbigc ha24 hp1S h7 hS hbal
      · exfalso; exact kill_p1_11 hc_odd hc_pow hc_card hbigc ha24 hp1S hS hbal
      · exfalso; exact kill_p1_23 hc_odd hc_pow hc_card hbigc ha24 hp1S hS hbal
      · exfalso; exact kill_p1_29 hc0 h1600 hS hbal hp1S
      · exfalso; exact kill_p1_41 hc_odd hc_pow hc_card hbigc ha24 hp1S hS hbal
      · exfalso; exact kill_p1_47 hc_odd hc_pow hc_card hbigc ha24 hp1S hS hbal

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R2_H3_R1
