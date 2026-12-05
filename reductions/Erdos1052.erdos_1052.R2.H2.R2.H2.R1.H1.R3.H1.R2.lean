import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R3.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R3.H1
-- Credit: @tsik2011-dev

/-!
# Fork Structure, Seed Non-7-Mod-8 Valuation Ceiling, and 2-Adic Budget for R3.H1

Reduces `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R3.H1` by isolating:
1. Unconditional invariants proved here before `def H1`:
   - `fork_children_structure`: when `q ∈ S` divides `2 ^ a + 1` and distinct primes `p, r ∈ S`
     satisfy `p * r ∣ 1 + q`, both `p, r` are non-seed elements of `S` with unique parent `q`,
     giving `2 * p * r ∣ 1 + q` and `29 ≤ q`.
   - `seed_mod_eight_and_val_two`: for `1 ≤ a` and odd prime `q ∣ 2 ^ a + 1`, quadratic
     reciprocity for `-1` (`Even a`) and `-2` (`Odd a`) yields `¬ 8 ∣ 1 + q`, hence
     `(1 + q).factorization 2 ≤ 2`.
2. `H1`: Unconditional 2-adic valuation budget along the unitary balance equation, proving
   `c.primeFactors.card + (1 + p).factorization 2 + (1 + r).factorization 2 + (S.card - 2) ≤ a + 1`
   and `ordProj[2] (1 + p) * ordProj[2] (1 + r) ≤ 2 ^ (a - 1)`.
3. `H2`: Unconditional odd-part trichotomy for every `t ∈ S`: `ordCompl[2] (1 + t) = 1`, or
   divisible by a core prime in `c.primeFactors`, or divisible by a distinct non-seed `z ∈ S`.
4. `H3`: The remaining fork bound enriched with these structural, 2-adic, and trichotomy invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2

open scoped BigOperators Classical

/-- Unique-parent and non-seed invariants for a shift child `x ∈ S` dividing `1 + q`. -/
theorem unique_parent_and_nonseed {a c q x : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hqS : q ∈ S) (hxS : x ∈ S) (hxdvd : x ∣ 1 + q) :
    ¬ x ∣ 2 ^ a + 1 ∧ ∀ s ∈ S.erase q, ¬ x ∣ 1 + s := by
  have hxP : x.Prime := (hS x hxS).1
  have hxnb : ¬ x ∣ 2 ^ a * c := (hS x hxS).2
  have hx2 : x ≠ 2 := by
    intro h
    rw [h] at hxnb
    exact hxnb (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have hxnc : ¬ x ∣ c := fun h => hxnb (dvd_mul_of_dvd_right h _)
  have hseed : (2 ^ a + 1) * (∏ s ∈ S, ordCompl[2] (1 + s)) ∣ c * ∏ s ∈ S, s :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hcop2 : ∀ m : ℕ, Nat.Coprime x (2 ^ m) := fun m =>
    (hxP.coprime_iff_not_dvd.mpr fun h => hx2 ((Nat.prime_two.dvd_iff_eq hxP.ne_one).mp h).symm).pow_right m
  have hx_ordq : x ∣ ordCompl[2] (1 + q) := by
    have h1 : x ∣ 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) := by
      rw [Nat.ordProj_mul_ordCompl_eq_self]
      exact hxdvd
    exact (hcop2 _).dvd_of_dvd_mul_left h1
  constructor
  · intro hxs
    have hsq : x ^ 2 ∣ (2 ^ a + 1) * ∏ s ∈ S, ordCompl[2] (1 + s) := by
      rw [pow_two]
      exact Nat.mul_dvd_mul hxs (hx_ordq.trans (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1 + s)) hqS))
    have h2 : x ^ 2 ∣ c * ∏ s ∈ S, s := hsq.trans hseed
    have hcopc : Nat.Coprime (x ^ 2) c := (hxP.coprime_iff_not_dvd.mpr hxnc).pow_left 2
    exact OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.not_sq_dvd_prod_primes
      (fun s hs => (hS s hs).1) hxP (hcopc.dvd_of_dvd_mul_left h2)
  · intro s hs hxs
    have hx_ords : x ∣ ordCompl[2] (1 + s) := by
      have h1 : x ∣ 2 ^ (1 + s).factorization 2 * ordCompl[2] (1 + s) := by
        rw [Nat.ordProj_mul_ordCompl_eq_self]
        exact hxs
      exact (hcop2 _).dvd_of_dvd_mul_left h1
    have hpair : ordCompl[2] (1 + q) * ordCompl[2] (1 + s) ∣ ∏ u ∈ S, ordCompl[2] (1 + u) := by
      rw [← Finset.mul_prod_erase S _ hqS, ← Finset.mul_prod_erase (S.erase q) _ hs, ← mul_assoc]
      exact dvd_mul_right _ _
    have hsq : x ^ 2 ∣ c * ∏ u ∈ S, u := by
      rw [pow_two]
      exact ((Nat.mul_dvd_mul hx_ordq hx_ords).trans (dvd_mul_of_dvd_right hpair _)).trans hseed
    have hcopc : Nat.Coprime (x ^ 2) c := (hxP.coprime_iff_not_dvd.mpr hxnc).pow_left 2
    exact OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.not_sq_dvd_prod_primes
      (fun u hu => (hS u hu).1) hxP (hcopc.dvd_of_dvd_mul_left hsq)

/-- Structural consequences for a fork `p * r ∣ 1 + q` rooted at `q ∣ 2 ^ a + 1`. -/
theorem fork_children_structure {a c q p r : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (hc : Odd c) (hsub : S ⊆ Finset.Icc 3 (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hqS : q ∈ S) (hq_seed : q ∣ 2 ^ a + 1)
    (hpS : p ∈ S) (hrS : r ∈ S) (hpr : p ≠ r) (hdvd : p * r ∣ 1 + q) :
    2 * p * r ∣ 1 + q ∧ 29 ≤ q ∧ p ≠ q ∧ r ≠ q ∧
    ¬ p ∣ 2 ^ a + 1 ∧ ¬ r ∣ 2 ^ a + 1 ∧
    (∀ s ∈ S.erase q, ¬ p ∣ 1 + s) ∧ (∀ s ∈ S.erase q, ¬ r ∣ 1 + s) := by
  have hp_ge3 : 3 ≤ p := (Finset.mem_Icc.mp (hsub hpS)).1
  have hr_ge3 : 3 ≤ r := (Finset.mem_Icc.mp (hsub hrS)).1
  have hq_ge3 : 3 ≤ q := (Finset.mem_Icc.mp (hsub hqS)).1
  have hq_odd : Odd q := (hS q hqS).1.odd_of_ne_two (by omega)
  have h2dvd : 2 ∣ 1 + q := by
    obtain ⟨k, hk⟩ := hq_odd
    exact ⟨k + 1, by omega⟩
  have hcop2p : Nat.Coprime 2 p :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
      have := ((hS p hpS).1.dvd_iff_eq (by decide)).mp h
      omega)
  have hcop2r : Nat.Coprime 2 r :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
      have := ((hS r hrS).1.dvd_iff_eq (by decide)).mp h
      omega)
  have h2pr : 2 * p * r ∣ 1 + q := by
    rw [mul_assoc]
    exact (hcop2p.mul_right hcop2r).mul_dvd_of_dvd_of_dvd h2dvd hdvd
  have hp_ne4 : p ≠ 4 := fun h => by rw [h] at hpS; have := (hS 4 hpS).1; norm_num at this
  have hr_ne4 : r ≠ 4 := fun h => by rw [h] at hrS; have := (hS 4 hrS).1; norm_num at this
  have hpr15 : 15 ≤ p * r := by
    rcases Nat.eq_or_lt_of_le hp_ge3 with hpe | hp_gt
    · have : 5 ≤ r := by omega
      nlinarith
    · have : 5 ≤ p := by omega
      nlinarith
  have hle : 2 * p * r ≤ 1 + q := Nat.le_of_dvd (by omega) h2pr
  have h29 : 29 ≤ q := by
    have : 2 * (p * r) ≤ 1 + q := by simpa [mul_assoc] using hle
    omega
  obtain ⟨hp_ns, hp_un⟩ := unique_parent_and_nonseed (by omega) hc hS hbal hqS hpS
    ((dvd_mul_right p r).trans hdvd)
  obtain ⟨hr_ns, hr_un⟩ := unique_parent_and_nonseed (by omega) hc hS hbal hqS hrS
    ((dvd_mul_left r p).trans hdvd)
  have hpq : p ≠ q := fun heq => hp_ns (heq ▸ hq_seed)
  have hrq : r ≠ q := fun heq => hr_ns (heq ▸ hq_seed)
  exact ⟨h2pr, h29, hpq, hrq, hp_ns, hr_ns, hp_un, hr_un⟩

/-- An odd prime divisor `q` of `2 ^ a + 1` (`1 ≤ a`) satisfies `¬ 8 ∣ 1 + q` and
`(1 + q).factorization 2 ≤ 2`. -/
theorem seed_mod_eight_and_val_two {a q : ℕ} (ha : 1 ≤ a) (hq : q.Prime) (hq2 : q ≠ 2)
    (hq_seed : q ∣ 2 ^ a + 1) :
    ¬ 8 ∣ 1 + q ∧ (1 + q).factorization 2 ≤ 2 := by
  let : Fact q.Prime := ⟨hq⟩
  have hq_mod8 : q % 8 ≠ 7 := by
    have hzero : ((2 : ZMod q) ^ a) + 1 = 0 := by
      have hc := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hq_seed
      push_cast at hc
      exact hc
    have hneg1 : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left hzero
    rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hsq : ((2 : ZMod q) ^ k) ^ 2 = -1 := by
        rw [← pow_mul, mul_comm, two_mul, hneg1]
      have h4 : q % 4 ≠ 3 :=
        ZMod.exists_sq_eq_neg_one_iff.mp ⟨(2 : ZMod q) ^ k, by rw [← sq]; exact hsq.symm⟩
      omega
    · have hsq : ((2 : ZMod q) ^ (k + 1)) ^ 2 = -2 := by
        have hk : (2 ^ (2 * k + 1) : ZMod q) = -1 := hneg1
        calc
          ((2 : ZMod q) ^ (k + 1)) ^ 2 = (2 : ZMod q) ^ (2 * k + 1) * 2 := by
            rw [← pow_mul, show (k + 1) * 2 = (2 * k + 1) + 1 by ring, pow_succ]
          _ = -1 * 2 := by rw [hk]
          _ = -2 := by ring
      have h8 :=
        (ZMod.exists_sq_eq_neg_two_iff hq2).mp ⟨(2 : ZMod q) ^ (k + 1), by rw [← sq]; exact hsq.symm⟩
      omega
  have hnot8 : ¬ 8 ∣ 1 + q := by
    intro h8
    have hm := Nat.mod_eq_zero_of_dvd h8
    omega
  have hval : (1 + q).factorization 2 ≤ 2 := by
    by_contra! hgt
    have hdvd8 : 2 ^ 3 ∣ 1 + q :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hgt
    exact hnot8 (by simpa using hdvd8)
  exact ⟨hnot8, hval⟩

/-- Unconditional 2-adic valuation budget separating two distinct elements `p ≠ r` of `S`. -/
def H1 : Prop :=
  ∀ c a : ℕ, Odd c → 5 ≤ a → ∀ S : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    4 ≤ S.card →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    ∀ p r : ℕ, p ∈ S → r ∈ S → p ≠ r →
      c.primeFactors.card + (1 + p).factorization 2 + (1 + r).factorization 2 +
        (S.card - 2) ≤ a + 1 ∧
      ordProj[2] (1 + p) * ordProj[2] (1 + r) ≤ 2 ^ (a - 1)

/-- Unconditional shift odd-part trichotomy for any `t ∈ S`. -/
def H2 : Prop :=
  ∀ c a : ℕ, Odd c → 5 ≤ a → ∀ S : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    ∀ t ∈ S,
      ordCompl[2] (1 + t) = 1 ∨
      (∃ l ∈ c.primeFactors, l ∣ ordCompl[2] (1 + t)) ∨
      (∃ z ∈ S, z ≠ t ∧ ¬ z ∣ 2 ^ a + 1 ∧ z ∣ ordCompl[2] (1 + t))

/-- Fork bound enriched with structural unique-parent invariants, `¬ 8 ∣ 1 + q`, the 2-adic
budget on `(p, r)`, and shift odd-part trichotomies for `p` and `r`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        p * r ∣ 1 + q →
        2 * p * r ∣ 1 + q →
        29 ≤ q →
        ¬ 8 ∣ 1 + q →
        (1 + q).factorization 2 ≤ 2 →
        ¬ p ∣ 2 ^ a + 1 →
        ¬ r ∣ 2 ^ a + 1 →
        (∀ s ∈ S.erase q, ¬ p ∣ 1 + s) →
        (∀ s ∈ S.erase q, ¬ r ∣ 1 + s) →
        c.primeFactors.card + (1 + p).factorization 2 + (1 + r).factorization 2 +
          (S.card - 2) ≤ a + 1 →
        ordProj[2] (1 + p) * ordProj[2] (1 + r) ≤ 2 ^ (a - 1) →
        (ordCompl[2] (1 + p) = 1 ∨
          (∃ l ∈ c.primeFactors, l ∣ ordCompl[2] (1 + p)) ∨
          (∃ z ∈ S, z ≠ p ∧ ¬ z ∣ 2 ^ a + 1 ∧ z ∣ ordCompl[2] (1 + p))) →
        (ordCompl[2] (1 + r) = 1 ∨
          (∃ l ∈ c.primeFactors, l ∣ ordCompl[2] (1 + r)) ∨
          (∃ z ∈ S, z ≠ r ∧ ¬ z ∣ 2 ^ a + 1 ∧ z ∣ ordCompl[2] (1 + r))) →
        min (ordProj[2] (1 + p)) (ordProj[2] (1 + r)) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3.H1 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨B, hB⟩ := h3 c hc hpow
  refine ⟨B, fun a S ha hcard hsub hS hbal q hqS hq_seed p r hp hr hpS hrS hpr hdvd => ?_⟩
  obtain ⟨h2pr, h29, _hpq, _hrq, hp_ns, hr_ns, hp_un, hr_un⟩ :=
    fork_children_structure ha hc hsub hS hbal hqS hq_seed hpS hrS hpr hdvd
  have hq_ge3 : 3 ≤ q := (Finset.mem_Icc.mp (hsub hqS)).1
  obtain ⟨hnot8, hqval2⟩ :=
    seed_mod_eight_and_val_two (by omega) (hS q hqS).1 (by omega) hq_seed
  obtain ⟨hsum_le, hprod_le⟩ := h1 c a hc ha S hcard hS hbal p r hpS hrS hpr
  have htri_p := h2 c a hc ha S hS hbal p hpS
  have htri_r := h2 c a hc ha S hS hbal r hrS
  exact hB a S ha hcard hsub hS hbal q hqS hq_seed p r hp hr hpS hrS hpr hdvd
    h2pr h29 hnot8 hqval2 hp_ns hr_ns hp_un hr_un hsum_le hprod_le htri_p htri_r

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2
