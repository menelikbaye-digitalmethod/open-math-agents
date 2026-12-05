import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R3 of step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1
-- Credit: @cbastean

/-! Let the children of a residual prime `p` be the primes of the support dividing `p + 1`.
The balance equation gives each child at most one parent. Every leaf whose successor
is not a power of two consumes a factor of the unique prime dividing the denominator.
Thus it suffices to bound the number of Mersenne primes and the lengths of unary chains.
The counting argument bounds the entire support, and a rational product gap then
bounds the exponent. @loud-whisper identified the one-use valuation and Mersenne
obstruction in note #216458, and @npnelson described the prime closure under factors
of successors in note #216797. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3

/-! The rational gap and its elementary power bound are from @joshuadc11, upstream PR 42023.
The balance-to-gap estimate is from @ChristFollower873461, note 222529. The finiteness
formulation follows @ayutaz, note 221679. -/
-- uses note #222529

namespace StrippedForestTransfer

open scoped BigOperators

private lemma one_add_pow_upper_q {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 + x) ^ k ≤ 1 + ((2 : ℚ) ^ k - 1) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hC : 0 ≤ (2 : ℚ) ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num) (n := k))
    rw [pow_succ, pow_succ (2 : ℚ)]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    nlinarith [mul_nonneg hC (mul_nonneg hx0 (sub_nonneg.mpr hx1))]

private lemma rational_gap_bound : ∀ (K : ℕ) (X : ℚ), 1 < X →
    ∃ δ : ℚ, 0 < δ ∧ ∀ P : Finset ℕ, (∀ p ∈ P, 1 ≤ p) → P.card ≤ K →
      (∏ p ∈ P, (1 + (1 : ℚ) / p)) < X → (∏ p ∈ P, (1 + (1 : ℚ) / p)) ≤ X - δ := by
  intro K
  induction K with
  | zero =>
    intro X hX
    refine ⟨X - 1, sub_pos.mpr hX, fun P _ hcard _ => ?_⟩
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard), Finset.prod_empty]
    linarith
  | succ K ih =>
    intro X hX
    have hboundM : ∀ M : ℕ, ∃ δ > 0, ∀ P : Finset ℕ, (∀ p ∈ P, 1 ≤ p) → P.card ≤ K + 1 →
        (∃ p ∈ P, p ≤ M) → (∏ p ∈ P, (1 + (1 : ℚ) / p)) < X →
        (∏ p ∈ P, (1 + (1 : ℚ) / p)) ≤ X - δ := by
      intro M
      induction M with
      | zero =>
        refine ⟨1, one_pos, fun P h1 _ ⟨p, hp, hp0⟩ _ => ?_⟩
        have := h1 p hp
        omega
      | succ M ihM =>
        obtain ⟨δ₁, hδ₁, hM1⟩ := ihM
        by_cases hXm : 1 < X / (1 + (1 : ℚ) / ((M : ℚ) + 1))
        · obtain ⟨δ₂, hδ₂, hK⟩ := ih (X / (1 + (1 : ℚ) / ((M : ℚ) + 1))) hXm
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P h1 hcard ⟨p, hp, hple⟩ hlt => ?_⟩
          by_cases hleM : p ≤ M
          · exact (hM1 P h1 hcard ⟨p, hp, hleM⟩ hlt).trans (sub_le_sub_left (min_le_left _ _) X)
          · have hpeq : p = M + 1 := by omega
            subst hpeq
            have hcard' : (P.erase (M + 1)).card ≤ K := by
              have := Finset.card_erase_add_one hp
              omega
            have h1' : ∀ q ∈ P.erase (M + 1), 1 ≤ q := fun q hq => h1 q (Finset.mem_of_mem_erase hq)
            have hfac_pos : (0 : ℚ) < 1 + (1 : ℚ) / ((M : ℚ) + 1) := by positivity
            have hfac_ge1 : (1 : ℚ) ≤ 1 + (1 : ℚ) / ((M : ℚ) + 1) := by
              have : (0 : ℚ) ≤ 1 / ((M : ℚ) + 1) := by positivity
              linarith
            have hprod_eq : ∏ q ∈ P, (1 + (1 : ℚ) / q) =
                (1 + (1 : ℚ) / ((M : ℚ) + 1)) * ∏ q ∈ P.erase (M + 1), (1 + (1 : ℚ) / q) := by
              rw [← Finset.mul_prod_erase P (fun q => 1 + (1 : ℚ) / q) hp]
              push_cast
              rfl
            have hlt' : ∏ q ∈ P.erase (M + 1), (1 + (1 : ℚ) / q) <
                X / (1 + (1 : ℚ) / ((M : ℚ) + 1)) := by
              rw [lt_div_iff₀ hfac_pos, mul_comm, ← hprod_eq]
              exact hlt
            have hle' := hK (P.erase (M + 1)) h1' hcard' hlt'
            have hmul : ∏ q ∈ P, (1 + (1 : ℚ) / q) ≤
                (1 + (1 : ℚ) / ((M : ℚ) + 1)) *
                  (X / (1 + (1 : ℚ) / ((M : ℚ) + 1)) - δ₂) := by
              rw [hprod_eq]
              exact mul_le_mul_of_nonneg_left hle' hfac_pos.le
            have hsim : (1 + (1 : ℚ) / ((M : ℚ) + 1)) *
                (X / (1 + (1 : ℚ) / ((M : ℚ) + 1)) - δ₂) =
                X - (1 + (1 : ℚ) / ((M : ℚ) + 1)) * δ₂ := by
              have hne : (1 + (1 : ℚ) / ((M : ℚ) + 1)) ≠ 0 := by positivity
              field_simp [hne]
            rw [hsim] at hmul
            have hδ2' : min δ₁ δ₂ ≤ (1 + (1 : ℚ) / ((M : ℚ) + 1)) * δ₂ :=
              (min_le_right δ₁ δ₂).trans (le_mul_of_one_le_left hδ₂.le hfac_ge1)
            linarith
        · refine ⟨δ₁, hδ₁, fun P h1 hcard ⟨p, hp, hple⟩ hlt => ?_⟩
          by_cases hleM : p ≤ M
          · exact hM1 P h1 hcard ⟨p, hp, hleM⟩ hlt
          · exfalso
            have hpeq : p = M + 1 := by omega
            subst hpeq
            have hfac_pos : (0 : ℚ) < 1 + (1 : ℚ) / ((M : ℚ) + 1) := by positivity
            have hrest : (1 : ℚ) ≤ ∏ q ∈ P.erase (M + 1), (1 + (1 : ℚ) / q) :=
              Finset.one_le_prod fun q _ => by
                have : (0 : ℚ) ≤ 1 / q := by positivity
                linarith
            have hprod_ge : 1 + (1 : ℚ) / ((M : ℚ) + 1) ≤ ∏ q ∈ P, (1 + (1 : ℚ) / q) := by
              rw [← Finset.mul_prod_erase P (fun q => 1 + (1 : ℚ) / q) hp]
              push_cast
              exact le_mul_of_one_le_right hfac_pos.le hrest
            have hXle : X ≤ 1 + (1 : ℚ) / ((M : ℚ) + 1) := by
              rw [not_lt, div_le_one hfac_pos] at hXm
              exact hXm
            linarith
    let C : ℚ := (2 : ℚ) ^ (K + 1) - 1
    have hCpos : 0 < C := by
      have : (2 : ℚ) ≤ (2 : ℚ) ^ (K + 1) := by
        calc (2 : ℚ) = (2 : ℚ) ^ 1 := by ring
          _ ≤ (2 : ℚ) ^ (K + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      dsimp [C]; linarith
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / (X - 1))
    have hMpos : (0 : ℚ) < (M : ℚ) + 1 := by positivity
    have hx_le : (1 : ℚ) / ((M : ℚ) + 1) ≤ (X - 1) / (2 * C) := by
      have hX1 : 0 < X - 1 := sub_pos.mpr hX
      rw [div_le_div_iff₀ hMpos (by positivity)]
      have h1 : 2 * C / (X - 1) < (M : ℚ) + 1 := hM.trans (by linarith)
      rw [div_lt_iff₀ hX1] at h1
      linarith
    have hx1 : (1 : ℚ) / ((M : ℚ) + 1) ≤ 1 := by
      rw [div_le_one hMpos]
      linarith [show (0 : ℚ) ≤ M from by positivity]
    have htail : (1 + (1 : ℚ) / ((M : ℚ) + 1)) ^ (K + 1) ≤ (1 + X) / 2 := by
      calc (1 + (1 : ℚ) / ((M : ℚ) + 1)) ^ (K + 1)
          ≤ 1 + C * ((1 : ℚ) / ((M : ℚ) + 1)) :=
            one_add_pow_upper_q (by positivity) hx1 (K + 1)
        _ ≤ 1 + C * ((X - 1) / (2 * C)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hx_le hCpos.le) 1
        _ = (1 + X) / 2 := by field_simp [hCpos.ne']; ring
    obtain ⟨δ₁, hδ₁, hMbound⟩ := hboundM M
    refine ⟨min δ₁ ((X - 1) / 2), lt_min hδ₁ (by linarith), fun P h1 hcard hlt => ?_⟩
    by_cases hsmall : ∃ p ∈ P, p ≤ M
    · exact (hMbound P h1 hcard hsmall hlt).trans (sub_le_sub_left (min_le_left _ _) X)
    · push Not at hsmall
      have hprod_le : ∏ p ∈ P, (1 + (1 : ℚ) / p) ≤
          (1 + (1 : ℚ) / ((M : ℚ) + 1)) ^ P.card := by
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
        have hpM : (M : ℚ) + 1 ≤ p := by exact_mod_cast hsmall p hp
        exact add_le_add_right (one_div_le_one_div_of_le hMpos hpM) 1
      have hcard_le : (1 + (1 : ℚ) / ((M : ℚ) + 1)) ^ P.card ≤
          (1 + (1 : ℚ) / ((M : ℚ) + 1)) ^ (K + 1) :=
        pow_le_pow_right₀ (by
          have : (0 : ℚ) ≤ 1 / ((M : ℚ) + 1) := by positivity
          linarith) hcard
      have h1X : (1 + X) / 2 = X - (X - 1) / 2 := by ring
      calc ∏ p ∈ P, (1 + (1 : ℚ) / p)
          ≤ (1 + (1 : ℚ) / ((M : ℚ) + 1)) ^ (K + 1) := hprod_le.trans hcard_le
        _ ≤ X - (X - 1) / 2 := htail.trans_eq h1X
        _ ≤ X - min δ₁ ((X - 1) / 2) := sub_le_sub_left (min_le_right _ _) X

theorem bounded_support (K d k : ℕ) (hdk : 2 ^ k < 2*d) :
    ∃ A : ℕ, ∀ (a : ℕ) (P : Finset ℕ), k ≤ a → (∀ p ∈ P, p.Prime) → P.card ≤ K →
    (2^a+1)*(∏ p ∈ P, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ P, p) → a ≤ A := by
  let X : ℚ := 2*d/2^k
  have hX : 1 < X := by
    apply (lt_div_iff₀ (by positivity : (0:ℚ)<2^k)).2
    simp only [one_mul]
    exact_mod_cast hdk
  obtain ⟨δ, hδ, gap⟩ := rational_gap_bound K X hX
  refine ⟨Nat.ceil (X/δ), ?_⟩
  intro a P hka hp hc E
  have hp0 : (∏ p ∈ P, (p:ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p h => by
    exact_mod_cast (hp p h).ne_zero
  have ratio : (∏ p ∈ P, (1+(1:ℚ)/p)) = (∏ p ∈ P, (1+(p:ℚ)))/(∏ p ∈ P, (p:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p h
    have hn : (p:ℚ) ≠ 0 := by exact_mod_cast (hp p h).ne_zero
    field_simp
    ring
  have E' := congrArg (fun t : ℕ => (t : ℚ)) E
  push_cast at E'
  have he : (2:ℚ)^(a+1-k)*2^k = 2^a*2 := by
    rw [←pow_add, show a+1-k+k=a+1 by omega, pow_succ]
  have hv : (∏ p ∈ P, (1+(1:ℚ)/p)) = X*(2^a/(2^a+1)) := by
    rw [ratio, div_eq_iff hp0]
    dsimp [X]
    field_simp
    linear_combination (2:ℚ)^k * E' + d * (∏ p ∈ P, (p:ℚ)) * he
  have hdif : X - (∏ p ∈ P, (1+(1:ℚ)/p)) = X/(2^a+1) := by
    rw [hv]
    field_simp
    ring
  have hpos : 0 < X/(2^a+1) := by positivity
  have hh := gap P (fun p h => (hp p h).one_lt.le) hc (by linarith)
  have hdl : δ ≤ X/(2^a+1) := by linarith
  have h2 : (2:ℚ)^a+1 ≤ X/δ := by
    rw [le_div_iff₀ hδ]
    rw [le_div_iff₀ (by positivity : (0:ℚ)<2^a+1)] at hdl
    linarith
  have ha : (a:ℚ) ≤ (2:ℚ)^a+1 := by
    exact_mod_cast (Nat.lt_pow_self (by decide : 1<2) (n:=a)).le.trans (Nat.le_succ _)
  exact Nat.cast_le.mp (ha.trans (h2.trans (Nat.le_ceil _)))

theorem finite_exponents_of_uniform_card {d k K : ℕ} (hdk : 2 ^ k < 2*d)
    (hcard : ∀ a : ℕ, max 5 k ≤ a → ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      (2^a+1)*(∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p) → T.card ≤ K) :
    {a : ℕ | max 5 k ≤ a ∧ ∃ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
      (2^a+1)*(∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p)}.Finite := by
  obtain ⟨A, hA⟩ := bounded_support K d k hdk
  apply (Set.finite_Iic A).subset
  rintro a ⟨ha, T, hp, hbal⟩
  exact hA a T ((le_max_right _ _).trans ha) (fun p h => (hp p h).1) (hcard a ha T hp hbal) hbal

end StrippedForestTransfer

namespace StrippedForestTransfer

theorem support_square_not_dvd {b d q : ℕ} {T : Finset ℕ}
    (hp : ∀ t ∈ T, t.Prime ∧ t ≠ 2 ∧ ¬ t ∣ d) (hq : q ∈ T) :
    ¬ q ^ 2 ∣ 2 ^ b * d * ∏ t ∈ T, t := by
  obtain ⟨hprime, htwo, hd⟩ := hp q hq
  have hq2 : ¬ q ∣ 2 := fun h => htwo ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hprime.ne_one)
  have hrem : ¬ q ∣ ∏ t ∈ T.erase q, t := by
    intro h
    obtain ⟨p, hmem, hdiv⟩ := (hprime.prime.dvd_finsetProd_iff id).mp h
    have hpq := Finset.mem_erase.mp hmem
    exact hpq.1 ((Nat.prime_dvd_prime_iff_eq hprime (hp p hpq.2).1).mp hdiv).symm
  intro hsquare
  have hsplit : 2 ^ b * d * (∏ t ∈ T, t) = q * (2 ^ b * d * ∏ t ∈ T.erase q, t) := by
    rw [← Finset.mul_prod_erase T (fun t => t) hq]
    ring
  rw [hsplit, pow_two, mul_dvd_mul_iff_left hprime.ne_zero] at hsquare
  rcases hprime.dvd_mul.mp hsquare with hleft | hright
  · rcases hprime.dvd_mul.mp hleft with hpow | hodd
    · exact hq2 (hprime.dvd_of_dvd_pow hpow)
    · exact hd hodd
  · exact hrem hright

theorem incoming_parent_unique {a d k p p' q : ℕ} {T : Finset ℕ}
    (hp : ∀ t ∈ T, t.Prime ∧ t ≠ 2 ∧ ¬ t ∣ d)
    (hbal : (2^a+1)*(∏ t ∈ T, (1+t)) = 2^(a+1-k)*d*(∏ t ∈ T, t))
    (hq : q ∈ T) (hpT : p ∈ T) (hp'T : p' ∈ T) (hdp : q ∣ p+1) (hdp' : q ∣ p'+1) : p = p' := by
  by_contra hne
  have hp'erase : p' ∈ T.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne, hp'T⟩
  have hsquare : q^2 ∣ ∏ t ∈ T, (1+t) := by
    rw [← Finset.mul_prod_erase T (fun t => 1+t) hpT, pow_two]
    apply Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hdp)
    exact dvd_trans (by simpa [Nat.add_comm] using hdp')
      (Finset.dvd_prod_of_mem (fun t => 1+t) hp'erase)
  apply support_square_not_dvd hp hq (b := a+1-k)
  rw [← hbal]
  exact dvd_mul_of_dvd_right hsquare _

end StrippedForestTransfer

namespace Erdos1052Leaves
open Nat Finset
open scoped Classical

theorem charged_leaves {d b c : ℕ} {T : Finset ℕ} (hd : 0 < d) (ho : Odd d)
    (hcard : d.primeFactors.card = 1)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d)
    (hbal : c * (∏ p ∈ T, (1 + p)) = 2^b * d * ∏ p ∈ T, p) :
    ∃ l ∈ d.primeFactors, d.factorization l ≤ d ∧
      (T.filter (fun p => (T.filter (fun q => q ∣ p+1)).card = 0)).card ≤
      (T.filter (fun p => ∃ j : ℕ, p+1 = 2^j)).card + d.factorization l := by
  classical
  obtain ⟨l, hl⟩ := card_eq_one.mp hcard
  have hld : l ∈ d.primeFactors := by simp [hl]
  obtain ⟨hlp, hldvd, _⟩ := Nat.mem_primeFactors.mp hld
  have hl2 : l ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat hldvd
  have hndl (p : ℕ) (hp : p ∈ T) : ¬l ∣ p := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq hlp (hT p hp).1).mp h
    exact (hT p hp).2.2 (he ▸ hldvd)
  have htprod : ¬l ∣ ∏ p ∈ T, p := by
    rw [hlp.prime.dvd_finsetProd_iff]
    exact fun ⟨p, hp, h⟩ => hndl p hp h
  have hntwo : ¬l ∣ 2^b := by
    intro h
    apply hl2
    exact (Nat.prime_dvd_prime_iff_eq hlp Nat.prime_two).mp (hlp.dvd_of_dvd_pow h)
  let C := T.filter (fun p => l ∣ p+1)
  have hpow : l^C.card ∣ ∏ p ∈ T, (1+p) := by
    have hi := prod_dvd_prod_of_dvd (s := C) (fun _ => l) (fun p : ℕ => 1+p) (by
      intro p hp
      simpa only [Nat.add_comm] using (mem_filter.mp hp).2)
    exact (by simpa using hi : l^C.card ∣ ∏ p ∈ C, (1+p)).trans
      (prod_dvd_prod_of_subset C T _ (filter_subset _ _))
  have hbound : C.card ≤ d.factorization l := by
    have hdiv := dvd_mul_of_dvd_right hpow c
    rw [hbal] at hdiv
    have hcop := (hlp.coprime_iff_not_dvd.mpr (fun h => (hlp.dvd_mul.mp h).elim hntwo htprod)).pow_left C.card
    have hldiv : l^C.card ∣ d := hcop.dvd_of_dvd_mul_left (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hdiv)
    exact (hlp.pow_dvd_iff_le_factorization hd.ne').mp hldiv
  let M := T.filter (fun p => ∃ j : ℕ, p+1 = 2^j)
  have inc : T.filter (fun p => (T.filter (fun q => q ∣ p+1)).card = 0) ⊆ M ∪ C := by
    intro p hm
    obtain ⟨hp, hz⟩ := mem_filter.mp hm
    by_cases h : l ∣ p+1
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, h⟩)
    apply mem_union_left
    apply mem_filter.mpr
    refine ⟨hp, _, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro q hq hqdiv
    by_contra hq2
    have hqp : q ∣ 1+p := by simpa only [Nat.add_comm] using hqdiv
    have hall := dvd_mul_of_dvd_right (hqp.trans (dvd_prod_of_mem (fun p : ℕ => 1+p) hp)) c
    rw [hbal] at hall
    rcases hq.dvd_mul.mp hall with hdq | htq
    · rcases hq.dvd_mul.mp hdq with h2 | hd'
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2))
      · have hmem := Nat.mem_primeFactors.mpr ⟨hq, hd', hd.ne'⟩
        rw [hl, mem_singleton] at hmem
        exact h (hmem ▸ hqdiv)
    · obtain ⟨x, hx, hqx⟩ := (hq.prime.dvd_finsetProd_iff id).mp htq
      have he := (Nat.prime_dvd_prime_iff_eq hq (hT _ hx).1).mp hqx
      have hqT : q ∈ T := he ▸ hx
      have : 0 < (T.filter (fun s => s ∣ p+1)).card := card_pos.mpr ⟨q, mem_filter.mpr ⟨hqT, hqdiv⟩⟩
      omega
  have he : d.factorization l ≤ d := (Nat.le_of_lt (Nat.lt_pow_self hlp.one_lt)).trans
    (Nat.le_of_dvd hd ((hlp.pow_dvd_iff_le_factorization hd.ne').mpr le_rfl))
  exact ⟨l, hld, he, (card_le_card inc).trans ((card_union_le M C).trans (Nat.add_le_add_left hbound _))⟩

end Erdos1052Leaves

namespace Forest1052

open Finset

/-- Bounded unary runs and boundedly many leaves force a bound on the
number of vertices. The rank decreases only along singleton-child edges. -/
theorem card_le (T : Finset ℕ) (children : ℕ → Finset ℕ) (rank : ℕ → ℕ) (D : ℕ)
    (inside : ∀ p ∈ T, children p ⊆ T)
    (unique_parent : ∀ p ∈ T, ∀ r ∈ T, ∀ q ∈ children p, q ∈ children r → p = r)
    (bounded : ∀ p ∈ T, rank p ≤ D)
    (decreases : ∀ p ∈ T, ∀ q, children p = {q} → rank q < rank p) :
    T.card ≤ (D + 1) * (2 * (T.filter (fun p => (children p).card = 0)).card) := by
  classical
  have count (A : Finset ℕ) (hA : A ⊆ T) :
      (A.biUnion children).card = ∑ p ∈ A, (children p).card := by
    apply card_biUnion
    intro p hp r hr hne
    exact disjoint_left.mpr fun q hqp hqr =>
      hne (unique_parent p (hA hp) r (hA hr) q hqp hqr)
  have edges : (∑ p ∈ T, (children p).card) ≤ T.card := by
    rw [← count T Subset.rfl]
    exact card_le_card (biUnion_subset.mpr inside)
  let special := T.filter (fun p => (children p).card ≠ 1)
  have hs : special.card ≤ 2 * (T.filter (fun p => (children p).card = 0)).card := by
    have localBound (n : ℕ) :
        1 + (if n ≠ 1 then 1 else 0) ≤ n + 2 * (if n = 0 then 1 else 0) := by
      split_ifs <;> omega
    have h := sum_le_sum (s := T) (fun p _ => localBound (children p).card)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← mul_sum,
      sum_boole] at h
    have typed : T.card + special.card ≤ (∑ p ∈ T, (children p).card) +
        2 * (T.filter (fun p => (children p).card = 0)).card := by
      simpa [special] using h
    exact Nat.le_of_add_le_add_left (typed.trans (Nat.add_le_add_right edges _))
  let below (j : ℕ) := T.filter (fun p => rank p < j)
  have level (j : ℕ) : (below j).card ≤ j * special.card := by
    induction j with
    | zero => simp [below]
    | succ j ih =>
      let A := (below (j+1)).filter (fun p => (children p).card = 1)
      have inT : below (j+1) ⊆ T := filter_subset _ _
      have hA : A ⊆ T := (filter_subset _ _).trans inT
      have into : A.biUnion children ⊆ below j := by
        intro q hq
        obtain ⟨p, hp, hqp⟩ := mem_biUnion.mp hq
        have hu := (mem_filter.mp hp).2
        obtain ⟨r, hr⟩ := card_eq_one.mp hu
        have hqr : q = r := mem_singleton.mp (hr ▸ hqp)
        subst r
        have hprev := decreases p (hA hp) q hr
        have hlow := (mem_filter.mp (mem_filter.mp hp).1).2
        exact mem_filter.mpr ⟨inside p (hA hp) hqp, by omega⟩
      have unitCount : (A.biUnion children).card = A.card := by
        rw [count A hA]
        calc
          _ = ∑ _p ∈ A, 1 := sum_congr rfl fun _ hp => (mem_filter.mp hp).2
          _ = A.card := by simp
      have small : A.card ≤ (below j).card := unitCount ▸ card_le_card into
      have rest : ((below (j+1)).filter (fun p => (children p).card ≠ 1)).card ≤
          special.card := by
        apply card_le_card
        intro p hp
        obtain ⟨hl, hne⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨inT hl, hne⟩
      have split := card_filter_add_card_filter_not (s := below (j+1))
        (fun p => (children p).card = 1)
      calc
        _ = A.card + ((below (j+1)).filter (fun p => (children p).card ≠ 1)).card := split.symm
        _ ≤ j * special.card + special.card := Nat.add_le_add (small.trans ih) rest
        _ = (j + 1) * special.card := (Nat.succ_mul j _).symm
  have all : below (D+1) = T := by
    apply filter_eq_self.mpr
    exact fun p hp => Nat.lt_succ_of_le (bounded p hp)
  have h := level (D+1)
  rw [all] at h
  exact h.trans (Nat.mul_le_mul_left _ hs)

end Forest1052

open scoped Classical BigOperators

/-- Uniform bound on Mersenne primes occurring in stripped supports. -/
def H1 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    ∃ M : ℕ, ∀ a : ℕ, max 5 k ≤ a → ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) →
      (T.filter (fun p => ∃ j : ℕ, p + 1 = 2 ^ j)).card ≤ M

/-- Uniform bound on unary chain length, expressed by a bounded natural rank
that decreases at each edge from a parent with exactly one child. -/
def H2 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    ∃ D : ℕ, ∀ a : ℕ, max 5 k ≤ a → ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) →
      ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ D) ∧
        ∀ p ∈ T, ∀ q : ℕ, T.filter (fun r => r ∣ p + 1) = {q} → rank q < rank p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.H1 := by
  classical
  intro leaves ranks d k ho hd hdlo hdhi hone hno
  obtain ⟨M, hM⟩ := leaves d k ho hd hdlo hdhi hone hno
  obtain ⟨D, hD⟩ := ranks d k ho hd hdlo hdhi hone hno
  apply StrippedForestTransfer.finite_exponents_of_uniform_card (K := (D + 1) * (2 * (M + d))) hdhi
  intro a ha T hp hbal
  obtain ⟨rank, hr, hs⟩ := hD a ha T hp hbal
  have hm := hM a ha T hp hbal
  let children (p : ℕ) := T.filter fun q => q ∣ p + 1
  have uniq : ∀ p ∈ T, ∀ r ∈ T, ∀ q ∈ children p, q ∈ children r → p = r := by
    intro p hpT r hrT q hq hq'
    exact StrippedForestTransfer.incoming_parent_unique hp hbal
      (Finset.mem_filter.mp hq).1 hpT hrT (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hq').2
  have total := Forest1052.card_le T children rank D (fun _ _ => Finset.filter_subset _ _) uniq hr hs
  obtain ⟨l, _, hv, hleaf⟩ := Erdos1052Leaves.charged_leaves (by omega : 0 < d) ho hone hp hbal
  have hcount : (T.filter (fun p => (children p).card = 0)).card ≤ M + d :=
    hleaf.trans (Nat.add_le_add hm hv)
  exact total.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hcount))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3
