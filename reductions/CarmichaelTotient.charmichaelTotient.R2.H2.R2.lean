import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R2

-- Reduction CarmichaelTotient.charmichaelTotient.R2.H2.R2 of step CarmichaelTotient.charmichaelTotient.R2.H2
-- Credit: @tenfef

/-!
# Multi-Prime Lemma G and Antichain Forcing Reduction of Case II (`v_2 = 2, v_3 ≥ 3`)

Proves unconditionally from `R2.H2`:
1. `lemmaG_iff`: Exact prime-valuation characterization of multi-prime Lemma G (`hclosed`),
   eliminating the cancellation divisor `f` and exponent function `a`.
2. `antichain_forcing`: The general `|Q| = k - 1` Antichain Forcing Theorem — for any `k ≥ 2`
   and any antichain `U ⊆ {p ∈ S : v p = k}`, any finite family `F` of primes sharing `U` with
   `2`-adic valuation bounded by `(k - 1) * v_2(P - 1) ≤ 1 + ∑ p ∈ U, v_2(p - 1)` satisfies
   `(F \ S).card ≤ k - 2`.

Splits `R2.H2` into three subgoals by maximum valuation:
- `H1`: Valuation-free two-set game `(S₂, S₃)` (`v ≤ 3` on `S`, hence `3 ∈ S₃`), combining full
  multi-prime Lemma G on `S₂` with `|Q| = 2` antichain forcing `(F \ S).card ≤ 1` on `S₃`.
- `H2`: Valuation-free three-set game `(S₂, S₃, S₄)` (`v ≤ 4` on `S`, `S₄.Nonempty`, `3 ∈ S₃ ∪ S₄`),
  adding `|Q| = 3` antichain forcing `(F \ S).card ≤ 2` on `S₄`.
- `H3`: High-valuation tail (`∃ p ∈ S, 5 ≤ v p`) equipped with both exact-exponent multi-prime
  Lemma G and general `k`-level antichain forcing for all `k ≥ 2`.
-/

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R2_H2_R2

open Nat

lemma prod_ite_one {S T : Finset ℕ} (hTS : T ⊆ S) :
    (∏ r ∈ S, r ^ (if r ∈ T then 1 else 0)) = ∏ r ∈ T, r := by
  classical
  calc
    (∏ r ∈ S, r ^ (if r ∈ T then 1 else 0))
        = ∏ r ∈ T, r ^ (if r ∈ T then 1 else 0) := by
          refine (Finset.prod_subset hTS ?_).symm
          intro r _ hrT
          simp [hrT]
    _ = ∏ r ∈ T, r := by
          refine Finset.prod_congr rfl fun r hr => ?_
          simp [hr]

lemma prod_nine_ite {S T : Finset ℕ} (h3S : 3 ∈ S) (hTS : T ⊆ S) (h3T : 3 ∉ T) :
    (∏ r ∈ S, r ^ (if r = 3 then 2 else if r ∈ T then 1 else 0)) = 9 * ∏ r ∈ T, r := by
  classical
  have hdisj : Disjoint ({3} : Finset ℕ) T := Finset.disjoint_singleton_left.mpr h3T
  have hsub : ({3} : Finset ℕ) ∪ T ⊆ S :=
    Finset.union_subset (Finset.singleton_subset_iff.mpr h3S) hTS
  calc
    (∏ r ∈ S, r ^ (if r = 3 then 2 else if r ∈ T then 1 else 0))
        = ∏ r ∈ ({3} : Finset ℕ) ∪ T, r ^ (if r = 3 then 2 else if r ∈ T then 1 else 0) := by
          refine (Finset.prod_subset hsub ?_).symm
          intro r _ hrUT
          have h3ne : r ≠ 3 := fun h => hrUT (Finset.mem_union_left T (by simp [h]))
          have hrT : r ∉ T := fun h => hrUT (Finset.mem_union_right {3} h)
          simp [h3ne, hrT]
    _ = (∏ r ∈ ({3} : Finset ℕ), r ^ (if r = 3 then 2 else if r ∈ T then 1 else 0)) *
        (∏ r ∈ T, r ^ (if r = 3 then 2 else if r ∈ T then 1 else 0)) := Finset.prod_union hdisj
    _ = 9 * ∏ r ∈ T, r := by
          rw [Finset.prod_singleton]
          simp only [↓reduceIte, show (3 : ℕ) ^ 2 = 9 by norm_num]
          congr 1
          refine Finset.prod_congr rfl fun r hrT => ?_
          have h3ne : r ≠ 3 := fun h => h3T (h ▸ hrT)
          simp [h3ne, hrT]

lemma factorization_prod_prime_pow {A : Finset ℕ} {g : ℕ → ℕ}
    (hAp : ∀ p ∈ A, p.Prime) (r : ℕ) :
    (∏ p ∈ A, p ^ g p).factorization r = if r ∈ A then g r else 0 := by
  classical
  have hne : ∀ p ∈ A, p ^ g p ≠ 0 := fun p hp => (pow_pos (hAp p hp).pos _).ne'
  rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply]
  have hterm : ∀ p ∈ A, (p ^ g p).factorization r = if p = r then g p else 0 := by
    intro p hp
    rw [Nat.factorization_pow, Finsupp.smul_apply, (hAp p hp).factorization,
      Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hrA : r ∈ A
  · rw [if_pos hrA, Finset.sum_ite_eq' A r g, if_pos hrA]
  · rw [if_neg hrA, Finset.sum_ite_eq' A r g, if_neg hrA]

lemma factorization_prod_phi_part {U : Finset ℕ} {v : ℕ → ℕ}
    (hUp : ∀ p ∈ U, p.Prime) (r : ℕ) :
    (∏ p ∈ U, p ^ (v p - 1) * (p - 1)).factorization r =
      (if r ∈ U then v r - 1 else 0) + ∑ p ∈ U, (p - 1).factorization r := by
  classical
  have hne1 : ∀ p ∈ U, p ^ (v p - 1) ≠ 0 := fun p hp => (pow_pos (hUp p hp).pos _).ne'
  have hne2 : ∀ p ∈ U, p - 1 ≠ 0 := fun p hp => by have := (hUp p hp).two_le; omega
  have hprod1_ne : (∏ p ∈ U, p ^ (v p - 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne1
  have hprod2_ne : (∏ p ∈ U, (p - 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne2
  rw [Finset.prod_mul_distrib, Nat.factorization_mul hprod1_ne hprod2_ne, Finsupp.add_apply,
    factorization_prod_prime_pow hUp r, Nat.factorization_prod hne2, Finsupp.finset_sum_apply]

/-- Exact prime-valuation criterion for multi-prime Lemma G (`hclosed`). -/
lemma lemmaG_iff {S U Q : Finset ℕ} {v : ℕ → ℕ}
    (hSp : ∀ p ∈ S, p.Prime ∧ 2 ≤ v p)
    (hclosed : ∀ (U Q : Finset ℕ) (a : ℕ → ℕ) (f : ℕ),
      U ⊆ S →
      (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
      (∀ r ∈ S \ U, a r < v r) →
      (∀ r : ℕ, r.Prime → r ∣ f → r ∈ S \ U) →
      Q.Nonempty → (∀ q ∈ Q, q.Prime) →
      f * ∏ q ∈ Q, (q - 1) = (∏ p ∈ U, p ^ (v p - 1) * (p - 1)) * ∏ r ∈ S \ U, r ^ a r →
      ∃ q ∈ Q, q ∈ S)
    (hUS : U ⊆ S)
    (hUphi : ∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S)
    (hQne : Q.Nonempty) (hQp : ∀ q ∈ Q, q.Prime)
    (hQsupp : ∀ q ∈ Q, ∀ r : ℕ, r.Prime → r ∣ q - 1 → r ∈ S)
    (hUeq : ∀ r ∈ U,
      (∏ q ∈ Q, (q - 1)).factorization r = (v r - 1) + ∑ p ∈ U, (p - 1).factorization r)
    (hSUle : ∀ r ∈ S \ U,
      (∏ q ∈ Q, (q - 1)).factorization r ≤ (v r - 1) + ∑ p ∈ U, (p - 1).factorization r) :
    ∃ q ∈ Q, q ∈ S := by
  classical
  set M := ∏ q ∈ Q, (q - 1)
  set D := ∏ p ∈ U, p ^ (v p - 1) * (p - 1)
  have hUp : ∀ p ∈ U, p.Prime := fun p hp => (hSp p (hUS hp)).1
  have hSUp : ∀ r ∈ S \ U, r.Prime := fun r hr => (hSp r (Finset.mem_sdiff.mp hr).1).1
  have hMne : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => by have := (hQp q hq).two_le; omega
  have hDne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    mul_ne_zero (pow_pos (hUp p hp).pos _).ne' (by have := (hUp p hp).two_le; omega)
  set a : ℕ → ℕ := fun r => M.factorization r - D.factorization r
  set f : ℕ := ∏ r ∈ S \ U, r ^ (D.factorization r - M.factorization r)
  have hfne : f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr => (pow_pos (hSUp r hr).pos _).ne'
  have hene : (∏ r ∈ S \ U, r ^ a r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr => (pow_pos (hSUp r hr).pos _).ne'
  have ha : ∀ r ∈ S \ U, a r < v r := by
    intro r hr
    have hrS : r ∈ S := (Finset.mem_sdiff.mp hr).1
    have hrnotU : r ∉ U := (Finset.mem_sdiff.mp hr).2
    have hv2 : 2 ≤ v r := (hSp r hrS).2
    have hDfac : D.factorization r = ∑ p ∈ U, (p - 1).factorization r := by
      rw [factorization_prod_phi_part hUp r, if_neg hrnotU, zero_add]
    have hle := hSUle r hr
    dsimp only [a]
    omega
  have hfSU : ∀ r : ℕ, r.Prime → r ∣ f → r ∈ S \ U := by
    intro r hr hrf
    obtain ⟨s, hsSU, hrs⟩ := hr.prime.dvd_finsetProd_iff _ |>.mp hrf
    have hreq : r = s := (Nat.prime_dvd_prime_iff_eq hr (hSUp s hsSU)).mp (hr.dvd_of_dvd_pow hrs)
    exact hreq ▸ hsSU
  have heq : f * M = D * ∏ r ∈ S \ U, r ^ a r := by
    apply Nat.eq_of_factorization_eq (mul_ne_zero hfne hMne) (mul_ne_zero hDne hene)
    intro r
    rw [Nat.factorization_mul hfne hMne, Nat.factorization_mul hDne hene,
      Finsupp.add_apply, Finsupp.add_apply,
      factorization_prod_prime_pow hSUp r, factorization_prod_prime_pow hSUp r]
    by_cases hrS : r ∈ S
    · by_cases hrU : r ∈ U
      · have hrnotSU : r ∉ S \ U := fun h => (Finset.mem_sdiff.mp h).2 hrU
        rw [if_neg hrnotSU, if_neg hrnotSU, zero_add, add_zero,
          factorization_prod_phi_part hUp r, if_pos hrU]
        exact hUeq r hrU
      · have hrSU : r ∈ S \ U := Finset.mem_sdiff.mpr ⟨hrS, hrU⟩
        rw [if_pos hrSU, if_pos hrSU]
        dsimp only [a]
        omega
    · have hrnotSU : r ∉ S \ U := fun h => hrS (Finset.mem_sdiff.mp h).1
      rw [if_neg hrnotSU, if_neg hrnotSU, zero_add, add_zero]
      by_cases hrp : r.Prime
      · have hMn : M.factorization r = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hd
          obtain ⟨q, hqQ, hrq⟩ := hrp.prime.dvd_finsetProd_iff _ |>.mp hd
          exact hrS (hQsupp q hqQ r hrp hrq)
        have hDn : D.factorization r = 0 := by
          have hrnotU : r ∉ U := fun h => hrS (hUS h)
          rw [factorization_prod_phi_part hUp r, if_neg hrnotU, zero_add]
          refine Finset.sum_eq_zero fun p hp => ?_
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hd
          exact hrS (hUphi p hp r hrp hd)
        rw [hMn, hDn]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hrp]
  exact hclosed U Q a f hUS hUphi ha hfSU hQne hQp heq

/-- General `|Q| = k - 1` Antichain Forcing Theorem: for any `k ≥ 2` and any antichain `U`
of odd primes with `v p = k`, at most `k - 2` primes in any valid family `F` can lie outside `S`. -/
lemma antichain_forcing {S U F : Finset ℕ} {v : ℕ → ℕ} {k : ℕ}
    (hk : 2 ≤ k)
    (hSp : ∀ p ∈ S, p.Prime ∧ 2 ≤ v p)
    (h2S : 2 ∈ S) (hv2 : v 2 = 2)
    (hclosed : ∀ (U Q : Finset ℕ) (a : ℕ → ℕ) (f : ℕ),
      U ⊆ S →
      (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
      (∀ r ∈ S \ U, a r < v r) →
      (∀ r : ℕ, r.Prime → r ∣ f → r ∈ S \ U) →
      Q.Nonempty → (∀ q ∈ Q, q.Prime) →
      f * ∏ q ∈ Q, (q - 1) = (∏ p ∈ U, p ^ (v p - 1) * (p - 1)) * ∏ r ∈ S \ U, r ^ a r →
      ∃ q ∈ Q, q ∈ S)
    (hUS : U ⊆ S) (h2notU : 2 ∉ U)
    (hUv : ∀ p ∈ U, v p = k)
    (hUphi : ∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S)
    (hUanti : ∀ p ∈ U, ∀ r ∈ U, ¬ r ∣ p - 1)
    (hF : ∀ P ∈ F, P.Prime ∧
      (∀ r : ℕ, r.Prime → r ∣ P - 1 → r ∈ S) ∧
      (∀ r ∈ U, (P - 1).factorization r = 1) ∧
      (∀ r ∈ S \ U, r ≠ 2 → (P - 1).factorization r ≤ 1 ∧ (r ∣ P - 1 → k ≤ v r)) ∧
      (k - 1) * (P - 1).factorization 2 ≤ 1 + ∑ p ∈ U, (p - 1).factorization 2) :
    (F \ S).card ≤ k - 2 := by
  classical
  by_contra hgt
  have hge : k - 1 ≤ (F \ S).card := by omega
  obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hge
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  have hQF : Q ⊆ F := Finset.Subset.trans hQsub Finset.sdiff_subset
  have hQp : ∀ q ∈ Q, q.Prime := fun q hq => (hF q (hQF hq)).1
  have hQne0 : ∀ q ∈ Q, q - 1 ≠ 0 := fun q hq => by have := (hQp q hq).two_le; omega
  have hQsupp : ∀ q ∈ Q, ∀ r : ℕ, r.Prime → r ∣ q - 1 → r ∈ S :=
    fun q hq => (hF q (hQF hq)).2.1
  have hUeq : ∀ r ∈ U,
      (∏ q ∈ Q, (q - 1)).factorization r = (v r - 1) + ∑ p ∈ U, (p - 1).factorization r := by
    intro r hrU
    rw [Nat.factorization_prod hQne0, Finsupp.finset_sum_apply]
    have hsumQ : ∑ q ∈ Q, (q - 1).factorization r = k - 1 := by
      calc
        ∑ q ∈ Q, (q - 1).factorization r = ∑ _q ∈ Q, 1 :=
          Finset.sum_congr rfl fun q hq => (hF q (hQF hq)).2.2.1 r hrU
        _ = Q.card := by simp
        _ = k - 1 := hQcard
    have hsumU : ∑ p ∈ U, (p - 1).factorization r = 0 :=
      Finset.sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd (hUanti p hp r hrU)
    rw [hsumQ, hsumU, hUv r hrU, add_zero]
  have hSUle : ∀ r ∈ S \ U,
      (∏ q ∈ Q, (q - 1)).factorization r ≤ (v r - 1) + ∑ p ∈ U, (p - 1).factorization r := by
    intro r hrSU
    rw [Nat.factorization_prod hQne0, Finsupp.finset_sum_apply]
    by_cases hr2 : r = 2
    · subst hr2
      rw [hv2]
      have hmul : (k - 1) * ∑ q ∈ Q, (q - 1).factorization 2 ≤
          (k - 1) * (1 + ∑ p ∈ U, (p - 1).factorization 2) := by
        rw [Finset.mul_sum]
        calc
          ∑ q ∈ Q, (k - 1) * (q - 1).factorization 2
              ≤ ∑ _q ∈ Q, (1 + ∑ p ∈ U, (p - 1).factorization 2) :=
                Finset.sum_le_sum fun q hq => (hF q (hQF hq)).2.2.2.2
          _ = Q.card * (1 + ∑ p ∈ U, (p - 1).factorization 2) := by simp
          _ = (k - 1) * (1 + ∑ p ∈ U, (p - 1).factorization 2) := by rw [hQcard]
      have hle := Nat.le_of_mul_le_mul_left hmul (by omega : 0 < k - 1)
      simpa using hle
    · by_cases hex : ∃ q ∈ Q, r ∣ q - 1
      · obtain ⟨q₀, hq₀Q, hq₀d⟩ := hex
        have hkv : k ≤ v r := ((hF q₀ (hQF hq₀Q)).2.2.2.1 r hrSU hr2).2 hq₀d
        have hsumQ : ∑ q ∈ Q, (q - 1).factorization r ≤ k - 1 := by
          calc
            ∑ q ∈ Q, (q - 1).factorization r ≤ ∑ _q ∈ Q, 1 :=
              Finset.sum_le_sum fun q hq => ((hF q (hQF hq)).2.2.2.1 r hrSU hr2).1
            _ = Q.card := by simp
            _ = k - 1 := hQcard
        omega
      · push Not at hex
        have hsum0 : ∑ q ∈ Q, (q - 1).factorization r = 0 :=
          Finset.sum_eq_zero fun q hq => Nat.factorization_eq_zero_of_not_dvd (hex q hq)
        omega
  obtain ⟨q, hqQ, hqS⟩ := lemmaG_iff hSp hclosed hUS hUphi hQne hQp hQsupp hUeq hSUle
  exact (Finset.mem_sdiff.mp (hQsub hqQ)).2 hqS

/-- Two-set valuation-free game `(S₂, S₃)` (`v ≤ 3` on `S`, hence `3 ∈ S₃`): full multi-prime
Lemma G on `S₂` combined with `|Q| = 2` antichain forcing on `S₃`. -/
def H1 : Prop :=
  ¬ ∃ S₂ S₃ : Finset ℕ,
    let S := insert 2 (S₂ ∪ S₃)
    (∀ p ∈ S, p.Prime) ∧ 2 ∉ S₂ ∧ 2 ∉ S₃ ∧ Disjoint S₂ S₃ ∧
    3 ∈ S₃ ∧ 7 ∈ S ∧ 19 ∈ S ∧ 43 ∈ S ∧ 127 ∈ S ∧
    (∀ (U : Finset ℕ) (P : ℕ), U ⊆ S₂ → P.Prime →
      (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ∣ P - 1 → r ∈ S) →
      (∀ r ∈ U, (P - 1).factorization r = 1 + ∑ p ∈ U, (p - 1).factorization r) →
      (∀ r ∈ insert 2 S₂ \ U, (P - 1).factorization r ≤ 1 + ∑ p ∈ U, (p - 1).factorization r) →
      (∀ r ∈ S₃, (P - 1).factorization r ≤ 2 + ∑ p ∈ U, (p - 1).factorization r) →
      P ∈ S) ∧
    (∀ (U F : Finset ℕ), U ⊆ S₃ →
      (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
      (∀ p ∈ U, ∀ r ∈ U, ¬ r ∣ p - 1) →
      (∀ P ∈ F, P.Prime ∧ (∀ r : ℕ, r.Prime → r ∣ P - 1 → r ∈ S) ∧
        (∀ r ∈ U, (P - 1).factorization r = 1) ∧
        (∀ r ∈ S₃ \ U, (P - 1).factorization r ≤ 1) ∧
        (∀ r ∈ S₂, ¬ r ∣ P - 1) ∧
        2 * (P - 1).factorization 2 ≤ 1 + ∑ p ∈ U, (p - 1).factorization 2) →
      (F \ S).card ≤ 1)

/-- Three-set valuation-free game `(S₂, S₃, S₄)` (`v ≤ 4` on `S`, `S₄.Nonempty`, `3 ∈ S₃ ∪ S₄`):
adds `|Q| = 3` antichain forcing `(F \ S).card ≤ 2` on `S₄`. -/
def H2 : Prop :=
  ¬ ∃ S₂ S₃ S₄ : Finset ℕ,
    let S := insert 2 (S₂ ∪ S₃ ∪ S₄)
    (∀ p ∈ S, p.Prime) ∧ 2 ∉ S₂ ∧ 2 ∉ S₃ ∧ 2 ∉ S₄ ∧
    Disjoint S₂ S₃ ∧ Disjoint S₂ S₄ ∧ Disjoint S₃ S₄ ∧ S₄.Nonempty ∧
    3 ∈ S₃ ∪ S₄ ∧ 7 ∈ S ∧ 19 ∈ S ∧ 43 ∈ S ∧ 127 ∈ S ∧
    (∀ (U : Finset ℕ) (P : ℕ), U ⊆ S₂ → P.Prime →
      (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ∣ P - 1 → r ∈ S) →
      (∀ r ∈ U, (P - 1).factorization r = 1 + ∑ p ∈ U, (p - 1).factorization r) →
      (∀ r ∈ insert 2 S₂ \ U, (P - 1).factorization r ≤ 1 + ∑ p ∈ U, (p - 1).factorization r) →
      (∀ r ∈ S₃, (P - 1).factorization r ≤ 2 + ∑ p ∈ U, (p - 1).factorization r) →
      (∀ r ∈ S₄, (P - 1).factorization r ≤ 3 + ∑ p ∈ U, (p - 1).factorization r) →
      P ∈ S) ∧
    (∀ (U F : Finset ℕ), U ⊆ S₃ →
      (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
      (∀ p ∈ U, ∀ r ∈ U, ¬ r ∣ p - 1) →
      (∀ P ∈ F, P.Prime ∧ (∀ r : ℕ, r.Prime → r ∣ P - 1 → r ∈ S) ∧
        (∀ r ∈ U, (P - 1).factorization r = 1) ∧
        (∀ r ∈ (S₃ ∪ S₄) \ U, (P - 1).factorization r ≤ 1) ∧
        (∀ r ∈ S₂, ¬ r ∣ P - 1) ∧
        2 * (P - 1).factorization 2 ≤ 1 + ∑ p ∈ U, (p - 1).factorization 2) →
      (F \ S).card ≤ 1) ∧
    (∀ (U F : Finset ℕ), U ⊆ S₄ →
      (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
      (∀ p ∈ U, ∀ r ∈ U, ¬ r ∣ p - 1) →
      (∀ P ∈ F, P.Prime ∧ (∀ r : ℕ, r.Prime → r ∣ P - 1 → r ∈ S) ∧
        (∀ r ∈ U, (P - 1).factorization r = 1) ∧
        (∀ r ∈ S₄ \ U, (P - 1).factorization r ≤ 1) ∧
        (∀ r ∈ S₂ ∪ S₃, ¬ r ∣ P - 1) ∧
        3 * (P - 1).factorization 2 ≤ 1 + ∑ p ∈ U, (p - 1).factorization 2) →
      (F \ S).card ≤ 2)

/-- High-valuation tail (`∃ p ∈ S, 5 ≤ v p`) with exact-exponent multi-prime Lemma G and
general `k`-level antichain forcing for all `k ≥ 2`. -/
def H3 : Prop :=
  ¬ ∃ (S : Finset ℕ) (v : ℕ → ℕ),
    (∀ p ∈ S, p.Prime ∧ 2 ≤ v p) ∧ 2 ∈ S ∧ v 2 = 2 ∧ 3 ∈ S ∧ 3 ≤ v 3 ∧
    7 ∈ S ∧ 19 ∈ S ∧ 43 ∈ S ∧ 127 ∈ S ∧ (∃ p ∈ S, 5 ≤ v p) ∧
    (∀ (U : Finset ℕ) (P : ℕ), U ⊆ S → P.Prime →
      (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ∣ P - 1 → r ∈ S) →
      (∀ r ∈ U, (P - 1).factorization r = (v r - 1) + ∑ p ∈ U, (p - 1).factorization r) →
      (∀ r ∈ S \ U, (P - 1).factorization r ≤ (v r - 1) + ∑ p ∈ U, (p - 1).factorization r) →
      P ∈ S) ∧
    (∀ (k : ℕ) (U F : Finset ℕ), 2 ≤ k → U ⊆ S → 2 ∉ U →
      (∀ p ∈ U, v p = k) →
      (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
      (∀ p ∈ U, ∀ r ∈ U, ¬ r ∣ p - 1) →
      (∀ P ∈ F, P.Prime ∧ (∀ r : ℕ, r.Prime → r ∣ P - 1 → r ∈ S) ∧
        (∀ r ∈ U, (P - 1).factorization r = 1) ∧
        (∀ r ∈ S \ U, r ≠ 2 → (P - 1).factorization r ≤ 1 ∧ (r ∣ P - 1 → k ≤ v r)) ∧
        (k - 1) * (P - 1).factorization 2 ≤ 1 + ∑ p ∈ U, (p - 1).factorization 2) →
      (F \ S).card ≤ k - 2)

theorem main : H1 → H2 → H3 → OMA.R_CarmichaelTotient_charmichaelTotient_R2.H2 := by
  intro h1 h2 h3
  classical
  rintro ⟨S, v, hSp, h2S, hv2, h3S, hv3, hclosed, _⟩
  have hclose_empty : ∀ T : Finset ℕ, T ⊆ S → (∏ r ∈ T, r + 1).Prime → ∏ r ∈ T, r + 1 ∈ S := by
    intro T hTS hP
    set P := ∏ r ∈ T, r + 1
    have hres := hclosed ∅ {P} (fun r => if r ∈ T then 1 else 0) 1
      (Finset.empty_subset _) (by simp)
      (fun r hr => by have := (hSp r (Finset.mem_sdiff.mp hr).1).2; split_ifs <;> omega)
      (fun r hr hd => absurd (Nat.le_of_dvd Nat.one_pos hd) (by have := hr.two_le; omega))
      (Finset.singleton_nonempty P)
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hP)
      (by
        simp only [Finset.prod_singleton, Finset.prod_empty, Finset.sdiff_empty, one_mul]
        rw [prod_ite_one hTS]
        omega)
    obtain ⟨q, hq, hqS⟩ := hres
    rwa [Finset.mem_singleton.mp hq] at hqS
  have hclose_nine : ∀ T : Finset ℕ, T ⊆ S → 3 ∉ T →
      (9 * ∏ r ∈ T, r + 1).Prime → 9 * ∏ r ∈ T, r + 1 ∈ S := by
    intro T hTS h3T hP
    set P := 9 * ∏ r ∈ T, r + 1
    have hres := hclosed ∅ {P} (fun r => if r = 3 then 2 else if r ∈ T then 1 else 0) 1
      (Finset.empty_subset _) (by simp)
      (fun r hr => by
        have := (hSp r (Finset.mem_sdiff.mp hr).1).2
        split_ifs with h3e
        · subst h3e; omega
        · omega
        · omega)
      (fun r hr hd => absurd (Nat.le_of_dvd Nat.one_pos hd) (by have := hr.two_le; omega))
      (Finset.singleton_nonempty P)
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hP)
      (by
        simp only [Finset.prod_singleton, Finset.prod_empty, Finset.sdiff_empty, one_mul]
        rw [prod_nine_ite h3S hTS h3T]
        omega)
    obtain ⟨q, hq, hqS⟩ := hres
    rwa [Finset.mem_singleton.mp hq] at hqS
  have h7S : 7 ∈ S := by
    have hsub : ({2, 3} : Finset ℕ) ⊆ S := by
      intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    simpa using hclose_empty {2, 3} hsub (by norm_num)
  have h19S : 19 ∈ S := by
    have hsub : ({2} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr h2S
    simpa using hclose_nine {2} hsub (by decide) (by norm_num)
  have h43S : 43 ∈ S := by
    have hsub : ({2, 3, 7} : Finset ℕ) ⊆ S := by
      intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> assumption
    simpa using hclose_empty {2, 3, 7} hsub (by norm_num)
  have h127S : 127 ∈ S := by
    have hsub : ({2, 7} : Finset ℕ) ⊆ S := by
      intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    simpa using hclose_nine {2, 7} hsub (by decide) (by norm_num)
  have hsingle : ∀ (U : Finset ℕ) (P : ℕ), U ⊆ S → P.Prime →
      (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ∣ P - 1 → r ∈ S) →
      (∀ r ∈ U, (P - 1).factorization r = (v r - 1) + ∑ p ∈ U, (p - 1).factorization r) →
      (∀ r ∈ S \ U, (P - 1).factorization r ≤ (v r - 1) + ∑ p ∈ U, (p - 1).factorization r) →
      P ∈ S := by
    intro U P hUS hP hUphi hPsupp hUeq hSUle
    have hres := lemmaG_iff hSp hclosed hUS hUphi (Finset.singleton_nonempty P)
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hP)
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hPsupp)
      (fun r hr => by simpa using hUeq r hr)
      (fun r hr => by simpa using hSUle r hr)
    obtain ⟨q, hq, hqS⟩ := hres
    rwa [Finset.mem_singleton.mp hq] at hqS
  by_cases h5 : ∃ p ∈ S, 5 ≤ v p
  · exact h3 ⟨S, v, hSp, h2S, hv2, h3S, hv3, h7S, h19S, h43S, h127S, h5, hsingle,
      fun k U F hk hUS h2U hUv hUphi hUanti hF =>
        antichain_forcing hk hSp h2S hv2 hclosed hUS h2U hUv hUphi hUanti hF⟩
  push Not at h5
  set S₂ := S.filter (fun p => p ≠ 2 ∧ v p = 2)
  set S₃ := S.filter (fun p => p ≠ 2 ∧ v p = 3)
  set S₄ := S.filter (fun p => p ≠ 2 ∧ v p = 4)
  have h2notS2 : 2 ∉ S₂ := by simp [S₂]
  have h2notS3 : 2 ∉ S₃ := by simp [S₃]
  have h2notS4 : 2 ∉ S₄ := by simp [S₄]
  have hd23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [S₂, S₃, Finset.mem_filter] at h1 h2; omega
  have hd24 : Disjoint S₂ S₄ := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [S₂, S₄, Finset.mem_filter] at h1 h2; omega
  have hd34 : Disjoint S₃ S₄ := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [S₃, S₄, Finset.mem_filter] at h1 h2; omega
  have hS_eq : S = insert 2 (S₂ ∪ S₃ ∪ S₄) := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, S₂, S₃, S₄]
    constructor
    · intro hp
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · have hge := (hSp p hp).2
        have hlt := h5 p hp
        have : v p = 2 ∨ v p = 3 ∨ v p = 4 := by omega
        rcases this with h | h | h
        · exact Or.inr (Or.inl (Or.inl ⟨hp, hp2, h⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨hp, hp2, h⟩))
        · exact Or.inr (Or.inr ⟨hp, hp2, h⟩)
    · rintro (rfl | ((⟨hp, _, _⟩ | ⟨hp, _, _⟩) | ⟨hp, _, _⟩)) <;> assumption
  by_cases hS4ne : S₄.Nonempty
  · have h3S34 : 3 ∈ S₃ ∪ S₄ := by
      have hlt3 := h5 3 h3S
      have : v 3 = 3 ∨ v 3 = 4 := by omega
      rcases this with h | h
      · exact Finset.mem_union_left S₄ (Finset.mem_filter.mpr ⟨h3S, by decide, h⟩)
      · exact Finset.mem_union_right S₃ (Finset.mem_filter.mpr ⟨h3S, by decide, h⟩)
    refine h2 ⟨S₂, S₃, S₄, ?_⟩
    dsimp only
    rw [← hS_eq]
    refine ⟨fun p hp => (hSp p hp).1, h2notS2, h2notS3, h2notS4, hd23, hd24, hd34, hS4ne,
      h3S34, h7S, h19S, h43S, h127S, ?_, ?_, ?_⟩
    · intro U P hUS2 hP hUphi hPsupp hUeq h22le h3le h4le
      have hUS : U ⊆ S := Finset.Subset.trans hUS2 (Finset.filter_subset _ S)
      refine hsingle U P hUS hP hUphi hPsupp ?_ ?_
      · intro r hrU
        have hvr : v r = 2 := (Finset.mem_filter.mp (hUS2 hrU)).2.2
        simpa [hvr] using hUeq r hrU
      · intro r hrSU
        have hrS := (Finset.mem_sdiff.mp hrSU).1
        have hrnotU := (Finset.mem_sdiff.mp hrSU).2
        by_cases hr2 : r = 2
        · subst hr2
          have hmem : 2 ∈ insert 2 S₂ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self 2 S₂, hrnotU⟩
          simpa [hv2] using h22le 2 hmem
        · have hge := (hSp r hrS).2
          have hlt := h5 r hrS
          have : v r = 2 ∨ v r = 3 ∨ v r = 4 := by omega
          rcases this with hv | hv | hv
          · have hmem : r ∈ insert 2 S₂ \ U := Finset.mem_sdiff.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hrS, hr2, hv⟩), hrnotU⟩
            simpa [hv] using h22le r hmem
          · have hmem : r ∈ S₃ := Finset.mem_filter.mpr ⟨hrS, hr2, hv⟩
            simpa [hv] using h3le r hmem
          · have hmem : r ∈ S₄ := Finset.mem_filter.mpr ⟨hrS, hr2, hv⟩
            simpa [hv] using h4le r hmem
    · intro U F hUS3 hUphi hUanti hF
      have hUS : U ⊆ S := Finset.Subset.trans hUS3 (Finset.filter_subset _ S)
      have h2U : 2 ∉ U := fun h => h2notS3 (hUS3 h)
      have hUv : ∀ p ∈ U, v p = 3 := fun p hp => (Finset.mem_filter.mp (hUS3 hp)).2.2
      refine antichain_forcing (k := 3) (by decide) hSp h2S hv2 hclosed hUS h2U hUv hUphi hUanti ?_
      intro P hPF
      obtain ⟨hP, hPsupp, hPU, hP34, hPnot2, hP2⟩ := hF P hPF
      refine ⟨hP, hPsupp, hPU, ?_, by simpa using hP2⟩
      intro r hrSU hr2
      have hrS := (Finset.mem_sdiff.mp hrSU).1
      have hrnotU := (Finset.mem_sdiff.mp hrSU).2
      have hge := (hSp r hrS).2
      have hlt := h5 r hrS
      by_cases hv : v r = 2
      · have hrS2 : r ∈ S₂ := Finset.mem_filter.mpr ⟨hrS, hr2, hv⟩
        have hnd := hPnot2 r hrS2
        exact ⟨by rw [Nat.factorization_eq_zero_of_not_dvd hnd]; omega, fun hd => absurd hd hnd⟩
      · have hmem : r ∈ (S₃ ∪ S₄) \ U := by
          refine Finset.mem_sdiff.mpr ⟨?_, hrnotU⟩
          have : v r = 3 ∨ v r = 4 := by omega
          rcases this with h | h
          · exact Finset.mem_union_left S₄ (Finset.mem_filter.mpr ⟨hrS, hr2, h⟩)
          · exact Finset.mem_union_right S₃ (Finset.mem_filter.mpr ⟨hrS, hr2, h⟩)
        exact ⟨hP34 r hmem, fun _ => by omega⟩
    · intro U F hUS4 hUphi hUanti hF
      have hUS : U ⊆ S := Finset.Subset.trans hUS4 (Finset.filter_subset _ S)
      have h2U : 2 ∉ U := fun h => h2notS4 (hUS4 h)
      have hUv : ∀ p ∈ U, v p = 4 := fun p hp => (Finset.mem_filter.mp (hUS4 hp)).2.2
      refine antichain_forcing (k := 4) (by decide) hSp h2S hv2 hclosed hUS h2U hUv hUphi hUanti ?_
      intro P hPF
      obtain ⟨hP, hPsupp, hPU, hP4, hPnot23, hP2⟩ := hF P hPF
      refine ⟨hP, hPsupp, hPU, ?_, by simpa using hP2⟩
      intro r hrSU hr2
      have hrS := (Finset.mem_sdiff.mp hrSU).1
      have hrnotU := (Finset.mem_sdiff.mp hrSU).2
      have hge := (hSp r hrS).2
      have hlt := h5 r hrS
      by_cases hv : v r = 4
      · have hmem : r ∈ S₄ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hrS, hr2, hv⟩, hrnotU⟩
        exact ⟨hP4 r hmem, fun _ => by omega⟩
      · have hrS23 : r ∈ S₂ ∪ S₃ := by
          have : v r = 2 ∨ v r = 3 := by omega
          rcases this with h | h
          · exact Finset.mem_union_left S₃ (Finset.mem_filter.mpr ⟨hrS, hr2, h⟩)
          · exact Finset.mem_union_right S₂ (Finset.mem_filter.mpr ⟨hrS, hr2, h⟩)
        have hnd := hPnot23 r hrS23
        exact ⟨by rw [Nat.factorization_eq_zero_of_not_dvd hnd]; omega, fun hd => absurd hd hnd⟩
  · have hS4emp : S₄ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS4ne
    have hS_eq2 : S = insert 2 (S₂ ∪ S₃) := by simpa [hS4emp] using hS_eq
    have h3S3 : 3 ∈ S₃ := by
      have h3notS4 : 3 ∉ S₄ := by rw [hS4emp]; simp
      have hlt3 := h5 3 h3S
      have hv3_eq : v 3 = 3 := by
        by_contra hne
        have hv3_4 : v 3 = 4 := by omega
        exact h3notS4 (Finset.mem_filter.mpr ⟨h3S, by decide, hv3_4⟩)
      exact Finset.mem_filter.mpr ⟨h3S, by decide, hv3_eq⟩
    refine h1 ⟨S₂, S₃, ?_⟩
    dsimp only
    rw [← hS_eq2]
    refine ⟨fun p hp => (hSp p hp).1, h2notS2, h2notS3, hd23, h3S3, h7S, h19S, h43S, h127S, ?_, ?_⟩
    · intro U P hUS2 hP hUphi hPsupp hUeq h22le h3le
      have hUS : U ⊆ S := Finset.Subset.trans hUS2 (Finset.filter_subset _ S)
      refine hsingle U P hUS hP hUphi hPsupp ?_ ?_
      · intro r hrU
        have hvr : v r = 2 := (Finset.mem_filter.mp (hUS2 hrU)).2.2
        simpa [hvr] using hUeq r hrU
      · intro r hrSU
        have hrS := (Finset.mem_sdiff.mp hrSU).1
        have hrnotU := (Finset.mem_sdiff.mp hrSU).2
        have hrmem : r ∈ insert 2 (S₂ ∪ S₃) := hS_eq2 ▸ hrS
        simp only [Finset.mem_insert, Finset.mem_union] at hrmem
        rcases hrmem with rfl | hr2 | hr3
        · have hmem : 2 ∈ insert 2 S₂ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self 2 S₂, hrnotU⟩
          simpa [hv2] using h22le 2 hmem
        · have hvr : v r = 2 := (Finset.mem_filter.mp hr2).2.2
          have hmem : r ∈ insert 2 S₂ \ U :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hr2, hrnotU⟩
          simpa [hvr] using h22le r hmem
        · have hvr : v r = 3 := (Finset.mem_filter.mp hr3).2.2
          simpa [hvr] using h3le r hr3
    · intro U F hUS3 hUphi hUanti hF
      have hUS : U ⊆ S := Finset.Subset.trans hUS3 (Finset.filter_subset _ S)
      have h2U : 2 ∉ U := fun h => h2notS3 (hUS3 h)
      have hUv : ∀ p ∈ U, v p = 3 := fun p hp => (Finset.mem_filter.mp (hUS3 hp)).2.2
      refine antichain_forcing (k := 3) (by decide) hSp h2S hv2 hclosed hUS h2U hUv hUphi hUanti ?_
      intro P hPF
      obtain ⟨hP, hPsupp, hPU, hP3, hPnot2, hP2⟩ := hF P hPF
      refine ⟨hP, hPsupp, hPU, ?_, by simpa using hP2⟩
      intro r hrSU hr2
      have hrS := (Finset.mem_sdiff.mp hrSU).1
      have hrnotU := (Finset.mem_sdiff.mp hrSU).2
      have hrmem : r ∈ insert 2 (S₂ ∪ S₃) := hS_eq2 ▸ hrS
      simp only [Finset.mem_insert, Finset.mem_union] at hrmem
      rcases hrmem with rfl | hrS2 | hrS3
      · exact absurd rfl hr2
      · have hnd := hPnot2 r hrS2
        exact ⟨by rw [Nat.factorization_eq_zero_of_not_dvd hnd]; omega, fun hd => absurd hd hnd⟩
      · have hvr : v r = 3 := (Finset.mem_filter.mp hrS3).2.2
        have hmem : r ∈ S₃ \ U := Finset.mem_sdiff.mpr ⟨hrS3, hrnotU⟩
        exact ⟨hP3 r hmem, fun _ => by omega⟩

end OMA.R_CarmichaelTotient_charmichaelTotient_R2_H2_R2
