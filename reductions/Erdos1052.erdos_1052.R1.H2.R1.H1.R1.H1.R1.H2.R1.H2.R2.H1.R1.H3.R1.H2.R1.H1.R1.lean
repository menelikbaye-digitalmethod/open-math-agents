import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1

/-!
In the exponent-thirteen balance, the prime 23 cannot occur in the binary
factor because 2 has odd order modulo 23. The valuations at 11 and 23
therefore give unique suppliers. In the shared case the supplier is at
least 12143. Otherwise their lower bounds are 131 and 137. Removing the
supplier shifts cancels 11 and 23 from the balance and leaves a product
whose successors supply neither label.

The reduced balance and original binary sieve are from the parent
reduction. The supplier lower bounds are finite kernel-checked prime tests.
-/

open scoped BigOperators

namespace OMA.ThirteenSuppliers

theorem no_binary23 (a : ℕ) : ¬ 23 ∣ 2 ^ a + 1 := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) 23).2 hd
  push_cast at hz
  have hminus : (2 : ZMod 23) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have h11 : (2 : ZMod 23) ^ 11 = 1 := by decide +kernel
  have hp : ((2 : ZMod 23) ^ a) ^ 11 = 1 := by
    rw [← pow_mul, Nat.mul_comm a, pow_mul, h11, one_pow]
  rw [hminus] at hp
  exact (by decide +kernel : (-1 : ZMod 23) ^ 11 ≠ 1) hp

theorem coefficient (r : ℕ) (hr3 : r ≠ 3) :
    (3 ^ 7 * 11 * 23 : ℕ).factorization r =
      (if r = 11 then 1 else 0) + (if r = 23 then 1 else 0) := by
  have h3 : Nat.Prime 3 := by decide
  have h11 : Nat.Prime 11 := by decide
  have h23 : Nat.Prime 23 := by decide
  rw [Nat.factorization_mul (by decide : (3 ^ 7 * 11 : ℕ) ≠ 0) (by decide),
    Nat.factorization_mul (by decide : (3 ^ 7 : ℕ) ≠ 0) (by decide),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
    h3.factorization, h11.factorization, h23.factorization]
  simp [Finsupp.single_apply, hr3.symm, eq_comm]

theorem source_budget {a r : ℕ} {U : Finset ℕ} (hr : r ≠ 2)
    (hU : ∀ q ∈ U, q.Prime ∧ q ≠ r)
    (E : (2 ^ a + 1) * 2 ^ 20 * (∏ q ∈ U, (q + 1)) =
      2 ^ (a + 1) * (3 ^ 7 * 11 * 23) * (∏ q ∈ U, q)) :
    (2 ^ a + 1).factorization r + ∑ q ∈ U, (q + 1).factorization r =
      (3 ^ 7 * 11 * 23 : ℕ).factorization r := by
  have hshift : (∏ q ∈ U, (q + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => Nat.succ_ne_zero q
  have hprod : (∏ q ∈ U, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (hU q hq).1.ne_zero
  have htarget : (∏ q ∈ U, q).factorization r = 0 := by
    rw [Nat.factorization_prod_apply (fun q hq => (hU q hq).1.ne_zero)]
    exact Finset.sum_eq_zero fun q hq => by
      by_contra h
      exact (hU q hq).2 ((hU q hq).1.eq_of_factorization_pos h)
  have hd : ∀ k : ℕ, (2 ^ k : ℕ).factorization r = 0 := by
    intro k
    rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization]
    simp [hr.symm]
  have h := congrArg (fun x : ℕ => x.factorization r) E
  change ((2 ^ a + 1) * 2 ^ 20 * (∏ q ∈ U, (q + 1))).factorization r =
    (2 ^ (a + 1) * (3 ^ 7 * 11 * 23) * (∏ q ∈ U, q)).factorization r at h
  rw [Nat.factorization_mul (by positivity : (2 ^ a + 1) * 2 ^ 20 ≠ 0) hshift,
    Nat.factorization_mul (by positivity : 2 ^ a + 1 ≠ 0) (by decide),
    Nat.factorization_mul (by positivity : 2 ^ (a + 1) * (3 ^ 7 * 11 * 23) ≠ 0) hprod,
    Nat.factorization_mul (by positivity : 2 ^ (a + 1) ≠ 0) (by decide)] at h
  simpa only [Finsupp.add_apply, hd, htarget, add_zero, zero_add,
    Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q)] using h

theorem unique_source {U : Finset ℕ} {r : ℕ} (pr : r.Prime)
    (hsum : ∑ q ∈ U, (q + 1).factorization r = 1) :
    ∃! q, q ∈ U ∧ r ∣ q + 1 := by
  classical
  obtain ⟨q, hq, hv⟩ : ∃ q ∈ U, 1 ≤ (q + 1).factorization r := by
    by_contra! h
    have hh := Finset.sum_eq_zero (s := U) (f := fun p => (p + 1).factorization r)
      (fun p hp => by have := h p hp; omega)
    omega
  refine ⟨q, ⟨hq, (pr.dvd_iff_one_le_factorization (Nat.succ_ne_zero q)).2 hv⟩, ?_⟩
  intro p hp
  by_contra hpq
  have he : (∑ t ∈ U.erase q, (t + 1).factorization r) + (q + 1).factorization r = 1 :=
    (Finset.sum_erase_add U (fun p : ℕ => (p + 1).factorization r) hq).trans hsum
  have hm := Finset.single_le_sum (s := U.erase q) (f := fun p : ℕ => (p + 1).factorization r)
    (fun i _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hpq, hp.1⟩)
  have hpp := (pr.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).1 hp.2
  have ht : 1 + 1 ≤
      (∑ t ∈ U.erase q, (t + 1).factorization r) + (q + 1).factorization r :=
    Nat.add_le_add (hpp.trans hm) hv
  rw [he] at ht
  exact (by decide : ¬1 + 1 ≤ 1) ht

theorem source_le {U : Finset ℕ} {r q : ℕ} (hq : q ∈ U) :
    (q + 1).factorization r ≤ ∑ p ∈ U, (p + 1).factorization r :=
  Finset.single_le_sum (s := U) (f := fun p : ℕ => (p + 1).factorization r)
    (fun _ _ => Nat.zero_le _) hq

end OMA.ThirteenSuppliers

namespace OMA.ThirteenSuppliers

private theorem evenSucc {p : ℕ} (hp : p.Prime) (h : p ≠ 2) : 2 ∣ p + 1 := by
  rcases hp.eq_two_or_odd with he | ho
  · exact (h he).elim
  · omega

private theorem elevenSmall :
    ∀ k : Fin 6, ¬ (¬ 5 ∣ 22 * (k : ℕ) ∧ 22 * (k : ℕ) - 1 ≠ 43 ∧
      (22 * (k : ℕ) - 1).Prime) := by decide +kernel

private theorem twentyThreeSmall :
    ∀ k : Fin 3, ¬ (46 * (k : ℕ) - 1).Prime := by decide +kernel

set_option maxRecDepth 100000 in
private theorem sharedSmall :
    ∀ k : Fin 24, ¬ (¬ 5 ∣ 506 * (k : ℕ) ∧ ¬ 7 ∣ 506 * (k : ℕ) ∧
      ¬ 13 ∣ 506 * (k : ℕ) ∧ ¬ 19 ∣ 506 * (k : ℕ) ∧ ¬ 121 ∣ 506 * (k : ℕ) ∧
      (506 * (k : ℕ) - 1).Prime) := by decide +kernel

theorem supplier11 {p : ℕ} (hp : p.Prime) (h11 : 11 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h43 : p ≠ 43) : 131 ≤ p := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h11
  obtain ⟨k, hk⟩ : 22 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 11) (evenSucc hp hp2) h11
  by_contra hn
  apply elevenSmall ⟨k, by omega⟩
  change ¬ 5 ∣ 22 * k ∧ 22 * k - 1 ≠ 43 ∧ (22 * k - 1).Prime
  rw [← hk, Nat.add_sub_cancel]
  exact ⟨h5, h43, hp⟩

theorem supplier23 {p : ℕ} (hp : p.Prime) (h23 : 23 ∣ p + 1) : 137 ≤ p := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h23
  obtain ⟨k, hk⟩ : 46 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 23) (evenSucc hp hp2) h23
  by_contra hn
  apply twentyThreeSmall ⟨k, by omega⟩
  change (46 * k - 1).Prime
  rwa [← hk, Nat.add_sub_cancel]

theorem supplierShared {p : ℕ} (hp : p.Prime) (h11 : 11 ∣ p + 1) (h23 : 23 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1)
    (h19 : ¬ 19 ∣ p + 1) (h121 : ¬ 121 ∣ p + 1) : 12143 ≤ p := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h11
  have h22 : 22 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 11) (evenSucc hp hp2) h11
  obtain ⟨k, hk⟩ : 506 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 22 23) h22 h23
  by_contra hn
  apply sharedSmall ⟨k, by omega⟩
  change ¬ 5 ∣ 506 * k ∧ ¬ 7 ∣ 506 * k ∧ ¬ 13 ∣ 506 * k ∧ ¬ 19 ∣ 506 * k ∧
    ¬ 121 ∣ 506 * k ∧ (506 * k - 1).Prime
  rw [← hk, Nat.add_sub_cancel]
  exact ⟨h5, h7, h13, h19, h121, hp⟩

end OMA.ThirteenSuppliers

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1

open OMA.ThirteenSuppliers

private theorem shared_balance {a r k : ℕ} {U : Finset ℕ}
    (hr : r ∈ U) (er : r + 1 = 253 * k)
    (E : (2 ^ a + 1) * 2 ^ 20 * (∏ q ∈ U, (q + 1)) =
      2 ^ (a + 1) * (3 ^ 7 * 11 * 23) * (∏ q ∈ U, q)) :
    (2 ^ a + 1) * 2 ^ 20 * k * (∏ q ∈ U.erase r, (q + 1)) =
      2 ^ (a + 1) * 3 ^ 7 * (∏ q ∈ U, q) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 253)
  calc
    253 * ((2 ^ a + 1) * 2 ^ 20 * k * (∏ q ∈ U.erase r, (q + 1))) =
        (2 ^ a + 1) * 2 ^ 20 * ((∏ q ∈ U.erase r, (q + 1)) * (r + 1)) := by rw [er]; ac_rfl
    _ = _ := by
      rw [Finset.prod_erase_mul U (fun q : ℕ => q + 1) hr, E]
      change 2 ^ (a + 1) * (3 ^ 7 * 11 * 23) * (∏ q ∈ U, q) =
        (11 * 23) * (2 ^ (a + 1) * 3 ^ 7 * (∏ q ∈ U, q))
      ac_rfl

private theorem separate_balance {a r s k l : ℕ} {U : Finset ℕ}
    (hr : r ∈ U) (hs : s ∈ U) (hrs : r ≠ s) (er : r + 1 = 11 * k) (es : s + 1 = 23 * l)
    (E : (2 ^ a + 1) * 2 ^ 20 * (∏ q ∈ U, (q + 1)) =
      2 ^ (a + 1) * (3 ^ 7 * 11 * 23) * (∏ q ∈ U, q)) :
    (2 ^ a + 1) * 2 ^ 20 * k * l * (∏ q ∈ (U.erase r).erase s, (q + 1)) =
      2 ^ (a + 1) * 3 ^ 7 * (∏ q ∈ U, q) := by
  have hs' : s ∈ U.erase r := Finset.mem_erase.mpr ⟨Ne.symm hrs, hs⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 253)
  calc
    253 * ((2 ^ a + 1) * 2 ^ 20 * k * l * (∏ q ∈ (U.erase r).erase s, (q + 1))) =
        (2 ^ a + 1) * 2 ^ 20 * (((∏ q ∈ (U.erase r).erase s, (q + 1)) * (s + 1)) * (r + 1)) := by
      change (11 * 23) * _ = _
      rw [er, es]
      ac_rfl
    _ = _ := by
      rw [Finset.prod_erase_mul (U.erase r) (fun q : ℕ => q + 1) hs',
        Finset.prod_erase_mul U (fun q : ℕ => q + 1) hr, E]
      change 2 ^ (a + 1) * (3 ^ 7 * 11 * 23) * (∏ q ∈ U, q) =
        (11 * 23) * (2 ^ (a + 1) * 3 ^ 7 * (∏ q ∈ U, q))
      ac_rfl

/-- Both residual odd factors come from the same successor. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (U : Finset ℕ), 16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠23 ∧ p≠43 ∧ p≠31 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    ¬11∣2^a+1 →
    (∀ d ∈ ({7, 8, 211, 251, 421, 443, 461, 499, 509, 541, 557, 569, 577, 607, 641, 659, 661, 669, 713, 727, 807, 809, 821, 877} : Finset ℕ), a % (2*d) ≠ d) →
    32 ∣ a → (∃k : ℕ,a=2^k) →
    ∀ r k : ℕ, r ∈ U → 12143 ≤ r → r + 1 = 253 * k →
      (∀ p ∈ U.erase r, ¬ 11 ∣ p + 1 ∧ ¬ 23 ∣ p + 1) →
      (2 ^ a + 1) * 2 ^ 20 * k * (∏ p ∈ U.erase r, (p + 1)) =
        2 ^ (a + 1) * 3 ^ 7 * (∏ p ∈ U, p) → a ≤ M

/-- The two residual odd factors come from distinct successors. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (U : Finset ℕ), 16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠23 ∧ p≠43 ∧ p≠31 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    ¬11∣2^a+1 →
    (∀ d ∈ ({7, 8, 211, 251, 421, 443, 461, 499, 509, 541, 557, 569, 577, 607, 641, 659, 661, 669, 713, 727, 807, 809, 821, 877} : Finset ℕ), a % (2*d) ≠ d) →
    32 ∣ a → (∃k : ℕ,a=2^k) →
    ∀ r s k l : ℕ, r ∈ U → s ∈ U → r ≠ s → 131 ≤ r → 137 ≤ s →
      r + 1 = 11 * k → s + 1 = 23 * l → (¬ 23 ∣ r + 1) → (¬ 11 ∣ s + 1) →
      (∀ p ∈ (U.erase r).erase s, ¬ 11 ∣ p + 1 ∧ ¬ 23 ∣ p + 1) →
      (2 ^ a + 1) * 2 ^ 20 * k * l * (∏ p ∈ (U.erase r).erase s, (p + 1)) =
        2 ^ (a + 1) * 3 ^ 7 * (∏ p ∈ U, p) → a ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H1 := by
  rintro ⟨M₁, hg₁⟩ ⟨M₂, hg₂⟩
  refine ⟨max M₁ M₂, fun a U ha havoid hU hb₁₁ E uniq₁₁ havoid' h32 hpow => ?_⟩
  have budget₁₁ := source_budget (a := a) (r := 11) (by decide)
    (fun p hp => ⟨(hU p hp).1, (hU p hp).2.2.1⟩) E
  have budget₂₃ := source_budget (a := a) (r := 23) (by decide)
    (fun p hp => ⟨(hU p hp).1, (hU p hp).2.2.2.1⟩) E
  rw [Nat.factorization_eq_zero_of_not_dvd hb₁₁, zero_add,
    coefficient 11 (by decide)] at budget₁₁
  rw [Nat.factorization_eq_zero_of_not_dvd (no_binary23 a), zero_add,
    coefficient 23 (by decide)] at budget₂₃
  have sum₁₁ : ∑ p ∈ U, (p + 1).factorization 11 = 1 := by simpa using budget₁₁
  have sum₂₃ : ∑ p ∈ U, (p + 1).factorization 23 = 1 := by simpa using budget₂₃
  have noBad (v : ℕ) (hv : v ∈ ({5, 7, 13, 19} : Finset ℕ)) (p : ℕ) (hp : p ∈ U) :
      ¬ v ∣ p + 1 := by
    have hv' : v.Prime ∧ v ≠ 2 ∧ v ≠ 3 ∧ v ≠ 11 ∧ v ≠ 23 ∧
        v ∈ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> norm_num <;> decide
    have e := source_budget hv'.2.1
      (fun q hq => ⟨(hU q hq).1, fun h => (hU q hq).2.2.2.2.2.2 (h.symm ▸ hv'.2.2.2.2.2)⟩) E
    rw [coefficient v hv'.2.2.1, if_neg hv'.2.2.2.1, if_neg hv'.2.2.2.2.1] at e
    intro hd
    have h := (hv'.1.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).1 hd
    have hl := source_le (r := v) hp
    have hz : (∑ q ∈ U, (q + 1).factorization v) ≤ 0 := calc
      _ ≤ (2 ^ a + 1).factorization v + ∑ q ∈ U, (q + 1).factorization v := Nat.le_add_left _ _
      _ = 0 := e
    exact (by decide : ¬1 ≤ 0) (h.trans (hl.trans hz))
  have no₁₂₁ (p : ℕ) (hp : p ∈ U) : ¬ 121 ∣ p + 1 := by
    intro hd
    have h := ((show Nat.Prime 11 by decide).pow_dvd_iff_le_factorization
      (k := 2) (Nat.succ_ne_zero p)).1 hd
    have hm := source_le (r := 11) hp
    exact (by decide : ¬2 ≤ 1) (h.trans (hm.trans (Nat.le_of_eq sum₁₁)))
  obtain ⟨r, ⟨hr, hr₁₁⟩, ur⟩ := uniq₁₁
  obtain ⟨s, ⟨hs, hs₂₃⟩, us⟩ := unique_source (by decide : Nat.Prime 23) sum₂₃
  by_cases hrs : r = s
  · subst s
    have lb := supplierShared (hU r hr).1 hr₁₁ hs₂₃
      (noBad 5 (by simp) r hr) (noBad 7 (by simp) r hr)
      (noBad 13 (by simp) r hr) (noBad 19 (by simp) r hr) (no₁₂₁ r hr)
    obtain ⟨k, hk⟩ : 253 ∣ r + 1 :=
      (show Nat.Coprime 11 23 by decide).mul_dvd_of_dvd_of_dvd hr₁₁ hs₂₃
    have clean : ∀ p ∈ U.erase r, ¬ 11 ∣ p + 1 ∧ ¬ 23 ∣ p + 1 := by
      intro p hp
      obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
      exact ⟨fun hd => hne (ur p ⟨hp, hd⟩), fun hd => hne (us p ⟨hp, hd⟩)⟩
    exact (hg₁ a U ha havoid hU hb₁₁ havoid' h32 hpow r k hr lb hk clean
      (shared_balance hr hk E)).trans (le_max_left _ _)
  · have lr := supplier11 (hU r hr).1 hr₁₁ (noBad 5 (by simp) r hr) (hU r hr).2.2.2.2.1
    have ls := supplier23 (hU s hs).1 hs₂₃
    obtain ⟨k, hk⟩ := hr₁₁
    obtain ⟨l, hl⟩ := hs₂₃
    have clean : ∀ p ∈ (U.erase r).erase s, ¬ 11 ∣ p + 1 ∧ ¬ 23 ∣ p + 1 := by
      intro p hp
      obtain ⟨hns, hp⟩ := Finset.mem_erase.mp hp
      obtain ⟨hnr, hp⟩ := Finset.mem_erase.mp hp
      exact ⟨fun hd => hnr (ur p ⟨hp, hd⟩), fun hd => hns (us p ⟨hp, hd⟩)⟩
    have nr : ¬ 23 ∣ r + 1 := fun hd => hrs (us r ⟨hr, hd⟩)
    have ns : ¬ 11 ∣ s + 1 := fun hd => hrs (ur s ⟨hs, hd⟩).symm
    exact (hg₂ a U ha havoid hU hb₁₁ havoid' h32 hpow r s k l hr hs hrs lr ls hk hl nr ns clean
      (separate_balance hr hs hrs hk hl E)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1
