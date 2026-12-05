import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6

/-!
# Sparse-core parity and modular exclusions for `R2.H2.R6.H2`

When the nontrivial divisors of an odd powerful core `c` have reciprocal sum
at most `1 / 100` (`D ≤ 1 / 100`), we prove unconditionally:
1. No odd exponent `a ≥ 5` can occur (`sparse_odd_a_impossible`): `3 ∣ 2 ^ a + 1`
   forces `3 ∈ S` isolated (`∀ q ∈ S, ¬ 3 ∣ q + 1`). For `a = 5`, `11 ∣ 2 ^ 5 + 1`
   forces `11 ∈ S` with `3 ∣ 11 + 1`, contradiction; for `a ≥ 7`, the abundancy
   product is at most `(129 / 128) * (200 / 199) * (4 / 3) * (8388608 / 5803245) * (50 / 49) < 2`.
2. No exponent `a ≡ 4 (mod 8)` can occur (`sparse_four_not_eight_impossible`):
   `17 ∣ 2 ^ a + 1` forces `17 ∈ S`, supplying `9 ∣ 17 + 1` while `¬ 3 ∣ c`,
   contradicting squarefreeness of `∏ p ∈ S, p`.
3. No exponent `a ≡ 10 (mod 20)` can occur (`sparse_two_mod_four_five_dvd_impossible`):
   `25 ∣ 2 ^ a + 1` forces `5 ∈ S` and `25 ∣ LHS` while `¬ 5 ∣ c`.

This reduces `R2.H2.R6.H2` to sparse cores with `8 ∣ a` or `a ≡ 2 (mod 4), 5 ∤ a`,
together with dense cores `1 / 100 < D`.

Credit: @Payday1sNTtomorr0wX
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1

open FixedCoreBudget FixedCoreMixedMass FixedCorePureMass FixedCoreAbundancy

private lemma two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

private lemma b_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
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

private lemma one_add_le_b {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

private lemma prime_sq_not_dvd_balance_prod {a c u r : ℕ} {S : Finset ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hp : ∀ p ∈ S, p.Prime)
    (hbal : u * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p) :
    ¬ r ^ 2 ∣ u * (∏ p ∈ S, (1 + p)) := by
  intro hd
  rw [hbal, show 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) by
    rw [pow_succ]; ac_rfl] at hd
  have hcop2 : Nat.Coprime (r ^ 2) (2 ^ (a + 1)) :=
    ((hr.coprime_iff_not_dvd.mpr fun h =>
      hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)).pow_left 2).pow_right (a + 1)
  have hdiv1 : r ^ 2 ∣ c * ∏ p ∈ S, p := hcop2.dvd_of_dvd_mul_left hd
  have hdiv2 : r ^ 2 ∣ ∏ p ∈ S, p := ((hr.coprime_iff_not_dvd.mpr hrc).pow_left 2).dvd_of_dvd_mul_left hdiv1
  have hS0 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hpS => (hp p hpS).ne_zero
  have hval : 2 ≤ (∏ p ∈ S, p).factorization r :=
    (hr.pow_dvd_iff_le_factorization hS0).mp hdiv2
  have hprod : (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod (fun p hpS => (hp p hpS).ne_zero), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl fun p hpS => by rw [(hp p hpS).factorization, Finsupp.single_apply]]
    exact Finset.sum_ite_eq' S r _
  rw [hprod] at hval
  split_ifs at hval <;> omega

private lemma isolated_three_of_dvd_u {a c : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hc3 : ¬ 3 ∣ c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (E : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q)
    (h3u : 3 ∣ ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) :
    3 ∈ S ∧ (∀ q ∈ S, ¬ 3 ∣ q + 1) ∧
    ∃ L : Finset ℕ, L ⊆ S.erase 3 ∧
      (∀ q ∈ L, ∀ r ∈ S, ¬ r ∣ q + 1) ∧
      (∏ p ∈ S, (1 + 1 / (p : ℚ))) ≤
        (4 / 3 : ℚ) * (∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ∧
      (∀ q ∈ L, ∃ e d : ℕ, 1 ≤ e ∧ 0 < d ∧ d ∣ c ∧ q + 1 = 2 ^ e * d) := by
  classical
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  have ht : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _
  have hpr (q : ℕ) (hq : q ∈ S) := (hp q hq).1
  have hn2 (q : ℕ) (hq : q ∈ S) : q ≠ 2 := by
    rintro rfl
    exact (hp 2 hq).2 ht
  have hout (q : ℕ) (hq : q ∈ S) : ¬ q ∣ 2 * b := by
    intro hh
    rcases (hpr q hq).dvd_mul.mp hh with h | h
    · exact hn2 q hq ((Nat.prime_dvd_prime_iff_eq (hpr q hq) Nat.prime_two).mp h)
    · exact (hp q hq).2 h
  have h3out : ¬ 3 ∣ 2 * b := by
    intro hh
    rcases Nat.prime_three.dvd_mul.mp hh with h | h
    · exact (by decide : ¬ (3 : ℕ) ∣ 2) h
    · rcases Nat.prime_three.dvd_mul.mp h with h | h
      · exact (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
      · exact hc3 h
  have E' : u * (∏ q ∈ S, (q + 1)) = 2 * b * ∏ q ∈ S, q := by
    have he : u * (∏ q ∈ S, (1 + q)) = 2 * b * ∏ q ∈ S, q := E
    rwa [Finset.prod_congr rfl fun q _ => Nat.add_comm 1 q] at he
  have h3S : 3 ∈ S := by
    have hh : 3 ∣ u * ∏ q ∈ S, (q + 1) := h3u.mul_right _
    rw [E'] at hh
    have hd := (Nat.prime_three.dvd_mul.mp hh).resolve_left h3out
    obtain ⟨p, hpS, hdp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq Nat.prime_three (hpr p hpS)).mp hdp]
  have hnone (q : ℕ) (hq : q ∈ S) : ¬ 3 ∣ q + 1 := by
    intro hd
    have hsq : 3 ^ 2 ∣ u * ∏ p ∈ S, (1 + p) := by
      rw [sq]
      exact mul_dvd_mul h3u (by simpa only [Nat.add_comm 1] using
        (hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hq)))
    exact prime_sq_not_dvd_balance_prod Nat.prime_three (by decide) hc3 hpr E hsq
  have uniq : ∀ r ∈ S, ∀ p ∈ S, ∀ q ∈ S, r ∣ p + 1 → r ∣ q + 1 → p = q := by
    intro r hr p hq q ht' hd hd'
    by_contra hne
    have hsub : ({p, q} : Finset ℕ) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hq
      · rw [Finset.mem_singleton.mp hx]; exact ht'
    have hdiv := Finset.prod_dvd_prod_of_subset ({p, q} : Finset ℕ) S (fun x => 1 + x) hsub
    rw [Finset.prod_pair hne] at hdiv
    have hmul : r ^ 2 ∣ (1 + p) * (1 + q) := by
      rw [sq]
      exact mul_dvd_mul (by simpa only [Nat.add_comm 1] using hd)
        (by simpa only [Nat.add_comm 1] using hd')
    have hrc : ¬ r ∣ c := fun h => (hp r hr).2 (dvd_mul_of_dvd_right h _)
    exact prime_sq_not_dvd_balance_prod (hpr r hr) (hn2 r hr) hrc hpr E
      ((hmul.trans hdiv).mul_left u)
  let R := S.erase 3
  have hRS : R ⊆ S := Finset.erase_subset _ _
  let B := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  let g := fun (q : ℕ) => if h : ∃ r ∈ R, r ∣ q + 1 then Classical.choose h else 0
  have spec {q : ℕ} (h : ∃ r ∈ R, r ∣ q + 1) : g q ∈ R ∧ g q ∣ q + 1 := by
    simpa only [g, dif_pos h] using Classical.choose_spec h
  have edge {q : ℕ} (hg : g q ∈ R) : g q ∣ q + 1 := by
    by_cases h : ∃ r ∈ R, r ∣ q + 1
    · exact (spec h).2
    · have hz : 0 ∈ R := by simpa only [g, dif_neg h] using hg
      exact (Nat.not_prime_zero (hpr 0 (hRS hz))).elim
  have grow {p : ℕ} (h : p ∈ R) (hg : g p ∈ R) : 2 * g p ≤ p + 1 :=
    two_mul_le (hpr _ (hRS hg)) (hn2 _ (hRS hg)) (hpr _ (hRS h)) (hn2 _ (hRS h)) (edge hg)
  let L := R.filter (fun q => g q ∉ R)
  have hL : L ⊆ R := Finset.filter_subset _ _
  have hb : (∏ p ∈ R, (1 + 1 / (p : ℚ))) ≤ ∏ q ∈ L, B q := by
    apply path_bound g B R.card R rfl
    · exact fun p h => (hpr p (hRS h)).pos
    · intro p h hg
      have := grow h hg
      have := (hpr _ (hRS hg)).two_le
      omega
    · intro p h r hr hg he
      exact uniq _ (hRS hg) p (hRS h) r (hRS hr) (edge hg)
        (by rw [he]; exact edge (he ▸ hg))
    · exact fun p h => one_add_le_b (hpr p (hRS h)).two_le
    · exact fun p h hg => b_step (hpr _ (hRS hg)).two_le (grow h hg)
  have terminal : ∀ q ∈ L, ∀ r ∈ S, ¬ r ∣ q + 1 := by
    intro q hq r hr hd
    by_cases he : r = 3
    · subst r; exact hnone q (hRS (hL hq)) hd
    · exact (Finset.mem_filter.mp hq).2 ((spec ⟨r, Finset.mem_erase.mpr ⟨he, hr⟩, hd⟩).1)
  have hbound : (∏ p ∈ S, (1 + 1 / (p : ℚ))) ≤ (4 / 3 : ℚ) * ∏ q ∈ L, B q := by
    rw [← Finset.mul_prod_erase S (fun p : ℕ => 1 + 1 / (p : ℚ)) h3S]
    change (1 + 1 / 3 : ℚ) * _ ≤ (4 / 3 : ℚ) * _
    rw [show (1 + 1 / 3 : ℚ) = 4 / 3 by norm_num]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  have hLS : L ⊆ S := fun q hq => hRS (hL hq)
  let d := fun q : ℕ => ordCompl[2] (q + 1)
  have hall : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q := by
    have hd := Finset.prod_dvd_prod_of_dvd (s := S) d (fun q => 1 + q)
      (fun q _ => by rw [Nat.add_comm 1 q]; exact Nat.ordCompl_dvd (q + 1) 2)
    have hm := hd.trans (dvd_mul_left (∏ q ∈ S, (1 + q)) u)
    rw [E, show 2 * (2 ^ a * c) * ∏ q ∈ S, q = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) by
      rw [pow_succ]; ac_rfl] at hm
    have hcop : (∏ q ∈ S, d q).Coprime 2 :=
      Nat.coprime_prod_left_iff.mpr fun q _ =>
        (Nat.prime_two.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_ordCompl Nat.prime_two (by omega : q + 1 ≠ 0))).symm
    exact (hcop.pow_right (a + 1)).dvd_of_dvd_mul_left hm
  have hdiv := (Finset.prod_dvd_prod_of_subset L S d hLS).trans hall
  have hcop : (∏ q ∈ L, d q).Coprime (∏ r ∈ S, r) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    refine ((hpr r hr).coprime_iff_not_dvd.mpr ?_).symm
    intro hdr
    exact terminal q hq r hr (hdr.trans (Nat.ordCompl_dvd (q + 1) 2))
  have hdc := hcop.dvd_of_dvd_mul_right hdiv
  refine ⟨h3S, hnone, L, hL, terminal, hbound, ?_⟩
  intro q hq
  let e := (q + 1).factorization 2
  have hodd := ((hpr q (hLS hq)).eq_two_or_odd).resolve_left (hn2 q (hLS hq))
  have htq : 2 ∣ q + 1 := by omega
  exact ⟨e, d q, (Nat.prime_two.dvd_iff_one_le_factorization (by omega : q + 1 ≠ 0)).mp htq,
    Nat.ordCompl_pos 2 (by omega : q + 1 ≠ 0),
    (Finset.dvd_prod_of_mem d hq).trans hdc, (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩

/-- For any odd powerful core with nontrivial divisor reciprocal sum `≤ 1 / 100`,
no odd exponent `a ≥ 5` can satisfy the `R2.H2` balance equation. -/
theorem sparse_odd_a_impossible {a c : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (haodd : Odd a) (hc : Odd c)
    (powerful : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hmass : (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) ≤ 1 / 100)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (E : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q) : False := by
  classical
  have ha0 : 0 < a := by omega
  have hc3 : ¬ 3 ∣ c := no_small_divisor hc.pos.ne' hmass (by norm_num) (by norm_num)
  have hc11 : ¬ 11 ∣ c := no_small_divisor hc.pos.ne' hmass (by norm_num) (by norm_num)
  have h3seed : 3 ∣ 2 ^ a + 1 := by
    simpa only [one_pow] using (Odd.nat_add_dvd_pow_add_pow 2 1 (n := a) haodd)
  have hseed := seed_dvd_u ha0 hc
  have h3u : 3 ∣ ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) :=
    h3seed.trans hseed
  have hprime (q : ℕ) (hq : q ∈ S) := (hp q hq).1
  obtain ⟨_, hnone, L, hL, _, hpath, hshape⟩ :=
    isolated_three_of_dvd_u ha0 hc hc3 hp E h3u
  have ha5 : a ≠ 5 := by
    rintro rfl
    have h11seed : 11 ∣ 2 ^ 5 + 1 := by decide
    have h11S := (seed_prime_cases ha0 hprime hseed E (by decide : Nat.Prime 11) h11seed).resolve_left hc11
    exact hnone 11 h11S (by decide)
  have h7 : 7 ≤ a := by
    obtain ⟨m, hm⟩ := haodd
    omega
  let pure := fun q : ℕ => ∃ k : ℕ, q + 1 = 2 ^ k
  let M := L.filter pure
  let C := L.filter (fun q => ¬ pure q)
  let B := fun q : ℕ => ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hLS {q : ℕ} (hq : q ∈ L) : q ∈ S := Finset.mem_of_mem_erase (hL hq)
  have hC {q : ℕ} (hq : q ∈ C) : q ∈ L := (Finset.mem_filter.mp hq).1
  have hpure : (∏ q ∈ M, B q) ≤ 8388608 / 5803245 := by
    apply pure_leaf_product_exact
    · exact fun _ h => hprime _ (hLS (Finset.mem_filter.mp h).1)
    · exact fun _ h => Finset.ne_of_mem_erase (hL (Finset.mem_filter.mp h).1)
    · exact fun _ h => (Finset.mem_filter.mp h).2
  let D := ∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)
  have hD : D ≤ 1 / 100 := hmass
  have hpos : 0 < 1 - 2 * D := by linarith
  have mixed_shape : ∀ q ∈ C, ∃ e d : ℕ, 1 ≤ e ∧ 1 < d ∧ d ∣ c ∧ q + 1 = 2 ^ e * d := by
    intro q hq
    obtain ⟨e, d, he, hd, hdc, hqeq⟩ := hshape q (hC hq)
    refine ⟨e, d, he, ?_, hdc, hqeq⟩
    by_contra! h
    have hone : d = 1 := by omega
    exact (Finset.mem_filter.mp hq).2 ⟨e, by simpa only [hone, mul_one] using hqeq⟩
  have hmixed : (∏ q ∈ C, B q) ≤ 50 / 49 := by
    apply le_trans (mixed_leaf_product hc.pos.ne' C
      (fun q hq => (hprime q (hLS (hC hq))).one_lt) mixed_shape
      (by change 2 * D < 1; linarith))
    change 1 / (1 - 2 * D) ≤ 50 / 49
    apply (div_le_iff₀ hpos).mpr
    linarith
  have hC0 : 0 ≤ ∏ q ∈ C, B q := Finset.prod_nonneg fun q hq => by
    have hq1 : (1 : ℚ) < q := by exact_mod_cast (hprime q (hLS (hC hq))).one_lt
    exact div_nonneg (by positivity) (sub_nonneg.mpr hq1.le)
  have hsplit : (∏ q ∈ M, B q) * (∏ q ∈ C, B q) = ∏ q ∈ L, B q :=
    Finset.prod_filter_mul_prod_filter_not L pure B
  have hLbound : (∏ q ∈ L, B q) ≤ (8388608 / 5803245) * (50 / 49) := by
    rw [← hsplit]
    exact mul_le_mul hpure hmixed hC0 (by norm_num)
  have hSbound := hpath.trans (mul_le_mul_of_nonneg_left hLbound (by norm_num : (0 : ℚ) ≤ 4 / 3))
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hU : (U : ℚ) / c ≤ 200 / 199 := core_mass_bound hc.pos.ne' powerful hmass
  have hb : ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p := by
    simpa only [FixedCoreIsolatedThree.sigma_power_two_times ha0 hc hc.pos.ne'] using E
  have hratio := balance_ratio hc.pos.ne' (fun q h => (hprime q h).pos) hb
  have hpow : (128 : ℚ) ≤ 2 ^ a :=
    (by norm_num : (128 : ℚ) ≤ 2 ^ 7).trans (pow_le_pow_right₀ (by norm_num) h7)
  have hseedq : 1 + 1 / (2 : ℚ) ^ a ≤ 129 / 128 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 128) hpow
    linarith
  have hU0 : 0 ≤ (U : ℚ) / c := by positivity
  have hS0 : 0 ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun _ _ => by positivity
  have bound := mul_le_mul (mul_le_mul hseedq hU hU0 (by norm_num)) hSbound hS0
    (by norm_num : (0 : ℚ) ≤ (129 / 128) * (200 / 199))
  rw [hratio] at bound
  norm_num at bound

/-- For any odd core with `D ≤ 1 / 100`, `a ≡ 4 (mod 8)` fails via `17 ∣ 2 ^ a + 1`
forcing `17 ∈ S` and `9 ∣ 17 + 1` while `¬ 3 ∣ c`. -/
theorem sparse_four_not_eight_impossible {a c : ℕ} {S : Finset ℕ}
    (ha4 : 4 ∣ a) (ha8 : ¬ 8 ∣ a) (hc : Odd c)
    (hmass : (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) ≤ 1 / 100)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (E : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q) : False := by
  have ha0 : 0 < a := by
    rcases ha4 with ⟨m, rfl⟩
    by_contra h
    have hm0 : m = 0 := by omega
    subst hm0
    exact ha8 (by decide)
  have hc3 : ¬ 3 ∣ c := no_small_divisor hc.pos.ne' hmass (by norm_num) (by norm_num)
  have hc17 : ¬ 17 ∣ c := no_small_divisor hc.pos.ne' hmass (by norm_num) (by norm_num)
  obtain ⟨m, hm_eq⟩ := ha4
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra h
    have h2m : 2 ∣ m := by omega
    rcases h2m with ⟨t, rfl⟩
    exact ha8 ⟨t, by rw [hm_eq]; ring⟩
  have h17seed : 17 ∣ 2 ^ a + 1 := by
    have h16 : (2 ^ 4 : ℕ) = 16 := by norm_num
    rw [hm_eq, pow_mul, h16]
    simpa only [one_pow] using (Odd.nat_add_dvd_pow_add_pow 16 1 (n := m) hm_odd)
  have hseed := seed_dvd_u ha0 hc
  have h17S := (seed_prime_cases ha0 (fun p h => (hp p h).1) hseed E
    (by decide : Nat.Prime 17) h17seed).resolve_left hc17
  have h9S : 3 ^ 2 ∣ ∏ p ∈ S, (1 + p) :=
    (by decide : 3 ^ 2 ∣ 1 + 17).trans (Finset.dvd_prod_of_mem (fun p => 1 + p) h17S)
  exact prime_sq_not_dvd_balance_prod Nat.prime_three (by decide) hc3
    (fun p h => (hp p h).1) E (h9S.mul_left _)

/-- For any odd core with `D ≤ 1 / 100`, `a ≡ 10 (mod 20)` fails via `25 ∣ 2 ^ a + 1`
while `¬ 5 ∣ c`. -/
theorem sparse_two_mod_four_five_dvd_impossible {a c : ℕ} {S : Finset ℕ}
    (ha2 : 2 ∣ a) (ha4 : ¬ 4 ∣ a) (ha5 : 5 ∣ a) (hc : Odd c)
    (hmass : (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) ≤ 1 / 100)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (E : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q) : False := by
  have ha0 : 0 < a := by
    by_contra h
    have ha0' : a = 0 := by omega
    subst ha0'
    exact ha4 (by decide)
  have hc5 : ¬ 5 ∣ c := no_small_divisor hc.pos.ne' hmass (by norm_num) (by norm_num)
  have h10 : 10 ∣ a := (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd ha2 ha5
  obtain ⟨m, hm_eq⟩ := h10
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra h
    have h2m : 2 ∣ m := by omega
    rcases h2m with ⟨t, rfl⟩
    exact ha4 ⟨5 * t, by rw [hm_eq]; ring⟩
  have h25seed : 5 ^ 2 ∣ 2 ^ a + 1 := by
    have h1024 : (2 ^ 10 : ℕ) = 1024 := by norm_num
    rw [hm_eq, pow_mul, h1024]
    have hd : 1025 ∣ 1024 ^ m + 1 := by
      simpa only [one_pow] using (Odd.nat_add_dvd_pow_add_pow 1024 1 (n := m) hm_odd)
    exact (by decide : 5 ^ 2 ∣ 1025).trans hd
  have h25u : 5 ^ 2 ∣ ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) :=
    h25seed.trans (seed_dvd_u ha0 hc)
  exact prime_sq_not_dvd_balance_prod (by decide : Nat.Prime 5) (by decide) hc5
    (fun p h => (hp p h).1) E (h25u.mul_right _)

/-- Sparse cores (`D ≤ 1 / 100`) where `3 ∤ σ*(c)`: only `8 ∣ a` or
`a ≡ 2 (mod 4)` with `5 ∤ a` can survive. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) ≤ 1 / 100 →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ (8 ∣ a ∨ (2 ∣ a ∧ ¬ 4 ∣ a ∧ ¬ 5 ∣ a)) ∧
               ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Dense cores (`1 / 100 < D`) where `3 ∤ σ*(c)`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6.H2 := by
  intro hsparse hdense c hc powerful h3
  by_cases hmass : (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) ≤ 1 / 100
  · refine (hsparse c hc powerful h3 hmass).subset ?_
    rintro a ⟨ha5, S, hScard, hSsub, hSp, hE⟩
    refine ⟨ha5, ?_, S, hScard, hSsub, hSp, hE⟩
    by_cases haodd : Odd a
    · exact (sparse_odd_a_impossible ha5 haodd hc powerful hmass hSp hE).elim
    · have ha2 : 2 ∣ a := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp haodd)
      by_cases ha4 : 4 ∣ a
      · by_cases ha8 : 8 ∣ a
        · exact Or.inl ha8
        · exact (sparse_four_not_eight_impossible ha4 ha8 hc hmass hSp hE).elim
      · by_cases ha5dvd : 5 ∣ a
        · exact (sparse_two_mod_four_five_dvd_impossible ha2 ha4 ha5dvd hc hmass hSp hE).elim
        · exact Or.inr ⟨ha2, ha4, ha5dvd⟩
  · exact hdense c hc powerful h3 (lt_of_not_ge hmass)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1
