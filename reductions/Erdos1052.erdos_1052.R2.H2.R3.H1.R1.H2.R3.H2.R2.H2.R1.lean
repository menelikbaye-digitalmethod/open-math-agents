import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R2
import Mathlib

/-!
# Three-Level Modulo-3 Sieve, Exact Squarefree Factorization, and Four-Way Grandchild Split

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R3.H2.R2.H2` (uniformly bounding the
number of mixed parents `p ∈ S` whose shift `1 + p` has a Mersenne maximum odd prime factor
`m` together with at least one non-Mersenne odd prime factor `r`).

Unconditionally proved in this reduction:
1. **Square-Divisibility Exclusion (`not_mul_self_dvd_rhs`)**: For every `x ∈ S`, `x * x`
   cannot divide `(2 * b) * ∏ t ∈ S, t`. Consequently:
   - Every child `x ∈ S` dividing `1 + q` (`q ∈ S`) satisfies `¬ x ∣ u` (`child_not_dvd_u`),
   - Every `x ∈ S` divides `1 + p` for at most one `p ∈ S` (`unique_parent`), and
   - Whenever `(ordCompl[2] (1 + q)).primeFactors ⊆ S`, `ordCompl[2] (1 + q)` is squarefree
     and `1 + q = 2 ^ (1 + q).factorization 2 * ∏ x ∈ (ordCompl[2] (1 + q)).primeFactors, x`
     (`exact_shift_factorization`).
2. **Three-Level Ancestor-Fiber Purification**: The set `Bad₀ ⊆ S` of primes `q ∈ S` having
   even `2`-adic shift valuation `(1 + q).factorization 2 % 2 = 0`, `3 ∣ 1 + q`, or a core
   odd prime factor `x ∣ c` dividing `1 + q` has cardinality bounded solely in terms of `c`.
   Propagating the one-parent operator twice (`Bad₁`, `Bad₂`) removes at most `3 * |Bad₀|`
   mixed parents and guarantees at all three levels `p → r → g` that every odd prime factor
   lies in `S`, is congruent to `1 (mod 3)`, has odd `2`-adic shift valuation, and does not
   divide `u`. Moreover, the canonical largest non-Mersenne child `r ∈ D p` satisfies
   `13 ≤ r < m` while `31 ≤ m` and `32 ∣ 1 + m`.
3. **Difference-of-Two-Squares Exclusion of `v₂(1 + r) = 3` (`mersenne_eight_shift_composite`)**:
   For any Mersenne prime `g ≥ 7` (`1 + g = 2^(2t + 1)` with `t ≥ 1`),
   `8 * g - 1 = (2^(t + 2) - 3) * (2^(t + 2) + 3)` is composite (`2^(t + 2) - 3 ≥ 5`),
   forcing any unary Mersenne-grandchild shift `1 + r = 2^w * g` with odd `w` to satisfy
   either `w = 1` (`1 + r = 2 * g`) or `5 ≤ w` (`32 ∣ 1 + r`).

This partitions all surviving mixed parents into four necessary, pairwise disjoint regimes
(`H1`..`H4`), verified necessary with the same constant in `converse`:
- `H1`: Cunningham-step Mersenne grandchild `1 + r = 2 * g` (`7 ≤ g`, `8 ∣ 1 + g`).
- `H2`: High-dyadic (`32 ∣ 1 + r`) unary Mersenne grandchild `1 + r = 2 ^ v₂(1 + r) * g`.
- `H3`: Multi-Mersenne grandchild fork (`2 ≤ (D r).card`, all `g ∈ D r` Mersenne `≥ 7`).
- `H4`: Depth-three non-Mersenne grandchild cascade (`∃ g ∈ D r` with `13 ≤ g < r` marked).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R2_H2_R1

open scoped Classical

private theorem not_mul_self_dvd_rhs {b : ℕ} {S : Finset ℕ}
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) (hS3 : ∀ p ∈ S, 3 ≤ p)
    {x : ℕ} (hxS : x ∈ S) : ¬ x * x ∣ (2 * b) * ∏ t ∈ S, t := by
  intro hdiv
  have hxP : x.Prime := (hp x hxS).1
  have hx3 : 3 ≤ x := hS3 x hxS
  have hx2 : ¬ x ∣ 2 := fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hxb : ¬ x ∣ 2 * b := fun hd =>
    (hxP.dvd_mul.mp hd).elim hx2 (hp x hxS).2
  have hcop : Nat.Coprime (x * x) (2 * b) := by
    simpa only [pow_two] using (hxP.coprime_iff_not_dvd.mpr hxb).pow_left 2
  obtain ⟨z, hz⟩ := hcop.dvd_of_dvd_mul_left hdiv
  rw [← Finset.mul_prod_erase S (fun t => t) hxS] at hz
  have hdvd_erase : x ∣ ∏ t ∈ S.erase x, t := by
    refine ⟨z, Nat.eq_of_mul_eq_mul_left hxP.pos ?_⟩
    simpa only [mul_assoc] using hz
  obtain ⟨t, ht, hxt⟩ := (hxP.prime.dvd_finsetProd_iff _).mp hdvd_erase
  have hxeq : x = t :=
    (Nat.prime_dvd_prime_iff_eq hxP (hp t (Finset.mem_of_mem_erase ht)).1).mp hxt
  exact (Finset.mem_erase.mp ht).1 hxeq.symm

private theorem child_not_dvd_u {u b q x : ℕ} {S : Finset ℕ}
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) (hS3 : ∀ p ∈ S, 3 ≤ p)
    (hbal : u * (∏ t ∈ S, (1 + t)) = (2 * b) * (∏ t ∈ S, t))
    (hqS : q ∈ S) (hxS : x ∈ S) (hxd : x ∣ 1 + q) : ¬ x ∣ u := by
  intro hxu
  have hx_prod : x ∣ ∏ t ∈ S, (1 + t) :=
    hxd.trans (Finset.dvd_prod_of_mem (fun t => 1 + t) hqS)
  have hxx : x * x ∣ (2 * b) * (∏ t ∈ S, t) := by
    rw [← hbal]
    exact Nat.mul_dvd_mul hxu hx_prod
  exact not_mul_self_dvd_rhs hp hS3 hxS hxx

private theorem exact_shift_factorization {u b q : ℕ} {S : Finset ℕ}
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) (hS3 : ∀ p ∈ S, 3 ≤ p)
    (hbal : u * (∏ t ∈ S, (1 + t)) = (2 * b) * (∏ t ∈ S, t))
    (hqS : q ∈ S) (hsub : (ordCompl[2] (1 + q)).primeFactors ⊆ S) :
    1 + q = 2 ^ (1 + q).factorization 2 * ∏ x ∈ (ordCompl[2] (1 + q)).primeFactors, x := by
  have hsq : Squarefree (ordCompl[2] (1 + q)) := by
    refine Nat.squarefree_iff_prime_squarefree.mpr fun x hxP hxx => ?_
    have hdnz : ordCompl[2] (1 + q) ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1 + q ≠ 0)).ne'
    have hxd : x ∣ ordCompl[2] (1 + q) := (dvd_mul_right x x).trans hxx
    have hxS : x ∈ S := hsub (Nat.mem_primeFactors.mpr ⟨hxP, hxd, hdnz⟩)
    have hxx_prod : x * x ∣ (2 * b) * (∏ t ∈ S, t) := by
      rw [← hbal]
      exact ((hxx.trans (Nat.ordCompl_dvd (1 + q) 2)).trans
        (Finset.dvd_prod_of_mem (fun t => 1 + t) hqS)).trans (dvd_mul_left _ u)
    exact not_mul_self_dvd_rhs hp hS3 hxS hxx_prod
  rw [Nat.prod_primeFactors_of_squarefree hsq]
  exact (Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2).symm

private theorem residue_two_factor (n : ℕ) (hn : n % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  induction n using induction_on_primes with
  | zero | one => omega
  | prime_mul p a hp ih =>
    by_cases hp2 : p % 3 = 2
    · exact ⟨p, hp, dvd_mul_right p a, hp2⟩
    have hp1 : p % 3 = 1 := by
      by_contra hn1
      have hp0 : p % 3 = 0 := by omega
      rw [Nat.mul_mod, hp0] at hn
      simp at hn
    rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at hn
    obtain ⟨q, hq, hqa, hqr⟩ := ih hn
    exact ⟨q, hq, hqa.trans (dvd_mul_left a p), hqr⟩

private theorem even_shift_witness {p : ℕ} (hp : p % 3 = 1)
    (heven : (1 + p).factorization 2 % 2 = 0) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q % 3 = 2 ∧ q ∣ 1 + p := by
  let k := (1 + p).factorization 2 / 2
  have hk : (1 + p).factorization 2 = 2 * k := by dsimp [k]; omega
  have htwo : (2 ^ (2 * k)) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    simp
  have hfac : 2 ^ ((1 + p).factorization 2) * ordCompl[2] (1 + p) = 1 + p :=
    Nat.ordProj_mul_ordCompl_eq_self _ _
  have hr : (2 ^ (2 * k) * ordCompl[2] (1 + p)) % 3 = 2 := by
    rw [← hk, hfac]
    omega
  rw [Nat.mul_mod, htwo, one_mul, Nat.mod_mod] at hr
  obtain ⟨q, hq, hd, hres⟩ := residue_two_factor _ hr
  have hne : q ≠ 2 := fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0) (h ▸ hd)
  exact ⟨q, hq, hne, hres, hd.trans (Nat.ordCompl_dvd _ _)⟩

private theorem shift_budget {c a : ℕ} {S : Finset ℕ} (hc : 0 < c)
    (hp : ∀ r ∈ S, r.Prime)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    {g : ℕ} (hg : g.Prime) (h2 : g ≠ 2) :
    (S.filter (fun r => g ∣ 1 + r)).card ≤ c.factorization g + (if g ∈ S then 1 else 0) := by
  classical
  have hn : ∀ p : ℕ, 1 + p ≠ 0 := by omega
  have hprod : (∏ p ∈ S, (1 + p)) ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    rw [← hbal]
    exact dvd_mul_left _ _
  have hpos : 0 < ∏ r ∈ S, r := Finset.prod_pos (fun r h => (hp r h).pos)
  have hd := (Nat.factorization_le_iff_dvd
    (Finset.prod_ne_zero_iff.mpr (fun r _ => hn r)) (by positivity)).2 hprod g
  rw [Nat.factorization_prod (fun r _ => hn r), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by positivity) hpos.ne', Finsupp.add_apply,
    Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h2,
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.support_val hp] at hd
  simp only [zero_add] at hd
  refine (show (S.filter (fun r => g ∣ 1 + r)).card ≤ ∑ r ∈ S, (1 + r).factorization g from ?_).trans hd
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro r _
  split_ifs with h
  · exact hg.factorization_pos_of_dvd (hn r) h
  · exact Nat.zero_le _

private theorem shift_prime_support {c a r g : ℕ} {S : Finset ℕ}
    (hp : ∀ q ∈ S, q.Prime)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hr : r ∈ S) (hg : g.Prime) (h2 : g ≠ 2) (hd : g ∣ 1 + r) : g ∣ c ∨ g ∈ S := by
  have h := hd.trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p) hr)
  have h' := dvd_mul_of_dvd_right h (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p))
  rw [hbal] at h'
  have ng : ¬ g ∣ 2 := fun d => h2 ((Nat.prime_dvd_prime_iff_eq hg Nat.prime_two).mp d)
  rcases hg.dvd_mul.mp h' with hleft | hright
  · exact Or.inl ((hg.dvd_mul.mp ((hg.dvd_mul.mp hleft).resolve_left ng)).resolve_left
      (fun h => ng (hg.dvd_of_dvd_pow h)))
  · obtain ⟨x, hx, hgx⟩ := (hg.prime.dvd_finsetProd_iff _).mp hright
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq hg (hp x hx)).mp hgx).symm ▸ hx)

private theorem even_parent_budget {a c : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (S.filter (fun p => (1 + p).factorization 2 % 2 = 0)).card ≤
      4 + (∑ q ∈ c.primeFactors, (c.factorization q + 1)) + 2 * (c.factorization 3 + 1) := by
  classical
  let C := c.primeFactors.erase 2
  let B := S.filter (fun p => 3 ∣ 1 + p)
  let fiber := fun q : ℕ => if q = 2 then (∅ : Finset ℕ) else S.filter (fun p => q ∣ 1 + p)
  have hpS : ∀ p ∈ S, p.Prime := fun p h => (hp p h).1
  have budget {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) :=
    shift_budget hc.pos hpS hbal hq h2
  have bsize : B.card ≤ c.factorization 3 + 1 := by
    have h := budget Nat.prime_three (by decide : 3 ≠ 2)
    change B.card ≤ _ at h
    split_ifs at h <;> omega
  have csize : (C.biUnion fiber).card ≤ ∑ q ∈ c.primeFactors, (c.factorization q + 1) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.erase_subset 2 c.primeFactors)))
    intro q hq
    obtain ⟨h2, hq'⟩ := Finset.mem_erase.mp hq
    have h := budget (Nat.prime_of_mem_primeFactors hq') h2
    simp only [fiber, if_neg h2]
    split_ifs at h <;> omega
  have bsupply : (B.biUnion fiber).card ≤ B.card := by
    calc
      _ ≤ ∑ q ∈ B, (fiber q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ B, 1 := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hqS, _⟩ := Finset.mem_filter.mp hq
        by_cases hq2 : q = 2
        · simp [fiber, hq2]
        simp only [fiber, if_neg hq2]
        have h := budget (hp q hqS).1 hq2
        have hqc : ¬ q ∣ c := fun d => (hp q hqS).2 (dvd_mul_of_dvd_right d _)
        rw [Nat.factorization_eq_zero_of_not_dvd hqc, if_pos hqS] at h
        exact h
      _ = B.card := by simp
  have cover : S.filter (fun p => (1 + p).factorization 2 % 2 = 0) ⊆
      Finset.range 4 ∪ C.biUnion fiber ∪ B.biUnion fiber ∪ B := by
    intro p hm
    obtain ⟨hp', he⟩ := Finset.mem_filter.mp hm
    by_cases ps : p < 4
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_range.mpr ps)))
    by_cases hb : 3 ∣ 1 + p
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp', hb⟩)
    have hnot3 : ¬ 3 ∣ p := fun hd => by
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p hp').1).mp hd
      omega
    have hmod : p % 3 = 1 := by omega
    obtain ⟨q, hqp, hq2, hq3, hd⟩ := even_shift_witness hmod he
    have hf : p ∈ fiber q := by
      simpa only [fiber, if_neg hq2] using
        (Finset.mem_filter.mpr ⟨hp', hd⟩ : p ∈ S.filter (fun j => q ∣ 1 + j))
    rcases shift_prime_support hpS hbal hp' hqp hq2 hd with hqc | hqS
    · have hqC : q ∈ C :=
        Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, hqc, hc.pos.ne'⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqC, hf⟩)))
    · have hqB : q ∈ B := Finset.mem_filter.mpr ⟨hqS, by omega⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨q, hqB, hf⟩))
  have h0 := Finset.card_le_card cover
  have h1 := Finset.card_union_le (Finset.range 4) (C.biUnion fiber)
  have h2 := Finset.card_union_le (Finset.range 4 ∪ C.biUnion fiber) (B.biUnion fiber)
  have h3 := Finset.card_union_le (Finset.range 4 ∪ C.biUnion fiber ∪ B.biUnion fiber) B
  rw [Finset.card_range] at h1
  omega

private theorem core_child_budget {a c : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (S.filter (fun p => ∃ x ∈ (ordCompl[2] (1 + p)).primeFactors, x ∣ c)).card ≤
      ∑ x ∈ c.primeFactors, c.factorization x := by
  let fiber := fun x : ℕ => if x.Prime ∧ x ≠ 2 then S.filter (fun p => x ∣ 1 + p) else ∅
  have hsub : S.filter (fun p => ∃ x ∈ (ordCompl[2] (1 + p)).primeFactors, x ∣ c) ⊆
      c.primeFactors.biUnion fiber := by
    intro p hm
    simp only [Finset.mem_filter] at hm
    obtain ⟨hpS, x, hxD, hxc⟩ := hm
    have hxP : x.Prime := Nat.prime_of_mem_primeFactors hxD
    have hxd_odd : x ∣ ordCompl[2] (1 + p) := Nat.dvd_of_mem_primeFactors hxD
    have hx2 : x ≠ 2 := fun h =>
      Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0) (h ▸ hxd_odd)
    have hxC : x ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hxP, hxc, hc.pos.ne'⟩
    refine Finset.mem_biUnion.mpr ⟨x, hxC, ?_⟩
    dsimp only [fiber]
    rw [if_pos ⟨hxP, hx2⟩]
    exact Finset.mem_filter.mpr ⟨hpS, hxd_odd.trans (Nat.ordCompl_dvd (1 + p) 2)⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_))
  intro x hxC
  have hxP : x.Prime := Nat.prime_of_mem_primeFactors hxC
  have hxc : x ∣ c := Nat.dvd_of_mem_primeFactors hxC
  have hx2 : x ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hc
    omega
  dsimp only [fiber]
  rw [if_pos ⟨hxP, hx2⟩]
  have h := shift_budget hc.pos (fun p hp' => (hp p hp').1) hbal hxP hx2
  have hxnS : x ∉ S := fun hxS => (hp x hxS).2 (dvd_mul_of_dvd_right hxc _)
  simpa only [if_neg hxnS, add_zero] using h

private theorem unique_parent {a c r : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hI : S ⊆ Finset.Icc 3 (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hr : r ∈ S) : (S.filter (fun p => r ∣ 1 + p)).card ≤ 1 := by
  have hrc : ¬ r ∣ c := fun h => (hp r hr).2 (dvd_mul_of_dvd_right h _)
  have hr2 : r ≠ 2 := by have := (Finset.mem_Icc.mp (hI hr)).1; omega
  have h := shift_budget hc.pos (fun p h => (hp p h).1) hbal (hp r hr).1 hr2
  simpa [Nat.factorization_eq_zero_of_not_dvd hrc, hr] using h

private theorem parents_card_le {a c : ℕ} {S A : Finset ℕ} (hc : Odd c)
    (hI : S ⊆ Finset.Icc 3 (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hAS : A ⊆ S) :
    (A.biUnion (fun q => S.filter (fun p => q ∣ 1 + p))).card ≤ A.card := by
  calc
    (A.biUnion (fun q => S.filter (fun p => q ∣ 1 + p))).card
        ≤ ∑ q ∈ A, (S.filter (fun p => q ∣ 1 + p)).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ A, 1 := by
        apply Finset.sum_le_sum
        intro q hqA
        exact unique_parent hc hI hp hbal (hAS hqA)
    _ = A.card := by simp

private theorem ordCompl_two_pow_eq_one (k : ℕ) : ordCompl[2] (2 ^ k) = 1 := by
  by_contra hne
  have hnz : (2 : ℕ) ^ k ≠ 0 := pow_ne_zero k (by decide)
  obtain ⟨q, hqP, hqd⟩ := Nat.exists_prime_and_dvd hne
  have hq2pow : q ∣ 2 ^ k := hqd.trans (Nat.ordCompl_dvd (2 ^ k) 2)
  have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqP Nat.prime_two).mp (hqP.dvd_of_dvd_pow hq2pow)
  exact Nat.not_dvd_ordCompl Nat.prime_two hnz (hq2 ▸ hqd)

private theorem prime_mod_three_one_ge_seven {q : ℕ} (hqP : q.Prime) (hqmod : q % 3 = 1) :
    7 ≤ q := by
  have hq2 := hqP.two_le
  by_contra! hlt
  have hcases : q = 4 := by omega
  subst q
  have h24 : 2 = 4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqP).mp ⟨2, rfl⟩
  omega

private theorem marked_mod_three_one_ge_thirteen {r : ℕ} (hrP : r.Prime) (hrmod : r % 3 = 1)
    (hrmark : ordCompl[2] (1 + r) ≠ 1) : 13 ≤ r := by
  have hr2 := hrP.two_le
  by_contra! hlt
  have hcases : r = 4 ∨ r = 7 ∨ r = 10 := by omega
  rcases hcases with rfl | rfl | rfl
  · have h24 : 2 = 4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hrP).mp ⟨2, rfl⟩
    omega
  · have h8 : 1 + 7 = 2 ^ 3 := by decide
    rw [h8] at hrmark
    exact hrmark (ordCompl_two_pow_eq_one 3)
  · have h210 : 2 = 10 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hrP).mp ⟨5, rfl⟩
    omega

private theorem mersenne_ge_seven_eight_dvd {g : ℕ} (hg7 : 7 ≤ g) (hgm : ordCompl[2] (1 + g) = 1) :
    8 ∣ 1 + g := by
  let k := (1 + g).factorization 2
  have hpow : 2 ^ k = 1 + g := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + g) 2
    rw [hgm, mul_one] at h
    exact h
  have hk3 : 3 ≤ k := by
    by_contra! hlt
    interval_cases k <;> norm_num at hpow <;> omega
  refine ⟨2 ^ (k - 3), ?_⟩
  rw [← hpow, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
  congr 1
  omega

private theorem mersenne_gt_thirteen_thirtytwo {m : ℕ} (hmP : m.Prime) (hm13 : 13 < m)
    (hmm : ordCompl[2] (1 + m) = 1) : 31 ≤ m ∧ 32 ∣ 1 + m := by
  let k := (1 + m).factorization 2
  have hpow : 2 ^ k = 1 + m := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + m) 2
    rw [hmm, mul_one] at h
    exact h
  have hk5 : 5 ≤ k := by
    by_contra! hlt
    interval_cases k
    · norm_num at hpow; omega
    · norm_num at hpow; omega
    · norm_num at hpow; omega
    · norm_num at hpow; omega
    · norm_num at hpow
      have hm15 : m = 15 := by omega
      have h3m : 3 ∣ m := by rw [hm15]; decide
      have hm3 : 3 = m := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hmP).mp h3m
      omega
  have h32_le : 32 ≤ 2 ^ k := by
    calc
      32 = 2 ^ 5 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk5
  refine ⟨by omega, 2 ^ (k - 5), ?_⟩
  rw [← hpow, show (32 : ℕ) = 2 ^ 5 by decide, ← pow_add]
  congr 1
  omega

/-- For any Mersenne prime `g ≥ 7`, `8 * g - 1` factors as `(2^(t+2) - 3) * (2^(t+2) + 3)` and
cannot be prime; thus `v₂(1 + r) = 3` is impossible when `1 + r = 2^w * g`. -/
theorem mersenne_eight_shift_composite {g r : ℕ} (hgP : g.Prime) (hg7 : 7 ≤ g)
    (hgm : ordCompl[2] (1 + g) = 1) (hrP : r.Prime) : 1 + r ≠ 8 * g := by
  intro heq
  let k := (1 + g).factorization 2
  have hpow : 2 ^ k = 1 + g := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + g) 2
    rw [hgm, mul_one] at h
    exact h
  have hkodd : k % 2 = 1 := by
    by_contra hke
    have hk2 : k = 2 * (k / 2) := by omega
    have hbase : (2 : ℕ) ^ 2 ≡ 1 [MOD 3] := by decide
    have hmod3 : 2 ^ k % 3 = 1 := by
      rw [hk2, pow_mul]
      have hp1 : (2 ^ 2) ^ (k / 2) % 3 = 1 ^ (k / 2) % 3 := hbase.pow (k / 2)
      rw [one_pow] at hp1
      exact hp1.trans (by decide)
    rw [hpow] at hmod3
    have hg3 : 3 ∣ g := by omega
    have hg_eq : 3 = g := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hgP).mp hg3
    omega
  have hk3 : 3 ≤ k := by
    by_contra! hlt
    interval_cases k <;> norm_num at hpow <;> omega
  let t := k / 2
  have hk_eq : k = 2 * t + 1 := by dsimp [t]; omega
  have ht1 : 1 ≤ t := by dsimp [t]; omega
  let x := 2 ^ (t + 2)
  have hx8 : 8 ≤ x := by
    calc
      8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  let A := x - 3
  have hxA : x = A + 3 := by dsimp [A]; omega
  have hA5 : 5 ≤ A := by dsimp [A]; omega
  have hsq : x * x = 8 * 2 ^ k := by
    dsimp [x]
    rw [hk_eq, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, ← pow_add]
    congr 1
    omega
  have hr_prod : r = A * (A + 6) := by
    have hcalc : (A + 3) * (A + 3) = A * (A + 6) + 9 := by ring
    rw [← hxA, hsq, hpow] at hcalc
    omega
  rcases hrP.eq_one_or_self_of_dvd A ⟨A + 6, hr_prod⟩ with hA1 | hAr
  · omega
  · nlinarith

private theorem child_lt_parent {q x : ℕ} (hxP : x.Prime) (hx3 : 3 ≤ x)
    (hqP : q.Prime) (hq3 : 3 ≤ q) (hxd : x ∣ 1 + q) : x < q := by
  have hle : x ≤ 1 + q := Nat.le_of_dvd (by omega : 0 < 1 + q) hxd
  have hxo := hxP.odd_of_ne_two (by omega)
  have hqo := hqP.odd_of_ne_two (by omega)
  by_contra! hge
  have eq : x = q ∨ x = 1 + q := by omega
  rcases eq with rfl | h'
  · exact hxP.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl x)).mpr hxd)
  · obtain ⟨i, hi⟩ := hqo
    obtain ⟨j, hj⟩ := hxo
    omega

private theorem purified_node_props {a c q : ℕ} {S : Finset ℕ}
    (hI : S ⊆ Finset.Icc 3 (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hqS : q ∈ S)
    (hq_odd2 : ¬ (1 + q).factorization 2 % 2 = 0)
    (hq_no3 : ¬ 3 ∣ 1 + q)
    (hq_noc : ¬ ∃ x ∈ (ordCompl[2] (1 + q)).primeFactors, x ∣ c) :
    7 ≤ q ∧ q % 3 = 1 ∧ (1 + q).factorization 2 % 2 = 1 ∧
      (ordCompl[2] (1 + q)).primeFactors ⊆ S ∧
      1 + q = 2 ^ (1 + q).factorization 2 * ∏ x ∈ (ordCompl[2] (1 + q)).primeFactors, x := by
  have hodd2 : (1 + q).factorization 2 % 2 = 1 := by omega
  have hqP : q.Prime := (hp q hqS).1
  have hq_ne3 : q ≠ 3 := by
    rintro rfl
    have hv4 : (1 + 3).factorization 2 = 2 := by
      show (2 ^ 2).factorization 2 = 2
      rw [Nat.prime_two.factorization_pow]
      simp
    omega
  have hnot3q : ¬ 3 ∣ q := fun hd =>
    hq_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqP).mp hd).symm
  have hqmod : q % 3 = 1 := by omega
  have hq7 : 7 ≤ q := prime_mod_three_one_ge_seven hqP hqmod
  have hsub : (ordCompl[2] (1 + q)).primeFactors ⊆ S := by
    intro x hx
    have hxP : x.Prime := Nat.prime_of_mem_primeFactors hx
    have hxd_odd : x ∣ ordCompl[2] (1 + q) := Nat.dvd_of_mem_primeFactors hx
    have hx2 : x ≠ 2 := fun h =>
      Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + q ≠ 0) (h ▸ hxd_odd)
    have hxd : x ∣ 1 + q := hxd_odd.trans (Nat.ordCompl_dvd (1 + q) 2)
    have hxnc : ¬ x ∣ c := fun hxc => hq_noc ⟨x, hx, hxc⟩
    exact (shift_prime_support (fun t ht => (hp t ht).1) hbal hqS hxP hx2 hxd).resolve_left hxnc
  have hfac := exact_shift_factorization hp (fun t ht => (Finset.mem_Icc.mp (hI ht)).1) hbal hqS hsub
  exact ⟨hq7, hqmod, hodd2, hsub, hfac⟩

/-- Purified mixed parents whose canonical largest non-Mersenne child `r` is a Cunningham step
`1 + r = 2 * g` of a Mersenne grandchild `g ≥ 7` in `S`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let D := fun p : ℕ => (ordCompl[2] (1 + p)).primeFactors
      (S.filter (fun p =>
        p % 3 = 1 ∧ (1 + p).factorization 2 % 2 = 1 ∧ D p ⊆ S ∧
        1 + p = 2 ^ (1 + p).factorization 2 * (∏ q ∈ D p, q) ∧
        (∃ m ∈ D p, 31 ≤ m ∧ 32 ∣ 1 + m ∧ ordCompl[2] (1 + m) = 1 ∧ ¬ m ∣ u ∧ ∀ q ∈ D p, q ≤ m) ∧
        ∃ r ∈ D p, 13 ≤ r ∧ r % 3 = 1 ∧ (1 + r).factorization 2 % 2 = 1 ∧
          ordCompl[2] (1 + r) ≠ 1 ∧ ¬ r ∣ u ∧ (∀ s ∈ D p, r < s → ordCompl[2] (1 + s) = 1) ∧
          D r ⊆ S ∧ ∃ g ∈ D r, 7 ≤ g ∧ 8 ∣ 1 + g ∧ ordCompl[2] (1 + g) = 1 ∧ ¬ g ∣ u ∧
            1 + r = 2 * g)).card ≤ K

/-- Purified mixed parents whose canonical largest non-Mersenne child `r` has high dyadic shift
`32 ∣ 1 + r` into a single Mersenne grandchild `g ≥ 7` in `S`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let D := fun p : ℕ => (ordCompl[2] (1 + p)).primeFactors
      (S.filter (fun p =>
        p % 3 = 1 ∧ (1 + p).factorization 2 % 2 = 1 ∧ D p ⊆ S ∧
        1 + p = 2 ^ (1 + p).factorization 2 * (∏ q ∈ D p, q) ∧
        (∃ m ∈ D p, 31 ≤ m ∧ 32 ∣ 1 + m ∧ ordCompl[2] (1 + m) = 1 ∧ ¬ m ∣ u ∧ ∀ q ∈ D p, q ≤ m) ∧
        ∃ r ∈ D p, 13 ≤ r ∧ r % 3 = 1 ∧ (1 + r).factorization 2 % 2 = 1 ∧
          ordCompl[2] (1 + r) ≠ 1 ∧ ¬ r ∣ u ∧ (∀ s ∈ D p, r < s → ordCompl[2] (1 + s) = 1) ∧
          32 ∣ 1 + r ∧ D r ⊆ S ∧ ∃ g ∈ D r, 7 ≤ g ∧ 8 ∣ 1 + g ∧ ordCompl[2] (1 + g) = 1 ∧
            ¬ g ∣ u ∧ 1 + r = 2 ^ (1 + r).factorization 2 * g)).card ≤ K

/-- Purified mixed parents whose canonical largest non-Mersenne child `r` forks into two or more
Mersenne grandchildren `g ≥ 7` in `S`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let D := fun p : ℕ => (ordCompl[2] (1 + p)).primeFactors
      (S.filter (fun p =>
        p % 3 = 1 ∧ (1 + p).factorization 2 % 2 = 1 ∧ D p ⊆ S ∧
        1 + p = 2 ^ (1 + p).factorization 2 * (∏ q ∈ D p, q) ∧
        (∃ m ∈ D p, 31 ≤ m ∧ 32 ∣ 1 + m ∧ ordCompl[2] (1 + m) = 1 ∧ ¬ m ∣ u ∧ ∀ q ∈ D p, q ≤ m) ∧
        ∃ r ∈ D p, 13 ≤ r ∧ r % 3 = 1 ∧ (1 + r).factorization 2 % 2 = 1 ∧
          ordCompl[2] (1 + r) ≠ 1 ∧ ¬ r ∣ u ∧ (∀ s ∈ D p, r < s → ordCompl[2] (1 + s) = 1) ∧
          D r ⊆ S ∧ 1 + r = 2 ^ (1 + r).factorization 2 * (∏ g ∈ D r, g) ∧
          (∃ g₁ ∈ D r, ∃ g₂ ∈ D r, g₁ < g₂) ∧
          ∀ g ∈ D r, 7 ≤ g ∧ 8 ∣ 1 + g ∧ ordCompl[2] (1 + g) = 1 ∧ ¬ g ∣ u)).card ≤ K

/-- Purified mixed parents whose canonical largest non-Mersenne child `r` has at least one
non-Mersenne grandchild `g ∈ D r` (`13 ≤ g < r`), forming a depth-three marked chain in `S`. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let D := fun p : ℕ => (ordCompl[2] (1 + p)).primeFactors
      (S.filter (fun p =>
        p % 3 = 1 ∧ (1 + p).factorization 2 % 2 = 1 ∧ D p ⊆ S ∧
        1 + p = 2 ^ (1 + p).factorization 2 * (∏ q ∈ D p, q) ∧
        (∃ m ∈ D p, 31 ≤ m ∧ 32 ∣ 1 + m ∧ ordCompl[2] (1 + m) = 1 ∧ ¬ m ∣ u ∧ ∀ q ∈ D p, q ≤ m) ∧
        ∃ r ∈ D p, 13 ≤ r ∧ r % 3 = 1 ∧ (1 + r).factorization 2 % 2 = 1 ∧
          ordCompl[2] (1 + r) ≠ 1 ∧ ¬ r ∣ u ∧ (∀ s ∈ D p, r < s → ordCompl[2] (1 + s) = 1) ∧
          D r ⊆ S ∧ 1 + r = 2 ^ (1 + r).factorization 2 * (∏ g ∈ D r, g) ∧
          ∃ g ∈ D r, 13 ≤ g ∧ g < r ∧ g % 3 = 1 ∧ (1 + g).factorization 2 % 2 = 1 ∧
            ordCompl[2] (1 + g) ≠ 1 ∧ ¬ g ∣ u)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R2.H2 := by
  classical
  intro h1 h2 h3 h4 c hc powerful
  obtain ⟨K1, hK1⟩ := h1 c hc powerful
  obtain ⟨K2, hK2⟩ := h2 c hc powerful
  obtain ⟨K3, hK3⟩ := h3 c hc powerful
  obtain ⟨K4, hK4⟩ := h4 c hc powerful
  let Beven := 4 + (∑ q ∈ c.primeFactors, (c.factorization q + 1)) + 2 * (c.factorization 3 + 1)
  let B3 := c.factorization 3 + 1
  let Bcore := ∑ x ∈ c.primeFactors, c.factorization x
  let B0 := Beven + B3 + Bcore
  refine ⟨3 * B0 + K1 + K2 + K3 + K4, ?_⟩
  intro a S
  dsimp only
  intro ha hsize hI hp hbal
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  let D := fun p : ℕ => (ordCompl[2] (1 + p)).primeFactors
  have hS3 : ∀ t ∈ S, 3 ≤ t := fun t ht => (Finset.mem_Icc.mp (hI ht)).1
  let E_even := S.filter (fun q => (1 + q).factorization 2 % 2 = 0)
  let B_three := S.filter (fun q => 3 ∣ 1 + q)
  let C_core := S.filter (fun q => ∃ x ∈ D q, x ∣ c)
  let Bad0 := E_even ∪ B_three ∪ C_core
  let Bad1 := Bad0.biUnion (fun q => S.filter (fun p => q ∣ 1 + p))
  let Bad2 := Bad1.biUnion (fun q => S.filter (fun p => q ∣ 1 + p))
  let Bad := Bad0 ∪ Bad1 ∪ Bad2
  have hBad0_sub : Bad0 ⊆ S :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S))
      (Finset.filter_subset _ S)
  have hBad1_sub : Bad1 ⊆ S := by
    intro p hm
    obtain ⟨_, _, hp'⟩ := Finset.mem_biUnion.mp hm
    exact (Finset.mem_filter.mp hp').1
  have hEven_card : E_even.card ≤ Beven := even_parent_budget hc hp hbal
  have hThree_card : B_three.card ≤ B3 := by
    have h := shift_budget hc.pos (fun p hp' => (hp p hp').1) hbal Nat.prime_three (by decide : 3 ≠ 2)
    change B_three.card ≤ _ at h
    split_ifs at h <;> omega
  have hCore_card : C_core.card ≤ Bcore := by
    have h := core_child_budget hc hp hbal
    have heq : C_core = S.filter (fun p => ∃ x ∈ (ordCompl[2] (1 + p)).primeFactors, x ∣ c) := by
      dsimp only [C_core, D]
      congr
    rw [heq]
    exact h
  have hBad0_card : Bad0.card ≤ B0 := by
    have u1 := Finset.card_union_le E_even B_three
    have u2 := Finset.card_union_le (E_even ∪ B_three) C_core
    dsimp only [Bad0, B0] at *
    omega
  have hBad1_card : Bad1.card ≤ Bad0.card := parents_card_le hc hI hp hbal hBad0_sub
  have hBad2_card : Bad2.card ≤ Bad1.card := parents_card_le hc hI hp hbal hBad1_sub
  have hBad_card : Bad.card ≤ 3 * B0 := by
    have u1 := Finset.card_union_le Bad0 Bad1
    have u2 := Finset.card_union_le (Bad0 ∪ Bad1) Bad2
    dsimp only [Bad] at *
    omega
  have notBad0_props {q : ℕ} (hqS : q ∈ S) (hqn : q ∉ Bad0) :
      7 ≤ q ∧ q % 3 = 1 ∧ (1 + q).factorization 2 % 2 = 1 ∧
        D q ⊆ S ∧ 1 + q = 2 ^ (1 + q).factorization 2 * ∏ x ∈ D q, x := by
    have hne : ¬ (1 + q).factorization 2 % 2 = 0 := fun h =>
      hqn (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqS, h⟩)))
    have hn3 : ¬ 3 ∣ 1 + q := fun h =>
      hqn (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqS, h⟩)))
    have hnc : ¬ ∃ x ∈ D q, x ∣ c := fun h =>
      hqn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqS, h⟩))
    exact purified_node_props hI hp hbal hqS hne hn3 hnc
  let F1 := S.filter (fun p =>
    p % 3 = 1 ∧ (1 + p).factorization 2 % 2 = 1 ∧ D p ⊆ S ∧
    1 + p = 2 ^ (1 + p).factorization 2 * (∏ q ∈ D p, q) ∧
    (∃ m ∈ D p, 31 ≤ m ∧ 32 ∣ 1 + m ∧ ordCompl[2] (1 + m) = 1 ∧ ¬ m ∣ u ∧ ∀ q ∈ D p, q ≤ m) ∧
    ∃ r ∈ D p, 13 ≤ r ∧ r % 3 = 1 ∧ (1 + r).factorization 2 % 2 = 1 ∧
      ordCompl[2] (1 + r) ≠ 1 ∧ ¬ r ∣ u ∧ (∀ s ∈ D p, r < s → ordCompl[2] (1 + s) = 1) ∧
      D r ⊆ S ∧ ∃ g ∈ D r, 7 ≤ g ∧ 8 ∣ 1 + g ∧ ordCompl[2] (1 + g) = 1 ∧ ¬ g ∣ u ∧
        1 + r = 2 * g)
  let F2 := S.filter (fun p =>
    p % 3 = 1 ∧ (1 + p).factorization 2 % 2 = 1 ∧ D p ⊆ S ∧
    1 + p = 2 ^ (1 + p).factorization 2 * (∏ q ∈ D p, q) ∧
    (∃ m ∈ D p, 31 ≤ m ∧ 32 ∣ 1 + m ∧ ordCompl[2] (1 + m) = 1 ∧ ¬ m ∣ u ∧ ∀ q ∈ D p, q ≤ m) ∧
    ∃ r ∈ D p, 13 ≤ r ∧ r % 3 = 1 ∧ (1 + r).factorization 2 % 2 = 1 ∧
      ordCompl[2] (1 + r) ≠ 1 ∧ ¬ r ∣ u ∧ (∀ s ∈ D p, r < s → ordCompl[2] (1 + s) = 1) ∧
      32 ∣ 1 + r ∧ D r ⊆ S ∧ ∃ g ∈ D r, 7 ≤ g ∧ 8 ∣ 1 + g ∧ ordCompl[2] (1 + g) = 1 ∧
        ¬ g ∣ u ∧ 1 + r = 2 ^ (1 + r).factorization 2 * g)
  let F3 := S.filter (fun p =>
    p % 3 = 1 ∧ (1 + p).factorization 2 % 2 = 1 ∧ D p ⊆ S ∧
    1 + p = 2 ^ (1 + p).factorization 2 * (∏ q ∈ D p, q) ∧
    (∃ m ∈ D p, 31 ≤ m ∧ 32 ∣ 1 + m ∧ ordCompl[2] (1 + m) = 1 ∧ ¬ m ∣ u ∧ ∀ q ∈ D p, q ≤ m) ∧
    ∃ r ∈ D p, 13 ≤ r ∧ r % 3 = 1 ∧ (1 + r).factorization 2 % 2 = 1 ∧
      ordCompl[2] (1 + r) ≠ 1 ∧ ¬ r ∣ u ∧ (∀ s ∈ D p, r < s → ordCompl[2] (1 + s) = 1) ∧
      D r ⊆ S ∧ 1 + r = 2 ^ (1 + r).factorization 2 * (∏ g ∈ D r, g) ∧
      (∃ g₁ ∈ D r, ∃ g₂ ∈ D r, g₁ < g₂) ∧
      ∀ g ∈ D r, 7 ≤ g ∧ 8 ∣ 1 + g ∧ ordCompl[2] (1 + g) = 1 ∧ ¬ g ∣ u)
  let F4 := S.filter (fun p =>
    p % 3 = 1 ∧ (1 + p).factorization 2 % 2 = 1 ∧ D p ⊆ S ∧
    1 + p = 2 ^ (1 + p).factorization 2 * (∏ q ∈ D p, q) ∧
    (∃ m ∈ D p, 31 ≤ m ∧ 32 ∣ 1 + m ∧ ordCompl[2] (1 + m) = 1 ∧ ¬ m ∣ u ∧ ∀ q ∈ D p, q ≤ m) ∧
    ∃ r ∈ D p, 13 ≤ r ∧ r % 3 = 1 ∧ (1 + r).factorization 2 % 2 = 1 ∧
      ordCompl[2] (1 + r) ≠ 1 ∧ ¬ r ∣ u ∧ (∀ s ∈ D p, r < s → ordCompl[2] (1 + s) = 1) ∧
      D r ⊆ S ∧ 1 + r = 2 ^ (1 + r).factorization 2 * (∏ g ∈ D r, g) ∧
      ∃ g ∈ D r, 13 ≤ g ∧ g < r ∧ g % 3 = 1 ∧ (1 + g).factorization 2 % 2 = 1 ∧
        ordCompl[2] (1 + g) ≠ 1 ∧ ¬ g ∣ u)
  have hF1 : F1.card ≤ K1 := hK1 a S ha hsize hI hp hbal
  have hF2 : F2.card ≤ K2 := hK2 a S ha hsize hI hp hbal
  have hF3 : F3.card ≤ K3 := hK3 a S ha hsize hI hp hbal
  have hF4 : F4.card ≤ K4 := hK4 a S ha hsize hI hp hbal
  refine (Finset.card_le_card (show _ ⊆ Bad ∪ F1 ∪ F2 ∪ F3 ∪ F4 from ?_)).trans ?_
  · intro p hm_in
    by_cases hpBad : p ∈ Bad
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ hpBad)))
    have hpBad0 : p ∉ Bad0 := fun h =>
      hpBad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hpBad1 : p ∉ Bad1 := fun h =>
      hpBad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hpBad2 : p ∉ Bad2 := fun h =>
      hpBad (Finset.mem_union_right _ h)
    obtain ⟨hpS, ⟨m, hmD, hmm, hmtop⟩, r₀, hr₀D, hr₀mark⟩ := Finset.mem_filter.mp hm_in
    change m ∈ D p at hmD
    change ∀ q ∈ D p, q ≤ m at hmtop
    change r₀ ∈ D p at hr₀D
    obtain ⟨_, hpmod, hpodd2, hDpS, hpfac⟩ := notBad0_props hpS hpBad0
    let Mp := (D p).filter (fun q => ordCompl[2] (1 + q) ≠ 1)
    have hMp_ne : Mp.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨hr₀D, hr₀mark⟩⟩
    let r := Mp.max' hMp_ne
    have hrMp : r ∈ Mp := Mp.max'_mem hMp_ne
    have hrD : r ∈ D p := (Finset.mem_filter.mp hrMp).1
    have hrmark : ordCompl[2] (1 + r) ≠ 1 := (Finset.mem_filter.mp hrMp).2
    have hr_max : ∀ s ∈ D p, r < s → ordCompl[2] (1 + s) = 1 := by
      intro s hsD hrs
      by_contra hsm
      exact hrs.not_ge (Mp.le_max' s (Finset.mem_filter.mpr ⟨hsD, hsm⟩))
    have hrS : r ∈ S := hDpS hrD
    have hrd_p : r ∣ 1 + p := (Nat.dvd_of_mem_primeFactors hrD).trans (Nat.ordCompl_dvd (1 + p) 2)
    have hrnu : ¬ r ∣ u := child_not_dvd_u hp hS3 hbal hpS hrS hrd_p
    have hrBad0 : r ∉ Bad0 := fun h =>
      hpBad1 (Finset.mem_biUnion.mpr ⟨r, h, Finset.mem_filter.mpr ⟨hpS, hrd_p⟩⟩)
    have hrBad1 : r ∉ Bad1 := fun h =>
      hpBad2 (Finset.mem_biUnion.mpr ⟨r, h, Finset.mem_filter.mpr ⟨hpS, hrd_p⟩⟩)
    obtain ⟨_, hrmod, hrodd2, hDrS, hrfac⟩ := notBad0_props hrS hrBad0
    have hr13 : 13 ≤ r := marked_mod_three_one_ge_thirteen (hp r hrS).1 hrmod hrmark
    have hmS : m ∈ S := hDpS hmD
    have hmd_p : m ∣ 1 + p := (Nat.dvd_of_mem_primeFactors hmD).trans (Nat.ordCompl_dvd (1 + p) 2)
    have hmnu : ¬ m ∣ u := child_not_dvd_u hp hS3 hbal hpS hmS hmd_p
    have hrm_lt : r < m := lt_of_le_of_ne (hmtop r hrD) (fun eq => hrmark (eq ▸ hmm))
    obtain ⟨hm31, hm32⟩ := mersenne_gt_thirteen_thirtytwo (hp m hmS).1 (lt_of_le_of_lt hr13 hrm_lt) hmm
    have hm_pack : ∃ m' ∈ D p, 31 ≤ m' ∧ 32 ∣ 1 + m' ∧ ordCompl[2] (1 + m') = 1 ∧
        ¬ m' ∣ u ∧ ∀ q ∈ D p, q ≤ m' := ⟨m, hmD, hm31, hm32, hmm, hmnu, hmtop⟩
    have hDr_ne : (D r).Nonempty := by
      obtain ⟨g₀, hg₀P, hg₀d⟩ := Nat.exists_prime_and_dvd hrmark
      exact ⟨g₀, Nat.mem_primeFactors.mpr ⟨hg₀P, hg₀d, (Nat.ordCompl_pos 2 (by omega : 1 + r ≠ 0)).ne'⟩⟩
    have hg_props {g : ℕ} (hgDr : g ∈ D r) :
        g ∈ S ∧ 7 ≤ g ∧ g < r ∧ g % 3 = 1 ∧ (1 + g).factorization 2 % 2 = 1 ∧ ¬ g ∣ u := by
      have hgS : g ∈ S := hDrS hgDr
      have hgd_r : g ∣ 1 + r := (Nat.dvd_of_mem_primeFactors hgDr).trans (Nat.ordCompl_dvd (1 + r) 2)
      have hgnu : ¬ g ∣ u := child_not_dvd_u hp hS3 hbal hrS hgS hgd_r
      have hgBad0 : g ∉ Bad0 := fun h =>
        hrBad1 (Finset.mem_biUnion.mpr ⟨g, h, Finset.mem_filter.mpr ⟨hrS, hgd_r⟩⟩)
      obtain ⟨hg7, hgmod, hgodd2, _, _⟩ := notBad0_props hgS hgBad0
      have hglt : g < r := child_lt_parent (hp g hgS).1 (hS3 g hgS) (hp r hrS).1 (hS3 r hrS) hgd_r
      exact ⟨hgS, hg7, hglt, hgmod, hgodd2, hgnu⟩
    by_cases hmark_g : ∃ g ∈ D r, ordCompl[2] (1 + g) ≠ 1
    · obtain ⟨g, hgDr, hgm_ne⟩ := hmark_g
      obtain ⟨hgS, _, hglt, hgmod, hgodd2, hgnu⟩ := hg_props hgDr
      have hg13 : 13 ≤ g := marked_mod_three_one_ge_thirteen (hp g hgS).1 hgmod hgm_ne
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hpS, hpmod, hpodd2, hDpS, hpfac, hm_pack, r, hrD, hr13, hrmod, hrodd2, hrmark, hrnu,
          hr_max, hDrS, hrfac, g, hgDr, hg13, hglt, hgmod, hgodd2, hgm_ne, hgnu⟩)
    · have hall_mers : ∀ g ∈ D r, ordCompl[2] (1 + g) = 1 := by
        intro g hgDr
        by_contra hne
        exact hmark_g ⟨g, hgDr, hne⟩
      by_cases hDr1 : (D r).card = 1
      · obtain ⟨g, hDr_eq⟩ := Finset.card_eq_one.mp hDr1
        have hgDr : g ∈ D r := by rw [hDr_eq]; exact Finset.mem_singleton_self g
        obtain ⟨hgS, hg7, _, _, _, hgnu⟩ := hg_props hgDr
        have hgm : ordCompl[2] (1 + g) = 1 := hall_mers g hgDr
        have hg8 : 8 ∣ 1 + g := mersenne_ge_seven_eight_dvd hg7 hgm
        have hmul : 1 + r = 2 ^ (1 + r).factorization 2 * g := by
          have hf := hrfac
          rw [hDr_eq, Finset.prod_singleton] at hf
          exact hf
        let w := (1 + r).factorization 2
        by_cases hw1 : w = 1
        · have hmul1 : 1 + r = 2 * g := by
            dsimp only [w] at hw1
            rw [hw1, pow_one] at hmul
            exact hmul
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨hpS, hpmod, hpodd2, hDpS, hpfac, hm_pack, r, hrD, hr13, hrmod, hrodd2, hrmark, hrnu,
                hr_max, hDrS, g, hgDr, hg7, hg8, hgm, hgnu, hmul1⟩))))
        · have hw_ne3 : w ≠ 3 := by
            intro hw3
            have hmul3 : 1 + r = 8 * g := by
              dsimp only [w] at hw3
              rw [hw3, show (2 : ℕ) ^ 3 = 8 by decide] at hmul
              exact hmul
            exact mersenne_eight_shift_composite (hp g hgS).1 hg7 hgm (hp r hrS).1 hmul3
          have hw5 : 5 ≤ w := by
            dsimp only [w] at hw1 hw_ne3 ⊢
            omega
          have h32r : 32 ∣ 1 + r := by
            refine ⟨2 ^ (w - 5) * g, ?_⟩
            calc
              1 + r = 2 ^ w * g := hmul
              _ = (2 ^ 5 * 2 ^ (w - 5)) * g := by
                rw [← pow_add]
                congr 2
                omega
              _ = 32 * (2 ^ (w - 5) * g) := by
                rw [show (2 : ℕ) ^ 5 = 32 by decide, mul_assoc]
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨hpS, hpmod, hpodd2, hDpS, hpfac, hm_pack, r, hrD, hr13, hrmod, hrodd2, hrmark, hrnu,
                hr_max, h32r, hDrS, g, hgDr, hg7, hg8, hgm, hgnu, hmul⟩)))
      · have hDr_pos : 1 ≤ (D r).card := Finset.card_pos.mpr hDr_ne
        have hDr_gt1 : 1 < (D r).card := by omega
        obtain ⟨x, hxDr, y, hyDr, hxy⟩ := Finset.one_lt_card.mp hDr_gt1
        have hpair : ∃ g₁ ∈ D r, ∃ g₂ ∈ D r, g₁ < g₂ := by
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · exact ⟨x, hxDr, y, hyDr, hlt⟩
          · exact ⟨y, hyDr, x, hxDr, hgt⟩
        have hall_g : ∀ g ∈ D r, 7 ≤ g ∧ 8 ∣ 1 + g ∧ ordCompl[2] (1 + g) = 1 ∧ ¬ g ∣ u := by
          intro g hgDr
          obtain ⟨_, hg7, _, _, _, hgnu⟩ := hg_props hgDr
          have hgm : ordCompl[2] (1 + g) = 1 := hall_mers g hgDr
          exact ⟨hg7, mersenne_ge_seven_eight_dvd hg7 hgm, hgm, hgnu⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr
            ⟨hpS, hpmod, hpodd2, hDpS, hpfac, hm_pack, r, hrD, hr13, hrmod, hrodd2, hrmark, hrnu,
              hr_max, hDrS, hrfac, hpair, hall_g⟩))
  · have u1 := Finset.card_union_le Bad F1
    have u2 := Finset.card_union_le (Bad ∪ F1) F2
    have u3 := Finset.card_union_le (Bad ∪ F1 ∪ F2) F3
    have u4 := Finset.card_union_le (Bad ∪ F1 ∪ F2 ∪ F3) F4
    omega

/-- Every hypothesis `H1`..`H4` is an immediate consequence of the parent target with the exact
same uniform constant `K`. -/
theorem converse (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R2.H2) :
    H1 ∧ H2 ∧ H3 ∧ H4 := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc powerful
    obtain ⟨K, hK⟩ := h c hc powerful
    refine ⟨K, fun a S => ?_⟩
    dsimp only
    intro ha hsize hI hp hbal
    refine (Finset.card_le_card fun p hm => ?_).trans (hK a S ha hsize hI hp hbal)
    obtain ⟨hpS, _, _, _, _, ⟨m, hmD, _, _, hmm, _, hmtop⟩, r, hrD, _, _, _, hrmark, _⟩ :=
      Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hpS, ⟨m, hmD, hmm, hmtop⟩, r, hrD, hrmark⟩
  · intro c hc powerful
    obtain ⟨K, hK⟩ := h c hc powerful
    refine ⟨K, fun a S => ?_⟩
    dsimp only
    intro ha hsize hI hp hbal
    refine (Finset.card_le_card fun p hm => ?_).trans (hK a S ha hsize hI hp hbal)
    obtain ⟨hpS, _, _, _, _, ⟨m, hmD, _, _, hmm, _, hmtop⟩, r, hrD, _, _, _, hrmark, _⟩ :=
      Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hpS, ⟨m, hmD, hmm, hmtop⟩, r, hrD, hrmark⟩
  · intro c hc powerful
    obtain ⟨K, hK⟩ := h c hc powerful
    refine ⟨K, fun a S => ?_⟩
    dsimp only
    intro ha hsize hI hp hbal
    refine (Finset.card_le_card fun p hm => ?_).trans (hK a S ha hsize hI hp hbal)
    obtain ⟨hpS, _, _, _, _, ⟨m, hmD, _, _, hmm, _, hmtop⟩, r, hrD, _, _, _, hrmark, _⟩ :=
      Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hpS, ⟨m, hmD, hmm, hmtop⟩, r, hrD, hrmark⟩
  · intro c hc powerful
    obtain ⟨K, hK⟩ := h c hc powerful
    refine ⟨K, fun a S => ?_⟩
    dsimp only
    intro ha hsize hI hp hbal
    refine (Finset.card_le_card fun p hm => ?_).trans (hK a S ha hsize hI hp hbal)
    obtain ⟨hpS, _, _, _, _, ⟨m, hmD, _, _, hmm, _, hmtop⟩, r, hrD, _, _, _, hrmark, _⟩ :=
      Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hpS, ⟨m, hmD, hmm, hmtop⟩, r, hrD, hrmark⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R2_H2_R1
