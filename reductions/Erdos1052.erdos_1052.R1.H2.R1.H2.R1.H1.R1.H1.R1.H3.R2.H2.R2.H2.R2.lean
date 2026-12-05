import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2

/-!
# Repeated suppliers and the factors of the receiving component

Write the exponent of the receiving prime r as 2^a m, with m odd. A large
Fermat weight at a supplier forces a large exponent at r. If l is an odd
prime dividing m, the numbers C_j = (r^(2^a))^(l^j) + 1 divide one another.
They divide 2n up to j equal to the multiplicity of l in m.

For each j, take the odd primes first appearing in C_(j+1). If all occur
once in n, the product of their successors divides 2n. A failed test uses
a different repeated prime at each level, and none can be r. Thus at most
|S|-1 levels can fail. This gives a finite set of divisibility tests at
fixed r, a and l. The other two steps concern the dyadic factor and the
first shift for a large odd prime. Each step only tests an incoming
supplier once its Fermat weight reaches that step's threshold. If r is
three modulo four, every repeated supplier has odd exponent and is one
modulo three. With at most two repeated primes the incoming sum is zero
in this residue class.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H2
-- Credit: @yuka30240

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/-- The whole shifted prime-power component divides the unitary divisor sum. -/
lemma component_dvd {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r ∈ n.primeFactors) :
    r ^ n.factorization r + 1 ∣ 2 * n := by
  rw [← prod_eq_two_mul hn, Nat.add_comm]
  exact Finset.dvd_prod_of_mem _ hr

/-- If the exponent quotient is odd, the smaller shifted power divides the larger one. -/
lemma odd_subcomponent {x d m : ℕ} (hm : Odd m) (hd : d ∣ m) :
    x ^ d + 1 ∣ x ^ m + 1 := by
  have hodd := hm.of_dvd_nat (Nat.div_dvd_of_dvd hd)
  simpa only [one_pow, ← pow_mul, Nat.mul_div_cancel' hd] using
    hodd.nat_add_dvd_pow_add_pow (x := x ^ d) (y := 1)

/-- Simple odd divisors of a component supply the full product of their successors. -/
lemma successor_product {n : ℕ} {S U : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hu : ∀ q ∈ U, q.Prime ∧ q ≠ 2 ∧ q ∣ 2 * n)
    (hsimple : ∀ q ∈ U, q ∉ S) :
    (∏ q ∈ U, (q + 1)) ∣ 2 * n := by
  have subset : U ⊆ n.primeFactors := by
    intro q hq
    obtain ⟨hp, hodd, hd⟩ := hu q hq
    exact Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_mul.mp hd).resolve_left
      (fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)), hn.2.ne'⟩
  have simple (q : ℕ) (hq : q ∈ U) : n.factorization q = 1 := by
    obtain ⟨hp, hodd, _⟩ := hu q hq
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (subset hq))
    by_contra h
    exact hsimple _ hq ((hS q).mpr ⟨hp, hodd,
      (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  rw [← prod_eq_two_mul hn]
  have eq : (∏ q ∈ U, (q + 1)) = ∏ q ∈ U, (1 + q ^ n.factorization q) := by
    exact Finset.prod_congr rfl fun q hq => by rw [simple q hq, pow_one, Nat.add_comm]
  rw [eq]
  exact Finset.prod_dvd_prod_of_subset _ _ _ subset

/-- In a chain of dividing components, the odd primes appearing for the first time
are disjoint between levels. A failed successor-product test uses a different
repeated prime at each level. The base prime itself cannot appear. -/
lemma failed_layers {n r K : ℕ} {S T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (A : ℕ → ℕ) (hpos : ∀ j, 0 < A j) (hchain : ∀ i j, i ≤ j → A i ∣ A j)
    (hbase : ∀ j, ¬ r ∣ A j) (htop : A K ∣ 2 * n)
    (hT : ∀ j ∈ T, j < K ∧
      ¬ (A (j + 1) ∣ 2 * n ∧
        (∏ q ∈ ((A (j + 1)).primeFactors \ (A j).primeFactors).erase 2, (q + 1)) ∣ 2 * n)) :
    T.card ≤ (S.erase r).card := by
  classical
  let D (j : ℕ) := ((A (j + 1)).primeFactors \ (A j).primeFactors).erase 2
  have witness (j : ℕ) (hj : j ∈ T) : ∃ q ∈ D j, q ∈ S.erase r := by
    obtain ⟨hjk, hbad⟩ := hT j hj
    have hd := (hchain (j+1) K hjk).trans htop
    by_contra! hnone
    apply hbad
    refine ⟨hd, successor_product hn hS ?_ ?_⟩
    · intro q hq
      obtain ⟨h2, hplus, _⟩ := (Finset.mem_erase.mp hq).imp_right Finset.mem_sdiff.mp
      exact ⟨Nat.prime_of_mem_primeFactors hplus, h2, (Nat.dvd_of_mem_primeFactors hplus).trans hd⟩
    · intro q hq hmem
      have hplus := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2).1
      have hqr : q ≠ r := fun eq => hbase (j+1) (eq ▸ Nat.dvd_of_mem_primeFactors hplus)
      exact hnone q hq (Finset.mem_erase.mpr ⟨hqr, hmem⟩)
  choose f hD hf using witness
  have earlier {i j q : ℕ} (hij : i < j) (hi : q ∈ D i) (hj : q ∈ D j) : False := by
    have hpi := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hi).2).1
    have hpj := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2).2
    exact hpj (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpi,
      (Nat.dvd_of_mem_primeFactors hpi).trans (hchain (i+1) j hij), (hpos j).ne'⟩)
  let g (j : T) : S.erase r := ⟨f j j.2, hf j j.2⟩
  have inj : Function.Injective g := by
    intro i j eq
    have val : f i i.2 = f j j.2 := congrArg Subtype.val eq
    apply Subtype.ext
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
    · exact (earlier h (hD i i.2) (val.symm ▸ hD j j.2)).elim
    · exact h
    · exact (earlier h (hD j j.2) (val ▸ hD i i.2)).elim
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj


/-- Missing divisor tests below K exclude the power l^K from the odd part of
the receiving exponent. -/
lemma multiplicity_lt_of_failed_tests {n r a m l k : ℕ} {S T : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) (hr : r ∈ S)
    (hm : Odd m) (he : n.factorization r = 2^a * m) (lp : l.Prime) (lo : Odd l)
    (hcard : S.card ≤ T.card)
    (htests : let C := fun j : ℕ => (r^(2^a))^(l^j) + 1
      ∀ j ∈ T, j < k ∧ ¬ (C (j+1) ∣ 2*n ∧
        (∏ q ∈ ((C (j+1)).primeFactors \ (C j).primeFactors).erase 2, (q+1)) ∣ 2*n)) :
    m.factorization l < k := by
  apply lt_of_not_ge
  intro high
  let X := r ^ (2^a)
  let C (j : ℕ) := X ^ (l^j) + 1
  obtain ⟨rp, _, rsq⟩ := (hS r).mp hr
  have rd := (dvd_pow_self r (by decide : 2 ≠ 0)).trans rsq
  have rm := Nat.mem_primeFactors.mpr ⟨rp, rd, hn.2.ne'⟩
  have positive : m ≠ 0 := by obtain ⟨u, hu⟩ := hm; omega
  have hk : l^k ∣ m := (lp.pow_dvd_iff_le_factorization positive).mpr high
  have top : C k ∣ 2*n := by
    apply (odd_subcomponent (x := X) hm hk).trans
    simpa only [X, ← pow_mul, ← he] using component_dvd hn rm
  have chain (i j : ℕ) (hij : i ≤ j) : C i ∣ C j :=
    odd_subcomponent (x := X) (lo.pow (n := j)) (pow_dvd_pow l hij)
  have base (j : ℕ) : ¬ r ∣ C j := by
    have dx : r ∣ X := dvd_pow_self r (pow_ne_zero a (by decide))
    have dp : r ∣ X^(l^j) := dx.trans (dvd_pow_self X (pow_pos lp.pos j).ne')
    exact fun h => rp.not_dvd_one ((Nat.dvd_add_right dp).mp h)
  have cnt := failed_layers (K := k) (T := T) hn hS C (fun j => Nat.succ_pos _) chain base top htests
  exact (Finset.card_erase_lt_of_mem hr).not_ge (hcard.trans cnt)

/-- Recover the supplier congruence from the exponent residue used in the target. -/
lemma supplier_congruence {r p e : ℕ} (rp : r.Prime) (pp : p.Prime) (ne : p ≠ r)
    (donates : r ∣ p ^ (e % (r - 1)) + 1) : (p : ZMod r) ^ e = -1 := by
  let : Fact r.Prime := ⟨rp⟩
  have pnz : (p : ZMod r) ≠ 0 := by
    intro hz
    exact ne ((Nat.prime_dvd_prime_iff_eq rp pp).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)).symm
  have hz := (ZMod.natCast_eq_zero_iff _ r).mpr donates
  push_cast at hz
  rw [pow_eq_pow_mod e (ZMod.pow_card_sub_one_eq_one pnz)]
  exact eq_neg_of_add_eq_zero_left hz

/-- For r congruent to three modulo four, a supplier in S has odd exponent.
It is distinct from the prime in the dyadic component, so at least three
repeated primes are needed in this case. -/
lemma three_mod_four_supplier {r p n : ℕ} {S : Finset ℕ}
    (rp : r.Prime) (pp : p.Prime) (pbig : 3 < p) (ne : p ≠ r)
    (hrS : r ∈ S) (hpS : p ∈ S)
    (seed : (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ S, z % 3 = 2 → Even (n.factorization z))
    (hno : ¬ r ∣ 2 ^ padicValNat 2 n + 1)
    (donates : r ∣ p ^ (n.factorization p % (r-1)) + 1)
    (hfour : r % 4 = 3) : p % 3 = 1 ∧ Odd (n.factorization p) ∧ 3 ≤ S.card := by
  let : Fact r.Prime := ⟨rp⟩
  have parity : Odd (n.factorization p) := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨t, ht⟩
    have sq : ((p : ZMod r)^t)^2 = -1 := by
      rw [← pow_mul, Nat.mul_two, ← ht]
      exact supplier_congruence rp pp ne donates
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one sq hfour
  have nzero : p % 3 ≠ 0 := by
    intro eq
    have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero eq)
    omega
  have ntwo : p % 3 ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr parity) (seed.2 p hpS h)
  have residue : p % 3 = 1 := by omega
  obtain ⟨z, hz, zd, zm⟩ := seed.1
  have rz : r ≠ z := fun h => hno (h ▸ zd)
  have pz : p ≠ z := fun h => by rw [h, zm] at residue; contradiction
  have sub : ({p, r, z} : Finset ℕ) ⊆ S := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hpS (And.intro hrS hz)
  exact ⟨residue, parity, by simpa [ne, rz, pz] using Finset.card_le_card sub⟩

/-- With at most two repeated odd primes, the entire incoming sum at a
non-seed prime that is three modulo four vanishes. -/
lemma two_repeats_sum_zero {r n : ℕ} {S : Finset ℕ} (rp : r.Prime) (hrS : r ∈ S)
    (hsize : ∀ p ∈ S, 3 < p)
    (seed : (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ S, z % 3 = 2 → Even (n.factorization z))
    (hno : ¬ r ∣ 2 ^ padicValNat 2 n + 1) (hfour : r % 4 = 3) (hcard : S.card ≤ 2) :
    (∑ p ∈ (n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧
      r ∣ p ^ (n.factorization p % (r-1)) + 1).filter (· ∈ S), padicValNat r (p^(r-1)-1)) = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hm, hpS⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpn, _, ne, donates⟩ := Finset.mem_filter.mp hm
  have h := three_mod_four_supplier rp (Nat.prime_of_mem_primeFactors hpn) (hsize p hpS)
    ne hrS hpS seed hno donates hfour
  exact (Nat.not_succ_le_self 2 (h.2.2.trans hcard)).elim

/-- The Fermat weight of one supplier is at most the receiving exponent.
The geometric sum at -p^e is a unit modulo r since it is congruent to r-1. -/
lemma weight_le_exponent {r p n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (r2 : r ≠ 2) (pm : p ∈ n.primeFactors) (ne : p ≠ r)
    (donates : r ∣ p ^ (n.factorization p % (r-1)) + 1) :
    padicValNat r (p ^ (r-1) - 1) ≤ n.factorization r := by
  let : Fact r.Prime := ⟨rp⟩
  let e := n.factorization p
  let w := padicValNat r (p ^ (r-1) - 1)
  have pp := Nat.prime_of_mem_primeFactors pm
  have hpmod := supplier_congruence (e := e) rp pp ne donates
  let x : ℤ := -((p : ℤ) ^ e)
  let G : ℤ := ∑ i ∈ Finset.range (r-1), x ^ i
  have xmod : (x : ZMod r) = 1 := by simp [x, hpmod]
  have rG : ¬ (r : ℤ) ∣ G := by
    intro hd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd G r).mpr hd
    simp only [G, Int.cast_sum, Int.cast_pow, xmod, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one] at hz
    have := (ZMod.natCast_eq_zero_iff (r-1) r).mp hz
    have low := rp.one_lt
    have := Nat.le_of_dvd (by omega : 0 < r-1) this
    omega
  have h₀ : (r : ℤ)^w ∣ (p : ℤ)^(r-1)-1 := by
    have h := pow_padicValNat_dvd (p := r) (n := p ^ (r-1)-1)
    have ipos : 1 ≤ p^(r-1) := Nat.one_le_pow _ _ pp.pos
    exact_mod_cast h
  have hpow : (r : ℤ)^w ∣ x^(r-1)-1 := by
    have hmul := h₀.trans (sub_one_dvd_pow_sub_one ((p : ℤ) ^ (r-1)) e)
    simpa only [x, (rp.even_sub_one r2).neg_pow, ← pow_mul, Nat.mul_comm e (r-1)] using hmul
  rw [← geom_sum_mul] at hpow
  have hcop : IsCoprime ((r : ℤ)^w) G :=
    (((Nat.prime_iff_prime_int.mp rp).coprime_iff_not_dvd.mpr rG).pow_left)
  have hx : (r : ℤ)^w ∣ x-1 := hcop.dvd_of_dvd_mul_left hpow
  have hd : r^w ∣ p^e+1 := by
    have h' := dvd_neg.mp (show (r : ℤ)^w ∣ -((p : ℤ)^e+1) by simpa only [x, sub_eq_add_neg, neg_add_rev, add_comm] using hx)
    exact_mod_cast h'
  have component : p^e+1 ∣ 2*n := by
    rw [← prod_eq_two_mul hn, Nat.add_comm]
    exact Finset.dvd_prod_of_mem _ pm
  have hval := (rp.pow_dvd_iff_le_factorization (by have := hn.2; positivity : 2*n ≠ 0)).mp
    (hd.trans component)
  simpa only [Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd
      (fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)), zero_add] using hval

/-- Choose one uniform weight bound from bounds at the dyadic level, at its
odd primes, and at each of their multiplicities. Each test is only required
when the incoming weight reaches that test's own threshold. -/
lemma uniform_weight (A : ℕ) (L : ℕ → ℕ) (K : ℕ → ℕ → ℕ) :
    ∃ B : ℕ, ∀ w a m : ℕ, Odd m → w ≤ 2^a * m →
      (A ≤ w → a < A) →
      (L a ≤ w → ∀ l ∈ m.primeFactors, l < L a) →
      (∀ l ∈ m.primeFactors, K a l ≤ w → m.factorization l < K a l) →
      w ≤ B := by
  classical
  let P := (Finset.range A).sup L
  let J := (Finset.range A).sup fun a => (Finset.range P).sup (K a)
  let M := max A (max P J)
  let F := ∏ l ∈ Finset.range P, (l+1)^J
  refine ⟨max M (2^A * F), ?_⟩
  intro w a m hm hw ha hl hk
  by_cases h : w ≤ M
  · exact h.trans (le_max_left _ _)
  have ha' : a < A := ha ((le_max_left A (max P J)).trans (Nat.le_of_lt (lt_of_not_ge h)))
  have ia := Finset.mem_range.mpr ha'
  have hla : L a ≤ P := Finset.le_sup ia
  have hka : (Finset.range P).sup (K a) ≤ J := Finset.le_sup (f := fun a => (Finset.range P).sup (K a)) ia
  have hp : P ≤ w := (le_max_left P J).trans ((le_max_right A (max P J)).trans (Nat.le_of_lt (lt_of_not_ge h)))
  have hj : J ≤ w := (le_max_right P J).trans ((le_max_right A (max P J)).trans (Nat.le_of_lt (lt_of_not_ge h)))
  have subset : m.primeFactors ⊆ Finset.range P := by
    intro l hil
    exact Finset.mem_range.mpr ((hl (hla.trans hp) l hil).trans_le hla)
  have mpos : m ≠ 0 := by obtain ⟨u, hu⟩ := hm; omega
  have hmF : m ≤ F := calc
    m = ∏ l ∈ m.primeFactors, l ^ m.factorization l := Nat.prod_primeFactors_pow_factorization mpos
    _ ≤ ∏ l ∈ m.primeFactors, (l+1)^J := by
      apply Finset.prod_le_prod'
      intro l hil
      have hkl := (Finset.le_sup (f := K a) (subset hil)).trans hka
      exact (Nat.pow_le_pow_left (Nat.le_succ l) _).trans
        (Nat.pow_le_pow_right (by omega) ((hk l hil (hkl.trans hj)).le.trans hkl))
    _ ≤ F := Finset.prod_le_prod_of_subset_of_one_le subset (fun _ _ => Nat.zero_le _) (fun l _ _ => Nat.one_le_pow _ _ (by omega))
  exact (hw.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha'.le) hmF)).trans (le_max_right _ _)

/-- For deep incoming weights, exclude a large dyadic shift dividing the unitary sum. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p ^ n.factorization p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p ^ n.factorization p + 1 ∧ r ∣ q ^ n.factorization q + 1)) →
    ∀ p ∈ S, p ≠ r → r ∣ p ^ (n.factorization p % (r - 1)) + 1 →
    (r % 4 = 3 → p % 3 = 1 ∧ Odd (n.factorization p) ∧ 3 ≤ S.card) →
    r ^ K ∣ p ^ (r - 1) - 1 →
    ∀ a : ℕ, K ≤ a → ¬ r ^ (2 ^ a) + 1 ∣ 2 * n

/-- At fixed dyadic level, exclude the first shift for a large odd prime. -/
def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → ∀ a : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p ^ n.factorization p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p ^ n.factorization p + 1 ∧ r ∣ q ^ n.factorization q + 1)) →
    ∀ p ∈ S, p ≠ r → r ∣ p ^ (n.factorization p % (r - 1)) + 1 →
    (r % 4 = 3 → p % 3 = 1 ∧ Odd (n.factorization p) ∧ 3 ≤ S.card) →
    r ^ K ∣ p ^ (r - 1) - 1 →
    ∀ l : ℕ, l.Prime → Odd l → K ≤ l → ¬ (r ^ (2 ^ a)) ^ l + 1 ∣ 2 * n

/-- At fixed dyadic level and odd prime, find |S| failed tests before a uniform cutoff. -/
def H3 : Prop :=
  ∀ r : ℕ, r < 250100 → ∀ a l : ℕ, ∃ K : ℕ, ∀ n : ℕ, l.Prime → Odd l → Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p ^ n.factorization p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p ^ n.factorization p + 1 ∧ r ∣ q ^ n.factorization q + 1)) →
    ∀ p ∈ S, p ≠ r → r ∣ p ^ (n.factorization p % (r - 1)) + 1 →
    (r % 4 = 3 → p % 3 = 1 ∧ Odd (n.factorization p) ∧ 3 ≤ S.card) →
    r ^ K ∣ p ^ (r - 1) - 1 →
    let C := fun j : ℕ => (r ^ (2 ^ a)) ^ (l ^ j) + 1
    ∃ T : Finset ℕ, S.card ≤ T.card ∧ ∀ j ∈ T, j < K ∧
      ¬ (C (j + 1) ∣ 2 * n ∧
        (∏ q ∈ ((C (j + 1)).primeFactors \ (C j).primeFactors).erase 2, (q + 1)) ∣ 2 * n)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2.H2 := by
  classical
  intro dyadic first layers r hr
  obtain ⟨A, hA⟩ := dyadic r hr
  choose L hL using first r hr
  choose K hK using layers r hr
  obtain ⟨B, hB⟩ := uniform_weight A L K
  refine ⟨19 * B, ?_⟩
  intro n hn hns S hS hsize hupper h4 d3 d5 d7 d19 hall h16 h64 d31 hsmall
    d223 d991 d1783 h48 hthick hc hrS hno hcases
  obtain ⟨rp, r2, rsq⟩ := (hS r).mp hrS
  have rd := (dvd_pow_self r (by decide : 2 ≠ 0)).trans rsq
  have rm := Nat.mem_primeFactors.mpr ⟨rp, rd, hn.2.ne'⟩
  have re := rp.factorization_pos_of_dvd hn.2.ne' rd
  obtain ⟨a, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd re.ne'
  let X := r ^ (2 ^ a)
  have subcomponent {d : ℕ} (hd : d ∣ m) : X ^ d + 1 ∣ 2 * n := by
    apply (odd_subcomponent hm hd).trans
    simpa only [X, ← pow_mul, ← he] using component_dvd hn rm
  have seed := hall S (Finset.Subset.refl _) (fun q hq =>
    ⟨((hS q).mp hq).1, hsize q hq⟩) hupper
  by_cases small : r % 4 = 3 ∧ S.card ≤ 2
  · rw [two_repeats_sum_zero rp hrS (fun p hp => lt_of_lt_of_le (by decide : 3 < 128)
      (hsize p hp).1) seed hno small.1 small.2]
    exact Nat.zero_le _
  let D := (n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧
    r ∣ p ^ (n.factorization p % (r-1)) + 1).filter (· ∈ S)
  have hsub : D ⊆ S.erase r := by
    intro p hp
    obtain ⟨hp', hpS⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp').2.2.1, hpS⟩
  have bound (p : ℕ) (hp : p ∈ D) : padicValNat r (p ^ (r-1) - 1) ≤ B := by
    obtain ⟨hp', hpS⟩ := Finset.mem_filter.mp hp
    obtain ⟨pm, _, ne, donates⟩ := Finset.mem_filter.mp hp'
    have pp := Nat.prime_of_mem_primeFactors pm
    have pbig := lt_of_lt_of_le (by decide : 3 < 128) (hsize p hpS).1
    have residue := three_mod_four_supplier rp pp pbig ne hrS hpS seed hno donates
    let w := padicValNat r (p ^ (r-1) - 1)
    have deep {k : ℕ} (hk : k ≤ w) : r^k ∣ p^(r-1)-1 :=
      (pow_dvd_pow r hk).trans (pow_padicValNat_dvd (p := r) (n := p^(r-1)-1))
    have weight : w ≤ 2^a * m := he ▸ weight_le_exponent hn rp r2 pm ne donates
    apply hB w a m hm weight
    · intro hw
      by_contra! ha
      apply hA n hn hns S hS hsize hupper h4 d3 d5 d7 d19 hall h16 h64 d31 hsmall
        d223 d991 d1783 h48 hthick hc hrS hno hcases p hpS ne donates residue (deep hw) a ha
      simpa only [pow_one, X] using subcomponent (one_dvd m)
    · intro hw l hl
      by_contra! large
      have lp := Nat.prime_of_mem_primeFactors hl
      have ld := Nat.dvd_of_mem_primeFactors hl
      apply hL a n hn hns S hS hsize hupper h4 d3 d5 d7 d19 hall h16 h64 d31 hsmall
        d223 d991 d1783 h48 hthick hc hrS hno hcases p hpS ne donates residue (deep hw) l lp (hm.of_dvd_nat ld) large
      exact subcomponent ld
    · intro l hl hw
      have lp := Nat.prime_of_mem_primeFactors hl
      have lo := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hl)
      obtain ⟨T, hcard, hT⟩ := hK a l n lp lo hn hns S hS hsize hupper h4 d3 d5 d7 d19 hall h16 h64 d31 hsmall
        d223 d991 d1783 h48 hthick hc hrS hno hcases p hpS ne donates residue (deep hw)
      exact multiplicity_lt_of_failed_tests hn hS hrS hm he lp lo hcard hT
  change (∑ p ∈ D, padicValNat r (p^(r-1)-1)) ≤ 19 * B
  calc
    _ ≤ ∑ _p ∈ D, B := Finset.sum_le_sum bound
    _ = D.card * B := by simp
    _ ≤ 19 * B := by
      have lt := (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hrS)
      exact Nat.mul_le_mul_right B (Nat.le_of_lt_succ (lt.trans_le hc))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R2
