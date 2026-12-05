import OMAStatements.S_oeis_a401378
import Mathlib

/-!
# A401378 on bounded-width prime supports

Credit: @YizhiJiao. The conjecture is due to Antti Karttunen (OEIS A401378).
Angel Miranda's preprint, DOI 10.5281/zenodo.24660683, uses shifted cyclotomic
resultants for pairs of bases. Here the ordinary power-difference resultant
gives a uniform cutoff over translations of a whole prime support, even when
only two exponent lengths have bounded divisors. At length three a direct
comparison gives the smaller cutoff D^2 + D + 1.

The divisor-sum Euler product and the least-common-multiple argument for the
coprime part also appear in masmt555's A401378 reduction, PR 125732.
-/

open Finset Polynomial
open OMA.S_oeis_a401378

namespace KarttunenBlocks

/-- Two roots of unity cannot be separated by a positive integer at least two
when the left root has odd order. At distance two the unit circles touch at -1. -/
theorem separated_roots {g m l : ℕ} (hg : 2 ≤ g) (hm : Odd m) (hl : 0 < l)
    {z : ℂ} (hz : z ^ m = 1) (hw : (z + g) ^ l = 1) : False := by
  have hzn := Complex.norm_eq_one_of_pow_eq_one hz (by obtain ⟨i, hi⟩ := hm; omega)
  have hwn := Complex.norm_eq_one_of_pow_eq_one hw hl.ne'
  have hleft := (abs_le.mp (Complex.abs_re_le_norm z)).1
  have hright := Complex.re_le_norm (z + g)
  rw [hzn] at hleft
  simp only [Complex.add_re, Complex.natCast_re, hwn] at hright
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hre : z.re = -1 := by linarith
  have hs := Complex.sq_norm z
  rw [hzn, Complex.normSq_apply, hre] at hs
  have him : z.im = 0 := by nlinarith [sq_nonneg z.im]
  have he : z = -1 := Complex.ext (by simpa using hre) (by simpa using him)
  rw [he, hm.neg_one_pow] at hz
  norm_num at hz

/-- A single integer, independent of the evaluation point, bounds every common
divisor of the two shifted power differences. -/
theorem shifted_bound (g m l : ℕ) (hg : 2 ≤ g) (hm : Odd m) (hl : 0 < l) :
    ∀ x d : ℕ,
      (d : ℤ) ∣ (x : ℤ) ^ m - 1 →
      (d : ℤ) ∣ ((x : ℤ) + g) ^ l - 1 →
      (d : ℤ) ∣ (X ^ m - 1 : ℤ[X]).resultant ((X + C (g : ℤ)) ^ l - 1) ∧
      d ≤ ((X ^ m - 1 : ℤ[X]).resultant ((X + C (g : ℤ)) ^ l - 1)).natAbs := by
  let f : ℤ[X] := X ^ m - 1
  let h : ℤ[X] := (X + C (g : ℤ)) ^ l - 1
  let ι := Int.castRingHom ℂ
  have cop : IsCoprime (f.map ι) (h.map ι) := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro z
    by_contra! bad
    have hz : z ^ m = 1 := by simpa [f, ι, sub_eq_zero] using bad.1
    have hw : (z + g) ^ l = 1 := by simpa [h, ι, sub_eq_zero] using bad.2
    exact separated_roots hg hm hl hz hw
  have rn : f.resultant h ≠ 0 := by
    intro rz
    have rz' : (f.map ι).resultant (h.map ι) = 0 := by
      rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)) f,
        Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)) h,
        Polynomial.resultant_map_map, rz, map_zero]
    exact (Polynomial.resultant_eq_zero_iff.mp rz').2 cop
  have deg : f.natDegree ≠ 0 := by
    have hd : f.natDegree = m := natDegree_X_pow_sub_C (r := (1 : ℤ))
    rw [hd]
    obtain ⟨i, hi⟩ := hm
    omega
  obtain ⟨u, v, _, _, hbez⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant f h le_rfl le_rfl (Or.inl deg)
  intro x d hd he
  have hv := congrArg (Polynomial.eval (x : ℤ)) hbez
  simp only [eval_add, eval_mul, eval_C] at hv
  have hf' : (d : ℤ) ∣ f.eval x := by simpa [f] using hd
  have hh' : (d : ℤ) ∣ h.eval x := by simpa [h] using he
  have hdiv : (d : ℤ) ∣ f.resultant h := by
    rw [← hv]
    exact dvd_add (dvd_mul_of_dvd_left hf' _) (dvd_mul_of_dvd_left hh' _)
  exact ⟨hdiv, by
    change d ≤ (f.resultant h).natAbs
    simpa only [Int.natAbs_natCast] using Int.natAbs_le_of_dvd_ne_zero hdiv rn⟩

/-- A length dividing the local exponent plus one contributes its entire
geometric sum to the sum of divisors. This uses the usual Euler product. -/
theorem geometric_divides_sigma {n p m : ℕ} (hp : p ∈ n.primeFactors)
    (hm : m ∣ n.factorization p + 1) :
    (∑ i ∈ range m, p ^ i) ∣ n.divisors.sum id := by
  have geo (j : ℕ) : (∑ i ∈ range m, p ^ i) ∣ ∑ i ∈ range (m*j), p ^ i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, sum_range_add]
      apply dvd_add ih
      simp_rw [pow_add]
      rw [← mul_sum]
      exact dvd_mul_left _ _
  obtain ⟨j, hj⟩ := hm
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  have e : n.divisors.sum id = ∏ r ∈ n.primeFactors, ∑ i ∈ range (n.factorization r + 1), r ^ i := by
    simpa [ArithmeticFunction.sigma_apply] using
      (ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn)
  rw [e]
  apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem _ hp)
  rw [hj]
  exact geo j

theorem geometric_divides_difference {p k d : ℕ} (h : d ∣ ∑ i ∈ range k, p ^ i) :
    (d : ℤ) ∣ (p : ℤ) ^ k - 1 := by
  have hz : (d : ℤ) ∣ ∑ i ∈ range k, (p : ℤ) ^ i := by exact_mod_cast h
  rw [← geom_sum_mul (p : ℤ) k]
  exact dvd_mul_of_dvd_left hz _

/-- Prime bases in the same short interval cannot divide each other's
bounded-length geometric sums once the interval is sufficiently far out. -/
theorem internal_bound {p s k D : ℕ} (hpo : Odd p) (hso : Odd s) (hk : 0 < k)
    (hdist : ((p : ℤ) - s).natAbs ≤ D) (hd : s ∣ ∑ i ∈ range k, p ^ i) :
    s ≤ D ^ k + 1 := by
  have hpz : Odd (p : ℤ) := by exact_mod_cast hpo
  have hsz : Odd (s : ℤ) := by exact_mod_cast hso
  have he := (hpz.sub_odd hsz).pow_of_ne_zero hk.ne'
  have nz : ((p : ℤ) - s) ^ k - 1 ≠ 0 := by
    intro hz
    obtain ⟨t, ht⟩ := he
    omega
  have eqmod : (p : ℤ) - s ≡ (p : ℤ) [ZMOD (s : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    simp
  have hd' := geometric_divides_difference hd
  have hm : ((p : ℤ) - s) ^ k - 1 ≡ 0 [ZMOD (s : ℤ)] :=
    ((eqmod.pow k).sub (Int.ModEq.refl (1 : ℤ))).trans (Int.modEq_zero_iff_dvd.mpr hd')
  have lo := Int.natAbs_le_of_dvd_ne_zero (Int.modEq_zero_iff_dvd.mp hm) nz
  calc
    s ≤ (((p : ℤ) - s) ^ k - 1).natAbs := by simpa using lo
    _ ≤ ((p : ℤ) - s).natAbs ^ k + 1 := by
      simpa [Int.natAbs_pow] using Int.natAbs_sub_le (((p : ℤ) - s) ^ k) 1
    _ ≤ D ^ k + 1 := by gcongr

/-- A divisor of the divisor sum that is coprime to the input divides the
largest such divisor, since their least common multiple is still eligible. -/
theorem divides_coprime_part {n a : ℕ} (hn : n ≠ 0)
    (ha : a ∣ n.divisors.sum id) (hcop : a.Coprime n) :
    a ∣ CoprimePartOfDivisorSum n ∧ CoprimePartOfDivisorSum n ≠ 0 := by
  classical
  let t := n.divisors.sum id
  have ht : t ≠ 0 := by
    have hpos := ArithmeticFunction.sigma_pos 1 n hn
    simpa [t, ArithmeticFunction.sigma_one_apply] using hpos.ne'
  let ds := t.divisors.filter (·.Coprime n)
  have hmem : a ∈ ds := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ha, ht⟩, hcop⟩
  let d := ds.sup id
  have hd : d ∈ ds := by simpa [d] using (sup_mem_of_nonempty (f := id) ⟨a, hmem⟩)
  obtain ⟨hdiv, hcd⟩ := mem_filter.mp hd
  have hdpos := Nat.pos_of_mem_divisors hdiv
  have halcm : a.lcm d ∈ ds := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.lcm_dvd ha (Nat.mem_divisors.mp hdiv).1, ht⟩,
     Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul _ _) (Nat.coprime_mul_iff_left.mpr ⟨hcop, hcd⟩)⟩
  have hle : a.lcm d ≤ d := Finset.le_sup (f := id) halcm
  have hap := Nat.pos_of_mem_divisors (mem_filter.mp hmem).1
  have eq := le_antisymm hle (Nat.le_of_dvd (Nat.lcm_pos hap hdpos) (Nat.dvd_lcm_right _ _))
  change a ∣ d ∧ d ≠ 0
  exact ⟨eq ▸ Nat.dvd_lcm_left a d, hdpos.ne'⟩

/-- Divisors of a number with at most one prime factor are linearly ordered
by divisibility. -/
theorem comparable {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : d ≠ 0)
    (had : a ∣ d) (hbd : b ∣ d) (hc : d.primeFactors.card ≤ 1) : a ∣ b ∨ b ∣ a := by
  obtain ⟨r, hr⟩ := Finset.card_le_one_iff_subset_singleton.mp hc
  have same {c : ℕ} (pc : c.Prime) (hcd : c ∣ d) : c = r :=
    Finset.mem_singleton.mp (hr (Nat.mem_primeFactors.mpr ⟨pc, hcd, hd⟩))
  have ea := Nat.eq_prime_pow_of_unique_prime_dvd ha.ne' (fun {c} pc hca => same pc (hca.trans had))
  have eb := Nat.eq_prime_pow_of_unique_prime_dvd hb.ne' (fun {c} pc hcb => same pc (hcb.trans hbd))
  rw [ea, eb]
  rcases le_total a.primeFactorsList.length b.primeFactorsList.length with h | h
  · exact Or.inl (pow_dvd_pow r h)
  · exact Or.inr (pow_dvd_pow r h)

theorem base_le_geometric {p k : ℕ} (hk : 2 ≤ k) : p ≤ ∑ i ∈ range k, p ^ i := by
  simpa using (Finset.single_le_sum (f := fun i : ℕ => p ^ i)
    (fun i _ => Nat.zero_le (p ^ i)) (Finset.mem_range.mpr (show 1 < k by omega)))

theorem geometric_coprime_in_interval {n L D p k : ℕ} (hn : n ≠ 0)
    (block : ∀ s ∈ n.primeFactors, L ≤ s ∧ s ≤ L + D) (hp : p ∈ n.primeFactors)
    (hk : 0 < k) (hL : 2 < L) (hsize : D ^ k + 1 < L) :
    (∑ i ∈ range k, p ^ i).Coprime n := by
  apply Nat.coprime_of_dvd
  intro s hs hdiv hsn
  have hsm := Nat.mem_primeFactors.mpr ⟨hs, hsn, hn⟩
  obtain ⟨hsp, hsup⟩ := block s hsm
  obtain ⟨hpp, hpup⟩ := block p hp
  have hpodd := (Nat.mem_primeFactors.mp hp).1.odd_of_ne_two (by omega)
  have hsodd := hs.odd_of_ne_two (by omega)
  have hdist : ((p : ℤ) - s).natAbs ≤ D := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_le]
    omega
  have := internal_bound hpodd hsodd hk hdist hdiv
  omega

/-- A quantitative version for a single pair of bases. Every other exponent
is unrestricted. The interval may contain arbitrarily many prime divisors. -/
theorem narrow_block {n L D p q m l : ℕ}
    (block : ∀ s ∈ n.primeFactors, L ≤ s ∧ s ≤ L + D)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p < q)
    (hm : Odd m) (hm2 : 2 ≤ m) (hl2 : 2 ≤ l)
    (hmdiv : m ∣ n.factorization p + 1) (hldiv : l ∣ n.factorization q + 1)
    (hL : 2 < L) (hpm : D ^ m + 1 < L) (hql : D ^ l + 1 < L)
    (hres : ((X ^ m - 1 : ℤ[X]).resultant
      ((X + C ((q - p : ℕ) : ℤ)) ^ l - 1)).natAbs < L) :
    2 ≤ (CoprimePartOfDivisorSum n).primeFactors.card := by
  let A := ∑ i ∈ range m, p ^ i
  let B := ∑ i ∈ range l, q ^ i
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  have hpL := (block p hp).1
  have hqL := (block q hq).1
  have ha : p ≤ A := base_le_geometric hm2
  have hb : q ≤ B := base_le_geometric hl2
  obtain ⟨had, hd⟩ := divides_coprime_part hn (geometric_divides_sigma hp hmdiv)
    (geometric_coprime_in_interval hn block hp (by omega) hL hpm)
  obtain ⟨hbd, _⟩ := divides_coprime_part hn (geometric_divides_sigma hq hldiv)
    (geometric_coprime_in_interval hn block hq (by omega) hL hql)
  have pg := (Nat.mem_primeFactors.mp hp).1.odd_of_ne_two (by omega)
  have qg := (Nat.mem_primeFactors.mp hq).1.odd_of_ne_two (by omega)
  have hgap : 2 ≤ q - p := by obtain ⟨i, hi⟩ := pg; obtain ⟨j, hj⟩ := qg; omega
  have bounds {d : ℕ} (hda : d ∣ A) (hdb : d ∣ B) : d < L := by
    have hfirst := geometric_divides_difference hda
    have hsecond := geometric_divides_difference hdb
    have heq : (p : ℤ) + ((q - p : ℕ) : ℤ) = q := by omega
    rw [← heq] at hsecond
    exact lt_of_le_of_lt ((shifted_bound (q-p) m l hgap hm (by omega) p d hfirst hsecond).2) hres
  by_contra! hcard
  have alt := comparable (a := A) (b := B) (by omega) (by omega) hd had hbd (by omega)
  rcases alt with h | h
  · have := bounds (dvd_refl A) h
    omega
  · have := bounds h (dvd_refl B)
    omega

/-- For fixed width and fixed length bound, one threshold works for every
prime support, every choice of the two bases, and all remaining exponents. -/
theorem uniform_narrow_blocks (D M : ℕ) :
    ∃ T : ℕ, ∀ n L p q m l : ℕ, T < L →
      (∀ s ∈ n.primeFactors, L ≤ s ∧ s ≤ L + D) →
      p ∈ n.primeFactors → q ∈ n.primeFactors → p < q →
      Odd m → 2 ≤ m → m ≤ M → 2 ≤ l → l ≤ M →
      m ∣ n.factorization p + 1 → l ∣ n.factorization q + 1 →
      2 ≤ (CoprimePartOfDivisorSum n).primeFactors.card := by
  let R (g i j : ℕ) := ((X ^ i - 1 : ℤ[X]).resultant ((X + C (g : ℤ)) ^ j - 1)).natAbs
  let S := (range (D+1)).sup fun g => (range (M+1)).sup fun i => (range (M+1)).sup (R g i)
  let K := (range (M+1)).sup fun i => D^i + 1
  refine ⟨max 2 (max K S), ?_⟩
  intro n L p q m l hT block hp hq hpq hm hm2 hmM hl2 hlM hml hll
  have h1 : m ∈ range (M+1) := mem_range.mpr (by omega)
  have h2 : l ∈ range (M+1) := mem_range.mpr (by omega)
  have hpL := block p hp
  have hqL := block q hq
  have h3 : q-p ∈ range (D+1) := mem_range.mpr (by omega)
  have hg : R (q-p) m l ≤ S :=
    (Finset.le_sup (f := R (q-p) m) h2).trans
      ((Finset.le_sup (f := fun i => (range (M+1)).sup (R (q-p) i)) h1).trans
        (Finset.le_sup (f := fun g => (range (M+1)).sup fun i => (range (M+1)).sup (R g i)) h3))
  have hmK : D^m+1 ≤ K := Finset.le_sup (f := fun i => D^i+1) h1
  have hlK : D^l+1 ≤ K := Finset.le_sup (f := fun i => D^i+1) h2
  apply narrow_block block hp hq hpq hm hm2 hl2 hml hll (by omega) (by omega) (by omega)
  exact lt_of_le_of_lt hg (by omega)

/-- At length three the residue of the geometric sum is a strictly positive
quadratic even on negative offsets. This saves one power of the diameter. -/
theorem internal_quadratic {p s D : ℕ} (hdist : ((p : ℤ) - s).natAbs ≤ D)
    (hd : s ∣ p ^ 2 + p + 1) : s ≤ D^2 + D + 1 := by
  let z : ℤ := (p : ℤ) - s
  have hmod : z ≡ (p : ℤ) [ZMOD (s : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    simp [z]
  have hcast : (s : ℤ) ∣ (p : ℤ)^2 + p + 1 := by exact_mod_cast hd
  have hw := (((hmod.pow 2).add hmod).add (Int.ModEq.refl (1 : ℤ))).trans
    (Int.modEq_zero_iff_dvd.mpr hcast)
  have nz : z^2 + z + 1 ≠ 0 := by nlinarith [sq_nonneg (2*z+1)]
  have hab : z.natAbs ≤ D := hdist
  calc
    s ≤ (z^2 + z + 1).natAbs := by
      simpa using Int.natAbs_le_of_dvd_ne_zero (Int.modEq_zero_iff_dvd.mp hw) nz
    _ ≤ (z^2 + z).natAbs + 1 := by simpa using Int.natAbs_add_le (z^2 + z) 1
    _ ≤ z.natAbs^2 + z.natAbs + 1 := by
      have h := Int.natAbs_add_le (z^2) z
      simpa [Int.natAbs_pow] using Nat.add_le_add_right h 1
    _ ≤ D^2 + D + 1 := by gcongr

/-- If two exponent lengths are multiples of three, the explicit quadratic
threshold replaces the resultant. It applies to supports of any size. -/
theorem quadratic_block {n L D p q : ℕ}
    (block : ∀ s ∈ n.primeFactors, L ≤ s ∧ s ≤ L + D)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p < q)
    (hm : 3 ∣ n.factorization p + 1) (hl : 3 ∣ n.factorization q + 1)
    (hL : D^2 + D + 1 < L) :
    2 ≤ (CoprimePartOfDivisorSum n).primeFactors.card := by
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  have factors {a : ℕ} (ha : a ∈ n.primeFactors) (he : 3 ∣ n.factorization a + 1) :
      a^2+a+1 ∣ CoprimePartOfDivisorSum n ∧ CoprimePartOfDivisorSum n ≠ 0 := by
    have sum3 : (∑ i ∈ range 3, a^i) = a^2+a+1 := by
      simp [sum_range_succ]
      ring
    apply divides_coprime_part hn (sum3 ▸ geometric_divides_sigma ha he)
    apply Nat.coprime_of_dvd
    intro s hs hsdiv hsn
    have has := block a ha
    have hss := block s (Nat.mem_primeFactors.mpr ⟨hs, hsn, hn⟩)
    have hz : ((a : ℤ) - s).natAbs ≤ D := by
      rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_le]
      omega
    have := internal_quadratic hz hsdiv
    omega
  obtain ⟨hpdiv, hnonzero⟩ := factors hp hm
  obtain ⟨hqdiv, _⟩ := factors hq hl
  obtain ⟨hpL, hpU⟩ := block p hp
  obtain ⟨hqL, hqU⟩ := block q hq
  have hdiff : p^2+p+1 < q^2+q+1 := by
    have := Nat.pow_le_pow_left hpq.le 2
    omega
  have hsmall : q^2+q+1 < 2*(p^2+p+1) := by
    have hq' : q ≤ p + D := by omega
    have hq2 := Nat.pow_le_pow_left hq' 2
    have hD : 2*D+1 ≤ p := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) D]
    have hf := Nat.mul_le_mul_left p hD
    nlinarith
  by_contra! hcard
  rcases comparable (by positivity) (by positivity) hnonzero hpdiv hqdiv (by omega) with hab | hba
  · obtain ⟨j, hj⟩ := hab
    have hj2 : 2 ≤ j := by
      by_contra! hj'
      interval_cases j <;> simp_all
    have hh := Nat.mul_le_mul_left (p^2+p+1) hj2
    omega
  · exact (not_lt_of_ge (Nat.le_of_dvd (by positivity) hba)) hdiff

theorem internal_prime_bound {p s k : ℕ} (pp : p.Prime) (ps : s.Prime) (hk : Odd k)
    (hd : s ∣ ∑ i ∈ range k, p^i) : s ≤ ((p : ℤ)-s).natAbs ^ k + 1 := by
  by_cases hadj : p = s+1
  · have hs2 : s = 2 := by
      by_contra hs
      have spo := ps.odd_of_ne_two hs
      have ppo := pp.odd_of_ne_two (by have := ps.two_le; omega)
      obtain ⟨a, ha⟩ := spo
      obtain ⟨b, hb⟩ := ppo
      omega
    simp [hadj, hs2]
  · have hc : (p : ℤ)-s ≡ (p : ℤ) [ZMOD (s : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      simp
    have hd' := geometric_divides_difference hd
    have hx := ((hc.pow k).sub (Int.ModEq.refl (1 : ℤ))).trans (Int.modEq_zero_iff_dvd.mpr hd')
    have nz : ((p : ℤ)-s)^k-1 ≠ 0 := by
      intro he
      have he' : ((p : ℤ)-s)^k = (1 : ℤ)^k := by simpa using sub_eq_zero.mp he
      have one := hk.pow_inj.mp he'
      omega
    exact (show s ≤ (((p : ℤ)-s)^k-1).natAbs by
      simpa using Int.natAbs_le_of_dvd_ne_zero (Int.modEq_zero_iff_dvd.mp hx) nz).trans
      (by simpa [Int.natAbs_pow] using Int.natAbs_sub_le (((p : ℤ)-s)^k) 1)

end KarttunenBlocks

namespace OMA.R_oeis_a401378_R2

open KarttunenBlocks

/-- Internal factors. An internal prime s must divide an offset-sized
integer. If two exponent lengths are divisible by three, the least base
is also bounded quadratically in the diameter of the whole support. -/
def H1 : Prop := ∀ n : ℕ, IsSquare n → 2 ≤ n.primeFactors.card → HasConsecutivePrimeFactors n →
  let D := n.primeFactors.sup id - n.minFac
  ((∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p < q ∧
    3 ∣ n.factorization p + 1 ∧ 3 ∣ n.factorization q + 1) → n.minFac ≤ D^2+D+1) →
  ∀ p ∈ n.primeFactors, ∀ s ∈ n.primeFactors,
    let k := n.factorization p + 1
    s ∣ (∑ i ∈ range k, p^i) → s ≤ ((p : ℤ)-s).natAbs^k + 1 →
    ∀ t : ℕ, ∃ r : ℕ, r.Prime ∧ r ∣ n.divisors.sum id ∧ ¬r ∣ n ∧ r ≠ t

/-- Without internal factors the only obstruction is a common outside prime
powering every local sum. For each pair at distance at least two the smaller
sum must divide a specific nonzero resultant and cannot exceed its magnitude. -/
def H2 : Prop := ∀ n : ℕ, IsSquare n → 2 ≤ n.primeFactors.card → HasConsecutivePrimeFactors n →
  let k := fun p => n.factorization p + 1
  let G := fun p => ∑ i ∈ range (k p), p^i
  ¬ ∃ t : ℕ, t.Prime ∧ ¬t ∣ n ∧
    (∀ p ∈ n.primeFactors, ∃ e : ℕ, G p = t^e) ∧
    ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p+2 ≤ q →
      let d := min (G p) (G q)
      let R := (X^(k p) - 1 : ℤ[X]).resultant ((X + C ((q-p : ℕ) : ℤ))^(k q) - 1)
      (d : ℤ) ∣ R ∧ d ≤ R.natAbs

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401378.main := by
  classical
  intro hi he n sq sz consecutive
  by_contra! few
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (show 0 < n.primeFactors.card by omega)
  have hn := (Nat.mem_primeFactors.mp hp₀).2.2
  let k := fun p => n.factorization p + 1
  let G := fun p => ∑ i ∈ range (k p), p^i
  have odd_length (p : ℕ) : Odd (k p) := by
    obtain ⟨b, hb⟩ := sq
    have hb0 : b ≠ 0 := by rintro rfl; simp_all
    refine ⟨b.factorization p, ?_⟩
    simp [k, hb, Nat.factorization_mul hb0 hb0, Finsupp.add_apply, two_mul]
  let part := CoprimePartOfDivisorSum n
  have small_part : part.primeFactors.card ≤ 1 := by dsimp [part]; omega
  obtain ⟨t, hsub⟩ := Finset.card_le_one_iff_subset_singleton.mp small_part
  have unique {r : ℕ} (hr : r ∈ part.primeFactors) : r = t :=
    Finset.mem_singleton.mp (hsub hr)
  let D := n.primeFactors.sup id - n.minFac
  have cover (s : ℕ) (hs : s ∈ n.primeFactors) : n.minFac ≤ s ∧ s ≤ n.minFac+D := by
    have hs' := Nat.mem_primeFactors.mp hs
    have lo := Nat.minFac_le_of_dvd hs'.1.two_le hs'.2.1
    have hi' : s ≤ n.primeFactors.sup id := Finset.le_sup (f := id) hs
    dsimp [D]
    omega
  have cut : (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p < q ∧
      3 ∣ n.factorization p + 1 ∧ 3 ∣ n.factorization q + 1) → n.minFac ≤ D^2+D+1 := by
    rintro ⟨p, hp, q, hq, hpq, ep, eq⟩
    by_contra! large
    have := quadratic_block cover hp hq hpq ep eq large
    omega
  have no_internal (p : ℕ) (hp : p ∈ n.primeFactors) (s : ℕ) (hs : s ∈ n.primeFactors) :
      ¬s ∣ G p := by
    intro hsdiv
    have bs := internal_prime_bound (Nat.mem_primeFactors.mp hp).1
      (Nat.mem_primeFactors.mp hs).1 (odd_length p) hsdiv
    obtain ⟨r, pr, ds, outside, ne⟩ := hi n sq sz consecutive cut p hp s hs hsdiv bs t
    obtain ⟨div, hpart⟩ := divides_coprime_part hn ds (pr.coprime_iff_not_dvd.mpr outside)
    exact ne (unique (Nat.mem_primeFactors.mpr ⟨pr, div, hpart⟩))
  have relatively_prime (p : ℕ) (hp : p ∈ n.primeFactors) : (G p).Coprime n := by
    apply Nat.coprime_of_dvd
    intro s ps dsn ds
    exact no_internal p hp s (Nat.mem_primeFactors.mpr ⟨ps, ds, hn⟩) dsn
  have factor (p : ℕ) (hp : p ∈ n.primeFactors) : G p ∣ part ∧ part ≠ 0 :=
    divides_coprime_part hn (geometric_divides_sigma hp (dvd_refl (k p))) (relatively_prime p hp)
  have large (p : ℕ) (hp : p ∈ n.primeFactors) : 1 < G p := by
    obtain ⟨pp, dp, _⟩ := Nat.mem_primeFactors.mp hp
    have hpos := pp.factorization_pos_of_dvd hn dp
    exact lt_of_lt_of_le pp.one_lt (base_le_geometric (by dsimp [k]; omega))
  have unique_local {r p : ℕ} (hp : p ∈ n.primeFactors) (pr : r.Prime) (hr : r ∣ G p) : r = t :=
    unique (Nat.mem_primeFactors.mpr ⟨pr, hr.trans (factor p hp).1, (factor p hp).2⟩)
  have prime0 := Nat.minFac_prime (show G p₀ ≠ 1 by have := large p₀ hp₀; omega)
  have id0 := unique_local hp₀ prime0 (Nat.minFac_dvd _)
  apply he n sq sz consecutive
  refine ⟨t, id0 ▸ prime0, ?_, ?_, ?_⟩
  · rw [← id0]
    exact prime0.coprime_iff_not_dvd.mp ((relatively_prime p₀ hp₀).coprime_dvd_left (Nat.minFac_dvd _))
  · intro p hp
    have nz : G p ≠ 0 := (lt_trans Nat.zero_lt_one (large p hp)).ne'
    exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd nz
      (fun {r} pr hr => unique_local hp pr hr)⟩
  · intro p hp q hq hgap
    let d := min (G p) (G q)
    have c := comparable (a := G p) (b := G q) (by have := large p hp; omega)
      (by have := large q hq; omega) (factor p hp).2 (factor p hp).1 (factor q hq).1 small_part
    have both : d ∣ G p ∧ d ∣ G q := by
      rcases c with c | c
      · simpa [d, min_eq_left (Nat.le_of_dvd (by have := large q hq; omega) c)] using
          (show G p ∣ G p ∧ G p ∣ G q from ⟨dvd_refl _, c⟩)
      · simpa [d, min_eq_right (Nat.le_of_dvd (by have := large p hp; omega) c)] using
          (show G q ∣ G p ∧ G q ∣ G q from ⟨c, dvd_refl _⟩)
    have h₁ := geometric_divides_difference both.1
    have h₂ := geometric_divides_difference both.2
    have eq : (p : ℤ) + ((q-p : ℕ) : ℤ) = q := by omega
    rw [← eq] at h₂
    exact shifted_bound (q-p) (k p) (k q) (by omega) (odd_length p) (by dsimp [k]; omega) p d h₁ h₂

end OMA.R_oeis_a401378_R2
