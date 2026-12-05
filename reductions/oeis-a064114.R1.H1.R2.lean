import OMAReductions.R_oeis_a064114_R1
import Mathlib

/-!
Odd unitary-abundant numbers with at most five distinct prime factors
are pseudoperfect. A rational product bound restricts their factorization,
and the finite certificates give subsets of proper unitary divisors.

If both 3 and 5 are absent, the product bound needs at least 18 factors.
If 7 is absent as well, the minimum is 31.
-/

namespace UnitaryWeirdBounds

open Finset ArithmeticFunction
open scoped BigOperators

private def primePrefix (floor ceil : ℕ) : Finset ℕ :=
  (Icc floor ceil).filter Nat.Prime

private theorem prefix_low {floor ceil p : ℕ} (h : p∈primePrefix floor ceil) : floor ≤ p :=
  (mem_Icc.mp (mem_filter.mp h).1).1

private theorem prefix_high {floor ceil p : ℕ} (h : p∈primePrefix floor ceil) : p ≤ ceil :=
  (mem_Icc.mp (mem_filter.mp h).1).2

private theorem outside_high {floor ceil p : ℕ} (lo : floor ≤ p) (pr : p.Prime)
    (out : p∉primePrefix floor ceil) : ceil < p :=
  lt_of_not_ge fun hi => out (mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,pr⟩)

private theorem product_parts {R : Type*} [CommMonoid R] (S L : Finset ℕ) (f : ℕ → R) :
    (∏ p ∈ S,f p)=(∏ p ∈ S\L,f p)*(∏ p ∈ S∩L,f p) := by
  rw [← prod_union (disjoint_sdiff_inter _ _),sdiff_union_inter]

private theorem count_parts (S L : Finset ℕ) (size : S.card ≤ L.card) :
    (S\L).card ≤ (L\S).card := by
  have a := card_sdiff_add_card_inter S L
  have b := card_sdiff_add_card_inter L S
  rw [inter_comm L S] at b
  omega

/-- A decreasing positive factor has largest product on the first available
    primes, provided all its values are at least one. -/
theorem decreasing_prefix_bound {floor ceil : ℕ} (f : ℕ → ℚ)
    (bounds : floor ≤ ceil)
    (dec : ∀ p q, floor ≤ p → p ≤ q → f q ≤ f p)
    (atLeastOne : ∀ p, floor ≤ p → 1 ≤ f p)
    (S : Finset ℕ) (valid : ∀ p∈S,floor ≤ p ∧ p.Prime)
    (size : S.card ≤ (primePrefix floor ceil).card) :
    (∏ p ∈ S,f p) ≤ ∏ p ∈ primePrefix floor ceil,f p := by
  let L := primePrefix floor ceil
  have smaller := count_parts S L size
  have upper : (∏ p ∈ S\L,f p) ≤ (f ceil)^(S\L).card := by
    rw [← prod_const]
    apply prod_le_prod
    · intro p hp
      exact zero_le_one.trans (atLeastOne p (valid p (mem_sdiff.mp hp).1).1)
    · intro p hp
      obtain ⟨ps,pl⟩ := mem_sdiff.mp hp
      exact dec ceil p bounds (outside_high (valid p ps).1 (valid p ps).2 pl).le
  have middle : (f ceil)^(S\L).card ≤ (f ceil)^(L\S).card :=
    pow_le_pow_right₀ (atLeastOne ceil bounds) smaller
  have lower : (f ceil)^(L\S).card ≤ ∏ p ∈ L\S,f p := by
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => zero_le_one.trans (atLeastOne ceil bounds))
    intro p hp
    have pl := (mem_sdiff.mp hp).1
    exact dec p ceil (prefix_low pl) (prefix_high pl)
  have intersect : 0 ≤ ∏ p ∈ S∩L,f p :=
    prod_nonneg fun p hp => zero_le_one.trans (atLeastOne p (valid p (mem_inter.mp hp).1).1)
  change (∏ p ∈ S,f p) ≤ ∏ p ∈ L,f p
  rw [product_parts S L f,product_parts L S f,inter_comm L S]
  exact mul_le_mul_of_nonneg_right (upper.trans (middle.trans lower)) intersect

/-- Among supports with at least a given number of primes, the initial
    segment gives a lower bound on the product of the primes. -/
theorem increasing_prefix_bound {floor ceil : ℕ} (positive : 1 ≤ ceil)
    (S : Finset ℕ) (valid : ∀ p∈S,floor ≤ p ∧ p.Prime)
    (size : (primePrefix floor ceil).card ≤ S.card) :
    (∏ p ∈ primePrefix floor ceil,p) ≤ ∏ p ∈ S,p := by
  let L := primePrefix floor ceil
  have smaller := count_parts L S size
  have upper : (∏ p ∈ L\S,p) ≤ ceil^(L\S).card := by
    rw [← prod_const]
    exact prod_le_prod' (fun p hp => prefix_high (mem_sdiff.mp hp).1)
  have middle : ceil^(L\S).card ≤ ceil^(S\L).card := pow_le_pow_right₀ positive smaller
  have lower : ceil^(S\L).card ≤ ∏ p ∈ S\L,p := by
    rw [← prod_const]
    exact prod_le_prod' (fun p hp =>
      (outside_high (valid p (mem_sdiff.mp hp).1).1 (valid p (mem_sdiff.mp hp).1).2
        (mem_sdiff.mp hp).2).le)
  change (∏ p ∈ L,p) ≤ ∏ p ∈ S,p
  rw [product_parts L S (fun p => p),product_parts S L (fun p => p),inter_comm S L]
  exact Nat.mul_le_mul_right _ (upper.trans (middle.trans lower))

/- The product formula uses the unitary-divisor bijection from @adammcarter's
   accepted Erdős 1052 reduction. -/

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

open OMA.S_oeis_a064114

private def unitFactor (n p : ℕ) : ℚ := 1 + ((p : ℚ)^n.factorization p)⁻¹

private def simpleUnitFactor (p : ℕ) : ℚ := 1+(p : ℚ)⁻¹

theorem unit_factor_ge_one (n p : ℕ) : 1 ≤ unitFactor n p := by
  unfold unitFactor
  have h : 0 ≤ ((p : ℚ)^n.factorization p)⁻¹ := by positivity
  linarith

theorem unit_factor_cap {n p e : ℕ} (ge : 2 ≤ p) (exp : e ≤ n.factorization p) :
    unitFactor n p ≤ 1+((p:ℚ)^e)⁻¹ := by
  have geR : (2:ℚ) ≤ p := by exact_mod_cast ge
  have powLe := pow_le_pow_right₀ (by linarith : (1:ℚ) ≤ p) exp
  have pos : 0 < (p : ℚ)^e := by positivity
  have pos' : 0 < (p : ℚ)^n.factorization p := pos.trans_le powLe
  have inv := (inv_le_inv₀ pos' pos).mpr powLe
  unfold unitFactor
  linarith

theorem unit_factor_eq {n p e : ℕ} (exp : n.factorization p=e) :
    unitFactor n p = 1+((p:ℚ)^e)⁻¹ := by
  rw [unitFactor,exp]

private theorem simple_unit_ge_one (p : ℕ) : 1 ≤ simpleUnitFactor p := by
  unfold simpleUnitFactor
  have pos : 0 ≤ (p:ℚ)⁻¹ := by positivity
  linarith

private theorem simple_unit_decreasing {p q : ℕ} (pPos : 0 < p) (pq : p ≤ q) :
    simpleUnitFactor q ≤ simpleUnitFactor p := by
  have pR : (0:ℚ) < p := by exact_mod_cast pPos
  have leR : (p:ℚ) ≤ q := by exact_mod_cast pq
  have inv := (inv_le_inv₀ (pR.trans_le leR) pR).mpr leR
  unfold simpleUnitFactor
  linarith

theorem usigma_eq_product {n : ℕ} (pos : 0 < n) :
    usigma n = ∏ p ∈ n.primeFactors, (1+p^n.factorization p) :=
  sum_udiv_eq_prod pos.ne'

private theorem denominator_product {n : ℕ} (pos : 0 < n) :
    ∏ p ∈ n.primeFactors,p^n.factorization p=n := by
  rw [← Nat.support_factorization,← Finsupp.prod]
  exact Nat.prod_factorization_pow_eq_self pos.ne'

theorem unitary_abundance_product {n : ℕ} (pos : 0 < n) :
    (usigma n : ℚ)/(n : ℚ)=(∏ p ∈ n.primeFactors,unitFactor n p) := by
  have num := congrArg (fun i : ℕ => (i : ℚ)) (usigma_eq_product pos)
  have den := congrArg (fun i : ℕ => (i : ℚ)) (denominator_product pos)
  push_cast at num den
  rw [num,← den,← prod_div_distrib]
  apply prod_congr rfl
  intro p h
  have pn : 0 < (p:ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
  have pnz : (p:ℚ)^n.factorization p≠0 := (pow_pos pn _).ne'
  unfold unitFactor
  field_simp
  ring

theorem two_lt_unit_product {n : ℕ} (pos : 0 < n) (abund : IsUnitaryAbundant n) :
    2 < ∏ p ∈ n.primeFactors,unitFactor n p := by
  rw [← unitary_abundance_product pos,lt_div_iff₀ (by exact_mod_cast pos)]
  exact_mod_cast abund

theorem unit_support_cap {n floor ceil : ℕ} (floorPos : 0 < floor) (bounds : floor ≤ ceil)
    (S : Finset ℕ) (sub : S ⊆ n.primeFactors)
    (good : ∀ p ∈ S, floor ≤ p) (size : S.card ≤ (primePrefix floor ceil).card) :
    (∏ p ∈ S,unitFactor n p) ≤ ∏ p ∈ primePrefix floor ceil,simpleUnitFactor p := by
  refine (prod_le_prod ?_ ?_).trans (decreasing_prefix_bound simpleUnitFactor bounds
    (fun _ _ h pq => simple_unit_decreasing (floorPos.trans_le h) pq)
    (fun p _ => simple_unit_ge_one p) S (fun p h => ⟨good p h,Nat.prime_of_mem_primeFactors (sub h)⟩) size)
  · intro p _
    exact zero_le_one.trans (unit_factor_ge_one n p)
  · intro p hp
    have pr := Nat.prime_of_mem_primeFactors (sub hp)
    have nz := (Nat.mem_primeFactors.mp (sub hp)).2.2
    have exp := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors (sub hp))
    simpa [simpleUnitFactor] using (unit_factor_cap pr.two_le exp)

theorem unitary_floor_large {n floor smallCeil largeCeil threshold : ℕ}
    (pos : 0 < n) (abund : IsUnitaryAbundant n) (floorPos : 0 < floor)
    (bounds : floor ≤ smallCeil) (ceilPos : 1 ≤ largeCeil)
    (valid : ∀ p∈n.primeFactors,floor ≤ p)
    (sizeNext : (primePrefix floor largeCeil).card=(primePrefix floor smallCeil).card+1)
    (ratio : (∏ p ∈ primePrefix floor smallCeil,simpleUnitFactor p) ≤ 2)
    (radical : threshold ≤ ∏ p ∈ primePrefix floor largeCeil,p) :
    (primePrefix floor largeCeil).card ≤ n.primeFactors.card ∧ threshold ≤ n := by
  have count : (primePrefix floor largeCeil).card ≤ n.primeFactors.card := by
    by_contra! small
    have cap := unit_support_cap floorPos bounds n.primeFactors (fun _ h => h)
      valid (by omega)
    exact (two_lt_unit_product pos abund).not_ge (cap.trans ratio)
  have minimum := increasing_prefix_bound ceilPos n.primeFactors
    (fun p h => ⟨valid p h,Nat.prime_of_mem_primeFactors h⟩) count
  have div : (∏ p ∈ n.primeFactors,p) ∣ n := by
    refine dvd_trans ?_ (dvd_of_eq (denominator_product pos))
    apply prod_dvd_prod_of_dvd
    intro p h
    have pr := Nat.prime_of_mem_primeFactors h
    have exp := pr.factorization_pos_of_dvd pos.ne' (Nat.dvd_of_mem_primeFactors h)
    exact dvd_pow_self p exp.ne'
  exact ⟨count,radical.trans (minimum.trans (Nat.le_of_dvd pos div))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem unitary_floor_seven {n : ℕ} (pos : 0 < n) (abund : IsUnitaryAbundant n)
    (valid : ∀ p ∈ n.primeFactors,7 ≤ p) :
    18 ≤ n.primeFactors.card ∧ 1357656019974967471687377449 ≤ n := by
  have checked : (primePrefix 7 73).card = 18 := by decide +kernel
  simpa only [checked] using
    (unitary_floor_large (smallCeil := 71) (largeCeil := 73) pos abund (by decide)
      (by decide) (by decide) valid (by decide +kernel) (by decide +kernel)
      (by decide +kernel : 1357656019974967471687377449 ≤ ∏ p ∈ primePrefix 7 73,p))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem unitary_floor_eleven {n : ℕ} (pos : 0 < n) (abund : IsUnitaryAbundant n)
    (valid : ∀ p ∈ n.primeFactors,11 ≤ p) :
    31 ≤ n.primeFactors.card ∧ 7105630242567996762185122555313528897845637444413640621 ≤ n := by
  have checked : (primePrefix 11 149).card = 31 := by decide +kernel
  simpa only [checked] using
    (unitary_floor_large (smallCeil := 139) (largeCeil := 149) pos abund (by decide)
      (by decide) (by decide) valid (by decide +kernel) (by decide +kernel)
      (by decide +kernel : 7105630242567996762185122555313528897845637444413640621 ≤ ∏ p ∈ primePrefix 11 149,p))

private def masks11 : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2092992517, 0, 0, 0, 2126610433, 0, 2127659011, 0, 0, 0, 2126561601,
  0, 0, 0, 0, 0, 2128650245, 0, 2128781319, 0, 0, 0, 0,
  0, 2129167616, 0, 0, 0, 2129168896, 0, 2129175040, 0, 0, 0, 2129182976,
  0, 0, 0, 0, 0, 2145943808, 0, 0, 0, 0, 0, 2145943746,
  0, 2146074627, 0, 0, 0, 0, 0, 2145956096, 0, 0, 0, 2145959969,
  0, 2145961216, 0, 0, 0, 0, 0, 2146992167, 0, 0, 0, 2147057680,
  0, 0, 0, 0, 0, 2146994184, 0, 0, 0, 0, 0, 0,
  0, 2147123207, 0, 0, 0, 2147123297, 0, 2147008516, 0, 0, 0, 2147009554,
  0, 2147012618, 0, 0, 0, 2147074128, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2147254418, 0, 0, 0, 2147319842,
  0, 0, 0, 0, 0, 2147256392, 0, 2147262467, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2147266597, 0, 2147262603, 0, 0, 0, 0,
  0, 2147270695, 0, 0, 0, 0, 0, 2147274773, 0, 0, 0, 2147385602,
  0, 2147385392, 0, 0, 0, 2147386369, 0, 0, 0, 0, 0, 2147389472,
  0, 2147385488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147387653,
  0, 2147450882, 0, 0, 0, 2147450917, 0, 2147393552, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2147397890, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2147401744, 0, 2147401760, 0, 0, 0, 2147402050,
  0, 2147402769, 0, 0, 0, 2147406082, 0, 0, 0, 0, 0, 2147401904,
  0, 2147401936, 0, 0, 0, 0, 0, 2147403810, 0, 0, 0, 2147404101,
  0, 0, 0, 0, 0, 2147409968, 0, 0, 0, 0, 0, 2147467330,
  0, 0, 0, 0, 0, 2147468299, 0, 2147471367, 0, 0, 0, 0,
  0, 2147467653, 0, 0, 0, 2147467461, 0, 2147467466, 0, 0, 0, 0,
  0, 2147469361, 0, 0, 0, 2147469386, 0, 0, 0, 0, 0, 2147475481,
  0, 0, 0, 0, 0, 0, 0, 2147476489, 0, 0, 0, 2147479562,
  0, 2147479591, 0, 0, 0, 2147475620, 0, 0, 0, 0, 0, 2147476624,
  0, 0, 0, 0, 0, 0, 0, 2147477576, 0, 0, 0, 0,
  0, 2147481607, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147477701,
  0, 2147477706, 0, 0, 0, 2147481728, 0, 0, 0, 0, 0, 2147481793,
  0, 2147481813, 0, 0, 0, 0, 0, 2147482801, 0, 0, 0, 0,
  0, 2147482855, 0, 0, 0, 2147483360, 0, 2147483617, 0, 0, 0, 2147483642
]

private def masks13 : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2128646149, 0, 2126563338, 0, 0, 0, 2128921091,
  0, 0, 0, 0, 0, 2130231361, 0, 2129191042, 0, 0, 0, 0,
  0, 2145968897, 0, 0, 0, 2147271681, 0, 2147020807, 0, 0, 0, 2147279875,
  0, 0, 0, 0, 0, 2147281541, 0, 0, 0, 0, 0, 2147416961,
  0, 2147483008, 0, 0
]

private def masks17 : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2145444097, 0, 0, 0, 2147017744,
  0, 0, 0, 0, 0, 2147482756, 0
]

private def masks19 : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147285521,
  0, 0
]

private def maskFor (s q : ℕ) : ℕ :=
  (match s with | 11 => masks11 | 13 => masks13 | 17 => masks17 | 19 => masks19 | _ => #[])[q]?.getD 0

private def candidateDivisors (s q : ℕ) : List ℕ :=
  ([3,5,7,s,q] : List ℕ).foldl (fun ds p => ds ++ ds.map (p * ·)) [1]

private def representedDivisors (s q : ℕ) : List ℕ :=
  (List.range 31).filterMap fun i =>
    if (maskFor s q).testBit i then (candidateDivisors s q)[i]? else none

private def certificateValid (s q : ℕ) : Prop :=
  let W := representedDivisors s q
  let n := 105*s*q
  W.Nodup ∧ W.sum=n ∧ ∀ d∈W,d<n ∧ d∣n ∧ d.Coprime (n/d)

private instance (s q : ℕ) : Decidable (certificateValid s q) := by
  unfold certificateValid
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_0 :
    ∀ r : Fin 16, 0+r.val < 384 → 11 < 0+r.val →
      (0+r.val) % 2=1 → (0+r.val).Coprime (105*11) →
      certificateValid 11 (0+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_1 :
    ∀ r : Fin 16, 16+r.val < 384 → 11 < 16+r.val →
      (16+r.val) % 2=1 → (16+r.val).Coprime (105*11) →
      certificateValid 11 (16+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_2 :
    ∀ r : Fin 16, 32+r.val < 384 → 11 < 32+r.val →
      (32+r.val) % 2=1 → (32+r.val).Coprime (105*11) →
      certificateValid 11 (32+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_3 :
    ∀ r : Fin 16, 48+r.val < 384 → 11 < 48+r.val →
      (48+r.val) % 2=1 → (48+r.val).Coprime (105*11) →
      certificateValid 11 (48+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_4 :
    ∀ r : Fin 16, 64+r.val < 384 → 11 < 64+r.val →
      (64+r.val) % 2=1 → (64+r.val).Coprime (105*11) →
      certificateValid 11 (64+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_5 :
    ∀ r : Fin 16, 80+r.val < 384 → 11 < 80+r.val →
      (80+r.val) % 2=1 → (80+r.val).Coprime (105*11) →
      certificateValid 11 (80+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_6 :
    ∀ r : Fin 16, 96+r.val < 384 → 11 < 96+r.val →
      (96+r.val) % 2=1 → (96+r.val).Coprime (105*11) →
      certificateValid 11 (96+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_7 :
    ∀ r : Fin 16, 112+r.val < 384 → 11 < 112+r.val →
      (112+r.val) % 2=1 → (112+r.val).Coprime (105*11) →
      certificateValid 11 (112+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_8 :
    ∀ r : Fin 16, 128+r.val < 384 → 11 < 128+r.val →
      (128+r.val) % 2=1 → (128+r.val).Coprime (105*11) →
      certificateValid 11 (128+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_9 :
    ∀ r : Fin 16, 144+r.val < 384 → 11 < 144+r.val →
      (144+r.val) % 2=1 → (144+r.val).Coprime (105*11) →
      certificateValid 11 (144+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_10 :
    ∀ r : Fin 16, 160+r.val < 384 → 11 < 160+r.val →
      (160+r.val) % 2=1 → (160+r.val).Coprime (105*11) →
      certificateValid 11 (160+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_11 :
    ∀ r : Fin 16, 176+r.val < 384 → 11 < 176+r.val →
      (176+r.val) % 2=1 → (176+r.val).Coprime (105*11) →
      certificateValid 11 (176+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_12 :
    ∀ r : Fin 16, 192+r.val < 384 → 11 < 192+r.val →
      (192+r.val) % 2=1 → (192+r.val).Coprime (105*11) →
      certificateValid 11 (192+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_13 :
    ∀ r : Fin 16, 208+r.val < 384 → 11 < 208+r.val →
      (208+r.val) % 2=1 → (208+r.val).Coprime (105*11) →
      certificateValid 11 (208+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_14 :
    ∀ r : Fin 16, 224+r.val < 384 → 11 < 224+r.val →
      (224+r.val) % 2=1 → (224+r.val).Coprime (105*11) →
      certificateValid 11 (224+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_15 :
    ∀ r : Fin 16, 240+r.val < 384 → 11 < 240+r.val →
      (240+r.val) % 2=1 → (240+r.val).Coprime (105*11) →
      certificateValid 11 (240+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_16 :
    ∀ r : Fin 16, 256+r.val < 384 → 11 < 256+r.val →
      (256+r.val) % 2=1 → (256+r.val).Coprime (105*11) →
      certificateValid 11 (256+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_17 :
    ∀ r : Fin 16, 272+r.val < 384 → 11 < 272+r.val →
      (272+r.val) % 2=1 → (272+r.val).Coprime (105*11) →
      certificateValid 11 (272+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_18 :
    ∀ r : Fin 16, 288+r.val < 384 → 11 < 288+r.val →
      (288+r.val) % 2=1 → (288+r.val).Coprime (105*11) →
      certificateValid 11 (288+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_19 :
    ∀ r : Fin 16, 304+r.val < 384 → 11 < 304+r.val →
      (304+r.val) % 2=1 → (304+r.val).Coprime (105*11) →
      certificateValid 11 (304+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_20 :
    ∀ r : Fin 16, 320+r.val < 384 → 11 < 320+r.val →
      (320+r.val) % 2=1 → (320+r.val).Coprime (105*11) →
      certificateValid 11 (320+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_21 :
    ∀ r : Fin 16, 336+r.val < 384 → 11 < 336+r.val →
      (336+r.val) % 2=1 → (336+r.val).Coprime (105*11) →
      certificateValid 11 (336+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_22 :
    ∀ r : Fin 16, 352+r.val < 384 → 11 < 352+r.val →
      (352+r.val) % 2=1 → (352+r.val).Coprime (105*11) →
      certificateValid 11 (352+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_eleven_23 :
    ∀ r : Fin 16, 368+r.val < 384 → 11 < 368+r.val →
      (368+r.val) % 2=1 → (368+r.val).Coprime (105*11) →
      certificateValid 11 (368+r.val) := by decide +kernel

theorem certificate_eleven (q : Fin 384) (lo : 11 < q.val)
    (odd : q.val%2=1) (cop : q.val.Coprime (105*11)) : certificateValid 11 q.val := by
  let b := q.val/16
  let r : Fin 16 := ⟨q.val%16,Nat.mod_lt _ (by decide)⟩
  have orig := q.isLt
  have same : 16*b+r.val=q.val := by
    dsimp [b,r]
    have sec := Nat.mod_add_div q.val 16
    omega
  have bound : b < 24 := by omega
  interval_cases b
  · have eq : 0+r.val=q.val := by omega
    have chk := cert_eleven_0 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 16+r.val=q.val := by omega
    have chk := cert_eleven_1 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 32+r.val=q.val := by omega
    have chk := cert_eleven_2 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 48+r.val=q.val := by omega
    have chk := cert_eleven_3 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 64+r.val=q.val := by omega
    have chk := cert_eleven_4 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 80+r.val=q.val := by omega
    have chk := cert_eleven_5 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 96+r.val=q.val := by omega
    have chk := cert_eleven_6 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 112+r.val=q.val := by omega
    have chk := cert_eleven_7 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 128+r.val=q.val := by omega
    have chk := cert_eleven_8 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 144+r.val=q.val := by omega
    have chk := cert_eleven_9 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 160+r.val=q.val := by omega
    have chk := cert_eleven_10 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 176+r.val=q.val := by omega
    have chk := cert_eleven_11 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 192+r.val=q.val := by omega
    have chk := cert_eleven_12 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 208+r.val=q.val := by omega
    have chk := cert_eleven_13 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 224+r.val=q.val := by omega
    have chk := cert_eleven_14 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 240+r.val=q.val := by omega
    have chk := cert_eleven_15 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 256+r.val=q.val := by omega
    have chk := cert_eleven_16 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 272+r.val=q.val := by omega
    have chk := cert_eleven_17 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 288+r.val=q.val := by omega
    have chk := cert_eleven_18 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 304+r.val=q.val := by omega
    have chk := cert_eleven_19 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 320+r.val=q.val := by omega
    have chk := cert_eleven_20 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 336+r.val=q.val := by omega
    have chk := cert_eleven_21 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 352+r.val=q.val := by omega
    have chk := cert_eleven_22 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 368+r.val=q.val := by omega
    have chk := cert_eleven_23 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_thirteen_0 :
    ∀ r : Fin 16, 0+r.val < 64 → 13 < 0+r.val →
      (0+r.val) % 2=1 → (0+r.val).Coprime (105*13) →
      certificateValid 13 (0+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_thirteen_1 :
    ∀ r : Fin 16, 16+r.val < 64 → 13 < 16+r.val →
      (16+r.val) % 2=1 → (16+r.val).Coprime (105*13) →
      certificateValid 13 (16+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_thirteen_2 :
    ∀ r : Fin 16, 32+r.val < 64 → 13 < 32+r.val →
      (32+r.val) % 2=1 → (32+r.val).Coprime (105*13) →
      certificateValid 13 (32+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_thirteen_3 :
    ∀ r : Fin 16, 48+r.val < 64 → 13 < 48+r.val →
      (48+r.val) % 2=1 → (48+r.val).Coprime (105*13) →
      certificateValid 13 (48+r.val) := by decide +kernel

theorem certificate_thirteen (q : Fin 64) (lo : 13 < q.val)
    (odd : q.val%2=1) (cop : q.val.Coprime (105*13)) : certificateValid 13 q.val := by
  let b := q.val/16
  let r : Fin 16 := ⟨q.val%16,Nat.mod_lt _ (by decide)⟩
  have orig := q.isLt
  have same : 16*b+r.val=q.val := by
    dsimp [b,r]
    have sec := Nat.mod_add_div q.val 16
    omega
  have bound : b < 4 := by omega
  interval_cases b
  · have eq : 0+r.val=q.val := by omega
    have chk := cert_thirteen_0 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 16+r.val=q.val := by omega
    have chk := cert_thirteen_1 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 32+r.val=q.val := by omega
    have chk := cert_thirteen_2 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 48+r.val=q.val := by omega
    have chk := cert_thirteen_3 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_seventeen_0 :
    ∀ r : Fin 16, 0+r.val < 31 → 17 < 0+r.val →
      (0+r.val) % 2=1 → (0+r.val).Coprime (105*17) →
      certificateValid 17 (0+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_seventeen_1 :
    ∀ r : Fin 16, 16+r.val < 31 → 17 < 16+r.val →
      (16+r.val) % 2=1 → (16+r.val).Coprime (105*17) →
      certificateValid 17 (16+r.val) := by decide +kernel

theorem certificate_seventeen (q : Fin 31) (lo : 17 < q.val)
    (odd : q.val%2=1) (cop : q.val.Coprime (105*17)) : certificateValid 17 q.val := by
  let b := q.val/16
  let r : Fin 16 := ⟨q.val%16,Nat.mod_lt _ (by decide)⟩
  have orig := q.isLt
  have same : 16*b+r.val=q.val := by
    dsimp [b,r]
    have sec := Nat.mod_add_div q.val 16
    omega
  have bound : b < 2 := by omega
  interval_cases b
  · have eq : 0+r.val=q.val := by omega
    have chk := cert_seventeen_0 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 16+r.val=q.val := by omega
    have chk := cert_seventeen_1 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_nineteen_0 :
    ∀ r : Fin 16, 0+r.val < 26 → 19 < 0+r.val →
      (0+r.val) % 2=1 → (0+r.val).Coprime (105*19) →
      certificateValid 19 (0+r.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert_nineteen_1 :
    ∀ r : Fin 16, 16+r.val < 26 → 19 < 16+r.val →
      (16+r.val) % 2=1 → (16+r.val).Coprime (105*19) →
      certificateValid 19 (16+r.val) := by decide +kernel

theorem certificate_nineteen (q : Fin 26) (lo : 19 < q.val)
    (odd : q.val%2=1) (cop : q.val.Coprime (105*19)) : certificateValid 19 q.val := by
  let b := q.val/16
  let r : Fin 16 := ⟨q.val%16,Nat.mod_lt _ (by decide)⟩
  have orig := q.isLt
  have same : 16*b+r.val=q.val := by
    dsimp [b,r]
    have sec := Nat.mod_add_div q.val 16
    omega
  have bound : b < 2 := by omega
  interval_cases b
  · have eq : 0+r.val=q.val := by omega
    have chk := cert_nineteen_0 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk
  · have eq : 16+r.val=q.val := by omega
    have chk := cert_nineteen_1 r (by rw [eq]; exact orig) (by rw [eq]; exact lo)
      (by rw [eq]; exact odd) (by rw [eq]; exact cop)
    rwa [eq] at chk

theorem pseudoperfect_of_certificate {s q : ℕ} (pos : 0 < 105*s*q)
    (proof : certificateValid s q) : IsUnitaryPseudoperfect (105*s*q) := by
  let W := representedDivisors s q
  obtain ⟨nodup,total,proper⟩ := proof
  refine ⟨W.toFinset,?_,?_⟩
  · intro d hd
    obtain ⟨lt,dv,co⟩ := proper d (List.mem_toFinset.mp hd)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv,pos.ne'⟩,co⟩,lt⟩
  · simpa using (List.sum_toFinset id nodup).trans (by simpa using total)

theorem force_simple_factor {n r capAbsent capRepeated : ℕ} (S : Finset ℕ) (w : ℚ)
    (pos : 0 < n) (r2 : 2 ≤ r) (wPos : 0 ≤ w)
    (sub : S ⊆ n.primeFactors) (low : ∀ p ∈ S,r ≤ p)
    (above : 2 < w*(∏ p ∈ S,unitFactor n p))
    (sizeAbsent : S.card ≤ (primePrefix (r+1) capAbsent).card)
    (sizeRepeated : S.card ≤ (primePrefix (r+1) capRepeated).card+1)
    (boundAbsent : r+1 ≤ capAbsent) (boundRepeated : r+1 ≤ capRepeated)
    (certAbsent : w*(∏ p ∈ primePrefix (r+1) capAbsent,simpleUnitFactor p) ≤ 2)
    (certRepeated : w*(1+((r:ℚ)^2)⁻¹)*
      (∏ p ∈ primePrefix (r+1) capRepeated,simpleUnitFactor p) ≤ 2) :
    r∈S ∧ n.factorization r=1 := by
  have inSet : r∈S := by
    by_contra outside
    have next : ∀ p∈S,r+1 ≤ p := by
      intro p hp
      have large := low p hp
      have ne : p≠r := fun eq => outside (eq ▸ hp)
      omega
    have capped := unit_support_cap (Nat.succ_pos r) boundAbsent S sub next sizeAbsent
    exact (above.trans_le ((mul_le_mul_of_nonneg_left capped wPos).trans certAbsent)).false
  refine ⟨inSet,?_⟩
  have rn := sub inSet
  have pr := Nat.prime_of_mem_primeFactors rn
  have epos := pr.factorization_pos_of_dvd pos.ne' (Nat.dvd_of_mem_primeFactors rn)
  by_contra wrong
  have h2 : 2 ≤ n.factorization r := by omega
  have source := unit_factor_cap r2 h2
  have rest : S.erase r ⊆ n.primeFactors := fun _ mem => sub (mem_of_mem_erase mem)
  have next : ∀ p∈S.erase r,r+1 ≤ p := by
    intro p hp
    have pm := (mem_erase.mp hp)
    have le := low p pm.2
    omega
  have count : (S.erase r).card ≤ (primePrefix (r+1) capRepeated).card := by
    rw [card_erase_of_mem inSet]
    omega
  have capped := unit_support_cap (Nat.succ_pos r) boundRepeated (S.erase r) rest next count
  have nonneg1 : 0 ≤ ∏ p ∈ S.erase r,unitFactor n p :=
    prod_nonneg fun p _ => zero_le_one.trans (unit_factor_ge_one n p)
  have nonneg2 : 0 ≤ w*(1+((r:ℚ)^2)⁻¹) := by positivity
  have compare := mul_le_mul (mul_le_mul_of_nonneg_left source wPos) capped nonneg1 nonneg2
  rw [← mul_prod_erase S (fun p => unitFactor n p) inSet,← mul_assoc] at above
  exact (above.trans_le (compare.trans certRepeated)).false

theorem two_support_ordered (S : Finset ℕ) (size : S.card=2) :
    ∃ s t : ℕ, s < t ∧ s∈S ∧ t∈S ∧ S={s,t} := by
  obtain ⟨s,t,ne,eq⟩ := card_eq_two.mp size
  rcases lt_or_gt_of_ne ne with before | after
  · exact ⟨s,t,before,by rw [eq]; simp,by rw [eq]; simp,eq⟩
  · exact ⟨t,s,after,by rw [eq]; simp,by rw [eq]; simp,by ext p; simp [eq,or_comm]⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem odd_small_support_factors {n : ℕ} (pos : 0 < n) (noTwo : ¬ 2∣n)
    (abund : IsUnitaryAbundant n) (small : n.primeFactors.card ≤ 5) :
    ∃ s t : ℕ, (s=11 ∨ s=13 ∨ s=17 ∨ s=19) ∧ s<t ∧ t.Prime ∧
      0 < n.factorization t ∧ Odd t ∧ n=105*s*t^n.factorization t ∧
      usigma n=192*(s+1)*(t^n.factorization t+1) := by
  classical
  let P := n.primeFactors
  let S3 := P.erase 3
  let S5 := S3.erase 5
  let S7 := S5.erase 7
  have Psub : P ⊆ n.primeFactors := fun _ h => h
  have S3sub : S3 ⊆ n.primeFactors := fun _ h => mem_of_mem_erase h
  have S5sub : S5 ⊆ n.primeFactors := fun _ h => S3sub (mem_of_mem_erase h)
  have S7sub : S7 ⊆ n.primeFactors := fun _ h => S5sub (mem_of_mem_erase h)
  have oddP (p : ℕ) (hp : p ∈ P) : Odd p :=
    (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two
      (fun eq => noTwo (eq ▸ Nat.dvd_of_mem_primeFactors hp))
  have Plow (p : ℕ) (hp : p∈P) : 3 ≤ p := by
    have h := Nat.odd_iff.mp (oddP p hp)
    have p2 := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have S3low (p : ℕ) (hp : p∈S3) : 5 ≤ p := by
    have mem := mem_erase.mp hp
    have h := Nat.odd_iff.mp (oddP p mem.2)
    have low := Plow p mem.2
    omega
  have S5low (p : ℕ) (hp : p∈S5) : 7 ≤ p := by
    have mem := mem_erase.mp hp
    have h := Nat.odd_iff.mp (oddP p (S3sub mem.2))
    have low := S3low p mem.2
    omega
  have S7low (p : ℕ) (hp : p∈S7) : 11 ≤ p := by
    have mem := mem_erase.mp hp
    have h := Nat.odd_iff.mp (oddP p (S5sub mem.2))
    have low := S5low p mem.2
    have p9 : p≠9 := fun h => (by decide : ¬Nat.Prime 9)
      (h ▸ Nat.prime_of_mem_primeFactors (S5sub mem.2))
    omega
  have gt : 2 < ∏ p∈P,unitFactor n p := two_lt_unit_product pos abund
  have gt0 : 2 < (1:ℚ)*(∏ p∈P,unitFactor n p) := by simpa only [one_mul] using gt
  have as33 : (primePrefix 4 17).card=5 := by decide +kernel
  have rs33 : (primePrefix 4 13).card=4 := by decide +kernel
  have pCard : P.card ≤ 5 := small
  obtain ⟨mem3,e3⟩ := force_simple_factor (r := 3) (capAbsent := 17)
    (capRepeated := 13) P 1 pos (by decide) (by norm_num) Psub Plow gt0
    (by change P.card ≤ (primePrefix 4 17).card; rwa [as33])
    (by change P.card ≤ (primePrefix 4 13).card+1; rw [rs33]; exact pCard)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have c3 : S3.card ≤ 4 := by
    change (P.erase 3).card ≤ 4
    rw [card_erase_of_mem mem3]
    omega
  have f3 : unitFactor n 3=4/3 := by norm_num [unitFactor,e3]
  have gt3 : 2 < (4/3:ℚ)*(∏ p∈S3,unitFactor n p) := by
    rw [← mul_prod_erase P _ mem3,f3] at gt
    exact gt
  have as55 : (primePrefix 6 17).card=4 := by decide +kernel
  have rs55 : (primePrefix 6 13).card=3 := by decide +kernel
  obtain ⟨mem5,e5⟩ := force_simple_factor (r := 5) (capAbsent := 17)
    (capRepeated := 13) S3 (4/3) pos (by decide) (by norm_num) S3sub S3low gt3
    (by change S3.card ≤ (primePrefix 6 17).card; rwa [as55])
    (by change S3.card ≤ (primePrefix 6 13).card+1; rw [rs55]; exact c3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have c5 : S5.card ≤ 3 := by
    change (S3.erase 5).card ≤ 3
    rw [card_erase_of_mem mem5]
    omega
  have f5 : unitFactor n 5=6/5 := by norm_num [unitFactor,e5]
  have gt5 : 2 < (8/5:ℚ)*(∏ p∈S5,unitFactor n p) := by
    rw [← mul_prod_erase S3 _ mem5,f5,← mul_assoc] at gt3
    norm_num at gt3
    exact gt3
  have as77 : (primePrefix 8 17).card=3 := by decide +kernel
  have rs77 : (primePrefix 8 13).card=2 := by decide +kernel
  obtain ⟨mem7,e7⟩ := force_simple_factor (r := 7) (capAbsent := 17)
    (capRepeated := 13) S5 (8/5) pos (by decide) (by norm_num) S5sub S5low gt5
    (by change S5.card ≤ (primePrefix 8 17).card; rwa [as77])
    (by change S5.card ≤ (primePrefix 8 13).card+1; rw [rs77]; exact c5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have c7 : S7.card ≤ 2 := by
    change (S5.erase 7).card ≤ 2
    rw [card_erase_of_mem mem7]
    omega
  have f7 : unitFactor n 7=8/7 := by norm_num [unitFactor,e7]
  have gt7 : 2 < (64/35:ℚ)*(∏ p∈S7,unitFactor n p) := by
    rw [← mul_prod_erase S5 _ mem7,f7,← mul_assoc] at gt5
    norm_num at gt5
    exact gt5
  have count : S7.card=2 := by
    by_contra h
    have one : S7.card ≤ 1 := by omega
    have prefixCard : (primePrefix 11 11).card=1 := by decide +kernel
    have cap := unit_support_cap (by decide : 0 < 11) (by decide : 11 ≤ 11)
      S7 S7sub S7low (by omega : S7.card ≤ (primePrefix 11 11).card)
    have bound : (64/35:ℚ)*(∏ p ∈ primePrefix 11 11,simpleUnitFactor p) ≤ 2 := by decide +kernel
    exact (gt7.trans_le ((mul_le_mul_of_nonneg_left cap (by norm_num)).trans bound)).false
  obtain ⟨s,t,ordered,ss,ts,shape⟩ := two_support_ordered S7 count
  have ssN := S7sub ss
  have tsN := S7sub ts
  have sp := Nat.prime_of_mem_primeFactors ssN
  have tp := Nat.prime_of_mem_primeFactors tsN
  have sGe := S7low s ss
  have tGe : 13 ≤ t := by
    have parity := Nat.odd_iff.mp (oddP t tsN)
    omega
  have tsPos := tp.factorization_pos_of_dvd pos.ne' (Nat.dvd_of_mem_primeFactors tsN)
  have sSmall : s < 23 := by
    by_contra! sBig
    have both (p : ℕ) (h : p∈S7) : 23 ≤ p := by
      rw [shape] at h
      rcases mem_insert.mp h with eq | eq
      · exact eq.symm ▸ sBig
      · have eq' := mem_singleton.mp eq
        omega
    have pct : (primePrefix 23 29).card=2 := by decide +kernel
    have cap := unit_support_cap (by decide : 0 < 23) (by decide : 23 ≤ 29)
      S7 S7sub both (by omega : S7.card ≤ (primePrefix 23 29).card)
    have bound : (64/35:ℚ)*(∏ p ∈ primePrefix 23 29,simpleUnitFactor p) ≤ 2 := by decide +kernel
    exact (gt7.trans_le ((mul_le_mul_of_nonneg_left cap (by norm_num)).trans bound)).false
  have possible : s=11 ∨ s=13 ∨ s=17 ∨ s=19 := by
    have check : ∀ i : Fin 23, 11 ≤ i.val → i.val.Prime →
        i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 := by decide +kernel
    exact check ⟨s,sSmall⟩ sGe sp
  have prodTwo (f : ℕ → ℚ) : (∏ p ∈ S7,f p)=f s*f t := by
    rw [shape,prod_insert (by simpa using ordered.ne),prod_singleton]
  have eS : n.factorization s=1 := by
    by_contra wrong
    have posS := sp.factorization_pos_of_dvd pos.ne' (Nat.dvd_of_mem_primeFactors ssN)
    have big : 2 ≤ n.factorization s := by omega
    have capS := unit_factor_cap sp.two_le big
    have powOrder : (11:ℚ)^2 ≤ (s:ℚ)^2 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast sGe) 2
    have inv := (inv_le_inv₀ ((by norm_num : 0 < (11:ℚ)^2).trans_le powOrder)
      (by norm_num)).mpr powOrder
    have smallS : unitFactor n s ≤ 1+((11:ℚ)^2)⁻¹ := capS.trans (by linarith)
    have capT := unit_factor_cap tp.two_le tsPos
    have smallT : unitFactor n t ≤ simpleUnitFactor 13 :=
      (show unitFactor n t ≤ simpleUnitFactor t by simpa [simpleUnitFactor] using capT).trans
        (simple_unit_decreasing (by decide) tGe)
    have bound := mul_le_mul smallS smallT
      (zero_le_one.trans (unit_factor_ge_one n t)) (by positivity)
    have weighted := mul_le_mul_of_nonneg_left bound (by norm_num : 0 ≤ (64/35:ℚ))
    rw [prodTwo] at gt7
    have cap : (64/35:ℚ)*((1+((11:ℚ)^2)⁻¹)*simpleUnitFactor 13) ≤ 2 := by decide +kernel
    exact (gt7.trans_le (weighted.trans cap)).false
  have expand (f : ℕ → ℕ) :
      (∏ p ∈ P,f p)=f 3*f 5*f 7*f s*f t := by
    rw [← mul_prod_erase P f mem3,← mul_prod_erase S3 f mem5,← mul_prod_erase S5 f mem7]
    have tail : (∏ p ∈ S7,f p)=f s*f t := by
      rw [shape,prod_insert (by simpa using ordered.ne),prod_singleton]
    rw [tail]
    ring
  have value : n=105*s*t^n.factorization t := by
    have E := expand (fun p => p^n.factorization p)
    rw [denominator_product pos] at E
    simpa [e3,e5,e7,eS,Nat.mul_assoc] using E
  have sum : usigma n=192*(s+1)*(t^n.factorization t+1) := by
    have E := expand (fun p => 1+p^n.factorization p)
    rw [← usigma_eq_product pos] at E
    simp only [e3,e5,e7,eS,pow_one] at E
    convert E using 1
    ring
  exact ⟨s,t,possible,ordered,tp,tsPos,oddP t tsN,value,sum⟩

theorem odd_small_support_pseudoperfect {n : ℕ} (pos : 0 < n) (noTwo : ¬ 2∣n)
    (abund : IsUnitaryAbundant n) (small : n.primeFactors.card ≤ 5) :
    IsUnitaryPseudoperfect n := by
  obtain ⟨s,t,choices,st,tp,exp,oddT,value,sum⟩ :=
    odd_small_support_factors pos noTwo abund small
  let q := t^n.factorization t
  have qGe : t ≤ q :=
    Nat.le_of_dvd (pow_pos tp.pos _) (dvd_pow_self _ exp.ne')
  have qOdd : q % 2=1 := Nat.odd_iff.mp oddT.pow
  have largeS : 11 ≤ s := by
    rcases choices with s11 | s13 | s17 | s19 <;> omega
  have cop : q.Coprime (105*s) := by
    apply Nat.Coprime.pow_left
    apply (tp.coprime_iff_not_dvd).mpr
    intro hd
    rcases tp.dvd_mul.mp hd with head | tail
    · change t∣3*5*7 at head
      rcases tp.dvd_mul.mp head with left | seven
      · rcases tp.dvd_mul.mp left with three | five
        · have le := Nat.le_of_dvd (by decide : 0 < 3) three
          omega
        · have le := Nat.le_of_dvd (by decide : 0 < 5) five
          omega
      · have le := Nat.le_of_dvd (by decide : 0 < 7) seven
        omega
    · have le := Nat.le_of_dvd (by omega : 0 < s) tail
      omega
  have nEq : n=105*s*q := value
  have qSigma : usigma n=192*(s+1)*(q+1) := sum
  unfold IsUnitaryAbundant at abund
  rw [qSigma,nEq] at abund
  have eqnPos : 0 < 105*s*q := nEq ▸ pos
  rw [nEq]
  rcases choices with s11 | s13 | s17 | s19
  · subst s
    have h : q < 384 := by norm_num at abund; omega
    exact pseudoperfect_of_certificate eqnPos (certificate_eleven ⟨q,h⟩ (st.trans_le qGe) qOdd cop)
  · subst s
    have h : q < 64 := by norm_num at abund; omega
    exact pseudoperfect_of_certificate eqnPos (certificate_thirteen ⟨q,h⟩ (st.trans_le qGe) qOdd cop)
  · subst s
    have h : q < 31 := by norm_num at abund; omega
    exact pseudoperfect_of_certificate eqnPos (certificate_seventeen ⟨q,h⟩ (st.trans_le qGe) qOdd cop)
  · subst s
    have h : q < 26 := by norm_num at abund; omega
    exact pseudoperfect_of_certificate eqnPos (certificate_nineteen ⟨q,h⟩ (st.trans_le qGe) qOdd cop)

end UnitaryWeirdBounds

namespace OMA.R_oeis_a064114_R1_H1_R2

open OMA.S_oeis_a064114 UnitaryWeirdBounds

/-- The remaining small-prime branch needs at least six distinct prime
    factors. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 2 ∣ n → IsUnitaryAbundant n →
    (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →
    6 ≤ n.primeFactors.card → (3 ∣ n ∨ 5 ∣ n) → IsUnitaryPseudoperfect n

/-- Without 3 or 5, every candidate has at least eighteen distinct prime
    factors. Excluding 7 as well raises the minimum to thirty-one. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 2 ∣ n → IsUnitaryAbundant n →
    (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →
    (∀ p ∈ n.primeFactors, 7 ≤ p) →
    18 ≤ n.primeFactors.card → 1357656019974967471687377449 ≤ n →
    ((∀ p ∈ n.primeFactors, 11 ≤ p) →
      31 ≤ n.primeFactors.card ∧
        7105630242567996762185122555313528897845637444413640621 ≤ n) →
    IsUnitaryPseudoperfect n

theorem main : H1 → H2 → OMA.R_oeis_a064114_R1.H1 := by
  intro low high n pos noTwo abundant primitive
  by_cases small : n.primeFactors.card ≤ 5
  · exact odd_small_support_pseudoperfect pos noTwo abundant small
  by_cases hasSmall : 3 ∣ n ∨ 5 ∣ n
  · exact low n pos noTwo abundant primitive (by omega) hasSmall
  have floor : ∀ p∈n.primeFactors,7 ≤ p := by
    intro p mem
    have prime := Nat.prime_of_mem_primeFactors mem
    have div := Nat.dvd_of_mem_primeFactors mem
    by_contra! lt
    have ge := prime.two_le
    interval_cases p
    · exact noTwo div
    · exact hasSmall (Or.inl div)
    · exact (by decide : ¬ Nat.Prime 4) prime
    · exact hasSmall (Or.inr div)
    · exact (by decide : ¬ Nat.Prime 6) prime
  obtain ⟨support,value⟩ := unitary_floor_seven pos abundant floor
  exact high n pos noTwo abundant primitive floor support value
    (fun higher => unitary_floor_eleven pos abundant higher)

end OMA.R_oeis_a064114_R1_H1_R2
