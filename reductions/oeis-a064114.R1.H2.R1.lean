import OMAReductions.R_oeis_a064114_R1
import Mathlib

/-!
An even unitary-abundant integer with at most four distinct prime factors,
no factor 5, and no unitary divisor 6 is pseudoperfect. Rational product
bounds leave only nine integers; their divisor subsets are checked in Lean.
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

theorem single_remaining_factor {n : ℕ} (S : Finset ℕ) (w : ℚ)
    (size : S.card ≤ 1) (cap : w ≤ 2) (large : 2 < w*∏ p∈S,unitFactor n p) :
    ∃ p, S={p} ∧ p∈S := by
  have nonempty : S.Nonempty := by
    by_contra notNonempty
    have empty := Finset.not_nonempty_iff_eq_empty.mp notNonempty
    simp [empty] at large
    exact large.not_ge cap
  have card : S.card=1 := by
    have pos := card_pos.mpr nonempty
    omega
  obtain ⟨p,eq⟩ := card_eq_one.mp card
  exact ⟨p,eq,by rw [eq]; simp⟩

theorem cap_third_power {n : ℕ} (pos : 0 < n) (S : Finset ℕ) (size : S.card ≤ 3)
    (sub : S ⊆ n.primeFactors)
    (next : ∀ p∈S.erase 3,7 ≤ p) :
    (∏ p ∈ S,unitFactor n p) ≤ (4/3:ℚ)*(∏ p∈primePrefix 7 11,simpleUnitFactor p) := by
  by_cases isThree : 3∈S
  · have Ssmall : (S.erase 3).card ≤ 2 := by rw [card_erase_of_mem isThree]; omega
    have prefixCount : (primePrefix 7 11).card=2 := by decide +kernel
    have cap := unit_support_cap (by decide : 0 < 7) (by decide : 7 ≤ 11) (S.erase 3)
      (fun _ h => sub (mem_of_mem_erase h)) next (by omega)
    have power := Nat.prime_three.factorization_pos_of_dvd pos.ne' (Nat.dvd_of_mem_primeFactors (sub isThree))
    have coef : unitFactor n 3 ≤ (4/3:ℚ) := by
      have t := unit_factor_cap (by decide : 2 ≤ 3) power
      norm_num at t
      exact t
    have nonneg : 0 ≤ ∏ p∈S.erase 3,unitFactor n p :=
      prod_nonneg fun p _ => zero_le_one.trans (unit_factor_ge_one n p)
    rw [← mul_prod_erase S _ isThree]
    exact mul_le_mul coef cap nonneg (by norm_num)
  · have cut : ∀ p∈S,7 ≤ p := by
      intro p hp
      exact next p (mem_erase.mpr ⟨fun eq => isThree (eq ▸ hp),hp⟩)
    have prefixCount : (primePrefix 7 13).card=3 := by decide +kernel
    exact (unit_support_cap (by decide : 0 < 7) (by decide : 7 ≤ 13) S sub cut (by omega)).trans
      (by decide +kernel)

private theorem cap_without_three {n : ℕ} (S : Finset ℕ) (size : S.card ≤ 3)
    (sub : S ⊆ n.primeFactors) (valid : ∀ p∈S,7 ≤ p) :
    (∏ p∈S,unitFactor n p) ≤ ∏ p∈primePrefix 7 13,simpleUnitFactor p := by
  have count : (primePrefix 7 13).card=3 := by decide +kernel
  exact unit_support_cap (by decide) (by decide) S sub valid (by omega)

theorem force_even_valuation {n : ℕ} (pos : 0 < n) (abund : IsUnitaryAbundant n)
    (two : 2∣n) (noFive : ¬5∣n) (small : n.primeFactors.card ≤ 4) :
    2∈n.primeFactors ∧ (n.factorization 2=1 ∨ n.factorization 2=2) := by
  let P := n.primeFactors
  let S := P.erase 2
  have m2 : 2∈P := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,pos.ne'⟩
  have size : S.card ≤ 3 := by
    change (P.erase 2).card ≤ 3
    rw [card_erase_of_mem m2]
    exact Nat.sub_le_sub_right small 1
  have sub : S ⊆ n.primeFactors := fun _ h => mem_of_mem_erase h
  have low (p : ℕ) (h : p∈S) : 3 ≤ p := by
    have p2 := (Nat.prime_of_mem_primeFactors (sub h)).two_le
    have ne := (mem_erase.mp h).1
    omega
  have next (p : ℕ) (h : p∈S.erase 3) : 7 ≤ p := by
    obtain ⟨neThree,pm⟩ := mem_erase.mp h
    have lo := low p pm
    have pr := Nat.prime_of_mem_primeFactors (sub pm)
    have dvd := Nat.dvd_of_mem_primeFactors (sub pm)
    have neFive : p≠5 := fun h => noFive (h ▸ dvd)
    have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
    omega
  refine ⟨m2,?_⟩
  have n2 := Nat.prime_two.factorization_pos_of_dvd pos.ne' two
  by_contra outside
  have big : 3 ≤ n.factorization 2 := by omega
  have q : unitFactor n 2 ≤ (9/8:ℚ) := by
    have h := unit_factor_cap (by decide : 2 ≤ 2) big
    norm_num at h
    exact h
  have shared := cap_third_power pos S size sub next
  have nonneg : 0 ≤ ∏ p∈S,unitFactor n p :=
    prod_nonneg fun p _ => zero_le_one.trans (unit_factor_ge_one n p)
  have cap := mul_le_mul q shared nonneg (by norm_num)
  have large := two_lt_unit_product pos abund
  rw [← mul_prod_erase P _ m2] at large
  have cutoff : (9/8:ℚ)*((4/3:ℚ)*(∏ p∈primePrefix 7 11,simpleUnitFactor p)) ≤ 2 := by decide +kernel
  exact (large.trans_le (cap.trans cutoff)).false

private theorem prime_floor_seven {p : ℕ} (prime : p.Prime)
    (neTwo : p≠2) (neThree : p≠3) (neFive : p≠5) : 7 ≤ p := by
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two neTwo)
  have positive := prime.two_le
  omega

private theorem prime_floor_eleven {p : ℕ} (prime : p.Prime) (lower : 7 ≤ p)
    (neq : p≠7) : 11 ≤ p := by
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
  have neNine : p≠9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ prime)
  omega

private theorem primitive_no_six_forces {n : ℕ} (pos : 0 < n) (twoMem : 2∈n.primeFactors)
    (threeMem : 3∈n.primeFactors) (noSix : 6∉unitaryDivisors n)
    (one : n.factorization 2=1) : n.factorization 3≠1 := by
  intro three
  have sub : ({2,3} : Finset ℕ) ⊆ n.primeFactors := by
    intro p h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl
    · exact twoMem
    · exact threeMem
  have div := ppart_mem_udiv pos.ne' sub
  change (∏ p∈({2,3} : Finset ℕ),p^n.factorization p) ∈ unitaryDivisors n at div
  have identity : (∏ p∈({2,3} : Finset ℕ),p^n.factorization p)=6 := by
    rw [prod_insert (by decide : 2∉({3} : Finset ℕ)),prod_singleton,one,three]
    decide
  rw [identity] at div
  exact noSix div

theorem even_small_with_three {n : ℕ} (pos : 0 < n) (abund : IsUnitaryAbundant n)
    (m2 : 2∈n.primeFactors) (m3 : 3∈n.primeFactors.erase 2) (noFive : ¬5∣n)
    (noSix : 6∉unitaryDivisors n) (small : n.primeFactors.card ≤ 4)
    (exponent : n.factorization 2=1 ∨ n.factorization 2=2) :
    ∃ q : ℕ, 11 ≤ q ∧ q < 20 ∧ Odd q ∧
      ((n=84*q ∧ q.Coprime 84) ∨ (n=126*q ∧ q.Coprime 126)) := by
  let P := n.primeFactors
  let S2 := P.erase 2
  let S3 := S2.erase 3
  let S7 := S3.erase 7
  have m3P := mem_of_mem_erase m3
  have lower (p : ℕ) (mem : p∈S3) : 7 ≤ p := by
    obtain ⟨ne3,h⟩ := mem_erase.mp mem
    obtain ⟨ne2,hP⟩ := mem_erase.mp h
    have div := Nat.dvd_of_mem_primeFactors hP
    exact prime_floor_seven (Nat.prime_of_mem_primeFactors hP) ne2 ne3
      (fun eq => noFive (eq ▸ div))
  have sub : S3 ⊆ P := fun _ h => mem_of_mem_erase (mem_of_mem_erase h)
  have size : S3.card ≤ 2 := by
    change (S2.erase 3).card ≤ 2
    rw [card_erase_of_mem m3]
    change (P.erase 2).card - 1 ≤ 2
    rw [card_erase_of_mem m2]
    exact Nat.sub_le_sub_right (Nat.sub_le_sub_right small 1) 1
  have capSize : (primePrefix 7 11).card=2 := by decide +kernel
  have upper := unit_support_cap (by decide : 0 < 7) (by decide : 7 ≤ 11) S3 sub lower (by omega)
  have gt : 2 < unitFactor n 2 * (unitFactor n 3 * ∏ p ∈ S3,unitFactor n p) := by
    have h := two_lt_unit_product pos abund
    rw [← mul_prod_erase P _ m2,← mul_prod_erase S2 _ m3] at h
    exact h
  have blocked {u v : ℚ} (first : unitFactor n 2 ≤ u) (second : unitFactor n 3 ≤ v)
      (cert : u*(v*(∏ p ∈ primePrefix 7 11,simpleUnitFactor p)) ≤ 2) : False := by
    have nonneg : 0 ≤ ∏ p ∈ S3,unitFactor n p :=
      prod_nonneg fun p _ => zero_le_one.trans (unit_factor_ge_one n p)
    have uv : 0 ≤ v := (zero_le_one.trans (unit_factor_ge_one n 3)).trans second
    have bound := mul_le_mul second upper nonneg uv
    have next := mul_le_mul first bound
      (mul_nonneg (zero_le_one.trans (unit_factor_ge_one n 3)) nonneg)
      ((zero_le_one.trans (unit_factor_ge_one n 2)).trans first)
    exact (gt.trans_le (next.trans cert)).false
  have e3pos := Nat.prime_three.factorization_pos_of_dvd pos.ne'
    (Nat.dvd_of_mem_primeFactors m3P)
  have pair : (n.factorization 2=1 ∧ n.factorization 3=2) ∨
      (n.factorization 2=2 ∧ n.factorization 3=1) := by
    rcases exponent with a | a
    · left
      refine ⟨a,?_⟩
      have neOne := primitive_no_six_forces pos m2 m3P noSix a
      by_contra ne
      have e3ge : 3 ≤ n.factorization 3 := by omega
      have upper3 : unitFactor n 3 ≤ (28/27:ℚ) := by
        have h := unit_factor_cap (by decide : 2 ≤ 3) e3ge
        norm_num at h
        exact h
      have u2 : unitFactor n 2=(3/2:ℚ) := by norm_num [unitFactor,a]
      exact blocked u2.le upper3 (by decide +kernel)
    · right
      refine ⟨a,?_⟩
      by_contra ne
      have e3ge : 2 ≤ n.factorization 3 := by omega
      have upper3 : unitFactor n 3 ≤ (10/9:ℚ) := by
        have h := unit_factor_cap (by decide : 2 ≤ 3) e3ge
        norm_num at h
        exact h
      have u2 : unitFactor n 2=(5/4:ℚ) := by norm_num [unitFactor,a]
      exact blocked u2.le upper3 (by decide +kernel)
  have combined : unitFactor n 2*unitFactor n 3=(5/3:ℚ) := by
    rcases pair with ⟨a,b⟩ | ⟨a,b⟩ <;> norm_num [unitFactor,a,b]
  rw [← mul_assoc,combined] at gt
  have cntA : (primePrefix 8 13).card=2 := by decide +kernel
  have cntR : (primePrefix 8 11).card=1 := by decide +kernel
  obtain ⟨m7,e7⟩ := force_simple_factor (r:=7) (capAbsent:=13) (capRepeated:=11)
    S3 (5/3) pos (by decide) (by norm_num) sub lower gt
    (by change S3.card ≤ (primePrefix 8 13).card; rwa [cntA])
    (by change S3.card ≤ (primePrefix 8 11).card+1; rw [cntR]; exact size)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have card7 : S7.card ≤ 1 := by
    change (S3.erase 7).card ≤ 1
    rw [card_erase_of_mem m7]
    omega
  have factor7 : unitFactor n 7=(8/7:ℚ) := by norm_num [unitFactor,e7]
  rw [← mul_prod_erase S3 _ m7,factor7,← mul_assoc] at gt
  norm_num at gt
  obtain ⟨p,tail,mp⟩ := single_remaining_factor S7 (40/21) card7 (by norm_num) gt
  have mp3 := mem_of_mem_erase mp
  have pPrime := Nat.prime_of_mem_primeFactors (sub mp3)
  have plow := prime_floor_eleven pPrime (lower p mp3) (mem_erase.mp mp).1
  let q := p^n.factorization p
  have div := Nat.dvd_of_mem_primeFactors (sub mp3)
  have ep := pPrime.factorization_pos_of_dvd pos.ne' div
  have qLow : 11 ≤ q := plow.trans
    (Nat.le_of_dvd (pow_pos pPrime.pos _) (dvd_pow_self p ep.ne'))
  have qOdd : Odd q := (pPrime.odd_of_ne_two (by omega)).pow
  change S3.erase 7 = {p} at tail
  have expand (f : ℕ → ℕ) : (∏ p∈P,f p)=f 2*f 3*f 7*f p := by
    rw [← mul_prod_erase P f m2,← mul_prod_erase S2 f m3,← mul_prod_erase S3 f m7,
      tail,prod_singleton]
    ring
  have value := expand (fun r => r^n.factorization r)
  have sigma := expand (fun r => 1+r^n.factorization r)
  rw [denominator_product pos] at value
  rw [←usigma_eq_product pos] at sigma
  have co (c : ℕ) (cp : 0 < c) (factors : ∀ a∈c.primeFactors,a ≤ 7) : q.Coprime c := by
    apply Nat.Coprime.pow_left
    apply (pPrime.coprime_iff_not_dvd).mpr
    intro d
    have hp := factors p (Nat.mem_primeFactors.mpr ⟨pPrime,d,cp.ne'⟩)
    omega
  have high : (n=84*q ∧ q.Coprime 84) ∨ (n=126*q ∧ q.Coprime 126) := by
    rcases pair with ⟨a,b⟩ | ⟨a,b⟩
    · right
      exact ⟨by simpa [a,b,e7,q,Nat.mul_assoc] using value,
        co _ (by decide) (by decide +kernel)⟩
    · left
      exact ⟨by simpa [a,b,e7,q,Nat.mul_assoc] using value,
        co _ (by decide) (by decide +kernel)⟩
  have qTop : q < 20 := by
    unfold IsUnitaryAbundant at abund
    change n=2^n.factorization 2*3^n.factorization 3*7^n.factorization 7*q at value
    change usigma n=(1+2^n.factorization 2)*(1+3^n.factorization 3)*
      (1+7^n.factorization 7)*(1+q) at sigma
    rcases pair with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b,e7] at value sigma
      rw [sigma,value] at abund
      norm_num at abund
      omega
    · rw [a,b,e7] at value sigma
      rw [sigma,value] at abund
      norm_num at abund
      omega
  exact ⟨q,qLow,qTop,qOdd,high⟩

theorem even_small_without_three {n : ℕ} (pos : 0 < n) (abund : IsUnitaryAbundant n)
    (m2 : 2∈n.primeFactors) (noThree : 3∉n.primeFactors.erase 2)
    (noFive : ¬5∣n) (small : n.primeFactors.card ≤ 4) :
    n=2002 := by
  let P := n.primeFactors
  let S2 := P.erase 2
  let S7 := S2.erase 7
  let S11 := S7.erase 11
  have sub2 : S2 ⊆ P := fun _ h => mem_of_mem_erase h
  have sub7 : S7 ⊆ P := fun _ h => sub2 (mem_of_mem_erase h)
  have low2 (p : ℕ) (h : p∈S2) : 7 ≤ p := by
    have hp := sub2 h
    have neThree : p≠3 := fun eq => noThree (eq ▸ h)
    have neFive : p≠5 := fun eq => noFive (eq ▸ Nat.dvd_of_mem_primeFactors hp)
    exact prime_floor_seven (Nat.prime_of_mem_primeFactors hp) (mem_erase.mp h).1 neThree neFive
  have size2 : S2.card ≤ 3 := by
    change (P.erase 2).card ≤ 3
    rw [card_erase_of_mem m2]
    exact Nat.sub_le_sub_right small 1
  have gt := two_lt_unit_product pos abund
  rw [← mul_prod_erase P _ m2] at gt
  have e2 : n.factorization 2=1 := by
    by_contra missing
    have power := Nat.prime_two.factorization_pos_of_dvd pos.ne'
      (Nat.dvd_of_mem_primeFactors m2)
    have ege : 2 ≤ n.factorization 2 := by omega
    have bound : unitFactor n 2 ≤ (5/4:ℚ) := by
      have t := unit_factor_cap (by decide : 2 ≤ 2) ege
      norm_num at t
      exact t
    have capped := cap_without_three S2 size2 sub2 low2
    have nonneg : 0 ≤ ∏ p∈S2,unitFactor n p :=
      prod_nonneg fun p _ => zero_le_one.trans (unit_factor_ge_one n p)
    have cutoff : (5/4:ℚ)*(∏ p∈primePrefix 7 13,simpleUnitFactor p)≤2 := by decide +kernel
    exact (gt.trans_le ((mul_le_mul bound capped nonneg (by norm_num)).trans cutoff)).false
  have f2 : unitFactor n 2=(3/2:ℚ) := by norm_num [unitFactor,e2]
  rw [f2] at gt
  have c7A : (primePrefix 8 17).card=3 := by decide +kernel
  have c7R : (primePrefix 8 13).card=2 := by decide +kernel
  obtain ⟨m7,e7⟩ := force_simple_factor (r:=7) (capAbsent:=17) (capRepeated:=13)
    S2 (3/2) pos (by decide) (by norm_num) sub2 low2 gt
    (by change S2.card ≤ (primePrefix 8 17).card; rwa [c7A])
    (by change S2.card ≤ (primePrefix 8 13).card+1; rw [c7R]; exact size2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have low7 (p : ℕ) (h : p∈S7) : 11 ≤ p :=
    prime_floor_eleven (Nat.prime_of_mem_primeFactors (sub7 h))
      (low2 p (mem_of_mem_erase h)) (mem_erase.mp h).1
  have size7 : S7.card ≤ 2 := by
    change (S2.erase 7).card ≤ 2
    rw [card_erase_of_mem m7]
    omega
  have f7 : unitFactor n 7=(8/7:ℚ) := by norm_num [unitFactor,e7]
  rw [← mul_prod_erase S2 _ m7,f7,← mul_assoc] at gt
  norm_num at gt
  have c11A : (primePrefix 12 17).card=2 := by decide +kernel
  have c11R : (primePrefix 12 13).card=1 := by decide +kernel
  obtain ⟨m11,e11⟩ := force_simple_factor (r:=11) (capAbsent:=17) (capRepeated:=13)
    S7 (12/7) pos (by decide) (by norm_num) sub7 low7 gt
    (by change S7.card ≤ (primePrefix 12 17).card; rwa [c11A])
    (by change S7.card ≤ (primePrefix 12 13).card+1; rw [c11R]; exact size7)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have size11 : S11.card ≤ 1 := by
    change (S7.erase 11).card ≤ 1
    rw [card_erase_of_mem m11]
    omega
  have f11 : unitFactor n 11=(12/11:ℚ) := by norm_num [unitFactor,e11]
  rw [← mul_prod_erase S7 _ m11,f11,← mul_assoc] at gt
  norm_num at gt
  obtain ⟨p,tail,mp⟩ := single_remaining_factor S11 (144/77) size11 (by norm_num) gt
  have mp7 := mem_of_mem_erase mp
  have pPrime := Nat.prime_of_mem_primeFactors (sub7 mp7)
  have pLower := low7 p mp7
  have noEleven := (mem_erase.mp mp).1
  have pOdd := pPrime.odd_of_ne_two (by omega)
  have lower13 : 13 ≤ p := by
    have odd := Nat.odd_iff.mp pOdd
    omega
  let q := p^n.factorization p
  have ep := pPrime.factorization_pos_of_dvd pos.ne' (Nat.dvd_of_mem_primeFactors (sub7 mp7))
  have qLow : 13 ≤ q := lower13.trans
    (Nat.le_of_dvd (pow_pos pPrime.pos _) (dvd_pow_self p ep.ne'))
  have qOdd : q%2=1 := Nat.odd_iff.mp pOdd.pow
  change S7.erase 11 = {p} at tail
  have expand (f : ℕ → ℕ) : (∏ r∈P,f r)=f 2*f 7*f 11*f p := by
    rw [← mul_prod_erase P f m2,← mul_prod_erase S2 f m7,← mul_prod_erase S7 f m11,
      tail,prod_singleton]
    ring
  have value := expand (fun r => r^n.factorization r)
  have sigma := expand (fun r => 1+r^n.factorization r)
  rw [denominator_product pos] at value
  rw [← usigma_eq_product pos] at sigma
  change n=2^n.factorization 2*7^n.factorization 7*11^n.factorization 11*q at value
  change usigma n=(1+2^n.factorization 2)*(1+7^n.factorization 7)*
    (1+11^n.factorization 11)*(1+q) at sigma
  rw [e2,e7,e11] at value sigma
  norm_num at value sigma
  unfold IsUnitaryAbundant at abund
  rw [sigma,value] at abund
  have qEq : q=13 := by omega
  rw [qEq] at value
  exact value

private def evenWitness : ℕ → ℕ → List ℕ
  | 84,11 => [308,231,132,84,77,33,21,12,11,7,4,3,1]
  | 84,13 => [364,273,156,91,84,39,28,21,13,12,7,3,1]
  | 84,17 => [476,357,204,119,84,68,51,28,17,12,7,4,1]
  | 84,19 => [532,399,228,133,84,76,57,28,21,19,12,4,3]
  | 126,11 => [693,198,154,126,77,63,22,18,14,11,7,2,1]
  | 126,13 => [819,234,182,126,117,91,26,14,13,9,7]
  | 126,17 => [1071,306,238,153,126,119,63,18,17,14,9,7,1]
  | 126,19 => [1197,342,266,171,133,126,63,38,19,18,14,7]
  | 154,13 => [1001,286,182,154,143,91,77,22,14,13,11,7,1]
  | _,_ => []

private def evenCertificate (c q : ℕ) : Prop :=
  let W := evenWitness c q
  let n := c*q
  W.Nodup ∧ W.sum=n ∧ ∀ d∈W,d<n ∧ d∣n ∧ d.Coprime (n/d)

private instance (c q : ℕ) : Decidable (evenCertificate c q) := by
  unfold evenCertificate
  infer_instance

private theorem from_even_certificate {c q : ℕ} (pos : 0 < c*q)
    (proof : evenCertificate c q) : IsUnitaryPseudoperfect (c*q) := by
  let W := evenWitness c q
  obtain ⟨nodup,total,proper⟩ := proof
  refine ⟨W.toFinset,?_,?_⟩
  · intro d hd
    obtain ⟨lt,dv,co⟩ := proper d (List.mem_toFinset.mp hd)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv,pos.ne'⟩,co⟩,lt⟩
  · simpa using (List.sum_toFinset id nodup).trans (by simpa using total)

set_option maxRecDepth 10000 in
private theorem cert_even_four (c : ℕ) (cores : c=84 ∨ c=126) {q : ℕ}
    (lower : 11 ≤ q) (upper : q < 20) (odd : Odd q) (noFive : ¬5∣q) :
    evenCertificate c q := by
  have parity := Nat.odd_iff.mp odd
  have choices : q=11 ∨ q=13 ∨ q=17 ∨ q=19 := by omega
  rcases cores with rfl | rfl <;>
    rcases choices with rfl | rfl | rfl | rfl <;> decide +kernel

theorem even_small_support_pseudoperfect {n : ℕ} (pos : 0 < n) (even : 2∣n)
    (noFive : ¬5∣n) (noSix : 6∉unitaryDivisors n) (abund : IsUnitaryAbundant n)
    (small : n.primeFactors.card ≤ 4) : IsUnitaryPseudoperfect n := by
  obtain ⟨m2,valuation⟩ := force_even_valuation pos abund even noFive small
  by_cases hasThree : 3∈n.primeFactors.erase 2
  · obtain ⟨q,lower,upper,odd,shape⟩ :=
      even_small_with_three pos abund m2 hasThree noFive noSix small valuation
    have qNoFive : ¬5∣q := by
      intro d
      apply noFive
      rcases shape with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact dvd_mul_of_dvd_right d _
    rcases shape with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact from_even_certificate pos (cert_even_four 84 (Or.inl rfl) lower upper odd qNoFive)
    · exact from_even_certificate pos (cert_even_four 126 (Or.inr rfl) lower upper odd qNoFive)
  · have identity := even_small_without_three pos abund m2 hasThree noFive small
    subst n
    exact from_even_certificate (c:=154) (q:=13) pos (by decide +kernel)

end UnitaryWeirdBounds

namespace OMA.R_oeis_a064114_R1_H2_R1

open OMA.S_oeis_a064114 UnitaryWeirdBounds

/-- Even primitive candidates with one factor of two need at least five
    distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 2 ∣ n → ¬ 4 ∣ n → ¬ 5 ∣ n → 6 ∉ unitaryDivisors n →
    IsUnitaryAbundant n → (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →
    5 ≤ n.primeFactors.card → IsUnitaryPseudoperfect n

/-- The remaining candidates divisible by four also need at least five
    distinct prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 2 ∣ n → 4 ∣ n → ¬ 5 ∣ n → 6 ∉ unitaryDivisors n →
    IsUnitaryAbundant n → (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →
    5 ≤ n.primeFactors.card → IsUnitaryPseudoperfect n

theorem main : H1 → H2 → OMA.R_oeis_a064114_R1.H2 := by
  intro one multiple n pos even noFive noSix abundant primitive
  by_cases small : n.primeFactors.card ≤ 4
  · exact even_small_support_pseudoperfect pos even noFive noSix abundant small
  by_cases four : 4∣n
  · exact multiple n pos even four noFive noSix abundant primitive (by omega)
  · exact one n pos even four noFive noSix abundant primitive (by omega)

end OMA.R_oeis_a064114_R1_H2_R1
