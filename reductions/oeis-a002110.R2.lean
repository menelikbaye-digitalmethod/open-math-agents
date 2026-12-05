import OMAStatements.S_oeis_a002110

/-!
# Common prime divisors of the successors of consecutive primes

Banks, Freiberg and Turnage-Butterbaugh, *Consecutive primes in tuples*,
Corollary 3, supplies the bounded gaps used in H1.
https://arxiv.org/abs/1311.7003

MacChan1203's desk note 148635 uses prescribed residues with Theorem 1 of
that paper. Here Corollary 3 suffices for every finite prime set containing 2.
The product comparison below follows the ordered-prime argument in reduction R1.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a002110.R1.lean

Contribution by UlteriorAI.
-/

namespace OMA.R_oeis_a002110_R2

open OMA.S_oeis_a002110

/-- The two-prime existence consequence of Corollary 3 of Banks, Freiberg
and Turnage-Butterbaugh. The same multiplier works for all reduced classes. -/
def H1 : Prop := ∃ C : ℕ, ∀ D a : ℕ, 3 ≤ D → a.Coprime D →
  ∃ p q : ℕ,
    (p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r, p < r → r < q → ¬ r.Prime) ∧ p ≡ a [MOD D] ∧ q ≡ a [MOD D] ∧ q - p ≤ D * C

/-- Short competing gaps. Each candidate modulus is a product from a finite
set of primes. Each aligned occurrence is preceded by an aligned primorial gap. -/
def H2 : Prop := ∀ (n : ℕ) (s : Finset ℕ),
  s ∈ (Nat.primesBelow (2 * Nat.nth Nat.Prime n)).powersetCard (n + 1) →
  let d := ∏ r ∈ s, r
  let P := primorialFirst (n + 1)
  primorialFirst n * Nat.nth Nat.Prime (n + 1) ≤ d → d < 2 * P →
  ∀ p : ℕ, d ∣ p + 1 → p.Prime → (p + d).Prime →
    (∀ r, p < r → r < p + d → ¬ r.Prime) →
    ∃ u : ℕ, u < p ∧ P ∣ u + 1 ∧ u.Prime ∧ (u + P).Prime ∧
      ∀ r, u < r → r < u + P → ¬ r.Prime

/-- A qualifying gap of at least twice the primorial has an earlier qualifying pair. -/
def H3 : Prop := ∀ n p q : ℕ, GoodPair (n + 1) p q →
  2 * primorialFirst (n + 1) ≤ q - p → ∃ u v : ℕ, GoodPair (n + 1) u v ∧ u < p

lemma dvd_iff_of_congruent {r x y : ℕ} (h : x ≡ y [MOD r]) :
    r ∣ x ↔ r ∣ y := by
  change x % r = y % r at h
  simp only [Nat.dvd_iff_mod_eq_zero, h]

/-- Choose a reduced class modulo the primorial of B. Among the primes up to B,
precisely the selected primes divide one plus a representative. -/
private lemma prescribed_residue (B : ℕ) (s : Finset ℕ) (htwo : 2 ∈ s) :
    ∃ a : ℕ, a.Coprime (primorial B) ∧
      ∀ r : ℕ, r.Prime → r ≤ B → (r ∣ a + 1 ↔ r ∈ s) := by
  classical
  let f (r : ℕ) := if r ∈ s then r - 1 else 1
  obtain ⟨a, ha⟩ := Nat.chineseRemainderOfFinset f id (Nat.primesLE B)
    (fun _ hr => (Nat.prime_of_mem_primesLE hr).ne_zero)
    (fun _ hr _ ht hne => (Nat.coprime_primes (Nat.prime_of_mem_primesLE hr)
      (Nat.prime_of_mem_primesLE ht)).mpr hne)
  refine ⟨a, ?_, ?_⟩
  · by_contra h
    obtain ⟨r, hr, hdiv, hmod⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hmember := Nat.mem_primesLE.mpr ⟨hr.dvd_primorial_iff.mp hmod, hr⟩
    have hd : r ∣ f r := (dvd_iff_of_congruent (ha r hmember)).mp hdiv
    have hr2 := hr.two_le
    have hf : 0 < f r ∧ f r < r := by unfold f; split <;> omega
    exact hf.2.not_ge (Nat.le_of_dvd hf.1 hd)
  · intro r hr hle
    have h := dvd_iff_of_congruent ((ha r (Nat.mem_primesLE.mpr ⟨hle, hr⟩)).add_right 1)
    change (r ∣ a + 1 ↔ r ∣ f r + 1) at h
    rw [h]
    by_cases hrmem : r ∈ s
    · have hf : f r + 1 = r := by simp [f, hrmem, Nat.sub_add_cancel hr.one_le]
      simp [hf, hrmem]
    · have hrne : r ≠ 2 := fun h => hrmem (h ▸ htwo)
      have hnd := mt (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hrne
      simpa [f, hrmem] using hnd

/-- Every finite prime support containing 2 occurs under H1. -/
theorem prescribed_support (h : H1) (s : Finset ℕ)
    (hs : ∀ r ∈ s, Nat.Prime r) (htwo : 2 ∈ s) :
    ∃ p q : ℕ,
    (p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r, p < r → r < q → ¬ r.Prime) ∧ (p + 1).primeFactors ∩ (q + 1).primeFactors = s := by
  classical
  obtain ⟨C, hC⟩ := h
  let B := max (C + 3) (s.sup id)
  have hCB : C ≤ B := by dsimp [B]; omega
  have h3B : 3 ≤ B := by dsimp [B]; omega
  have hsB {r} (hr : r ∈ s) : r ≤ B :=
    (Finset.le_sup (f := id) hr).trans (le_max_right _ _)
  obtain ⟨a, hcop, ha⟩ := prescribed_residue B s htwo
  have hD : 3 ≤ primorial B := Nat.le_of_dvd (primorial_pos B)
    (Nat.prime_three.dvd_primorial_iff.mpr h3B)
  obtain ⟨p, q, hpq, hp, hq, hbound⟩ := hC (primorial B) a hD hcop
  have hgap := (hp.trans hq.symm).dvd'
  obtain ⟨k, hk⟩ := hgap
  have hkpos : 0 < k := by
    by_contra! hz
    have := hpq.2.2.1
    simp [Nat.eq_zero_of_le_zero hz] at hk
    omega
  have hkC : k ≤ C := Nat.le_of_mul_le_mul_left (hk ▸ hbound) (primorial_pos B)
  have hsmall {r : ℕ} (hr : r.Prime) (hd : r ∣ q - p) : r ≤ B := by
    rw [hk] at hd
    rcases hr.dvd_mul.mp hd with hd | hd
    · exact hr.dvd_primorial_iff.mp hd
    · exact (Nat.le_of_dvd hkpos hd).trans (hkC.trans hCB)
  have local_dvd {x r : ℕ} (hx : x ≡ a [MOD primorial B]) (hr : r.Prime) (hle : r ≤ B) :
      r ∣ x + 1 ↔ r ∈ s :=
    (dvd_iff_of_congruent ((hx.of_dvd (hr.dvd_primorial_iff.mpr hle)).add_right 1)).trans
      (ha r hr hle)
  refine ⟨p, q, hpq, ?_⟩
  ext r
  simp only [Finset.mem_inter, Nat.mem_primeFactors_of_ne_zero (Nat.succ_ne_zero _)]
  constructor
  · rintro ⟨⟨hr, hdp⟩, _, hdq⟩
    have hd : r ∣ q - p := by simpa using Nat.dvd_sub hdq hdp
    exact (local_dvd hp hr (hsmall hr hd)).mp hdp
  · intro hmem
    have hr := hs r hmem
    have hle := hsB hmem
    exact ⟨⟨hr, (local_dvd hp hr hle).mpr hmem⟩, hr, (local_dvd hq hr hle).mpr hmem⟩

private lemma exists_goodPair_succ (h : H1) (n : ℕ) : ∃ p q, GoodPair (n + 1) p q := by
  let t := Nat.nth Nat.Prime (n + 1)
  have htwo : 2 ∈ Nat.primesBelow t :=
    Nat.mem_primesBelow.mpr ⟨by dsimp [t]; have := Nat.add_two_le_nth_prime (n+1); omega,
      Nat.prime_two⟩
  obtain ⟨p, q, hpq, hs⟩ := prescribed_support h (Nat.primesBelow t)
    (fun _ hr => Nat.prime_of_mem_primesBelow hr) htwo
  refine ⟨p, q, hpq.1, hpq.2.1, hpq.2.2.1, hpq.2.2.2, ?_⟩
  rw [hs, Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting'_nth_eq]

/-- The product of any n distinct primes is at least the n-th primorial. -/
private lemma least_prime_product {n : ℕ} {s : Finset ℕ} (hc : s.card = n)
    (hs : ∀ r ∈ s, Nat.Prime r) : primorialFirst n ≤ ∏ r ∈ s, r := by
  classical
  let e := s.orderEmbOfFin hc
  have he (i : Fin n) : (e i).Prime := hs _ (s.orderEmbOfFin_mem hc i)
  have hrank : ∀ i (hi : i < n), i ≤ Nat.count Nat.Prime (e ⟨i, hi⟩) := by
    intro i
    induction i with
    | zero => intro hi; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have hi' : i < n := by omega
      exact (ih hi').trans_lt (Nat.count_strict_mono (he ⟨i, hi'⟩)
        (e.strictMono (show (⟨i, hi'⟩ : Fin n) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)))
  have hle (i : Fin n) : Nat.nth Nat.Prime i ≤ e i := by
    calc
      Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime (e i)) :=
        (Nat.nth_monotone Nat.infinite_setOfPred_prime) (hrank i i.isLt)
      _ = e i := Nat.nth_count (he i)
  calc
    primorialFirst n = ∏ i : Fin n, Nat.nth Nat.Prime i := by
      simp only [primorialFirst, Fin.prod_univ_eq_prod_range]
    _ ≤ ∏ i : Fin n, e i := Finset.prod_le_prod' (fun i _ => hle i)
    _ = ∏ r ∈ s, r := by
      rw [← s.map_orderEmbOfFin_univ hc, Finset.prod_map]
      rfl

private lemma initial_primes (k : ℕ) :
    let t := (Finset.range k).image (Nat.nth Nat.Prime)
    t.card = k ∧ (∀ r ∈ t, Nat.Prime r) ∧ (∏ r ∈ t, r) = primorialFirst k := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective,
      Finset.card_range]
  · intro r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    exact Nat.prime_nth_prime j
  · unfold primorialFirst
    rw [Finset.prod_image]
    exact fun _ _ _ _ h => (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h

/-- A gap equal to a squarefree product and aligned at minus one has precisely
those common prime divisors. -/
lemma goodPair_of_aligned_product {s : Finset ℕ} {p d : ℕ} (hs : ∀ r ∈ s, Nat.Prime r)
    (he : (∏ r ∈ s, r) = d) (hd : d ∣ p + 1) (hp : p.Prime) (hq : (p + d).Prime)
    (hbetween : ∀ r, p < r → r < p + d → ¬ r.Prime) : GoodPair s.card p (p + d) := by
  have hpos : 0 < d := he ▸ Finset.prod_pos (fun r hr => (hs r hr).pos)
  refine ⟨hp, hq, by omega, hbetween, ?_⟩
  have hg : (p + 1).gcd (p + d + 1) = d := by
    rw [show p + d + 1 = p + 1 + d by omega, Nat.gcd_self_add_right, Nat.gcd_eq_right hd]
  rw [← Nat.primeFactors_gcd (by omega : p + 1 ≠ 0) (by omega : p + d + 1 ≠ 0),
    hg, ← he, Nat.primeFactors_prod hs]

/-- Among products of n+1 distinct primes, a product exceeding the primorial
is at least the product of the first n primes times the (n+2)-nd prime. -/
lemma next_prime_product_bound {n : ℕ} {s : Finset ℕ} (hc : s.card = n + 1)
    (hs : ∀ r ∈ s, Nat.Prime r) (hbig : primorialFirst (n + 1) < ∏ r ∈ s, r) :
    primorialFirst n * Nat.nth Nat.Prime (n + 1) ≤ ∏ r ∈ s, r := by
  classical
  let t := (Finset.range (n + 1)).image (Nat.nth Nat.Prime)
  obtain ⟨ht, _, hprod⟩ : t.card = n + 1 ∧ (∀ r ∈ t, Nat.Prime r) ∧
      (∏ r ∈ t, r) = primorialFirst (n + 1) := initial_primes (n + 1)
  have hnot : ¬ s ⊆ t := by
    intro hsub
    have he := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [he, hprod] at hbig
    exact (lt_irrefl _ hbig)
  obtain ⟨r, hr, hrt⟩ := Finset.not_subset.mp hnot
  have hrank := Nat.nth_count (hs r hr)
  have hlarge : Nat.nth Nat.Prime (n + 1) ≤ r := by
    by_contra! hlt
    have hindex : Nat.count Nat.Prime r < n + 1 := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
      (by simpa only [hrank] using hlt)
    exact hrt (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hindex, hrank⟩)
  have hce : (s.erase r).card = n := by rw [Finset.card_erase_of_mem hr, hc]; omega
  have herase := least_prime_product hce (fun t ht => hs t (Finset.mem_of_mem_erase ht))
  rw [← Finset.prod_erase_mul s (fun x => x) hr]
  exact Nat.mul_le_mul herase hlarge

/-- Below twice the primorial, the common prime divisors multiply to the entire
gap. Erasing any one of them bounds it strictly by twice the last primorial prime. -/
theorem short_gap {n p q : ℕ} (h : GoodPair (n + 1) p q)
    (hshort : q - p < 2 * primorialFirst (n + 1)) :
    ∃ s ∈ (Nat.primesBelow (2 * Nat.nth Nat.Prime n)).powersetCard (n + 1),
      (∏ r ∈ s, r) = q - p ∧ q - p ∣ p + 1 := by
  classical
  obtain ⟨_, _, hpq, _, hcard⟩ := h
  let g := (p + 1).gcd (q + 1)
  let s := g.primeFactors
  have hc : s.card = n + 1 := by
    simpa only [s, g, Nat.primeFactors_gcd (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)] using hcard
  have hs {r} (hr : r ∈ s) : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hlower := least_prime_product hc (fun _ hr => hs hr)
  have hrad : (∏ r ∈ s, r) ∣ g := Nat.prod_primeFactors_dvd g
  have hg : g ∣ q - p := by
    simpa using Nat.dvd_sub (Nat.gcd_dvd_right (p+1) (q+1)) (Nat.gcd_dvd_left (p+1) (q+1))
  have he : q - p = ∏ r ∈ s, r := Nat.eq_of_dvd_of_lt_two_mul (by omega)
    (hrad.trans hg) (by omega)
  refine ⟨s, Finset.mem_powersetCard.mpr ⟨?_, hc⟩, he.symm, he ▸ hrad.trans (Nat.gcd_dvd_left _ _)⟩
  intro r hr
  have hce : (s.erase r).card = n := by rw [Finset.card_erase_of_mem hr, hc]; omega
  have hemin := least_prime_product hce (fun t ht => hs (Finset.mem_of_mem_erase ht))
  have hmul : primorialFirst n * r ≤ q - p := by
    rw [he, ← Finset.prod_erase_mul s (fun x => x) hr]
    exact Nat.mul_le_mul_right r hemin
  have hsucc : primorialFirst (n + 1) = primorialFirst n * Nat.nth Nat.Prime n := by
    simp only [primorialFirst, Finset.prod_range_succ]
  rw [hsucc, mul_left_comm] at hshort
  exact Nat.mem_primesBelow.mpr ⟨Nat.lt_of_mul_lt_mul_left (hmul.trans_lt hshort), hs hr⟩

/-- The gap of a qualifying pair is either the primorial or at least the
product obtained by replacing its last prime with the next prime. -/
theorem gap_dichotomy {n p q : ℕ} (h : GoodPair (n + 1) p q) :
    q - p = primorialFirst (n + 1) ∨ primorialFirst n * Nat.nth Nat.Prime (n + 1) ≤ q - p := by
  by_cases hshort : q - p < 2 * primorialFirst (n + 1)
  · obtain ⟨s, hs, he, _⟩ := short_gap h hshort
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hs
    have hp : ∀ r ∈ s, Nat.Prime r := fun _ hr => Nat.prime_of_mem_primesBelow (hsub hr)
    rw [← he]
    exact (least_prime_product hc hp).eq_or_lt.elim (fun h => Or.inl h.symm)
      (fun h => Or.inr (next_prime_product_bound hc hp h))
  · right
    obtain ⟨r, hr, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul _ (Nat.prime_nth_prime n).ne_zero
    have hnext : Nat.nth Nat.Prime (n + 1) ≤ r :=
      le_of_not_gt (fun ht => hlo.not_ge (Nat.le_nth_of_lt_nth_succ ht hr))
    calc
      primorialFirst n * Nat.nth Nat.Prime (n + 1) ≤
          primorialFirst n * (2 * Nat.nth Nat.Prime n) := Nat.mul_le_mul_left _ (hnext.trans hhi)
      _ = 2 * primorialFirst (n + 1) := by
        simp only [primorialFirst, Finset.prod_range_succ, mul_left_comm]
      _ ≤ q - p := le_of_not_gt hshort

/-- These are all the short competing lengths for five common prime divisors. -/
theorem short_lengths_five :
    ((((Nat.primesBelow 22).powersetCard 5).image (fun s => ∏ r ∈ s, r)).filter
      (fun d => 2310 < d ∧ d < 4620)) = {2730, 3570, 3990, 4290} := by
  decide

/-- With five common prime divisors, every gap below 4620 is one of five
lengths, and the left endpoint is minus one modulo its length. -/
theorem five_factor_gaps {p q : ℕ} (h : GoodPair 5 p q) (hshort : q - p < 4620) :
    q - p ∈ ({2310, 2730, 3570, 3990, 4290} : Finset ℕ) ∧ q - p ∣ p + 1 := by
  have hP : primorialFirst 5 = 2310 := by
    norm_num [primorialFirst, Finset.prod_range_succ]
  obtain ⟨s, hs, hprod, hdvd⟩ := short_gap (n := 4) h (by simpa only [hP] using hshort)
  refine ⟨?_, hdvd⟩
  obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hs
  have hlower := least_prime_product hc (fun r hr => Nat.prime_of_mem_primesBelow (hsub hr))
  change primorialFirst 5 ≤ _ at hlower
  rw [hP, hprod] at hlower
  rcases hlower.eq_or_lt with he | hgt
  · simp [← he]
  · have hs' : s ∈ (Nat.primesBelow 22).powersetCard 5 := by
      simpa only [Nat.nth_prime_four_eq_eleven] using hs
    have hd : q - p ∈ ((((Nat.primesBelow 22).powersetCard 5).image
        (fun t => ∏ r ∈ t, r)).filter (fun d => 2310 < d ∧ d < 4620)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s, hs', hprod⟩, hgt, hshort⟩
    rw [short_lengths_five] at hd
    exact Finset.mem_insert_of_mem hd

/-- The empty-support case is attained at the very first pair of primes. -/
private lemma first_pair_zero :
    ∃ p q : ℕ, GoodPair 0 p q ∧ (∀ p' q', GoodPair 0 p' q' → p ≤ p') ∧
      q - p = primorialFirst 0 := by
  refine ⟨2, 3, ⟨Nat.prime_two, Nat.prime_three, by decide, fun r h₁ h₂ => by omega, ?_⟩,
    fun p q h => h.1.two_le, ?_⟩
  · change ((3 : ℕ).primeFactors ∩ (4 : ℕ).primeFactors).card = 0
    rw [← Nat.primeFactors_gcd (by decide : 3 ≠ 0) (by decide : 4 ≠ 0),
      show Nat.gcd 3 4 = 1 by decide]
    simp
  · simp [primorialFirst]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a002110.main := by
  classical
  intro hex hsmall hlarge n
  cases n with
  | zero => exact first_pair_zero
  | succ n =>
    obtain ⟨p, q, h, hmin⟩ : ∃ p q, GoodPair (n + 1) p q ∧
        ∀ u v, GoodPair (n + 1) u v → p ≤ u := by
      let ex := exists_goodPair_succ hex n
      obtain ⟨q, hq⟩ := Nat.find_spec ex
      exact ⟨Nat.find ex, q, hq, fun u v huv => Nat.find_min' ex ⟨v, huv⟩⟩
    refine ⟨p, q, h, hmin, ?_⟩
    rcases gap_dichotomy h with hgap | hnext
    · exact hgap
    exfalso
    have no_earlier : ¬ ∃ u v, GoodPair (n + 1) u v ∧ u < p := by
      rintro ⟨u, v, huv, hlt⟩
      exact (hmin u v huv).not_gt hlt
    have hshort : q - p < 2 * primorialFirst (n + 1) :=
      lt_of_not_ge (fun hlong => no_earlier (hlarge n p q h hlong))
    obtain ⟨s, hs, hprod, hdvd⟩ := short_gap h hshort
    have hcomp := hsmall n s hs
    dsimp only at hcomp
    rw [hprod] at hcomp
    have he : p + (q - p) = q := by have := h.2.2.1; omega
    specialize hcomp hnext hshort p hdvd h.1
    rw [he] at hcomp
    obtain ⟨u, hlt, hdiv, hu, hv, hinter⟩ := hcomp h.2.1 h.2.2.2.1
    obtain ⟨ht, hprime, htprod⟩ := initial_primes (n + 1)
    exact no_earlier ⟨u, _, ht ▸ goodPair_of_aligned_product hprime htprod hdiv hu hv hinter, hlt⟩

end OMA.R_oeis_a002110_R2
