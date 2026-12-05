import OMAStatements.S_oeis_a236308

-- Reduction oeis-a236308.R1 of Sun's prime-index Catalan conjecture
-- Credit: @perturbedmuffin
-- Source: Zhi-Wei Sun, New observations on primitive roots modulo primes,
-- arXiv:1405.0290 and OEIS A236308.
-- Q consists of the prime indices below p/2. A consists of those passing
-- every odd prime-divisor order test. The scale |Q|φ(N)/N is the expected
-- number of primitive elements for |Q| uniform samples with N=p−1.

namespace OMA.R_oeis_a236308_R1
open OMA.S_oeis_a236308

/-- Lower bound for the count passing just the odd prime-divisor tests. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → p ≠ 41 →
    (∀ r : ℕ, r.Prime → p ≠ 2*r+1) → (∀ r : ℕ, r.Prime → p ≠ 4*r+1) →
    (∀ a : ℕ, p-1 ≠ 2^a) →
    let N := p-1
    let Q := (Finset.range p).filter (fun q => q.Prime ∧ 2*q<p)
    let A := Q.filter (fun q => ∀ r ∈ N.primeFactors.erase 2,
      (catalan q : ZMod p) ^ (N/r) ≠ 1)
    Q.card * N.totient ≤ N * A.card

/-- One-sided quadratic character estimate at the same prime indices.
The sum has weight +1 for a square and −1 for a nonsquare. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → p ≠ 41 →
    (∀ r : ℕ, r.Prime → p ≠ 2*r+1) → (∀ r : ℕ, r.Prime → p ≠ 4*r+1) →
    (∀ a : ℕ, p-1 ≠ 2^a) →
    let N := p-1
    let Q := (Finset.range p).filter (fun q => q.Prime ∧ 2*q<p)
    let A := Q.filter (fun q => ∀ r ∈ N.primeFactors.erase 2,
      (catalan q : ZMod p) ^ (N/r) ≠ 1)
    (N : ℤ) * (∑ q ∈ A, if (catalan q : ZMod p)^(N/2) = 1 then (1 : ℤ) else -1) <
      (Q.card * N.totient : ℕ)

lemma catalan_ne_zero_mod {p q : ℕ} (hp : p.Prime) (hq : 2 * q < p) :
    (catalan q : ZMod p) ≠ 0 := by
  intro hz
  have hcat := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hcentral : p ∣ q.centralBinom := by
    rw [← succ_mul_catalan_eq_centralBinom]
    exact dvd_mul_of_dvd_right hcat _
  have hfac : p ∣ (2 * q).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show q ≤ 2 * q by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hcentral _) _
  exact (not_le_of_gt hq) (hp.dvd_factorial.mp hfac)

lemma catalan_primitive_of_prime_divisors {p q : ℕ} (hp : p.Prime) (hq : 2 * q < p)
    (h : ∀ r : ℕ, r.Prime → r ∣ p - 1 → (catalan q : ZMod p) ^ ((p - 1) / r) ≠ 1) :
    IsPrimitiveRootMod (catalan q) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpone : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  exact orderOf_eq_of_pow_and_pow_div_prime hpone
    (ZMod.pow_card_sub_one_eq_one (catalan_ne_zero_mod hp hq)) h

lemma sieve_witness {p : ℕ} (hp : p.Prime) :
    let N := p-1
    let Q := (Finset.range p).filter (fun q => q.Prime ∧ 2*q<p)
    let A := Q.filter (fun q => ∀ r ∈ N.primeFactors.erase 2,
      (catalan q : ZMod p) ^ (N/r) ≠ 1)
    Q.card * N.totient ≤ N * A.card →
    (N : ℤ) * (∑ q ∈ A, if (catalan q : ZMod p)^(N/2) = 1 then (1 : ℤ) else -1) <
      (Q.card * N.totient : ℕ) →
    ∃ q : ℕ, q.Prime ∧ 2*q<p ∧ IsPrimitiveRootMod (catalan q) p := by
  intro N Q A hcount hbias
  have hsurv : ∃ q ∈ A, (catalan q : ZMod p)^(N/2) ≠ 1 := by
    by_contra! h
    have hsum : (∑ q ∈ A, if (catalan q : ZMod p)^(N/2) = 1 then (1 : ℤ) else -1) = A.card := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun q hq => if_pos (h q hq))]
      simp
    rw [hsum] at hbias
    exact (not_lt_of_ge hcount) (by exact_mod_cast hbias)
  obtain ⟨q, hq, htwo⟩ := hsurv
  obtain ⟨hqQ, hodd⟩ := Finset.mem_filter.mp hq
  obtain ⟨hprime, hlt⟩ := (Finset.mem_filter.mp hqQ).2
  refine ⟨q,hprime,hlt,catalan_primitive_of_prime_divisors hp hlt ?_⟩
  intro r hr hd
  by_cases h : r = 2
  · simpa [h] using htwo
  · exact hodd r (Finset.mem_erase.mpr ⟨h, Nat.mem_primeFactors.mpr ⟨hr, hd, by dsimp [N]; have := hp.one_lt; omega⟩⟩)

lemma forty_one : ∃ q : ℕ, q.Prime ∧ 2*q<41 ∧ IsPrimitiveRootMod (catalan q) 41 := by
  refine ⟨7, by decide, by decide, catalan_primitive_of_prime_divisors (by decide) (by decide) ?_⟩
  intro r hr hd
  have hdiv : r ∣ 2^3 * 5 := hd
  have hr25 : r = 2 ∨ r = 5 := by
    rcases hr.dvd_mul.mp hdiv with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h)
  have hc : catalan 7 = 429 := by
    rw [catalan_eq_centralBinom_div]
    decide
  rcases hr25 with rfl | rfl <;> rw [hc] <;> decide

lemma choose_prime_predecessor {p n k : ℕ} (hp : p.Prime) (hn : n+1 = p) (hk : k < p) :
    (n.choose k : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hzero : ((n+1).choose (k+1) : ZMod p) = 0 := by
      rw [hn, ZMod.natCast_eq_zero_iff]
      exact hp.dvd_choose_self (by omega) hk
    rw [Nat.choose_succ_succ, Nat.cast_add, ih (by omega)] at hzero
    rw [pow_succ]
    linear_combination hzero

lemma catalan_safe_half {p r : ℕ} (hp : p.Prime) (hpr : p = 2*r+1) (hr : Odd r) :
    (catalan r : ZMod p) = -2 := by
  have hc := choose_prime_predecessor hp hpr.symm (show r < p by omega)
  rw [hr.neg_one_pow] at hc
  have hm : ((r : ZMod p)+1) * catalan r = (Nat.centralBinom r : ZMod p) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
      congrArg (fun a : ℕ => (a : ZMod p)) (succ_mul_catalan_eq_centralBinom r)
  change _ = ((2*r).choose r : ZMod p) at hm
  rw [hc] at hm
  have hchar : (2 : ZMod p)*r + 1 = 0 := by
    have hh : ((2*r+1 : ℕ) : ZMod p) = 0 := by rw [← hpr]; exact ZMod.natCast_self p
    push_cast at hh
    exact hh
  linear_combination 2 * hm - (catalan r : ZMod p) * hchar

lemma safe_prime_catalan {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p = 2*r+1) :
    ∃ q : ℕ, q.Prime ∧ 2*q < p ∧ IsPrimitiveRootMod (catalan q) p := by
  obtain hr2 | hro := hr.eq_two_or_odd
  · subst r
    subst p
    refine ⟨2, Nat.prime_two, by decide, ?_⟩
    rw [IsPrimitiveRootMod, catalan_two]
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have hodd : Odd r := Nat.odd_iff.mpr hro
  have hrpos := hr.pos
  have hplen : 3 < p := by have := hr.two_le; omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨by omega⟩
  have hz (a : ℕ) (ha : 0 < a) (hap : a < p) : (a : ZMod p) ≠ 0 := by
    exact fun h => (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a p).mp h)).not_gt hap
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using hz 2 (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using hz 3 (by decide) hplen
  have hsquare : (2 : ZMod p)^2 ≠ 1 := by
    intro h
    apply h3
    linear_combination h
  have hpow : (2 : ZMod p)^(2*r) = 1 := by
    convert ZMod.pow_card_sub_one_eq_one h2 using 2 <;> omega
  have horder {g : ZMod p} (hfull : g^(2*r) = 1) (hhalf : g^r ≠ 1) (hsq : g^2 ≠ 1) :
      orderOf g = p-1 := by
    rw [show p-1=2*r by omega]
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity) hfull
    intro l hl hdiv
    rcases hl.dvd_mul.mp hdiv with hl2 | hlr
    · have : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp hl2
      simpa [this] using hhalf
    · have : l = r := (Nat.prime_dvd_prime_iff_eq hl hr).mp hlr
      simpa [this, Nat.mul_div_cancel _ hrpos] using hsq
  by_cases hh : (2 : ZMod p)^r = 1
  · refine ⟨r, hr, by omega, ?_⟩
    rw [IsPrimitiveRootMod, catalan_safe_half hp hpr hodd]
    refine horder ?_ ?_ ?_
    · rw [pow_mul, neg_sq, ← pow_mul]
      exact hpow
    · rw [hodd.neg_pow, hh]
      exact ZMod.neg_one_ne_one
    · rwa [neg_sq]
  · refine ⟨2, Nat.prime_two, by have := hr.two_le; omega, ?_⟩
    rw [IsPrimitiveRootMod, catalan_two, Nat.cast_ofNat]
    exact horder hpow hh hsquare

lemma primitive_of_two_power_nonsquare {p g a : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hpow : p - 1 = 2 ^ a) (hg : (g : ZMod p) ≠ 0) (hns : ¬ IsSquare (g : ZMod p)) :
    IsPrimitiveRootMod g p := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega : 0 < p - 1)
    (ZMod.pow_card_sub_one_eq_one hg)
  intro r hr hdiv
  rw [hpow] at hdiv
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hdiv)
  have hpar := hp.eq_two_or_odd.resolve_left (show p ≠ 2 by omega)
  rw [show (p-1)/2 = p/2 by omega]
  exact fun hh => hns ((ZMod.euler_criterion p hg).mpr hh)

lemma fermat_catalan_witness {p a : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hpow : p - 1 = 2 ^ a) :
    ∃ q : ℕ, Nat.Prime q ∧ 2 * q < p ∧ IsPrimitiveRootMod (catalan q) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have htwo : ¬ IsSquare (2 : ZMod 5) := by decide
  have heq : p = 2 ^ a + 1 := by omega
  have ha : a ≠ 0 := by
    rintro rfl
    simp at heq
    omega
  obtain ⟨b, hb⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) ha (heq ▸ hp)
  rcases b with _ | _ | b
  · simp at hb
    simp [hb] at heq
    omega
  · have hp5 : p = 5 := by norm_num at hb; norm_num [hb] at heq; exact heq
    rw [hp5]
    refine ⟨2, by decide, by decide, ?_⟩
    rw [catalan_two]
    apply primitive_of_two_power_nonsquare (by decide) (by decide) (a := 2) (by decide)
    · decide
    · exact htwo
  · have ha4 : a = 4 * 2 ^ b := by
      rw [hb, pow_add]
      ring
    have hpz : (p : ZMod 5) = 2 := by
      rw [heq, ha4, pow_mul]
      push_cast
      rw [show (16 : ZMod 5) = 1 by decide]
      simp only [one_pow]
      decide
    have hpgt : 6 < p := by
      have hv : 17 ≤ p := calc
        17 = Nat.fermatNumber 2 := by decide
        _ ≤ Nat.fermatNumber (b+2) := Nat.fermatNumber_mono (by omega)
        _ = p := by rw [heq, hb]; rfl
      omega
    refine ⟨3, by decide, by omega, ?_⟩
    rw [catalan_three]
    apply primitive_of_two_power_nonsquare hp hp3 hpow
    · intro hz
      have hd := (ZMod.natCast_eq_zero_iff 5 p).mp hz
      have := Nat.le_of_dvd (by decide : 0 < 5) hd
      omega
    · have hs := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p)
          (by decide) (by omega)
      intro h
      have hc := hs.mpr h
      rw [hpz] at hc
      exact htwo hc

lemma quarter_prime_catalan {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p = 4*r+1) :
    IsPrimitiveRootMod (catalan 2) p := by
  have rr := hr.two_le
  have hrpos := hr.pos
  have hlen : 5 < p := by omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨by omega⟩
  obtain hr2 | hro := hr.eq_two_or_odd
  · subst r
    subst p
    norm_num at hp
  have hmod : p % 8 = 5 := by omega
  have hleg : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight p, hmod]
    decide
  have hhalf : (2 : ZMod p)^(2*r) = -1 := by
    have hcap := (legendreSym.eq_pow p 2).symm
    rw [hleg, show p/2=2*r by omega] at hcap
    simpa using hcap
  have ht : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0<2) hdiv
    omega
  have hfour : (2 : ZMod p)^4 ≠ 1 := by
    intro h
    have hzero : ((15 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h
    have hdiv : p ∣ 3*5 := (ZMod.natCast_eq_zero_iff 15 p).mp hzero
    rcases hp.dvd_mul.mp hdiv with h3 | h5
    · have := Nat.le_of_dvd (by decide : 0<3) h3
      omega
    · have := Nat.le_of_dvd (by decide : 0<5) h5
      omega
  rw [IsPrimitiveRootMod, catalan_two, Nat.cast_ofNat]
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one ht)
  intro l hl hd
  rw [show p-1=4*r by omega] at hd ⊢
  rcases hl.dvd_mul.mp hd with hl4 | hlr
  · have heq := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp
      (hl.dvd_of_dvd_pow (show l ∣ 2^2 from hl4))
    rw [heq, show 4*r/2=2*r by omega, hhalf]
    exact ZMod.neg_one_ne_one
  · have heq := (Nat.prime_dvd_prime_iff_eq hl hr).mp hlr
    simpa [heq, Nat.mul_div_cancel _ hrpos] using hfour

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236308.main := by
  intro hcount hbias p hp hlarge
  by_cases h41 : p = 41
  · subst p
    exact forty_one
  by_cases hsafe : ∃ r : ℕ, r.Prime ∧ p = 2*r+1
  · obtain ⟨r, hr, hpr⟩ := hsafe
    exact safe_prime_catalan hp hr hpr
  by_cases hquarter : ∃ r : ℕ, r.Prime ∧ p = 4*r+1
  · obtain ⟨r, hr, hpr⟩ := hquarter
    have := hr.two_le
    exact ⟨2, Nat.prime_two, by omega, quarter_prime_catalan hp hr hpr⟩
  by_cases hfermat : ∃ a : ℕ, p-1 = 2^a
  · obtain ⟨a, ha⟩ := hfermat
    exact fermat_catalan_witness hp hlarge ha
  push Not at hsafe hquarter hfermat
  exact sieve_witness hp (hcount p hp hlarge h41 hsafe hquarter hfermat)
    (hbias p hp hlarge h41 hsafe hquarter hfermat)

end OMA.R_oeis_a236308_R1
