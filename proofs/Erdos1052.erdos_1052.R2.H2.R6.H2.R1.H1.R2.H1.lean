import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2

/-!
# Forced inclusion of 3 in the simple prime support for small-mass cores

Proves `OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2.H1`: if `5 ≤ a`, `c` is odd with
`∑_{d ∣ c, d > 1} 1 / d ≤ 1 / 100`, and `S` is a finite set of primes not dividing `2 ^ a * c`
satisfying the unitary balance equation, then `3 ∈ S`.

Assuming `3 ∉ S`, every prime `p ∈ S` satisfies `p ≥ 7` and `p % 3 = 1`. Routing each `p ∈ S` to
the least prime factor of `p + 1` inside `S` gives an injective descending path decomposition
bounding `∏_{p ∈ S} (1 + 1 / p)` by `∏_{q ∈ R} (q + 1) / (q - 1)` over root primes `q ∈ R` whose
odd part `d(q) = ordCompl[2] (q + 1)` divides `c`. A uniform `2 ^ v * d` telescoping bound bounds
the Mersenne roots (`d = 1`) by `(4 / 3) * (4 / 3)` and each core fiber (`d ∣ c, d > 1`) by
`1 + 3 / d`, yielding `∏_{d > 1} (1 + 3 / d) ≤ 100 / 97`. Together with `1 + 1 / 2^a ≤ 33 / 32`
and `σ*(c) / c ≤ 101 / 100`, this caps the balance product at `1111 / 582 < 2`, a contradiction.
-/

namespace CoreForcedThree

open scoped BigOperators

private lemma B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by
    rw [one_add_div h3.ne']
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)
    (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private lemma one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by rw [one_add_div hp0]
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

private lemma pow2_mul_telescope (d : ℕ) : ∀ (N m : ℕ) (V : Finset ℕ),
    4 < 2 ^ m * d →
    (∀ v ∈ V, m ≤ v ∧ v < m + N) →
    ∏ v ∈ V, (((2 ^ v * d : ℕ) : ℚ) / (((2 ^ v * d : ℕ) : ℚ) - 2)) ≤
      (((2 ^ m * d : ℕ) : ℚ) / (((2 ^ m * d : ℕ) : ℚ) - 4)) := by
  intro N
  induction N with
  | zero =>
    intro m V h4 hV
    have hVe : V = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
      have := hV v hv; omega
    rw [hVe, Finset.prod_empty]
    have hx : (4 : ℚ) < ((2 ^ m * d : ℕ) : ℚ) := by exact_mod_cast h4
    rw [le_div_iff₀ (by linarith)]
    linarith
  | succ N ih =>
    intro m V h4 hV
    set x : ℚ := ((2 ^ m * d : ℕ) : ℚ)
    have hx4 : (4 : ℚ) < x := by dsimp only [x]; exact_mod_cast h4
    have h4next : 4 < 2 ^ (m + 1) * d := by
      have h2x : 2 ^ (m + 1) * d = 2 * (2 ^ m * d) := by rw [pow_succ]; ring
      omega
    have hV' : ∀ v ∈ V.erase m, m + 1 ≤ v ∧ v < (m + 1) + N := by
      intro v hv
      obtain ⟨hvm, hvV⟩ := Finset.mem_erase.mp hv
      have := hV v hvV
      omega
    have hih := ih (m + 1) (V.erase m) h4next hV'
    have hy : ((2 ^ (m + 1) * d : ℕ) : ℚ) = 2 * x := by
      dsimp only [x]
      rw [pow_succ]
      push_cast
      ring
    have hsimp : ((2 ^ (m + 1) * d : ℕ) : ℚ) / (((2 ^ (m + 1) * d : ℕ) : ℚ) - 4) =
        x / (x - 2) := by
      rw [hy]
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    rw [hsimp] at hih
    by_cases hm : m ∈ V
    · have hfm : (0 : ℚ) ≤ x / (x - 2) := div_nonneg (by linarith) (by linarith)
      have hmul : (x / (x - 2)) * (x / (x - 2)) ≤ x / (x - 4) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
        nlinarith
      calc ∏ v ∈ V, (((2 ^ v * d : ℕ) : ℚ) / (((2 ^ v * d : ℕ) : ℚ) - 2))
          = (x / (x - 2)) *
              ∏ v ∈ V.erase m, (((2 ^ v * d : ℕ) : ℚ) / (((2 ^ v * d : ℕ) : ℚ) - 2)) :=
            (Finset.mul_prod_erase V
              (fun v : ℕ => (((2 ^ v * d : ℕ) : ℚ) / (((2 ^ v * d : ℕ) : ℚ) - 2))) hm).symm
        _ ≤ (x / (x - 2)) * (x / (x - 2)) := mul_le_mul_of_nonneg_left hih hfm
        _ ≤ x / (x - 4) := hmul
    · rw [Finset.erase_eq_of_notMem hm] at hih
      refine hih.trans ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith

private lemma prod_one_add_mul_one_sub_sum_le_one (D : Finset ℕ) (a : ℕ → ℚ)
    (ha : ∀ d ∈ D, 0 ≤ a d) (hsum : ∑ d ∈ D, a d ≤ 1) :
    (∏ d ∈ D, (1 + a d)) * (1 - ∑ d ∈ D, a d) ≤ 1 := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx] at hsum
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have has : ∀ d ∈ s, 0 ≤ a d := fun d hd => ha d (Finset.mem_insert_of_mem hd)
    have hs_nn : 0 ≤ ∑ d ∈ s, a d := Finset.sum_nonneg has
    have hs_le : ∑ d ∈ s, a d ≤ 1 := by linarith
    have hP_nn : 0 ≤ ∏ d ∈ s, (1 + a d) :=
      Finset.prod_nonneg fun d hd => by linarith [has d hd]
    have hih := ih has hs_le
    nlinarith [mul_nonneg hax hs_nn, mul_nonneg hax hax]

private lemma prod_two_pow_mul {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) =
      (1 + 2 ^ a) * ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) := by
  have h2a : 2 ^ a ≠ 0 := pow_ne_zero a (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2ndvd : ¬ 2 ∣ c := fun h => by obtain ⟨k, hk⟩ := hc; omega
  have h2not : 2 ∉ c.primeFactors := fun h => h2ndvd (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul h2a hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.prod_union (Finset.disjoint_singleton_left.mpr h2not), Finset.prod_singleton]
  have hf2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2ndvd, add_zero]
  rw [hf2]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : p ≠ 2 := fun h => h2not (h ▸ hp)
  rw [Nat.factorization_mul h2a hc0, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hp2, zero_add]

private lemma core_abundancy_le {c : ℕ} (hc : 0 < c)
    (hmass : (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) ≤ 1 / 100) :
    ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) / (c : ℚ) ≤ 101 / 100 := by
  classical
  have hc0 : c ≠ 0 := hc.ne'
  let f : Finset ℕ → ℕ := fun A => ∏ p ∈ A, p ^ c.factorization p
  have hf_ne : ∀ A ⊆ c.primeFactors, f A ≠ 0 := fun A hA =>
    Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hA hp)).ne_zero
  have hf_fac : ∀ A ⊆ c.primeFactors, ∀ q : ℕ,
      (f A).factorization q = if q ∈ A then c.factorization q else 0 := by
    intro A hA q
    rw [Nat.factorization_prod (fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hA hp)).ne_zero), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun p hp => by
      rw [(Nat.prime_of_mem_primeFactors (hA hp)).factorization_pow, Finsupp.single_apply])]
    exact Finset.sum_ite_eq' A q _
  have hf_pf : ∀ A ⊆ c.primeFactors, (f A).primeFactors = A := by
    intro A hA
    ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hf_fac A hA]
    split_ifs with hq
    · exact iff_of_true
        (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hA hq)) hq
    · simp [hq]
  have hf_dvd : ∀ A ⊆ c.primeFactors, f A ∣ c := fun A hA =>
    (Nat.factorization_le_iff_dvd (hf_ne A hA) hc0).mp fun q => by
      rw [hf_fac A hA]; split_ifs <;> simp
  have hprod_le : ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) ≤ ∑ d ∈ c.divisors, d := by
    rw [Finset.prod_one_add]
    have hinj : ∀ A ∈ c.primeFactors.powerset, ∀ B ∈ c.primeFactors.powerset,
        f A = f B → A = B := by
      intro A hA B hB hab
      have h := congrArg Nat.primeFactors hab
      rwa [hf_pf A (Finset.mem_powerset.mp hA), hf_pf B (Finset.mem_powerset.mp hB)] at h
    calc ∑ A ∈ c.primeFactors.powerset, f A
        = ∑ d ∈ c.primeFactors.powerset.image f, d :=
          (Finset.sum_image (f := fun x : ℕ => x) hinj).symm
      _ ≤ ∑ d ∈ c.divisors, d := Finset.sum_le_sum_of_subset fun d hd => by
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hd
          exact Nat.mem_divisors.mpr ⟨hf_dvd A (Finset.mem_powerset.mp hA), hc0⟩
  have hsum_eq : ((∑ d ∈ c.divisors, d : ℕ) : ℚ) / (c : ℚ) =
      ∑ d ∈ c.divisors, 1 / (d : ℚ) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_nbij (fun d => c / d) ?_ ?_ ?_ ?_
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hc0⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      have h1 := Nat.mem_divisors.mp (Finset.mem_coe.mp hd₁)
      have h2 := Nat.mem_divisors.mp (Finset.mem_coe.mp hd₂)
      calc d₁ = c / (c / d₁) := (Nat.div_div_self h1.1 hc0).symm
        _ = c / (c / d₂) := by rw [heq]
        _ = d₂ := Nat.div_div_self h2.1 hc0
    · intro d hd
      have h := Nat.mem_divisors.mp (Finset.mem_coe.mp hd)
      exact ⟨c / d,
        Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd h.1, hc0⟩),
        Nat.div_div_self h.1 hc0⟩
    · intro d hd
      have h := Nat.mem_divisors.mp hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hqpos : 0 < c / d := Nat.div_pos (Nat.le_of_dvd hc h.1) hdpos
      have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
      have hqQ : ((c / d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hqpos.ne'
      rw [div_eq_div_iff hcQ hqQ, one_mul]
      exact_mod_cast Nat.mul_div_cancel' h.1
  have hdiv_split : c.divisors = insert 1 (c.divisors.filter (fun d => 1 < d)) := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, hc0'⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hc
      by_cases h1 : d = 1
      · exact Or.inl h1
      · exact Or.inr ⟨⟨hd, hc0'⟩, by omega⟩
    · rintro (rfl | ⟨h, _⟩)
      · exact ⟨one_dvd c, hc0⟩
      · exact h
  have h1not : (1 : ℕ) ∉ c.divisors.filter (fun d => 1 < d) := by simp
  have hcQpos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
  have hdiv_le : ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) / (c : ℚ) ≤
      ((∑ d ∈ c.divisors, d : ℕ) : ℚ) / (c : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hprod_le) hcQpos.le
  rw [hsum_eq, hdiv_split, Finset.sum_insert h1not] at hdiv_le
  have h1q : (1 : ℚ) / ((1 : ℕ) : ℚ) = 1 := by norm_num
  rw [h1q] at hdiv_le
  linarith

end CoreForcedThree

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2.H1 := by
  classical
  intro a c ha hc _ hmass S hSpr hbal
  by_contra h3notS
  have hcpos : 0 < c := hc.pos
  have hc0 : c ≠ 0 := hcpos.ne'
  set D := c.divisors.filter (fun d => 1 < d)
  have hd_ge_100 : ∀ d ∈ D, 100 ≤ d := by
    intro d hd
    have h1d : 1 / (d : ℚ) ≤ ∑ x ∈ D, 1 / (x : ℚ) :=
      Finset.single_le_sum (f := fun x : ℕ => (1 : ℚ) / (x : ℚ)) (fun x _ => by positivity) hd
    have hle : 1 / (d : ℚ) ≤ 1 / 100 := h1d.trans hmass
    have hdpos : 0 < d := by have := (Finset.mem_filter.mp hd).2; omega
    have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hdpos
    rw [div_le_div_iff₀ hdQ (by norm_num)] at hle
    have h100Q : (100 : ℚ) ≤ (d : ℚ) := by linarith
    exact_mod_cast h100Q
  have h3ndvd_c : ¬ 3 ∣ c := by
    intro h3c
    have h3D : 3 ∈ D := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h3c, hc0⟩, by decide⟩
    have := hd_ge_100 3 h3D
    omega
  have h3ndvd_rhs : ¬ 3 ∣ 2 * (2 ^ a * c) * ∏ p ∈ S, p := by
    intro h3
    rcases Nat.prime_three.dvd_mul.mp h3 with hleft | hprod
    · rcases Nat.prime_three.dvd_mul.mp hleft with h2 | h2ac
      · exact absurd h2 (by decide)
      · rcases Nat.prime_three.dvd_mul.mp h2ac with h2a | h3c
        · exact absurd (Nat.prime_three.dvd_of_dvd_pow h2a) (by decide)
        · exact h3ndvd_c h3c
    · obtain ⟨p, hpS, h3p⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff id).mp hprod
      have hpp : p.Prime := (hSpr p hpS).1
      have h3eq : 3 = p := ((Nat.dvd_prime hpp).mp h3p).resolve_left (by decide)
      exact h3notS (h3eq ▸ hpS)
  have hS_ge7 : ∀ p ∈ S, 7 ≤ p ∧ p ≠ 2 := by
    intro p hpS
    have hpp : p.Prime := (hSpr p hpS).1
    have hp2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpS
      exact (hSpr 2 hpS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c)
    have hp3 : p ≠ 3 := fun h => h3notS (h ▸ hpS)
    have h3n1p : ¬ 3 ∣ 1 + p := by
      intro h3
      have hd1 : 3 ∣ ∏ x ∈ S, (1 + x) := h3.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hpS)
      have hdlhs : 3 ∣ (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
          ∏ x ∈ S, (1 + x) := dvd_mul_of_dvd_right hd1 _
      rw [hbal] at hdlhs
      exact h3ndvd_rhs hdlhs
    have hp_odd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
    have hp_ge2 : 2 ≤ p := hpp.two_le
    refine ⟨?_, hp2⟩
    by_contra hlt
    have hcases : p = 5 := by omega
    rw [hcases] at h3n1p
    exact h3n1p (by decide)
  -- Define routing map g(p) = least prime in S dividing p + 1 (or 0 if none)
  let g : ℕ → ℕ := fun p =>
    if h : (S.filter (fun r => r ∣ p + 1)).Nonempty then (S.filter (fun r => r ∣ p + 1)).min' h else 0
  have hg_spec : ∀ p, g p ∈ S → g p ∣ p + 1 := by
    intro p hgp
    by_cases hne : (S.filter (fun r => r ∣ p + 1)).Nonempty
    · have hmem : g p ∈ S.filter (fun r => r ∣ p + 1) := by
        dsimp only [g]; rw [dif_pos hne]; exact Finset.min'_mem _ hne
      exact (Finset.mem_filter.mp hmem).2
    · have hg0 : g p = 0 := by dsimp only [g]; rw [dif_neg hne]
      rw [hg0] at hgp
      exact absurd (hSpr 0 hgp).1 (by decide)
  have hg_2mul : ∀ p ∈ S, g p ∈ S → 2 * g p ≤ p + 1 := by
    intro p hpS hgp
    have hd : g p ∣ p + 1 := hg_spec p hgp
    have hpp : p.Prime := (hSpr p hpS).1
    have hgp_pr : (g p).Prime := (hSpr (g p) hgp).1
    have hp_odd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left (hS_ge7 p hpS).2
    have hgp_ne2 : g p ≠ 2 := (hS_ge7 (g p) hgp).2
    have hcop : Nat.Coprime 2 (g p) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hgp_ne2 (((Nat.dvd_prime hgp_pr).mp h).resolve_left (by decide)).symm
    have h2dvd : 2 * g p ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd (by omega) hd
    exact Nat.le_of_dvd (Nat.succ_pos p) h2dvd
  have hg_inj : ∀ p ∈ S, ∀ p' ∈ S, g p ∈ S → g p = g p' → p = p' := by
    intro p hpS p' hp'S hgp heq
    by_contra hne
    set r := g p
    have hrS : r ∈ S := hgp
    have hrp : r ∣ 1 + p := by simpa [add_comm] using hg_spec p hgp
    have hrp' : r ∣ 1 + p' := by
      have : r ∣ p' + 1 := by rw [heq]; exact hg_spec p' (heq ▸ hgp)
      simpa [add_comm] using this
    have hsub : ({p, p'} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hprod_dvd : (1 + p) * (1 + p') ∣ ∏ x ∈ S, (1 + x) := by
      have h := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1 + x) hsub
      rwa [Finset.prod_insert (show p ∉ ({p'} : Finset ℕ) by simpa using hne),
        Finset.prod_singleton] at h
    have hr2_rhs : r ^ 2 ∣ 2 * (2 ^ a * c) * ∏ x ∈ S, x := by
      rw [← hbal]
      have h1 : r ^ 2 ∣ (1 + p) * (1 + p') := by rw [sq]; exact Nat.mul_dvd_mul hrp hrp'
      exact dvd_mul_of_dvd_right (h1.trans hprod_dvd) _
    have hrpr : r.Prime := (hSpr r hrS).1
    have hr_ne2 : r ≠ 2 := (hS_ge7 r hrS).2
    have hcop1 : Nat.Coprime (r ^ 2) (2 * (2 ^ a * c)) := by
      refine (hrpr.coprime_iff_not_dvd.mpr ?_).pow_left 2
      intro hd
      rcases hrpr.dvd_mul.mp hd with h2 | h2ac
      · exact hr_ne2 (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hrpr.ne_one)
      · exact (hSpr r hrS).2 h2ac
    have hr2_prodS : r ^ 2 ∣ ∏ x ∈ S, x := hcop1.dvd_of_dvd_mul_left hr2_rhs
    rw [← Finset.mul_prod_erase S (fun x => x) hrS] at hr2_prodS
    have hcop2 : Nat.Coprime (r ^ 2) (∏ x ∈ S.erase r, x) := by
      refine (Nat.coprime_prod_right_iff.mpr fun x hx => ?_).pow_left 2
      obtain ⟨hxr, hxS⟩ := Finset.mem_erase.mp hx
      exact (Nat.coprime_primes hrpr (hSpr x hxS).1).mpr hxr.symm
    have hr2_r : r ^ 2 ∣ r := hcop2.dvd_of_dvd_mul_right hr2_prodS
    have hle := Nat.le_of_dvd hrpr.pos hr2_r
    have hr2 : 2 ≤ r := hrpr.two_le
    nlinarith
  let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hpath : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ S.filter (fun q => g q ∉ S), B q := by
    refine CoreForcedThree.path_bound g B S.card S rfl
      (fun p hp => (hSpr p hp).1.pos)
      (fun p hp hgp => by have := hg_2mul p hp hgp; have := (hS_ge7 (g p) hgp).1; omega)
      hg_inj
      (fun p hp => CoreForcedThree.one_add_le_B (by have := (hS_ge7 p hp).1; omega))
      (fun p hp hgp => CoreForcedThree.B_step (by have := (hS_ge7 (g p) hgp).1; omega)
        (hg_2mul p hp hgp))
  -- Analyze roots R = {q ∈ S | g q ∉ S}
  set R := S.filter (fun q => g q ∉ S)
  have hR_noS : ∀ q ∈ R, ∀ r ∈ S, ¬ r ∣ q + 1 := by
    intro q hqR r hrS hrdvd
    have hne : (S.filter (fun t => t ∣ q + 1)).Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hrS, hrdvd⟩⟩
    have hmem : g q ∈ S := by
      dsimp only [g]; rw [dif_pos hne]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
    exact (Finset.mem_filter.mp hqR).2 hmem
  have hR_dvd_c : ∀ q ∈ R, ordCompl[2] (q + 1) ∣ c := by
    intro q hqR
    have hqS : q ∈ S := (Finset.mem_filter.mp hqR).1
    set d := ordCompl[2] (q + 1)
    have hd_dvd_q1 : d ∣ q + 1 := Nat.ordCompl_dvd (q + 1) 2
    have hd_rhs : d ∣ 2 * (2 ^ a * c) * ∏ x ∈ S, x := by
      rw [← hbal]
      have h1 : d ∣ 1 + q := by simpa [add_comm] using hd_dvd_q1
      exact dvd_mul_of_dvd_right (h1.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hqS)) _
    have hd_ndvd2 : ¬ 2 ∣ d := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)
    have hcop_2 : Nat.Coprime d 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hd_ndvd2).symm
    have hcop_S : Nat.Coprime d (∏ x ∈ S, x) :=
      Nat.coprime_prod_right_iff.mpr fun r hrS =>
        ((hSpr r hrS).1.coprime_iff_not_dvd.mpr fun h =>
          hR_noS q hqR r hrS (h.trans hd_dvd_q1)).symm
    have hd_2ac : d ∣ 2 * (2 ^ a * c) := hcop_S.dvd_of_dvd_mul_right hd_rhs
    have hd_ac : d ∣ 2 ^ a * c := hcop_2.dvd_of_dvd_mul_left hd_2ac
    exact (hcop_2.pow_right a).dvd_of_dvd_mul_left hd_ac
  have hB_eq : ∀ q ∈ R, B q =
      (((2 ^ (q + 1).factorization 2 * ordCompl[2] (q + 1) : ℕ) : ℚ) /
        (((2 ^ (q + 1).factorization 2 * ordCompl[2] (q + 1) : ℕ) : ℚ) - 2)) := by
    intro q hqR
    have hfac : 2 ^ (q + 1).factorization 2 * ordCompl[2] (q + 1) = q + 1 :=
      Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    dsimp only [B]
    rw [hfac]
    push_cast
    ring_nf
  have hB_nn : ∀ q ∈ R, 0 ≤ B q := fun q hqR => by
    have hq7 : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hS_ge7 q (Finset.mem_filter.mp hqR).1).1
    dsimp only [B]
    exact div_nonneg (by linarith) (by linarith)
  -- Split R into R1 (d = 1) and R2 (1 < d)
  set R1 := R.filter (fun q => ordCompl[2] (q + 1) = 1)
  set R2 := R.filter (fun q => 1 < ordCompl[2] (q + 1))
  have hR_split : R = R1 ∪ R2 := by
    ext q
    simp only [R1, R2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hqR
      have hdpos : 0 < ordCompl[2] (q + 1) := by
        have hfac := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
        by_contra h0
        have h0' : ordCompl[2] (q + 1) = 0 := Nat.eq_zero_of_not_pos h0
        rw [h0', mul_zero] at hfac
        omega
      by_cases h1 : ordCompl[2] (q + 1) = 1
      · exact Or.inl ⟨hqR, h1⟩
      · exact Or.inr ⟨hqR, by omega⟩
    · rintro (⟨hqR, _⟩ | ⟨hqR, _⟩) <;> exact hqR
  have hR_disj : Disjoint R1 R2 := Finset.disjoint_left.mpr fun q h1 h2 => by
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  -- Bound R1 product by (4 / 3) * (4 / 3)
  have hR1_le : ∏ q ∈ R1, B q ≤ (4 / 3 : ℚ) * (4 / 3 : ℚ) := by
    set R1' := R1.erase 7
    have hR1'_le : ∏ q ∈ R1', B q ≤ 4 / 3 := by
      let v : ℕ → ℕ := fun q => (q + 1).factorization 2
      have hv_inj : ∀ q₁ ∈ R1', ∀ q₂ ∈ R1', v q₁ = v q₂ → q₁ = q₂ := by
        intro q₁ hq₁ q₂ hq₂ heq
        have hd1 : ordCompl[2] (q₁ + 1) = 1 :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq₁)).2
        have hd2 : ordCompl[2] (q₂ + 1) = 1 :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq₂)).2
        have h1 := Nat.ordProj_mul_ordCompl_eq_self (q₁ + 1) 2
        have h2 := Nat.ordProj_mul_ordCompl_eq_self (q₂ + 1) 2
        rw [hd1, mul_one] at h1
        rw [hd2, mul_one] at h2
        change (q₁ + 1).factorization 2 = (q₂ + 1).factorization 2 at heq
        rw [heq] at h1
        omega
      have hrewrite : ∏ q ∈ R1', B q =
          ∏ k ∈ R1'.image v, (((2 ^ k * 1 : ℕ) : ℚ) / (((2 ^ k * 1 : ℕ) : ℚ) - 2)) := by
        rw [Finset.prod_image hv_inj]
        refine Finset.prod_congr rfl fun q hq => ?_
        have hqR1 := Finset.mem_of_mem_erase hq
        have hqR := (Finset.mem_filter.mp hqR1).1
        have hd1 := (Finset.mem_filter.mp hqR1).2
        rw [hB_eq q hqR, hd1]
      rw [hrewrite]
      set V := R1'.image v
      have hV_bounds : ∀ k ∈ V, 4 ≤ k ∧ k < 4 + (V.sup id + 1) := by
        intro k hk
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hqne7, hqR1⟩ := Finset.mem_erase.mp hq
        obtain ⟨hqR, hd1⟩ := Finset.mem_filter.mp hqR1
        have hq7 : 7 ≤ q := (hS_ge7 q (Finset.mem_filter.mp hqR).1).1
        have hfac := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
        rw [hd1, mul_one] at hfac
        have h4k : 4 ≤ v q := by
          by_contra hlt
          have hle8 : 2 ^ v q ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
          dsimp only [v] at hle8
          omega
        have hsup : v q ≤ V.sup id := Finset.le_sup (f := id) (Finset.mem_image_of_mem v hq)
        exact ⟨h4k, by omega⟩
      have htel := CoreForcedThree.pow2_mul_telescope 1 (V.sup id + 1) 4 V (by decide) hV_bounds
      exact htel.trans (by norm_num)
    by_cases h7 : 7 ∈ R1
    · rw [← Finset.mul_prod_erase R1 B h7]
      have hB7 : B 7 = 4 / 3 := by dsimp only [B]; norm_num
      rw [hB7]
      exact mul_le_mul_of_nonneg_left hR1'_le (by norm_num)
    · have hR1eq : R1' = R1 := Finset.erase_eq_of_notMem h7
      rw [hR1eq] at hR1'_le
      linarith
  -- Bound R2 product by 100 / 97
  have hR2_le : ∏ q ∈ R2, B q ≤ 100 / 97 := by
    have hmaps : ∀ q ∈ R2, ordCompl[2] (q + 1) ∈ D := by
      intro q hq2
      obtain ⟨hqR, hd1⟩ := Finset.mem_filter.mp hq2
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hR_dvd_c q hqR, hc0⟩, hd1⟩
    rw [← Finset.prod_fiberwise_of_maps_to hmaps B]
    have hfib : ∀ d ∈ D,
        ∏ q ∈ R2.filter (fun q => ordCompl[2] (q + 1) = d), B q ≤ 1 + 3 / (d : ℚ) := by
      intro d hdD
      set F := R2.filter (fun q => ordCompl[2] (q + 1) = d)
      let v : ℕ → ℕ := fun q => (q + 1).factorization 2
      have hv_inj : ∀ q₁ ∈ F, ∀ q₂ ∈ F, v q₁ = v q₂ → q₁ = q₂ := by
        intro q₁ hq₁ q₂ hq₂ heq
        have hd1 : ordCompl[2] (q₁ + 1) = d := (Finset.mem_filter.mp hq₁).2
        have hd2 : ordCompl[2] (q₂ + 1) = d := (Finset.mem_filter.mp hq₂).2
        have h1 := Nat.ordProj_mul_ordCompl_eq_self (q₁ + 1) 2
        have h2 := Nat.ordProj_mul_ordCompl_eq_self (q₂ + 1) 2
        rw [hd1] at h1
        rw [hd2] at h2
        change (q₁ + 1).factorization 2 = (q₂ + 1).factorization 2 at heq
        rw [heq] at h1
        omega
      have hrewrite : ∏ q ∈ F, B q =
          ∏ k ∈ F.image v, (((2 ^ k * d : ℕ) : ℚ) / (((2 ^ k * d : ℕ) : ℚ) - 2)) := by
        rw [Finset.prod_image hv_inj]
        refine Finset.prod_congr rfl fun q hq => ?_
        have hqR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have hqd := (Finset.mem_filter.mp hq).2
        rw [hB_eq q hqR, hqd]
      rw [hrewrite]
      set V := F.image v
      have hd100 : 100 ≤ d := hd_ge_100 d hdD
      have hV_bounds : ∀ k ∈ V, 1 ≤ k ∧ k < 1 + (V.sup id + 1) := by
        intro k hk
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
        have hqR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have hqS := (Finset.mem_filter.mp hqR).1
        have hq_odd : q % 2 = 1 :=
          (hSpr q hqS).1.eq_two_or_odd.resolve_left (hS_ge7 q hqS).2
        have h2dvd : 2 ∣ q + 1 := by omega
        have h1k : 1 ≤ v q :=
          (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero q)).mp h2dvd
        have hsup : v q ≤ V.sup id := Finset.le_sup (f := id) (Finset.mem_image_of_mem v hq)
        exact ⟨h1k, by omega⟩
      have htel := CoreForcedThree.pow2_mul_telescope d (V.sup id + 1) 1 V (by omega) hV_bounds
      refine htel.trans ?_
      have hdQ : (100 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd100
      have hlhs : ((2 ^ 1 * d : ℕ) : ℚ) = 2 * (d : ℚ) := by push_cast; ring
      rw [hlhs]
      have hrhs : (1 : ℚ) + 3 / (d : ℚ) = ((d : ℚ) + 3) / (d : ℚ) := by
        rw [one_add_div (by linarith)]
      rw [hrhs, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hprod_D : ∏ d ∈ D, ∏ q ∈ R2.filter (fun q => ordCompl[2] (q + 1) = d), B q ≤
        ∏ d ∈ D, (1 + 3 / (d : ℚ)) := by
      refine Finset.prod_le_prod (fun d _ => Finset.prod_nonneg fun q hq =>
        hB_nn q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) hfib
    refine hprod_D.trans ?_
    have hsum3 : ∑ d ∈ D, (3 / (d : ℚ)) ≤ 3 / 100 := by
      have heq : ∑ d ∈ D, (3 / (d : ℚ)) = 3 * ∑ d ∈ D, (1 / (d : ℚ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
      rw [heq]
      linarith
    have hbound := CoreForcedThree.prod_one_add_mul_one_sub_sum_le_one D (fun d => 3 / (d : ℚ))
      (fun d _ => by positivity) (by linarith)
    have hP_nn : 0 ≤ ∏ d ∈ D, (1 + 3 / (d : ℚ)) :=
      Finset.prod_nonneg fun d _ => by positivity
    nlinarith
  -- Combine bounds on ∏_{p ∈ S} (1 + 1 / p)
  have hS_le : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ ((4 / 3 : ℚ) * (4 / 3 : ℚ)) * (100 / 97 : ℚ) := by
    refine hpath.trans ?_
    change ∏ q ∈ R, B q ≤ _
    rw [hR_split, Finset.prod_union hR_disj]
    have hR1_nn : 0 ≤ ∏ q ∈ R1, B q :=
      Finset.prod_nonneg fun q hq => hB_nn q (Finset.mem_filter.mp hq).1
    have hR2_nn : 0 ≤ ∏ q ∈ R2, B q :=
      Finset.prod_nonneg fun q hq => hB_nn q (Finset.mem_filter.mp hq).1
    exact mul_le_mul hR1_le hR2_le hR2_nn (by norm_num)
  -- Convert balance equation into rational product identity
  have hbal' := hbal
  rw [CoreForcedThree.prod_two_pow_mul (by omega : 0 < a) hc] at hbal'
  have hbalQ :
      (((1 + 2 ^ a : ℕ) : ℚ) / ((2 ^ a : ℕ) : ℚ)) *
      (((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) / (c : ℚ)) *
      (∏ p ∈ S, (1 + 1 / (p : ℚ))) = 2 := by
    have h2aQ : ((2 ^ a : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero a (by decide : 2 ≠ 0)
    have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
    have hSQ : (∏ p ∈ S, (p : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hSpr p hp).1.ne_zero
    have hS_eq : ∏ p ∈ S, (1 + 1 / (p : ℚ)) =
        (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) / (∏ p ∈ S, (p : ℚ)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast (hSpr p hp).1.ne_zero
      rw [one_add_div hpQ]
      push_cast
      ring_nf
    rw [hS_eq]
    have hcast :
        ((1 + 2 ^ a : ℕ) : ℚ) *
          ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) *
          (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) =
        2 * (((2 ^ a : ℕ) : ℚ) * (c : ℚ)) * (∏ p ∈ S, (p : ℚ)) := by
      have hS1 : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) = ∏ p ∈ S, ((1 + p : ℕ) : ℚ) :=
        Nat.cast_prod (fun p => 1 + p) S
      have hS2 : ((∏ p ∈ S, p : ℕ) : ℚ) = ∏ p ∈ S, (p : ℚ) :=
        Nat.cast_prod (fun p => p) S
      rw [← hS1, ← hS2]
      exact_mod_cast hbal'
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_iff (mul_ne_zero (mul_ne_zero h2aQ hcQ) hSQ)]
    linarith
  have h2a_le : (((1 + 2 ^ a : ℕ) : ℚ) / ((2 ^ a : ℕ) : ℚ)) ≤ 33 / 32 := by
    have h32 : (32 : ℕ) ≤ 2 ^ a := by
      calc (32 : ℕ) = 2 ^ 5 := by decide
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    have h32Q : (32 : ℚ) ≤ ((2 ^ a : ℕ) : ℚ) := by exact_mod_cast h32
    have hnum : ((1 + 2 ^ a : ℕ) : ℚ) = 1 + ((2 ^ a : ℕ) : ℚ) := by push_cast; ring
    rw [hnum, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hc_le : ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) / (c : ℚ) ≤
      101 / 100 :=
    CoreForcedThree.core_abundancy_le hcpos hmass
  have h2a_nn : 0 ≤ (((1 + 2 ^ a : ℕ) : ℚ) / ((2 ^ a : ℕ) : ℚ)) := by positivity
  have hc_nn : 0 ≤ ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) / (c : ℚ) := by
    positivity
  have hS_nn : 0 ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have h12 :
      (((1 + 2 ^ a : ℕ) : ℚ) / ((2 ^ a : ℕ) : ℚ)) *
        (((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) / (c : ℚ)) ≤
      (33 / 32 : ℚ) * (101 / 100 : ℚ) :=
    mul_le_mul h2a_le hc_le hc_nn (by norm_num)
  have h123 :
      (((1 + 2 ^ a : ℕ) : ℚ) / ((2 ^ a : ℕ) : ℚ)) *
        (((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) : ℕ) : ℚ) / (c : ℚ)) *
        (∏ p ∈ S, (1 + 1 / (p : ℚ))) ≤
      ((33 / 32 : ℚ) * (101 / 100 : ℚ)) * (((4 / 3 : ℚ) * (4 / 3 : ℚ)) * (100 / 97 : ℚ)) :=
    mul_le_mul h12 hS_le hS_nn (by norm_num)
  rw [hbalQ] at h123
  norm_num at h123
