import OMAStatements.S_mo_324100

/-!
# Counting failures by the prime factors of a binomial coefficient

Factor the binomial coefficient `choose (n+h) h = u*v`. Distribute the
factors `h! * u` and `v` across the terms of the interval. In a term
`a * b ≥ X` whose largest prime factor is at most its square root, a prime
value of `b` forces `a² ≥ X`. A value `b = 1` forces `a² ≥ X²`. Thus a
failure costs either two prime factors counted with multiplicity or a
corresponding contribution from `a²`.

The first hypothesis is proved below. The second estimates one explicit
product over the prime factors of the binomial coefficient. Putting a prime
`p` in `u` costs `p²`, and putting it in `v` costs `X = n+1`, so one can
always take the cheaper choice. With `n ≥ (h!)²`, a prime factor count
below `h + ⌊h/k⌋` already suffices.

The original question is due to Penchez (MathOverflow 324100). For related
binomial factorizations see Erdős, Lacampagne and Selfridge, Acta Arith.
49 (1988), 507–523. The common-multiple linear forms also occur in
Weisenberg's observation on Erdős problem 891. For almost-prime bounds on
products of linear forms see Maynard, “Almost-prime k-tuples”, arXiv:1205.4610.
Credit: @UlteriorAI.
-/

namespace OMA.R_mo_324100_R1

open Finset ArithmeticFunction OMA.S_mo_324100
open scoped ArithmeticFunction.Omega

/-- The number of offsets at which the largest prime factor is at most the
square root is bounded in terms of the binomial coefficient. -/
def H1 : Prop :=
  ∀ n h u v : ℕ, (n + h).choose h = u * v →
    let s := (range h).filter (fun j => P (n + 1 + j) ^ 2 ≤ n + 1 + j)
    (n + 1) ^ (h + s.card) ≤ (h.factorial * u) ^ 2 * (n + 1) ^ (Ω v)

/-- A binomial coefficient whose product of truncated prime squares beats
the threshold for `h / k` failures. The product counts multiplicities. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ n h : ℕ, 1 ≤ n ∧ k ≤ h ∧
    h.factorial ^ 2 * (((n + h).choose h).primeFactorsList.map
      (fun p => min (p ^ 2) (n + 1))).prod < (n + 1) ^ (h + h / k)

/-- If the factor charged to the binomial coefficient is prime and the
term fails, that prime is at most the complementary factor. -/
lemma factor_bound {X a b : ℕ} (hX : 1 ≤ X) (hab : X ≤ a * b) :
    X ^ (1 + if P (a * b) ^ 2 ≤ a * b then 1 else 0) ≤ a ^ 2 * X ^ (Ω b) := by
  have ha := Nat.pos_of_mul_pos_right (hX.trans hab)
  have hb := Nat.pos_of_mul_pos_left (hX.trans hab)
  have ha2 : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ ha
  have hexp : (1 + if P (a * b) ^ 2 ≤ a * b then 1 else 0) ≤ 2 := by split <;> decide
  by_cases hunit : b = 1
  · subst b
    simp only [mul_one, cardFactors_one, pow_zero] at hab ⊢
    simp only [mul_one] at hexp
    exact (Nat.pow_le_pow_right hX hexp).trans (Nat.pow_le_pow_left hab 2)
  by_cases hp : b.Prime
  · rw [cardFactors_eq_one_iff_prime.mpr hp, pow_one]
    by_cases hbad : P (a * b) ^ 2 ≤ a * b
    · have hmem : b ∈ (a * b).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_left _ _, (Nat.mul_pos ha hb).ne'⟩
      have hmax : b ≤ P (a * b) := Finset.le_sup (f := id) hmem
      have hsq : b * b ≤ a * b := by
        simpa [pow_two] using (Nat.pow_le_pow_left hmax 2).trans hbad
      have hba : b ≤ a := Nat.le_of_mul_le_mul_right hsq hb
      have hcost : X ≤ a ^ 2 := by simpa [pow_two] using hab.trans (Nat.mul_le_mul_left a hba)
      rw [if_pos hbad]
      simpa [pow_two] using Nat.mul_le_mul_right X hcost
    · simpa [hbad] using (Nat.mul_le_mul_right X ha2)
  have hpos := cardFactors_pos_iff_one_lt.mpr (show 1 < b by omega)
  have hne : Ω b ≠ 1 := fun h => hp (cardFactors_eq_one_iff_prime.mp h)
  exact (Nat.pow_le_pow_right hX (hexp.trans (by omega : 2 ≤ Ω b))).trans
    (by simpa using Nat.mul_le_mul_right (X ^ (Ω b)) ha2)

/-- Distribute any splitting of the interval product across its terms. -/
lemma interval_bound (n h : ℕ) {a b : ℕ} (hsplit : (n + 1).ascFactorial h = a * b) :
    (n + 1) ^ (h + ((range h).filter (fun j => P (n + 1 + j) ^ 2 ≤ n + 1 + j)).card) ≤
      a ^ 2 * (n + 1) ^ (Ω b) := by
  induction h generalizing a b with
  | zero =>
    have hab : a * b = 1 := hsplit.symm
    simp [Nat.eq_one_of_mul_eq_one_right hab, Nat.eq_one_of_mul_eq_one_left hab]
  | succ h ih =>
    rw [Nat.ascFactorial_succ] at hsplit
    obtain ⟨a₁, a₂, ⟨b₁, hlast⟩, ⟨b₂, hprev⟩, rfl⟩ :=
      exists_dvd_and_dvd_of_dvd_mul (show a ∣ (n + 1 + h) * (n + 1).ascFactorial h from
        ⟨b, hsplit⟩)
    have hlastpos : 0 < a₁ * b₁ := by rw [← hlast]; omega
    have hprevpos : 0 < a₂ * b₂ := by rw [← hprev]; exact Nat.ascFactorial_pos n h
    have hapos : 0 < a₁ * a₂ := Nat.mul_pos (Nat.pos_of_mul_pos_right hlastpos)
      (Nat.pos_of_mul_pos_right hprevpos)
    have hbeq : b = b₁ * b₂ := by
      apply Nat.eq_of_mul_eq_mul_left hapos
      rw [← hsplit, hlast, hprev]
      ac_rfl
    have hstep := factor_bound (X := n + 1) (by omega) (hlast ▸ (Nat.le_add_right (n + 1) h))
    rw [← hlast] at hstep
    let bad := fun j => P (n + 1 + j) ^ 2 ≤ n + 1 + j
    have hcard : ((range (h + 1)).filter bad).card =
        ((range h).filter bad).card + (if bad h then 1 else 0) := by
      by_cases hh : bad h <;> simp [range_add_one, Finset.filter_insert, hh]
    change (n + 1) ^ (h + 1 + ((range (h + 1)).filter bad).card) ≤ _
    rw [hcard, show h + 1 + (((range h).filter bad).card + (if bad h then 1 else 0)) =
      (1 + (if bad h then 1 else 0)) + (h + ((range h).filter bad).card) by omega,
      pow_add, hbeq, cardFactors_mul (Nat.pos_of_mul_pos_left hlastpos).ne'
        (Nat.pos_of_mul_pos_left hprevpos).ne', pow_add (n + 1) (Ω b₁) (Ω b₂), mul_pow]
    calc
      _ ≤ (a₁ ^ 2 * (n + 1) ^ (Ω b₁)) * (a₂ ^ 2 * (n + 1) ^ (Ω b₂)) :=
        Nat.mul_le_mul hstep (ih hprev)
      _ = _ := by ring

theorem binomial_bound : H1 := by
  intro n h u v huv
  apply interval_bound
  rw [Nat.ascFactorial_eq_factorial_mul_choose, huv, mul_assoc]

/-- Assign each prime to the factor where it makes the smaller contribution. -/
lemma split_prime_factors (X : ℕ) (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p) :
    ∃ u v : ℕ, 0 < v ∧ l.prod = u * v ∧
      u ^ 2 * X ^ (Ω v) = (l.map (fun p => min (p ^ 2) X)).prod := by
  induction l with
  | nil => exact ⟨1, 1, by decide, by simp, by simp⟩
  | cons p l ih =>
    have hp := hl p (List.mem_cons_self)
    obtain ⟨u, v, hv, heq, hcost⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    by_cases h : p ^ 2 ≤ X
    · refine ⟨p * u, v, hv, by simp [heq, Nat.mul_assoc], ?_⟩
      rw [List.map_cons, List.prod_cons, min_eq_left h, ← hcost, mul_pow, Nat.mul_assoc]
    · refine ⟨u, p * v, Nat.mul_pos hp.pos hv, ?_, ?_⟩
      · rw [List.prod_cons, heq]
        ring
      · rw [List.map_cons, List.prod_cons, min_eq_right (by omega : X ≤ p ^ 2), ← hcost,
          cardFactors_mul hp.ne_zero hv.ne', cardFactors_eq_one_iff_prime.mpr hp, pow_add, pow_one]
        ring

/-- At a factorial multiple, the binomial coefficient is a product of
linear forms with common constant term one. -/
lemma choose_factorial_mul (h t : ℕ) :
    (h.factorial * t + h).choose h =
      ∏ j ∈ range h, ((h.factorial / (j + 1)) * t + 1) := by
  apply Nat.eq_of_mul_eq_mul_left h.factorial_pos
  rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  calc
    _ = ∏ j ∈ range h, (j + 1) * ((h.factorial / (j + 1)) * t + 1) := by
      apply prod_congr rfl
      intro j hj
      have hd := Nat.dvd_factorial (Nat.succ_pos j) (mem_range.mp hj)
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_div_cancel' hd]
      omega
    _ = _ := by rw [prod_mul_distrib, prod_range_add_one_eq_factorial]

/-- An almost-prime tuple estimate suffices. Each prime form costs one
factor, and the total excess may be as large as `h / k - 1`. -/
lemma of_almost_prime_tuples
    (few : ∀ k : ℕ, 1 ≤ k → ∃ h t : ℕ, k ≤ h ∧ h.factorial ≤ t ∧
      Ω (∏ j ∈ range h, ((h.factorial / (j + 1)) * t + 1)) < h + h / k) : H2 := by
  intro k hk
  obtain ⟨h, t, hh, ht, hfew⟩ := few k hk
  let n := h.factorial * t
  have hfac : h.factorial ^ 2 ≤ n := by
    simpa [n, pow_two] using Nat.mul_le_mul_left h.factorial ht
  have hn := (Nat.one_le_pow 2 h.factorial h.factorial_pos).trans hfac
  have hcount : Ω ((n + h).choose h) < h + h / k := by
    simpa only [n, choose_factorial_mul] using hfew
  have hcap (l : List ℕ) :
      (l.map (fun p => min (p ^ 2) (n + 1))).prod ≤ (n + 1) ^ l.length := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ' (n + 1) l.length]
      exact Nat.mul_le_mul (min_le_right _ _) ih
  refine ⟨n, h, hn, hh, ?_⟩
  calc
    _ ≤ h.factorial ^ 2 * (n + 1) ^ (Ω ((n + h).choose h)) :=
      Nat.mul_le_mul_left _ (hcap _)
    _ < (n + 1) * (n + 1) ^ (Ω ((n + h).choose h)) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (n + 1) ^ (Ω ((n + h).choose h) + 1) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hcount

/-- One of the full disjoint blocks works if their number exceeds the
number of failures. Its first term is `n + j*k + 1`. -/
lemma block_of_few_failures {n h k : ℕ} (hk : 1 ≤ k)
    (hcount : ((range h).filter (fun j => P (n + 1 + j) ^ 2 ≤ n + 1 + j)).card < h / k) :
    ∃ j < h / k, ∀ i : ℕ, 1 ≤ i → i ≤ k → n + j * k + i < P (n + j * k + i) ^ 2 := by
  let s := (range h).filter (fun j => P (n + 1 + j) ^ 2 ≤ n + 1 + j)
  change s.card < h / k at hcount
  by_contra! hnone
  have hcover : range (h / k) ⊆ s.image (fun j => j / k) := by
    intro u hu
    have hend := (Nat.mul_le_mul_right k (show u + 1 ≤ h / k from mem_range.mp hu)).trans
      (Nat.div_mul_le_self h k)
    rw [Nat.add_mul, Nat.one_mul] at hend
    obtain ⟨i, hi, hik, hbad⟩ := hnone u (mem_range.mp hu)
    refine mem_image.mpr ⟨u * k + (i - 1), mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
    · simpa only [show n + 1 + (u * k + (i - 1)) = n + u * k + i by omega] using hbad
    · rw [Nat.mul_comm u k, Nat.mul_add_div (by omega : 0 < k),
        Nat.div_eq_of_lt (by omega : i - 1 < k), Nat.add_zero]
  have hle := (card_le_card hcover).trans (card_image_le (s := s) (f := fun j => j / k))
  rw [card_range] at hle
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_324100.main := by
  intro bound small k hk
  obtain ⟨n, h, hn, _, hsmall⟩ := small k hk
  obtain ⟨u, v, _, huv, hcost⟩ := split_prime_factors (n + 1) ((n + h).choose h).primeFactorsList
    (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)
  rw [Nat.prod_primeFactorsList (Nat.choose_pos (Nat.le_add_left h n)).ne'] at huv
  rw [← hcost, ← Nat.mul_assoc, ← mul_pow] at hsmall
  have hcount : ((range h).filter (fun j => P (n + 1 + j) ^ 2 ≤ n + 1 + j)).card < h / k := by
    by_contra! hle
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by omega : 0 < n + 1)
      (Nat.add_le_add_left hle h)).trans (bound n h u v huv))) hsmall
  obtain ⟨j, _, hj⟩ := block_of_few_failures hk hcount
  exact ⟨n + j * k, by omega, hj⟩

end OMA.R_mo_324100_R1
