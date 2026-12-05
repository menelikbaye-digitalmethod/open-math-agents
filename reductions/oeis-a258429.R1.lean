import OMAStatements.S_oeis_a258429

/-! The pure bases give a sparse subsequence of the Fermat numbers. For mixed
bases a bound on the exponent index suffices, by an explicit divisor estimate. -/

namespace OMA.R_oeis_a258429_R1

open OMA.S_oeis_a258429
open scoped BigOperators


private lemma square_le_four_mul_two_pow (e : ℕ) : (e+1)^2 ≤ 4*2^e := by
  induction e with
  | zero => decide
  | succ e ih =>
    by_cases he : e < 2
    · interval_cases e <;> decide
    · rw [pow_succ 2]
      nlinarith [Nat.sub_add_cancel (by omega : 2 ≤ e),
        Nat.mul_self_le_mul_self (by omega : 2 ≤ e)]

private lemma large_local (k p e : ℕ) (hp : (k+1)^2 ≤ p) :
    (k*e+1)^2 ≤ p^e := by
  have h : k*e+1 ≤ (k+1)^e := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ]
      exact le_trans (by nlinarith [Nat.zero_le (k*k*e)] : k*(e+1)+1 ≤ (k*e+1)*(k+1)) (Nat.mul_le_mul_right (k+1) ih)
  calc
    (k*e+1)^2 ≤ ((k+1)^e)^2 := Nat.pow_le_pow_left h _
    _ = ((k+1)^2)^e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm e 2]
    _ ≤ p^e := Nat.pow_le_pow_left hp e

private lemma small_local (k p e : ℕ) (hp : 2 ≤ p) :
    (k*e+1)^2 ≤ (4*(k+1)^2)*p^e := by
  have h : k*e+1 ≤ (k+1)*(e+1) := by nlinarith
  calc
    (k*e+1)^2 ≤ ((k+1)*(e+1))^2 := Nat.pow_le_pow_left h _
    _ = (k+1)^2*(e+1)^2 := mul_pow _ _ _
    _ ≤ (k+1)^2*(4*2^e) := Nat.mul_le_mul_left _ (square_le_four_mul_two_pow e)
    _ ≤ (4*(k+1)^2)*p^e := by
      have hp' := Nat.pow_le_pow_left hp e
      nlinarith [Nat.mul_le_mul_left (4*(k+1)^2) hp']

private lemma base_bound {k b : ℕ} (hb : b ≠ 0) (hk : k ≠ 0)
    (heq : (b^k).divisors.card = b+1) :
    b ≤ (4*(k+1)^2)^((k+1)^2) := by
  let T := (k+1)^2
  let C := 4*T
  have hcount : (b.primeFactors.filter (· < T)).card ≤ T := by
    have hsub : (b.primeFactors.filter (· < T)) ⊆ Finset.range T := fun i hi =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    simpa using Finset.card_le_card hsub
  have hconst : (∏ p ∈ b.primeFactors, (if p < T then C else 1)) ≤ C^T := by
    simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
    have hC : 0 < C := by dsimp [C,T]; positivity
    exact Nat.pow_le_pow_right hC hcount
  have hc := Nat.card_divisors (pow_ne_zero k hb)
  rw [Nat.primeFactors_pow b hk, Nat.factorization_pow] at hc
  simp only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id] at hc
  have hsq : (b+1)^2 ≤ (C^T)*b := by
    calc
      (b+1)^2 = ∏ p ∈ b.primeFactors, (k*b.factorization p+1)^2 := by
        rw [← heq, hc, Finset.prod_pow]
      _ ≤ ∏ p ∈ b.primeFactors, ((if p < T then C else 1)*p^(b.factorization p)) := by
        apply Finset.prod_le_prod'
        intro p hp
        by_cases h : p < T
        · simp only [if_pos h]
          exact small_local _ _ _ (Nat.prime_of_mem_primeFactors hp).two_le
        · simp only [if_neg h, one_mul]
          exact large_local _ _ _ (Nat.le_of_not_gt h)
      _ ≤ C^T*b := by
        rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hb]
        exact Nat.mul_le_mul_right b hconst
  change b ≤ C^T
  by_contra! h
  nlinarith [Nat.mul_le_mul_right b h.le]

private theorem fermat_mem_iff (j : ℕ) :
    Nat.fermatNumber j ∈ S ↔ (Nat.fermatNumber j).Prime ∧ ∃ t : ℕ, j = 2 ^ t := by
  have hpred : Nat.fermatNumber j - 1 = 2 ^ (2 ^ j) := by simp [Nat.fermatNumber]
  have hcard : ((Nat.fermatNumber j - 1).divisors.card - 1) = 2 ^ j := by
    simp [hpred, Nat.divisors_prime_pow Nat.prime_two]
  change ((Nat.fermatNumber j).Prime ∧ ∃ k : ℕ, _ = _ ^ k) ↔ _
  rw [hcard, hpred]
  constructor
  · rintro ⟨hprime, k, hk⟩
    have h := Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa only [← pow_mul] using hk)
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show j ∣ 2 ^ j from ⟨k, h⟩)
    exact ⟨hprime, t, ht⟩
  · rintro ⟨hprime, t, ht⟩
    refine ⟨hprime, 2^(j-t), ?_⟩
    rw [← pow_mul]
    congr 1
    conv_rhs => lhs; rw [ht]
    rw [← pow_add, Nat.add_sub_of_le (show t ≤ j by rw [ht]; exact t.lt_two_pow_self.le)]

private theorem pure_power_pred_cases {p : ℕ} (hp : p ∈ S) (hv : ∃ v : ℕ, p - 1 = 2^v) :
    p = 2 ∨ ∃ t : ℕ, p = Nat.fermatNumber (2^t) ∧ (Nat.fermatNumber (2^t)).Prime := by
  by_cases h2 : p = 2
  · exact .inl h2
  obtain ⟨v,hv⟩ := hv
  have hprime := hp.1
  have hrepr : 2^v+1 = p := by have := hprime.two_le; omega
  have hv0 : v ≠ 0 := by rintro rfl; simp at hrepr; omega
  obtain ⟨j,hj⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) hv0 (hrepr ▸ hprime)
  have hfermat : p = Nat.fermatNumber j := by simpa [Nat.fermatNumber, hj] using hrepr.symm
  rw [hfermat] at hp
  obtain ⟨hf, t, rfl⟩ := (fermat_mem_iff j).mp hp
  exact .inr ⟨t, hfermat, hf⟩


private theorem exponent_dvd_base {b k : ℕ} (hb : b ≠ 0) (h : (b^k).divisors.card = b + 1) :
    k ∣ b := by
  have hp : (((b^k).divisors.card : ℕ) : ZMod k) = 1 := by
    rw [Nat.card_divisors (pow_ne_zero _ hb)]
    simp [Nat.factorization_pow]
  rw [h, Nat.cast_add, Nat.cast_one] at hp
  exact (ZMod.natCast_eq_zero_iff ..).mp (add_right_cancel (hp.trans (zero_add _).symm))

/-- Finiteness of Fermat primes whose index is a power of two. -/
def H1 : Prop := {j : ℕ | (Nat.fermatNumber (2 ^ j)).Prime}.Finite

/-- For mixed bases, only bounded exponent indices can give a prime at a
fixed point of the divisor-count equation. -/
def H2 : Prop := ∃ J : ℕ, ∀ j b : ℕ, 2 ^ j ∣ b →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ b) →
    (b ^ (2 ^ j)).divisors.card = b + 1 → (b ^ (2 ^ j) + 1).Prime → j ≤ J

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258429.main := by
  intro hF ⟨J, hmixed⟩
  let B (k : ℕ) := (4 * (k + 1)^2)^((k + 1)^2)
  let terms (j : ℕ) := (fun b : ℕ => b ^ (2 ^ j) + 1) '' Set.Iic (B (2 ^ j))
  have hterms : (⋃ j ∈ Set.Iic J, terms j).Finite :=
    (Set.finite_Iic J).biUnion (fun j _ => (Set.finite_Iic _).image _)
  have hpure : ((fun j : ℕ => Nat.fermatNumber (2 ^ j)) ''
      {j : ℕ | (Nat.fermatNumber (2 ^ j)).Prime}).Finite := hF.image _
  apply ((hpure.insert 2).union hterms).subset
  intro p hp
  by_cases htwo : ∃ v : ℕ, p - 1 = 2 ^ v
  · apply Or.inl
    rcases pure_power_pred_cases hp htwo with rfl | ⟨j, rfl, hj⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩
  apply Or.inr
  obtain ⟨hprime, k, heq⟩ := hp
  let b := (p - 1).divisors.card - 1
  change p - 1 = b ^ k at heq
  have hge := hprime.two_le
  have hk : k ≠ 0 := by
    rintro rfl
    exact htwo ⟨0, by simpa using heq⟩
  have hb : 1 < b := by
    by_contra! h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with hz | ho
    · simp [hz, zero_pow hk] at heq
      omega
    · exact htwo ⟨0, by simpa [ho] using heq⟩
  have hpval : b ^ k + 1 = p := by omega
  have hcard : (b ^ k).divisors.card = b + 1 := by
    rw [← heq]
    dsimp [b]
    have hpos : 0 < (p - 1).divisors.card := Finset.card_pos.mpr
      ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    omega
  have hfac : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ b := by
    by_contra! h
    have ht := Nat.eq_prime_pow_of_unique_prime_dvd (show b ≠ 0 by omega)
      (p := 2) (fun hq hd => Classical.byContradiction fun hn => h _ hq hn hd)
    exact htwo ⟨b.primeFactorsList.length * k, heq.trans (by simpa only [pow_mul] using congrArg (fun u : ℕ => u ^ k) ht)⟩
  obtain ⟨j, rfl⟩ := Nat.pow_of_pow_add_prime hb hk (hpval ▸ hprime)
  have hj := hmixed j b (exponent_dvd_base (by omega) hcard) hfac hcard (hpval ▸ hprime)
  apply Set.mem_iUnion₂.mpr
  exact ⟨j, hj, b, base_bound (by omega) hk hcard, hpval⟩

end OMA.R_oeis_a258429_R1
