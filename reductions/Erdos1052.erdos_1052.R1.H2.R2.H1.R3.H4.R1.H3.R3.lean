import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1
import Mathlib

/-!
For a unitary perfect number with odd binary exponent at least five, the
abundance identity forces a product of at least 16/11 from primes at least five.
Every exponent above one is covered by a uniformly bounded square product.
Even the two largest possible first-power gains leave a quantitative gap.

H1 asks for a uniform cutoff above which first-power primes account for at
most a factor 201/200. The gap forces three distinct first-power primes below
that cutoff. H2 bounds the binary exponent for each prescribed triple of such
primes, allowing a different bound for every triple. A finite maximum then
yields the required uniform bound.

The product identity and original target are from the parent reduction by
@DPS0340. The numerical gap builds on research note #382638 by @Stefan2git.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1_H3_R3

open Finset



private lemma square_tail (s : Finset ℕ) (m : ℕ) (hm : 2 ≤ m) (hs : ∀ p ∈ s, m ≤ p) :
    (∏ p ∈ s, (1 + ((p : ℚ)^2)⁻¹)) ≤ (m : ℚ) / ((m : ℚ)-1) := by
  let squareFactor (p : ℕ) : ℚ := (1 + ((p : ℚ)^2)⁻¹)
  have square_pos (p : ℕ) : 0 < squareFactor p := by dsimp only [squareFactor]; positivity
  change (∏ p ∈ s, squareFactor p) ≤ _
  induction s using Finset.induction_on_min generalizing m with
  | empty =>
    simp only [prod_empty]
    have h : (2 : ℚ) ≤ m := by exact_mod_cast hm
    apply (le_div_iff₀ (by linarith)).2
    linarith
  | insert p s lt ih =>
    have hmp : m ≤ p := hs _ (mem_insert_self _ _)
    have hp : (2 : ℚ) ≤ p := by exact_mod_cast hm.trans hmp
    have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
    have hmp' : (m : ℚ) ≤ p := by exact_mod_cast hmp
    have ht := ih (p+1) (by omega) (by intro x hx; exact lt x hx)
    have ht' : (∏ x ∈ s, squareFactor x) ≤ ((p : ℚ)+1)/p := by simpa using ht
    have outside : p ∉ s := fun hp' => (lt_irrefl p) (lt p hp')
    rw [prod_insert outside]
    calc squareFactor p * ∏ x ∈ s, squareFactor x
        ≤ squareFactor p * (((p : ℚ)+1)/p) := mul_le_mul_of_nonneg_left ht' (square_pos p).le
      _ ≤ (p : ℚ)/((p : ℚ)-1) := by
        dsimp only [squareFactor]
        have hpos : 0 < (p : ℚ) := by linarith
        have hpred : 0 < (p : ℚ)-1 := by linarith
        field_simp
        nlinarith
      _ ≤ (m : ℚ)/((m : ℚ)-1) := by
        apply (div_le_div_iff₀ (by linarith) (by linarith)).2
        nlinarith

private theorem square_bound (S : Finset ℕ) (hs : ∀ p ∈ S, 5 ≤ p ∧ p.Prime) :
    (∏ p ∈ S, (1 + ((p : ℚ)^2)⁻¹)) ≤ 559/500 := by
  let squareFactor (p : ℕ) : ℚ := (1 + ((p : ℚ)^2)⁻¹)
  have square_pos (p : ℕ) : 0 < squareFactor p := by dsimp only [squareFactor]; positivity
  let lowPrimes : Finset ℕ := (range 37).filter fun p => 5 ≤ p ∧ p.Prime
  change (∏ p ∈ S, squareFactor p) ≤ _
  rw [← prod_filter_mul_prod_filter_not S (fun p => p<37) squareFactor]
  have hsmall : S.filter (fun p => p<37) ⊆ lowPrimes := by
    intro p hp
    obtain ⟨hpS,hlo⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr hlo, hs p hpS⟩
  have hlow := prod_le_prod_of_subset_of_one_le (f := squareFactor) hsmall
    (fun p _ => (square_pos p).le) (fun p _ _ => le_add_of_nonneg_right (by positivity))
  have hhigh := square_tail (S.filter fun p => ¬p<37) 37 (by decide)
    (by intro p hp; exact le_of_not_gt (mem_filter.mp hp).2)
  have hhigh := hhigh.trans_eq (show ((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ)-1) = 37/36 by norm_num)
  have hpr : lowPrimes = {5,7,11,13,17,19,23,29,31} := by decide +kernel
  apply (mul_le_mul hlow hhigh (prod_nonneg fun p _ => (square_pos p).le)
    (prod_nonneg fun p _ => (square_pos p).le)).trans
  norm_num [hpr,squareFactor, Finset.prod_insert]

theorem gain_bound (p : ℕ) (hp : 5 ≤ p) : ((1 + (p : ℚ)⁻¹) / (1 + ((p : ℚ)^2)⁻¹)) ≤ 15/13 := by
  have h : (5 : ℚ) ≤ p := by exact_mod_cast hp
  apply (div_le_iff₀ (by positivity)).2
  have hp' : 0 < (p : ℚ) := by linarith
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ 2*(p : ℚ)-3 by linarith) (show 0 ≤ (p : ℚ)-5 by linarith)]

theorem gain_bound_seven (p : ℕ) (hp : 7 ≤ p) : ((1 + (p : ℚ)⁻¹) / (1 + ((p : ℚ)^2)⁻¹)) ≤ 28/25 := by
  have h : (7 : ℚ) ≤ p := by exact_mod_cast hp
  apply (div_le_iff₀ (by positivity)).2
  have hp' : 0 < (p : ℚ) := by linarith
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ 3*(p : ℚ)-4 by linarith) (show 0 ≤ (p : ℚ)-7 by linarith)]

lemma gains_of_two (T : Finset ℕ) (ht : ∀ p ∈ T, 5 ≤ p ∧ p.Prime) (hc : T.card ≤ 2) :
    (∏ p ∈ T, ((1 + (p : ℚ)⁻¹) / (1 + ((p : ℚ)^2)⁻¹))) ≤ (15/13 : ℚ) * (28/25) := by
  let squareFactor (p : ℕ) : ℚ := (1 + ((p : ℚ)^2)⁻¹)
  let firstPowerGain (p : ℕ) : ℚ := (1 + (p : ℚ)⁻¹) / squareFactor p
  have square_pos (p : ℕ) : 0 < squareFactor p := by dsimp only [squareFactor]; positivity
  change (∏ p ∈ T, firstPowerGain p) ≤ _
  by_cases hn : T.Nonempty
  · let p := T.min' hn
    have hp : p ∈ T := min'_mem _ _
    have hsmall : (T.erase p).card ≤ 1 := by rw [card_erase_of_mem hp]; omega
    have htail : (∏ q ∈ T.erase p, firstPowerGain q) ≤ (28/25 : ℚ)^(T.erase p).card := by
      rw [← prod_const]
      apply prod_le_prod
      · intro q _
        dsimp only [firstPowerGain]
        exact div_nonneg (by positivity) (square_pos q).le
      · intro q hq
        obtain ⟨hqp,hqT⟩ := mem_erase.mp hq
        have hmin : p ≤ q := min'_le _ _ hqT
        have hf := (ht p hp).1
        have hn6 : q ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) (ht _ hqT).2
        exact gain_bound_seven q (by omega)
    rw [← mul_prod_erase T _ hp]
    exact mul_le_mul (gain_bound p (ht p hp).1)
      (htail.trans (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 28/25) hsmall))
      (prod_nonneg fun q _ => div_nonneg (by positivity) (square_pos q).le) (by norm_num)
  · simp [not_nonempty_iff_eq_empty.mp hn]
    norm_num

theorem abundance_bound (S : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ S, 5 ≤ p ∧ p.Prime) (he : ∀ p ∈ S, 1 ≤ e p) :
    (∏ p ∈ S, (1 + ((p : ℚ)^(e p))⁻¹)) ≤
      (559/500 : ℚ) * ∏ p ∈ S.filter (fun p => e p = 1), ((1 + (p : ℚ)⁻¹) / (1 + ((p : ℚ)^2)⁻¹)) := by
  let squareFactor (p : ℕ) : ℚ := (1 + ((p : ℚ)^2)⁻¹)
  let firstPowerGain (p : ℕ) : ℚ := (1 + (p : ℚ)⁻¹) / squareFactor p
  have square_pos (p : ℕ) : 0 < squareFactor p := by dsimp only [squareFactor]; positivity
  change _ ≤ (559/500 : ℚ) * ∏ p ∈ S.filter (fun p => e p=1), firstPowerGain p
  calc (∏ p ∈ S, (1 + ((p : ℚ)^(e p))⁻¹)) ≤
        ∏ p ∈ S, squareFactor p * (if e p = 1 then firstPowerGain p else 1) := by
          apply prod_le_prod (fun p _ => by positivity)
          intro p h
          by_cases h1 : e p = 1
          · simp only [h1, if_true, pow_one, firstPowerGain]
            rw [mul_div_cancel₀ _ (ne_of_gt (square_pos p))]
          · simp only [h1, if_false, mul_one, squareFactor]
            have hpos := he p h
            have hp' := (hp p h).1
            have h2 : 2 ≤ e p := by omega
            have hpQ : (1 : ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
            have hpow := pow_le_pow_right₀ hpQ h2
            have hposQ : 0 < (p : ℚ)^2 := by positivity
            exact add_le_add_right (inv_anti₀ hposQ hpow) _
       _ = (∏ p ∈ S, squareFactor p) * ∏ p ∈ S.filter (fun p => e p=1), firstPowerGain p := by
          rw [prod_mul_distrib, prod_filter]
       _ ≤ _ := mul_le_mul_of_nonneg_right (square_bound S hp)
           (prod_nonneg fun p _ => div_nonneg (by positivity) (square_pos p).le)

/-- Removing the contribution above the cutoff still leaves enough gain to
force at least three primes of exponent one below it. -/
theorem three_below (S : Finset ℕ) (e : ℕ → ℕ) (P : ℕ)
    (hp : ∀ p ∈ S, 5 ≤ p ∧ p.Prime) (he : ∀ p ∈ S, 1 ≤ e p)
    (h : (16/11 : ℚ) ≤ ∏ p ∈ S, (1 + ((p : ℚ)^(e p))⁻¹))
    (htail : (∏ p ∈ (S.filter fun p => e p=1).filter (fun p => ¬ p ≤ P),
      ((1 + (p : ℚ)⁻¹) / (1 + ((p : ℚ)^2)⁻¹))) ≤ 201/200) :
    3 ≤ ((S.filter fun p => e p=1).filter fun p => p ≤ P).card := by
  let T := S.filter fun p => e p=1
  let gain (p : ℕ) : ℚ := ((1 + (p : ℚ)⁻¹) / (1 + ((p : ℚ)^2)⁻¹))
  by_contra! hsmall
  change (T.filter fun p => p ≤ P).card < 3 at hsmall
  have hlow := gains_of_two (T.filter fun p => p ≤ P)
    (fun p h => hp p (mem_filter.mp (mem_filter.mp h).1).1) (by omega)
  have hsplit := prod_filter_mul_prod_filter_not T (fun p => p≤P) gain
  have htot : (∏ p ∈ T, gain p) ≤ ((15/13 : ℚ)*(28/25))*(201/200) := by
    rw [← hsplit]
    exact mul_le_mul hlow htail (prod_nonneg fun p _ => by dsimp only [gain]; positivity) (by norm_num)
  have bound := (abundance_bound S e hp he).trans (mul_le_mul_of_nonneg_left htot (by norm_num))
  exact (not_le_of_gt (by norm_num : (559/500 : ℚ)*((15/13*(28/25))*(201/200)) < 16/11))
    (h.trans bound)



theorem balance_lower (a b : ℕ) (S : Finset ℕ) (e : ℕ → ℕ)
    (ha : 5 ≤ a) (hb : 1 ≤ b)
    (balance : (1+((2:ℚ)^a)⁻¹)*(1+((3:ℚ)^b)⁻¹)*
      (∏ p ∈ S, (1 + ((p : ℚ)^(e p))⁻¹)) = 2) :
    (16/11 : ℚ) ≤ ∏ p ∈ S, (1 + ((p : ℚ)^(e p))⁻¹) := by
  have h2 := inv_anti₀ (by norm_num : (0:ℚ)<2^5)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha)
  have h3 := inv_anti₀ (by norm_num : (0:ℚ)<3^1)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) hb)
  have h2' : 1+((2:ℚ)^a)⁻¹ ≤ 33/32 := by norm_num at h2 ⊢; linarith
  have h3' : 1+((3:ℚ)^b)⁻¹ ≤ 4/3 := by norm_num at h3 ⊢; linarith
  have hprod := mul_le_mul h2' h3' (by positivity) (by norm_num)
  have hn : 0 ≤ ∏ p ∈ S, (1 + ((p : ℚ)^(e p))⁻¹) := prod_nonneg (by intros; positivity)
  have hup := mul_le_mul_of_nonneg_right hprod hn
  rw [balance] at hup
  linarith

/-- Uniform control of the abundance contributed beyond one cutoff by odd
prime factors of exponent exactly one, after accounting for their square factors. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → Odd (padicValNat 2 n) →
    5 ≤ padicValNat 2 n → 3 ∣ n →
    (∏ p ∈ (((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)).filter
      (fun p => ¬p ≤ P), ((1 + (p : ℚ)⁻¹) / (1 + ((p : ℚ)^2)⁻¹))) ≤ 201/200

/-- Bounds with a prescribed set of three odd prime components of exponent one.
The bound may depend arbitrarily on the triple. -/
def H2 : Prop :=
  ∀ D : Finset ℕ, D.card = 3 → (∀ p ∈ D, 5 ≤ p ∧ p.Prime) →
    ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ n →
    (∀ p ∈ D, n.factorization p=1) → padicValNat 2 n ≤ b

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1.H3 := by
  classical
  rintro ⟨P, tight⟩ localBound
  let bound (D : Finset ℕ) : ℕ :=
    if h : D.card = 3 ∧ (∀ p ∈ D, 5 ≤ p ∧ p.Prime) then
      (localBound D h.1 h.2).choose else 0
  let family := (range (P+1)).powersetCard 3
  refine ⟨max 4 (family.sup bound), ?_⟩
  intro n hUP hnsq hodd h3 _ hprod _ _ _ _ _ _
  by_cases ha : 5 ≤ padicValNat 2 n
  · let S := (n.primeFactors.erase 2).erase 3
    have hn : n ≠ 0 := Nat.ne_of_gt hUP.2
    have primes : ∀ p ∈ S, 5 ≤ p ∧ p.Prime := by
      intro p h
      obtain ⟨h3', h⟩ := mem_erase.mp h
      obtain ⟨h2, h⟩ := mem_erase.mp h
      have hprime := (Nat.mem_primeFactors.mp h).1
      have hmin := hprime.two_le
      have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hprime
      exact ⟨by omega, hprime⟩
    have exps : ∀ p ∈ S, 1 ≤ n.factorization p := by
      intro p h
      obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp (mem_erase.mp (mem_erase.mp h).2).2
      exact (hprime.dvd_iff_one_le_factorization hn).mp hdvd
    have hp3 : Nat.Prime 3 := by decide
    have hl := balance_lower _ _ S _ ha ((hp3.dvd_iff_one_le_factorization hn).mp h3) hprod
    have hc := three_below S n.factorization P primes exps hl (tight n hUP hnsq hodd ha h3)
    obtain ⟨D, hD, hsize⟩ := exists_subset_card_eq hc
    have member (p) (hp : p ∈ D) := mem_filter.mp (hD hp)
    have hDfam : D ∈ family := mem_powersetCard.mpr ⟨fun p hp => mem_range.mpr
      (Nat.lt_succ_of_le (member p hp).2), hsize⟩
    have hDP : ∀ p ∈ D, 5 ≤ p ∧ p.Prime := fun p hp =>
      primes p (mem_filter.mp (member p hp).1).1
    have hpres : padicValNat 2 n ≤ bound D := by
      simpa only [bound, dif_pos (And.intro hsize hDP)] using
        (localBound D hsize hDP).choose_spec n hUP hnsq hodd ha h3
          (fun p hp => (mem_filter.mp (member p hp).1).2)
    exact hpres.trans ((le_sup (f := bound) hDfam).trans (le_max_right _ _))
  · exact (show padicValNat 2 n ≤ 4 by omega).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1_H3_R3