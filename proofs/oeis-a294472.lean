import OMAStatements.S_oeis_a294472
import Mathlib

/-!
# Existence of the minimum in OEIS A294472

It suffices to express n as the sum of two coprime squarefree positive integers.
This classical result appears in American Mathematical Monthly Problem 6623,
proposed by E. B. Cossi (https://doi.org/10.2307/2324076). We give an elementary
effective proof. Among residues coprime to n we bound the number divisible by
a prime square using inclusion-exclusion. Euler's product for the totient
and the first four primes give a uniform threshold of 15625. Below that
threshold a finite certificate gives an explicit pair for every n from 2 on.

For either range the product of the summands is squarefree. A prime cutoff
larger than this product gives an admissible index, so a least index exists.

Source: https://oeis.org/A294472
Related reduction: https://github.com/lefttosolve2/open-math-agents/pull/161174
-/

namespace A294
open Finset

private def sift (n d : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (range n).filter fun i => d ∣ i+1 ∧ ∀ q ∈ s, ¬q ∣ i+1

private def err (n d : ℕ) (s : Finset ℕ) : ℚ :=
  (sift n d s).card - (n:ℚ) / d * ∏ q ∈ s, (1-(q:ℚ)⁻¹)

private theorem split_sift (n d p : ℕ) (s : Finset ℕ) (h : p.Coprime d) :
    (sift n (d*p) s).card + (sift n d (insert p s)).card = (sift n d s).card := by
  let S := sift n d s
  have h₁ : S.filter (fun i => p ∣ i+1) = sift n (d*p) s := by
    ext i
    simp only [S,sift,mem_filter]
    exact ⟨fun ⟨⟨hi,hd,hs⟩,hp⟩ => ⟨hi,h.symm.mul_dvd_of_dvd_of_dvd hd hp,hs⟩,
      fun ⟨hi,hd,hs⟩ => ⟨⟨hi,(dvd_mul_right d p).trans hd,hs⟩,(dvd_mul_left p d).trans hd⟩⟩
  have h₂ : S.filter (fun i => ¬p ∣ i+1) = sift n d (insert p s) := by
    ext i
    simp only [S,sift,mem_filter,forall_mem_insert]
    tauto
  rw [← h₁, ← h₂]
  exact card_filter_add_card_filter_not _

private theorem err_insert {n d p : ℕ} {s : Finset ℕ} (hp : p ∉ s) (hd : 0 < d)
    (hprime : p.Prime) (hpd : ¬p ∣ d) :
    err n d (insert p s) = err n d s - err n (d*p) s := by
  have h := split_sift n d p s (hprime.coprime_iff_not_dvd.mpr hpd)
  have hh : ((sift n (d*p) s).card : ℚ) + (sift n d (insert p s)).card = (sift n d s).card :=
    by exact_mod_cast h
  unfold err
  rw [prod_insert hp, Nat.cast_mul]
  have hd' : (d:ℚ) ≠ 0 := by positivity
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hprime.ne_zero
  field_simp
  linear_combination (d:ℚ)*p*hh

private theorem empty_err (n d : ℕ) (hd : 0<d) :
    -1 ≤ err n d ∅ ∧ err n d ∅ ≤ 0 := by
  simp only [err,sift,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,and_true,prod_empty,mul_one,
    Nat.card_multiples]
  have h₁ := Nat.cast_div_le (α:=ℚ) (m:=n) (n:=d)
  have h₂ := Nat.lt_mul_div_succ n hd
  have h₃ : (n:ℚ) < d*((n/d:ℕ)+1) := by exact_mod_cast h₂
  constructor
  · have h₄ := (div_lt_iff₀ (by positivity : (0:ℚ)<d)).mpr
          (show (n:ℚ)<((n/d:ℕ)+1)*d by linarith)
    linarith
  · linarith

private theorem err_osc (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (d e : ℕ) (hd : 0<d) (he : 0<e)
    (hds : ∀ p ∈ s, ¬ p ∣ d) (hes : ∀ p ∈ s, ¬p ∣ e) :
    err n d s - err n e s ≤ (2:ℚ)^s.card := by
  induction s using Finset.induction_on generalizing d e with
  | empty =>
    have h₁ := (empty_err n d hd).2
    have h₂ := (empty_err n e he).1
    simp only [card_empty,pow_zero]
    linarith
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self ..)
    have hqs : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have h₁ : ∀ q ∈ s, ¬q ∣ d := fun q hq => hds q (mem_insert_of_mem hq)
    have h₂ : ∀ q ∈ s, ¬q ∣ e := fun q hq => hes q (mem_insert_of_mem hq)
    have h₃ {a : ℕ} (ha : ∀ q ∈ s, ¬q ∣ a) : ∀ q ∈ s, ¬q ∣ a*p := by
      intro q hq hdvd
      rcases (hqs q hq).dvd_mul.mp hdvd with h|h
      · exact ha q hq h
      · exact hp ((Nat.prime_dvd_prime_iff_eq (hqs q hq) hprime).mp h ▸ hq)
    rw [err_insert hp hd hprime (hds p (mem_insert_self ..)),
      err_insert hp he hprime (hes p (mem_insert_self ..)), card_insert_of_notMem hp, pow_succ]
    linarith [ih hqs d e hd he h₁ h₂, ih hqs (e*p) (d*p) (Nat.mul_pos he hprime.pos)
      (Nat.mul_pos hd hprime.pos) (h₃ h₂) (h₃ h₁)]


private theorem sieve_one (n d : ℕ) (hn : 1<n) (hd : 0<d) (hnd : n.Coprime d) :
    2*((sift n d n.primeFactors).card:ℚ) ≤
      2*(n.totient:ℚ)/d + (2:ℚ)^n.primeFactors.card := by
  obtain ⟨p,hprime,hpn⟩ := Nat.exists_prime_and_dvd (n:=n) (by omega)
  have hp : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime,hpn,by omega⟩
  let s := n.primeFactors.erase p
  have hs : ∀ q ∈ s, q.Prime := fun _ h => Nat.prime_of_mem_primeFactors (mem_of_mem_erase h)
  have hds : ∀ q ∈ n.primeFactors, ¬q ∣ d := by
    intro q hq hqd
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q,Nat.prime_of_mem_primeFactors hq,Nat.dvd_of_mem_primeFactors hq,hqd⟩) hnd
  have h₁ : ∀ q ∈ s, ¬q ∣ d*p := by
    intro q hq hqdp
    rcases (hs q hq).dvd_mul.mp hqdp with h|h
    · exact hds q (mem_of_mem_erase hq) h
    · exact (ne_of_mem_erase hq) ((Nat.prime_dvd_prime_iff_eq (hs q hq) hprime).mp h)
  have he := err_osc n s hs d (d*p) hd (Nat.mul_pos hd hprime.pos)
    (fun q hq => hds q (mem_of_mem_erase hq)) h₁
  have hni : p ∉ s := by simp [s]
  rw [← err_insert hni hd hprime (hds p hp)] at he
  rw [show insert p s = n.primeFactors from insert_erase hp] at he
  rw [err] at he
  rw [← card_erase_add_one hp,pow_succ,Nat.totient_eq_mul_prod_factors]
  dsimp [s] at he
  simp only [div_eq_mul_inv] at he ⊢
  linarith

def badCount (n : ℕ) : ℕ :=
  ((range n).filter fun i => n.Coprime (i+1) ∧ ¬Squarefree (i+1)).card

theorem bad_bound (n : ℕ) (hn : 1 < n) :
    2*(badCount n:ℚ) ≤
      2*n.totient*(∑ p ∈ ((range (n.sqrt+1)).filter fun p => p.Prime ∧ ¬p∣n), 1/(p:ℚ)^2) +
      (2:ℚ)^n.primeFactors.card*(((range (n.sqrt+1)).filter Nat.Prime).card:ℚ) := by
  let P := (range (n.sqrt+1)).filter fun p => p.Prime ∧ ¬p∣n
  let A := (range (n.sqrt+1)).filter Nat.Prime
  have hsub : (range n).filter (fun i => n.Coprime (i+1) ∧ ¬Squarefree (i+1)) ⊆
      P.biUnion (fun p => sift n (p^2) n.primeFactors) := by
    intro i hi
    obtain ⟨hin,hcop,hsq⟩ := mem_filter.mp hi
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p,hprime,hdiv⟩ := hsq
    have hpi := (dvd_mul_right p p).trans hdiv
    have hp : p ∈ P := by
      have hin' := mem_range.mp hin
      have hle : p ≤ n.sqrt := Nat.le_sqrt.mpr
        ((Nat.le_of_dvd (Nat.succ_pos i) hdiv).trans hin')
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hprime,
        fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hprime,h,hpi⟩) hcop⟩
    refine mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hin,by simpa [pow_two] using hdiv,?_⟩⟩
    intro q hq hqi
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q,Nat.prime_of_mem_primeFactors hq,Nat.dvd_of_mem_primeFactors hq,hqi⟩) hcop
  have hsum : (badCount n:ℚ) ≤ ∑ p ∈ P, ((sift n (p^2) n.primeFactors).card:ℚ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hcount : (P.card:ℚ) ≤ A.card := by
    have hPA : P ⊆ A := by
      intro p hp
      obtain ⟨hm,ha,_⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hm,ha⟩
    exact_mod_cast card_le_card hPA
  calc
    2*(badCount n:ℚ) ≤ ∑ p ∈ P, 2*((sift n (p^2) n.primeFactors).card:ℚ) := by
      rw [← mul_sum]; linarith
    _ ≤ ∑ p ∈ P, (2*(n.totient:ℚ)*(1/(p:ℚ)^2) + (2:ℚ)^n.primeFactors.card) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨_,hprime,hpn⟩ := mem_filter.mp hp
      have hcp := (hprime.coprime_iff_not_dvd.mpr hpn).symm.pow_right 2
      simpa only [Nat.cast_pow, mul_one_div] using sieve_one n (p^2) hn
        (Nat.pow_pos hprime.pos) hcp
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      apply add_le_add le_rfl
      rw [mul_comm (P.card:ℚ)]
      exact mul_le_mul_of_nonneg_left hcount (by positivity)

end A294

namespace A294
open Finset

private theorem square_tail (k : ℕ) :
    (∑ j ∈ range k, 1/((101+j:ℕ):ℚ)^2) ≤ 1/100 - 1/((100+k:ℕ):ℚ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ]
    calc
      _ ≤ (1/100 - 1/((100+k:ℕ):ℚ)) + 1/((101+k:ℕ):ℚ)^2 := add_le_add ih le_rfl
      _ ≤ _ := by
        push_cast
        have h₁ : 0 < (100:ℚ)+k := by positivity
        have h₂ : 0 < (101:ℚ)+k := by positivity
        rw [show (100:ℚ)+(k+1)=101+k by ring]
        field_simp
        nlinarith

private theorem reciprocal_sum (k : ℕ) :
    ∑ i ∈ ((range k).filter Nat.Prime), 1/(i:ℚ)^2 < 25/54 := by
  have hsmall : (∑ i ∈ ((range 101).filter Nat.Prime), 1/(i:ℚ)^2) + 1/100 < 25/54 :=
    by decide +kernel
  have hle : ∑ i ∈ ((range k).filter Nat.Prime), 1/(i:ℚ)^2 ≤
      ∑ i ∈ ((range (101+k)).filter Nat.Prime), 1/(i:ℚ)^2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter Nat.Prime (range_mono (by omega)))
      (fun i _ _ => by positivity)
  apply lt_of_le_of_lt hle
  rw [sum_filter, sum_range_add]
  rw [sum_filter] at hsmall
  have htail : (∑ i ∈ range k, if Nat.Prime (101+i) then 1/((101+i:ℕ):ℚ)^2 else 0) ≤
      ∑ i ∈ range k, 1/((101+i:ℕ):ℚ)^2 := by
    apply sum_le_sum
    intro i _
    split
    · exact le_rfl
    · positivity
  have h := square_tail k
  have hpos : 0 < 1/((100+k:ℕ):ℚ) := by positivity
  linarith

theorem prime_weight_bound (n : ℕ) :
    (∑ p ∈ ((range (n.sqrt+1)).filter fun p => p.Prime ∧ ¬p∣n), 1/(p:ℚ)^2) +
    (∑ p ∈ n.primeFactors.filter (· ≤ 7), 1/(p:ℚ)^2) < 25/54 := by
  let P := (range (n.sqrt+1)).filter fun p => p.Prime ∧ ¬p∣n
  let S := n.primeFactors.filter (· ≤ 7)
  change (∑ p ∈ P, 1/(p:ℚ)^2) + (∑ p ∈ S, 1/(p:ℚ)^2) < 25/54
  have hdis : Disjoint P S := by
    apply disjoint_left.mpr
    intro p hp hs
    exact (mem_filter.mp hp).2.2 (Nat.dvd_of_mem_primeFactors (mem_filter.mp hs).1)
  rw [← sum_union hdis]
  apply lt_of_le_of_lt _ (reciprocal_sum (n.sqrt+8))
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => by positivity)
  intro p hp
  rcases mem_union.mp hp with h|h
  · obtain ⟨hr,hprime,_⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; omega), hprime⟩
  · obtain ⟨hp',hle⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hp'⟩

end A294

open Finset

namespace A294

private def primeRatio (p : ℕ) : ℚ := p * (1 - (p : ℚ)⁻¹)^3 / 8

private theorem large_prime_ratio {p : ℕ} (hp : p.Prime) (h : 7 < p) :
    8 ≤ (p : ℚ) * (1 - (p : ℚ)⁻¹)^3 := by
  have h11 : 11 ≤ p := by
    by_contra! ht
    interval_cases p <;> norm_num at hp
  have hreal : (11:ℚ) ≤ p := by exact_mod_cast h11
  have hpos : (0:ℚ) < p := by linarith
  field_simp
  nlinarith [sq_nonneg ((p:ℚ)-11),mul_nonneg (sub_nonneg.mpr hreal) (sq_nonneg ((p:ℚ)-11))]

/-- The totient growth required by the squarefree-summand sieve. At primes through seven
the four possible losses are absorbed by the reciprocal-square correction. -/
theorem totient_growth (n : ℕ) (hn : 0 < n) :
    (1/27 + ∑ p ∈ n.primeFactors.filter (· ≤ 7), 1/(p:ℚ)^2)^3 * (n.totient:ℚ)^3 ≥
      ((2:ℚ)^n.primeFactors.card)^3 * (n:ℚ)^2/27^3 := by
  let S := n.primeFactors.filter (· ≤ 7)
  let E := (1/27:ℚ) + ∑ p ∈ S, 1/(p:ℚ)^2
  let F := ∏ p ∈ n.primeFactors, (1-(p:ℚ)⁻¹)^3
  have hs : S ⊆ ({2,3,5,7} : Finset ℕ) := by
    intro p h
    obtain ⟨hmem,h7⟩ := mem_filter.mp h
    have hp := Nat.prime_of_mem_primeFactors hmem
    interval_cases p <;> norm_num at *
  have htable : ∀ s ∈ ({2,3,5,7} : Finset ℕ).powerset,
      (1/27:ℚ)^3 ≤ ((1/27:ℚ) + ∑ p ∈ s, 1/(p:ℚ)^2)^3 * ∏ p ∈ s, primeRatio p := by
    decide +kernel
  have hcorr : (1/27:ℚ)^3 ≤ E^3 * ∏ p ∈ S, primeRatio p :=
    htable S (mem_powerset.mpr hs)
  have hnon (p : ℕ) (hp : p ∈ n.primeFactors) : 0 ≤ 1 - (p:ℚ)⁻¹ := by
    have h1 : (1:ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
  have hprod : (8:ℚ)^n.primeFactors.card * (∏ p ∈ S, primeRatio p) ≤
      (∏ p ∈ n.primeFactors, (p:ℚ)) * F := by
    change _ * (∏ p ∈ n.primeFactors.filter (· ≤ 7), primeRatio p) ≤
      _ * ∏ p ∈ n.primeFactors, (1-(p:ℚ)⁻¹)^3
    rw [prod_filter,← prod_const (s := n.primeFactors) (b := (8:ℚ)),← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod
    · intro p hp
      by_cases ht : p ≤ 7
      · simp only [ht,if_true,primeRatio]
        have := hnon p hp
        positivity
      · simp [ht]
    · intro p hp
      by_cases ht : p ≤ 7
      · simp only [ht,if_true,primeRatio]
        exact le_of_eq (by ring)
      · simpa [ht] using large_prime_ratio (Nat.prime_of_mem_primeFactors hp) (by omega)
  have hr : (∏ p ∈ n.primeFactors, (p:ℚ)) ≤ n := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hF : 0 ≤ F := prod_nonneg fun p hp => pow_nonneg (hnon p hp) _
  have hmain := hprod.trans (mul_le_mul_of_nonneg_right hr hF)
  have hphi : (n.totient:ℚ)^3 = (n:ℚ)^3 * F := by
    rw [Nat.totient_eq_mul_prod_factors,mul_pow,← Finset.prod_pow]
  have he : 0 ≤ E := by dsimp [E]; positivity
  have hpow : ((2:ℚ)^n.primeFactors.card)^3 = 8^n.primeFactors.card := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  change _ ≤ E^3 * _
  rw [hpow]
  calc
    _ = (8^n.primeFactors.card * (n:ℚ)^2) * (1/27)^3 := by ring
    _ ≤ (8^n.primeFactors.card * (n:ℚ)^2) * (E^3 * ∏ p ∈ S, primeRatio p) :=
      mul_le_mul_of_nonneg_left hcorr (by positivity)
    _ = E^3 * ((n:ℚ)^2 * (8^n.primeFactors.card * ∏ p ∈ S, primeRatio p)) := by ring
    _ ≤ E^3 * ((n:ℚ)^2 * ((n:ℚ)*F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmain (by positivity)) (pow_nonneg he _)
    _ = E^3 * (n.totient:ℚ)^3 := by rw [hphi]; ring

end A294

namespace A294
open Finset

theorem growth_gap (n : ℕ) (hn : 15625 ≤ n) :
    (2:ℚ)^n.primeFactors.card * ((n.sqrt:ℚ)/3+3) <
      2*(n.totient:ℚ)*(1/27+∑ p ∈ n.primeFactors.filter (· ≤ 7), 1/(p:ℚ)^2) := by
  let t : ℚ := n.sqrt
  let a : ℚ := 2^n.primeFactors.card
  let E : ℚ := 1/27+∑ p ∈ n.primeFactors.filter (· ≤ 7), 1/(p:ℚ)^2
  have ht : (125:ℚ) ≤ t := by
    dsimp [t]
    exact_mod_cast (Nat.le_sqrt.mpr (by simpa using hn) : 125 ≤ n.sqrt)
  have ht0 : 0 ≤ t := by linarith
  have hn2 : t^2 ≤ (n:ℚ) := by
    dsimp [t]
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have hn4 : t^4 ≤ (n:ℚ)^2 := by nlinarith [pow_le_pow_left₀ (sq_nonneg t) hn2 2]
  have ht4 : 1000*t^3 ≤ 8*t^4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (pow_nonneg ht0 3)]
  have he : 0 ≤ E := by dsimp [E]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hg : a^3*(n:ℚ)^2/27^3 ≤ E^3*(n.totient:ℚ)^3 := totient_growth n (by omega)
  change a*(t/3+3) < 2*(n.totient:ℚ)*E
  apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
  calc
    (a * (t/3+3))^3 < (a*(10*t/27))^3 := by
      gcongr
      linarith
    _ ≤ 8*(a^3*(n:ℚ)^2/27^3) := by
      rw [mul_pow]
      have hc : (10*t/27)^3 ≤ 8*(n:ℚ)^2/27^3 := by nlinarith
      calc
        _ ≤ a^3 * (8*(n:ℚ)^2/27^3) := mul_le_mul_of_nonneg_left hc (by positivity)
        _ = _ := by ring
    _ ≤ 8*(E^3*(n.totient:ℚ)^3) := by linarith
    _ = _ := by ring
end A294

namespace A294
open Finset

theorem primeCounting_le_third (t : ℕ) : Nat.primeCounting t ≤ t/3+3 := by
  by_cases ht : t < 6
  · interval_cases t <;> decide
  have hb := Nat.primeCounting_add_le (a:=6) (k:=6) (by decide) (by decide) (t-6)
  rw [show 6+(t-6)=t by omega,show Nat.primeCounting 6=3 by decide,
    show Nat.totient 6=2 by decide] at hb
  omega

theorem prime_card (t : ℕ) :
    (((range (t+1)).filter Nat.Prime).card : ℚ) ≤ (t:ℚ)/3+3 := by
  change ((Nat.primesLE t).card:ℚ) ≤ _
  rw [Nat.primesLE_card_eq_primeCounting]
  have h := primeCounting_le_third t
  have h' : 3*(Nat.primeCounting t) ≤ t+9 := by omega
  exact_mod_cast (by linarith [show (3:ℚ)*(Nat.primeCounting t) ≤ t+9 by exact_mod_cast h'] :
    (Nat.primeCounting t:ℚ) ≤ t/3+3)

theorem pair_of_bad (n : ℕ) (hn : 1<n) (h : 2*(badCount n:ℚ) < n.totient) :
    ∃ k, 0<k ∧ k<n ∧ n.Coprime k ∧ Squarefree k ∧ Squarefree (n-k) := by
  classical
  by_contra hno
  let S := (range n).filter (fun k => n.Coprime k)
  let B := (range n).filter (fun i => n.Coprime (i+1) ∧ ¬ Squarefree (i+1))
  have hsub : S ⊆ B.image (fun i => i+1) ∪ B.image (fun i => n-(i+1)) := by
    intro k hk
    obtain ⟨hklt,hcop⟩ := mem_filter.mp hk
    have hkn := mem_range.mp hklt
    have hkpos : 0<k := by
      by_contra! hz
      have e : k=0 := by omega
      simp [e] at hcop
      omega
    by_cases hs : Squarefree k
    · have hbad : ¬ Squarefree (n-k) := by
        intro hnk
        exact hno ⟨k,hkpos,hkn,hcop,hs,hnk⟩
      apply mem_union_right
      apply mem_image.mpr
      refine ⟨n-k-1, ?_, by omega⟩
      apply mem_filter.mpr
      rw [show n-k-1+1=n-k by omega]
      exact ⟨mem_range.mpr (by omega), (Nat.coprime_self_sub_right hkn.le).2 hcop,hbad⟩
    · apply mem_union_left
      apply mem_image.mpr
      refine ⟨k-1, ?_, by omega⟩
      apply mem_filter.mpr
      rw [show k-1+1=k by omega]
      exact ⟨mem_range.mpr (by omega),hcop,hs⟩
  have hc : S.card ≤ B.card+B.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  change n.totient ≤ badCount n+badCount n at hc
  have hh : 2*badCount n < n.totient := by exact_mod_cast h
  omega
end A294

namespace A294
open Finset

theorem half_of_growth_gap (n : ℕ) (hn : 1 < n)
    (hgap : (2:ℚ)^n.primeFactors.card * ((n.sqrt:ℚ)/3+3) <
      2*n.totient*(1/27+∑ p ∈ n.primeFactors.filter (·≤7), 1/(p:ℚ)^2))
    (hπ : (((range (n.sqrt+1)).filter Nat.Prime).card:ℚ) ≤ (n.sqrt:ℚ)/3+3) :
    2*(badCount n:ℚ) < n.totient := by
  let P := ∑ p ∈ ((range (n.sqrt+1)).filter fun p => p.Prime ∧ ¬p∣n), 1/(p:ℚ)^2
  let S := ∑ p ∈ n.primeFactors.filter (·≤7), 1/(p:ℚ)^2
  let G := (2:ℚ)^n.primeFactors.card
  let cnt : ℚ := ((range (n.sqrt+1)).filter Nat.Prime).card
  have h₁ : 2*(badCount n:ℚ) ≤ 2*n.totient*P+G*cnt := bad_bound n hn
  have h₂ : G*cnt < 2*n.totient*(1/27+S) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hπ (by positivity : 0≤(2:ℚ)^n.primeFactors.card)) hgap
  have hw : P+S < 25/54 := prime_weight_bound n
  have ht : (0:ℚ)<n.totient := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < n))
  have hsum : 2*(P+(1/27+S)) < 1 := by linarith
  nlinarith [mul_lt_mul_of_pos_left hsum ht]

theorem large_pair (n : ℕ) (hn : 15625 ≤ n) :
    ∃ k, 0 < k ∧ k < n ∧ n.Coprime k ∧ Squarefree k ∧ Squarefree (n-k) := by
  have hn' : 1 < n := by omega
  exact pair_of_bad n hn' (half_of_growth_gap n hn' (growth_gap n hn) (prime_card n.sqrt))

end A294

namespace A294

private def squarefreeBits : ℕ := 0xee6caeceeea66aeceeae6e8ec6eee6eaeceee66e2ecaeee6e8eceeee6eaac66e66eaacccee4e8eceeee6eae4eeee6aae4eece6eaeceeae6e2ecaeea6caecc6ee6eaeceeee6eae4eae46eacceeee6eaecee6e6eae8ceee6caeceeee6ea6c6eee6ea6ceeec6eaeccaee6ea6ceaee0ea6cecee6ea6ceeee66aecee2e4eaeceeee6aaeceee66eaecaeee2e8eceeee6eaece6ee6e2aceeee4ea6cae6e6eae4ecec6aaeceece6eaecceee6a2ece6ea6eaecceee2eaeceeee6eacceaee6eacceeee6eaece66e66ae8ceee64ae8eeee6eaec6ece6eaeceeec6e2eceeee6ea6c6eae2eaececea6eaecaeee268eceaae6eaeceaee6eae8eee46eaecaeee6e8aceeee6eae4e4ee6eaaceeee4eaeceeee6eae4e6ee2aaece68e6eaeceeee6c2ecece26eaecceee2eae8eee66eaecaaee6eacceeee6eacc8e6e6eae8eeee6caeceeee6ea6c6eee6eaeceaec6e8eceeee4ea6ceeee262ececee6eaecee6e66aeceeae6aae8eeee6eaeceee64eaecaeee6e8eceece6e2ece6ee6eaacae6e4ea6ceeec6eae4eeee6aaeceece6eaace4ee2e2ec6eea2eaec4eee6eacceeee6eaeceaea4eacceeee66aecee2e6eae8eeee6c8eceece6eaec6e6e6eaecaeec6eaec6eee6ea6ceeea2eaececee6e8e4eeee66aeceeae6eaeceece6eaecece66eaac8eee6a8ececee6eaece2e66eaacecee4eae4eeee6eae4ee8e6aae8eece6caeceeee6e2eceeea6eaeccee66eae4eeee6eaece8ee6eaccceee6eaecee2e6eae8eeee6c26ceeee6eaec62ee6caeceeec4eaeceee66ea6ce6ea2eaecec6e6caecaeee62aeceeac6eaeceee66eaeccae66eaecaeee4e0eceeee6eaeca6ee6eaaceee84eaeceeee6eae4ceee6aaece6ce6eaececee2e2eceaea6eaccceee4eaeceeee66aeceaee66a4ceeee6eae8ea6c6eae8e6ce6caeceaee6eaec6eee6eaec6eec6eacceeea4ea6ceeee2e8ececee6eacceeee66aeceeae6eaecee6e6eaacaae66eaec2c6e6e8eceeee6eaece66e6eaa4eeee4aaeceeae6eae4eeee68aecee8e6eae8eeee6e2eceee26eaecceee6eaeceeee6eaeccaee6cacceeae6eaec6e6e6e268eece6caeceaee6eaec6eee4eaecaeec6eacceeee2ea6cee6e2eaececec6aaec6eee66aecee2c6eaeceeee6eaeceee66e2ecaeee6e8ecaeee6eaece6ec6eaaceeee4eaeceeec6eaa4e6e42aaeceece2eaeceeee6e2cceeea6eaccceee6eaeceeee66aeceaee6eac8eeee6eaecee4a6eae8eeee6ca6ceeee66aec6eee6eaeceee86eaeceeee6e868eeee2eaece4ee6a8eceeec66aecee8e6eaaceeee66aecece66eaecaeee6e8ecaeee6eae4e6ee6eaaceeae4eaec6eee6cae4eeee6aaeceece6eaeceee26e2eceeea62a6cccee6eaecceee6e8eceaee6eacceeee6ea6cee2e6eae8eaee6caeceeee4eaec6eee6eaeceeec6eaecee6e6ca6ceeee2aaececee2eaaceeee66aeceeae2eaeceeee2e2ecece66eaecaeee6e8eceeec6eaece6e66eaaceeee4eaece6ee6eae4eeee2aae4eece6eaccaeee6e2eceeea6eaecceae66aeceeee6eaa8eaee6e8cceece6caccec6e6e2e8ceee6caec6eee6eaec6eea6eaeceee46e8eceeee6ea6ceee626aece4ee6eaece6ee66aaceeae6eaececee6eaeceee66eaecaeee6e8a4ceee6eaece6ae6aaaceeee4caeceeee6eae4eeee4aacceec66eaeceeee6e26ceeea6e8ecceee6eaeceeee6caeceaee6ea4ceeee6eaecea6e6eae8eeee4cae4eeee6e2ec6eee6eaecee6c66aeceeee6aa6caeee2aaececee6eaecee6e66aeceeae6e2eceaee6eaecaec66aaeca6ec6e8eceeee6e2ece6ee6eaace6ee4ea6ceeee2eae4eeee6aaccecce6eaeceeae6e2eceeea662ecceee6e2e8eeee6eaeceace6eacceeee6eaecae6a6eaa824ee6caeceeea6eaec6eec6e8eceeec6e8ecceee6ea6ceeee2eaececee6e8aceeee66aececae6eaece6ee6eacceee66eae4aeee6e8eceeae2eaece6ee6caaceeee4eaeceeee4eac4eee66aaeceece2eaeceaee6e2ecceea6ea6cceee6eaeceeee6ea6ceaee66acceaec6eaecee6e4eae8eeee6cae8e6ee6eaec6e6e6eaaceeec6aaeceece6ea64eeee2eaececee6eaecee6e662eceeae6eaecaeee6eaeceee46eacc2eee6e8c8eee62eaece6ee6eaaceeea0eae8eeee6eac4eeee68aeceece6e8eceeee462eceeea6eae8ceee6eaeceece6eaaceaee6eacceeee6eaec6e6e6eae8eeea6caec6eee6e8e42eee6eaaceeec6eaeceeee6ea6ceeee2eaacecee6eaececee66aeceeae6eaeceeee6eae0e6e46eaecaeae6e8ececee6cae4e6ee6eaaceaee4eaeceee66eae4eeae6a8eceece6eaecceee6e2eceeea6ca6c46ee6ea6ceeee6eaeceaee6eacceeee4eaecee6e2eae8eeee6caecee666eaec6eee6aaeceeec6eaccecee6ea6caeee2eaececee6e2eceeee66aec8eae6eaec6eec6eaeceee66eaecaeee6e8ace6ee6eaece6ee26a8ceeee4ea4cceee6eae4eeee6aaecaece66aeceaae0e2e8eeea6eaeccece6eaece6ee4eaeceaee6eacc6eee6eaecee6a6eae8ceee6c8eceeee6eaec6cee6eaecee6c6eaeceeee6ea2ceeee2eaececee6aaeceee666aeceeae6eae4eeee6eaece6a66eaacaeee6c8ecaeee6eaece6ee4eaaceee64eaeceeee6eae4e6ee6a0cccece6eaeceeee6e2eceeea6ea6c8aee6eaeceaee6eaeceaee4eacceeec6eaecea6e6eae8ee6e4caece6ee6aaec6eee6eaeceeec6eaeceeee6ea6ce4ee2e2acecee6eaecacee66aeceeac2eaeceeee6eaeceee64eaeca6ee6e8cceeee2eaece6ee6ea8ceeee4eaecee
private def sfBit (n : ℕ) := squarefreeBits.testBit n

private def allBefore (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && allBefore f n

private theorem valid_before (f : ℕ → Bool) (N : ℕ) (h : allBefore f N) (i : ℕ) (hi : i < N) : f i := by
  induction N with
  | zero => omega
  | succ n ih =>
    simp only [allBefore,Bool.and_eq_true] at h
    by_cases he : i=n
    · simpa [he] using h.1
    · exact ih h.2 (by omega)

private def noSquareMultiples (d : ℕ) : Bool :=
  d < 2 || allBefore (fun j => !sfBit (d*d*j)) (15625/(d*d)+1)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem flags_checked : allBefore noSquareMultiples 126 := by decide +kernel

private theorem sfBit_sound {n : ℕ} (hn : 0 < n) (hnB : n < 15625) (hs : sfBit n) : Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have hsqr := Nat.le_of_dvd hn hd
  have hpB : p < 126 := by nlinarith
  have hp2 : ¬p < 2 := not_lt.mpr hp.two_le
  have hm := valid_before _ _ flags_checked p hpB
  simp only [noSquareMultiples,decide_eq_false hp2,Bool.false_or] at hm
  obtain ⟨j,hj⟩ := hd
  have hjB : j < 15625/(p*p)+1 := by
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hp.pos hp.pos)).mpr
    rw [Nat.mul_comm,← hj]
    omega
  have hh := valid_before _ _ hm j hjB
  simp [← hj,hs] at hh

private def candidates : List ℕ := [1,2,3,5,6,7,10,11,13]
private def usable (n k : ℕ) : Bool :=
  (0 < k) && (k < n) && (n.gcd k == 1) && sfBit k && sfBit (n-k)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem witnesses_checked : allBefore (fun n => n < 2 || candidates.any (usable n)) 15625 := by
  decide +kernel

theorem finite_pair (n : ℕ) (hn : 1 < n) (hs : n < 15625) :
    ∃ k, 0 < k ∧ k < n ∧ n.Coprime k ∧ Squarefree k ∧ Squarefree (n-k) := by
  have h := valid_before _ _ witnesses_checked n hs
  simp only [show ¬n < 2 by omega,decide_false,Bool.false_or,List.any_eq_true] at h
  obtain ⟨k,_,hk⟩ := h
  simp only [usable,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨hkp,hlt⟩,hcop⟩,hk0⟩,hs0⟩ := hk
  exact ⟨k,hkp,hlt,hcop,sfBit_sound hkp (by omega) hk0,sfBit_sound (by omega) (by omega) hs0⟩

end A294

namespace A294
open OMA.S_oeis_a294472

/-- A cutoff prime larger than the product vacuously satisfies its prime-gap condition. -/
theorem admissible_from_squarefree (n : ℕ) (hex :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Squarefree (n*k-k^2)) :
    ∃ z : ℕ, IsLeast (admissibleIndices n) z ∧ 1 ≤ z := by
  classical
  obtain ⟨k,hk,hkn,hs⟩ := hex
  let m := n*k-k^2
  have hy : m+2 ∈ admissibleIndices n := by
    refine ⟨by omega,k,hk,hkn,hs,?_⟩
    intro p hp q hq hc r hr hpr hrq
    have hpm : p ≤ m := Nat.le_of_mem_primeFactors hp
    have hcut : m+1 ≤ Nat.nth Nat.Prime (m+1) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _
    change Nat.nth Nat.Prime (m+2-1) ≤ p at hc
    rw [show m+2-1=m+1 by omega] at hc
    omega
  have hne : ∃ y, y ∈ admissibleIndices n := ⟨_,hy⟩
  exact ⟨Nat.find hne,⟨Nat.find_spec hne,fun _ hi => Nat.find_min' hne hi⟩,(Nat.find_spec hne).1⟩

theorem squarefree_from_pair {n : ℕ} (h : ∃ k : ℕ, 0 < k ∧ k < n ∧ n.Coprime k ∧
    Squarefree k ∧ Squarefree (n-k)) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Squarefree (n*k-k^2) := by
  obtain ⟨k,hp,hl,hc,hk,hm⟩ := h
  refine ⟨k,hp,hl,?_⟩
  have hcop := (Nat.coprime_sub_self_right hl.le).mpr hc.symm
  have hv := (Nat.squarefree_mul hcop).mpr ⟨hk,hm⟩
  simpa only [Nat.mul_sub,Nat.mul_comm k n,← sq] using hv

end A294

theorem OMA.solution : type_of% @OMA.S_oeis_a294472.main := by
  intro n hn
  apply A294.admissible_from_squarefree n
  apply A294.squarefree_from_pair
  by_cases h : n < 15625
  · exact A294.finite_pair n hn h
  · exact A294.large_pair n (by omega)
