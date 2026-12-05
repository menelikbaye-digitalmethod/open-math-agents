import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3
import Mathlib.NumberTheory.Primorial

/-!
A run of relaxed governor tests may use one multiplier d which varies with the
run. The length needed here depends exponentially on the number of distinct
primes of d, independently of their sizes or exponents. The large exceptional
primes remove at most one candidate per prime and offset. The small exceptional
primes are handled by the primorial spacing.

The governor-run criterion and transport appeared in @GlobalARB's R4.H2.R3. The
common-multiplier reduction R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2 by @bennybuoy uses a
run of length proportional to d. We replace that dependence by a bound
in terms of the number of distinct exceptional primes.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1

open Finset

/-- At most one candidate per exceptional prime and offset is lost. -/
def H1 : Prop :=
  ∀ (k T D b : ℕ) (S : Finset ℕ),
    (∀ p ∈ S, p.Prime ∧ T ≤ p ∧ ¬p ∣ D) →
    S.card * (k+1) < T →
    ∃ t < T, ∀ p ∈ S, ∀ i ≤ k, ¬ D * (b+t) ≡ i+1 [MOD p]

/-- The only open hypothesis: find runs longer than any prescribed
exponential in the number of exceptional primes, allowing a new multiplier
for every run. Its prime factors and their exponents have no size bound. -/
def H2 : Prop :=
  ∀ r : ℕ, ∃ a d : ℕ, 0 < d ∧ ∀ j < r ^ (d.primeFactors.card + 1),
    a+j+1 ∣ d * (a+j+1).centralBinom

theorem avoid_exceptional_primes : H1 := by
  classical
  intro k T D b S hS hT
  let hit (p i : ℕ) := (range T).filter fun t => D*(b+t) ≡ i+1 [MOD p]
  let bad := S.biUnion fun p => (range (k+1)).biUnion (hit p)
  have hsingle (p : ℕ) (hp : p ∈ S) (i : ℕ) : (hit p i).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hprime, hTp, hD⟩ := hS p hp
    obtain ⟨hu, heu⟩ := mem_filter.mp hu
    obtain ⟨hv, hev⟩ := mem_filter.mp hv
    have hm : b+u ≡ b+v [MOD p] :=
      (heu.trans hev.symm).cancel_left_of_coprime (hprime.coprime_iff_not_dvd.mpr hD)
    have eq : u % p = v % p := Nat.ModEq.add_left_cancel' b hm
    simpa only [Nat.mod_eq_of_lt ((mem_range.mp hu).trans_le hTp),
      Nat.mod_eq_of_lt ((mem_range.mp hv).trans_le hTp)] using eq
  have row (p : ℕ) (hp : p ∈ S) : ((range (k+1)).biUnion (hit p)).card ≤ k+1 :=
    card_biUnion_le.trans ((sum_le_sum (fun i _ => hsingle p hp i)).trans_eq (by simp))
  have size : bad.card ≤ S.card * (k+1) :=
    card_biUnion_le.trans ((sum_le_sum row).trans_eq (by simp))
  have hsub : ¬range T ⊆ bad := by
    intro h
    have := card_le_card h
    simp only [card_range] at this
    omega
  obtain ⟨t, ht, hout⟩ := not_subset.mp hsub
  refine ⟨t, mem_range.mp ht, ?_⟩
  intro p hp i hi hc
  exact hout (mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr
    ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨ht,hc⟩⟩⟩)

private lemma transport {p m : ℕ} (hm : p ∣ m) :
    ∀ i : ℕ, i < p → m.centralBinom.factorization p ≤ (m+i).centralBinom.factorization p := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hn : ¬ p ∣ m+i+1 := by
      intro h
      have ht : p ∣ i+1 := (Nat.dvd_add_iff_right hm).mpr (by simpa [Nat.add_assoc] using h)
      exact (by omega : ¬p ≤ i+1) (Nat.le_of_dvd (by omega) ht)
    have hv : (m+i).centralBinom ∣ (m+i+1) * (m+i+1).centralBinom := by
      rw [Nat.succ_mul_centralBinom_succ]
      exact dvd_mul_left _ _
    have he := (Nat.factorization_le_iff_dvd (Nat.centralBinom_ne_zero _) (mul_ne_zero
      (by omega : m+i+1 ≠ 0) (Nat.centralBinom_ne_zero _))).mpr hv p
    rw [Nat.factorization_mul (by omega : m+i+1 ≠ 0) (Nat.centralBinom_ne_zero _),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, Nat.zero_add] at he
    exact (ih (by omega)).trans he

private lemma unique_offset {p n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hip : i < p) (hjp : j < p)
    (hdi : p ∣ n-i) (hdj : p ∣ n-j) : i = j := by
  have eq : i % p = j % p :=
    ((Nat.modEq_iff_dvd' hi).mpr hdi).trans ((Nat.modEq_iff_dvd' hj).mpr hdj).symm
  simpa only [Nat.mod_eq_of_lt hip, Nat.mod_eq_of_lt hjp] using eq

private lemma block_length (k s : ℕ) :
    let A := (primorial (k+1))^(k+1)
    let T := (k+1)*(s+1)
    k + A * primorial T * T ≤ ((k+1+A)*8^(k+1))^(s+1) := by
  intro A T
  have ht : T ≤ 2^T := Nat.lt_two_pow_self.le
  have hbudget : primorial T * T ≤ 8^T := calc
    _ ≤ 4^T * 2^T := Nat.mul_le_mul (primorial_le_four_pow _) ht
    _ = 8^T := by rw [← mul_pow]; norm_num
  have hblock := Nat.mul_le_mul_left A hbudget
  have hscale : k ≤ (k+1) * 8^T :=
    (Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hcoef : k+1+A ≤ (k+1+A)^(s+1) := Nat.le_self_pow (by omega) _
  calc
    _ ≤ (k+1+A) * 8^T := by rw [Nat.add_mul]; simpa only [Nat.mul_assoc] using Nat.add_le_add hscale hblock
    _ ≤ (k+1+A)^(s+1) * 8^T := Nat.mul_le_mul_right _ hcoef
    _ = _ := by dsimp only [T]; rw [mul_pow, ← pow_mul]

/-- Uniform comparison with the earlier length criterion. Only primes less
than r can contribute a factor smaller than r to the squarefree kernel of d. -/
theorem compare_lengths (r d : ℕ) (hd : 0 < d) :
    r^(d.primeFactors.card+1) ≤ r^(r+1)*d := by
  classical
  by_cases hr : r = 0
  · simp [hr]
  let small := d.primeFactors.filter fun p => p<r
  let large := d.primeFactors.filter fun p => ¬p<r
  have hs : small.card ≤ r := by
    rw [← card_range r]
    exact card_le_card (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  have split : small.card + large.card = d.primeFactors.card :=
    d.primeFactors.card_filter_add_card_filter_not (fun p => p<r)
  have hl : r^large.card ≤ d := calc
    _ = ∏ _p ∈ large, r := by simp
    _ ≤ ∏ p ∈ large, p := prod_le_prod' (fun p hp => by
      have := (mem_filter.mp hp).2
      omega)
    _ ≤ d := Nat.le_of_dvd hd ((prod_dvd_prod_of_subset large d.primeFactors id
      (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd d))
  rw [show d.primeFactors.card+1 = (small.card+1)+large.card by omega, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) hl

/-- For fixed r the new length grows more slowly than any positive power of d. -/
theorem subpower_length (r b d : ℕ) (hd : 0 < d) :
    (r^(d.primeFactors.card+1))^b ≤ (r^b)^(r^b+1)*d := by
  simpa only [← pow_mul, Nat.mul_comm (d.primeFactors.card+1) b] using
    compare_lengths (r^b) d hd

/-- The missing primes can move arbitrarily from one run to the next. -/
theorem of_bounded_number_of_primes (s : ℕ)
    (h : ∀ L : ℕ, ∃ a d : ℕ, 0 < d ∧ d.primeFactors.card ≤ s ∧
      ∀ j < L, a+j+1 ∣ d*(a+j+1).centralBinom) : H2 := by
  intro r
  obtain ⟨a,d,hd,hs,good⟩ := h (r^(s+1))
  refine ⟨a,d,hd,?_⟩
  intro j hj
  by_cases hr : r=0
  · simp [hr] at hj
  · exact good j (hj.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))

/-- The previous common-multiplier hypothesis supplies the new one after a
change of the prescribed constant, uniformly in the multiplier. -/
theorem of_linear_multiplier_blocks
    (h : ∀ w : ℕ, ∃ a d : ℕ, 0 < d ∧ ∀ j < w*d,
      a+j+1 ∣ d*(a+j+1).centralBinom) : H2 := by
  intro r
  obtain ⟨a,d,hd,good⟩ := h (r^(r+1))
  exact ⟨a,d,hd,fun j hj => good j (hj.trans_le (compare_lengths r d hd))⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3.H2 := by
  classical
  intro sieve blocks k
  let A := (primorial (k+1))^(k+1)
  obtain ⟨a,d,hd,run⟩ := blocks ((k+1+A)*8^(k+1))
  let T := (k+1)*(d.primeFactors.card+1)
  let D := A * primorial T
  let b := (a+k+1)/D + 1
  let S := d.primeFactors.filter fun p => ¬p ∣ D
  have hD : 0 < D := Nat.mul_pos (pow_pos (primorial_pos _) _) (primorial_pos _)
  have sieve_primes (p : ℕ) (hpS : p ∈ S) : p.Prime ∧ T ≤ p ∧ ¬p ∣ D := by
    obtain ⟨hp, hnd⟩ := mem_filter.mp hpS
    have hprime := Nat.prime_of_mem_primeFactors hp
    refine ⟨hprime,?_,hnd⟩
    by_contra! hlt
    exact hnd ((hprime.dvd_primorial_iff.mpr hlt.le).trans (dvd_mul_left _ _))
  have hsize : S.card * (k+1) < T := by
    have h := Nat.mul_le_mul_right (k+1) (card_filter_le d.primeFactors (fun p => ¬p ∣ D))
    change S.card * (k+1) ≤ d.primeFactors.card * (k+1) at h
    dsimp only [T]
    rw [Nat.mul_add (k+1) d.primeFactors.card 1, Nat.mul_comm (k+1) d.primeFactors.card, Nat.mul_one]
    omega
  obtain ⟨t,ht,clean⟩ := sieve k T D b S sieve_primes hsize
  let n := D*(b+t)-1
  have low : a+k+1 < D*b := Nat.lt_mul_div_succ _ hD
  have hbt : D*b ≤ D*(b+t) := Nat.mul_le_mul_left _ (by omega)
  have he : n+1 = D*(b+t) := by dsimp only [n]; omega
  have high : n ≤ a+k+D*T := by
    have hdv := Nat.mul_div_le (a+k+1) D
    have htt := Nat.mul_le_mul_left D (show 1+t ≤ T by omega)
    have hbn : D*(b+t) = D*((a+k+1)/D) + D*(1+t) := by dsimp only [b]; ring
    omega
  have hlength : k+D*T ≤ ((k+1+A)*8^(k+1))^(d.primeFactors.card+1) :=
    block_length k d.primeFactors.card
  have halign : ∀ p : ℕ, p.Prime → p ≤ k+1 → p^(k+1) ∣ n+1 := by
    intro p hp hpk
    rw [he]
    exact (pow_dvd_pow_of_dvd (hp.dvd_primorial_iff.mpr hpk) (k+1)).trans
      ((dvd_mul_right A (primorial T)).trans (dvd_mul_right D (b+t)))
  refine ⟨n,by omega,halign,?_⟩
  intro p hp hpk _
  rw [← show n.centralBinom.factorization p =
      ((Ico 1 (2*n+1)).filter fun j => p^j ≤ 2*(n%p^j)).card by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' (b:=2*n+1) hp
      (by have := Nat.log_le_self p (n+n); omega)]
    simp only [two_mul]]
  by_cases hex : ∃ i ∈ range (k+1), p ∣ n-i
  · obtain ⟨i,hi,hit⟩ := hex
    have hik := mem_range.mp hi
    have hz (j : ℕ) (hj : j ∈ range (k+1)) (hne : j ≠ i) : (n-j).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdj
      exact hne (unique_offset (by have := mem_range.mp hj; omega) (by omega)
        (by have := mem_range.mp hj; omega) (by omega) hdj hit)
    rw [sum_eq_single i hz (fun h => (h hi).elim)]
    have hres : D*(b+t) ≡ i+1 [MOD p] := by
      rw [← he]
      apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' (by omega)).mpr
      simpa only [Nat.add_sub_add_right] using hit
    have hDnd : ¬p ∣ D := by
      intro h
      have hzero := (Nat.modEq_zero_iff_dvd.mpr (h.trans (dvd_mul_right D (b+t)))).symm.trans hres
      exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : i+1 < p))
        (Nat.modEq_zero_iff_dvd.mp hzero.symm)
    have hpd : ¬p ∣ d := by
      intro h
      exact clean p (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,h,hd.ne'⟩,hDnd⟩) i (by omega) hres
    have hv := run (n-i-a-1) (by omega)
    rw [show a+(n-i-a-1)+1=n-i by omega] at hv
    have fac := (Nat.factorization_le_iff_dvd (by omega : n-i≠0)
      (mul_ne_zero hd.ne' (Nat.centralBinom_ne_zero _))).mpr hv p
    rw [Nat.factorization_mul hd.ne' (Nat.centralBinom_ne_zero _), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpd, zero_add] at fac
    have htrans := transport hit i (by omega)
    rw [Nat.sub_add_cancel (by omega : i ≤ n)] at htrans
    exact fac.trans htrans
  · rw [sum_eq_zero (fun i hi => Nat.factorization_eq_zero_of_not_dvd
      (fun h => hex ⟨i,hi,h⟩))]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1
