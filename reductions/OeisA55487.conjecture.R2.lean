import FormalConjectures.OEIS.«55487»

-- Credit: @perturbedmuffin

/-!
# Shifted-prime correlation among short factorial splits

The short-divisor set is invariant under swapping its two components.
Compare the count of pairs with both shifts prime to the independent
baseline given by the product of the two marginal counts.
-/

namespace OMA.R_OeisA55487_conjecture_R2

open OeisA55487 Finset

-- The inverse-totient bridge is reused from the accepted first reduction.
-- Root reductions are checked as standalone modules.

/-- The multiples of a prime divisor account for at least its cofactor in the totient loss. -/
private theorem prime_divisor_loss {r : ℕ} (hr : r.Prime) (k : ℕ) :
    (r*k).totient + k ≤ r*k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    by_cases hd : r ∣ k
    · obtain ⟨t, rfl⟩ := hd
      have ht : 0 < t := Nat.pos_of_mul_pos_left hk
      have hlt : t < r*t := by nlinarith [hr.two_le]
      rw [Nat.totient_mul_of_prime_of_dvd hr (dvd_mul_right r t), ← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (ih t hlt)
    · rw [Nat.totient_mul_of_prime_of_not_dvd hr hd]
      have hpred : r - 1 + 1 = r := Nat.sub_add_cancel hr.one_lt.le
      nlinarith [Nat.mul_le_mul_left (r-1) (Nat.totient_le k),
        congrArg (· * k) hpred]

/-- A composite number in the cubic range is a product of two primes, counting multiplicity. -/
private theorem short_composite {m : ℕ} (hm : 1 < m) (hnp : ¬ m.Prime)
    (hshort : (m - m.totient)^3 ≤ m.totient^2) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ m = r*s := by
  let r := m.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  obtain ⟨k,hk⟩ := Nat.minFac_dvd m
  change m = r*k at hk
  have hnot1 : k ≠ 1 := by
    intro h
    rw [h, mul_one] at hk
    exact hnp (hk ▸ hr)
  have hkpos : 0 < k := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hk; omega
  refine ⟨r,k,hr,?_,hk⟩
  by_contra hcomp
  have hsmall : r ≤ k.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime hnot1).two_le ((Nat.minFac_dvd k).trans ⟨r, by simpa [mul_comm] using hk⟩)
  have hrsq : r^2 ≤ k :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self hkpos hcomp)
  have hloss := prime_divisor_loss hr k
  rw [← hk] at hloss
  have hkc : k^3 ≤ (m-m.totient)^3 := Nat.pow_le_pow_left (by omega) 3
  have hlow : m^2 ≤ k^3 := by
    rw [hk, mul_pow]
    calc r^2 * k^2 ≤ k * k^2 := Nat.mul_le_mul_right _ hrsq
         _ = _ := by ring
  have hlt : m.totient^2 < m^2 := Nat.pow_lt_pow_left (Nat.totient_lt m hm) (by decide)
  omega

private theorem factorial_gt_square {n : ℕ} (hn : 4 ≤ n) : n^2 < n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    nlinarith [Nat.mul_le_mul_left (n+1) (Nat.succ_le_of_lt ih),
      Nat.mul_le_mul_left (n^2) hn]

private theorem factorial_ne_totient_prime_square {n r : ℕ} (hn : 4 ≤ n) (hr : r.Prime) :
    (r*r).totient ≠ n.factorial := by
  rw [← pow_two, Nat.totient_prime_pow_succ hr 1, pow_one]
  intro he
  have hle := hr.dvd_factorial.mp (show r ∣ n.factorial from ⟨_,he.symm⟩)
  have hlt := factorial_gt_square hn
  nlinarith [Nat.mul_le_mul hle hle, Nat.mul_le_mul_left r (Nat.sub_le r 1)]

/-- Bertrand supplies a prime with factorial valuation exactly one. -/
private theorem factorial_ne_square {n : ℕ} (hn : 2 ≤ n) (t : ℕ) : n.factorial ≠ t*t := by
  obtain ⟨s,hs,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  have hsn : s ≤ n := by omega
  have hns : n < 2*s := by omega
  have hs2 := hs.two_le
  have hsq : n < s^2 := by nlinarith [Nat.mul_le_mul_right s hs2]
  have hlog : Nat.log s n < 2 := (Nat.log_lt_iff_lt_pow hs.one_lt (by omega)).2 hsq
  have hd : n/s = 1 := (Nat.div_eq_of_lt_le (k:=1) (by simpa) (by simpa [two_mul] using hns))
  have hval : n.factorial.factorization s = 1 := by
    rw [Nat.factorization_factorial hs hlog]
    simp [show Finset.Ico 1 2 = {1} by decide, hd]
  intro he
  have ht : t ≠ 0 := by intro h; exact n.factorial_ne_zero (by simpa [h] using he)
  rw [he, Nat.factorization_mul ht ht] at hval
  simp only [Finsupp.coe_add, Pi.add_apply] at hval
  omega

/-- At fixed product, moving a factor into the interval between the old factors can
only decrease the sum. Both possible orientations of the new pair are covered. -/
private theorem shifted_pair_le {x y d e : ℕ} (hd : 0 < d) (hx : x ≤ d) (hy : d ≤ y)
    (he : d*e = x*y) : (d+1)*(e+1) ≤ (x+1)*(y+1) := by
  have hs : d+e ≤ x+y := by
    have hc : d*(d+e) ≤ d*(x+y) := by
      zify at *
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
    exact Nat.le_of_mul_le_mul_left hc hd
  nlinarith

/-- The canonical pair is a totient preimage no larger than any shifted-prime pair. -/
private theorem canonical_le_sorted {n x y : ℕ} (hn : 2 ≤ n) (hx : (x+1).Prime)
    (hy : (y+1).Prime) (hxy : x ≤ y) (hprod : n.factorial = x*y) :
    (p n).Prime ∧ (q n).Prime ∧ (p n*q n).totient = n.factorial ∧ p n*q n ≤ (x+1)*(y+1) := by
  have hxp := hx.two_le
  have hyp := hy.two_le
  let S := {t : ℕ | t.Prime ∧ n.factorial.sqrt < t ∧ (t-1) ∣ n.factorial ∧
    (n.factorial/(t-1)+1).Prime}
  have hycut : n.factorial.sqrt < y+1 := Nat.sqrt_lt.mpr (by
    nlinarith [Nat.mul_le_mul_right y hxy])
  have hym : y+1 ∈ S := by
    change (y+1).Prime ∧ _ ∧ _ ∧ _
    simp only [Nat.add_sub_cancel]
    exact ⟨hy,hycut,⟨x,by simpa [mul_comm] using hprod⟩,
      by simpa [hprod, Nat.mul_div_cancel _ (show 0 < y by omega)] using hx⟩
  have hp : p n ∈ S := Nat.sInf_mem (show S.Nonempty from ⟨_,hym⟩)
  obtain ⟨hpprime,hcut,hdvd,hqprime⟩ := hp
  change (q n).Prime at hqprime
  have hple : p n ≤ y+1 := Nat.sInf_le hym
  let d := p n - 1
  let e := q n - 1
  have hdp : d+1 = p n := Nat.sub_add_cancel hpprime.one_lt.le
  have heq : e+1 = q n := Nat.sub_add_cancel hqprime.one_lt.le
  have hde : d*e = n.factorial := by
    dsimp [d,e,q]
    exact Nat.mul_div_cancel' hdvd
  have hne : p n ≠ q n := by
    intro h
    exact factorial_ne_square hn d (by simpa [d,e,← h] using hde.symm)
  have hcop := (Nat.coprime_primes hpprime hqprime).mpr hne
  have hxs : x ≤ n.factorial.sqrt := Nat.le_sqrt.mpr (hprod ▸ Nat.mul_le_mul_left _ hxy)
  refine ⟨hpprime,hqprime,?_,?_⟩
  · rw [Nat.totient_mul hcop, Nat.totient_prime hpprime, Nat.totient_prime hqprime]
    exact hde
  · rw [← hdp, ← heq]
    apply shifted_pair_le (by have := hpprime.two_le; omega) (by omega) (by omega)
    exact hde.trans hprod

private theorem canonical_le_pair {n x y : ℕ} (hn : 2 ≤ n) (hx : (x+1).Prime)
    (hy : (y+1).Prime) (hprod : n.factorial = x*y) :
    (p n).Prime ∧ (q n).Prime ∧ (p n*q n).totient = n.factorial ∧ p n*q n ≤ (x+1)*(y+1) := by
  rcases le_total x y with h | h
  · exact canonical_le_sorted hn hx hy h hprod
  · simpa only [mul_comm (y+1) (x+1)] using
      canonical_le_sorted hn hy hx h (hprod.trans (Nat.mul_comm x y))

/-- Any two-prime preimage bounds the canonical product, including at the endpoints
where the first eligible prime can be the smaller of the two primes. -/
private theorem canonical_le_semiprime {n r s : ℕ} (hn : 4 ≤ n) (hr : r.Prime) (hs : s.Prime)
    (hphi : (r*s).totient = n.factorial) :
    (p n).Prime ∧ (q n).Prime ∧ (p n*q n).totient = n.factorial ∧ p n*q n ≤ r*s := by
  have hrs : r ≠ s := by
    rintro rfl
    exact factorial_ne_totient_prime_square hn hr hphi
  have htot := Nat.totient_mul ((Nat.coprime_primes hr hs).mpr hrs)
  rw [hphi, Nat.totient_prime hr, Nat.totient_prime hs] at htot
  have herr := Nat.sub_add_cancel hr.one_lt.le
  have hess := Nat.sub_add_cancel hs.one_lt.le
  simpa only [herr,hess] using canonical_le_pair (by omega : 2 ≤ n)
    (by rwa [herr] : (r-1+1).Prime) (by rwa [hess] : (s-1+1).Prime) htot

/-- One short preimage, of any shape, certifies the exact conclusion. -/
private theorem of_short_inverse {n w : ℕ} (hn : 4 ≤ n) (hcom : ¬ isFactorialPrime n)
    (hw : w.totient = n.factorial) (hshort : (w-n.factorial)^3 ≤ n.factorial^2) :
    (p n).Prime ∧ a n = p n*q n := by
  let T := {m : ℕ | 0 < m ∧ m.totient = n.factorial}
  have hlarge : 1 < n.factorial := by
    have := factorial_gt_square hn
    nlinarith [Nat.mul_le_mul hn hn]
  have hwpos : 0 < w := by
    have := Nat.totient_le w
    omega
  have hwm : w ∈ T := ⟨hwpos,hw⟩
  have hm : a n ∈ T := Nat.sInf_mem (show T.Nonempty from ⟨w,hwm⟩)
  obtain ⟨hmpos,hphi⟩ := hm
  have hle : a n ≤ w := Nat.sInf_le hwm
  have hmgt : 1 < a n := by have := Nat.totient_le (a n); omega
  have hnp : ¬ (a n).Prime := by
    intro ha
    rw [Nat.totient_prime ha] at hphi
    exact hcom (show (n.factorial+1).Prime from (by rwa [show n.factorial+1 = a n by omega]))
  have hs : (a n - (a n).totient)^3 ≤ (a n).totient^2 := by
    rw [hphi]
    exact (Nat.pow_le_pow_left (Nat.sub_le_sub_right hle _) _).trans hshort
  obtain ⟨r,s,hr,hs,he⟩ := short_composite hmgt hnp hs
  obtain ⟨hpp,_,hpq,hmin⟩ := canonical_le_semiprime hn hr hs (he ▸ hphi)
  rw [← he] at hmin
  have hpqpos : 0 < p n*q n := by have := Nat.totient_le (p n*q n); omega
  exact ⟨hpp,le_antisymm (Nat.sInf_le (show p n*q n ∈ T from ⟨hpqpos,hpq⟩)) hmin⟩

private theorem of_short_pair {n x y : ℕ} (hn : 4 ≤ n) (hcom : ¬ isFactorialPrime n)
    (hx : (x+1).Prime) (hy : (y+1).Prime) (hprod : n.factorial = x*y)
    (hshort : (x+y+1)^3 ≤ n.factorial^2) : (p n).Prime ∧ a n = p n * q n := by
  have hne : x+1 ≠ y+1 := by
    intro h
    exact factorial_ne_square (n:=n) (by omega) x (by rwa [show y = x by omega] at hprod)
  have hphi := Nat.totient_mul ((Nat.coprime_primes hx hy).mpr hne)
  rw [Nat.totient_prime hx, Nat.totient_prime hy] at hphi
  simp only [Nat.add_sub_cancel] at hphi
  apply of_short_inverse hn hcom (hphi.trans hprod.symm)
  rwa [show (x+1)*(y+1)-n.factorial = x+y+1 by rw [hprod, show (x+1)*(y+1) = x+y+1+x*y by ring, Nat.add_sub_cancel]]

private def shortPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  n.factorial.divisorsAntidiagonal.filter
    (fun xy => (xy.1 + xy.2 + 1) ^ 3 ≤ n.factorial ^ 2)

private def firstPrime (n : ℕ) : Finset (ℕ × ℕ) :=
  (shortPairs n).filter (fun xy => (xy.1 + 1).Prime)

private def bothPrime (n : ℕ) : Finset (ℕ × ℕ) :=
  (firstPrime n).filter (fun xy => (xy.2 + 1).Prime)

private theorem marginal_counts_eq (n : ℕ) :
    (firstPrime n).card = ((shortPairs n).filter (fun xy => (xy.2 + 1).Prime)).card := by
  have swap_mem (xy : ℕ × ℕ) : xy.swap ∈ shortPairs n ↔ xy ∈ shortPairs n := by
    simp [shortPairs, mul_comm, add_comm]
  refine Finset.card_bij (fun xy _ => xy.swap) ?_ ?_ ?_
  · intro xy hxy
    obtain ⟨hshort, hp⟩ := Finset.mem_filter.mp hxy
    exact Finset.mem_filter.mpr ⟨(swap_mem xy).mpr hshort, hp⟩
  · intro x _ y _ heq
    simpa using congrArg Prod.swap heq
  · intro xy hxy
    obtain ⟨hshort, hp⟩ := Finset.mem_filter.mp hxy
    exact ⟨xy.swap, Finset.mem_filter.mpr ⟨(swap_mem xy).mpr hshort, hp⟩,
      Prod.swap_swap xy⟩

/-- The initial range established by finite certificates in the first reduction. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ¬ isFactorialPrime n →
  (p n).Prime ∧ a n = p n * q n

/-- A short factorial split exists with a prime shift on one side. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ¬ isFactorialPrime n → (firstPrime n).Nonempty

/-- The joint prime count is at least a fixed positive fraction of the
independent baseline. The two marginal counts agree by swapping the pair. -/
def H3 : Prop := ∃ C : ℕ, ∀ n : ℕ, 100 < n → ¬ isFactorialPrime n →
  (firstPrime n).card ^ 2 ≤ C * (shortPairs n).card * (bothPrime n).card

theorem main : H1 → H2 → H3 → type_of% @OeisA55487.conjecture := by
  intro initial occupancy comparison n hn hcom
  by_cases hsmall : n ≤ 100
  · exact initial n hn hsmall hcom
  have hlarge : 100 < n := by omega
  obtain ⟨C, hC⟩ := comparison
  have hfirst := Finset.card_pos.mpr (occupancy n hlarge hcom)
  have hbound := hC n hlarge hcom
  have hboth : (bothPrime n).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hzero
    have hz : (bothPrime n).card = 0 := Nat.eq_zero_of_le_zero hzero
    rw [hz, mul_zero] at hbound
    exact (not_le_of_gt (pow_pos hfirst 2)) hbound
  obtain ⟨⟨x, y⟩, hxy⟩ := hboth
  obtain ⟨hfirst, hy⟩ := Finset.mem_filter.mp hxy
  obtain ⟨hshort, hx⟩ := Finset.mem_filter.mp hfirst
  obtain ⟨hdvd, hcube⟩ := Finset.mem_filter.mp hshort
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hdvd).1
  exact of_short_pair (by omega) hcom hx hy hprod.symm hcube

end OMA.R_OeisA55487_conjecture_R2
