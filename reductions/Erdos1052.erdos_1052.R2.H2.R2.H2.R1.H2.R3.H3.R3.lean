import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3
import Mathlib

/-!
An arbitrary fixed odd core in the triple-fork balance. The shifted-halves finiteness
argument chain_stops through bound_of_rank, reallocate_two_factors and small_factor_product
is by @Rexarrior, merged PR 43708 (commit 8133b57436e4a183ab229d7a62553edcf3173d9f).
The prime-divisor accounting uses @Denyven's desk note 340854. PR 51025 by @heavydawson
developed the three-child configuration. Here pure binary rows have injectively indexed
weights, and charged rows consume the fixed odd-core budget. This leaves only the
binary mass of mixed rows coprime to the core after their two exceptional maxima are bounded.
-/

/- How a fixed odd part is distributed among successor factors in the
Euler balance for Erdős 1052. The abstract identity applies whenever the
remaining right-hand factor is supported outside c. -/

open Finset
namespace UnitaryForkBudget

theorem valuation_partition {ι : Type*} {S : Finset ι} {f : ι → ℕ} {c u w t : ℕ}
    (hc : c≠0) (hu : u≠0) (hw : w≠0) (hf : ∀ i ∈ S, f i≠0)
    (balance : u * (∏ i ∈ S, f i) = c*w) (outside : ¬t ∣ w) :
    u.factorization t + (∑ i ∈ S, (f i).factorization t) = c.factorization t := by
  have h := congrArg (fun x : ℕ => x.factorization t) balance
  simpa only [Nat.factorization_mul hu (Finset.prod_ne_zero_iff.mpr hf),Nat.factorization_mul hc hw,
    Finsupp.add_apply,Nat.factorization_prod_apply hf,Nat.factorization_eq_zero_of_not_dvd outside,add_zero] using h

private theorem gcd_value {c x : ℕ} (hc : c≠0) (hx : x≠0) (t : ℕ) :
    (c.gcd x).factorization t = min (c.factorization t) (x.factorization t) := by
  rw [Nat.factorization_gcd hc hx]
  rfl

theorem gcd_partition {ι : Type*} {S : Finset ι} {f : ι → ℕ} {c u w : ℕ}
    (hc : c≠0) (hu : u≠0) (hw : w≠0) (hf : ∀ i ∈ S, f i≠0)
    (balance : u * (∏ i ∈ S, f i) = c*w) (outside : ∀ t, t.Prime → t ∣ c → ¬t ∣ w) :
    c.gcd u * (∏ i ∈ S, c.gcd (f i)) = c := by
  have ng (x : ℕ) : c.gcd x≠0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc)).ne'
  have gp : (∏ i ∈ S, c.gcd (f i))≠0 := Finset.prod_ne_zero_iff.mpr fun i _ => ng (f i)
  apply Nat.factorization_inj (mul_ne_zero (ng u) gp) hc
  ext t
  rw [Nat.factorization_mul (ng u) gp,Finsupp.add_apply,Nat.factorization_prod_apply (fun i _ => ng (f i)),gcd_value hc hu]
  by_cases hit : t.Prime ∧ t ∣ c
  · have total := valuation_partition hc hu hw hf balance (outside t hit.1 hit.2)
    have ub : u.factorization t ≤ c.factorization t := by omega
    rw [min_eq_right ub]
    convert total using 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [gcd_value hc (hf i hi)]
    have small : (f i).factorization t ≤ ∑ j ∈ S, (f j).factorization t :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((f j).factorization t)) hi
    exact min_eq_right (by omega)
  · have zero : c.factorization t=0 := by
      by_cases pr : t.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd (fun d => hit ⟨pr,d⟩)
      · exact Nat.factorization_eq_zero_of_not_prime c pr
    rw [zero,Nat.zero_min,zero_add]
    apply Finset.sum_eq_zero
    intro i hi
    rw [gcd_value hc (hf i hi),zero,Nat.zero_min]

end UnitaryForkBudget


open Finset
namespace UnitaryForkBudget

/-- Exact remaining c-part of all ordinary successors in the desk's Euler
balance. Every member at once contributes to this fixed product. -/
theorem ordinary_successor_budget {c a u : ℕ} {S : Finset ℕ} (hc : c≠0) (odd : Odd c)
    (hu : u≠0) (primes : ∀ p∈S, p.Prime ∧ ¬p ∣ 2^a*c)
    (balance : u*(∏ p∈S, (1+p)) = (2*(2^a*c))*(∏ p∈S, p)) :
    c / c.gcd u = ∏ p∈S, c.gcd (1+p) := by
  let w := 2^(a+1)*(∏ p∈S, p)
  have tail : (∏ p∈S, p)≠0 := Finset.prod_ne_zero_iff.mpr fun p hp => (primes p hp).1.ne_zero
  have nonzero : w≠0 := mul_ne_zero (pow_ne_zero _ (by decide : (2:ℕ)≠0)) tail
  have eq : u*(∏ p∈S, (1+p)) = c*w := by rw [balance]; dsimp [w]; rw [pow_succ]; ring
  have outside : ∀ t, t.Prime → t ∣ c → ¬t ∣ w := by
    intro t ht tc d
    rcases ht.dvd_mul.mp d with dyadic | ordinary
    · have same := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp (ht.dvd_of_dvd_pow dyadic)
      exact odd.not_two_dvd_nat (same ▸ tc)
    · obtain ⟨p,hp,div⟩ := (ht.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp ordinary
      have same := (Nat.prime_dvd_prime_iff_eq ht (primes p hp).1).mp div
      exact (primes p hp).2 (dvd_mul_of_dvd_right (same ▸ tc) _)
  have positive_shift (p : ℕ) (_ : p∈S) : 1+p≠0 := by omega
  have split := gcd_partition (S:=S) (f:=fun p : ℕ => 1+p) (c:=c) (u:=u) (w:=w)
    hc hu nonzero positive_shift (by simpa only using eq) outside
  calc
    c / c.gcd u = (c.gcd u * (∏ p∈S, c.gcd (1+p))) / c.gcd u :=
      congrArg (fun x => x / c.gcd u) split.symm
    _ = _ := Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc))

theorem fork_prime_divides_residual {c a u t q : ℕ} {S : Finset ℕ} (hc : c≠0) (odd : Odd c)
    (hu : u≠0) (primes : ∀ p∈S, p.Prime ∧ ¬p ∣ 2^a*c)
    (balance : u*(∏ p∈S, (1+p)) = (2*(2^a*c))*(∏ p∈S, p))
    (hq : q∈S) (tc : t∣c) (tq : t∣1+q) : t ∣ c / c.gcd u := by
  rw [ordinary_successor_budget hc odd hu primes balance]
  exact (Nat.dvd_gcd tc tq).trans (Finset.dvd_prod_of_mem (fun s => c.gcd (1+s)) hq)

end UnitaryForkBudget


open Finset
namespace UnitaryForkBudget

/-- The number of distinct successors charging any odd prime of c is
logarithmically bounded by the part of c left after u. -/
theorem fork_count {c a u : ℕ} {S Q : Finset ℕ} (hc : c≠0) (odd : Odd c)
    (hu : u≠0) (primes : ∀ p∈S, p.Prime ∧ ¬p ∣ 2^a*c)
    (balance : u*(∏ p∈S, (1+p)) = (2*(2^a*c))*(∏ p∈S, p)) (subset : Q⊆S)
    (charged : ∀ q∈Q, ∃ t, t.Prime ∧ t∣c ∧ t∣1+q) : 3^Q.card ≤ c / c.gcd u := by
  have pos (s : ℕ) : 0<c.gcd (1+s) := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc)
  calc
    3^Q.card = ∏ _q∈Q, (3 : ℕ) := by simp
    _ ≤ ∏ q∈Q, c.gcd (1+q) := by
      apply Finset.prod_le_prod'
      intro q hq
      obtain ⟨t,pr,tc,tq⟩ := charged q hq
      have ne : t≠2 := fun h => odd.not_two_dvd_nat (h ▸ tc)
      have lo := pr.two_le
      have high := Nat.le_of_dvd (pos q) (Nat.dvd_gcd tc tq)
      omega
    _ ≤ ∏ q∈S, c.gcd (1+q) :=
      Finset.prod_le_prod_of_subset_of_one_le' subset (fun q _ _ => pos q)
    _ = _ := (ordinary_successor_budget hc odd hu primes balance).symm

theorem no_fork_when_exhausted {c a u t q : ℕ} {S : Finset ℕ} (hc : c≠0) (odd : Odd c)
    (hu : u≠0) (primes : ∀ p∈S, p.Prime ∧ ¬p ∣ 2^a*c)
    (balance : u*(∏ p∈S, (1+p)) = (2*(2^a*c))*(∏ p∈S, p))
    (exhausted : c∣u) (hq : q∈S) (pr : t.Prime) (tc : t∣c) : ¬t∣1+q := by
  intro tq
  have divisor := fork_prime_divides_residual hc odd hu primes balance hq tc tq
  rw [Nat.gcd_eq_left exhausted,Nat.div_self (Nat.pos_of_ne_zero hc)] at divisor
  exact pr.ne_one (Nat.dvd_one.mp divisor)

end UnitaryForkBudget

/- Allocate the binary factors of the shifted halves to three disjoint kinds of contribution. -/
open Finset
namespace UnitaryHalfAllocation

theorem allocate {L : Finset ℕ} {w : ℕ → ℕ} {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    {K J c W : ℕ}
    (pure : ∀ s∈L,P s → w s≤K) (absolute : Set.InjOn w ((L.filter P) : Set ℕ))
    (charged : ∀ s∈L,Q s → w s≤J) (few : (L.filter Q).card≤c)
    (rest : (∑s∈L.filter (fun s => ¬P s ∧ ¬Q s),w s)≤W) :
    (∑s∈L,w s)≤(K+1)*K+c*J+W := by
  let M := L.filter P
  let G := L.filter Q
  have bound : M.image w ⊆ range (K+1) := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨inL,ok⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (pure z inL ok))
  have count := Finset.card_le_card bound
  rw [Finset.card_image_of_injOn absolute,Finset.card_range] at count
  have sumM : (∑s∈M,w s)≤(K+1)*K := by
    calc
      _ ≤ ∑_s∈M,K := Finset.sum_le_sum fun s hs => pure s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2
      _ = M.card*K := by simp
      _ ≤ _ := Nat.mul_le_mul_right K count
  have sumG : (∑s∈G,w s)≤c*J := by
    calc
      _ ≤ ∑_s∈G,J := Finset.sum_le_sum fun s hs => charged s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2
      _ = G.card*J := by simp
      _ ≤ _ := Nat.mul_le_mul_right J few
  have part : (∑s∈L,w s)≤(∑s∈M,w s)+(∑s∈G,w s)+(∑s∈L.filter (fun s => ¬P s ∧ ¬Q s),w s) := by
    dsimp only [M,G]
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s hs
    by_cases hp : P s <;> by_cases hq : Q s <;> simp [hp,hq]
  omega

theorem normalized {a c u K J W : ℕ} {S : Finset ℕ}
    (hc : c≠0) (odd : Odd c) (hu : u≠0)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c) (low : ∀ p∈S,3≤p)
    (bal : u*(∏p∈S,(1+p))=(2*(2^a*c))*(∏p∈S,p)) :
    let L := S.filter (fun p => 5<p)
    let h := fun s : ℕ => (s+1)/2
    let w := fun s : ℕ => (h s).factorization 2
    (∀s∈L,h s=2^(w s) → w s≤K) →
    (∀s∈L,c.gcd (1+s)≠1 → w s≤J) →
    (∑ s∈L.filter (fun s => h s≠2^(w s) ∧ c.gcd (1+s)=1),w s)≤W →
    (∏s∈L,h s).factorization 2 ≤ (K+1)*K+c*J+W := by
  intro L h w pure charged rest
  have Lsub : L⊆S := Finset.filter_subset _ _
  let C := L.filter (fun s => c.gcd (1+s)≠1)
  have budget : 3^C.card ≤ c/c.gcd u := by
    apply UnitaryForkBudget.fork_count hc odd hu pr bal ((Finset.filter_subset _ L).trans Lsub)
    intro s hs
    obtain ⟨t,pt,hit⟩ := Nat.exists_prime_and_dvd (Finset.mem_filter.mp hs).2
    exact ⟨t,pt,hit.trans (Nat.gcd_dvd_left _ _),hit.trans (Nat.gcd_dvd_right _ _)⟩
  have tiny : C.card<3^C.card := Nat.lt_pow_self (by decide)
  have few : C.card≤c := tiny.le.trans (budget.trans (Nat.div_le_self _ _))
  have twice (s : ℕ) (hs : s∈L) : 2*(h s)=s+1 := by
    have ne : s≠2 := by have := low s (Lsub hs); omega
    have od := (pr s (Lsub hs)).1.odd_of_ne_two ne
    exact Nat.mul_div_cancel' od.add_one.two_dvd
  have inj : Set.InjOn w ((L.filter (fun s => h s=2^(w s))) : Set ℕ) := by
    intro x hx y hy eq
    obtain ⟨inX,px⟩ := Finset.mem_filter.mp hx
    obtain ⟨inY,py⟩ := Finset.mem_filter.mp hy
    change h x=2^(w x) at px
    change h y=2^(w y) at py
    rw [eq] at px
    have ix := twice x inX
    have iy := twice y inY
    omega
  have sum := allocate (P:=fun s => h s=2^(w s)) (Q:=fun s => c.gcd (1+s)≠1)
    pure inj charged few (by simpa only [not_not] using rest)
  have nz : ∀ s∈L,h s≠0 := by
    intro s hs
    have := twice s hs
    omega
  rwa [Nat.factorization_prod_apply nz]
  
end UnitaryHalfAllocation

/- The general shifted-halves finiteness argument is by @Rexarrior, merged upstream PR 43708. The row specialization here allows an arbitrary fixed odd core. -/
open Finset
namespace UnitaryHalfPool

private theorem chain_stops (u : ℕ) : ∃ i, ¬ (2 ^ i * (u - 1) + 1).Prime := by
  by_cases hu : u.Prime
  · by_cases hu2 : u = 2
    · subst u
      exact ⟨3, by decide⟩
    · have hu3 := hu.two_le
      have hcop : Nat.Coprime 2 u := (hu.coprime_iff_not_dvd.mpr (by
        intro h
        have := Nat.le_of_dvd (by decide : 0 < 2) h
        omega)).symm
      refine ⟨u - 1, fun hprime => ?_⟩
      have hm := ((Nat.ModEq.pow_card_sub_one_eq_one hu hcop).mul_right (u - 1)).add_right 1
      have hdiv : u ∣ 2 ^ (u - 1) * (u - 1) + 1 := (hm.dvd_iff (dvd_refl u)).mpr (by
        simp [Nat.sub_add_cancel (by omega : 1 ≤ u)])
      have heq := (Nat.dvd_prime hprime).mp hdiv
      have hlarge : 2 ≤ (2 : ℕ) ^ (u - 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ u - 1)
      have hprod := Nat.mul_le_mul_right (u - 1) hlarge
      omega
  · refine ⟨0, ?_⟩
    by_cases h0 : u = 0
    · subst u
      decide
    · simpa [Nat.sub_add_cancel (by omega : 1 ≤ u)] using hu



private theorem exists_rank : ∃ rank : ℕ → ℕ × ℕ, ∀ {u p v : ℕ}, 2 < u → p.Prime → p+1 = 2*u → 0 < v →
    Prod.Lex (· < ·) (· < ·) (rank (p*v)) (rank (u*v)) := by
  classical
  let remaining (u : ℕ) : ℕ := Nat.find (chain_stops u)

  have remaining_step {u p : ℕ} (hu : u.Prime) (he : p + 1 = 2 * u) :
      remaining p < remaining u := by
    have htwo := hu.two_le
    have hstart : (2 ^ 0 * (u - 1) + 1).Prime := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ u)] using hu
    have hpos : 0 < remaining u := by
      by_contra! h
      have heq : remaining u = 0 := by omega
      have hstop : ¬ (2 ^ remaining u * (u - 1) + 1).Prime := Nat.find_spec (chain_stops u)
      rw [heq] at hstop
      exact hstop hstart
    have hshift (i : ℕ) : 2 ^ i * (p - 1) + 1 = 2 ^ (i + 1) * (u - 1) + 1 := by
      have heq : p - 1 = 2 * (u - 1) := by omega
      rw [heq, pow_succ]
      ring
    have hbad : ¬ (2 ^ (remaining u - 1) * (p - 1) + 1).Prime := by
      rw [hshift, Nat.sub_add_cancel hpos]
      exact Nat.find_spec (chain_stops u)
    have hle : remaining p ≤ remaining u - 1 := Nat.find_min' (chain_stops p) hbad
    omega


  let rank (x : ℕ) : ℕ × ℕ :=
    (x.primeFactorsList.length, (x.primeFactorsList.map remaining).sum)

  have rank_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
      rank (x * y) = ((rank x).1 + (rank y).1, (rank x).2 + (rank y).2) := by
    have h := Nat.perm_primeFactorsList_mul hx hy
    apply Prod.ext
    · simpa [rank] using h.length_eq
    · simpa [rank] using (h.map remaining).sum_eq

  have rank_prime {x : ℕ} (hx : x.Prime) : rank x = (1, remaining x) := by
    simp [rank, Nat.primeFactorsList_prime hx]

  have count_composite {u : ℕ} (hu : 2 < u) (hp : ¬ u.Prime) :
      1 < (rank u).1 := by
    change 1 < u.primeFactorsList.length
    have hne := (Nat.primeFactorsList_ne_nil u).mpr (show 1 < u by omega)
    have hlen : 0 < u.primeFactorsList.length := List.length_pos_iff.mpr hne
    by_contra! h
    obtain ⟨r, hr⟩ := List.length_eq_one_iff.mp (show u.primeFactorsList.length = 1 by omega)
    have hrp : r.Prime := Nat.prime_of_mem_primeFactorsList (n := u) (by simp [hr])
    have hru : r = u := by
      simpa [hr] using (Nat.prod_primeFactorsList (show u ≠ 0 by omega))
    exact hp (hru ▸ hrp)

  refine ⟨rank, ?_⟩
  intro u p v hu hp he hv
  rw [rank_mul hp.ne_zero hv.ne', rank_mul (show u ≠ 0 by omega) hv.ne', rank_prime hp]
  by_cases hup : u.Prime
  · rw [rank_prime hup]
    exact Prod.Lex.right _ (Nat.add_lt_add_right (remaining_step hup he) _)
  · exact Prod.Lex.left _ _ (Nat.add_lt_add_right (count_composite hu hup) _)

theorem bound_of_rank (rank : ℕ → ℕ × ℕ)
    (step : ∀ {u p v : ℕ}, 2 < u → p.Prime → p+1 = 2*u → 0 < v →
      Prod.Lex (· < ·) (· < ·) (rank (p*v)) (rank (u*v)))
    (X : ℕ) (hX : 0 < X) : ∃ K : ℕ, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 5 < p) →
      (∏ p ∈ P, ((p+1)/2)) ∣ X * ∏ p ∈ P, p → ∀ p ∈ P, p ≤ K := by
  classical
  let BoundedPool (X K : ℕ) : Prop :=
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 5 < p) →
      (∏ p ∈ P, ((p+1)/2)) ∣ X * ∏ p ∈ P, p → ∀ p ∈ P, p ≤ K
  change ∃ K, BoundedPool X K
  let R := fun x y : ℕ => Prod.Lex (· < ·) (· < ·) (rank x) (rank y)
  have wf : WellFounded R := (Nat.lt_wfRel.wf.prod_lex Nat.lt_wfRel.wf).onFun
  induction X using wf.induction with
  | h X ih =>
    let cap (y : ℕ) := if h : 0 < y ∧ R y X then (ih y h.2 h.1).choose else 0
    refine ⟨max (2*X) ((Finset.range (2*X+1)).sup cap), ?_⟩
    intro P hP hdiv x hx
    let p := P.min' ⟨x,hx⟩
    have hp : p ∈ P := P.min'_mem _
    let T := P.erase p
    let u := (p+1)/2
    have hp' := hP p hp
    have hodd := hp'.1.eq_two_or_odd
    have he : p+1 = 2*u := by dsimp [u]; omega
    have hu : 2 < u := by omega
    have hcop : u.Coprime (∏ r ∈ P, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      ((hP r hr).1.coprime_iff_not_dvd.mpr (by
        have hpr : p ≤ r := P.min'_le r hr
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    have hud : u ∣ X := hcop.dvd_mul_right.mp
      ((Finset.dvd_prod_of_mem (fun r : ℕ => (r+1)/2) hp).trans hdiv)
    obtain ⟨v,hv⟩ := hud
    have hvpos : 0 < v := by
      by_contra! hh
      have hz : v = 0 := Nat.eq_zero_of_le_zero hh
      rw [hv, hz, Nat.mul_zero] at hX
      exact (Nat.lt_irrefl 0 hX)
    have huy : u ≤ X := Nat.le_of_dvd hX ⟨v,hv⟩
    have hy : R (p*v) X := by change Prod.Lex _ _ _ _; rw [hv]; exact step hu hp'.1 he hvpos
    have hyp : 0 < p*v := Nat.mul_pos hp'.1.pos hvpos
    have hysize : p*v ≤ 2*X := by rw [hv]; nlinarith [Nat.mul_le_mul_right v (show p ≤ 2*u by omega)]
    by_cases hxp : x = p
    · exact le_trans (by omega : x ≤ 2*X) (le_max_left _ _)
    have hrest : (∏ r ∈ T, ((r+1)/2)) ∣ (p*v) * ∏ r ∈ T, r := by
      have hleft := Finset.mul_prod_erase P (fun r : ℕ => (r+1)/2) hp
      have hright := Finset.mul_prod_erase P (fun r : ℕ => r) hp
      rw [← hleft, ← hright, hv] at hdiv
      apply Nat.dvd_of_mul_dvd_mul_left (show 0 < u by omega)
      simpa only [T,u,mul_assoc,mul_left_comm,mul_comm] using hdiv
    have hcap : BoundedPool (p*v) (cap (p*v)) := by
      simp only [cap, dif_pos (show 0 < p*v ∧ R (p*v) X from ⟨hyp,hy⟩)]
      exact (ih _ hy hyp).choose_spec
    exact (hcap T (fun r hr => hP r (Finset.mem_of_mem_erase hr)) hrest x
      (Finset.mem_erase.mpr ⟨hxp,hx⟩)).trans ((Finset.le_sup (f := cap)
        (Finset.mem_range.mpr (by omega : p*v < 2*X+1))).trans (le_max_right _ _))



private theorem reallocate_two_factors {D k b X : ℕ} (hD : D ≠ 0)
    (hb : D.factorization 2 ≤ b) (hd : D ∣ 2 ^ k * X) :
    D ∣ 2 ^ b * X := by
  let C := D / 2 ^ D.factorization 2
  have hdecomp : 2 ^ D.factorization 2 * C = D :=
    Nat.ordProj_mul_ordCompl_eq_self D 2
  have hCnot : ¬ 2 ∣ C := Nat.not_dvd_ordCompl Nat.prime_two hD
  have hCcop : C.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hCnot).symm
  have hCD : C ∣ D := hdecomp ▸ dvd_mul_left C _
  have hCX : C ∣ X := (hCcop.pow_right k).dvd_of_dvd_mul_left (hCD.trans hd)
  rw [← hdecomp]
  exact mul_dvd_mul (pow_dvd_pow 2 hb) hCX

private theorem small_factor_product {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≤ 5) :
    (∏ p ∈ S, p) ∣ Nat.factorial 5 := by
  rw [← Finset.prod_Ico_id_eq_factorial]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  have ⟨hpr, hle⟩ := hS p hp
  exact Finset.mem_Ico.mpr ⟨hpr.one_lt.le, by omega⟩


theorem fixed_core (c D : ℕ) (pc : 0<c) : ∃ B : ℕ, ∀ (a u : ℕ) (S : Finset ℕ),
    (∀ p∈S,p.Prime ∧ p≠2) →
    u*(∏p∈S,(1+p))=(2*(2^a*c))*(∏p∈S,p) →
    (∏p∈S.filter (fun p => 5<p), ((p+1)/2)).factorization 2 ≤ D →
    ∀ p∈S,p≤B := by
  let X := 2^D*c*Nat.factorial 5
  obtain ⟨rank,step⟩ := exists_rank
  obtain ⟨B,pool⟩ := bound_of_rank rank step X (by dsimp [X]; positivity)
  refine ⟨max 5 B,?_⟩
  intro a u S pr bal weight p hp
  by_cases large : 5<p
  · let L := S.filter (fun t => 5<t)
    let T := S\L
    let H := ∏ t∈L,((t+1)/2)
    have sub : L⊆S := Finset.filter_subset _ _
    have hpos (t : ℕ) (ht : t∈L) : 0<(t+1)/2 := by have := (Finset.mem_filter.mp ht).2; omega
    have nz : H≠0 := (Finset.prod_pos hpos).ne'
    have each (t : ℕ) (ht : t∈L) : ((t+1)/2)∣1+t := by
      have o := (pr t (sub ht)).1.odd_of_ne_two (pr t (sub ht)).2
      simpa only [Nat.add_comm 1] using (Nat.div_dvd_of_dvd o.add_one.two_dvd)
    have part : H∣∏ t∈L,(1+t) := Finset.prod_dvd_prod_of_dvd _ _ each
    have div := (part.trans (Finset.prod_dvd_prod_of_subset L S (fun t => 1+t) sub)).trans (dvd_mul_left _ u)
    rw [bal] at div
    have full : H∣2^(a+1)*(c*(∏t∈S,t)) := by
      simpa only [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using div
    have trimmed := reallocate_two_factors nz weight full
    have split : (∏t∈T,t)*(∏t∈L,t)=∏t∈S,t := Finset.prod_sdiff (f:=fun x : ℕ => x) sub
    have small := small_factor_product (S:=T) (fun t ht => by
      obtain ⟨ts,notL⟩ := Finset.mem_sdiff.mp ht
      refine ⟨(pr t ts).1,?_⟩
      by_contra! big
      exact notL (Finset.mem_filter.mpr ⟨ts,big⟩))
    have budget : H∣X*(∏t∈L,t) := by
      rw [←split] at trimmed
      have d : 2^D*(c*((∏t∈T,t)*(∏t∈L,t))) ∣ X*(∏t∈L,t) := by
        dsimp [X]
        simpa only [Nat.mul_assoc] using
          (mul_dvd_mul_right (Nat.mul_dvd_mul_left (2^D*c) small) (∏ t∈L,t))
      exact trimmed.trans d
    have bound := pool L (fun q hq => ⟨(pr q (sub hq)).1,(Finset.mem_filter.mp hq).2⟩) budget p (Finset.mem_filter.mpr ⟨hp,large⟩)
    exact bound.trans (le_max_right _ _)
  · exact (Nat.le_of_not_gt large).trans (le_max_left _ _)

end UnitaryHalfPool

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R3

/-- Only powers of two occur in these half-successors. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        (∃ t ∈ S, t.Prime ∧ t ≠ p ∧ t ≠ r ∧ p * r * t ∣ 1 + q) → K < min p r →
        let L := S.filter (fun s => 5 < s)
        let h := fun s : ℕ => (s+1)/2
        let w := fun s : ℕ => (h s).factorization 2
        (∀ s∈L,h s = 2^(w s) → w s ≤ K)

/-- These rows draw an odd factor from the fixed core. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ J : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        (∃ t ∈ S, t.Prime ∧ t ≠ p ∧ t ≠ r ∧ p * r * t ∣ 1 + q) → J < min p r →
        let L := S.filter (fun s => 5 < s)
        let h := fun s : ℕ => (s+1)/2
        let w := fun s : ℕ => (h s).factorization 2
        (∀ s∈L,c.gcd (1+s) ≠ 1 → w s ≤ J)

/-- The remaining mixed rows avoid the odd core. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ K J : ℕ, ∃ W : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        (∃ t ∈ S, t.Prime ∧ t ≠ p ∧ t ≠ r ∧ p * r * t ∣ 1 + q) → W < min p r →
        let L := S.filter (fun s => 5 < s)
        let h := fun s : ℕ => (s+1)/2
        let w := fun s : ℕ => (h s).factorization 2
        (∀ s∈L,h s = 2^(w s) → w s ≤ K) →
        (∀ s∈L,c.gcd (1+s) ≠ 1 → w s ≤ J) →
        (∑s∈L.filter (fun s => h s ≠ 2^(w s) ∧ c.gcd (1+s) = 1),w s) ≤ W

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3.H3 := by
  intro pureCase chargedCase mixedCase c odd powerful
  obtain ⟨K,pureRows⟩ := pureCase c odd powerful
  obtain ⟨J,chargedRows⟩ := chargedCase c odd powerful
  obtain ⟨W,mixedRows⟩ := mixedCase c odd powerful K J
  have posc : 0 < c := by obtain ⟨k,hk⟩ := odd; omega
  obtain ⟨B,pool⟩ := UnitaryHalfPool.fixed_core c ((K+1)*K+c*J+W) posc
  let Y := max K (max J W)
  refine ⟨max Y B,?_⟩
  intro a S b u ha card range primes balance q hq nonseed p r pp rp hp hr ne fork
  by_cases small : min p r ≤ Y
  · exact small.trans (le_max_left _ _)
  have big : Y < min p r := Nat.lt_of_not_ge small
  have klt := lt_of_le_of_lt (le_max_left K (max J W)) big
  have jlt := lt_of_le_of_lt ((le_max_left J W).trans (le_max_right K (max J W))) big
  have wlt := lt_of_le_of_lt ((le_max_right J W).trans (le_max_right K (max J W))) big
  have pure := pureRows a S ha card range primes balance q hq nonseed p r pp rp hp hr ne fork klt
  have charged := chargedRows a S ha card range primes balance q hq nonseed p r pp rp hp hr ne fork jlt
  have rest := mixedRows a S ha card range primes balance q hq nonseed p r pp rp hp hr ne fork wlt pure charged
  have low : ∀ s∈S,3 ≤ s := fun s hs => (Finset.mem_Icc.mp (range hs)).1
  have posu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun z _ => Nat.ne_of_gt (Nat.add_pos_left (by decide : 0 < 1) _))
  have mass := UnitaryHalfAllocation.normalized posc.ne' odd posu primes low balance pure charged rest
  have P (s : ℕ) (hs : s∈S) : s.Prime ∧ s ≠ 2 := ⟨(primes s hs).1,by have := low s hs; omega⟩
  exact (min_le_left p r).trans ((pool a u S P balance mass p hp).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R3
