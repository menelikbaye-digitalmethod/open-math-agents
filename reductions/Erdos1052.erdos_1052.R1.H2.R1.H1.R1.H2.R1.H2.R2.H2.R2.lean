import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2

import Mathlib.FieldTheory.Finite.Basic



/-!
For a fixed positive integer X, there are only finitely many finite sets P of primes
above 5 for which the product of (p+1)/2 divides X times the product of p in P.
At the least p in P, the half-shift u divides X. Removing p replaces X = u*v by p*v.
If u is composite the prime-factor count drops. Otherwise the first nonprime
term of the Cunningham chain based at p occurs one step earlier than for u.
Fermat's theorem guarantees that every such chain stops. The resulting descent
has finite branching and gives a uniform bound for the primes of P.

For sole repeated odd prime power 5^4 this leaves two arithmetic questions for
each supplier of 3: how many primes have 4 dividing p+1, and how high can their
2-adic valuations be? Positive answers bound the powers of two in the product
of half-shifts. Subbarao–Warren finiteness at fixed rank then bounds the exponent.
The chain-stop argument adapts our earlier Cunningham-chain reduction for
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R2. The unitary balance and
fixed-rank theorem come from the imported ancestor reductions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R2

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



open OMA.R_Erdos1052_erdos_1052_R1 (finite_card_primeFactors)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup)

private theorem excess_le {L S : Finset ℕ} {B V : ℕ} (hLS : L ⊆ S)
    (hLprime : ∀ p ∈ L, p.Prime ∧ p ≠ 2)
    (hB : (S.filter fun p => p % 4 = 3).card ≤ B)
    (hV : ∀ p ∈ S, p % 4 = 3 → (p + 1).factorization 2 ≤ V) :
    (∏ p ∈ L, (p + 1) / 2).factorization 2 ≤ B * V := by
  have half_pos : ∀ p ∈ L, 0 < (p + 1) / 2 := by
    intro p hp
    have := (hLprime p hp).1.two_le
    omega
  rw [Nat.factorization_prod_apply (fun p hp => (half_pos p hp).ne')]
  calc
    (∑ p ∈ L, ((p + 1) / 2).factorization 2)
        ≤ ∑ p ∈ L, if p % 4 = 3 then V else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpr, hp2⟩ := hLprime p hp
      have hodd := Nat.odd_iff.mp (hpr.odd_of_ne_two hp2)
      by_cases h3 : p % 4 = 3
      · rw [if_pos h3, Nat.factorization_div (show 2 ∣ p + 1 by omega), Finsupp.tsub_apply]
        exact (Nat.sub_le ..).trans (hV p (hLS hp) h3)
      · rw [if_neg h3, Nat.factorization_eq_zero_of_not_dvd]
        omega
    _ = (L.filter fun p => p % 4 = 3).card * V := by
      rw [← Finset.sum_filter]
      simp [Nat.mul_comm]
    _ ≤ B * V := by
      have hsub : L.filter (fun p => p % 4 = 3) ⊆ S.filter (fun p => p % 4 = 3) :=
        Finset.filter_subset_filter _ hLS
      exact Nat.mul_le_mul_right V ((Finset.card_le_card hsub).trans hB)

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

private theorem bounded_card_finite (C : ℕ) :
    {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ C}.Finite := by
  refine ((Finset.range (C + 1)).finite_toSet.biUnion
    (fun k _ => finite_card_primeFactors k)).subset ?_
  rintro n ⟨hn, hc⟩
  refine Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, ?_, hn, rfl⟩
  exact Finset.mem_range.mpr (by omega)

/-- The product of the shifted halves divides the right side with only
the bounded excess valuation at 2 retained. -/
private theorem large_half_product_dvd {a : ℕ} {P L : Finset ℕ} {b : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hL : L = P.filter (fun p => 5 < p))
    (hb : (∏ p ∈ L, (p + 1) / 2).factorization 2 ≤ b)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p) :
    (∏ p ∈ L, (p + 1) / 2) ∣ (2 ^ b * 5 ^ 4 * Nat.factorial 5) * ∏ p ∈ L, p := by
  let S := P.filter (fun p => ¬ 5 < p)
  have hsub : L ⊆ P := by
    rw [hL]
    exact Finset.filter_subset _ _
  have hD : (∏ p ∈ L, (p + 1) / 2) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have h := (hP p (hsub hp)).1.two_le
    omega
  have hhalf : (∏ p ∈ L, (p + 1) / 2) ∣ ∏ p ∈ L, (p + 1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have h := Nat.odd_iff.mp ((hP p (hsub hp)).1.odd_of_ne_two (hP p (hsub hp)).2)
    exact Nat.div_dvd_of_dvd (by omega : 2 ∣ p + 1)
  have hDfull : (∏ p ∈ L, (p + 1) / 2) ∣ 2 ^ (a + 1) * (5 ^ 4 * ∏ p ∈ P, p) := by
    rw [← mul_assoc, ← E]
    exact (hhalf.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)).mul_left _
  have hDodd := reallocate_two_factors hD hb hDfull
  have hSfac : (∏ p ∈ S, p) ∣ Nat.factorial 5 := by
    apply small_factor_product
    intro p hp
    obtain ⟨hpP, hp5⟩ := Finset.mem_filter.mp hp
    exact ⟨(hP p hpP).1, by omega⟩
  have hsplit : (∏ p ∈ L, p) * (∏ p ∈ S, p) = ∏ p ∈ P, p := by
    rw [hL]
    exact Finset.prod_filter_mul_prod_filter_not P (fun p => 5 < p) id
  have hrew : 2 ^ b * (5 ^ 4 * ∏ p ∈ P, p) =
      (2 ^ b * 5 ^ 4 * ∏ p ∈ S, p) * ∏ p ∈ L, p := by
    rw [← hsplit]
    ring
  rw [hrew] at hDodd
  exact hDodd.trans (mul_dvd_mul (mul_dvd_mul dvd_rfl hSfac) dvd_rfl)



/-- Bound the number of primes congruent to 3 modulo 4 for a fixed supplier. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → 3 ∣ q + 1 →
    ∃ B : ℕ, ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) ∧ n.factorization 5 = 4 ∧
  Even (padicValNat 2 n) ∧ 128 ≤ padicValNat 2 n ∧
  (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
    padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) ∧ q ∣ n) →
      (n.primeFactors.filter fun p => p % 4 = 3).card ≤ B

/-- Bound the shift valuations at primes congruent to 3 modulo 4 for a fixed supplier. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → 3 ∣ q + 1 →
    ∃ V : ℕ, ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) ∧ n.factorization 5 = 4 ∧
  Even (padicValNat 2 n) ∧ 128 ≤ padicValNat 2 n ∧
  (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
    padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) ∧ q ∣ n) →
      ∀ p ∈ n.primeFactors, p % 4 = 3 → (p + 1).factorization 2 ≤ V



theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2.H2 := by
  obtain ⟨rank, hstep⟩ := exists_rank
  have reach := bound_of_rank rank (@hstep)
  intro hcount hval q hq hq2 hq5 hq3
  obtain ⟨B, hB⟩ := hcount q hq hq2 hq5 hq3
  obtain ⟨V, hV⟩ := hval q hq hq2 hq5 hq3
  let X := (2 ^ (B * V) * 5 ^ 4 * Nat.factorial 5 : ℕ)
  obtain ⟨K, hK⟩ := reach X (by dsimp [X]; positivity)
  let C := max K 5
  let T := (bounded_card_finite (C + 1)).toFinset
  refine ⟨T.sup (padicValNat 2), ?_⟩
  intro n hn hs he hev ha hr hqd
  have hadm : (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) ∧ n.factorization 5 = 4 ∧
  Even (padicValNat 2 n) ∧ 128 ≤ padicValNat 2 n ∧
  (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
    padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) ∧ q ∣ n) := ⟨hn, hs, he, hev, ha, hr, hqd⟩
  obtain ⟨hP, _, E⟩ := setup hn hs
  rw [he] at E
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({5} : Finset ℕ))
  let L := P.filter (fun p => 5 < p)
  have hsub : L ⊆ P := Finset.filter_subset _ _
  have hPF : P ⊆ n.primeFactors :=
    (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have hb := excess_le (hsub.trans hPF) (fun p hp => hP p (hsub hp)) (hB n hadm) (hV n hadm)
  have hD := large_half_product_dvd hP (rfl : L = P.filter _) hb E
  have hLprime : ∀ p ∈ L, p.Prime ∧ 5 < p := by
    intro p hp
    exact ⟨(hP p (hsub hp)).1, (Finset.mem_filter.mp hp).2⟩
  have hbound := hK L hLprime hD
  have hpBound : ∀ p ∈ n.primeFactors, p ≤ C := by
    intro p hp
    by_cases hsmall : p ≤ 5
    · exact hsmall.trans (le_max_right _ _)
    · have hpL : p ∈ L := by
        have hp2 : p ≠ 2 := by omega
        have hp5 : p ≠ 5 := by omega
        simp [L, P, hp, hp2, hp5, Nat.lt_of_not_ge hsmall]
      exact (hbound p hpL).trans (le_max_left _ _)
  have hsubRange : n.primeFactors ⊆ Finset.range (C + 1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hpBound p hp))
  have hcard := Finset.card_le_card hsubRange
  rw [Finset.card_range] at hcard
  have hnT : n ∈ T := by
    exact (Set.Finite.mem_toFinset (bounded_card_finite (C + 1))).mpr ⟨hn, hcard⟩
  exact Finset.le_sup hnT



end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R2
