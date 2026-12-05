import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
For the exponent-seven branch of Erdős 1052, the simple primes 23, 137 and 547
cancel against the kernel. The new balance has ratio 256/243, with five units
of three-adic valuation available for all residual shifted primes.

A weighted form of the path estimate from the parent Graham reductions bounds
the product over residual primes at least 600. Each of the at most five
non-Mersenne roots contributes at most 601/599. The only small Mersenne
roots still available are 7, 31 and 127. A finite closure test handles the
prefix, pricing each factor of three in p+1 and checking exact rational bounds.
The earlier desk note 188300 suggested that 5 and 7
are necessary. The prefix argument proves this and two further restrictions.

When the seed supplies 5, the prime 11 is forced and the normalized equation
has odd coefficient 2079. Otherwise two different simple primes must supply
5 and 7. Removing both suppliers leaves odd coefficient 81 times their product.
These two restricted arithmetic balance problems are the open hypotheses.

The weighted path induction is adapted from the merged path_bound in R1.H2.R1.H1.R1.
The stripped valuation calculation follows the exponent-eleven three_budget.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

-- Weighted form of the path bound in the merged Graham reduction.
theorem weighted_paths (g : ℕ → ℕ) (w β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < w p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, w p ≤ β p) →
    (∀ p ∈ P, g p ∈ P → w (g p) * β p ≤ β (g p)) →
    ∏ p ∈ P, w p ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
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
      exact lt_of_lt_of_le (hpos p hp) (hβ p hp)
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
    have hq0 : (0 : ℚ) ≤ w q := (hpos q hqP).le
    have key : w q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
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
    calc ∏ p ∈ P, w p
        = w q * ∏ p ∈ P.erase q, w p :=
          (Finset.mul_prod_erase P (fun p : ℕ => w p) hqP).symm
      _ ≤ w q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem large_prime_product {a : ℕ} {T : Finset ℕ}
    (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2) (h3 : 3 ∉ T)
    (budget : ∑ p ∈ T, (p+1).factorization 3 ≤ 5)
    (E : (2^a+1)*256*∏ p ∈ T,(p+1) = 2^(a+1)*243*∏ p ∈ T,p) :
    ∏ p ∈ T.filter (fun p => 600 ≤ p), (1+1/(p:ℚ)) ≤
      (601/599)^8 * (2048/2047) := by
  classical
  let C : ℚ := 601/599
  let w (p : ℕ) : ℚ := if 600 ≤ p then 1+1/(p:ℚ) else 1
  let β (p : ℕ) : ℚ := if p = 3 then 1 else if 600 ≤ p then ((p:ℚ)+1)/(p-1:ℚ) else C
  have hC : 1 ≤ C := by norm_num [C]
  have cap (p : ℕ) : β p ≤ C := by
    unfold β
    split_ifs with h h
    · exact hC
    · convert B_anti (a := 600) (by decide) h using 1 <;> norm_num [C]
    · rfl
  have geone (p : ℕ) : 1 ≤ β p := by
    unfold β
    split_ifs with h h
    · rfl
    · have hp : (600 : ℚ) ≤ p := by exact_mod_cast h
      rw [le_div_iff₀ (by linarith)]; linarith
    · exact hC
  have hK : ∀ r : ℕ, r.Prime → r ∣ 243 → r ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (e := 5) (by decide : Nat.Prime 3)
  obtain ⟨S1, _, S2, _⟩ := facts hT hK E
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset ℕ)
  have child (p : ℕ) (hp : p ∈ T) (hn : g p ≠ 1) : g p ∈ T :=
    S1 _ ((hg p).2.2.1 hn).1 ((hg p).2.2.1 hn).2.1 ((hg p).2.2.1 hn).2.2 p hp (hg p).1
  have hg1 {p : ℕ} (h : g p ∈ T) : g p ≠ 1 := (hT _ h).1.ne_one
  have hgrowth (p : ℕ) (hp : p ∈ T) (hc : g p ∈ T) : 2*g p ≤ p+1 :=
    two_mul_le (hT _ hc).1 (hT _ hc).2 (hT _ hp).1 (hT _ hp).2 (hg p).1
  have hpath := weighted_paths g w β T.card T rfl (fun p _ => by dsimp [w]; split <;> positivity)
    (fun p hp hc => by have := hgrowth p hp hc; have := (hT _ hc).1.two_le; omega)
    (fun p hp p' hp' hc ee => S2 _ (hT _ hc).1 (hT _ hc).2 ((hg p).2.2.1 (hg1 hc)).2.2
      p hp p' hp' (hg p).1 (ee ▸ (hg p').1))
    (fun p hp => by
      have hn : p ≠ 3 := fun e => h3 (e ▸ hp)
      dsimp [w,β]; rw [if_neg hn]; split_ifs with h
      · exact one_add_le_B (hT p hp).1.two_le
      · exact hC)
    (fun p hp hc => by
      have hn : g p ≠ 3 := fun e => h3 (e ▸ hc)
      have hn' : p ≠ 3 := fun e => h3 (e ▸ hp)
      by_cases h : 600 ≤ g p
      · have hh := hgrowth p hp hc
        have hp' : 600 ≤ p := by omega
        simpa [w,β,hn,hn',h,hp'] using B_step (hT _ hc).1.two_le hh
      · simpa only [w,β,if_neg hn,if_neg h,one_mul] using cap p)
  let L := T.filter (fun q => g q ∉ T)
  let M (q : ℕ) := ∃ k : ℕ, q+1 = 2^k
  have subsetL : L ⊆ T := Finset.filter_subset _ _
  have hm : ∏ q ∈ L.filter M, β q ≤ (1*C*C*C)*(2048/2047) := by
    apply mersenne_bound β _ (fun q hq => (hT q (subsetL (mem_filter.mp hq).1)).1)
      (fun q hq => (mem_filter.mp hq).2)
    · intro q hq
      have hp := subsetL (mem_filter.mp hq).1
      refine ⟨lt_of_lt_of_le zero_lt_one (geone q), ?_⟩
      have hn : q ≠ 3 := fun e => h3 (e ▸ hp)
      dsimp [β]; rw [if_neg hn]; split_ifs with h
      · rfl
      · convert B_anti (hT _ hp).1.two_le (by omega : q ≤ 600) using 1 <;> norm_num [C]
    · exact ⟨by decide, hC, hC, hC⟩
  have hnon (q : ℕ) (hq : q ∈ L.filter (fun q => ¬ M q)) : 1 ≤ (q+1).factorization 3 := by
    obtain ⟨hqL,hnm⟩ := mem_filter.mp hq
    obtain ⟨hp,hgout⟩ := mem_filter.mp hqL
    have hgq : g q = 1 := by by_contra hn; exact hgout (child q hp hn)
    obtain ⟨k,j,_,hj,he⟩ := zleaf_form Nat.prime_three (by decide) (hT _ hp).1 (hT _ hp).2
      ((hg q).2.1 hgq) hnm
    apply Nat.prime_three.factorization_pos_of_dvd (by omega)
    rw [he]
    exact (dvd_pow_self 3 (by omega : j ≠ 0)).trans (dvd_mul_left _ _)
  have hc5 : (L.filter (fun q => ¬ M q)).card ≤ 5 := calc
    _ = ∑ _q ∈ L.filter (fun q => ¬ M q), 1 := by simp
    _ ≤ ∑ q ∈ L.filter (fun q => ¬ M q), (q+1).factorization 3 := sum_le_sum hnon
    _ ≤ ∑ q ∈ T, (q+1).factorization 3 := sum_le_sum_of_subset (fun q hq => subsetL (mem_filter.mp hq).1)
    _ ≤ 5 := budget
  have hz : ∏ q ∈ L.filter (fun q => ¬ M q), β q ≤ C^5 := calc
    _ ≤ ∏ _q ∈ L.filter (fun q => ¬ M q), C :=
      prod_le_prod (fun q _ => zero_le_one.trans (geone q)) (fun q _ => cap q)
    _ = C^((L.filter (fun q => ¬ M q)).card) := by simp
    _ ≤ C^5 := pow_le_pow_right₀ hC hc5
  have upper : ∏ q ∈ L, β q ≤ (1*C*C*C)*(2048/2047)*C^5 := by
    rw [← prod_filter_mul_prod_filter_not L M β]
    exact mul_le_mul hm hz (prod_nonneg (fun q _ => zero_le_one.trans (geone q))) (by positivity)
  have factor : ∏ p ∈ T.filter (fun p => 600 ≤ p), (1+1/(p:ℚ)) = ∏ p ∈ T, w p := by
    rw [Finset.prod_filter]
  calc
    _ = _ := factor
    _ ≤ _ := hpath.trans upper
    _ = _ := by norm_num [C]

theorem stripped_seven {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^7)*∏ p ∈ P,(p+1) = 2^(a+1)*3^7*∏ p ∈ P,p) :
    let T := P \ {23,137,547}
    (2^a+1)*256*∏ p ∈ T,(p+1) = 2^(a+1)*243*∏ p ∈ T,p := by
  have hK : ∀ r : ℕ, r.Prime → r ∣ 3^7 → r ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨s,_,_,_,_,_,seed,_⟩ := facts hP hK E
  have h547 := seed 547 (by norm_num) (by decide) (by decide) (by decide)
  have h137 := s 137 (by norm_num) (by decide) (by decide) 547 h547 (by decide)
  have h23 := s 23 (by norm_num) (by decide) (by decide) 137 h137 (by decide)
  have hsub : ({23,137,547} : Finset ℕ) ⊆ P := by simp [insert_subset_iff,h23,h137,h547]
  rw [← prod_sdiff (f := fun p : ℕ => p+1) hsub, ← prod_sdiff (f := fun p : ℕ => p) hsub] at E
  have hn : (∏ p ∈ ({23,137,547} : Finset ℕ),(p+1)) = 1814976 := by decide
  have hd : (∏ p ∈ ({23,137,547} : Finset ℕ),p) = 1723597 := by decide
  rw [hn,hd] at E
  dsimp only
  nlinarith only [E]

theorem strip_five_seven {a : ℕ} {T : Finset ℕ} (h5 : 5 ∈ T) (h7 : 7 ∈ T)
    (E : (2^a+1)*256*∏ p ∈ T,(p+1) = 2^(a+1)*243*∏ p ∈ T,p) :
    let Q := T \ {5,7}
    (2^a+1)*4096*∏ p ∈ Q,(p+1) = 2^(a+1)*2835*∏ p ∈ Q,p := by
  have hsub : ({5,7} : Finset ℕ) ⊆ T := by simp [insert_subset_iff,h5,h7]
  rw [← prod_sdiff (f := fun p : ℕ => p+1) hsub, ← prod_sdiff (f := fun p : ℕ => p) hsub] at E
  have hn : (∏ p ∈ ({5,7} : Finset ℕ),(p+1)) = 48 := by decide
  have hd : (∏ p ∈ ({5,7} : Finset ℕ),p) = 35 := by decide
  rw [hn,hd] at E
  dsimp only
  nlinarith only [E]

theorem stripped_budget {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (E : (2^a+1)*256*∏ p ∈ Q,(p+1) = 2^(a+1)*243*∏ p ∈ Q,p) :
    ∑ q ∈ Q,(q+1).factorization 3 ≤ 5 := by
  have dn : (∏ p ∈ Q, (p+1)) ∣ 2^(a+1)*243*∏ p ∈ Q,p := E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ Q, p+1 ≠ 0 := fun p _ => by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq
      (show Nat.Prime 3 by decide) (hQ q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 243 3 = 5 := by change (3^5).factorization 3 = 5; rw [Nat.factorization_pow_self (by decide : Nat.Prime 3)]
  rw [Nat.factorization_prod_apply hd,Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ Q, q.factorization 3 = 0 := sum_eq_zero hq0
  simpa [hz] using v


theorem seven_not_seed (a : ℕ) : ¬ 7 ∣ 2^a+1 := by
  have rem : a = 3*(a/3)+a%3 := by omega
  have hpow : (2^a+1)%7 = (2^(a%3)+1)%7 := by
    conv_lhs => rw [rem, pow_add, pow_mul]
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod (2^3), show (2^3)%7 = 1 by decide, one_pow]
    omega
  intro hd
  have h := Nat.mod_eq_zero_of_dvd hd
  rw [hpow] at h
  have hb := Nat.mod_lt a (by decide : 0 < 3)
  generalize a%3 = k at hb h
  interval_cases k <;> norm_num at h

theorem small_prime_product {S W : Finset ℕ} {u : ℚ} (hs : S ⊆ W) (hu : 1 ≤ u)
    (budget : ∑ p ∈ S, (p+1).factorization 3 ≤ 5) :
    ∏ p ∈ S, (1+1/(p:ℚ)) ≤ u^5 *
      ∏ p ∈ W, max 1 ((1+1/(p:ℚ)) / u^((p+1).factorization 3)) := by
  let v (p : ℕ) := (p+1).factorization 3
  let c (p : ℕ) : ℚ := max 1 ((1+1/(p:ℚ)) / u^v p)
  have hc (p : ℕ) : 1 ≤ c p := le_max_left _ _
  have up : 0 < u := zero_lt_one.trans_le hu
  have hprod : (∏ p ∈ S, (1+1/(p:ℚ))) ≤ ∏ p ∈ S, (u ^ v p * c p) := by
    refine prod_le_prod (fun p _ => by positivity) fun p _ => ?_
    have := (div_le_iff₀ (pow_pos up _)).mp (le_max_right 1 ((1+1/(p:ℚ))/u ^ v p))
    simpa [c,mul_comm] using this
  rw [prod_mul_distrib, prod_pow_eq_pow_sum] at hprod
  refine hprod.trans (mul_le_mul (pow_le_pow_right₀ hu budget) ?_ ?_ (by positivity))
  · exact prod_le_prod_of_subset_of_one_le hs (fun p _ => zero_le_one.trans (hc p))
      (fun p _ _ => hc p)
  · exact prod_nonneg (fun p _ => zero_le_one.trans (hc p))

theorem prefix_contradiction {a : ℕ} {T : Finset ℕ} (R : ℕ → Prop)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ T)
    (core : ∀ p ∈ T, p ∉ ({23,137,547} : Finset ℕ))
    (hR : ∀ p ∈ T, R p) (ha : 16 ≤ a)
    (E : (2^a+1)*256*∏ p ∈ T,(p+1) = 2^(a+1)*243*∏ p ∈ T,p)
    (budget : ∑ p ∈ T, (p+1).factorization 3 ≤ 5)
    (cert : ∃ (W : Finset ℕ) (u : ℚ), 1 ≤ u ∧
      (∀ p : ℕ, p < 600 → 3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → R p →
        (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ W ∧ ¬ q*q ∣ p+1) → p ∈ W) ∧
      (65537/65536 : ℚ) * (u^5 * ∏ p ∈ W, max 1 ((1+1/(p:ℚ)) / u^((p+1).factorization 3))) *
        ((601/599)^8*(2048/2047)) < 243/128) : False := by
  obtain ⟨W,u,hu,table,hnum⟩ := cert
  have hK : ∀ r : ℕ, r.Prime → r ∣ 243 → r ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (e := 5) (by decide : Nat.Prime 3)
  obtain ⟨s1,_,_,_,_,s6,_⟩ := facts hT hK E
  have incl (p : ℕ) : p ∈ T → p < 600 → p ∈ W := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp hlt
      have hp3 : p ≠ 3 := fun e => h3 (e ▸ hp)
      have ht := hT p hp
      apply table p hlt (by have := ht.1.two_le; have := ht.2; omega) ht.1 (core p hp) (hR p hp)
      intro q hq hq2 hq3
      have qp := Nat.prime_of_mem_primeFactors hq
      have qd := Nat.dvd_of_mem_primeFactors hq
      have hn : q ∉ ({3} : Finset ℕ) := by simpa using hq3
      have hqp := two_mul_le qp hq2 ht.1 ht.2 qd
      have qlt : q < p := by have := qp.two_le; omega
      exact ⟨ih q qlt (s1 q qp hq2 hn p hp qd) (lt_trans qlt hlt), s6 q qp hq2 hn p hp⟩
  let S := T.filter (fun p => ¬ 600 ≤ p)
  have hS : S ⊆ W := fun p hp => incl p (mem_filter.mp hp).1 (lt_of_not_ge (mem_filter.mp hp).2)
  have hbS : ∑ p ∈ S, (p+1).factorization 3 ≤ 5 :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans budget
  have hsmall := small_prime_product hS hu hbS
  have hlarge := large_prime_product hT h3 budget E
  have hsplit := prod_filter_mul_prod_filter_not T (fun p => 600 ≤ p) (fun p : ℕ => 1+1/(p:ℚ))
  have htotal : (1+1/(2:ℚ)^a) * ∏ p ∈ T,(1+1/(p:ℚ)) = 243/128 := by
    have hp0 (p : ℕ) (h : p ∈ T) : (0:ℚ)<p := by exact_mod_cast (hT p h).1.pos
    have hden : 0 < ∏ p ∈ T,(p:ℚ) := prod_pos hp0
    have hcast := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at hcast
    have hx : (∏ p ∈ T,(1+1/(p:ℚ))) = (∏ p ∈ T,((p:ℚ)+1)) / ∏ p ∈ T,(p:ℚ) := by
      rw [← prod_div_distrib]
      exact prod_congr rfl (fun p hp => by have := (hp0 p hp).ne'; field_simp)
    rw [hx]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hx : 1+1/(2:ℚ)^a ≤ 65537/65536 := by
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha
    have := one_div_le_one_div_of_le (by positivity : 0 < (2:ℚ)^16) hp
    norm_num at this
    rw [one_div]
    linarith
  have hm := mul_le_mul hsmall hlarge
    (prod_nonneg (fun p _ => by positivity)) (by
      apply mul_nonneg (by positivity)
      exact prod_nonneg (fun p _ => le_trans zero_le_one (le_max_left _ _)))
  rw [mul_comm] at hsplit
  change (∏ p ∈ S, (1+1/(p:ℚ))) * _ = _ at hsplit
  rw [hsplit] at hm
  have bound := mul_le_mul hx hm (prod_nonneg (fun p _ => by positivity)) (by norm_num)
  rw [htotal] at bound
  linarith

private theorem absent_five_block_0 : ∀ i : Fin 30, let p := 0+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_1 : ∀ i : Fin 30, let p := 30+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_2 : ∀ i : Fin 30, let p := 60+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_3 : ∀ i : Fin 30, let p := 90+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_4 : ∀ i : Fin 30, let p := 120+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_5 : ∀ i : Fin 30, let p := 150+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_6 : ∀ i : Fin 30, let p := 180+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_7 : ∀ i : Fin 30, let p := 210+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_8 : ∀ i : Fin 30, let p := 240+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_9 : ∀ i : Fin 30, let p := 270+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_10 : ∀ i : Fin 30, let p := 300+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_11 : ∀ i : Fin 30, let p := 330+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_12 : ∀ i : Fin 30, let p := 360+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_13 : ∀ i : Fin 30, let p := 390+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_14 : ∀ i : Fin 30, let p := 420+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_15 : ∀ i : Fin 30, let p := 450+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_16 : ∀ i : Fin 30, let p := 480+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_17 : ∀ i : Fin 30, let p := 510+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_18 : ∀ i : Fin 30, let p := 540+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

private theorem absent_five_block_19 : ∀ i : Fin 30, let p := 570+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ) := by decide +kernel

theorem absent_five_table : ∃ (W : Finset ℕ) (u : ℚ), 1 ≤ u ∧
    (∀ p : ℕ, p < 600 → 3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 5 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ W ∧ ¬ q*q ∣ p+1) → p ∈ W) ∧
    (65537/65536 : ℚ) * (u^5 * ∏ p ∈ W, max 1 ((1+1/(p:ℚ)) / u^((p+1).factorization 3))) *
      ((601/599)^8*(2048/2047)) < 243/128 := by
  refine ⟨({7,11,13,17,31,41,43,47,53,61,67,71,83,101,103,107,127,131,163,167,181,191,197,211,223,233,251,257,263,271,281,283,307,311,317,331,373,383,401,421,431,433,461,467,487,491,503,523,541,557,563,571,593} : Finset ℕ), 84/83, by norm_num, ?_, by decide +kernel⟩
  intro p hp
  let j : Fin 30 := ⟨p%30, Nat.mod_lt _ (by decide)⟩
  have he : p = 30*(p/30)+j.val := by dsimp [j]; omega
  have hi : p/30 < 20 := by omega
  generalize h : p/30 = i at hi he
  rw [he]
  interval_cases i
  · exact absent_five_block_0 j
  · exact absent_five_block_1 j
  · exact absent_five_block_2 j
  · exact absent_five_block_3 j
  · exact absent_five_block_4 j
  · exact absent_five_block_5 j
  · exact absent_five_block_6 j
  · exact absent_five_block_7 j
  · exact absent_five_block_8 j
  · exact absent_five_block_9 j
  · exact absent_five_block_10 j
  · exact absent_five_block_11 j
  · exact absent_five_block_12 j
  · exact absent_five_block_13 j
  · exact absent_five_block_14 j
  · exact absent_five_block_15 j
  · exact absent_five_block_16 j
  · exact absent_five_block_17 j
  · exact absent_five_block_18 j
  · exact absent_five_block_19 j

private theorem absent_seven_block_0 : ∀ i : Fin 30, let p := 0+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_1 : ∀ i : Fin 30, let p := 30+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_2 : ∀ i : Fin 30, let p := 60+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_3 : ∀ i : Fin 30, let p := 90+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_4 : ∀ i : Fin 30, let p := 120+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_5 : ∀ i : Fin 30, let p := 150+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_6 : ∀ i : Fin 30, let p := 180+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_7 : ∀ i : Fin 30, let p := 210+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_8 : ∀ i : Fin 30, let p := 240+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_9 : ∀ i : Fin 30, let p := 270+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_10 : ∀ i : Fin 30, let p := 300+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_11 : ∀ i : Fin 30, let p := 330+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_12 : ∀ i : Fin 30, let p := 360+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_13 : ∀ i : Fin 30, let p := 390+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_14 : ∀ i : Fin 30, let p := 420+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_15 : ∀ i : Fin 30, let p := 450+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_16 : ∀ i : Fin 30, let p := 480+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_17 : ∀ i : Fin 30, let p := 510+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_18 : ∀ i : Fin 30, let p := 540+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

private theorem absent_seven_block_19 : ∀ i : Fin 30, let p := 570+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ) := by decide +kernel

theorem absent_seven_table : ∃ (W : Finset ℕ) (u : ℚ), 1 ≤ u ∧
    (∀ p : ℕ, p < 600 → 3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 7 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ W ∧ ¬ q*q ∣ p+1) → p ∈ W) ∧
    (65537/65536 : ℚ) * (u^5 * ∏ p ∈ W, max 1 ((1+1/(p:ℚ)) / u^((p+1).factorization 3))) *
      ((601/599)^8*(2048/2047)) < 243/128 := by
  refine ⟨({5,11,17,19,29,31,37,43,47,53,59,61,67,71,73,79,89,101,107,109,113,127,131,151,157,173,179,191,197,211,227,239,257,263,269,271,281,283,313,317,347,353,359,373,379,383,401,421,431,439,443,463,479,487,509,521,523,541,557,563,569,593} : Finset ℕ), 48/47, by norm_num, ?_, by decide +kernel⟩
  intro p hp
  let j : Fin 30 := ⟨p%30, Nat.mod_lt _ (by decide)⟩
  have he : p = 30*(p/30)+j.val := by dsimp [j]; omega
  have hi : p/30 < 20 := by omega
  generalize h : p/30 = i at hi he
  rw [he]
  interval_cases i
  · exact absent_seven_block_0 j
  · exact absent_seven_block_1 j
  · exact absent_seven_block_2 j
  · exact absent_seven_block_3 j
  · exact absent_seven_block_4 j
  · exact absent_seven_block_5 j
  · exact absent_seven_block_6 j
  · exact absent_seven_block_7 j
  · exact absent_seven_block_8 j
  · exact absent_seven_block_9 j
  · exact absent_seven_block_10 j
  · exact absent_seven_block_11 j
  · exact absent_seven_block_12 j
  · exact absent_seven_block_13 j
  · exact absent_seven_block_14 j
  · exact absent_seven_block_15 j
  · exact absent_seven_block_16 j
  · exact absent_seven_block_17 j
  · exact absent_seven_block_18 j
  · exact absent_seven_block_19 j

private theorem common_supplier_block_0 : ∀ i : Fin 30, let p := 0+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_1 : ∀ i : Fin 30, let p := 30+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_2 : ∀ i : Fin 30, let p := 60+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_3 : ∀ i : Fin 30, let p := 90+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_4 : ∀ i : Fin 30, let p := 120+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_5 : ∀ i : Fin 30, let p := 150+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_6 : ∀ i : Fin 30, let p := 180+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_7 : ∀ i : Fin 30, let p := 210+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_8 : ∀ i : Fin 30, let p := 240+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_9 : ∀ i : Fin 30, let p := 270+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_10 : ∀ i : Fin 30, let p := 300+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_11 : ∀ i : Fin 30, let p := 330+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_12 : ∀ i : Fin 30, let p := 360+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_13 : ∀ i : Fin 30, let p := 390+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_14 : ∀ i : Fin 30, let p := 420+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_15 : ∀ i : Fin 30, let p := 450+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_16 : ∀ i : Fin 30, let p := 480+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_17 : ∀ i : Fin 30, let p := 510+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_18 : ∀ i : Fin 30, let p := 540+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

private theorem common_supplier_block_19 : ∀ i : Fin 30, let p := 570+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ) := by decide +kernel

theorem common_supplier_table : ∃ (W : Finset ℕ) (u : ℚ), 1 ≤ u ∧
    (∀ p : ℕ, p < 600 → 3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → (5 ∣ p+1 ↔ 7 ∣ p+1) →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ W ∧ ¬ q*q ∣ p+1) → p ∈ W) ∧
    (65537/65536 : ℚ) * (u^5 * ∏ p ∈ W, max 1 ((1+1/(p:ℚ)) / u^((p+1).factorization 3))) *
      ((601/599)^8*(2048/2047)) < 243/128 := by
  refine ⟨({5,7,11,17,31,43,47,53,61,67,71,101,107,127,131,139,191,197,211,257,263,271,277,281,283,317,373,383,401,419,421,431,487,523,541,557,563,593} : Finset ℕ), 102/101, by norm_num, ?_, by decide +kernel⟩
  intro p hp
  let j : Fin 30 := ⟨p%30, Nat.mod_lt _ (by decide)⟩
  have he : p = 30*(p/30)+j.val := by dsimp [j]; omega
  have hi : p/30 < 20 := by omega
  generalize h : p/30 = i at hi he
  rw [he]
  interval_cases i
  · exact common_supplier_block_0 j
  · exact common_supplier_block_1 j
  · exact common_supplier_block_2 j
  · exact common_supplier_block_3 j
  · exact common_supplier_block_4 j
  · exact common_supplier_block_5 j
  · exact common_supplier_block_6 j
  · exact common_supplier_block_7 j
  · exact common_supplier_block_8 j
  · exact common_supplier_block_9 j
  · exact common_supplier_block_10 j
  · exact common_supplier_block_11 j
  · exact common_supplier_block_12 j
  · exact common_supplier_block_13 j
  · exact common_supplier_block_14 j
  · exact common_supplier_block_15 j
  · exact common_supplier_block_16 j
  · exact common_supplier_block_17 j
  · exact common_supplier_block_18 j
  · exact common_supplier_block_19 j

private theorem seed_without_eleven_block_0 : ∀ i : Fin 30, let p := 0+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_1 : ∀ i : Fin 30, let p := 30+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_2 : ∀ i : Fin 30, let p := 60+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_3 : ∀ i : Fin 30, let p := 90+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_4 : ∀ i : Fin 30, let p := 120+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_5 : ∀ i : Fin 30, let p := 150+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_6 : ∀ i : Fin 30, let p := 180+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_7 : ∀ i : Fin 30, let p := 210+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_8 : ∀ i : Fin 30, let p := 240+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_9 : ∀ i : Fin 30, let p := 270+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_10 : ∀ i : Fin 30, let p := 300+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_11 : ∀ i : Fin 30, let p := 330+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_12 : ∀ i : Fin 30, let p := 360+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_13 : ∀ i : Fin 30, let p := 390+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_14 : ∀ i : Fin 30, let p := 420+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_15 : ∀ i : Fin 30, let p := 450+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_16 : ∀ i : Fin 30, let p := 480+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_17 : ∀ i : Fin 30, let p := 510+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_18 : ∀ i : Fin 30, let p := 540+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

private theorem seed_without_eleven_block_19 : ∀ i : Fin 30, let p := 570+i.val
    3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) ∧ ¬ q*q ∣ p+1) → p ∈ ({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ) := by decide +kernel

theorem seed_without_eleven_table : ∃ (W : Finset ℕ) (u : ℚ), 1 ≤ u ∧
    (∀ p : ℕ, p < 600 → 3 < p → p.Prime → p ∉ ({23,137,547} : Finset ℕ) → p ≠ 11 ∧ ¬ 5 ∣ p+1 →
    (∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ W ∧ ¬ q*q ∣ p+1) → p ∈ W) ∧
    (65537/65536 : ℚ) * (u^5 * ∏ p ∈ W, max 1 ((1+1/(p:ℚ)) / u^((p+1).factorization 3))) *
      ((601/599)^8*(2048/2047)) < 243/128 := by
  refine ⟨({5,7,13,17,31,41,47,53,61,67,71,83,101,103,107,127,163,167,181,191,211,223,233,251,271,281,283,311,317,331,383,401,421,431,433,467,487,491,503,541,557,563} : Finset ℕ), 48/47, by norm_num, ?_, by decide +kernel⟩
  intro p hp
  let j : Fin 30 := ⟨p%30, Nat.mod_lt _ (by decide)⟩
  have he : p = 30*(p/30)+j.val := by dsimp [j]; omega
  have hi : p/30 < 20 := by omega
  generalize h : p/30 = i at hi he
  rw [he]
  interval_cases i
  · exact seed_without_eleven_block_0 j
  · exact seed_without_eleven_block_1 j
  · exact seed_without_eleven_block_2 j
  · exact seed_without_eleven_block_3 j
  · exact seed_without_eleven_block_4 j
  · exact seed_without_eleven_block_5 j
  · exact seed_without_eleven_block_6 j
  · exact seed_without_eleven_block_7 j
  · exact seed_without_eleven_block_8 j
  · exact seed_without_eleven_block_9 j
  · exact seed_without_eleven_block_10 j
  · exact seed_without_eleven_block_11 j
  · exact seed_without_eleven_block_12 j
  · exact seed_without_eleven_block_13 j
  · exact seed_without_eleven_block_14 j
  · exact seed_without_eleven_block_15 j
  · exact seed_without_eleven_block_16 j
  · exact seed_without_eleven_block_17 j
  · exact seed_without_eleven_block_18 j
  · exact seed_without_eleven_block_19 j

theorem five_seed_class {a : ℕ} (hd : 5 ∣ 2^a+1) : a%4 = 2 := by
  have rem : a = 4*(a/4)+a%4 := by omega
  have hpow : (2^a+1)%5 = (2^(a%4)+1)%5 := by
    conv_lhs => rw [rem, pow_add, pow_mul]
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod (2^4), show (2^4)%5 = 1 by decide, one_pow]
    omega
  have h := Nat.mod_eq_zero_of_dvd hd
  rw [hpow] at h
  have hb := Nat.mod_lt a (by decide : 0 < 4)
  generalize a%4 = k at hb h ⊢
  interval_cases k <;> first | rfl | norm_num at h

theorem prime_source {a c : ℕ} {T : Finset ℕ} (hc : c.Prime) (hc2 : c ≠ 2)
    (hm : c ∈ T) (hseed : ¬ c ∣ 2^a+1)
    (E : (2^a+1)*256*∏ p ∈ T,(p+1) = 2^(a+1)*243*∏ p ∈ T,p) :
    ∃ q ∈ T, c ∣ q+1 := by
  have hR : c ∣ 2^(a+1)*243*∏ p ∈ T,p := (dvd_prod_of_mem id hm).mul_left _
  rw [← E] at hR
  rcases hc.dvd_mul.mp hR with hl | hr
  · rcases hc.dvd_mul.mp hl with hh | hh
    · exact (hseed hh).elim
    · change c ∣ 2^8 at hh
      exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hh))).elim
  · exact (hc.prime.dvd_finsetProd_iff _).mp hr

theorem stripped_seed_source {a : ℕ} {T : Finset ℕ} (h11 : 11 ∈ T)
    (h5 : 5 ∣ 2^a+1)
    (E : (2^a+1)*4096*∏ p ∈ T,(p+1) = 2^(a+1)*2835*∏ p ∈ T,p) :
    ((2^a+1)/5)*16384*∏ p ∈ T.erase 11,(p+1) = 2^(a+1)*2079*∏ p ∈ T.erase 11,p := by
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h11, ← mul_prod_erase T (fun p : ℕ => p) h11] at E
  change (2^a+1)*4096*(12*∏ p ∈ T.erase 11,(p+1)) =
    2^(a+1)*2835*(11*∏ p ∈ T.erase 11,p) at E
  rw [← Nat.div_mul_cancel h5] at E
  nlinarith only [E]

theorem stripped_distinct_sources {a r s : ℕ} {T : Finset ℕ} (hr : r ∈ T) (hs : s ∈ T)
    (hne : r ≠ s) (hr5 : 5 ∣ r+1) (hs7 : 7 ∣ s+1)
    (E : (2^a+1)*4096*∏ p ∈ T,(p+1) = 2^(a+1)*2835*∏ p ∈ T,p) :
    let Q := T \ {r,s}
    (2^a+1)*4096*((r+1)/5)*((s+1)/7)*∏ p ∈ Q,(p+1) =
      2^(a+1)*81*r*s*∏ p ∈ Q,p := by
  have sub : ({r,s} : Finset ℕ) ⊆ T := by simp [insert_subset_iff,hr,hs]
  rw [← prod_sdiff (f := fun p : ℕ => p+1) sub, ← prod_sdiff (f := fun p : ℕ => p) sub,
    prod_pair hne, prod_pair hne] at E
  rw [← Nat.div_mul_cancel hr5, ← Nat.div_mul_cancel hs7] at E
  dsimp only
  nlinarith only [E]

-- The seed supplies 5. Removing 5, 7 and the newly forced prime 11 leaves
-- coefficient 2079 = 3^3 * 7 * 11 after dividing the seed by 5.
def H1 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → a % 4 = 2 → ¬ 5 ∣ (2^a+1)/5 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11,13} : Finset ℕ) → a % (2*d) ≠ d) →
    (∀ d ∈ ({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288} : Finset ℕ),
      a % (2*d) ≠ d) →
    ∀ Q : Finset ℕ,
      (∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,5,7,11,23,137,547} : Finset ℕ) ∧ ¬ 5 ∣ p+1) →
      ((2^a+1)/5)*16384*∏ p ∈ Q,(p+1) = 2^(a+1)*2079*∏ p ∈ Q,p → a ≤ A

-- Distinct simple primes supply 5 and 7. Their shifted values have been
-- divided by those two primes; all the other shifted values avoid both.
def H2 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → ¬ 5 ∣ 2^a+1 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11,13} : Finset ℕ) → a % (2*d) ≠ d) →
    (∀ d ∈ ({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288} : Finset ℕ),
      a % (2*d) ≠ d) →
    (a % 2 = 1 → (a.primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    ∀ r s : ℕ, r.Prime → s.Prime → r ≠ s →
      r ∉ ({2,3,5,7,23,137,547} : Finset ℕ) → s ∉ ({2,3,5,7,23,137,547} : Finset ℕ) →
      5 ∣ r+1 → ¬ 7 ∣ r+1 → 7 ∣ s+1 → ¬ 5 ∣ s+1 →
      ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ p ≠ r ∧ p ≠ s ∧
        p ∉ ({2,3,5,7,23,137,547} : Finset ℕ) ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1) →
        (2^a+1)*4096*((r+1)/5)*((s+1)/7)*∏ p ∈ Q,(p+1) =
          2^(a+1)*81*r*s*∏ p ∈ Q,p → a ≤ A

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A₁,b₁⟩ ⟨A₂,b₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hpow he h262 hd hf hc
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hl =>
      hr3 ((hpow r).mp ⟨hrp,hr2,(hrp.pow_dvd_iff_le_factorization hn0).mpr hl⟩)
    omega
  have h3pf : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let T : Finset ℕ := P \ {23,137,547}
  let Q : Finset ℕ := T \ {5,7}
  obtain ⟨hP,E₀⟩ := kernel_balance_one hn h3pf (by decide) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E₀
  have E : (2^a+1)*256*∏ p ∈ T,(p+1) = 2^(a+1)*243*∏ p ∈ T,p := stripped_seven hP E₀
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 := hP p (mem_sdiff.mp hp).1
  have h3 : 3 ∉ T := fun hp => (mem_filter.mp (mem_sdiff.mp hp).1).2 (mem_singleton_self 3)
  have core (p : ℕ) (hp : p ∈ T) : p ∉ ({23,137,547} : Finset ℕ) := (mem_sdiff.mp hp).2
  have budget := stripped_budget (fun q hq => ⟨(hT q hq).1, fun e => h3 (e ▸ hq)⟩) E
  have bad (R : ℕ → Prop) (hR : ∀ p ∈ T, R p) := prefix_contradiction R hT h3 core hR
    (le_trans (by decide : 16 ≤ 262) h262) E budget
  have m5 : 5 ∈ T := by
    by_contra h
    exact bad (fun p => p ≠ 5) (fun p hp e => h (e ▸ hp)) absent_five_table
  have m7 : 7 ∈ T := by
    by_contra h
    exact bad (fun p => p ≠ 7) (fun p hp e => h (e ▸ hp)) absent_seven_table
  have E₁ := strip_five_seven m5 m7 E
  have hQ (p : ℕ) (hp : p ∈ Q) : p ∉ ({2,3,5,7,23,137,547} : Finset ℕ) := by
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hp
    have h2 := (hT p ht).2
    have hc := core p ht
    have hh : p ≠ 3 := fun e => h3 (e ▸ ht)
    simp only [mem_insert,mem_singleton,not_or] at hn hc ⊢
    exact ⟨h2,hh,hn.1,hn.2,hc⟩
  have hK : ∀ q : ℕ, q.Prime → q ∣ 243 → q ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (e := 5) Nat.prime_three
  obtain ⟨_,_,unique,seed,nosq,_⟩ := facts hT hK E
  by_cases seed5 : 5 ∣ 2^a+1
  · have none5 := seed 5 (by decide) (by decide) (by decide) seed5
    have eleven : 11 ∈ T := by
      by_contra h
      exact bad (fun p => p ≠ 11 ∧ ¬ 5 ∣ p+1)
        (fun p hp => ⟨fun e => h (e ▸ hp), none5 p hp⟩) seed_without_eleven_table
    have h11 : 11 ∈ Q := mem_sdiff.mpr ⟨eleven, by decide⟩
    have once : ¬5 ∣ (2^a+1)/5 := by
      intro h
      obtain ⟨k,hk⟩ := h
      apply nosq 5 (by decide) (by decide) (by decide)
      refine ⟨k, ?_⟩
      have eq := Nat.div_mul_cancel seed5
      rw [hk] at eq
      omega
    refine (b₁ a h262 (five_seed_class seed5) once hd hf (Q.erase 11) ?_
      (stripped_seed_source h11 seed5 E₁)).trans (le_max_left _ _)
    intro p hp
    obtain ⟨hne,hpQ⟩ := mem_erase.mp hp
    have ht := (mem_sdiff.mp hpQ).1
    refine ⟨(hT p ht).1, ?_, none5 p ht⟩
    have hh := hQ p hpQ
    simp only [mem_insert,mem_singleton,not_or] at hh ⊢
    obtain ⟨h2,h3,h5,h7,rest⟩ := hh
    exact ⟨h2,h3,h5,h7,hne,rest⟩
  · obtain ⟨r,hr,hr5⟩ := prime_source (by decide : Nat.Prime 5) (by decide) m5 seed5 E
    obtain ⟨s,hs,hs7⟩ := prime_source (by decide : Nat.Prime 7) (by decide) m7 (seven_not_seed a) E
    have ur (p : ℕ) (hp : p ∈ T) (ht : 5 ∣ p+1) : p = r :=
      unique 5 (by decide) (by decide) (by decide) p hp r hr ht hr5
    have us (p : ℕ) (hp : p ∈ T) (ht : 7 ∣ p+1) : p = s :=
      unique 7 (by decide) (by decide) (by decide) p hp s hs ht hs7
    have ne : r ≠ s := by
      rintro rfl
      exact bad (fun p => (5 ∣ p+1 ↔ 7 ∣ p+1))
        (fun p hp => ⟨fun h => (ur p hp h) ▸ hs7, fun h => (us p hp h) ▸ hr5⟩) common_supplier_table
    have hrQ : r ∈ Q := mem_sdiff.mpr ⟨hr, by
      simp only [mem_insert,mem_singleton]
      rintro (h|h) <;> subst r <;> norm_num at hr5⟩
    have hsQ : s ∈ Q := mem_sdiff.mpr ⟨hs, by
      simp only [mem_insert,mem_singleton]
      rintro (h|h) <;> subst s <;> norm_num at hs7⟩
    refine (b₂ a h262 seed5 hd hf hc r s (hT r hr).1 (hT s hs).1 ne (hQ r hrQ) (hQ s hsQ)
      hr5 (fun h => ne (us r hr h)) hs7 (fun h => ne (ur s hs h).symm) (Q \ {r,s}) ?_
      (stripped_distinct_sources hrQ hsQ ne hr5 hs7 E₁)).trans (le_max_right _ _)
    intro p hp
    obtain ⟨hpQ,hn⟩ := mem_sdiff.mp hp
    have ht := (mem_sdiff.mp hpQ).1
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact ⟨(hT p ht).1, hn.1, hn.2, hQ p hpQ, fun h => hn.1 (ur p ht h), fun h => hn.2 (us p ht h)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2
