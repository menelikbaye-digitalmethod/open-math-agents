import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# A bounded supplier of three for a single repeated odd prime

For `a ≥ 10` and repeated base `q ≥ 7`, an ordinary prime at most 160
must supply three in its shift. There can be only one such supplier.
In particular `a` cannot be odd, independently of the exponent on `q`.
Choose a simple divisor of each shift whenever possible.
The remaining path roots have shifts `2^j` or `2^j q^i`; summing the
reciprocal losses of the latter over both exponents gives a uniform bound.
The path and Mersenne tail estimates used here are the imported lemmas from
S. W. Graham, *Unitary perfect numbers with squarefree odd part* (1989).
The smooth-shift loss estimate also appears in the sparse-core notes,
section 2, at commit 7f823682d6ffe00120e993b4d8da86dfc66c136d.

The odd case left below has repeated base three or five. In the even case
the first marked supplier must itself have a supplier once the marked
prime exceeds the fixed core shift.
When eight divides the binary exponent and the base is at least seven,
the repeated prime is two modulo three and divides the binary seed.
-/

namespace OMA.OddCorePaths

private theorem range_geometric (x : ℚ) (hx : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, x^i ≤ 1/(1-x) := by
  apply (le_div_iff₀ (by linarith)).2
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg hx n]

private theorem lattice_mass (q : ℕ) (hq : 1 < q) (T : Finset (ℕ × ℕ)) :
    ∑ t ∈ T, (1/(q:ℚ))*((1/2:ℚ)^t.1*(1/(q:ℚ))^t.2) ≤ 2/((q:ℚ)-1) := by
  classical
  let n := T.sup Prod.fst + 1
  let m := T.sup Prod.snd + 1
  have sub : T ⊆ (Finset.range n) ×ˢ (Finset.range m) := by
    intro t ht
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := Prod.fst) ht)), Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := Prod.snd) ht))⟩
  have hq' : (1:ℚ) < q := by exact_mod_cast hq
  have h1 := range_geometric (1/2:ℚ) (by norm_num) (by norm_num) n
  norm_num at h1
  have h2 := range_geometric (1/(q:ℚ)) (by positivity)
    ((div_lt_one (by linarith)).2 hq') m
  calc
    _ ≤ ∑ t ∈ (Finset.range n) ×ˢ (Finset.range m),
        (1/(q:ℚ))*((1/2:ℚ)^t.1*(1/(q:ℚ))^t.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = (1/(q:ℚ))*((∑ i ∈ Finset.range n, (1/2:ℚ)^i) *
        ∑ j ∈ Finset.range m, (1/(q:ℚ))^j) := by
      simp only [Finset.sum_product, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ (1/(q:ℚ))*(2*(1/(1-1/(q:ℚ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by norm_num)) (by positivity)
    _ = _ := by field_simp

private theorem composite_discount (q : ℕ) (hq : q.Prime) (hq7 : 7 ≤ q) :
    2/((q:ℚ)-1) - ∑ j ∈ (Finset.range 5).filter (fun j => ¬(2^(j+1)*q-1).Prime),
      (1/(q:ℚ))*(1/2:ℚ)^j ≤ if q = 7 then 1/4 else 1/12 := by
  by_cases large : 25 ≤ q
  · rw [if_neg (by omega)]
    have q25 : (25:ℚ) ≤ q := by exact_mod_cast large
    have pos : 0 ≤ ∑ j ∈ (Finset.range 5).filter (fun j => ¬(2^(j+1)*q-1).Prime),
        (1/(q:ℚ))*(1/2:ℚ)^j := by positivity
    apply (sub_le_self _ pos).trans
    rw [div_le_iff₀ (by linarith)]
    linarith
  · have : q ≤ 24 := by omega
    rw [Finset.sum_filter]
    interval_cases q <;> first | (exfalso; revert hq; decide) |
      norm_num [Finset.sum_range_succ]

theorem pure_reciprocal_mass {q : ℕ} (hq : q.Prime) (A : Finset ℕ)
    (prime : ∀ r ∈ A, r.Prime)
    (form : ∀ r ∈ A, ∃ j i : ℕ, r+1 = 2^(j+1)*q^(i+1)) :
    ∑ r ∈ A, 2/((r:ℚ)+1) ≤ 2/((q:ℚ)-1) -
      ∑ j ∈ (Finset.range 5).filter (fun j => ¬(2^(j+1)*q-1).Prime),
        (1/(q:ℚ))*(1/2:ℚ)^j := by
  classical
  have rep : ∀ r : ℕ, ∃ j i : ℕ, r ∈ A → r+1 = 2^(j+1)*q^(i+1) := by
    intro r
    by_cases hr : r ∈ A
    · obtain ⟨j,i,h⟩ := form r hr
      exact ⟨j,i,fun _ => h⟩
    · exact ⟨0,0,fun h => (hr h).elim⟩
  choose j i hrep using rep
  let f : ℕ → ℕ × ℕ := fun r => (j r, i r)
  let w : ℕ × ℕ → ℚ := fun t => (1/(q:ℚ))*((1/2:ℚ)^t.1*(1/(q:ℚ))^t.2)
  let J := (Finset.range 5).filter (fun j => ¬(2^(j+1)*q-1).Prime)
  have disj : Disjoint (A.image f) (J ×ˢ {0}) := by
    rw [Finset.disjoint_left]
    intro t ht hd
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hj,hi⟩ := Finset.mem_product.mp hd
    have h0 : i r = 0 := Finset.mem_singleton.mp hi
    have hn := hrep r hr
    rw [h0] at hn
    simp only [zero_add,pow_one] at hn
    have hbad := (Finset.mem_filter.mp hj).2
    change ¬(2^(j r + 1)*q-1).Prime at hbad
    exact hbad (by rw [← hn, Nat.add_sub_cancel]; exact prime r hr)
  have inj : Set.InjOn f (A : Set ℕ) := by
    intro r hr s hs e
    have ej : j r = j s := congrArg Prod.fst e
    have ei : i r = i s := congrArg Prod.snd e
    have h := hrep r hr
    rw [ej,ei,← hrep s hs] at h
    omega
  have hw (r : ℕ) (hr : r ∈ A) : w (f r) = 2/((r:ℚ)+1) := by
    have eq : (r:ℚ)+1 = (2:ℚ)^(j r+1)*(q:ℚ)^(i r+1) := by exact_mod_cast hrep r hr
    dsimp [w,f]
    rw [eq]
    simp only [one_div, inv_pow, pow_succ]
    field_simp
  have hs := lattice_mass q hq.one_lt ((A.image f) ∪ (J ×ˢ {0}))
  change ∑ t ∈ (A.image f) ∪ (J ×ˢ {0}), w t ≤ _ at hs
  rw [Finset.sum_union disj, Finset.sum_image inj, Finset.sum_product] at hs
  simp only [Finset.sum_singleton] at hs
  rw [Finset.sum_congr rfl hw] at hs
  simp only [w, pow_zero, mul_one, J] at hs
  linarith

private theorem product_survival (A : Finset ℕ) (x : ℕ → ℚ)
    (h : ∀ r ∈ A, 0 ≤ x r ∧ x r ≤ 1) :
    1 - ∑ r ∈ A, x r ≤ ∏ r ∈ A, (1-x r) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert t A ht ih =>
    obtain ⟨ht0,ht1⟩ := h t (Finset.mem_insert_self t A)
    have hA := fun r (hr : r ∈ A) => h r (Finset.mem_insert_of_mem hr)
    have H := mul_le_mul_of_nonneg_left (ih hA) (sub_nonneg.mpr ht1)
    have hn := mul_nonneg ht0 (Finset.sum_nonneg (fun r hr => (hA r hr).1))
    rw [Finset.sum_insert ht, Finset.prod_insert ht]
    linarith

theorem pure_path_product {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) (A : Finset ℕ)
    (prime : ∀ r ∈ A, r.Prime)
    (form : ∀ r ∈ A, ∃ j i : ℕ, r+1 = 2^(j+1)*q^(i+1)) :
    let loss := 2/((q:ℚ)-1) - ∑ j ∈ (Finset.range 5).filter (fun j => ¬(2^(j+1)*q-1).Prime),
      (1/(q:ℚ))*(1/2:ℚ)^j
    ∏ r ∈ A, (((r:ℚ)+1)/(r-1)) ≤ 1/(1-loss) := by
  intro loss
  have mass := pure_reciprocal_mass hq A prime form
  change _ ≤ loss at mass
  have disc := composite_discount q hq hq7
  change loss ≤ _ at disc
  have h2 (r : ℕ) (hr : r ∈ A) : (2:ℚ) ≤ r := by exact_mod_cast (prime r hr).two_le
  have survive := product_survival A (fun r => 2/((r:ℚ)+1)) (by
    intro r hr
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [h2 r hr])⟩)
  have eq : (∏ r ∈ A, (1-2/((r:ℚ)+1))) = (∏ r ∈ A, (((r:ℚ)+1)/(r-1)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro r hr
    rw [inv_div]
    field_simp
    ring
  rw [eq] at survive
  have P : 0 < ∏ r ∈ A, (((r:ℚ)+1)/(r-1)) :=
    Finset.prod_pos fun r hr => div_pos (by positivity) (by linarith [h2 r hr])
  rw [← one_div, le_div_iff₀ P] at survive
  have positive : 0 < 1-loss := by split at disc <;> linarith
  apply (le_div_iff₀ positive).2
  nlinarith [mul_nonneg P.le (sub_nonneg.mpr mass)]

/-- The improved weight 27/20 for the path from three still leaves strict room below two. -/
theorem cutoff_arithmetic {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) :
    let loss := 2/((q:ℚ)-1) - ∑ j ∈ (Finset.range 5).filter (fun j => ¬(2^(j+1)*q-1).Prime),
      (1/(q:ℚ))*(1/2:ℚ)^j
    (1025/1024)*(1+1/(q:ℚ)^2) *
      ((27/20*(if q=7 then 1 else 64/51)* (16/15)*(64/63)*(2048/2047))*(1/(1-loss))) < 2 := by
  intro loss
  by_cases large : 29 ≤ q
  · rw [if_neg (by omega)]
    have q29 : (29:ℚ) ≤ q := by exact_mod_cast large
    have discount_nonneg : 0 ≤ ∑ j ∈ (Finset.range 5).filter (fun j => ¬(2^(j+1)*q-1).Prime),
        (1/(q:ℚ))*(1/2:ℚ)^j := by positivity
    have loss14 : loss ≤ 1/14 := by
      refine (sub_le_self _ discount_nonneg).trans ?_
      rw [div_le_iff₀ (by linarith)]
      linarith
    have inv := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1-1/14)
      (show 1-1/14 ≤ 1-loss by linarith)
    have hp : 0 < 1-loss := by linarith
    have iq := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<29^2)
      (pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 29) q29 2)
    apply lt_of_le_of_lt (mul_le_mul
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) iq) (by norm_num : (0:ℚ)≤1025/1024))
      (mul_le_mul_of_nonneg_left inv (by norm_num)) (by positivity) (by norm_num)) _
    norm_num
  · dsimp only [loss]
    rw [Finset.sum_filter]
    have : q ≤ 28 := by omega
    interval_cases q <;> first | (exfalso; revert hq; decide) | norm_num [Finset.sum_range_succ]

private theorem two_prime_support {n q : ℕ} (hn : n ≠ 0) (hq : q ≠ 2)
    (support : n.primeFactors ⊆ {2,q}) :
    n = 2^n.factorization 2 * q^n.factorization q := by
  have add := Finset.prod_subset (f := fun p => p^n.factorization p) support (by
    intro p hp hnmem
    have zero : n.factorization p = 0 := by
      by_contra h
      exact hnmem (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
    simp [zero])
  rw [Finset.prod_pair hq.symm] at add
  exact (Nat.prod_primeFactors_pow_factorization hn).trans add

/-- Prefer a simple divisor of the shift to the repeated prime whenever possible.
    Every root then has shift supported entirely on two and the repeated prime. -/
theorem choose_predecessors {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq3 : 3 < q)
    (simple : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (bal : (2^a+1)*(1+q^e)*(∏ r ∈ S, (1+r)) = (2*(2^a*q^e))*(∏ r ∈ S,r)) :
    (Odd a → ∀ r ∈ S, ¬3 ∣ r+1) ∧
    (∀ r ∈ S, 3 ∣ r+1 → 3 ∈ S ∧ ∀ s ∈ S, 3 ∣ s+1 → r=s) ∧
    ∃ g : ℕ → ℕ,
      (∀ r ∈ S, g r ∈ S → g r ∣ r+1) ∧
      (∀ r ∈ S, ∀ s ∈ S, g r ∈ S → g r = g s → r = s) ∧
      (∀ r ∈ S, g r ∉ S → ∃ j : ℕ,
        r+1 = 2^(j+1)*q^((r+1).factorization q)) := by
  classical
  let N := (2*(2^a*q^e))*(∏ r ∈ S,r)
  have cop {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (pq : p ≠ q) : p.Coprime (2*(2^a*q^e)) :=
    let c2 := (Nat.coprime_primes pp Nat.prime_two).mpr p2
    c2.mul_right ((c2.pow_right a).mul_right (((Nat.coprime_primes pp hq).mpr pq).pow_right e))
  have mem {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (pq : p ≠ q) (h : p ∣ N) : p ∈ S := by
    have d := (cop pp p2 pq).dvd_of_dvd_mul_left h
    obtain ⟨r,hr,dr⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp d
    exact ((Nat.prime_dvd_prime_iff_eq pp (simple r hr).1).mp dr) ▸ hr
  have sf : Squarefree (∏ r ∈ S, r) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun x hx y hy hxy => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (simple x hx).1 (simple y hy).1).mpr hxy))
      (fun x hx => (simple x hx).1.squarefree)
  have noSq {p : ℕ} (pp : p.Prime) (p2 : p≠2) (pq : p≠q) : ¬p^2 ∣ N := by
    intro h
    exact (Nat.squarefree_iff_prime_squarefree.mp sf p pp)
      (by simpa only [sq] using ((cop pp p2 pq).pow_left 2).dvd_of_dvd_mul_left h)
  have factor {r : ℕ} (hr : r∈S) : r+1 ∣ ∏ t ∈ S, (1+t) := by
    simpa only [Nat.add_comm r 1] using (Finset.dvd_prod_of_mem (fun t : ℕ => 1+t) hr)
  have no3 : Odd a → ∀ r ∈ S, ¬3 ∣ r+1 := by
    intro oa r hr h
    have d : 3 ∣ 2^a+1 := by simpa only [one_pow] using oa.nat_add_dvd_pow_add_pow 2 1
    apply noSq Nat.prime_three (by decide) (by omega)
    rw [show N = (2^a+1)*(1+q^e)*(∏ r ∈ S,(1+r)) from bal.symm, pow_two]
    exact mul_dvd_mul (dvd_mul_of_dvd_left d _) (h.trans (factor hr))
  let g (r : ℕ) := if h : ∃ p ∈ S, p ∣ r+1 then h.choose else 1
  have gd (r : ℕ) : g r ∣ r+1 := by
    dsimp only [g]
    split
    next h => exact h.choose_spec.2
    next => exact one_dvd _
  have notUsed {r : ℕ} (hr : g r ∉ S) {p : ℕ} (hp : p ∈ S) : ¬p∣r+1 := by
    intro d
    have yes : ∃ t ∈ S, t∣r+1 := ⟨p,hp,d⟩
    apply hr
    simpa only [g,dif_pos yes] using yes.choose_spec.1
  have unique {p r s : ℕ} (pp : p.Prime) (p2 : p≠2) (pq : p≠q)
      (hr : r∈S) (hs : s∈S) (d1 : p∣r+1) (d2 : p∣s+1) : r=s := by
    by_contra ne
    apply noSq pp p2 pq
    have sub : ({r,s}:Finset ℕ) ⊆ S := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl|rfl <;> assumption
    have pair := Finset.prod_dvd_prod_of_subset _ _ (fun t : ℕ => 1+t) sub
    rw [Finset.prod_pair ne] at pair
    have h1 : p ∣ 1+r := by simpa only [add_comm] using d1
    have h2 : p ∣ 1+s := by simpa only [add_comm] using d2
    rw [show N = (2^a+1)*(1+q^e)*(∏ r ∈ S,(1+r)) from bal.symm, pow_two]
    exact dvd_mul_of_dvd_right ((mul_dvd_mul h1 h2).trans pair) _
  refine ⟨no3,?_,g,fun r _ _ => gd r,?_,?_⟩
  · intro r hr d
    have hN : 3∣N := by
      rw [show N = (2^a+1)*(1+q^e)*(∏ r ∈ S,(1+r)) from bal.symm]
      exact dvd_mul_of_dvd_right (d.trans (factor hr)) _
    exact ⟨mem Nat.prime_three (by decide) (by omega) hN,
      fun s hs ds => unique Nat.prime_three (by decide) (by omega) hr hs d ds⟩
  · intro r hr s hs hg eq
    have t := simple (g r) hg
    exact unique t.1 t.2.1 t.2.2 hr hs (gd r) (eq ▸ gd s)
  · intro r hr hroot
    have support : (r+1).primeFactors ⊆ {2,q} := by
      intro p hp
      by_contra hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hd := Nat.dvd_of_mem_primeFactors hp
      have dN : p ∣ N := by
        rw [show N = (2^a+1)*(1+q^e)*(∏ r ∈ S,(1+r)) from bal.symm]
        exact dvd_mul_of_dvd_right (hd.trans (factor hr)) _
      exact notUsed hroot (mem (Nat.prime_of_mem_primeFactors hp) hn.1 hn.2 dN) hd
    have f := two_prime_support (by omega : r+1≠0) (by omega : q≠2) support
    have hd : 2 ∣ r+1 := by
      obtain ⟨k,hk⟩ := (simple r hr).1.odd_of_ne_two (simple r hr).2.1
      omega
    have hpositive := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : r+1≠0)).mp hd
    exact ⟨(r+1).factorization 2 - 1,by
      rwa [Nat.sub_add_cancel hpositive]⟩

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052

private theorem mersenne_roots (A : Finset ℕ) (B : ℕ → ℚ)
    (prime : ∀ r ∈ A, r.Prime) (form : ∀ r ∈ A, ∃ j : ℕ, r+1 = 2^j)
    (lower : ∀ r, 1 ≤ B r)
    (upper : ∀ r ∈ A, B r ≤ ((r:ℚ)+1)/(r-1)) :
    ∏ r ∈ A, B r ≤ (B 3*B 7*B 31*B 127)*(2048/2047) := by
  let L := A.filter (fun r => r < 8191)
  let H := A.filter (fun r => ¬r < 8191)
  have small : L ⊆ ({3,7,31,127} : Finset ℕ) := by
    intro r hr
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hr
    obtain ⟨j,eq⟩ := form r mem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using mersenne_small (prime r mem) eq lt
  have bsmall := Finset.prod_le_prod_of_subset_of_one_le (f := B) small
    (fun r _ => (zero_le_one.trans (lower r))) (fun r _ _ => lower r)
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton] at bsmall
  have bsmall' : ∏ r ∈ L, B r ≤ B 3*B 7*B 31*B 127 := by simpa only [mul_assoc] using bsmall
  have inA {r : ℕ} (hr : r∈H) : r∈A := (Finset.mem_filter.mp hr).1
  have tail := tail_bound H.card H 8191 rfl (by decide)
    (fun r hr => by have := (Finset.mem_filter.mp hr).2; omega) (by
      intro r hr s hs lt
      obtain ⟨i,hi⟩ := form r (inA hr)
      obtain ⟨j,hj⟩ := form s (inA hs)
      have ij : i < j := by
        by_contra! no
        have := Nat.pow_le_pow_right (by decide : 0 < 2) no
        omega
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j by omega)
      rw [pow_succ] at h
      omega)
  have big : ∏ r ∈ H, B r ≤ 2048/2047 := by
    apply (Finset.prod_le_prod (fun r _ => zero_le_one.trans (lower r))
      (fun r hr => upper r (inA hr))).trans
    exact tail.trans (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not A (fun r => r<8191) B]
  exact mul_le_mul bsmall' big (Finset.prod_nonneg fun r _ => zero_le_one.trans (lower r))
    (by have := lower 3; have := lower 7; have := lower 31; have := lower 127; positivity)

/-- The shift supplying three comes from a simple prime at most 160,
    independently of the parity of `a` and of the multiplicity of the repeated prime. -/
theorem small_ternary_supplier {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq7 : 7 ≤ q) (he : 2 ≤ e) (ha : 10 ≤ a)
    (simple : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ q)
    (bal : (2^a+1)*(1+q^e)*(∏ r ∈ S, (1+r)) = (2*(2^a*q^e))*(∏ r ∈ S,r)) :
    ∃ r ∈ S, r ≤ 160 ∧ 3 ∣ r+1 := by
  classical
  by_contra hn
  obtain ⟨_, _, g, gd, inject, root⟩ := choose_predecessors hq (by omega) simple bal
  let W (r : ℕ) : ℚ := ((r:ℚ)+1)/(r-1)
  let b7 : ℚ := if q=7 then 1 else 64/51
  let B (r : ℕ) : ℚ := if r=3 then 27/20 else if r=7 then b7 else if r=13 then 56/51
    else if 2≤r then W r else 1
  have b7lo : 1 ≤ b7 := by dsimp only [b7]; split <;> norm_num
  have lower (r : ℕ) : 1 ≤ B r := by
    dsimp only [B]
    split_ifs with h3 h7 h13 h2
    · norm_num
    · exact b7lo
    · norm_num
    · exact (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(r:ℚ))).trans (one_add_le_B h2)
    · rfl
  have bounds {r : ℕ} (hr : r∈S) : 1+1/(r:ℚ) ≤ B r ∧ B r ≤ W r := by
    have h2 := (simple r hr).1.two_le
    have hne := (simple r hr).2.2
    dsimp only [B]
    split_ifs with h3 h7 h13
    all_goals first
      | subst r; norm_num [W,b7,Ne.symm hne]
      | exact ⟨one_add_le_B h2, le_rfl⟩
  have path := path_bound g B S.card S rfl (fun r hr => (simple r hr).1.pos) (by
    intro r hr hg
    have t := simple (g r) hg
    have := two_mul_le t.1 t.2.1 (simple r hr).1 (simple r hr).2.1 (gd r hr hg)
    have := t.1.two_le
    omega) inject (fun r hr => (bounds hr).1) (by
    intro r hr hg
    let t := g r
    change (1+1/(t:ℚ))*B r ≤ B t
    have tp := simple t hg
    have pp := simple r hr
    have dv : t ∣ r+1 := gd r hr hg
    have rpOdd : r%2=1 := pp.1.eq_two_or_odd.resolve_left pp.2.1
    have d2 : 2∣r+1 := by omega
    have useW {v : ℕ} (v2 : 2 ≤ v) (vr : v ≤ r) : B r ≤ W v :=
      (bounds hr).2.trans (B_anti v2 vr)
    by_cases t3 : t≠3
    swap
    · have eq3 : t=3 := by omega
      have big : 161≤r := by
        by_contra! small
        exact hn ⟨r,hr,by omega,eq3 ▸ dv⟩
      have hi := useW (by decide : 2≤161) big
      rw [show W 161 = 81/80 by norm_num [W]] at hi
      rw [eq3, show B 3 = 27/20 by simp [B]]
      norm_num
      linarith
    by_cases t7 : t=7
    · have outside : q≠7 := fun eq => tp.2.2 (t7.trans eq.symm)
      rw [show B t = 64/51 by simp [B,t7,b7,outside], t7]
      by_cases r13 : r=13
      · rw [r13]; norm_num [B]
      · have dd : 14 ∣ r+1 := (by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd d2 (t7 ▸ dv)
        have hi := useW (by decide : 2≤27) (by omega)
        norm_num [W] at hi ⊢
        linarith
    · by_cases t13 : t=13
      · rw [show B t = 56/51 by simp [B,t13], t13]
        have dd : 26 ∣ r+1 := (by decide : Nat.Coprime 2 13).mul_dvd_of_dvd_of_dvd d2 (t13 ▸ dv)
        have hh : 103 ≤ r := by
          by_contra! lt
          have alt : r=25 ∨ r=51 ∨ r=77 := by omega
          rcases alt with h|h|h <;> subst r <;> norm_num at pp
        have hi := useW (by decide : 2≤103) hh
        norm_num [W] at hi ⊢
        linarith
      · rw [show B t = W t by simp [B,t3,t7,t13,tp.1.two_le]]
        apply (mul_le_mul_of_nonneg_left (bounds hr).2 (by positivity)).trans
        exact B_step tp.1.two_le (two_mul_le tp.1 tp.2.1 pp.1 pp.2.1 dv))
  let L := S.filter (fun r => g r ∉ S)
  let M := L.filter (fun r => (r+1).factorization q=0)
  let A := L.filter (fun r => ¬(r+1).factorization q=0)
  have inS {r : ℕ} (hr : r∈L) : r∈S := (Finset.mem_filter.mp hr).1
  have splitRoot {r : ℕ} (hr : r∈L) := root r (inS hr) (Finset.mem_filter.mp hr).2
  have mm := mersenne_roots M B (fun r hr => (simple r (inS (Finset.mem_filter.mp hr).1)).1) (by
    intro r hr
    obtain ⟨hl,h0⟩ := Finset.mem_filter.mp hr
    obtain ⟨j,eq⟩ := splitRoot hl
    exact ⟨j+1,by simpa only [h0, pow_zero, mul_one] using eq⟩) lower
    (fun _ hr => (bounds (inS (Finset.mem_filter.mp hr).1)).2)
  have aq := pure_path_product hq hq7 A (fun r hr => (simple r (inS (Finset.mem_filter.mp hr).1)).1) (by
    intro r hr
    obtain ⟨hl,hn⟩ := Finset.mem_filter.mp hr
    obtain ⟨j,eq⟩ := splitRoot hl
    exact ⟨j,(r+1).factorization q-1,by rwa [Nat.sub_add_cancel (by omega)]⟩)
  have ac := (Finset.prod_le_prod (s:=A) (f:=B) (g:=W)
    (fun r _ => zero_le_one.trans (lower r))
    (fun r hr => (bounds (inS (Finset.mem_filter.mp hr).1)).2)).trans aq
  have ms : (0:ℚ) ≤ (B 3*B 7*B 31*B 127)*(2048/2047) := by
    have := lower 3; have := lower 7; have := lower 31; have := lower 127; positivity
  have roots := mul_le_mul mm ac (Finset.prod_nonneg fun r _ => zero_le_one.trans (lower r)) ms
  rw [show (∏ r ∈ M, B r)*(∏ r ∈ A, B r)=∏ r ∈ L, B r from
    Finset.prod_filter_mul_prod_filter_not L (fun r => (r+1).factorization q=0) B] at roots
  have total := path.trans roots
  have eqQ : (1+1/(2:ℚ)^a)*(1+1/(q:ℚ)^e)*(∏ r ∈ S,(1+1/(r:ℚ)))=2 := by
    have X : 0 < ∏ r ∈ S,(r:ℚ) := Finset.prod_pos fun r hr => by exact_mod_cast (simple r hr).1.pos
    have h := congrArg (Nat.cast : ℕ → ℚ) bal
    push_cast at h
    have pq : (0:ℚ)<q := by exact_mod_cast hq.pos
    have eq : (∏ r ∈ S,(1+1/(r:ℚ))) = (∏ r ∈ S,(1+(r:ℚ)))/(∏ r ∈ S,(r:ℚ)) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro r hr
      have : (0:ℚ)<r := by exact_mod_cast (simple r hr).1.pos
      field_simp
      ring
    rw [eq]
    field_simp
    linarith
  have ta : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    have le := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
    have hi := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^10) le
    linarith
  have tq (k : ℕ) (hk : 1 ≤ k) (kq : k ≤ q) : 1+1/(q:ℚ)^e ≤ 1+1/(k:ℚ)^2 := by
    have kq' : (k:ℚ)≤q := by exact_mod_cast kq
    have q1 : (1:ℚ)≤q := by exact_mod_cast hq.one_le
    have kpos : (0:ℚ)<k := by exact_mod_cast (show 0<k by omega)
    exact add_le_add (le_refl _) (one_div_le_one_div_of_le (by positivity)
      ((pow_le_pow_left₀ (by positivity) kq' 2).trans (pow_le_pow_right₀ q1 he)))
  have h := mul_le_mul (mul_le_mul ta (tq q hq.one_le le_rfl) (by positivity) (by norm_num))
    total (Finset.prod_nonneg fun r _ => by positivity) (by positivity)
  rw [eqQ] at h
  have cutoff := cutoff_arithmetic hq hq7
  norm_num [B,b7,W] at h
  norm_num at cutoff
  exact (not_lt_of_ge h) cutoff

theorem odd_large_base_impossible {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq7 : 7 ≤ q) (he : 2 ≤ e) (ha : 10 ≤ a) (oa : Odd a)
    (simple : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ q)
    (bal : (2^a+1)*(1+q^e)*(∏ r ∈ S, (1+r)) = (2*(2^a*q^e))*(∏ r ∈ S,r)) :
    False := by
  obtain ⟨r,hr,_,d⟩ := small_ternary_supplier hq hq7 he ha simple bal
  exact (choose_predecessors hq (by omega) simple bal).1 oa r hr d

theorem ternary_witness {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq7 : 7 ≤ q) (he : 2 ≤ e) (ha : 10 ≤ a)
    (simple : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ q)
    (bal : (2^a+1)*(1+q^e)*(∏ r ∈ S, (1+r)) = (2*(2^a*q^e))*(∏ r ∈ S,r)) :
    3 ∈ S ∧ ∃ r ∈ S, r ≤ 160 ∧ 3 ∣ r+1 ∧ ∀ s ∈ S, 3 ∣ s+1 → r=s := by
  obtain ⟨r,hr,h160,d⟩ := small_ternary_supplier hq hq7 he ha simple bal
  have facts := (choose_predecessors hq (by omega) simple bal).2.1 r hr d
  exact ⟨facts.1,r,hr,h160,d,facts.2⟩

private theorem small_prime_not_high_seed {p a : ℕ} (pp : p.Prime) (p2 : p≠2)
    (p3 : p%3=2) (cap : p≤160) (a0 : a≠0) (high : 8∣a) : ¬p∣2^a+1 := by
  intro dvd
  have h3 : 3 ≤ a.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization a0).mp (by simpa using high)
  have h16 : 16 ∣ p-1 := (Nat.pow_dvd_pow 2 (by omega : 4 ≤ a.factorization 2+1)).trans
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1.orderOf_two_mod_odd_prime_dvd
      pp p2 dvd (by omega))
  have pos := pp.two_le
  have cases : p=17 ∨ p=65 ∨ p=113 := by omega
  rcases cases with h|h|h <;> subst p
  · obtain ⟨k,hk⟩ := high
    have h := (show (2:ℕ)^8 ≡ 1 [MOD 17] by decide).pow k
    rw [← pow_mul,one_pow,← hk] at h
    change 2^a%17=1 at h
    have zz := Nat.mod_eq_zero_of_dvd dvd
    omega
  · exact (by decide : ¬Nat.Prime 65) pp
  · have zm := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
    push_cast at zm
    have neg : (2:ZMod 113)^a = -1 := eq_neg_of_add_eq_zero_left zm
    obtain ⟨k,hk⟩ := high
    have one : ((2:ZMod 113)^8)^7 = 1 := by decide
    have raised := congrArg (fun z : ZMod 113 => z^7) neg
    change ((2:ZMod 113)^a)^7 = (-1)^7 at raised
    rw [hk,← pow_mul,show 8*k*7=8*7*k by ring,pow_mul,pow_mul,one,one_pow] at raised
    norm_num at raised
    exact (by decide : (1:ZMod 113) ≠ -1) raised

theorem high_seed_core {a q e : ℕ} {S : Finset ℕ} (hq : q.Prime) (a0 : a≠0) (high : 8∣a)
    (simple : ∀ r∈S,r.Prime)
    (bal : (2^a+1)*(1+q^e)*(∏ r∈S,(1+r)) = (2*(2^a*q^e))*(∏ r∈S,r))
    (witness : ∃ r∈S, r≤160 ∧ 3∣r+1 ∧ ∀ s∈S,3∣s+1 → r=s) :
    q%3=2 ∧ q∣2^a+1 ∧ 2^(a.factorization 2+1)∣q-1 := by
  obtain ⟨k,hk⟩ := high
  have m := (show (2:ℕ)^8 ≡ 1 [MOD 3] by decide).pow k
  rw [← pow_mul,one_pow,← hk] at m
  change 2^a%3=1 at m
  obtain ⟨w,wp,wd,w3⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052.exists_prime_mod3
    (2^a+1) (by omega)
  have two := dvd_pow_self 2 a0
  have w2 : w≠2 := by rintro rfl; omega
  have eq : w=q := by
    by_contra wq
    have lhs : w∣(2*(2^a*q^e))*(∏ r∈S,r) := bal ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left wd _) _
    have c2 := (Nat.coprime_primes wp Nat.prime_two).mpr w2
    have cp := c2.mul_right ((c2.pow_right a).mul_right (((Nat.coprime_primes wp hq).mpr wq).pow_right e))
    obtain ⟨t,ht,dt⟩ := (Prime.dvd_finsetProd_iff wp.prime _).mp (cp.dvd_of_dvd_mul_left lhs)
    have hs : w∈S := ((Nat.prime_dvd_prime_iff_eq wp (simple t ht)).mp dt) ▸ ht
    obtain ⟨r,hr,cap,_,un⟩ := witness
    have ew := un w hs (by omega)
    exact small_prime_not_high_seed wp w2 w3 (by omega) a0 ⟨k,hk⟩ wd
  subst q
  exact ⟨w3,wd, OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1.orderOf_two_mod_odd_prime_dvd
    wp w2 wd (by omega)⟩

end OMA.OddCorePaths

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-- The odd binary-exponent cases with repeated prime 3 or 5. -/
def H1 : Prop :=
  ∀ (q e : ℕ), ((q = 3 ∧ 3 ≤ e) ∨ (q = 5 ∧ 2 ≤ e ∧ Even e)) →
    let c := q ^ e
    ∃ V : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ t ∈ b.primeFactors, (1 + t ^ b.factorization t)
      10 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ t ∈ S, t.Prime ∧ ¬ t ∣ b) →
      u * (∏ t ∈ S, (1 + t)) = (2 * b) * (∏ t ∈ S, t) →
      S.card + (1 + c).factorization 2 ≤ a + 1 →
      ∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2 →
        (1 + c).factorization 2 + S.card + (1 + p).factorization 2 ≤ a + 1 →
        (∃ r ∈ S, p < r ∧ r % 4 = 3 ∧ 4 * p ∣ r + 1 ∧ 4 * p ≤ r + 1) →
        (1 + p).factorization 2 ≤ V

/-- For an even binary exponent, it suffices to bound the first valuation
    on a chain of three distinct simple primes lying above the core shift. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ t ∈ c.primeFactors, 2 ≤ c.factorization t) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    ∃ V : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ t ∈ b.primeFactors, (1 + t ^ b.factorization t)
      10 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (3 ∣ c ∨ 5 ∣ c ∨ ((3 ∈ S ∧ ∃ d ∈ S, d ≤ 160 ∧ 3 ∣ d + 1 ∧
        ∀ t ∈ S, 3 ∣ t + 1 → d = t) ∧
        (8 ∣ a → ∀ q ∈ c.primeFactors, q % 3 = 2 ∧ q ∣ 2 ^ a + 1 ∧
          2 ^ (a.factorization 2 + 1) ∣ q - 1))) →
      (∀ t ∈ S, t.Prime ∧ ¬ t ∣ b) →
      u * (∏ t ∈ S, (1 + t)) = (2 * b) * (∏ t ∈ S, t) →
      S.card + (1 + c).factorization 2 ≤ a + 1 →
      ∀ p ∈ S, 1 + c < p → p % 4 = 3 → 2 ≤ (1 + p).factorization 2 →
        (1 + c).factorization 2 + S.card + (1 + p).factorization 2 ≤ a + 1 →
        (∃ r ∈ S, p < r ∧ r % 4 = 3 ∧ 4 * p ∣ r + 1 ∧ 4 * p ≤ r + 1 ∧
          ∃ s ∈ S, r < s ∧ r ∣ s + 1 ∧ 8 * p ≤ s + 3) →
        (1 + p).factorization 2 ≤ V

/-- At the repeated base five, an odd core exponent would spend a second copy of three. -/
theorem odd_five_core {a e : ℕ} {S : Finset ℕ} (oa : Odd a)
    (simple : ∀ r ∈ S, r.Prime)
    (bal : (2^a+1)*(1+5^e)*(∏ r ∈ S, (1+r)) = (2*(2^a*5^e))*(∏ r ∈ S,r)) :
    Even e := by
  by_contra hn
  have oe := Nat.not_even_iff_odd.mp hn
  have d : 3 ∣ 2^a+1 := by simpa only [one_pow] using oa.nat_add_dvd_pow_add_pow 2 1
  have f : 3 ∣ 1+5^e := (by decide : 3 ∣ 1+(5:ℕ)).trans
    (by simpa only [one_pow] using oe.nat_add_dvd_pow_add_pow 1 (5:ℕ))
  have h9 : 3*3 ∣ (2*(2^a*5^e))*(∏ r ∈ S,r) := bal ▸ dvd_mul_of_dvd_left (mul_dvd_mul d f) _
  have cop : Nat.Coprime (3*3) (2*(2^a*5^e)) :=
    (by decide : Nat.Coprime (3*3) 2).mul_right (((by decide : Nat.Coprime (3*3) 2).pow_right a).mul_right
      ((by decide : Nat.Coprime (3*3) 5).pow_right e))
  have sf : Squarefree (∏ r ∈ S, r) := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun x hx y hy h => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (simple x hx) (simple y hy)).mpr h))
    (fun x hx => (simple x hx).squarefree)
  exact Nat.squarefree_iff_prime_squarefree.mp sf 3 Nat.prime_three (cop.dvd_of_dvd_mul_left h9)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro od ev
  classical
  intro c odd powerful card ne9 big
  obtain ⟨q,support⟩ := Finset.card_eq_one.mp card
  have qm : q∈c.primeFactors := by simp [support]
  have qp := Nat.prime_of_mem_primeFactors qm
  let e := c.factorization q
  have he : 2≤e := powerful q qm
  have form : c=q^e := by
    have h := Nat.prod_factorization_pow_eq_self odd.pos.ne'
    rw [Finsupp.prod, Nat.support_factorization, support, Finset.prod_singleton] at h
    exact h.symm
  have q2 : q≠2 := by
    intro h
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (h ▸ Nat.dvd_of_mem_primeFactors qm))
  have qo := qp.eq_two_or_odd.resolve_left q2
  obtain ⟨E,hE⟩ := ev c odd powerful card ne9 big
  let small := (q=3 ∧ 3≤e) ∨ (q=5 ∧ 2≤e ∧ Even e)
  let O := if hs : small then (od q e hs).choose else 0
  refine ⟨max (max E O) (max 10 (c+2)),?_⟩
  intro a S b u ha sz inc primes bal ledger p hp residue lo budget link
  by_cases age : 10≤a
  swap
  · have smallV : (1+p).factorization 2≤10 := by omega
    exact smallV.trans ((le_max_left _ _).trans (le_max_right _ _))
  have outside (r : ℕ) (hr : r∈S) : r.Prime ∧ r≠2 ∧ r≠q := by
    have rng := (Finset.mem_Icc.mp (inc hr)).1
    refine ⟨(primes r hr).1,by omega,?_⟩
    intro eq
    apply (primes r hr).2
    exact dvd_mul_of_dvd_right (eq ▸ Nat.dvd_of_mem_primeFactors qm) _
  have expand := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1.u_eq_mul_of_single_pow odd card ha
  have normalized : (2^a+1)*(1+q^e)*(∏ t ∈ S,(1+t))=(2*(2^a*q^e))*(∏ t ∈ S,t) := by
    change (∏ t∈(2^a*c).primeFactors,(1+t^(2^a*c).factorization t)) * _ = _ at bal
    dsimp only at expand
    rw [expand, Nat.add_comm 1 (2^a)] at bal
    simpa only [b,←form] using bal
  rcases Nat.even_or_odd a with even|oa
  · by_cases above : 1+c<p
    swap
    · have cap := Nat.le_of_dvd (by positivity : 0<1+p) (Nat.ordProj_dvd (1+p) 2)
      have lt : (1+p).factorization 2 < 2^(1+p).factorization 2 := Nat.lt_two_pow_self
      have : (1+p).factorization 2 ≤ c+2 := by omega
      exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨r,hr,pr,rr,rd,rg⟩ := link
    have supply := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1.prime_supply_trichotomy
      odd card ha primes bal r hr
    rcases supply with core|seed|⟨s,hs,rs,dvd⟩
    · have := Nat.le_of_dvd (by positivity : 0<1+c) (Nat.dvd_of_mem_primeFactors core)
      omega
    · have r1 := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1.even_a_fermat_mod_four_eq_one
        (primes r hr).1 (outside r hr).2.1 (by omega) even seed
      omega
    · have upper := OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052.two_mul_le
        (primes r hr).1 (outside r hr).2.1 (primes s hs).1 (outside s hs).2.1 dvd
      have ternary : 3∣c ∨ 5∣c ∨ ((3∈S ∧ ∃ d∈S,d≤160 ∧ 3∣d+1 ∧ ∀ t∈S,3∣t+1 → d=t) ∧
          (8∣a → ∀ z∈c.primeFactors,z%3=2 ∧ z∣2^a+1 ∧ 2^(a.factorization 2+1)∣z-1)) := by
        by_cases q7 : 7≤q
        · have w := OMA.OddCorePaths.ternary_witness qp q7 he age outside normalized
          refine Or.inr (Or.inr ⟨w,?_⟩)
          intro high z hz
          rw [support,Finset.mem_singleton] at hz
          subst z
          exact OMA.OddCorePaths.high_seed_core qp (by omega) high (fun r hr => (primes r hr).1) normalized w.2
        · have qpos := qp.two_le
          have alt : q=3 ∨ q=5 := by omega
          rcases alt with h|h
          · exact Or.inl (h ▸ Nat.dvd_of_mem_primeFactors qm)
          · exact Or.inr (Or.inl (h ▸ Nat.dvd_of_mem_primeFactors qm))
      have out := hE a S age even sz inc ternary primes bal ledger p hp above residue lo budget
        ⟨r,hr,pr,rr,rd,rg,s,hs,rs,dvd,by omega⟩
      exact out.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hs : small := by
      by_cases q7 : 7≤q
      · exact (OMA.OddCorePaths.odd_large_base_impossible qp q7 he age oa outside normalized).elim
      have qge := qp.two_le
      have poss : q=3 ∨ q=5 := by omega
      rcases poss with h|h
      · left
        refine ⟨h,?_⟩
        by_contra! lt
        have e2 : e=2 := by omega
        rw [h,e2] at form
        omega
      · right
        refine ⟨h,he,?_⟩
        rw [h] at normalized
        exact odd_five_core oa (fun r hr => (primes r hr).1) normalized
    have cap : (1+p).factorization 2 ≤ O := by
      rw [show O = (od q e hs).choose by simp [O,hs]]
      refine (od q e hs).choose_spec a S age oa sz ?_ ?_ ?_ ?_ p hp residue lo ?_ link
      all_goals simp only [← form]; assumption
    exact cap.trans ((le_max_right _ _).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
