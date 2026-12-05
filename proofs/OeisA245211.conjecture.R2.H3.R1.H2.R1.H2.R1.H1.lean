import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1
import Mathlib.Dynamics.PeriodicPts.Lemmas
-- Credit: @LordMike
-- The cycle lemmas baseProduct, closed_eq_univ and the cofactor construction are taken from the
-- merged proof of OeisA245211.conjecture.R2.H2 by @sunnyspot114514 (adapted there from
-- PR 7273 by Denyven). The lemmas squarefree_fixed_point_product, baseProduct_lt and large_prime
-- are from the reduction OeisA245211.conjecture.R2.

/-!
A squarefree fixed point gives primes p i and a map f with 2 * p (f i) + 1 = p i * d i, where
the product of the d i is 2^r+1, and every nonempty f-closed set of indices is everything.
If no prime factor of 2^r+1 is 2 modulo 3, then no d i is 2 modulo 3. Then 3 ∣ d i forces
p (f i) to be 1 modulo 3, and this forces 3 ∣ d (f i), since otherwise p (f (f i)) would be
divisible by 3. So the set of i with 3 ∣ d i is closed, and it is nonempty since 2^r+1 is not
2 modulo 3 and never 1 modulo 3. Hence 3^r divides 2^r+1, which is smaller.
-/

namespace A245211ModThree

open Finset Function
open OMA.R_OeisA245211_conjecture_R2 (baseProduct_lt large_prime squarefree_fixed_point_product)

section PrimeProducts

variable {ι : Type*}
variable (p : ι → ℕ)

theorem baseProduct (s : Finset ι) :
    2 ^ s.card * (∏ i ∈ s, p i) ≤ ∏ i ∈ s, (2 * p i + 1) := by
  rw [← prod_const, ← prod_mul_distrib]
  exact prod_le_prod' fun _ _ => Nat.le_succ _

variable [Fintype ι] [DecidableEq ι]

theorem closed_eq_univ (hp : ∀ i, (p i).Prime) (hinj : Injective p)
    (hf : ι → ι) (hdvd : ∀ i, p i ∣ 2 * p (hf i) + 1)
    (hprod : (∏ i, (2 * p i + 1)) = (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    (s : Finset ι) (hs : s.Nonempty) (hclosed : ∀ i ∈ s, hf i ∈ s) : s = univ := by
  have hd : (∏ i ∈ s, p i) ∣ ∏ i ∈ s, (2 * p i + 1) := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i _ j _ hne
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hne (hinj h)))
    · intro i hi
      exact (hdvd i).trans (dvd_prod_of_mem _ (hclosed i hi))
  obtain ⟨d, hd⟩ := hd
  have hpos : 0 < ∏ i ∈ s, p i := prod_pos fun i _ => (hp i).pos
  have hds : 2 ^ s.card + 1 ≤ d := by
    have hh := baseProduct_lt p s hs hp
    rw [hd, mul_comm (∏ i ∈ s, p i)] at hh
    exact Nat.succ_le_of_lt ((Nat.mul_lt_mul_right hpos).mp hh)
  let t := univ \ s
  have hdis : Disjoint t s := disjoint_sdiff_self_left
  have hunion : t ∪ s = univ := sdiff_union_of_subset (subset_univ s)
  have hcard : Fintype.card ι = t.card + s.card := by
    rw [← card_union_of_disjoint hdis, hunion, card_univ]
  have hbalance : d * (∏ i ∈ t, (2 * p i + 1)) =
      (2 ^ (t.card + s.card) + 1) * ∏ i ∈ t, p i := by
    rw [← hunion, prod_union hdis, prod_union hdis, hd, hcard] at hprod
    apply Nat.eq_of_mul_eq_mul_right hpos
    linarith only [hprod]
  by_contra hne
  have ht : t.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    apply hne
    simpa [he] using hunion
  have ht2 : 2 ≤ 2 ^ t.card := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (card_pos.mpr ht))
  have htp : 0 < ∏ i ∈ t, p i := prod_pos fun i _ => (hp i).pos
  have hle := Nat.mul_le_mul hds (baseProduct p t)
  rw [hbalance, pow_add, ← mul_assoc] at hle
  have : (2 ^ s.card + 1) * 2 ^ t.card ≤ 2 ^ t.card * 2 ^ s.card + 1 :=
    le_of_mul_le_mul_right hle htp
  rw [add_mul, one_mul, mul_comm (2 ^ s.card)] at this
  omega

end PrimeProducts

/-- A positive number with no prime factor 2 modulo 3 is not 2 modulo 3. -/
theorem mod_three_ne_two (m : ℕ) (hm : 0 < m)
    (h : ∀ r : ℕ, r.Prime → r ∣ m → r % 3 ≠ 2) : m % 3 ≠ 2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h1 : m = 1
    · subst h1
      decide
    · have hr := Nat.minFac_prime h1
      obtain ⟨t, ht⟩ := Nat.minFac_dvd m
      have htpos : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · rw [h0, mul_zero] at ht
          omega
        · exact h0
      have htlt : t < m := by
        have h2 := hr.two_le
        nlinarith only [ht, h2, htpos]
      have h3 : t % 3 ≠ 2 :=
        ih t htlt htpos (fun r hrp hrd => h r hrp (hrd.trans (Dvd.intro_left m.minFac ht.symm)))
      have h4 : m.minFac % 3 ≠ 2 := h _ hr (Nat.minFac_dvd m)
      have h5 : m % 3 = ((m.minFac % 3) * (t % 3)) % 3 := by
        conv_lhs => rw [ht]
        exact Nat.mul_mod _ _ _
      have h6 : m.minFac % 3 < 3 := Nat.mod_lt _ (by decide)
      have h7 : t % 3 < 3 := Nat.mod_lt _ (by decide)
      generalize m.minFac % 3 = a at h4 h5 h6
      generalize t % 3 = b at h3 h5 h7
      rw [h5]
      interval_cases a <;> interval_cases b <;>
        first | exact absurd rfl h4 | exact absurd rfl h3 | decide

theorem two_pow_add_one_lt_three_pow (k : ℕ) (hk : 2 ≤ k) : 2 ^ k + 1 < 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ, pow_succ]
    omega

/-- The cycle argument on an index type. -/
theorem cycle_impossible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Injective p)
    (heq : (∏ i, (2 * p i + 1)) = (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    (hk : 3 ≤ Fintype.card ι)
    (h3 : ∀ r : ℕ, r.Prime → r ∣ 2 ^ Fintype.card ι + 1 → r % 3 ≠ 2) : False := by
  have successor (i : ι) : ∃ j, p i ∣ 2 * p j + 1 := by
    have hi : p i ∣ ∏ j, p j := dvd_prod_of_mem p (mem_univ i)
    have hs : p i ∣ ∏ j, (2 * p j + 1) := heq ▸ dvd_mul_of_dvd_right hi _
    obtain ⟨j, _, hj⟩ := ((hp i).prime.dvd_finsetProd_iff (fun j => 2 * p j + 1)).mp hs
    exact ⟨j, hj⟩
  choose f hf using successor
  have hclosedAll := closed_eq_univ p hp hinj f hf heq
  have hsurj : Surjective f := by
    intro x
    have hi : univ.image f = univ := hclosedAll _
      (univ_nonempty_iff.mpr ⟨x⟩ |>.image f) (fun i _ => mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    obtain ⟨y, _, hy⟩ := mem_image.mp (hi ▸ mem_univ x)
    exact ⟨y, hy⟩
  have hb : Bijective f := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  choose d hd using hf
  have hprod : (∏ i, d i) = 2 ^ Fintype.card ι + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < ∏ i, p i from prod_pos fun i _ => (hp i).pos)
    calc
      (∏ i, p i) * (∏ i, d i) = ∏ i, (2 * p (f i) + 1) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ => (hd i).symm
      _ = ∏ i, (2 * p i + 1) :=
        Fintype.prod_equiv (Equiv.ofBijective f hb) _ _ (fun _ => rfl)
      _ = (∏ i, p i) * (2 ^ Fintype.card ι + 1) := heq.trans (mul_comm _ _)
  -- the primes are larger than 3
  have hbig (i : ι) : 4 < p i := by
    have h1 := large_prime p hp (by omega) heq i
    have h2 : 2 ^ 2 ≤ 2 ^ (Fintype.card ι - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hp3 (i : ι) : p i % 3 ≠ 0 := by
    intro h0
    have h1 := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hp i)).mp
      (Nat.dvd_of_mod_eq_zero h0)
    have h2 := hbig i
    omega
  -- no cofactor is 2 modulo 3
  have hdpos (i : ι) : 0 < d i := by
    rcases Nat.eq_zero_or_pos (d i) with h0 | h0
    · have h1 := hd i
      rw [h0, mul_zero] at h1
      omega
    · exact h0
  have hd3 (i : ι) : d i % 3 ≠ 2 := by
    apply mod_three_ne_two (d i) (hdpos i)
    intro r hr hrd
    exact h3 r hr (hrd.trans (hprod ▸ dvd_prod_of_mem d (mem_univ i)))
  have hN3 : (2 ^ Fintype.card ι + 1) % 3 ≠ 2 :=
    mod_three_ne_two _ (Nat.succ_pos _) h3
  have hpow3 : (2 ^ Fintype.card ι) % 3 ≠ 0 := by
    intro h0
    have h1 := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hNdvd : 3 ∣ ∏ i, d i := by
    rw [hprod]
    omega
  obtain ⟨i0, _, hi0⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff d).mp hNdvd
  let s : Finset ι := univ.filter (fun i => 3 ∣ d i)
  have hs : s.Nonempty := ⟨i0, mem_filter.mpr ⟨mem_univ _, hi0⟩⟩
  have hclosed : ∀ i ∈ s, f i ∈ s := by
    intro i hi
    have hi3 : 3 ∣ d i := (mem_filter.mp hi).2
    have h1 : (p i * d i) % 3 = 0 := Nat.mod_eq_zero_of_dvd (hi3.mul_left _)
    have h2 := hd i
    have h4 : p (f i) % 3 = 1 := by omega
    have h5 := hd (f i)
    have h6 : (p (f i) * d (f i)) % 3 = (1 * (d (f i) % 3)) % 3 := by
      rw [Nat.mul_mod, h4]
    have h7 := hd3 (f i)
    have h8 := hp3 (f (f i))
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    omega
  have hall := hclosedAll s hs hclosed
  have hdvd : (∏ _i : ι, 3) ∣ ∏ i, d i := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    have hi : i ∈ s := hall ▸ mem_univ i
    exact (mem_filter.mp hi).2
  rw [prod_const, card_univ, hprod] at hdvd
  have h9 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
  have h10 := two_pow_add_one_lt_three_pow (Fintype.card ι) (by omega)
  omega

theorem no_fixed_point {n : ℕ} (hs : Squarefree n) (hk : 3 ≤ n.primeFactors.card)
    (h3 : ∀ r : ℕ, r.Prime → r ∣ 2 ^ n.primeFactors.card + 1 → r % 3 ≠ 2) :
    OeisA245211.a n ≠ n := by
  classical
  intro ha
  let P := n.primeFactors
  have hp (q : ℕ) (hm : q ∈ P) : q.Prime := Nat.prime_of_mem_primeFactors hm
  have he : (∏ q ∈ P, (2 * q + 1)) = (2 ^ P.card + 1) * ∏ q ∈ P, q :=
    squarefree_fixed_point_product hs ha
  have hc : Fintype.card P = P.card := by simp
  refine cycle_impossible (p := fun i : P => (i : ℕ)) (fun i => hp i i.property)
    Subtype.val_injective ?_ (by rw [hc]; exact hk) (by rw [hc]; exact h3)
  rw [hc]
  calc
    (∏ i : P, (2 * (i : ℕ) + 1)) = ∏ q ∈ P, (2 * q + 1) :=
      Finset.prod_coe_sort P (fun q => 2 * q + 1)
    _ = (2 ^ P.card + 1) * ∏ q ∈ P, q := he
    _ = (2 ^ P.card + 1) * ∏ i : P, (i : ℕ) :=
      congrArg (fun x : ℕ => (2 ^ P.card + 1) * x)
        (Finset.prod_coe_sort P (fun q => q)).symm

end A245211ModThree

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hs hk h3
  exact A245211ModThree.no_fixed_point hs hk h3
