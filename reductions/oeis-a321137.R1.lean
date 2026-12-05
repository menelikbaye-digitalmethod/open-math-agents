import OMAStatements.S_oeis_a321137

/-!
Finiteness of reduced numbers follows from exponent bounds on their first digit products.
Each positive first product has prime factors at most 13. Minimality makes the first-product
map injective on the numbers being counted. The cases of persistence zero and one are proved here.
-/

namespace OMA.R_oeis_a321137_R1

open OMA.S_oeis_a321137 Function

private theorem prime_le_of_list_prod {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (small : ∀ d ∈ l, d < 14) (nonzero : l.prod ≠ 0) (hd : p ∣ l.prod) : p ≤ 13 := by
  induction l with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons d ds ih =>
    simp only [List.prod_cons] at nonzero hd
    rcases hp.dvd_mul.mp hd with h | h
    · have hd0 := (mul_ne_zero_iff.mp nonzero).1
      have hs := small d (List.mem_cons_self ..)
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) h).trans (by omega)
    · exact ih (fun e he => small e (List.mem_cons_of_mem d he)) (mul_ne_zero_iff.mp nonzero).2 h

private theorem smooth {n p : ℕ} (hn : 0 < digitProduct n) (hp : p.Prime)
    (hd : p ∣ digitProduct n) : p ≤ 13 := by
  by_cases hz : n = 0
  · simp [digitProduct, hz] at hn
  · simp only [digitProduct, if_neg hz] at hn hd
    exact prime_le_of_list_prod hp _ (fun _ => Nat.digits_lt_base (by decide)) hn.ne' hd

private theorem persistence_step {n k : ℕ} (h : Persistence n (k + 1)) :
    Persistence (digitProduct n) k := by
  refine ⟨?_, ?_⟩
  · have hm := h.1
    change (digitProduct^[k + 1]) n < 14 at hm
    rwa [Function.iterate_succ_apply] at hm
  · intro j hj
    change (digitProduct^[j]) (digitProduct n) < 14 at hj
    have hmem : (digitProduct^[j + 1]) n < 14 := by
      simpa only [Function.iterate_succ_apply] using hj
    have hle := h.2 hmem
    omega

private theorem finite_of_image_bound (k B : ℕ)
    (h : ∀ n, Reduced n → Persistence n k → digitProduct n ≤ B) :
    {n | Reduced n ∧ Persistence n k}.Finite := by
  have hi : Set.InjOn digitProduct {n | Reduced n ∧ Persistence n k} := by
    intro a ha b hb e
    exact le_antisymm (ha.1 b e.symm) (hb.1 a e)
  refine Set.Finite.of_finite_image ((Set.finite_Iic B).subset ?_) hi
  rintro _ ⟨n, hn, rfl⟩
  exact h n hn.1 hn.2

/-- Control the exponents at 2, 3, 5 and 7 on smooth numbers of fixed persistence. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ B : ℕ, ∀ m : ℕ, 0 < m → Persistence m k →
    (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 13) →
    ∀ p : ℕ, p.Prime → p ≤ 7 → m.factorization p ≤ B

/-- Control the exponents at 11 and 13 on smooth numbers of fixed persistence. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ B : ℕ, ∀ m : ℕ, 0 < m → Persistence m k →
    (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 13) →
    ∀ p : ℕ, p.Prime → 7 < p → p ≤ 13 → m.factorization p ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a321137.main := by
  intro low high k hk
  rcases k with _ | k
  · exact (Set.finite_Iio 14).subset (fun _ h => h.2.1)
  rcases k with _ | k
  · refine finite_of_image_bound 1 13 (fun n _ h => ?_)
    have hh := (persistence_step (k := 0) h).1
    change digitProduct n < 14 at hh
    omega
  have hk2 : 2 ≤ k + 1 := by omega
  obtain ⟨a, ha⟩ := low (k + 1) hk2
  obtain ⟨b, hb⟩ := high (k + 1) hk2
  refine finite_of_image_bound (k + 1 + 1) ((13 : ℕ).factorial ^ (a + b)) (fun n _ h => ?_)
  let m := digitProduct n
  have hm : Persistence m (k + 1) := persistence_step h
  have hm0 : 0 < m := by
    by_contra! hzero
    have hmem : (digitProduct^[0]) m < 14 := by simpa using (show m < 14 by omega)
    have := hm.2 hmem
    omega
  have hfac : ((13 : ℕ).factorial ^ (a + b) : ℕ) ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero _)
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero hfac)
  apply (Nat.factorization_le_iff_dvd hm0.ne' hfac).mp
  intro p
  by_cases hz : m.factorization p = 0
  · simp [hz]
  have hmem : p ∈ m.primeFactors := by
    simpa using (Finsupp.mem_support_iff.mpr hz : p ∈ m.factorization.support)
  obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.mp hmem
  have hs : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 13 := fun _ hpd hdd => smooth hm0 hpd hdd
  have hp13 := hs p hp hd
  have hsmall : m.factorization p ≤ a + b := by
    rcases le_or_gt p 7 with he | he
    · exact (ha m hm0 hm hs p hp he).trans (Nat.le_add_right a b)
    · exact (hb m hm0 hm hs p hp he hp13).trans (Nat.le_add_left b a)
  have hpFac : 0 < ((13 : ℕ).factorial : ℕ).factorization p :=
    hp.factorization_pos_of_dvd (Nat.factorial_ne_zero _) (Nat.dvd_factorial hp.pos hp13)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact hsmall.trans (by simpa using (Nat.mul_le_mul_left (a + b) hpFac))

end OMA.R_oeis_a321137_R1
