import OMAStatements.S_oeis_a066426

/-!
# Prime divisors of a putative additive totient pair

Credit: @thehalvo

The two endpoints have opposite parity. Write the even one as
`2 ^ (a + 1) * u` with `u` odd. The odd endpoint `o` must have at least
seven distinct prime factors greater than three. Its totient is therefore
divisible by 128. This puts both a congruence and a prime factor count
restriction on the even endpoint. The two remaining cases specify which
endpoint is larger.

To get the seven primes, compare the Euler factors with those of
5, 7, 11, 13, 17 and 19. Their product of totient ratios exceeds one half.
When three divides the odd endpoint, six divides the even endpoint, so
the same comparison applies after accounting for the factor at three.
The initial range is verified by Euler's finite product formula.
-/

namespace OMA.R_oeis_a066426_R2

/-- The even endpoint is smaller. -/
def H1 : Prop :=
  ∀ n ∈ ({3, 15, 21} : Finset ℕ), ∀ a u o : ℕ, Odd u → Odd o →
    2 ^ (a + u.primeFactors.card) ∣ n.totient →
    7 ≤ (o.primeFactors.erase 3).card →
    128 ∣ 2 ^ a * u.totient + n.totient →
    o = 2 ^ (a + 1) * u + n → o.totient ≠ 2 ^ a * u.totient + n.totient

/-- The even endpoint is larger. -/
def H2 : Prop :=
  ∀ n ∈ ({3, 15, 21} : Finset ℕ), ∀ a u o : ℕ, Odd u → Odd o →
    2 ^ (a + u.primeFactors.card) ∣ n.totient →
    7 ≤ (o.primeFactors.erase 3).card →
    (2 ^ a * u.totient) % 128 = n.totient →
    2 ^ (a + 1) * u = o + n → 2 ^ a * u.totient ≠ o.totient + n.totient

theorem totient_multiple_le (d m : ℕ) : (m * d).totient ≤ m * d.totient := by
  induction m using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    rw [mul_assoc, mul_assoc]
    by_cases h : p ∣ a * d
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
      exact Nat.mul_le_mul_left _ ih
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul (Nat.sub_le _ _) ih

theorem odd_endpoint_bound (n o e : ℕ) (hn : n ∈ ({3, 15, 21} : Finset ℕ))
    (he : Even e)
    (h : (o = e + n ∧ o.totient = e.totient + n.totient) ∨
      (e = o + n ∧ e.totient = o.totient + n.totient)) :
    2 * o.totient ≤ o + 3 := by
  obtain ⟨b, hb⟩ := he
  have hmul : e = b * 2 := by omega
  have hbound := totient_multiple_le 2 b
  rw [← hmul, Nat.totient_two, mul_one] at hbound
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  have h3 : Nat.totient 3 = 2 := by decide
  have h15 : Nat.totient 15 = 8 := by decide
  have h21 : Nat.totient 21 = 12 := by decide
  rcases hn with rfl | rfl | rfl <;> simp only [h3, h15, h21] at h <;> omega

theorem endpoint_bound_at_three (n o e : ℕ) (hn : n ∈ ({3, 15, 21} : Finset ℕ))
    (he : 6 ∣ e)
    (h : (o = e + n ∧ o.totient = e.totient + n.totient) ∨
      (e = o + n ∧ e.totient = o.totient + n.totient)) :
    3 * o.totient ≤ o + 15 := by
  obtain ⟨b, hb⟩ := he
  have hbound := totient_multiple_le 6 b
  rw [Nat.mul_comm b 6, ← hb, show Nat.totient 6 = 2 by decide] at hbound
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  have h3 : Nat.totient 3 = 2 := by decide
  have h15 : Nat.totient 15 = 8 := by decide
  have h21 : Nat.totient 21 = 12 := by decide
  rcases hn with rfl | rfl | rfl <;> simp only [h3, h15, h21] at h <;> omega

theorem six_factors (s : Finset ℕ) (hs : s.card ≤ 6)
    (hpr : ∀ q ∈ s, q.Prime ∧ 5 ≤ q) :
    (829440 / 1616615 : ℚ) ≤ ∏ q ∈ s, (1 - (q : ℚ)⁻¹) := by
  let w : Finset ℕ := {5, 7, 11, 13, 17, 19}
  let f := fun q : ℕ => 1 - (q : ℚ)⁻¹
  have hb : (829440 / 1616615 : ℚ) = ∏ q ∈ w, f q := by
    norm_num [w, f, Finset.prod_insert]
  have hw : w.card = 6 := by decide
  have hmono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : f a ≤ f b := by
    dsimp [f]
    exact sub_le_sub_left (inv_anti₀ (by exact_mod_cast ha) (by exact_mod_cast hab)) 1
  have hpos {p : ℕ} (hp : 0 < p) : 0 ≤ f p := by
    have := hmono (a := 1) (b := p) (by decide) hp
    simpa [f] using this
  have hcut : f 19 ≤ 1 := by norm_num [f]
  have hsmall {q : ℕ} (hq : q ∈ w) : 0 < q ∧ q ≤ 19 := by
    simp only [w, Finset.mem_insert, Finset.mem_singleton] at hq
    omega
  have hlarge {q : ℕ} (hq : q ∈ s \ w) : 19 ≤ q := by
    obtain ⟨hqs, hnw⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hprime, h5⟩ := hpr q hqs
    by_contra! h
    interval_cases q <;> norm_num [w] at *
  have hd : (s \ w).card ≤ (w \ s).card :=
    Finset.card_sdiff_le_card_sdiff_iff.mpr (by omega)
  have hdiff : (∏ q ∈ w \ s, f q) ≤ ∏ q ∈ s \ w, f q := calc
    _ ≤ ∏ _q ∈ w \ s, f 19 := Finset.prod_le_prod
      (fun _ h => hpos (hsmall (Finset.mem_sdiff.mp h).1).1)
      (fun _ h => hmono (hsmall (Finset.mem_sdiff.mp h).1).1 (hsmall (Finset.mem_sdiff.mp h).1).2)
    _ = (f 19) ^ (w \ s).card := by simp
    _ ≤ (f 19) ^ (s \ w).card := pow_le_pow_of_le_one (hpos (by decide)) hcut hd
    _ = ∏ _q ∈ s \ w, f 19 := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => hpos (by decide))
      (fun _ h => hmono (by decide) (hlarge h))
  rw [hb, ← Finset.prod_inter_mul_prod_sdiff w s f]
  change _ ≤ ∏ q ∈ s, f q
  rw [← Finset.prod_inter_mul_prod_sdiff s w f, Finset.inter_comm s w]
  exact mul_le_mul_of_nonneg_left hdiff
    (Finset.prod_nonneg fun _ h => hpos (hsmall (Finset.mem_inter.mp h).1).1)

theorem seven_odd_primes (n o e : ℕ) (hn : n ∈ ({3, 15, 21} : Finset ℕ))
    (ho : Odd o) (he : Even e) (hsize : 600 < o)
    (h : (o = e + n ∧ o.totient = e.totient + n.totient) ∨
      (e = o + n ∧ e.totient = o.totient + n.totient)) :
    7 ≤ (o.primeFactors.erase 3).card := by
  by_contra! hs
  have hprod := six_factors (o.primeFactors.erase 3) (by omega) (by
    intro q hq
    obtain ⟨h3, hmem⟩ := Finset.mem_erase.mp hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hmem
    refine ⟨hp, ?_⟩
    have h2 := ho.not_two_dvd_nat
    by_contra! hlt
    interval_cases q <;> norm_num at *
    omega)
  have hphi := Nat.totient_eq_mul_prod_factors o
  have hsizeQ : (600 : ℚ) < o := by exact_mod_cast hsize
  by_cases h3 : 3 ∈ o.primeFactors
  · rw [← Finset.mul_prod_erase o.primeFactors (fun p => 1 - (p : ℚ)⁻¹) h3] at hphi
    have hd := (Nat.mem_primeFactors.mp h3).2
    have h6 : 6 ∣ e := by
      have ha := he.two_dvd
      have hb : 3 ∣ n := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl | rfl <;> decide
      omega
    have hbound : 3 * (o.totient : ℚ) ≤ o + 15 := by
      exact_mod_cast endpoint_bound_at_three n o e hn h6 h
    nlinarith [mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (o : ℚ))]
  · rw [Finset.erase_eq_of_notMem h3] at hprod
    have hbound : 2 * (o.totient : ℚ) ≤ o + 3 := by
      exact_mod_cast odd_endpoint_bound n o e hn he h
    nlinarith [mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (o : ℚ))]

lemma two_pow_card_dvd (o : ℕ) (ho : Odd o) (s : Finset ℕ) (hs : s ⊆ o.primeFactors) :
    2 ^ s.card ∣ o.totient := by
  rw [Nat.totient_eq_div_primeFactors_mul]
  apply Dvd.dvd.mul_left
  refine (show 2 ^ s.card ∣ ∏ q ∈ s, (q - 1) from ?_).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ hs)
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro q hq
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp (hs hq)
  rcases hp.eq_two_or_odd with rfl | hp
  · exact absurd hd ho.not_two_dvd_nat
  · omega

lemma even_endpoint (e : ℕ) (he : Even e) (he0 : e ≠ 0) :
    ∃ a u : ℕ, Odd u ∧ e = 2 ^ (a + 1) * u ∧ e.totient = 2 ^ a * u.totient := by
  obtain ⟨t, u, hu, h⟩ := Nat.exists_eq_two_pow_mul_odd he0
  cases t with
  | zero =>
    simp only [pow_zero, one_mul] at h
    exact absurd (h ▸ he) (Nat.not_even_iff_odd.mpr hu)
  | succ a =>
    refine ⟨a, u, hu, h, ?_⟩
    have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hu.not_two_dvd_nat).pow_left (a + 1)
    rw [h, Nat.totient_mul hc, Nat.totient_prime_pow_succ Nat.prime_two]
    simp

lemma even_factor_budget (a u o n : ℕ) (hu : Odd u) (hn : n ∈ ({3, 15, 21} : Finset ℕ))
    (ho : 128 ∣ o.totient)
    (h : o.totient = 2 ^ a * u.totient + n.totient ∨ 2 ^ a * u.totient = o.totient + n.totient) :
    2 ^ (a + u.primeFactors.card) ∣ n.totient := by
  have hd : 2 ^ (a + u.primeFactors.card) ∣ 2 ^ a * u.totient := by
    rw [pow_add]
    exact Nat.mul_dvd_mul_left _ (two_pow_card_dvd u hu _ (Finset.Subset.rfl))
  have hsmall : ¬ 128 ∣ n.totient := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  have he : a + u.primeFactors.card ≤ 7 := by
    by_contra! hn
    have h128 : 128 ∣ 2 ^ a * u.totient :=
      (pow_dvd_pow 2 (show 7 ≤ a + u.primeFactors.card by omega)).trans hd
    omega
  have ho' : 2 ^ (a + u.primeFactors.card) ∣ o.totient := (pow_dvd_pow 2 he).trans ho
  rcases h with h | h
  · exact (Nat.dvd_add_right hd).mp (h ▸ ho')
  · exact (Nat.dvd_add_right ho').mp (h ▸ hd)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
lemma finite_part (n k : ℕ) (hn : n ∈ ({3, 15, 21} : Finset ℕ)) (hk : 0 < k)
    (hs : k ≤ 600) : (k + n).totient ≠ n.totient + k.totient := by
  let f := fun m : ℕ => (m / ∏ q ∈ m.primeFactors, q) * ∏ q ∈ m.primeFactors, (q - 1)
  have hf (m : ℕ) : m.totient = f m := Nat.totient_eq_div_primeFactors_mul m
  have table : ∀ j : Fin 600, let x := j.val + 1
      f (x + 3) ≠ 2 + f x ∧ f (x + 15) ≠ 8 + f x ∧ f (x + 21) ≠ 12 + f x := by
    decide +kernel
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have row := table ⟨k, by omega⟩
  dsimp only at row
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · simpa only [show Nat.totient 3 = 2 by decide, hf] using row.1
  · simpa only [show Nat.totient 15 = 8 by decide, hf] using row.2.1
  · simpa only [show Nat.totient 21 = 12 by decide, hf] using row.2.2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066426.main := by
  intro h1 h2 n hn
  rintro ⟨k, hk, heq⟩
  change (n + k).totient = n.totient + k.totient at heq
  have heq' : (k + n).totient = k.totient + n.totient := by
    simpa only [Nat.add_comm] using heq
  by_cases hs : k ≤ 600
  · exact finite_part n k hn hk hs (by simpa only [Nat.add_comm k n] using heq)
  have exclude (o e : ℕ) (ho : Odd o) (he : Even e) (he0 : 0 < e) (hsize : 600 < o)
      (h : (o = e + n ∧ o.totient = e.totient + n.totient) ∨
        (e = o + n ∧ e.totient = o.totient + n.totient)) : False := by
    have hcard := seven_odd_primes n o e hn ho he hsize h
    have h128 : 128 ∣ o.totient := (pow_dvd_pow 2 hcard).trans
      (two_pow_card_dvd o ho (o.primeFactors.erase 3) (Finset.erase_subset _ _))
    obtain ⟨a, u, hu, hform, hphi⟩ := even_endpoint e he he0.ne'
    have hb := even_factor_budget a u o n hu hn h128 (by
      rw [← hphi]
      exact h.imp And.right And.right)
    rcases h with ⟨heqn, ht⟩ | ⟨heqn, ht⟩
    · rw [hform] at heqn
      rw [hphi] at ht
      exact h1 n hn a u o hu ho hb hcard (ht ▸ h128) heqn ht
    · have hn128 : n.totient < 128 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl | rfl <;> decide
      have hm : (2 ^ a * u.totient) % 128 = n.totient := by
        rw [← hphi, ht]
        omega
      rw [hform] at heqn
      rw [hphi] at ht
      exact h2 n hn a u o hu ho hb hcard hm heqn ht
  have hno : Odd n := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  rcases Nat.even_or_odd k with he | ho
  · exact exclude (k + n) k (he.add_odd hno) he hk (by omega) (Or.inl ⟨rfl, heq'⟩)
  · exact exclude k (k + n) ho (ho.add_odd hno) (by omega) (by omega) (Or.inr ⟨rfl, heq'⟩)

end OMA.R_oeis_a066426_R2
