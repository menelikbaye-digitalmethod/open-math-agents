import OMAStatements.S_oeis_a357741

-- Credit: @DanielZagaynov

/-!
Lucas A. Brown reported the seventeen terms below 8,040,423,200,947 in OEIS
A357741. The finite range in H2 ends earlier, at a convenient overlap with
the estimates for the sum of prime counts in H1. Each semiprime is counted
once by ordering its two prime factors, including equal factors.

For a product of two primes, any factorization with both factors greater than
one has two prime factors. Thus if a semiprime in the upper range were
divisible by its rank, the quotient would be a prime strictly between 7 and 11.
-/

namespace OMA.R_oeis_a357741_R1

open OMA.S_oeis_a357741

/-- With the factors sorted, the first factor is the least prime divisor. -/
private theorem first_le_of_prime_dvd_product {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≤ q)
    (h : r ∣ p * q) : p ≤ r := by
  rcases hr.dvd_mul.mp h with h | h
  · rcases (Nat.dvd_prime hp).mp h with e | e
    · exact (hr.ne_one e).elim
    · omega
  · rcases (Nat.dvd_prime hq).mp h with e | e
    · exact (hr.ne_one e).elim
    · omega

/-- Count each semiprime at most `x` once, using its ordered pair of prime factors. -/
theorem semiprimeIndex_eq_prime_pair_sum (x : ℕ) :
    semiprimeIndex x =
      ∑ p ∈ (Finset.Icc 2 x.sqrt).filter Nat.Prime,
        ((Finset.Icc p (x / p)).filter Nat.Prime).card := by
  classical
  let P := (Finset.Icc 2 x.sqrt).filter Nat.Prime
  let Q := fun p => (Finset.Icc p (x / p)).filter Nat.Prime
  let pairs : Finset (Σ _ : ℕ, ℕ) := P.sigma Q
  let value : (Σ _ : ℕ, ℕ) → ℕ := fun t => t.1 * t.2
  have mem_pairs (p q : ℕ) : (⟨p, q⟩ : Σ _ : ℕ, ℕ) ∈ pairs ↔
      p.Prime ∧ q.Prime ∧ p ≤ q ∧ p * q ≤ x := by
    simp only [pairs, P, Q, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hp⟩, ⟨⟨hpq, hqmax⟩, hq⟩⟩
      exact ⟨hp, hq, hpq, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hqmax⟩
    · rintro ⟨hp, hq, hpq, hmax⟩
      exact ⟨⟨⟨hp.two_le, Nat.le_sqrt.mpr ((Nat.mul_le_mul_left p hpq).trans hmax)⟩, hp⟩,
        ⟨⟨hpq, (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hmax)⟩, hq⟩⟩
  have image_eq : {n : ℕ | n ≤ x ∧ IsSemiprime n} = ↑(pairs.image value) := by
    ext n
    change (n ≤ x ∧ IsSemiprime n) ↔ n ∈ pairs.image value
    constructor
    · rintro ⟨hn, p, q, hp, hq, rfl⟩
      rcases le_total p q with h | h
      · exact Finset.mem_image.mpr ⟨⟨p,q⟩, (mem_pairs p q).mpr ⟨hp,hq,h,hn⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨⟨q,p⟩,
          (mem_pairs q p).mpr ⟨hq,hp,h,by simpa [mul_comm] using hn⟩, Nat.mul_comm q p⟩
    · intro hn
      obtain ⟨⟨p,q⟩, hmem, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hp,hq,_,hmax⟩ := (mem_pairs p q).mp hmem
      exact ⟨hmax,p,q,hp,hq,rfl⟩
  have inj : Set.InjOn value ↑pairs := by
    rintro ⟨p,q⟩ hx ⟨r,s⟩ hy heq
    obtain ⟨hp,hq,hpq,_⟩ := (mem_pairs p q).mp hx
    obtain ⟨hr,hs,hrs,_⟩ := (mem_pairs r s).mp hy
    change p * q = r * s at heq
    have hpr : p = r := le_antisymm
      (first_le_of_prime_dvd_product hp hq hr hpq (heq ▸ dvd_mul_right r s))
      (first_le_of_prime_dvd_product hr hs hp hrs (heq ▸ dvd_mul_right p q))
    subst r
    obtain rfl := Nat.mul_left_cancel hp.pos heq
    rfl
  rw [semiprimeIndex, image_eq, Set.ncard_coe_finset, Finset.card_image_iff.mpr inj]
  exact Finset.card_sigma P Q

/-- The exact prime-counting form of the semiprime rank, valid also at small arguments. -/
theorem semiprimeIndex_eq_primeCounting_sum (x : ℕ) :
    semiprimeIndex x =
      ∑ p ∈ (Finset.Icc 2 x.sqrt).filter Nat.Prime,
        ((x / p).primeCounting - (p - 1).primeCounting) := by
  rw [semiprimeIndex_eq_prime_pair_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hpI, hprime⟩ := Finset.mem_filter.mp hp
  have hbound : p ≤ x / p := (Nat.le_div_iff_mul_le hprime.pos).mpr
    (Nat.le_sqrt.mp (Finset.mem_Icc.mp hpI).2)
  let A := (Finset.range (x / p + 1)).filter Nat.Prime
  let B := (Finset.range p).filter Nat.Prime
  have hBA : B ⊆ A := by
    intro q hq
    simp only [A, B, Finset.mem_filter, Finset.mem_range] at hq ⊢
    exact ⟨by omega, hq.2⟩
  have heq : (Finset.Icc p (x / p)).filter Nat.Prime = A \ B := by
    ext q
    by_cases hq : q.Prime <;> simp [A, B, hq]
    omega
  rw [heq, Finset.card_sdiff_of_subset hBA, Nat.primeCounting_sub_one]
  simp only [A, B, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

private theorem primes_of_factorization {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 1 < a) (hb : 1 < b) (h : a * b = p * q) : b.Prime := by
  have divides : p ∣ a * b := h ▸ dvd_mul_right p q
  rcases hp.dvd_mul.mp divides with ⟨t, ht⟩ | ⟨t, ht⟩
  · have htq : t * b = q := mul_left_cancel₀ hp.ne_zero (by simpa [ht, mul_assoc] using h)
    have bd : b ∣ q := ⟨t, by rw [← htq, mul_comm]⟩
    have beq := (hq.eq_one_or_self_of_dvd b bd).resolve_left (by omega)
    simpa only [beq] using hq
  · have hfac : p * (a * t) = p * q := by calc
      p * (a * t) = a * (p * t) := by ac_rfl
      _ = p * q := by simpa [ht] using h
    have htq := mul_left_cancel₀ hp.ne_zero hfac
    have aeq := (hq.eq_one_or_self_of_dvd a ⟨t, htq.symm⟩).resolve_left (by omega)
    have beq : b = p := mul_left_cancel₀ hq.ne_zero (by simpa [aeq, mul_comm] using h)
    simpa only [beq] using hp

private theorem excludes_upper_range {x : ℕ} (large : 10 ^ 12 ≤ x) (hs : IsSemiprime x)
    (bounds : 7 * semiprimeIndex x < x ∧ x < 11 * semiprimeIndex x) : ¬semiprimeIndex x ∣ x := by
  rintro ⟨b, hb⟩
  obtain ⟨p, q, hp, hq, heq⟩ := hs
  let a := semiprimeIndex x
  change x = a * b at hb
  change 7 * a < x ∧ x < 11 * a at bounds
  have ha : 1 < a := by omega
  have seven : 7 < b := by
    by_contra! hh
    have bound := Nat.mul_le_mul_left a hh
    rw [mul_comm a 7] at bound
    omega
  have eleven : b < 11 := by
    by_contra! hh
    have bound := Nat.mul_le_mul_left a hh
    rw [mul_comm a 11] at bound
    omega
  have prime := primes_of_factorization hp hq ha (by omega : 1 < b) (hb.symm.trans heq)
  interval_cases b <;> norm_num at prime

def H1 : Prop :=
  ∀ x : ℕ, 10 ^ 12 ≤ x → x ≤ 10 ^ 17 →
    (let rank := ∑ p ∈ (Finset.Icc 2 x.sqrt).filter Nat.Prime,
      ((x / p).primeCounting - (p - 1).primeCounting)
     7 * rank < x ∧ x < 11 * rank)

def H2 : Prop :=
  ∀ x : ℕ, x ≤ 10 ^ 12 → IsSemiprime x → semiprimeIndex x ∣ x →
    x ∈ ({4, 6, 9, 21, 33, 129, 159, 3066835, 3067195, 3067255, 3067615,
      3067745, 3068045, 44690978227, 44690978647, 44690978983, 44690979529} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357741.main := by
  intro analytic finiteCheck
  let listed : Finset ℕ :=
    {4, 6, 9, 21, 33, 129, 159, 3066835, 3067195, 3067255, 3067615,
      3067745, 3068045, 44690978227, 44690978647, 44690978983, 44690979529}
  have sub : {x : ℕ | x ∈ S ∧ x ≤ 10 ^ 17} ⊆ (listed : Set ℕ) := by
    intro x hx
    obtain ⟨⟨hs, hd⟩, hmax⟩ := hx
    by_cases hsmall : x ≤ 10 ^ 12
    · exact finiteCheck x hsmall hs hd
    · have bounds : 7 * semiprimeIndex x < x ∧ x < 11 * semiprimeIndex x := by
        rw [semiprimeIndex_eq_primeCounting_sum]
        exact analytic x (by omega) hmax
      exact (excludes_upper_range (by omega) hs bounds hd).elim
  exact (Set.ncard_le_ncard sub listed.finite_toSet).trans (by rw [Set.ncard_coe_finset]; decide)

end OMA.R_oeis_a357741_R1
