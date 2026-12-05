import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6

/-!
A repeated odd prime must occur twice in the product of the unitary divisor sums
of the prime powers. If it occurs twice in one factor, the multiplicative order
modulo its square gives either an exponent divisible by that prime or a
Wieferich congruence. Otherwise two distinct factors share the prime.
-/

-- Credit: @bennybuoy
-- Prime-square product and order arguments adapted from @cbastean.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1

/-- An odd prime divisor of a component sum also divides its exponent.
Coprimality at the seed forces the component base to be odd. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ r ∈ n.primeFactors, r ≠ 2 →
      q ∣ 1 + r ^ n.factorization r → q ∣ n.factorization r → padicValNat 2 n ≤ A

/-- A prime divisor of one component sum satisfies the Wieferich congruence
for that component base. This includes the base two. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ r ∈ n.primeFactors,
      q ∣ 1 + r ^ n.factorization r → r ^ (q - 1) ≡ 1 [MOD q ^ 2] → padicValNat 2 n ≤ A

/-- Two different prime-power components contribute the same odd prime. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, r ≠ s →
      q ∣ Nat.gcd (1 + r ^ n.factorization r) (1 + s ^ n.factorization s) → padicValNat 2 n ≤ A

open Finset

/-- A repeated prime in a product comes from a single square or a collision of two sources. -/
theorem square_dvd_prod_iff {ι : Type*} [DecidableEq ι] (T : Finset ι) (f : ι → ℕ)
    {p : ℕ} (hp : p.Prime) :
    p^2 ∣ ∏ r ∈ T, f r ↔
    (∃ r ∈ T, p^2 ∣ f r) ∨
    (∃ r ∈ T, ∃ s ∈ T, r ≠ s ∧ p ∣ Nat.gcd (f r) (f s)) := by
  classical
  constructor
  · induction T using Finset.induction_on with
    | empty =>
      intro h
      simp only [prod_empty] at h
      exact False.elim (hp.not_dvd_one ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h))
    | @insert r T hr ih =>
      rw [prod_insert hr]
      intro h
      by_cases hx : p ∣ f r
      · by_cases hy : p ∣ ∏ s ∈ T, f s
        · obtain ⟨s, hs, hys⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hy
          exact Or.inr ⟨r, mem_insert_self _ _, s, mem_insert_of_mem hs,
            (by rintro rfl; exact hr hs), Nat.dvd_gcd hx hys⟩
        · exact Or.inl ⟨r, mem_insert_self _ _,
            ((hp.coprime_iff_not_dvd.mpr hy).pow_left 2).dvd_of_dvd_mul_right h⟩
      · have hrest := ((hp.coprime_iff_not_dvd.mpr hx).pow_left 2).dvd_of_dvd_mul_left h
        rcases ih hrest with ⟨s,hs,hd⟩ | ⟨s,hs,t,ht,hst,hd⟩
        · exact Or.inl ⟨s,mem_insert_of_mem hs,hd⟩
        · exact Or.inr ⟨s,mem_insert_of_mem hs,t,mem_insert_of_mem ht,hst,hd⟩
  · rintro (⟨r,hr,hd⟩ | ⟨r,hr,s,hs,hrs,hd⟩)
    · exact hd.trans (Finset.dvd_prod_of_mem f hr)
    · rw [← Finset.mul_prod_erase T f hr, pow_two]
      exact Nat.mul_dvd_mul (hd.trans (Nat.gcd_dvd_left _ _))
        ((hd.trans (Nat.gcd_dvd_right _ _)).trans (Finset.dvd_prod_of_mem f (mem_erase.mpr ⟨hrs.symm,hs⟩)))

/-- Unless the source exponent absorbs p, a single-source square is a base-r
Wieferich congruence. This holds at every odd prime and every positive exponent. -/
theorem exponent_or_wieferich {p r e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (he : e ≠ 0)
    (h : p^2 ∣ 1+r^e) : p ∣ e ∨ r^(p-1) ≡ 1 [MOD p^2] := by
  by_cases hpe : p ∣ e
  · exact Or.inl hpe
  right
  let _ : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hzero := (ZMod.natCast_eq_zero_iff (1+r^e) (p^2)).mpr h
  push_cast at hzero
  have hneg : (r : ZMod (p^2))^e = -1 := by linear_combination hzero
  have hr := (isUnit_pow_iff he).mp (show IsUnit ((r : ZMod (p^2))^e) by rw [hneg]; exact isUnit_one.neg)
  obtain ⟨u,hu⟩ := hr
  have ho : orderOf u ∣ 2*e := by
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    push_cast
    rw [hu, Nat.mul_comm 2 e, pow_mul, hneg]
    norm_num
  have hoc : (orderOf u).Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hp.dvd_mul.mp (hd.trans ho) with hd | hd
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    · exact hpe hd
  have hcard := orderOf_dvd_card (x := u)
  have ht : (p^2).totient = p*(p-1) := by simpa using Nat.totient_prime_pow_succ hp 1
  rw [ZMod.card_units_eq_totient, ht] at hcard
  have hpow := orderOf_dvd_iff_pow_eq_one.mp (hoc.dvd_of_dvd_mul_left hcard)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [← hu]
  exact congrArg Units.val hpow

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max (max A B) C, ?_⟩
  intro n hn hsq hcop
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨q, hq, hqq⟩ := hsq
  have hfac := Nat.factorization_def n Nat.prime_two
  have hq2 : q ≠ 2 := by
    rintro rfl
    apply Nat.not_dvd_ordCompl Nat.prime_two hn.2.ne'
    rw [hfac]
    exact (dvd_mul_right _ _).trans hqq
  have hqn : q ^ 2 ∣ n := by
    rw [pow_two]
    exact hqq.trans (Nat.div_dvd_of_dvd pow_padicValNat_dvd)
  have hprod : q ^ 2 ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact hqn.trans (dvd_mul_left _ _)
  rcases (square_dvd_prod_iff _ _ hq).mp hprod with ⟨r, hr, hsq⟩ | ⟨r, hr, s, hs, hrs, hg⟩
  · have he := (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hr)
        hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)).ne'
    have hd := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hsq
    rcases exponent_or_wieferich hq hq2 he hsq with hqe | hw
    · have hr2 : r ≠ 2 := by
        rintro rfl
        rw [hfac] at hd hqe
        apply hq.not_dvd_one
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd hqe (by simpa [add_comm] using hd)
      exact (hA n hn hcop q hq hq2 r hr hr2 hd hqe).trans
        ((le_max_left A B).trans (le_max_left _ C))
    · exact (hB n hn hcop q hq hq2 r hr hd hw).trans
        ((le_max_right A B).trans (le_max_left _ C))
  · exact (hC n hn hcop q hq hq2 r hr s hs hrs hg).trans (le_max_right _ C)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1
