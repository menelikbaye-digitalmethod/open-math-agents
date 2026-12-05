import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1

/-!
# Outside-denominator squarefreeness and Fermat vs. composite exponent split

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.H2` (finiteness of admissible
exponents `a` for stripped residual balance equations with a composite odd
denominator `d`) by proving four unconditional arithmetic theorems inside `main`:

1. Exact `2`-adic balance: `∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k`.
2. Outside-`d` seed squarefreeness and source property: every prime `q ∣ 2 ^ a + 1`
   with `¬ q ∣ d` must lie in `T`, satisfy `(2 ^ a + 1).factorization q = 1`, and
   divide `1 + p` for no `p ∈ T`.
3. Fermat-exponent full absorption (`ordCompl[2] a = 1`, `d ≤ a`): by the exact
   `2`-adic order congruence `2 * a ∣ q - 1`, every prime factor of `2 ^ a + 1`
   exceeds `d`, forcing `Nat.Coprime (2 ^ a + 1) d` and the exact squarefree
   factorization `2 ^ a + 1 = ∏ q ∈ T.filter (fun q => q ∣ 2 ^ a + 1), q` (`H1`).
4. Composite-exponent Fermat factor (`1 < ordCompl[2] a`): the Fermat number
   `F = 2 ^ (2 ^ a.factorization 2) + 1` strictly divides `2 ^ a + 1` (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2

open scoped BigOperators Classical

/-- Finiteness of Fermat-exponent solutions (`ordCompl[2] a = 1`) where `2 ^ a + 1`
is coprime to `d`, squarefree, and equals the product of the seed-root primes in `T`. -/
def H1 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    2 ≤ d.primeFactors.card →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    {a : ℕ | max 5 k ≤ a ∧ d ≤ a ∧ ordCompl[2] a = 1 ∧ Nat.Coprime (2 ^ a + 1) d ∧
      ∃ T : Finset ℕ,
        (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
        (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) ∧
        (∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k) ∧
        2 ^ a + 1 = ∏ q ∈ T.filter (fun q => q ∣ 2 ^ a + 1), q ∧
        (∀ q ∈ T, q ∣ 2 ^ a + 1 → ∀ p ∈ T, ¬ q ∣ 1 + p)}.Finite

/-- Finiteness of composite-exponent solutions (`1 < ordCompl[2] a`) where the Fermat
number `2 ^ (2 ^ a.factorization 2) + 1` strictly divides `2 ^ a + 1`, carrying
exact 2-adic balance and outside-`d` squarefreeness of `2 ^ a + 1`. -/
def H2 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    2 ≤ d.primeFactors.card →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    {a : ℕ | max 5 k ≤ a ∧ d ≤ a ∧ 1 < ordCompl[2] a ∧
      2 ^ (2 ^ a.factorization 2) + 1 ∣ 2 ^ a + 1 ∧
      2 ^ (2 ^ a.factorization 2) + 1 < 2 ^ a + 1 ∧
      ∃ T : Finset ℕ,
        (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
        (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) ∧
        (∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k) ∧
        (∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → ¬ q ∣ d →
          q ∈ T ∧ (2 ^ a + 1).factorization q = 1 ∧ ∀ p ∈ T, ¬ q ∣ 1 + p)}.Finite

lemma two_adic_balance {a d k : ℕ} {T : Finset ℕ} (ha : 0 < a) (hd : Odd d)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p)) :
    ∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k := by
  have h2a_odd : ¬ 2 ∣ 2 ^ a + 1 := by
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
    intro h
    have : 2 ∣ 1 := (Nat.dvd_add_iff_right h2).mpr h
    omega
  have h2d : ¬ 2 ∣ d := by obtain ⟨m, hm⟩ := hd; omega
  have h2T : ¬ 2 ∣ ∏ p ∈ T, p := by
    intro h
    obtain ⟨p, hpT, h2p⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp h
    have hp2 : p = 2 := ((hT p hpT).1.dvd_iff_eq Nat.prime_two.ne_one).mp h2p
    exact (hT p hpT).2.1 hp2
  have hprod1_ne0 : (∏ p ∈ T, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hprodT_ne0 : (∏ p ∈ T, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  have hval := congrArg (fun n : ℕ => n.factorization 2) hbal
  rw [Nat.factorization_mul (by omega) hprod1_ne0,
    Nat.factorization_mul (mul_ne_zero (Nat.two_pow_pos _).ne' hd.pos.ne') hprodT_ne0,
    Nat.factorization_mul (Nat.two_pow_pos _).ne' hd.pos.ne',
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2a_odd,
    Nat.factorization_eq_zero_of_not_dvd h2d,
    Nat.factorization_eq_zero_of_not_dvd h2T,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply] at hval
  omega

lemma seed_outside_d_anatomy {a d k q : ℕ} {T : Finset ℕ} (ha : 0 < a) (hd0 : d ≠ 0)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p))
    (hq : q.Prime) (hq_seed : q ∣ 2 ^ a + 1) (hq_nd : ¬ q ∣ d) :
    q ∈ T ∧ (2 ^ a + 1).factorization q = 1 ∧ ∀ p ∈ T, ¬ q ∣ 1 + p := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
    have : 2 ∣ 1 := (Nat.dvd_add_iff_right h2).mpr hq_seed
    omega
  have hq_not_pow2 : ¬ q ∣ 2 ^ (a + 1 - k) := by
    intro h
    have hq2' : q ∣ 2 := hq.dvd_of_dvd_pow h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2')
  have hq_rhs : q ∣ 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_left hq_seed _
  have hq_prodT : q ∣ ∏ p ∈ T, p := by
    rcases hq.dvd_mul.mp hq_rhs with hleft | hright
    · rcases hq.dvd_mul.mp hleft with h2p | hd'
      · exact absurd h2p hq_not_pow2
      · exact absurd hd' hq_nd
    · exact hright
  have hqT : q ∈ T := by
    obtain ⟨p, hpT, hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hq_prodT
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq (hT p hpT).1).mp hqp
    exact heq ▸ hpT
  have hprod1_ne0 : (∏ p ∈ T, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hprodT_ne0 : (∏ p ∈ T, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  have h2a1_ne0 : 2 ^ a + 1 ≠ 0 := Nat.succ_ne_zero _
  have hval := congrArg (fun n : ℕ => n.factorization q) hbal
  rw [Nat.factorization_mul h2a1_ne0 hprod1_ne0,
    Nat.factorization_mul (mul_ne_zero (Nat.two_pow_pos _).ne' hd0) hprodT_ne0,
    Nat.factorization_mul (Nat.two_pow_pos _).ne' hd0,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hq_not_pow2,
    Nat.factorization_eq_zero_of_not_dvd hq_nd,
    Nat.factorization_prod (fun _ _ => by omega),
    Nat.factorization_prod (fun p hp => (hT p hp).1.ne_zero),
    Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at hval
  have hrhs_sum : ∑ p ∈ T, p.factorization q = 1 := by
    have hterm : ∀ p ∈ T, p.factorization q = if p = q then 1 else 0 := by
      intro p hp
      by_cases hpq : p = q
      · subst hpq; simp [hq.factorization_self]
      · rw [if_neg hpq]
        exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
          hpq ((Nat.prime_dvd_prime_iff_eq hq (hT p hp).1).mp hd).symm)
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' T q, if_pos hqT]
  rw [hrhs_sum, zero_add, zero_add] at hval
  have hseed_ge1 : 1 ≤ (2 ^ a + 1).factorization q :=
    (hq.pow_dvd_iff_le_factorization h2a1_ne0).mp (by simpa using hq_seed)
  have hseed_eq1 : (2 ^ a + 1).factorization q = 1 := by omega
  have hsum_zero : ∑ p ∈ T, (1 + p).factorization q = 0 := by omega
  have hnot_shift : ∀ p ∈ T, ¬ q ∣ 1 + p := by
    intro p hpT hqp
    have hge1 : 1 ≤ (1 + p).factorization q :=
      (hq.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hqp)
    have hle0 : (1 + p).factorization q ≤ ∑ x ∈ T, (1 + x).factorization q :=
      Finset.single_le_sum (f := fun x => (1 + x).factorization q) (fun _ _ => Nat.zero_le _) hpT
    omega
  exact ⟨hqT, hseed_eq1, hnot_shift⟩

lemma seed_two_adic_congr {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a ≠ 0)
    (hdvd : p ∣ 2 ^ a + 1) : 2 ^ (a.factorization 2 + 1) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h2a_mod : (2 : ZMod p) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    linear_combination h0
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) h2dvd
    omega
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    apply h2_ne0
    linear_combination -h
  let d := orderOf (2 : ZMod p)
  have hd_dvd_2a : d ∣ 2 * a := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, h2a_mod]
    norm_num
  have hd_not_dvd_a : ¬ d ∣ a := by
    intro hda
    have h1 : (2 : ZMod p) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hda
    exact hneg1_ne1 (h2a_mod.symm.trans h1)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_2a (by omega)
  have hd_dvd_pm1 : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2_ne0
  have hd_val_ge : a.factorization 2 + 1 ≤ d.factorization 2 := by
    by_contra! hlt
    have hle : d.factorization 2 ≤ a.factorization 2 := by omega
    apply hd_not_dvd_a
    rw [← Nat.factorization_le_iff_dvd hd_pos.ne' ha]
    intro r
    by_cases hr2 : r = 2
    · subst hr2; exact hle
    · have h := (Nat.factorization_le_iff_dvd hd_pos.ne' (by omega)).mpr hd_dvd_2a r
      rw [Nat.factorization_mul (by decide) ha, Finsupp.add_apply,
        Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hr2), zero_add] at h
      exact h
  exact ((Nat.prime_two.pow_dvd_iff_le_factorization hd_pos.ne').mpr hd_val_ge).trans hd_dvd_pm1

lemma add_one_dvd_pow_odd_add_one (x j : ℕ) : x + 1 ∣ x ^ (2 * j + 1) + 1 := by
  rw [← Int.natCast_dvd_natCast]
  push_cast
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : (x : ℤ) ^ (2 * (j + 1) + 1) + 1 =
        (x : ℤ) ^ 2 * ((x : ℤ) ^ (2 * j + 1) + 1) - ((x : ℤ) + 1) * ((x : ℤ) - 1) := by ring
    rw [hstep]
    exact dvd_sub (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

lemma fermat_factor_strict_dvd {a : ℕ} (ha : 0 < a) (hm : 1 < ordCompl[2] a) :
    2 ^ (2 ^ a.factorization 2) + 1 ∣ 2 ^ a + 1 ∧
      2 ^ (2 ^ a.factorization 2) + 1 < 2 ^ a + 1 := by
  let e := 2 ^ a.factorization 2
  let m := ordCompl[2] a
  have hem : e * m = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra h
    exact Nat.not_dvd_ordCompl Nat.prime_two ha.ne' (by omega)
  obtain ⟨j, hj⟩ := hm_odd
  have hdvd : 2 ^ e + 1 ∣ 2 ^ a + 1 := by
    rw [← hem, pow_mul, hj]
    exact add_one_dvd_pow_odd_add_one (2 ^ e) j
  have hlt : 2 ^ e + 1 < 2 ^ a + 1 := by
    have he_pos : 0 < e := Nat.two_pow_pos _
    have he_lt_a : e < a := by
      rw [← hem]
      exact lt_mul_of_one_lt_right he_pos hm
    have hpow := Nat.pow_lt_pow_right (by decide : 1 < 2) he_lt_a
    omega
  exact ⟨hdvd, hlt⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 d k hd hd1 hdk hk2d hpf hnograham
  have hfin1 := h1 d k hd hd1 hdk hk2d hpf hnograham
  have hfin2 := h2 d k hd hd1 hdk hk2d hpf hnograham
  have hsub : {a : ℕ | max 5 k ≤ a ∧ ∃ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p)} ⊆
      Set.Iio d ∪
      ({a : ℕ | max 5 k ≤ a ∧ d ≤ a ∧ ordCompl[2] a = 1 ∧ Nat.Coprime (2 ^ a + 1) d ∧
        ∃ T : Finset ℕ,
          (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
          (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) ∧
          (∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k) ∧
          2 ^ a + 1 = ∏ q ∈ T.filter (fun q => q ∣ 2 ^ a + 1), q ∧
          (∀ q ∈ T, q ∣ 2 ^ a + 1 → ∀ p ∈ T, ¬ q ∣ 1 + p)} ∪
       {a : ℕ | max 5 k ≤ a ∧ d ≤ a ∧ 1 < ordCompl[2] a ∧
        2 ^ (2 ^ a.factorization 2) + 1 ∣ 2 ^ a + 1 ∧
        2 ^ (2 ^ a.factorization 2) + 1 < 2 ^ a + 1 ∧
        ∃ T : Finset ℕ,
          (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
          (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) ∧
          (∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k) ∧
          (∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → ¬ q ∣ d →
            q ∈ T ∧ (2 ^ a + 1).factorization q = 1 ∧ ∀ p ∈ T, ¬ q ∣ 1 + p)}) := by
    intro a ha_mem
    obtain ⟨ha_ge, T, hT, hbal⟩ := ha_mem
    by_cases had : a < d
    · exact Or.inl had
    right
    have hda : d ≤ a := by omega
    have ha_pos : 0 < a := by omega
    have h2bal : ∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k :=
      two_adic_balance ha_pos hd hT hbal
    have hanat : ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → ¬ q ∣ d →
        q ∈ T ∧ (2 ^ a + 1).factorization q = 1 ∧ ∀ p ∈ T, ¬ q ∣ 1 + p :=
      fun q hq hqs hqd => seed_outside_d_anatomy ha_pos hd.pos.ne' hT hbal hq hqs hqd
    have hoc_pos : 0 < ordCompl[2] a := Nat.pos_of_ne_zero (Nat.ordCompl_pos 2 ha_pos.ne').ne'
    by_cases hoc1 : ordCompl[2] a = 1
    · left
      have h2a_eq : 2 ^ a.factorization 2 = a := by
        have h := Nat.ordProj_mul_ordCompl_eq_self a 2
        rw [hoc1, mul_one] at h
        exact h
      have hpf_nd : ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → ¬ q ∣ d := by
        intro q hq hqs hqd
        have hq2 : q ≠ 2 := by
          rintro rfl
          have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha_pos.ne'
          have : 2 ∣ 1 := (Nat.dvd_add_iff_right h2).mpr hqs
          omega
        have hcongr := seed_two_adic_congr hq hq2 ha_pos.ne' hqs
        rw [pow_succ, h2a_eq] at hcongr
        have hq3 : 3 ≤ q := by have := hq.two_le; omega
        have hle1 : a * 2 ≤ q - 1 := Nat.le_of_dvd (by omega) hcongr
        have hle2 : q ≤ d := Nat.le_of_dvd hd.pos hqd
        omega
      have hcop : Nat.Coprime (2 ^ a + 1) d :=
        Nat.coprime_of_dvd fun q hq hqs hqd => hpf_nd q hq hqs hqd
      have hfilt_eq : T.filter (fun q => q ∣ 2 ^ a + 1) = (2 ^ a + 1).primeFactors := by
        ext q
        simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, not_false_eq_true, and_true]
        constructor
        · rintro ⟨hqT, hqs⟩
          exact ⟨(hT q hqT).1, hqs⟩
        · rintro ⟨hq, hqs⟩
          exact ⟨(hanat q hq hqs (hpf_nd q hq hqs)).1, hqs⟩
      have hprod_eq : 2 ^ a + 1 = ∏ q ∈ T.filter (fun q => q ∣ 2 ^ a + 1), q := by
        rw [hfilt_eq]
        have hself := Nat.prod_factorization_pow_eq_self (show 2 ^ a + 1 ≠ 0 from Nat.succ_ne_zero _)
        rw [Finsupp.prod, Nat.support_factorization] at hself
        refine hself.symm.trans (Finset.prod_congr rfl fun q hqpf => ?_)
        have hq := Nat.prime_of_mem_primeFactors hqpf
        have hqs := Nat.dvd_of_mem_primeFactors hqpf
        rw [(hanat q hq hqs (hpf_nd q hq hqs)).2.1, pow_one]
      have hnot_sh : ∀ q ∈ T, q ∣ 2 ^ a + 1 → ∀ p ∈ T, ¬ q ∣ 1 + p := by
        intro q hqT hqs
        exact (hanat q (hT q hqT).1 hqs (hT q hqT).2.2).2.2
      exact ⟨ha_ge, hda, hoc1, hcop, T, hT, hbal, h2bal, hprod_eq, hnot_sh⟩
    · right
      have hoc_gt1 : 1 < ordCompl[2] a := by omega
      obtain ⟨hFdvd, hFlt⟩ := fermat_factor_strict_dvd ha_pos hoc_gt1
      exact ⟨ha_ge, hda, hoc_gt1, hFdvd, hFlt, T, hT, hbal, h2bal, hanat⟩
  exact ((Set.finite_lt_nat d).union (hfin1.union hfin2)).subset hsub

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2
