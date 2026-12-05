import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R1
import Mathlib

/-!
Integer denominator-clearing, Fermat-quotient cancellation, exact 2-adic balance,
Lucas congruence, and semiprime vs multi-factor split for
Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H2.R1.H2:

1. Writing q = a / b with a, b > 0, clearing denominators in
     prod_{p in S} (1 + 1 / p) = q * 2^(2^k) / x
   and using x.primeFactors subset S (with T := S \ x.primeFactors) cancels x = 2^(2^k) + 1
   unconditionally from the RHS:
     b * (prod_{p in x.primeFactors} (p + 1)) * (prod_{p in T} (p + 1)) =
       a * 2^(2^k) * (prod_{p in T} p).
2. Since x is composite, 5 <= k unconditionally (F_0..F_4 are prime).
   Lucas divisibility 2^(k + 2) | p - 1 holds for every p in x.primeFactors, giving
   p % 8 = 1 and (p + 1).factorization 2 = 1 exactly.
3. Taking 2-adic and odd-prime valuations of the cancelled integer identity yields:
   - exact 2-adic balance:
       b.factorization 2 + x.primeFactors.card + sum_{p in T} (p + 1).factorization 2 =
         a.factorization 2 + 2^k;
   - odd-prime shifted-divisor budgets:
       b.factorization r + sum_{p in x.primeFactors} (p + 1).factorization r +
         (T.filter (r | . + 1)).card <= 1 + a.factorization r;
   - odd parity of #{p in x.primeFactors | p % 3 = 2} from F_k % 3 = 2.
4. Splits by omega(F_k) into:
   - H1: semiprime Fermat numbers (x.primeFactors.card = 2, with exactly one 2-mod-3 factor);
   - H2: multi-factor Fermat numbers (3 <= x.primeFactors.card).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R1_H2_R2

/-- Semiprime Fermat case (k >= 5, x.primeFactors.card = 2): exact cancelled integer equation
for T = S \ x.primeFactors, Lucas congruences, exact 2-adic balance, and odd-prime budgets. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∃ M : ℕ, ∀ (k : ℕ) (T : Finset ℕ),
    5 ≤ k →
    let x := 2 ^ (2 ^ k : ℕ) + 1
    Squarefree x → x.primeFactors.card = 2 → Disjoint x.primeFactors T →
    (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≤ x) →
    (∀ p ∈ x.primeFactors, 2 ^ (k + 2) ∣ p - 1) →
    (x.primeFactors.filter fun p => p % 3 = 2).card = 1 →
    b * (∏ p ∈ x.primeFactors, (p + 1)) * (∏ p ∈ T, (p + 1)) =
      a * 2 ^ (2 ^ k : ℕ) * (∏ p ∈ T, p) →
    b.factorization 2 + 2 + (∑ p ∈ T, (p + 1).factorization 2) = a.factorization 2 + 2 ^ k →
    (∀ r, Nat.Prime r → r ≠ 2 →
      b.factorization r + (∑ p ∈ x.primeFactors, (p + 1).factorization r) +
        (T.filter fun p => r ∣ p + 1).card ≤ 1 + a.factorization r) →
    T.card ≤ M

/-- Multi-factor Fermat case (k >= 5, 3 <= x.primeFactors.card): exact cancelled integer equation
for T = S \ x.primeFactors, Lucas congruences, exact 2-adic balance, and odd-prime budgets. -/
def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∃ M : ℕ, ∀ (k : ℕ) (T : Finset ℕ),
    5 ≤ k →
    let x := 2 ^ (2 ^ k : ℕ) + 1
    Squarefree x → 3 ≤ x.primeFactors.card → Disjoint x.primeFactors T →
    (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≤ x) →
    (∀ p ∈ x.primeFactors, 2 ^ (k + 2) ∣ p - 1) →
    Odd (x.primeFactors.filter fun p => p % 3 = 2).card →
    b * (∏ p ∈ x.primeFactors, (p + 1)) * (∏ p ∈ T, (p + 1)) =
      a * 2 ^ (2 ^ k : ℕ) * (∏ p ∈ T, p) →
    b.factorization 2 + x.primeFactors.card + (∑ p ∈ T, (p + 1).factorization 2) =
      a.factorization 2 + 2 ^ k →
    (∀ r, Nat.Prime r → r ≠ 2 →
      b.factorization r + (∑ p ∈ x.primeFactors, (p + 1).factorization r) +
        (T.filter fun p => r ∣ p + 1).card ≤ 1 + a.factorization r) →
    x.primeFactors.card + T.card ≤ M

theorem five_le_of_not_prime_fermat {k : ℕ} (hnp : ¬ Nat.Prime (2 ^ (2 ^ k : ℕ) + 1)) :
    5 ≤ k := by
  by_contra hlt
  have hk4 : k ≤ 4 := by omega
  interval_cases k
  · exact hnp (by norm_num)
  · exact hnp (by norm_num)
  · exact hnp (by norm_num)
  · exact hnp (by norm_num)
  · exact hnp (by norm_num)

theorem lucas_fermat_factor {k q : ℕ} (hk : 2 ≤ k)
    (hq : q ∈ (2 ^ (2 ^ k : ℕ) + 1).primeFactors) :
    2 ^ (k + 2) ∣ q - 1 := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ 2 ^ (2 ^ k : ℕ) + 1 := Nat.dvd_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2pow : 2 ∣ 2 ^ (2 ^ k : ℕ) := dvd_pow_self 2 (by positivity)
    have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp hqdvd
    omega
  have : Fact q.Prime := ⟨hqp⟩
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hqd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hqd2)
  have hneg_ne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have : (2 : ZMod q) = 0 := by linear_combination -h
    exact h2ne0 this
  have h2pow_neg : (2 : ZMod q) ^ (2 ^ k : ℕ) = -1 := by
    have h0 : ((2 ^ (2 ^ k : ℕ) + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).mpr hqdvd
    push_cast at h0
    linear_combination h0
  have h2pow_one : (2 : ZMod q) ^ (2 ^ (k + 1) : ℕ) = 1 := by
    rw [pow_succ, pow_mul, h2pow_neg]
    norm_num
  have hord2 : orderOf (2 : ZMod q) = 2 ^ (k + 1) :=
    orderOf_eq_prime_pow (hp := ⟨Nat.prime_two⟩) (h2pow_neg ▸ hneg_ne) h2pow_one
  have hdvd1 : 2 ^ (k + 1) ∣ q - 1 := by
    rw [← hord2]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne0)
  have h8 : 8 ∣ q - 1 :=
    (show 8 ∣ 2 ^ (k + 1) from by
      rw [show (8 : ℕ) = 2 ^ 3 by decide]
      exact Nat.pow_dvd_pow 2 (by omega)).trans hdvd1
  have hqmod8 : q % 8 = 1 := by
    have hqgt : 1 < q := hqp.one_lt
    omega
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl hqmod8)
  have hs2 : s ^ 2 = 2 := by rw [sq, ← hs]
  have hsne0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hs2
    exact h2ne0 hs2.symm
  have hspow_neg : s ^ (2 ^ (k + 1) : ℕ) = -1 := by
    rw [pow_succ', pow_mul, hs2, h2pow_neg]
  have hspow_one : s ^ (2 ^ (k + 2) : ℕ) = 1 := by
    rw [pow_succ, pow_mul, hspow_neg]
    norm_num
  have hords : orderOf s = 2 ^ (k + 2) :=
    orderOf_eq_prime_pow (hp := ⟨Nat.prime_two⟩) (hspow_neg ▸ hneg_ne) hspow_one
  rw [← hords]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hsne0)

theorem fermat_mod_three {k : ℕ} (hk : 1 ≤ k) : (2 ^ (2 ^ k : ℕ) + 1) % 3 = 2 := by
  have heven : Even (2 ^ k : ℕ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact ⟨2 ^ m, by rw [pow_succ, mul_two]⟩
  obtain ⟨t, ht⟩ := heven
  have hpow : ∀ n : ℕ, 2 ^ (2 * n) % 3 = 1 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  rw [ht, ← two_mul, Nat.add_mod, hpow t]

theorem odd_filter_mod_three_of_squarefree {x : ℕ} (hsq : Squarefree x)
    (hx3 : x % 3 = 2) :
    Odd (x.primeFactors.filter fun q => q % 3 = 2).card := by
  have hprod : ∏ q ∈ x.primeFactors, q = x := Nat.prod_primeFactors_of_squarefree hsq
  have hmod : ∀ S : Finset ℕ, (∀ q ∈ S, q % 3 = 1 ∨ q % 3 = 2) →
      (∏ q ∈ S, q) % 3 = if Even (S.filter fun q => q % 3 = 2).card then 1 else 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s has ih =>
      intro hall
      have hs : ∀ q ∈ s, q % 3 = 1 ∨ q % 3 = 2 :=
        fun q hq => hall q (Finset.mem_insert_of_mem hq)
      have ha := hall a (Finset.mem_insert_self a s)
      rw [Finset.prod_insert has, Nat.mul_mod, ih hs]
      rcases ha with ha1 | ha2
      · have hfilt : (insert a s).filter (fun q => q % 3 = 2) =
            s.filter (fun q => q % 3 = 2) := by
          rw [Finset.filter_insert, if_neg (by omega)]
        rw [hfilt, ha1]
        split_ifs <;> decide
      · have hfilt : (insert a s).filter (fun q => q % 3 = 2) =
            insert a (s.filter (fun q => q % 3 = 2)) := by
          rw [Finset.filter_insert, if_pos ha2]
        have ha_not : a ∉ s.filter (fun q => q % 3 = 2) := fun h =>
          has (Finset.mem_filter.mp h).1
        rw [hfilt, Finset.card_insert_of_notMem ha_not, ha2]
        by_cases he : Even (s.filter fun q => q % 3 = 2).card
        · have hne : ¬ Even ((s.filter fun q => q % 3 = 2).card + 1) := by
            rw [Nat.even_add_one]
            exact not_not.mpr he
          rw [if_pos he, if_neg hne]
        · have he1 : Even ((s.filter fun q => q % 3 = 2).card + 1) := by
            rw [Nat.even_add_one]
            exact he
          rw [if_neg he, if_pos he1]
  have hall : ∀ q ∈ x.primeFactors, q % 3 = 1 ∨ q % 3 = 2 := by
    intro q hq
    have hq3 : q ≠ 3 := by
      rintro rfl
      have h3x : 3 ∣ x := Nat.dvd_of_mem_primeFactors hq
      omega
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hndvd : ¬ 3 ∣ q := fun hd =>
      hq3 ((Nat.prime_dvd_prime_iff_eq (by decide) hqp).mp hd).symm
    omega
  have hres := hmod x.primeFactors hall
  rw [hprod, hx3] at hres
  by_contra hnot
  have hev : Even (x.primeFactors.filter fun q => q % 3 = 2).card :=
    Nat.not_odd_iff_even.mp hnot
  rw [if_pos hev] at hres
  omega

theorem two_le_card_of_squarefree_not_prime {x : ℕ} (hsq : Squarefree x)
    (hnp : ¬ x.Prime) (hx2 : 2 ≤ x) : 2 ≤ x.primeFactors.card := by
  by_contra hlt
  have hle1 : x.primeFactors.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hemp : x.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    rw [hemp, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
    have hp_mem : p ∈ x.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    rw [hp_eq, Finset.prod_singleton] at hprod
    exact hnp (hprod ▸ Nat.prime_of_mem_primeFactors hp_mem)

theorem v2_succ_eq_one_of_mod_eight {p : ℕ} (hp8 : p % 8 = 1) :
    (p + 1).factorization 2 = 1 := by
  have h2dvd : 2 ∣ p + 1 := by omega
  have h4ndvd : ¬ 2 ^ 2 ∣ p + 1 := by omega
  have hge1 : 1 ≤ (p + 1).factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) h2dvd
  have hlt2 : ¬ 2 ≤ (p + 1).factorization 2 := by
    intro h2
    exact h4ndvd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h2)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R1.H2 := by
  intro hH1 hH2 q hq_pos
  set a := q.num.natAbs
  set b := q.den
  have hb_pos : 0 < b := q.pos
  have ha_pos : 0 < a := by
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    dsimp only [a]
    omega
  have hq_eq : q = (a : ℚ) / (b : ℚ) := by
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    have hnat : (a : ℤ) = q.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
    rw [← q.num_div_den]
    congr 1
    exact_mod_cast hnat.symm
  obtain ⟨M1, hM1⟩ := hH1 a b ha_pos hb_pos
  obtain ⟨M2, hM2⟩ := hH2 a b ha_pos hb_pos
  refine ⟨max (2 + M1) M2, fun k S hnp hsq hsub hS heq_rat => ?_⟩
  set x := 2 ^ (2 ^ k : ℕ) + 1
  have hk5 : 5 ≤ k := five_le_of_not_prime_fermat hnp
  have hx_odd : Odd x := by
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    refine ⟨2 ^ (2 ^ k - 1 : ℕ), ?_⟩
    have hpow : 2 ^ (2 ^ k : ℕ) = 2 * 2 ^ (2 ^ k - 1 : ℕ) := by
      conv_lhs => rw [show (2 ^ k : ℕ) = (2 ^ k - 1) + 1 by omega, pow_succ']
    dsimp only [x]
    omega
  have hx_ne0 : x ≠ 0 := by positivity
  have hx2 : 2 ≤ x := by
    have : 1 ≤ 2 ^ (2 ^ k : ℕ) := Nat.one_le_two_pow
    dsimp only [x]
    omega
  have h2_not_mem : 2 ∉ x.primeFactors := fun h =>
    hx_odd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  have hsub' : x.primeFactors ⊆ S := by
    rwa [Finset.erase_eq_of_notMem h2_not_mem] at hsub
  set T := S \ x.primeFactors
  have hdisj : Disjoint x.primeFactors T := Finset.disjoint_sdiff
  have hunion : x.primeFactors ∪ T = S := Finset.union_sdiff_of_subset hsub'
  have hcard_eq : S.card = x.primeFactors.card + T.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hT_props : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≤ x :=
    fun p hp => hS p (Finset.sdiff_subset hp)
  have hprod_rat : (∏ p ∈ S, (1 + 1 / (p : ℚ))) =
      ((∏ p ∈ S, (p + 1) : ℕ) : ℚ) / ((∏ p ∈ S, p : ℕ) : ℚ) := by
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hS p hp).1.ne_zero
    push_cast
    field_simp [hp_ne]
  have hprodS_ne0 : ((∏ p ∈ S, p : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero)
  have hb_ne0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  have hx_ne0_q : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx_ne0
  have hint_eq : b * x * (∏ p ∈ S, (p + 1)) = a * 2 ^ (2 ^ k : ℕ) * (∏ p ∈ S, p) := by
    rw [hprod_rat, hq_eq] at heq_rat
    have hq_mul : (b : ℚ) * (x : ℚ) * ((∏ p ∈ S, (p + 1) : ℕ) : ℚ) =
        (a : ℚ) * (2 : ℚ) ^ (2 ^ k : ℕ) * ((∏ p ∈ S, p : ℕ) : ℚ) := by
      have h1 : ((∏ p ∈ S, (p + 1) : ℕ) : ℚ) * ((b : ℚ) * (x : ℚ)) =
          ((a : ℚ) * (2 : ℚ) ^ (2 ^ k : ℕ)) * ((∏ p ∈ S, p : ℕ) : ℚ) := by
        field_simp [hprodS_ne0, hb_ne0, hx_ne0_q] at heq_rat
        linarith
      linarith
    exact_mod_cast hq_mul
  have hcancel : b * (∏ p ∈ x.primeFactors, (p + 1)) * (∏ p ∈ T, (p + 1)) =
      a * 2 ^ (2 ^ k : ℕ) * (∏ p ∈ T, p) := by
    have hprod_S_succ : ∏ p ∈ S, (p + 1) =
        (∏ p ∈ x.primeFactors, (p + 1)) * (∏ p ∈ T, (p + 1)) := by
      rw [← hunion, Finset.prod_union hdisj]
    have hprod_S_id : ∏ p ∈ S, p = x * (∏ p ∈ T, p) := by
      rw [← hunion, Finset.prod_union hdisj, Nat.prod_primeFactors_of_squarefree hsq]
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx_ne0)
    calc
      x * (b * (∏ p ∈ x.primeFactors, (p + 1)) * (∏ p ∈ T, (p + 1)))
          = b * x * ((∏ p ∈ x.primeFactors, (p + 1)) * (∏ p ∈ T, (p + 1))) := by ring
      _ = b * x * (∏ p ∈ S, (p + 1)) := by rw [← hprod_S_succ]
      _ = a * 2 ^ (2 ^ k : ℕ) * (∏ p ∈ S, p) := hint_eq
      _ = x * (a * 2 ^ (2 ^ k : ℕ) * (∏ p ∈ T, p)) := by rw [hprod_S_id]; ring
  have hluc : ∀ p ∈ x.primeFactors, 2 ^ (k + 2) ∣ p - 1 :=
    fun p hp => lucas_fermat_factor (by omega) hp
  have hpx_nz : (∏ p ∈ x.primeFactors, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hpT_nz : (∏ p ∈ T, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hT_nz : (∏ p ∈ T, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hT_props p hp).1.ne_zero
  have hv2 : b.factorization 2 + x.primeFactors.card + (∑ p ∈ T, (p + 1).factorization 2) =
      a.factorization 2 + 2 ^ k := by
    have hfac := congrArg (fun n : ℕ => n.factorization 2) hcancel
    rw [Nat.factorization_mul (mul_ne_zero hb_pos.ne' hpx_nz) hpT_nz, Finsupp.add_apply,
      Nat.factorization_mul hb_pos.ne' hpx_nz, Finsupp.add_apply,
      Nat.factorization_mul (mul_ne_zero ha_pos.ne' (by positivity)) hT_nz, Finsupp.add_apply,
      Nat.factorization_mul ha_pos.ne' (by positivity), Finsupp.add_apply,
      Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply,
      Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply] at hfac
    have hT_v2 : (∏ p ∈ T, p).factorization 2 = 0 := by
      rw [Nat.factorization_prod (fun p hp => (hT_props p hp).1.ne_zero), Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun p hp => ?_
      exact Nat.factorization_eq_zero_of_not_dvd
        ((hT_props p hp).1.odd_of_ne_two (hT_props p hp).2.1).not_two_dvd_nat
    have hx_v2 : (∑ p ∈ x.primeFactors, (p + 1).factorization 2) = x.primeFactors.card := by
      have hterm : ∀ p ∈ x.primeFactors, (p + 1).factorization 2 = 1 := by
        intro p hp
        have hdvd := hluc p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have h8 : 8 ∣ p - 1 :=
          (show 8 ∣ 2 ^ (k + 2) from by
            rw [show (8 : ℕ) = 2 ^ 3 by decide]
            exact Nat.pow_dvd_pow 2 (by omega)).trans hdvd
        have hp8 : p % 8 = 1 := by have := hpp.one_lt; omega
        exact v2_succ_eq_one_of_mod_eight hp8
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hx_v2, hT_v2, add_zero, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two, mul_one] at hfac
    exact hfac
  have hvr : ∀ r, Nat.Prime r → r ≠ 2 →
      b.factorization r + (∑ p ∈ x.primeFactors, (p + 1).factorization r) +
        (T.filter fun p => r ∣ p + 1).card ≤ 1 + a.factorization r := by
    intro r hrp hr2
    have hfac := congrArg (fun n : ℕ => n.factorization r) hcancel
    rw [Nat.factorization_mul (mul_ne_zero hb_pos.ne' hpx_nz) hpT_nz, Finsupp.add_apply,
      Nat.factorization_mul hb_pos.ne' hpx_nz, Finsupp.add_apply,
      Nat.factorization_mul (mul_ne_zero ha_pos.ne' (by positivity)) hT_nz, Finsupp.add_apply,
      Nat.factorization_mul ha_pos.ne' (by positivity), Finsupp.add_apply,
      Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply] at hfac
    have h2r : (2 : ℕ).factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hd)
    have h2kr : (2 ^ (2 ^ k : ℕ)).factorization r = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, h2r, mul_zero]
    have hTr_le : (∏ p ∈ T, p).factorization r ≤ 1 := by
      rw [Nat.factorization_prod (fun p hp => (hT_props p hp).1.ne_zero), Finsupp.finsetSum_apply]
      have hterm : ∀ p ∈ T, p.factorization r = if p = r then 1 else 0 := by
        intro p hp
        by_cases hpr : p = r
        · subst hpr; simp [Nat.Prime.factorization_self hrp]
        · rw [if_neg hpr]
          exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hpr ((Nat.prime_dvd_prime_iff_eq hrp (hT_props p hp).1).mp hd).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs <;> omega
    have hcard_le : (T.filter fun p => r ∣ p + 1).card ≤ (∏ p ∈ T, (p + 1)).factorization r := by
      rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply]
      calc
        (T.filter fun p => r ∣ p + 1).card = ∑ _p ∈ T.filter (fun p => r ∣ p + 1), 1 := by simp
        _ ≤ ∑ p ∈ T.filter (fun p => r ∣ p + 1), (p + 1).factorization r := by
            refine Finset.sum_le_sum fun p hp => ?_
            exact Nat.Prime.factorization_pos_of_dvd hrp (by omega) (Finset.mem_filter.mp hp).2
        _ ≤ ∑ p ∈ T, (p + 1).factorization r :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    rw [h2kr, add_zero] at hfac
    omega
  have hodd3 : Odd (x.primeFactors.filter fun p => p % 3 = 2).card :=
    odd_filter_mod_three_of_squarefree hsq (fermat_mod_three (by omega))
  have hcard2 : 2 ≤ x.primeFactors.card :=
    two_le_card_of_squarefree_not_prime hsq hnp hx2
  by_cases hcard_eq2 : x.primeFactors.card = 2
  · have hfilt1 : (x.primeFactors.filter fun p => p % 3 = 2).card = 1 := by
      have hle : (x.primeFactors.filter fun p => p % 3 = 2).card ≤ 2 :=
        hcard_eq2 ▸ Finset.card_filter_le _ _
      obtain ⟨t, ht⟩ := hodd3
      omega
    have hv2' : b.factorization 2 + 2 + (∑ p ∈ T, (p + 1).factorization 2) =
        a.factorization 2 + 2 ^ k := hcard_eq2 ▸ hv2
    have hT_le := hM1 k T hk5 hsq hcard_eq2 hdisj hT_props hluc hfilt1 hcancel hv2' hvr
    rw [hcard_eq, hcard_eq2]
    exact le_trans (by omega : 2 + T.card ≤ 2 + M1) (le_max_left _ _)
  · have hcard3 : 3 ≤ x.primeFactors.card := by omega
    have hS_le := hM2 k T hk5 hsq hcard3 hdisj hT_props hluc hodd3 hcancel hv2 hvr
    rw [hcard_eq]
    exact le_trans hS_le (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R1_H2_R2
