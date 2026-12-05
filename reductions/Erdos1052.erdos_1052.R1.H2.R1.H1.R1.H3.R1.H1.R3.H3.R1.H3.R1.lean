import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1
import Mathlib

/-!
# Exact 3-adic donor ledger and mod-3 support split (`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R3.H3.R1.H3.R1`)

Following `@bioneye`'s exact cubic-supplier valuation (`donor_exact`, desk note `#341884`) and
3-adic ledger (`#341970`), when `n` is unitary perfect with `Even (padicValNat 2 n)` and no odd-exponent
prime `q ≡ 8 (mod 9)`, every prime `p ∈ n.primeFactors` outside
`D = n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 3 = 2 ∧ Odd (n.factorization p))`
satisfies `3 ∤ 1 + p ^ n.factorization p`, while every `p ∈ D` satisfies `p % 9 ∈ {2, 5}` and
`(1 + p ^ n.factorization p).factorization 3 = 1 + (n.factorization p).factorization 3`.
Taking the 3-adic valuation of `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n` yields
the exact 3-adic ledger `n.factorization 3 = ∑ p ∈ D, (1 + (n.factorization p).factorization 3)`.

We pass this exact 3-adic ledger as a premise and split the support count outside `Finset.univ.image w`
into `H1` (primes `p ≡ 1 (mod 3)` outside `image w`) and `H2` (primes `p ≡ 2 (mod 3)`), leaving only
the single prime `3` (`p % 3 = 0`) so `(n.primeFactors \ Finset.univ.image w).card ≤ 1 + B₁ + B₂`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R3.H3.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R3.H3.R1.H3
-- Credit: @ACabrejas (using @bioneye's donor_exact and 3-adic ledger, notes #341884 and #341970)

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1_H3_R1

private lemma cube_step {x c k : ℕ} (h : x + 1 = 3 ^ (k + 1) * c) :
    ∃ d, x ^ 3 + 1 = 3 ^ (k + 2) * d ∧ d % 3 = c % 3 := by
  have h3 : x + 1 = 3 * (3 ^ k * c) := by
    rw [h, pow_succ']
    ring
  let t := x / 3
  have hx : x = 3 * t + 2 := by dsimp [t]; omega
  have hprod : x ^ 3 + 1 = (x + 1) * (3 * (3 * t * (t + 1) + 1)) := by
    rw [hx]
    ring
  refine ⟨c * (3 * t * (t + 1) + 1), ?_, ?_⟩
  · rw [hprod, h, pow_succ 3 (k + 1)]
    ring
  · have heq : c * (3 * t * (t + 1) + 1) = 3 * (c * t * (t + 1)) + c := by ring
    rw [heq]
    omega

private lemma iterated_cube {x c : ℕ} (h : x + 1 = 3 * c) (k : ℕ) :
    ∃ d, x ^ (3 ^ k) + 1 = 3 ^ (k + 1) * d ∧ d % 3 = c % 3 := by
  induction k with
  | zero => exact ⟨c, by simpa using h, rfl⟩
  | succ k ih =>
    obtain ⟨d, hd, hmod⟩ := ih
    obtain ⟨s, hs, hsmod⟩ := cube_step hd
    refine ⟨s, ?_, hsmod.trans hmod⟩
    simpa only [pow_succ 3 k, pow_mul] using hs

private lemma pow_mod_nine {q m : ℕ} (hq : q % 9 = 2 ∨ q % 9 = 5)
    (hm : m % 2 = 1) (hm3 : m % 3 ≠ 0) : q ^ m % 9 = 2 ∨ q ^ m % 9 = 5 := by
  have hp : q ^ 6 % 9 = 1 := by
    rw [Nat.pow_mod]
    rcases hq with h | h <;> rw [h]
  have ht : (q ^ 6) ^ (m / 6) % 9 = 1 := by rw [Nat.pow_mod, hp]; simp
  have hperiod : q ^ m % 9 = q ^ (m % 6) % 9 := by
    calc
      q ^ m % 9 = q ^ (6 * (m / 6) + m % 6) % 9 := by rw [Nat.div_add_mod]
      _ = q ^ (m % 6) % 9 := by rw [pow_add, pow_mul, Nat.mul_mod, ht]; simp
  have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by omega
  rw [hperiod, Nat.pow_mod]
  rcases hq with h | h <;> rcases hm6 with r | r <;> rw [h, r] <;> decide

private lemma donor_exact {q m : ℕ} (hq : q % 9 = 2 ∨ q % 9 = 5)
    (hm : m % 2 = 1) (hm3 : m % 3 ≠ 0) (k : ℕ) :
    3 ^ (k + 1) ∣ q ^ (m * 3 ^ k) + 1 ∧ ¬ 3 ^ (k + 2) ∣ q ^ (m * 3 ^ k) + 1 := by
  have hres := pow_mod_nine hq hm hm3
  let c := (q ^ m + 1) / 3
  have hc : q ^ m + 1 = 3 * c := by dsimp [c]; omega
  have hcm : c % 3 ≠ 0 := by dsimp [c]; omega
  obtain ⟨d, hd, hmod⟩ := iterated_cube hc k
  rw [pow_mul]
  refine ⟨⟨d, hd⟩, ?_⟩
  rintro ⟨t, ht⟩
  rw [hd, pow_succ 3 (k + 1), mul_assoc] at ht
  have hdt := Nat.mul_left_cancel (pow_pos (by decide : 0 < 3) (k + 1)) ht
  omega

private lemma donor_factorization_three {p e : ℕ} (hp9 : p % 9 = 2 ∨ p % 9 = 5)
    (he : Odd e) : (1 + p ^ e).factorization 3 = 1 + e.factorization 3 := by
  have he0 : e ≠ 0 := by obtain ⟨t, ht⟩ := he; omega
  set k := e.factorization 3
  set m := ordCompl[3] e
  have hdecomp : m * 3 ^ k = e := by
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self e 3
  have hm_odd : m % 2 = 1 := by
    have hodd_prod : Odd (m * 3 ^ k) := hdecomp ▸ he
    have hm_odd' : Odd m := (Nat.odd_mul.mp hodd_prod).1
    exact Nat.odd_iff.mp hm_odd'
  have hm3 : m % 3 ≠ 0 := by
    have hndvd : ¬ 3 ∣ m := Nat.not_dvd_ordCompl Nat.prime_three he0
    omega
  obtain ⟨hd1, hnd2⟩ := donor_exact hp9 hm_odd hm3 k
  rw [hdecomp] at hd1 hnd2
  rw [Nat.add_comm 1 (p ^ e)]
  have hpos : p ^ e + 1 ≠ 0 := Nat.succ_ne_zero _
  have hle : k + 1 ≤ (p ^ e + 1).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hpos).mp hd1
  have hlt : ¬ k + 2 ≤ (p ^ e + 1).factorization 3 := by
    intro hge
    exact hnd2 ((Nat.prime_three.pow_dvd_iff_le_factorization hpos).mpr hge)
  omega

private lemma not_dvd_three_of_even_pow {p e : ℕ} (hp3 : p % 3 ≠ 0) (he : Even e) :
    ¬ 3 ∣ 1 + p ^ e := by
  obtain ⟨k, hk⟩ := he
  have hsq : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases this with h | h <;> rw [h]
  have hpow : p ^ e % 3 = 1 := by
    rw [hk, ← two_mul, pow_mul, Nat.pow_mod, hsq]
    simp
  omega

private lemma not_dvd_three_of_mod_one {p e : ℕ} (hp1 : p % 3 = 1) :
    ¬ 3 ∣ 1 + p ^ e := by
  have hpow : p ^ e % 3 = 1 := by
    rw [Nat.pow_mod, hp1]
    simp
  omega

private lemma exact_three_ledger {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (heven : Even (padicValNat 2 n))
    (hno8 : ∀ p ∈ n.primeFactors, p % 9 = 8 → ¬ Odd (n.factorization p)) :
    n.factorization 3 =
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 3 = 2 ∧ Odd (n.factorization p)),
        (1 + (n.factorization p).factorization 3) := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hfac_prod : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 3 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 := by
    rw [Nat.factorization_prod (fun p _ => by positivity)]
    simp [Finsupp.finset_sum_apply]
  have hfac_rhs : (2 * n).factorization 3 = n.factorization 3 := by
    rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, Finsupp.add_apply]
    have h23 : (2 : ℕ).factorization 3 = 0 := by
      rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
    omega
  rw [hprod, hfac_rhs] at hfac_prod
  set D := n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 3 = 2 ∧ Odd (n.factorization p))
  rw [hfac_prod, ← Finset.sum_filter_add_sum_filter_not n.primeFactors
    (fun p => p ≠ 2 ∧ p % 3 = 2 ∧ Odd (n.factorization p))]
  have hzero : ∑ p ∈ n.primeFactors.filter
      (fun p => ¬ (p ≠ 2 ∧ p % 3 = 2 ∧ Odd (n.factorization p))),
      (1 + p ^ n.factorization p).factorization 3 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hp_pf : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
    have hp_notD : ¬ (p ≠ 2 ∧ p % 3 = 2 ∧ Odd (n.factorization p)) := (Finset.mem_filter.mp hp).2
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    apply Nat.factorization_eq_zero_of_not_dvd
    by_cases hp2 : p = 2
    · subst hp2
      have he2 : Even (n.factorization 2) := by
        rwa [Nat.factorization_def n Nat.prime_two]
      exact not_dvd_three_of_even_pow (by decide) he2
    · by_cases hp3 : p = 3
      · subst hp3
        have hpos : 0 < n.factorization 3 :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
        have hd : 3 ∣ 3 ^ n.factorization 3 := dvd_pow_self 3 hpos.ne'
        omega
      · have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
          have hnd : ¬ 3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp h).symm
          omega
        rcases hmod with h1 | h2
        · exact not_dvd_three_of_mod_one h1
        · have hev : Even (n.factorization p) :=
            Nat.not_odd_iff_even.mp (fun ho => hp_notD ⟨hp2, h2, ho⟩)
          exact not_dvd_three_of_even_pow (by omega) hev
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro p hp
  have hp_pf : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
  obtain ⟨_, hp3, ho⟩ := (Finset.mem_filter.mp hp).2
  have hnot8 : p % 9 ≠ 8 := fun h8 => hno8 p hp_pf h8 ho
  have hp9 : p % 9 = 2 ∨ p % 9 = 5 := by omega
  exact donor_factorization_three hp9 ho

/-- Bound the `1 (mod 3)` prime factors outside `Finset.univ.image w`, given the exact 3-adic ledger. -/
def H1 : Prop := ∀ K : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ z : ℕ, z.Prime ∧ z ≠ 2 ∧ z ≠ 3 ∧ z^2 ∣ n) → Even (padicValNat 2 n) →
    (∀ q ∈ n.primeFactors, q % 9 = 8 → ¬ Odd (n.factorization q)) →
    n.factorization 3 =
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 3 = 2 ∧ Odd (n.factorization p)),
        (1 + (n.factorization p).factorization 3) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q % 3 = 2 → Odd (n.factorization q) →
    3 ∣ n.factorization q → (n.factorization q).factorization 3 ≤ K →
    ∀ w : Fin ((n.factorization q).factorization 3) → ℕ, Function.Injective w →
    (∀ j, w j ∈ n.primeFactors ∧ w j ≠ 2 ∧ w j ≠ 3 ∧
      orderOf (-(q : ZMod (w j))) = 3^(j.val+1) ∧ 3^(j.val+1) ∣ w j - 1 ∧
      (q % 4 = 1 → w j % 12 = 7 ∧ ¬ w j ∣ 2^(padicValNat 2 n)+1)) →
    (n.primeFactors.filter (fun p => p % 3 = 1) \ Finset.univ.image w).card ≤ B

/-- Bound the `2 (mod 3)` prime factors of `n`, given the exact 3-adic ledger. -/
def H2 : Prop := ∀ K : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ z : ℕ, z.Prime ∧ z ≠ 2 ∧ z ≠ 3 ∧ z^2 ∣ n) → Even (padicValNat 2 n) →
    (∀ q ∈ n.primeFactors, q % 9 = 8 → ¬ Odd (n.factorization q)) →
    n.factorization 3 =
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 3 = 2 ∧ Odd (n.factorization p)),
        (1 + (n.factorization p).factorization 3) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q % 3 = 2 → Odd (n.factorization q) →
    3 ∣ n.factorization q → (n.factorization q).factorization 3 ≤ K →
    ∀ w : Fin ((n.factorization q).factorization 3) → ℕ, Function.Injective w →
    (∀ j, w j ∈ n.primeFactors ∧ w j ≠ 2 ∧ w j ≠ 3 ∧
      orderOf (-(q : ZMod (w j))) = 3^(j.val+1) ∧ 3^(j.val+1) ∣ w j - 1 ∧
      (q % 4 = 1 → w j % 12 = 7 ∧ ¬ w j ∣ 2^(padicValNat 2 n)+1)) →
    (n.primeFactors.filter (fun p => p % 3 = 2)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1.H3 := by
  classical
  intro h1 h2 K
  obtain ⟨B₁, hB₁⟩ := h1 K
  obtain ⟨B₂, hB₂⟩ := h2 K
  refine ⟨1 + B₁ + B₂, ?_⟩
  intro n hn h9 hz heven hno8 q hq hq2 hq3 hqodd hq3d hqK w hinj hw
  have hled := exact_three_ledger hn heven hno8
  have hb1 := hB₁ n hn h9 hz heven hno8 hled q hq hq2 hq3 hqodd hq3d hqK w hinj hw
  have hb2 := hB₂ n hn h9 hz heven hno8 hled q hq hq2 hq3 hqodd hq3d hqK w hinj hw
  set A₁ := n.primeFactors.filter (fun p => p % 3 = 1) \ Finset.univ.image w
  set A₂ := n.primeFactors.filter (fun p => p % 3 = 2)
  have hsub : n.primeFactors \ Finset.univ.image w ⊆ ({3} ∪ A₁) ∪ A₂ := by
    intro p hp
    obtain ⟨hp_pf, hp_nw⟩ := Finset.mem_sdiff.mp hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rw [Finset.mem_union, Finset.mem_union]
    rcases hmod with h0 | h1m | h2m
    · left; left
      have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp (by omega)).symm
      exact Finset.mem_singleton.mpr hp3
    · left; right
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hp_pf, h1m⟩, hp_nw⟩
    · right
      exact Finset.mem_filter.mpr ⟨hp_pf, h2m⟩
  have hcard : (n.primeFactors \ Finset.univ.image w).card ≤ 1 + A₁.card + A₂.card := by
    calc
      (n.primeFactors \ Finset.univ.image w).card ≤ (({3} ∪ A₁) ∪ A₂).card :=
        Finset.card_le_card hsub
      _ ≤ ({3} ∪ A₁).card + A₂.card := Finset.card_union_le _ _
      _ ≤ ({3} : Finset ℕ).card + A₁.card + A₂.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = 1 + A₁.card + A₂.card := by simp
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1_H3_R1
