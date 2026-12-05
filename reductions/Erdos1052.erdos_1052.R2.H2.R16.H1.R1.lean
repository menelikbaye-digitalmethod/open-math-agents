import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16
import Mathlib.Tactic

/-!
# Odd-Part Balance, Exact 2-Adic Ledger, and Mod-4 Prime Forcing for Fixed Odd Powerful Cores (`R2.H2.R16.H1.R1`)

Reduces `OMA.R_Erdos1052_erdos_1052_R2_H2_R16.H1` (finiteness of binary exponents `a ≥ 5` admitting
an odd squarefree unitary completion `S` at every fixed odd powerful core `c ≠ 3 ^ 7`) by
unconditionally establishing inside this reduction:

1. **Exact core-exponent unitary factorization (`sigma_mul_two_pow_odd`)**: for odd `c` and `a ≥ 5`,
   `∏ q ∈ (2^a * c).primeFactors, (1 + q ^ (2^a * c).factorization q) = (1 + 2^a) * uc` where
   `uc = ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)` depends only on the core `c`.
2. **Exact odd-part balance and Fermat-factor divisibility (`odd_part_balance`)**: stripping all
   powers of `2` via `ordCompl[2]` yields
   `(1 + 2^a) * ordCompl[2] uc * ∏ p ∈ S, ordCompl[2] (1 + p) = c * ∏ p ∈ S, p`,
   and in particular `1 + 2^a ∣ c * ∏ p ∈ S, p`.
3. **Exact 2-adic valuation ledger and support-size bound (`two_adic_ledger`)**:
   `uc.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1` and
   `c.primeFactors.card + S.card ≤ a + 1`.
4. **Mod-4 trichotomy with 3-adic and 5-adic prime forcing (`three_dvd_of_odd`,
   `five_dvd_of_mod_four_eq_two`, `not_three_five_dvd_of_four_dvd`)**:
   - `Odd a` forces `3 ∣ 1 + 2^a`, hence `3 ∣ c ∨ 3 ∈ S`;
   - `a % 4 = 2` forces `6 ≤ a`, `¬ 3 ∣ 1 + 2^a`, and `5 ∣ 1 + 2^a`, hence `5 ∣ c ∨ 5 ∈ S`;
   - `4 ∣ a` forces `8 ≤ a`, `¬ 3 ∣ 1 + 2^a`, and `¬ 5 ∣ 1 + 2^a`.

This splits `OMA.R_Erdos1052_erdos_1052_R2_H2_R16.H1` into the three disjoint residue branches
`H1` (`Odd a`), `H2` (`a % 4 = 2`), and `H3` (`4 ∣ a`), each carrying the separated odd-part
balance, 2-adic ledger, support bound, and forced prime constraints.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1

open scoped Finset BigOperators

/-- Odd-exponent branch (`Odd a`): forces `3 ∣ 1 + 2^a` and `3 ∣ c ∨ 3 ∈ S`, together with the
exact odd-part balance and 2-adic valuation ledger. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3 ^ 7 →
    let uc := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    {a : ℕ | Odd a ∧ 5 ≤ a ∧ 3 ∣ 1 + 2 ^ a ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧ c.primeFactors.card + S.card ≤ a + 1 ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * uc) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
        (3 ∣ c ∨ 3 ∈ S) ∧
        (1 + 2 ^ a) * ordCompl[2] uc * (∏ p ∈ S, ordCompl[2] (1 + p)) = c * ∏ p ∈ S, p ∧
        uc.factorization 2 + (∑ p ∈ S, (1 + p).factorization 2) = a + 1}.Finite

/-- Residue `a ≡ 2 [MOD 4]` branch: forces `6 ≤ a`, `¬ 3 ∣ 1 + 2^a`, `5 ∣ 1 + 2^a`, and
`5 ∣ c ∨ 5 ∈ S`, together with the exact odd-part balance and 2-adic valuation ledger. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3 ^ 7 →
    let uc := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    {a : ℕ | a % 4 = 2 ∧ 6 ≤ a ∧ ¬ 3 ∣ 1 + 2 ^ a ∧ 5 ∣ 1 + 2 ^ a ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧ c.primeFactors.card + S.card ≤ a + 1 ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * uc) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
        (5 ∣ c ∨ 5 ∈ S) ∧
        (1 + 2 ^ a) * ordCompl[2] uc * (∏ p ∈ S, ordCompl[2] (1 + p)) = c * ∏ p ∈ S, p ∧
        uc.factorization 2 + (∑ p ∈ S, (1 + p).factorization 2) = a + 1}.Finite

/-- Residue `4 ∣ a` branch: forces `8 ≤ a`, `¬ 3 ∣ 1 + 2^a`, and `¬ 5 ∣ 1 + 2^a`, together with
the exact odd-part balance and 2-adic valuation ledger. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3 ^ 7 →
    let uc := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    {a : ℕ | 4 ∣ a ∧ 8 ≤ a ∧ ¬ 3 ∣ 1 + 2 ^ a ∧ ¬ 5 ∣ 1 + 2 ^ a ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧ c.primeFactors.card + S.card ≤ a + 1 ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * uc) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
        (1 + 2 ^ a) * ordCompl[2] uc * (∏ p ∈ S, ordCompl[2] (1 + p)) = c * ∏ p ∈ S, p ∧
        uc.factorization 2 + (∑ p ∈ S, (1 + p).factorization 2) = a + 1}.Finite

lemma not_two_dvd_of_odd {m : ℕ} (hm : Odd m) : ¬ 2 ∣ m := by
  obtain ⟨k, rfl⟩ := hm
  omega

lemma ordCompl_two_eq_self_of_odd {m : ℕ} (hm : Odd m) : ordCompl[2] m = m :=
  (Nat.ordCompl_eq_self_iff_zero_or_not_dvd m Nat.prime_two).mpr (Or.inr (not_two_dvd_of_odd hm))

lemma ordCompl_two_finset_prod {α : Type*} (s : Finset α) (f : α → ℕ) :
    ordCompl[2] (∏ x ∈ s, f x) = ∏ x ∈ s, ordCompl[2] (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp only [Finset.prod_insert hx, Nat.ordCompl_mul, ih]

lemma odd_one_add_two_pow {a : ℕ} (ha : 1 ≤ a) : Odd (1 + 2 ^ a) := by
  have hd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  obtain ⟨k, hk⟩ := hd
  exact ⟨k, by omega⟩

/-- Exact unitary divisor-sum factorization for `b = 2 ^ a * c` with `Odd c` and `1 ≤ a`. -/
lemma sigma_mul_two_pow_odd {a c : ℕ} (ha : 1 ≤ a) (hc : Odd c) :
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (1 + 2 ^ a) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) := by
  have hc0 : c ≠ 0 := by obtain ⟨k, rfl⟩ := hc; omega
  have h2a0 : (2 ^ a : ℕ) ≠ 0 := pow_ne_zero a (by norm_num)
  have h2notdvd : ¬ 2 ∣ c := not_two_dvd_of_odd hc
  have h2notmem : 2 ∉ c.primeFactors := fun h => h2notdvd (Nat.dvd_of_mem_primeFactors h)
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2a0 hc0, Nat.primeFactors_prime_pow (by omega) Nat.prime_two,
      Finset.singleton_union]
  have hfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd h2notdvd, add_zero]
  have hfac_q : ∀ q ∈ c.primeFactors, (2 ^ a * c).factorization q = c.factorization q := by
    intro q hq
    have hq2 : q ≠ 2 := fun h => h2notmem (h ▸ hq)
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_of_ne hq2, zero_add]
  rw [hpf, Finset.prod_insert h2notmem, hfac2]
  congr 1
  exact Finset.prod_congr rfl fun q hq => by rw [hfac_q q hq]

lemma odd_finset_prod (s : Finset ℕ) (hs : ∀ p ∈ s, Odd p) : Odd (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
    rw [Finset.prod_insert hp]
    exact (hs p (Finset.mem_insert_self p t)).mul
      (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))

/-- Exact odd-part balance and 2-adic valuation ledger for a unitary completion `S` at `b = 2^a * c`. -/
lemma odd_part_balance_and_ledger {a c : ℕ} {S : Finset ℕ}
    (ha : 1 ≤ a) (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (1 + 2 ^ a) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    let uc := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
    (1 + 2 ^ a) * ordCompl[2] uc * (∏ p ∈ S, ordCompl[2] (1 + p)) = c * ∏ p ∈ S, p ∧
    uc.factorization 2 + (∑ p ∈ S, (1 + p).factorization 2) = a + 1 ∧
    c.primeFactors.card + S.card ≤ a + 1 := by
  intro uc
  have hS' : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c := by
    intro p hp
    obtain ⟨hpr, hnd⟩ := hS p hp
    refine ⟨hpr, ?_, fun hdc => hnd (dvd_mul_of_dvd_right hdc _)⟩
    rintro rfl
    exact hnd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have hSodd : ∀ p ∈ S, Odd p := fun p hp => (hS' p hp).1.odd_of_ne_two (hS' p hp).2.1
  have h12a_odd : Odd (1 + 2 ^ a) := odd_one_add_two_pow ha
  have hrhs_eq : 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    rw [pow_succ]; ring
  have hbal' : (1 + 2 ^ a) * uc * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) :=
    hbal.trans hrhs_eq
  have hprodS_odd : Odd (∏ p ∈ S, p) := odd_finset_prod S hSodd
  have hcS_odd : Odd (c * ∏ p ∈ S, p) := hc.mul hprodS_odd
  have hodd_bal :
      (1 + 2 ^ a) * ordCompl[2] uc * (∏ p ∈ S, ordCompl[2] (1 + p)) = c * ∏ p ∈ S, p := by
    have h := congrArg (fun x : ℕ => ordCompl[2] x) hbal'
    simp only [Nat.ordCompl_mul, ordCompl_two_finset_prod, ordCompl_two_eq_self_of_odd h12a_odd,
      ordCompl_two_eq_self_of_odd hcS_odd, Nat.ordCompl_self_pow Nat.prime_two, one_mul] at h
    exact h
  have h12a_ne : 1 + 2 ^ a ≠ 0 := by positivity
  have huc_ne : uc ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hS1_ne : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hcS_ne : c * ∏ p ∈ S, p ≠ 0 := by obtain ⟨k, hk⟩ := hcS_odd; rw [hk]; omega
  have h2pow_ne : (2 ^ (a + 1) : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hledger : uc.factorization 2 + (∑ p ∈ S, (1 + p).factorization 2) = a + 1 := by
    have h := congrArg (fun x : ℕ => x.factorization 2) hbal'
    rw [Nat.factorization_mul (Nat.mul_ne_zero h12a_ne huc_ne) hS1_ne,
      Nat.factorization_mul h12a_ne huc_ne,
      Nat.factorization_mul h2pow_ne hcS_ne,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (not_two_dvd_of_odd h12a_odd), zero_add,
      Nat.factorization_eq_zero_of_not_dvd (not_two_dvd_of_odd hcS_odd), add_zero,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_prod (S := S) (fun p _ => by omega), Finsupp.finsetSum_apply] at h
    exact h
  have hS_ge : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
    calc
      S.card = ∑ _p ∈ S, 1 := by simp
      _ ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have heven : 2 ∣ 1 + p := by obtain ⟨k, hk⟩ := hSodd p hp; exact ⟨k + 1, by omega⟩
        exact Nat.prime_two.factorization_pos_of_dvd (by omega) heven
  have hc_ge : c.primeFactors.card ≤ uc.factorization 2 := by
    dsimp [uc]
    rw [Nat.factorization_prod (fun q _ => by omega), Finsupp.finsetSum_apply]
    calc
      c.primeFactors.card = ∑ _q ∈ c.primeFactors, 1 := by simp
      _ ≤ ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqpr := Nat.prime_of_mem_primeFactors hq
        have hq2 : q ≠ 2 := fun h => not_two_dvd_of_odd hc (h ▸ Nat.dvd_of_mem_primeFactors hq)
        have hqodd : Odd (q ^ c.factorization q) := (hqpr.odd_of_ne_two hq2).pow
        have heven : 2 ∣ 1 + q ^ c.factorization q := by
          obtain ⟨k, hk⟩ := hqodd; exact ⟨k + 1, by omega⟩
        exact Nat.prime_two.factorization_pos_of_dvd (by omega) heven
  exact ⟨hS', hodd_bal, hledger, by omega⟩

lemma two_pow_mod_three_even (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, Nat.mul_mod, ih]
    norm_num

lemma two_pow_mod_three_odd (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, two_pow_mod_three_even k]

lemma two_pow_mod_five_four_mul (k : ℕ) : 2 ^ (4 * k) % 5 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 * k + 4 by omega, pow_add, Nat.mul_mod, ih]
    norm_num

lemma two_pow_mod_five_four_mul_add_two (k : ℕ) : 2 ^ (4 * k + 2) % 5 = 4 := by
  rw [pow_add, Nat.mul_mod, two_pow_mod_five_four_mul k]
  norm_num

lemma three_dvd_of_odd {a : ℕ} (ha : Odd a) : 3 ∣ 1 + 2 ^ a := by
  obtain ⟨k, rfl⟩ := ha
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, two_pow_mod_three_odd k]

lemma not_three_dvd_of_even {a : ℕ} (ha : Even a) : ¬ 3 ∣ 1 + 2 ^ a := by
  obtain ⟨k, rfl⟩ := ha
  rw [show k + k = 2 * k by omega, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, two_pow_mod_three_even k]
  norm_num

lemma five_dvd_of_mod_four_eq_two {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 1 + 2 ^ a := by
  have heq : a = 4 * (a / 4) + 2 := by omega
  rw [heq, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, two_pow_mod_five_four_mul_add_two (a / 4)]

lemma not_five_dvd_of_four_dvd {a : ℕ} (ha : 4 ∣ a) : ¬ 5 ∣ 1 + 2 ^ a := by
  obtain ⟨k, rfl⟩ := ha
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, two_pow_mod_five_four_mul k]
  norm_num

lemma prime_dvd_core_or_mem_simple {r c : ℕ} {S : Finset ℕ}
    (hr : r.Prime) (hS : ∀ p ∈ S, p.Prime) (hdvd : r ∣ c * ∏ p ∈ S, p) :
    r ∣ c ∨ r ∈ S := by
  rcases hr.dvd_mul.mp hdvd with h | h
  · exact Or.inl h
  · obtain ⟨p, hpS, hrp⟩ := (hr.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp h
    have heq : p = r := ((hS p hpS).dvd_iff_eq hr.ne_one).mp hrp
    exact Or.inr (heq ▸ hpS)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R16.H1 := by
  intro h1 h2 h3 c hc_odd hc_pow hc_ne
  let uc := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hf1 := h1 c hc_odd hc_pow hc_ne
  have hf2 := h2 c hc_odd hc_pow hc_ne
  have hf3 := h3 c hc_odd hc_pow hc_ne
  refine ((hf1.union hf2).union hf3).subset ?_
  intro a ha
  dsimp only at ha
  obtain ⟨ha5, S, hS4, hSIcc, hSp, hbal⟩ := ha
  have hu_eq :
      (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
        (1 + 2 ^ a) * uc :=
    sigma_mul_two_pow_odd (by omega) hc_odd
  rw [hu_eq] at hSIcc hbal
  obtain ⟨hS', hodd_bal, hledger, hcard_le⟩ :=
    odd_part_balance_and_ledger (by omega) hc_odd hSp hbal
  have hdvd_12a : 1 + 2 ^ a ∣ c * ∏ p ∈ S, p := by
    rw [← hodd_bal, mul_assoc]
    exact dvd_mul_right _ _
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => (hS' p hp).1
  by_cases hodd : Odd a
  · refine Or.inl (Or.inl ?_)
    have h3 : 3 ∣ 1 + 2 ^ a := three_dvd_of_odd hodd
    have h3mem : 3 ∣ c ∨ 3 ∈ S :=
      prime_dvd_core_or_mem_simple Nat.prime_three hSprime (h3.trans hdvd_12a)
    exact ⟨hodd, ha5, h3, S, hS4, hcard_le, hSIcc, hS', h3mem, hodd_bal, hledger⟩
  · have heven : Even a := Nat.not_odd_iff_even.mp hodd
    have hnot3 : ¬ 3 ∣ 1 + 2 ^ a := not_three_dvd_of_even heven
    by_cases hmod2 : a % 4 = 2
    · refine Or.inl (Or.inr ?_)
      have ha6 : 6 ≤ a := by omega
      have h5 : 5 ∣ 1 + 2 ^ a := five_dvd_of_mod_four_eq_two hmod2
      have h5mem : 5 ∣ c ∨ 5 ∈ S :=
        prime_dvd_core_or_mem_simple (by norm_num) hSprime (h5.trans hdvd_12a)
      exact ⟨hmod2, ha6, hnot3, h5, S, hS4, hcard_le, hSIcc, hS', h5mem, hodd_bal, hledger⟩
    · refine Or.inr ?_
      have h4 : 4 ∣ a := by obtain ⟨k, rfl⟩ := heven; omega
      have ha8 : 8 ≤ a := by obtain ⟨k, rfl⟩ := h4; omega
      have hnot5 : ¬ 5 ∣ 1 + 2 ^ a := not_five_dvd_of_four_dvd h4
      exact ⟨h4, ha8, hnot3, hnot5, S, hS4, hcard_le, hSIcc, hS', hodd_bal, hledger⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1
