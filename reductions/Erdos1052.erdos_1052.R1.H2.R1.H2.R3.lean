import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1

/-!
# Mod-24 kernel prime theorem and Fermat vs odd-cofactor exponent dichotomy for Erdos 1052 R1.H2.R1.H2

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H2` (uniform bound on `padicValNat 2 n` over the
admissible-kernel residue family).

Credit: @Narden91.

For every unitary perfect number `n` in the residue family (admissible repeated odd prime set `S`,
`4 | a` where `a = padicValNat 2 n`, `3 | n`), we prove unconditionally inside `main`:
1. `4 <= a` (from Subbarao-Warren `1 <= a` and `4 | a`) and `n.factorization 3 = 1`
   (since `3 | n` while every repeated odd prime `z in S` satisfies `128 <= z`).
2. Mod-24 forced kernel prime theorem (`exists_mod24_seed_kernel_prime`): from the residue
   condition at `N = S`, there exists `z in S` with `z.Prime`, `128 <= z`, `z | 2 ^ a + 1`,
   `z % 3 = 2`, `2 <= n.factorization z`, and `Even (n.factorization z)`. Since `4 | a`,
   the element `2 ^ (a / 4)` in `(ZMod z)ˣ` has multiplicative order exactly `8`, so `8 | z - 1`
   by Lagrange's theorem; combined with `z % 3 = 2`, this forces `z % 24 = 17` (hence `137 <= z`).
3. Fermat vs odd-cofactor exponent dichotomy on `u = ordCompl[2] a` (where `a = 2 ^ s * u`,
   `s = a.factorization 2 >= 2`, `Odd u`):
   - `H1` (Fermat-power exponents, `u = 1`, i.e. `a = 2 ^ s`): `2` has multiplicative order
     exactly `2 * a` in `(ZMod z)ˣ`, unconditionally forcing `2 * a | z - 1` (and `2 * a + 1 <= z`).
   - `H2` (composite odd-cofactor exponents, `3 <= u`): the strict Fermat divisor
     `2 ^ (2 ^ s) + 1` unconditionally divides `2 ^ a + 1` (via the odd-power algebraic
     factorization `1 + x ^ u = (1 + x) * g`), forcing `2 ^ (2 ^ s) + 1 | 2 ^ a + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private lemma factorization_prod_apply {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, f x ≠ 0) (q : ℕ) :
    (∏ x ∈ s, f x).factorization q = ∑ x ∈ s, (f x).factorization q := by
  rw [Nat.factorization_prod hf, Finsupp.finsetSum_apply]

private lemma even_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    obtain ⟨_, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [← sum_udiv_eq_prod hpos.ne']
    exact hsum
  have hfac_eq : n.factorization 2 = padicValNat 2 n :=
    Nat.factorization_def n Nat.prime_two
  by_contra h0
  have hf2 : n.factorization 2 = 0 := by omega
  have h2_not_dvd : ¬ 2 ∣ n := by
    intro hd
    have := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp hd
    omega
  have h2_not_pf : 2 ∉ n.primeFactors := fun h => h2_not_dvd (Nat.dvd_of_mem_primeFactors h)
  have hne : n ≠ 1 := by
    rintro rfl
    simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hcard1 : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr hpf_ne
  have hv_lhs : n.primeFactors.card ≤
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by
    rw [factorization_prod_apply n.primeFactors (fun p => 1 + p ^ n.factorization p)
      (fun _ _ => by positivity) 2]
    calc
      n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_ne2 : p ≠ 2 := fun h2 => h2_not_pf (h2 ▸ hp)
        have hodd : Odd (p ^ n.factorization p) :=
          ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp_ne2).pow
        have heven : 2 ∣ 1 + p ^ n.factorization p := by
          obtain ⟨t, ht⟩ := hodd
          exact ⟨t + 1, by omega⟩
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp heven
  have hv_rhs : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, hf2, add_zero]
  rw [hbal, hv_rhs] at hv_lhs
  have hcard_eq1 : n.primeFactors.card = 1 := by omega
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_eq1
  have hn_eq : n = q ^ n.factorization q := by
    have hself := (prod_primeFactors_pow_self hpos.ne').symm
    rw [hq_eq, Finset.prod_singleton] at hself
    exact hself
  rw [hq_eq, Finset.prod_singleton, ← hn_eq] at hbal
  omega

private lemma pow_two_order_dvd_pred {z r : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    {x : ZMod z} (hx : x ^ (2 ^ r) = -1) :
    2 ^ (r + 1) ∣ z - 1 := by
  let : Fact z.Prime := ⟨hz⟩
  have hneg1 : (-1 : ZMod z) ≠ 1 := by
    intro h
    have h2zero : (2 : ZMod z) = 0 := by linear_combination -h
    have hzdvd : z ∣ 2 := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using h2zero)
    exact hz2 (((Nat.dvd_prime Nat.prime_two).mp hzdvd).resolve_left hz.ne_one)
  have hxpow : x ^ (2 ^ (r + 1)) = 1 := by
    rw [pow_succ, pow_mul, hx]
    norm_num
  have hord_dvd : orderOf x ∣ 2 ^ (r + 1) := orderOf_dvd_of_pow_eq_one hxpow
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hj_eq_top : j = r + 1 := by
    by_contra hne
    have hj_le_r : j ≤ r := by omega
    have hdvd_r : orderOf x ∣ 2 ^ r := by
      rw [hj_eq]
      exact Nat.pow_dvd_pow 2 hj_le_r
    have hx1 : x ^ (2 ^ r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_r
    exact hneg1 (hx.symm.trans hx1)
  have hord_eq : orderOf x = 2 ^ (r + 1) := by rw [hj_eq, hj_eq_top]
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero r two_ne_zero)] at hx
    have h1 : (1 : ZMod z) = 0 := by linear_combination hx
    exact one_ne_zero h1
  let u : (ZMod z)ˣ := Units.mk0 x hx_ne
  have hu_pow : u ^ (z - 1) = 1 := by
    ext
    change x ^ (z - 1) = 1
    exact ZMod.pow_card_sub_one_eq_one hx_ne
  have hu_ord_dvd : orderOf u ∣ z - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hu_ord_eq : orderOf u = orderOf x := by
    simpa [u] using (orderOf_units (y := u)).symm
  rw [hu_ord_eq, hord_eq] at hu_ord_dvd
  exact hu_ord_dvd

private lemma eight_dvd_pred_of_four_dvd_exp {z a : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (h4 : 4 ∣ a) (hdvd : z ∣ 2 ^ a + 1) : 8 ∣ z - 1 := by
  let : Fact z.Prime := ⟨hz⟩
  obtain ⟨m, rfl⟩ := h4
  have hcast : (2 : ZMod z) ^ (4 * m) = -1 := by
    have h0 : ((2 ^ (4 * m) + 1 : ℕ) : ZMod z) = 0 := (ZMod.natCast_eq_zero_iff _ z).mpr hdvd
    push_cast at h0
    linear_combination h0
  have hx : ((2 : ZMod z) ^ m) ^ (2 ^ 2) = -1 := by
    rw [← pow_mul, show m * 2 ^ 2 = 4 * m by ring]
    exact hcast
  simpa using pow_two_order_dvd_pred hz hz2 (r := 2) hx

private lemma two_mul_pow_dvd_pred_of_fermat {z s : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hdvd : z ∣ 2 ^ (2 ^ s) + 1) : 2 * 2 ^ s ∣ z - 1 := by
  let : Fact z.Prime := ⟨hz⟩
  have hcast : (2 : ZMod z) ^ (2 ^ s) = -1 := by
    have h0 : ((2 ^ (2 ^ s) + 1 : ℕ) : ZMod z) = 0 := (ZMod.natCast_eq_zero_iff _ z).mpr hdvd
    push_cast at h0
    linear_combination h0
  have h := pow_two_order_dvd_pred hz hz2 (r := s) hcast
  rwa [pow_succ, mul_comm] at h

private lemma add_one_dvd_pow_odd_add_one (x m : ℕ) :
    x + 1 ∣ x ^ (2 * m + 1) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨g, hg⟩ := ih
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hle : x - 1 ≤ x ^ 2 * g := by
        have hpos : 0 < g := by
          by_contra hg0
          have hg0' : g = 0 := by omega
          rw [hg0', mul_zero] at hg
          omega
        have : x ≤ x ^ 2 := by nlinarith
        have : x ^ 2 ≤ x ^ 2 * g := Nat.le_mul_of_pos_right _ hpos
        omega
      refine ⟨x ^ 2 * g - (x - 1), ?_⟩
      have hpow' : x ^ (2 * (m + 1) + 1) = x ^ 2 * x ^ (2 * m + 1) := by
        rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega, pow_add]
      rw [hpow']
      zify [hle, show 1 ≤ x by omega]
      have hgZ : (x : ℤ) ^ (2 * m + 1) + 1 = ((x : ℤ) + 1) * (g : ℤ) := by exact_mod_cast hg
      linear_combination (x : ℤ) ^ 2 * hgZ

/-- Fermat-power exponent branch (`ordCompl[2] a = 1`, i.e., `a = 2 ^ s` with `s ≥ 2`):
the forced repeated prime `z ∈ S` satisfies `z % 24 = 17` and `2 * a ∣ z - 1`. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ordCompl[2] (padicValNat 2 n) = 1 → n.factorization 3 = 1 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      2 * padicValNat 2 n ∣ z - 1 ∧ Even (n.factorization z)) →
    padicValNat 2 n ≤ A₁

/-- Composite odd-cofactor exponent branch (`3 ≤ ordCompl[2] a`, `Odd (ordCompl[2] a)`):
the strict Fermat factor `2 ^ (2 ^ (a.factorization 2)) + 1` divides `2 ^ a + 1`, alongside the
forced repeated prime `z ∈ S` with `z % 24 = 17` and `Even (n.factorization z)`. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    3 ≤ ordCompl[2] (padicValNat 2 n) → Odd (ordCompl[2] (padicValNat 2 n)) →
    n.factorization 3 = 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      Even (n.factorization z)) →
    padicValNat 2 n ≤ A₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨A₁, hA₁⟩ := h1
  obtain ⟨A₂, hA₂⟩ := h2
  refine ⟨max A₁ A₂, fun n hn hnsq S hS hS128 hSprod h4a h3n hN => ?_⟩
  have ha1 : 1 ≤ padicValNat 2 n := even_of_isUnitaryPerfect hn
  have ha4 : 4 ≤ padicValNat 2 n := by
    obtain ⟨m, hm⟩ := h4a
    omega
  have hfac3 : n.factorization 3 = 1 := by
    have h3pos : 1 ≤ n.factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd hn.2.ne' h3n
    have hnot2 : ¬ 2 ≤ n.factorization 3 := by
      intro h2
      have h3sq : 3 ^ 2 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mpr h2
      have h3S : 3 ∈ S := (hS 3).mpr ⟨Nat.prime_three, by decide, h3sq⟩
      have := (hS128 3 h3S).1
      omega
    omega
  have hS_adm : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, (hS128 z hz).1, (hS128 z hz).2⟩
  obtain ⟨⟨z, hzS, hzdvd, hzmod3⟩, hzeven_all⟩ := hN S (Finset.Subset.refl S) hS_adm hSprod
  obtain ⟨hz_prime, hz_ne2, -⟩ := (hS z).mp hzS
  have hz128 : 128 ≤ z := (hS128 z hzS).1
  have hz_even : Even (n.factorization z) := hzeven_all z hzS hzmod3
  have h8 : 8 ∣ z - 1 := eight_dvd_pred_of_four_dvd_exp hz_prime hz_ne2 h4a hzdvd
  have hzmod24 : z % 24 = 17 := by omega
  have hz137 : 137 ≤ z := by omega
  let a := padicValNat 2 n
  let s := a.factorization 2
  let u := ordCompl[2] a
  have ha_eq : 2 ^ s * u = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hu_odd : Odd u := Nat.odd_iff.mpr (by
    have hnd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    omega)
  by_cases hu1 : u = 1
  · have ha_pow : a = 2 ^ s := by
      rw [← ha_eq, hu1, mul_one]
    have h2a_dvd : 2 * a ∣ z - 1 := by
      rw [ha_pow]
      exact two_mul_pow_dvd_pred_of_fermat hz_prime hz_ne2 (ha_pow ▸ hzdvd)
    exact (hA₁ n hn hnsq S hS hS128 hSprod ha4 h4a hu1 hfac3
      ⟨z, hzS, hz_prime, hz137, hzmod24, hzdvd, h2a_dvd, hz_even⟩).trans (le_max_left _ _)
  · have hu3 : 3 ≤ u := by
      obtain ⟨t, ht⟩ := hu_odd
      omega
    have ⟨m, hm⟩ := hu_odd
    have hferm_dvd : 2 ^ (2 ^ s) + 1 ∣ 2 ^ a + 1 := by
      have hexp : 2 ^ a = (2 ^ (2 ^ s)) ^ (2 * m + 1) := by
        rw [← pow_mul, ← hm, ha_eq]
      rw [hexp]
      exact add_one_dvd_pow_odd_add_one (2 ^ (2 ^ s)) m
    exact (hA₂ n hn hnsq S hS hS128 hSprod ha4 h4a hu3 hu_odd hfac3 hferm_dvd
      ⟨z, hzS, hz_prime, hz137, hzmod24, hzdvd, hz_even⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3
