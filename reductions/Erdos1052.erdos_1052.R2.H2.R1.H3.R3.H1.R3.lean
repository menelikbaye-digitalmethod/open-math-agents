import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3

/-!
# Out-degree anatomy and unconditional core elimination of non-Mersenne leaves

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3.H1` (uniformly bounding `S.card`
for multi-prime odd powerful cores `c`) by decomposing `S` according to the outgoing
shift-graph degree `deg_S^+(p) = (S.filter (fun q => q ∣ 1 + p)).card`, completely
distinct from merged `R1` (incoming supply) and merged `R2` (exponent parity):

1. Unconditionally inside `main`, we prove that every non-Mersenne leaf
   `p ∈ L = {p ∈ S | 1 < ordCompl[2] (1 + p) ∧ ∀ q ∈ S, ¬ q ∣ 1 + p}` has
   `ordCompl[2] (1 + p)` coprime to `2 * 2 ^ a * ∏ x ∈ S, x`, forcing
   `(∏ p ∈ L, ordCompl[2] (1 + p)) ∣ c` and hence `3 ^ L.card ≤ c` and `L.card ≤ c`.
2. Eliminating `{3}` (`+ 1`) and proving the quadratic `2`-adic Mersenne budget
   `M.card ^ 2 + 2 * M.card ≤ a + 1` for Mersenne sinks `M` (`3 < p`, `ordCompl[2] (1 + p) = 1`),
   we split the remaining vertices into:
   - `H1`: Mersenne sinks `M` (carrying `M.card ^ 2 + 2 * M.card ≤ a + 1`),
   - `H2`: unary internal shift vertices (`deg_S^+(p) = 1`),
   - `H3`: branching internal shift vertices (`2 ≤ deg_S^+(p)`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R3

open scoped Classical

/-- Uniform bound on Mersenne sinks `p ∈ S` (`3 < p`, `ordCompl[2] (1 + p) = 1`),
carrying the proven quadratic 2-adic Mersenne-exponent budget. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      let M := S.filter (fun p => 3 < p ∧ ordCompl[2] (1 + p) = 1)
      M.card ^ 2 + 2 * M.card ≤ a + 1 →
      M.card ≤ K

/-- Uniform bound on unary internal shift vertices `p ∈ S` having exactly one child
`q ∈ S` dividing `1 + p`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => (S.filter (fun q => q ∣ 1 + p)).card = 1)).card ≤ K

/-- Uniform bound on branching internal shift vertices `p ∈ S` having at least two
distinct children `q ∈ S` dividing `1 + p`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => 2 ≤ (S.filter (fun q => q ∣ 1 + p)).card)).card ≤ K

lemma non_mersenne_leaves_card_le_core {a c : ℕ} {S L : Finset ℕ} (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p)
    (hLS : L ⊆ S)
    (hL : ∀ p ∈ L, 1 < ordCompl[2] (1 + p) ∧ ∀ q ∈ S, ¬ q ∣ 1 + p) :
    L.card ≤ c := by
  have hdvd_rhs : (∏ p ∈ L, ordCompl[2] (1 + p)) ∣ (2 * (2 ^ a * c)) * ∏ p ∈ S, p := by
    have h1 : (∏ p ∈ L, ordCompl[2] (1 + p)) ∣ ∏ p ∈ L, (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.ordCompl_dvd (1 + p) 2)
    have h2 : (∏ p ∈ L, (1 + p)) ∣ ∏ p ∈ S, (1 + p) :=
      Finset.prod_dvd_prod_of_subset L S (fun p => 1 + p) hLS
    rw [← hbal]
    exact (h1.trans h2).trans (dvd_mul_left _ _)
  have hcop_two : Nat.Coprime (∏ p ∈ L, ordCompl[2] (1 + p)) 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p _
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (show 1 + p ≠ 0 by omega))).symm
  have hcop_pow2 : Nat.Coprime (∏ p ∈ L, ordCompl[2] (1 + p)) (2 * 2 ^ a) :=
    hcop_two.mul_right (hcop_two.pow_right a)
  have hcop_S : Nat.Coprime (∏ p ∈ L, ordCompl[2] (1 + p)) (∏ q ∈ S, q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hqS
    apply Nat.coprime_prod_left_iff.mpr
    intro p hpL
    have hq := (hS q hqS).1
    exact (hq.coprime_iff_not_dvd.mpr fun h =>
      (hL p hpL).2 q hqS (h.trans (Nat.ordCompl_dvd (1 + p) 2))).symm
  have hrearr : (2 * (2 ^ a * c)) * ∏ p ∈ S, p = ((2 * 2 ^ a) * ∏ p ∈ S, p) * c := by ring
  rw [hrearr] at hdvd_rhs
  have hdvd_c : (∏ p ∈ L, ordCompl[2] (1 + p)) ∣ c :=
    (hcop_pow2.mul_right hcop_S).dvd_of_dvd_mul_left hdvd_rhs
  have hprod_le_c : ∏ p ∈ L, ordCompl[2] (1 + p) ≤ c := Nat.le_of_dvd hc.pos hdvd_c
  have hge3 : ∀ p ∈ L, 3 ≤ ordCompl[2] (1 + p) := by
    intro p hpL
    have hgt1 := (hL p hpL).1
    have hodd : Odd (ordCompl[2] (1 + p)) := by
      rw [Nat.odd_iff]
      by_contra h
      exact Nat.not_dvd_ordCompl Nat.prime_two (show 1 + p ≠ 0 by omega)
        (Nat.dvd_of_mod_eq_zero (by omega))
    obtain ⟨k, hk⟩ := hodd
    omega
  have hpow3_le : 3 ^ L.card ≤ ∏ p ∈ L, ordCompl[2] (1 + p) := by
    calc 3 ^ L.card = ∏ _p ∈ L, (3 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ L, ordCompl[2] (1 + p) := Finset.prod_le_prod' (fun p hp => hge3 p hp)
  have hcard_lt : L.card < 3 ^ L.card := by
    calc L.card < 2 ^ L.card := Nat.lt_two_pow_self
      _ ≤ 3 ^ L.card := Nat.pow_le_pow_left (by decide) L.card
  omega

lemma mersenne_exp_ge_three_and_odd {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hmer : ordCompl[2] (1 + q) = 1) :
    3 ≤ (1 + q).factorization 2 ∧ Odd ((1 + q).factorization 2) := by
  let e := (1 + q).factorization 2
  have h2e : 2 ^ e = 1 + q := by
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hmer, mul_one] at hfac
    exact hfac
  have he3 : 3 ≤ e := by
    by_contra! hlt
    interval_cases e <;> norm_num at h2e <;> omega
  have he_odd : Odd e := by
    rw [Nat.odd_iff]
    by_contra heven
    have h2dvd : 2 ∣ e := by omega
    obtain ⟨m, hm⟩ := h2dvd
    have hm2 : 2 ≤ m := by omega
    have h2m_ge4 : 4 ≤ 2 ^ m := calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
    have hfactor : q = (2 ^ m - 1) * (2 ^ m + 1) := by
      have h1 : 1 ≤ 2 ^ m := by omega
      have h2 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
      rw [hm] at h2e
      zify [h1, h2] at h2e ⊢
      rw [mul_comm 2 m, pow_mul] at h2e
      linarith [show ((2 ^ m : ℤ) ^ 2 - 1) = ((2 ^ m : ℤ) - 1) * ((2 ^ m : ℤ) + 1) by ring]
    have hdvd_sub : 2 ^ m - 1 ∣ q := ⟨2 ^ m + 1, hfactor⟩
    rcases hq.eq_one_or_self_of_dvd (2 ^ m - 1) hdvd_sub with h1 | hself
    · omega
    · have hgt : 2 ^ m - 1 < (2 ^ m - 1) * (2 ^ m + 1) :=
        lt_mul_of_one_lt_right (by omega) (by omega)
      omega
  exact ⟨he3, he_odd⟩

lemma sum_odd_ge_three (E : Finset ℕ) (hE : ∀ e ∈ E, 3 ≤ e ∧ Odd e) :
    E.card ^ 2 + 2 * E.card ≤ ∑ e ∈ E, e := by
  induction E using Finset.induction_on_max with
  | empty => simp
  | insert m s hmax ih =>
    have hm_not : m ∉ s := fun hm => (hmax m hm).false
    have hm_mem : m ∈ insert m s := Finset.mem_insert_self m s
    have hm_prop : 3 ≤ m ∧ Odd m := hE m hm_mem
    have hs_prop : ∀ e ∈ s, 3 ≤ e ∧ Odd e := fun e he => hE e (Finset.mem_insert_of_mem he)
    have hih := ih hs_prop
    have hm_ge : 2 * s.card + 3 ≤ m := by
      have hsub : s.image (fun e => (e - 3) / 2) ⊆ Finset.range ((m - 3) / 2) := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        have he_lt := hmax e he
        obtain ⟨he3, ⟨k, hk⟩⟩ := hs_prop e he
        obtain ⟨j, hj⟩ := hm_prop.2
        exact Finset.mem_range.mpr (by omega)
      have hinj : Set.InjOn (fun e => (e - 3) / 2) (s : Set ℕ) := by
        intro x hx y hy heq
        obtain ⟨hx3, ⟨kx, hkx⟩⟩ := hs_prop x hx
        obtain ⟨hy3, ⟨ky, hky⟩⟩ := hs_prop y hy
        dsimp only at heq
        omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
      obtain ⟨j, hj⟩ := hm_prop.2
      omega
    rw [Finset.card_insert_of_notMem hm_not, Finset.sum_insert hm_not]
    nlinarith

lemma mersenne_card_quad_bound {a c : ℕ} {S M : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hMS : M ⊆ S) (hM : ∀ q ∈ M, 3 < q ∧ ordCompl[2] (1 + q) = 1) :
    M.card ^ 2 + 2 * M.card ≤ a + 1 := by
  let f : ℕ → ℕ := fun q => (1 + q).factorization 2
  have hinj : Set.InjOn f (M : Set ℕ) := by
    intro x hx y hy hxy
    have hfx := Nat.ordProj_mul_ordCompl_eq_self (1 + x) 2
    have hfy := Nat.ordProj_mul_ordCompl_eq_self (1 + y) 2
    rw [(hM x hx).2, mul_one] at hfx
    rw [(hM y hy).2, mul_one] at hfy
    have : 1 + x = 1 + y := by rw [← hfx, ← hfy]; exact congrArg (2 ^ ·) hxy
    omega
  have hE : ∀ e ∈ M.image f, 3 ≤ e ∧ Odd e := by
    intro e he
    obtain ⟨q, hqM, rfl⟩ := Finset.mem_image.mp he
    exact mersenne_exp_ge_three_and_odd (hS q (hMS hqM)).1 (hM q hqM).1 (hM q hqM).2
  have hsum_quad : M.card ^ 2 + 2 * M.card ≤ ∑ q ∈ M, f q := by
    have h := sum_odd_ge_three (M.image f) hE
    rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at h
    exact h
  have hdvd_prod : (∏ q ∈ M, (1 + q)) ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    rw [← hbal]
    exact (Finset.prod_dvd_prod_of_subset M S (fun q => 1 + q) hMS).trans (dvd_mul_left _ _)
  have hprodM_ne0 : (∏ q ∈ M, (1 + q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hprodS_ne0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hrhs_ne0 : 2 * (2 ^ a * c) * (∏ p ∈ S, p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne')) hprodS_ne0
  have hval_le := (Nat.factorization_le_iff_dvd hprodM_ne0 hrhs_ne0).mpr hdvd_prod 2
  have hlhs_val : (∏ q ∈ M, (1 + q)).factorization 2 = ∑ q ∈ M, f q := by
    rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply]
  have h2c : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have h2S : ¬ 2 ∣ ∏ p ∈ S, p := by
    intro hd
    obtain ⟨p, hp, h2p⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp hd
    have hp2 : p = 2 := ((hS p hp).1.dvd_iff_eq Nat.prime_two.ne_one).mp h2p
    subst hp2
    exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have hrhs_val : (2 * (2 ^ a * c) * (∏ p ∈ S, p)).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul (mul_ne_zero (by decide) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne')) hprodS_ne0,
      Nat.factorization_mul (by decide) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne'),
      Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne',
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, Nat.factorization_eq_zero_of_not_dvd h2S]
    omega
  rw [hlhs_val, hrhs_val] at hval_le
  exact hsum_quad.trans hval_le

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3.H1 := by
  intro h1 h2 h3 c hc hpow hcard
  obtain ⟨K1, hK1⟩ := h1 c hc hpow hcard
  obtain ⟨K2, hK2⟩ := h2 c hc hpow hcard
  obtain ⟨K3, hK3⟩ := h3 c hc hpow hcard
  refine ⟨1 + c + K1 + K2 + K3, ?_⟩
  intro a S b u ha hS4 hSsub hS hbal
  let L := S.filter (fun p => 1 < ordCompl[2] (1 + p) ∧ ∀ q ∈ S, ¬ q ∣ 1 + p)
  let M := S.filter (fun p => 3 < p ∧ ordCompl[2] (1 + p) = 1)
  let U := S.filter (fun p => (S.filter (fun q => q ∣ 1 + p)).card = 1)
  let B := S.filter (fun p => 2 ≤ (S.filter (fun q => q ∣ 1 + p)).card)
  have hL_le : L.card ≤ c :=
    non_mersenne_leaves_card_le_core hc hS hbal (Finset.filter_subset _ S)
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hM_quad : M.card ^ 2 + 2 * M.card ≤ a + 1 :=
    mersenne_card_quad_bound (by omega : 0 < a) hc hS hbal (Finset.filter_subset _ S)
      (fun q hq => (Finset.mem_filter.mp hq).2)
  have hM_le : M.card ≤ K1 := hK1 a S ha hS4 hSsub hS hbal hM_quad
  have hU_le : U.card ≤ K2 := hK2 a S ha hS4 hSsub hS hbal
  have hB_le : B.card ≤ K3 := hK3 a S ha hS4 hSsub hS hbal
  have hcover : S ⊆ ((({3} : Finset ℕ) ∪ L) ∪ M) ∪ (U ∪ B) := by
    intro p hpS
    let deg := (S.filter (fun q => q ∣ 1 + p)).card
    by_cases hdeg0 : deg = 0
    · have hno : ∀ q ∈ S, ¬ q ∣ 1 + p := by
        intro q hqS hqp
        have hpos : 0 < deg := Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqS, hqp⟩⟩
        omega
      have hp3le : 3 ≤ p := (Finset.mem_Icc.mp (hSsub hpS)).1
      by_cases hp3 : p = 3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_singleton.mpr hp3)))
      have hoc_pos : 0 < ordCompl[2] (1 + p) := Nat.ordCompl_pos 2 (show 1 + p ≠ 0 by omega)
      by_cases hmer : ordCompl[2] (1 + p) = 1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hpS, by omega, hmer⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hpS, by omega, hno⟩)))
    · by_cases hdeg1 : deg = 1
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hpS, hdeg1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hpS, by omega⟩))
  calc S.card
      ≤ (((({3} : Finset ℕ) ∪ L) ∪ M) ∪ (U ∪ B)).card := Finset.card_le_card hcover
    _ ≤ ((({3} : Finset ℕ) ∪ L) ∪ M).card + (U ∪ B).card := Finset.card_union_le _ _
    _ ≤ ((({3} : Finset ℕ) ∪ L).card + M.card) + (U.card + B.card) :=
        Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
    _ ≤ ((({3} : Finset ℕ).card + L.card) + M.card) + (U.card + B.card) :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    _ ≤ 1 + c + K1 + K2 + K3 := by
        rw [Finset.card_singleton]
        omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R3
