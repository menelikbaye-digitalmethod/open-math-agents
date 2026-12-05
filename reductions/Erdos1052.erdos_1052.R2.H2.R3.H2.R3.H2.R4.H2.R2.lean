import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R4.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R4.H2
-- Credit: @defahuman

/-!
# Mod-3 congruence lock, odd 2-adic valuation, and Cunningham block extraction (`R3.H2.R4.H2.R2`)

Along any high-jump shift chain `f 0, …, f L ∈ S` (`32 ∣ 1 + f i` and `ordCompl[2] (1 + f i) = f (i + 1)`):
1. `chain_step_props`: every link satisfies `2 ^ (1 + f i).factorization 2 * f (i + 1) = 1 + f i`,
   `95 ≤ f i`, and `f (i + 1) < f i`, making `f` strictly decreasing (`chain_strictAnti`) and injective.
2. `chain_mod3_and_dichotomy`: whenever `i + 3 ≤ L`, none of `f i`, `f (i + 1)`, `f (i + 2)` is divisible
   by `3`, forcing `f i % 3 = 1`, `f (i + 1) % 3 = 1`, and `Odd ((1 + f i).factorization 2)`. Since
   `5 ≤ (1 + f i).factorization 2`, either `1 + f i = 32 * f (i + 1)` or `128 ∣ 1 + f i`.
3. `main`: partitioning a chain of length `(K₁ + 1) * (L₂ + 1) + 2` into `K₁ + 1` disjoint blocks of
   length `L₂ + 1` either produces `K₁ + 1` distinct primes in `S` with `128 ∣ 1 + q` (contradicting `H1`)
   or isolates a pure linear Cunningham subchain `1 + g j = 32 * g (j + 1)` with `g j % 3 = 1` (contradicting `H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4_H2_R2

open Finset
open scoped BigOperators Classical

lemma pow_two_mul_mod_three (m : ℕ) : 2 ^ (2 * m) % 3 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    rfl

lemma chain_step_props {u M : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}
    (hsub : S ⊆ Finset.Icc 3 u)
    (hfS : ∀ i ≤ M, f i ∈ S)
    (hchain : ∀ i < M, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1))
    {i : ℕ} (hi : i < M) :
    2 ^ (1 + f i).factorization 2 * f (i + 1) = 1 + f i ∧
      5 ≤ (1 + f i).factorization 2 ∧ 95 ≤ f i ∧ f (i + 1) < f i := by
  have hf1 : 3 ≤ f (i + 1) := (Finset.mem_Icc.mp (hsub (hfS (i + 1) (by omega)))).1
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (1 + f i) 2
  rw [Nat.factorization_def (1 + f i) Nat.prime_two] at *
  have hmul' : 2 ^ (1 + f i).factorization 2 * f (i + 1) = 1 + f i := by
    have h0 := Nat.ordProj_mul_ordCompl_eq_self (1 + f i) 2
    rwa [(hchain i hi).2] at h0
  have h32 : 2 ^ 5 ∣ 1 + f i := by simpa using (hchain i hi).1
  have hv5 : 5 ≤ (1 + f i).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h32
  have hpow : 32 ≤ 2 ^ (1 + f i).factorization 2 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (1 + f i).factorization 2 := Nat.pow_le_pow_right (by decide) hv5
  have hle : 32 * f (i + 1) ≤ 1 + f i := by
    calc 32 * f (i + 1) ≤ 2 ^ (1 + f i).factorization 2 * f (i + 1) :=
          Nat.mul_le_mul_right _ hpow
      _ = 1 + f i := hmul'
  exact ⟨hmul', hv5, by omega, by omega⟩

lemma chain_strictAnti {M : ℕ} {f : ℕ → ℕ}
    (hdesc : ∀ i < M, f (i + 1) < f i) :
    ∀ {i j : ℕ}, i < j → j ≤ M → f j < f i := by
  intro i j hij hjM
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    · exact hdesc i (by omega)
    · exact (hdesc j (by omega)).trans (ih hlt (by omega))

lemma not_three_dvd_of_prime_ge {p : ℕ} (hp : p.Prime) (h95 : 95 ≤ p) : ¬ 3 ∣ p := by
  intro hd
  have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
  omega

lemma not_three_dvd_two_pow_mul {k q : ℕ} (hq : ¬ 3 ∣ q) : ¬ 3 ∣ 2 ^ k * q := by
  intro hd
  rcases Nat.prime_three.dvd_mul.mp hd with hd2 | hdq
  · have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hd2
    omega
  · exact hq hdq

lemma chain_mod3_and_dichotomy {b u M : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}
    (hsub : S ⊆ Finset.Icc 3 u)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b)
    (hfS : ∀ i ≤ M, f i ∈ S)
    (hchain : ∀ i < M, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) :
    (∀ i, i + 2 ≤ M → f i % 3 = 1) ∧
      (∀ i, i + 3 ≤ M → 1 + f i = 32 * f (i + 1) ∨ 128 ∣ 1 + f i) := by
  have hmod1 : ∀ i, i + 2 ≤ M → f i % 3 = 1 := by
    intro i hi2
    obtain ⟨hmul0, _, h95_0, _⟩ := chain_step_props hsub hfS hchain (show i < M by omega)
    obtain ⟨_, _, h95_1, _⟩ := chain_step_props hsub hfS hchain (show i + 1 < M by omega)
    have hno0 : ¬ 3 ∣ f i := not_three_dvd_of_prime_ge (hS (f i) (hfS i (by omega))).1 h95_0
    have hno1 : ¬ 3 ∣ f (i + 1) :=
      not_three_dvd_of_prime_ge (hS (f (i + 1)) (hfS (i + 1) (by omega))).1 h95_1
    have hno_succ : ¬ 3 ∣ 1 + f i := hmul0 ▸ not_three_dvd_two_pow_mul hno1
    omega
  refine ⟨hmod1, fun i hi3 => ?_⟩
  have hm0 : f i % 3 = 1 := hmod1 i (by omega)
  have hm1 : f (i + 1) % 3 = 1 := hmod1 (i + 1) (by omega)
  obtain ⟨hmul, hv5, _, _⟩ := chain_step_props hsub hfS hchain (show i < M by omega)
  set k := (1 + f i).factorization 2
  have hk_odd : k % 2 = 1 := by
    by_contra hne
    have hkeven : k = 2 * (k / 2) := by omega
    have hpow1 : 2 ^ k % 3 = 1 := by
      rw [hkeven]
      exact pow_two_mul_mod_three (k / 2)
    have hlhs : (2 ^ k * f (i + 1)) % 3 = 1 := by
      rw [Nat.mul_mod, hpow1, hm1]
    have hrhs : (1 + f i) % 3 = 2 := by omega
    rw [hmul] at hlhs
    omega
  by_cases hk5 : k = 5
  · left
    rw [← hmul, hk5]
    ring
  · right
    have hk7 : 7 ≤ k := by omega
    have hdvd7 : 2 ^ 7 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk7
    have hdvd_lhs : 2 ^ k ∣ 1 + f i := ⟨f (i + 1), hmul.symm⟩
    simpa only [show (2 : ℕ) ^ 7 = 128 by norm_num] using hdvd7.trans hdvd_lhs

/-- Uniform bound on internal shift primes in `S` whose shift is divisible by `128`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K₁ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      (S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧ 128 ∣ 1 + q)).card ≤ K₁

/-- Uniform length bound for pure linear Cunningham chains `1 + g j = 32 * g (j + 1)` in `S`
locked into the `1 (mod 3)` residue class. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L₂ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      ∀ g : ℕ → ℕ, (∀ j ≤ L₂, g j ∈ S ∧ g j % 3 = 1) →
      (∀ j < L₂, 1 + g j = 32 * g (j + 1)) → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨L₂, hL₂⟩ := h2 c hc hpow
  let L := (K₁ + 1) * (L₂ + 1) + 2
  refine ⟨L, ?_⟩
  intro a S b u ha hS4 hsub hS hbal f hfS hchain hcons _hLbud
  have hdesc : ∀ i < L, f (i + 1) < f i :=
    fun i hi => (chain_step_props hsub hfS hchain hi).2.2.2
  obtain ⟨hmod1, hdich⟩ := chain_mod3_and_dichotomy hsub hS hfS hchain
  have hbad_block : ∀ m < K₁ + 1, ∃ j < L₂, 128 ∣ 1 + f (m * (L₂ + 1) + j) := by
    intro m hm
    by_contra hno
    push_neg at hno
    refine hL₂ a S ha hS4 hsub hS hbal hcons (fun j => f (m * (L₂ + 1) + j)) ?_ ?_
    · intro j hj
      have hidx2 : m * (L₂ + 1) + j + 2 ≤ L := by
        have hmle : m ≤ K₁ := by omega
        have hmul_le : m * (L₂ + 1) ≤ K₁ * (L₂ + 1) := Nat.mul_le_mul_right _ hmle
        dsimp [L]
        nlinarith
      exact ⟨hfS _ (by omega), hmod1 _ hidx2⟩
    · intro j hj
      have hidx3 : m * (L₂ + 1) + j + 3 ≤ L := by
        have hmle : m ≤ K₁ := by omega
        have hmul_le : m * (L₂ + 1) ≤ K₁ * (L₂ + 1) := Nat.mul_le_mul_right _ hmle
        dsimp [L]
        nlinarith
      rcases hdich (m * (L₂ + 1) + j) hidx3 with heq32 | h128
      · simpa only [Nat.add_assoc] using heq32
      · exact False.elim (hno j hj h128)
  let pick : ℕ → ℕ := fun m =>
    if hm : m < K₁ + 1 then m * (L₂ + 1) + Classical.choose (hbad_block m hm) else 0
  let W := S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧ 128 ∣ 1 + q)
  have hmap_mem : ∀ m ∈ Finset.range (K₁ + 1), f (pick m) ∈ W := by
    intro m hmR
    have hm : m < K₁ + 1 := Finset.mem_range.mp hmR
    have hspec := Classical.choose_spec (hbad_block m hm)
    have hpick_eq : pick m = m * (L₂ + 1) + Classical.choose (hbad_block m hm) := dif_pos hm
    have hpick_lt : pick m < L := by
      rw [hpick_eq]
      have hmle : m ≤ K₁ := by omega
      have hmul_le : m * (L₂ + 1) ≤ K₁ * (L₂ + 1) := Nat.mul_le_mul_right _ hmle
      have hjlt : Classical.choose (hbad_block m hm) < L₂ := hspec.1
      dsimp [L]
      nlinarith
    refine Finset.mem_filter.mpr ⟨hfS (pick m) (by omega), ?_, ?_⟩
    · rw [(hchain (pick m) hpick_lt).2]
      exact hfS (pick m + 1) (by omega)
    · rw [hpick_eq]
      exact hspec.2
  have hinj_fpick : Set.InjOn (fun m => f (pick m)) (Finset.range (K₁ + 1) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ hfeq
    have hm1 : m₁ < K₁ + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hm₁)
    have hm2 : m₂ < K₁ + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hm₂)
    have hpick_eq1 : pick m₁ = m₁ * (L₂ + 1) + Classical.choose (hbad_block m₁ hm1) := dif_pos hm1
    have hpick_eq2 : pick m₂ = m₂ * (L₂ + 1) + Classical.choose (hbad_block m₂ hm2) := dif_pos hm2
    have hp1_lt : pick m₁ ≤ L := by
      rw [hpick_eq1]
      have hmul_le : m₁ * (L₂ + 1) ≤ K₁ * (L₂ + 1) := Nat.mul_le_mul_right _ (by omega)
      have hjlt := (Classical.choose_spec (hbad_block m₁ hm1)).1
      dsimp [L]
      nlinarith
    have hp2_lt : pick m₂ ≤ L := by
      rw [hpick_eq2]
      have hmul_le : m₂ * (L₂ + 1) ≤ K₁ * (L₂ + 1) := Nat.mul_le_mul_right _ (by omega)
      have hjlt := (Classical.choose_spec (hbad_block m₂ hm2)).1
      dsimp [L]
      nlinarith
    have hpick_eq : pick m₁ = pick m₂ := by
      by_contra hpne
      rcases lt_or_gt_of_ne hpne with hlt | hgt
      · exact (chain_strictAnti hdesc hlt hp2_lt).ne hfeq.symm
      · exact (chain_strictAnti hdesc hgt hp1_lt).ne hfeq
    rw [hpick_eq1, hpick_eq2] at hpick_eq
    have hj1 : Classical.choose (hbad_block m₁ hm1) < L₂ + 1 := by
      have := (Classical.choose_spec (hbad_block m₁ hm1)).1; omega
    have hj2 : Classical.choose (hbad_block m₂ hm2) < L₂ + 1 := by
      have := (Classical.choose_spec (hbad_block m₂ hm2)).1; omega
    by_contra hm_ne
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · have hle : (m₁ + 1) * (L₂ + 1) ≤ m₂ * (L₂ + 1) := Nat.mul_le_mul_right _ hlt
      nlinarith
    · have hle : (m₂ + 1) * (L₂ + 1) ≤ m₁ * (L₂ + 1) := Nat.mul_le_mul_right _ hgt
      nlinarith
  have himg_sub : (Finset.range (K₁ + 1)).image (fun m => f (pick m)) ⊆ W := by
    intro q hq
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
    exact hmap_mem m hm
  have hcard_W : K₁ + 1 ≤ W.card := by
    calc K₁ + 1 = (Finset.range (K₁ + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (K₁ + 1)).image (fun m => f (pick m))).card :=
          (Finset.card_image_of_injOn hinj_fpick).symm
      _ ≤ W.card := Finset.card_le_card himg_sub
  have hW_le : W.card ≤ K₁ := hK₁ a S ha hS4 hsub hS hbal hcons
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4_H2_R2
