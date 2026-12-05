import OMAStatements.S_mo_441440
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

namespace OMA.R_mo_441440_R1

/-!
# Reduction of `mo-441440` (Twin Primes with `4 ∣ p + 1`)

We prove a structural mod-12 and twin-prime equidistribution reduction (`H1 → H2 → main`):
1. **Exact Mod-12 Classification (`twin_prime_mod_twelve`, `infinite_iff_twelve_mul`):**
   Every twin prime `p ≥ 5` satisfies `p % 12 = 5 ∨ p % 12 = 11`, and `4 ∣ p + 1 ↔ 12 ∣ p + 1`;
   thus `main` is equivalent to `{k : ℕ | 1 ≤ k ∧ (12 * k - 1).Prime ∧ (12 * k + 1).Prime}.Infinite`.
2. **Exact Disjoint Mod-4 Partition (`card_twin_partition`):**
   Every twin prime `p` is odd, so `{p ≤ X | p.Prime ∧ (p + 2).Prime}` splits disjointly into
   `p % 4 = 1` and `4 ∣ p + 1` (`p % 4 = 3`).
3. **Maynard–Selberg Weighted Detection Criterion (`exists_twin_12k_of_weighted_sum`):**
   For any finite set `S` of positive integers and nonnegative weights `w : ℕ → ℝ`, if
   `∑ k ∈ S, w k < ∑ k ∈ S, w k * (1_{Prime(12k - 1)} + 1_{Prime(12k + 1)})`, then some
   `k ∈ S` yields a twin prime pair `(12 * k - 1, 12 * k + 1)`.
4. **Two Independent Open Hypotheses (`H1 → H2 → main`):**
   - `H1`: The Twin Prime Conjecture (`{p | p.Prime ∧ (p + 2).Prime}.Infinite`).
   - `H2`: Non-dominance of `p ≡ 1 (mod 4)` twin primes (`∀ M, ∃ X ≥ M, 3 * π₂^(1 mod 4)(X) ≤ 2 * π₂(X)`,
     matching the Hardy–Littlewood prediction `1 / 2 < 2 / 3`).
-/

/-- Every smaller twin prime `p` is odd, so either `p % 4 = 1` or `4 ∣ p + 1`. -/
lemma twin_prime_mod_four {p : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime) :
    p % 4 = 1 ∨ 4 ∣ p + 1 := by
  have hp2_le : 2 ≤ p := hp.two_le
  have hp_ne2 : p ≠ 2 := by
    intro h2
    subst h2
    exact absurd hp2 (by decide)
  have hodd : p % 2 = 1 := by
    have hndvd : ¬ (2 ∣ p) := fun hd => by
      rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
    omega
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · exact Or.inl h1
  · exact Or.inr ⟨(p + 1) / 4, by omega⟩

/-- Exact mod-12 classification: every twin prime `p ≥ 5` satisfies `p % 12 = 5 ∨ p % 12 = 11`. -/
lemma twin_prime_mod_twelve {p : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime) (h5 : 5 ≤ p) :
    p % 12 = 5 ∨ p % 12 = 11 := by
  have hnot2 : p % 2 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have hnot3 : p % 3 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have hnot3' : (p + 2) % 3 ≠ 0 := fun h => by
    rcases hp2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have hcases : p % 12 = 0 ∨ p % 12 = 1 ∨ p % 12 = 2 ∨ p % 12 = 3 ∨ p % 12 = 4 ∨ p % 12 = 5 ∨
      p % 12 = 6 ∨ p % 12 = 7 ∨ p % 12 = 8 ∨ p % 12 = 9 ∨ p % 12 = 10 ∨ p % 12 = 11 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h <;> omega

/-- Exact equivalence with `12 * k ± 1` twin primes. -/
lemma infinite_iff_twelve_mul :
    {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ 4 ∣ p + 1}.Infinite ↔
      {k : ℕ | 1 ≤ k ∧ (12 * k - 1).Prime ∧ (12 * k + 1).Prime}.Infinite := by
  constructor
  · intro hinf
    let S : Set ℕ := {p : ℕ | 5 ≤ p ∧ p.Prime ∧ (p + 2).Prime ∧ 4 ∣ p + 1}
    have hSinf : S.Infinite := by
      have hdiff : {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ 4 ∣ p + 1} \ {p : ℕ | p ≤ 4} ⊆ S := by
        rintro p ⟨⟨hp, hp2, h4⟩, hgt⟩
        exact ⟨by have : ¬ p ≤ 4 := hgt; omega, hp, hp2, h4⟩
      exact (hinf.sdiff (Set.finite_le_nat 4)).mono hdiff
    have hinj : Set.InjOn (fun p : ℕ => (p + 1) / 12) S := by
      rintro p₁ ⟨h5₁, hp₁, hp₁2, m₁, hm₁⟩ p₂ ⟨h5₂, hp₂, hp₂2, m₂, hm₂⟩ heq
      have h12₁ : p₁ % 12 = 11 := by
        rcases twin_prime_mod_twelve hp₁ hp₁2 h5₁ with h | h <;> omega
      have h12₂ : p₂ % 12 = 11 := by
        rcases twin_prime_mod_twelve hp₂ hp₂2 h5₂ with h | h <;> omega
      dsimp only at heq
      omega
    have hsub : (fun p : ℕ => (p + 1) / 12) '' S ⊆
        {k : ℕ | 1 ≤ k ∧ (12 * k - 1).Prime ∧ (12 * k + 1).Prime} := by
      rintro _ ⟨p, ⟨h5, hp, hp2, m, hm⟩, rfl⟩
      dsimp only
      have h12 : p % 12 = 11 := by
        rcases twin_prime_mod_twelve hp hp2 h5 with h | h <;> omega
      have hp_eq : 12 * ((p + 1) / 12) - 1 = p := by omega
      have hp2_eq : 12 * ((p + 1) / 12) + 1 = p + 2 := by omega
      exact ⟨by omega, by rwa [hp_eq], by rwa [hp2_eq]⟩
    exact (hSinf.image hinj).mono hsub
  · intro hinf
    let T : Set ℕ := {k : ℕ | 1 ≤ k ∧ (12 * k - 1).Prime ∧ (12 * k + 1).Prime}
    have hinj : Set.InjOn (fun k : ℕ => 12 * k - 1) T := by
      rintro k₁ ⟨hk₁, _, _⟩ k₂ ⟨hk₂, _, _⟩ heq
      dsimp only at heq
      omega
    have hsub : (fun k : ℕ => 12 * k - 1) '' T ⊆
        {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ 4 ∣ p + 1} := by
      rintro _ ⟨k, ⟨hk1, h1, h2⟩, rfl⟩
      dsimp only
      have hadd : 12 * k - 1 + 2 = 12 * k + 1 := by omega
      exact ⟨h1, by rwa [hadd], ⟨3 * k, by omega⟩⟩
    exact (hinf.image hinj).mono hsub

/-- Exact disjoint partition of twin primes up to `X` by residue modulo `4`. -/
lemma card_twin_partition (X : ℕ) :
    {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime}.ncard =
      {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime ∧ p % 4 = 1}.ncard +
      {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime ∧ 4 ∣ p + 1}.ncard := by
  let A : Set ℕ := {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime ∧ p % 4 = 1}
  let B : Set ℕ := {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime ∧ 4 ∣ p + 1}
  have hAfin : A.Finite := (Set.finite_le_nat X).subset (fun _ h => h.1)
  have hBfin : B.Finite := (Set.finite_le_nat X).subset (fun _ h => h.1)
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro p ⟨_, _, _, h1⟩ ⟨_, _, _, m, hm⟩
    omega
  have hunion : A ∪ B = {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime} := by
    ext p
    simp only [Set.mem_union, A, B]
    change (p ≤ X ∧ p.Prime ∧ (p + 2).Prime ∧ p % 4 = 1) ∨
        (p ≤ X ∧ p.Prime ∧ (p + 2).Prime ∧ 4 ∣ p + 1) ↔
      p ≤ X ∧ p.Prime ∧ (p + 2).Prime
    constructor
    · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      rcases twin_prime_mod_four h2 h3 with h4 | h4
      · exact Or.inl ⟨h1, h2, h3, h4⟩
      · exact Or.inr ⟨h1, h2, h3, h4⟩
  rw [← hunion, Set.ncard_union_eq hdisj hAfin hBfin]

/-- Maynard–Selberg weighted detection criterion for `(12 * k - 1, 12 * k + 1)` twin primes. -/
lemma exists_twin_12k_of_weighted_sum (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ k ∈ S, 0 ≤ w k)
    (hsum : ∑ k ∈ S, w k <
      ∑ k ∈ S, w k *
        ((if (12 * k - 1).Prime then (1 : ℝ) else 0) +
         (if (12 * k + 1).Prime then (1 : ℝ) else 0))) :
    ∃ k ∈ S, (12 * k - 1).Prime ∧ (12 * k + 1).Prime := by
  by_contra hnone
  push Not at hnone
  have hle : ∑ k ∈ S, w k *
      ((if (12 * k - 1).Prime then (1 : ℝ) else 0) +
       (if (12 * k + 1).Prime then (1 : ℝ) else 0)) ≤ ∑ k ∈ S, w k := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hnotboth := hnone k hk
    have hcoeff : (if (12 * k - 1).Prime then (1 : ℝ) else 0) +
        (if (12 * k + 1).Prime then (1 : ℝ) else 0) ≤ 1 := by
      by_cases h1 : (12 * k - 1).Prime
      · have h2 : ¬ (12 * k + 1).Prime := hnotboth h1
        simp [h1, h2]
      · by_cases h2 : (12 * k + 1).Prime <;> simp [h1, h2]
    calc
      w k * ((if (12 * k - 1).Prime then (1 : ℝ) else 0) +
          (if (12 * k + 1).Prime then (1 : ℝ) else 0))
          ≤ w k * 1 := mul_le_mul_of_nonneg_left hcoeff (hw k hk)
      _ = w k := mul_one _
  linarith

/-- Hypothesis `H1` (Twin Prime Conjecture): there are infinitely many twin prime pairs. -/
def H1 : Prop :=
  {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite

/-- Hypothesis `H2` (Non-Dominance of `p ≡ 1 (mod 4)` Twin Primes):
for arbitrarily large `X`, twin primes `p ≤ X` with `p % 4 = 1` account for at most `2 / 3`
of all twin primes up to `X` (Hardy–Littlewood predicts asymptotic proportion `1 / 2`). -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
    3 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime ∧ p % 4 = 1}.ncard ≤
      2 * {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime}.ncard

/-- Main reduction theorem: the Twin Prime Conjecture `H1` and non-dominance `H2` together
imply `OMA.S_mo_441440.main`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_441440.main := by
  intro h1 h2
  let T₃ : Set ℕ := {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ 4 ∣ p + 1}
  by_contra hnotinf
  have hT₃_fin : T₃.Finite := Set.not_infinite.mp hnotinf
  obtain ⟨s, hs_sub, hs_card⟩ := h1.exists_subset_card_eq (3 * T₃.ncard + 1)
  let M : ℕ := s.sup id
  obtain ⟨X, hMX, hX_bound⟩ := h2 M
  have hs_in_X : (s : Set ℕ) ⊆ {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime} := by
    intro p hp
    have hmem : p ∈ {p : ℕ | p.Prime ∧ (p + 2).Prime} := hs_sub hp
    have hp_le_M : p ≤ M := Finset.le_sup (f := id) hp
    exact ⟨le_trans hp_le_M hMX, hmem.1, hmem.2⟩
  have hTX_fin : {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime}.Finite :=
    (Set.finite_le_nat X).subset (fun _ h => h.1)
  have hTX_lb : 3 * T₃.ncard + 1 ≤ {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime}.ncard := by
    rw [← hs_card, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hs_in_X hTX_fin
  have hT₃X_le : {p : ℕ | p ≤ X ∧ p.Prime ∧ (p + 2).Prime ∧ 4 ∣ p + 1}.ncard ≤ T₃.ncard :=
    Set.ncard_le_ncard (fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2⟩) hT₃_fin
  have hpart := card_twin_partition X
  omega

end OMA.R_mo_441440_R1
