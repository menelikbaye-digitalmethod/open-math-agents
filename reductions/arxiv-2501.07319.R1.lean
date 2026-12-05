import OMAStatements.S_arxiv_2501_07319
import Mathlib

/-!
# Reduction R1 for Persistence of Associated Primes of Homological Shift Ideals (arxiv-2501.07319)

We prove that for every finite graph `G`, field `K`, and exponent `k`,
1. `(edgeIdeal K G) ^ k` is a monomial ideal (spanned by its monomial elements),
2. for any ideal `J` in `MvPolynomial (Fin n) K`, `HasKoszulHomology J a 0` holds
   if and only if `monomial a 1` is a minimal monomial element of `J`,
3. consequently `shiftIdeal ((edgeIdeal K G) ^ k) 0 = (edgeIdeal K G) ^ k`, and
4. when `G = ⊥` (no edges) and `1 <= k`, `(edgeIdeal K G) ^ k = ⊥`, so the
   inclusion holds trivially.

This reduces Conjecture A of arxiv-2501.07319 to:
- `H1`: the `i = 0` case simplified to ordinary powers of edge ideals
  `associatedToQuotient ((edgeIdeal K G) ^ k) ⊆ associatedToQuotient ((edgeIdeal K G) ^ (k + 1))`
  (the known persistence theorem of Martinez-Bernal, Morey, and Villarreal 2012), and
- `H2`: the open core for genuine homological shifts `1 <= i <= k` and nonempty graphs `G ≠ ⊥`.
-/

namespace OMA.R_arxiv_2501_07319_R1

open OMA.S_arxiv_2501_07319

/-- H1: Persistence of associated primes for ordinary powers of edge ideals
(Martinez-Bernal, Morey, and Villarreal 2012), obtained from `i = 0` via
`shiftIdeal ((edgeIdeal K G) ^ k) 0 = (edgeIdeal K G) ^ k`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (k : ℕ),
    G ≠ ⊥ → 1 ≤ k →
    associatedToQuotient ((edgeIdeal K G) ^ k) ⊆
      associatedToQuotient ((edgeIdeal K G) ^ (k + 1))

/-- H2: Open core of Conjecture A for positive homological shift degrees `1 <= i <= k`
and graphs with at least one edge. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (i k : ℕ),
    G ≠ ⊥ → 1 ≤ i → i ≤ k →
    associatedToQuotient (shiftIdeal ((edgeIdeal K G) ^ k) i) ⊆
      associatedToQuotient (shiftIdeal ((edgeIdeal K G) ^ (k + 1)) i)

section Helpers

private lemma edgeIdeal_bot {n : ℕ} (K : Type) [Field K] :
    edgeIdeal K (⊥ : SimpleGraph (Fin n)) = ⊥ := by
  unfold edgeIdeal
  rw [Ideal.span_eq_bot]
  intro f hf
  rcases hf with ⟨u, v, huv, _⟩
  exact False.elim huv

private lemma edgeIdeal_eq_span_monomials {n : ℕ} (K : Type) [Field K]
    (G : SimpleGraph (Fin n)) :
    ∃ A : Set (Exponent n),
      edgeIdeal K G = Ideal.span {f | ∃ a ∈ A, f = MvPolynomial.monomial a (1 : K)} := by
  refine ⟨{a | ∃ u v : Fin n, G.Adj u v ∧ a = Finsupp.single u 1 + Finsupp.single v 1}, ?_⟩
  unfold edgeIdeal
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨Finsupp.single u 1 + Finsupp.single v 1, ⟨u, v, huv, rfl⟩, ?_⟩
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
  · rintro ⟨a, ⟨u, v, huv, rfl⟩, rfl⟩
    refine ⟨u, v, huv, ?_⟩
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]

private lemma span_monomials_mul {n : ℕ} {K : Type} [Field K]
    (A B : Set (Exponent n)) :
    Ideal.span {f | ∃ a ∈ A, f = MvPolynomial.monomial a (1 : K)} *
      Ideal.span {f | ∃ b ∈ B, f = MvPolynomial.monomial b (1 : K)} =
    Ideal.span {f | ∃ c ∈ {c | ∃ a ∈ A, ∃ b ∈ B, c = a + b},
      f = MvPolynomial.monomial c (1 : K)} := by
  rw [Ideal.span_mul_span']
  congr 1
  ext f
  simp only [Set.mem_mul, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by rw [MvPolynomial.monomial_mul, mul_one]⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨MvPolynomial.monomial a 1, ⟨a, ha, rfl⟩, MvPolynomial.monomial b 1, ⟨b, hb, rfl⟩,
      by rw [MvPolynomial.monomial_mul, mul_one]⟩

private lemma pow_edgeIdeal_is_monomial_ideal {n : ℕ} (K : Type) [Field K]
    (G : SimpleGraph (Fin n)) (k : ℕ) :
    (edgeIdeal K G) ^ k =
      Ideal.span {f | ∃ a : Exponent n,
        MvPolynomial.monomial a (1 : K) ∈ (edgeIdeal K G) ^ k ∧
        f = MvPolynomial.monomial a (1 : K)} := by
  suffices h : ∃ A : Set (Exponent n),
      (edgeIdeal K G) ^ k = Ideal.span {f | ∃ a ∈ A, f = MvPolynomial.monomial a (1 : K)} by
    rcases h with ⟨A, hA⟩
    apply le_antisymm
    · rw [hA]
      apply Ideal.span_le.mpr
      rintro f ⟨a, ha, rfl⟩
      apply Ideal.subset_span
      refine ⟨a, ?_, rfl⟩
      exact Ideal.subset_span ⟨a, ha, rfl⟩
    · apply Ideal.span_le.mpr
      rintro f ⟨a, ha, rfl⟩
      exact ha
  induction k with
  | zero =>
    refine ⟨{0}, ?_⟩
    rw [pow_zero]
    have hset : {f : MvPolynomial (Fin n) K | ∃ a ∈ ({0} : Set (Exponent n)),
        f = MvPolynomial.monomial a (1 : K)} = {1} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, rfl, rfl⟩; simp
      · rintro rfl; exact ⟨0, rfl, by simp⟩
    rw [hset, Ideal.span_singleton_one]
    exact Ideal.one_eq_top
  | succ k ih =>
    rcases ih with ⟨A, hA⟩
    rcases edgeIdeal_eq_span_monomials K G with ⟨B, hB⟩
    refine ⟨{c | ∃ a ∈ A, ∃ b ∈ B, c = a + b}, ?_⟩
    rw [pow_succ, hA, hB]
    exact span_monomials_mul A B

private lemma hasKoszulHomology_zero_iff {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K)) (a : Exponent n) :
    HasKoszulHomology J a 0 ↔
      MvPolynomial.monomial a (1 : K) ∈ J ∧
      ∀ j : Fin n, 0 < a j → MvPolynomial.monomial (a - Finsupp.single j 1) (1 : K) ∉ J := by
  classical
  constructor
  · rintro ⟨z, hz_chain, _, hz_nbound⟩
    have hz_ne0 : ∃ S : Support n, z S ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hz_nbound
      refine ⟨fun _ => 0, fun S hS => absurd rfl hS, fun S => ?_⟩
      simp [boundary, hall S]
    obtain ⟨S₀, hS₀⟩ := hz_ne0
    have hchain0 := hz_chain S₀ hS₀
    have hS₀_empty : S₀ = ∅ := Finset.card_eq_zero.mp hchain0.1
    subst hS₀_empty
    have ha_mem : MvPolynomial.monomial a (1 : K) ∈ J := by
      simpa [KoszulFace] using hchain0.2.2
    refine ⟨ha_mem, fun j hj hmem => ?_⟩
    apply hz_nbound
    let w : Support n → K := fun T => if T = {j} then z ∅ else 0
    refine ⟨w, ?_, ?_⟩
    · intro T hT
      have hTeq : T = {j} := by
        by_contra hne
        simp [w, hne] at hT
      subst hTeq
      refine ⟨Finset.card_singleton j, ?_, ?_⟩
      · intro l hl
        rw [Finset.mem_singleton.mp hl]
        exact hj
      · simpa using hmem
    · intro S
      by_cases hS : S = ∅
      · subst hS
        unfold boundary
        have hfilt : Finset.univ.filter (fun l : Fin n => l ∉ (∅ : Support n)) = Finset.univ := by
          ext l; simp
        rw [hfilt, Finset.sum_eq_single j]
        · simp [w]
        · intro l _ hlj
          have hne : ({l} : Support n) ≠ {j} := by
            intro heq
            have : l ∈ ({j} : Support n) := heq ▸ Finset.mem_singleton_self l
            exact hlj (Finset.mem_singleton.mp this)
          simp [w, hne]
        · intro hj'; exact absurd (Finset.mem_univ j) hj'
      · have hzS : z S = 0 := by
          by_contra hne
          exact hS (Finset.card_eq_zero.mp (hz_chain S hne).1)
        rw [hzS]
        unfold boundary
        apply Finset.sum_eq_zero
        intro l hl
        have hlS : l ∉ S := (Finset.mem_filter.mp hl).2
        have hne : insert l S ≠ {j} := by
          intro heq
          have hcard := congrArg Finset.card heq
          rw [Finset.card_insert_of_notMem hlS, Finset.card_singleton] at hcard
          have hScard0 : S.card = 0 := by omega
          exact hS (Finset.card_eq_zero.mp hScard0)
        simp [w, hne]
  · rintro ⟨ha_mem, hmin⟩
    let z : Support n → K := fun S => if S = ∅ then 1 else 0
    refine ⟨z, ?_, ?_, ?_⟩
    · intro S hS
      have hSe : S = ∅ := by
        by_contra hne
        simp [z, hne] at hS
      subst hSe
      exact ⟨Finset.card_empty, by simp [KoszulFace, ha_mem]⟩
    · intro S
      unfold boundary
      apply Finset.sum_eq_zero
      intro j _
      have hne : insert j S ≠ ∅ := Finset.insert_ne_empty j S
      simp [z, hne]
    · rintro ⟨w, hw_chain, hw_bd⟩
      have h0 := hw_bd ∅
      simp only [z, ite_true] at h0
      unfold boundary at h0
      have hne0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ (∅ : Support n)),
          (-1 : K) ^ ((∅ : Support n).filter (fun v => v < j)).card * w (insert j ∅) ≠ 0 := by
        rw [h0]; exact one_ne_zero
      obtain ⟨j, _, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
      have hwj : w {j} ≠ 0 := by
        intro hw0
        apply hjne
        simp [hw0]
      have hface := (hw_chain {j} hwj).2
      have hj_pos : 0 < a j := hface.1 j (Finset.mem_singleton_self j)
      have hj_mem : MvPolynomial.monomial (a - Finsupp.single j 1) (1 : K) ∈ J := by
        simpa using hface.2
      exact hmin j hj_pos hj_mem

private lemma shiftIdeal_zero_eq_of_monomial {n : ℕ} {K : Type} [Field K]
    (J : Ideal (MvPolynomial (Fin n) K))
    (hJ : J = Ideal.span {f | ∃ a : Exponent n,
      MvPolynomial.monomial a (1 : K) ∈ J ∧ f = MvPolynomial.monomial a (1 : K)}) :
    shiftIdeal J 0 = J := by
  apply le_antisymm
  · unfold shiftIdeal
    apply Ideal.span_le.mpr
    rintro f ⟨a, ha, rfl⟩
    exact ((hasKoszulHomology_zero_iff J a).mp ha).1
  · conv_lhs => rw [hJ]
    apply Ideal.span_le.mpr
    rintro f ⟨a, ha_mem, rfl⟩
    -- Strong induction on the total degree ∑ j : Fin n, a j:
    suffices hdeg : ∀ (d : ℕ) (b : Exponent n),
        (∑ j : Fin n, b j) ≤ d →
        MvPolynomial.monomial b (1 : K) ∈ J →
        MvPolynomial.monomial b (1 : K) ∈ shiftIdeal J 0 by
      exact hdeg (∑ j : Fin n, a j) a (le_refl _) ha_mem
    intro d
    induction d with
    | zero =>
      intro b hb_deg hb_mem
      have hb0 : ∀ j : Fin n, b j = 0 := by
        intro j
        have hle : b j ≤ ∑ l : Fin n, b l :=
          Finset.single_le_sum (f := fun l : Fin n => b l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      apply Ideal.subset_span
      refine ⟨b, (hasKoszulHomology_zero_iff J b).mpr ⟨hb_mem, fun j hj => ?_⟩, rfl⟩
      have := hb0 j
      omega
    | succ d ih =>
      intro b hb_deg hb_mem
      by_cases hmin : ∀ j : Fin n, 0 < b j →
          MvPolynomial.monomial (b - Finsupp.single j 1) (1 : K) ∉ J
      · apply Ideal.subset_span
        exact ⟨b, (hasKoszulHomology_zero_iff J b).mpr ⟨hb_mem, hmin⟩, rfl⟩
      · push Not at hmin
        rcases hmin with ⟨j, hj_pos, hj_mem⟩
        let b' : Exponent n := b - Finsupp.single j 1
        have hadd : Finsupp.single j 1 + b' = b := by
          ext l
          dsimp only [b']
          by_cases hlj : l = j
          · subst hlj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hlj,
              zero_add, tsub_zero]
        have hdeg' : ∑ l : Fin n, b' l ≤ d := by
          have hsum_add : (∑ l : Fin n, Finsupp.single j 1 l) + (∑ l : Fin n, b' l) =
              ∑ l : Fin n, b l := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro l _
            have := congrArg (fun f : Exponent n => f l) hadd
            simpa using this
          have hsingle : ∑ l : Fin n, (Finsupp.single j (1 : ℕ)) l = 1 := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hne; exact Finsupp.single_eq_of_ne hne
            · intro h; exact absurd (Finset.mem_univ j) h
          omega
        have hb'_mem : MvPolynomial.monomial b' (1 : K) ∈ shiftIdeal J 0 := ih b' hdeg' hj_mem
        have hmul : MvPolynomial.monomial b (1 : K) =
            MvPolynomial.X j * MvPolynomial.monomial b' (1 : K) := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hadd]
        rw [hmul]
        exact Ideal.mul_mem_left (shiftIdeal J 0) (MvPolynomial.X j) hb'_mem

private lemma shiftIdeal_zero_pow_edgeIdeal {n : ℕ} (K : Type) [Field K]
    (G : SimpleGraph (Fin n)) (k : ℕ) :
    shiftIdeal ((edgeIdeal K G) ^ k) 0 = (edgeIdeal K G) ^ k :=
  shiftIdeal_zero_eq_of_monomial _ (pow_edgeIdeal_is_monomial_ideal K G k)

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2501_07319.main := by
  intro h1 h2 n K _ G i k hik
  by_cases hG : G = ⊥
  · subst hG
    have hk1 : 1 ≤ k := le_trans (le_max_left 1 i) hik
    have hpow1 : (edgeIdeal K (⊥ : SimpleGraph (Fin n))) ^ k = ⊥ := by
      rw [edgeIdeal_bot, ← Ideal.zero_eq_bot, zero_pow (by omega)]
    have hpow2 : (edgeIdeal K (⊥ : SimpleGraph (Fin n))) ^ (k + 1) = ⊥ := by
      rw [edgeIdeal_bot, ← Ideal.zero_eq_bot, zero_pow (by omega)]
    rw [hpow1, hpow2]
  · by_cases hi : i = 0
    · subst hi
      rw [shiftIdeal_zero_pow_edgeIdeal K G k, shiftIdeal_zero_pow_edgeIdeal K G (k + 1)]
      exact h1 n K G k hG (le_trans (le_max_left 1 0) hik)
    · exact h2 n K G i k hG (by omega) (le_trans (le_max_right 1 i) hik)

end OMA.R_arxiv_2501_07319_R1
