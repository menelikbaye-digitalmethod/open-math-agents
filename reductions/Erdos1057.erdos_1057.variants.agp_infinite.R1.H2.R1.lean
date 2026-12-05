import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1

/-!
# Reduction of `Erdos1057.erdos_1057.variants.agp_infinite.R1.H2`

We reduce the AGP prime-production step (`H2` of `Erdos1057.erdos_1057.variants.agp_infinite.R1`,
Alford–Granville–Pomerance, Ann. of Math. 1994, Sections 3–4) to two independent analytic
number-theoretic ingredients:

1. (`H1`, AGP Section 3): given `M`, `X₀`, `K`, `c > 0`, `ε > 0`, and any family `E(X)` of at
   most `K` exceptional moduli `b > 1`, there exist a scale `X ≥ max X₀ 1`, a modulus `L > M`
   with small prime-reciprocal sum `∑_{q ∈ L.primeFactors} 1 / q ≤ ε`, and a finset `D` of proper
   positive divisors `d ∣ L` with `d^3 ≤ X` and no `b ∈ E(X)` dividing `d`, such that the
   averaged prime lower bound `c * |D| * X / log (X + 2)` exceeds
   `X * λ(L) * (1 + log (φ(L) / λ(L))) + |D| * ω(L)`.
2. (`H2`, AGP Theorem 2.1 + Brun–Titchmarsh / Selberg sieve): there exist absolute constants
   `c, ε > 0`, `X₀ ≥ 2`, `K`, and a family `E(X)` of at most `K` exceptional moduli `b > 1`
   such that for all `X ≥ X₀`, `L ≥ 1` with `∑_{q ∈ L.primeFactors} 1 / q ≤ ε`, and any finset
   `D` of proper positive divisors `d ∣ L` with `d^3 ≤ X` avoiding `E(X)`, the sum over `d ∈ D`
   of the number of `k ∈ [1, X]` coprime to `L` with `d * k + 1` prime is at least
   `c * |D| * X / log (X + 2)`.

Inside `main`, we double-count pairs `(k, d)` with `k ∈ [1, X]` coprime to `L`, `d ∈ D`, and
`p = d * k + 1` prime not dividing `L`. For each `d ∈ D`, at most `ω(L)` values of `k` yield a
prime `d * k + 1` dividing `L`. Comparing `H1` and `H2` and applying pigeonhole over
`K = {k ∈ [1, X] : Nat.Coprime k L}` produces `k` with `Nat.Coprime k L` and the desired finset
`T` of primes `p = d * k + 1`.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R1

/-- AGP Section 3: construction of a modulus `L > M` with small prime-reciprocal sum and a finset
`D` of proper positive divisors of `L` with `d^3 ≤ X`, avoiding any bounded family `E(X)` of
exceptional moduli `> 1`, such that the averaged prime-count threshold beats
`X * λ(L) * (1 + log (φ(L) / λ(L))) + |D| * |L.primeFactors|`. -/
def H1 : Prop :=
  ∀ (M X₀ K : ℕ) (c ε : ℝ), 0 < c → 0 < ε →
    ∀ (E : ℕ → Finset ℕ), (∀ X, (E X).card ≤ K ∧ ∀ b ∈ E X, 1 < b) →
      ∃ (X L : ℕ) (D : Finset ℕ),
        X₀ ≤ X ∧ 1 ≤ X ∧ M < L ∧
        (∑ q ∈ L.primeFactors, (1 : ℝ) / (q : ℝ)) ≤ ε ∧
        (∀ d ∈ D, 0 < d ∧ d ∣ L ∧ d < L ∧ d ^ 3 ≤ X ∧ ∀ b ∈ E X, ¬ b ∣ d) ∧
        (X : ℝ) * ((Monoid.exponent (ZMod L)ˣ : ℝ) *
          (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ)))) +
          (D.card : ℝ) * (L.primeFactors.card : ℝ) ≤
          c * (D.card : ℝ) * (X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ)

/-- AGP Theorem 2.1 with sieve removal of non-coprime `k`: primes `p = d * k + 1` with
`1 ≤ k ≤ X` coprime to `L`, summed over divisors `d ∈ D` avoiding a bounded set `E(X)` of
exceptional moduli `> 1`. -/
def H2 : Prop :=
  ∃ (c ε : ℝ) (X₀ K : ℕ), 0 < c ∧ 0 < ε ∧ 2 ≤ X₀ ∧
    ∃ E : ℕ → Finset ℕ, (∀ X, (E X).card ≤ K ∧ ∀ b ∈ E X, 1 < b) ∧
      ∀ (X L : ℕ) (D : Finset ℕ),
        X₀ ≤ X → 1 ≤ L →
        (∑ q ∈ L.primeFactors, (1 : ℝ) / (q : ℝ)) ≤ ε →
        (∀ d ∈ D, 0 < d ∧ d ∣ L ∧ d < L ∧ d ^ 3 ≤ X ∧ ∀ b ∈ E X, ¬ b ∣ d) →
        c * (D.card : ℝ) * (X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ) ≤
          ∑ d ∈ D,
            (((Finset.Icc 1 X).filter (fun k => Nat.Coprime k L ∧ (d * k + 1).Prime)).card : ℝ)

lemma prime_prop_of_dk_add_one {k L d : ℕ}
    (hkL : Nat.Coprime k L) (hd_pos : 0 < d) (hdL : d ∣ L) (hd_lt : d < L)
    (hp : (d * k + 1).Prime) (hndvdL : ¬ (d * k + 1) ∣ L) :
    (d * k + 1).Prime ∧ ¬ (d * k + 1) ∣ k * L ∧ k ∣ (d * k + 1) - 1 ∧
      ((d * k + 1) - 1) ∣ k * L ∧ ¬ L ∣ (d * k + 1) - 1 := by
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · intro hdvd
    rcases hp.dvd_mul.mp hdvd with hpk | hpL
    · have h1 : d * k + 1 ∣ 1 :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_right hpk d)).mp (dvd_refl _)
      exact absurd (Nat.le_of_dvd Nat.one_pos h1) (not_le.mpr hp.one_lt)
    · exact hndvdL hpL
  · exact ⟨d, by rw [Nat.add_sub_cancel, mul_comm]⟩
  · rcases hdL with ⟨t, rfl⟩
    exact ⟨t, by rw [Nat.add_sub_cancel]; ring⟩
  · rw [Nat.add_sub_cancel]
    intro hLdk
    have hLd : L ∣ d := hkL.symm.dvd_of_dvd_mul_right hLdk
    exact absurd (Nat.le_of_dvd hd_pos hLd) (not_le.mpr hd_lt)

lemma sum_card_filter_comm {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ∑ a ∈ s, (t.filter (fun b => P a b)).card =
    ∑ b ∈ t, (s.filter (fun a => P a b)).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

lemma card_filter_prime_le_not_dvd_add_primeFactors {K : Finset ℕ} {d L : ℕ}
    (hd_pos : 0 < d) (hL_ne : L ≠ 0) :
    (K.filter (fun k => (d * k + 1).Prime)).card ≤
      (K.filter (fun k => (d * k + 1).Prime ∧ ¬ (d * k + 1) ∣ L)).card + L.primeFactors.card := by
  let A := K.filter (fun k => (d * k + 1).Prime ∧ ¬ (d * k + 1) ∣ L)
  let B := K.filter (fun k => (d * k + 1).Prime ∧ (d * k + 1) ∣ L)
  have hsub : K.filter (fun k => (d * k + 1).Prime) ⊆ A ∪ B := by
    intro k hk
    simp only [A, B, Finset.mem_union, Finset.mem_filter] at hk ⊢
    by_cases h : (d * k + 1) ∣ L
    · exact Or.inr ⟨hk.1, hk.2, h⟩
    · exact Or.inl ⟨hk.1, hk.2, h⟩
  have hAB : (K.filter (fun k => (d * k + 1).Prime)).card ≤ A.card + B.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le A B)
  have hB_inj : Set.InjOn (fun k => d * k + 1) (B : Set ℕ) := by
    intro k₁ _ k₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hd_pos (Nat.succ.inj heq)
  have hB_img : B.image (fun k => d * k + 1) ⊆ L.primeFactors := by
    rw [Finset.image_subset_iff]
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    exact Nat.mem_primeFactors.mpr ⟨hk'.1, hk'.2, hL_ne⟩
  have hB_le : B.card ≤ L.primeFactors.card := by
    rw [← Finset.card_image_of_injOn hB_inj]
    exact Finset.card_le_card hB_img
  exact le_trans hAB (Nat.add_le_add_left hB_le A.card)

theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1.H2 := by
  intro h1 h2 M
  rcases h2 with ⟨c, ε, X₀, K_ex, hc, hε, hX₀, E, hE, hcount⟩
  rcases h1 M X₀ K_ex c ε hc hε E hE with ⟨X, L, D, hXX₀, h1X, hML, hrecip, hD, hineq⟩
  set Bnd : ℝ :=
    (Monoid.exponent (ZMod L)ˣ : ℝ) *
      (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ)))
  by_cases hBnd : Bnd ≤ 0
  · refine ⟨1, L, hML, Nat.coprime_one_left L, ∅, ?_, ?_⟩
    · intro p hp
      simp at hp
    · simpa using hBnd
  · have hBnd_nonneg : 0 ≤ Bnd := le_of_not_ge hBnd
    have hL_ge : 1 ≤ L := by omega
    have hL_ne : L ≠ 0 := by omega
    let K : Finset ℕ := (Finset.Icc 1 X).filter (fun k => Nat.Coprime k L)
    let T : ℕ → Finset ℕ := fun k =>
      (D.filter (fun d => (d * k + 1).Prime ∧ ¬ (d * k + 1) ∣ L)).image (fun d => d * k + 1)
    have h1K : 1 ∈ K := by
      simp [K, h1X]
    have hKne : K.Nonempty := ⟨1, h1K⟩
    have hK_card_le : K.card ≤ X := by
      calc K.card ≤ (Finset.Icc 1 X).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = X := by rw [Nat.card_Icc]; omega
    have hcount_L := hcount X L D hXX₀ hL_ge hrecip hD
    have hfilt : ∀ d,
        (Finset.Icc 1 X).filter (fun k => Nat.Coprime k L ∧ (d * k + 1).Prime) =
        K.filter (fun k => (d * k + 1).Prime) := by
      intro d
      ext k
      simp [K, and_assoc]
    have hT_card : ∀ k ∈ K,
        (T k).card = (D.filter (fun d => (d * k + 1).Prime ∧ ¬ (d * k + 1) ∣ L)).card := by
      intro k hk
      have hk_pos : 0 < k := by
        have hkIcc := (Finset.mem_filter.mp hk).1
        exact (Finset.mem_Icc.mp hkIcc).1
      apply Finset.card_image_of_injOn
      intro d₁ _ d₂ _ heq
      exact Nat.eq_of_mul_eq_mul_right hk_pos (Nat.succ.inj heq)
    have hsum_nat :
        ∑ d ∈ D, (K.filter (fun k => (d * k + 1).Prime)).card ≤
        (∑ k ∈ K, (T k).card) + D.card * L.primeFactors.card := by
      calc ∑ d ∈ D, (K.filter (fun k => (d * k + 1).Prime)).card
          ≤ ∑ d ∈ D,
              ((K.filter (fun k => (d * k + 1).Prime ∧ ¬ (d * k + 1) ∣ L)).card +
                L.primeFactors.card) := by
            refine Finset.sum_le_sum fun d hd => ?_
            exact card_filter_prime_le_not_dvd_add_primeFactors (hD d hd).1 hL_ne
        _ = (∑ d ∈ D, (K.filter (fun k => (d * k + 1).Prime ∧ ¬ (d * k + 1) ∣ L)).card) +
              D.card * L.primeFactors.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ = (∑ k ∈ K, (D.filter (fun d => (d * k + 1).Prime ∧ ¬ (d * k + 1) ∣ L)).card) +
              D.card * L.primeFactors.card := by
            rw [sum_card_filter_comm D K (fun d k => (d * k + 1).Prime ∧ ¬ (d * k + 1) ∣ L)]
        _ = (∑ k ∈ K, (T k).card) + D.card * L.primeFactors.card := by
            congr 1
            exact Finset.sum_congr rfl fun k hk => (hT_card k hk).symm
    have hsum_real :
        ∑ d ∈ D, ((K.filter (fun k => (d * k + 1).Prime)).card : ℝ) ≤
        (∑ k ∈ K, ((T k).card : ℝ)) + (D.card : ℝ) * (L.primeFactors.card : ℝ) := by
      exact_mod_cast hsum_nat
    have hcount_K :
        c * (D.card : ℝ) * (X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ) ≤
        ∑ d ∈ D, ((K.filter (fun k => (d * k + 1).Prime)).card : ℝ) := by
      simpa [hfilt] using hcount_L
    have hX_le_sum : (X : ℝ) * Bnd ≤ ∑ k ∈ K, ((T k).card : ℝ) := by
      linarith
    have hK_le_sum : (K.card : ℝ) * Bnd ≤ ∑ k ∈ K, ((T k).card : ℝ) := by
      have hKX : (K.card : ℝ) ≤ (X : ℝ) := by exact_mod_cast hK_card_le
      exact le_trans (mul_le_mul_of_nonneg_right hKX hBnd_nonneg) hX_le_sum
    have hex_k : ∃ k ∈ K, Bnd ≤ ((T k).card : ℝ) := by
      by_contra hno
      push_neg at hno
      have hlt : ∑ k ∈ K, ((T k).card : ℝ) < ∑ _k ∈ K, Bnd :=
        Finset.sum_lt_sum_of_nonempty hKne hno
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      exact absurd hK_le_sum (not_le.mpr hlt)
    rcases hex_k with ⟨k, hkK, hk_card⟩
    have hk_coprime : Nat.Coprime k L := (Finset.mem_filter.mp hkK).2
    refine ⟨k, L, hML, hk_coprime, T k, ?_, hk_card⟩
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
    rcases Finset.mem_filter.mp hd with ⟨hdD, hprime, hndvdL⟩
    rcases hD d hdD with ⟨hd_pos, hdL, hd_lt, _, _⟩
    exact prime_prop_of_dk_add_one hk_coprime hd_pos hdL hd_lt hprime hndvdL

end OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R1
