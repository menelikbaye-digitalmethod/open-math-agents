import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R2
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R1.H2.R2.H1.R1
-- of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R1.H2.R2.H1
-- Credit: greedy set-cover averaging (Johnson 1974; Lovász 1975; Stein 1974; Chvátal 1979)
-- with singleton completion on integer translates of an extremal 3-AP-free set;
-- polylogarithmic 4-AP density bound (Green–Tao 2017); parent dyadic reduction by @pmcao.

/-!
# Greedy Translate-and-Finish 3-AP-Free Cover, 4-AP Density Cutoff, and Tightened Dyadic Residual

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R2.H1`
to two hypotheses `H1` and `H2`:

1. Extract an extremal 3-AP-free subset `A ⊆ Finset.Icc 1 N` of size `r = Erdos142.r 3 N`
   (`exists_extremal_ap3_free`) and show that its integer translates restricted to `[1, N]`
   remain 3-AP-free (`translate_ap3_free`).
2. Double-count incidences across the `2 * N - 1` shifts `s ∈ [-(N - 1), N - 1]` to obtain
   a greedy step shrinking the uncovered set `U` by a factor `1 - r / (2 * N - 1)`
   (`greedy_translate_step`, `greedy_translate_iter`).
3. Stop after `t₀ = ⌈(2 * N - 1) * log r / r⌉₊` translates, leaving at most `N / r`
   uncovered elements, and finish with singletons (`translate_finish_cover`), yielding a
   3-AP-free cover of `[1, N]` of size `t` with `t * r_3(N) ≤ 2 * N * (1 + log (r_3(N)))`.
   This unconditionally closes all `(2 * 2^m * (1 + log (r_3(2^m))))^3 ≤ q^5 * (r_3(2^m))^3`
   at exponent `3 / 5`.
4. Prove the color-class pigeonhole bound `N ≤ q * r_4(N)` for any 4-AP-free `q`-coloring of
   `[1, N]` (`two_pow_le_mul_r4`), isolate `H2` (the asymptotic 4-AP density bound
   `r_4(2^m) * log m ≤ 2^m` for `m ≥ M`), handle `m < M` by singletons, and glue with the
   tightened residual `H1` (which gains both the tighter upper cutoff
   `q^5 * r_3(2^m)^3 < (2 * 2^m * (1 + log (r_3(2^m))))^3` and the lower bound `log m ≤ q`)
   using `σ = min σ₁ (3 / 5)` and `D = max (max D₁ 1) (2 ^ M)`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R2_H1_R1

open Finset Erdos142 Real

/-- Dyadic multicolor van der Waerden covering problem outside the quasipolynomial
Behrend sphere-cover regime, the tightened translate-and-finish high-color regime,
and the low-color regime `q < log m`. -/
def H1 : Prop :=
  ∃ σ D : ℝ, 1 / 2 < σ ∧ 0 < D ∧ ∀ m q : ℕ, 1 ≤ m →
    (∀ k b : ℕ, 2 ≤ b →
      ((2 ^ k * (k * (b - 1) ^ 2 + 1) : ℕ) : ℝ) ^ (3 / 5 : ℝ) ≤ (q : ℝ) →
      (2 * b - 1) ^ k < 2 ^ m) →
    Real.log (m : ℝ) ≤ (q : ℝ) →
    (q : ℝ) ^ 5 * (Erdos142.r 3 (2 ^ m) : ℝ) ^ 3 <
      (2 * ((2 ^ m : ℕ) : ℝ) * (1 + Real.log (Erdos142.r 3 (2 ^ m) : ℝ))) ^ 3 →
    ∀ f : ℕ → ℕ, (∀ x ∈ Finset.Icc 1 (2 ^ m), f x < q) →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4,
      a + i * d ∈ Finset.Icc 1 (2 ^ m) ∧ f (a + i * d) = f a) →
    ∃ t : ℕ, ∃ B : Fin t → Finset ℕ,
      Finset.Icc 1 (2 ^ m) ⊆ Finset.univ.biUnion B ∧
      (∀ i, B i ⊆ Finset.Icc 1 (2 ^ m) ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (t : ℝ) ^ σ ≤ D * (q : ℝ)

/-- Quantitative 4-AP density bound on dyadic intervals (a consequence of Green–Tao 2017):
for all sufficiently large `m`, `r_4(2^m) * log m ≤ 2^m`. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    (Erdos142.r 4 (2 ^ m) : ℝ) * Real.log (m : ℝ) ≤ ((2 ^ m : ℕ) : ℝ)

lemma empty_ap3_free : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 :=
  OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP
    (V := ∅) (by decide : 1 < 3) (by
      rintro ⟨a, d, -, h⟩
      have h0 := h 0 (by decide)
      simp at h0)

lemma singleton_ap3_free (x : ℕ) : (({x} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 :=
  OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP
    (V := {x}) (by decide : 1 < 3) (by
      rintro ⟨a, d, hd, h⟩
      have h0 := h 0 (by decide)
      have h1 := h 1 (by decide)
      simp only [Nat.zero_mul, add_zero, one_mul, Finset.mem_singleton] at h0 h1
      omega)

lemma noAP_of_free {A : Finset ℕ} (hA : ((A : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3)
    {a d : ℕ} (hd : 0 < d) (h : ∀ i < 3, a + i * d ∈ A) : False := by
  let S : Set ℕ := {a, a + d, a + 2 * d}
  have hS_sub : S ⊆ (A : Set ℕ) := by
    intro x hx
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · simpa [Finset.mem_coe] using h 0 (by decide)
    · simpa [Finset.mem_coe] using h 1 (by decide)
    · simpa [Finset.mem_coe] using h 2 (by decide)
  have hdne : d ≠ 0 := Nat.ne_of_gt hd
  have hlt3 : ∀ P : ℕ → Prop, (∃ i < 3, P i) ↔ P 0 ∨ P 1 ∨ P 2 := fun P =>
    ⟨fun ⟨i, hi, hP⟩ => by
        interval_cases i
        · exact Or.inl hP
        · exact Or.inr (Or.inl hP)
        · exact Or.inr (Or.inr hP),
     fun hP => by
        rcases hP with h0 | h1 | h2
        · exact ⟨0, by decide, h0⟩
        · exact ⟨1, by decide, h1⟩
        · exact ⟨2, by decide, h2⟩⟩
  suffices hAP : S.IsAPOfLength 3 by
    have hle := hA S hS_sub hAP
    norm_num at hle
  dsimp only [Set.IsAPOfLength]
  repeat' (first
    | apply And.intro
    | (apply Exists.intro a; apply Exists.intro d)
    | apply Exists.intro hdne
    | apply Exists.intro hd
    | fail)
  all_goals
    first
    | (simp [hdne]; done)
    | (ext x; simp [S, hlt3] <;> omega)

lemma translate_ap3_free {A T : Finset ℕ}
    (hA : ((A : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3)
    (s : ℤ) (hT : ∀ x ∈ T, ∃ a ∈ A, (a : ℤ) + s = (x : ℤ)) :
    ((T : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (V := T) (by decide : 1 < 3)
  rintro ⟨a, d, hd, h⟩
  obtain ⟨a0, ha0, h0⟩ := hT (a + 0 * d) (h 0 (by decide))
  obtain ⟨a1, ha1, h1⟩ := hT (a + 1 * d) (h 1 (by decide))
  obtain ⟨a2, ha2, h2⟩ := hT (a + 2 * d) (h 2 (by decide))
  push_cast at h0 h1 h2
  have h1eq : a1 = a0 + d := by omega
  have h2eq : a2 = a0 + 2 * d := by omega
  exact noAP_of_free hA hd (fun i hi => by
    interval_cases i
    · simpa using ha0
    · simpa [h1eq] using ha1
    · simpa [h2eq] using ha2)

private lemma of_sSup_mem {S : Set ℕ} {N : ℕ}
    (hne : S.Nonempty)
    (hP : ∀ n ∈ S, ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      ((A : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 ∧ A.card = n) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      ((A : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 ∧ A.card = sSup S := by
  have hbdd : BddAbove S := ⟨N, fun n hn => by
    obtain ⟨A, hsub, -, hcard⟩ := hP n hn
    rw [← hcard]
    calc A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
      _ = N := by simp⟩
  exact hP (sSup S) (Nat.sSup_mem hne hbdd)

lemma exists_extremal_ap3_free (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ((A : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 ∧
      A.card = Erdos142.r 3 N := by
  classical
  have h_empty : (∅ : Set ℕ).IsAPOfLengthFree 3 := by simpa using empty_ap3_free
  apply of_sSup_mem
  · exact ⟨0, by
      simp only [Set.mem_ofPred_eq, exists_prop]
      exact ⟨∅, by simp [h_empty]⟩⟩
  · intro n hn
    simp only [Set.mem_ofPred_eq, exists_prop] at hn
    rcases hn with ⟨A, hsub, hfree, hcard⟩
    exact ⟨A, hsub, hfree, hcard⟩

lemma card_le_r4 {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N)
    (hfree : ((A : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4) :
    A.card ≤ Erdos142.r 4 N :=
  OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard hsub hfree

lemma two_pow_le_mul_r4 {N q : ℕ} (f : ℕ → ℕ)
    (hbound : ∀ x ∈ Finset.Icc 1 N, f x < q)
    (hnoFour : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4,
      a + i * d ∈ Finset.Icc 1 N ∧ f (a + i * d) = f a) :
    N ≤ q * Erdos142.r 4 N := by
  classical
  let C : ℕ → Finset ℕ := fun c => (Finset.Icc 1 N).filter (fun x => f x = c)
  have hcov : Finset.Icc 1 N ⊆ (Finset.range q).biUnion C := by
    intro x hx
    exact Finset.mem_biUnion.mpr
      ⟨f x, Finset.mem_range.mpr (hbound x hx), Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hcard_le : ∀ c ∈ Finset.range q, (C c).card ≤ Erdos142.r 4 N := by
    intro c _
    have hsub : C c ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
    have hfree : ((C c : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
      apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP
        (V := C c) (by decide : 1 < 4)
      rintro ⟨a, d, hd, h4⟩
      apply hnoFour
      refine ⟨a, d, hd, fun i hi => ?_⟩
      have h0 := Finset.mem_filter.mp (h4 0 (by decide))
      have hi' := Finset.mem_filter.mp (h4 i hi)
      simp only [Nat.zero_mul, add_zero] at h0
      exact ⟨hi'.1, hi'.2.trans h0.2.symm⟩
    exact card_le_r4 hsub hfree
  calc N
      = (Finset.Icc 1 N).card := by simp
    _ ≤ ((Finset.range q).biUnion C).card := Finset.card_le_card hcov
    _ ≤ ∑ c ∈ Finset.range q, (C c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ Finset.range q, Erdos142.r 4 N := Finset.sum_le_sum hcard_le
    _ = q * Erdos142.r 4 N := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma greedy_translate_step {N : ℕ} (hN : 1 ≤ N) {A U : Finset ℕ}
    (hAsub : A ⊆ Finset.Icc 1 N) (hAfree : ((A : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3)
    (hUsub : U ⊆ Finset.Icc 1 N) :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 N ∧ ((T : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 ∧
      ((U \ T).card : ℝ) ≤ (1 - (A.card : ℝ) / ((2 * N - 1 : ℕ) : ℝ)) * (U.card : ℝ) := by
  classical
  let shifts : Finset ℤ := Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)
  let T : ℤ → Finset ℕ := fun s =>
    (Finset.Icc 1 N).filter (fun x => ∃ a ∈ A, (a : ℤ) + s = (x : ℤ))
  have hshifts_card : shifts.card = 2 * N - 1 := by
    simp only [shifts, Int.card_Icc]
    omega
  have hshifts_ne : shifts.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hsum : ∑ s ∈ shifts, (U ∩ T s).card = U.card * A.card := by
    calc ∑ s ∈ shifts, (U ∩ T s).card
        = ∑ s ∈ shifts, ∑ x ∈ U, if x ∈ T s then 1 else 0 := by
            refine Finset.sum_congr rfl (fun s _ => ?_)
            rw [← Finset.card_filter]
            congr 1
      _ = ∑ x ∈ U, ∑ s ∈ shifts, if x ∈ T s then 1 else 0 := Finset.sum_comm
      _ = ∑ x ∈ U, (shifts.filter (fun s => x ∈ T s)).card := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.card_filter]
      _ = ∑ _x ∈ U, A.card := by
            refine Finset.sum_congr rfl (fun x hx => ?_)
            have hxIcc : x ∈ Finset.Icc 1 N := hUsub hx
            obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp hxIcc
            have hfilt : shifts.filter (fun s => x ∈ T s) =
                A.image (fun a : ℕ => (x : ℤ) - (a : ℤ)) := by
              ext s
              simp only [Finset.mem_filter, Finset.mem_image, T, shifts, Finset.mem_Icc]
              constructor
              · rintro ⟨-, -, a, ha, has⟩
                exact ⟨a, ha, by omega⟩
              · rintro ⟨a, ha, rfl⟩
                obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp (hAsub ha)
                exact ⟨⟨by omega, by omega⟩, ⟨⟨hx1, hxN⟩, a, ha, by omega⟩⟩
            rw [hfilt]
            exact Finset.card_image_of_injective A (fun a₁ a₂ h => by
              change (x : ℤ) - (a₁ : ℤ) = (x : ℤ) - (a₂ : ℤ) at h
              omega)
      _ = U.card * A.card := by
            rw [Finset.sum_const, smul_eq_mul]
  obtain ⟨s, -, hmax⟩ := Finset.exists_max_image shifts (fun s => (U ∩ T s).card) hshifts_ne
  have havg : U.card * A.card ≤ (2 * N - 1) * (U ∩ T s).card := by
    calc U.card * A.card
        = ∑ s' ∈ shifts, (U ∩ T s').card := hsum.symm
      _ ≤ ∑ _s' ∈ shifts, (U ∩ T s).card := Finset.sum_le_sum (fun s' hs' => hmax s' hs')
      _ = shifts.card * (U ∩ T s).card := by rw [Finset.sum_const, smul_eq_mul]
      _ = (2 * N - 1) * (U ∩ T s).card := by rw [hshifts_card]
  have hpart : (U \ T s).card + (U ∩ T s).card = U.card := Finset.card_sdiff_add_card_inter U (T s)
  have hrem_nat : (2 * N - 1) * (U \ T s).card + U.card * A.card ≤ (2 * N - 1) * U.card := by
    calc (2 * N - 1) * (U \ T s).card + U.card * A.card
        ≤ (2 * N - 1) * (U \ T s).card + (2 * N - 1) * (U ∩ T s).card :=
            Nat.add_le_add_left havg _
      _ = (2 * N - 1) * ((U \ T s).card + (U ∩ T s).card) := by ring
      _ = (2 * N - 1) * U.card := by rw [hpart]
  have hM_pos : (0 : ℝ) < ((2 * N - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * N - 1 by omega)
  have hrem_real : ((2 * N - 1 : ℕ) : ℝ) * ((U \ T s).card : ℝ) +
      (U.card : ℝ) * (A.card : ℝ) ≤ ((2 * N - 1 : ℕ) : ℝ) * (U.card : ℝ) := by
    exact_mod_cast hrem_nat
  have hdiv : ((U \ T s).card : ℝ) ≤
      (1 - (A.card : ℝ) / ((2 * N - 1 : ℕ) : ℝ)) * (U.card : ℝ) := by
    have hmul : ((2 * N - 1 : ℕ) : ℝ) * ((U \ T s).card : ℝ) ≤
        ((2 * N - 1 : ℕ) : ℝ) *
          ((1 - (A.card : ℝ) / ((2 * N - 1 : ℕ) : ℝ)) * (U.card : ℝ)) := by
      have hM_ne : ((2 * N - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hM_pos
      have hrew : ((2 * N - 1 : ℕ) : ℝ) *
            ((1 - (A.card : ℝ) / ((2 * N - 1 : ℕ) : ℝ)) * (U.card : ℝ)) =
          ((2 * N - 1 : ℕ) : ℝ) * (U.card : ℝ) - (U.card : ℝ) * (A.card : ℝ) := by
        rw [← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hM_ne, sub_mul, mul_comm (A.card : ℝ)]
      linarith
    exact le_of_mul_le_mul_left hmul hM_pos
  refine ⟨T s, Finset.filter_subset _ _, ?_, hdiv⟩
  exact translate_ap3_free hAfree s (fun x hx => (Finset.mem_filter.mp hx).2)

lemma greedy_translate_iter {N : ℕ} (hN : 1 ≤ N) {A : Finset ℕ}
    (hAsub : A ⊆ Finset.Icc 1 N) (hAfree : ((A : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) :
    ∀ k : ℕ, ∃ B : Fin k → Finset ℕ,
      (∀ i, B i ⊆ Finset.Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (((Finset.Icc 1 N \ Finset.univ.biUnion B).card : ℕ) : ℝ) ≤
        (N : ℝ) * (1 - (A.card : ℝ) / ((2 * N - 1 : ℕ) : ℝ)) ^ k := by
  classical
  have hA_le_N : A.card ≤ N := by
    calc A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hAsub
      _ = N := by simp
  have hM_pos : (0 : ℝ) < ((2 * N - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * N - 1 by omega)
  have h1sub_nonneg : (0 : ℝ) ≤ 1 - (A.card : ℝ) / ((2 * N - 1 : ℕ) : ℝ) := by
    have hle : (A.card : ℝ) ≤ ((2 * N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show A.card ≤ 2 * N - 1 by omega)
    have hdiv : (A.card : ℝ) / ((2 * N - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hle
    linarith
  intro k
  induction k with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨B, hBfree, hBrem⟩ := ih
    let U : Finset ℕ := Finset.Icc 1 N \ Finset.univ.biUnion B
    obtain ⟨T, hTsub, hTfree, hstep⟩ :=
      greedy_translate_step hN hAsub hAfree (Finset.sdiff_subset : U ⊆ Finset.Icc 1 N)
    let B' : Fin (k + 1) → Finset ℕ := Fin.cons T B
    refine ⟨B', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ⟨hTsub, hTfree⟩
      · intro j
        exact hBfree j
    · have hbiU : Finset.univ.biUnion B' = T ∪ Finset.univ.biUnion B := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
          Fin.exists_fin_succ, B', Fin.cons_zero, Fin.cons_succ]
      have hsdiff : Finset.Icc 1 N \ Finset.univ.biUnion B' = U \ T := by
        rw [hbiU]
        ext x
        simp only [U, Finset.mem_sdiff, Finset.mem_union]
        tauto
      rw [hsdiff]
      calc ((U \ T).card : ℝ)
          ≤ (1 - (A.card : ℝ) / ((2 * N - 1 : ℕ) : ℝ)) * (U.card : ℝ) := hstep
        _ ≤ (1 - (A.card : ℝ) / ((2 * N - 1 : ℕ) : ℝ)) *
              ((N : ℝ) * (1 - (A.card : ℝ) / ((2 * N - 1 : ℕ) : ℝ)) ^ k) :=
            mul_le_mul_of_nonneg_left hBrem h1sub_nonneg
        _ = (N : ℝ) * (1 - (A.card : ℝ) / ((2 * N - 1 : ℕ) : ℝ)) ^ (k + 1) := by
            rw [pow_succ]; ring

lemma translate_finish_cover {N : ℕ} (hN : 1 ≤ N) :
    ∃ t : ℕ, ∃ B : Fin t → Finset ℕ,
      Finset.Icc 1 N ⊆ Finset.univ.biUnion B ∧
      (∀ i, B i ⊆ Finset.Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (t : ℝ) * (Erdos142.r 3 N : ℝ) ≤
        2 * (N : ℝ) * (1 + Real.log (Erdos142.r 3 N : ℝ)) := by
  classical
  obtain ⟨A, hAsub, hAfree, hAcard⟩ := exists_extremal_ap3_free N
  let r : ℕ := Erdos142.r 3 N
  have hr_pos_nat : 0 < r :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R2.r3_positive
      (by omega : 0 < N)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos_nat
  have hr_ge_one : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hr_le_N_nat : r ≤ N := by
    calc r = A.card := hAcard.symm
      _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card hAsub
      _ = N := by simp
  have hr_le_N : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr_le_N_nat
  have hlog_nonneg : (0 : ℝ) ≤ Real.log (r : ℝ) := Real.log_nonneg hr_ge_one
  let M : ℝ := ((2 * N - 1 : ℕ) : ℝ)
  have hM_pos : (0 : ℝ) < M := by
    dsimp only [M]
    exact_mod_cast (show 0 < 2 * N - 1 by omega)
  have hM_eq : M = 2 * (N : ℝ) - 1 := by
    dsimp only [M]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * N)]
    push_cast
    ring
  have hr_le_M : (r : ℝ) ≤ M := by
    dsimp only [M]
    exact_mod_cast (show r ≤ 2 * N - 1 by omega)
  let t0 : ℕ := Nat.ceil (M * Real.log (r : ℝ) / (r : ℝ))
  have ht0_ge : M * Real.log (r : ℝ) / (r : ℝ) ≤ (t0 : ℝ) := Nat.le_ceil _
  have ht0_le : (t0 : ℝ) ≤ M * Real.log (r : ℝ) / (r : ℝ) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  obtain ⟨B0, hB0free, hB0rem⟩ := greedy_translate_iter hN hAsub hAfree t0
  let U : Finset ℕ := Finset.Icc 1 N \ Finset.univ.biUnion B0
  have h1sub_nonneg : (0 : ℝ) ≤ 1 - (r : ℝ) / M := by
    have hdiv : (r : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr hr_le_M
    linarith
  have h1sub_exp : 1 - (r : ℝ) / M ≤ Real.exp (-((r : ℝ) / M)) := by
    linarith [Real.add_one_le_exp (-((r : ℝ) / M))]
  have hpow_exp : (1 - (r : ℝ) / M) ^ t0 ≤ Real.exp (-((t0 : ℝ) * (r : ℝ) / M)) := by
    calc (1 - (r : ℝ) / M) ^ t0
        ≤ (Real.exp (-((r : ℝ) / M))) ^ t0 := pow_le_pow_left₀ h1sub_nonneg h1sub_exp t0
      _ = Real.exp ((t0 : ℝ) * (-((r : ℝ) / M))) := (Real.exp_nat_mul _ t0).symm
      _ = Real.exp (-((t0 : ℝ) * (r : ℝ) / M)) := by congr 1; ring
  have hlog_le : Real.log (r : ℝ) ≤ (t0 : ℝ) * (r : ℝ) / M := by
    have hmul := mul_le_mul_of_nonneg_right ht0_ge (show (0 : ℝ) ≤ (r : ℝ) / M by positivity)
    have hlhs : M * Real.log (r : ℝ) / (r : ℝ) * ((r : ℝ) / M) = Real.log (r : ℝ) := by
      rw [← mul_div_assoc, div_mul_cancel₀ _ (ne_of_gt hr_pos),
        mul_div_cancel_left₀ _ (ne_of_gt hM_pos)]
    have hrhs : (t0 : ℝ) * ((r : ℝ) / M) = (t0 : ℝ) * (r : ℝ) / M := by ring
    linarith
  have hexp_le : Real.exp (-((t0 : ℝ) * (r : ℝ) / M)) ≤ (r : ℝ)⁻¹ := by
    calc Real.exp (-((t0 : ℝ) * (r : ℝ) / M))
        ≤ Real.exp (-Real.log (r : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (r : ℝ)))⁻¹ := Real.exp_neg _
      _ = (r : ℝ)⁻¹ := by rw [Real.exp_log hr_pos]
  have hU_le : (U.card : ℝ) ≤ (N : ℝ) / (r : ℝ) := by
    calc (U.card : ℝ)
        ≤ (N : ℝ) * (1 - (r : ℝ) / M) ^ t0 := by simpa [hAcard, U, M, r] using hB0rem
      _ ≤ (N : ℝ) * Real.exp (-((t0 : ℝ) * (r : ℝ) / M)) :=
          mul_le_mul_of_nonneg_left hpow_exp (Nat.cast_nonneg N)
      _ ≤ (N : ℝ) * (r : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg N)
      _ = (N : ℝ) / (r : ℝ) := by rw [div_eq_mul_inv]
  let e : Fin U.card ≃ {x // x ∈ U} := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let B : Fin (t0 + U.card) → Finset ℕ := fun i =>
    if h : i.val < t0 then B0 ⟨i.val, h⟩
    else {(e ⟨i.val - t0, by omega⟩).val}
  refine ⟨t0 + U.card, B, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hcov0 : x ∈ Finset.univ.biUnion B0
    · obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hcov0
      refine Finset.mem_biUnion.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [B]
      rw [dif_pos i.isLt]
      exact hxi
    · have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨hx, hcov0⟩
      let j : Fin U.card := e.symm ⟨x, hxU⟩
      refine Finset.mem_biUnion.mpr ⟨⟨t0 + j.val, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [B]
      rw [dif_neg (by omega : ¬ t0 + j.val < t0)]
      have hj : (⟨t0 + j.val - t0, by omega⟩ : Fin U.card) = j := by
        ext; simp
      rw [hj]
      simp [j]
  · intro i
    dsimp only [B]
    split_ifs with h
    · exact hB0free ⟨i.val, h⟩
    · refine ⟨?_, singleton_ap3_free _⟩
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact (Finset.mem_sdiff.mp (e ⟨i.val - t0, by omega⟩).property).1
  · have ht0_mul : (t0 : ℝ) * (r : ℝ) ≤ M * Real.log (r : ℝ) + (r : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right ht0_le (le_of_lt hr_pos)
      have hrhs : (M * Real.log (r : ℝ) / (r : ℝ) + 1) * (r : ℝ) =
          M * Real.log (r : ℝ) + (r : ℝ) := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hr_pos)]
      linarith
    have hU_mul : (U.card : ℝ) * (r : ℝ) ≤ (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hU_le (le_of_lt hr_pos)
      have hrhs : (N : ℝ) / (r : ℝ) * (r : ℝ) = (N : ℝ) :=
        div_mul_cancel₀ _ (ne_of_gt hr_pos)
      linarith
    calc ((t0 + U.card : ℕ) : ℝ) * (r : ℝ)
        = (t0 : ℝ) * (r : ℝ) + (U.card : ℝ) * (r : ℝ) := by push_cast; ring
      _ ≤ (M * Real.log (r : ℝ) + (r : ℝ)) + (N : ℝ) := add_le_add ht0_mul hU_mul
      _ = 2 * (N : ℝ) * Real.log (r : ℝ) - Real.log (r : ℝ) + (r : ℝ) + (N : ℝ) := by
            rw [hM_eq]; ring
      _ ≤ 2 * (N : ℝ) * Real.log (r : ℝ) - 0 + (N : ℝ) + (N : ℝ) := by linarith
      _ = 2 * (N : ℝ) * (1 + Real.log (r : ℝ)) := by ring

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R2.H1 := by
  classical
  rintro ⟨σ₁, D₁, hσ₁, hD₁, h1⟩ ⟨M, h2⟩
  let σ : ℝ := min σ₁ (3 / 5)
  let D : ℝ := max (max D₁ 1) ((2 ^ M : ℕ) : ℝ)
  have hσ : 1 / 2 < σ := lt_min hσ₁ (by norm_num)
  have hD : 0 < D :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      (le_trans (le_max_right D₁ 1) (le_max_left _ _))
  refine ⟨σ, D, hσ, hD, fun m q hm hlong _hcut f hbound hnoFour => ?_⟩
  have h2m_pos : 0 < 2 ^ m := pow_pos (by decide : 0 < 2) m
  have h2m_ge : 1 ≤ 2 ^ m := h2m_pos
  by_cases htrans :
      (2 * ((2 ^ m : ℕ) : ℝ) * (1 + Real.log (Erdos142.r 3 (2 ^ m) : ℝ))) ^ 3 ≤
        (q : ℝ) ^ 5 * (Erdos142.r 3 (2 ^ m) : ℝ) ^ 3
  · obtain ⟨t, B, hcov, hfree, hcost⟩ := translate_finish_cover h2m_ge
    have hr3 : 0 < (Erdos142.r 3 (2 ^ m) : ℝ) := by
      exact_mod_cast
        OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R2.r3_positive
          h2m_pos
    have hcube : ((t : ℝ) * (Erdos142.r 3 (2 ^ m) : ℝ)) ^ 3 ≤
        (2 * ((2 ^ m : ℕ) : ℝ) * (1 + Real.log (Erdos142.r 3 (2 ^ m) : ℝ))) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hcost 3
    have hprod : (t : ℝ) ^ 3 * (Erdos142.r 3 (2 ^ m) : ℝ) ^ 3 ≤
        (q : ℝ) ^ 5 * (Erdos142.r 3 (2 ^ m) : ℝ) ^ 3 := by
      calc (t : ℝ) ^ 3 * (Erdos142.r 3 (2 ^ m) : ℝ) ^ 3
          = ((t : ℝ) * (Erdos142.r 3 (2 ^ m) : ℝ)) ^ 3 := by ring
        _ ≤ (q : ℝ) ^ 5 * (Erdos142.r 3 (2 ^ m) : ℝ) ^ 3 := hcube.trans htrans
    have ht3 : (t : ℝ) ^ 3 ≤ (q : ℝ) ^ 5 :=
      le_of_mul_le_mul_right hprod (pow_pos hr3 3)
    have ht35 : (((t : ℝ) ^ (3 / 5 : ℝ)) ^ 5) ≤ (q : ℝ) ^ 5 := by
      rw [← Real.rpow_natCast (n := 5), ← Real.rpow_mul (Nat.cast_nonneg t)]
      norm_num
      exact ht3
    have hprice : (t : ℝ) ^ (3 / 5 : ℝ) ≤ (q : ℝ) := by
      by_contra! hgt
      exact (not_lt_of_ge ht35) (pow_lt_pow_left₀ hgt (by positivity) (by decide))
    obtain ⟨i, -, _⟩ := Finset.mem_biUnion.mp
      (hcov (Finset.mem_Icc.mpr ⟨le_rfl, h2m_ge⟩ : 1 ∈ Finset.Icc 1 (2 ^ m)))
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (show 1 ≤ t by have := i.isLt; omega)
    refine ⟨t, B, hcov, hfree, ?_⟩
    calc (t : ℝ) ^ σ
        ≤ (t : ℝ) ^ (3 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (min_le_right _ _)
      _ ≤ (q : ℝ) := hprice
      _ = 1 * (q : ℝ) := (one_mul _).symm
      _ ≤ D * (q : ℝ) :=
          mul_le_mul_of_nonneg_right
            (le_trans (le_max_right D₁ 1) (le_max_left _ _)) (Nat.cast_nonneg q)
  · by_cases hmM : M ≤ m
    · have h2m_le : 2 ^ m ≤ q * Erdos142.r 4 (2 ^ m) :=
        two_pow_le_mul_r4 f hbound hnoFour
      have h2m_real : ((2 ^ m : ℕ) : ℝ) ≤ (q : ℝ) * (Erdos142.r 4 (2 ^ m) : ℝ) := by
        exact_mod_cast h2m_le
      have h2m_pos_real : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h2m_pos
      have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hlog_le_q : Real.log (m : ℝ) ≤ (q : ℝ) := by
        have hmul : ((2 ^ m : ℕ) : ℝ) * Real.log (m : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) * (q : ℝ) := by
          calc ((2 ^ m : ℕ) : ℝ) * Real.log (m : ℝ)
              ≤ (q : ℝ) * (Erdos142.r 4 (2 ^ m) : ℝ) * Real.log (m : ℝ) :=
                mul_le_mul_of_nonneg_right h2m_real (Real.log_nonneg hm_ge_one)
            _ = (q : ℝ) * ((Erdos142.r 4 (2 ^ m) : ℝ) * Real.log (m : ℝ)) := by ring
            _ ≤ (q : ℝ) * ((2 ^ m : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left (h2 m hmM) (Nat.cast_nonneg q)
            _ = ((2 ^ m : ℕ) : ℝ) * (q : ℝ) := by ring
        exact le_of_mul_le_mul_left hmul h2m_pos_real
      obtain ⟨t, B, hcov, hfree, hprice⟩ :=
        h1 m q hm hlong hlog_le_q (lt_of_not_ge htrans) f hbound hnoFour
      obtain ⟨i, -, _⟩ := Finset.mem_biUnion.mp
        (hcov (Finset.mem_Icc.mpr ⟨le_rfl, h2m_ge⟩ : 1 ∈ Finset.Icc 1 (2 ^ m)))
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast (show 1 ≤ t by have := i.isLt; omega)
      refine ⟨t, B, hcov, hfree, ?_⟩
      calc (t : ℝ) ^ σ
          ≤ (t : ℝ) ^ σ₁ := Real.rpow_le_rpow_of_exponent_le ht1 (min_le_left _ _)
        _ ≤ D₁ * (q : ℝ) := hprice
        _ ≤ D * (q : ℝ) :=
            mul_le_mul_of_nonneg_right
              (le_trans (le_max_left D₁ 1) (le_max_left _ _)) (Nat.cast_nonneg q)
    · have hm_lt : m < M := lt_of_not_ge hmM
      have hq1_nat : 1 ≤ q := by
        have h1lt := hbound 1 (Finset.mem_Icc.mpr ⟨le_rfl, h2m_ge⟩)
        omega
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1_nat
      let B : Fin (2 ^ m) → Finset ℕ := fun i => {i.val + 1}
      refine ⟨2 ^ m, B, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
        refine Finset.mem_biUnion.mpr ⟨⟨x - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp only [B, Finset.mem_singleton]
        omega
      · intro i
        refine ⟨?_, singleton_ap3_free (i.val + 1)⟩
        intro x hx
        rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩
      · have h2m_le_2M : ((2 ^ m : ℕ) : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_lt hm_lt)
        have hσ_le_one : σ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
        calc ((2 ^ m : ℕ) : ℝ) ^ σ
            ≤ ((2 ^ m : ℕ) : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h2m_ge) hσ_le_one
          _ = ((2 ^ m : ℕ) : ℝ) := Real.rpow_one _
          _ ≤ ((2 ^ M : ℕ) : ℝ) := h2m_le_2M
          _ ≤ D := le_max_right _ _
          _ = D * 1 := (mul_one D).symm
          _ ≤ D * (q : ℝ) := mul_le_mul_of_nonneg_left hq1 (le_of_lt hD)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R2_H1_R1
