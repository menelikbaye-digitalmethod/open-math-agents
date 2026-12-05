import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Step H1: the dense case of the patch density increment

Hypothesis `absolute`: every `k`-progression-free `f : [0, P) → [0, 1]` on a prime length `P ≥ exp x` with mean at
least `a` has a scored patch at scale `x` against the level `b`. Claim: every such `f` on any length
`N ≥ exp ((2 + x)^E)` with mean at least `a + exp (-x)` has a scored patch at scale `(2 + x)^E` against the lower
level `(1 - τ)^(k-1) b`, with the same dimension bound.

Proof. Put `δ = exp (-x)`. Bertrand's postulate gives a prime `P` with `δ N / 2 < P ≤ δ N`. Cut `[0, N)` into
blocks of length `P` and a remainder shorter than `P`: if every block had sum below `a P`, the total would be at
most `a N + (remainder) < a N + P ≤ (a + δ) N` (`exists_block`). So some block `[s, s + P)` has mean at least `a`,
and `absolute` applies to `i ↦ f (s + i)`. The patch it returns is shifted back by `s`. The scale only grows
(`x ≤ (2 + x)^E`), the length bound survives because `(2 + x)^E ≥ 2 x + 12`, and the score only grows when the
level `b` is lowered, because the patch function is a sum of nonnegative terms.

This proof was written for this step from the statement alone.
-/

namespace E142Dense

open Real MvPolynomial Set
open scoped NNReal BigOperators

lemma expect_fin (N : ℕ) (F : ℕ → ℝ) :
    (𝔼 i : Fin N, F i.val) = (∑ i ∈ Finset.range N, F i) / N := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_eq_sum_range]

lemma sum_blocks (F : ℕ → ℝ) (P : ℕ) : ∀ q : ℕ,
    ∑ i ∈ Finset.range (q * P), F i = ∑ j ∈ Finset.range q, ∑ i ∈ Finset.range P, F (j * P + i)
  | 0 => by simp
  | q + 1 => by rw [add_one_mul, Finset.sum_range_add, sum_blocks F P q, Finset.sum_range_succ]

/-- A function with values in `[0, 1]` and sum at least `(a + δ) N` on `[0, N)` has a block of length `P ≤ δ N`
with sum at least `a P`. -/
lemma exists_block (F : ℕ → ℝ) (N P : ℕ) (a δ : ℝ) (hF : ∀ i < N, F i ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a)
    (hP : 0 < P) (hPN : (P : ℝ) ≤ δ * N) (hmean : (a + δ) * N ≤ ∑ i ∈ Finset.range N, F i) :
    ∃ s : ℕ, s + P ≤ N ∧ a * P ≤ ∑ i ∈ Finset.range P, F (s + i) := by
  by_contra hcon
  obtain ⟨q, m, hm, hN⟩ : ∃ q m, m < P ∧ N = q * P + m :=
    ⟨N / P, N % P, Nat.mod_lt N hP, (Nat.div_add_mod' N P).symm⟩
  subst hN
  have hblock : ∀ j ∈ Finset.range q, ∑ i ∈ Finset.range P, F (j * P + i) ≤ a * P := by
    intro j hj
    by_contra hlt
    have hjq : j * P + P ≤ q * P := by
      have h := Nat.mul_le_mul_right P (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      rw [Nat.succ_mul] at h
      exact h
    exact hcon ⟨j * P, by omega, le_of_lt (not_le.mp hlt)⟩
  have htail : ∑ i ∈ Finset.range m, F (q * P + i) ≤ (m : ℝ) := by
    calc ∑ i ∈ Finset.range m, F (q * P + i) ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) :=
          Finset.sum_le_sum (fun i hi => (hF _ (by have := Finset.mem_range.mp hi; omega)).2)
      _ = (m : ℝ) := by simp
  have htot : ∑ i ∈ Finset.range (q * P + m), F i ≤ (q : ℝ) * (a * P) + m := by
    rw [Finset.sum_range_add, sum_blocks]
    have h1 : ∑ j ∈ Finset.range q, ∑ i ∈ Finset.range P, F (j * P + i) ≤
        ∑ _j ∈ Finset.range q, a * (P : ℝ) := Finset.sum_le_sum hblock
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    linarith
  have hmP : (m : ℝ) < P := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast at hmean hPN
  nlinarith [mul_nonneg ha hm0]

theorem dense_case : ∀ k : ℕ, 4 ≤ k →
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  let ok := fun (N : ℕ) (f : ℕ → ℝ) =>
    (∀ i < N, f i ∈ Icc 0 1) ∧
    ¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0
  let result := fun (N : ℕ) (f : ℕ → ℝ) (x b : ℝ) (D : ℕ) =>
    ∃ (d M u v : ℕ) (g : ℕ → ℝ), patch d (x-d) g ∧ d ≤ D ∧
      0 < v ∧ (∀ i < M, u+v*i < N) ∧ exp (-x)*N ≤ M ∧
      exp (-x) ≤ 𝔼 i : Fin M, (f (u+v*i.val)-b)*g i.val
  ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 → ∀ E : ℕ, 2 ≤ E →
  ∀ (x a b : ℝ) (D : ℕ), 2 ≤ x → exp (-x) ≤ a → a ≤ b → b ≤ 1 →
    (∀ N f, Nat.Prime N → exp x ≤ N → ok N f → a ≤ 𝔼 i : Fin N, f i.val →
      result N f x b D) →
    ∀ (N : ℕ) f, exp ((2+x)^E) ≤ N → ok N f → a+exp (-x) ≤ 𝔼 i : Fin N, f i.val →
      result N f ((2+x)^E) ((1-τ)^(k-1)*b) D := by
  intro k _hk patch ok result τ hτ hτ2 E hE x a b D hx ha hab hb habs N f hN hok hmean
  obtain ⟨hf01, hfree⟩ := hok
  -- constants
  have hA : 0 < exp x := exp_pos x
  have hδ : exp (-x) = (exp x)⁻¹ := Real.exp_neg x
  have hA1 : 1 ≤ exp x := Real.one_le_exp (by linarith)
  have hx' : 2 * x + 12 ≤ (2 + x) ^ E := by
    have h1 : (2 + x) ^ 2 ≤ (2 + x) ^ E := pow_le_pow_right₀ (by linarith) hE
    nlinarith
  have hK : 13 * (exp x * exp x) ≤ exp ((2 + x) ^ E) := by
    have h1 : exp (2 * x + 12) ≤ exp ((2 + x) ^ E) := Real.exp_le_exp.mpr hx'
    have h2 : exp (2 * x + 12) = exp x * exp x * exp 12 := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have h3 : (13 : ℝ) ≤ exp 12 := by have := Real.add_one_le_exp (12 : ℝ); linarith
    have h4 : 0 < exp x * exp x := mul_pos hA hA
    nlinarith
  have hNK : 13 * (exp x * exp x) ≤ (N : ℝ) := hK.trans hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNK
  have hN0 : 0 < N := by exact_mod_cast hNpos
  have ha0 : 0 < a := lt_of_lt_of_le (exp_pos _) ha
  -- the prime length
  have hδN : 13 * exp x ≤ exp (-x) * N := by
    rw [hδ, inv_mul_eq_div, le_div_iff₀ hA]; nlinarith
  have hn1 : 1 ≤ ⌊exp (-x) * N / 2⌋₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.lt_floor_add_one (exp (-x) * N / 2)
    rw [h0] at this
    norm_num at this
    linarith)
  obtain ⟨P, hPp, hnP, hP2⟩ := Nat.exists_prime_lt_and_le_two_mul _ (Nat.one_le_iff_ne_zero.mp hn1)
  have hPle : (P : ℝ) ≤ exp (-x) * N := by
    have h1 : (P : ℝ) ≤ 2 * (⌊exp (-x) * N / 2⌋₊ : ℝ) := by exact_mod_cast hP2
    have h2 : (⌊exp (-x) * N / 2⌋₊ : ℝ) ≤ exp (-x) * N / 2 := Nat.floor_le (by positivity)
    linarith
  have hPgt : exp (-x) * N / 2 < (P : ℝ) := by
    have h1 := Nat.lt_floor_add_one (exp (-x) * N / 2)
    have h2 : ((⌊exp (-x) * N / 2⌋₊ : ℝ) + 1) ≤ (P : ℝ) := by exact_mod_cast hnP
    linarith
  have hPx : exp x ≤ (P : ℝ) := by linarith
  have hsum : (a + exp (-x)) * N ≤ ∑ i ∈ Finset.range N, f i := by
    rw [expect_fin N f, le_div_iff₀ hNpos] at hmean
    exact hmean
  obtain ⟨s, hsP, hblock⟩ := exists_block f N P a (exp (-x)) hf01 ha0.le hPp.pos hPle hsum
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hPp.pos
  -- the hypothesis on the block
  have hok' : ok P (fun i => f (s + i)) := by
    refine ⟨fun i hi => hf01 _ (by omega), ?_⟩
    rintro ⟨u, v, hv, h⟩
    refine hfree ⟨s + u, v, hv, fun j hj => ⟨by have := (h j hj).1; omega, ?_⟩⟩
    have h2 : f (s + (u + j * v)) ≠ 0 := (h j hj).2
    rwa [← add_assoc] at h2
  have hmean' : a ≤ 𝔼 i : Fin P, (fun i => f (s + i)) i.val := by
    rw [expect_fin P (fun i => f (s + i)), le_div_iff₀ hPpos]
    exact hblock
  obtain ⟨d, M, u, v, g, hpatch, hd, hv, hrange, hsize, hscore⟩ :=
    habs P (fun i => f (s + i)) hPp hPx hok' hmean'
  obtain ⟨w, Q, φ, L, hmono, hw, hsupp, hφ, hφ0, hLip, hL, hg⟩ := hpatch
  have hxx : x ≤ (2 + x) ^ E := by linarith
  have hg0 : ∀ t, 0 ≤ g t := by
    intro t
    rw [hg t]
    exact tsum_nonneg (fun z => (hφ _).1)
  have hb' : (1 - τ) ^ (k - 1) * b ≤ b := by
    have h1 : (1 - τ) ^ (k - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hb0 : 0 ≤ b := by linarith
    nlinarith
  refine ⟨d, M, s + u, v, g, ⟨w, Q, φ, L, hmono, hw, hsupp, hφ, hφ0, hLip, ?_, hg⟩, hd, hv, ?_, ?_, ?_⟩
  · exact hL.trans (Real.exp_le_exp.mpr (by linarith))
  · intro i hi
    have := hrange i hi
    omega
  · refine le_trans ?_ hsize
    have h1 : exp (-((2 + x) ^ E)) = (exp ((2 + x) ^ E))⁻¹ := Real.exp_neg _
    have hKpos : 0 < exp ((2 + x) ^ E) := exp_pos _
    rw [h1, inv_mul_eq_div, div_le_iff₀ hKpos, hδ]
    rw [hδ] at hPgt
    have h2 : (exp x)⁻¹ * (N : ℝ) / 2 * exp x = (N : ℝ) / 2 := by field_simp
    have h3 : (N : ℝ) / 2 < (P : ℝ) * exp x := by
      rw [← h2]; exact mul_lt_mul_of_pos_right hPgt hA
    have h4 : (exp x)⁻¹ * (P : ℝ) * exp ((2 + x) ^ E) = (P : ℝ) * exp ((2 + x) ^ E) / exp x := by
      field_simp
    rw [h4, le_div_iff₀ hA]
    nlinarith [mul_le_mul_of_nonneg_left hK hPpos.le]
  · calc exp (-((2 + x) ^ E)) ≤ exp (-x) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 𝔼 i : Fin M, (f (s + (u + v * i.val)) - b) * g i.val := hscore
      _ ≤ 𝔼 i : Fin M, (f (s + u + v * i.val) - (1 - τ) ^ (k - 1) * b) * g i.val := by
          refine Finset.expect_le_expect (fun i _ => ?_)
          rw [← add_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (hg0 _)

end E142Dense

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  E142Dense.dense_case
