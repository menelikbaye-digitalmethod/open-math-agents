import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2

/-!
# Zero-Anchored Translation Normalization, Homogeneous Ray Elimination, and Inductive Length Transfer

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2.H2` (prime-cyclic `k`-AP-free
polylogarithmic bounds `(E.card : ℝ) ≤ C * p / (log p) ^ 5` for all `k ≥ 5`) into:
- `H1`: the base `k = 5` (`U^4`-threshold) prime-cyclic density bound normalized to `0 ∈ E` and
  equipped with homogeneous `4`-ray-freeness (`¬ ∃ d ≠ 0, ∀ j < 4, (j + 1) * d ∈ E`),
- `H2`: the inductive length-increment transfer `m → m + 1` (`5 ≤ m`) from the `m`-AP-free
  polylogarithmic bound to zero-anchored `(m + 1)`-AP-free sets equipped with homogeneous
  `m`-ray-freeness.

Unconditionally proved below:
1. Cardinality-preserving and `k`-AP-freeness-preserving translation normalization `x ↦ x - x₀`
   in `ZMod p`, plus unconditional disposal of `E = ∅` via nonnegativity of `C * p / (log p) ^ 5`
   for `p ≥ 2`.
2. Homogeneous `(m)`-ray elimination (`homog_ray_free_of_zero_mem`): whenever `0 ∈ E` and `E` is
   `(m + 1)`-AP-free, `E` contains no nonzero homogeneous progression `{d, 2d, ..., m d}`.
3. Full induction over all `k ≥ 5` lifting the anchored inductive tower back to arbitrary `E`.
-/

open Filter Real
open scoped BigOperators

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1

lemma translate_card_eq {p : ℕ} (E : Finset (ZMod p)) (x₀ : ZMod p) :
    (E.image (fun x => x - x₀)).card = E.card := by
  refine Finset.card_image_of_injective E ?_
  intro x y hxy
  dsimp at hxy
  calc x = (x - x₀) + x₀ := by ring
    _ = (y - x₀) + x₀ := by rw [hxy]
    _ = y := by ring

lemma zero_mem_translate {p : ℕ} {E : Finset (ZMod p)} {x₀ : ZMod p} (hx₀ : x₀ ∈ E) :
    (0 : ZMod p) ∈ E.image (fun x => x - x₀) :=
  Finset.mem_image.mpr ⟨x₀, hx₀, sub_self x₀⟩

lemma apFree_translate {p k : ℕ} {E : Finset (ZMod p)} (x₀ : ZMod p)
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
      a + (i : ZMod p) * d ∈ E.image (fun x => x - x₀) := by
  rintro ⟨a, d, hd, hmem⟩
  refine hfree ⟨a + x₀, d, hd, fun i hi => ?_⟩
  obtain ⟨y, hyE, hy_eq⟩ := Finset.mem_image.mp (hmem i hi)
  have hy : y = (a + x₀) + (i : ZMod p) * d := by
    calc y = (y - x₀) + x₀ := by ring
      _ = (a + (i : ZMod p) * d) + x₀ := by rw [hy_eq]
      _ = (a + x₀) + (i : ZMod p) * d := by ring
  exact hy ▸ hyE

lemma homog_ray_free_of_zero_mem {p m : ℕ} {E : Finset (ZMod p)}
    (h0 : (0 : ZMod p) ∈ E)
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < m + 1 → a + (i : ZMod p) * d ∈ E) :
    ¬ ∃ d : ZMod p, d ≠ 0 ∧ ∀ j : ℕ, j < m → ((j + 1 : ℕ) : ZMod p) * d ∈ E := by
  rintro ⟨d, hd, hray⟩
  refine hfree ⟨0, d, hd, fun i hi => ?_⟩
  rcases i with _ | j
  · simpa using h0
  · have hj : j < m := by omega
    simpa using hray j hj

lemma lift_anchored_bound {k : ℕ} {C : ℝ} (hC : 0 < C)
    (hanc : ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p), (0 : ZMod p) ∈ E →
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5 := by
  filter_upwards [hanc, eventually_ge_atTop 2] with p hp hp2 hprime E hfree
  rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
    simpa using div_nonneg (mul_nonneg hC.le (Nat.cast_nonneg p)) (pow_nonneg hlog 5)
  · let E' := E.image (fun x => x - x₀)
    have hcard : (E'.card : ℝ) = (E.card : ℝ) := by
      exact_mod_cast translate_card_eq E x₀
    rw [← hcard]
    exact hp hprime E' (zero_mem_translate hx₀) (apFree_translate x₀ hfree)

/-- Base `k = 5` prime-cyclic `(log p) ^ 5` bound for zero-anchored, homogeneous `4`-ray-free sets. -/
def H1 : Prop :=
  ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p), (0 : ZMod p) ∈ E →
      (¬ ∃ d : ZMod p, d ≠ 0 ∧ ∀ j : ℕ, j < 4 → ((j + 1 : ℕ) : ZMod p) * d ∈ E) →
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C₅ * (p : ℝ) / Real.log (p : ℝ) ^ 5

/-- Inductive `m → m + 1` (`5 ≤ m`) prime-cyclic `(log p) ^ 5` transfer for zero-anchored,
homogeneous `m`-ray-free sets given the `m`-AP-free bound. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < m → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5) →
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p), (0 : ZMod p) ∈ E →
        (¬ ∃ d : ZMod p, d ≠ 0 ∧ ∀ j : ℕ, j < m → ((j + 1 : ℕ) : ZMod p) * d ∈ E) →
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < m + 1 → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C' * (p : ℝ) / Real.log (p : ℝ) ^ 5

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2.H2 := by
  intro h1 h2 k
  induction k with
  | zero =>
    intro hk
    omega
  | succ m ih =>
    intro hm
    by_cases hm4 : m = 4
    · subst hm4
      obtain ⟨C₅, hC₅, hanc₅⟩ := h1
      refine ⟨C₅, hC₅, lift_anchored_bound hC₅ ?_⟩
      filter_upwards [hanc₅] with p hp hprime E h0 hfree
      exact hp hprime E h0 (homog_ray_free_of_zero_mem h0 hfree) hfree
    · have hm5 : 5 ≤ m := by omega
      obtain ⟨C, hC, hprev⟩ := ih hm5
      obtain ⟨C', hC', hanc'⟩ := h2 m hm5 ⟨C, hC, hprev⟩
      refine ⟨C', hC', lift_anchored_bound hC' ?_⟩
      filter_upwards [hanc'] with p hp hprime E h0 hfree
      exact hp hprime E h0 (homog_ray_free_of_zero_mem h0 hfree) hfree

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1
