import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3

/-!
# Middle-pivot density ceiling, trivial-triple Ceva identity, and density-regime split

We reduce `Erdos101.erdos_101.R2.H1.R3.H2.R3.H4` by proving unconditionally that:
1. On the linear-degree middle-pivot star `T₀.filter (fun e => e.2.1 = y₀)`, every triple has
   `e.1 ≠ y₀`, so its injective first-coordinate image lies in `Finset.univ.erase y₀` of size
   `S.card - 1`. Hence `η₀ * S.card ≤ S.card - 1`, closing every `η₀ ≥ 1` vacuously (with `N = 1`).
2. On every genuine triple `e ∈ T₀`, the Ceva ratio satisfies
   `a e.1 e.2.2 * d e.1 e.2.1 / b e.2.1 e.2.2 = 1`.
3. Whenever `S.card ^ 2 < 2 * T₀.card`, averaging over `x : S` produces a heavy first-coordinate
   vertex `x₀ : S` with `S.card < 2 * (T₀.filter (fun e => e.1 = x₀)).card`.

This splits `0 < η₀ < 1` into:
- `H1`: `2 * T₀.card ≤ S.card ^ 2` with the trivial-triple Ceva identity.
- `H2`: `S.card ^ 2 < 2 * T₀.card` with the trivial-triple Ceva identity and a guaranteed heavy
  first-coordinate vertex `x₀ : S`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical

/-- If `S.card ^ 2 < 2 * T₀.card`, some `x₀ : S` has `S.card < 2 * (T₀.filter (fun e => e.1 = x₀)).card`. -/
lemma exists_heavy_first {S : Finset ℝ²} {T₀ : Finset (S × S × S)}
    (hgt : S.card ^ 2 < 2 * T₀.card) :
    ∃ x₀ : S, S.card < 2 * (T₀.filter (fun e => e.1 = x₀)).card := by
  by_contra hno
  push Not at hno
  have hpart : ∑ x : S, (T₀.filter (fun e => e.1 = x)).card = T₀.card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun e : S × S × S => e.1)
      (s := T₀) (t := (Finset.univ : Finset S)) (fun _ _ => Finset.mem_univ _)
    exact h.symm
  have hsum : 2 * T₀.card ≤ S.card * S.card := by
    calc
      2 * T₀.card = 2 * ∑ x : S, (T₀.filter (fun e => e.1 = x)).card := by rw [hpart]
      _ = ∑ x : S, 2 * (T₀.filter (fun e => e.1 = x)).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _x : S, S.card := Finset.sum_le_sum (fun x _ => hno x)
      _ = (Finset.univ : Finset S).card * S.card := by simp
      _ = S.card * S.card := by rw [Finset.card_univ, Fintype.card_coe]
  have hsq : S.card * S.card = S.card ^ 2 := (sq S.card).symm
  omega

/-- Branch 1: `0 < η₀ < 1`, moderate density `2 * T₀.card ≤ S.card ^ 2`, with the trivial-triple
Ceva ratio identity. -/
def H1 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → η₀ < 1 → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T₀ : Finset (S × S × S), ExplicitDisjoint T₀ → η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
      2 * T₀.card ≤ S.card ^ 2 →
      (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
      (∀ e ∈ T₀, a e.1 e.2.2 * d e.1 e.2.1 / b e.2.1 e.2.2 = 1) →
      (∀ e ∈ T₀,
        (1 : ℝ) + (d e.1 e.2.1 : ℝ) ≠ 0 ∧
        (a e.1 e.2.2 : ℝ) * (1 + (d e.1 e.2.1 : ℝ)) = 1 ∧
        (e.2.2 : ℝ²) - (e.1 : ℝ²) = (b e.2.1 e.2.2 : ℝ) • ((e.2.1 : ℝ²) - (e.1 : ℝ²))) →
      (∀ x : S, (T₀.filter (fun e => e.1 = x)).card ≤ S.card) →
      η₀ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 →
      (∃ y₀ : S,
        η₀ * S.card ≤ (T₀.filter (fun e => e.2.1 = y₀)).card ∧
        ((T₀.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
          (T₀.filter (fun e => e.2.1 = y₀)).card) →
      ∃ T : Finset (S × S × S), T ⊆ T₀ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
          (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K

/-- Branch 2: `0 < η₀ < 1`, ultra-dense `S.card ^ 2 < 2 * T₀.card`, with the trivial-triple
Ceva ratio identity and a guaranteed heavy first-coordinate vertex `x₀ : S`. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → η₀ < 1 → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T₀ : Finset (S × S × S), ExplicitDisjoint T₀ → η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
      S.card ^ 2 < 2 * T₀.card →
      (∃ x₀ : S, S.card < 2 * (T₀.filter (fun e => e.1 = x₀)).card) →
      (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
      (∀ e ∈ T₀, a e.1 e.2.2 * d e.1 e.2.1 / b e.2.1 e.2.2 = 1) →
      (∀ e ∈ T₀,
        (1 : ℝ) + (d e.1 e.2.1 : ℝ) ≠ 0 ∧
        (a e.1 e.2.2 : ℝ) * (1 + (d e.1 e.2.1 : ℝ)) = 1 ∧
        (e.2.2 : ℝ²) - (e.1 : ℝ²) = (b e.2.1 e.2.2 : ℝ) • ((e.2.1 : ℝ²) - (e.1 : ℝ²))) →
      (∀ x : S, (T₀.filter (fun e => e.1 = x)).card ≤ S.card) →
      η₀ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 →
      (∃ y₀ : S,
        η₀ * S.card ≤ (T₀.filter (fun e => e.2.1 = y₀)).card ∧
        ((T₀.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
          (T₀.filter (fun e => e.2.1 = y₀)).card) →
      ∃ T : Finset (S × S × S), T ⊆ T₀ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
          (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3.H4 := by
  intro h1 h2 η₀ hη₀
  by_cases hη_lt : η₀ < 1
  · obtain ⟨k1, η1, hη1, N1, hN1⟩ := h1 η₀ hη₀ hη_lt
    obtain ⟨k2, η2, hη2, N2, hN2⟩ := h2 η₀ hη₀ hη_lt
    refine ⟨max k1 k2, min η1 η2, lt_min hη1 hη2, max N1 N2, ?_⟩
    intro S hN hNC T₀ hED hcard hinj hel a b d habd hbary hcap hch hpiv
    have hceva : ∀ e ∈ T₀, a e.1 e.2.2 * d e.1 e.2.1 / b e.2.1 e.2.2 = 1 := by
      intro e he
      rw [(habd e he).2.2]
      ext
      push_cast
      field_simp
    by_cases hmod : 2 * T₀.card ≤ S.card ^ 2
    · obtain ⟨T, hTsub, hTcard, K, hKcard, hKmem⟩ :=
        hN1 S ((le_max_left N1 N2).trans hN) hNC T₀ hED hcard hmod hinj hel a b d habd hceva
          hbary hcap hch hpiv
      refine ⟨T, hTsub, ?_, K, hKcard.trans (le_max_left k1 k2), hKmem⟩
      exact (mul_le_mul_of_nonneg_right (min_le_left η1 η2) (sq_nonneg _)).trans hTcard
    · have hultra : S.card ^ 2 < 2 * T₀.card := by omega
      have hheavy := exists_heavy_first hultra
      obtain ⟨T, hTsub, hTcard, K, hKcard, hKmem⟩ :=
        hN2 S ((le_max_right N1 N2).trans hN) hNC T₀ hED hcard hultra hheavy hinj hel a b d habd
          hceva hbary hcap hch hpiv
      refine ⟨T, hTsub, ?_, K, hKcard.trans (le_max_right k1 k2), hKmem⟩
      exact (mul_le_mul_of_nonneg_right (min_le_right η1 η2) (sq_nonneg _)).trans hTcard
  · refine ⟨0, 1, by norm_num, 1, ?_⟩
    intro S hN _ T₀ _ _ _ hel _ _ _ _ _ _ _ hpiv
    obtain ⟨y₀, hy₀card, hy₀img⟩ := hpiv
    have hsub : (T₀.filter (fun e => e.2.1 = y₀)).image (fun e => e.1) ⊆
        (Finset.univ : Finset S).erase y₀ := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨heT, hey⟩ := Finset.mem_filter.mp he
      have hne : e.1 ≠ y₀ := hey ▸ (hel e heT).1
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have hle : (T₀.filter (fun e => e.2.1 = y₀)).card ≤ S.card - 1 := by
      rw [← hy₀img]
      calc
        ((T₀.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card
            ≤ ((Finset.univ : Finset S).erase y₀).card := Finset.card_le_card hsub
        _ = (Finset.univ : Finset S).card - 1 := Finset.card_erase_of_mem (Finset.mem_univ y₀)
        _ = S.card - 1 := by rw [Finset.card_univ, Fintype.card_coe]
    have hltN : (T₀.filter (fun e => e.2.1 = y₀)).card + 1 ≤ S.card := by omega
    have hltR : ((T₀.filter (fun e => e.2.1 = y₀)).card : ℝ) + 1 ≤ (S.card : ℝ) := by
      exact_mod_cast hltN
    have hη_ge : (1 : ℝ) ≤ η₀ := not_lt.mp hη_lt
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    nlinarith

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R3
