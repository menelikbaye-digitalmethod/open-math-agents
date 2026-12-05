import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2

/-!
# Sharp `1 / 27` tripartite density ceiling, linear part sizes, and first-part balance split

We reduce `Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R2.H2` by proving unconditionally (crediting
note #252317 for the sharp `1 / 27` threshold analysis):
1. For every `(a, b) ∈ W1 × W2` with a nonempty fiber in `C`, the marked witness `z : W3` lies
   on `line[ℝ, a, b]`, so `(a, b, z) ∉ C`. Hence every fiber has size at most `W3.card - 1`,
   giving `C.card ≤ W1.card * W2.card * (W3.card - 1)` and strictly
   `27 * C.card < (W1 ∪ W2 ∪ W3).card ^ 3` whenever `1 ≤ (W1 ∪ W2 ∪ W3).card`.
2. Consequently every `δ ≥ 1 / 27` (including the endpoint `δ = 1 / 27`) is closed vacuously
   with `N = 1`.
3. For every `0 < δ < 1 / 27` and `1 ≤ n`, all three parts have linear size
   `δ * n ≤ W1.card, W2.card, W3.card`.
4. We split `0 < δ < 1 / 27` cleanly at `(W1 ∪ W2 ∪ W3).card ≤ 3 * W1.card` (`H1`) vs
   `3 * W1.card < (W1 ∪ W2 ∪ W3).card` (`H2`).
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

/-- Three-variable AM-GM on `ℕ`: `27 * a * b * c ≤ (a + b + c) ^ 3`. -/
lemma amgm_three (a b c : ℕ) : 27 * a * b * c ≤ (a + b + c) ^ 3 := by
  zify
  have hid : 2 * (((a : ℤ) + b + c) ^ 3 - 27 * a * b * c) =
      ((a : ℤ) + b + c) * (((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2) +
      6 * ((a : ℤ) * ((b : ℤ) - c) ^ 2 + (b : ℤ) * ((c : ℤ) - a) ^ 2 +
        (c : ℤ) * ((a : ℤ) - b) ^ 2) := by ring
  have hnn : (0 : ℤ) ≤
      ((a : ℤ) + b + c) * (((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2) +
      6 * ((a : ℤ) * ((b : ℤ) - c) ^ 2 + (b : ℤ) * ((c : ℤ) - a) ^ 2 +
        (c : ℤ) * ((a : ℤ) - b) ^ 2) := by positivity
  linarith

/-- Strict cubic ceiling `27 * C.card < (W1 ∪ W2 ∪ W3).card ^ 3` when `1 ≤ (W1 ∪ W2 ∪ W3).card`
and every triple in `C` is noncollinear with a witness on its `(W1, W2)` side. -/
lemma strict_tripartite_cubic_cap {W1 W2 W3 : Finset ℝ²}
    (d12 : Disjoint W1 W2) (d13 : Disjoint W1 W3) (d23 : Disjoint W2 W3)
    (hn1 : 1 ≤ (W1 ∪ W2 ∪ W3).card)
    (C : Finset (W1 × W2 × W3))
    (hC : ∀ e ∈ C, (e.2.2 : ℝ²) ∉ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
      ∃ z : W3, (z : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :
    27 * C.card < (W1 ∪ W2 ∪ W3).card ^ 3 := by
  have hu : (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card := by
    have d123 : Disjoint (W1 ∪ W2) W3 := by simp [d13, d23]
    rw [Finset.card_union_of_disjoint d123, Finset.card_union_of_disjoint d12]
  by_cases hCempty : C = ∅
  · rw [hCempty]
    simp only [Finset.card_empty, mul_zero]
    exact pow_pos (by omega) 3
  · have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCempty
    obtain ⟨e0, he0⟩ := hCne
    have hW1_pos : 0 < W1.card := Finset.card_pos.mpr ⟨e0.1.1, e0.1.2⟩
    have hW2_pos : 0 < W2.card := Finset.card_pos.mpr ⟨e0.2.1.1, e0.2.1.2⟩
    have hW3_pos : 0 < W3.card := Finset.card_pos.mpr ⟨e0.2.2.1, e0.2.2.2⟩
    have hfib : ∀ p : W1 × W2, (C.filter (fun e => (e.1, e.2.1) = p)).card ≤ W3.card - 1 := by
      intro p
      by_cases hf : (C.filter (fun e => (e.1, e.2.1) = p)).Nonempty
      · obtain ⟨e, he⟩ := hf
        obtain ⟨heC, hep⟩ := Finset.mem_filter.mp he
        obtain ⟨_, z, hz⟩ := hC e heC
        have hsub : (C.filter (fun e' => (e'.1, e'.2.1) = p)).image (fun e' => e'.2.2) ⊆
            (Finset.univ : Finset W3).erase z := by
          intro w hw
          obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨he'C, he'p⟩ := Finset.mem_filter.mp he'
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro hweq
          have ⟨heq1, heq2⟩ := Prod.mk.inj (he'p.trans hep.symm)
          have hnot := (hC e' he'C).1
          rw [heq1, heq2, hweq] at hnot
          exact hnot hz
        have hinj : Set.InjOn (fun e' : W1 × W2 × W3 => e'.2.2)
            ((C.filter (fun e' => (e'.1, e'.2.1) = p)) : Set (W1 × W2 × W3)) := by
          intro x hx y hy hxy
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          have ⟨h1, h2⟩ := Prod.mk.inj (hx'.trans hy'.symm)
          exact Prod.ext h1 (Prod.ext h2 hxy)
        calc
          (C.filter (fun e' => (e'.1, e'.2.1) = p)).card
              = ((C.filter (fun e' => (e'.1, e'.2.1) = p)).image (fun e' => e'.2.2)).card :=
                (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((Finset.univ : Finset W3).erase z).card := Finset.card_le_card hsub
          _ = (Finset.univ : Finset W3).card - 1 := Finset.card_erase_of_mem (Finset.mem_univ z)
          _ = W3.card - 1 := by rw [Finset.card_univ, Fintype.card_coe]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hf, Finset.card_empty]
        exact Nat.zero_le _
    have hpart : C.card = ∑ p : W1 × W2, (C.filter (fun e => (e.1, e.2.1) = p)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun e : W1 × W2 × W3 => (e.1, e.2.1))
        (s := C) (t := (Finset.univ : Finset (W1 × W2))) (fun _ _ => Finset.mem_univ _)
    have hC_le : C.card ≤ W1.card * W2.card * (W3.card - 1) := by
      rw [hpart]
      calc
        ∑ p : W1 × W2, (C.filter (fun e => (e.1, e.2.1) = p)).card
            ≤ ∑ _p : W1 × W2, (W3.card - 1) := Finset.sum_le_sum (fun p _ => hfib p)
        _ = (Finset.univ : Finset (W1 × W2)).card * (W3.card - 1) := by simp
        _ = W1.card * W2.card * (W3.card - 1) := by simp [Fintype.card_prod, Fintype.card_coe]
    have hC_lt : C.card < W1.card * W2.card * W3.card := by
      have h1 : W1.card * W2.card * (W3.card - 1) < W1.card * W2.card * W3.card :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hW1_pos hW2_pos)
      omega
    have h27 : 27 * C.card < 27 * W1.card * W2.card * W3.card := by
      calc
        27 * C.card < 27 * (W1.card * W2.card * W3.card) := Nat.mul_lt_mul_of_pos_left hC_lt (by decide)
        _ = 27 * W1.card * W2.card * W3.card := by ring
    rw [hu]
    exact lt_of_lt_of_le h27 (amgm_three W1.card W2.card W3.card)

/-- Branch 1: sharp range `0 < δ < 1 / 27`, linear part sizes, and heavy first part
`(W1 ∪ W2 ∪ W3).card ≤ 3 * W1.card`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 27 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      N ≤ (W1 ∪ W2 ∪ W3).card →
      δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ W1.card →
      δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ W2.card →
      δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ W3.card →
      (W1 ∪ W2 ∪ W3).card ≤ 3 * W1.card →
      NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
      ∀ C : Finset (W1 × W2 × W3),
        δ * ((W1 ∪ W2 ∪ W3).card : ℝ)^3 ≤ C.card →
        (∀ e ∈ C, (e.2.2 : ℝ²) ∉ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
          ∃ x : W1, ∃ y : W2, ∃ z : W3,
            (x : ℝ²) ∈ line[ℝ,(e.2.1 : ℝ²),(e.2.2 : ℝ²)] ∧
            (y : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.2 : ℝ²)] ∧
            (z : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
            (z : ℝ²) ∉ line[ℝ,(x : ℝ²),(y : ℝ²)]) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
            ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

/-- Branch 2: sharp range `0 < δ < 1 / 27`, linear part sizes, and light first part
`3 * W1.card < (W1 ∪ W2 ∪ W3).card`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 27 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      N ≤ (W1 ∪ W2 ∪ W3).card →
      δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ W1.card →
      δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ W2.card →
      δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ W3.card →
      3 * W1.card < (W1 ∪ W2 ∪ W3).card →
      NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
      ∀ C : Finset (W1 × W2 × W3),
        δ * ((W1 ∪ W2 ∪ W3).card : ℝ)^3 ≤ C.card →
        (∀ e ∈ C, (e.2.2 : ℝ²) ∉ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
          ∃ x : W1, ∃ y : W2, ∃ z : W3,
            (x : ℝ²) ∈ line[ℝ,(e.2.1 : ℝ²),(e.2.2 : ℝ²)] ∧
            (y : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.2 : ℝ²)] ∧
            (z : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
            (z : ℝ²) ∉ line[ℝ,(x : ℝ²),(y : ℝ²)]) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
            ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2 δ hδ
  by_cases hδ_lt : δ < 1 / 27
  · obtain ⟨d1, c1, hc1, N1, hN1⟩ := h1 δ hδ hδ_lt
    obtain ⟨d2, c2, hc2, N2, hN2⟩ := h2 δ hδ hδ_lt
    refine ⟨max d1 d2, min c1 c2, lt_min hc1 hc2, max 1 (max N1 N2), ?_⟩
    intro W1 W2 W3 d12 d13 d23 hN hNC C hCcard hCmark
    set n := (W1 ∪ W2 ∪ W3).card
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    have hC_prod : C.card ≤ W1.card * W2.card * W3.card := by
      calc
        C.card ≤ (Finset.univ : Finset (W1 × W2 × W3)).card := Finset.card_le_univ C
        _ = W1.card * (W2.card * W3.card) := by simp [Fintype.card_prod, Fintype.card_coe]
        _ = W1.card * W2.card * W3.card := by ring
    have hW1_le : W1.card ≤ n := Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left)
    have hW2_le : W2.card ≤ n := Finset.card_le_card (Finset.subset_union_right.trans Finset.subset_union_left)
    have hW3_le : W3.card ≤ n := Finset.card_le_card Finset.subset_union_right
    have hW1_ge : δ * (n : ℝ) ≤ (W1.card : ℝ) := by
      have h1' : C.card ≤ W1.card * n * n :=
        hC_prod.trans (Nat.mul_le_mul (Nat.mul_le_mul_left W1.card hW2_le) hW3_le)
      have h1R : (C.card : ℝ) ≤ (W1.card : ℝ) * (n : ℝ) ^ 2 := by
        have h' : (C.card : ℝ) ≤ (W1.card : ℝ) * (n : ℝ) * (n : ℝ) := by exact_mod_cast h1'
        nlinarith
      nlinarith
    have hW2_ge : δ * (n : ℝ) ≤ (W2.card : ℝ) := by
      have h2' : C.card ≤ n * W2.card * n :=
        hC_prod.trans (Nat.mul_le_mul (Nat.mul_le_mul_right W2.card hW1_le) hW3_le)
      have h2R : (C.card : ℝ) ≤ (W2.card : ℝ) * (n : ℝ) ^ 2 := by
        have h' : (C.card : ℝ) ≤ (n : ℝ) * (W2.card : ℝ) * (n : ℝ) := by exact_mod_cast h2'
        nlinarith
      nlinarith
    have hW3_ge : δ * (n : ℝ) ≤ (W3.card : ℝ) := by
      have h3' : C.card ≤ n * n * W3.card :=
        hC_prod.trans (Nat.mul_le_mul_right W3.card (Nat.mul_le_mul hW1_le hW2_le))
      have h3R : (C.card : ℝ) ≤ (W3.card : ℝ) * (n : ℝ) ^ 2 := by
        have h' : (C.card : ℝ) ≤ (n : ℝ) * (n : ℝ) * (W3.card : ℝ) := by exact_mod_cast h3'
        nlinarith
      nlinarith
    by_cases hheavy : n ≤ 3 * W1.card
    · obtain ⟨F, hFne, hFdeg, hFcap⟩ :=
        hN1 W1 W2 W3 d12 d13 d23 ((le_max_left N1 N2).trans ((le_max_right 1 _).trans hN))
          hW1_ge hW2_ge hW3_ge hheavy hNC C hCcard hCmark
      refine ⟨F, hFne, hFdeg.trans (le_max_left d1 d2), ?_⟩
      exact (mul_le_mul_of_nonneg_right (min_le_left c1 c2) (Nat.cast_nonneg _)).trans hFcap
    · have hlight : 3 * W1.card < n := by omega
      obtain ⟨F, hFne, hFdeg, hFcap⟩ :=
        hN2 W1 W2 W3 d12 d13 d23 ((le_max_right N1 N2).trans ((le_max_right 1 _).trans hN))
          hW1_ge hW2_ge hW3_ge hlight hNC C hCcard hCmark
      refine ⟨F, hFne, hFdeg.trans (le_max_right d1 d2), ?_⟩
      exact (mul_le_mul_of_nonneg_right (min_le_right c1 c2) (Nat.cast_nonneg _)).trans hFcap
  · refine ⟨1, 1, by norm_num, 1, ?_⟩
    intro W1 W2 W3 d12 d13 d23 hN _ C hCcard hCmark
    have hcapN : 27 * C.card < (W1 ∪ W2 ∪ W3).card ^ 3 :=
      strict_tripartite_cubic_cap d12 d13 d23 hN C (fun e he => by
        obtain ⟨hnc, _, _, z, _, _, hz, _⟩ := hCmark e he
        exact ⟨hnc, z, hz⟩)
    have hcapR : (27 : ℝ) * (C.card : ℝ) < ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 := by exact_mod_cast hcapN
    have hn_pos : (0 : ℝ) < ((W1 ∪ W2 ∪ W3).card : ℝ) := by
      exact_mod_cast (show 0 < (W1 ∪ W2 ∪ W3).card by omega)
    have hn3_pos : (0 : ℝ) < ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 := pow_pos hn_pos 3
    have hδ_ge : (1 : ℝ) / 27 ≤ δ := not_lt.mp hδ_lt
    nlinarith

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1
