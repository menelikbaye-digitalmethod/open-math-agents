import OMAStatements.S_arxiv_2605_09215
import Mathlib

/-!
# arXiv 2605.09215: no-three-in-line sets in one colour class of the `n × n` grid

Three points on one anti-diagonal `x + y = c` are collinear, so a no-three-in-line set `S` meets
each anti-diagonal in at most two points. In the colour class `x + y ≡ ε (mod 2)`:
* `ε = 1`: the anti-diagonals are `c = 1, 3, …, 2n - 3`, which are `n - 1` lines, so `|S| ≤ 2n - 2`;
* `ε = 0`: besides the corners `(0,0)` and `(n-1, n-1)`, the anti-diagonals are
  `c = 2, 4, …, 2n - 4`, which are `n - 2` lines, so `|S| ≤ 2(n - 2) + 2`;
* any other `ε`: the class is empty.

The example `S5` is checked by `decide`.
-/

namespace OMA.P2605_09215

open OMA.S_arxiv_2605_09215

lemma mem_C {n : ℕ} {ε : ℤ} {p : ℤ × ℤ} (hp : p ∈ C n ε) :
    0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n ∧ (p.1 + p.2) % 2 = ε := by
  unfold C at hp
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hp
  obtain ⟨⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, h⟩ := hp
  simp only at ha hb h ⊢
  exact ⟨by positivity, by exact_mod_cast ha, by positivity, by exact_mod_cast hb, h⟩

/-- A no-three-in-line set meets each anti-diagonal in at most two points. -/
lemma fiber_le_two {T : Finset (ℤ × ℤ)} (hT : NoThreeInLine T) (c : ℤ) :
    (T.filter (fun p => p.1 + p.2 = c)).card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.1 h
  simp only [Finset.mem_filter] at hp hq hr
  apply hT p hp.1 q hq.1 r hr.1 hpq hpr hqr
  have e1 : q.1 - p.1 = -(q.2 - p.2) := by linarith [hp.2, hq.2]
  have e2 : r.1 - p.1 = -(r.2 - p.2) := by linarith [hp.2, hr.2]
  rw [e1, e2]; ring

lemma bound (S : Finset (ℤ × ℤ)) (hS : NoThreeInLine S) (V : Finset ℤ)
    (hV : ∀ p ∈ S, p.1 + p.2 ∈ V) : S.card ≤ 2 * V.card := by
  rw [Finset.card_eq_sum_card_fiberwise hV]
  calc ∑ c ∈ V, (S.filter (fun p => p.1 + p.2 = c)).card ≤ ∑ _c ∈ V, 2 :=
        Finset.sum_le_sum fun c _ => fiber_le_two hS c
    _ = 2 * V.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma noThree_sub {S T : Finset (ℤ × ℤ)} (h : T ⊆ S) (hS : NoThreeInLine S) : NoThreeInLine T :=
  fun p hp q hq r hr => hS p (h hp) q (h hq) r (h hr)

theorem part1 : ∀ n : ℕ, 2 ≤ n → ∀ ε : ℤ, ∀ S : Finset (ℤ × ℤ), S ⊆ C n ε → NoThreeInLine S →
    S.card ≤ 2 * n - 2 := by
  intro n hn ε S hSC hS
  by_cases h1 : ε = 1
  · subst h1
    have hV : ∀ p ∈ S, p.1 + p.2 ∈ (Finset.range (n - 1)).image (fun k : ℕ => (2 * k + 1 : ℤ)) := by
      intro p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := mem_C (hSC hp)
      rw [Finset.mem_image]
      refine ⟨((p.1 + p.2 - 1) / 2).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · omega
    have := bound S hS _ hV
    have hc := Finset.card_image_le (s := Finset.range (n - 1)) (f := fun k : ℕ => (2 * k + 1 : ℤ))
    rw [Finset.card_range] at hc
    omega
  by_cases h0 : ε = 0
  · subst h0
    set S' := S.filter (fun p => p ≠ (0, 0) ∧ p ≠ ((n : ℤ) - 1, (n : ℤ) - 1)) with hS'
    have hV : ∀ p ∈ S', p.1 + p.2 ∈
        (Finset.Ioo 0 (n - 1)).image (fun k : ℕ => (2 * k : ℤ)) := by
      intro p hp
      rw [hS', Finset.mem_filter] at hp
      obtain ⟨hp, hne1, hne2⟩ := hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := mem_C (hSC hp)
      have hpos : 0 < p.1 + p.2 := by
        by_contra h
        apply hne1
        ext <;> simp <;> omega
      have hlt : p.1 + p.2 < 2 * (n : ℤ) - 2 := by
        by_contra h
        apply hne2
        ext <;> simp <;> omega
      rw [Finset.mem_image]
      refine ⟨((p.1 + p.2) / 2).toNat, ?_, ?_⟩
      · rw [Finset.mem_Ioo]; omega
      · omega
    have h1' := bound S' (noThree_sub (Finset.filter_subset _ _) hS) _ hV
    have hc := Finset.card_image_le (s := Finset.Ioo 0 (n - 1)) (f := fun k : ℕ => (2 * k : ℤ))
    rw [Nat.card_Ioo] at hc
    have hrest : S.card ≤ S'.card + 2 := by
      have hsub : S ⊆ S' ∪ {(0, 0), ((n : ℤ) - 1, (n : ℤ) - 1)} := by
        intro p hp
        by_cases hq : p ≠ (0, 0) ∧ p ≠ ((n : ℤ) - 1, (n : ℤ) - 1)
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, hq⟩)
        · apply Finset.mem_union_right
          push Not at hq
          by_cases h00 : p = (0, 0)
          · simp [h00]
          · simp [hq h00]
      calc S.card ≤ (S' ∪ {(0, 0), ((n : ℤ) - 1, (n : ℤ) - 1)}).card := Finset.card_le_card hsub
        _ ≤ S'.card + ({(0, 0), ((n : ℤ) - 1, (n : ℤ) - 1)} : Finset (ℤ × ℤ)).card :=
          Finset.card_union_le _ _
        _ ≤ S'.card + 2 := by
          have := Finset.card_insert_le ((0 : ℤ), (0 : ℤ)) ({((n : ℤ) - 1, (n : ℤ) - 1)} : Finset (ℤ × ℤ))
          simp only [Finset.card_singleton] at this
          omega
    omega
  · -- the colour class is empty
    have : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨-, -, -, -, h5⟩ := mem_C (hSC hp)
      omega
    rw [this, Finset.card_empty]
    omega

theorem main' :
    (∀ n : ℕ, 2 ≤ n → ∀ ε : ℤ, ∀ S : Finset (ℤ × ℤ), S ⊆ C n ε → NoThreeInLine S →
      S.card ≤ 2 * n - 2) ∧
    (S5 ⊆ C 5 1 ∧ NoThreeInLine S5 ∧ S5.card = 8) :=
  ⟨part1, by decide, by unfold NoThreeInLine; decide, by decide⟩

end OMA.P2605_09215

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_09215.main := OMA.P2605_09215.main'
