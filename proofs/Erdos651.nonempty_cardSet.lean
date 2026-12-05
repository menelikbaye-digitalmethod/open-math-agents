import FormalConjectures.ErdosProblems.«651»

/-!
Direct proof in every dimension `k ≥ 2`, without the incumbent's induction on `k`.
Two generic linear functionals `x`, `y` are chosen with `Module.exists_dual_forall_apply_ne_zero`:
`x` is injective on `X`, and `y` makes the cup/cap determinant of every `x`-ordered triple
nonzero (otherwise the triple is collinear, contradicting general position).
Triples are 2-coloured by the sign of the determinant; finite hypergraph Ramsey gives a
monochromatic `n`-set, i.e. a cup for `y` or `-y`, and every point of a cup is strictly separated
from the others by a functional `y - s x`.
Reused from the incumbent: the overall Ramsey/cups-caps strategy (Pohoata and Zakharov, Section 1),
the proof of finite Ramsey via labelled stages and pigeonhole (golfed), the colouring of triples
by the sorted slope comparison and the separating functional `y - s x` with `s` between the
left and right slopes.
-/

open scoped EuclideanGeometry
open Finset

theorem OMA.R (α : Type*) [DecidableEq α] (r n : ℕ) :
    ∃ N, ∀ X : Finset α, N ≤ #X → ∀ c : Finset α → Bool,
      ∃ Y ⊆ X, #Y = n ∧ ∃ b, ∀ A ⊆ Y, #A = r → c A = b := by
  induction r generalizing n with
  | zero => exact ⟨n, fun X hX c => let ⟨Y, h, e⟩ := exists_subset_card_eq hX
      ⟨Y, h, e, c ∅, fun A _ hA => by rw [card_eq_zero.1 hA]⟩⟩
  | succ r ih =>
    have (t : ℕ) : ∃ N, ∀ X : Finset α, N ≤ #X → ∀ c : Finset α → Bool,
        ∃ Y ⊆ X, #Y = t ∧ ∃ l : α → Bool, ∀ A ⊆ Y, #A = r + 1 → ∃ a ∈ A, c A = l a := by
      induction t with
      | zero => exact ⟨0, fun X _ _ => ⟨∅, by simp, rfl, fun _ => true, fun A hA h => by simp_all⟩⟩
      | succ t it =>
        obtain ⟨M, hM⟩ := it
        obtain ⟨N, hN⟩ := ih M
        refine ⟨N + 1, fun X hX c => ?_⟩
        obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #X)
        obtain ⟨R, hR, hRc, b, hb⟩ :=
          hN (X.erase x) (by rw [card_erase_of_mem hx]; omega) fun A => c (insert x A)
        obtain ⟨Y, hY, rfl, l, hl⟩ := hM R hRc.ge c
        refine ⟨insert x Y, insert_subset hx ((hY.trans hR).trans (X.erase_subset x)),
          card_insert_of_notMem fun h => by simpa using hR (hY h), Function.update l x b, fun A hA hcA => ?_⟩
        by_cases hxA : x ∈ A
        · refine ⟨x, hxA, ?_⟩
          simpa [insert_erase hxA] using hb _ ((subset_insert_iff.1 hA).trans hY)
            (by simp [card_erase_of_mem hxA, hcA])
        · obtain ⟨a, ha, e⟩ := hl A ((subset_insert_iff_of_notMem hxA).1 hA) hcA
          exact ⟨a, ha, by rwa [Function.update_of_ne (by rintro rfl; exact hxA ha)]⟩
    obtain ⟨N, hN⟩ := this (2 * n)
    refine ⟨N, fun X hX c => ?_⟩
    obtain ⟨Y, hYX, hY, l, hl⟩ := hN X hX c
    obtain ⟨b, -, hb⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := Y) (f := l) (n := n)
      (fun _ _ => mem_univ _) univ_nonempty (by simp [hY])
    obtain ⟨Z, hZ, hZn⟩ := exists_subset_card_eq hb
    refine ⟨Z, (hZ.trans (filter_subset _ _)).trans hYX, hZn, b, fun A hA hcA => ?_⟩
    obtain ⟨a, ha, e⟩ := hl A (hA.trans (hZ.trans (filter_subset _ _))) hcA
    exact e.trans (mem_filter.1 (hZ (hA ha))).2

theorem OMA.solution : type_of% @Erdos651.nonempty_cardSet := by
  intro k hk n
  classical
  obtain ⟨N, hN⟩ := OMA.R (ℝ^k) 3 n
  refine ⟨N, fun X hX hNX => ?_⟩
  obtain ⟨x, hx⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun i : (X ×ˢ X).filter fun p => p.1 ≠ p.2 => i.1.1 - i.1.2)
    fun i => sub_ne_zero.2 (mem_filter.1 i.2).2
  have hi : Set.InjOn x X := fun a ha b hb e =>
    of_not_not fun h => hx ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨ha, hb⟩, h⟩⟩ (by simp [e])
  obtain ⟨y, hy⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun i : (X ×ˢ X ×ˢ X).filter fun t => x t.1 < x t.2.1 ∧ x t.2.1 < x t.2.2 =>
      x (i.1.2.1 - i.1.1) • (i.1.2.2 - i.1.2.1) - x (i.1.2.2 - i.1.2.1) • (i.1.2.1 - i.1.1))
    fun ⟨⟨a, b, c⟩, h⟩ hw => by
      simp only [mem_filter, mem_product, sub_eq_zero] at h hw
      obtain ⟨⟨ha, hb, hc⟩, h1, h2⟩ := h
      have hac : a ≠ c := by rintro rfl; linarith
      have hbc : b ≠ c := by rintro rfl; linarith
      refine (hX {c, a, b} (by simp [insert_subset_iff, *]) (card_le_three.trans (by omega))
        ).notMem_affineSpan_sdiff ⟨c, by simp⟩ {⟨a, by simp⟩, ⟨b, by simp⟩} ?_
      rw [Set.sdiff_singleton_eq_self (by simp [hac.symm, hbc.symm]), Set.image_pair]
      convert AffineMap.lineMap_mem_affineSpan_pair (x (c - b) / x (b - a) + 1) a b
      rw [AffineMap.lineMap_apply, vsub_eq_sub, add_smul, div_eq_inv_mul, mul_smul, ← hw,
        inv_smul_smul₀ (by rw [map_sub]; exact (sub_pos.2 h1).ne')]
      simp
  obtain ⟨Y, hYX, hY, β, hβ⟩ := hN X hNX fun A => decide (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
    x a < x b → x b < x c → 0 < y (x (b - a) • (c - b) - x (c - b) • (b - a)))
  refine ⟨Y, hYX, hY, ?_⟩
  have key : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, x a < x b → x b < x c →
      0 < (bif β then y else -y) (x (b - a) • (c - b) - x (c - b) • (b - a)) := by
    intro a ha b hb c hc h1 h2
    have hA := hβ {a, b, c} (by simp [insert_subset_iff, *]) (card_eq_three.2
      ⟨a, b, c, by rintro rfl; linarith, by rintro rfl; linarith, by rintro rfl; linarith, rfl⟩)
    cases β
    · exact neg_pos.2 ((not_lt.1 fun h => of_decide_eq_false hA fun a' ha' b' hb' c' hc' h1' h2' => by
        simp only [mem_insert, mem_singleton] at ha' hb' hc'
        rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
          rcases hc' with rfl | rfl | rfl <;> first | exact h | linarith).lt_of_ne
        (hy ⟨(a, b, c), by simp [hYX ha, hYX hb, hYX hc, h1, h2]⟩))
    · exact of_decide_eq_true hA a (by simp) b (by simp) c (by simp) h1 h2
  generalize (bif β then y else -y) = z at key
  rw [convexIndependent_set_iff_notMem_convexHull_sdiff]
  intro p hp hc
  obtain ⟨s, h1, h2⟩ := Order.exists_between_finsets
    ((Y.filter (x · < x p)).image fun q => (z p - z q) / (x p - x q))
    ((Y.filter (x p < x ·)).image fun q => (z q - z p) / (x q - x p)) (by
      simp only [mem_image, mem_filter]
      rintro _ ⟨a, ⟨ha, h1⟩, rfl⟩ _ ⟨c, ⟨hc, h2⟩, rfl⟩
      have := key a ha p hp c hc h1 h2
      simp at this
      rw [div_lt_div_iff₀ (sub_pos.2 h1) (sub_pos.2 h2)]
      linarith)
  refine lt_irrefl ((z - s • x) p) (convexHull_min (fun q hq => ?_)
    (convex_halfSpace_gt (z - s • x).isLinear _) hc)
  show z p - s * x p < z q - s * x q
  rcases lt_or_gt_of_ne fun e => hq.2 (hi (hYX hq.1) (hYX hp) e) with h | h
  · linarith [(div_lt_iff₀ (sub_pos.2 h)).1 (h1 _ (mem_image_of_mem _ (mem_filter.2 ⟨hq.1, h⟩)))]
  · linarith [(lt_div_iff₀ (sub_pos.2 h)).1 (h2 _ (mem_image_of_mem _ (mem_filter.2 ⟨hq.1, h⟩)))]
