import FormalConjectures.ErdosProblems.«832»

/-!
# Counterexample to Erdős Problem 832 (r = 4)

Noga Alon disproved the bound. This proof reuses the construction and overall plan of the
incumbent proof (authors of the source formalization: Aristotle, OpenAI Codex and GPT-5.6 Sol,
adapted from plby/lean-proofs, src/latest/ErdosProblems/Erdos832.lean): vertices are two copies of
the binary vector space of dimension n+1; edges are the 4-sets inside one copy, plus 2+2 sets whose
pair-sum of inner products vanishes. Reused from it: this edge set; the fact that every 5 vertices
contain an edge (pigeonhole on a 2-valued function over 3 points); the edge count via the balanced
halves of a nonzero parity functional; the pigeonhole lower bound 2^n on the chromatic number;
taking the chromatic number with Nat.find, the identity coloring, transfer to Fin via equivFin,
the choice n = K + 9 with K < 2^n, and the polynomial comparison (ring_nf; omega) for k at least 512.
New here: vertices as a Sum type with disjSum/toLeft/toRight, the edge family as the image of a
sigma finset, coefficients in ZMod 2 with dotProduct, balance from
AddMonoidHom.card_fiber_eq_of_mem_range, and choose bounds via descFactorial.
-/

namespace E832

open Finset

abbrev W (d : ℕ) := Fin d → ZMod 2

def g {d} (a b : Finset (W d)) : ZMod 2 := ∑ y ∈ b, ∑ x ∈ a, x ⬝ᵥ y

def Q (d) : Finset ((_ : Finset (W d)) × Finset (W d)) :=
  ((univ.powersetCard 4).sigma fun _ => {∅}) ∪ (({∅} : Finset _).sigma fun _ => univ.powersetCard 4) ∪
    (univ.powersetCard 2).sigma fun a => (univ.powersetCard 2).filter (g a · = 0)

def E (d) : Finset (Finset (W d ⊕ W d)) := (Q d).image fun p => p.1.disjSum p.2

lemma A (n k : ℕ) : k.factorial * n.choose k ≤ n ^ k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n k

lemma P2 {d} (A : Finset (W d)) (f : W d → ZMod 2) (h : 3 ≤ #A) :
    ∃ a ⊆ A, #a = 2 ∧ ∑ x ∈ a, f x = 0 := by
  obtain ⟨x, hx, y, hy, hxy, e⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (s := A) (t := (univ : Finset (ZMod 2))) (by simp; omega) fun a _ => mem_univ (f a)
  exact ⟨{x, y}, by simp [insert_subset_iff, *], card_pair hxy, by
    rw [sum_pair hxy, e, CharTwo.add_self_eq_zero]⟩

lemma F {d} {a : Finset (W d)} (ha : #a = 2) :
    4 * #((univ.powersetCard 2).filter (g a · = 0)) ≤ (2 ^ d) ^ 2 := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 ha
  let h : W d →+ ZMod 2 := AddMonoidHom.mk' (fun v => ∑ z ∈ {x, y}, z ⬝ᵥ v) fun _ _ => by
    simp [dotProduct_add, sum_add_distrib]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  have e := AddMonoidHom.card_fiber_eq_of_mem_range h ⟨0, map_zero h⟩ ⟨Pi.single i 1, by
    show ∑ z ∈ {x, y}, z ⬝ᵥ Pi.single i 1 = 1
    rw [sum_pair hxy, dotProduct_single, dotProduct_single, mul_one, mul_one]
    exact (by decide : ∀ p q : ZMod 2, p ≠ q → p + q = 1) _ _ hi⟩
  have u := card_le_univ (univ.filter (h · = 0) ∪ univ.filter (h · = 1))
  rw [card_union_of_disjoint (disjoint_filter.2 fun _ _ h1 => by simp [h1])] at u
  have s : (univ.powersetCard 2).filter (g {x, y} · = 0) ⊆
      (univ.filter (h · = 0)).powersetCard 2 ∪ (univ.filter (h · = 1)).powersetCard 2 := by
    intro b hb
    simp only [mem_filter, mem_powersetCard] at hb
    obtain ⟨⟨-, hb⟩, hg⟩ := hb
    obtain ⟨u, w, huw, rfl⟩ := card_eq_two.1 hb
    rw [g, sum_pair huw] at hg
    have := (by decide : ∀ p q : ZMod 2, p + q = 0 → p = 0 ∧ q = 0 ∨ p = 1 ∧ q = 1) (h u) (h w) hg
    simpa [insert_subset_iff, card_pair huw] using this
  have := (card_le_card s).trans (card_union_le _ _)
  have c := A (#(univ.filter (h · = 1))) 2
  simp [e, Nat.factorial] at u this c
  nlinarith [Nat.mul_le_mul u u]

lemma cnt (d : ℕ) : 24 * #(E d) ≤ 5 * (2 ^ d) ^ 4 := by
  have h1 : #(E d) ≤ #(Q d) := card_image_le
  have h2 : #(Q d) ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have h3 := sum_le_card_nsmul (univ.powersetCard 2 : Finset (Finset (W d))) _ _ fun a ha => F (mem_powersetCard.1 ha).2
  rw [← mul_sum] at h3
  have c4 := A (2 ^ d) 4
  have c2 := A (2 ^ d) 2
  simp [card_sigma, Nat.factorial] at h2 h3 c4 c2
  nlinarith [Nat.mul_le_mul_right ((2 ^ d) ^ 2) c2]

lemma key {d} (T : Finset (W d ⊕ W d)) (hT : 4 < #T) : ∃ e ∈ E d, e ⊆ T := by
  have := card_toLeft_add_card_toRight (u := T)
  suffices ∃ p ∈ Q d, p.1 ⊆ T.toLeft ∧ p.2 ⊆ T.toRight by
    obtain ⟨p, hp, h1, h2⟩ := this
    exact ⟨_, mem_image_of_mem _ hp, toLeft_disjSum_toRight (u := T) ▸ disjSum_mono h1 h2⟩
  rcases (by omega : 4 ≤ #T.toLeft ∨ 4 ≤ #T.toRight ∨ 3 ≤ #T.toLeft ∧ 2 ≤ #T.toRight ∨
      2 ≤ #T.toLeft ∧ 3 ≤ #T.toRight) with h | h | ⟨h, h'⟩ | ⟨h, h'⟩
  · obtain ⟨a, ha, h4⟩ := exists_subset_card_eq h
    exact ⟨⟨a, ∅⟩, by simp [Q, h4], ha, empty_subset _⟩
  · obtain ⟨b, hb, h4⟩ := exists_subset_card_eq h
    exact ⟨⟨∅, b⟩, by simp [Q, h4], empty_subset _, hb⟩
  · obtain ⟨b, hb, h2⟩ := exists_subset_card_eq h'
    obtain ⟨a, ha, h2', hs⟩ := P2 _ (fun x => ∑ y ∈ b, x ⬝ᵥ y) h
    exact ⟨⟨a, b⟩, by simp [Q, h2, h2']; rw [g, sum_comm]; exact hs, ha, hb⟩
  · obtain ⟨a, ha, h2⟩ := exists_subset_card_eq h
    obtain ⟨b, hb, h2', hs⟩ := P2 _ (fun y => ∑ x ∈ a, x ⬝ᵥ y) h'
    exact ⟨⟨a, b⟩, by simp [Q, h2, h2']; exact hs, ha, hb⟩

lemma num (t : ℕ) : 80 * (t + 512) ^ 4 < 24 * (3 * (t + 512 - 1) + 1).choose 4 := by
  rw [show 3 * (t + 512 - 1) + 1 = 3 * t + 1530 + 4 by omega, show 24 = Nat.factorial 4 by rfl,
    ← Nat.descFactorial_eq_factorial_mul_choose, Nat.add_descFactorial_eq_ascFactorial]
  simp [Nat.ascFactorial_succ]
  ring_nf
  omega

end E832

open Finset E832 in
theorem OMA.solution : type_of% @Erdos832.erdos_832 := by
  classical
  intro h
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (h 4 (by decide))
  let n := K + 9
  let ι := Fintype.equivFin (W (n + 1) ⊕ W (n + 1))
  let H := (E (n + 1)).map ι.finsetCongr.toEmbedding
  have hu : H.IsUniform 4 := by
    intro e he
    obtain ⟨s, hs, rfl⟩ := mem_map.1 he
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.1 hs
    simp [Q] at hp
    rcases hp with h | h | h <;> simp [card_disjSum, h]
  have hex : ∃ j, H.HypergraphColorable j :=
    ⟨_, id, fun e he => one_lt_card.1 (by rw [hu e he]; decide)⟩
  have hl : 2 ^ n ≤ Nat.find hex := by
    by_contra! hlt
    obtain ⟨c, hc⟩ := Nat.find_spec hex
    obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := fun v => c (ι v)) (n := 4)
      (by simp [pow_succ]; omega)
    obtain ⟨e, he, hs⟩ := key _ hy
    obtain ⟨x, hx, z, hz, hne⟩ := hc (e.map ι.toEmbedding) (mem_map.2 ⟨e, he, rfl⟩)
    obtain ⟨v, hv, rfl⟩ := mem_map.1 hx
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hz
    exact hne ((mem_filter.1 (hs hv)).2.trans (mem_filter.1 (hs hw)).2.symm)
  have h9 : 2 ^ 9 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb := (hK _ ((K.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))).le.trans hl)
    _ H hu ⟨Nat.find_spec hex, fun j => Nat.find_min hex⟩).1
  have := num (2 ^ n - 512)
  rw [show 2 ^ n - 512 + 512 = 2 ^ n by omega] at this
  have h2 := cnt (n + 1)
  have := Nat.choose_le_choose 4 (show 3 * (2 ^ n - 1) + 1 ≤ (4 - 1) * (Nat.find hex - 1) + 1 by omega)
  rw [card_map] at hb
  rw [pow_succ' 2 n, mul_pow] at h2
  linarith
