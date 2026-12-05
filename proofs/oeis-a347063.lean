import OMAStatements.S_oeis_a347063

/-!
The doubling conjecture fails at `111580912 = 2^4 * 23^2 * 13183`.
For the doubled integer, split the divisors into those of `32 * 23^2` and a copy
scaled by `13183`. The sum constraint determines the two small subset sums up
to complementation. A finite calculation on six powers of two per column rules
out the required combined cardinality.
-/

namespace HermesDoubleZumkeller

open Finset OMA.S_oeis_a347063
open scoped Pointwise

private def stretch (k : ℕ) (hk : 0 < k) : ℕ ↪ ℕ :=
  ⟨fun i => k * i, fun _ _ h => Nat.eq_of_mul_eq_mul_left hk h⟩

private theorem split_scaled {s u v : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (hd : Disjoint u (v.map (stretch k hk))) (hs : s ⊆ u ∪ v.map (stretch k hk)) :
    ∃ a ⊆ u, ∃ b ⊆ v, a.card + b.card = s.card ∧ a.sum id + k * b.sum id = s.sum id := by
  let a := s ∩ u
  let b := v.filter fun i => k * i ∈ s
  have hb : b.map (stretch k hk) = s ∩ v.map (stretch k hk) := by
    ext t
    simp only [mem_map, b, mem_filter, mem_inter, stretch]
    constructor
    · rintro ⟨x, ⟨hx, hsx⟩, rfl⟩
      exact ⟨hsx, x, hx, rfl⟩
    · rintro ⟨ht, x, hx, rfl⟩
      exact ⟨x, ⟨hx, ht⟩, rfl⟩
  have hjoin : a ∪ b.map (stretch k hk) = s := by
    rw [hb]
    ext t
    simp only [a, mem_union, mem_inter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro ht
      rcases mem_union.mp (hs ht) with ht' | ht'
      · exact Or.inl ⟨ht, ht'⟩
      · exact Or.inr ⟨ht, ht'⟩
  have ha : a ⊆ u := inter_subset_right
  have hd' : Disjoint a (b.map (stretch k hk)) := hd.mono ha (by rw [hb]; exact inter_subset_right)
  refine ⟨a, ha, b, filter_subset _ _, ?_, ?_⟩
  · rw [← hjoin, card_union_of_disjoint hd', card_map]
  · rw [← hjoin, sum_union hd', sum_map]
    change a.sum id + k * b.sum id = a.sum id + ∑ i ∈ b, k * i
    rw [Finset.mul_sum]
    rfl

private def dyads : Finset ℕ := {1, 2, 4, 8, 16, 32}
private def firstTwo : Finset ℕ := dyads ∪ dyads.map (stretch 23 (by decide))
private def block : Finset ℕ := firstTwo ∪ dyads.map (stretch 529 (by decide))
private def full : Finset ℕ := block ∪ block.map (stretch 13183 (by decide))

private theorem factor_divisors (k : ℕ) :
    (2 ^ k * 23 ^ 2 * 13183).divisors =
      ((Finset.range (k + 1)).map ⟨(2 ^ ·), Nat.pow_right_injective (by decide)⟩ *
        ({529, 23, 1} : Finset ℕ)) * ({1, 13183} : Finset ℕ) := by
  have hp : Nat.Prime 23 := by norm_num
  have hq : Nat.Prime 13183 := by norm_num
  rw [Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_prime_pow Nat.prime_two,
    hp.divisors_sq, hq.divisors]
  rfl

private theorem full_divisors : (223161824 : ℕ).divisors = full := by
  rw [show (223161824 : ℕ) = 2 ^ 5 * 23 ^ 2 * 13183 by decide, factor_divisors]
  decide

private def bits (x : ℕ) : ℕ :=
  x % 2 + x / 2 % 2 + x / 4 % 2 + x / 8 % 2 + x / 16 % 2 + x / 32 % 2

private theorem dyad_data (s : Finset ℕ) (hs : s ⊆ dyads) :
    s.sum id ≤ 63 ∧ s.card = bits (s.sum id) := by
  have h : ∀ t ∈ dyads.powerset, t.sum id ≤ 63 ∧ t.card = bits (t.sum id) := by decide
  exact h s (mem_powerset.mpr hs)

private def checkedCounts (target : ℕ) (last counts : Finset ℕ) : Prop :=
  ∀ z ∈ last, ∀ y : Fin 64, 23 * y.val + 529 * z ≤ target →
    target - (23 * y.val + 529 * z) ≤ 63 →
    bits (target - (23 * y.val + 529 * z)) + bits y.val + bits z ∈ counts

private def counts17419 : Finset ℕ := {5, 8, 9, 12, 14}
private def counts24011 : Finset ℕ := {8, 11, 12}

private theorem check17419 : checkedCounts 17419 {31, 32} counts17419 := by
  unfold checkedCounts
  decide

private theorem check24011 : checkedCounts 24011 {43, 44, 45} counts24011 := by
  unfold checkedCounts
  decide

private theorem block_card {T : ℕ} {Z K : Finset ℕ} (table : checkedCounts T Z K)
    (restrict : ∀ x y z : ℕ, x ≤ 63 → y ≤ 63 → z ≤ 63 → x + 23 * y + 529 * z = T → z ∈ Z)
    {s : Finset ℕ} (hs : s ⊆ block) (ht : s.sum id = T) : s.card ∈ K := by
  obtain ⟨ab, hab, c, hc, hcard, hsum⟩ := split_scaled (k := 529) (by decide)
    (u := firstTwo) (v := dyads) (by decide) hs
  obtain ⟨a, ha, b, hb, hcard', hsum'⟩ := split_scaled (k := 23) (by decide)
    (u := dyads) (v := dyads) (by decide) hab
  obtain ⟨hasa, hac⟩ := dyad_data a ha
  obtain ⟨hasb, hbc⟩ := dyad_data b hb
  obtain ⟨hasc, hcc⟩ := dyad_data c hc
  have hz := restrict _ _ _ hasa hasb hasc (by omega)
  have hy : 23 * b.sum id + 529 * c.sum id ≤ T := by omega
  have hx : a.sum id = T - (23 * b.sum id + 529 * c.sum id) := by omega
  have hx' : T - (23 * b.sum id + 529 * c.sum id) ≤ 63 := hx ▸ hasa
  rw [← hcard, ← hcard', hac, hbc, hcc, hx]
  exact table (c.sum id) hz ⟨b.sum id, by omega⟩ hy hx'

private theorem no_oriented_half {a b : Finset ℕ} (ha : a ⊆ block) (hb : b ⊆ block)
    (haSum : a.sum id = 24011) (hbSum : b.sum id = 17419) (hc : a.card + b.card = 18) : False := by
  have hca := block_card check24011 (by
    intro x y z hx hy hz h
    simp only [mem_insert, mem_singleton]
    omega) ha haSum
  have hcb := block_card check17419 (by
    intro x y z hx hy hz h
    simp only [mem_insert, mem_singleton]
    omega) hb hbSum
  have h : ∀ x ∈ counts24011, ∀ y ∈ counts17419, x + y ≠ 18 := by decide
  exact h _ hca _ hcb hc

private theorem excluded_half {s : Finset ℕ} (hs : s ⊆ full)
    (hc : s.card = 18) (ht : s.sum id = 229658688) : False := by
  obtain ⟨a, ha, b, hb, hcard, hsum⟩ := split_scaled (k := 13183) (by decide)
    (u := block) (v := block) (by decide) hs
  have hu : block.sum id = 34839 := by decide
  have hsize : block.card = 18 := by decide
  have haU : (block \ a).sum id + a.sum id = 34839 := (Finset.sum_sdiff ha).trans hu
  have hbU : (block \ b).sum id + b.sum id = 34839 := (Finset.sum_sdiff hb).trans hu
  have haC : (block \ a).card + a.card = 18 := (Finset.card_sdiff_add_card_eq_card ha).trans hsize
  have hbC : (block \ b).card + b.card = 18 := (Finset.card_sdiff_add_card_eq_card hb).trans hsize
  have ht' : (a.sum id = 24011 ∧ b.sum id = 17419) ∨
      (a.sum id = 10828 ∧ b.sum id = 17420) := by omega
  rcases ht' with h | h
  · exact no_oriented_half ha hb h.1 h.2 (by omega)
  · exact no_oriented_half (a := block \ a) (b := block \ b)
      sdiff_subset sdiff_subset (by omega) (by omega) (by omega)

private def witness : Finset ℕ :=
  {2, 4, 23, 46, 92, 184, 2116, 4232, 8464, 13183, 26366, 52732, 105464, 1212836, 111580912}

private theorem is_double_zumkeller : IsDoubleZumkeller 111580912 := by
  refine ⟨by decide, witness, ?_⟩
  rw [show (111580912 : ℕ) = 2 ^ 4 * 23 ^ 2 * 13183 by decide, factor_divisors, mem_powerset]
  decide

private theorem not_double_zumkeller : ¬ IsDoubleZumkeller 223161824 := by
  rintro ⟨_, s, hs, hc, ht⟩
  rw [full_divisors] at hs hc ht
  have hsub := mem_powerset.mp hs
  have hcard := card_sdiff_add_card_eq_card hsub
  have hsum : (full \ s).sum id + s.sum id = 459317376 :=
    (Finset.sum_sdiff hsub).trans (by decide)
  rw [show full.card = 36 by decide] at hcard
  exact excluded_half hsub (by omega) (by omega)

theorem counterexample : ¬ (∀ n : ℕ, IsDoubleZumkeller n → IsDoubleZumkeller (2 * n)) := by
  intro h
  have h' := h 111580912 is_double_zumkeller
  rw [show (2 * 111580912 : ℕ) = 223161824 by decide] at h'
  exact not_double_zumkeller h'

end HermesDoubleZumkeller

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a347063.main) := by
  exact HermesDoubleZumkeller.counterexample
