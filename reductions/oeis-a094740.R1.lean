import OMAStatements.S_oeis_a094740

/-!
# A094740 via signed representation counts and fundamental class numbers

The finite certificate enumerates sorted positive square partitions through
10,000. The signed ternary count of an integer with a unique positive partition
exceeds its zero-coordinate contribution by at most 48. This inequality and the
strict form for nonsquares connect the census to the three inputs below.

H1 packages Gauss's three-square formula and the ring-class conductor lower
bound, with the exact weights at discriminants −3 and −4. H2 packages Jacobi's
binary formula, genus divisibility, and the elementary conductor factor estimates.
H3 is the low-class-number table of Watkins, *Class numbers of imaginary
quadratic fields*, Math. Comp. 73 (2004), 907–938, DOI 10.1090/S0025-5718-03-01517-5.
-/

namespace ResearchScout.PositiveThreeCensus

open Finset

private def cutoff : ℕ := 10000

private def table (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
    (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n)

private theorem mem_table {n a b c : ℕ} :
    (a, b, c) ∈ table n ↔ 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ a^2 + b^2 + c^2 = n := by
  simp only [table, mem_filter, mem_product, mem_Icc]
  constructor
  · omega
  · rintro ⟨ha, hab, hbc, hsum⟩
    have hca := Nat.le_self_pow (by decide : 2 ≠ 0) c
    omega

private def addShifted (offsets : List ℕ) (mask : ℕ) : ℕ :=
  offsets.foldr (fun p acc => (mask <<< p) ||| acc) 0

private theorem testBit_addShifted (offsets : List ℕ) (mask n : ℕ) :
    (addShifted offsets mask).testBit n = true ↔
      ∃ p ∈ offsets, p ≤ n ∧ mask.testBit (n - p) = true := by
  induction offsets with
  | nil => simp [addShifted]
  | cons p ps ih =>
    change ((mask <<< p) ||| addShifted ps mask).testBit n = true ↔ _
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (hp | ⟨q, hq, hle, hbit⟩)
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr hq, hle, hbit⟩
    · rintro ⟨q, rfl | hq, hle, hbit⟩
      · exact Or.inl ⟨hle, hbit⟩
      · exact Or.inr ⟨q, hq, hle, hbit⟩

private theorem one_mask_spec (offsets : List ℕ) (n : ℕ) :
    (addShifted offsets 1).testBit n = true ↔ n ∈ offsets := by
  rw [testBit_addShifted]
  simp only [Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨p, hp, hle, hz⟩
    exact (show p = n by omega) ▸ hp
  · intro h
    exact ⟨n, h, le_rfl, Nat.sub_self n⟩

private def squares : ℕ := addShifted ((List.range 100).map (fun j => (j+1)^2)) 1

private def rowMask (p : ℕ × ℕ) : ℕ :=
  ((squares >>> p.2^2) <<< p.2^2) <<< (p.1^2 + p.2^2)

private theorem rowMask_spec {a b n : ℕ} :
    (rowMask (a,b)).testBit n = true ↔
      ∃ c : ℕ, 1 ≤ c ∧ c ≤ 100 ∧ b ≤ c ∧ a^2 + b^2 + c^2 = n := by
  simp only [rowMask, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Bool.and_eq_true_iff, decide_eq_true_eq, squares, one_mask_spec, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨h₁, h₂, j, hj, he⟩
    have hp : b ^ 2 ≤ (j+1)^2 := by omega
    have hc : b ≤ j+1 := by
      by_contra! hn
      have h' := Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)
      omega
    exact ⟨j+1, by omega, by omega, hc, by omega⟩
  · rintro ⟨c, hc, hcl, hbc, hn⟩
    have hp := Nat.pow_le_pow_left hbc 2
    exact ⟨by omega, by omega, c-1, by omega, by rw [show c-1+1=c by omega]; omega⟩

private def rows : List (ℕ × ℕ) :=
  ((List.range 101) ×ˢ (List.range 101)).filter (fun p => decide (1 ≤ p.1 ∧ p.1 ≤ p.2))

private theorem rows_nodup : rows.Nodup :=
  (List.nodup_range.product List.nodup_range).filter _

private theorem mem_rows {a b : ℕ} : (a,b) ∈ rows ↔ 1 ≤ a ∧ a ≤ b ∧ b ≤ 100 := by
  simp only [rows, List.mem_filter, List.mem_product, List.mem_range, decide_eq_true_eq]
  omega

private def rowTable (n : ℕ) : Finset (ℕ × ℕ) :=
  rows.toFinset.filter (fun p => (rowMask p).testBit n = true)

private theorem small_coord {x n : ℕ} (hn : n ≤ cutoff) (hx : x^2 ≤ n) : x ≤ 100 := by
  by_contra! h
  have hp := Nat.pow_le_pow_left (show 101 ≤ x by omega) 2
  unfold cutoff at hn
  omega

private theorem count_rows {n : ℕ} (hn : n ≤ cutoff) :
    (table n).card = (rowTable n).card := by
  refine Finset.card_bij (fun p _ => (p.1,p.2.1)) ?_ ?_ ?_
  · rintro ⟨a,b,c⟩ hp
    obtain ⟨ha, hab, hbc, hsum⟩ := mem_table.mp hp
    have hc := small_coord hn (x := c) (by omega)
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_rows.mpr ⟨ha, hab, hbc.trans hc⟩),
      rowMask_spec.mpr ⟨c, by omega, hc, hbc, hsum⟩⟩
  · rintro ⟨a,b,c⟩ hp ⟨a',b',c'⟩ hq heq
    have ha : a = a' := congrArg Prod.fst heq
    have hb : b = b' := congrArg Prod.snd heq
    subst a'
    subst b'
    have hc := (mem_table.mp hp).2.2.2
    have hc' := (mem_table.mp hq).2.2.2
    have hsq : c^2 = c'^2 := by omega
    have hc_eq := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hsq
    rw [hc_eq]
  · rintro ⟨a,b⟩ hp
    obtain ⟨hab, hbit⟩ := mem_filter.mp hp
    obtain ⟨ha, hab, -⟩ := mem_rows.mp (List.mem_toFinset.mp hab)
    obtain ⟨c, -, -, hbc, hsum⟩ := rowMask_spec.mp hbit
    exact ⟨(a,b,c), mem_table.mpr ⟨ha, hab, hbc, hsum⟩, rfl⟩

private def tally : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | m :: ms =>
    let acc := tally ms
    (m ||| acc.1, (m &&& acc.1) ||| acc.2)

private theorem tally_step (x y z : Bool) (q : ℕ)
    (hy : y = true ↔ 1 ≤ q) (hz : z = true ↔ 2 ≤ q) :
    ((x || y) = true ↔ 1 ≤ q + (if x then 1 else 0)) ∧
    (((x && y) || z) = true ↔ 2 ≤ q + (if x then 1 else 0)) := by
  cases x <;> cases y <;> cases z <;> simp at hy hz ⊢ <;> omega

private theorem tally_spec (masks : List ℕ) (n : ℕ) :
    ((tally masks).1.testBit n = true ↔ 1 ≤ masks.countP (fun m => m.testBit n)) ∧
    ((tally masks).2.testBit n = true ↔ 2 ≤ masks.countP (fun m => m.testBit n)) := by
  induction masks with
  | nil => simp [tally]
  | cons m ms ih =>
    change ((m ||| (tally ms).1).testBit n = true ↔ 1 ≤ (m::ms).countP (fun e => e.testBit n)) ∧
      (((m &&& (tally ms).1) ||| (tally ms).2).testBit n = true ↔
        2 ≤ (m::ms).countP (fun e => e.testBit n))
    simp only [Nat.testBit_lor, Nat.testBit_land, List.countP_cons]
    exact tally_step _ _ _ _ ih.1 ih.2

private def uniqueMask : ℕ :=
  let result := tally (rows.map rowMask)
  result.1 ^^^ result.2

private theorem exactly_once (x y : Bool) (q : ℕ)
    (hx : x = true ↔ 1 ≤ q) (hy : y = true ↔ 2 ≤ q) :
    (x ^^ y) = true ↔ q = 1 := by
  cases x <;> cases y <;> simp at hx hy ⊢ <;> omega

private theorem uniqueMask_spec {n : ℕ} (hn : n ≤ cutoff) :
    uniqueMask.testBit n = true ↔ (table n).card = 1 := by
  obtain ⟨h1,h2⟩ := tally_spec (rows.map rowMask) n
  simp only [List.countP_map, Function.comp_def] at h1 h2
  have hrow : (rowTable n).card = rows.countP (fun p => (rowMask p).testBit n) :=
    by simpa only [rowTable, Bool.decide_coe] using
      (rows_nodup.card_eq_countP (P := fun p => (rowMask p).testBit n = true))
  rw [count_rows hn, hrow]
  simp only [uniqueMask, Nat.testBit_xor]
  exact exactly_once _ _ _ h1 h2

private def known : List ℕ := [3, 6, 9, 11, 14, 17, 18, 19, 21, 22, 26, 29, 30, 34, 35, 42, 43, 45, 46,
  49, 50, 53, 61, 65, 67, 70, 73, 78, 82, 91, 93, 97, 106, 109, 115, 133, 142, 145, 157, 163, 169,
  190, 193, 202, 205, 235, 253, 265, 277, 298, 397, 403, 427, 442, 445, 505, 793]

private def admissibleMask : ℕ := addShifted ((List.range (cutoff+1)).filter (fun n => decide (¬4 ∣ n))) 1

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem certificate :
    (uniqueMask &&& admissibleMask) % 2^(cutoff+1) = addShifted known 1 := by
  decide +kernel

theorem exact_initial_segment {n : ℕ} (hn : n ≤ cutoff) :
    (¬ 4 ∣ n ∧ (table n).card = 1) ↔ n ∈ known := by
  have h := congrArg (fun bits => bits.testBit n) certificate
  have hlt : n < cutoff+1 := by omega
  simp only [Nat.testBit_mod_two_pow, hlt, decide_true, Bool.true_and, Nat.testBit_land] at h
  rw [← one_mask_spec, ← h, Bool.and_eq_true, uniqueMask_spec hn, admissibleMask,
    one_mask_spec, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨hd, hc⟩ => ⟨hc, hlt, hd⟩, fun ⟨hc, _, hd⟩ => ⟨hd, hc⟩⟩

end ResearchScout.PositiveThreeCensus

namespace ResearchScout.WeightedSquareCount

private def pairs (n : ℕ) : Set (ℤ × ℤ) := {p | (n : ℤ) = p.1 ^ 2 + p.2 ^ 2}

private def triples (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {p | (n : ℤ) = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2}

private theorem coordinate_bounds {n : ℕ} {x : ℤ} (h : x ^ 2 ≤ (n : ℤ)) :
    x ∈ Set.Icc (-(n : ℤ)) (n : ℤ) := by
  have h₁ : x.natAbs ^ 2 ≤ n := by
    exact_mod_cast (show ((x.natAbs : ℤ) ^ 2 ≤ (n : ℤ)) by rwa [Int.natAbs_pow_two])
  have h₂ := (Nat.le_self_pow (by decide : 2 ≠ 0) x.natAbs).trans h₁
  have h₃ : (x.natAbs : ℤ) ≤ n := by exact_mod_cast h₂
  exact ⟨by omega, by omega⟩

private theorem pairs_finite (n : ℕ) : (pairs n).Finite := by
  have box := Set.finite_Icc (-(n : ℤ)) (n : ℤ)
  apply (box.prod box).subset
  rintro ⟨x, y⟩ h
  change (n : ℤ) = x ^ 2 + y ^ 2 at h
  exact ⟨coordinate_bounds (by nlinarith [sq_nonneg y]),
    coordinate_bounds (by nlinarith [sq_nonneg x])⟩

private theorem triples_finite (n : ℕ) : (triples n).Finite := by
  have box := Set.finite_Icc (-(n : ℤ)) (n : ℤ)
  apply (box.prod (box.prod box)).subset
  rintro ⟨x, y, z⟩ h
  change (n : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 at h
  exact ⟨coordinate_bounds (by nlinarith [sq_nonneg y, sq_nonneg z]),
    coordinate_bounds (by nlinarith [sq_nonneg x, sq_nonneg z]),
    coordinate_bounds (by nlinarith [sq_nonneg x, sq_nonneg y])⟩

private def lift₀ (p : ℤ × ℤ) : ℤ × ℤ × ℤ := (0, p.1, p.2)
private def lift₁ (p : ℤ × ℤ) : ℤ × ℤ × ℤ := (p.1, 0, p.2)
private def lift₂ (p : ℤ × ℤ) : ℤ × ℤ × ℤ := (p.1, p.2, 0)

private def excluded (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  lift₀ '' pairs n ∪ lift₁ '' pairs n ∪ lift₂ '' pairs n

private theorem excluded_spec (n : ℕ) (p : ℤ × ℤ × ℤ) :
    p ∈ excluded n ↔ p ∈ triples n ∧ (p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0) := by
  constructor
  · intro hp
    rcases hp with (h | h) | h
    · obtain ⟨q, hq, rfl⟩ := h
      exact ⟨by simpa [pairs, triples, lift₀] using hq, Or.inl rfl⟩
    · obtain ⟨q, hq, rfl⟩ := h
      exact ⟨by simpa [pairs, triples, lift₁] using hq, Or.inr (Or.inl rfl)⟩
    · obtain ⟨q, hq, rfl⟩ := h
      exact ⟨by simpa [pairs, triples, lift₂] using hq, Or.inr (Or.inr rfl)⟩
  · rcases p with ⟨x, y, z⟩
    rintro ⟨hp, h | h | h⟩
    · change x = 0 at h
      subst x
      exact Or.inl (Or.inl ⟨(y, z), by simpa [pairs, triples] using hp, rfl⟩)
    · change y = 0 at h
      subst y
      exact Or.inl (Or.inr ⟨(x, z), by simpa [pairs, triples] using hp, rfl⟩)
    · change z = 0 at h
      subst z
      exact Or.inr ⟨(x, y), by simpa [pairs, triples] using hp, rfl⟩

private theorem excluded_count (n : ℕ) (nonsquare : ∀ x : ℤ, (n : ℤ) ≠ x ^ 2) :
    (excluded n).ncard = 3 * (pairs n).ncard := by
  have hi₀ : Function.Injective lift₀ := fun _ _ h => congrArg Prod.snd h
  have hi₁ : Function.Injective lift₁ := fun _ _ h => congrArg (fun p => (p.1, p.2.2)) h
  have hi₂ : Function.Injective lift₂ := fun _ _ h => congrArg (fun p => (p.1, p.2.1)) h
  have hd₀₁ : Disjoint (lift₀ '' pairs n) (lift₁ '' pairs n) := by
    rw [Set.disjoint_left]
    intro p
    rintro ⟨⟨x, y⟩, hxy, rfl⟩ ⟨⟨u, v⟩, huv, he⟩
    have hx : x = 0 := (congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) he).symm
    exact nonsquare y (by simpa [pairs, hx] using hxy)
  have hd₀₂ : Disjoint (lift₀ '' pairs n) (lift₂ '' pairs n) := by
    rw [Set.disjoint_left]
    intro p
    rintro ⟨⟨x, y⟩, hxy, rfl⟩ ⟨⟨u, v⟩, huv, he⟩
    have hy : y = 0 := (congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) he).symm
    exact nonsquare x (by simpa [pairs, hy] using hxy)
  have hd₁₂ : Disjoint (lift₁ '' pairs n) (lift₂ '' pairs n) := by
    rw [Set.disjoint_left]
    intro p
    rintro ⟨⟨x, y⟩, hxy, rfl⟩ ⟨⟨u, v⟩, huv, he⟩
    have hy : y = 0 := (congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) he).symm
    exact nonsquare x (by simpa [pairs, hy] using hxy)
  have hd : Disjoint (lift₀ '' pairs n ∪ lift₁ '' pairs n) (lift₂ '' pairs n) :=
    disjoint_sup_left.mpr ⟨hd₀₂, hd₁₂⟩
  unfold excluded
  rw [Set.ncard_union_eq hd
    ((pairs_finite n).image lift₀ |>.union ((pairs_finite n).image lift₁))
    ((pairs_finite n).image lift₂),
    Set.ncard_union_eq hd₀₁ ((pairs_finite n).image lift₀) ((pairs_finite n).image lift₁),
    Set.ncard_image_of_injective _ hi₀, Set.ncard_image_of_injective _ hi₁,
    Set.ncard_image_of_injective _ hi₂]
  omega

theorem positive_three_iff_count {n : ℕ} (hn : ∀ x : ℤ, (n : ℤ) ≠ x ^ 2) :
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = x ^ 2 + y ^ 2 + z ^ 2) ↔
      3 * (pairs n).ncard < (triples n).ncard := by
  rw [← excluded_count n hn]
  have hs : excluded n ⊆ triples n := fun p hp => (excluded_spec n p).mp hp |>.1
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, he⟩
    have hS : ((x : ℤ), (y : ℤ), (z : ℤ)) ∈ triples n := by
      change (n : ℤ) = (x : ℤ)^2 + (y : ℤ)^2 + (z : ℤ)^2
      exact_mod_cast he
    have hT : ((x : ℤ), (y : ℤ), (z : ℤ)) ∉ excluded n := by
      rw [excluded_spec]
      simp [hx.ne', hy.ne', hz.ne']
    refine Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hs, ?_⟩) (triples_finite n)
    intro h
    exact hT (h ▸ hS)
  · intro h
    have hdiff : (triples n \ excluded n).Nonempty := by
      by_contra heq
      have hsub : triples n ⊆ excluded n := fun p hp => by
        by_contra hnp
        exact heq ⟨p, hp, hnp⟩
      have he : triples n = excluded n := Set.Subset.antisymm hsub hs
      rw [he] at h
      exact (lt_irrefl _ h)
    obtain ⟨⟨x, y, z⟩, hp, he⟩ := hdiff
    have hcoords : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
      have hnz : ¬ (x = 0 ∨ y = 0 ∨ z = 0) :=
        fun hz => he ((excluded_spec n (x, y, z)).mpr ⟨hp, hz⟩)
      exact ⟨fun hx => hnz (Or.inl hx), fun hy => hnz (Or.inr (Or.inl hy)),
        fun hz => hnz (Or.inr (Or.inr hz))⟩
    have heq : (n : ℤ) = (x.natAbs : ℤ)^2 + (y.natAbs : ℤ)^2 + (z.natAbs : ℤ)^2 := by
      change (n : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 at hp
      simpa only [Int.natAbs_pow_two] using hp
    exact ⟨x.natAbs, y.natAbs, z.natAbs, by simpa using hcoords.1,
      by simpa using hcoords.2.1, by simpa using hcoords.2.2, by exact_mod_cast heq⟩

end ResearchScout.WeightedSquareCount

namespace ResearchScout.WeightedSquareCount

private theorem excluded_upper (n : ℕ) : (excluded n).ncard ≤ 3 * (pairs n).ncard := by
  have hi₀ : Function.Injective lift₀ := fun _ _ h => congrArg Prod.snd h
  have hi₁ : Function.Injective lift₁ := fun _ _ h => congrArg (fun p => (p.1,p.2.2)) h
  have hi₂ : Function.Injective lift₂ := fun _ _ h => congrArg (fun p => (p.1,p.2.1)) h
  have h₁ := Set.ncard_union_le (lift₀ '' pairs n ∪ lift₁ '' pairs n) (lift₂ '' pairs n)
  have h₂ := Set.ncard_union_le (lift₀ '' pairs n) (lift₁ '' pairs n)
  rw [Set.ncard_image_of_injective _ hi₂] at h₁
  rw [Set.ncard_image_of_injective _ hi₀, Set.ncard_image_of_injective _ hi₁] at h₂
  unfold excluded
  omega

private def permute (p : ℕ × ℕ × ℕ) (j : Fin 6) : ℕ × ℕ × ℕ :=
  [(p.1,p.2.1,p.2.2), (p.1,p.2.2,p.2.1), (p.2.1,p.1,p.2.2),
    (p.2.1,p.2.2,p.1), (p.2.2,p.1,p.2.1), (p.2.2,p.2.1,p.1)].get j

private def signed (b : Bool) (n : ℕ) : ℤ := if b then n else -(n : ℤ)

private theorem signed_natAbs (x : ℤ) : ∃ b : Bool, signed b x.natAbs = x := by
  rcases Int.natAbs_eq x with hx | hx
  · exact ⟨true, hx.symm⟩
  · exact ⟨false, hx.symm⟩

private def orbit (p : ℕ × ℕ × ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.univ : Finset (Fin 6 × Bool × Bool × Bool)).image fun j =>
    let t := permute p j.1
    (signed j.2.1 t.1, signed j.2.2.1 t.2.1, signed j.2.2.2 t.2.2)

private theorem orbit_card (p : ℕ × ℕ × ℕ) : (orbit p).card ≤ 48 := by
  unfold orbit
  refine Finset.card_image_le.trans ?_
  simp

private def kept (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {x ∈ triples n | x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0}

private theorem kept_subset_orbit {n : ℕ} {p : ℕ × ℕ × ℕ}
    (hu : ∀ a b c : ℕ, 1 ≤ a → a ≤ b → b ≤ c → a^2+b^2+c^2=n → (a,b,c)=p) :
    kept n ⊆ (orbit p : Set (ℤ × ℤ × ℤ)) := by
  rintro ⟨x,y,z⟩ ⟨he,hx,hy,hz⟩
  let a := x.natAbs
  let b := y.natAbs
  let c := z.natAbs
  have ha : 1 ≤ a := by simpa [a, Nat.one_le_iff_ne_zero] using hx
  have hb : 1 ≤ b := by simpa [b, Nat.one_le_iff_ne_zero] using hy
  have hc : 1 ≤ c := by simpa [c, Nat.one_le_iff_ne_zero] using hz
  have hsum : a^2+b^2+c^2=n := by
    change (n : ℤ) = x^2+y^2+z^2 at he
    exact_mod_cast (show (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 = (n : ℤ) by
      simpa only [a,b,c,Int.natAbs_pow_two] using he.symm)
  have hperm : ∃ j : Fin 6, permute p j = (a,b,c) := by
    by_cases hab : a ≤ b
    · by_cases hbc : b ≤ c
      · refine ⟨0, ?_⟩
        rw [← hu a b c ha hab hbc hsum]
        rfl
      · by_cases hac : a ≤ c
        · refine ⟨1, ?_⟩
          rw [← hu a c b ha hac (by omega) (by omega)]
          rfl
        · refine ⟨3, ?_⟩
          rw [← hu c a b hc (by omega) hab (by omega)]
          rfl
    · by_cases hac : a ≤ c
      · refine ⟨2, ?_⟩
        rw [← hu b a c hb (by omega) hac (by omega)]
        rfl
      · by_cases hbc : b ≤ c
        · refine ⟨4, ?_⟩
          rw [← hu b c a hb hbc (by omega) (by omega)]
          rfl
        · refine ⟨5, ?_⟩
          rw [← hu c b a hc (by omega) (by omega) (by omega)]
          rfl
  obtain ⟨j, hj⟩ := hperm
  obtain ⟨s, hs⟩ := signed_natAbs x
  obtain ⟨t, ht⟩ := signed_natAbs y
  obtain ⟨u, hu⟩ := signed_natAbs z
  change (x,y,z) ∈ orbit p
  refine Finset.mem_image.mpr ⟨(j,s,t,u), Finset.mem_univ _, ?_⟩
  change (signed s (permute p j).1, signed t (permute p j).2.1,
    signed u (permute p j).2.2) = (x,y,z)
  rw [hj]
  exact Prod.ext hs (Prod.ext ht hu)

theorem signed_count_of_unique_positive {n : ℕ}
    (h : ∃ p : ℕ × ℕ × ℕ, ∀ a b c : ℕ, 1 ≤ a → a ≤ b → b ≤ c → a^2+b^2+c^2=n → (a,b,c)=p) :
    (triples n).ncard ≤ 3 * (pairs n).ncard + 48 := by
  obtain ⟨p,hp⟩ := h
  have hs : triples n ⊆ excluded n ∪ kept n := by
    intro q hq
    by_cases hzero : q.1 = 0 ∨ q.2.1 = 0 ∨ q.2.2 = 0
    · exact Or.inl ((excluded_spec n q).mpr ⟨hq,hzero⟩)
    · exact Or.inr ⟨hq, fun hx => hzero (Or.inl hx), fun hy => hzero (Or.inr (Or.inl hy)),
        fun hz => hzero (Or.inr (Or.inr hz))⟩
  have hf : (excluded n ∪ kept n).Finite :=
    (triples_finite n).subset (Set.union_subset (fun q hq => ((excluded_spec n q).mp hq).1) fun _ hq => hq.1)
  have hkept : (kept n).ncard ≤ 48 := by
    refine (Set.ncard_le_ncard (kept_subset_orbit hp) (Finset.finite_toSet _)).trans ?_
    simpa only [Set.ncard_coe_finset] using orbit_card p
  exact (Set.ncard_le_ncard hs hf).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add (excluded_upper n) hkept))

end ResearchScout.WeightedSquareCount

namespace OMA.R_oeis_a094740_R1

open ResearchScout.PositiveThreeCensus ResearchScout.WeightedSquareCount

private def discAbs (m : ℕ) : ℕ := if m % 4 = 3 then m else 4*m

private def unitsHalf (m : ℕ) : ℕ := if m = 1 then 2 else if m = 3 then 3 else 1

private def gaussFactor (m : ℕ) : ℕ := if m % 8 = 7 then 0 else if m % 8 = 3 then 24 else 12

/-- Primitive reduced positive binary forms of fundamental discriminant `-discAbs m`. -/
private noncomputable def classNumber (m : ℕ) : ℕ :=
  {q : ℤ × ℤ × ℤ | 0 < q.1 ∧ |q.2.1| ≤ q.1 ∧ q.1 ≤ q.2.2 ∧
    ((|q.2.1| = q.1 ∨ q.1 = q.2.2) → 0 ≤ q.2.1) ∧
    q.2.1^2 - 4*q.1*q.2.2 = -(discAbs m : ℤ) ∧
    Int.gcd q.1 (Int.gcd q.2.1 q.2.2 : ℤ) = 1}.ncard

/-- Gauss's three-square formula with the ring-class lower bound and exact maximal-order case. -/
def H1 : Prop := ∀ m f : ℕ, 0 < m → Squarefree m → Odd f →
  let n := f^2*m
  let h := classNumber m
  let r := (triples n).ncard
  0 < h ∧ ((m = 1 ∨ m = 3) → h = 1) ∧
    gaussFactor m * h * f ≤ unitsHalf m * r ∧
    (f = 1 → unitsHalf m * r = gaussFactor m * h) ∧
    (gaussFactor m = 0 → r = 0)

/-- Jacobi's two-square formula and the genus divisor, with bounds on its conductor factors. -/
def H2 : Prop := ∀ m f : ℕ, 0 < m → Squarefree m → Odd f →
  let r := (pairs (f^2*m)).ncard
  (m = 3 → r = 0) ∧
    (m = 1 → ∃ b : ℕ, r = 4*b ∧ (5 < f → 5*b ≤ 2*f)) ∧
    (m ≠ 1 → m ≠ 3 →
      r = 0 ∨ ∃ j b : ℕ, (m % 4 = 1 ∨ m % 4 = 2) ∧ 2^j ∣ classNumber m ∧
        r = 4*2^j*b ∧ (f = 1 → b = 1) ∧ (1 < f → 5*b ≤ 3*f))

/-- Watkins's bounds on absolute fundamental discriminants of small class number. -/
def H3 : Prop := ∀ m : ℕ, 0 < m → Squarefree m → 0 < classNumber m →
  (classNumber m ≤ 8 → discAbs m ≤ 6307) ∧
  (classNumber m ≤ 2 → discAbs m ≤ 427)

theorem nontrivial_squarefree_nonsquare {m : ℕ} (hm : 1 < m) (hs : Squarefree m)
    (z : ℤ) : (m : ℤ) ≠ z^2 := by
  intro he
  have hd : z*z ∣ (m : ℤ) := ⟨1, by simpa [pow_two] using he⟩
  rcases Int.isUnit_iff.mp ((Int.squarefree_natCast.mpr hs) z hd) with hz | hz <;>
    norm_num [hz] at he <;> omega

private theorem odd_conductor {n m f : ℕ} (hn : ¬4 ∣ n) (hf : f^2*m=n) : Odd f := by
  rw [Nat.odd_iff]
  by_contra! h
  have hd : 2 ∣ f := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨a,rfl⟩ := hd
  apply hn
  refine ⟨a^2*m, ?_⟩
  rw [← hf]
  ring

private theorem gaussian_bound {f h b j r₂ r₃ : ℕ} (hf : Odd f) (hh : 0 < h)
    (hg : 2^j ∣ h) (hr₂ : r₂ = 4*2^j*b) (hne : (f = 1 → b = 1))
    (hf_large : 1 < f → 5*b ≤ 3*f)
    (hgauss : 12*h*f ≤ r₃) (hgauss_one : f = 1 → r₃ = 12*h)
    (hstrict : f = 1 → 3*r₂ < r₃) (hcounts : r₃ ≤ 3*r₂+48) :
    h ≤ 8 ∧ ((f = 1) ∨ (f ≤ 9 ∧ h ≤ 2)) := by
  set g := (2 : ℕ)^j with hgd
  have hgp : 0 < g := by positivity
  have hgl : g ≤ h := Nat.le_of_dvd hh hg
  by_cases he : f = 1
  · have hb := hne he
    have hst := hstrict he
    have hex := hgauss_one he
    rw [hr₂, hb, mul_one, hex] at hst hcounts
    have hlg : g < h := by omega
    obtain ⟨d,hd⟩ := hg
    have hd₂ : 2 ≤ d := by
      by_contra! h
      have hors : d = 0 ∨ d = 1 := by omega
      rcases hors with rfl | rfl <;> simp at hd <;> omega
    have hgg := Nat.mul_le_mul_left g hd₂
    rw [← hd] at hgg
    exact ⟨by omega, Or.inl he⟩
  · obtain ⟨r,hr⟩ := hf
    have hf₃ : 3 ≤ f := by omega
    have hf_pos : 0 < f := by omega
    have hb := hf_large (by omega)
    have hbf : b + 2 ≤ f := by omega
    have hu : h*f ≤ g*b + 4 := by
      rw [hr₂] at hcounts
      nlinarith only [hgauss, hcounts]
    have hprod := (Nat.mul_le_mul_right f hgl).trans hu
    have hmul := Nat.mul_le_mul_left g hbf
    rw [Nat.mul_add] at hmul
    have hg₂ : g ≤ 2 := by omega
    have hfb : f ≤ b+4 := by
      by_contra! hb'
      have hmul' := Nat.mul_le_mul_left g (show b+5≤f by omega)
      rw [Nat.mul_add] at hmul'
      omega
    have hf₉ : f ≤ 9 := by omega
    have hgb := Nat.mul_le_mul_right b hg₂
    have hh₂ : h ≤ 2 := by
      have hmul₂ : h*f ≤ 2*f := by omega
      exact Nat.le_of_mul_le_mul_right hmul₂ hf_pos
    exact ⟨by omega, Or.inr ⟨hf₉,hh₂⟩⟩

private theorem bounded_of_unique (hG : H1) (hJ : H2) (hW : H3) {n : ℕ}
    (h₄ : ¬4 ∣ n) (hcard : (table n).card = 1) : n ≤ cutoff := by
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp hcard
  have htmem : t ∈ table n := by rw [ht]; simp
  rcases t with ⟨a,b,c⟩
  obtain ⟨ha,hab,hbc,hsum⟩ := mem_table.mp htmem
  have hn : 0 < n := by
    have hap := Nat.le_self_pow (by decide : 2 ≠ 0) a
    omega
  have hpos3 : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = x^2+y^2+z^2 :=
    ⟨a,b,c,by omega,by omega,by omega,hsum.symm⟩
  have hn3 : 0 < (triples n).ncard := by
    apply (Set.ncard_pos (triples_finite n)).mpr
    refine ⟨((a : ℤ),(b : ℤ),(c : ℤ)), ?_⟩
    change (n : ℤ) = (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2
    exact_mod_cast hsum.symm
  have hcounts : (triples n).ncard ≤ 3*(pairs n).ncard + 48 := by
    apply signed_count_of_unique_positive
    refine ⟨(a,b,c), fun x y z hx hxy hyz hs => ?_⟩
    have hmem : (x,y,z) ∈ table n := mem_table.mpr ⟨hx,hxy,hyz,hs⟩
    rwa [ht, Finset.mem_singleton] at hmem
  obtain ⟨m,f,hm,hf,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hodd := odd_conductor h₄ he
  obtain ⟨hh,hclass,hGauss,hGaussOne,hzero⟩ := hG m f hm hs hodd
  obtain ⟨h3zero,h1two,hother⟩ := hJ m f hm hs hodd
  have hwat := hW m hm hs hh
  rw [he] at hGauss hGaussOne hzero h3zero h1two hother
  unfold cutoff
  have hdisc : m ≤ discAbs m := by unfold discAbs; split <;> omega
  by_cases h1 : m = 1
  · subst m
    have hcls := hclass (Or.inl rfl)
    norm_num [unitsHalf, gaussFactor, hcls] at hGauss
    obtain ⟨B,h₂,hB⟩ := h1two rfl
    have hf₄₀ : f ≤ 40 := by
      by_cases h5 : 5 < f
      · have hb := hB h5
        omega
      · omega
    rw [mul_one] at he
    rw [← he]
    nlinarith [Nat.pow_le_pow_left hf₄₀ 2]
  · by_cases h3 : m = 3
    · subst m
      have hcls := hclass (Or.inr rfl)
      norm_num [unitsHalf, gaussFactor, hcls] at hGauss
      have h₂ := h3zero rfl
      have hf₆ : f ≤ 6 := by omega
      rw [← he]
      nlinarith [Nat.pow_le_pow_left hf₆ 2]
    · have hz : gaussFactor m ≠ 0 := fun hz => hn3.ne' (hzero hz)
      have hc : 12 ≤ gaussFactor m := by
        by_cases h7 : m%8=7
        · exact (hz (by simp [gaussFactor,h7])).elim
        · by_cases h3 : m%8=3 <;> simp [gaussFactor,h7,h3]
      rw [unitsHalf, if_neg h1, if_neg h3, one_mul] at hGauss
      have hc₁ := Nat.mul_le_mul_right f (Nat.mul_le_mul_right (classNumber m) hc)
      rcases hother h1 h3 with hb0 | ⟨j,B,hm4,hgen,hb,hB,hBlarge⟩
      · have hlim : classNumber m * f ≤ 4 := by
          nlinarith only [hc₁, hGauss, hcounts, hb0]
        by_cases hf1 : f = 1
        · have hh₈ : classNumber m ≤ 8 := by simpa [hf1] using (show classNumber m*f ≤ 8 by omega)
          have hm₆ := hdisc.trans (hwat.1 hh₈)
          simpa [hf1, ← he] using (show m ≤ 10000 by omega)
        · obtain ⟨k,hk⟩ := hodd
          have hf₃ : 3 ≤ f := by omega
          have hf_le : f ≤ 3 := by
            have h₁ := Nat.mul_le_mul_right f (show 1 ≤ classNumber m by omega)
            omega
          have hh₂ : classNumber m ≤ 2 := by
            have h₁ := Nat.mul_le_mul_left (classNumber m) hf₃
            omega
          have hm₄ := hdisc.trans (hwat.2 hh₂)
          rw [← he]
          have hprod := Nat.mul_le_mul (Nat.pow_le_pow_left hf_le 2) hm₄
          omega
      · have hc12 : gaussFactor m = 12 := by
          have h7 : m%8 ≠ 7 := by omega
          have h3' : m%8 ≠ 3 := by omega
          simp [gaussFactor,h7,h3']
        rw [hc12] at hGauss
        have hStrict (hF : f = 1) : 3*(pairs n).ncard < (triples n).ncard := by
          have hnm : n = m := by simpa [hF] using he.symm
          have hnonsq : ∀ z : ℤ, (n : ℤ) ≠ z^2 := by
            rw [hnm]
            exact nontrivial_squarefree_nonsquare (by omega) hs
          exact (positive_three_iff_count hnonsq).mp hpos3
        have hG1 (hF : f=1) : (triples n).ncard = 12*classNumber m := by
          simpa [unitsHalf,h1,h3,hc12] using hGaussOne hF
        obtain ⟨hh₈,hcases⟩ := gaussian_bound hodd hh hgen hb hB
          hBlarge hGauss hG1 hStrict hcounts
        rcases hcases with hf1 | ⟨hf₉,hh₂⟩
        · have hm₆ := hdisc.trans (hwat.1 hh₈)
          simpa [hf1, ← he] using (show m ≤ 10000 by omega)
        · have hm₄ := hwat.2 hh₂
          have hm_mod : m%4 ≠ 3 := by omega
          rw [discAbs, if_neg hm_mod] at hm₄
          have hml : m ≤ 106 := by omega
          rw [← he]
          have hprod := Nat.mul_le_mul (Nat.pow_le_pow_left hf₉ 2) hml
          omega

private theorem known_bounded : ∀ n ∈ known, n ≤ cutoff := by decide +kernel

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a094740.main := by
  intro hG hJ hW
  ext n
  change (¬4 ∣ n ∧ (table n).card = 1) ↔ n ∈ ({3, 6, 9, 11, 14, 17, 18, 19, 21, 22, 26,
    29, 30, 34, 35, 42, 43, 45, 46, 49, 50, 53, 61, 65, 67, 70, 73, 78, 82, 91, 93, 97, 106,
    109, 115, 133, 142, 145, 157, 163, 169, 190, 193, 202, 205, 235, 253, 265, 277, 298, 397,
    403, 427, 442, 445, 505, 793} : Set ℕ)
  have hknown : n ∈ known ↔ n ∈ ({3, 6, 9, 11, 14, 17, 18, 19, 21, 22, 26,
    29, 30, 34, 35, 42, 43, 45, 46, 49, 50, 53, 61, 65, 67, 70, 73, 78, 82, 91, 93, 97, 106,
    109, 115, 133, 142, 145, 157, 163, 169, 190, 193, 202, 205, 235, 253, 265, 277, 298, 397,
    403, 427, 442, 445, 505, 793} : Set ℕ) := by simp [known]
  rw [← hknown]
  constructor
  · intro h
    exact (exact_initial_segment (bounded_of_unique hG hJ hW h.1 h.2)).mp h
  · intro h
    exact (exact_initial_segment (known_bounded n h)).mpr h

end OMA.R_oeis_a094740_R1
