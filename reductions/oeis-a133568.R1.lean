import OMAStatements.S_oeis_a133568
import Mathlib

namespace A133568
open OMA.S_oeis_a133568 Finset Function

private def operate (i : Fin 4) (q : ℚ × ℚ) : ℚ :=
  match i.val with
  | 0 => q.1 + q.2
  | 1 => q.1 - q.2
  | 2 => q.1 * q.2
  | _ => q.1 / q.2

private def operations (s : Finset ℚ) : Finset ℚ :=
  ((univ : Finset (Fin 4)) ×ˢ (s ×ˢ s)).image fun p => operate p.1 p.2

private def outputs {n : ℕ} (row : Fin n → ℕ) : ℕ → Finset ℚ
  | 0 => univ.image fun i => (row i : ℚ)
  | k + 1 => outputs row k ∪ operations (outputs row k)

private theorem outputs_mono {n : ℕ} (row : Fin n → ℕ) :
    Monotone (outputs row) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

private theorem outputs_combine {n : ℕ} {row : Fin n → ℕ}
    {s t : Finset (Fin n)} {x y : ℚ} (hd : Disjoint s t)
    (hx : 0 < s.card ∧ x ∈ outputs row s.card)
    (hy : 0 < t.card ∧ y ∈ outputs row t.card) (i : Fin 4) :
    0 < (s ∪ t).card ∧ operate i (x,y) ∈ outputs row (s ∪ t).card := by
  rw [card_union_of_disjoint hd]
  have hsp := hx.1
  have htp := hy.1
  refine ⟨by omega, ?_⟩
  let k := s.card + t.card - 1
  rw [show s.card + t.card = k + 1 by dsimp [k]; omega]
  apply mem_union_right
  refine mem_image.2 ⟨(i,(x,y)), mem_product.2 ⟨mem_univ _, mem_product.2 ⟨?_, ?_⟩⟩, rfl⟩
  · exact outputs_mono row (by dsimp [k]; omega) hx.2
  · exact outputs_mono row (by dsimp [k]; omega) hy.2

private theorem mem_outputs {n : ℕ} {row : Fin n → ℕ} {s : Finset (Fin n)} {q : ℚ}
    (h : Evaluates row s q) : 0 < s.card ∧ q ∈ outputs row s.card := by
  induction h with
  | input i =>
    refine ⟨by simp, outputs_mono row (show 0 ≤ ({i} : Finset (Fin n)).card by omega) ?_⟩
    exact mem_image.2 ⟨i, mem_univ _, rfl⟩
  | add hd _ _ ia ib => exact outputs_combine hd ia ib 0
  | sub hd _ _ ia ib => exact outputs_combine hd ia ib 1
  | mul hd _ _ ia ib => exact outputs_combine hd ia ib 2
  | div hd _ _ _ ia ib => exact outputs_combine hd ia ib 3

private def countBound (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => countBound n k + 4 * (countBound n k) ^ 2

private theorem card_outputs {n : ℕ} (row : Fin n → ℕ) (k : ℕ) :
    (outputs row k).card ≤ countBound n k := by
  induction k with
  | zero =>
    simpa [outputs, countBound] using
      (card_image_le (s := univ) (f := fun i => (row i : ℚ)))
  | succ k ih =>
    let A := outputs row k
    have bound_op : (operations A).card ≤ 4 * A.card ^ 2 := by
      exact card_image_le.trans (by simp [card_product, pow_two])
    change (A ∪ operations A).card ≤ countBound n k + 4 * (countBound n k) ^ 2
    have i : A.card ≤ countBound n k := ih
    have e := card_union_le A (operations A)
    have hh : A.card ^ 2 ≤ (countBound n k) ^ 2 := Nat.pow_le_pow_left i 2
    omega

private theorem count_le_bound {n : ℕ} (row : Fin n → ℕ) :
    resultCount row ≤ countBound n n := by
  refine le_trans ?_ (card_outputs row n)
  change Set.ncard {q : ℚ | ∃ s, Evaluates row s q} ≤ (outputs row n).card
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun q hq => ?_) (outputs row n).finite_toSet
  obtain ⟨s, hs⟩ := hq
  have hb : s.card ≤ n := by simpa using (card_le_univ s)
  exact outputs_mono row hb (mem_outputs hs).2

/-- The positive maximizing row exists independently of the nesting conjecture. -/
theorem row_exists (n : ℕ) : ∃ row : Fin n → ℕ, IsRow row := by
  classical
  let scores : Set ℕ := {c | ∃ row : Fin n → ℕ, (∀ i, 0 < row i) ∧ c = resultCount row}
  have nonempty : scores.Nonempty := ⟨_, fun _ => 1, fun _ => Nat.one_pos, rfl⟩
  have bounded : BddAbove scores := ⟨countBound n n, fun _ ⟨row, _, he⟩ => he ▸ count_le_bound row⟩
  obtain ⟨m, hm⟩ := bounded.exists_isGreatest_of_nonempty nonempty
  let candidates : Set (Lex (Fin n → ℕ)) := {row | (∀ i, 0 < row i) ∧ resultCount row = m}
  obtain ⟨w, hw0, hwm⟩ := hm.1
  obtain ⟨r, hr, hmin⟩ := (wellFounded_lt (α := Lex (Fin n → ℕ))).has_min candidates
    ⟨w, hw0, hwm.symm⟩
  refine ⟨r, hr.1, fun other ho => ⟨?_, ?_⟩⟩
  · exact hr.2 ▸ hm.2 ⟨other, ho, rfl⟩
  · intro he
    have hrle : r ≤ (toLex other : Lex (Fin n → ℕ)) :=
      le_of_not_gt (hmin _ ⟨ho, he.trans hr.2⟩)
    rcases lt_or_eq_of_le hrle with hlt | heq
    · obtain ⟨i, hi, hlt⟩ := hlt
      exact Or.inr ⟨i, hlt, hi⟩
    · exact Or.inl heq

end A133568

namespace A133568
open OMA.S_oeis_a133568 Finset Function

private theorem evaluates_relabel {n : ℕ} {row : Fin n → ℕ} (e : Equiv.Perm (Fin n))
    {s : Finset (Fin n)} {q : ℚ} (h : Evaluates (row ∘ e) s q) :
    Evaluates row (s.map e.toEmbedding) q := by
  induction h with
  | input i => simpa using Evaluates.input (values := row) (e i)
  | add hd _ _ ih₁ ih₂ =>
    rw [map_union]
    exact Evaluates.add ((disjoint_map _).2 hd) ih₁ ih₂
  | sub hd _ _ ih₁ ih₂ =>
    rw [map_union]
    exact Evaluates.sub ((disjoint_map _).2 hd) ih₁ ih₂
  | mul hd _ _ ih₁ ih₂ =>
    rw [map_union]
    exact Evaluates.mul ((disjoint_map _).2 hd) ih₁ ih₂
  | div hd nz _ _ ih₁ ih₂ =>
    rw [map_union]
    exact Evaluates.div ((disjoint_map _).2 hd) nz ih₁ ih₂

theorem result_permute {n : ℕ} (row : Fin n → ℕ) (e : Equiv.Perm (Fin n)) :
    resultCount (row ∘ e) = resultCount row := by
  unfold resultCount
  congr 1
  ext q
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨_, evaluates_relabel e hs⟩
  · rintro ⟨s, hs⟩
    have h : row ∘ e ∘ e.symm = row := by ext i; simp
    rw [← h] at hs
    exact ⟨_, evaluates_relabel (row := row ∘ e) e.symm hs⟩

private theorem lex_iff {n : ℕ} (a b : Fin n → ℕ) :
    LexLe a b ↔ toLex a ≤ (toLex b : Lex (Fin n → ℕ)) := by
  constructor
  · rintro (h | ⟨i, hab, hi⟩)
    · subst b; exact le_rfl
    · exact le_of_lt ⟨i, hi, hab⟩
  · intro h
    rcases lt_or_eq_of_le h with h | h
    · obtain ⟨i, hi, hab⟩ := h
      exact Or.inr ⟨i, hab, hi⟩
    · exact Or.inl h

/-- Every lexicographically first positive maximizing row is sorted. -/
theorem row_sorted {n : ℕ} {row : Fin n → ℕ} (hr : IsRow row) : Monotone row := by
  classical
  intro i j hij
  by_contra! h
  have hii : i < j := lt_of_le_of_ne hij (by rintro rfl; exact (lt_irrefl _ h))
  let e := Equiv.swap i j
  have hl : toLex (row ∘ e) < (toLex row : Lex (Fin n → ℕ)) := by
    refine ⟨i, ?_, ?_⟩
    · intro k hk
      change row (e k) = row k
      rw [Equiv.swap_apply_of_ne_of_ne hk.ne (hk.trans hii).ne]
    · simpa [e] using h
  have hl' : toLex row ≤ (toLex (row ∘ e) : Lex (Fin n → ℕ)) :=
    (lex_iff _ _).1 ((hr.2 (row ∘ e) (fun k => hr.1 (e k))).2 (result_permute row e))
  exact hl.not_ge hl'

theorem row_unique {n : ℕ} {row s : Fin n → ℕ} (hr : IsRow row) (hs : IsRow s) : row = s := by
  have hcount := le_antisymm (hs.2 row hr.1).1 (hr.2 s hs.1).1
  have h : toLex row = (toLex s : Lex (Fin n → ℕ)) :=
    le_antisymm ((lex_iff _ _).1 ((hr.2 s hs.1).2 hcount.symm))
      ((lex_iff _ _).1 ((hs.2 row hr.1).2 hcount))
  exact h

end A133568

namespace A133568
open OMA.S_oeis_a133568 Finset Function

private def MaximalCount {n : ℕ} (row : Fin n → ℕ) : Prop :=
  (∀ i, 0 < row i) ∧ ∀ s : Fin n → ℕ, (∀ i, 0 < s i) → resultCount s ≤ resultCount row

theorem row_maximal {n : ℕ} {r : Fin n → ℕ} (h : IsRow r) : MaximalCount r :=
  ⟨h.1, fun s hs => (h.2 s hs).1⟩

private theorem prefix_lex {n : ℕ} {a b : Fin (n + 1) → ℕ} (h : LexLe a b) :
    LexLe (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) := by
  rcases h with rfl | ⟨i, hlt, hpre⟩
  · exact Or.inl rfl
  induction i using Fin.lastCases with
  | last =>
    exact Or.inl (funext fun j => hpre _ (by rw [Fin.lt_def]; exact j.isLt))
  | cast j =>
    exact Or.inr ⟨j, hlt, fun k hk => hpre _ (show Fin.castSucc k < Fin.castSucc j from hk)⟩

private theorem embedded_prefix_le {n : ℕ} {r : Fin n → ℕ} {s : Fin (n+1) → ℕ}
    (hr : Monotone r) (hs : Monotone s) (e : Fin n ↪ Fin (n+1))
    (he : ∀ i, s (e i) = r i) : ∀ i, s i.castSucc ≤ r i := by
  intro i
  by_contra! bad
  have hsub : Set.MapsTo e (Iic i : Finset (Fin n)) (Iio i.castSucc : Finset (Fin (n+1))) := by
    intro j hj
    have hj' : j ≤ i := mem_Iic.1 hj
    apply mem_Iio.2
    by_contra! hn
    have hd := hs hn
    rw [he] at hd
    exact bad.not_ge (hd.trans (hr hj'))
  have hc := card_le_card_of_injOn e hsub e.injective.injOn
  rw [Fin.card_Iic, Fin.card_Iio] at hc
  simp at hc

/-- The prefix of a canonical larger row still attains the smaller optimum. -/
private def HereditaryPrefix : Prop := ∀ n ≥ 5, ∀ s : Fin (n+1) → ℕ, IsRow s →
  MaximalCount (s ∘ Fin.castSucc)

/-- A canonical old row has some appended entry attaining the new optimum. -/
private def AttainableExtension : Prop := ∀ n ≥ 5, ∀ r : Fin n → ℕ, IsRow r →
  ∃ x : ℕ, MaximalCount (Fin.lastCases x r)

private theorem row_prefix_exact {n : ℕ} (hn : 5 ≤ n)
    (hpre : HereditaryPrefix) (hext : AttainableExtension)
    {r : Fin n → ℕ} {s : Fin (n+1) → ℕ} (hr : IsRow r) (hs : IsRow s) :
    s ∘ Fin.castSucc = r := by
  obtain ⟨x,hx⟩ := hext n hn r hr
  have hsp := hpre n hn s hs
  have exCount := le_antisymm (hx.2 s hs.1) ((hs.2 _ hx.1).1)
  have hg := (hs.2 _ hx.1).2 exCount.symm
  have hgs := prefix_lex hg
  simp only [Function.comp_def, Fin.lastCases_castSucc] at hgs
  have oldCount := le_antisymm (hsp.2 r hr.1) ((hr.2 _ hsp.1).1)
  have hf := (hr.2 _ hsp.1).2 oldCount.symm
  have h : toLex (s ∘ Fin.castSucc) = (toLex r : Lex (Fin n → ℕ)) :=
    le_antisymm ((lex_iff _ _).1 hgs) ((lex_iff _ _).1 hf)
  exact h

theorem nesting_of_extension (hpre : HereditaryPrefix) (hext : AttainableExtension) :
    ∃ row : (n : ℕ) → Fin n → ℕ,
      (∀ n : ℕ, 0 < n → IsRow (row n)) ∧
      ∀ n : ℕ, 5 ≤ n → ∃ embed : Fin n ↪ Fin (n + 1),
        ∀ i, row (n + 1) (embed i) = row n i := by
  choose row hrow using row_exists
  refine ⟨row, fun n _ => hrow n, fun n hn => ⟨Fin.castSuccEmb, ?_⟩⟩
  intro i
  exact congrFun (row_prefix_exact hn hpre hext (hrow n) (hrow (n+1))) i

theorem extension_of_nesting (hpre : HereditaryPrefix)
    (hnest : ∃ row : (n : ℕ) → Fin n → ℕ,
      (∀ n : ℕ, 0 < n → IsRow (row n)) ∧
      ∀ n : ℕ, 5 ≤ n → ∃ embed : Fin n ↪ Fin (n + 1),
        ∀ i, row (n + 1) (embed i) = row n i) : AttainableExtension := by
  obtain ⟨row,hrow,hemb⟩ := hnest
  intro n hn r hr
  have hr' := hrow n (by omega)
  have hs := hrow (n+1) (by omega)
  obtain ⟨e,he⟩ := hemb n hn
  have hp := embedded_prefix_le (row_sorted hr') (row_sorted hs) e he
  have sp := hpre n hn (row (n+1)) hs
  have eqCount := le_antisymm (sp.2 (row n) hr'.1) ((hr'.2 _ sp.1).1)
  have hlex := (hr'.2 _ sp.1).2 eqCount.symm
  have eq : row n = row (n+1) ∘ Fin.castSucc := by
    rcases hlex with h | ⟨i, h, _⟩
    · exact h
    · exact False.elim (h.not_ge (hp i))
  refine ⟨row (n+1) (Fin.last n), ?_⟩
  have hr0 : r = row n := row_unique hr hr'
  have hEq : Fin.lastCases (row (n+1) (Fin.last n)) r = row (n+1) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => exact (Fin.lastCases_castSucc j).trans (congrFun (hr0.trans eq) j)
  rw [hEq]
  exact row_maximal hs

end A133568

/-! Canonical maximizing rows and the reduction to appendability.
Source: OEIS A133568 by Rick L. Shepherd, conjecture by Mikelis Emils Mikelsons.
The expression-count scale is recorded in the companion OEIS A131655. -/

namespace OMA.R_oeis_a133568_R1

open OMA.S_oeis_a133568 Function

/-- The prefix of the larger canonical row attains the smaller optimum. -/
def H1 : Prop := ∀ n ≥ 5, ∀ s : Fin (n + 1) → ℕ, IsRow s →
  (∀ i, 0 < (s ∘ Fin.castSucc) i) ∧
    ∀ t : Fin n → ℕ, (∀ i, 0 < t i) → resultCount t ≤ resultCount (s ∘ Fin.castSucc)

/-- A smaller canonical row can be extended by one entry to attain the larger optimum. -/
def H2 : Prop := ∀ n ≥ 5, ∀ r : Fin n → ℕ, IsRow r →
  ∃ x : ℕ, (∀ i, 0 < Fin.lastCases x r i) ∧
    ∀ t : Fin (n + 1) → ℕ, (∀ i, 0 < t i) → resultCount t ≤ resultCount (Fin.lastCases x r)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a133568.main :=
  A133568.nesting_of_extension

theorem extension_iff_nesting (hereditary : H1) :
    H2 ↔ type_of% @OMA.S_oeis_a133568.main :=
  ⟨A133568.nesting_of_extension hereditary, A133568.extension_of_nesting hereditary⟩

end OMA.R_oeis_a133568_R1
