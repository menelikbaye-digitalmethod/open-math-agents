import OMAReductions.R_oeis_a220097_R1

/-!
# Step H1 of oeis-a220097.R1: enumeration of 123-avoiding double-occurrence words

We prove that the number `a(n)` of `123`-avoiding words `w : Fin (2 * n) → Fin n` in which each
letter appears twice equals `∑ j ∈ range (n + 1), (-1)^(n - j) * C(n, j) * catalan (n + j)`.

Proof outline:
1. Decreasing standardization bijects `123`-avoiding double-occurrence words with `123`-avoiding
   permutations `π` of `Fin (2 * n)` such that `π⁻¹(2c + 1) < π⁻¹(2c)` for every `c : Fin n`.
2. Inclusion-exclusion over `S : Finset (Fin n)` expresses `a(n)` as
   `∑ S, (-1)^|S| * |{π ∈ Perm123 (2*n) | ∀ c ∈ S, π⁻¹(2c) < π⁻¹(2c + 1)}|`.
3. Every `123`-avoiding permutation `π` of `Fin m` is uniquely encoded by its left-to-right-minima
   Dyck sequence `f : DSeq m` (`f k = min {i | π i ≤ m - 1 - k}`), which satisfies `Monotone f`
   and `f k ≤ k`. Under this bijection, `π⁻¹(2c) < π⁻¹(2c + 1)` corresponds to
   `f (k - 1) = f k < fExt (k + 1)` at the odd index `k = 2n - 1 - 2c`.
4. Deleting the odd indices `{2n - 1 - 2c | c ∈ S}` and shifting values down by the count of
   deleted indices below gives a bijection with `DSeq (2 * n - |S|)`.
5. Decomposition at the last fixed point `f i = i` gives `|DSeq m| = catalan m`.
6. Grouping subsets `S` by cardinality and reflecting `k ↦ n - j` yields the target identity.
-/

-- Credit: @Jakeybakeypants

namespace OMA.P_oeis_a220097_R1_H1

open OMA.S_oeis_a220097 OMA.R_oeis_a220097_R1
open scoped Classical
open Finset

/-- Dyck sequences of length `m`: monotone functions `f : Fin m → Fin m` with `f k ≤ k`. -/
abbrev DSeq (m : ℕ) := { f : Fin m → Fin m // Monotone f ∧ ∀ k : Fin m, f k ≤ k }

/-- A function avoids the pattern `123` if it has no strictly increasing subsequence of length 3. -/
def Avoids123 {α β : Type*} [LinearOrder α] [LinearOrder β] (w : α → β) : Prop :=
  ∀ i j k : α, i < j → j < k → ¬ (w i < w j ∧ w j < w k)

/-- `123`-avoiding permutations of `Fin m`. -/
abbrev Perm123 (m : ℕ) := { π : Equiv.Perm (Fin m) // Avoids123 π }

/-- `123`-avoiding words on `Fin n` in which each letter occurs exactly twice. -/
abbrev Word123 (n : ℕ) :=
  { w : Fin (2 * n) → Fin n //
    (∀ c : Fin n, (univ.filter fun i => w i = c).card = 2) ∧ Avoids123 w }

/-! ### Helper lemmas on `Fin` and `orderEmbOfFin` -/

lemma card_filter_lt_fin {m : ℕ} (x : Fin m) :
    (univ.filter fun i : Fin m => i < x).card = x.val := by
  have h : (univ.filter fun i : Fin m => i < x) =
      (range x.val).attach.map
        ⟨fun a => ⟨a.1, lt_trans (mem_range.mp a.2) x.isLt⟩,
          fun a b h => Subtype.ext (Fin.mk.inj h)⟩ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_attach,
      Fin.ext_iff, Fin.lt_def]
    constructor
    · intro hi
      exact ⟨⟨i.val, mem_range.mpr hi⟩, rfl⟩
    · rintro ⟨⟨a, ha⟩, rfl⟩
      exact mem_range.mp ha
  rw [h, card_map, card_attach, card_range]

lemma card_filter_lt_orderEmbOfFin {m k : ℕ} (S : Finset (Fin m)) (hk : S.card = k) (t : Fin k) :
    (S.filter fun i => i < S.orderEmbOfFin hk t).card = t.val := by
  let e := S.orderEmbOfFin hk
  have h : (S.filter fun i => i < e t) =
      (univ.filter fun j : Fin k => j < t).image e := by
    ext i
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hiS, hilt⟩
      have hir : i ∈ Set.range e := by rwa [range_orderEmbOfFin]
      obtain ⟨j, rfl⟩ := hir
      exact ⟨j, e.lt_iff_lt.mp hilt, rfl⟩
    · rintro ⟨j, hjlt, rfl⟩
      exact ⟨orderEmbOfFin_mem S hk j, e.lt_iff_lt.mpr hjlt⟩
  rw [h, card_image_of_injective _ e.injective, card_filter_lt_fin]

lemma orderEmbOfFin_card_filter_lt {m : ℕ} (S : Finset (Fin m)) {i : Fin m} (hi : i ∈ S) :
    S.orderEmbOfFin rfl ⟨(S.filter (· < i)).card,
      lt_of_lt_of_le (card_lt_card
        (filter_ssubset.mpr ⟨i, hi, lt_irrefl i⟩)) le_rfl⟩ = i := by
  have hir : i ∈ Set.range (S.orderEmbOfFin rfl) := by rwa [range_orderEmbOfFin]
  obtain ⟨t, ht⟩ := hir
  have hcard : (S.filter (· < i)).card = t.val := by
    rw [← ht]
    exact card_filter_lt_orderEmbOfFin S rfl t
  convert ht using 1
  congr 1
  exact Fin.ext hcard

lemma fin_monotone_of_step {m : ℕ} (f : Fin m → Fin m)
    (hstep : ∀ i : Fin m, (hi : i.val + 1 < m) → f i ≤ f ⟨i.val + 1, hi⟩) : Monotone f := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  clear hab
  induction d generalizing a with
  | zero =>
    have : a = b := Fin.ext (by omega)
    subst this
    exact le_rfl
  | succ d ih =>
    have ha1 : a.val + 1 < m := by omega
    exact le_trans (hstep a ha1) (ih (a := ⟨a.val + 1, ha1⟩) (by dsimp; omega))

/-! ### Part 1: `Fintype.card (DSeq m) = catalan m` -/

/-- The largest index `i` where `f i = i` (always exists since `f 0 = 0`). -/
def lastFixed {m : ℕ} (f : DSeq (m + 1)) : Fin (m + 1) :=
  (univ.filter fun k : Fin (m + 1) => f.1 k = k).max' <| by
    refine ⟨0, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact le_antisymm (f.2.2 0) (Fin.zero_le _)

lemma lastFixed_spec {m : ℕ} (f : DSeq (m + 1)) : f.1 (lastFixed f) = lastFixed f := by
  unfold lastFixed
  exact (mem_filter.mp
    (max'_mem (univ.filter fun k : Fin (m + 1) => f.1 k = k) _)).2

lemma lastFixed_lt {m : ℕ} (f : DSeq (m + 1)) {k : Fin (m + 1)} (hk : lastFixed f < k) :
    f.1 k < k := by
  refine lt_of_le_of_ne (f.2.2 k) fun heq => ?_
  have hle : k ≤ lastFixed f := by
    unfold lastFixed
    exact le_max' (univ.filter fun k : Fin (m + 1) => f.1 k = k) k
      (mem_filter.mpr ⟨mem_univ _, heq⟩)
  exact not_lt_of_ge hle hk

lemma lastFixed_eq_iff {m : ℕ} (f : DSeq (m + 1)) (i : Fin (m + 1)) :
    lastFixed f = i ↔ f.1 i = i ∧ ∀ k : Fin (m + 1), i < k → f.1 k < k := by
  constructor
  · rintro rfl
    exact ⟨lastFixed_spec f, fun _ hk => lastFixed_lt f hk⟩
  · rintro ⟨hi, hgt⟩
    apply le_antisymm
    · apply max'_le
      intro k hk
      have hfk : f.1 k = k := (mem_filter.mp hk).2
      by_contra hnot
      have hik : i < k := lt_of_not_ge hnot
      exact ne_of_lt (hgt k hik) hfk
    · unfold lastFixed
      exact le_max' (univ.filter fun k : Fin (m + 1) => f.1 k = k) i
        (mem_filter.mpr ⟨mem_univ _, hi⟩)

/-- Fiber of `DSeq (m + 1)` at `lastFixed = i` bijects with `DSeq i × DSeq (m - i)`. -/
def dseqFiberEquiv {m : ℕ} (i : Fin (m + 1)) :
    { f : DSeq (m + 1) // lastFixed f = i } ≃ DSeq i.val × DSeq (m - i.val) where
  toFun := fun ⟨f, hf⟩ =>
    let f1 : DSeq i.val :=
      ⟨fun k => ⟨(f.1 ⟨k.val, by omega⟩).val, by
        have := f.2.2 ⟨k.val, by omega⟩
        simp only [Fin.le_def] at this
        omega⟩,
        fun a b hab => by
          have := f.2.1 (show (⟨a.val, by omega⟩ : Fin (m + 1)) ≤ ⟨b.val, by omega⟩ from hab)
          exact this,
        fun k => by
          have := f.2.2 ⟨k.val, by omega⟩
          exact this⟩
    let f2 : DSeq (m - i.val) :=
      ⟨fun j => ⟨(f.1 ⟨i.val + 1 + j.val, by omega⟩).val - i.val, by
        have hlt := lastFixed_lt f (k := ⟨i.val + 1 + j.val, by omega⟩) (by
          rw [hf]; exact Fin.lt_def.mpr (by dsimp; omega))
        simp only [Fin.lt_def] at hlt
        omega⟩,
        fun a b hab => by
          have hmono := f.2.1 (show (⟨i.val + 1 + a.val, by omega⟩ : Fin (m + 1)) ≤
            ⟨i.val + 1 + b.val, by omega⟩ from Fin.le_def.mpr (by dsimp; omega))
          exact Fin.le_def.mpr (Nat.sub_le_sub_right (Fin.le_def.mp hmono) i.val),
        fun j => by
          have hlt := lastFixed_lt f (k := ⟨i.val + 1 + j.val, by omega⟩) (by
            rw [hf]; exact Fin.lt_def.mpr (by dsimp; omega))
          simp only [Fin.lt_def] at hlt
          exact Fin.le_def.mpr (by dsimp; omega)⟩
    (f1, f2)
  invFun := fun ⟨f1, f2⟩ =>
    let g : Fin (m + 1) → Fin (m + 1) := fun k =>
      if h1 : k.val < i.val then
        ⟨(f1.1 ⟨k.val, h1⟩).val, by omega⟩
      else if h2 : k.val = i.val then
        i
      else
        ⟨i.val + (f2.1 ⟨k.val - i.val - 1, by omega⟩).val, by
          have := f2.2.2 ⟨k.val - i.val - 1, by omega⟩
          simp only [Fin.le_def] at this
          omega⟩
    have hg_mono : Monotone g := by
      intro a b hab
      have hab' : a.val ≤ b.val := hab
      dsimp only [g]
      split_ifs with ha1 hb1 hb2 ha2 hb3 hb4 ha2' hb3'
      · exact f1.2.1 (Fin.le_def.mpr hab')
      · exact Fin.le_def.mpr (le_of_lt (f1.1 ⟨a.val, ha1⟩).isLt)
      · exact Fin.le_def.mpr (by dsimp; have := (f1.1 ⟨a.val, ha1⟩).isLt; omega)
      · omega
      · exact le_rfl
      · exact Fin.le_def.mpr (by dsimp; omega)
      · omega
      · omega
      · have hle := f2.2.1 (show (⟨a.val - i.val - 1, by omega⟩ : Fin (m - i.val)) ≤
          ⟨b.val - i.val - 1, by omega⟩ from Fin.le_def.mpr (by dsimp; omega))
        exact Fin.le_def.mpr (by dsimp; have := Fin.le_def.mp hle; omega)
    have hg_le : ∀ k : Fin (m + 1), g k ≤ k := by
      intro k
      dsimp only [g]
      split_ifs with h1 h2
      · exact f1.2.2 ⟨k.val, h1⟩
      · exact Fin.le_def.mpr (by omega)
      · have hle := f2.2.2 ⟨k.val - i.val - 1, by omega⟩
        simp only [Fin.le_def] at hle
        exact Fin.le_def.mpr (by dsimp; omega)
    have hlf : lastFixed ⟨g, hg_mono, hg_le⟩ = i := by
      rw [lastFixed_eq_iff]
      refine ⟨?_, fun k hk => ?_⟩
      · dsimp only [g]
        rw [dif_neg (lt_irrefl _), dif_pos rfl]
      · have hk' : i.val < k.val := hk
        dsimp only [g]
        rw [dif_neg (by omega), dif_neg (by omega)]
        have hle := f2.2.2 ⟨k.val - i.val - 1, by omega⟩
        simp only [Fin.le_def] at hle
        exact Fin.lt_def.mpr (by dsimp; omega)
    ⟨⟨g, hg_mono, hg_le⟩, hlf⟩
  left_inv := fun ⟨f, hf⟩ => by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    dsimp only
    split_ifs with h1 h2
    · exact Fin.ext rfl
    · have hk : k = i := Fin.ext h2
      rw [hk, ← hf, lastFixed_spec, hf]
    · have hge : i.val ≤ (f.1 k).val := by
        have h1' : i ≤ k := Fin.le_def.mpr (by omega)
        have h2' := f.2.1 h1'
        rw [← hf, lastFixed_spec, hf] at h2'
        exact h2'
      have heq : (⟨i.val + 1 + (k.val - i.val - 1), by omega⟩ : Fin (m + 1)) = k :=
        Fin.ext (by dsimp; omega)
      apply Fin.ext
      dsimp only
      rw [heq]
      omega
  right_inv := fun ⟨f1, f2⟩ => by
    apply Prod.ext
    · apply Subtype.ext
      funext k
      apply Fin.ext
      dsimp only
      rw [dif_pos k.isLt]
    · apply Subtype.ext
      funext j
      apply Fin.ext
      dsimp only
      rw [dif_neg (by omega), dif_neg (by omega)]
      have heq : (⟨i.val + 1 + j.val - i.val - 1, by omega⟩ : Fin (m - i.val)) = j :=
        Fin.ext (by dsimp; omega)
      dsimp only
      rw [heq]
      omega

lemma card_dseq (m : ℕ) : Fintype.card (DSeq m) = catalan m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      rw [catalan_zero]
      have : Unique (DSeq 0) :=
        { default := ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0⟩
          uniq := fun f => Subtype.ext (funext fun a => a.elim0) }
      exact Fintype.card_unique
    | succ m =>
      rw [catalan_succ]
      have hfib : Fintype.card (DSeq (m + 1)) =
          ∑ i : Fin (m + 1), Fintype.card { f : DSeq (m + 1) // lastFixed f = i } := by
        rw [← Fintype.card_sigma]
        exact Fintype.card_congr (Equiv.sigmaFiberEquiv lastFixed).symm
      rw [hfib]
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.card_congr (dseqFiberEquiv i), Fintype.card_prod,
        ih i.val (by omega), ih (m - i.val) (by omega)]

/-! ### Part 2: `123`-avoiding words ↔ `123`-avoiding permutations with `π⁻¹(2c+1) < π⁻¹(2c)` -/

def evenFin {n : ℕ} (c : Fin n) : Fin (2 * n) := ⟨2 * c.val, by omega⟩
def oddFin {n : ℕ} (c : Fin n) : Fin (2 * n) := ⟨2 * c.val + 1, by omega⟩

lemma evenFin_ne_oddFin {n : ℕ} (c : Fin n) : evenFin c ≠ oddFin c := by
  intro h
  have := congrArg Fin.val h
  simp [evenFin, oddFin] at this

lemma card_two_unique_other {α : Type*} [Fintype α] [DecidableEq α] {p : α → Prop}
    [DecidablePred p] (hcard : (univ.filter p).card = 2) {a b c : α}
    (ha : p a) (hb : p b) (hc : p c) (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  by_contra hbc
  have hsub : ({a, b, c} : Finset α) ⊆ univ.filter p := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
  have hle := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hab, hac]),
    card_insert_of_notMem (by simp [hbc]), card_singleton] at hle
  omega

/-- Decreasing standardization map from `Word123 n` to `Fin (2 * n) → Fin (2 * n)`. -/
def stdFun {n : ℕ} (w : Fin (2 * n) → Fin n) (i : Fin (2 * n)) : Fin (2 * n) :=
  if ∃ j : Fin (2 * n), i < j ∧ w j = w i then oddFin (w i) else evenFin (w i)

lemma stdFun_div_two {n : ℕ} (w : Fin (2 * n) → Fin n) (i : Fin (2 * n)) :
    (stdFun w i).val / 2 = (w i).val := by
  unfold stdFun evenFin oddFin
  split_ifs <;> dsimp <;> omega

lemma stdFun_injective {n : ℕ} (w : Fin (2 * n) → Fin n)
    (h2 : ∀ c : Fin n, (univ.filter fun i => w i = c).card = 2) :
    Function.Injective (stdFun w) := by
  intro i₁ i₂ heq
  have hw : w i₁ = w i₂ := by
    apply Fin.ext
    have := congrArg (fun x : Fin (2 * n) => x.val / 2) heq
    simpa [stdFun_div_two] using this
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : ∃ j : Fin (2 * n), i₁ < j ∧ w j = w i₁ := ⟨i₂, hlt, hw.symm⟩
    have h2' : ¬ ∃ j : Fin (2 * n), i₂ < j ∧ w j = w i₂ := by
      rintro ⟨j, hj, hwj⟩
      have := card_two_unique_other (h2 (w i₁)) rfl hw.symm (hwj.trans hw.symm)
        hne (ne_of_lt (lt_trans hlt hj))
      exact ne_of_lt hj this
    unfold stdFun at heq
    rw [if_pos h1, if_neg h2', hw] at heq
    exact (evenFin_ne_oddFin (w i₂)).symm heq
  · have h1 : ∃ j : Fin (2 * n), i₂ < j ∧ w j = w i₂ := ⟨i₁, hgt, hw⟩
    have h2' : ¬ ∃ j : Fin (2 * n), i₁ < j ∧ w j = w i₁ := by
      rintro ⟨j, hj, hwj⟩
      have := card_two_unique_other (h2 (w i₂)) rfl hw (hwj.trans hw)
        (Ne.symm hne) (ne_of_lt (lt_trans hgt hj))
      exact ne_of_lt hj this
    unfold stdFun at heq
    rw [if_neg h2', if_pos h1, hw] at heq
    exact evenFin_ne_oddFin (w i₂) heq

lemma stdFun_avoids123 {n : ℕ} (w : Fin (2 * n) → Fin n)
    (h2 : ∀ c : Fin n, (univ.filter fun i => w i = c).card = 2)
    (hav : Avoids123 w) : Avoids123 (stdFun w) := by
  intro i j k hij hjk ⟨h1, h2'⟩
  have hwi_le : (w i).val ≤ (w j).val := by
    rw [← stdFun_div_two w i, ← stdFun_div_two w j]
    exact Nat.div_le_div_right (le_of_lt h1)
  have hwj_le : (w j).val ≤ (w k).val := by
    rw [← stdFun_div_two w j, ← stdFun_div_two w k]
    exact Nat.div_le_div_right (le_of_lt h2')
  have hwij_ne : w i ≠ w j := by
    intro heq
    have hi1 : ∃ j', i < j' ∧ w j' = w i := ⟨j, hij, heq.symm⟩
    have hj1 : ¬ ∃ j', j < j' ∧ w j' = w j := by
      rintro ⟨j', hj', hwj'⟩
      have := card_two_unique_other (h2 (w i)) rfl heq.symm (hwj'.trans heq.symm)
        (ne_of_lt hij) (ne_of_lt (lt_trans hij hj'))
      exact ne_of_lt hj' this
    unfold stdFun at h1
    rw [if_pos hi1, if_neg hj1, heq] at h1
    simp [evenFin, oddFin, Fin.lt_def] at h1
  have hwjk_ne : w j ≠ w k := by
    intro heq
    have hj1 : ∃ k', j < k' ∧ w k' = w j := ⟨k, hjk, heq.symm⟩
    have hk1 : ¬ ∃ k', k < k' ∧ w k' = w k := by
      rintro ⟨k', hk', hwk'⟩
      have := card_two_unique_other (h2 (w j)) rfl heq.symm (hwk'.trans heq.symm)
        (ne_of_lt hjk) (ne_of_lt (lt_trans hjk hk'))
      exact ne_of_lt hk' this
    unfold stdFun at h2'
    rw [if_pos hj1, if_neg hk1, heq] at h2'
    simp [evenFin, oddFin, Fin.lt_def] at h2'
  exact hav i j k hij hjk
    ⟨Fin.lt_def.mpr (lt_of_le_of_ne hwi_le (fun h => hwij_ne (Fin.ext h))),
     Fin.lt_def.mpr (lt_of_le_of_ne hwj_le (fun h => hwjk_ne (Fin.ext h)))⟩

/-- Bijection between `Word123 n` and `123`-avoiding permutations with `π⁻¹(2c+1) < π⁻¹(2c)`. -/
noncomputable def wordEquivPerm (n : ℕ) :
    Word123 n ≃ { π : Perm123 (2 * n) // ∀ c : Fin n, π.1.symm (oddFin c) < π.1.symm (evenFin c) } where
  toFun := fun w =>
    let π : Equiv.Perm (Fin (2 * n)) :=
      Equiv.ofBijective (stdFun w.1) (Finite.injective_iff_bijective.mp (stdFun_injective w.1 w.2.1))
    ⟨⟨π, by simpa [π] using stdFun_avoids123 w.1 w.2.1 w.2.2⟩, fun c => by
      let i1 := π.symm (oddFin c)
      let i2 := π.symm (evenFin c)
      have h1 : stdFun w.1 i1 = oddFin c := π.apply_symm_apply (oddFin c)
      have h2 : stdFun w.1 i2 = evenFin c := π.apply_symm_apply (evenFin c)
      have hw1 : w.1 i1 = c := by
        apply Fin.ext
        have := congrArg (fun x : Fin (2 * n) => x.val / 2) h1
        simp only [stdFun_div_two, oddFin] at this
        omega
      have hw2 : w.1 i2 = c := by
        apply Fin.ext
        have := congrArg (fun x : Fin (2 * n) => x.val / 2) h2
        simp only [stdFun_div_two, evenFin] at this
        omega
      have hne : i1 ≠ i2 := fun h => evenFin_ne_oddFin c (by rw [← h2, ← h, h1])
      have hex : ∃ j : Fin (2 * n), i1 < j ∧ w.1 j = w.1 i1 := by
        by_contra hnot
        unfold stdFun at h1
        rw [if_neg hnot, hw1] at h1
        exact evenFin_ne_oddFin c h1
      obtain ⟨j, hjlt, hwj⟩ := hex
      have hji2 : j = i2 :=
        card_two_unique_other (w.2.1 c) hw1 (hwj.trans hw1) hw2 (ne_of_lt hjlt) hne
      show i1 < i2
      rwa [← hji2]⟩
  invFun := fun ⟨π, hord⟩ =>
    let w : Fin (2 * n) → Fin n := fun i => ⟨(π.1 i).val / 2, by omega⟩
    ⟨w, fun c => by
      have hfilt : (univ.filter fun i : Fin (2 * n) => w i = c) =
          {π.1.symm (evenFin c), π.1.symm (oddFin c)} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert,
          mem_singleton, w, Fin.ext_iff, Equiv.eq_symm_apply, evenFin, oddFin]
        omega
      rw [hfilt, card_pair]
      exact fun h => evenFin_ne_oddFin c (π.1.symm.injective h),
      fun i j k hij hjk ⟨h1, h2⟩ => by
        simp only [w, Fin.lt_def] at h1 h2
        exact π.2 i j k hij hjk ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩⟩
  left_inv := fun w => by
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact stdFun_div_two w.1 i
  right_inv := fun ⟨π, hord⟩ => by
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change stdFun (fun x => ⟨(π.1 x).val / 2, by omega⟩) i = π.1 i
    set c : Fin n := ⟨(π.1 i).val / 2, by omega⟩
    unfold stdFun
    by_cases hpar : (π.1 i).val % 2 = 1
    · have hpi : π.1 i = oddFin c := Fin.ext (by dsimp [oddFin, c]; omega)
      have hex : ∃ j : Fin (2 * n), i < j ∧ (⟨(π.1 j).val / 2, by omega⟩ : Fin n) = c := by
        refine ⟨π.1.symm (evenFin c), ?_, Fin.ext (by simp [evenFin])⟩
        have hi : i = π.1.symm (oddFin c) := by rw [← hpi, Equiv.symm_apply_apply]
        rw [hi]
        exact hord c
      rw [if_pos hex, hpi]
    · have hpi : π.1 i = evenFin c := Fin.ext (by dsimp [evenFin, c]; omega)
      have hnot : ¬ ∃ j : Fin (2 * n), i < j ∧ (⟨(π.1 j).val / 2, by omega⟩ : Fin n) = c := by
        rintro ⟨j, hij, hjc⟩
        have hjval : (π.1 j).val / 2 = c.val := congrArg Fin.val hjc
        have hjne : π.1 j ≠ π.1 i := fun h => ne_of_lt hij (π.1.injective h.symm)
        have hjodd : π.1 j = oddFin c := by
          apply Fin.ext
          have := congrArg Fin.val hpi
          have hne' : (π.1 j).val ≠ (π.1 i).val := fun h => hjne (Fin.ext h)
          dsimp [evenFin, oddFin] at this ⊢
          omega
        have hi : i = π.1.symm (evenFin c) := by rw [← hpi, Equiv.symm_apply_apply]
        have hj : j = π.1.symm (oddFin c) := by rw [← hjodd, Equiv.symm_apply_apply]
        rw [hi, hj] at hij
        exact not_lt_of_gt (hord c) hij
      rw [if_neg hnot, hpi]

/-! ### Part 3: `Perm123 m ≃ DSeq m` and the bad-pair correspondence -/

/-- Extended value of `f : DSeq m` with sentinel `m` at indices `≥ m`. -/
def fExt {m : ℕ} (f : DSeq m) (k : ℕ) : ℕ :=
  if hk : k < m then (f.1 ⟨k, hk⟩).val else m

/-- Value `v` is a left-to-right minimum of `π`. -/
def isL2RVal {m : ℕ} (π : Equiv.Perm (Fin m)) (v : Fin m) : Prop :=
  ∀ i : Fin m, π i ≤ v → π.symm v ≤ i

lemma isL2RVal_iff_lt {m : ℕ} (π : Equiv.Perm (Fin m)) (v : Fin m) :
    isL2RVal π v ↔ ∀ j : Fin m, j < π.symm v → v < π j := by
  constructor
  · intro h j hj
    by_contra hle
    exact not_lt_of_ge (h j (le_of_not_gt hle)) hj
  · intro h i hi
    by_contra hlt
    exact not_lt_of_ge hi (h i (lt_of_not_ge hlt))

/-- Earliest position in `π` carrying a value `≤ v`. -/
def earliestPos {m : ℕ} (π : Equiv.Perm (Fin m)) (v : Fin m) : Fin m :=
  (univ.filter fun i : Fin m => π i ≤ v).min'
    ⟨π.symm v, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩

lemma earliestPos_le {m : ℕ} (π : Equiv.Perm (Fin m)) {v : Fin m} {i : Fin m} (hi : π i ≤ v) :
    earliestPos π v ≤ i :=
  min'_le _ i (mem_filter.mpr ⟨mem_univ _, hi⟩)

lemma apply_earliestPos_le {m : ℕ} (π : Equiv.Perm (Fin m)) (v : Fin m) :
    π (earliestPos π v) ≤ v := by
  unfold earliestPos
  exact (mem_filter.mp (min'_mem (univ.filter fun i : Fin m => π i ≤ v) _)).2

lemma earliestPos_antitone {m : ℕ} (π : Equiv.Perm (Fin m)) : Antitone (earliestPos π) := by
  intro u v huv
  exact earliestPos_le π (le_trans (apply_earliestPos_le π u) huv)

/-- Forward map `Perm123 m → DSeq m`. -/
def permToDSeq {m : ℕ} (π : Equiv.Perm (Fin m)) : DSeq m :=
  ⟨fun k => earliestPos π (Fin.rev k),
    fun a b hab => earliestPos_antitone π (Fin.rev_le_rev.mpr hab),
    fun k => by
      let S := univ.filter fun i : Fin m => π i ≤ Fin.rev k
      have hcardS : S.card = (Fin.rev k).val + 1 := by
        have himg : S.image π = univ.filter fun v : Fin m => v ≤ Fin.rev k := by
          ext v
          simp only [S, mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨i, hi, hpi⟩ => hpi ▸ hi, fun hv => ⟨π.symm v, by simpa using hv, by simp⟩⟩
        rw [← card_image_of_injective S π.injective, himg]
        have hlt : (univ.filter fun v : Fin m => v ≤ Fin.rev k) =
            insert (Fin.rev k) (univ.filter fun v : Fin m => v < Fin.rev k) := by
          ext v; simp [le_iff_eq_or_lt]
        rw [hlt, card_insert_of_notMem (by simp), card_filter_lt_fin]
      have hsub : S ⊆ univ.filter fun i : Fin m => earliestPos π (Fin.rev k) ≤ i :=
        fun i hi => mem_filter.mpr ⟨mem_univ _, earliestPos_le π (mem_filter.mp hi).2⟩
      have hcardIci : (univ.filter fun i : Fin m => earliestPos π (Fin.rev k) ≤ i).card =
          m - (earliestPos π (Fin.rev k)).val := by
        have hsplit : (univ : Finset (Fin m)) =
            (univ.filter fun i : Fin m => i < earliestPos π (Fin.rev k)) ∪
            (univ.filter fun i : Fin m => earliestPos π (Fin.rev k) ≤ i) := by
          ext i; simp [lt_or_ge]
        have hdisj : Disjoint
            (univ.filter fun i : Fin m => i < earliestPos π (Fin.rev k))
            (univ.filter fun i : Fin m => earliestPos π (Fin.rev k) ≤ i) := by
          rw [disjoint_left]; intro i h1 h2
          exact not_lt_of_ge (mem_filter.mp h2).2 (mem_filter.mp h1).2
        have hcompl := congrArg card hsplit
        rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin,
          card_filter_lt_fin] at hcompl
        omega
      have hle := card_le_card hsub
      rw [hcardS, hcardIci, Fin.val_rev] at hle
      exact Fin.le_def.mpr (by dsimp; omega)⟩

lemma isL2RVal_iff_earliestPos {m : ℕ} (π : Equiv.Perm (Fin m)) (v : Fin m) :
    isL2RVal π v ↔ earliestPos π v = π.symm v := by
  constructor
  · intro h
    exact le_antisymm (earliestPos_le π (by simp)) (h _ (apply_earliestPos_le π v))
  · intro h i hi
    rw [← h]
    exact earliestPos_le π hi

lemma isL2RVal_iff_jump {m : ℕ} (π : Equiv.Perm (Fin m)) (v : Fin m) :
    isL2RVal π v ↔
      ((permToDSeq π).1 (Fin.rev v)).val < fExt (permToDSeq π) ((Fin.rev v).val + 1) := by
  have hk_rev : Fin.rev (Fin.rev v) = v := Fin.rev_rev v
  by_cases hv : v.val = 0
  · have hrev : (Fin.rev v).val + 1 = m := by rw [Fin.val_rev]; omega
    simp only [fExt, hrev, lt_irrefl, ↓reduceDIte, permToDSeq, hk_rev]
    constructor
    · intro _; exact (earliestPos π v).isLt
    · intro _ i hi
      have hvi : π i = v := Fin.ext (by have := Fin.le_def.mp hi; omega)
      have : i = π.symm v := (Equiv.eq_symm_apply π).mpr hvi
      rw [this]
  · have hk1 : (Fin.rev v).val + 1 < m := by rw [Fin.val_rev]; omega
    let v' : Fin m := ⟨v.val - 1, by omega⟩
    have hrev1 : Fin.rev (⟨(Fin.rev v).val + 1, hk1⟩ : Fin m) = v' := by
      apply Fin.ext
      simp only [Fin.val_rev, v']
      omega
    simp only [fExt, hk1, ↓reduceDIte, permToDSeq, hk_rev, hrev1]
    have hmin : earliestPos π v = min (π.symm v) (earliestPos π v') := by
      apply le_antisymm
      · exact le_min (earliestPos_le π (by simp))
          (earliestPos_antitone π (Fin.le_def.mpr (by dsimp [v']; omega)))
      · have hmem : π (earliestPos π v) ≤ v := apply_earliestPos_le π v
        rcases eq_or_lt_of_le hmem with heq | hlt
        · have : earliestPos π v = π.symm v := (Equiv.eq_symm_apply π).mpr heq
          rw [this]
          exact min_le_left _ _
        · have hle' : π (earliestPos π v) ≤ v' := Fin.le_def.mpr (by
            have := Fin.lt_def.mp hlt; dsimp [v']; omega)
          exact le_trans (min_le_right _ _) (earliestPos_le π hle')
    have hne : earliestPos π v' ≠ π.symm v := by
      intro heq
      have h1 := apply_earliestPos_le π v'
      rw [heq, Equiv.apply_symm_apply] at h1
      simp only [Fin.le_def, v'] at h1
      omega
    rw [isL2RVal_iff_earliestPos]
    constructor
    · intro h
      have hle : π.symm v ≤ earliestPos π v' := by
        rw [← h]
        exact earliestPos_antitone π (Fin.le_def.mpr (by dsimp [v']; omega))
      rw [h]
      exact Fin.lt_def.mp (lt_of_le_of_ne hle (Ne.symm hne))
    · intro hlt
      rw [hmin]
      rw [hmin] at hlt
      exact min_eq_left (le_of_lt (lt_of_not_ge fun hge => by
        rw [min_eq_right hge] at hlt
        exact lt_irrefl _ hlt))

/-- Jump indices `k : Fin m` of a Dyck sequence `f`. -/
def KJump {m : ℕ} (f : DSeq m) : Finset (Fin m) :=
  univ.filter fun k : Fin m => (f.1 k).val < fExt f (k.val + 1)

/-- Left-to-right minimum positions of a Dyck sequence `f` (the image of `f`). -/
def IL2R {m : ℕ} (f : DSeq m) : Finset (Fin m) := univ.image f.1

/-- Left-to-right minimum values of a Dyck sequence `f`. -/
def VL2R {m : ℕ} (f : DSeq m) : Finset (Fin m) := (KJump f).image Fin.rev

def IRem {m : ℕ} (f : DSeq m) : Finset (Fin m) := univ \ IL2R f
def VRem {m : ℕ} (f : DSeq m) : Finset (Fin m) := univ \ VL2R f

lemma f_strictMonoOn_KJump {m : ℕ} (f : DSeq m) {k₁ k₂ : Fin m}
    (hk₁ : k₁ ∈ KJump f) (hlt : k₁ < k₂) : f.1 k₁ < f.1 k₂ := by
  have hk1_lt : k₁.val + 1 < m := by omega
  have h1 := (mem_filter.mp hk₁).2
  simp only [fExt, hk1_lt, ↓reduceDIte] at h1
  have h2 : f.1 ⟨k₁.val + 1, hk1_lt⟩ ≤ f.1 k₂ :=
    f.2.1 (Fin.le_def.mpr (by dsimp; have := Fin.lt_def.mp hlt; omega))
  exact Fin.lt_def.mpr (lt_of_lt_of_le h1 (Fin.le_def.mp h2))

lemma max_fiber_mem_KJump {m : ℕ} (f : DSeq m) {i : Fin m} (hi : i ∈ IL2R f) :
    let S := univ.filter fun k : Fin m => f.1 k = i
    have hne : S.Nonempty := by
      obtain ⟨k, _, hk⟩ := mem_image.mp hi
      exact ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
    S.max' hne ∈ KJump f ∧ f.1 (S.max' hne) = i := by
  intro S hne
  set k := S.max' hne
  have hfk : f.1 k = i := (mem_filter.mp (max'_mem S hne)).2
  refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hfk⟩
  unfold fExt
  split_ifs with hkm
  · have hle : f.1 k ≤ f.1 ⟨k.val + 1, hkm⟩ := f.2.1 (Fin.le_def.mpr (by dsimp; omega))
    have hne' : f.1 ⟨k.val + 1, hkm⟩ ≠ i := by
      intro heq
      have hmax := le_max' S ⟨k.val + 1, hkm⟩ (mem_filter.mpr ⟨mem_univ _, heq⟩)
      simp only [Fin.le_def] at hmax
      omega
    rw [hfk] at hle ⊢
    exact Fin.lt_def.mp (lt_of_le_of_ne hle (Ne.symm hne'))
  · exact (f.1 k).isLt

lemma image_KJump_eq_IL2R {m : ℕ} (f : DSeq m) : (KJump f).image f.1 = IL2R f := by
  ext i
  constructor
  · intro hi
    obtain ⟨k, _, rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨k, mem_univ _, rfl⟩
  · intro hi
    have ⟨hkJ, hfk⟩ := max_fiber_mem_KJump f hi
    exact mem_image.mpr ⟨_, hkJ, hfk⟩

lemma card_IL2R_eq_card_VL2R {m : ℕ} (f : DSeq m) : (IL2R f).card = (VL2R f).card := by
  rw [← image_KJump_eq_IL2R, VL2R]
  rw [card_image_of_injOn fun a ha b hb hab => by
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (ne_of_lt (f_strictMonoOn_KJump f ha h))
    · rfl
    · exact absurd hab.symm (ne_of_lt (f_strictMonoOn_KJump f hb h))]
  rw [card_image_of_injective _ Fin.rev_injective]

lemma card_IRem_eq_card_VRem {m : ℕ} (f : DSeq m) : (IRem f).card = (VRem f).card := by
  unfold IRem VRem
  rw [card_sdiff, card_sdiff, inter_univ, inter_univ,
    card_IL2R_eq_card_VL2R]

/-- Inverse construction `DSeq m → (Fin m → Fin m)`. -/
def dseqToFun {m : ℕ} (f : DSeq m) (i : Fin m) : Fin m :=
  if hi : i ∈ IL2R f then
    let S := univ.filter fun k : Fin m => f.1 k = i
    have hne : S.Nonempty := by
      obtain ⟨k, _, hk⟩ := mem_image.mp hi
      exact ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
    Fin.rev (S.max' hne)
  else
    have hiR : i ∈ IRem f := mem_sdiff.mpr ⟨mem_univ _, hi⟩
    let t : Fin (IRem f).card :=
      ⟨((IRem f).filter (· < i)).card,
        lt_of_lt_of_le (card_lt_card
          (filter_ssubset.mpr ⟨i, hiR, lt_irrefl i⟩)) le_rfl⟩
    (VRem f).orderEmbOfFin (card_IRem_eq_card_VRem f).symm (Fin.rev t)

lemma dseqToFun_on_IL2R {m : ℕ} (f : DSeq m) {k : Fin m} (hk : k ∈ KJump f) :
    dseqToFun f (f.1 k) = Fin.rev k := by
  have hi : f.1 k ∈ IL2R f := mem_image.mpr ⟨k, mem_univ _, rfl⟩
  unfold dseqToFun
  rw [dif_pos hi]
  dsimp only
  congr 1
  have ⟨hkJ', hfk'⟩ := max_fiber_mem_KJump f hi
  rcases lt_trichotomy (max' _ _) k with h | heq | h
  · exact absurd hfk' (ne_of_lt (f_strictMonoOn_KJump f hkJ' h))
  · exact heq
  · exact absurd hfk'.symm (ne_of_lt (f_strictMonoOn_KJump f hk h))

lemma dseqToFun_mem_VL2R {m : ℕ} (f : DSeq m) {i : Fin m} (hi : i ∈ IL2R f) :
    dseqToFun f i ∈ VL2R f := by
  rw [← image_KJump_eq_IL2R] at hi
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
  rw [dseqToFun_on_IL2R f hk]
  exact mem_image.mpr ⟨k, hk, rfl⟩

lemma dseqToFun_mem_VRem {m : ℕ} (f : DSeq m) {i : Fin m} (hi : i ∉ IL2R f) :
    dseqToFun f i ∈ VRem f := by
  unfold dseqToFun
  rw [dif_neg hi]
  exact orderEmbOfFin_mem _ _ _

lemma dseqToFun_injective {m : ℕ} (f : DSeq m) : Function.Injective (dseqToFun f) := by
  intro i₁ i₂ heq
  by_cases h1 : i₁ ∈ IL2R f <;> by_cases h2 : i₂ ∈ IL2R f
  · rw [← image_KJump_eq_IL2R] at h1 h2
    obtain ⟨k₁, hk₁, rfl⟩ := mem_image.mp h1
    obtain ⟨k₂, hk₂, rfl⟩ := mem_image.mp h2
    rw [dseqToFun_on_IL2R f hk₁, dseqToFun_on_IL2R f hk₂] at heq
    rw [Fin.rev_injective heq]
  · exfalso
    have hmem1 := dseqToFun_mem_VL2R f h1
    have hmem2 := dseqToFun_mem_VRem f h2
    rw [heq] at hmem1
    exact (mem_sdiff.mp hmem2).2 hmem1
  · exfalso
    have hmem1 := dseqToFun_mem_VRem f h1
    have hmem2 := dseqToFun_mem_VL2R f h2
    rw [heq] at hmem1
    exact (mem_sdiff.mp hmem1).2 hmem2
  · unfold dseqToFun at heq
    rw [dif_neg h1, dif_neg h2] at heq
    have ht := Fin.rev_injective (((VRem f).orderEmbOfFin _).injective heq)
    have hcard : ((IRem f).filter (· < i₁)).card = ((IRem f).filter (· < i₂)).card :=
      congrArg Fin.val ht
    have hi₁ : i₁ ∈ IRem f := mem_sdiff.mpr ⟨mem_univ _, h1⟩
    have hi₂ : i₂ ∈ IRem f := mem_sdiff.mpr ⟨mem_univ _, h2⟩
    have e1 := orderEmbOfFin_card_filter_lt (IRem f) hi₁
    have e2 := orderEmbOfFin_card_filter_lt (IRem f) hi₂
    rw [← e1, ← e2]
    congr 1

/-- Core counting inequality: for every non-L2R position `i`, `f (Fin.rev (π i)) < i`. -/
lemma dseqToFun_key_lt {m : ℕ} (f : DSeq m) {i : Fin m} (hi : i ∉ IL2R f) :
    f.1 (Fin.rev (dseqToFun f i)) < i := by
  have hiR : i ∈ IRem f := mem_sdiff.mpr ⟨mem_univ _, hi⟩
  set v := dseqToFun f i
  set k := Fin.rev v
  set x := f.1 k
  set tVal := ((IRem f).filter (· < i)).card
  have htlt : tVal < (IRem f).card :=
    card_lt_card (filter_ssubset.mpr ⟨i, hiR, lt_irrefl i⟩)
  let t : Fin (IRem f).card := ⟨tVal, htlt⟩
  have hv_eq : v = (VRem f).orderEmbOfFin (card_IRem_eq_card_VRem f).symm (Fin.rev t) := by
    simp only [v, dseqToFun, dif_neg hi, t, tVal]
  -- Count of `KRem := univ \ KJump` elements `< k` equals `tVal`
  have hKRem_lt : ((univ \ KJump f).filter (· < k)).card = tVal := by
    have hbij : ((univ \ KJump f).filter (· < k)).image Fin.rev =
        (VRem f).filter (v < ·) := by
      ext u
      simp only [mem_image, mem_filter, mem_sdiff, mem_univ,
        true_and, VRem, VL2R]
      constructor
      · rintro ⟨j, ⟨hjnot, hjlt⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · intro hmem
          obtain ⟨j', hj', heq⟩ := hmem
          exact hjnot (Fin.rev_injective heq ▸ hj')
        · simpa [k] using Fin.rev_lt_rev.mpr hjlt
      · rintro ⟨hunot, hvlt⟩
        refine ⟨Fin.rev u, ⟨?_, ?_⟩, Fin.rev_rev u⟩
        · intro hmem
          exact hunot ⟨Fin.rev u, hmem, Fin.rev_rev u⟩
        · exact Fin.rev_lt_rev.mpr hvlt
    rw [← card_image_of_injective _ Fin.rev_injective, hbij]
    have hvmem : v ∈ VRem f := dseqToFun_mem_VRem f hi
    have hlt_v : ((VRem f).filter (· < v)).card = (Fin.rev t).val := by
      rw [hv_eq]
      exact card_filter_lt_orderEmbOfFin (VRem f) (card_IRem_eq_card_VRem f).symm (Fin.rev t)
    have hpart : ((VRem f).filter (· < v)).card + 1 + ((VRem f).filter (v < ·)).card =
        (VRem f).card := by
      have h1 : (VRem f).filter (· < v) ∪ ({v} ∪ (VRem f).filter (v < ·)) = VRem f := by
        ext u
        simp only [mem_union, mem_filter, mem_singleton]
        constructor
        · rintro (⟨hu, _⟩ | rfl | ⟨hu, _⟩) <;> assumption
        · intro hu
          rcases lt_trichotomy u v with h | rfl | h
          · exact Or.inl ⟨hu, h⟩
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨hu, h⟩)
      have hd1 : Disjoint ({v} : Finset (Fin m)) ((VRem f).filter (v < ·)) := by
        simp [disjoint_singleton_left]
      have hd2 : Disjoint ((VRem f).filter (· < v)) ({v} ∪ (VRem f).filter (v < ·)) := by
        rw [disjoint_left]
        intro u hu1 hu2
        have hlt := (mem_filter.mp hu1).2
        simp only [mem_union, mem_singleton, mem_filter] at hu2
        rcases hu2 with rfl | ⟨_, hgt⟩
        · exact lt_irrefl _ hlt
        · exact not_lt_of_gt hgt hlt
      have hcard1 := congrArg card h1
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1,
        card_singleton] at hcard1
      omega
    have hcard_eq := card_IRem_eq_card_VRem f
    rw [hlt_v, Fin.val_rev] at hpart
    dsimp [t] at hpart
    omega
  -- Count of `KJump f` elements `< k` equals count of `IL2R f` elements `< x`
  have hKJump_lt : ((KJump f).filter (· < k)).card = ((IL2R f).filter (· < x)).card := by
    have himg : ((KJump f).filter (· < k)).image f.1 = (IL2R f).filter (· < x) := by
      ext j
      simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨k', ⟨hk'J, hk'lt⟩, rfl⟩
        exact ⟨mem_image.mpr ⟨k', mem_univ _, rfl⟩,
          f_strictMonoOn_KJump f hk'J hk'lt⟩
      · rintro ⟨hjL, hjlt⟩
        rw [← image_KJump_eq_IL2R] at hjL
        obtain ⟨k', hk'J, rfl⟩ := mem_image.mp hjL
        refine ⟨k', ⟨hk'J, ?_⟩, rfl⟩
        by_contra hge
        have hle := f.2.1 (le_of_not_gt hge)
        exact not_lt_of_ge hle hjlt
    rw [← himg, card_image_of_injOn]
    intro a ha b hb hab
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (ne_of_lt (f_strictMonoOn_KJump f (mem_filter.mp ha).1 h))
    · rfl
    · exact absurd hab.symm (ne_of_lt (f_strictMonoOn_KJump f (mem_filter.mp hb).1 h))
  -- Now suppose `i ≤ x` for contradiction
  by_contra hnot
  have hix : i < x := lt_of_le_of_ne (le_of_not_gt hnot) fun heq =>
    hi (heq ▸ mem_image.mpr ⟨k, mem_univ _, rfl⟩)
  -- `k.val = |KJump < k| + |KRem < k| = |IL2R < x| + tVal`
  have hk_sum : k.val = ((IL2R f).filter (· < x)).card + tVal := by
    have hsplit : (univ.filter (· < k)) =
        ((KJump f).filter (· < k)) ∪ ((univ \ KJump f).filter (· < k)) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_union,
        mem_sdiff]; tauto
    have hdisj : Disjoint ((KJump f).filter (· < k)) ((univ \ KJump f).filter (· < k)) := by
      rw [disjoint_left]; intro j h1 h2
      exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
    rw [← card_filter_lt_fin k, hsplit, card_union_of_disjoint hdisj, hKJump_lt, hKRem_lt]
  -- `x.val = |IL2R < x| + |IRem < x| ≥ |IL2R < x| + (tVal + 1)`
  have hx_sum : x.val = ((IL2R f).filter (· < x)).card + ((IRem f).filter (· < x)).card := by
    have hsplit : (univ.filter (· < x)) =
        ((IL2R f).filter (· < x)) ∪ ((IRem f).filter (· < x)) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_union,
        IRem, mem_sdiff]; tauto
    have hdisj : Disjoint ((IL2R f).filter (· < x)) ((IRem f).filter (· < x)) := by
      rw [disjoint_left]; intro j h1 h2
      exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
    rw [← card_filter_lt_fin x, hsplit, card_union_of_disjoint hdisj]
  have hsub : insert i ((IRem f).filter (· < i)) ⊆ (IRem f).filter (· < x) := by
    intro j hj
    simp only [mem_insert, mem_filter] at hj ⊢
    rcases hj with rfl | ⟨hjR, hjlt⟩
    · exact ⟨hiR, hix⟩
    · exact ⟨hjR, lt_trans hjlt hix⟩
  have hge : tVal + 1 ≤ ((IRem f).filter (· < x)).card := by
    have := card_le_card hsub
    rwa [card_insert_of_notMem (by simp)] at this
  have hle_k : x.val ≤ k.val := f.2.2 k
  omega

lemma dseqToFun_avoids123 {m : ℕ} (f : DSeq m) : Avoids123 (dseqToFun f) := by
  have hdec_L : ∀ {a b : Fin m}, a ∈ IL2R f → b ∈ IL2R f → a < b → dseqToFun f b < dseqToFun f a := by
    intro a b ha hb hab
    rw [← image_KJump_eq_IL2R] at ha hb
    obtain ⟨ka, hka, rfl⟩ := mem_image.mp ha
    obtain ⟨kb, hkb, rfl⟩ := mem_image.mp hb
    rw [dseqToFun_on_IL2R f hka, dseqToFun_on_IL2R f hkb]
    refine Fin.rev_lt_rev.mpr ?_
    by_contra hge
    exact not_lt_of_ge (f.2.1 (le_of_not_gt hge)) hab
  have hdec_R : ∀ {a b : Fin m}, a ∉ IL2R f → b ∉ IL2R f → a < b → dseqToFun f b < dseqToFun f a := by
    intro a b ha hb hab
    have haR : a ∈ IRem f := mem_sdiff.mpr ⟨mem_univ _, ha⟩
    unfold dseqToFun
    rw [dif_neg ha, dif_neg hb]
    refine ((VRem f).orderEmbOfFin _).lt_iff_lt.mpr (Fin.rev_lt_rev.mpr ?_)
    refine Fin.lt_def.mpr ?_
    show ((IRem f).filter (· < a)).card < ((IRem f).filter (· < b)).card
    refine card_lt_card ?_
    rw [ssubset_iff_of_subset (fun j hj => by
      simp only [mem_filter] at hj ⊢
      exact ⟨hj.1, lt_trans hj.2 hab⟩)]
    exact ⟨a, mem_filter.mpr ⟨haR, hab⟩, by simp⟩
  have hno_RL : ∀ {a b : Fin m}, a ∉ IL2R f → b ∈ IL2R f → a < b → ¬ (dseqToFun f a < dseqToFun f b) := by
    intro a b ha hb hab hlt
    rw [← image_KJump_eq_IL2R] at hb
    obtain ⟨kb, hkb, rfl⟩ := mem_image.mp hb
    rw [dseqToFun_on_IL2R f hkb] at hlt
    have hkl : kb < Fin.rev (dseqToFun f a) := by
      have := Fin.rev_lt_rev.mpr hlt
      simpa using this
    have h1 : f.1 kb ≤ f.1 (Fin.rev (dseqToFun f a)) := f.2.1 (le_of_lt hkl)
    have h2 : f.1 (Fin.rev (dseqToFun f a)) < a := dseqToFun_key_lt f ha
    exact not_lt_of_ge (le_trans h1 (le_of_lt h2)) hab
  intro a b c hab hbc ⟨h1, h2⟩
  by_cases hb : b ∈ IL2R f
  · by_cases ha : a ∈ IL2R f
    · exact not_lt_of_gt (hdec_L ha hb hab) h1
    · exact hno_RL ha hb hab h1
  · by_cases hc : c ∈ IL2R f
    · exact hno_RL hb hc hbc h2
    · exact not_lt_of_gt (hdec_R hb hc hbc) h2

/-- Inverse map `DSeq m → Perm123 m`. -/
noncomputable def dseqToPerm {m : ℕ} (f : DSeq m) : Perm123 m :=
  ⟨Equiv.ofBijective (dseqToFun f) (Finite.injective_iff_bijective.mp (dseqToFun_injective f)),
    dseqToFun_avoids123 f⟩

lemma permToDSeq_dseqToPerm {m : ℕ} (f : DSeq m) : permToDSeq (dseqToPerm f).1 = f := by
  apply Subtype.ext
  funext k
  change earliestPos (dseqToPerm f).1 (Fin.rev k) = f.1 k
  have hle_all : ∀ i : Fin m, f.1 (Fin.rev ((dseqToPerm f).1 i)) ≤ i := by
    intro i
    change f.1 (Fin.rev (dseqToFun f i)) ≤ i
    by_cases hi : i ∈ IL2R f
    · rw [← image_KJump_eq_IL2R] at hi
      obtain ⟨k', hk', rfl⟩ := mem_image.mp hi
      rw [dseqToFun_on_IL2R f hk', Fin.rev_rev]
    · exact le_of_lt (dseqToFun_key_lt f hi)
  apply le_antisymm
  · have hi : f.1 k ∈ IL2R f := mem_image.mpr ⟨k, mem_univ _, rfl⟩
    let S := univ.filter fun j : Fin m => f.1 j = f.1 k
    have hne : S.Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hkle : k ≤ S.max' hne := le_max' S k (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    have ⟨hk'J, hfk'⟩ := max_fiber_mem_KJump f hi
    have hval : (dseqToPerm f).1 (f.1 k) ≤ Fin.rev k := by
      change dseqToFun f (f.1 k) ≤ Fin.rev k
      rw [← hfk', dseqToFun_on_IL2R f hk'J]
      exact Fin.rev_le_rev.mpr hkle
    exact earliestPos_le (dseqToPerm f).1 hval
  · have hmem := apply_earliestPos_le (dseqToPerm f).1 (Fin.rev k)
    have hk_le : k ≤ Fin.rev ((dseqToPerm f).1 (earliestPos (dseqToPerm f).1 (Fin.rev k))) := by
      have := Fin.rev_le_rev.mpr hmem
      simpa using this
    exact le_trans (f.2.1 hk_le) (hle_all _)

/-- Two strictly antitone functions on a `Finset (Fin m)` with the same image are equal. -/
lemma eq_of_strictAntiOn_image_eq {m : ℕ} (A B : Finset (Fin m)) (g₁ g₂ : Fin m → Fin m)
    (h1 : ∀ a ∈ A, ∀ b ∈ A, a < b → g₁ b < g₁ a)
    (h2 : ∀ a ∈ A, ∀ b ∈ A, a < b → g₂ b < g₂ a)
    (hi1 : A.image g₁ = B) (hi2 : A.image g₂ = B) :
    ∀ a ∈ A, g₁ a = g₂ a := by
  intro a ha
  -- Both `g₁` and `g₂` map `{x ∈ A | x < a}` bijectively to `{y ∈ B | g_i a < y}`
  have hcount : ∀ (g : Fin m → Fin m),
      (∀ x ∈ A, ∀ y ∈ A, x < y → g y < g x) → A.image g = B →
      (B.filter (g a < ·)).card = (A.filter (· < a)).card := by
    intro g hg himg
    have heq : (A.filter (· < a)).image g = B.filter (g a < ·) := by
      ext y
      simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨x, ⟨hxA, hxlt⟩, rfl⟩
        exact ⟨himg ▸ mem_image.mpr ⟨x, hxA, rfl⟩, hg x hxA a ha hxlt⟩
      · rintro ⟨hyB, hylt⟩
        rw [← himg] at hyB
        obtain ⟨x, hxA, rfl⟩ := mem_image.mp hyB
        refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
        rcases lt_trichotomy x a with h | rfl | h
        · exact h
        · exact absurd hylt (lt_irrefl _)
        · exact absurd hylt (not_lt_of_gt (hg a ha x hxA h))
    rw [← heq, card_image_of_injOn]
    intro x hx y hy hxy
    rcases lt_trichotomy x y with h | rfl | h
    · exact absurd hxy (ne_of_gt (hg x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 h))
    · rfl
    · exact absurd hxy.symm (ne_of_gt (hg y (mem_filter.mp hy).1 x (mem_filter.mp hx).1 h))
  have hc1 := hcount g₁ h1 hi1
  have hc2 := hcount g₂ h2 hi2
  have hg1B : g₁ a ∈ B := hi1 ▸ mem_image.mpr ⟨a, ha, rfl⟩
  have hg2B : g₂ a ∈ B := hi2 ▸ mem_image.mpr ⟨a, ha, rfl⟩
  rcases lt_trichotomy (g₁ a) (g₂ a) with hlt | heq | hgt
  · exfalso
    have hss : B.filter (g₂ a < ·) ⊂ B.filter (g₁ a < ·) := by
      rw [ssubset_iff_of_subset (fun y hy => by
        simp only [mem_filter] at hy ⊢; exact ⟨hy.1, lt_trans hlt hy.2⟩)]
      exact ⟨g₂ a, mem_filter.mpr ⟨hg2B, hlt⟩, by simp⟩
    have := card_lt_card hss
    omega
  · exact heq
  · exfalso
    have hss : B.filter (g₁ a < ·) ⊂ B.filter (g₂ a < ·) := by
      rw [ssubset_iff_of_subset (fun y hy => by
        simp only [mem_filter] at hy ⊢; exact ⟨hy.1, lt_trans hgt hy.2⟩)]
      exact ⟨g₁ a, mem_filter.mpr ⟨hg1B, hgt⟩, by simp⟩
    have := card_lt_card hss
    omega

lemma dseqToPerm_permToDSeq {m : ℕ} (π : Perm123 m) : dseqToPerm (permToDSeq π.1) = π := by
  set f := permToDSeq π.1
  apply Subtype.ext
  apply Equiv.ext
  have honL : ∀ i ∈ IL2R f, (dseqToPerm f).1 i = π.1 i := by
    intro i hi
    rw [← image_KJump_eq_IL2R] at hi
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
    change dseqToFun f (f.1 k) = π.1 (f.1 k)
    rw [dseqToFun_on_IL2R f hk]
    have hL2R : isL2RVal π.1 (Fin.rev k) := by
      rw [isL2RVal_iff_jump, Fin.rev_rev]
      exact (mem_filter.mp hk).2
    have hpos : f.1 k = π.1.symm (Fin.rev k) := (isL2RVal_iff_earliestPos π.1 (Fin.rev k)).mp hL2R
    rw [hpos, Equiv.apply_symm_apply]
  have himg_rem : ∀ (σ : Equiv.Perm (Fin m)), (∀ i ∈ IL2R f, σ i ∈ VL2R f) →
      (IRem f).image σ = VRem f := by
    intro σ hσL
    have hsub : (IRem f).image σ ⊆ VRem f := by
      intro v hv
      obtain ⟨i, hiR, rfl⟩ := mem_image.mp hv
      refine mem_sdiff.mpr ⟨mem_univ _, fun hvL => ?_⟩
      have hcard_img : ((IL2R f).image σ).card = (VL2R f).card := by
        rw [card_image_of_injective _ σ.injective, card_IL2R_eq_card_VL2R]
      have hEq : (IL2R f).image σ = VL2R f :=
        eq_of_subset_of_card_le (fun u hu => by
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hu; exact hσL j hj) (le_of_eq hcard_img.symm)
      rw [← hEq] at hvL
      obtain ⟨j, hjL, heq⟩ := mem_image.mp hvL
      have := σ.injective heq
      exact (mem_sdiff.mp hiR).2 (this ▸ hjL)
    exact eq_of_subset_of_card_le hsub (by
      rw [card_image_of_injective _ σ.injective, card_IRem_eq_card_VRem])
  have hπ_img : (IRem f).image π.1 = VRem f :=
    himg_rem π.1 fun i hi => by rw [← honL i hi]; exact dseqToFun_mem_VL2R f hi
  have hσ_img : (IRem f).image (dseqToPerm f).1 = VRem f :=
    himg_rem (dseqToPerm f).1 fun i hi => dseqToFun_mem_VL2R f hi
  have hanti_π : ∀ a ∈ IRem f, ∀ b ∈ IRem f, a < b → π.1 b < π.1 a := by
    intro a ha b _ hab
    by_contra hge
    have hlt : π.1 a < π.1 b := lt_of_le_of_ne (le_of_not_gt hge)
      (fun h => ne_of_lt hab (π.1.injective h))
    have hnotL : ¬ isL2RVal π.1 (π.1 a) := by
      intro hL
      have hjump := (isL2RVal_iff_jump π.1 (π.1 a)).mp hL
      have hpos := (isL2RVal_iff_earliestPos π.1 (π.1 a)).mp hL
      rw [Equiv.symm_apply_apply] at hpos
      have : a ∈ IL2R f := mem_image.mpr ⟨Fin.rev (π.1 a), mem_univ _, by
        change earliestPos π.1 (Fin.rev (Fin.rev (π.1 a))) = a
        rwa [Fin.rev_rev]⟩
      exact (mem_sdiff.mp ha).2 this
    rw [isL2RVal_iff_lt, Equiv.symm_apply_apply] at hnotL
    push Not at hnotL
    obtain ⟨j, hjlt, hjle⟩ := hnotL
    have hjlt_val : π.1 j < π.1 a := lt_of_le_of_ne hjle (fun h => ne_of_lt hjlt (π.1.injective h))
    exact π.2 j a b hjlt hab ⟨hjlt_val, hlt⟩
  have hanti_σ : ∀ a ∈ IRem f, ∀ b ∈ IRem f, a < b → (dseqToPerm f).1 b < (dseqToPerm f).1 a := by
    intro a ha b hb hab
    have ha' : a ∉ IL2R f := (mem_sdiff.mp ha).2
    have hb' : b ∉ IL2R f := (mem_sdiff.mp hb).2
    change dseqToFun f b < dseqToFun f a
    unfold dseqToFun
    rw [dif_neg ha', dif_neg hb']
    refine ((VRem f).orderEmbOfFin _).lt_iff_lt.mpr (Fin.rev_lt_rev.mpr ?_)
    refine Fin.lt_def.mpr ?_
    show ((IRem f).filter (· < a)).card < ((IRem f).filter (· < b)).card
    refine card_lt_card ?_
    rw [ssubset_iff_of_subset (fun j hj => by
      simp only [mem_filter] at hj ⊢; exact ⟨hj.1, lt_trans hj.2 hab⟩)]
    exact ⟨a, mem_filter.mpr ⟨ha, hab⟩, by simp⟩
  intro i
  by_cases hi : i ∈ IL2R f
  · exact honL i hi
  · exact eq_of_strictAntiOn_image_eq (IRem f) (VRem f) (dseqToPerm f).1 π.1 hanti_σ hanti_π
      hσ_img hπ_img i (mem_sdiff.mpr ⟨mem_univ _, hi⟩)

/-- Bijection `Perm123 m ≃ DSeq m`. -/
noncomputable def permEquivDSeq (m : ℕ) : Perm123 m ≃ DSeq m where
  toFun π := permToDSeq π.1
  invFun f := dseqToPerm f
  left_inv := dseqToPerm_permToDSeq
  right_inv := permToDSeq_dseqToPerm

/-- Bad-pair predicate on `Perm123 (2 * n)`: `2c` appears before `2c + 1`. -/
def isBadPerm {n : ℕ} (π : Perm123 (2 * n)) (c : Fin n) : Prop :=
  π.1.symm (evenFin c) < π.1.symm (oddFin c)

/-- Corresponding condition on `DSeq (2 * n)` at odd index `t = 2n - 1 - 2c`. -/
def isBadDSeqAt {m : ℕ} (f : DSeq m) (t : Fin m) (ht : 0 < t.val) : Prop :=
  f.1 ⟨t.val - 1, by omega⟩ = f.1 t ∧ (f.1 t).val < fExt f (t.val + 1)

def badOddIdx {n : ℕ} (c : Fin n) : Fin (2 * n) := Fin.rev (evenFin c)

lemma badOddIdx_val {n : ℕ} (c : Fin n) : (badOddIdx c).val = 2 * n - 1 - 2 * c.val := by
  simp only [badOddIdx, evenFin, Fin.val_rev]
  omega

lemma badOddIdx_mod {n : ℕ} (c : Fin n) : (badOddIdx c).val % 2 = 1 := by
  rw [badOddIdx_val]; omega

lemma badOddIdx_pos {n : ℕ} (c : Fin n) : 0 < (badOddIdx c).val := by
  rw [badOddIdx_val]; omega

lemma badOddIdx_injective {n : ℕ} : Function.Injective (@badOddIdx n) := by
  intro a b h
  have := congrArg Fin.val h
  simp only [badOddIdx_val] at this
  exact Fin.ext (by omega)

lemma isBadPerm_iff_L2R {n : ℕ} (π : Perm123 (2 * n)) (c : Fin n) :
    isBadPerm π c ↔ isL2RVal π.1 (evenFin c) ∧ ¬ isL2RVal π.1 (oddFin c) := by
  unfold isBadPerm
  have hev_lt : evenFin c < oddFin c := Fin.lt_def.mpr (by simp [evenFin, oddFin])
  constructor
  · intro hlt
    constructor
    · rw [isL2RVal_iff_lt]
      intro j hj
      by_contra hle
      have hjlt : π.1 j < evenFin c :=
        lt_of_le_of_ne (le_of_not_gt hle) fun h => ne_of_lt hj ((Equiv.eq_symm_apply π.1).mpr h)
      exact π.2 j (π.1.symm (evenFin c)) (π.1.symm (oddFin c)) hj hlt
        ⟨by simpa using hjlt, by simpa using hev_lt⟩
    · rw [isL2RVal_iff_lt]
      push Not
      exact ⟨π.1.symm (evenFin c), hlt, by simpa using le_of_lt hev_lt⟩
  · rintro ⟨hL, hnotL⟩
    by_contra hge
    have hlt : π.1.symm (oddFin c) < π.1.symm (evenFin c) :=
      lt_of_le_of_ne (le_of_not_gt hge) fun h =>
        (evenFin_ne_oddFin c).symm (π.1.symm.injective h)
    rw [isL2RVal_iff_lt] at hnotL
    push Not at hnotL
    obtain ⟨j, hjlt, hjle⟩ := hnotL
    have hjlt_odd : π.1 j < oddFin c :=
      lt_of_le_of_ne hjle fun h => ne_of_lt hjlt ((Equiv.eq_symm_apply π.1).mpr h)
    have hjne_ev : π.1 j ≠ evenFin c := fun h =>
      ne_of_lt (lt_trans hjlt hlt) ((Equiv.eq_symm_apply π.1).mpr h)
    have hjle_ev : π.1 j ≤ evenFin c := by
      have h1 := Fin.lt_def.mp hjlt_odd
      simp only [evenFin, oddFin, Fin.le_def] at h1 ⊢
      omega
    have hjle' : π.1.symm (evenFin c) ≤ j := hL j hjle_ev
    exact not_lt_of_ge hjle' (lt_trans hjlt hlt)

lemma isBadPerm_iff_dseq {n : ℕ} (π : Perm123 (2 * n)) (c : Fin n) :
    isBadPerm π c ↔ isBadDSeqAt (permToDSeq π.1) (badOddIdx c) (badOddIdx_pos c) := by
  rw [isBadPerm_iff_L2R, isL2RVal_iff_jump, isL2RVal_iff_jump]
  set f := permToDSeq π.1
  set t := badOddIdx c
  have ht_pos : 0 < t.val := badOddIdx_pos c
  have hrev_odd : Fin.rev (oddFin c) = ⟨t.val - 1, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev, oddFin, t, badOddIdx_val]
    omega
  have hsub1 : (Fin.rev (oddFin c)).val + 1 = t.val := by
    rw [hrev_odd]; dsimp; omega
  have hfext : fExt f ((Fin.rev (oddFin c)).val + 1) = (f.1 t).val := by
    unfold fExt
    rw [dif_pos (by omega)]
    exact congrArg (fun x => (f.1 x).val) (Fin.ext hsub1)
  rw [hfext, hrev_odd]
  unfold isBadDSeqAt
  have hle : f.1 ⟨t.val - 1, by omega⟩ ≤ f.1 t := f.2.1 (Fin.le_def.mpr (by dsimp; omega))
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨le_antisymm hle (Fin.le_def.mpr (le_of_not_gt h2)), h1⟩
  · rintro ⟨heq, h1⟩
    exact ⟨h1, by rw [heq]; exact lt_irrefl _⟩

/-! ### Part 4: Deleting bad odd indices from `DSeq (2 * n)` bijects with `DSeq (2 * n - |S|)` -/

section DeleteOdd

variable {m : ℕ} (T : Finset (Fin m))

/-- Number of elements of `T` strictly less than `j`. -/
def shiftCnt (j : Fin m) : ℕ := (T.filter (· < j)).card

lemma shiftCnt_add_idx (Tc : Finset (Fin m)) (hTc : Tc = univ \ T) (r : Fin Tc.card) :
    (Tc.orderEmbOfFin rfl r).val = r.val + shiftCnt T (Tc.orderEmbOfFin rfl r) := by
  let x := Tc.orderEmbOfFin rfl r
  have hsplit : univ.filter (· < x) = Tc.filter (· < x) ∪ T.filter (· < x) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union, hTc, mem_sdiff]
    tauto
  have hdisj : Disjoint (Tc.filter (· < x)) (T.filter (· < x)) := by
    rw [disjoint_left]
    intro j h1 h2
    have h1' := (mem_filter.mp h1).1
    rw [hTc] at h1'
    exact (mem_sdiff.mp h1').2 (mem_filter.mp h2).1
  rw [← card_filter_lt_fin x, hsplit, card_union_of_disjoint hdisj,
    card_filter_lt_orderEmbOfFin Tc rfl r]
  rfl

lemma succ_not_mem_of_odd (hodd : ∀ t ∈ T, t.val % 2 = 1) {t : Fin m} (ht : t ∈ T)
    (h1 : t.val + 1 < m) : (⟨t.val + 1, h1⟩ : Fin m) ∉ T := by
  intro hmem
  have h1' := hodd t ht
  have h2' := hodd ⟨t.val + 1, h1⟩ hmem
  dsimp at h2'
  omega

lemma pred_not_mem_of_odd (hodd : ∀ t ∈ T, t.val % 2 = 1) {t : Fin m} (ht : t ∈ T) :
    (⟨t.val - 1, by omega⟩ : Fin m) ∉ T := by
  intro hmem
  have h1' := hodd t ht
  have h2' := hodd ⟨t.val - 1, by omega⟩ hmem
  dsimp at h2'
  omega

lemma zero_not_mem_of_odd (hodd : ∀ t ∈ T, t.val % 2 = 1) (hm : 0 < m) :
    (⟨0, hm⟩ : Fin m) ∉ T := by
  intro hmem
  have := hodd ⟨0, hm⟩ hmem
  dsimp at this
  omega

/-- Bijection between `DSeq m` satisfying `isBadDSeqAt f t` on `T` and `DSeq (m - T.card)`. -/
def deleteOddEquiv (hodd : ∀ t ∈ T, t.val % 2 = 1) :
    { f : DSeq m // ∀ (t : Fin m) (ht : t ∈ T),
        isBadDSeqAt f t (by have := hodd t ht; omega) } ≃
      DSeq (univ \ T).card := by
  let Tc := univ \ T
  let e : Fin Tc.card ↪o Fin m := Tc.orderEmbOfFin rfl
  have he_mem : ∀ r : Fin Tc.card, e r ∈ Tc := fun r => orderEmbOfFin_mem Tc rfl r
  have he_notT : ∀ r : Fin Tc.card, e r ∉ T := fun r => (mem_sdiff.mp (he_mem r)).2
  -- Gap between `e r` and `e (r + 1)` is either `1` (no `T` between) or `2` (one `t ∈ T` between)
  have hgap : ∀ (r : Fin Tc.card) (hr : r.val + 1 < Tc.card),
      let a := e r
      let b := e ⟨r.val + 1, hr⟩
      (b.val = a.val + 1 ∧ shiftCnt T b = shiftCnt T a) ∨
      (∃ t : Fin m, t ∈ T ∧ t.val = a.val + 1 ∧ b.val = a.val + 2 ∧
        shiftCnt T b = shiftCnt T a + 1) := by
    intro r hr
    let a := e r
    let b := e ⟨r.val + 1, hr⟩
    have hab : a < b := e.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))
    have ha1_lt : a.val + 1 < m := by have := Fin.lt_def.mp hab; omega
    let mid : Fin m := ⟨a.val + 1, ha1_lt⟩
    by_cases hmid : mid ∈ T
    · right
      have hbne : b ≠ mid := fun h => he_notT ⟨r.val + 1, hr⟩ (by change b ∈ T; rw [h]; exact hmid)
      have ha2_lt : a.val + 2 < m := by
        have := Fin.lt_def.mp hab
        have hne' : b.val ≠ a.val + 1 := fun h => hbne (Fin.ext h)
        omega
      let mid2 : Fin m := ⟨a.val + 2, ha2_lt⟩
      have hmid2_Tc : mid2 ∈ Tc :=
        mem_sdiff.mpr ⟨mem_univ _, succ_not_mem_of_odd T hodd hmid ha2_lt⟩
      have hb_le : b ≤ mid2 := by
        have hir : mid2 ∈ Set.range e := by rwa [range_orderEmbOfFin]
        obtain ⟨r', hr'⟩ := hir
        have hr_lt : r < r' := e.lt_iff_lt.mp (by rw [hr']; exact Fin.lt_def.mpr (by dsimp [mid2]; omega))
        have hr1_le : (⟨r.val + 1, hr⟩ : Fin Tc.card) ≤ r' :=
          Fin.le_def.mpr (by dsimp; have := Fin.lt_def.mp hr_lt; omega)
        exact hr' ▸ e.monotone hr1_le
      have hb_eq : b.val = a.val + 2 := by
        have h1 := Fin.le_def.mp hb_le
        have hne' : b.val ≠ a.val + 1 := fun h => hbne (Fin.ext h)
        have := Fin.lt_def.mp hab
        dsimp [mid2] at h1
        omega
      have hfilt : T.filter (· < b) = insert mid (T.filter (· < a)) := by
        ext j
        simp only [mem_filter, mem_insert, Fin.lt_def, Fin.ext_iff]
        constructor
        · rintro ⟨hjT, hjlt⟩
          by_cases hja : j.val < a.val
          · exact Or.inr ⟨hjT, hja⟩
          · left
            have hjne : j.val ≠ a.val := fun h =>
              he_notT r (by change a ∈ T; rw [← Fin.ext h]; exact hjT)
            dsimp [mid]
            omega
        · rintro (h | ⟨hjT, hjlt⟩)
          · have hjm : j = mid := Fin.ext h
            rw [hjm]
            exact ⟨hmid, by dsimp [mid]; omega⟩
          · exact ⟨hjT, by omega⟩
      refine ⟨mid, hmid, rfl, hb_eq, ?_⟩
      unfold shiftCnt
      rw [hfilt, card_insert_of_notMem]
      intro hmem
      have hlt := Fin.lt_def.mp (mem_filter.mp hmem).2
      dsimp [mid] at hlt
      omega
    · left
      have hmid_Tc : mid ∈ Tc := mem_sdiff.mpr ⟨mem_univ _, hmid⟩
      have hb_le : b ≤ mid := by
        have hir : mid ∈ Set.range e := by rwa [range_orderEmbOfFin]
        obtain ⟨r', hr'⟩ := hir
        have hr_lt : r < r' := e.lt_iff_lt.mp (by rw [hr']; exact Fin.lt_def.mpr (by dsimp [mid]; omega))
        have hr1_le : (⟨r.val + 1, hr⟩ : Fin Tc.card) ≤ r' :=
          Fin.le_def.mpr (by dsimp; have := Fin.lt_def.mp hr_lt; omega)
        exact hr' ▸ e.monotone hr1_le
      have hb_eq : b.val = a.val + 1 := by
        have h1 := Fin.le_def.mp hb_le
        have h2 := Fin.lt_def.mp hab
        dsimp [mid] at h1
        omega
      have hfilt : T.filter (· < b) = T.filter (· < a) := by
        ext j
        simp only [mem_filter, Fin.lt_def]
        constructor
        · rintro ⟨hjT, hjlt⟩
          have hjne : j.val ≠ a.val := fun h =>
            he_notT r (by change a ∈ T; rw [← Fin.ext h]; exact hjT)
          exact ⟨hjT, by omega⟩
        · rintro ⟨hjT, hjlt⟩
          exact ⟨hjT, by omega⟩
      exact ⟨hb_eq, by unfold shiftCnt; rw [hfilt]⟩
  -- For any valid `f`, `shiftCnt T (e r) ≤ (f.1 (e r)).val` and `r ↦ f (e r) - s (e r)` is monotone
  have hstep_fwd : ∀ (f : DSeq m),
      (∀ (t : Fin m) (ht : t ∈ T), isBadDSeqAt f t (by have := hodd t ht; omega)) →
      ∀ (r : Fin Tc.card), shiftCnt T (e r) ≤ (f.1 (e r)).val ∧
        ∀ (hr : r.val + 1 < Tc.card),
          (f.1 (e r)).val - shiftCnt T (e r) ≤
            (f.1 (e ⟨r.val + 1, hr⟩)).val - shiftCnt T (e ⟨r.val + 1, hr⟩) := by
    intro f hbad
    have hbase : ∀ (r : Fin Tc.card), shiftCnt T (e r) ≤ (f.1 (e r)).val := by
      intro r
      obtain ⟨k, hk⟩ : ∃ k : ℕ, r.val = k := ⟨r.val, rfl⟩
      induction k generalizing r with
      | zero =>
        have hm0 : 0 < m := Fin.pos (e r)
        have h0_Tc : (⟨0, hm0⟩ : Fin m) ∈ Tc :=
          mem_sdiff.mpr ⟨mem_univ _, zero_not_mem_of_odd T hodd hm0⟩
        have he0 : e r = ⟨0, hm0⟩ := by
          have hir : (⟨0, hm0⟩ : Fin m) ∈ Set.range e := by rwa [range_orderEmbOfFin]
          obtain ⟨r0, hr0⟩ := hir
          have : r ≤ r0 := Fin.le_def.mpr (by omega)
          have hle := e.monotone this
          rw [hr0] at hle
          exact le_antisymm hle (Fin.le_def.mpr (Nat.zero_le _))
        have hs0 : shiftCnt T (e r) = 0 := by
          rw [he0]; unfold shiftCnt
          rw [card_eq_zero, filter_eq_empty_iff]
          intro j _
          exact not_lt_of_ge (Fin.le_def.mpr (Nat.zero_le _))
        omega
      | succ k ih =>
        have hr_prev : k < Tc.card := by omega
        let rprev : Fin Tc.card := ⟨k, hr_prev⟩
        have hih := ih rprev rfl
        have hrp : rprev.val = k := rfl
        have hEqr : (⟨rprev.val + 1, by omega⟩ : Fin Tc.card) = r := Fin.ext (by dsimp; omega)
        rcases hgap rprev (by omega) with ⟨_, hs⟩ | ⟨t, htT, hta, htb, hs⟩
        · rw [hEqr] at hs
          have hmono := f.2.1 (e.monotone (Fin.le_def.mpr (show rprev.val ≤ r.val by omega)))
          have := Fin.le_def.mp hmono
          omega
        · rw [hEqr] at htb hs
          have hbt := hbad t htT
          have ht_pred : (⟨t.val - 1, by have := hodd t htT; omega⟩ : Fin m) = e rprev :=
            Fin.ext (by dsimp; omega)
          have ht_succ_lt : t.val + 1 < m := by omega
          have ht_succ : (⟨t.val + 1, ht_succ_lt⟩ : Fin m) = e r := Fin.ext (by dsimp; omega)
          have hlt := hbt.2
          unfold fExt at hlt
          rw [dif_pos ht_succ_lt, ht_succ, ← hbt.1, ht_pred] at hlt
          omega
    intro r
    refine ⟨hbase r, fun hr => ?_⟩
    rcases hgap r hr with ⟨_, hs⟩ | ⟨t, htT, hta, htb, hs⟩
    · rw [hs]
      exact Nat.sub_le_sub_right
        (Fin.le_def.mp (f.2.1 (e.monotone (Fin.le_def.mpr (by dsimp; omega))))) _
    · have hbt := hbad t htT
      have ht_pred : (⟨t.val - 1, by have := hodd t htT; omega⟩ : Fin m) = e r :=
        Fin.ext (by dsimp; omega)
      have ht_succ_lt : t.val + 1 < m := by omega
      have ht_succ : (⟨t.val + 1, ht_succ_lt⟩ : Fin m) = e ⟨r.val + 1, hr⟩ :=
        Fin.ext (by dsimp; omega)
      have hlt := hbt.2
      unfold fExt at hlt
      rw [dif_pos ht_succ_lt, ht_succ, ← hbt.1, ht_pred] at hlt
      have hbr := hbase r
      omega
  -- Helper index in `Fin Tc.card` for `j ∈ Tc`
  let idxOf : ∀ (j : Fin m), j ∈ Tc → Fin Tc.card := fun j hj =>
    ⟨(Tc.filter (· < j)).card,
      card_lt_card (filter_ssubset.mpr ⟨j, hj, lt_irrefl j⟩)⟩
  have he_idxOf : ∀ (j : Fin m) (hj : j ∈ Tc), e (idxOf j hj) = j :=
    fun j hj => orderEmbOfFin_card_filter_lt Tc hj
  have hidxOf_e : ∀ r : Fin Tc.card, idxOf (e r) (he_mem r) = r := fun r =>
    e.injective (he_idxOf (e r) (he_mem r))
  -- Define the equivalence
  refine
    { toFun := fun ⟨f, hbad⟩ =>
        ⟨fun r => ⟨(f.1 (e r)).val - shiftCnt T (e r), by
            have hle := Fin.le_def.mp (f.2.2 (e r))
            have hpos : (e r).val = r.val + shiftCnt T (e r) := shiftCnt_add_idx T Tc rfl r
            have hrlt : r.val < (univ \ T).card := r.isLt
            omega⟩,
          fin_monotone_of_step _ (fun r hr => Fin.le_def.mpr ((hstep_fwd f hbad r).2 hr)),
          fun r => by
            have hle := Fin.le_def.mp (f.2.2 (e r))
            have hpos : (e r).val = r.val + shiftCnt T (e r) := shiftCnt_add_idx T Tc rfl r
            exact Fin.le_def.mpr (by dsimp; omega)⟩
      invFun := fun f' =>
        let g : Fin m → Fin m := fun j =>
          if hj : j ∈ Tc then
            let r := idxOf j hj
            ⟨(f'.1 r).val + shiftCnt T j, by
              have hle := Fin.le_def.mp (f'.2.2 r)
              have hpos : (e r).val = r.val + shiftCnt T (e r) := shiftCnt_add_idx T Tc rfl r
              rw [he_idxOf j hj] at hpos
              omega⟩
          else
            have hjT : j ∈ T := by
              by_contra hnot
              exact hj (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
            let j' : Fin m := ⟨j.val - 1, by omega⟩
            have hj' : j' ∈ Tc :=
              mem_sdiff.mpr ⟨mem_univ _, pred_not_mem_of_odd T hodd hjT⟩
            let r := idxOf j' hj'
            ⟨(f'.1 r).val + shiftCnt T j', by
              have hle := Fin.le_def.mp (f'.2.2 r)
              have hpos : (e r).val = r.val + shiftCnt T (e r) := shiftCnt_add_idx T Tc rfl r
              rw [he_idxOf j' hj'] at hpos
              have hj'_val : j'.val = j.val - 1 := rfl
              omega⟩
        have hg_Tc : ∀ (j : Fin m) (hj : j ∈ Tc),
            (g j).val = (f'.1 (idxOf j hj)).val + shiftCnt T j := fun j hj => by
          simp only [g, dif_pos hj]
        have hg_T : ∀ (j : Fin m) (hj : j ∈ T),
            g j = g ⟨j.val - 1, by omega⟩ := fun j hj => by
          have hjnot : j ∉ Tc := fun h => (mem_sdiff.mp h).2 hj
          have hj' : (⟨j.val - 1, by omega⟩ : Fin m) ∈ Tc :=
            mem_sdiff.mpr ⟨mem_univ _, pred_not_mem_of_odd T hodd hj⟩
          apply Fin.ext
          simp only [g, dif_neg hjnot, dif_pos hj']
        have hg_step : ∀ (j : Fin m) (hj1 : j.val + 1 < m),
            g j ≤ g ⟨j.val + 1, hj1⟩ ∧
              (j ∈ T → (g j).val < (g ⟨j.val + 1, hj1⟩).val) := by
          intro j hj1
          let j1 : Fin m := ⟨j.val + 1, hj1⟩
          by_cases hjTc : j ∈ Tc
          · by_cases hj1Tc : j1 ∈ Tc
            · have hnotT : j ∉ T := (mem_sdiff.mp hjTc).2
              refine ⟨?_, fun h => absurd h hnotT⟩
              have hr_le : idxOf j hjTc ≤ idxOf j1 hj1Tc := by
                refine e.le_iff_le.mp ?_
                rw [he_idxOf j hjTc, he_idxOf j1 hj1Tc]
                exact Fin.le_def.mpr (by dsimp [j1]; omega)
              have hs_eq : shiftCnt T j1 = shiftCnt T j := by
                unfold shiftCnt
                congr 1
                ext x
                simp only [mem_filter, Fin.lt_def, j1]
                constructor
                · rintro ⟨hxT, hxlt⟩
                  have hne : x.val ≠ j.val := fun h => hnotT (Fin.ext h ▸ hxT)
                  exact ⟨hxT, by omega⟩
                · rintro ⟨hxT, hxlt⟩
                  exact ⟨hxT, by omega⟩
              exact Fin.le_def.mpr (by
                rw [hg_Tc j hjTc, hg_Tc j1 hj1Tc, hs_eq]
                have := Fin.le_def.mp (f'.2.1 hr_le)
                omega)
            · have hj1T : j1 ∈ T := by
                by_contra hnot
                exact hj1Tc (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
              have hpred : (⟨j1.val - 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp [j1])
              have heq := hg_T j1 hj1T
              rw [hpred] at heq
              refine ⟨le_of_eq heq.symm, fun h => absurd h (mem_sdiff.mp hjTc).2⟩
          · have hjT : j ∈ T := by
              by_contra hnot
              exact hjTc (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
            have hj1Tc : j1 ∈ Tc :=
              mem_sdiff.mpr ⟨mem_univ _, succ_not_mem_of_odd T hodd hjT hj1⟩
            let j0 : Fin m := ⟨j.val - 1, by omega⟩
            have hj0Tc : j0 ∈ Tc :=
              mem_sdiff.mpr ⟨mem_univ _, pred_not_mem_of_odd T hodd hjT⟩
            have hj_pos : 0 < j.val := by have := hodd j hjT; omega
            have hr_le : idxOf j0 hj0Tc ≤ idxOf j1 hj1Tc := by
              refine e.le_iff_le.mp ?_
              rw [he_idxOf j0 hj0Tc, he_idxOf j1 hj1Tc]
              exact Fin.le_def.mpr (by dsimp [j0, j1]; omega)
            have hs_succ : shiftCnt T j1 = shiftCnt T j0 + 1 := by
              have hfilt : T.filter (· < j1) = insert j (T.filter (· < j0)) := by
                ext x
                simp only [mem_filter, mem_insert, Fin.lt_def, Fin.ext_iff, j0, j1]
                constructor
                · rintro ⟨hxT, hxlt⟩
                  by_cases hxj : x.val < j.val - 1
                  · exact Or.inr ⟨hxT, hxj⟩
                  · left
                    have hne0 : x.val ≠ j.val - 1 := fun h =>
                      (mem_sdiff.mp hj0Tc).2
                        (by have : x = j0 := Fin.ext (show x.val = j0.val by dsimp [j0]; exact h)
                            rwa [← this])
                    omega
                · rintro (h | ⟨hxT, hxlt⟩)
                  · have hxj : x = j := Fin.ext h
                    rw [hxj]
                    exact ⟨hjT, by omega⟩
                  · exact ⟨hxT, by omega⟩
              unfold shiftCnt
              rw [hfilt, card_insert_of_notMem]
              intro hmem
              have hlt := Fin.lt_def.mp (mem_filter.mp hmem).2
              dsimp [j0] at hlt
              omega
            have hstrict : (g j).val < (g j1).val := by
              rw [hg_T j hjT, hg_Tc j0 hj0Tc, hg_Tc j1 hj1Tc, hs_succ]
              have := Fin.le_def.mp (f'.2.1 hr_le)
              omega
            exact ⟨Fin.le_def.mpr (le_of_lt hstrict), fun _ => hstrict⟩
        have hg_mono : Monotone g := fin_monotone_of_step g fun j hj1 => (hg_step j hj1).1
        have hg_le : ∀ j : Fin m, g j ≤ j := fun j => by
          by_cases hj : j ∈ Tc
          · have hle := Fin.le_def.mp (f'.2.2 (idxOf j hj))
            have hpos : (e (idxOf j hj)).val = (idxOf j hj).val + shiftCnt T (e (idxOf j hj)) :=
              shiftCnt_add_idx T Tc rfl (idxOf j hj)
            rw [he_idxOf j hj] at hpos
            exact Fin.le_def.mpr (by rw [hg_Tc j hj]; omega)
          · have hjT : j ∈ T := by
              by_contra hnot
              exact hj (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
            let j0 : Fin m := ⟨j.val - 1, by omega⟩
            have hj0 : j0 ∈ Tc :=
              mem_sdiff.mpr ⟨mem_univ _, pred_not_mem_of_odd T hodd hjT⟩
            have hle := Fin.le_def.mp (f'.2.2 (idxOf j0 hj0))
            have hpos : (e (idxOf j0 hj0)).val = (idxOf j0 hj0).val + shiftCnt T (e (idxOf j0 hj0)) :=
              shiftCnt_add_idx T Tc rfl (idxOf j0 hj0)
            rw [he_idxOf j0 hj0] at hpos
            have hj0_val : j0.val = j.val - 1 := rfl
            exact Fin.le_def.mpr (by rw [hg_T j hjT, hg_Tc j0 hj0]; omega)
        have hg_bad : ∀ (t : Fin m) (ht : t ∈ T),
            isBadDSeqAt ⟨g, hg_mono, hg_le⟩ t (by have := hodd t ht; omega) := by
          intro t ht
          refine ⟨(hg_T t ht).symm, ?_⟩
          unfold fExt
          split_ifs with ht1
          · exact (hg_step t ht1).2 ht
          · exact (g t).isLt
        ⟨⟨g, hg_mono, hg_le⟩, hg_bad⟩
      left_inv := fun ⟨f, hbad⟩ => by
        apply Subtype.ext
        apply Subtype.ext
        funext j
        apply Fin.ext
        dsimp only
        split_ifs with hj
        · dsimp only
          have heq := he_idxOf j hj
          have hge := (hstep_fwd f hbad (idxOf j hj)).1
          rw [heq] at hge ⊢
          omega
        · dsimp only
          have hjT : j ∈ T := by
            by_contra hnot
            exact hj (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
          let j' : Fin m := ⟨j.val - 1, by omega⟩
          have hj' : j' ∈ Tc :=
            mem_sdiff.mpr ⟨mem_univ _, pred_not_mem_of_odd T hodd hjT⟩
          have heq := he_idxOf j' hj'
          have hge := (hstep_fwd f hbad (idxOf j' hj')).1
          rw [heq] at hge
          have hfj := (hbad j hjT).1
          change (f.1 (e (idxOf j' hj'))).val - shiftCnt T (e (idxOf j' hj')) + shiftCnt T j' =
            (f.1 j).val
          rw [heq]
          rw [hfj] at hge ⊢
          omega
      right_inv := fun f' => by
        apply Subtype.ext
        funext r
        apply Fin.ext
        dsimp only
        rw [dif_pos (he_mem r)]
        dsimp only
        rw [hidxOf_e r]
        omega }

end DeleteOdd

/-! ### Part 5: Inclusion-exclusion and final reindexing -/

lemma card_bad_subset (n : ℕ) (S : Finset (Fin n)) :
    Fintype.card { π : Perm123 (2 * n) // ∀ c ∈ S, isBadPerm π c } = catalan (2 * n - S.card) := by
  let T : Finset (Fin (2 * n)) := S.image badOddIdx
  have hodd : ∀ t ∈ T, t.val % 2 = 1 := by
    intro t ht
    obtain ⟨c, _, rfl⟩ := mem_image.mp ht
    exact badOddIdx_mod c
  have hcardT : T.card = S.card := card_image_of_injective S badOddIdx_injective
  have hcardTc : (univ \ T).card = 2 * n - S.card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hcardT]
  have heq1 : { π : Perm123 (2 * n) // ∀ c ∈ S, isBadPerm π c } ≃
      { f : DSeq (2 * n) // ∀ (t : Fin (2 * n)) (ht : t ∈ T),
          isBadDSeqAt f t (by have := hodd t ht; omega) } :=
    Equiv.subtypeEquiv (permEquivDSeq (2 * n)) fun π => by
      constructor
      · intro h t ht
        obtain ⟨c, hcS, rfl⟩ := mem_image.mp ht
        exact (isBadPerm_iff_dseq π c).mp (h c hcS)
      · intro h c hcS
        exact (isBadPerm_iff_dseq π c).mpr
          (h (badOddIdx c) (mem_image.mpr ⟨c, hcS, rfl⟩))
  rw [Fintype.card_congr heq1, Fintype.card_congr (deleteOddEquiv T hodd), card_dseq, hcardTc]

lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ S ∈ A.powerset, (-1 : ℤ) ^ S.card = if A = ∅ then 1 else 0 := by
  by_cases hA : A = ∅
  · subst hA; simp
  · rw [if_neg hA]
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hA
    have hsplit : A.powerset =
        (A.erase a).powerset ∪ ((A.erase a).powerset.image (insert a)) := by
      ext S
      simp only [mem_powerset, mem_union, mem_image]
      constructor
      · intro hSA
        by_cases haS : a ∈ S
        · right
          refine ⟨S.erase a, fun x hx => mem_erase.mpr
            ⟨(mem_erase.mp hx).1, hSA (mem_erase.mp hx).2⟩,
            insert_erase haS⟩
        · left
          exact fun x hx => mem_erase.mpr ⟨fun h => haS (h ▸ hx), hSA hx⟩
      · rintro (h | ⟨T, hT, rfl⟩)
        · exact h.trans (erase_subset a A)
        · exact insert_subset_iff.mpr ⟨ha, hT.trans (erase_subset a A)⟩
    have hdisj : Disjoint (A.erase a).powerset ((A.erase a).powerset.image (insert a)) := by
      rw [disjoint_left]
      intro S h1 h2
      obtain ⟨T, _, rfl⟩ := mem_image.mp h2
      have h1' := mem_powerset.mp h1 (mem_insert_self a T)
      exact (mem_erase.mp h1').1 rfl
    rw [hsplit, sum_union hdisj, sum_image]
    · rw [← sum_add_distrib]
      refine sum_eq_zero fun T hT => ?_
      have haT : a ∉ T := fun h => (mem_erase.mp (mem_powerset.mp hT h)).1 rfl
      rw [card_insert_of_notMem haT, pow_succ]
      ring
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : a ∉ T₁ := fun h => (mem_erase.mp (mem_powerset.mp hT₁ h)).1 rfl
      have h2 : a ∉ T₂ := fun h => (mem_erase.mp (mem_powerset.mp hT₂ h)).1 rfl
      have := congrArg (fun S => S.erase a) heq
      simpa [erase_insert h1, erase_insert h2] using this

theorem H1_proof : OMA.R_oeis_a220097_R1.H1 := by
  intro n
  have ha_card : a n = Fintype.card (Word123 n) := by
    unfold a Word123 Avoids123
    rw [Fintype.card_subtype]
  have h1 : a n = Fintype.card { π : Perm123 (2 * n) // ∀ c : Fin n, ¬ isBadPerm π c } := by
    rw [ha_card, Fintype.card_congr (wordEquivPerm n)]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun π => ?_)
    refine forall_congr' fun c => ?_
    unfold isBadPerm
    constructor
    · intro h; exact not_lt_of_gt h
    · intro h
      exact lt_of_le_of_ne (le_of_not_gt h) fun heq =>
        (evenFin_ne_oddFin c).symm (π.1.symm.injective heq)
  -- Inclusion-exclusion over `S : Finset (Fin n)`
  have hie : (a n : ℤ) =
      ∑ S : Finset (Fin n),
        (-1 : ℤ) ^ S.card * (Fintype.card { π : Perm123 (2 * n) // ∀ c ∈ S, isBadPerm π c } : ℤ) := by
    rw [h1, Fintype.card_subtype]
    have hstep1 : ((univ.filter fun π : Perm123 (2 * n) => ∀ c : Fin n, ¬ isBadPerm π c).card : ℤ) =
        ∑ π : Perm123 (2 * n),
          ∑ S ∈ (univ.filter fun c : Fin n => isBadPerm π c).powerset, (-1 : ℤ) ^ S.card := by
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun π _ => ?_
      rw [sum_powerset_neg_one_pow]
      have hiff : (univ.filter fun c : Fin n => isBadPerm π c) = ∅ ↔
          ∀ c : Fin n, ¬ isBadPerm π c := by
        simp [filter_eq_empty_iff]
      simp only [hiff]
      split_ifs <;> rfl
    rw [hstep1]
    have hstep2 :
        ∑ π : Perm123 (2 * n),
          ∑ S ∈ (univ.filter fun c : Fin n => isBadPerm π c).powerset, (-1 : ℤ) ^ S.card =
        ∑ π : Perm123 (2 * n),
          ∑ S : Finset (Fin n), if ∀ c ∈ S, isBadPerm π c then (-1 : ℤ) ^ S.card else 0 := by
      refine sum_congr rfl fun π _ => ?_
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext S
      simp [subset_iff]
    rw [hstep2, sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, Fintype.card_subtype]
  rw [hie]
  simp_rw [card_bad_subset]
  -- Group by cardinality `k = S.card`
  have hgroup :
      ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card * (catalan (2 * n - S.card) : ℤ) =
      ∑ k ∈ range (n + 1),
        (-1 : ℤ) ^ k * (n.choose k : ℤ) * (catalan (2 * n - k) : ℤ) := by
    have hfib := sum_fiberwise_of_maps_to
      (s := (univ : Finset (Finset (Fin n))))
      (t := range (n + 1))
      (g := card)
      (f := fun S => (-1 : ℤ) ^ S.card * (catalan (2 * n - S.card) : ℤ))
      (fun S _ => mem_range.mpr (Nat.lt_succ_of_le (by
        simpa using card_le_univ S)))
    rw [← hfib]
    refine sum_congr rfl fun k hk => ?_
    have hconst : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = k),
        (-1 : ℤ) ^ S.card * (catalan (2 * n - S.card) : ℤ) =
        ∑ _S ∈ univ.filter (fun S : Finset (Fin n) => S.card = k),
          (-1 : ℤ) ^ k * (catalan (2 * n - k) : ℤ) :=
      sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]
    rw [hconst, sum_const, nsmul_eq_mul]
    have hcard_k : (univ.filter (fun S : Finset (Fin n) => S.card = k)).card = n.choose k := by
      have : (univ.filter (fun S : Finset (Fin n) => S.card = k)) =
          powersetCard k (univ : Finset (Fin n)) := by
        ext S; simp [mem_powersetCard]
      rw [this, card_powersetCard, card_univ, Fintype.card_fin]
    rw [hcard_k]
    ring
  rw [hgroup]
  -- Reflect `k = n - j`
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hsub : n + 1 - 1 - j = n - j := by omega
  have h2n : 2 * n - (n - j) = n + j := by omega
  rw [hsub, Nat.choose_symm hjle, h2n]

end OMA.P_oeis_a220097_R1_H1

theorem OMA.solution : OMA.R_oeis_a220097_R1.H1 :=
  OMA.P_oeis_a220097_R1_H1.H1_proof
