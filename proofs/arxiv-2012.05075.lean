import OMAStatements.S_arxiv_2012_05075

-- Problem: Quasi-ordinarization transform of a numerical semigroup (arXiv:2012.05075),
-- Lemmas 1, 4 and 5.
-- Credit: @marcusbuffett
--
-- Write m, g, F, f for the multiplicity, genus, Frobenius and sub-Frobenius numbers.
-- Every gap is at most F and F + 1 <= 2 g (x and F - x are never both in S). If S is neither
-- ordinary nor quasi-ordinary then 1 <= m < g, f >= g (the g - 1 gaps other than F lie in
-- [1, f] minus m) and F - m is a gap other than F, so F <= f + m. Hence f + s > F for every
-- non-zero s in S other than m and 2 f > F, which makes S u {f} \ {m} closed under addition;
-- its gaps are those of S with f replaced by m. The transform removes exactly the element m
-- from the non-zero non-gaps at most g - 1, keeps the gap F > g (so the result is not
-- ordinary), and a non-ordinary semigroup is quasi-ordinary exactly when no non-zero non-gap is
-- at most g - 1. Iterating gives Lemma 4. For Lemma 5, if L is the largest non-zero non-gap at
-- most g - 1, the q elements L + a are new non-gaps in [1, 2 g - 1], which holds only g - 1
-- non-gaps, so 2 q <= g - 1; the semigroup <2, 2 g + 1> attains the bound.

namespace OMA.P_arxiv_2012_05075
open OMA.S_arxiv_2012_05075
open Classical

/-- Non-zero non-gaps that are at most `g - 1`. -/
noncomputable def small (S : Set ℕ) : Finset ℕ :=
  (Finset.Icc 1 (genus S - 1)).filter (· ∈ S)

lemma small_eq (S : Set ℕ) :
    {s | s ∈ S ∧ 0 < s ∧ s ≤ genus S - 1}.ncard = (small S).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [small, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h3⟩, h1⟩
  · rintro ⟨⟨h2, h3⟩, h1⟩; exact ⟨h1, h2, h3⟩

section basic
variable {S : Set ℕ} (hS : IsNumericalSemigroup S)
include hS

lemma exists_pos : ∃ s, s ∈ S ∧ 0 < s := by
  obtain ⟨N, hN⟩ := hS.2.2.bddAbove
  refine ⟨N + 1, ?_, by omega⟩
  by_contra h
  have := hN (show N + 1 ∈ Sᶜ from h)
  omega

lemma mult_mem : multiplicity S ∈ S ∧ 0 < multiplicity S :=
  Nat.sInf_mem (exists_pos hS)

lemma mult_le {s : ℕ} (hs : s ∈ S) (hpos : 0 < s) : multiplicity S ≤ s :=
  Nat.sInf_le ⟨hs, hpos⟩

lemma not_mem_of_lt_mult {x : ℕ} (h0 : 0 < x) (hx : x < multiplicity S) : x ∉ S := by
  intro h
  have := mult_le hS h h0
  omega

lemma Icc_subset_gaps : Set.Icc 1 (multiplicity S - 1) ⊆ Sᶜ := by
  intro x hx
  simp only [Set.mem_Icc] at hx
  have := (mult_mem hS).2
  exact not_mem_of_lt_mult hS (by omega) (by omega)

lemma mult_le_genus_succ : multiplicity S ≤ genus S + 1 := by
  have h := Set.ncard_le_ncard (Icc_subset_gaps hS) hS.2.2
  rw [Set.ncard_Icc_nat] at h
  unfold genus
  omega

lemma le_frob {x : ℕ} (hx : x ∉ S) : x ≤ frobenius S :=
  le_csSup hS.2.2.bddAbove hx

lemma frob_mem (hg : 1 ≤ genus S) : frobenius S ∉ S := by
  have hne : (Sᶜ).Nonempty := Set.nonempty_of_ncard_ne_zero (by unfold genus at hg; omega)
  exact Nat.sSup_mem hne hS.2.2.bddAbove

lemma zero_mem : (0 : ℕ) ∈ S := hS.1

lemma gaps_subset_Icc : Sᶜ ⊆ Set.Icc 1 (frobenius S) := by
  intro x hx
  refine ⟨?_, le_frob hS hx⟩
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; exact absurd hS.1 hx
  · exact h

lemma genus_le_frob : genus S ≤ frobenius S := by
  have h := Set.ncard_le_ncard (gaps_subset_Icc hS) (Set.finite_Icc _ _)
  rw [Set.ncard_Icc_nat] at h
  unfold genus
  omega

lemma frob_le (hg : 1 ≤ genus S) : frobenius S + 1 ≤ 2 * genus S := by
  set F := frobenius S
  set T := Finset.range (F + 1)
  have hgap : Sᶜ = ↑(T.filter (· ∉ S)) := by
    ext x
    simp only [Set.mem_compl_iff, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, T]
    constructor
    · intro hx; exact ⟨by have := le_frob hS hx; omega, hx⟩
    · rintro ⟨_, hx⟩; exact hx
  have hg' : genus S = (T.filter (· ∉ S)).card := by
    unfold genus; rw [hgap, Set.ncard_coe_finset]
  have hinj : (T.filter (· ∈ S)).card ≤ (T.filter (· ∉ S)).card := by
    apply Finset.card_le_card_of_injOn (fun x => F - x)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, T] at hx ⊢
      refine ⟨by omega, ?_⟩
      intro h
      have := hS.2.1 _ hx.2 _ h
      rw [show x + (F - x) = F by omega] at this
      exact frob_mem hS hg this
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, T] at hx hy
      simp only at hxy
      omega
  have := Finset.card_filter_add_card_filter_not (s := T) (· ∈ S)
  simp only [T, Finset.card_range] at this hinj hg'
  omega

lemma not_ordinary_of_gap {x : ℕ} (hx : x ∉ S) (hlt : genus S < x) : ¬ IsOrdinary S := by
  intro ho
  unfold IsOrdinary at ho
  have hsub := Icc_subset_gaps hS
  rw [ho, Nat.add_sub_cancel] at hsub
  have hc : (Sᶜ).ncard ≤ (Set.Icc 1 (genus S)).ncard := by
    rw [Set.ncard_Icc_nat]; unfold genus; omega
  have heq := Set.eq_of_subset_of_ncard_le hsub hc hS.2.2
  have : x ∈ Set.Icc 1 (genus S) := heq ▸ hx
  exact absurd this.2 (by omega)

lemma qo_iff (hno : ¬ IsOrdinary S) : IsQuasiOrdinary S ↔ (small S).card = 0 := by
  have h1 := mult_le_genus_succ hS
  have h2 := mult_mem hS
  unfold IsOrdinary at hno
  unfold IsQuasiOrdinary
  rw [Finset.card_eq_zero, small, Finset.filter_eq_empty_iff]
  constructor
  · intro hq x hx hxS
    simp only [Finset.mem_Icc] at hx
    have := mult_le hS hxS (by omega)
    omega
  · intro h
    by_contra hne
    have := h (x := multiplicity S) (by simp only [Finset.mem_Icc]; omega)
    exact this h2.1

end basic

section step
variable {S : Set ℕ} (hS : IsNumericalSemigroup S) (hno : ¬ IsOrdinary S)
  (hnq : ¬ IsQuasiOrdinary S)
include hS hno hnq

lemma mult_lt : multiplicity S < genus S := by
  have := mult_le_genus_succ hS
  unfold IsOrdinary at hno; unfold IsQuasiOrdinary at hnq
  omega

lemma subFrob_spec :
    subFrobenius S ∉ S ∧ subFrobenius S ≠ frobenius S ∧
      (∀ x, x ∉ S → x ≠ frobenius S → x ≤ subFrobenius S) := by
  have hm := mult_lt hS hno hnq
  have hm0 := (mult_mem hS).2
  have hg : 1 ≤ genus S := by omega
  have hc : (insert (frobenius S) S)ᶜ = Sᶜ \ {frobenius S} := by
    ext x; simp [not_or, and_comm]
  have hfin : ((insert (frobenius S) S)ᶜ).Finite := by
    rw [hc]; exact hS.2.2.diff
  have hcard : ((insert (frobenius S) S)ᶜ).ncard = genus S - 1 := by
    rw [hc, Set.ncard_sdiff_singleton_of_mem (frob_mem hS hg)]; rfl
  have hne : ((insert (frobenius S) S)ᶜ).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  have hmem := Nat.sSup_mem hne hfin.bddAbove
  have hmem' : subFrobenius S ∈ (insert (frobenius S) S)ᶜ := hmem
  rw [hc] at hmem'
  refine ⟨hmem'.1, hmem'.2, fun x hx hxF => ?_⟩
  have : x ∈ (insert (frobenius S) S)ᶜ := by rw [hc]; exact ⟨hx, hxF⟩
  exact le_csSup hfin.bddAbove this

lemma subFrob_ge : genus S ≤ subFrobenius S := by
  obtain ⟨hf1, hf2, hf3⟩ := subFrob_spec hS hno hnq
  have hm := mult_lt hS hno hnq
  have hm0 := (mult_mem hS).2
  have hg : 1 ≤ genus S := by omega
  have hsub : Sᶜ \ {frobenius S} ⊆ Set.Icc 1 (subFrobenius S) := by
    intro x ⟨hx, hxF⟩
    exact ⟨((gaps_subset_Icc hS) hx).1, hf3 x hx hxF⟩
  have hc := Set.ncard_le_ncard hsub (Set.finite_Icc _ _)
  rw [Set.ncard_Icc_nat, Set.ncard_sdiff_singleton_of_mem (frob_mem hS hg)] at hc
  have hc' : genus S - 1 ≤ subFrobenius S := by unfold genus; omega
  -- m ≤ f, and m is not a gap, so the bound improves by one
  have hmf : multiplicity S ≤ subFrobenius S := by omega
  have hsub2 : Sᶜ \ {frobenius S} ⊆ Set.Icc 1 (subFrobenius S) \ {multiplicity S} := by
    intro x hx
    refine ⟨hsub hx, ?_⟩
    rintro rfl
    exact hx.1 (mult_mem hS).1
  have hc2 := Set.ncard_le_ncard hsub2 ((Set.finite_Icc _ _).diff)
  rw [Set.ncard_sdiff_singleton_of_mem (show multiplicity S ∈ Set.Icc 1 (subFrobenius S) from
      ⟨by omega, hmf⟩), Set.ncard_Icc_nat, Set.ncard_sdiff_singleton_of_mem (frob_mem hS hg)]
    at hc2
  have : genus S = Sᶜ.ncard := rfl
  omega

lemma frob_le_subFrob_add_mult : frobenius S ≤ subFrobenius S + multiplicity S := by
  obtain ⟨hf1, hf2, hf3⟩ := subFrob_spec hS hno hnq
  have hm := mult_lt hS hno hnq
  have hm0 := (mult_mem hS).2
  have hgF := genus_le_frob hS
  have hg : 1 ≤ genus S := by omega
  have : frobenius S - multiplicity S ∉ S := by
    intro h
    have := hS.2.1 _ h _ (mult_mem hS).1
    rw [show frobenius S - multiplicity S + multiplicity S = frobenius S by omega] at this
    exact frob_mem hS hg this
  have := hf3 _ this (by omega)
  omega

lemma step :
    IsNumericalSemigroup (insert (subFrobenius S) (S \ {multiplicity S})) ∧
      genus (insert (subFrobenius S) (S \ {multiplicity S})) = genus S ∧
      ¬ IsOrdinary (insert (subFrobenius S) (S \ {multiplicity S})) ∧
      (small (insert (subFrobenius S) (S \ {multiplicity S}))).card + 1 = (small S).card := by
  obtain ⟨hf1, hf2, hf3⟩ := subFrob_spec hS hno hnq
  have hfg := subFrob_ge hS hno hnq
  have hFm := frob_le_subFrob_add_mult hS hno hnq
  have hm := mult_lt hS hno hnq
  have hmS := (mult_mem hS).1
  have hm0 := (mult_mem hS).2
  have hg : 1 ≤ genus S := by omega
  have hF2 := frob_le hS hg
  have hFS := frob_mem hS hg
  set f := subFrobenius S
  set m := multiplicity S
  set F := frobenius S
  set S' := insert f (S \ {m}) with hS'
  have hfF : f < F := lt_of_le_of_ne (le_frob hS hf1) hf2
  have hbig : ∀ x, F < x → x ∈ S := by
    intro x hx; by_contra h; have := le_frob hS h; omega
  -- membership in S' away from f
  have hmemS' : ∀ x, x ≠ f → (x ∈ S' ↔ x ∈ S ∧ x ≠ m) := by
    intro x hx
    simp [hS', hx]
  have hcompl : S'ᶜ = insert m (Sᶜ \ {f}) := by
    ext x
    by_cases hx : x = f
    · subst hx
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
      constructor
      · intro h; exact absurd (Set.mem_insert _ _) h
      · rintro (h | ⟨_, h⟩)
        · exact absurd (h ▸ hmS) hf1
        · exact absurd trivial h
    · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff,
        hmemS' x hx]
      constructor
      · intro h
        by_cases hxm : x = m
        · exact Or.inl hxm
        · exact Or.inr ⟨fun h' => h ⟨h', hxm⟩, hx⟩
      · rintro (h | ⟨h, _⟩)
        · exact fun h' => h'.2 h
        · exact fun h' => h h'.1
  have hnum : IsNumericalSemigroup S' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hmemS' 0 (by omega)]; exact ⟨hS.1, by omega⟩
    · intro a ha b hb
      have key : ∀ a b, a ∈ S' → b ∈ S' → a ≠ f → a + b ∈ S' := by
        intro a b ha hb haf
        rw [hmemS' a haf] at ha
        by_cases hbf : b = f
        · subst hbf
          rcases Nat.eq_zero_or_pos a with h0 | h0
          · subst h0; simpa using hb
          · have : m < a := lt_of_le_of_ne (mult_le hS ha.1 h0) (Ne.symm ha.2)
            rw [hmemS' _ (by omega)]
            exact ⟨hbig _ (by omega), by omega⟩
        · rw [hmemS' b hbf] at hb
          rcases Nat.eq_zero_or_pos a with h0 | h0
          · subst h0; rw [zero_add, hmemS' b hbf]; exact hb
          · have : m < a := lt_of_le_of_ne (mult_le hS ha.1 h0) (Ne.symm ha.2)
            by_cases hab : a + b = f
            · rw [hab]; exact Set.mem_insert _ _
            · rw [hmemS' _ hab]; exact ⟨hS.2.1 _ ha.1 _ hb.1, by omega⟩
      by_cases haf : a = f
      · by_cases hbf : b = f
        · subst haf; subst hbf
          rw [hmemS' _ (by omega)]
          exact ⟨hbig _ (by omega), by omega⟩
        · rw [add_comm]; exact key b a hb ha hbf
      · exact key a b ha hb haf
    · rw [hcompl]; exact (hS.2.2.diff).insert m
  have hgen : genus S' = genus S := by
    unfold genus
    rw [hcompl, Set.ncard_insert_of_notMem (fun h => h.1 hmS) (hS.2.2.diff),
      Set.ncard_sdiff_singleton_of_mem hf1]
    unfold genus at hg
    omega
  refine ⟨hnum, hgen, ?_, ?_⟩
  · apply not_ordinary_of_gap hnum (x := F)
    · rw [hmemS' F (by omega)]; exact fun h => hFS h.1
    · rw [hgen]; omega
  · have : small S' = (small S).erase m := by
      ext x
      simp only [small, hgen, Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hxS⟩
        rw [hmemS' x (by omega)] at hxS
        exact ⟨hxS.2, hx, hxS.1⟩
      · rintro ⟨hxm, hx, hxS⟩
        rw [hmemS' x (by omega)]
        exact ⟨hx, hxS, hxm⟩
    rw [this, Finset.card_erase_of_mem]
    · have : m ∈ small S := by
        simp only [small, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, hmS⟩
      have := Finset.card_pos.mpr ⟨m, this⟩
      omega
    · simp only [small, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, hmS⟩

end step

lemma iter {S : Set ℕ} (hS : IsNumericalSemigroup S) (hno : ¬ IsOrdinary S) :
    ∀ k, k ≤ (small S).card →
      IsNumericalSemigroup (quasiOrdinarization^[k] S) ∧ ¬ IsOrdinary (quasiOrdinarization^[k] S) ∧
        (small (quasiOrdinarization^[k] S)).card + k = (small S).card := by
  intro k
  induction k with
  | zero => intro _; exact ⟨hS, hno, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hnq : ¬ IsQuasiOrdinary (quasiOrdinarization^[k] S) := by
      rw [qo_iff h1 h2]; omega
    rw [Function.iterate_succ_apply', quasiOrdinarization, if_pos ⟨h2, hnq⟩]
    obtain ⟨s1, -, s3, s4⟩ := step h1 h2 hnq
    exact ⟨s1, s3, by omega⟩

lemma qnum_eq {S : Set ℕ} (hS : IsNumericalSemigroup S) (hno : ¬ IsOrdinary S) :
    quasiOrdinarizationNumber S = (small S).card := by
  unfold quasiOrdinarizationNumber
  have hmem : (small S).card ∈ {k | IsQuasiOrdinary (quasiOrdinarization^[k] S)} := by
    obtain ⟨h1, h2, h3⟩ := iter hS hno _ le_rfl
    show IsQuasiOrdinary _
    rw [qo_iff h1 h2]; omega
  apply le_antisymm (Nat.sInf_le hmem)
  by_contra hlt
  push Not at hlt
  have hin := Nat.sInf_mem ⟨_, hmem⟩
  obtain ⟨h1, h2, h3⟩ := iter hS hno _ hlt.le
  have hq : IsQuasiOrdinary
      (quasiOrdinarization^[sInf {k | IsQuasiOrdinary (quasiOrdinarization^[k] S)}] S) := hin
  rw [qo_iff h1 h2] at hq
  omega

lemma small_le {S : Set ℕ} (hS : IsNumericalSemigroup S) :
    (small S).card ≤ (genus S - 1) / 2 := by
  rcases Nat.eq_zero_or_pos (small S).card with h0 | hpos
  · omega
  have hne : (small S).Nonempty := Finset.card_pos.mp hpos
  have hg : 1 ≤ genus S := by
    obtain ⟨x, hx⟩ := hne
    simp only [small, Finset.mem_filter, Finset.mem_Icc] at hx
    omega
  have hF := frob_le hS hg
  set L := (small S).max' hne
  have hL : L ∈ small S := Finset.max'_mem _ _
  have hLS : L ∈ S := (Finset.mem_filter.mp hL).2
  have hLle : L ≤ genus S - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL).1).2
  set B := (small S).image (L + ·)
  have hBcard : B.card = (small S).card :=
    Finset.card_image_of_injective _ (fun a b h => by simpa using h)
  have hdisj : Disjoint (small S) B := by
    rw [Finset.disjoint_left]
    intro x hx hxB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxB
    have h1 := Finset.le_max' _ _ hx
    have h2 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    omega
  have hsub : small S ∪ B ⊆ (Finset.Icc 1 (2 * genus S - 1)).filter (· ∈ S) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_Icc] at h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h2⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
      rw [Finset.mem_Icc] at h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hS.2.1 _ hLS _ h2⟩
  have hgap : Sᶜ = ↑((Finset.Icc 1 (2 * genus S - 1)).filter (· ∉ S)) := by
    ext x
    simp only [Set.mem_compl_iff, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq]
    constructor
    · intro hx
      have := (gaps_subset_Icc hS) hx
      exact ⟨⟨this.1, by have := this.2; omega⟩, hx⟩
    · rintro ⟨_, hx⟩; exact hx
  have hgc0 := congrArg Set.ncard hgap
  rw [Set.ncard_coe_finset] at hgc0
  have hgc : genus S = ((Finset.Icc 1 (2 * genus S - 1)).filter (· ∉ S)).card := hgc0
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (2 * genus S - 1)) (· ∈ S)
  rw [Nat.card_Icc] at htot
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hBcard] at h1
  omega

/-- The hyperelliptic semigroup `⟨2, 2 g + 1⟩`. -/
def hyp (g : ℕ) : Set ℕ := {n | Even n ∨ 2 * g ≤ n}

lemma hyp_num (g : ℕ) : IsNumericalSemigroup (hyp g) := by
  refine ⟨Or.inl ⟨0, rfl⟩, ?_, ?_⟩
  · rintro a (ha | ha) b (hb | hb)
    · exact Or.inl (ha.add hb)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  · apply (Set.finite_Iio (2 * g)).subset
    intro x hx
    simp only [hyp, Set.mem_compl_iff, Set.mem_setOf_eq, not_or] at hx
    simp only [Set.mem_Iio]; omega

lemma hyp_genus (g : ℕ) : genus (hyp g) = g := by
  have : (hyp g)ᶜ = ↑((Finset.range g).image (fun k => 2 * k + 1)) := by
    ext x
    simp only [hyp, Set.mem_compl_iff, Set.mem_setOf_eq, not_or, Finset.coe_image,
      Finset.coe_range, Set.mem_image, Set.mem_Iio, Nat.not_even_iff_odd]
    constructor
    · rintro ⟨⟨k, rfl⟩, h⟩; exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, rfl⟩, by omega⟩
  unfold genus
  rw [this, Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun a b h => by
    omega), Finset.card_range]

lemma hyp_small (g : ℕ) : (small (hyp g)).card = (g - 1) / 2 := by
  have : small (hyp g) = (Finset.range ((g - 1) / 2)).image (fun k => 2 * k + 2) := by
    ext x
    rw [small, hyp_genus]
    simp only [hyp, Finset.mem_filter, Finset.mem_Icc, Set.mem_setOf_eq,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨r, hr⟩ | h⟩
      · exact ⟨r - 1, by omega, by omega⟩
      · omega
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨by omega, by omega⟩, Or.inl ⟨k + 1, by ring⟩⟩
  rw [this, Finset.card_image_of_injective _ (fun a b h => by omega),
    Finset.card_range]

theorem main_proof : type_of% @OMA.S_arxiv_2012_05075.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS hno hnq
    obtain ⟨h1, h2, -, -⟩ := step hS hno hnq
    exact ⟨h1, h2⟩
  · intro S hS hno
    rw [qnum_eq hS hno, small_eq]
  · intro S hS hno
    rw [qnum_eq hS hno]
    exact small_le hS
  · intro g hg
    refine ⟨hyp g, hyp_num g, ?_, hyp_genus g, ?_⟩
    · apply not_ordinary_of_gap (hyp_num g) (x := 2 * g - 1)
      · simp only [hyp, Set.mem_setOf_eq, not_or]
        refine ⟨?_, by omega⟩
        rw [Nat.not_even_iff_odd]
        exact ⟨g - 1, by omega⟩
      · rw [hyp_genus]; omega
    · rw [qnum_eq (hyp_num g) ?_, hyp_small]
      apply not_ordinary_of_gap (hyp_num g) (x := 2 * g - 1)
      · simp only [hyp, Set.mem_setOf_eq, not_or]
        refine ⟨?_, by omega⟩
        rw [Nat.not_even_iff_odd]
        exact ⟨g - 1, by omega⟩
      · rw [hyp_genus]; omega

end OMA.P_arxiv_2012_05075

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_05075.main :=
  OMA.P_arxiv_2012_05075.main_proof
