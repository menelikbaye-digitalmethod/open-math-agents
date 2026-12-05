import OMAStatements.S_oeis_a220097
import Mathlib

namespace OMA.S_oeis_a220097.Proof

open scoped BigOperators Classical
open Finset

/-!
## Part 1: Dyck functions and Catalan numbers

A Dyck function of size `m` is a monotone map `g : Fin m → Fin m` with `g k ≤ k`.
-/

private def Dyck (m : ℕ) : Finset (Fin m → Fin m) :=
  Finset.univ.filter fun g => Monotone g ∧ ∀ k : Fin m, g k ≤ k

private lemma card_dyck_zero : (Dyck 0).card = catalan 0 := by
  have h1 : Dyck 0 = Finset.univ := by
    ext g; simp only [Dyck, mem_filter, mem_univ, true_and, iff_true]
    exact ⟨fun a b _ => a.elim0, fun k => k.elim0⟩
  rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  simp [catalan]

private lemma card_dyck_succ (m : ℕ) :
    (Dyck (m + 1)).card = ∑ j ∈ Finset.range (m + 1), (Dyck j).card * (Dyck (m - j)).card := by
  -- Partition Dyck (m + 1) by the largest fixed point j : Fin (m + 1) with g j = j
  let maxFix (g : Fin (m + 1) → Fin (m + 1)) (hg : g ∈ Dyck (m + 1)) : Fin (m + 1) :=
    (Finset.univ.filter fun i : Fin (m + 1) => g i = i).max' (by
      refine ⟨⟨0, Nat.succ_pos m⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      have hle := (mem_filter.mp hg).2.2 ⟨0, Nat.succ_pos m⟩
      exact Fin.ext (Nat.eq_zero_of_le_zero hle))
  have hmaxFix_eq : ∀ g hg, g (maxFix g hg) = maxFix g hg := fun g hg =>
    (mem_filter.mp (Finset.max'_mem (Finset.univ.filter fun i : Fin (m + 1) => g i = i) _)).2
  have hmaxFix_gt : ∀ g hg (i : Fin (m + 1)), maxFix g hg < i → g i < i := by
    intro g hg i hi
    have hle := (mem_filter.mp hg).2.2 i
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hmem : i ∈ Finset.univ.filter (fun k : Fin (m + 1) => g k = k) :=
      mem_filter.mpr ⟨mem_univ _, heq⟩
    exact not_le_of_gt hi (Finset.le_max' _ i hmem)
  -- Express RHS as a sum over Sigma type
  have hrhs : ∑ j ∈ Finset.range (m + 1), (Dyck j).card * (Dyck (m - j)).card =
      ((Finset.univ : Finset (Fin (m + 1))).sigma fun j => (Dyck j.val) ×ˢ (Dyck (m - j.val))).card := by
    rw [Finset.card_sigma]
    simp_rw [Finset.card_product]
    rw [Fin.sum_univ_eq_sum_range (fun j => (Dyck j).card * (Dyck (m - j)).card)]
  rw [hrhs]
  refine Finset.card_bij
    (fun (g : Fin (m + 1) → Fin (m + 1)) (hg : g ∈ Dyck (m + 1)) =>
      let j := maxFix g hg
      ⟨j,
        (fun i : Fin j.val => ⟨(g ⟨i.val, by omega⟩).val,
          lt_of_le_of_lt ((mem_filter.mp hg).2.2 ⟨i.val, by omega⟩) i.isLt⟩,
         fun t : Fin (m - j.val) => ⟨(g ⟨j.val + 1 + t.val, by omega⟩).val - j.val, by
           have hlt := hmaxFix_gt g hg ⟨j.val + 1 + t.val, by omega⟩ (by
             change j.val < j.val + 1 + t.val; omega)
           change (g ⟨j.val + 1 + t.val, _⟩).val < j.val + 1 + t.val at hlt
           omega⟩)⟩)
    ?_ ?_ ?_
  · intro g hg
    have hmon := (mem_filter.mp hg).2.1
    have hle := (mem_filter.mp hg).2.2
    simp only [mem_sigma, mem_univ, mem_product, true_and, Dyck, mem_filter]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro a b hab
      exact hmon (show (⟨a.val, by omega⟩ : Fin (m + 1)) ≤ ⟨b.val, by omega⟩ from hab)
    · intro k; exact hle ⟨k.val, by omega⟩
    · intro a b hab
      change (g ⟨(maxFix g hg).val + 1 + a.val, _⟩).val - (maxFix g hg).val ≤
        (g ⟨(maxFix g hg).val + 1 + b.val, _⟩).val - (maxFix g hg).val
      exact Nat.sub_le_sub_right
        (hmon (show (⟨(maxFix g hg).val + 1 + a.val, by omega⟩ : Fin (m + 1)) ≤
          ⟨(maxFix g hg).val + 1 + b.val, by omega⟩ by
            show (maxFix g hg).val + 1 + a.val ≤ (maxFix g hg).val + 1 + b.val
            change a.val ≤ b.val at hab; omega)) _
    · intro t
      have hlt := hmaxFix_gt g hg ⟨(maxFix g hg).val + 1 + t.val, by omega⟩ (by
        show (maxFix g hg).val < (maxFix g hg).val + 1 + t.val; omega)
      have hlt' : (g ⟨(maxFix g hg).val + 1 + t.val, by omega⟩).val < (maxFix g hg).val + 1 + t.val := hlt
      show (g ⟨(maxFix g hg).val + 1 + t.val, by omega⟩).val - (maxFix g hg).val ≤ t.val
      omega
  · intro g₁ hg₁ g₂ hg₂ heq
    have hj : maxFix g₁ hg₁ = maxFix g₂ hg₂ := congrArg Sigma.fst heq
    have h1 : ∀ (i : Fin (maxFix g₁ hg₁).val),
        (g₁ ⟨i.val, by omega⟩).val = (g₂ ⟨i.val, by omega⟩).val := by
      have hgen : ∀ {j₁ j₂ : Fin (m + 1)}
          {p₁ : (Fin j₁.val → Fin j₁.val) × (Fin (m - j₁.val) → Fin (m - j₁.val))}
          {p₂ : (Fin j₂.val → Fin j₂.val) × (Fin (m - j₂.val) → Fin (m - j₂.val))},
          (⟨j₁, p₁⟩ : Σ j : Fin (m + 1), (Fin j.val → Fin j.val) × (Fin (m - j.val) → Fin (m - j.val))) =
            ⟨j₂, p₂⟩ → ∀ (i : Fin j₁.val) (hi₂ : i.val < j₂.val), (p₁.1 i).val = (p₂.1 ⟨i.val, hi₂⟩).val := by
        intro j₁ j₂ p₁ p₂ h; cases h; intro i _; rfl
      intro i
      exact hgen heq i (hj ▸ i.isLt)
    have h2 : ∀ (t : Fin (m - (maxFix g₁ hg₁).val)),
        (g₁ ⟨(maxFix g₁ hg₁).val + 1 + t.val, by omega⟩).val - (maxFix g₁ hg₁).val =
        (g₂ ⟨(maxFix g₁ hg₁).val + 1 + t.val, by omega⟩).val - (maxFix g₁ hg₁).val := by
      have hgen : ∀ {j₁ j₂ : Fin (m + 1)}
          {p₁ : (Fin j₁.val → Fin j₁.val) × (Fin (m - j₁.val) → Fin (m - j₁.val))}
          {p₂ : (Fin j₂.val → Fin j₂.val) × (Fin (m - j₂.val) → Fin (m - j₂.val))},
          (⟨j₁, p₁⟩ : Σ j : Fin (m + 1), (Fin j.val → Fin j.val) × (Fin (m - j.val) → Fin (m - j.val))) =
            ⟨j₂, p₂⟩ → ∀ (t : Fin (m - j₁.val)) (ht₂ : t.val < m - j₂.val), (p₁.2 t).val = (p₂.2 ⟨t.val, ht₂⟩).val := by
        intro j₁ j₂ p₁ p₂ h; cases h; intro t _; rfl
      intro t
      have ht := hgen heq t (hj ▸ t.isLt)
      simpa [hj] using ht
    funext i
    apply Fin.ext
    by_cases hlt : i.val < (maxFix g₁ hg₁).val
    · exact h1 ⟨i.val, hlt⟩
    · by_cases heqi : i.val = (maxFix g₁ hg₁).val
      · have hi1 : i = maxFix g₁ hg₁ := Fin.ext heqi
        rw [hi1, hmaxFix_eq g₁ hg₁, hj, hmaxFix_eq g₂ hg₂]
      · have hgt : (maxFix g₁ hg₁).val < i.val := by omega
        let t : Fin (m - (maxFix g₁ hg₁).val) := ⟨i.val - (maxFix g₁ hg₁).val - 1, by omega⟩
        have ht := h2 t
        have hidx : (⟨(maxFix g₁ hg₁).val + 1 + t.val, by omega⟩ : Fin (m + 1)) = i := by
          apply Fin.ext; dsimp [t]; omega
        rw [hidx] at ht
        have hge1 : (maxFix g₁ hg₁).val ≤ (g₁ i).val := by
          have := (mem_filter.mp hg₁).2.1 (le_of_lt (show maxFix g₁ hg₁ < i from hgt))
          rw [hmaxFix_eq g₁ hg₁] at this; exact this
        have hge2 : (maxFix g₁ hg₁).val ≤ (g₂ i).val := by
          have hgt2 : maxFix g₂ hg₂ < i := by rw [← hj]; exact hgt
          have := (mem_filter.mp hg₂).2.1 (le_of_lt hgt2)
          rw [hmaxFix_eq g₂ hg₂, ← hj] at this; exact this
        omega
  · rintro ⟨j, ⟨h₁, h₂⟩⟩ hmem
    simp only [mem_sigma, mem_univ, mem_product, true_and, Dyck, mem_filter] at hmem
    rcases hmem with ⟨⟨h₁_mon, h₁_le⟩, ⟨h₂_mon, h₂_le⟩⟩
    let g : Fin (m + 1) → Fin (m + 1) := fun i =>
      if hlt : i.val < j.val then ⟨(h₁ ⟨i.val, hlt⟩).val, by omega⟩
      else if heqi : i.val = j.val then j
      else ⟨j.val + (h₂ ⟨i.val - j.val - 1, by omega⟩).val, by
        have := (h₂ ⟨i.val - j.val - 1, by omega⟩).isLt; omega⟩
    have hg_mem : g ∈ Dyck (m + 1) := by
      simp only [Dyck, mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro a b hab
        change (g a).val ≤ (g b).val
        dsimp only [g]
        split_ifs with ha1 hb1 hb2 ha2 hb3 hb4 hb5 hb6
        · exact h₁_mon (show (⟨a.val, ha1⟩ : Fin j.val) ≤ ⟨b.val, hb1⟩ from hab)
        · exact le_of_lt (h₁ ⟨a.val, ha1⟩).isLt
        · exact le_trans (le_of_lt (h₁ ⟨a.val, ha1⟩).isLt) (Nat.le_add_right _ _)
        · omega
        · exact le_refl _
        · exact Nat.le_add_right _ _
        · omega
        · omega
        · exact Nat.add_le_add_left (h₂_mon (show (⟨a.val - j.val - 1, by omega⟩ : Fin (m - j.val)) ≤
            ⟨b.val - j.val - 1, by omega⟩ by
              show a.val - j.val - 1 ≤ b.val - j.val - 1; change a.val ≤ b.val at hab; omega)) _
      · intro i
        change (g i).val ≤ i.val
        dsimp only [g]
        split_ifs with h1 h2
        · exact h₁_le ⟨i.val, h1⟩
        · omega
        · have hle2 : (h₂ ⟨i.val - j.val - 1, by omega⟩).val ≤ i.val - j.val - 1 :=
            h₂_le ⟨i.val - j.val - 1, by omega⟩
          show j.val + (h₂ ⟨i.val - j.val - 1, by omega⟩).val ≤ i.val
          omega
    have hmf : maxFix g hg_mem = j := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ ?_
        intro i hi
        have hgi : g i = i := (mem_filter.mp hi).2
        by_contra hgt
        push_neg at hgt
        have hlt : j.val < i.val := hgt
        have h1 : ¬ i.val < j.val := by omega
        have h2 : i.val ≠ j.val := by omega
        have hval : (g i).val = j.val + (h₂ ⟨i.val - j.val - 1, by omega⟩).val := by
          dsimp only [g]; rw [dif_neg h1, dif_neg h2]
        have hle2 := h₂_le ⟨i.val - j.val - 1, by omega⟩
        change (h₂ _).val ≤ i.val - j.val - 1 at hle2
        have : (g i).val = i.val := congrArg Fin.val hgi
        omega
      · refine Finset.le_max' _ j (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        dsimp only [g]
        rw [dif_neg (lt_irrefl _), dif_pos rfl]
    refine ⟨g, hg_mem, ?_⟩
    have hmf_eq : ∀ (k : Fin (m + 1)) (hk : j = k)
        (h_lt : ∀ i : Fin k.val, (g ⟨i.val, by omega⟩).val < k.val)
        (h_ge : ∀ t : Fin (m - k.val), (g ⟨k.val + 1 + t.val, by omega⟩).val - k.val < m - k.val),
        (⟨k, (fun i => ⟨(g ⟨i.val, by omega⟩).val, h_lt i⟩,
              fun t => ⟨(g ⟨k.val + 1 + t.val, by omega⟩).val - k.val, h_ge t⟩)⟩ :
          Σ k : Fin (m + 1), (Fin k.val → Fin k.val) × (Fin (m - k.val) → Fin (m - k.val))) =
        ⟨j, (h₁, h₂)⟩ := by
      rintro _ rfl h_lt h_ge
      congr 1
      ext1
      · funext i
        apply Fin.ext
        dsimp only [g]
        rw [dif_pos i.isLt]
      · funext t
        apply Fin.ext
        dsimp only [g]
        rw [dif_neg (by omega), dif_neg (by omega)]
        have hidx : (⟨j.val + 1 + t.val - j.val - 1, by omega⟩ : Fin (m - j.val)) = t :=
          Fin.ext (show j.val + 1 + t.val - j.val - 1 = t.val by omega)
        simp only [hidx, Nat.add_sub_cancel_left]
    exact hmf_eq (maxFix g hg_mem) hmf.symm _ _

private lemma card_dyck (m : ℕ) : (Dyck m).card = catalan m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => exact card_dyck_zero
    | succ m =>
      rw [card_dyck_succ, catalan_succ']
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j) m]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [ih j (by omega), ih (m - j) (by omega)]

/-!
## Part 2: Bad indices in Dyck functions and contraction bijection
-/

private def hasBad (m k : ℕ) (g : Fin m → Fin m) : Prop :=
  ∃ (hk : k < m) (_ : 1 ≤ k),
    (g ⟨k - 1, by omega⟩).val = (g ⟨k, hk⟩).val ∧
    ∀ (hk1 : k + 1 < m), (g ⟨k, hk⟩).val < (g ⟨k + 1, hk1⟩).val

private lemma card_dyck_filter_bad_step {m k : ℕ} (hk0 : 1 ≤ k) (hkm : k < m)
    (T' : Finset ℕ) (hT' : ∀ j ∈ T', 1 ≤ j ∧ j + 2 ≤ k) :
    ((Dyck m).filter fun g => hasBad m k g ∧ ∀ j ∈ T', hasBad m j g).card =
    ((Dyck (m - 1)).filter fun g => ∀ j ∈ T', hasBad (m - 1) j g).card := by
  refine Finset.card_bij
    (fun (g : Fin m → Fin m) (hg : g ∈ (Dyck m).filter fun g => hasBad m k g ∧ ∀ j ∈ T', hasBad m j g) =>
      fun (i : Fin (m - 1)) =>
        if hi : i.val < k then
          ⟨(g ⟨i.val, by omega⟩).val, by
            have := (mem_filter.mp (mem_filter.mp hg).1).2.2 ⟨i.val, by omega⟩
            change (g _).val ≤ i.val at this; omega⟩
        else
          ⟨(g ⟨i.val + 1, by omega⟩).val - 1, by
            have := (mem_filter.mp (mem_filter.mp hg).1).2.2 ⟨i.val + 1, by omega⟩
            change (g _).val ≤ i.val + 1 at this; omega⟩)
    ?_ ?_ ?_
  · intro g hg
    have hgD := (mem_filter.mp (mem_filter.mp hg).1).2
    have hmon := hgD.1
    have hle := hgD.2
    have hbadk := (mem_filter.mp hg).2.1
    have hbadT' := (mem_filter.mp hg).2.2
    rcases hbadk with ⟨_, _, hkeq, hklt⟩
    simp only [mem_filter, Dyck, mem_univ, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a b hab
      change (if hi : a.val < k then _ else _ : Fin (m - 1)).val ≤
        (if hi : b.val < k then _ else _ : Fin (m - 1)).val
      split_ifs with ha hb hb
      · exact hmon (show (⟨a.val, by omega⟩ : Fin m) ≤ ⟨b.val, by omega⟩ from hab)
      · have h1 : (g ⟨a.val, by omega⟩).val ≤ (g ⟨k - 1, by omega⟩).val :=
          hmon (show (⟨a.val, by omega⟩ : Fin m) ≤ ⟨k - 1, by omega⟩ by show a.val ≤ k - 1; omega)
        have h2 : (g ⟨k + 1, by omega⟩).val ≤ (g ⟨b.val + 1, by omega⟩).val :=
          hmon (show (⟨k + 1, by omega⟩ : Fin m) ≤ ⟨b.val + 1, by omega⟩ by show k + 1 ≤ b.val + 1; omega)
        have h3 := hklt (by omega : k + 1 < m)
        simp only; omega
      · change a.val ≤ b.val at hab; omega
      · simp only
        exact Nat.sub_le_sub_right
          (hmon (show (⟨a.val + 1, by omega⟩ : Fin m) ≤ ⟨b.val + 1, by omega⟩ by
            show a.val + 1 ≤ b.val + 1; change a.val ≤ b.val at hab; omega)) 1
    · intro i
      change (if hi : i.val < k then _ else _ : Fin (m - 1)).val ≤ i.val
      split_ifs with hi
      · exact hle ⟨i.val, by omega⟩
      · have hi2 : (g ⟨i.val + 1, by omega⟩).val ≤ i.val + 1 := hle ⟨i.val + 1, by omega⟩
        simp only; omega
    · intro j hj
      have hjbound := hT' j hj
      rcases hbadT' j hj with ⟨_, hj0, hjeq, hjlt⟩
      refine ⟨by omega, hj0, ?_, ?_⟩
      · simp only [dif_pos (show j - 1 < k by omega), dif_pos (show j < k by omega)]
        exact hjeq
      · intro hj1
        simp only [dif_pos (show j < k by omega), dif_pos (show j + 1 < k by omega)]
        exact hjlt (by omega)
  · intro g₁ hg₁ g₂ hg₂ heq
    have hbad1 := (mem_filter.mp hg₁).2.1
    have hbad2 := (mem_filter.mp hg₂).2.1
    rcases hbad1 with ⟨_, _, hkeq1, hklt1⟩
    rcases hbad2 with ⟨_, _, hkeq2, hklt2⟩
    have hmon1 := (mem_filter.mp (mem_filter.mp hg₁).1).2.1
    have hmon2 := (mem_filter.mp (mem_filter.mp hg₂).1).2.1
    have hval : ∀ i : Fin (m - 1),
        (if hi : i.val < k then (g₁ ⟨i.val, by omega⟩).val else (g₁ ⟨i.val + 1, by omega⟩).val - 1) =
        (if hi : i.val < k then (g₂ ⟨i.val, by omega⟩).val else (g₂ ⟨i.val + 1, by omega⟩).val - 1) := by
      intro i
      have hi := congrArg (fun f => (f i).val) heq
      dsimp only at hi
      split_ifs at hi ⊢ <;> exact hi
    funext i
    apply Fin.ext
    by_cases hlt : i.val < k
    · have hi := hval ⟨i.val, by omega⟩
      simp only [dif_pos hlt] at hi
      exact hi
    · by_cases heqi : i.val = k
      · have hi1 : i = ⟨k, hkm⟩ := Fin.ext heqi
        rw [hi1, ← hkeq1, ← hkeq2]
        have hi := hval ⟨k - 1, by omega⟩
        simp only [dif_pos (show k - 1 < k by omega)] at hi
        exact hi
      · have hgt : k < i.val := by omega
        have hi := hval ⟨i.val - 1, by omega⟩
        simp only [dif_neg (show ¬ i.val - 1 < k by omega)] at hi
        have hidx1 : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (show i.val - 1 + 1 = i.val by omega)
        rw [hidx1] at hi
        have hpos1 : 1 ≤ (g₁ i).val := by
          have h1 := hklt1 (by omega : k + 1 < m)
          have h2 : (g₁ ⟨k + 1, by omega⟩).val ≤ (g₁ i).val :=
            hmon1 (show (⟨k + 1, by omega⟩ : Fin m) ≤ i by show k + 1 ≤ i.val; omega)
          omega
        have hpos2 : 1 ≤ (g₂ i).val := by
          have h1 := hklt2 (by omega : k + 1 < m)
          have h2 : (g₂ ⟨k + 1, by omega⟩).val ≤ (g₂ i).val :=
            hmon2 (show (⟨k + 1, by omega⟩ : Fin m) ≤ i by show k + 1 ≤ i.val; omega)
          omega
        omega
  · intro g' hg'
    have hg'D := (mem_filter.mp (mem_filter.mp hg').1).2
    have hmon' := hg'D.1
    have hle' := hg'D.2
    have hbadT' := (mem_filter.mp hg').2
    let g : Fin m → Fin m := fun i =>
      if hi : i.val < k then ⟨(g' ⟨i.val, by omega⟩).val, by omega⟩
      else if heqi : i.val = k then ⟨(g' ⟨k - 1, by omega⟩).val, by omega⟩
      else ⟨(g' ⟨i.val - 1, by omega⟩).val + 1, by
        have := (g' ⟨i.val - 1, by omega⟩).isLt; omega⟩
    have hg_mem : g ∈ (Dyck m).filter fun g => hasBad m k g ∧ ∀ j ∈ T', hasBad m j g := by
      simp only [mem_filter, Dyck, mem_univ, true_and]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro a b hab
        change (g a).val ≤ (g b).val
        dsimp only [g]
        split_ifs with ha1 hb1 hb2 ha2 hb3 hb4 hb5 hb6
        · exact hmon' (show (⟨a.val, by omega⟩ : Fin (m - 1)) ≤ ⟨b.val, by omega⟩ from hab)
        · exact hmon' (show (⟨a.val, by omega⟩ : Fin (m - 1)) ≤ ⟨k - 1, by omega⟩ by
            show a.val ≤ k - 1; omega)
        · exact le_trans (hmon' (show (⟨a.val, by omega⟩ : Fin (m - 1)) ≤
            ⟨b.val - 1, by omega⟩ by show a.val ≤ b.val - 1; omega)) (Nat.le_succ _)
        · change a.val ≤ b.val at hab; omega
        · exact le_refl _
        · exact le_trans (hmon' (show (⟨k - 1, by omega⟩ : Fin (m - 1)) ≤
            ⟨b.val - 1, by omega⟩ by show k - 1 ≤ b.val - 1; omega)) (Nat.le_succ _)
        · change a.val ≤ b.val at hab; omega
        · change a.val ≤ b.val at hab; omega
        · exact Nat.add_le_add_right (hmon' (show (⟨a.val - 1, by omega⟩ : Fin (m - 1)) ≤
            ⟨b.val - 1, by omega⟩ by show a.val - 1 ≤ b.val - 1; change a.val ≤ b.val at hab; omega)) 1
      · intro i
        change (g i).val ≤ i.val
        dsimp only [g]
        split_ifs with h1 h2
        · exact hle' ⟨i.val, by omega⟩
        · have hle1 : (g' ⟨k - 1, by omega⟩).val ≤ k - 1 := hle' ⟨k - 1, by omega⟩
          show (g' ⟨k - 1, by omega⟩).val ≤ i.val; omega
        · have hle1 : (g' ⟨i.val - 1, by omega⟩).val ≤ i.val - 1 := hle' ⟨i.val - 1, by omega⟩
          show (g' ⟨i.val - 1, by omega⟩).val + 1 ≤ i.val; omega
      · refine ⟨hkm, hk0, ?_, ?_⟩
        · dsimp only [g]
          rw [dif_pos (show k - 1 < k by omega), dif_neg (lt_irrefl k), dif_pos rfl]
        · intro hk1
          dsimp only [g]
          rw [dif_neg (lt_irrefl k), dif_pos rfl,
            dif_neg (show ¬ k + 1 < k by omega), dif_neg (show k + 1 ≠ k by omega)]
          have h1 : (g' ⟨k - 1, by omega⟩).val ≤ (g' ⟨k, by omega⟩).val :=
            hmon' (show (⟨k - 1, by omega⟩ : Fin (m - 1)) ≤ ⟨k, by omega⟩ by show k - 1 ≤ k; omega)
          have hidx : (⟨k + 1 - 1, by omega⟩ : Fin (m - 1)) = ⟨k, by omega⟩ :=
            Fin.ext (show k + 1 - 1 = k by omega)
          show (g' ⟨k - 1, by omega⟩).val < (g' ⟨k + 1 - 1, by omega⟩).val + 1
          rw [hidx]; omega
      · intro j hj
        have hjbound := hT' j hj
        rcases hbadT' j hj with ⟨_, hj0, hjeq, hjlt⟩
        refine ⟨by omega, hj0, ?_, ?_⟩
        · dsimp only [g]
          rw [dif_pos (show j - 1 < k by omega), dif_pos (show j < k by omega)]
          exact hjeq
        · intro hj1
          dsimp only [g]
          rw [dif_pos (show j < k by omega), dif_pos (show j + 1 < k by omega)]
          exact hjlt (by omega)
    refine ⟨g, hg_mem, ?_⟩
    funext i
    apply Fin.ext
    dsimp only [g]
    split_ifs with hi h1 h2
    · rfl
    · omega
    · omega
    · have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin (m - 1)) = i :=
        Fin.ext (show i.val + 1 - 1 = i.val by omega)
      show (g' ⟨i.val + 1 - 1, by omega⟩).val + 1 - 1 = (g' i).val
      rw [hidx]; omega

private lemma card_dyck_filter_bad (T : Finset ℕ) :
    ∀ m : ℕ, (∀ k ∈ T, 1 ≤ k ∧ k < m) →
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → a + 2 ≤ b ∨ b + 2 ≤ a) →
      ((Dyck m).filter fun g => ∀ k ∈ T, hasBad m k g).card = catalan (m - T.card) := by
  induction hn : T.card generalizing T with
  | zero =>
    intro m _ _
    have hT : T = ∅ := Finset.card_eq_zero.mp hn
    subst hT
    simp only [notMem_empty, IsEmpty.forall_iff, implies_true, filter_true, card_empty, Nat.sub_zero]
    exact card_dyck m
  | succ r ih =>
    intro m hbound hsep
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let k := T.max' hne
    have hkT : k ∈ T := Finset.max'_mem T hne
    let T' := T.erase k
    have hcardT' : T'.card = r := by rw [Finset.card_erase_of_mem hkT, hn]; omega
    have hT'bound : ∀ j ∈ T', 1 ≤ j ∧ j + 2 ≤ k := by
      intro j hj
      have hjT : j ∈ T := Finset.mem_of_mem_erase hj
      have hne_jk : j ≠ k := Finset.ne_of_mem_erase hj
      have hle_jk : j ≤ k := Finset.le_max' T j hjT
      have hsp := hsep j hjT k hkT hne_jk
      exact ⟨(hbound j hjT).1, by omega⟩
    have hfilt : ((Dyck m).filter fun g => ∀ j ∈ T, hasBad m j g) =
        ((Dyck m).filter fun g => hasBad m k g ∧ ∀ j ∈ T', hasBad m j g) := by
      ext g
      simp only [mem_filter, T', mem_erase]
      constructor
      · rintro ⟨hg, h⟩; exact ⟨hg, h k hkT, fun j ⟨_, hj⟩ => h j hj⟩
      · rintro ⟨hg, hk, h⟩; refine ⟨hg, fun j hj => ?_⟩
        by_cases hjk : j = k
        · subst hjk; exact hk
        · exact h j ⟨hjk, hj⟩
    rw [hfilt, card_dyck_filter_bad_step (hbound k hkT).1 (hbound k hkT).2 T' hT'bound]
    rw [ih T' hcardT' (m - 1)]
    · congr 1; omega
    · intro j hj
      have := hT'bound j hj
      have := (hbound k hkT).2
      omega
    · intro a ha b hb hab
      exact hsep a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab

/-!
## Part 3: Inclusion-Exclusion on Dyck (2 * n)
-/

private lemma inclusion_exclusion {α : Type*} [DecidableEq α] (U : Finset α)
    (n : ℕ) (P : Fin n → α → Prop) [∀ j x, Decidable (P j x)] :
    ((U.filter fun x => ∀ j : Fin n, ¬ P j x).card : ℤ) =
      ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card * ((U.filter fun x => ∀ j ∈ S, P j x).card : ℤ) := by
  have hpoint : ∀ x ∈ U,
      (if (∀ j : Fin n, ¬ P j x) then (1 : ℤ) else 0) =
      ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card * (if (∀ j ∈ S, P j x) then (1 : ℤ) else 0) := by
    intro x _
    have hprod : ∏ j : Fin n, ((if P j x then (-1 : ℤ) else 0) + (1 : ℤ)) =
        if (∀ j : Fin n, ¬ P j x) then (1 : ℤ) else 0 := by
      by_cases hall : ∀ j : Fin n, ¬ P j x
      · rw [if_pos hall]
        refine Finset.prod_eq_one fun j _ => ?_
        rw [if_neg (hall j), zero_add]
      · rw [if_neg hall]
        push_neg at hall
        rcases hall with ⟨j₀, hj₀⟩
        refine Finset.prod_eq_zero (mem_univ j₀) ?_
        rw [if_pos hj₀]; ring
    rw [← hprod, Fintype.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h1 : ∏ j ∈ Sᶜ, (1 : ℤ) = 1 := Finset.prod_const_one
    rw [h1, mul_one]
    by_cases hS : ∀ j ∈ S, P j x
    · rw [if_pos hS, mul_one]
      have : ∀ j ∈ S, (if P j x then (-1 : ℤ) else 0) = -1 := fun j hj => if_pos (hS j hj)
      rw [Finset.prod_congr rfl this, Finset.prod_const]
    · rw [if_neg hS, mul_zero]
      push_neg at hS
      rcases hS with ⟨j₀, hj₀S, hj₀⟩
      exact Finset.prod_eq_zero hj₀S (if_neg hj₀)
  calc ((U.filter fun x => ∀ j : Fin n, ¬ P j x).card : ℤ)
      = ∑ x ∈ U, (if (∀ j : Fin n, ¬ P j x) then (1 : ℤ) else 0) := by
        rw [Finset.sum_boole]
    _ = ∑ x ∈ U, ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card * (if (∀ j ∈ S, P j x) then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl hpoint
    _ = ∑ S : Finset (Fin n), ∑ x ∈ U, (-1 : ℤ) ^ S.card * (if (∀ j ∈ S, P j x) then (1 : ℤ) else 0) :=
        Finset.sum_comm
    _ = ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card * ((U.filter fun x => ∀ j ∈ S, P j x).card : ℤ) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.mul_sum, Finset.sum_boole]

private lemma card_dyck_no_odd_bad (n : ℕ) :
    (((Dyck (2 * n)).filter fun g => ∀ j : Fin n, ¬ hasBad (2 * n) (2 * j.val + 1) g).card : ℤ) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) * (catalan (2 * n - k) : ℤ) := by
  classical
  rw [inclusion_exclusion (Dyck (2 * n)) n (fun j g => hasBad (2 * n) (2 * j.val + 1) g)]
  have hterm : ∀ S : Finset (Fin n),
      (((Dyck (2 * n)).filter fun g => ∀ j ∈ S, hasBad (2 * n) (2 * j.val + 1) g).card : ℤ) =
      (catalan (2 * n - S.card) : ℤ) := by
    intro S
    let T : Finset ℕ := S.image fun j : Fin n => 2 * j.val + 1
    have hcard : T.card = S.card := by
      refine Finset.card_image_of_injective S fun a b hab => Fin.ext (by omega)
    have hfilt : ((Dyck (2 * n)).filter fun g => ∀ j ∈ S, hasBad (2 * n) (2 * j.val + 1) g) =
        ((Dyck (2 * n)).filter fun g => ∀ k ∈ T, hasBad (2 * n) k g) := by
      ext g
      simp only [mem_filter, T, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rw [hfilt, card_dyck_filter_bad T (2 * n), hcard]
    · intro k hk
      rcases mem_image.mp hk with ⟨j, _, rfl⟩
      have := j.isLt; omega
    · intro a ha b hb hab
      rcases mem_image.mp ha with ⟨ja, _, rfl⟩
      rcases mem_image.mp hb with ⟨jb, _, rfl⟩
      omega
  simp_rw [hterm]
  -- Group sum over S : Finset (Fin n) by S.card
  have hpart : (Finset.univ : Finset (Finset (Fin n))) =
      (Finset.range (n + 1)).biUnion fun k => (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext S
    simp only [mem_univ, mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and, true_iff]
    refine ⟨S.card, ?_, rfl⟩
    have := S.card_le_univ
    rw [Fintype.card_fin] at this
    omega
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hconst : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (-1 : ℤ) ^ S.card * (catalan (2 * n - S.card) : ℤ) =
        (-1 : ℤ) ^ k * (catalan (2 * n - k) : ℤ) := by
      intro S hS; rw [(mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun S hSa hSb =>
      hab ((mem_powersetCard.mp hSa).2.symm.trans (mem_powersetCard.mp hSb).2)

/-!
## Part 4: Bijection between 123-avoiding permutations and Dyck functions
-/

private def Perm123 (m : ℕ) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter fun π =>
    ∀ i j k : Fin m, i < j → j < k → ¬ (π i < π j ∧ π j < π k)

private lemma permToDyck_nonempty {m : ℕ} (π : Equiv.Perm (Fin m)) (k : Fin m) :
    (Finset.univ.filter fun i : Fin m => (π i).val ≤ m - 1 - k.val).Nonempty := by
  refine ⟨π.symm ⟨0, Nat.pos_of_ne_zero (by have := k.isLt; omega)⟩, ?_⟩
  simp only [mem_filter, mem_univ, Equiv.apply_symm_apply, true_and]; omega

private def permToDyck {m : ℕ} (π : Equiv.Perm (Fin m)) : Fin m → Fin m := fun k =>
  (Finset.univ.filter fun i : Fin m => (π i).val ≤ m - 1 - k.val).min' (permToDyck_nonempty π k)

private lemma permToDyck_mem_dyck {m : ℕ} (π : Equiv.Perm (Fin m)) :
    permToDyck π ∈ Dyck m := by
  simp only [Dyck, mem_filter, mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · intro a b hab
    refine Finset.min'_le _ _ ?_
    have hmem : (π (permToDyck π b)).val ≤ m - 1 - b.val :=
      (mem_filter.mp (Finset.min'_mem _ (permToDyck_nonempty π b))).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change a.val ≤ b.val at hab
    have := b.isLt; omega
  · intro k
    -- Every i < permToDyck π k has π i > m - 1 - k, and there are only k values > m - 1 - k
    let p := permToDyck π k
    have hlt_gt : ∀ i : Fin m, i < p → m - 1 - k.val < (π i).val := by
      intro i hi
      by_contra hle
      push_neg at hle
      have hmem : i ∈ Finset.univ.filter fun j : Fin m => (π j).val ≤ m - 1 - k.val :=
        mem_filter.mpr ⟨mem_univ _, hle⟩
      exact not_le_of_gt hi (Finset.min'_le _ i hmem)
    let S₁ : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.val < p.val
    let S₂ : Finset (Fin m) := Finset.univ.filter fun v : Fin m => m - 1 - k.val < v.val
    have himg : S₁.image π ⊆ S₂ := by
      intro v hv
      rcases mem_image.mp hv with ⟨i, hi, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, hlt_gt i (mem_filter.mp hi).2⟩
    have hcard1 : S₁.card = p.val := by
      have hsub : S₁ = (Finset.range p.val).attach.image
          (fun x => (⟨x.1, by have := mem_range.mp x.2; have := p.isLt; omega⟩ : Fin m)) := by
        ext i; simp only [S₁, mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists]
        constructor
        · intro hi; exact ⟨i.val, mem_range.mpr hi, Fin.ext rfl⟩
        · rintro ⟨x, hx, hix⟩; rw [← hix]; exact mem_range.mp hx
      rw [hsub, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hcard2 : S₂.card = k.val := by
      have hcomp : S₂.card + (Finset.univ.filter fun v : Fin m => v.val ≤ m - 1 - k.val).card = m := by
        rw [← Finset.card_union_of_disjoint]
        · convert Finset.card_fin m
          ext v; simp only [S₂, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
        · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hle_card : (Finset.univ.filter fun v : Fin m => v.val ≤ m - 1 - k.val).card = m - k.val := by
        have hsub : (Finset.univ.filter fun v : Fin m => v.val ≤ m - 1 - k.val) =
            (Finset.range (m - k.val)).attach.image
              (fun x => (⟨x.1, by have := mem_range.mp x.2; omega⟩ : Fin m)) := by
          ext v; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists]
          constructor
          · intro hv; exact ⟨v.val, mem_range.mpr (by have := k.isLt; omega), Fin.ext rfl⟩
          · rintro ⟨x, hx, hvx⟩; rw [← hvx]; have := mem_range.mp hx; have := k.isLt; simp only; omega
        rw [hsub, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      have := k.isLt; omega
    have hle_c := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ π.injective, hcard1, hcard2] at hle_c
    exact hle_c

private lemma permToDyck_spec {m : ℕ} (π : Equiv.Perm (Fin m)) (k : Fin m) :
    (π (permToDyck π k)).val ≤ m - 1 - k.val ∧
    ∀ i : Fin m, i < permToDyck π k → m - 1 - k.val < (π i).val := by
  have hmem := Finset.min'_mem _ (permToDyck_nonempty π k)
  refine ⟨(mem_filter.mp hmem).2, fun i hi => ?_⟩
  by_contra hle; push_neg at hle
  exact not_le_of_gt hi (Finset.min'_le _ i (mem_filter.mpr ⟨mem_univ _, hle⟩))

private lemma permToDyck_lrMin_iff {m : ℕ} (π : Equiv.Perm (Fin m)) (k : Fin m) :
    (∀ i : Fin m, i < π.symm ⟨m - 1 - k.val, by omega⟩ → m - 1 - k.val < (π i).val) ↔
    (∀ hk1 : k.val + 1 < m, (permToDyck π k).val < (permToDyck π ⟨k.val + 1, hk1⟩).val) := by
  let v : Fin m := ⟨m - 1 - k.val, by omega⟩
  constructor
  · intro hlr hk1
    have hpk : permToDyck π k = π.symm v := by
      apply le_antisymm
      · refine Finset.min'_le _ (π.symm v) (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        rw [Equiv.apply_symm_apply]
      · by_contra hgt; push_neg at hgt
        have h1 := hlr (permToDyck π k) hgt
        have h2 := (permToDyck_spec π k).1
        omega
    rw [hpk]
    by_contra hle; push_neg at hle
    have hle' : permToDyck π ⟨k.val + 1, hk1⟩ ≤ π.symm v := hle
    have hval := (permToDyck_spec π ⟨k.val + 1, hk1⟩).1
    simp only at hval
    rcases lt_or_eq_of_le hle' with hlt | heq
    · have h1 := hlr _ hlt; omega
    · rw [heq, Equiv.apply_symm_apply] at hval
      dsimp only [v] at hval; omega
  · intro hstrict i hi
    have hpk_le : permToDyck π k ≤ π.symm v := by
      refine Finset.min'_le _ (π.symm v) (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [Equiv.apply_symm_apply]
    have hpk_eq : permToDyck π k = π.symm v := by
      apply le_antisymm hpk_le
      by_contra hlt; push_neg at hlt
      have hval := (permToDyck_spec π k).1
      have hne : π (permToDyck π k) ≠ v := fun heq =>
        ne_of_lt hlt (by rw [← heq, Equiv.symm_apply_apply])
      have hv_lt : (π (permToDyck π k)).val < m - 1 - k.val := by
        have : (π (permToDyck π k)).val ≠ m - 1 - k.val := fun h => hne (Fin.ext h)
        omega
      have hk1 : k.val + 1 < m := by omega
      have hle_next : permToDyck π ⟨k.val + 1, hk1⟩ ≤ permToDyck π k := by
        refine Finset.min'_le _ (permToDyck π k) (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        simp only; omega
      exact not_le_of_gt (hstrict hk1) hle_next
    rw [← hpk_eq] at hi
    exact (permToDyck_spec π k).2 i hi

private lemma permToDyck_hasBad_iff {m : ℕ} (π : Equiv.Perm (Fin m)) (hπ : π ∈ Perm123 m)
    {v : ℕ} (hv : v + 1 < m) :
    π.symm ⟨v, by omega⟩ < π.symm ⟨v + 1, hv⟩ ↔ hasBad m (m - 1 - v) (permToDyck π) := by
  have havoid := (mem_filter.mp hπ).2
  let k : Fin m := ⟨m - 1 - v, by omega⟩
  have hk_val : m - 1 - k.val = v := by dsimp [k]; omega
  have hk1_val : m - 1 - (k.val - 1) = v + 1 := by dsimp [k]; omega
  have hkm : k.val < m := k.isLt
  have hk0 : 1 ≤ k.val := by dsimp [k]; omega
  constructor
  · intro hpos
    have hv_lr : ∀ i : Fin m, i < π.symm ⟨v, by omega⟩ → v < (π i).val := by
      intro i hi
      by_contra hle; push_neg at hle
      have hlt : (π i).val < v := lt_of_le_of_ne hle (fun heq =>
        ne_of_lt hi (by rw [← Equiv.symm_apply_apply π i]; exact congrArg π.symm (Fin.ext heq)))
      have h123 := havoid i (π.symm ⟨v, by omega⟩) (π.symm ⟨v + 1, hv⟩) hi hpos
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h123
      exact h123 ⟨hlt, Nat.lt_succ_self v⟩
    have hpk : permToDyck π k = π.symm ⟨v, by omega⟩ := by
      apply le_antisymm
      · refine Finset.min'_le _ _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        rw [Equiv.apply_symm_apply]; simp only; omega
      · by_contra hlt; push_neg at hlt
        have := hv_lr _ hlt
        have := (permToDyck_spec π k).1
        omega
    have hpk1 : permToDyck π ⟨k.val - 1, by omega⟩ = permToDyck π k := by
      apply le_antisymm
      · refine Finset.min'_le _ (permToDyck π k) (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        have := (permToDyck_spec π k).1; simp only; omega
      · rw [hpk]
        by_contra hlt; push_neg at hlt
        have hgt := hv_lr _ hlt
        have hle := (permToDyck_spec π ⟨k.val - 1, by omega⟩).1
        simp only at hle
        have heq : (π (permToDyck π ⟨k.val - 1, by omega⟩)).val = v + 1 := by omega
        have hpos_eq : permToDyck π ⟨k.val - 1, by omega⟩ = π.symm ⟨v + 1, hv⟩ := by
          rw [← Equiv.symm_apply_apply π (permToDyck π ⟨k.val - 1, by omega⟩)]
          exact congrArg π.symm (Fin.ext heq)
        rw [hpos_eq] at hlt
        exact not_lt_of_gt hpos hlt
    refine ⟨hkm, hk0, congrArg Fin.val hpk1, ?_⟩
    have hiff := (permToDyck_lrMin_iff π k).mp (by simpa only [hk_val] using hv_lr)
    exact hiff
  · rintro ⟨_, _, hkeq, hklt⟩
    have hv_lr : ∀ i : Fin m, i < π.symm ⟨v, by omega⟩ → v < (π i).val := by
      have := (permToDyck_lrMin_iff π k).mpr hklt
      simpa only [hk_val] using this
    have hpk : permToDyck π k = π.symm ⟨v, by omega⟩ := by
      apply le_antisymm
      · refine Finset.min'_le _ _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        rw [Equiv.apply_symm_apply]; simp only; omega
      · by_contra hlt; push_neg at hlt
        have := hv_lr _ hlt
        have := (permToDyck_spec π k).1; omega
    have hpk1 : permToDyck π ⟨k.val - 1, by omega⟩ = π.symm ⟨v, by omega⟩ := by
      rw [← hpk]; exact Fin.ext hkeq
    have hle : π.symm ⟨v, by omega⟩ ≤ π.symm ⟨v + 1, hv⟩ := by
      rw [← hpk1]
      refine Finset.min'_le _ _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [Equiv.apply_symm_apply]; simp only; omega
    exact lt_of_le_of_ne hle (fun h => by
      have h' := π.symm.injective h
      have h'' := congrArg Fin.val h'; simp only at h''; omega)

private def isPeak {m : ℕ} (g : Fin m → Fin m) (k : Fin m) : Prop :=
  ∀ hk1 : k.val + 1 < m, (g k).val < (g ⟨k.val + 1, hk1⟩).val

private lemma strictAntiOn_eq_of_image_eq {m : ℕ} {S : Finset (Fin m)}
    {f₁ f₂ : Fin m → Fin m}
    (h1 : ∀ a ∈ S, ∀ b ∈ S, a < b → f₁ b < f₁ a)
    (h2 : ∀ a ∈ S, ∀ b ∈ S, a < b → f₂ b < f₂ a)
    (himg : S.image f₁ = S.image f₂) :
    ∀ a ∈ S, f₁ a = f₂ a := by
  intro a ha
  -- Both {b ∈ S | b < a} map bijectively onto {v ∈ S.image f_i | f_i a < v}
  have hcard : ∀ (f : Fin m → Fin m), (∀ x ∈ S, ∀ y ∈ S, x < y → f y < f x) →
      (S.filter fun b => b < a).card = ((S.image f).filter fun v => f a < v).card := by
    intro f hf
    have heq : (S.filter fun b => b < a).image f = (S.image f).filter fun v => f a < v := by
      ext v
      simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨b, ⟨hbS, hba⟩, rfl⟩
        exact ⟨⟨b, hbS, rfl⟩, hf b hbS a ha hba⟩
      · rintro ⟨⟨b, hbS, rfl⟩, hlt⟩
        refine ⟨b, ⟨hbS, ?_⟩, rfl⟩
        rcases lt_trichotomy b a with hba | rfl | hab
        · exact hba
        · exact absurd hlt (lt_irrefl _)
        · exact absurd (lt_trans hlt (hf a ha b hbS hab)) (lt_irrefl _)
    rw [← heq]
    refine (Finset.card_image_of_injOn ?_).symm
    intro x hx y hy hxy
    have hxS := (mem_filter.mp hx).1
    have hyS := (mem_filter.mp hy).1
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact absurd hxy (ne_of_gt (hf x hxS y hyS hlt))
    · rfl
    · exact absurd hxy (ne_of_lt (hf y hyS x hxS hgt))
  have hc1 := hcard f₁ h1
  have hc2 := hcard f₂ h2
  rw [himg] at hc1
  have hceq : ((S.image f₂).filter fun v => f₁ a < v).card =
      ((S.image f₂).filter fun v => f₂ a < v).card := hc1.symm.trans hc2
  rcases lt_trichotomy (f₁ a) (f₂ a) with hlt | heq | hgt
  · have hsub : ((S.image f₂).filter fun v => f₂ a < v) ⊂ ((S.image f₂).filter fun v => f₁ a < v) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨f₂ a, mem_filter.mpr ⟨mem_image_of_mem f₂ ha, hlt⟩, ?_⟩
        simp [lt_irrefl]
      · intro v hv
        exact mem_filter.mpr ⟨(mem_filter.mp hv).1, lt_trans hlt (mem_filter.mp hv).2⟩
    exact absurd (Finset.card_lt_card hsub) (by omega)
  · exact heq
  · have hsub : ((S.image f₂).filter fun v => f₁ a < v) ⊂ ((S.image f₂).filter fun v => f₂ a < v) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨f₁ a, mem_filter.mpr ⟨himg ▸ mem_image_of_mem f₁ ha, hgt⟩, ?_⟩
        simp [lt_irrefl]
      · intro v hv
        exact mem_filter.mpr ⟨(mem_filter.mp hv).1, lt_trans hgt (mem_filter.mp hv).2⟩
    exact absurd (Finset.card_lt_card hsub) (by omega)

private lemma permToDyck_peak_eq {m : ℕ} (π : Equiv.Perm (Fin m)) (k : Fin m)
    (hpk : isPeak (permToDyck π) k) :
    π (permToDyck π k) = ⟨m - 1 - k.val, by omega⟩ := by
  have hlr := (permToDyck_lrMin_iff π k).mpr hpk
  let v : Fin m := ⟨m - 1 - k.val, by omega⟩
  have hpos : permToDyck π k = π.symm v := by
    apply le_antisymm
    · refine Finset.min'_le _ (π.symm v) (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [Equiv.apply_symm_apply]
    · by_contra hlt; push_neg at hlt
      have := hlr _ hlt
      have := (permToDyck_spec π k).1
      omega
  rw [hpos, Equiv.apply_symm_apply]

private lemma permToDyck_injOn {m : ℕ} :
    Set.InjOn (permToDyck (m := m)) (Perm123 m : Set (Equiv.Perm (Fin m))) := by
  intro π₁ hπ₁ π₂ hπ₂ heq
  classical
  have h1 := (mem_filter.mp hπ₁).2
  have h2 := (mem_filter.mp hπ₂).2
  let g := permToDyck π₁
  let peakKs : Finset (Fin m) := Finset.univ.filter (isPeak g)
  let L : Finset (Fin m) := peakKs.image g
  -- For π ∈ {π₁, π₂}, i ∈ L ↔ i is an LR-min of π
  have hlr_mem : ∀ (π : Equiv.Perm (Fin m)), permToDyck π = g →
      ∀ i : Fin m, i ∈ L ↔ (∀ j : Fin m, j < i → π i < π j) := by
    intro π hpg i
    constructor
    · intro hiL
      rcases mem_image.mp hiL with ⟨k, hk, rfl⟩
      have hpk : isPeak (permToDyck π) k := by rw [hpg]; exact (mem_filter.mp hk).2
      have hlr := (permToDyck_lrMin_iff π k).mpr hpk
      have hval := permToDyck_peak_eq π k hpk
      have hpos : g k = π.symm ⟨m - 1 - k.val, by omega⟩ := by
        rw [← hpg, ← hval, Equiv.symm_apply_apply]
      intro j hj
      rw [hpos] at hj
      have hgt := hlr j hj
      rw [← hpg, hval]
      exact hgt
    · intro hlr
      let k : Fin m := ⟨m - 1 - (π i).val, by omega⟩
      have hv : (⟨m - 1 - k.val, by omega⟩ : Fin m) = π i := by
        apply Fin.ext; dsimp [k]; have := (π i).isLt; omega
      have hpk : isPeak (permToDyck π) k := by
        refine (permToDyck_lrMin_iff π k).mp ?_
        intro j hj
        rw [hv, Equiv.symm_apply_apply] at hj
        have := hlr j hj
        have hkeq : m - 1 - k.val = (π i).val := congrArg Fin.val hv
        rw [hkeq]; exact this
      have hpos : permToDyck π k = i := by
        have hval := permToDyck_peak_eq π k hpk
        exact π.injective (hval.trans hv)
      refine mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, by rwa [← hpg]⟩, ?_⟩
      rw [← hpg, hpos]
  -- On L, π₁ i = π₂ i
  have hEqOnL : ∀ i ∈ L, π₁ i = π₂ i := by
    intro i hiL
    rcases mem_image.mp hiL with ⟨k, hk, rfl⟩
    have hpk1 : isPeak (permToDyck π₁) k := (mem_filter.mp hk).2
    have hpk2 : isPeak (permToDyck π₂) k := by rw [← heq]; exact hpk1
    have h1v := permToDyck_peak_eq π₁ k hpk1
    have h2v := permToDyck_peak_eq π₂ k hpk2
    dsimp only [g]
    rw [h1v, heq, h2v]
  -- On Lᶜ, both π₁ and π₂ are strictly decreasing and have the same image
  have hanti : ∀ (π : Equiv.Perm (Fin m)), π ∈ Perm123 m → permToDyck π = g →
      ∀ a ∈ Lᶜ, ∀ b ∈ Lᶜ, a < b → π b < π a := by
    intro π hπ hpg a ha b _ hab
    by_contra hle; push_neg at hle
    have hlt : π a < π b := lt_of_le_of_ne hle (fun h => ne_of_lt hab (π.injective h))
    have hnotlr : ¬ ∀ j : Fin m, j < a → π a < π j := by
      rw [← hlr_mem π hpg a]; exact mem_compl.mp ha
    push_neg at hnotlr
    rcases hnotlr with ⟨j, hja, hle_j⟩
    have hlt_j : π j < π a := lt_of_le_of_ne hle_j (fun h => ne_of_lt hja (π.injective h))
    exact (mem_filter.mp hπ).2 j a b hja hab ⟨hlt_j, hlt⟩
  have himg_eq : Lᶜ.image π₁ = Lᶜ.image π₂ := by
    have hcomp : ∀ π : Equiv.Perm (Fin m), Lᶜ.image π = (L.image π)ᶜ := by
      intro π; ext v
      simp only [mem_image, mem_compl]
      constructor
      · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
        exact ha (π.injective hba ▸ hb)
      · intro hv
        refine ⟨π.symm v, fun hmem => hv ⟨π.symm v, hmem, Equiv.apply_symm_apply π v⟩,
          Equiv.apply_symm_apply π v⟩
    rw [hcomp π₁, hcomp π₂]
    congr 1
    exact Finset.image_congr hEqOnL
  have hEqOnLc := strictAntiOn_eq_of_image_eq (hanti π₁ hπ₁ rfl) (hanti π₂ hπ₂ heq.symm) himg_eq
  ext i
  by_cases hi : i ∈ L
  · exact congrArg Fin.val (hEqOnL i hi)
  · exact congrArg Fin.val (hEqOnLc i (mem_compl.mpr hi))

private lemma permToDyck_surjOn {m : ℕ} :
    Set.SurjOn (permToDyck (m := m)) (Perm123 m : Set (Equiv.Perm (Fin m)))
      (Dyck m : Set (Fin m → Fin m)) := by
  intro g hg
  classical
  by_cases hm : m = 0
  · subst hm
    refine ⟨Equiv.refl (Fin 0), ?_, ?_⟩
    · simp only [Finset.mem_coe, Perm123, mem_filter, mem_univ, true_and]; intro i; exact i.elim0
    · funext k; exact k.elim0
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hmon := (mem_filter.mp hg).2.1
  have hle := (mem_filter.mp hg).2.2
  let peakKs : Finset (Fin m) := Finset.univ.filter (isPeak g)
  -- Helper: every k has a smallest peak ≥ k, with the same g-value!
  have hnext_peak : ∀ k : Fin m, ∃ t ∈ peakKs, k ≤ t ∧ g t = g k := by
    intro k
    let S : Finset (Fin m) := Finset.univ.filter fun t : Fin m => g t = g k
    have hne : S.Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    let t := S.max' hne
    have htS : t ∈ S := Finset.max'_mem S hne
    have hgt : g t = g k := (mem_filter.mp htS).2
    have hkt : k ≤ t := Finset.le_max' S k (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    have htpk : t ∈ peakKs := by
      refine mem_filter.mpr ⟨mem_univ _, fun ht1 => ?_⟩
      have hge : (g t).val ≤ (g ⟨t.val + 1, ht1⟩).val :=
        hmon (show t ≤ ⟨t.val + 1, ht1⟩ by change t.val ≤ t.val + 1; omega)
      refine lt_of_le_of_ne hge ?_
      intro heq
      have hmem : (⟨t.val + 1, ht1⟩ : Fin m) ∈ S :=
        mem_filter.mpr ⟨mem_univ _, Fin.ext (heq.symm.trans (congrArg Fin.val hgt))⟩
      have hle_max := Finset.le_max' S ⟨t.val + 1, ht1⟩ hmem
      change t.val + 1 ≤ t.val at hle_max
      omega
    exact ⟨t, htpk, hkt, hgt⟩
  -- g is strictly monotone on peakKs
  have hg_strict : ∀ a ∈ peakKs, ∀ b ∈ peakKs, a < b → g a < g b := by
    intro a ha b _ hab
    have ha1 : a.val + 1 < m := by have := b.isLt; change a.val < b.val at hab; omega
    have h1 := (mem_filter.mp ha).2 ha1
    have h2 : (g ⟨a.val + 1, ha1⟩).val ≤ (g b).val :=
      hmon (show (⟨a.val + 1, ha1⟩ : Fin m) ≤ b by change a.val + 1 ≤ b.val; change a.val < b.val at hab; omega)
    exact lt_of_lt_of_le h1 h2
  have hg_inj : Set.InjOn g (peakKs : Set (Fin m)) := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (ne_of_lt (hg_strict a ha b hb hlt))
    · rfl
    · exact absurd hab (ne_of_gt (hg_strict b hb a ha hgt))
  let L : Finset (Fin m) := peakKs.image g
  let flip : Fin m → Fin m := fun k => ⟨m - 1 - k.val, by omega⟩
  have hflip_inj : Function.Injective flip := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val hab; dsimp [flip] at this; have := a.isLt; have := b.isLt; omega)
  let V : Finset (Fin m) := peakKs.image flip
  have h0_mem_L : (⟨0, hm_pos⟩ : Fin m) ∈ L := by
    rcases hnext_peak ⟨0, hm_pos⟩ with ⟨t, htpk, _, hgt⟩
    have hg0 : g ⟨0, hm_pos⟩ = ⟨0, hm_pos⟩ := Fin.ext (Nat.eq_zero_of_le_zero (hle ⟨0, hm_pos⟩))
    exact mem_image.mpr ⟨t, htpk, hgt.trans hg0⟩
  have hcard_LV : L.card = V.card := by
    rw [Finset.card_image_of_injOn hg_inj, Finset.card_image_of_injective _ hflip_inj]
  have hcard_compl : Lᶜ.card = Vᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard_LV]
  let eL : Fin Lᶜ.card ≃o ↥Lᶜ := Lᶜ.orderIsoOfFin rfl
  let eV : Fin Vᶜ.card ≃o ↥Vᶜ := Vᶜ.orderIsoOfFin rfl
  -- Define f : Fin m → Fin m
  let f : Fin m → Fin m := fun i =>
    if hi : i ∈ L then
      flip (Classical.choose (mem_image.mp hi))
    else
      (eV ⟨Vᶜ.card - 1 - (eL.symm ⟨i, mem_compl.mpr hi⟩).val, by
        have := (eL.symm ⟨i, mem_compl.mpr hi⟩).isLt; omega⟩).val
  have hf_on_peak : ∀ k ∈ peakKs, f (g k) = flip k := by
    intro k hk
    have hmem : g k ∈ L := mem_image.mpr ⟨k, hk, rfl⟩
    dsimp only [f]
    rw [dif_pos hmem]
    have hspec := Classical.choose_spec (mem_image.mp hmem)
    have heqk : Classical.choose (mem_image.mp hmem) = k := hg_inj hspec.1 hk hspec.2
    rw [heqk]
  have hf_mem_V : ∀ i ∈ L, f i ∈ V := by
    intro i hi
    rcases mem_image.mp hi with ⟨k, hk, rfl⟩
    rw [hf_on_peak k hk]
    exact mem_image.mpr ⟨k, hk, rfl⟩
  have hf_mem_Vc : ∀ i, i ∉ L → f i ∈ Vᶜ := by
    intro i hi
    dsimp only [f]; rw [dif_neg hi]
    exact (eV _).2
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a ∈ L <;> by_cases hb : b ∈ L
    · rcases mem_image.mp ha with ⟨ka, hka, rfl⟩
      rcases mem_image.mp hb with ⟨kb, hkb, rfl⟩
      rw [hf_on_peak ka hka, hf_on_peak kb hkb] at hab
      rw [hflip_inj hab]
    · exact absurd (hab ▸ hf_mem_V a ha) (mem_compl.mp (hf_mem_Vc b hb))
    · exact absurd (hab.symm ▸ hf_mem_V b hb) (mem_compl.mp (hf_mem_Vc a ha))
    · dsimp only [f] at hab
      rw [dif_neg ha, dif_neg hb] at hab
      have h1 := eV.injective (Subtype.ext hab)
      have h2 : Vᶜ.card - 1 - (eL.symm ⟨a, mem_compl.mpr ha⟩).val =
          Vᶜ.card - 1 - (eL.symm ⟨b, mem_compl.mpr hb⟩).val := congrArg Fin.val h1
      have hlt_a := (eL.symm ⟨a, mem_compl.mpr ha⟩).isLt
      have hlt_b := (eL.symm ⟨b, mem_compl.mpr hb⟩).isLt
      have h3 : eL.symm ⟨a, mem_compl.mpr ha⟩ = eL.symm ⟨b, mem_compl.mpr hb⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (eL.symm.injective h3)
  let π : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hπ_apply : ∀ i, π i = f i := fun _ => rfl
  -- Strict decrease on Lᶜ
  have hf_anti_Lc : ∀ a ∈ Lᶜ, ∀ b ∈ Lᶜ, a < b → f b < f a := by
    intro a ha b hb hab
    have ha' : a ∉ L := mem_compl.mp ha
    have hb' : b ∉ L := mem_compl.mp hb
    dsimp only [f]; rw [dif_neg ha', dif_neg hb']
    have hlt_idx : (eL.symm ⟨a, ha⟩).val < (eL.symm ⟨b, hb⟩).val :=
      eL.symm.strictMono (show (⟨a, ha⟩ : ↥Lᶜ) < ⟨b, hb⟩ from hab)
    have hlt_b := (eL.symm ⟨b, hb⟩).isLt
    exact eV.strictMono (show (⟨Vᶜ.card - 1 - (eL.symm ⟨b, hb⟩).val, _⟩ : Fin Vᶜ.card) <
      ⟨Vᶜ.card - 1 - (eL.symm ⟨a, ha⟩).val, _⟩ by
        show Vᶜ.card - 1 - (eL.symm ⟨b, hb⟩).val < Vᶜ.card - 1 - (eL.symm ⟨a, ha⟩).val; omega)
  -- Key lemma: for i ∉ L, let j be the largest element of L < i; then f j < f i!
  have hf_gt_prev : ∀ i : Fin m, i ∉ L →
      ∃ j ∈ L, j < i ∧ f j < f i := by
    intro i hi
    let Llt : Finset (Fin m) := L.filter fun j => j < i
    have hi_pos : 0 < i.val := by
      by_contra h0; push_neg at h0
      have hi0 : i = ⟨0, hm_pos⟩ := Fin.ext (by show i.val = 0; omega)
      exact hi (hi0 ▸ h0_mem_L)
    have hne : Llt.Nonempty := ⟨⟨0, hm_pos⟩, mem_filter.mpr ⟨h0_mem_L, hi_pos⟩⟩
    let j := Llt.max' hne
    have hj_mem : j ∈ Llt := Finset.max'_mem Llt hne
    have hjL : j ∈ L := (mem_filter.mp hj_mem).1
    have hji : j < i := (mem_filter.mp hj_mem).2
    rcases mem_image.mp hjL with ⟨k, hk, hgk_eq⟩
    have hji_k : g k < i := hgk_eq.symm ▸ hji
    -- Show i.val ≤ k.val
    have hik : i.val ≤ k.val := by
      by_cases hk1 : k.val + 1 < m
      · rcases hnext_peak ⟨k.val + 1, hk1⟩ with ⟨k', hk'pk, _, hgk'⟩
        have hgk'_gt : g k < g k' := by
          rw [hgk']; exact (mem_filter.mp hk).2 hk1
        have hgk'_ge_i : i < g k' := by
          by_contra hle_i; push_neg at hle_i
          have hne_i : g k' ≠ i := fun h => hi (h ▸ mem_image.mpr ⟨k', hk'pk, rfl⟩)
          have hlt_i : g k' < i := lt_of_le_of_ne hle_i hne_i
          have hle_j : g k' ≤ g k := hgk_eq ▸ Finset.le_max' Llt (g k')
            (mem_filter.mpr ⟨mem_image.mpr ⟨k', hk'pk, rfl⟩, hlt_i⟩)
          exact not_le_of_gt hgk'_gt hle_j
        have hle_k1 := hle ⟨k.val + 1, hk1⟩
        rw [← hgk'] at hle_k1
        change i.val < (g k').val at hgk'_ge_i
        change (g k').val ≤ k.val + 1 at hle_k1
        omega
      · have := i.isLt; omega
    -- Now compare rank of i in Lᶜ with count of elements of Vᶜ > flip k!
    -- Count of {a ∈ L | a ≤ i} = {t ∈ peakKs | t ≤ k}.card
    have hL_le : (L.filter fun a => a ≤ i).card = (peakKs.filter fun t => t ≤ k).card := by
      have heq : (peakKs.filter fun t => t ≤ k).image g = L.filter fun a => a ≤ i := by
        ext a; simp only [mem_image, mem_filter, L]
        constructor
        · rintro ⟨t, ⟨htpk, htk⟩, rfl⟩
          exact ⟨⟨t, htpk, rfl⟩, le_trans (hmon htk) (le_of_lt hji_k)⟩
        · rintro ⟨⟨t, htpk, rfl⟩, hgt_i⟩
          refine ⟨t, ⟨htpk, ?_⟩, rfl⟩
          have hgt_lt : g t < i := lt_of_le_of_ne hgt_i (fun h => hi (h ▸ mem_image.mpr ⟨t, htpk, rfl⟩))
          have hgt_le : g t ≤ g k := hgk_eq ▸ Finset.le_max' Llt (g t)
            (mem_filter.mpr ⟨mem_image.mpr ⟨t, htpk, rfl⟩, hgt_lt⟩)
          by_contra hkt; push_neg at hkt
          exact not_le_of_gt (hg_strict k hk t htpk hkt) hgt_le
      rw [← heq]
      exact Finset.card_image_of_injOn (fun a ha b hb hab =>
        hg_inj (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab)
    -- Count of {a : Fin m | a ≤ i} = i.val + 1
    have hall_le : (Finset.univ.filter fun a : Fin m => a ≤ i).card = i.val + 1 := by
      have hsub : (Finset.univ.filter fun a : Fin m => a ≤ i) =
          (Finset.range (i.val + 1)).attach.image
            (fun x => (⟨x.1, by have := mem_range.mp x.2; have := i.isLt; omega⟩ : Fin m)) := by
        ext a; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists]
        constructor
        · intro ha; exact ⟨a.val, mem_range.mpr (by change a.val ≤ i.val at ha; omega), Fin.ext rfl⟩
        · rintro ⟨x, hx, hax⟩; rw [← hax]; have := mem_range.mp hx; change x ≤ i.val; omega
      rw [hsub, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    -- Count of {a ∈ Lᶜ | a ≤ i} = (i.val + 1) - (peakKs.filter (· ≤ k)).card
    have hLc_le : (Lᶜ.filter fun a => a ≤ i).card + (peakKs.filter fun t => t ≤ k).card = i.val + 1 := by
      rw [← hL_le, ← Finset.card_union_of_disjoint]
      · rw [← hall_le]; congr 1; ext a; simp [mem_union, mem_filter, mem_compl]; tauto
      · exact Finset.disjoint_left.mpr fun a ha1 ha2 => (mem_compl.mp (mem_filter.mp ha1).1) (mem_filter.mp ha2).1
    -- Notice (eL.symm ⟨i, _⟩).val + 1 = (Lᶜ.filter (· ≤ i)).card
    have hrank_i : (eL.symm ⟨i, mem_compl.mpr hi⟩).val + 1 = (Lᶜ.filter fun a => a ≤ i).card := by
      let r := eL.symm ⟨i, mem_compl.mpr hi⟩
      have hsub : (Lᶜ.filter fun a => a ≤ i) =
          (Finset.range (r.val + 1)).attach.image
            (fun x => (eL ⟨x.1, by have := mem_range.mp x.2; have := r.isLt; omega⟩).val) := by
        ext a; simp only [mem_filter, mem_image, mem_attach, Subtype.exists]
        constructor
        · rintro ⟨haLc, hai⟩
          let ra := eL.symm ⟨a, haLc⟩
          have hle_r : ra ≤ r := eL.symm.monotone (show (⟨a, haLc⟩ : ↥Lᶜ) ≤ ⟨i, mem_compl.mpr hi⟩ from hai)
          refine ⟨ra.val, mem_range.mpr (by change ra.val ≤ r.val at hle_r; omega), trivial, ?_⟩
          have : eL ⟨ra.val, _⟩ = eL ra := rfl
          rw [this, OrderIso.apply_symm_apply]
        · rintro ⟨x, hx, _, ha_eq⟩
          rw [← ha_eq]
          refine ⟨(eL _).2, ?_⟩
          have hle_r : (⟨x, by have := mem_range.mp hx; have := r.isLt; omega⟩ : Fin Lᶜ.card) ≤ r := by
            have := mem_range.mp hx; show x ≤ r.val; omega
          have h := eL.monotone hle_r
          change ((eL ⟨x, _⟩ : ↥Lᶜ) : Fin m) ≤ (eL r : Fin m) at h
          simpa [r] using h
      rw [hsub, Finset.card_image_of_injective _ (fun a b h =>
          Subtype.ext (congrArg Fin.val (eL.injective (Subtype.ext h)))),
        Finset.card_attach, Finset.card_range]
    -- Count of {v ∈ V | flip k < v} = {t ∈ peakKs | t < k}.card = (peakKs.filter (· ≤ k)).card - 1
    have hV_gt : (V.filter fun v => flip k < v).card + 1 = (peakKs.filter fun t => t ≤ k).card := by
      have h1 : (peakKs.filter fun t => t < k).image flip = V.filter fun v => flip k < v := by
        ext v; simp only [mem_image, mem_filter, V]
        constructor
        · rintro ⟨t, ⟨htpk, htk⟩, rfl⟩
          refine ⟨⟨t, htpk, rfl⟩, ?_⟩
          dsimp [flip]; change m - 1 - k.val < m - 1 - t.val
          change t.val < k.val at htk; have := k.isLt; omega
        · rintro ⟨⟨t, htpk, rfl⟩, hlt⟩
          refine ⟨t, ⟨htpk, ?_⟩, rfl⟩
          dsimp [flip] at hlt; change m - 1 - k.val < m - 1 - t.val at hlt
          change t.val < k.val; have := t.isLt; have := k.isLt; omega
      rw [← h1, Finset.card_image_of_injective _ hflip_inj]
      have h2 : (peakKs.filter fun t => t ≤ k) = insert k (peakKs.filter fun t => t < k) := by
        ext t; simp only [mem_filter, mem_insert]; constructor
        · rintro ⟨ht, hle⟩; rcases lt_or_eq_of_le hle with h | rfl
          · exact Or.inr ⟨ht, h⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨ht, h⟩)
          · exact ⟨hk, le_refl _⟩
          · exact ⟨ht, le_of_lt h⟩
      rw [h2, Finset.card_insert_of_notMem (by simp)]
    -- Count of {v : Fin m | flip k < v} = k.val
    have hall_gt : (Finset.univ.filter fun v : Fin m => flip k < v).card = k.val := by
      have hsub : (Finset.univ.filter fun v : Fin m => flip k < v) =
          (Finset.range k.val).attach.image
            (fun x => (⟨m - 1 - x.1, by have := mem_range.mp x.2; have := k.isLt; omega⟩ : Fin m)) := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, flip]
        constructor
        · intro hv; change m - 1 - k.val < v.val at hv
          exact ⟨m - 1 - v.val, mem_range.mpr (by have := v.isLt; have := k.isLt; omega),
            Fin.ext (show m - 1 - (m - 1 - v.val) = v.val by have := v.isLt; omega)⟩
        · rintro ⟨x, hx, hvx⟩; rw [← hvx]; show m - 1 - k.val < m - 1 - x
          have := mem_range.mp hx; have := k.isLt; omega
      rw [hsub, Finset.card_image_of_injective _ (fun a b h => by
          have h' : m - 1 - a.1 = m - 1 - b.1 := congrArg Fin.val h
          have := mem_range.mp a.2; have := mem_range.mp b.2; have := k.isLt
          exact Subtype.ext (by omega)),
        Finset.card_attach, Finset.card_range]
    -- Count of {v ∈ Vᶜ | flip k < v} = k.val - (V.filter (flip k < ·)).card ≥ (eL.symm ⟨i, _⟩).val + 1!
    have hVc_gt : (Vᶜ.filter fun v => flip k < v).card + (V.filter fun v => flip k < v).card = k.val := by
      rw [← Finset.card_union_of_disjoint]
      · rw [← hall_gt]; congr 1; ext v; simp [mem_union, mem_filter, mem_compl]; tauto
      · exact Finset.disjoint_left.mpr fun v hv1 hv2 => (mem_compl.mp (mem_filter.mp hv1).1) (mem_filter.mp hv2).1
    have hge_count : (eL.symm ⟨i, mem_compl.mpr hi⟩).val + 1 ≤ (Vᶜ.filter fun v => flip k < v).card := by
      omega
    -- Therefore, the (Vᶜ.card - 1 - rank(i))-th element of Vᶜ is > flip k!
    have hfi_gt : flip k < f i := by
      dsimp only [f]; rw [dif_neg hi]
      let idx : Fin Vᶜ.card := ⟨Vᶜ.card - 1 - (eL.symm ⟨i, mem_compl.mpr hi⟩).val, by
        have := (eL.symm ⟨i, mem_compl.mpr hi⟩).isLt; omega⟩
      by_contra hle_v; push_neg at hle_v
      -- Then every element of Vᶜ.filter (flip k < ·) has eV-index > idx!
      have hsub : (Vᶜ.filter fun v => flip k < v) ⊆
          ((Finset.univ : Finset (Fin Vᶜ.card)).filter fun q => idx < q).image (fun q => (eV q).val) := by
        intro v hv
        rcases mem_filter.mp hv with ⟨hvVc, hvgt⟩
        refine mem_image.mpr ⟨eV.symm ⟨v, hvVc⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
        by_contra hq; push_neg at hq
        have h1 : (eV (eV.symm ⟨v, hvVc⟩)).val ≤ (eV idx).val := eV.monotone hq
        have hvv : (eV (eV.symm ⟨v, hvVc⟩)).val = v := by simp
        rw [hvv] at h1
        exact not_lt_of_ge (le_trans h1 hle_v) hvgt
      have hcard_hi : (((Finset.univ : Finset (Fin Vᶜ.card)).filter fun q => idx < q).image
          (fun q => (eV q).val)).card ≤ Vᶜ.card - 1 - idx.val := by
        calc _ ≤ ((Finset.univ : Finset (Fin Vᶜ.card)).filter fun q => idx < q).card :=
              Finset.card_image_le
          _ = Vᶜ.card - 1 - idx.val := by
              have hsub2 : ((Finset.univ : Finset (Fin Vᶜ.card)).filter fun q => idx < q) =
                  (Finset.range (Vᶜ.card - 1 - idx.val)).attach.image
                    (fun x => (⟨idx.val + 1 + x.1, by have := mem_range.mp x.2; have := idx.isLt; omega⟩ : Fin Vᶜ.card)) := by
                ext q; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists]
                constructor
                · intro hq; change idx.val < q.val at hq
                  exact ⟨q.val - idx.val - 1, mem_range.mpr (by have := q.isLt; omega),
                    Fin.ext (show idx.val + 1 + (q.val - idx.val - 1) = q.val by omega)⟩
                · rintro ⟨x, hx, hqx⟩; rw [← hqx]; show idx.val < idx.val + 1 + x; omega
              rw [hsub2, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
                  have h' : idx.val + 1 + a.1 = idx.val + 1 + b.1 := congrArg Fin.val h; omega)),
                Finset.card_attach, Finset.card_range]
      have hle_c := le_trans (Finset.card_le_card hsub) hcard_hi
      dsimp only [idx] at hle_c
      have := (eL.symm ⟨i, mem_compl.mpr hi⟩).isLt
      omega
    exact ⟨g k, mem_image.mpr ⟨k, hk, rfl⟩, hji_k, by rw [hf_on_peak k hk]; exact hfi_gt⟩
  -- Every j ∈ L is an LR-min of f!
  have hf_lr_L : ∀ j ∈ L, ∀ a : Fin m, a < j → f j < f a := by
    intro j hj a haj
    rcases mem_image.mp hj with ⟨kj, hkj, rfl⟩
    by_cases ha : a ∈ L
    · rcases mem_image.mp ha with ⟨ka, hka, rfl⟩
      have hlt_k : ka < kj := by
        by_contra hle_k; push_neg at hle_k
        rcases eq_or_lt_of_le hle_k with rfl | hgt
        · exact lt_irrefl _ haj
        · exact not_lt_of_gt (hg_strict kj hkj ka hka hgt) haj
      rw [hf_on_peak kj hkj, hf_on_peak ka hka]
      dsimp [flip]; change m - 1 - kj.val < m - 1 - ka.val
      change ka.val < kj.val at hlt_k; have := kj.isLt; omega
    · rcases hf_gt_prev a ha with ⟨j', hj'L, hj'a, hfj'a⟩
      have hj'j : j' < g kj := lt_trans hj'a haj
      rcases mem_image.mp hj'L with ⟨kj', hkj', rfl⟩
      have hlt_k : kj' < kj := by
        by_contra hle_k; push_neg at hle_k
        rcases eq_or_lt_of_le hle_k with rfl | hgt
        · exact lt_irrefl _ hj'j
        · exact not_lt_of_gt (hg_strict kj hkj kj' hkj' hgt) hj'j
      have h1 : f (g kj) < f (g kj') := by
        rw [hf_on_peak kj hkj, hf_on_peak kj' hkj']
        dsimp [flip]; change m - 1 - kj.val < m - 1 - kj'.val
        change kj'.val < kj.val at hlt_k; have := kj.isLt; omega
      exact lt_trans h1 hfj'a
  -- Now prove π ∈ Perm123 m!
  have hπ_123 : π ∈ Perm123 m := by
    refine mem_filter.mpr ⟨mem_univ _, fun a b c hab hbc ⟨h1, h2⟩ => ?_⟩
    rw [hπ_apply, hπ_apply] at h1
    rw [hπ_apply, hπ_apply] at h2
    have hbLc : b ∈ Lᶜ := mem_compl.mpr fun hbL => not_lt_of_gt (hf_lr_L b hbL a hab) h1
    have hcLc : c ∈ Lᶜ := mem_compl.mpr fun hcL => not_lt_of_gt (hf_lr_L c hcL b hbc) h2
    exact not_lt_of_gt (hf_anti_Lc b hbLc c hcLc hbc) h2
  -- And prove permToDyck π = g!
  have hπ_dyck : permToDyck π = g := by
    funext k
    rcases hnext_peak k with ⟨t, htpk, hkt, hgt⟩
    rw [← hgt]
    apply le_antisymm
    · refine Finset.min'_le _ (g t) (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [hπ_apply, hf_on_peak t htpk]
      dsimp [flip]; change m - 1 - t.val ≤ m - 1 - k.val
      change k.val ≤ t.val at hkt; omega
    · refine Finset.le_min' _ _ _ ?_
      intro i hi
      have hfi_le : (f i).val ≤ m - 1 - k.val := (mem_filter.mp hi).2
      by_contra hlt; push_neg at hlt
      -- i < g t implies f i > m - 1 - k!
      -- Wait: if i ∈ L, say i = g s with s ∈ peakKs, then s < t. Could k ≤ s < t?
      -- NO! Because g s < g t = g k, contradicting hmon (k ≤ s → g k ≤ g s)!
      have hgt_k : m - 1 - k.val < (f i).val := by
        by_cases hiL : i ∈ L
        · rcases mem_image.mp hiL with ⟨s, hspk, rfl⟩
          have hsk : s < k := by
            by_contra hks; push_neg at hks
            have h1 : g k ≤ g s := hmon hks
            rw [← hgt] at h1
            exact not_le_of_gt hlt h1
          rw [hf_on_peak s hspk]
          dsimp [flip]; change m - 1 - k.val < m - 1 - s.val
          change s.val < k.val at hsk; have := k.isLt; omega
        · rcases hf_gt_prev i hiL with ⟨j', hj'L, hj'i, hfj'i⟩
          have hj'lt : j' < g t := lt_trans hj'i hlt
          rcases mem_image.mp hj'L with ⟨s, hspk, rfl⟩
          have hsk : s < k := by
            by_contra hks; push_neg at hks
            have h1 : g k ≤ g s := hmon hks
            rw [← hgt] at h1
            exact not_le_of_gt hj'lt h1
          have h1 : m - 1 - k.val < (f (g s)).val := by
            rw [hf_on_peak s hspk]
            dsimp [flip]; change m - 1 - k.val < m - 1 - s.val
            change s.val < k.val at hsk; have := k.isLt; omega
          exact lt_trans h1 hfj'i
      omega
  exact ⟨π, hπ_123, hπ_dyck⟩

/-!
## Part 5: Standardization of 123-avoiding double-occurrence words
-/

private lemma a_eq_card_perm123_filter (n : ℕ) :
    a n = ((Perm123 (2 * n)).filter fun π =>
      ∀ c : Fin n, π.symm ⟨2 * c.val + 1, by omega⟩ < π.symm ⟨2 * c.val, by omega⟩).card := by
  classical
  unfold a
  -- Map a valid word w to a permutation π via standardization:
  -- first occurrence of c maps to 2c+1, second occurrence maps to 2c.
  let stdFun (w : Fin (2 * n) → Fin n) (i : Fin (2 * n)) : Fin (2 * n) :=
    if ∀ j : Fin (2 * n), j < i → w j ≠ w i then
      ⟨2 * (w i).val + 1, by have := (w i).isLt; omega⟩
    else
      ⟨2 * (w i).val, by have := (w i).isLt; omega⟩
  have hstd_inj : ∀ w : Fin (2 * n) → Fin n,
      (∀ c : Fin n, (Finset.univ.filter fun i => w i = c).card = 2) →
      Function.Injective (stdFun w) := by
    intro w hcnt i₁ i₂ heq
    have hval := congrArg Fin.val heq
    dsimp only [stdFun] at hval
    have hw_eq : w i₁ = w i₂ := by
      apply Fin.ext
      have hval' := hval
      split_ifs at hval' <;> simp only at hval' <;> omega
    -- Now both i₁, i₂ are in S = univ.filter (fun i => w i = w i₁), which has card 2!
    let S : Finset (Fin (2 * n)) := Finset.univ.filter fun i => w i = w i₁
    have hScard : S.card = 2 := hcnt (w i₁)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- i₁ < i₂ with w i₁ = w i₂: so i₂ is NOT the first occurrence
      have hnot2 : ¬ ∀ j : Fin (2 * n), j < i₂ → w j ≠ w i₂ := fun h => h i₁ hlt hw_eq
      rw [if_neg hnot2] at hval
      by_cases h1 : ∀ j : Fin (2 * n), j < i₁ → w j ≠ w i₁
      · rw [if_pos h1] at hval; simp only [hw_eq] at hval; omega
      · -- Then there is i₀ < i₁ < i₂ all with w = w i₁, contradicting S.card = 2!
        push_neg at h1
        rcases h1 with ⟨i₀, hi₀1, hwi₀⟩
        have hsub : ({i₀, i₁, i₂} : Finset (Fin (2 * n))) ⊆ S := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ _, hwi₀⟩
          · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
          · exact mem_filter.mpr ⟨mem_univ _, hw_eq.symm⟩
        have hc3 : ({i₀, i₁, i₂} : Finset (Fin (2 * n))).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [ne_of_lt hlt]
          · simp [ne_of_lt hi₀1, ne_of_lt (lt_trans hi₀1 hlt)]
        have := Finset.card_le_card hsub; omega
    · -- Symmetric: i₂ < i₁
      have hnot1 : ¬ ∀ j : Fin (2 * n), j < i₁ → w j ≠ w i₁ := fun h => h i₂ hgt hw_eq.symm
      rw [if_neg hnot1] at hval
      by_cases h2 : ∀ j : Fin (2 * n), j < i₂ → w j ≠ w i₂
      · rw [if_pos h2] at hval; simp only [hw_eq] at hval; omega
      · push_neg at h2
        rcases h2 with ⟨i₀, hi₀2, hwi₀⟩
        have hsub : ({i₀, i₂, i₁} : Finset (Fin (2 * n))) ⊆ S := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ _, hwi₀.trans hw_eq.symm⟩
          · exact mem_filter.mpr ⟨mem_univ _, hw_eq.symm⟩
          · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
        have hc3 : ({i₀, i₂, i₁} : Finset (Fin (2 * n))).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [ne_of_lt hgt]
          · simp [ne_of_lt hi₀2, ne_of_lt (lt_trans hi₀2 hgt)]
        have := Finset.card_le_card hsub; omega
  refine Finset.card_bij
    (fun (w : Fin (2 * n) → Fin n) hw =>
      Equiv.ofBijective (stdFun w)
        (Finite.injective_iff_bijective.mp (hstd_inj w (mem_filter.mp hw).2.1)))
    ?_ ?_ ?_
  · intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hcnt, havoid⟩
    let π := Equiv.ofBijective (stdFun w) (Finite.injective_iff_bijective.mp (hstd_inj w hcnt))
    have hπ_apply : ∀ i, π i = stdFun w i := fun _ => rfl
    have hdiv2 : ∀ i, (π i).val / 2 = (w i).val := by
      intro i; rw [hπ_apply]; dsimp only [stdFun]; split_ifs <;> simp only <;> omega
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun i j k hij hjk ⟨h1, h2⟩ => ?_⟩, ?_⟩
    · -- If π i < π j < π k, then w i < w j < w k!
      have hwij : w i < w j := by
        have hle : (w i).val ≤ (w j).val := by
          rw [← hdiv2 i, ← hdiv2 j]; exact Nat.div_le_div_right (le_of_lt h1)
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hnotj : ¬ ∀ t : Fin (2 * n), t < j → w t ≠ w j :=
          fun h => h i hij heq
        have hvalj : (π j).val = 2 * (w j).val := by
          rw [hπ_apply]; dsimp only [stdFun]; rw [if_neg hnotj]
        have hvali : (π i).val ≥ 2 * (w i).val := by
          rw [hπ_apply]; dsimp only [stdFun]; split_ifs <;> simp only <;> omega
        change (π i).val < (π j).val at h1
        have heqv : (w i).val = (w j).val := congrArg Fin.val heq
        omega
      have hwjk : w j < w k := by
        have hle : (w j).val ≤ (w k).val := by
          rw [← hdiv2 j, ← hdiv2 k]; exact Nat.div_le_div_right (le_of_lt h2)
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hnotk : ¬ ∀ t : Fin (2 * n), t < k → w t ≠ w k :=
          fun h => h j hjk heq
        have hvalk : (π k).val = 2 * (w k).val := by
          rw [hπ_apply]; dsimp only [stdFun]; rw [if_neg hnotk]
        have hvalj : (π j).val ≥ 2 * (w j).val := by
          rw [hπ_apply]; dsimp only [stdFun]; split_ifs <;> simp only <;> omega
        change (π j).val < (π k).val at h2
        have heqv : (w j).val = (w k).val := congrArg Fin.val heq
        omega
      exact havoid i j k hij hjk ⟨hwij, hwjk⟩
    · intro c
      let i1 := π.symm ⟨2 * c.val + 1, by omega⟩
      let i2 := π.symm ⟨2 * c.val, by omega⟩
      have h1eq : stdFun w i1 = ⟨2 * c.val + 1, by omega⟩ := Equiv.apply_symm_apply π _
      have h2eq : stdFun w i2 = ⟨2 * c.val, by omega⟩ := Equiv.apply_symm_apply π _
      have hw1 : w i1 = c := Fin.ext (by
        have h := congrArg Fin.val h1eq
        dsimp only [stdFun] at h; split_ifs at h <;> simp only [Fin.val_mk] at h <;> omega)
      have hw2 : w i2 = c := Fin.ext (by
        have h := congrArg Fin.val h2eq
        dsimp only [stdFun] at h; split_ifs at h <;> simp only [Fin.val_mk] at h <;> omega)
      have hfirst1 : ∀ j : Fin (2 * n), j < i1 → w j ≠ w i1 := by
        by_contra hnot
        have h := congrArg Fin.val h1eq
        dsimp only [stdFun] at h
        rw [if_neg hnot] at h
        simp only [Fin.val_mk] at h
        omega
      by_contra hle; push_neg at hle
      have hne : i2 ≠ i1 := fun h => by
        have h' := congrArg π h; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
        have h'' := congrArg Fin.val h'; simp only [Fin.val_mk] at h''; omega
      exact hfirst1 i2 (lt_of_le_of_ne hle hne) (hw2.trans hw1.symm)
  · intro w₁ hw₁ w₂ hw₂ heq
    funext i
    apply Fin.ext
    have hi : (stdFun w₁ i).val / 2 = (stdFun w₂ i).val / 2 :=
      congrArg (fun (π : Equiv.Perm (Fin (2 * n))) => (π i).val / 2) heq
    dsimp only [stdFun] at hi
    split_ifs at hi <;> simp only [Fin.val_mk] at hi <;> omega
  · intro π hπ
    rcases mem_filter.mp hπ with ⟨hπ123, horder⟩
    have havoid := (mem_filter.mp hπ123).2
    let w : Fin (2 * n) → Fin n := fun i => ⟨(π i).val / 2, by have := (π i).isLt; omega⟩
    have hcnt : ∀ c : Fin n, (Finset.univ.filter fun i => w i = c).card = 2 := by
      intro c
      let p1 := π.symm ⟨2 * c.val + 1, by omega⟩
      let p2 := π.symm ⟨2 * c.val, by omega⟩
      have hne : p1 ≠ p2 := ne_of_lt (horder c)
      have hset : (Finset.univ.filter fun i => w i = c) = {p1, p2} := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, w]
        constructor
        · intro hwi
          have hdiv : (π i).val / 2 = c.val := congrArg Fin.val hwi
          have hcases : (π i).val = 2 * c.val + 1 ∨ (π i).val = 2 * c.val := by omega
          rcases hcases with h1 | h2
          · left; exact (π.symm_apply_eq.mpr (Fin.ext h1.symm)).symm
          · right; exact (π.symm_apply_eq.mpr (Fin.ext h2.symm)).symm
        · rintro (rfl | rfl)
          · apply Fin.ext; dsimp [p1]; rw [Equiv.apply_symm_apply]; simp only [Fin.val_mk]; omega
          · apply Fin.ext; dsimp [p2]; rw [Equiv.apply_symm_apply]; simp only [Fin.val_mk]; omega
      rw [hset, Finset.card_pair hne]
    have hw_avoid : ∀ i j k : Fin (2 * n), i < j → j < k → ¬ (w i < w j ∧ w j < w k) := by
      intro i j k hij hjk ⟨h1, h2⟩
      change (π i).val / 2 < (π j).val / 2 at h1
      change (π j).val / 2 < (π k).val / 2 at h2
      exact havoid i j k hij hjk ⟨by change (π i).val < (π j).val; omega,
        by change (π j).val < (π k).val; omega⟩
    have hw_mem : w ∈ (Finset.univ : Finset (Fin (2 * n) → Fin n)).filter fun w =>
        (∀ c : Fin n, (Finset.univ.filter fun i => w i = c).card = 2) ∧
          ∀ i j k : Fin (2 * n), i < j → j < k → ¬ (w i < w j ∧ w j < w k) :=
      mem_filter.mpr ⟨mem_univ _, hcnt, hw_avoid⟩
    refine ⟨w, hw_mem, ?_⟩
    ext i
    change (stdFun w i).val = (π i).val
    dsimp only [stdFun]
    let c := w i
    have hdiv : (π i).val / 2 = c.val := rfl
    have hcases : (π i).val = 2 * c.val + 1 ∨ (π i).val = 2 * c.val := by omega
    rcases hcases with h1 | h2
    · have hi_eq : i = π.symm ⟨2 * c.val + 1, by omega⟩ :=
        (π.symm_apply_eq.mpr (Fin.ext h1.symm)).symm
      have hfirst : ∀ j : Fin (2 * n), j < i → w j ≠ w i := by
        intro j hji hwj
        have hjdiv : (π j).val / 2 = c.val := congrArg Fin.val hwj
        have hjcases : (π j).val = 2 * c.val + 1 ∨ (π j).val = 2 * c.val := by omega
        rcases hjcases with hj1 | hj2
        · have hj_eq : j = i := π.injective (Fin.ext (hj1.trans h1.symm))
          exact ne_of_lt hji hj_eq
        · have hj_eq : j = π.symm ⟨2 * c.val, by omega⟩ :=
            (π.symm_apply_eq.mpr (Fin.ext hj2.symm)).symm
          exact not_lt_of_gt (horder c) (lt_of_lt_of_eq (hj_eq ▸ hji) hi_eq)
      rw [if_pos hfirst]; exact h1.symm
    · have hi_eq : i = π.symm ⟨2 * c.val, by omega⟩ :=
        (π.symm_apply_eq.mpr (Fin.ext h2.symm)).symm
      have hnotfirst : ¬ ∀ j : Fin (2 * n), j < i → w j ≠ w i := by
        intro h
        let j := π.symm ⟨2 * c.val + 1, by omega⟩
        have hji : j < i := by rw [hi_eq]; exact horder c
        have hwj : w j = w i := Fin.ext (by
          change (π j).val / 2 = c.val
          dsimp only [j]; rw [Equiv.apply_symm_apply]; simp only [Fin.val_mk]; omega)
        exact h j hji hwj
      rw [if_neg hnotfirst]; exact h2.symm

open Classical in
private lemma a_eq_card_dyck_no_odd_bad (n : ℕ) :
    a n = ((Dyck (2 * n)).filter fun g =>
      ∀ j : Fin n, ¬ hasBad (2 * n) (2 * j.val + 1) g).card := by
  classical
  rw [a_eq_card_perm123_filter]
  refine Finset.card_bij
    (fun (π : Equiv.Perm (Fin (2 * n))) _ => permToDyck π)
    ?_ ?_ ?_
  · intro π hπ
    rcases mem_filter.mp hπ with ⟨hπ123, horder⟩
    refine mem_filter.mpr ⟨permToDyck_mem_dyck π, fun j => ?_⟩
    let c : Fin n := ⟨n - 1 - j.val, by have := j.isLt; omega⟩
    have hv : 2 * c.val + 1 < 2 * n := by dsimp [c]; have := j.isLt; omega
    have hidx : 2 * n - 1 - 2 * c.val = 2 * j.val + 1 := by
      dsimp [c]; have := j.isLt; omega
    rw [← hidx, ← permToDyck_hasBad_iff π hπ123 hv]
    exact not_lt_of_gt (horder c)
  · intro π₁ hπ₁ π₂ hπ₂ heq
    exact permToDyck_injOn (mem_filter.mp hπ₁).1 (mem_filter.mp hπ₂).1 heq
  · intro g hg
    rcases mem_filter.mp hg with ⟨hgD, hnobad⟩
    rcases permToDyck_surjOn hgD with ⟨π, hπ123, rfl⟩
    refine ⟨π, mem_filter.mpr ⟨hπ123, fun c => ?_⟩, rfl⟩
    let j : Fin n := ⟨n - 1 - c.val, by have := c.isLt; omega⟩
    have hv : 2 * c.val + 1 < 2 * n := by have := c.isLt; omega
    have hidx : 2 * n - 1 - 2 * c.val = 2 * j.val + 1 := by
      dsimp [j]; have := c.isLt; omega
    have hnot := hnobad j
    rw [← hidx, ← permToDyck_hasBad_iff π hπ123 hv] at hnot
    push_neg at hnot
    refine lt_of_le_of_ne hnot ?_
    intro heq
    have h := congrArg Fin.val (π.symm.injective heq); simp only [Fin.val_mk] at h; omega

private lemma a_eq_sum_int (n : ℕ) :
    (a n : ℤ) = ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * (n.choose k : ℤ) * (catalan (2 * n - k) : ℤ) := by
  rw [a_eq_card_dyck_no_odd_bad, card_dyck_no_odd_bad]

/-!
## Part 6: Hypergeometric identity and integral identity
-/

private lemma integral_sin_pow_half_pi (m : ℕ) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ (2 * m) =
      (Real.pi / 2) * ((2 * m).choose m : ℝ) / 4 ^ m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, integral_sin_pow]
    simp only [Real.sin_zero, zero_pow (Nat.succ_ne_zero _), zero_mul,
      Real.cos_pi_div_two, mul_zero, sub_self, zero_div, zero_add]
    rw [ih]
    have hch : (((2 * (m + 1)).choose (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) =
        2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
      have hnat : (2 * (m + 1)).choose (m + 1) * (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
        have h1 := Nat.choose_succ_right_eq (2 * m + 2) (m + 1)
        -- (2m+2).choose (m+1) * (m+1) = (2m+2).choose m * (m+2)? Wait: use centralBinom_succ!
        have hcb := Nat.succ_mul_centralBinom_succ m
        simp only [Nat.centralBinom_eq_two_mul_choose] at hcb
        linarith
      exact_mod_cast hnat
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
    rw [show 2 * (m + 1) = 2 * m + 2 by ring] at hch
    rw [pow_succ]
    push_cast at hch ⊢
    linear_combination -2 * (4 : ℝ) ^ m * hch

private lemma integral_cos_sq_sin_pow_half_pi (m : ℕ) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), 2 * Real.cos x ^ 2 * Real.sin x ^ (2 * m) =
      (Real.pi / 2) * (catalan m : ℝ) / 4 ^ m := by
  have hrew : ∀ x : ℝ, 2 * Real.cos x ^ 2 * Real.sin x ^ (2 * m) =
      2 * Real.sin x ^ (2 * m) - 2 * Real.sin x ^ (2 * (m + 1)) := by
    intro x
    have hsc : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
    have hpow : Real.sin x ^ (2 * (m + 1)) = Real.sin x ^ 2 * Real.sin x ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 + 2 * m by ring, pow_add]
    rw [hsc, hpow]; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_pow_half_pi m, integral_sin_pow_half_pi (m + 1)]
  have hcat : (catalan m : ℝ) * ((m : ℝ) + 1) = ((2 * m).choose m : ℝ) := by
    have hnat : catalan m * (m + 1) = (2 * m).choose m := by
      rw [← Nat.centralBinom_eq_two_mul_choose, catalan_eq_centralBinom_div]
      exact Nat.div_mul_cancel (Nat.succ_dvd_centralBinom m)
    exact_mod_cast hnat
  have hch : (((2 * (m + 1)).choose (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) =
      2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
    have hnat : (2 * (m + 1)).choose (m + 1) * (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
      have hcb := Nat.succ_mul_centralBinom_succ m
      simp only [Nat.centralBinom_eq_two_mul_choose] at hcb
      linarith
    exact_mod_cast hnat
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
  field_simp
  rw [pow_succ]
  apply mul_right_cancel₀ hm1
  linear_combination -2 * (4 : ℝ) ^ m * hch - 4 * (4 : ℝ) ^ m * hcat

private lemma integral_eq_sum (n : ℕ) :
    2 / Real.pi * ∫ t in (0 : ℝ)..1, Real.sqrt ((1 - t) / t) * (16 * t ^ 2 - 4 * t) ^ n =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * (catalan (2 * n - k) : ℝ) := by
  have hint : ∫ t in (0 : ℝ)..1, Real.sqrt ((1 - t) / t) * (16 * t ^ 2 - 4 * t) ^ n =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        2 * Real.cos θ ^ 2 * (16 * (Real.sin θ ^ 2) ^ 2 - 4 * Real.sin θ ^ 2) ^ n := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    let φ : ℝ → ℝ := fun θ => Real.sin θ ^ 2
    let φ' : ℝ → ℝ := fun θ => 2 * Real.sin θ * Real.cos θ
    have himg : φ '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioo (0 : ℝ) 1 := by
      ext t
      simp only [Set.mem_image, Set.mem_Ioo, φ]
      constructor
      · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
        have hs0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
        have hs1 : Real.sin θ < 1 := by
          have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (le_refl _) hpi
          rwa [Real.sin_pi_div_two] at this
        exact ⟨sq_pos_of_pos hs0, by nlinarith⟩
      · rintro ⟨ht0, ht1⟩
        let s := Real.sqrt t
        have hs0 : 0 < s := Real.sqrt_pos.mpr ht0
        have hs1 : s < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt ht0) ht1
        refine ⟨Real.arcsin s, ⟨?_, ?_⟩, ?_⟩
        · exact Real.arcsin_pos.mpr hs0
        · rw [← Real.arcsin_one]; exact Real.arcsin_lt_arcsin (by linarith) hs1 (le_refl _)
        · rw [Real.sin_arcsin (by linarith) (le_of_lt hs1), Real.sq_sqrt (le_of_lt ht0)]
    have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
        HasDerivWithinAt φ (φ' θ) (Set.Ioo 0 (Real.pi / 2)) θ := by
      intro θ _
      have hd : HasDerivAt φ (φ' θ) θ := by
        have h1 : HasDerivAt (fun x => Real.sin x ^ 2) (2 * Real.sin θ ^ (2 - 1) * Real.cos θ) θ :=
          (Real.hasDerivAt_sin θ).pow 2
        simpa [φ, φ', mul_assoc, mul_comm, mul_left_comm] using h1
      exact hd.hasDerivWithinAt
    have hinj : Set.InjOn φ (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
      intro a ha b hb hab
      have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2, Real.pi_pos])
      have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2, Real.pi_pos])
      have hsin : Real.sin a = Real.sin b := by nlinarith [hab]
      exact Real.injOn_sin ⟨by linarith [ha.1, Real.pi_pos], le_of_lt ha.2⟩
        ⟨by linarith [hb.1, Real.pi_pos], le_of_lt hb.2⟩ hsin
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have habs : |φ' θ| = 2 * Real.sin θ * Real.cos θ := abs_of_pos (by positivity)
    have hsqrt : Real.sqrt ((1 - Real.sin θ ^ 2) / Real.sin θ ^ 2) = Real.cos θ / Real.sin θ := by
      have h1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [h1, ← div_pow, Real.sqrt_sq (by positivity)]
    simp only [smul_eq_mul, habs, φ, hsqrt]
    field_simp
  rw [hint]
  -- Expand (16 * sin^4 θ - 4 * sin^2 θ)^n by binomial theorem
  have hexp : ∀ θ : ℝ,
      2 * Real.cos θ ^ 2 * (16 * (Real.sin θ ^ 2) ^ 2 - 4 * Real.sin θ ^ 2) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-4 : ℝ) ^ k * (16 : ℝ) ^ (n - k) *
          (2 * Real.cos θ ^ 2 * Real.sin θ ^ (2 * (2 * n - k))) := by
    intro θ
    rw [show 16 * (Real.sin θ ^ 2) ^ 2 - 4 * Real.sin θ ^ 2 =
        (-4 * Real.sin θ ^ 2) + (16 * Real.sin θ ^ 4) by ring, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have hpow : Real.sin θ ^ (2 * k) * Real.sin θ ^ (4 * (n - k)) = Real.sin θ ^ (2 * (2 * n - k)) := by
      rw [← pow_add]; congr 1; omega
    calc 2 * Real.cos θ ^ 2 * ((-4) ^ k * Real.sin θ ^ (2 * k) * (16 ^ (n - k) * Real.sin θ ^ (4 * (n - k))) * (n.choose k : ℝ))
        = (n.choose k : ℝ) * (-4) ^ k * 16 ^ (n - k) * (2 * Real.cos θ ^ 2 * (Real.sin θ ^ (2 * k) * Real.sin θ ^ (4 * (n - k)))) := by ring
      _ = _ := by rw [hpow]
  simp_rw [hexp]
  rw [intervalIntegral.integral_finset_sum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [intervalIntegral.integral_const_mul, integral_cos_sq_sin_pow_half_pi (2 * n - k)]
  have hpow4 : (-4 : ℝ) ^ k * (16 : ℝ) ^ (n - k) / (4 : ℝ) ^ (2 * n - k) = (-1 : ℝ) ^ k := by
    rw [show (-4 : ℝ) ^ k = (-1 : ℝ) ^ k * (4 : ℝ) ^ k by rw [← mul_pow]; norm_num,
      show (16 : ℝ) ^ (n - k) = (4 : ℝ) ^ (2 * (n - k)) by rw [pow_mul]; norm_num]
    have hsum : k + 2 * (n - k) = 2 * n - k := by omega
    rw [mul_assoc, ← pow_add, hsum, mul_div_cancel_right₀ _ (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc 2 / Real.pi * ((n.choose k : ℝ) * (-4 : ℝ) ^ k * 16 ^ (n - k) * (Real.pi / 2 * (catalan (2 * n - k) : ℝ) / 4 ^ (2 * n - k)))
      = (2 / Real.pi * (Real.pi / 2)) * (n.choose k : ℝ) * ((-4 : ℝ) ^ k * 16 ^ (n - k) / 4 ^ (2 * n - k)) * (catalan (2 * n - k) : ℝ) := by ring
    _ = 1 * (n.choose k : ℝ) * (-1 : ℝ) ^ k * (catalan (2 * n - k) : ℝ) := by
        rw [hpow4]; field_simp
    _ = (-1 : ℝ) ^ k * (n.choose k : ℝ) * (catalan (2 * n - k) : ℝ) := by ring

private lemma poch_succ (x : ℚ) (k : ℕ) : poch x (k + 1) = poch x k * (x + k) := by
  simp only [poch, ascPochhammer_succ_eval]

private lemma poch_zero (x : ℚ) : poch x 0 = 1 := by
  simp only [poch, ascPochhammer_zero, Polynomial.eval_one]

private lemma catalan_mul_hyp_eq_sum (n : ℕ) :
    (catalan (2 * n) : ℚ) * hyp n =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * (catalan (2 * n - k) : ℚ) := by
  unfold hyp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  clear hk
  induction k with
  | zero =>
    simp [poch_zero]
  | succ k ih =>
    have ih' := ih (by omega)
    rw [poch_succ, poch_succ, poch_succ, Nat.factorial_succ, pow_succ]
    -- Relate catalan (2*n - k) and catalan (2*n - (k+1))
    have hcat_rec : (catalan (2 * n - k) : ℚ) * ((2 * n - k : ℕ) + 1 : ℚ) =
        2 * (2 * ((2 * n - (k + 1) : ℕ) : ℚ) + 1) * (catalan (2 * n - (k + 1)) : ℚ) := by
      have hm : 2 * n - k = (2 * n - (k + 1)) + 1 := by omega
      have hnat : catalan ((2 * n - (k + 1)) + 1) * ((2 * n - (k + 1)) + 2) =
          2 * (2 * (2 * n - (k + 1)) + 1) * catalan (2 * n - (k + 1)) := by
        have h1 : catalan ((2 * n - (k + 1)) + 1) * ((2 * n - (k + 1)) + 2) =
            (2 * ((2 * n - (k + 1)) + 1)).choose ((2 * n - (k + 1)) + 1) := by
          rw [← Nat.centralBinom_eq_two_mul_choose, catalan_eq_centralBinom_div]
          exact Nat.div_mul_cancel (Nat.succ_dvd_centralBinom _)
        have h2 : catalan (2 * n - (k + 1)) * ((2 * n - (k + 1)) + 1) =
            (2 * (2 * n - (k + 1))).choose (2 * n - (k + 1)) := by
          rw [← Nat.centralBinom_eq_two_mul_choose, catalan_eq_centralBinom_div]
          exact Nat.div_mul_cancel (Nat.succ_dvd_centralBinom _)
        have h3 := Nat.succ_mul_centralBinom_succ (2 * n - (k + 1))
        simp only [Nat.centralBinom_eq_two_mul_choose] at h3
        nlinarith
      rw [hm]
      have hq : (catalan (2 * n - (k + 1) + 1) : ℚ) * (((2 * n - (k + 1)) + 2 : ℕ) : ℚ) =
          (2 * (2 * (2 * n - (k + 1)) + 1) : ℕ) * (catalan (2 * n - (k + 1)) : ℚ) := by
        exact_mod_cast hnat
      push_cast at hq ⊢
      linarith
    have hch_rec : ((n.choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) =
        ((n : ℚ) - k) * (n.choose k : ℚ) := by
      have hnat : n.choose (k + 1) * (k + 1) = (n - k) * n.choose k := by
        have := Nat.choose_succ_right_eq n k; linarith
      have hq : (n.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) = ((n - k : ℕ) : ℚ) * (n.choose k : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : k ≤ n)] at hq
      push_cast at hq; exact hq
    -- Nonzero denominators
    have hd1 : poch (1 / 2 - 2 * (n : ℚ)) k ≠ 0 := by
      clear ih' ih hcat_rec hch_rec hkn
      induction k with
      | zero => rw [poch_zero]; norm_num
      | succ j ihj =>
        rw [poch_succ]
        refine mul_ne_zero ihj ?_
        intro heq
        have h2 : (1 : ℚ) - 4 * (n : ℚ) + 2 * (j : ℚ) = 0 := by linarith
        have hint : (1 : ℤ) - 4 * (n : ℤ) + 2 * (j : ℤ) = 0 := by exact_mod_cast h2
        omega
    have hd2 : (1 / 2 - 2 * (n : ℚ) + k) ≠ 0 := by
      intro heq
      have h2 : (1 : ℚ) - 4 * (n : ℚ) + 2 * (k : ℚ) = 0 := by linarith
      have hint : (1 : ℤ) - 4 * (n : ℤ) + 2 * (k : ℤ) = 0 := by exact_mod_cast h2
      omega
    have hd3 : (k.factorial : ℚ) ≠ 0 := by positivity
    have hd4 : ((k : ℚ) + 1) ≠ 0 := by positivity
    -- Rearrange LHS in terms of ih'
    have hsplit : (catalan (2 * n) : ℚ) *
        (poch (-1 - 2 * n) k * (-1 - 2 * n + k) * (poch (-n) k * (-n + k)) /
          (poch (1 / 2 - 2 * n) k * (1 / 2 - 2 * n + k) * ((k + 1) * k.factorial : ℕ)) *
          ((1 / 4) ^ k * (1 / 4))) =
        ((catalan (2 * n) : ℚ) *
          (poch (-1 - 2 * n) k * poch (-n) k / (poch (1 / 2 - 2 * n) k * k.factorial) * (1 / 4) ^ k)) *
        ((-1 - 2 * n + k) * (-n + k) / ((1 / 2 - 2 * n + k) * ((k : ℚ) + 1)) * (1 / 4)) := by
      push_cast; field_simp
    rw [hsplit, ih']
    have hsub1 : ((2 * n - k : ℕ) : ℚ) = 2 * (n : ℚ) - k := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hsub2 : ((2 * n - (k + 1) : ℕ) : ℚ) = 2 * (n : ℚ) - k - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub1, hsub2] at hcat_rec
    -- Clear denominator (1/2 - 2*n + k) * (k + 1) * 4
    have hden : (1 / 2 - 2 * (n : ℚ) + k) * ((k : ℚ) + 1) * 4 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero hd2 hd4) (by norm_num)
    apply mul_right_cancel₀ hden
    have hden12 : (1 / 2 - 2 * (n : ℚ) + k) * ((k : ℚ) + 1) ≠ 0 := mul_ne_zero hd2 hd4
    have hL : (-1 : ℚ) ^ k * (n.choose k : ℚ) * (catalan (2 * n - k) : ℚ) *
        ((-1 - 2 * n + k) * (-n + k) / ((1 / 2 - 2 * n + k) * ((k : ℚ) + 1)) * (1 / 4)) *
        ((1 / 2 - 2 * n + k) * ((k : ℚ) + 1) * 4) =
        (-1 : ℚ) ^ k * (n.choose k : ℚ) * (catalan (2 * n - k) : ℚ) * ((-1 - 2 * n + k) * (-n + k)) := by
      calc _ = (-1 : ℚ) ^ k * (n.choose k : ℚ) * (catalan (2 * n - k) : ℚ) *
            (((-1 - 2 * n + k) * (-n + k) / ((1 / 2 - 2 * n + k) * ((k : ℚ) + 1))) *
              ((1 / 2 - 2 * n + k) * ((k : ℚ) + 1))) * ((1 / 4 : ℚ) * 4) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hden12]; ring
    rw [hL, pow_succ]
    -- Both sides equal by hcat_rec and hch_rec!
    have heq1 : (n.choose k : ℚ) * (-n + k) = -(n.choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
      linarith
    have heq2 : (catalan (2 * n - k) : ℚ) * (-1 - 2 * n + k) =
        -(2 * (2 * (2 * (n : ℚ) - k - 1) + 1) * (catalan (2 * n - (k + 1)) : ℚ)) := by
      linarith
    calc (-1 : ℚ) ^ k * (n.choose k : ℚ) * (catalan (2 * n - k) : ℚ) * ((-1 - 2 * n + k) * (-n + k))
        = (-1 : ℚ) ^ k * ((n.choose k : ℚ) * (-n + k)) * ((catalan (2 * n - k) : ℚ) * (-1 - 2 * n + k)) := by ring
      _ = (-1 : ℚ) ^ k * (-(n.choose (k + 1) : ℚ) * ((k : ℚ) + 1)) *
            (-(2 * (2 * (2 * (n : ℚ) - k - 1) + 1) * (catalan (2 * n - (k + 1)) : ℚ))) := by
          rw [heq1, heq2]
      _ = (-1 : ℚ) ^ k * (-1) * (n.choose (k + 1) : ℚ) * (catalan (2 * n - (k + 1)) : ℚ) *
            ((1 / 2 - 2 * n + k) * ((k : ℚ) + 1) * 4) := by ring

theorem proof_main :
    ∀ n : ℕ,
      (a n : ℝ) = 2 / Real.pi *
          ∫ t in (0 : ℝ)..1, Real.sqrt ((1 - t) / t) * (16 * t ^ 2 - 4 * t) ^ n ∧
        (a n : ℚ) = (catalan (2 * n) : ℚ) * hyp n := by
  intro n
  have hint := a_eq_sum_int n
  constructor
  · rw [integral_eq_sum]
    have hR : ((a n : ℤ) : ℝ) = ((∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ k * (n.choose k : ℤ) * (catalan (2 * n - k) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hint
    push_cast at hR
    exact hR
  · rw [catalan_mul_hyp_eq_sum]
    have hQ : ((a n : ℤ) : ℚ) = ((∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ k * (n.choose k : ℤ) * (catalan (2 * n - k) : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast hint
    push_cast at hQ
    exact hQ

end OMA.S_oeis_a220097.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a220097.main :=
  OMA.S_oeis_a220097.Proof.proof_main

