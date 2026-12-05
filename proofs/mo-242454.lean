import OMAStatements.S_mo_242454

open scoped BigOperators
open Finset

namespace OMA.S_mo_242454

private def outsideColor {m g : ℕ} (b : Bins m g) (c : Fin g) : Finset (Fin m) :=
  univ \ sameColor b c

private def allWrong {m g : ℕ} (b : Bins m g) (c : Fin g) : Finset (Fin m) :=
  occupied b \ sameColor b c

private theorem color_subset {m g : ℕ} (b : Bins m g) (c : Fin g) :
    sameColor b c ⊆ occupied b := by
  intro i hi
  simp only [sameColor, mem_filter, mem_univ, true_and] at hi
  simp [occupied, hi]

private theorem wrong_subset {m g : ℕ} (b : Bins m g) (c : Fin g) :
    allWrong b c ⊆ outsideColor b c := by
  intro i hi
  exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hi).2⟩

private theorem outside_card {m g : ℕ} (b : Bins m g) (c : Fin g) :
    (outsideColor b c).card = m - (sameColor b c).card := by
  rw [outsideColor, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]

private theorem wrong_card {m g : ℕ} (b : Bins m g) (c : Fin g) :
    (allWrong b c).card = (occupied b).card - (sameColor b c).card :=
  card_sdiff_of_subset (color_subset b c)

private theorem open_slot {m g : ℕ} (b : Bins m g) (c : Fin g) (i : Fin m)
    (hi : b i = none) :
    (occupied (Function.update b i (some c))).card = (occupied b).card + 1 ∧
      (fun a => (sameColor (Function.update b i (some c)) a).card) =
        Function.update (fun a => (sameColor b a).card) c ((sameColor b c).card + 1) := by
  have hocc : occupied (Function.update b i (some c)) = insert i (occupied b) := by
    ext j
    by_cases h : j = i
    · subst j
      simp [occupied]
    · simp [occupied, h, Function.update_of_ne]
  have hsame : sameColor (Function.update b i (some c)) c = insert i (sameColor b c) := by
    ext j
    by_cases h : j = i
    · subst j
      simp [sameColor]
    · simp [sameColor, h, Function.update_of_ne]
  refine ⟨by rw [hocc, card_insert_of_notMem]; simp [occupied, hi], ?_⟩
  funext a
  by_cases ha : a = c
  · subst a
    rw [Function.update_self, hsame, card_insert_of_notMem]
    simp [sameColor, hi]
  · have hs : sameColor (Function.update b i (some c)) a = sameColor b a := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [sameColor, hi, Ne.symm ha]
      · simp [sameColor, hj, Function.update_of_ne]
    rw [Function.update_of_ne ha, hs]

private theorem no_open_iff {m g : ℕ} {b : Bins m g} {c : Fin g} {d : Finset (Fin m)}
    (hs : d ⊆ outsideColor b c) :
    ¬ (newBins b d).Nonempty ↔ d ⊆ allWrong b c := by
  constructor
  · intro hn i hi
    have hc : i ∉ sameColor b c := (mem_sdiff.mp (hs hi)).2
    have ho : i ∈ occupied b := by
      simp only [occupied, mem_filter, mem_univ, true_and]
      intro he
      exact hn ⟨i, mem_filter.mpr ⟨hi, he⟩⟩
    exact mem_sdiff.mpr ⟨ho, hc⟩
  · intro hw ⟨i, hi⟩
    obtain ⟨hd, he⟩ := mem_filter.mp hi
    have h := (mem_sdiff.mp (hw hd)).1
    simp [occupied, he] at h

private theorem sum_cases {m : ℕ} (k : ℕ) (A B : Finset (Fin m)) (hBA : B ⊆ A) (base new fail : ℕ) :
    (∑ d ∈ draws m k, (if d ⊆ B then fail else if d ⊆ A then new else base)) =
      (B.card.choose k) * fail +
      (m.choose k - A.card.choose k) * base +
      (A.card.choose k - B.card.choose k) * new := by
  classical
  let U := draws m k
  let SA := A.powersetCard k
  let SB := B.powersetCard k
  have hBU : SB ⊆ SA := powersetCard_mono hBA
  have hAU : SA ⊆ U := powersetCard_mono (subset_univ _)
  have heq : ∀ d ∈ U, (if d ⊆ B then fail else if d ⊆ A then new else base) =
      (if d ∈ SB then fail else 0) +
      (if d ∈ U \ SA then base else 0) +
      (if d ∈ SA \ SB then new else 0) := by
    intro d hd
    have hk := (mem_powersetCard.mp hd).2
    by_cases hB : d ⊆ B
    · have hA := hB.trans hBA
      simp [SA, SB, mem_powersetCard, hk, hB, hA]
    · by_cases hA : d ⊆ A <;>
        simp [SA, SB, mem_powersetCard, hk, hB, hA, hd]
  rw [show (draws m k) = U by rfl, sum_congr rfl heq, sum_add_distrib, sum_add_distrib]
  rw [← sum_filter, ← sum_filter, ← sum_filter]
  have e₁ : U.filter (· ∈ SB) = SB := by
    ext d
    constructor
    · exact fun h => (mem_filter.mp h).2
    · exact fun h => mem_filter.mpr ⟨hAU (hBU h), h⟩
  have e₂ : U.filter (· ∈ U \ SA) = U \ SA := by
    ext d
    constructor
    · exact fun h => (mem_filter.mp h).2
    · exact fun h => mem_filter.mpr ⟨(mem_sdiff.mp h).1, h⟩
  have e₃ : U.filter (· ∈ SA \ SB) = SA \ SB := by
    ext d
    constructor
    · exact fun h => (mem_filter.mp h).2
    · exact fun h => mem_filter.mpr ⟨hAU (mem_sdiff.mp h).1, h⟩
  rw [e₁, e₂, e₃]
  simp only [sum_const, nsmul_eq_mul, card_sdiff_of_subset hAU, card_sdiff_of_subset hBU]
  simp [U, draws, SA, SB, card_powersetCard]

private theorem histories_recurrence {m g : ℕ} (k : ℕ) (b : Bins m g)
    (cs : List (Fin g)) :
    badHistories k b cs =
      recurrence m k (occupied b).card (fun c => (sameColor b c).card) cs := by
  induction cs generalizing b with
  | nil => simp [badHistories, recurrence]
  | cons c cs ih =>
    let used := (occupied b).card
    let color := fun c => (sameColor b c).card
    let no := outsideColor b c
    let wrong := allWrong b c
    let keep := recurrence m k used color cs
    let fresh := recurrence m k (used+1) (Function.update color c (color c + 1)) cs
    let failed := (m.choose k)^cs.length
    have hs (d : Finset (Fin m)) :
        (match advance b c d with
        | none => failed
        | some b' => badHistories k b' cs) =
        if d ⊆ wrong then failed else if d ⊆ no then fresh else keep := by
      by_cases hA : d ⊆ no
      · have hA' : d ⊆ univ \ sameColor b c := hA
        by_cases hB : d ⊆ wrong
        · have hb := (no_open_iff hA).mpr hB
          simp only [advance, if_pos hA', dif_neg hb, if_pos hB]
        · have he : (newBins b d).Nonempty := by
            by_contra hn
            exact hB ((no_open_iff hA).mp hn)
          have hi := (mem_filter.mp ((newBins b d).min'_mem he)).2
          have hall := open_slot b c ((newBins b d).min' he) hi
          simp only [advance, if_pos hA', dif_pos he, if_neg hB, if_pos hA, ih]
          rw [hall.1, hall.2]
      · have hb : ¬d ⊆ wrong := fun h => hA (h.trans (wrong_subset b c))
        have hn : ¬d ⊆ univ \ sameColor b c := hA
        simp only [advance, if_neg hn, if_neg hb, if_neg hA, ih, keep, used, color]
    calc
      badHistories k b (c :: cs) =
          ∑ d ∈ draws m k, (if d ⊆ wrong then failed else if d ⊆ no then fresh else keep) := by
        rw [badHistories]
        exact sum_congr rfl (fun d _ => hs d)
      _ = _ := by
        rw [sum_cases k no wrong (wrong_subset b c) keep fresh failed,
          show no.card = m - color c from outside_card b c,
          show wrong.card = used - color c from wrong_card b c]
        rfl

private theorem recurrence_bound (m k : ℕ) {g : ℕ} (cs : List (Fin g))
    (used t : ℕ) (count : Fin g → ℕ) (hm : used ≤ m) (ht : used ≤ t) :
    m.choose k * recurrence m k used count cs ≤
      (m.choose k) ^ cs.length * ((t + cs.length).choose (k+1) - t.choose (k+1)) := by
  induction cs generalizing used t count with
  | nil => simp [recurrence]
  | cons c cs ih =>
    let D := m.choose k
    let A := (m - count c).choose k
    let B := (used - count c).choose k
    let H := ((t+1) + cs.length).choose (k+1) - (t+1).choose (k+1)
    let fresh := Function.update count c (count c + 1)
    have hA : A ≤ D := Nat.choose_le_choose _ (Nat.sub_le _ _)
    have hB : B ≤ t.choose k := Nat.choose_le_choose _ ((Nat.sub_le _ _).trans ht)
    have hS : D * recurrence m k used count cs ≤ D ^ cs.length * H :=
      ih used (t+1) count hm (ht.trans (Nat.le_succ _))
    have hF : (A-B) * (D * recurrence m k (used+1) fresh cs) ≤ (A-B) * (D^cs.length * H) := by
      by_cases he : used = m
      · have hz : A = B := by simp [A, B, he]
        simp [hz]
      · exact Nat.mul_le_mul_left _ (ih _ _ _ (by omega) (by omega))
    have hW : D-A + (A-B) ≤ D := by omega
    have hH : (t + (c :: cs).length).choose (k+1) - t.choose (k+1) = t.choose k + H := by
      have hp := Nat.choose_succ_succ' t k
      have hc : (t+1).choose (k+1) ≤ (t+1+cs.length).choose (k+1) :=
        Nat.choose_le_choose _ (Nat.le_add_right _ _)
      have ht' : t.choose (k+1) ≤ (t+1).choose (k+1) :=
        Nat.choose_le_choose _ (Nat.le_succ _)
      rw [List.length_cons, show t + (cs.length + 1) = (t + 1) + cs.length by omega]
      dsimp [H]
      omega
    change D * (B * D ^ cs.length +
      (D-A) * recurrence m k used count cs +
      (A-B) * recurrence m k (used+1) fresh cs) ≤ _
    rw [hH, List.length_cons, pow_succ]
    calc
      _ = B * (D ^ cs.length * D) + (D-A) * (D * recurrence m k used count cs) +
          (A-B) * (D * recurrence m k (used+1) fresh cs) := by ring
      _ ≤ t.choose k * (D ^ cs.length * D) +
          (D-A) * (D^cs.length * H) + (A-B) * (D^cs.length * H) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hB) (Nat.mul_le_mul_left _ hS)) hF
      _ = t.choose k * (D ^ cs.length * D) + (D-A + (A-B)) * (D^cs.length * H) := by ring
      _ ≤ t.choose k * (D ^ cs.length * D) + D * (D^cs.length * H) := by gcongr
      _ = _ := by ring

end OMA.S_mo_242454

open OMA.S_mo_242454

theorem OMA.solution : type_of% @OMA.S_mo_242454.main := by
  refine ⟨fun _ k _ b cs => histories_recurrence k b cs, ?_⟩
  intro m k g cs hk
  let D := m.choose k
  have hD₀ : 0 < D := Nat.choose_pos hk
  have hD : 0 < (D : ℝ) := by exact_mod_cast hD₀
  let b₀ : Bins m g := fun _ => none
  have hb : occupied b₀ = ∅ := by ext i; simp [occupied, b₀]
  have h := recurrence_bound m k cs 0 0 (fun c => (sameColor b₀ c).card) (Nat.zero_le _) le_rfl
  have hc : D * badHistories k b₀ cs ≤ D ^ cs.length * cs.length.choose (k+1) := by
    rw [histories_recurrence, hb, card_empty]
    simpa using h
  change (badHistories k b₀ cs : ℝ) / (D : ℝ)^cs.length ≤
    (cs.length.choose (k+1) : ℝ) / D
  apply (div_le_div_iff₀ (pow_pos hD _) hD).mpr
  rw [mul_comm (badHistories k b₀ cs : ℝ), mul_comm (cs.length.choose (k+1) : ℝ)]
  exact_mod_cast hc
