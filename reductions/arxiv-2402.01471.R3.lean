import OMAStatements.S_arxiv_2402_01471

-- Reduction arxiv-2402.01471.R3 of The Freiman-Lev conjecture on restricted sumsets
-- Credit: @auto-network
-- The small-diameter branch (l + 5 <= 2k) is proved here (dense counting, from a trial by a
-- teammate). The large-diameter branch is split by the diameter and the second largest element:
-- H1: critical diameters l = 2k-4, 2k-3 (Wang-Tang, Contrib. Discrete Math. 20 (2025), Thm 1.5);
-- H2 and H3: l >= 2k-2 and second largest element below 2k-4 (Wang-Tang, Sci. Sinica Math. 2026,
--     arXiv 2402.01471, Thm 1.1), split as H2 = the critical bound at k <= 7 (repaired: two
--     exceptions at k = 7) and the finite table of the inverse theorem at l = 2k-3 for 7 <= k <= 12,
--     and H3 = Theorem 1.1 from those inputs and H1;
-- H4: l >= 2k-2 and second largest element at least 2k-4, given H1 and Theorem 1.1 (Wang-Tang
--     arXiv 2608.04760v2, whose induction uses both).

namespace OMA.R_arxiv_2402_01471_R3
open OMA.S_arxiv_2402_01471 Finset

def H1 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) → 3 * A.card - 7 ≤ (restrictedSumset A).card

def H2 : Prop :=
  (∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → A.card ≤ 7 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
      (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) →
      3 * A.card - 7 ≤ (restrictedSumset A).card ∨ A = {0, 1, 4, 5, 6, 9, 10} ∨ A = {0, 2, 3, 5, 7, 8, 10}) ∧
  (∀ q ∈ Icc 7 12,
      let l := 2 * q - 3
      ∀ w₁ ∈ Ico 1 l, ∀ w₂ ∈ Ico (w₁ + 1) l,
        let d := w₂ - w₁
        let m := d.gcd l
        let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
        ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
          let A := insert l (((U.product (range (l / m))).image (fun p ↦ p.1 + p.2 * m)) ∪
            ((range ((l / m + 1) / 2)).image (fun i ↦ (v + i * d) % l)))
          A.card = q → 0 ∈ A →
          ((l - 1 ∈ A → l - 3 ∉ A → (restrictedSumset A).card = 3 * q - 7 →
            ∀ n ∈ Ico (l + 3) (2 * l), 3 * q - 4 ≤ (restrictedSumset (insert n A)).card) ∧
           (l - 3 ∈ A → l - 2 ∈ A → l - 1 ∉ A → (restrictedSumset A).card = 3 * q - 7 →
            l - 5 ∈ A ∧ l - 4 ∉ A)))

def H3 : Prop :=
  (∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → A.card ≤ 7 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
      (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) →
      3 * A.card - 7 ≤ (restrictedSumset A).card ∨ A = {0, 1, 4, 5, 6, 9, 10} ∨ A = {0, 2, 3, 5, 7, 8, 10}) →
  (∀ q ∈ Icc 7 12,
      let l := 2 * q - 3
      ∀ w₁ ∈ Ico 1 l, ∀ w₂ ∈ Ico (w₁ + 1) l,
        let d := w₂ - w₁
        let m := d.gcd l
        let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
        ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
          let A := insert l (((U.product (range (l / m))).image (fun p ↦ p.1 + p.2 * m)) ∪
            ((range ((l / m + 1) / 2)).image (fun i ↦ (v + i * d) % l)))
          A.card = q → 0 ∈ A →
          ((l - 1 ∈ A → l - 3 ∉ A → (restrictedSumset A).card = 3 * q - 7 →
            ∀ n ∈ Ico (l + 3) (2 * l), 3 * q - 4 ≤ (restrictedSumset (insert n A)).card) ∧
           (l - 3 ∈ A → l - 2 ∈ A → l - 1 ∉ A → (restrictedSumset A).card = 3 * q - 7 →
            l - 5 ∈ A ∧ l - 4 ∉ A))) →
  (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
      (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) → 3 * A.card - 7 ≤ (restrictedSumset A).card) →
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
      2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (restrictedSumset A).card

def H4 : Prop :=
  (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) → 3 * A.card - 7 ≤ (restrictedSumset A).card) →
  (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
    3 * A.card - 7 ≤ (restrictedSumset A).card) →
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
    3 * A.card - 7 ≤ (restrictedSumset A).card




theorem mem_restricted {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x + y = s := by
  simp only [restrictedSumset, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨x,y⟩, ⟨hxy,hne⟩,hs⟩
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    exact ⟨x,hx,y,hy,hne,hs⟩
  · rintro ⟨x,hx,y,hy,hne,hs⟩
    exact ⟨(x,y),⟨Finset.mem_product.mpr ⟨hx,hy⟩,hne⟩,hs⟩

theorem interval_card_of_missing {A B : Finset ℕ} {l r : ℕ}
    (hB : B ⊆ A) (hrange : ∀ b ∈ B, l ≤ b ∧ b ≤ r)
    (hmiss : l+r ∉ restrictedSumset A) :
    B.card ≤ (r-l)/2+1 := by
  let f := fun a : ℕ => min (a-l) (r-a)
  refine Finset.card_le_card_of_injOn (t := Finset.range ((r-l)/2+1)) f ?_ ?_ |>.trans_eq (Finset.card_range _)
  · intro a ha
    have ha' := hrange a ha
    change f a ∈ Finset.range _
    rw [Finset.mem_range]
    dsimp [f]
    omega
  · intro a ha b hb he
    change a ∈ B at ha
    change b ∈ B at hb
    have ha' := hrange a ha
    have hb' := hrange b hb
    by_contra hn
    apply hmiss
    refine mem_restricted.mpr ⟨a,hB ha,b,hB hb,hn,?_⟩
    dsimp [f] at he
    omega

theorem hole_has_sum {A : Finset ℕ} {l w : ℕ}
    (hA : ∀ a ∈ A, a ≤ l) (hk : 2 * A.card ≥ l+5) (hw : w ≤ l) :
    w ∈ restrictedSumset A ∨ l+w ∈ restrictedSumset A := by
  by_contra! h
  have hp := interval_card_of_missing (B := A.filter (· ≤ w)) (l := 0) (r := w)
    (Finset.filter_subset _ _) (fun a ha => ⟨Nat.zero_le a,(Finset.mem_filter.mp ha).2⟩)
    (by simpa using h.1)
  have hq := interval_card_of_missing (B := A.filter (fun a => ¬ a ≤ w)) (l := w) (r := l)
    (Finset.filter_subset _ _)
    (fun a ha => ⟨Nat.le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp ha).2),
      hA a (Finset.mem_filter.mp ha).1⟩)
    (by simpa [Nat.add_comm] using h.2)
  have hsum := Finset.card_filter_add_card_filter_not (s := A) (p := fun a => a ≤ w)
  omega

theorem dense_bound {A : Finset ℕ} {l : ℕ} (hlpos : 0 < l) (h0 : 0 ∈ A)
    (hl : l ∈ A) (hA : ∀ a ∈ A, a ≤ l) (hk : l+5 ≤ 2 * A.card) :
    l + A.card - 2 ≤ (restrictedSumset A).card := by
  let low := A.erase 0
  let high := (low.erase l).image (l + ·)
  let holes := Finset.range (l+1) \ A
  let f := fun w => if w ∈ restrictedSumset A then w else l+w
  let extra := holes.image f
  have hlow : low ⊆ restrictedSumset A := by
    intro a ha
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp ha
    exact mem_restricted.mpr ⟨a,hm,0,h0,hne,by omega⟩
  have hhigh : high ⊆ restrictedSumset A := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact mem_restricted.mpr ⟨l,hl,b,(Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2,
      (Finset.mem_erase.mp hb).1.symm,rfl⟩
  have hhole : ∀ w ∈ holes, 0 < w ∧ w < l ∧ w ∉ A := by
    intro w hw
    obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hw
    rw [Finset.mem_range] at hr
    exact ⟨by by_contra! hh; exact hn (by rwa [show w = 0 by omega]),
      by by_contra! hh; exact hn (by rwa [show w = l by omega]),hn⟩
  have hextra : extra ⊆ restrictedSumset A := by
    intro e he
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
    dsimp [f]
    split_ifs with hs
    · exact hs
    · exact (hole_has_sum hA hk (hhole w hw).2.1.le).resolve_left hs
  have hdis1 : Disjoint low high := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hh
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hh
    have hb' := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
    have hlo := hA (l+b) (Finset.mem_erase.mp ha).2
    omega
  have hdis2 : Disjoint (low ∪ high) extra := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hw0,hwl,hwa⟩ := hhole w hw
    have hlower := fun b (hb : b ∈ low) => hA b (Finset.mem_erase.mp hb).2
    rcases Finset.mem_union.mp ha with hlo | hhi
    · have hle := hlower _ hlo
      dsimp [f] at hlo hle
      split_ifs at hlo hle
      · exact hwa (Finset.mem_erase.mp hlo).2
      · omega
    · obtain ⟨b,hb,hbe⟩ := Finset.mem_image.mp hhi
      have hba := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2
      dsimp [f] at hbe
      split_ifs at hbe
      · omega
      · exact hwa (by rwa [show w = b by omega])
  have hcardLow := Finset.card_erase_of_mem h0
  have hcardHigh : high.card = low.card-1 := by
    dsimp [high]
    rw [Finset.card_image_of_injective _ (by intro a b h; dsimp at h; omega),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by omega,hl⟩)]
  have hcardExtra : extra.card = holes.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb h
    change a ∈ holes at ha
    change b ∈ holes at hb
    have ha' := hhole a ha
    have hb' := hhole b hb
    dsimp [f] at h
    split_ifs at h <;> omega
  have hcardHoles : holes.card + A.card = l+1 := by
    have hsub : A ⊆ Finset.range (l+1) := fun a ha => Finset.mem_range.mpr (by have := hA a ha; omega)
    simpa [holes] using Finset.card_sdiff_add_card_eq_card hsub
  have hsub : (low ∪ high) ∪ extra ⊆ restrictedSumset A :=
    Finset.union_subset (Finset.union_subset hlow hhigh) hextra
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis2, Finset.card_union_of_disjoint hdis1] at hc
  change low.card = A.card - 1 at hcardLow
  omega



theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2402_01471.main := by
  intro h1 h2 h3 h4
  have hG := h3 h2.1 h2.2 h1
  intro A l hcard h0 hl hle hgcd
  have hsub : A ⊆ Finset.range (l + 1) := fun a ha =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hle a ha))
  have hcl : A.card ≤ l + 1 := by simpa using Finset.card_le_card hsub
  refine ⟨fun hd => dense_bound (by omega) h0 hl hle hd, fun hlarge => ?_⟩
  by_cases hc : l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card
  · exact h1 A l hcard h0 hl hle hgcd hc
  · have hl2 : 2 * A.card ≤ l + 2 := by omega
    by_cases hs : ∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card
    · exact hG A l hcard h0 hl hle hgcd hl2 hs
    · push Not at hs
      obtain ⟨a, ha, hal, ha4⟩ := hs
      exact h4 h1 hG A l hcard h0 hl hle hgcd hl2 ⟨a, ha, hal, ha4⟩

end OMA.R_arxiv_2402_01471_R3
