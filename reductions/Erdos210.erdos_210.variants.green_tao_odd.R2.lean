import FormalConjectures.ErdosProblems.«210»

-- Reduction Erdos210.erdos_210.variants.green_tao_odd.R2 of Erdős Problem 210 — green tao odd
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Lemmas adapted from an earlier relay leg (gemini) on this target; helper defs inlined.

/-!
Reduction of the odd Green-Tao bound `3 * (n / 4) <= f n` (eventually, odd `n`).

`H1` is the line component of the Green-Tao structure theorem. `H2` is the
boundary odd case `|s| = 2 |s ∩ L| + 1` restricted to configurations where three
off-line points are collinear. The complementary boundary case (no collinear
triple off `L`, e.g. conic + line) is fully proved here
(`noThreeCollinear_boundary_odd`), via an exact double count of mixed lines and a
projective extreme-slope bound; the unbalanced case uses the mixed-secant count.
-/

namespace OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2

open Finset Filter EuclideanGeometry
open scoped Classical

/-- A secant from a point outside an affine subspace meets that subspace in at most one point. -/
lemma unique_core (L : AffineSubspace ℝ ℝ²) {p a b : ℝ²}
    (hp : p ∉ L) (ha : a ∈ L) (hb : b ∈ L) (h : b ∈ line[ℝ, p, a]) : b = a := by
  by_contra hba
  have heq := affineSpan_pair_eq_of_mem_of_mem_of_ne h
    (right_mem_affineSpan_pair ℝ p a) hba
  have hle : line[ℝ, b, a] ≤ L := affineSpan_pair_le_of_mem_of_mem hb ha
  rw [heq] at hle
  exact hp (hle (left_mem_affineSpan_pair ℝ p a))

/-- A secant determined by two points outside L meets L in at most one point. -/
lemma unique_core_of_secant (L : AffineSubspace ℝ ℝ²) {p q a b : ℝ²}
    (hp : p ∉ L) (ha : a ∈ L) (hb : b ∈ L)
    (hal : a ∈ line[ℝ, p, q]) (hbl : b ∈ line[ℝ, p, q]) : a = b := by
  by_contra hab
  have heq := affineSpan_pair_eq_of_mem_of_mem_of_ne hal hbl hab
  have hle : line[ℝ, a, b] ≤ L := affineSpan_pair_le_of_mem_of_mem ha hb
  rw [heq] at hle
  exact hp (hle (left_mem_affineSpan_pair ℝ p q))

/-- Unblocked mixed secants between L and its complement give T.card * (A.card - (T.card - 1))
ordinary lines. -/
lemma mixed_secant_bound (s : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    let A := s.filter (· ∈ L)
    let T := s.filter (· ∉ L)
    T.card * (A.card - (T.card - 1)) ≤ (ordinaryLines s).card := by
  classical
  let A := s.filter (· ∈ L)
  let T := s.filter (· ∉ L)
  let lines (p : ℝ²) := A.image (fun a => line[ℝ, p, a])
  let blocked (p : ℝ²) := (T.erase p).image (fun q => line[ℝ, p, q])
  let G (p : ℝ²) := lines p \ blocked p
  have core {a : ℝ²} (ha : a ∈ A) : a ∈ s ∧ a ∈ L := mem_filter.mp ha
  have off {p : ℝ²} (hp : p ∈ T) : p ∈ s ∧ p ∉ L := mem_filter.mp hp
  have good {p : ℝ²} (hp : p ∈ T) {l : AffineSubspace ℝ ℝ²} (hl : l ∈ G p) :
      ∃ a ∈ A, line[ℝ, p, a] = l ∧ ∀ q ∈ T, q ∈ l → q = p := by
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hl
    obtain ⟨a, ha, he⟩ := mem_image.mp h₁
    refine ⟨a, ha, he, ?_⟩
    intro q hq hql
    by_contra hqp
    apply h₂
    refine mem_image.mpr ⟨q, mem_erase.mpr ⟨hqp, hq⟩, ?_⟩
    rw [← he] at hql ⊢
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p a) hql (Ne.symm hqp)
  have ordinary {p : ℝ²} (hp : p ∈ T) {l : AffineSubspace ℝ ℝ²} (hl : l ∈ G p) :
      l ∈ ordinaryLines s := by
    obtain ⟨a, ha, he, honly⟩ := good hp hl
    have hpa : p ≠ a := fun e => (off hp).2 (e ▸ (core ha).2)
    apply mem_ordinaryLines.mpr
    refine ⟨⟨p, (off hp).1, a, (core ha).1, hpa, he⟩, ?_⟩
    have hpair : s.filter (· ∈ l) = {p, a} := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxs, hxl⟩ := mem_filter.mp hx
        by_cases h : x ∈ L
        · have eq := unique_core L (off hp).2 (core ha).2 h (he.symm ▸ hxl)
          simp [eq]
        · have eq := honly x (mem_filter.mpr ⟨hxs, h⟩) hxl
          simp [eq]
      · intro hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨(off hp).1, he ▸ left_mem_affineSpan_pair ℝ x a⟩
        · obtain rfl := Finset.mem_singleton.mp hx
          exact mem_filter.mpr ⟨(core ha).1, he ▸ right_mem_affineSpan_pair ℝ p x⟩
    rw [hpair]; simp [hpa]
  have size (p : ℝ²) (hp : p ∈ T) : A.card - (T.card - 1) ≤ (G p).card := by
    have hinj : Set.InjOn (fun a => line[ℝ, p, a]) (A : Set ℝ²) := by
      intro a ha b hb eq
      exact unique_core L (off hp).2 (core hb).2 (core ha).2
        (by change line[ℝ, p, a] = line[ℝ, p, b] at eq; rw [← eq]; exact right_mem_affineSpan_pair ℝ p a)
    have hs₁ : (lines p).card = A.card := card_image_of_injOn hinj
    have hs₂ : (blocked p).card ≤ T.card - 1 := calc
      _ ≤ (T.erase p).card := card_image_le
      _ = _ := card_erase_of_mem hp
    have hl := le_card_sdiff (blocked p) (lines p)
    dsimp only [G]
    omega
  have disj : (T : Set ℝ²).PairwiseDisjoint G := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro l hl hl'
    obtain ⟨a, ha, he, honly⟩ := good hp hl
    obtain ⟨b, hb, he', _⟩ := good hq hl'
    exact hpq (honly q hq (he' ▸ left_mem_affineSpan_pair ℝ q b)).symm
  change T.card * (A.card - (T.card - 1)) ≤ _
  calc
    _ = ∑ _p ∈ T, (A.card - (T.card - 1)) := by simp
    _ ≤ ∑ p ∈ T, (G p).card := sum_le_sum size
    _ = (T.biUnion G).card := (card_biUnion disj).symm
    _ ≤ _ := card_le_card (fun l hl => by
      obtain ⟨p, hp, hG⟩ := mem_biUnion.mp hl
      exact ordinary hp hG)

lemma three_mul_div_four_le_pred_of_odd {n : ℕ} (hn : Odd n) :
    3 * (n / 4) ≤ n - 1 := by
  rcases hn with ⟨k, rfl⟩
  omega

lemma odd_config_iff :
    (∀ᶠ n : ℕ in atTop, Odd n → 3 * (n / 4) ≤ Erdos210.f n) ↔
    ∃ N : ℕ, 3 ≤ N ∧ ∀ s : Finset ℝ², N ≤ s.card → Odd s.card →
      ¬ Collinear ℝ (s : Set ℝ²) → 3 * (s.card / 4) ≤ (ordinaryLines s).card := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    refine ⟨max 3 N, le_max_left _ _, ?_⟩
    intro s hs hodd hcol
    exact (hN s.card ((le_max_right _ _).trans hs) hodd).trans (Erdos210.f_le rfl hcol)
  · rintro ⟨N, hN, h⟩
    apply eventually_atTop.mpr
    refine ⟨N, ?_⟩
    intro n hn hodd
    obtain ⟨s, hs, hc, hf⟩ := Erdos210.f_attained (hN.trans hn)
    simpa [hs, hf] using h s (by simpa [hs] using hn) (by simpa [hs] using hodd) hc

/- ### Exact double-counting identity for a line L and its complement -/

lemma card_offDiag_eq {α : Type*} (s : Finset α) :
    s.offDiag.card = s.card * (s.card - 1) := by
  rw [offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]







lemma mem_linesThrough_iff {T : Finset ℝ²} {a : ℝ²} {l : AffineSubspace ℝ ℝ²} :
    l ∈ (T.image (fun pp_ => line[ℝ, a, pp_])) ↔ ∃ p ∈ T, line[ℝ, a, p] = l :=
  mem_image

lemma fiber_disjoint {T : Finset ℝ²} {a : ℝ²} (haT : a ∉ T) :
    (((T.image (fun pp_ => line[ℝ, a, pp_])) : Set (AffineSubspace ℝ ℝ²))).PairwiseDisjoint ((fun (zz0 : AffineSubspace ℝ ℝ²) => (T.filter (· ∈ zz0)))) := by
  intro l₁ hl₁ l₂ hl₂ hne
  apply Finset.disjoint_left.mpr
  intro p hp₁ hp₂
  obtain ⟨p₁, hp₁T, rfl⟩ := mem_linesThrough_iff.mp hl₁
  obtain ⟨p₂, hp₂T, rfl⟩ := mem_linesThrough_iff.mp hl₂
  obtain ⟨hpT, hpl₁⟩ := mem_filter.mp hp₁
  obtain ⟨_, hpl₂⟩ := mem_filter.mp hp₂
  have hap : a ≠ p := fun h => haT (h ▸ hpT)
  have e₁ := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a p₁) hpl₁ hap
  have e₂ := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a p₂) hpl₂ hap
  exact hne (e₁.symm.trans e₂)

lemma sum_card_fiber {T : Finset ℝ²} {a : ℝ²} (haT : a ∉ T) :
    ∑ l ∈ (T.image (fun pp_ => line[ℝ, a, pp_])), ((T.filter (· ∈ l))).card = T.card := by
  rw [← card_biUnion (fiber_disjoint haT)]
  congr 1
  ext p
  simp only [mem_biUnion, mem_linesThrough_iff, mem_filter]
  constructor
  · rintro ⟨_, _, hpT, _⟩
    exact hpT
  · intro hpT
    exact ⟨line[ℝ, a, p], ⟨p, hpT, rfl⟩, hpT, right_mem_affineSpan_pair ℝ a p⟩

lemma card_inPairs_eq_sum {T : Finset ℝ²} {a : ℝ²} (haT : a ∉ T) :
    ((T.offDiag.filter (fun xx_ => a ∈ line[ℝ, xx_.1, xx_.2]))).card = ∑ l ∈ (T.image (fun pp_ => line[ℝ, a, pp_])), ((T.filter (· ∈ l))).card * (((T.filter (· ∈ l))).card - 1) := by
  have hdisj : (((T.image (fun pp_ => line[ℝ, a, pp_])) : Set (AffineSubspace ℝ ℝ²))).PairwiseDisjoint
      (fun l => ((T.filter (· ∈ l))).offDiag) := by
    intro l₁ hl₁ l₂ hl₂ hne
    apply Finset.disjoint_left.mpr
    intro x hx₁ hx₂
    have hd := fiber_disjoint haT hl₁ hl₂ hne
    exact Finset.disjoint_left.mp hd (mem_offDiag.mp hx₁).1 (mem_offDiag.mp hx₂).1
  have heq : (T.offDiag.filter (fun xx_ => a ∈ line[ℝ, xx_.1, xx_.2])) = ((T.image (fun pp_ => line[ℝ, a, pp_]))).biUnion (fun l => ((T.filter (· ∈ l))).offDiag) := by
    ext x
    simp only [mem_filter, mem_offDiag, mem_biUnion, mem_linesThrough_iff]
    constructor
    · rintro ⟨⟨hx1, hx2, hne⟩, ha⟩
      refine ⟨line[ℝ, a, x.1], ⟨x.1, hx1, rfl⟩, ⟨hx1, right_mem_affineSpan_pair ℝ a x.1⟩,
        ⟨hx2, ?_⟩, hne⟩
      have ha1 : a ≠ x.1 := fun h => haT (h ▸ hx1)
      have hline := affineSpan_pair_eq_of_mem_of_mem_of_ne ha (left_mem_affineSpan_pair ℝ x.1 x.2) ha1
      rw [hline]
      exact right_mem_affineSpan_pair ℝ x.1 x.2
    · rintro ⟨l, ⟨p, hpT, rfl⟩, ⟨hx1, h1l⟩, ⟨hx2, h2l⟩, hne⟩
      refine ⟨⟨hx1, hx2, hne⟩, ?_⟩
      have hline := affineSpan_pair_eq_of_mem_of_mem_of_ne h1l h2l hne
      rw [hline]
      exact left_mem_affineSpan_pair ℝ a p
  rw [heq, card_biUnion hdisj]
  refine sum_congr rfl ?_
  intro l _
  exact card_offDiag_eq ((T.filter (· ∈ l)))

lemma nat_pair_identity (j : ℕ) (hj : 1 ≤ j) :
    j * (j - 1) + (if j = 1 then 1 else 0) = j + (if 3 ≤ j then j * (j - 2) else 0) := by
  by_cases h1 : j = 1
  · subst h1; norm_num
  · by_cases h2 : j = 2
    · subst h2; norm_num
    · have h3 : 3 ≤ j := by omega
      have hnot1 : ¬ j = 1 := h1
      simp only [if_neg hnot1, if_pos h3, add_zero]
      rcases Nat.exists_eq_add_of_le h3 with ⟨k, rfl⟩
      have hsub1 : 3 + k - 1 = k + 2 := by omega
      have hsub2 : 3 + k - 2 = k + 1 := by omega
      rw [hsub1, hsub2]
      ring

lemma card_inPairs_add_isolated {T : Finset ℝ²} {a : ℝ²} (haT : a ∉ T) :
    ((T.offDiag.filter (fun xx_ => a ∈ line[ℝ, xx_.1, xx_.2]))).card + ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card = T.card + (∑ ll_ ∈ ((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => 3 ≤ ((T.filter (· ∈ ll_))).card), ((T.filter (· ∈ ll_))).card * (((T.filter (· ∈ ll_))).card - 2)) := by
  rw [card_inPairs_eq_sum haT, ← sum_card_fiber haT]
  rw [card_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro l hl
  obtain ⟨p, hpT, rfl⟩ := mem_linesThrough_iff.mp hl
  have hpos : 1 ≤ ((T.filter (· ∈ line[ℝ, a, p]))).card :=
    card_pos.mpr ⟨p, mem_filter.mpr ⟨hpT, right_mem_affineSpan_pair ℝ a p⟩⟩
  exact nat_pair_identity _ hpos

lemma card_offDiag_split (L : AffineSubspace ℝ ℝ²) {A T : Finset ℝ²}
    (hA : ∀ a ∈ A, a ∈ L) (hT : ∀ p ∈ T, p ∉ L) :
    T.card * (T.card - 1) = ((T.offDiag.filter (fun xx_ => ∀ aa_ ∈ A, aa_ ∉ line[ℝ, xx_.1, xx_.2]))).card + ∑ a ∈ A, ((T.offDiag.filter (fun xx_ => a ∈ line[ℝ, xx_.1, xx_.2]))).card := by
  have hdisj : (A : Set ℝ²).PairwiseDisjoint ((fun (zz0 : ℝ²) => (T.offDiag.filter (fun xx_ => zz0 ∈ line[ℝ, xx_.1, xx_.2])))) := by
    intro a₁ ha₁ a₂ ha₂ hne
    apply Finset.disjoint_left.mpr
    intro x hx₁ hx₂
    obtain ⟨hxT, h1⟩ := mem_filter.mp hx₁
    obtain ⟨_, h2⟩ := mem_filter.mp hx₂
    have hp1 : x.1 ∉ L := hT x.1 (mem_offDiag.mp hxT).1
    exact hne (unique_core_of_secant L hp1 (hA a₁ ha₁) (hA a₂ ha₂) h1 h2)
  have hdisj_out : Disjoint ((T.offDiag.filter (fun xx_ => ∀ aa_ ∈ A, aa_ ∉ line[ℝ, xx_.1, xx_.2]))) (A.biUnion ((fun (zz0 : ℝ²) => (T.offDiag.filter (fun xx_ => zz0 ∈ line[ℝ, xx_.1, xx_.2]))))) := by
    apply Finset.disjoint_left.mpr
    intro x hout hin
    obtain ⟨_, hno⟩ := mem_filter.mp hout
    obtain ⟨a, haA, hxa⟩ := mem_biUnion.mp hin
    exact hno a haA (mem_filter.mp hxa).2
  have hunion : T.offDiag = (T.offDiag.filter (fun xx_ => ∀ aa_ ∈ A, aa_ ∉ line[ℝ, xx_.1, xx_.2])) ∪ A.biUnion ((fun (zz0 : ℝ²) => (T.offDiag.filter (fun xx_ => zz0 ∈ line[ℝ, xx_.1, xx_.2])))) := by
    ext x
    simp only [mem_union, mem_filter, mem_biUnion]
    constructor
    · intro hx
      by_cases h : ∃ a ∈ A, a ∈ line[ℝ, x.1, x.2]
      · obtain ⟨a, haA, hal⟩ := h
        exact Or.inr ⟨a, haA, hx, hal⟩
      · push Not at h
        exact Or.inl ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨_, _, hx, _⟩) <;> exact hx
  rw [← card_offDiag_eq T]
  conv_lhs => rw [hunion]
  rw [card_union_of_disjoint hdisj_out, card_biUnion hdisj]

/-- Exact double-counting identity in the boundary odd case |T| = |A| + 1:
the total number of isolated mixed lines equals the number of off-A ordered pairs of T
plus the collinear-triple excess through A. -/
lemma boundary_double_count (L : AffineSubspace ℝ ℝ²) {A T : Finset ℝ²}
    (hA : ∀ a ∈ A, a ∈ L) (hT : ∀ p ∈ T, p ∉ L) (hcard : T.card = A.card + 1) :
    ∑ a ∈ A, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card =
      ((T.offDiag.filter (fun xx_ => ∀ aa_ ∈ A, aa_ ∉ line[ℝ, xx_.1, xx_.2]))).card + ∑ a ∈ A, (∑ ll_ ∈ ((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => 3 ≤ ((T.filter (· ∈ ll_))).card), ((T.filter (· ∈ ll_))).card * (((T.filter (· ∈ ll_))).card - 2)) := by
  have hsum : ∑ a ∈ A, ((T.offDiag.filter (fun xx_ => a ∈ line[ℝ, xx_.1, xx_.2]))).card + ∑ a ∈ A, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card =
      A.card * T.card + ∑ a ∈ A, (∑ ll_ ∈ ((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => 3 ≤ ((T.filter (· ∈ ll_))).card), ((T.filter (· ∈ ll_))).card * (((T.filter (· ∈ ll_))).card - 2)) := by
    rw [← sum_add_distrib]
    calc
      ∑ a ∈ A, (((T.offDiag.filter (fun xx_ => a ∈ line[ℝ, xx_.1, xx_.2]))).card + ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card)
          = ∑ a ∈ A, (T.card + (∑ ll_ ∈ ((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => 3 ≤ ((T.filter (· ∈ ll_))).card), ((T.filter (· ∈ ll_))).card * (((T.filter (· ∈ ll_))).card - 2))) := by
            refine sum_congr rfl ?_
            intro a ha
            exact card_inPairs_add_isolated (fun haT => hT a haT (hA a ha))
      _ = ∑ _a ∈ A, T.card + ∑ a ∈ A, (∑ ll_ ∈ ((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => 3 ≤ ((T.filter (· ∈ ll_))).card), ((T.filter (· ∈ ll_))).card * (((T.filter (· ∈ ll_))).card - 2)) := sum_add_distrib
      _ = A.card * T.card + ∑ a ∈ A, (∑ ll_ ∈ ((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => 3 ≤ ((T.filter (· ∈ ll_))).card), ((T.filter (· ∈ ll_))).card * (((T.filter (· ∈ ll_))).card - 2)) := by simp
  have hsplit := card_offDiag_split L hA hT
  have hprod : T.card * (T.card - 1) = A.card * T.card := by
    rw [hcard]
    simp [Nat.mul_comm]
  omega

/- ### Projective chart sending a line L to infinity and the extreme-slope hull bound -/





lemma normSq_sub_pos {a₀ b₀ : ℝ²} (hne : a₀ ≠ b₀) :
    0 < (b₀ 0 - a₀ 0) ^ 2 + (b₀ 1 - a₀ 1) ^ 2 := by
  have h0 : ¬ (b₀ 0 - a₀ 0 = 0 ∧ b₀ 1 - a₀ 1 = 0) := by
    rintro ⟨h0, h1⟩
    apply hne
    ext i
    fin_cases i
    · change a₀ 0 = b₀ 0; linarith
    · change a₀ 1 = b₀ 1; linarith
  rcases not_and_or.mp h0 with h | h
  · positivity
  · positivity

lemma projCoords_eq_imp_eq {a₀ b₀ x y : ℝ²} (hne : a₀ ≠ b₀)
    (hα : (-(b₀ 1 - a₀ 1) * (x 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (x 1 - a₀ 1)) = (-(b₀ 1 - a₀ 1) * (y 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (y 1 - a₀ 1)))
    (hβ : ((b₀ 0 - a₀ 0) * (x 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (x 1 - a₀ 1)) = ((b₀ 0 - a₀ 0) * (y 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (y 1 - a₀ 1))) : x = y := by
  have hd : (b₀ 0 - a₀ 0) ^ 2 + (b₀ 1 - a₀ 1) ^ 2 ≠ 0 := (normSq_sub_pos hne).ne'
  have hx0 : ((b₀ 0 - a₀ 0) ^ 2 + (b₀ 1 - a₀ 1) ^ 2) * (x 0 - y 0) = 0 := by
    linear_combination (b₀ 0 - a₀ 0) * hβ - (b₀ 1 - a₀ 1) * hα
  have hx1 : ((b₀ 0 - a₀ 0) ^ 2 + (b₀ 1 - a₀ 1) ^ 2) * (x 1 - y 1) = 0 := by
    linear_combination (b₀ 1 - a₀ 1) * hβ + (b₀ 0 - a₀ 0) * hα
  have e0 : x 0 - y 0 = 0 := (mul_eq_zero.mp hx0).resolve_left hd
  have e1 : x 1 - y 1 = 0 := (mul_eq_zero.mp hx1).resolve_left hd
  ext i
  fin_cases i
  · change x 0 = y 0; linarith
  · change x 1 = y 1; linarith

lemma projAlpha_lineMap (a₀ b₀ p q : ℝ²) (t : ℝ) :
    (-(b₀ 1 - a₀ 1) * ((AffineMap.lineMap p q t) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((AffineMap.lineMap p q t) 1 - a₀ 1)) =
      (1 - t) * (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)) + t * (-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)) := by
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma projBeta_lineMap (a₀ b₀ p q : ℝ²) (t : ℝ) :
    ((b₀ 0 - a₀ 0) * ((AffineMap.lineMap p q t) 0 - a₀ 0) + (b₀ 1 - a₀ 1) * ((AffineMap.lineMap p q t) 1 - a₀ 1)) =
      (1 - t) * ((b₀ 0 - a₀ 0) * (p 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (p 1 - a₀ 1)) + t * ((b₀ 0 - a₀ 0) * (q 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (q 1 - a₀ 1)) := by
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma mem_line_iff_projAlpha_eq_zero {a₀ b₀ x : ℝ²} (hne : a₀ ≠ b₀) :
    x ∈ line[ℝ, a₀, b₀] ↔ (-(b₀ 1 - a₀ 1) * (x 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (x 1 - a₀ 1)) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [projAlpha_lineMap]
    ring
  · intro hα
    have hd : (b₀ 0 - a₀ 0) ^ 2 + (b₀ 1 - a₀ 1) ^ 2 ≠ 0 := (normSq_sub_pos hne).ne'
    refine ⟨((b₀ 0 - a₀ 0) * (x 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (x 1 - a₀ 1)) / ((b₀ 0 - a₀ 0) ^ 2 + (b₀ 1 - a₀ 1) ^ 2), ?_⟩
    apply projCoords_eq_imp_eq hne
    · rw [projAlpha_lineMap, hα]
      ring
    · rw [projBeta_lineMap]
      have ha : ((b₀ 0 - a₀ 0) * (a₀ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₀ 1 - a₀ 1)) = 0 := by ring
      have hb : ((b₀ 0 - a₀ 0) * (b₀ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (b₀ 1 - a₀ 1)) = (b₀ 0 - a₀ 0) ^ 2 + (b₀ 1 - a₀ 1) ^ 2 := by
        ring
      rw [ha, hb]
      field_simp [hd]
      ring

lemma mem_line_from_core_iff {a₀ b₀ a p q : ℝ²} (hne : a₀ ≠ b₀)
    (ha : a ∈ line[ℝ, a₀, b₀]) (hp : p ∉ line[ℝ, a₀, b₀]) (hq : q ∉ line[ℝ, a₀, b₀]) :
    q ∈ line[ℝ, a, p] ↔
      (((b₀ 0 - a₀ 0) * (q 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (q 1 - a₀ 1)) / (-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1))) - ((b₀ 0 - a₀ 0) * (a 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a 1 - a₀ 1)) * (((-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)))⁻¹) =
        (((b₀ 0 - a₀ 0) * (p 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (p 1 - a₀ 1)) / (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1))) - ((b₀ 0 - a₀ 0) * (a 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a 1 - a₀ 1)) * (((-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)))⁻¹) := by
  have hαa : (-(b₀ 1 - a₀ 1) * (a 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (a 1 - a₀ 1)) = 0 := (mem_line_iff_projAlpha_eq_zero hne).mp ha
  have hαp : (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)) ≠ 0 := mt (mem_line_iff_projAlpha_eq_zero hne).mpr hp
  have hαq : (-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)) ≠ 0 := mt (mem_line_iff_projAlpha_eq_zero hne).mpr hq
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    have hαt : (-(b₀ 1 - a₀ 1) * ((AffineMap.lineMap a p t) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((AffineMap.lineMap a p t) 1 - a₀ 1)) = t * (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)) := by
      rw [projAlpha_lineMap, hαa]; ring
    have hβt : ((b₀ 0 - a₀ 0) * ((AffineMap.lineMap a p t) 0 - a₀ 0) + (b₀ 1 - a₀ 1) * ((AffineMap.lineMap a p t) 1 - a₀ 1)) =
        (1 - t) * ((b₀ 0 - a₀ 0) * (a 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a 1 - a₀ 1)) + t * ((b₀ 0 - a₀ 0) * (p 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (p 1 - a₀ 1)) := projBeta_lineMap a₀ b₀ a p t
    rw [hαt] at hαq ⊢
    rw [hβt]
    have ht : t ≠ 0 := left_ne_zero_of_mul hαq
    field_simp [hαp, ht]
    ring
  · intro heq
    refine ⟨(-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)) / (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)), ?_⟩
    apply projCoords_eq_imp_eq hne
    · rw [projAlpha_lineMap]
      generalize (-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)) = Aq at *
      generalize (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)) = Ap at *
      generalize (-(b₀ 1 - a₀ 1) * (a 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (a 1 - a₀ 1)) = Aa at *
      subst hαa
      field_simp
      ring
    · rw [projBeta_lineMap]
      generalize (-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)) = Aq at *
      generalize (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)) = Ap at *
      generalize ((b₀ 0 - a₀ 0) * (q 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (q 1 - a₀ 1)) = Bq at *
      generalize ((b₀ 0 - a₀ 0) * (p 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (p 1 - a₀ 1)) = Bp at *
      generalize ((b₀ 0 - a₀ 0) * (a 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a 1 - a₀ 1)) = Ba at *
      have hclear : Bq * Ap - Ba * Ap = Bp * Aq - Ba * Aq := by
        have h1 : (Bq / Aq - Ba * Aq⁻¹) * (Ap * Aq) =
            (Bp / Ap - Ba * Ap⁻¹) * (Ap * Aq) := congrArg (· * _) heq
        field_simp [hαp, hαq] at h1
        linarith
      field_simp [hαp]
      linarith

lemma projU_ne_of_same_slope_ne {a₀ b₀ a p q : ℝ²} (hne : a₀ ≠ b₀)
    (hp : p ∉ line[ℝ, a₀, b₀]) (hq : q ∉ line[ℝ, a₀, b₀])
    (hpq : p ≠ q)
    (hs : (((b₀ 0 - a₀ 0) * (q 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (q 1 - a₀ 1)) / (-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1))) - ((b₀ 0 - a₀ 0) * (a 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a 1 - a₀ 1)) * (((-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)))⁻¹) =
          (((b₀ 0 - a₀ 0) * (p 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (p 1 - a₀ 1)) / (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1))) - ((b₀ 0 - a₀ 0) * (a 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a 1 - a₀ 1)) * (((-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)))⁻¹)) :
    (((-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)))⁻¹) ≠ (((-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)))⁻¹) := by
  intro hu
  have hαp : (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)) ≠ 0 := mt (mem_line_iff_projAlpha_eq_zero hne).mpr hp
  have hαq : (-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)) ≠ 0 := mt (mem_line_iff_projAlpha_eq_zero hne).mpr hq
  have hw : (((b₀ 0 - a₀ 0) * (p 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (p 1 - a₀ 1)) / (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1))) = (((b₀ 0 - a₀ 0) * (q 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (q 1 - a₀ 1)) / (-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1))) := by rw [hu] at hs; linarith
  have hα : (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)) = (-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)) := by
    exact inv_injective hu
  have hβ : ((b₀ 0 - a₀ 0) * (p 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (p 1 - a₀ 1)) = ((b₀ 0 - a₀ 0) * (q 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (q 1 - a₀ 1)) := by
    rw [hα] at hw
    exact (div_left_inj' hαq).mp hw
  exact hpq (projCoords_eq_imp_eq hne hα hβ)

/-- General extreme-slope hull bound: for any line L and any finite noncollinear set T
disjoint from L, at most floor(|T|/2) points on L have no isolated lines into T. -/
lemma card_zero_isolated_le_half {a₀ b₀ : ℝ²} (hne : a₀ ≠ b₀)
    {A T : Finset ℝ²}
    (hA : ∀ a ∈ A, a ∈ line[ℝ, a₀, b₀])
    (hT : ∀ p ∈ T, p ∉ line[ℝ, a₀, b₀])
    (hcol : ¬ Collinear ℝ (T : Set ℝ²)) :
    2 * (A.filter (fun a => ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card = 0)).card ≤ T.card := by
  classical
  let L := line[ℝ, a₀, b₀]
  let S₀ := A.filter (fun a => ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card = 0)
  have hTne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hcol
    rw [hemp, Finset.coe_empty]
    exact collinear_empty ℝ ℝ²
  let f (a p : ℝ²) : ℝ := (((b₀ 0 - a₀ 0) * (p 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (p 1 - a₀ 1)) / (-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1))) - ((b₀ 0 - a₀ 0) * (a 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a 1 - a₀ 1)) * (((-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)))⁻¹)
  have hno_iso {a : ℝ²} (ha : a ∈ S₀) {p : ℝ²} (hp : p ∈ T) :
      ∃ q ∈ T, q ≠ p ∧ f a q = f a p := by
    have haA : a ∈ A := (mem_filter.mp ha).1
    have hzero : ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card = 0 := (mem_filter.mp ha).2
    have hcard_ne : ((T.filter (· ∈ line[ℝ, a, p]))).card ≠ 1 := by
      intro h1
      have hmem : line[ℝ, a, p] ∈ (((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1)) :=
        mem_filter.mpr ⟨mem_linesThrough_iff.mpr ⟨p, hp, rfl⟩, h1⟩
      have hpos : 0 < ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card := card_pos.mpr ⟨_, hmem⟩
      omega
    have hpmem : p ∈ (T.filter (· ∈ line[ℝ, a, p])) :=
      mem_filter.mpr ⟨hp, right_mem_affineSpan_pair ℝ a p⟩
    have hgt1 : 1 < ((T.filter (· ∈ line[ℝ, a, p]))).card := by
      have hge1 : 1 ≤ ((T.filter (· ∈ line[ℝ, a, p]))).card := card_pos.mpr ⟨p, hpmem⟩
      omega
    obtain ⟨q, hqfib, hqp⟩ := Finset.exists_mem_ne hgt1 p
    obtain ⟨hqT, hql⟩ := mem_filter.mp hqfib
    exact ⟨q, hqT, hqp, (mem_line_from_core_iff hne (hA a haA) (hT p hp) (hT q hqT)).mp hql⟩
  have hex_max (a : ℝ²) (ha : a ∈ S₀) :
      ∃ p q, p ∈ T ∧ q ∈ T ∧
        (∀ z ∈ T, f a z ≤ f a p) ∧ f a q = f a p ∧ (((-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)))⁻¹) < (((-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)))⁻¹) := by
    obtain ⟨p₀, hp₀T, hp₀max⟩ := Finset.exists_max_image T (f a) hTne
    obtain ⟨p₁, hp₁T, hp₁ne, hp₁eq⟩ := hno_iso ha hp₀T
    have hune : (((-(b₀ 1 - a₀ 1) * (p₀ 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p₀ 1 - a₀ 1)))⁻¹) ≠ (((-(b₀ 1 - a₀ 1) * (p₁ 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p₁ 1 - a₀ 1)))⁻¹) :=
      projU_ne_of_same_slope_ne hne (hT p₀ hp₀T) (hT p₁ hp₁T) hp₁ne.symm hp₁eq
    rcases lt_or_gt_of_ne hune with hlt | hgt
    · exact ⟨p₀, p₁, hp₀T, hp₁T, hp₀max, hp₁eq, hlt⟩
    · refine ⟨p₁, p₀, hp₁T, hp₀T, ?_, hp₁eq.symm, hgt⟩
      intro z hz
      rw [hp₁eq]
      exact hp₀max z hz
  have hex_min (a : ℝ²) (ha : a ∈ S₀) :
      ∃ p q, p ∈ T ∧ q ∈ T ∧
        (∀ z ∈ T, f a p ≤ f a z) ∧ f a q = f a p ∧ (((-(b₀ 1 - a₀ 1) * (p 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p 1 - a₀ 1)))⁻¹) < (((-(b₀ 1 - a₀ 1) * (q 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (q 1 - a₀ 1)))⁻¹) := by
    obtain ⟨p₀, hp₀T, hp₀min⟩ := Finset.exists_min_image T (f a) hTne
    obtain ⟨p₁, hp₁T, hp₁ne, hp₁eq⟩ := hno_iso ha hp₀T
    have hune : (((-(b₀ 1 - a₀ 1) * (p₀ 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p₀ 1 - a₀ 1)))⁻¹) ≠ (((-(b₀ 1 - a₀ 1) * (p₁ 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (p₁ 1 - a₀ 1)))⁻¹) :=
      projU_ne_of_same_slope_ne hne (hT p₀ hp₀T) (hT p₁ hp₁T) hp₁ne.symm hp₁eq
    rcases lt_or_gt_of_ne hune with hlt | hgt
    · exact ⟨p₀, p₁, hp₀T, hp₁T, hp₀min, hp₁eq, hlt⟩
    · refine ⟨p₁, p₀, hp₁T, hp₀T, ?_, hp₁eq.symm, hgt⟩
      intro z hz
      rw [hp₁eq]
      exact hp₀min z hz
  let Lplus (a : ℝ²) : ℝ² := if h : a ∈ S₀ then (hex_max a h).choose else a₀
  let Rplus (a : ℝ²) : ℝ² := if h : a ∈ S₀ then (hex_max a h).choose_spec.choose else a₀
  let Lminus (a : ℝ²) : ℝ² := if h : a ∈ S₀ then (hex_min a h).choose else a₀
  let Rminus (a : ℝ²) : ℝ² := if h : a ∈ S₀ then (hex_min a h).choose_spec.choose else a₀
  have hmax_spec {a : ℝ²} (ha : a ∈ S₀) :
      Lplus a ∈ T ∧ Rplus a ∈ T ∧
      (∀ z ∈ T, f a z ≤ f a (Lplus a)) ∧
      f a (Rplus a) = f a (Lplus a) ∧
      (((-(b₀ 1 - a₀ 1) * ((Lplus a) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Lplus a) 1 - a₀ 1)))⁻¹) < (((-(b₀ 1 - a₀ 1) * ((Rplus a) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Rplus a) 1 - a₀ 1)))⁻¹) := by
    simpa only [Lplus, Rplus, dif_pos ha] using (hex_max a ha).choose_spec.choose_spec
  have hmin_spec {a : ℝ²} (ha : a ∈ S₀) :
      Lminus a ∈ T ∧ Rminus a ∈ T ∧
      (∀ z ∈ T, f a (Lminus a) ≤ f a z) ∧
      f a (Rminus a) = f a (Lminus a) ∧
      (((-(b₀ 1 - a₀ 1) * ((Lminus a) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Lminus a) 1 - a₀ 1)))⁻¹) < (((-(b₀ 1 - a₀ 1) * ((Rminus a) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Rminus a) 1 - a₀ 1)))⁻¹) := by
    simpa only [Lminus, Rminus, dif_pos ha] using (hex_min a ha).choose_spec.choose_spec
  have hβ_inj : ∀ {a₁ a₂ : ℝ²}, a₁ ∈ S₀ → a₂ ∈ S₀ →
      ((b₀ 0 - a₀ 0) * (a₁ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₁ 1 - a₀ 1)) = ((b₀ 0 - a₀ 0) * (a₂ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₂ 1 - a₀ 1)) → a₁ = a₂ := by
    intro a₁ a₂ h1 h2 hβ
    have hα1 : (-(b₀ 1 - a₀ 1) * (a₁ 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (a₁ 1 - a₀ 1)) = 0 :=
      (mem_line_iff_projAlpha_eq_zero hne).mp (hA a₁ (mem_filter.mp h1).1)
    have hα2 : (-(b₀ 1 - a₀ 1) * (a₂ 0 - a₀ 0) + (b₀ 0 - a₀ 0) * (a₂ 1 - a₀ 1)) = 0 :=
      (mem_line_iff_projAlpha_eq_zero hne).mp (hA a₂ (mem_filter.mp h2).1)
    exact projCoords_eq_imp_eq hne (hα1.trans hα2.symm) hβ
  have hRplus_inj : Set.InjOn Rplus (S₀ : Set ℝ²) := by
    intro a₁ ha₁ a₂ ha₂ heq
    by_contra hne_a
    have hβne : ((b₀ 0 - a₀ 0) * (a₁ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₁ 1 - a₀ 1)) ≠ ((b₀ 0 - a₀ 0) * (a₂ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₂ 1 - a₀ 1)) :=
      fun h => hne_a (hβ_inj ha₁ ha₂ h)
    have hstep : ∀ {x y : ℝ²}, x ∈ S₀ → y ∈ S₀ →
        ((b₀ 0 - a₀ 0) * (x 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (x 1 - a₀ 1)) < ((b₀ 0 - a₀ 0) * (y 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (y 1 - a₀ 1)) →
        (((-(b₀ 1 - a₀ 1) * ((Rplus y) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Rplus y) 1 - a₀ 1)))⁻¹) < (((-(b₀ 1 - a₀ 1) * ((Rplus x) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Rplus x) 1 - a₀ 1)))⁻¹) := by
      intro x y hx hy hlt
      obtain ⟨hLxT, _, hLxMax, _, hLltR⟩ := hmax_spec hx
      obtain ⟨_, hRyT, hLyMax, hRyEq, _⟩ := hmax_spec hy
      have h1 : f x (Rplus y) ≤ f x (Lplus x) := hLxMax (Rplus y) hRyT
      have h2 : f y (Lplus x) ≤ f y (Rplus y) := by
        rw [hRyEq]; exact hLyMax (Lplus x) hLxT
      dsimp only [f] at h1 h2
      have hmul : (((b₀ 0 - a₀ 0) * (y 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (y 1 - a₀ 1)) - ((b₀ 0 - a₀ 0) * (x 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (x 1 - a₀ 1))) *
          ((((-(b₀ 1 - a₀ 1) * ((Lplus x) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Lplus x) 1 - a₀ 1)))⁻¹) - (((-(b₀ 1 - a₀ 1) * ((Rplus y) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Rplus y) 1 - a₀ 1)))⁻¹)) ≥ 0 := by linarith
      have hle : (((-(b₀ 1 - a₀ 1) * ((Rplus y) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Rplus y) 1 - a₀ 1)))⁻¹) ≤ (((-(b₀ 1 - a₀ 1) * ((Lplus x) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Lplus x) 1 - a₀ 1)))⁻¹) := by nlinarith
      linarith
    rcases lt_or_gt_of_ne hβne with hlt | hgt
    · have := hstep ha₁ ha₂ hlt
      rw [heq] at this
      exact lt_irrefl _ this
    · have := hstep ha₂ ha₁ hgt
      rw [heq] at this
      exact lt_irrefl _ this
  have hLminus_inj : Set.InjOn Lminus (S₀ : Set ℝ²) := by
    intro a₁ ha₁ a₂ ha₂ heq
    by_contra hne_a
    have hβne : ((b₀ 0 - a₀ 0) * (a₁ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₁ 1 - a₀ 1)) ≠ ((b₀ 0 - a₀ 0) * (a₂ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₂ 1 - a₀ 1)) :=
      fun h => hne_a (hβ_inj ha₁ ha₂ h)
    have hstep : ∀ {x y : ℝ²}, x ∈ S₀ → y ∈ S₀ →
        ((b₀ 0 - a₀ 0) * (x 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (x 1 - a₀ 1)) < ((b₀ 0 - a₀ 0) * (y 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (y 1 - a₀ 1)) →
        (((-(b₀ 1 - a₀ 1) * ((Lminus x) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Lminus x) 1 - a₀ 1)))⁻¹) < (((-(b₀ 1 - a₀ 1) * ((Lminus y) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Lminus y) 1 - a₀ 1)))⁻¹) := by
      intro x y hx hy hlt
      obtain ⟨_, hRxT, hLxMin, hRxEq, hLltR⟩ := hmin_spec hx
      obtain ⟨hLyT, _, hLyMin, _, _⟩ := hmin_spec hy
      have h1 : f x (Rminus x) ≤ f x (Lminus y) := by
        rw [hRxEq]; exact hLxMin (Lminus y) hLyT
      have h2 : f y (Lminus y) ≤ f y (Rminus x) := hLyMin (Rminus x) hRxT
      dsimp only [f] at h1 h2
      have hle : (((-(b₀ 1 - a₀ 1) * ((Rminus x) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Rminus x) 1 - a₀ 1)))⁻¹) ≤ (((-(b₀ 1 - a₀ 1) * ((Lminus y) 0 - a₀ 0) + (b₀ 0 - a₀ 0) * ((Lminus y) 1 - a₀ 1)))⁻¹) := by nlinarith
      linarith
    rcases lt_or_gt_of_ne hβne with hlt | hgt
    · have := hstep ha₁ ha₂ hlt
      rw [heq] at this
      exact lt_irrefl _ this
    · have := hstep ha₂ ha₁ hgt
      rw [heq] at this
      exact lt_irrefl _ this
  have hdisj : Disjoint (S₀.image Rplus) (S₀.image Lminus) := by
    apply Finset.disjoint_left.mpr
    intro w hw₁ hw₂
    obtain ⟨a₁, ha₁, hwR⟩ := mem_image.mp hw₁
    obtain ⟨a₂, ha₂, hwL⟩ := mem_image.mp hw₂
    obtain ⟨hL1T, hR1T, hL1Max, hR1Eq, hU1⟩ := hmax_spec ha₁
    obtain ⟨hL2T, hR2T, hL2Min, hR2Eq, hU2⟩ := hmin_spec ha₂
    have h1 : ((b₀ 0 - a₀ 0) * (a₁ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₁ 1 - a₀ 1)) ≤ ((b₀ 0 - a₀ 0) * (a₂ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₂ 1 - a₀ 1)) := by
      have ha : f a₂ (Lminus a₂) ≤ f a₂ (Lplus a₁) := hL2Min (Lplus a₁) hL1T
      have hb : f a₁ (Rplus a₁) = f a₁ (Lplus a₁) := hR1Eq
      rw [hwR] at hb hU1
      rw [hwL] at ha
      dsimp only [f] at ha hb
      nlinarith
    have h2 : ((b₀ 0 - a₀ 0) * (a₂ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₂ 1 - a₀ 1)) ≤ ((b₀ 0 - a₀ 0) * (a₁ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₁ 1 - a₀ 1)) := by
      have ha : f a₁ (Rminus a₂) ≤ f a₁ (Lplus a₁) := hL1Max (Rminus a₂) hR2T
      have hb : f a₂ (Rminus a₂) = f a₂ (Lminus a₂) := hR2Eq
      rw [← hR1Eq, hwR] at ha
      rw [hwL] at hb hU2
      dsimp only [f] at ha hb
      nlinarith
    have hβeq : ((b₀ 0 - a₀ 0) * (a₁ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₁ 1 - a₀ 1)) = ((b₀ 0 - a₀ 0) * (a₂ 0 - a₀ 0) + (b₀ 1 - a₀ 1) * (a₂ 1 - a₀ 1)) := le_antisymm h1 h2
    have haeq : a₁ = a₂ := hβ_inj ha₁ ha₂ hβeq
    subst haeq
    have hwT : w ∈ T := hwR ▸ hR1T
    apply hcol
    rw [collinear_iff_of_mem (p₀ := w) (by exact_mod_cast hwT)]
    refine ⟨a₁ -ᵥ w, ?_⟩
    intro z hz
    have hzT : z ∈ T := by exact_mod_cast hz
    have hfz_le : f a₁ z ≤ f a₁ w := by
      rw [← hwR, hR1Eq]
      exact hL1Max z hzT
    have hfz_ge : f a₁ w ≤ f a₁ z := by
      rw [← hwL]
      exact hL2Min z hzT
    have hfz : f a₁ z = f a₁ w := le_antisymm hfz_le hfz_ge
    have hzline : z ∈ line[ℝ, a₁, w] :=
      (mem_line_from_core_iff hne (hA a₁ (mem_filter.mp ha₁).1) (hT w hwT) (hT z hzT)).mpr hfz
    have hzline' : z ∈ line[ℝ, w, a₁] := by
      rwa [AffineSubspace.affineSpan_pair_comm]
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hzline'
    refine ⟨t, ?_⟩
    rw [← ht, AffineMap.lineMap_apply]
  have hsub : S₀.image Rplus ∪ S₀.image Lminus ⊆ T := by
    intro w hw
    rcases mem_union.mp hw with h1 | h2
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h1
      exact (hmax_spec ha).2.1
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h2
      exact (hmin_spec ha).1
  have hcard_u : (S₀.image Rplus ∪ S₀.image Lminus).card ≤ T.card := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hRplus_inj,
    card_image_of_injOn hLminus_inj] at hcard_u
  change 2 * S₀.card ≤ T.card
  omega

/- ### Complete proof of the no-3-collinear (conic + line) boundary odd bound -/


lemma fiber_card_le_two_of_noThreeCollinear {T : Finset ℝ²} (hno3 : (∀ p3_ ∈ T, ∀ q3_ ∈ T, ∀ r3_ ∈ T, p3_ ≠ q3_ → r3_ ∈ line[ℝ, p3_, q3_] → r3_ = p3_ ∨ r3_ = q3_))
    {a : ℝ²} {l : AffineSubspace ℝ ℝ²} (hl : l ∈ (T.image (fun pp_ => line[ℝ, a, pp_]))) :
    ((T.filter (· ∈ l))).card ≤ 2 := by
  obtain ⟨x, _, rfl⟩ := mem_linesThrough_iff.mp hl
  by_contra hgt
  push Not at hgt
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < ((T.filter (· ∈ line[ℝ, a, x]))).card)
  obtain ⟨q, hq⟩ := Finset.card_pos.mp
    (by rw [card_erase_of_mem hp]; omega : 0 < (((T.filter (· ∈ line[ℝ, a, x]))).erase p).card)
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (by
    rw [card_erase_of_mem hq, card_erase_of_mem hp]
    omega : 0 < ((((T.filter (· ∈ line[ℝ, a, x]))).erase p).erase q).card)
  have hrq : r ≠ q := (mem_erase.mp hr).1
  have hrp : r ≠ p := (mem_erase.mp (mem_erase.mp hr).2).1
  have hqp : q ≠ p := (mem_erase.mp hq).1
  obtain ⟨hpT, hpl⟩ := mem_filter.mp hp
  obtain ⟨hqT, hql⟩ := mem_filter.mp (mem_erase.mp hq).2
  obtain ⟨hrT, hrl⟩ := mem_filter.mp (mem_erase.mp (mem_erase.mp hr).2).2
  have heq := affineSpan_pair_eq_of_mem_of_mem_of_ne hpl hql hqp.symm
  rcases hno3 p hpT q hqT r hrT hqp.symm (heq.symm ▸ hrl) with rfl | rfl
  · exact hrp rfl
  · exact hrq rfl

lemma excessCount_eq_zero_of_noThreeCollinear {T : Finset ℝ²} (hno3 : (∀ p3_ ∈ T, ∀ q3_ ∈ T, ∀ r3_ ∈ T, p3_ ≠ q3_ → r3_ ∈ line[ℝ, p3_, q3_] → r3_ = p3_ ∨ r3_ = q3_))
    (a : ℝ²) : (∑ ll_ ∈ ((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => 3 ≤ ((T.filter (· ∈ ll_))).card), ((T.filter (· ∈ ll_))).card * (((T.filter (· ∈ ll_))).card - 2)) = 0 := by
  apply sum_eq_zero
  intro l hl
  obtain ⟨hlT, h3⟩ := mem_filter.mp hl
  have hle := fiber_card_le_two_of_noThreeCollinear hno3 hlT
  omega

lemma isolated_parity_of_noThreeCollinear {T : Finset ℝ²} (hno3 : (∀ p3_ ∈ T, ∀ q3_ ∈ T, ∀ r3_ ∈ T, p3_ ≠ q3_ → r3_ ∈ line[ℝ, p3_, q3_] → r3_ = p3_ ∨ r3_ = q3_))
    {a : ℝ²} (haT : a ∉ T) :
    ∃ k : ℕ, T.card = ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card + 2 * k := by
  have hsum := sum_card_fiber haT
  let L2 := ((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun l => ((T.filter (· ∈ l))).card = 2)
  refine ⟨L2.card, ?_⟩
  rw [← hsum]
  have hdisj : Disjoint ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))) L2 := by
    apply Finset.disjoint_left.mpr
    intro l h1 h2
    have e1 := (mem_filter.mp h1).2
    have e2 := (mem_filter.mp h2).2
    omega
  have hunion : (T.image (fun pp_ => line[ℝ, a, pp_])) = (((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1)) ∪ L2 := by
    ext l
    simp only [mem_union, L2, mem_filter]
    constructor
    · intro hl
      obtain ⟨p, hpT, rfl⟩ := mem_linesThrough_iff.mp hl
      have hge1 : 1 ≤ ((T.filter (· ∈ line[ℝ, a, p]))).card :=
        card_pos.mpr ⟨p, mem_filter.mpr ⟨hpT, right_mem_affineSpan_pair ℝ a p⟩⟩
      have hle2 := fiber_card_le_two_of_noThreeCollinear hno3 hl
      by_cases h1 : ((T.filter (· ∈ line[ℝ, a, p]))).card = 1
      · exact Or.inl ⟨hl, h1⟩
      · exact Or.inr ⟨hl, by omega⟩
    · rintro (⟨hl, _⟩ | ⟨hl, _⟩) <;> exact hl
  conv_lhs => rw [hunion]
  rw [sum_union hdisj]
  have s1 : ∑ l ∈ (((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1)), ((T.filter (· ∈ l))).card = ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card := by
    calc
      ∑ l ∈ (((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1)), ((T.filter (· ∈ l))).card
          = ∑ _l ∈ (((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1)), 1 := sum_congr rfl (fun l hl => (mem_filter.mp hl).2)
      _ = ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card := by simp
  have s2 : ∑ l ∈ L2, ((T.filter (· ∈ l))).card = 2 * L2.card := by
    calc
      ∑ l ∈ L2, ((T.filter (· ∈ l))).card
          = ∑ _l ∈ L2, 2 := sum_congr rfl (fun l hl => (mem_filter.mp hl).2)
      _ = 2 * L2.card := by simp [Nat.mul_comm]
  rw [s1, s2]

lemma not_collinear_of_noThreeCollinear {T : Finset ℝ²} (hno3 : (∀ p3_ ∈ T, ∀ q3_ ∈ T, ∀ r3_ ∈ T, p3_ ≠ q3_ → r3_ ∈ line[ℝ, p3_, q3_] → r3_ = p3_ ∨ r3_ = q3_))
    (hcard : 3 ≤ T.card) : ¬ Collinear ℝ (T : Set ℝ²) := by
  intro hcol
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hp]; omega : 0 < (T.erase p).card)
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (by
    rw [card_erase_of_mem hq, card_erase_of_mem hp]; omega : 0 < ((T.erase p).erase q).card)
  have hqp : q ≠ p := (mem_erase.mp hq).1
  have hrq : r ≠ q := (mem_erase.mp hr).1
  have hrp : r ≠ p := (mem_erase.mp (mem_erase.mp hr).2).1
  have hqT : q ∈ T := (mem_erase.mp hq).2
  have hrT : r ∈ T := (mem_erase.mp (mem_erase.mp hr).2).2
  have hrl : r ∈ line[ℝ, p, q] := hcol.mem_affineSpan_of_mem_of_ne hp hqT hrT hqp.symm
  rcases hno3 p hp q hqT r hrT hqp.symm hrl with rfl | rfl
  · exact hrp rfl
  · exact hrq rfl

lemma ordinaryLines_ge_three_halves_isolated (s : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (hcard : (s.filter (· ∉ L)).card = (s.filter (· ∈ L)).card + 1)
    (hno3 : (∀ p3_ ∈ (s.filter (· ∉ L)), ∀ q3_ ∈ (s.filter (· ∉ L)), ∀ r3_ ∈ (s.filter (· ∉ L)), p3_ ≠ q3_ → r3_ ∈ line[ℝ, p3_, q3_] → r3_ = p3_ ∨ r3_ = q3_)) :
    3 * ∑ a ∈ s.filter (· ∈ L), (((((s.filter (· ∉ L)).image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => (((s.filter (· ∉ L)).filter (· ∈ ll_))).card = 1))).card ≤
      2 * (ordinaryLines s).card := by
  classical
  let A := s.filter (· ∈ L)
  let T := s.filter (· ∉ L)
  have hA : ∀ a ∈ A, a ∈ L := fun a ha => (mem_filter.mp ha).2
  have hT : ∀ p ∈ T, p ∉ L := fun p hp => (mem_filter.mp hp).2
  have hAs : ∀ a ∈ A, a ∈ s := fun a ha => (mem_filter.mp ha).1
  have hTs : ∀ p ∈ T, p ∈ s := fun p hp => (mem_filter.mp hp).1
  let outOrd := ((T.offDiag.filter (fun xx_ => ∀ aa_ ∈ A, aa_ ∉ line[ℝ, xx_.1, xx_.2]))).image (fun x => line[ℝ, x.1, x.2])
  have hdisj_iso : (A : Set ℝ²).PairwiseDisjoint ((fun (zz0 : ℝ²) => (((T.image (fun pp_ => line[ℝ, zz0, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1)))) := by
    intro a₁ ha₁ a₂ ha₂ hne
    apply Finset.disjoint_left.mpr
    intro l hl₁ hl₂
    obtain ⟨p₁, hp₁T, rfl⟩ := mem_linesThrough_iff.mp (mem_filter.mp hl₁).1
    obtain ⟨p₂, hp₂T, heq⟩ := mem_linesThrough_iff.mp (mem_filter.mp hl₂).1
    have ha₂l : a₂ ∈ line[ℝ, a₁, p₁] := heq ▸ left_mem_affineSpan_pair ℝ a₂ p₂
    have ha₂l' : a₂ ∈ line[ℝ, p₁, a₁] := by
      rwa [AffineSubspace.affineSpan_pair_comm]
    exact hne (unique_core L (hT p₁ hp₁T) (hA a₁ ha₁) (hA a₂ ha₂) ha₂l').symm
  have hdisj_out_iso : Disjoint outOrd (A.biUnion ((fun (zz0 : ℝ²) => (((T.image (fun pp_ => line[ℝ, zz0, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))))) := by
    apply Finset.disjoint_left.mpr
    intro l hl₁ hl₂
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hl₁
    obtain ⟨a, haA, hla⟩ := mem_biUnion.mp hl₂
    obtain ⟨p, hpT, heq⟩ := mem_linesThrough_iff.mp (mem_filter.mp hla).1
    have hal : a ∈ line[ℝ, x.1, x.2] := heq ▸ left_mem_affineSpan_pair ℝ a p
    exact (mem_filter.mp hx).2 a haA hal
  have hiso_sub : A.biUnion ((fun (zz0 : ℝ²) => (((T.image (fun pp_ => line[ℝ, zz0, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1)))) ⊆ ordinaryLines s := by
    intro l hl
    obtain ⟨a, haA, hla⟩ := mem_biUnion.mp hl
    obtain ⟨hlT, hcard1⟩ := mem_filter.mp hla
    obtain ⟨p, hpT, rfl⟩ := mem_linesThrough_iff.mp hlT
    have hap : a ≠ p := fun h => hT p hpT (h ▸ hA a haA)
    apply mem_ordinaryLines.mpr
    refine ⟨⟨a, hAs a haA, p, hTs p hpT, hap, rfl⟩, ?_⟩
    have hpair : s.filter (· ∈ line[ℝ, a, p]) = {a, p} := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxs, hxl⟩ := mem_filter.mp hx
        by_cases hxL : x ∈ L
        · have hxl' : x ∈ line[ℝ, p, a] := by rwa [AffineSubspace.affineSpan_pair_comm]
          have eq := unique_core L (hT p hpT) (hA a haA) hxL hxl'
          simp [eq]
        · have hxfib : x ∈ (T.filter (· ∈ line[ℝ, a, p])) :=
            mem_filter.mpr ⟨mem_filter.mpr ⟨hxs, hxL⟩, hxl⟩
          have hpfib : p ∈ (T.filter (· ∈ line[ℝ, a, p])) :=
            mem_filter.mpr ⟨hpT, right_mem_affineSpan_pair ℝ a p⟩
          have eq : x = p := Finset.card_le_one.mp (le_of_eq hcard1) x hxfib p hpfib
          simp [eq]
      · intro hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨hAs x haA, left_mem_affineSpan_pair ℝ x p⟩
        · obtain rfl := Finset.mem_singleton.mp hx
          exact mem_filter.mpr ⟨hTs x hpT, right_mem_affineSpan_pair ℝ a x⟩
    rw [hpair]; simp [hap]
  have hout_sub : outOrd ⊆ ordinaryLines s := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
    obtain ⟨hxoff, hnoA⟩ := mem_filter.mp hx
    obtain ⟨hx1T, hx2T, hxne⟩ := mem_offDiag.mp hxoff
    apply mem_ordinaryLines.mpr
    refine ⟨⟨x.1, hTs x.1 hx1T, x.2, hTs x.2 hx2T, hxne, rfl⟩, ?_⟩
    have hpair : s.filter (· ∈ line[ℝ, x.1, x.2]) = {x.1, x.2} := by
      ext z
      constructor
      · intro hz
        obtain ⟨hzs, hzl⟩ := mem_filter.mp hz
        by_cases hzL : z ∈ L
        · exfalso
          exact hnoA z (mem_filter.mpr ⟨hzs, hzL⟩) hzl
        · have hzT : z ∈ T := mem_filter.mpr ⟨hzs, hzL⟩
          rcases hno3 x.1 hx1T x.2 hx2T z hzT hxne hzl with rfl | rfl <;> simp
      · intro hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨hTs x.1 hx1T, left_mem_affineSpan_pair ℝ x.1 x.2⟩
        · obtain rfl := Finset.mem_singleton.mp hz
          exact mem_filter.mpr ⟨hTs x.2 hx2T, right_mem_affineSpan_pair ℝ x.1 x.2⟩
    rw [hpair]; simp [hxne]
  have hord_ge : outOrd.card + ∑ a ∈ A, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card ≤ (ordinaryLines s).card := by
    rw [← card_biUnion hdisj_iso, ← card_union_of_disjoint hdisj_out_iso]
    exact card_le_card (union_subset hout_sub hiso_sub)
  have hout_le : ((T.offDiag.filter (fun xx_ => ∀ aa_ ∈ A, aa_ ∉ line[ℝ, xx_.1, xx_.2]))).card ≤ 2 * outOrd.card := by
    have hfib : ∀ l ∈ outOrd, (((T.offDiag.filter (fun xx_ => ∀ aa_ ∈ A, aa_ ∉ line[ℝ, xx_.1, xx_.2]))).filter (fun x => line[ℝ, x.1, x.2] = l)).card ≤ 2 := by
      intro l hl
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hl
      obtain ⟨hyoff, _⟩ := mem_filter.mp hy
      obtain ⟨hy1T, hy2T, hyne⟩ := mem_offDiag.mp hyoff
      have hsub : ((T.offDiag.filter (fun xx_ => ∀ aa_ ∈ A, aa_ ∉ line[ℝ, xx_.1, xx_.2]))).filter (fun x => line[ℝ, x.1, x.2] = line[ℝ, y.1, y.2]) ⊆
          {(y.1, y.2), (y.2, y.1)} := by
        intro x hx
        obtain ⟨hxout, hxeq⟩ := mem_filter.mp hx
        obtain ⟨hx1T, hx2T, hxne⟩ := mem_offDiag.mp (mem_filter.mp hxout).1
        have h1 : x.1 ∈ line[ℝ, y.1, y.2] := hxeq ▸ left_mem_affineSpan_pair ℝ x.1 x.2
        have h2 : x.2 ∈ line[ℝ, y.1, y.2] := hxeq ▸ right_mem_affineSpan_pair ℝ x.1 x.2
        rcases hno3 y.1 hy1T y.2 hy2T x.1 hx1T hyne h1 with h1a | h1b <;>
        rcases hno3 y.1 hy1T y.2 hy2T x.2 hx2T hyne h2 with h2a | h2b
        · exact (hxne (h1a.trans h2a.symm)).elim
        · simp [Prod.ext_iff, h1a, h2b]
        · simp [Prod.ext_iff, h1b, h2a]
        · exact (hxne (h1b.trans h2b.symm)).elim
      exact (card_le_card hsub).trans Finset.card_le_two
    calc
      ((T.offDiag.filter (fun xx_ => ∀ aa_ ∈ A, aa_ ∉ line[ℝ, xx_.1, xx_.2]))).card
          = ∑ l ∈ outOrd, (((T.offDiag.filter (fun xx_ => ∀ aa_ ∈ A, aa_ ∉ line[ℝ, xx_.1, xx_.2]))).filter (fun x => line[ℝ, x.1, x.2] = l)).card := by
            rw [← Finset.card_eq_sum_card_image]
      _ ≤ ∑ _l ∈ outOrd, 2 := sum_le_sum hfib
      _ = 2 * outOrd.card := by simp [Nat.mul_comm]
  have hbc := boundary_double_count L hA hT hcard
  have hex : ∑ a ∈ A, (∑ ll_ ∈ ((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => 3 ≤ ((T.filter (· ∈ ll_))).card), ((T.filter (· ∈ ll_))).card * (((T.filter (· ∈ ll_))).card - 2)) = 0 :=
    sum_eq_zero (fun a _ => excessCount_eq_zero_of_noThreeCollinear hno3 a)
  rw [hex, add_zero] at hbc
  change 3 * ∑ a ∈ A, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card ≤ 2 * (ordinaryLines s).card
  omega

/-- Complete proof of the exact 3 * floor(n/4) odd lower bound in the boundary case
|s| = 2|s ∩ L| + 1 whenever the off-line points have no collinear triples (in particular,
for every conic + line configuration, with no asymptotic threshold). -/
theorem noThreeCollinear_boundary_odd (s : Finset ℝ²) (a₀ b₀ : ℝ²)
    (hcard : s.card = 2 * (s.filter (· ∈ line[ℝ, a₀, b₀])).card + 1)
    (hno3 : (∀ p3_ ∈ (s.filter (· ∉ line[ℝ, a₀, b₀])), ∀ q3_ ∈ (s.filter (· ∉ line[ℝ, a₀, b₀])), ∀ r3_ ∈ (s.filter (· ∉ line[ℝ, a₀, b₀])), p3_ ≠ q3_ → r3_ ∈ line[ℝ, p3_, q3_] → r3_ = p3_ ∨ r3_ = q3_)) :
    3 * (s.card / 4) ≤ (ordinaryLines s).card := by
  classical
  let L := line[ℝ, a₀, b₀]
  let A := s.filter (· ∈ L)
  let T := s.filter (· ∉ L)
  change s.card = 2 * A.card + 1 at hcard
  change (∀ p3_ ∈ T, ∀ q3_ ∈ T, ∀ r3_ ∈ T, p3_ ≠ q3_ → r3_ ∈ line[ℝ, p3_, q3_] → r3_ = p3_ ∨ r3_ = q3_) at hno3
  have hsplit : A.card + T.card = s.card := card_filter_add_card_filter_not _
  have hTcard : T.card = A.card + 1 := by omega
  have h32 := ordinaryLines_ge_three_halves_isolated s L hTcard hno3
  have hA : ∀ a ∈ A, a ∈ L := fun a ha => (mem_filter.mp ha).2
  have hT : ∀ p ∈ T, p ∉ L := fun p hp => (mem_filter.mp hp).2
  by_cases hsmall : A.card < 2
  · have : s.card / 4 = 0 := by omega
    rw [this]
    omega
  · push Not at hsmall
    rcases Nat.even_or_odd A.card with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hU : A.card ≤ ∑ a ∈ A, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card := by
        calc
          A.card = ∑ _a ∈ A, 1 := by simp
          _ ≤ ∑ a ∈ A, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card := by
            refine sum_le_sum ?_
            intro a ha
            obtain ⟨r, hr⟩ := isolated_parity_of_noThreeCollinear hno3
              (fun haT => hT a haT (hA a ha))
            omega
      change 3 * ∑ a ∈ A, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card ≤ 2 * (ordinaryLines s).card at h32
      omega
    · have hab : a₀ ≠ b₀ := by
        intro h
        subst h
        have hsub : A ⊆ {a₀} := by
          intro x hx
          have hxL : x ∈ line[ℝ, a₀, a₀] := hA x hx
          obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxL
          simp only [AffineMap.lineMap_same_apply] at ht
          simp [ht.symm]
        have hle1 : A.card ≤ 1 := (card_le_card hsub).trans (by simp)
        omega
      have hcolT : ¬ Collinear ℝ (T : Set ℝ²) :=
        not_collinear_of_noThreeCollinear hno3 (by omega)
      have hS0 := card_zero_isolated_le_half hab hA hT hcolT
      let S₀ := A.filter (fun a => ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card = 0)
      let Spos := A.filter (fun a => ¬ ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card = 0)
      have hSsplit : S₀.card + Spos.card = A.card := card_filter_add_card_filter_not _
      have hSpos_ge : k ≤ Spos.card := by
        change 2 * S₀.card ≤ T.card at hS0
        omega
      have hU : 2 * k ≤ ∑ a ∈ A, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card := by
        calc
          2 * k ≤ 2 * Spos.card := Nat.mul_le_mul_left 2 hSpos_ge
          _ = ∑ _a ∈ Spos, 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ a ∈ Spos, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card := by
            refine sum_le_sum ?_
            intro a ha
            have haA : a ∈ A := (mem_filter.mp ha).1
            have hne0 : ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card ≠ 0 := (mem_filter.mp ha).2
            obtain ⟨r, hr⟩ := isolated_parity_of_noThreeCollinear hno3
              (fun haT => hT a haT (hA a haA))
            omega
          _ ≤ ∑ a ∈ A, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card :=
            sum_le_sum_of_subset (filter_subset _ _)
      change 3 * ∑ a ∈ A, ((((T.image (fun pp_ => line[ℝ, a, pp_]))).filter (fun ll_ => ((T.filter (· ∈ ll_))).card = 1))).card ≤ 2 * (ordinaryLines s).card at h32
      omega

/-- Green-Tao structure (Theorem 2.4, line component): below a linear
ordinary-line threshold, some line contains at least floor(n/2) points and
misses a point of the configuration. -/
def H1 : Prop := ∃ C N : ℕ, ∀ s : Finset ℝ², N ≤ s.card →
  ¬ Collinear ℝ (s : Set ℝ²) → (ordinaryLines s).card + C ≤ s.card →
  ∃ a b : ℝ², ∃ p ∈ s, p ∉ line[ℝ, a, b] ∧
    s.card ≤ 2 * (s.filter (· ∈ line[ℝ, a, b])).card + 1

/-- Boundary odd case with a collinear triple off the line: exactly one more
point lies off the line `ab` than on it, and three distinct off-line points
are collinear. (The case with no such triple is proved in this file.) -/
def H2 : Prop := ∃ N : ℕ, ∀ (s : Finset ℝ²) (a b : ℝ²), N ≤ s.card →
  ¬ Collinear ℝ (s : Set ℝ²) → s.card = 2 * (s.filter (· ∈ line[ℝ, a, b])).card + 1 →
  (∃ p ∈ s, ∃ q ∈ s, ∃ r ∈ s, p ∉ line[ℝ, a, b] ∧ q ∉ line[ℝ, a, b] ∧
    r ∉ line[ℝ, a, b] ∧ p ≠ q ∧ r ∈ line[ℝ, p, q] ∧ r ≠ p ∧ r ≠ q) →
  3 * (s.card / 4) ≤ (ordinaryLines s).card

theorem main : H1 → H2 → type_of% @Erdos210.erdos_210.variants.green_tao_odd := by
  rintro ⟨C, N, hstructure⟩ ⟨M, hoddCase⟩
  apply odd_config_iff.mpr
  refine ⟨max 8 (max (4 * C) (max N M)), by omega, ?_⟩
  intro s hs hodd hcol
  by_contra! hfew
  have hsmall : (ordinaryLines s).card + C ≤ s.card := by omega
  obtain ⟨a, b, p, hp, hoff, hsize⟩ := hstructure s (by omega) hcol hsmall
  let L := line[ℝ, a, b]
  let A := s.filter (· ∈ L)
  let T := s.filter (· ∉ L)
  change s.card ≤ 2 * A.card + 1 at hsize
  have hsplit : A.card + T.card = s.card := card_filter_add_card_filter_not _
  have hT : 0 < T.card := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hoff⟩⟩
  by_cases hm : A.card < T.card
  · have heq : s.card = 2 * A.card + 1 := by omega
    by_cases hno3 : ∀ p ∈ s.filter (· ∉ line[ℝ, a, b]), ∀ q ∈ s.filter (· ∉ line[ℝ, a, b]),
        ∀ r ∈ s.filter (· ∉ line[ℝ, a, b]), p ≠ q → r ∈ line[ℝ, p, q] → r = p ∨ r = q
    · have hbd := noThreeCollinear_boundary_odd s a b heq hno3
      omega
    · apply hfew.not_ge
      apply hoddCase s a b (by omega) hcol heq
      push Not at hno3
      obtain ⟨p, hp, q, hq, r, hr, hpq, hrl, hrp, hrq⟩ := hno3
      rw [mem_filter] at hp hq hr
      exact ⟨p, hp.1, q, hq.1, r, hr.1, hp.2, hq.2, hr.2, hpq, hrl, hrp, hrq⟩
  · have hmix := mixed_secant_bound s L
    change T.card * (A.card - (T.card - 1)) ≤ _ at hmix
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hm)
    have hsub : A.card - (T.card - 1) = d + 1 := by omega
    rw [hsub] at hmix
    have hdiv2 : 3 * (s.card / 4) ≤ s.card - 1 := three_mul_div_four_le_pred_of_odd hodd
    rcases hodd with ⟨k, hk⟩
    have hT1 : 1 ≤ T.card := by omega
    have hd1 : 1 ≤ d := by omega
    have hge0 : s.card ≤ T.card * (d + 1) + 1 := by nlinarith [hsplit, hd, hT1, hd1]
    have hge : s.card - 1 ≤ T.card * (d + 1) := by
      simpa using (Nat.sub_le_sub_right hge0 1)
    omega

end OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2
