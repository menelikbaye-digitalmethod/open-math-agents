import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R3
import Mathlib

/-!
# Step: one `k`-AP-free set containing a translated extremal set in every window `(4·4^j, 5·4^j]`

For `k ≥ 3` there are a `k`-AP-free `A ⊆ ℕ` and finite `B j ⊆ A ∩ (4·4^j, 5·4^j]` with `|B j| = r k (4^j)`.

Proof (`win`). Let `B j` be an extremal `k`-AP-free subset of `{1, …, 4^j}` translated by `4·4^j`
(`ext_Ioc`; a translate of a `k`-AP-free set is `k`-AP-free) and `A = ⋃ B j`. If `x < y < z` are three
consecutive terms of a progression, each in some window, then they are in the same window (`three'`: the
windows are separated by a factor `4`, while `z = 2 y - x < 2 y` and `y > z / 2`). By induction all `k` terms of
a progression in `A` lie in the window of the first term, hence in one `B j` (`scale_unique`), which has no
`k`-term progression.
-/

namespace E142Glue

/- Copied from this lane's accepted file for the step
`Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R1.H2` (our own bridge lemma there). -/
/-- For `k ≥ 2`, a set of naturals is `k`-AP-free in the sense of the Erdős 142 file iff it
contains no `a, a + d, …, a + (k - 1) d` with `d > 0`. -/
lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have hAP : Set.IsAPOfLength
        (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
          Finset.card_range]
      · ext x
        simp [smul_eq_mul]
    have hsub : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hall i hi
    have h1 : (k : ℕ∞) ≤ 1 := h _ hsub hAP
    have h2 : k ≤ 1 := by exact_mod_cast h1
    omega
  · intro h t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        constructor
        · rintro ⟨n, -, rfl⟩
          simp
        · intro hx
          have hx' : x = a := hx
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [hx']⟩
      rw [ht1] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

/-- Scales grow by a factor 4. -/
lemma mono4 {u v : ℕ} (huv : u < v) : 4 * 4 ^ u ≤ 4 ^ v := by
  have h : 4 ^ (u + 1) ≤ 4 ^ v := Nat.pow_le_pow_right (by norm_num) huv
  rw [pow_succ] at h
  omega

/-- A number lies in at most one window `(4 · 4^j, 5 · 4^j]`. -/
lemma scale_unique {j j' x : ℕ} (h1 : 4 * 4 ^ j < x) (h2 : x ≤ 5 * 4 ^ j)
    (h3 : 4 * 4 ^ j' < x) (h4 : x ≤ 5 * 4 ^ j') : j = j' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := mono4 h
    omega
  · have := mono4 h
    omega

/-- Three consecutive terms of a progression, each in some window, lie in the same window. -/
lemma three {j j' j'' x y z : ℕ} (hxy : x < y) (hz : x + z = 2 * y)
    (hx1 : 4 * 4 ^ j < x) (hx2 : x ≤ 5 * 4 ^ j)
    (hy1 : 4 * 4 ^ j' < y) (hy2 : y ≤ 5 * 4 ^ j')
    (hz1 : 4 * 4 ^ j'' < z) (hz2 : z ≤ 5 * 4 ^ j'') : j' = j ∧ j'' = j := by
  have h1 : j ≤ j' := by
    by_contra h
    have := mono4 (not_le.1 h)
    omega
  have h2 : j' ≤ j'' := by
    by_contra h
    have := mono4 (not_le.1 h)
    omega
  have h3 : j' = j := by
    by_contra h
    have hlt : j < j' := by omega
    have e1 := mono4 hlt
    rcases Nat.eq_or_lt_of_le h2 with e | e
    · rw [← e] at hz1 hz2
      omega
    · have e2 := mono4 e
      omega
  refine ⟨h3, ?_⟩
  by_contra h
  have hlt : j' < j'' := by omega
  have := mono4 hlt
  omega

lemma three' {j x y z : ℕ} (hxy : x < y) (hz : x + z = 2 * y)
    (hx : 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j)
    (hy : ∃ j', 4 * 4 ^ j' < y ∧ y ≤ 5 * 4 ^ j')
    (hzw : ∃ j'', 4 * 4 ^ j'' < z ∧ z ≤ 5 * 4 ^ j'') :
    (4 * 4 ^ j < y ∧ y ≤ 5 * 4 ^ j) ∧ (4 * 4 ^ j < z ∧ z ≤ 5 * 4 ^ j) := by
  obtain ⟨j', hy1, hy2⟩ := hy
  obtain ⟨j'', hz1, hz2⟩ := hzw
  obtain ⟨e1, e2⟩ := three hxy hz hx.1 hx.2 hy1 hy2 hz1 hz2
  rw [e1] at hy1 hy2
  rw [e2] at hz1 hz2
  exact ⟨⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩

/-- Gluing: if `S n` lives in the windows of scales `j ∈ [b n, 2 b n)` and `n ≤ b n`, then along
`u 0 = 0`, `u (i + 1) = 2 b (u i) + 1` the scale ranges are disjoint, a progression of length `k ≥ 3` in the
union stays in one window, hence in one `S (u i)`. -/
theorem glue : ∀ k : ℕ, 3 ≤ k → ∀ (b : ℕ → ℕ) (S : ℕ → Finset ℕ), (∀ n, n ≤ b n) →
    (∀ n x, x ∈ S n → ∃ j ∈ Finset.Ico (b n) (2 * b n), 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j) →
    (∀ n, (S n : Set ℕ).IsAPOfLengthFree k) →
    ∃ A : Set ℕ, A.IsAPOfLengthFree k ∧ ∃ᶠ n in Filter.atTop, (S n : Set ℕ) ⊆ A := by
  intro k hk b S hb hS hfree
  obtain ⟨u, hu0, hus⟩ : ∃ u : ℕ → ℕ, u 0 = 0 ∧ ∀ i, u (i + 1) = 2 * b (u i) + 1 :=
    ⟨fun i => Nat.rec 0 (fun _ n => 2 * b n + 1) i, rfl, fun i => rfl⟩
  have hsep1 : ∀ i, 2 * b (u i) < b (u (i + 1)) := by
    intro i
    have h := hb (u (i + 1))
    have e := hus i
    omega
  have hsep : ∀ d i, 2 * b (u i) < b (u (i + d + 1)) := by
    intro d
    induction d with
    | zero =>
      intro i
      exact hsep1 i
    | succ d ih =>
      intro i
      have h1 := ih i
      have h2 := hsep1 (i + d + 1)
      have e : i + (d + 1) + 1 = (i + d + 1) + 1 := by ring
      rw [e]
      omega
  have hui : ∀ i, i ≤ u i := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h1 := hus i
      have h2 := hb (u i)
      omega
  refine ⟨{x | ∃ i, x ∈ S (u i)}, ?_, ?_⟩
  · rw [isAPOfLengthFree_iff (by omega)]
    intro a d hd hall
    have hterm : ∀ t, t < k → ∃ i j, a + t * d ∈ S (u i) ∧ b (u i) ≤ j ∧ j < 2 * b (u i) ∧
        4 * 4 ^ j < a + t * d ∧ a + t * d ≤ 5 * 4 ^ j := by
      intro t ht
      obtain ⟨i, hi⟩ := hall t ht
      obtain ⟨j, hj, h1, h2⟩ := hS (u i) _ hi
      rw [Finset.mem_Ico] at hj
      exact ⟨i, j, hi, hj.1, hj.2, h1, h2⟩
    have hW : ∀ t, t < k → ∃ j, 4 * 4 ^ j < a + t * d ∧ a + t * d ≤ 5 * 4 ^ j := by
      intro t ht
      obtain ⟨i, j, -, -, -, h1, h2⟩ := hterm t ht
      exact ⟨j, h1, h2⟩
    obtain ⟨i0, j0, hi0, hj1, hj2, hw1, hw2⟩ := hterm 0 (by omega)
    have hall0 : ∀ t, t < k → 4 * 4 ^ j0 < a + t * d ∧ a + t * d ≤ 5 * 4 ^ j0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        rcases Nat.lt_or_ge t 2 with h2 | h2
        · have h01 := three' (x := a + 0 * d) (y := a + 1 * d) (z := a + 2 * d) (by omega)
            (by ring) ⟨hw1, hw2⟩ (hW 1 (by omega)) (hW 2 (by omega))
          interval_cases t
          · exact ⟨hw1, hw2⟩
          · exact h01.1
        · obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
          have hprev := ih m (by omega) (by omega)
          have e1 : (m + 1) * d = m * d + d := by ring
          have h := three' (x := a + m * d) (y := a + (m + 1) * d) (z := a + (m + 2) * d)
            (by omega) (by ring) hprev (hW (m + 1) (by omega)) (hW (m + 2) ht)
          exact h.2
    have hin : ∀ t, t < k → a + t * d ∈ S (u i0) := by
      intro t ht
      obtain ⟨i, j, hi, hb1, hb2, h1, h2⟩ := hterm t ht
      obtain ⟨g1, g2⟩ := hall0 t ht
      have hj : j = j0 := scale_unique h1 h2 g1 g2
      rw [hj] at hb1 hb2
      rcases Nat.lt_trichotomy i i0 with h | h | h
      · have h3 := hsep (i0 - i - 1) i
        rw [show i + (i0 - i - 1) + 1 = i0 by omega] at h3
        omega
      · rw [← h]
        exact hi
      · have h3 := hsep (i - i0 - 1) i0
        rw [show i0 + (i - i0 - 1) + 1 = i by omega] at h3
        omega
    exact (isAPOfLengthFree_iff (by omega) _).1 (hfree (u i0)) a d hd
      (fun t ht => Finset.mem_coe.2 (hin t ht))
  · rw [Filter.frequently_atTop]
    intro n
    exact ⟨u n, hui n, fun x hx => ⟨n, Finset.mem_coe.1 hx⟩⟩

end E142Glue

namespace E142Trans

/-- For `k ≥ 2`, a set of naturals is `k`-AP-free in the sense of the Erdős 142 file iff it
contains no `a, a + d, …, a + (k - 1) d` with `d > 0`. -/
lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have hAP : Set.IsAPOfLength
        (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
          Finset.card_range]
      · ext x
        simp [smul_eq_mul]
    have hsub : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hall i hi
    have h1 : (k : ℕ∞) ≤ 1 := h _ hsub hAP
    have h2 : k ≤ 1 := by exact_mod_cast h1
    omega
  · intro h t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        constructor
        · rintro ⟨n, -, rfl⟩
          simp
        · intro hx
          have hx' : x = a := hx
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [hx']⟩
      rw [ht1] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

/-- The set of cardinalities whose supremum defines `Erdos142.r k N`. -/
lemma mem_cards {k N x : ℕ} :
    x ∈ {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} ↔
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = x := by
  constructor
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, h3⟩
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, h3⟩

lemma cards_bddAbove (k N : ℕ) : BddAbove
    {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
  refine ⟨N, ?_⟩
  intro x hx
  obtain ⟨S, hS, -, rfl⟩ := mem_cards.1 hx
  simpa using Finset.card_le_card hS

lemma empty_free (k : ℕ) : (∅ : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hAP
  have h := hAP.card
  rw [Set.subset_empty_iff.mp ht] at h
  simp at h
  simp [← h]

lemma cards_nonempty (k N : ℕ) :
    {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}.Nonempty :=
  ⟨0, mem_cards.2 ⟨∅, by simp, by simpa using empty_free k, by simp⟩⟩

/-- Any admissible set is a lower bound witness for `r k N`. -/
lemma card_le_r {k N : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Erdos142.r k N :=
  le_csSup (cards_bddAbove k N) (mem_cards.2 ⟨S, hS, hf, rfl⟩)

/-- The supremum defining `r k N` is attained. -/
lemma exists_card_eq_r (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = Erdos142.r k N :=
  mem_cards.1 (Nat.sSup_mem (cards_nonempty k N) (cards_bddAbove k N))

/-- Trivial upper bound: `r k N ≤ N`. -/
lemma r_le (k N : ℕ) : Erdos142.r k N ≤ N := by
  obtain ⟨S, hS, -, hc⟩ := exists_card_eq_r k N
  rw [← hc]
  simpa using Finset.card_le_card hS


lemma free_of_lt_two {k : ℕ} (hk : k < 2) (S : Set ℕ) : S.IsAPOfLengthFree k := by
  interval_cases k
  · simpa using Set.isAPOfLengthFree_zero S
  · simpa using Set.isAPOfLengthFree_one S

lemma card_le_max {k : ℕ} {S C : Finset ℕ} (hC : C ⊆ S) (hfree : (C : Set ℕ).IsAPOfLengthFree k) :
    C.card ≤ Finset.maxAPFreeCard k S := by
  classical
  unfold Finset.maxAPFreeCard
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hC, hfree⟩)

theorem main : ∀ k N : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    Erdos142.r k N * S.card ≤ 2 * N * Finset.maxAPFreeCard k S := by
  intro k N S hS
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have h1 : S.card ≤ Finset.maxAPFreeCard k S :=
      card_le_max (Finset.Subset.refl S) (free_of_lt_two hk _)
    have h2 := r_le k N
    calc Erdos142.r k N * S.card ≤ N * Finset.maxAPFreeCard k S := Nat.mul_le_mul h2 h1
      _ ≤ 2 * N * Finset.maxAPFreeCard k S := by
          have := Nat.zero_le (N * Finset.maxAPFreeCard k S)
          nlinarith
  · obtain ⟨B, hB, hBfree, hBcard⟩ := exists_card_eq_r k N
    rw [isAPOfLengthFree_iff hk] at hBfree
    have hfib : ∀ t ∈ Finset.range (2 * N),
        ((S ×ˢ B).filter (fun x => x.1 + N - x.2 = t)).card ≤ Finset.maxAPFreeCard k S := by
      intro t _
      have hCfree : ((S.filter (fun s => ∃ b ∈ B, s + N = b + t) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
        rw [isAPOfLengthFree_iff hk]
        intro a d hd hall
        have h0 := hall 0 (by omega)
        simp only [zero_mul, add_zero, Finset.coe_filter, Set.mem_ofPred_eq] at h0
        obtain ⟨-, b0, hb0, e0⟩ := h0
        apply hBfree b0 d hd
        intro i hi
        have hi' := hall i hi
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi'
        obtain ⟨-, bi, hbi, ei⟩ := hi'
        have e : b0 + i * d = bi := by omega
        rw [e]
        exact Finset.mem_coe.2 hbi
      refine le_trans ?_ (card_le_max (Finset.filter_subset _ S) hCfree)
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro x hx
        obtain ⟨hmem, hxt⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
        obtain ⟨hxS, hxB⟩ := Finset.mem_product.1 hmem
        have hb := Finset.mem_Icc.1 (hB hxB)
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hxS, x.2, hxB, ?_⟩)
        omega
      · intro x hx y hy hxy
        obtain ⟨hmx, hx2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
        obtain ⟨hmy, hy2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
        have hbx := Finset.mem_Icc.1 (hB (Finset.mem_product.1 hmx).2)
        have hby := Finset.mem_Icc.1 (hB (Finset.mem_product.1 hmy).2)
        have h1 : x.1 = y.1 := hxy
        refine Prod.ext h1 ?_
        omega
    have hmaps : ∀ x ∈ S ×ˢ B, x.1 + N - x.2 ∈ Finset.range (2 * N) := by
      intro x hx
      obtain ⟨hxS, hxB⟩ := Finset.mem_product.1 hx
      have hs := Finset.mem_Icc.1 (hS hxS)
      have hb := Finset.mem_Icc.1 (hB hxB)
      rw [Finset.mem_range]
      omega
    have hcount := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_product] at hcount
    calc Erdos142.r k N * S.card = S.card * B.card := by rw [hBcard, Nat.mul_comm]
      _ = ∑ t ∈ Finset.range (2 * N), ((S ×ˢ B).filter (fun x => x.1 + N - x.2 = t)).card := hcount
      _ ≤ ∑ _t ∈ Finset.range (2 * N), Finset.maxAPFreeCard k S := Finset.sum_le_sum hfib
      _ = 2 * N * Finset.maxAPFreeCard k S := by simp

/-- For `x ∈ [1, N]` the translates `τ < 2 N` with `x + N = s + τ` for some `s ∈ S` correspond to `S`. -/
lemma fiber_card (N x : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (hx : x ∈ Finset.Icc 1 N) :
    ((Finset.range (2 * N)).filter (fun τ => ∃ s ∈ S, x + N = s + τ)).card = S.card := by
  have hx' := Finset.mem_Icc.1 hx
  have e : (Finset.range (2 * N)).filter (fun τ => ∃ s ∈ S, x + N = s + τ)
      = S.image (fun s => x + N - s) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨-, s, hs, h⟩
      exact ⟨s, hs, by omega⟩
    · rintro ⟨s, hs, rfl⟩
      have := Finset.mem_Icc.1 (hS hs)
      exact ⟨by omega, s, hs, by omega⟩
  rw [e]
  refine Finset.card_image_of_injOn (fun s hs s' hs' h => ?_)
  have h1 := Finset.mem_Icc.1 (hS (Finset.mem_coe.1 hs))
  have h2 := Finset.mem_Icc.1 (hS (Finset.mem_coe.1 hs'))
  have h' : x + N - s = x + N - s' := h
  omega

/-- Double counting over the `2 N` translates: the weights of the sets
`W_τ = {x ∈ W : x + N = s + τ for some s ∈ S}` add up to `|S|` times the weight of `W`. -/
lemma wa_sum (N : ℕ) (S W : Finset ℕ) (w : ℕ → ℝ) (hS : S ⊆ Finset.Icc 1 N)
    (hW : W ⊆ Finset.Icc 1 N) :
    ∑ τ ∈ Finset.range (2 * N), ∑ x ∈ W.filter (fun x => ∃ s ∈ S, x + N = s + τ), w x
      = (S.card : ℝ) * ∑ x ∈ W, w x := by
  calc ∑ τ ∈ Finset.range (2 * N), ∑ x ∈ W.filter (fun x => ∃ s ∈ S, x + N = s + τ), w x
      = ∑ τ ∈ Finset.range (2 * N), ∑ x ∈ W,
          (if ∃ s ∈ S, x + N = s + τ then w x else 0) :=
        Finset.sum_congr rfl (fun τ _ => Finset.sum_filter _ _)
    _ = ∑ x ∈ W, ∑ τ ∈ Finset.range (2 * N),
          (if ∃ s ∈ S, x + N = s + τ then w x else 0) := Finset.sum_comm
    _ = ∑ x ∈ W, (S.card : ℝ) * w x := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, fiber_card N x S hS (hW hx), nsmul_eq_mul]
    _ = (S.card : ℝ) * ∑ x ∈ W, w x := by rw [Finset.mul_sum]

/-- Some translate carries at least the average weight. -/
lemma wa (N : ℕ) (S W : Finset ℕ) (w : ℕ → ℝ) (hN : 0 < N) (hS : S ⊆ Finset.Icc 1 N)
    (hW : W ⊆ Finset.Icc 1 N) :
    ∃ τ : ℕ, (S.card : ℝ) * ∑ x ∈ W, w x ≤
      2 * (N : ℝ) * ∑ x ∈ W.filter (fun x => ∃ s ∈ S, x + N = s + τ), w x := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNr.ne'
  obtain ⟨τ, -, hle⟩ : ∃ τ ∈ Finset.range (2 * N),
      (S.card : ℝ) * (∑ x ∈ W, w x) / (2 * N) ≤
        ∑ x ∈ W.filter (fun x => ∃ s ∈ S, x + N = s + τ), w x := by
    refine Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (by omega)) ?_
    rw [wa_sum N S W w hS hW, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    apply le_of_eq
    field_simp
  rw [div_le_iff₀ (by positivity)] at hle
  exact ⟨τ, le_of_le_of_eq hle (by ring)⟩

/-- Weighted form: a progression-free `A ⊆ T` carries the share `r_k(N) / (2 N)` of the weight of `T`. -/
theorem wfree : ∀ k N : ℕ, 3 ≤ k → 0 < N → ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 N →
    ∀ w : ℕ → ℝ, (∀ x ∈ T, 0 ≤ w x) →
      ∃ A : Finset ℕ, A ⊆ T ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
        (Erdos142.r k N : ℝ) / N * (∑ x ∈ T, w x) ≤ 2 * ∑ a ∈ A, w a := by
  intro k N hk hN T hT w _
  have hk2 : 2 ≤ k := by omega
  obtain ⟨B, hB, hBfree, hBcard⟩ := exists_card_eq_r k N
  rw [isAPOfLengthFree_iff hk2] at hBfree
  obtain ⟨τ, hτ⟩ := wa N B T w hN hB hT
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨T.filter (fun x => ∃ s ∈ B, x + N = s + τ), Finset.filter_subset _ _, ?_, ?_⟩
  · rw [isAPOfLengthFree_iff hk2]
    intro a d hd hall
    have h0 := hall 0 (by omega)
    simp only [zero_mul, add_zero, Finset.coe_filter, Set.mem_ofPred_eq] at h0
    obtain ⟨-, b0, hb0, e0⟩ := h0
    apply hBfree b0 d hd
    intro i hi
    have hi' := hall i hi
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi'
    obtain ⟨-, bi, hbi, ei⟩ := hi'
    have e : b0 + i * d = bi := by omega
    rw [e]
    exact Finset.mem_coe.2 hbi
  · rw [hBcard] at hτ
    rw [div_mul_eq_mul_div, div_le_iff₀ hNr]
    linarith

end E142Trans


namespace E142Trans

/-- A set each of whose points is a fixed translate of a point of a `k`-AP-free set is `k`-AP-free. -/
lemma free_of_shift' {k : ℕ} (hk : 2 ≤ k) {S : Finset ℕ} {T : Set ℕ} {u v : ℕ}
    (hS : (S : Set ℕ).IsAPOfLengthFree k) (hT : ∀ x ∈ T, ∃ s ∈ S, x + u = s + v) :
    T.IsAPOfLengthFree k := by
  rw [isAPOfLengthFree_iff hk] at hS ⊢
  intro a d hd hall
  obtain ⟨s0, hs0, e0⟩ := hT (a + 0 * d) (hall 0 (by omega))
  apply hS s0 d hd
  intro i hi
  obtain ⟨si, hsi, ei⟩ := hT (a + i * d) (hall i hi)
  have e : s0 + i * d = si := by omega
  rw [e]
  exact Finset.mem_coe.2 hsi

/-- `r k N ≥ 1` for `k ≥ 2`, `N ≥ 1`: a singleton has no progression. -/
lemma one_le_r (k N : ℕ) (hk : 2 ≤ k) (hN : 1 ≤ N) : 1 ≤ Erdos142.r k N := by
  have h := card_le_r (k := k) (N := N) {1}
    (by
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_Icc.2 ⟨le_refl 1, hN⟩)
    (by
      rw [isAPOfLengthFree_iff hk]
      intro a d hd hall
      have h0 := hall 0 (by omega)
      have h1 := hall 1 (by omega)
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at h0 h1
      omega)
  simpa using h

/-- Halving: `r k (2 M) ≤ 2 r k M` (lower half, and upper half moved down by `M`). -/
lemma r_double (k M : ℕ) (hk : 2 ≤ k) : Erdos142.r k (2 * M) ≤ 2 * Erdos142.r k M := by
  obtain ⟨S, hS, hSf, hc⟩ := exists_card_eq_r k (2 * M)
  have h1 : (S.filter (fun x => x ≤ M)).card ≤ Erdos142.r k M := by
    apply card_le_r
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.1 hx
      have := Finset.mem_Icc.1 (hS hxS)
      exact Finset.mem_Icc.2 ⟨this.1, hxM⟩
    · exact free_of_shift' hk hSf (u := 0) (v := 0)
        (fun x hx => ⟨x, (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1, rfl⟩)
  have h2 : ((S.filter (fun x => M < x)).image (fun x => x - M)).card ≤ Erdos142.r k M := by
    apply card_le_r
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.1 hx
      have := Finset.mem_Icc.1 (hS hxS)
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · refine free_of_shift' hk hSf (u := M) (v := 0) (fun y hy => ?_)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.1 hx
      exact ⟨x, hxS, by omega⟩
  have h3 : ((S.filter (fun x => M < x)).image (fun x => x - M)).card =
      (S.filter (fun x => M < x)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    have hy' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    simp only at hxy
    omega
  have h4 : (S.filter (fun x => x ≤ M)).card + (S.filter (fun x => M < x)).card = S.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ M)
    simpa [not_le] using h
  omega

theorem r_two : ∀ k : ℕ, 3 ≤ k → ∀ M : ℕ, Erdos142.r k (2 * M) ≤ 2 * Erdos142.r k M :=
  fun k hk M => r_double k M (by omega)

theorem r_four : ∀ k N : ℕ, 3 ≤ k → Erdos142.r k (4 * N) ≤ 4 * Erdos142.r k N := by
  intro k N hk
  have h1 := r_double k (2 * N) (by omega)
  have h2 := r_double k N (by omega)
  have e : 4 * N = 2 * (2 * N) := by ring
  rw [e]
  omega

lemma max_le_r (k b : ℕ) : Finset.maxAPFreeCard k (Finset.Icc 1 b) ≤ Erdos142.r k b := by
  classical
  unfold Finset.maxAPFreeCard
  apply Finset.sup_le
  intro C hC
  obtain ⟨hsub, hfree⟩ := Finset.mem_filter.1 hC
  exact card_le_r C (Finset.mem_powerset.1 hsub) hfree

/-- Scaling: `r k N · b ≤ 2 N · r k b` for `b ≤ N` (from `main` with `S = {1, …, b}`). -/
theorem r_scale : ∀ k b N : ℕ, 3 ≤ k → 0 < b → b ≤ N →
    Erdos142.r k N * b ≤ 2 * N * Erdos142.r k b := by
  intro k b N _ _ hbN
  have h := main k N (Finset.Icc 1 b) (Finset.Icc_subset_Icc_right hbN)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact h.trans (Nat.mul_le_mul_left _ (max_le_r k b))

theorem r_ratio : ∀ k M N : ℕ, 3 ≤ k → 0 < M → M ≤ N →
    (Erdos142.r k N : ℝ) / (2 * N) ≤ (Erdos142.r k M : ℝ) / M := by
  intro k M N hk hM hMN
  have h := r_scale k M N hk hM hMN
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hNr : (0 : ℝ) < 2 * (N : ℝ) := by
    have h0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    linarith
  rw [div_le_div_iff₀ hNr hMr]
  have h' : (Erdos142.r k N : ℝ) * M ≤ 2 * N * Erdos142.r k M := by exact_mod_cast h
  linarith

/-- A maximal `k`-AP-free set translated into `(t, t + N]`. -/
theorem ext_Ioc : ∀ k N t : ℕ, 3 ≤ k → ∃ A : Finset ℕ, A ⊆ Finset.Ioc t (t + N) ∧
    (A : Set ℕ).IsAPOfLengthFree k ∧ A.card = Erdos142.r k N := by
  intro k N t hk
  obtain ⟨S, hS, hSf, hc⟩ := exists_card_eq_r k N
  refine ⟨S.image (fun x => x + t), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have := Finset.mem_Icc.1 (hS hx)
    exact Finset.mem_Ioc.2 ⟨by omega, by omega⟩
  · refine free_of_shift' (by omega) hSf (u := 0) (v := t) (fun y hy => ?_)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact ⟨x, hx, by omega⟩
  · rw [Finset.card_image_of_injective _ (add_left_injective t), hc]

/-- Dyadic weight: a maximal set translated into `(2^t, 2^(t+1)]` has every `⌊log₂ n⌋ ≥ t` and `n ≤ 2 · 2^t`. -/
theorem logsum : ∀ k t : ℕ, 4 ≤ k → ∃ S : Finset ℕ, (S : Set ℕ).IsAPOfLengthFree k ∧
    (t : ℝ) ^ 3 * (Erdos142.r k (2 ^ t) : ℝ) ≤
      (2 * (2 : ℝ) ^ t) * ∑ n ∈ S, ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ) := by
  intro k t hk
  obtain ⟨S, hS, hSf, hc⟩ := ext_Ioc k (2 ^ t) (2 ^ t) (by omega)
  refine ⟨S, hSf, ?_⟩
  have hpos : (0 : ℝ) < 2 * (2 : ℝ) ^ t := by positivity
  have hterm : ∀ n ∈ S, (t : ℝ) ^ 3 / (2 * (2 : ℝ) ^ t) ≤
      ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ) := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 (hS hn)
    have hlog : t ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) h1.le
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn2 : (n : ℝ) ≤ 2 * (2 : ℝ) ^ t := by
      have h : n ≤ 2 * 2 ^ t := by omega
      exact_mod_cast h
    have hl : (t : ℝ) ^ 3 ≤ ((Nat.log 2 n : ℕ) : ℝ) ^ 3 := by
      have h : (t : ℝ) ≤ (Nat.log 2 n : ℕ) := by exact_mod_cast hlog
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h 3
    exact div_le_div₀ (by positivity) hl hnpos hn2
  have hsum : (S.card : ℝ) * ((t : ℝ) ^ 3 / (2 * (2 : ℝ) ^ t)) ≤
      ∑ n ∈ S, ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ) := by
    have h := Finset.sum_le_sum hterm
    rwa [Finset.sum_const, nsmul_eq_mul] at h
  rw [hc] at hsum
  have h := mul_le_mul_of_nonneg_left hsum hpos.le
  have e : 2 * (2 : ℝ) ^ t * ((Erdos142.r k (2 ^ t) : ℝ) * ((t : ℝ) ^ 3 / (2 * (2 : ℝ) ^ t))) =
      (t : ℝ) ^ 3 * (Erdos142.r k (2 ^ t) : ℝ) := by
    field_simp
  linarith

/-- `wfree` for `k ≥ 2` (its proof uses nothing more). -/
theorem wfree2 : ∀ k N : ℕ, 2 ≤ k → 0 < N → ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 N →
    ∀ w : ℕ → ℝ,
      ∃ A : Finset ℕ, A ⊆ T ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
        (Erdos142.r k N : ℝ) / N * (∑ x ∈ T, w x) ≤ 2 * ∑ a ∈ A, w a := by
  intro k N hk2 hN T hT w
  obtain ⟨B, hB, hBfree, hBcard⟩ := exists_card_eq_r k N
  obtain ⟨τ, hτ⟩ := wa N B T w hN hB hT
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨T.filter (fun x => ∃ s ∈ B, x + N = s + τ), Finset.filter_subset _ _, ?_, ?_⟩
  · refine free_of_shift' hk2 hBfree (u := N) (v := τ) (fun x hx => ?_)
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  · rw [hBcard] at hτ
    rw [div_mul_eq_mul_div, div_le_iff₀ hNr]
    linarith

/-- The same on `{0, …, N - 1}` with all of it as the ground set. -/
theorem wrange : ∀ k N : ℕ, 2 ≤ k → 0 < N → ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) →
    ∃ A ⊆ Finset.range N, (A : Set ℕ).IsAPOfLengthFree k ∧
      (Erdos142.r k N : ℝ) * (∑ n ∈ Finset.range N, w n) ≤ (2 * (N : ℝ)) * ∑ n ∈ A, w n := by
  intro k N hk hN w _
  obtain ⟨A', hA', hfree, hineq⟩ :=
    wfree2 k N hk hN (Finset.Icc 1 N) (Finset.Subset.refl _) (fun x => w (x - 1))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum1 : ∑ x ∈ Finset.Icc 1 N, w (x - 1) = ∑ n ∈ Finset.range N, w n := by
    refine Finset.sum_nbij' (fun x => x - 1) (fun n => n + 1) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have := Finset.mem_Icc.1 hx
      exact Finset.mem_range.2 (by omega)
    · intro n hn
      have := Finset.mem_range.1 hn
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · intro x hx
      have := Finset.mem_Icc.1 hx
      show x - 1 + 1 = x
      omega
    · intro n _
      show n + 1 - 1 = n
      omega
    · intro x _
      rfl
  have hinj : Set.InjOn (fun x : ℕ => x - 1) (A' : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := Finset.mem_Icc.1 (hA' (Finset.mem_coe.1 hx))
    have h2 := Finset.mem_Icc.1 (hA' (Finset.mem_coe.1 hy))
    simp only at hxy
    omega
  refine ⟨A'.image (fun x => x - 1), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have := Finset.mem_Icc.1 (hA' hx)
    exact Finset.mem_range.2 (by omega)
  · refine free_of_shift' hk hfree (u := 1) (v := 0) (fun y hy => ?_)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    have := Finset.mem_Icc.1 (hA' hx)
    exact ⟨x, hx, by omega⟩
  · rw [Finset.sum_image hinj]
    beta_reduce at hineq
    rw [hsum1, div_mul_eq_mul_div, div_le_iff₀ hNr] at hineq
    linarith

/-- Telescoped weights `F (n + 1) - F n` of a monotone `F` with `F 0 = 0`. -/
theorem wtele : ∀ k N : ℕ, 3 ≤ k → 0 < N → ∀ F : ℕ → ℝ, Monotone F → F 0 = 0 →
    ∃ B : Finset ℕ, B ⊆ Finset.range N ∧ (B : Set ℕ).IsAPOfLengthFree k ∧
      (Erdos142.r k N : ℝ) * F N ≤ 2 * (N : ℝ) * ∑ n ∈ B, (F (n + 1) - F n) := by
  intro k N hk hN F hF hF0
  obtain ⟨B, hB, hfree, h⟩ := wrange k N (by omega) hN (fun n => F (n + 1) - F n)
    (fun n => sub_nonneg.2 (hF (Nat.le_succ n)))
  refine ⟨B, hB, hfree, ?_⟩
  rw [Finset.sum_range_sub, hF0, sub_zero] at h
  exact h

end E142Trans

namespace E142Win

/-- Extremal `k`-AP-free sets translated into the windows `(4·4^j, 5·4^j]` and glued: a progression with three
terms in the union stays in one window (`E142Glue.three'`), so the union is `k`-AP-free. -/
theorem win : ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ A : Set ℕ, A.IsAPOfLengthFree k ∧
    ∃ B : ℕ → Finset ℕ, ∀ j, (B j : Set ℕ) ⊆ A ∧ B j ⊆ Finset.Ioc (4 * 4 ^ j) (5 * 4 ^ j) ∧
      (B j).card = Erdos142.r k (4 ^ j) := by
  intro k hk _
  have hex : ∀ j : ℕ, ∃ S : Finset ℕ, S ⊆ Finset.Ioc (4 * 4 ^ j) (4 * 4 ^ j + 4 ^ j) ∧
      (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = Erdos142.r k (4 ^ j) :=
    fun j => E142Trans.ext_Ioc k (4 ^ j) (4 * 4 ^ j) hk
  choose B hBsub hBfree hBcard using hex
  have hwin : ∀ j x, x ∈ B j → 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j := by
    intro j x hx
    have := Finset.mem_Ioc.1 (hBsub j hx)
    constructor <;> omega
  refine ⟨{x | ∃ j, x ∈ B j}, ?_, B,
    fun j => ⟨fun x hx => ⟨j, Finset.mem_coe.1 hx⟩, ?_, hBcard j⟩⟩
  · rw [E142Glue.isAPOfLengthFree_iff (by omega)]
    intro a d hd hall
    have hterm : ∀ t, t < k → ∃ j, a + t * d ∈ B j ∧
        4 * 4 ^ j < a + t * d ∧ a + t * d ≤ 5 * 4 ^ j := by
      intro t ht
      obtain ⟨j, hj⟩ := hall t ht
      exact ⟨j, hj, hwin j _ hj⟩
    have hW : ∀ t, t < k → ∃ j, 4 * 4 ^ j < a + t * d ∧ a + t * d ≤ 5 * 4 ^ j := by
      intro t ht
      obtain ⟨j, -, h⟩ := hterm t ht
      exact ⟨j, h⟩
    obtain ⟨j0, hj0, hw1, hw2⟩ := hterm 0 (by omega)
    have hall0 : ∀ t, t < k → 4 * 4 ^ j0 < a + t * d ∧ a + t * d ≤ 5 * 4 ^ j0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        rcases Nat.lt_or_ge t 2 with h2 | h2
        · have h01 := E142Glue.three' (x := a + 0 * d) (y := a + 1 * d) (z := a + 2 * d)
            (by omega) (by ring) ⟨hw1, hw2⟩ (hW 1 (by omega)) (hW 2 (by omega))
          interval_cases t
          · exact ⟨hw1, hw2⟩
          · exact h01.1
        · obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
          have hprev := ih m (by omega) (by omega)
          have e1 : (m + 1) * d = m * d + d := by ring
          have h := E142Glue.three' (x := a + m * d) (y := a + (m + 1) * d)
            (z := a + (m + 2) * d) (by omega) (by ring) hprev (hW (m + 1) (by omega))
            (hW (m + 2) ht)
          exact h.2
    have hin : ∀ t, t < k → a + t * d ∈ B j0 := by
      intro t ht
      obtain ⟨j, hj, h1, h2⟩ := hterm t ht
      obtain ⟨g1, g2⟩ := hall0 t ht
      have e : j = j0 := E142Glue.scale_unique h1 h2 g1 g2
      rw [← e]
      exact hj
    exact (E142Glue.isAPOfLengthFree_iff (by omega) _).1 (hBfree j0) a d hd
      (fun t ht => Finset.mem_coe.2 (hin t ht))
  · intro x hx
    exact Finset.mem_Ioc.2 (hwin j x hx)

end E142Win

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3.H2 :=
  E142Win.win
