import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3
import Mathlib

/-!
# Step: a lower bound for `∑_{n ≤ N} (log n)^s / n`, or the averaging inequality with that weight

* `harm_lower`, `harm_sqrt`: `∑_{m < n ≤ N} 1/n ≥ log (N + 1) - log (m + 1)` (induction, `log x ≤ x - 1`), hence
  `∑_{√N < n ≤ N} 1/n ≥ (2/5) log N` for `N ≥ 1024`.
* `logsum_core`, `logsum_full`: each `n > √N` has `log n ≥ (log N) / 2`, so
  `∑_{n ≤ N} (log n)^s / n ≥ ((log N) / 2)^s · (2/5) log N = c (log N)^(1+s)` with `c = (2/5) / 2^s`.
* `ls_a`: that bound for large `N`. `ls_b`: `D (log N)^(1 + s/2)` is below it once `(log N)^(s/2) ≥ D / c`.
* `harm_b`: for `k ≥ 2` and `T = {1, …, N}`, some translate of an extremal `k`-AP-free set meets `T` in a set `A`
  with `(r k N / N) ∑_T w ≤ 2 ∑_A w` for the weight `w n = (log n)^s / n` (`wfree2`: the `2 N` translates cover
  each point exactly `r k N` times), and `ls_a` bounds `∑_T w` from below; `D = 5 · 2^s`.
-/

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
theorem wrange0 : ∀ k N : ℕ, 2 ≤ k → 0 < N → ∀ w : ℕ → ℝ,
    ∃ A ⊆ Finset.range N, (A : Set ℕ).IsAPOfLengthFree k ∧
      (Erdos142.r k N : ℝ) * (∑ n ∈ Finset.range N, w n) ≤ (2 * (N : ℝ)) * ∑ n ∈ A, w n := by
  intro k N hk hN w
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

theorem wrange : ∀ k N : ℕ, 2 ≤ k → 0 < N → ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) →
    ∃ A ⊆ Finset.range N, (A : Set ℕ).IsAPOfLengthFree k ∧
      (Erdos142.r k N : ℝ) * (∑ n ∈ Finset.range N, w n) ≤ (2 * (N : ℝ)) * ∑ n ∈ A, w n :=
  fun k N hk hN w _ => wrange0 k N hk hN w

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

namespace E142Misc

lemma log_tendsto : Filter.Tendsto (fun p : ℕ => Real.log (p : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `C p / (log p)^(n+1) ≤ p / (log p)^n` once `log p ≥ max C 1`. -/
lemma lp_core (C : ℝ) (n : ℕ) : ∀ᶠ p : ℕ in Filter.atTop,
    C * (p : ℝ) / Real.log (p : ℝ) ^ (n + 1) ≤ (p : ℝ) / Real.log (p : ℝ) ^ n := by
  filter_upwards [log_tendsto.eventually_ge_atTop C, log_tendsto.eventually_ge_atTop 1]
    with p hC h1
  have hl0 : 0 < Real.log (p : ℝ) := by linarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have ha : 0 < Real.log (p : ℝ) ^ n := pow_pos hl0 n
  rw [pow_succ, div_le_div_iff₀ (mul_pos ha hl0) ha]
  have h := mul_le_mul_of_nonneg_left hC (mul_nonneg hp0 ha.le)
  nlinarith [h]

theorem lp_b : ∀ C : ℝ, ∀ᶠ p : ℕ in Filter.atTop,
    C * (p : ℝ) / Real.log (p : ℝ) ^ 6 ≤ (p : ℝ) / Real.log (p : ℝ) ^ 5 :=
  fun C => lp_core C 5

theorem lp_c : ∀ C : ℝ, ∀ᶠ p : ℕ in Filter.atTop,
    C * (p : ℝ) / Real.log (p : ℝ) ^ 7 ≤ (p : ℝ) / Real.log (p : ℝ) ^ 6 :=
  fun C => lp_core C 6

theorem lp_a : ∀ C : ℝ, ∀ᶠ N : ℕ in Filter.atTop,
    32 * (C * (N : ℝ) / Real.log (N : ℝ) ^ 5) * Real.log (N : ℝ) ^ 4 ≤ (N : ℝ) := by
  intro C
  filter_upwards [log_tendsto.eventually_ge_atTop (32 * C), log_tendsto.eventually_ge_atTop 1]
    with N hC h1
  have hl0 : 0 < Real.log (N : ℝ) := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have e : C * (N : ℝ) / Real.log (N : ℝ) ^ 5 * Real.log (N : ℝ) ^ 4 =
      C * (N : ℝ) / Real.log (N : ℝ) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero 5 hl0.ne') hl0.ne']
    ring
  rw [mul_assoc, e, ← mul_div_assoc, div_le_iff₀ hl0]
  have h := mul_le_mul_of_nonneg_left hC hN0
  linarith

/-- The weighted averaging inequality on `{0, …, N - 1}` for every `k` and every real weight. -/
theorem wt_a : ∀ k N : ℕ, 0 < N → ∀ w : ℕ → ℝ, ∃ B : Finset ℕ, B ⊆ Finset.range N ∧
    (B : Set ℕ).IsAPOfLengthFree k ∧
    (Erdos142.r k N : ℝ) * (∑ n ∈ Finset.range N, w n) ≤ (2 * (N : ℝ)) * (∑ n ∈ B, w n) := by
  intro k N hN w
  rcases Nat.lt_or_ge k 2 with hk | hk
  · rcases le_or_gt 0 (∑ n ∈ Finset.range N, w n) with hs | hs
    · refine ⟨Finset.range N, Finset.Subset.refl _, E142Trans.free_of_lt_two hk _, ?_⟩
      have hr : (Erdos142.r k N : ℝ) ≤ N := by exact_mod_cast E142Trans.r_le k N
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith [mul_le_mul_of_nonneg_right hr hs, mul_nonneg hN0 hs]
    · refine ⟨∅, Finset.empty_subset _, E142Trans.free_of_lt_two hk _, ?_⟩
      have hr : (0 : ℝ) ≤ Erdos142.r k N := Nat.cast_nonneg _
      rw [Finset.sum_empty, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hr hs.le
  · obtain ⟨A, hA, hfree, h⟩ := E142Trans.wrange0 k N hk hN w
    exact ⟨A, hA, hfree, h⟩

theorem wt_b : ∀ k N : ℕ, 11 ≤ k → 0 < N → ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) → ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
    (Erdos142.r k N : ℝ) * (∑ n ∈ Finset.Icc 1 N, w n) ≤ (2 * N : ℝ) * ∑ n ∈ A, w n := by
  intro k N hk hN w _
  obtain ⟨A, hA, hfree, h⟩ :=
    E142Trans.wfree2 k N (by omega) hN (Finset.Icc 1 N) (Finset.Subset.refl _) w
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨A, hA, hfree, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hNr] at h
  linarith

theorem wt_c : ∀ (k N : ℕ) (w : ℕ → ℝ) (C : ℝ), 0 < N → 0 ≤ C →
    (∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (A : Set ℕ).IsAPOfLengthFree k → ∑ n ∈ A, w n ≤ C) →
    (Erdos142.r k N : ℝ) * (∑ n ∈ Finset.Icc 1 N, w n) ≤ (2 * C) * N := by
  intro k N w C hN hC hbound
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have h1 := hbound (Finset.Icc 1 N) (Finset.Subset.refl _) (E142Trans.free_of_lt_two hk _)
    have hr : (Erdos142.r k N : ℝ) ≤ N := by exact_mod_cast E142Trans.r_le k N
    have hr0 : (0 : ℝ) ≤ Erdos142.r k N := Nat.cast_nonneg _
    rcases le_or_gt 0 (∑ n ∈ Finset.Icc 1 N, w n) with hs | hs
    · nlinarith [mul_le_mul_of_nonneg_right hr hs, mul_le_mul_of_nonneg_left h1 hNr.le,
        mul_nonneg hC hNr.le]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hr0 hs.le, mul_nonneg hC hNr.le]
  · obtain ⟨A, hA, hfree, h⟩ :=
      E142Trans.wfree2 k N hk hN (Finset.Icc 1 N) (Finset.Subset.refl _) w
    have h1 := hbound A hA hfree
    rw [div_mul_eq_mul_div, div_le_iff₀ hNr] at h
    nlinarith [mul_le_mul_of_nonneg_right h1 hNr.le]

/-- `∑_{m < n ≤ N} 1 / n ≥ log (N + 1) - log (m + 1)`. -/
lemma harm_lower (m : ℕ) : ∀ N : ℕ, m ≤ N →
    Real.log ((N : ℝ) + 1) - Real.log ((m : ℝ) + 1) ≤ ∑ n ∈ Finset.Ioc m N, (n : ℝ)⁻¹ := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top hN]
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1 + 1) hpos)
    rw [Real.log_div (by positivity) hpos.ne'] at h1
    have e : ((N : ℝ) + 1 + 1) / ((N : ℝ) + 1) - 1 = (((N + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast
      field_simp
      ring
    rw [e] at h1
    push_cast at h1 ⊢
    linarith

/-- `∑_{√N < n ≤ N} 1 / n ≥ (2/5) log N` for `N ≥ 1024`. -/
lemma harm_sqrt (N : ℕ) (hN : 1024 ≤ N) :
    2 / 5 * Real.log (N : ℝ) ≤ ∑ n ∈ Finset.Icc (Nat.sqrt N + 1) N, (n : ℝ)⁻¹ := by
  have hs2 : Nat.sqrt N ^ 2 ≤ N := Nat.sqrt_le' N
  have hs3 : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have hs1 : 1 ≤ Nat.sqrt N := by
    by_contra h
    have h0 : Nat.sqrt N = 0 := by omega
    rw [h0] at hs3
    norm_num at hs3
    omega
  have hsN : Nat.sqrt N ≤ N := le_trans (Nat.le_self_pow (by norm_num) _) hs2
  have h := harm_lower (Nat.sqrt N) N hsN
  rw [Finset.Icc_add_one_left_eq_Ioc]
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsr : (1 : ℝ) ≤ Nat.sqrt N := by exact_mod_cast hs1
  have hlogs : 2 * Real.log (Nat.sqrt N : ℝ) ≤ Real.log (N : ℝ) := by
    have h2 : ((Nat.sqrt N : ℝ)) ^ 2 ≤ N := by exact_mod_cast hs2
    have h3 := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow, Nat.cast_ofNat] at h3
  have hlog1 : Real.log ((Nat.sqrt N : ℝ) + 1) ≤ Real.log 2 + Real.log (Nat.sqrt N : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hlog2 : 10 * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h2 : ((2 : ℝ)) ^ 10 ≤ N := by
      have h1024 : (1024 : ℝ) ≤ N := by exact_mod_cast hN
      have e10 : ((2 : ℝ)) ^ 10 = 1024 := by norm_num
      rw [e10]
      exact h1024
    have h3 := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow, Nat.cast_ofNat] at h3
  have hlogN : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_le_log hNr (by linarith)
  linarith

/-- Reciprocal sum of a `k`-AP-free subset of `(√N, N]` of size-weighted share `r k N / N`. -/
theorem harm_a : ∀ᶠ N : ℕ in Filter.atTop, ∀ k : ℕ, 3 ≤ k → ∃ A : Finset ℕ,
    A ⊆ Finset.Icc (Nat.sqrt N + 1) N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
    (Erdos142.r k N : ℝ) * Real.log (N : ℝ) / (5 * (N : ℝ)) ≤ ∑ a ∈ A, (a : ℝ)⁻¹ := by
  filter_upwards [Filter.eventually_ge_atTop 1024] with N hN k hk
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hT : Finset.Icc (Nat.sqrt N + 1) N ⊆ Finset.Icc 1 N :=
    Finset.Icc_subset_Icc_left (by omega)
  obtain ⟨A, hA, hfree, h⟩ := E142Trans.wfree2 k N (by omega) (by omega)
    (Finset.Icc (Nat.sqrt N + 1) N) hT (fun x => (x : ℝ)⁻¹)
  refine ⟨A, hA, hfree, ?_⟩
  have hcore := harm_sqrt N hN
  have hr0 : (0 : ℝ) ≤ Erdos142.r k N := Nat.cast_nonneg _
  rw [div_mul_eq_mul_div, div_le_iff₀ hNr] at h
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hcore hr0]

end E142Misc

namespace E142Misc

/-- `∑_{√N < n ≤ N} (log n)^s / n ≥ ((log N) / 2)^s · (2/5) log N`: each `n > √N` has `log n ≥ (log N) / 2`. -/
lemma logsum_core (s : ℝ) (hs : 0 < s) (N : ℕ) (hN : 1024 ≤ N) :
    Real.log (N : ℝ) ^ s / (2 : ℝ) ^ s * (2 / 5 * Real.log (N : ℝ)) ≤
      ∑ n ∈ Finset.Icc (Nat.sqrt N + 1) N, Real.log (n : ℝ) ^ s / (n : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hterm : ∀ n ∈ Finset.Icc (Nat.sqrt N + 1) N,
      Real.log (N : ℝ) ^ s / (2 : ℝ) ^ s * (n : ℝ)⁻¹ ≤ Real.log (n : ℝ) ^ s / (n : ℝ) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.1 hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsq : N < n ^ 2 := lt_of_lt_of_le (Nat.lt_succ_sqrt' N) (Nat.pow_le_pow_left hn1 2)
    have hlog : Real.log (N : ℝ) / 2 ≤ Real.log (n : ℝ) := by
      have h2 : (N : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hsq.le
      have h3 := Real.log_le_log hNr h2
      rw [Real.log_pow, Nat.cast_ofNat] at h3
      linarith
    have hpow : (Real.log (N : ℝ) / 2) ^ s ≤ Real.log (n : ℝ) ^ s :=
      Real.rpow_le_rpow (div_nonneg hL0 (by norm_num)) hlog hs.le
    rw [Real.div_rpow hL0 (by norm_num)] at hpow
    rw [div_eq_mul_inv (Real.log (n : ℝ) ^ s)]
    exact mul_le_mul_of_nonneg_right hpow (inv_nonneg.2 hnpos.le)
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hcore := harm_sqrt N hN
  have hc0 : 0 ≤ Real.log (N : ℝ) ^ s / (2 : ℝ) ^ s :=
    div_nonneg (Real.rpow_nonneg hL0 s) (Real.rpow_nonneg (by norm_num) s)
  exact le_trans (mul_le_mul_of_nonneg_left hcore hc0) hsum

lemma logsum_full (s : ℝ) (hs : 0 < s) (N : ℕ) (hN : 1024 ≤ N) :
    Real.log (N : ℝ) ^ s / (2 : ℝ) ^ s * (2 / 5 * Real.log (N : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ^ s / (n : ℝ) := by
  refine le_trans (logsum_core s hs N hN) ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
  intro n _ _
  exact div_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg n) s) (Nat.cast_nonneg n)

theorem ls_a : ∀ s : ℝ, 0 < s → ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
    c * (Real.log (N : ℝ)) ^ (1 + s) ≤ ∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ)) ^ s / n := by
  intro s hs
  have hP : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  refine ⟨2 / 5 / (2 : ℝ) ^ s, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1024] with N hN
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hcore := logsum_full s hs N hN
  have e : 2 / 5 / (2 : ℝ) ^ s * Real.log (N : ℝ) ^ (1 + s) =
      Real.log (N : ℝ) ^ s / (2 : ℝ) ^ s * (2 / 5 * Real.log (N : ℝ)) := by
    rw [Real.rpow_add hLpos, Real.rpow_one]
    ring
  rw [e]
  exact hcore

theorem ls_b : ∀ s D : ℝ, 0 < s → 0 < D → ∀ᶠ N : ℕ in Filter.atTop,
    D * Real.log (N : ℝ) ^ (1 + s / 2) ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ^ s / n := by
  intro s D hs hD
  have hP : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have h2 := ((tendsto_rpow_atTop (by linarith : 0 < s / 2)).comp log_tendsto).eventually_ge_atTop
    (D / (2 / 5 / (2 : ℝ) ^ s))
  filter_upwards [Filter.eventually_ge_atTop 1024, h2] with N hN hbig
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hc : (0 : ℝ) < 2 / 5 / (2 : ℝ) ^ s := by positivity
  have hbig' : D / (2 / 5 / (2 : ℝ) ^ s) ≤ Real.log (N : ℝ) ^ (s / 2) := hbig
  rw [div_le_iff₀ hc] at hbig'
  have hcore := logsum_full s hs N hN
  have e : Real.log (N : ℝ) ^ s / (2 : ℝ) ^ s * (2 / 5 * Real.log (N : ℝ)) =
      2 / 5 / (2 : ℝ) ^ s * Real.log (N : ℝ) ^ (s / 2) * Real.log (N : ℝ) ^ (1 + s / 2) := by
    have e1 : Real.log (N : ℝ) ^ s =
        Real.log (N : ℝ) ^ (s / 2) * Real.log (N : ℝ) ^ (s / 2) := by
      rw [← Real.rpow_add hLpos]
      congr 1
      ring
    have e2 : Real.log (N : ℝ) ^ (1 + s / 2) =
        Real.log (N : ℝ) * Real.log (N : ℝ) ^ (s / 2) := by
      rw [Real.rpow_add hLpos, Real.rpow_one]
    rw [e1, e2]
    ring
  rw [e] at hcore
  have hY : 0 ≤ Real.log (N : ℝ) ^ (1 + s / 2) := Real.rpow_nonneg hLpos.le _
  have h3 := mul_le_mul_of_nonneg_right hbig' hY
  linarith

theorem harm_b : ∀ s : ℝ, 0 < s → ∀ k : ℕ, 3 ≤ k → ∃ D : ℝ, 0 < D ∧
    ∀ᶠ N : ℕ in Filter.atTop, ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (A : Set ℕ).IsAPOfLengthFree k ∧
      (Erdos142.r k N : ℝ) * Real.log (N : ℝ) ^ (1 + s) ≤
        (N : ℝ) * (D * ∑ n ∈ A, Real.log (n : ℝ) ^ s / (n : ℝ)) := by
  intro s hs k hk
  have hP : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  refine ⟨5 * (2 : ℝ) ^ s, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1024] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨A, hA, hfree, h⟩ := E142Trans.wfree2 k N (by omega) (by omega)
    (Finset.Icc 1 N) (Finset.Subset.refl _) (fun n => Real.log (n : ℝ) ^ s / (n : ℝ))
  refine ⟨A, hA, hfree, ?_⟩
  have hcore := logsum_full s hs N hN
  have hr0 : (0 : ℝ) ≤ Erdos142.r k N := Nat.cast_nonneg _
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have h' : (Erdos142.r k N : ℝ) / N * (∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ^ s / (n : ℝ)) ≤
      2 * ∑ n ∈ A, Real.log (n : ℝ) ^ s / (n : ℝ) := h
  rw [div_mul_eq_mul_div, div_le_iff₀ hNr] at h'
  have e1 : Real.log (N : ℝ) ^ (1 + s) = Real.log (N : ℝ) * Real.log (N : ℝ) ^ s := by
    rw [Real.rpow_add hLpos, Real.rpow_one]
  have eX : Real.log (N : ℝ) ^ s = Real.log (N : ℝ) ^ s / (2 : ℝ) ^ s * (2 : ℝ) ^ s :=
    (div_mul_cancel₀ _ hP.ne').symm
  have h1 := mul_le_mul_of_nonneg_left hcore hr0
  have h2 : (Erdos142.r k N : ℝ) * (Real.log (N : ℝ) ^ s / (2 : ℝ) ^ s) * Real.log (N : ℝ) ≤
      5 * (∑ n ∈ A, Real.log (n : ℝ) ^ s / (n : ℝ)) * N := by
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hP.le
  rw [e1]
  calc (Erdos142.r k N : ℝ) * (Real.log (N : ℝ) * Real.log (N : ℝ) ^ s)
      = (Erdos142.r k N : ℝ) * (Real.log (N : ℝ) *
          (Real.log (N : ℝ) ^ s / (2 : ℝ) ^ s * (2 : ℝ) ^ s)) := by rw [← eX]
    _ ≤ (N : ℝ) * (5 * (2 : ℝ) ^ s * ∑ n ∈ A, Real.log (n : ℝ) ^ s / (n : ℝ)) := by
        linarith

end E142Misc

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3.H1 :=
  E142Misc.harm_b
