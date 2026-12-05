import OMAStatements.S_oeis_a167809
import Mathlib

/-!
The up-step positions of a Dyck path of semilength n form an admissible two-stamp basis: in
any prefix of length x at least half of the steps go up, and k positive integers below x <= 2k
contain two (possibly equal) with sum x. Distinct paths give distinct bases, so a(n) is at least
the number of Dyck paths, the Catalan number. The argument follows the proof in the Athanor OEIS
notebook (Zenodo record 24163511, task A167809); this formalization is new.
-/

namespace OMA.A167809

open Finset

/-- Two-element sums: `k` distinct positive integers below `x ≤ 2k` contain `u, v` with `u + v = x`. -/
theorem pair_sum (S : Finset ℕ) (x : ℕ) (hx1 : 1 ≤ x) (hS : S ⊆ Ico 1 x) (hx : x ≤ 2 * S.card) :
    ∃ u ∈ S, ∃ v ∈ S, u + v = x := by
  by_contra hno
  push_neg at hno
  set T := S.image (fun t => x - t) with hT
  have hinj : Set.InjOn (fun t => x - t) S := by
    intro s hs t ht hst
    have h1 := mem_Ico.mp (hS hs); have h2 := mem_Ico.mp (hS ht)
    simp only at hst; omega
  have hTcard : T.card = S.card := card_image_of_injOn hinj
  have hTsub : T ⊆ Ico 1 x := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
    have := mem_Ico.mp (hS ht); exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hdisj : Disjoint S T := by
    rw [disjoint_left]
    intro u hu huT
    obtain ⟨v, hv, hvu⟩ := mem_image.mp huT
    have := mem_Ico.mp (hS hv)
    exact hno u hu v hv (by omega)
  have hle := card_le_card (union_subset hS hTsub)
  rw [card_union_of_disjoint hdisj, hTcard, Nat.card_Ico] at hle
  omega

/-- `U`-count plus `D`-count is the length. -/
theorem count_add (l : List DyckStep) :
    l.count DyckStep.U + l.count DyckStep.D = l.length := by
  induction l with
  | nil => simp
  | cons s l ih => cases s <;> simp [List.count_cons] <;> omega

/-- The positions (0-based) of the up-steps among the first `x` letters. -/
def ups (l : List DyckStep) (x : ℕ) : Finset ℕ :=
  (range x).filter (fun j => l[j]? = some DyckStep.U)

theorem card_ups (l : List DyckStep) (x : ℕ) :
    (ups l x).card = (l.take x).count DyckStep.U := by
  induction x with
  | zero => simp [ups]
  | succ x ih =>
    rw [List.take_succ, List.count_append]
    unfold ups at ih ⊢
    rw [range_add_one, filter_insert]
    by_cases h : l[x]? = some DyckStep.U
    · rw [if_pos h, card_insert_of_notMem (by simp), ih, h]
      simp
    · rw [if_neg h, ih]
      rcases hx : l[x]? with _ | s
      · simp
      · cases s
        · exact absurd hx h
        · simp

/-- The 1-based positions of the up-steps of a Dyck word. -/
def basis (p : DyckWord) : Finset ℕ :=
  (ups (p : List DyckStep) (p : List DyckStep).length).map ⟨(· + 1), add_left_injective 1⟩

theorem mem_basis (p : DyckWord) (y : ℕ) :
    y ∈ basis p ↔ 1 ≤ y ∧ (p : List DyckStep)[y - 1]? = some DyckStep.U := by
  unfold basis ups
  simp only [mem_map, mem_filter, mem_range, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨j, ⟨_, hj⟩, rfl⟩
    exact ⟨by omega, by simpa using hj⟩
  · rintro ⟨hy, hj⟩
    refine ⟨y - 1, ⟨?_, hj⟩, by omega⟩
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hj
    exact absurd hj (by simp)

theorem length_eq (p : DyckWord) : (p : List DyckStep).length = 2 * p.semilength := by
  have h1 := count_add (p : List DyckStep)
  have h2 := p.count_U_eq_count_D
  have h3 : p.semilength = (p : List DyckStep).count DyckStep.D := DyckWord.semilength_eq_count_D
  omega

theorem card_basis (p : DyckWord) : (basis p).card = p.semilength := by
  unfold basis
  rw [card_map, card_ups, List.take_length, p.count_U_eq_count_D, DyckWord.semilength_eq_count_D]

theorem basis_le (p : DyckWord) {y : ℕ} (hy : y ∈ basis p) :
    1 ≤ y ∧ y ≤ (p : List DyckStep).length := by
  rw [mem_basis] at hy
  refine ⟨hy.1, ?_⟩
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at hy
  exact absurd hy.2 (by simp)

/-- Among the first `x` positions, at least half are up-steps. -/
theorem half_le (p : DyckWord) (x : ℕ) (hx : x ≤ (p : List DyckStep).length) :
    x ≤ 2 * (ups (p : List DyckStep) x).card := by
  rw [card_ups]
  have h1 := count_add ((p : List DyckStep).take x)
  have h2 := p.count_D_le_count_U x
  rw [List.length_take, min_eq_left hx] at h1
  omega

theorem filter_basis (p : DyckWord) (x : ℕ) (hx : x ≤ (p : List DyckStep).length) :
    ((basis p).filter (· ≤ x)).card = (ups (p : List DyckStep) x).card := by
  have : (basis p).filter (· ≤ x) = (ups (p : List DyckStep) x).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext y
    simp only [mem_filter, mem_map, Function.Embedding.coeFn_mk, ups, mem_range, mem_basis]
    constructor
    · rintro ⟨⟨hy1, hy2⟩, hyx⟩
      exact ⟨y - 1, ⟨by omega, hy2⟩, by omega⟩
    · rintro ⟨j, ⟨hj, hjU⟩, rfl⟩
      exact ⟨⟨by omega, by simpa using hjU⟩, by omega⟩
  rw [this, card_map]

theorem admissible_basis (p : DyckWord) (hp : 0 < p.semilength) :
    OMA.S_oeis_a167809.Admissible (basis p) := by
  have hL := length_eq p
  refine ⟨?_, ?_⟩
  · -- the first letter is an up-step
    have h := half_le p 1 (by omega)
    rw [mem_basis]
    refine ⟨le_rfl, ?_⟩
    by_contra hne
    have : ups (p : List DyckStep) 1 = ∅ := by
      ext j
      simp only [ups, mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and]
      intro hj
      obtain rfl : j = 0 := by omega
      simpa using hne
    rw [this] at h
    simp at h
  · intro x hx
    rw [mem_Icc] at hx
    by_cases hxB : x ∈ basis p
    · exact Or.inl hxB
    right
    have hxL : x ≤ (p : List DyckStep).length := by
      obtain ⟨y, hy, hyx⟩ : ∃ y ∈ basis p, (basis p).sup id = y := by
        have hne : (basis p).Nonempty := by
          rw [← card_pos, card_basis]; exact hp
        obtain ⟨y, hy, h⟩ := exists_mem_eq_sup (basis p) hne id
        exact ⟨y, hy, h⟩
      have := (basis_le p hy).2
      omega
    set S := (basis p).filter (· ≤ x) with hS
    have hSsub : S ⊆ Ico 1 x := by
      intro y hy
      rw [hS, mem_filter] at hy
      have := (basis_le p hy.1).1
      have hyx : y ≠ x := fun h => hxB (h ▸ hy.1)
      exact mem_Ico.mpr ⟨this, by omega⟩
    have hScard : x ≤ 2 * S.card := by
      rw [hS, filter_basis p x hxL]; exact half_le p x hxL
    obtain ⟨u, hu, v, hv, huv⟩ := pair_sum S x hx.1 hSsub hScard
    exact ⟨u, (mem_filter.mp hu).1, v, (mem_filter.mp hv).1, huv⟩

theorem basis_injective (p q : DyckWord) (hpq : p.semilength = q.semilength)
    (h : basis p = basis q) : p = q := by
  apply DyckWord.ext
  have hl : (p : List DyckStep).length = (q : List DyckStep).length := by
    rw [length_eq, length_eq, hpq]
  apply List.ext_getElem? 
  intro j
  have hj := mem_basis p (j + 1)
  rw [h, mem_basis] at hj
  simp only [le_add_iff_nonneg_left, zero_le, true_and, Nat.add_sub_cancel] at hj
  by_cases hjl : j < (p : List DyckStep).length
  · have hjq : j < (q : List DyckStep).length := hl ▸ hjl
    rw [List.getElem?_eq_getElem hjl, List.getElem?_eq_getElem hjq] at hj ⊢
    simp only [Option.some.injEq] at hj ⊢
    cases hp' : (p : List DyckStep)[j] <;> cases hq' : (q : List DyckStep)[j] <;> simp_all
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem two_mul_le_two_pow (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · have : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      rw [pow_succ]; omega

theorem catalan_le (n : ℕ) (hn : 1 ≤ n) : catalan n ≤ OMA.S_oeis_a167809.a n := by
  classical
  rw [← DyckWord.card_dyckWord_semilength_eq_catalan n, ← Finset.card_univ]
  unfold OMA.S_oeis_a167809.a
  refine card_le_card_of_injOn (fun p => basis p.1) ?_ ?_
  · intro p _
    simp only [mem_coe, mem_filter, mem_powerset]
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      have h1 := basis_le p.1 hy
      have h2 := length_eq p.1
      rw [p.2] at h2
      have h3 : 2 * n ≤ 2 ^ n := two_mul_le_two_pow n
      exact mem_Icc.mpr ⟨h1.1, by omega⟩
    · rw [card_basis, p.2]
    · exact admissible_basis p.1 (by rw [p.2]; omega)
  · intro p _ q _ hpq
    exact Subtype.ext (basis_injective p.1 q.1 (by rw [p.2, q.2]) hpq)

end OMA.A167809

theorem OMA.solution : type_of% @OMA.S_oeis_a167809.main := OMA.A167809.catalan_le
