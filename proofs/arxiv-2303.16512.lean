import OMAStatements.S_arxiv_2303_16512
import Mathlib

/-!
# Proof of Conjectures 7.2 and 7.3 of arXiv:2303.16512

We prove unconditionally:
1. For all `t ≥ 2`, `bStar t n ≤ aStar t n` for all sufficiently large `n`, and
   `(aStar t n : ℤ) - (bStar t n : ℤ) → +∞` as `n → ∞`.
2. For all `n ≥ 0` and `m ≥ 1`, `2 * m ∣ aStar (2 * m) n`.

The proof is completely elementary and combinatorial (no circle method or complex analysis):
- Via Frobenius / Maya diagrams and the `t`-runner decomposition, we prove the exact formula
  `aStar (2 * m) n = 2 * m * ∑ j ∈ Finset.Icc 1 (n / (4 * m)), qStar (n - 4 * m * j)`
  for even `t = 2 * m` (immediately yielding Conjecture 7.3), and the lower bound
  `aStar t n + 1 ≥ t * ∑ j ∈ Finset.Icc 1 (n / (2 * t)), qStar (n - 2 * t * j)`
  for odd `t ≥ 3`.
- For `bStar t n`, strict monotonicity of hook lengths along each row gives
  `bStar t n ≤ ∑ S ∈ DO n, S.card = ∑_{p odd} qStarExcl p (n - p)`.
  The exact 3-step identity `qStarExcl p (n - p) + qStarExcl p (n - 4*p) =
  qStar (n - p) - qStar (n - 2*p) + qStar (n - 3*p)` combined with monotonicity of `qStar`
  on `[2, ∞)` bounds `bStar t n` in blocks of `12` with density `5/12` against `aStar t n`'s
  density `6/12 = 1/2`, leaving a net surplus `≥ t * ∑_u qStar (n - 12*t*u) - C_t * qStar n - O(1)`.
- An elementary part-removal injection and super-polynomial growth of `qStar` show that
  `∑_u qStar (n - 12*t*u)` dominates any constant multiple of `qStar n`, whence
  `aStar t n - bStar t n → +∞`.
-/

namespace OMA.P_arxiv_2303_16512

open OMA.S_arxiv_2303_16512

/-! ### Section 1: Distinct-odd partitions `DO n`, `qStar`, `qStarExcl`, and `bStar` upper bound -/

/-- The finite set of partitions of `n` into distinct odd parts, represented as `Finset ℕ`. -/
def DO (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (n + 1)).powerset.filter (fun S => (∀ x ∈ S, Odd x) ∧ (∑ x ∈ S, x) = n)

/-- The number of partitions of `n` into distinct odd parts. -/
def qStar (n : ℕ) : ℕ := (DO n).card

/-- The number of partitions of `n` into distinct odd parts not containing `p`. -/
def qStarExcl (p n : ℕ) : ℕ := ((DO n).filter (fun S => p ∉ S)).card

lemma mem_DO {n : ℕ} {S : Finset ℕ} :
    S ∈ DO n ↔ (∀ x ∈ S, Odd x) ∧ (∑ x ∈ S, x) = n := by
  simp only [DO, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact fun h => h.2
  · rintro ⟨hodd, hsum⟩
    refine ⟨?_, hodd, hsum⟩
    intro x hx
    rw [Finset.mem_range]
    have hle : x ≤ ∑ y ∈ S, y := Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
    omega

lemma qStar_zero : qStar 0 = 1 := by
  have hDO : DO 0 = {∅} := by
    ext S
    rw [mem_DO, Finset.mem_singleton]
    constructor
    · rintro ⟨hodd, hsum⟩
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hxle : x ≤ ∑ y ∈ S, y := Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
      have hx0 : x = 0 := by omega
      subst hx0
      exact Nat.not_odd_zero (hodd 0 hx)
    · rintro rfl
      simp
  simp [qStar, hDO]

lemma qStar_one : qStar 1 = 1 := by
  have hDO : DO 1 = {{1}} := by
    ext S
    rw [mem_DO, Finset.mem_singleton]
    constructor
    · rintro ⟨hodd, hsum⟩
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        have hle : x ≤ ∑ y ∈ S, y := Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
        rcases hodd x hx with ⟨k, rfl⟩
        omega
      · rintro rfl
        by_contra h1not
        have hsum0 : ∑ y ∈ S, y = 0 := by
          apply Finset.sum_eq_zero
          intro y hy
          have hle : y ≤ ∑ z ∈ S, z := Finset.single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) hy
          rcases hodd y hy with ⟨k, rfl⟩
          have : 2 * k + 1 ≠ 1 := fun h => h1not (h ▸ hy)
          omega
        omega
    · rintro rfl
      exact ⟨by simp, by simp⟩
  simp [qStar, hDO]

lemma qStar_eq_add_excl {p m : ℕ} (hp : Odd p) :
    qStar m = qStarExcl p m + if p ≤ m then qStarExcl p (m - p) else 0 := by
  unfold qStar qStarExcl
  have hsplit : (DO m).card =
      ((DO m).filter (fun S => p ∉ S)).card + ((DO m).filter (fun S => p ∈ S)).card := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := DO m) (p := fun S => p ∈ S)).symm
  rw [hsplit]
  congr 1
  split_ifs with hpm
  · refine Finset.card_bij (fun S _ => S.erase p) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS ⊢
      rw [mem_DO] at hS ⊢
      refine ⟨⟨fun x hx => hS.1.1 x (Finset.mem_of_mem_erase hx), ?_⟩, Finset.notMem_erase p S⟩
      have hadd := Finset.sum_erase_add S (fun x => x) hS.2
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
    · intro T hT
      rw [Finset.mem_filter] at hT
      rw [mem_DO] at hT
      refine ⟨insert p T, ?_, Finset.erase_insert hT.2⟩
      rw [Finset.mem_filter, mem_DO]
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self p T⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hp
        · exact hT.1.1 x hx'
      · rw [Finset.sum_insert hT.2]
        omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hpS
    rw [mem_DO] at hS
    have hle : p ≤ ∑ x ∈ S, x := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hpS
    omega

/-- Exact 3-step alternating upper bound for `qStarExcl p (n - p)` in `ℤ`. -/
lemma qStarExcl_le_alternating {p n : ℕ} (hp : Odd p) :
    (if p ≤ n then (qStarExcl p (n - p) : ℤ) else 0) ≤
      (if p ≤ n then (qStar (n - p) : ℤ) else 0) -
      (if 2 * p ≤ n then (qStar (n - 2 * p) : ℤ) else 0) +
      (if 3 * p ≤ n then (qStar (n - 3 * p) : ℤ) else 0) := by
  by_cases h1 : p ≤ n
  · have hq1 := qStar_eq_add_excl (m := n - p) hp
    by_cases h2 : 2 * p ≤ n
    · have h2' : p ≤ n - p := by omega
      have hsub1 : n - p - p = n - 2 * p := by omega
      have hq2 := qStar_eq_add_excl (m := n - 2 * p) hp
      by_cases h3 : 3 * p ≤ n
      · have h3' : p ≤ n - 2 * p := by omega
        have hsub2 : n - 2 * p - p = n - 3 * p := by omega
        have hq3 := qStar_eq_add_excl (m := n - 3 * p) hp
        simp only [h1, h2, h3, h2', h3', hsub1, hsub2, ↓reduceIte] at hq1 hq2 hq3 ⊢
        omega
      · have h3' : ¬ p ≤ n - 2 * p := by omega
        simp only [h1, h2, h3, h2', h3', hsub1, ↓reduceIte] at hq1 hq2 ⊢
        omega
    · have h2' : ¬ p ≤ n - p := by omega
      have h3 : ¬ 3 * p ≤ n := by omega
      simp only [h1, h2, h3, h2', ↓reduceIte] at hq1 ⊢
      omega
  · have h2 : ¬ 2 * p ≤ n := by omega
    have h3 : ¬ 3 * p ≤ n := by omega
    simp [h1, h2, h3]

lemma yd_card_eq_sum_rowLen (μ : YoungDiagram) :
    μ.card = ∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen i := by
  have hcells : μ.cells =
      (Finset.range (μ.colLen 0)).biUnion (fun i => (Finset.range (μ.rowLen i)).image (fun j => (i, j))) := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · intro hij
      have hi : i < μ.colLen 0 := by
        have h1 : i < μ.colLen j := (YoungDiagram.mem_iff_lt_colLen).mp hij
        exact lt_of_lt_of_le h1 (μ.colLen_anti 0 j (Nat.zero_le j))
      have hj : j < μ.rowLen i := (YoungDiagram.mem_iff_lt_rowLen).mp hij
      exact ⟨i, hi, j, hj, rfl, rfl⟩
    · rintro ⟨i', _, j', hj', rfl, rfl⟩
      exact (YoungDiagram.mem_iff_lt_rowLen).mpr hj'
  change μ.cells.card = _
  rw [hcells, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro a b hab
      exact (Prod.mk.inj hab).2
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    rw [Finset.mem_image] at hc₁ hc₂
    rcases hc₁ with ⟨_, _, rfl⟩
    rcases hc₂ with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

lemma hook_strictAnti_in_row (μ : YoungDiagram) (i j₁ j₂ : ℕ)
    (hj : j₁ < j₂) (h2 : j₂ < μ.rowLen i) :
    hook μ (i, j₂) < hook μ (i, j₁) := by
  have h1 : j₁ < μ.rowLen i := lt_trans hj h2
  have hc1 : i < μ.colLen j₁ := (YoungDiagram.mem_iff_lt_colLen).mp ((YoungDiagram.mem_iff_lt_rowLen).mpr h1)
  have hc2 : i < μ.colLen j₂ := (YoungDiagram.mem_iff_lt_colLen).mp ((YoungDiagram.mem_iff_lt_rowLen).mpr h2)
  have hcol : μ.colLen j₂ ≤ μ.colLen j₁ := μ.colLen_anti j₁ j₂ (le_of_lt hj)
  unfold hook
  dsimp only
  omega

lemma yd_rowLen_strictAnti_of_isDistinctOdd {μ : YoungDiagram} (hμ : IsDistinctOdd μ)
    {i j : ℕ} (hij : i < j) (hj : j < μ.colLen 0) :
    μ.rowLen j < μ.rowLen i := by
  have hi : i < μ.colLen 0 := lt_trans hij hj
  have hle : μ.rowLen j ≤ μ.rowLen i := μ.rowLen_anti i j (le_of_lt hij)
  have hne : μ.rowLen i ≠ μ.rowLen j := hμ.2 i j hi hj (ne_of_lt hij)
  omega

lemma yd_rowLen_eq_zero_of_ge_colLen (μ : YoungDiagram) {i : ℕ} (hi : μ.colLen 0 ≤ i) :
    μ.rowLen i = 0 := by
  by_contra hne
  have hpos : 0 < μ.rowLen i := Nat.pos_of_ne_zero hne
  have hmem : (i, 0) ∈ μ := (YoungDiagram.mem_iff_lt_rowLen).mpr hpos
  have hlt : i < μ.colLen 0 := (YoungDiagram.mem_iff_lt_colLen).mp hmem
  omega

lemma yd_ext_rowLen {μ₁ μ₂ : YoungDiagram} (h : ∀ i, μ₁.rowLen i = μ₂.rowLen i) : μ₁ = μ₂ := by
  apply YoungDiagram.ext
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, h]

/-- Map a distinct-odd Young diagram to its `Finset ℕ` of parts. -/
def ydToDO (μ : YoungDiagram) : Finset ℕ :=
  (Finset.range (μ.colLen 0)).image μ.rowLen

lemma ydToDO_card {μ : YoungDiagram} (hμ : IsDistinctOdd μ) :
    (ydToDO μ).card = μ.colLen 0 := by
  unfold ydToDO
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  by_contra hne
  exact hμ.2 i j hi hj hne hij

lemma ydToDO_mem_DO {μ : YoungDiagram} {n : ℕ} (hcard : μ.card = n) (hμ : IsDistinctOdd μ) :
    ydToDO μ ∈ DO n := by
  rw [mem_DO]
  constructor
  · intro x hx
    rw [ydToDO, Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    exact hμ.1 i (Finset.mem_range.mp hi)
  · rw [ydToDO, Finset.sum_image]
    · rw [← yd_card_eq_sum_rowLen, hcard]
    · intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      by_contra hne
      exact hμ.2 i j hi hj hne hij

lemma ydToDO_injOn :
    Set.InjOn ydToDO {μ : YoungDiagram | IsDistinctOdd μ} := by
  intro μ₁ hμ₁ μ₂ hμ₂ heq
  have hcol : μ₁.colLen 0 = μ₂.colLen 0 := by
    rw [← ydToDO_card hμ₁, ← ydToDO_card hμ₂, heq]
  have hrow : ∀ i, μ₁.rowLen i = μ₂.rowLen i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < μ₁.colLen 0
      · have hi2 : i < μ₂.colLen 0 := hcol ▸ hi
        -- `μ₁.rowLen i` is in `ydToDO μ₁ = ydToDO μ₂`, so `μ₁.rowLen i = μ₂.rowLen j` for some `j`.
        have h1in : μ₁.rowLen i ∈ ydToDO μ₂ := by
          rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
        rcases Finset.mem_image.mp h1in with ⟨j, hj, hji⟩
        have hjlt : j < μ₂.colLen 0 := Finset.mem_range.mp hj
        have h2in : μ₂.rowLen i ∈ ydToDO μ₁ := by
          rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi2)
        rcases Finset.mem_image.mp h2in with ⟨k, hk, hki⟩
        have hklt : k < μ₁.colLen 0 := Finset.mem_range.mp hk
        have hge1 : i ≤ j := by
          by_contra hlt
          have hlt' : j < i := not_le.mp hlt
          have := ih j hlt'
          have hne := hμ₁.2 j i (by omega) hi (ne_of_lt hlt')
          omega
        have hge2 : i ≤ k := by
          by_contra hlt
          have hlt' : k < i := not_le.mp hlt
          have := ih k hlt'
          have hne := hμ₂.2 k i (by omega) hi2 (ne_of_lt hlt')
          omega
        have hle1 : μ₁.rowLen i ≤ μ₂.rowLen i := by
          rw [← hji]; exact μ₂.rowLen_anti i j hge1
        have hle2 : μ₂.rowLen i ≤ μ₁.rowLen i := by
          rw [← hki]; exact μ₁.rowLen_anti i k hge2
        omega
      · have hi2 : ¬ i < μ₂.colLen 0 := by omega
        rw [yd_rowLen_eq_zero_of_ge_colLen μ₁ (not_lt.mp hi),
            yd_rowLen_eq_zero_of_ge_colLen μ₂ (not_lt.mp hi2)]
  exact yd_ext_rowLen hrow

/-- Upper bound `bStar t n ≤ ∑ S ∈ DO n, S.card` (at most one `t`-hook per row). -/
lemma bStar_le_sum_card (t n : ℕ) :
    bStar t n ≤ ∑ S ∈ DO n, S.card := by
  unfold bStar
  let T := (DO n).sigma (fun S => Finset.range S.card)
  have hTcard : T.card = ∑ S ∈ DO n, S.card := by
    simp [T, Finset.card_sigma]
  rw [← hTcard]
  have hf_mem : ∀ p : {p : YoungDiagram × (ℕ × ℕ) //
      p.1.card = n ∧ IsDistinctOdd p.1 ∧ p.2 ∈ p.1 ∧ hook p.1 p.2 = t},
      (⟨ydToDO p.1.1, p.1.2.1⟩ : Σ _ : Finset ℕ, ℕ) ∈ T := by
    rintro ⟨⟨μ, ⟨i, j⟩⟩, hcard, hdo, hmem, _⟩
    simp only [T, Finset.mem_sigma, Finset.mem_range]
    refine ⟨ydToDO_mem_DO hcard hdo, ?_⟩
    rw [ydToDO_card hdo]
    exact lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).mp hmem) (μ.colLen_anti 0 j (Nat.zero_le j))
  let f : {p : YoungDiagram × (ℕ × ℕ) //
      p.1.card = n ∧ IsDistinctOdd p.1 ∧ p.2 ∈ p.1 ∧ hook p.1 p.2 = t} → {x // x ∈ T} :=
    fun p => ⟨⟨ydToDO p.1.1, p.1.2.1⟩, hf_mem p⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨μ₁, ⟨i₁, j₁⟩⟩, h1⟩ ⟨⟨μ₂, ⟨i₂, j₂⟩⟩, h2⟩ heq
    have hval := congrArg Subtype.val heq
    dsimp only [f] at hval
    have hμeq : μ₁ = μ₂ := ydToDO_injOn h1.2.1 h2.2.1 (by simpa using congrArg Sigma.fst hval)
    subst hμeq
    have hieq : i₁ = i₂ := by
      have := congrArg Sigma.snd hval
      simpa using this
    subst hieq
    have hh1 : hook μ₁ (i₁, j₁) = t := h1.2.2.2
    have hh2 : hook μ₁ (i₁, j₂) = t := h2.2.2.2
    have hjeq : j₁ = j₂ := by
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · have hlt' := hook_strictAnti_in_row μ₁ i₁ j₁ j₂ hlt ((YoungDiagram.mem_iff_lt_rowLen).mp h2.2.2.1)
        omega
      · rfl
      · have hlt' := hook_strictAnti_in_row μ₁ i₁ j₂ j₁ hgt ((YoungDiagram.mem_iff_lt_rowLen).mp h1.2.2.1)
        omega
    subst hjeq
    rfl
  have : Finite {p : YoungDiagram × (ℕ × ℕ) //
      p.1.card = n ∧ IsDistinctOdd p.1 ∧ p.2 ∈ p.1 ∧ hook p.1 p.2 = t} :=
    Finite.of_injective f hf_inj
  calc
    Nat.card {p : YoungDiagram × (ℕ × ℕ) //
        p.1.card = n ∧ IsDistinctOdd p.1 ∧ p.2 ∈ p.1 ∧ hook p.1 p.2 = t}
      ≤ Nat.card {x // x ∈ T} := Nat.card_le_card_of_injective f hf_inj
    _ = T.card := by simp

/-- Double-counting total number of parts across `DO n`. -/
lemma sum_card_DO_eq (n : ℕ) :
    ∑ S ∈ DO n, S.card = ∑ p ∈ (Finset.range (n + 1)).filter Odd, qStarExcl p (n - p) := by
  have hlhs : ∑ S ∈ DO n, S.card = ((DO n).sigma (fun S => S)).card := by
    simp [Finset.card_sigma]
  have hrhs : ∑ p ∈ (Finset.range (n + 1)).filter Odd, qStarExcl p (n - p) =
      (((Finset.range (n + 1)).filter Odd).sigma
        (fun p => (DO (n - p)).filter (fun T => p ∉ T))).card := by
    simp [qStarExcl, Finset.card_sigma]
  rw [hlhs, hrhs]
  refine Finset.card_bij (fun x _ => ⟨x.2, x.1.erase x.2⟩) ?_ ?_ ?_
  · rintro ⟨S, p⟩ hSp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hSp ⊢
    rw [mem_DO] at hSp ⊢
    have hple : p ≤ n := by
      have : p ≤ ∑ x ∈ S, x := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hSp.2
      omega
    refine ⟨⟨by omega, hSp.1.1 p hSp.2⟩, ⟨?_, ?_⟩, Finset.notMem_erase p S⟩
    · exact fun x hx => hSp.1.1 x (Finset.mem_of_mem_erase hx)
    · have hadd := Finset.sum_erase_add S (fun x => x) hSp.2
      omega
  · rintro ⟨S₁, p₁⟩ h1 ⟨S₂, p₂⟩ h2 heq
    simp only [Finset.mem_sigma] at h1 h2
    have hp : p₁ = p₂ := by simpa using congrArg Sigma.fst heq
    subst hp
    have hS : S₁.erase p₁ = S₂.erase p₁ := by simpa using congrArg Sigma.snd heq
    have hS' : S₁ = S₂ := by
      rw [← Finset.insert_erase h1.2, ← Finset.insert_erase h2.2, hS]
    subst hS'
    rfl
  · rintro ⟨p, T⟩ hpT
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hpT
    rw [mem_DO] at hpT
    refine ⟨⟨insert p T, p⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, mem_DO]
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self p T⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hpT.1.2
        · exact hpT.2.1.1 x hx'
      · rw [Finset.sum_insert hpT.2.2]
        omega
    · simp [Finset.erase_insert hpT.2.2]

/-! ### Section 2: Monotonicity, super-polynomial growth, and ratio divergence of `qStar` -/

/-- `qStar m ≤ qStar (m + 1)` for all `m ≥ 2` via a direct injection on `DO`. -/
lemma qStar_mono {m : ℕ} (hm : 2 ≤ m) : qStar m ≤ qStar (m + 1) := by
  unfold qStar
  have hmax3 : ∀ S ∈ DO m, 1 ∈ S → ∃ hne : S.Nonempty, 3 ≤ S.max' hne := by
    intro S hS h1
    rw [mem_DO] at hS
    have hne : S.Nonempty := ⟨1, h1⟩
    refine ⟨hne, ?_⟩
    by_contra hlt
    have hle2 : S.max' hne ≤ 2 := by omega
    have hsub : S ⊆ {1} := by
      intro x hx
      rw [Finset.mem_singleton]
      have hxle : x ≤ S.max' hne := Finset.le_max' S x hx
      rcases hS.1 x hx with ⟨k, rfl⟩
      omega
    have hsumle : ∑ x ∈ S, x ≤ ∑ x ∈ ({1} : Finset ℕ), x :=
      Finset.sum_le_sum_of_subset hsub
    simp at hsumle
    omega
  let f : Finset ℕ → Finset ℕ := fun S =>
    if h1 : 1 ∈ S then
      if hne : S.Nonempty then
        insert (S.max' hne + 2) ((S.erase 1).erase (S.max' hne))
      else S
    else
      insert 1 S
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro S hS
    rw [Finset.mem_coe, mem_DO] at hS ⊢
    dsimp only [f]
    split_ifs with h1 hne
    · obtain ⟨hne', hM3⟩ := hmax3 S (mem_DO.mpr hS) h1
      have hM : S.max' hne = S.max' hne' := rfl
      have hMmem : S.max' hne ∈ S := Finset.max'_mem S hne
      have hMne1 : S.max' hne ≠ 1 := by omega
      have hMmem' : S.max' hne ∈ S.erase 1 := Finset.mem_erase.mpr ⟨hMne1, hMmem⟩
      have hnotmem : S.max' hne + 2 ∉ (S.erase 1).erase (S.max' hne) := by
        intro hc
        have hle := Finset.le_max' S _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
        omega
      constructor
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases hS.1 _ hMmem with ⟨k, hk⟩
          exact ⟨k + 1, by omega⟩
        · exact hS.1 x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx'))
      · rw [Finset.sum_insert hnotmem]
        have hs1 := Finset.sum_erase_add S (fun x => x) h1
        have hs2 := Finset.sum_erase_add (S.erase 1) (fun x => x) hMmem'
        omega
    · exact absurd ⟨1, h1⟩ hne
    · constructor
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact odd_one
        · exact hS.1 x hx'
      · rw [Finset.sum_insert h1]
        omega
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_coe] at hS₁ hS₂
    dsimp only [f] at heq
    by_cases h1 : 1 ∈ S₁ <;> by_cases h2 : 1 ∈ S₂
    · have hne1 : S₁.Nonempty := ⟨1, h1⟩
      have hne2 : S₂.Nonempty := ⟨1, h2⟩
      simp only [h1, h2, hne1, hne2, ↓reduceDIte] at heq
      obtain ⟨_, hM1_3⟩ := hmax3 S₁ hS₁ h1
      obtain ⟨_, hM2_3⟩ := hmax3 S₂ hS₂ h2
      have hmax_img : ∀ (S : Finset ℕ) (hne : S.Nonempty),
          (insert (S.max' hne + 2) ((S.erase 1).erase (S.max' hne))).max'
            (Finset.insert_nonempty _ _) = S.max' hne + 2 := by
        intro S hne
        apply le_antisymm
        · rw [Finset.max'_le_iff]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact le_rfl
          · have hle := Finset.le_max' S x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx'))
            omega
        · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
      have hMeq : S₁.max' hne1 + 2 = S₂.max' hne2 + 2 := by
        rw [← hmax_img S₁ hne1, ← hmax_img S₂ hne2]
        simp [heq]
      have hM : S₁.max' hne1 = S₂.max' hne2 := by omega
      have hnot1 : S₁.max' hne1 + 2 ∉ (S₁.erase 1).erase (S₁.max' hne1) := by
        intro hc
        have hle := Finset.le_max' S₁ _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
        omega
      have hnot2 : S₂.max' hne2 + 2 ∉ (S₂.erase 1).erase (S₂.max' hne2) := by
        intro hc
        have hle := Finset.le_max' S₂ _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
        omega
      have herase : (S₁.erase 1).erase (S₁.max' hne1) = (S₂.erase 1).erase (S₂.max' hne2) := by
        have := congrArg (fun T => T.erase (S₁.max' hne1 + 2)) heq
        rw [Finset.erase_insert hnot1, hMeq, Finset.erase_insert hnot2] at this
        exact this
      have hM1mem : S₁.max' hne1 ∈ S₁.erase 1 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.max'_mem S₁ hne1⟩
      have hM2mem : S₂.max' hne2 ∈ S₂.erase 1 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.max'_mem S₂ hne2⟩
      have he1 : S₁.erase 1 = S₂.erase 1 := by
        rw [← Finset.insert_erase hM1mem, ← Finset.insert_erase hM2mem, herase, hM]
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, he1]
    · have hne1 : S₁.Nonempty := ⟨1, h1⟩
      simp only [h1, h2, hne1, ↓reduceDIte] at heq
      obtain ⟨_, hM1_3⟩ := hmax3 S₁ hS₁ h1
      have h1in : 1 ∈ insert (S₁.max' hne1 + 2) ((S₁.erase 1).erase (S₁.max' hne1)) := by
        rw [heq]; exact Finset.mem_insert_self 1 S₂
      rcases Finset.mem_insert.mp h1in with h | h
      · omega
      · exact absurd (Finset.mem_of_mem_erase h) (Finset.notMem_erase 1 S₁)
    · have hne2 : S₂.Nonempty := ⟨1, h2⟩
      simp only [h1, h2, hne2, ↓reduceDIte] at heq
      obtain ⟨_, hM2_3⟩ := hmax3 S₂ hS₂ h2
      have h1in : 1 ∈ insert (S₂.max' hne2 + 2) ((S₂.erase 1).erase (S₂.max' hne2)) := by
        rw [← heq]; exact Finset.mem_insert_self 1 S₁
      rcases Finset.mem_insert.mp h1in with h | h
      · omega
      · exact absurd (Finset.mem_of_mem_erase h) (Finset.notMem_erase 1 S₂)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have := congrArg (fun T => T.erase 1) heq
      rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this

lemma qStar_mono_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : qStar a ≤ qStar b := by
  induction hab with
  | refl => exact le_rfl
  | @step k hle ih => exact le_trans ih (qStar_mono (le_trans ha hle))

/-- Step-`t` monotonicity of `qStarExcl t` for odd `t ≥ 3` and `m ≥ 2`. -/
lemma qStarExcl_mono_step {t m : ℕ} (htodd : Odd t) (ht3 : 3 ≤ t) (hm : 2 ≤ m) :
    qStarExcl t m ≤ qStarExcl t (m + t) := by
  unfold qStarExcl
  have hmax3 : ∀ S ∈ DO m, ∃ hne : S.Nonempty, 3 ≤ S.max' hne := by
    intro S hS
    rw [mem_DO] at hS
    have hne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      simp at hS
      omega
    refine ⟨hne, ?_⟩
    by_contra hlt
    have hle2 : S.max' hne ≤ 2 := by omega
    have hsub : S ⊆ {1} := by
      intro x hx
      rw [Finset.mem_singleton]
      have hxle := Finset.le_max' S x hx
      rcases hS.1 x hx with ⟨k, rfl⟩
      omega
    have hsumle : ∑ x ∈ S, x ≤ ∑ x ∈ ({1} : Finset ℕ), x :=
      Finset.sum_le_sum_of_subset hsub
    simp at hsumle
    omega
  let f : Finset ℕ → Finset ℕ := fun S =>
    if hne : S.Nonempty then
      if 1 ∈ S then
        insert (S.max' hne + t + 1) ((S.erase 1).erase (S.max' hne))
      else
        insert 1 (insert (S.max' hne + t - 1) (S.erase (S.max' hne)))
    else S
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_filter] at hS ⊢
    obtain ⟨hne, hM3⟩ := hmax3 S hS.1
    have hSdo := mem_DO.mp hS.1
    have hMmem : S.max' hne ∈ S := Finset.max'_mem S hne
    rcases htodd with ⟨kt, hkt⟩
    dsimp only [f]
    rw [dif_pos hne]
    split_ifs with h1
    · have hMne1 : S.max' hne ≠ 1 := by omega
      have hMmem' : S.max' hne ∈ S.erase 1 := Finset.mem_erase.mpr ⟨hMne1, hMmem⟩
      have hnotmem : S.max' hne + t + 1 ∉ (S.erase 1).erase (S.max' hne) := by
        intro hc
        have hle := Finset.le_max' S _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
        omega
      refine ⟨mem_DO.mpr ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases hSdo.1 _ hMmem with ⟨k, hk⟩
          exact ⟨k + kt + 1, by omega⟩
        · exact hSdo.1 x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx'))
      · rw [Finset.sum_insert hnotmem]
        have hs1 := Finset.sum_erase_add S (fun x => x) h1
        have hs2 := Finset.sum_erase_add (S.erase 1) (fun x => x) hMmem'
        omega
      · intro hc
        rcases Finset.mem_insert.mp hc with h | h
        · omega
        · exact hS.2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    · have hnotM : S.max' hne + t - 1 ∉ S.erase (S.max' hne) := by
        intro hc
        have hle := Finset.le_max' S _ (Finset.mem_of_mem_erase hc)
        omega
      have hnot1 : 1 ∉ insert (S.max' hne + t - 1) (S.erase (S.max' hne)) := by
        intro hc
        rcases Finset.mem_insert.mp hc with h | h
        · omega
        · exact h1 (Finset.mem_of_mem_erase h)
      refine ⟨mem_DO.mpr ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact odd_one
        · rcases Finset.mem_insert.mp hx' with rfl | hx''
          · rcases hSdo.1 _ hMmem with ⟨k, hk⟩
            exact ⟨k + kt, by omega⟩
          · exact hSdo.1 x (Finset.mem_of_mem_erase hx'')
      · rw [Finset.sum_insert hnot1, Finset.sum_insert hnotM]
        have hs := Finset.sum_erase_add S (fun x => x) hMmem
        omega
      · intro hc
        rcases Finset.mem_insert.mp hc with h | h
        · omega
        · rcases Finset.mem_insert.mp h with h' | h'
          · omega
          · exact hS.2 (Finset.mem_of_mem_erase h')
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
    obtain ⟨hne1, hM1_3⟩ := hmax3 S₁ hS₁.1
    obtain ⟨hne2, hM2_3⟩ := hmax3 S₂ hS₂.1
    dsimp only [f] at heq
    rw [dif_pos hne1, dif_pos hne2] at heq
    by_cases h1 : 1 ∈ S₁ <;> by_cases h2 : 1 ∈ S₂
    · simp only [h1, h2, ↓reduceIte] at heq
      have hmax_img : ∀ (S : Finset ℕ) (hne : S.Nonempty),
          (insert (S.max' hne + t + 1) ((S.erase 1).erase (S.max' hne))).max'
            (Finset.insert_nonempty _ _) = S.max' hne + t + 1 := by
        intro S hne
        apply le_antisymm
        · rw [Finset.max'_le_iff]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact le_rfl
          · have hle := Finset.le_max' S x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx'))
            omega
        · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
      have hMeq : S₁.max' hne1 + t + 1 = S₂.max' hne2 + t + 1 := by
        rw [← hmax_img S₁ hne1, ← hmax_img S₂ hne2]
        simp [heq]
      have hM : S₁.max' hne1 = S₂.max' hne2 := by omega
      have hnot1 : S₁.max' hne1 + t + 1 ∉ (S₁.erase 1).erase (S₁.max' hne1) := by
        intro hc
        have hle := Finset.le_max' S₁ _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
        omega
      have hnot2 : S₂.max' hne2 + t + 1 ∉ (S₂.erase 1).erase (S₂.max' hne2) := by
        intro hc
        have hle := Finset.le_max' S₂ _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
        omega
      have herase : (S₁.erase 1).erase (S₁.max' hne1) = (S₂.erase 1).erase (S₂.max' hne2) := by
        have := congrArg (fun T => T.erase (S₁.max' hne1 + t + 1)) heq
        rw [Finset.erase_insert hnot1, hMeq, Finset.erase_insert hnot2] at this
        exact this
      have hM1mem : S₁.max' hne1 ∈ S₁.erase 1 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.max'_mem S₁ hne1⟩
      have hM2mem : S₂.max' hne2 ∈ S₂.erase 1 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.max'_mem S₂ hne2⟩
      have he1 : S₁.erase 1 = S₂.erase 1 := by
        rw [← Finset.insert_erase hM1mem, ← Finset.insert_erase hM2mem, herase, hM]
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, he1]
    · simp only [h1, h2, ↓reduceIte] at heq
      have h1in : 1 ∈ insert (S₁.max' hne1 + t + 1) ((S₁.erase 1).erase (S₁.max' hne1)) := by
        rw [heq]; exact Finset.mem_insert_self 1 _
      rcases Finset.mem_insert.mp h1in with h | h
      · omega
      · exact absurd (Finset.mem_of_mem_erase h) (Finset.notMem_erase 1 S₁)
    · simp only [h1, h2, ↓reduceIte] at heq
      have h1in : 1 ∈ insert (S₂.max' hne2 + t + 1) ((S₂.erase 1).erase (S₂.max' hne2)) := by
        rw [← heq]; exact Finset.mem_insert_self 1 _
      rcases Finset.mem_insert.mp h1in with h | h
      · omega
      · exact absurd (Finset.mem_of_mem_erase h) (Finset.notMem_erase 1 S₂)
    · simp only [h1, h2, ↓reduceIte] at heq
      have hnot1a : 1 ∉ insert (S₁.max' hne1 + t - 1) (S₁.erase (S₁.max' hne1)) := by
        intro hc
        rcases Finset.mem_insert.mp hc with h | h
        · omega
        · exact h1 (Finset.mem_of_mem_erase h)
      have hnot2a : 1 ∉ insert (S₂.max' hne2 + t - 1) (S₂.erase (S₂.max' hne2)) := by
        intro hc
        rcases Finset.mem_insert.mp hc with h | h
        · omega
        · exact h2 (Finset.mem_of_mem_erase h)
      have heq1 : insert (S₁.max' hne1 + t - 1) (S₁.erase (S₁.max' hne1)) =
          insert (S₂.max' hne2 + t - 1) (S₂.erase (S₂.max' hne2)) := by
        have := congrArg (fun T => T.erase 1) heq
        rwa [Finset.erase_insert hnot1a, Finset.erase_insert hnot2a] at this
      have hmax_img : ∀ (S : Finset ℕ) (hne : S.Nonempty),
          (insert (S.max' hne + t - 1) (S.erase (S.max' hne))).max'
            (Finset.insert_nonempty _ _) = S.max' hne + t - 1 := by
        intro S hne
        apply le_antisymm
        · rw [Finset.max'_le_iff]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact le_rfl
          · have hle := Finset.le_max' S x (Finset.mem_of_mem_erase hx')
            omega
        · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
      have hMeq : S₁.max' hne1 + t - 1 = S₂.max' hne2 + t - 1 := by
        rw [← hmax_img S₁ hne1, ← hmax_img S₂ hne2]
        simp [heq1]
      have hM : S₁.max' hne1 = S₂.max' hne2 := by omega
      have hnot1b : S₁.max' hne1 + t - 1 ∉ S₁.erase (S₁.max' hne1) := by
        intro hc
        have hle := Finset.le_max' S₁ _ (Finset.mem_of_mem_erase hc)
        omega
      have hnot2b : S₂.max' hne2 + t - 1 ∉ S₂.erase (S₂.max' hne2) := by
        intro hc
        have hle := Finset.le_max' S₂ _ (Finset.mem_of_mem_erase hc)
        omega
      have herase : S₁.erase (S₁.max' hne1) = S₂.erase (S₂.max' hne2) := by
        have := congrArg (fun T => T.erase (S₁.max' hne1 + t - 1)) heq1
        rw [Finset.erase_insert hnot1b, hMeq, Finset.erase_insert hnot2b] at this
        exact this
      rw [← Finset.insert_erase (Finset.max'_mem S₁ hne1),
          ← Finset.insert_erase (Finset.max'_mem S₂ hne2), herase, hM]

/-- Lower bound `Nat.choose m r ≤ qStar n` whenever `(r + 1) * (2 * m + 3) ≤ n`. -/
lemma choose_le_qStar {r m n : ℕ} (hn : (r + 1) * (2 * m + 3) ≤ n) :
    Nat.choose m r ≤ qStar n := by
  unfold qStar
  rw [← Finset.card_range m, ← Finset.card_powersetCard r (Finset.range m)]
  let toU : Finset ℕ → Finset ℕ := fun T => T.image (fun i => 2 * i + 3)
  let f : Finset ℕ → Finset ℕ := fun T =>
    let U := toU T
    let s := ∑ x ∈ U, x
    if Odd (n - s) then insert (n - s) U else insert 1 (insert (n - 1 - s) U)
  have hU_bounds : ∀ T ∈ (Finset.range m).powersetCard r,
      (∀ x ∈ toU T, Odd x ∧ 3 ≤ x ∧ x ≤ 2 * m + 1) ∧ (∑ x ∈ toU T, x) ≤ r * (2 * m + 1) := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    have h1 : ∀ x ∈ toU T, Odd x ∧ 3 ≤ x ∧ x ≤ 2 * m + 1 := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨i, hi, rfl⟩
      have him : i < m := Finset.mem_range.mp (hT.1 hi)
      exact ⟨⟨i + 1, by omega⟩, by omega, by omega⟩
    refine ⟨h1, ?_⟩
    calc
      ∑ x ∈ toU T, x ≤ ∑ _x ∈ toU T, (2 * m + 1) :=
        Finset.sum_le_sum fun x hx => (h1 x hx).2.2
      _ = (toU T).card * (2 * m + 1) := by simp
      _ ≤ T.card * (2 * m + 1) := Nat.mul_le_mul_right _ Finset.card_image_le
      _ = r * (2 * m + 1) := by rw [hT.2]
  have hlarge : ∀ T ∈ (Finset.range m).powersetCard r,
      2 * m + 1 < n - 1 - ∑ x ∈ toU T, x := by
    intro T hT
    have hs := (hU_bounds T hT).2
    have hmul : r * (2 * m + 1) + (2 * m + 3) ≤ (r + 1) * (2 * m + 3) := by
      have : r * (2 * m + 1) ≤ r * (2 * m + 3) := Nat.mul_le_mul_left r (by omega)
      linarith
    omega
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro T hT
    rw [Finset.mem_coe] at hT ⊢
    rw [mem_DO]
    have hUb := hU_bounds T hT
    have hlg := hlarge T hT
    dsimp only [f]
    split_ifs with hodd
    · have hnot : n - ∑ x ∈ toU T, x ∉ toU T := by
        intro hc
        have := (hUb.1 _ hc).2.2
        omega
      constructor
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hodd
        · exact (hUb.1 x hx').1
      · rw [Finset.sum_insert hnot]
        omega
    · have hodd' : Odd (n - 1 - ∑ x ∈ toU T, x) := by
        have hev : Even (n - ∑ x ∈ toU T, x) := Nat.not_odd_iff_even.mp hodd
        rcases hev with ⟨k, hk⟩
        have hpos : 1 ≤ n - ∑ x ∈ toU T, x := by omega
        exact ⟨k - 1, by omega⟩
      have hnot1 : n - 1 - ∑ x ∈ toU T, x ∉ toU T := by
        intro hc
        have := (hUb.1 _ hc).2.2
        omega
      have hnot2 : 1 ∉ insert (n - 1 - ∑ x ∈ toU T, x) (toU T) := by
        intro hc
        rcases Finset.mem_insert.mp hc with h | h
        · omega
        · have := (hUb.1 1 h).2.1
          omega
      constructor
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact odd_one
        · rcases Finset.mem_insert.mp hx' with rfl | hx''
          · exact hodd'
          · exact (hUb.1 x hx'').1
      · rw [Finset.sum_insert hnot2, Finset.sum_insert hnot1]
        omega
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_coe] at hT₁ hT₂
    have hrec : ∀ T ∈ (Finset.range m).powersetCard r,
        (f T).filter (fun x => 3 ≤ x ∧ x ≤ 2 * m + 1) = toU T := by
      intro T hT
      have hUb := hU_bounds T hT
      have hlg := hlarge T hT
      ext x
      simp only [Finset.mem_filter]
      dsimp only [f]
      split_ifs
      · constructor
        · rintro ⟨hx, h3, hle⟩
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · omega
          · exact hx'
        · intro hx
          exact ⟨Finset.mem_insert_of_mem hx, (hUb.1 x hx).2.1, (hUb.1 x hx).2.2⟩
      · constructor
        · rintro ⟨hx, h3, hle⟩
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · omega
          · rcases Finset.mem_insert.mp hx' with rfl | hx''
            · omega
            · exact hx''
        · intro hx
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx),
            (hUb.1 x hx).2.1, (hUb.1 x hx).2.2⟩
    have hUeq : toU T₁ = toU T₂ := by
      rw [← hrec T₁ hT₁, ← hrec T₂ hT₂, heq]
    ext i
    have hinj : Function.Injective (fun j : ℕ => 2 * j + 3) := by
      intro a b hab; dsimp only at hab; omega
    constructor
    · intro hi
      have hmem : 2 * i + 3 ∈ toU T₂ := hUeq ▸ Finset.mem_image_of_mem _ hi
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hji⟩
      exact hinj hji ▸ hj
    · intro hi
      have hmem : 2 * i + 3 ∈ toU T₁ := hUeq.symm ▸ Finset.mem_image_of_mem _ hi
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hji⟩
      exact hinj hji ▸ hj

/-- `qStar n` grows faster than any polynomial `C * (n + 1)^K`. -/
lemma qStar_superpoly (C K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, C * (n + 1) ^ K ≤ qStar n := by
  let r := K + 1
  let A := 12 * r
  let N0 := max (24 * r + 24) (A * (r.factorial * C + 2 * r + 2) * A ^ K)
  refine ⟨N0, fun n hn => ?_⟩
  let m := n / (6 * r)
  have hrpos : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le K)
  have hn1 : 24 * r + 24 ≤ n := le_trans (le_max_left _ _) hn
  have hmr : (r + 1) * (2 * m + 3) ≤ n := by
    have hmle : 6 * r * m ≤ n := Nat.mul_div_le n (6 * r)
    have h4r : 2 * (r + 1) ≤ 4 * r := by omega
    have h1 : (r + 1) * (2 * m) ≤ 4 * r * m := by
      have : (r + 1) * (2 * m) = (2 * (r + 1)) * m := by ring
      rw [this]
      exact Nat.mul_le_mul_right m h4r
    have hm4 : 4 ≤ m := by
      have : 4 * (6 * r) ≤ n := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr this
    have h2 : 3 * (r + 1) ≤ 2 * r * m := by
      have : 2 * r * 4 ≤ 2 * r * m := Nat.mul_le_mul_left (2 * r) hm4
      omega
    have hexp : (r + 1) * (2 * m + 3) = (r + 1) * (2 * m) + 3 * (r + 1) := by ring
    have hsplit : 4 * r * m + 2 * r * m = 6 * r * m := by ring
    linarith
  have hch : Nat.choose m r ≤ qStar n := choose_le_qStar hmr
  have hfac_pos : 0 < r.factorial := Nat.factorial_pos r
  have hdesc : (m - r) ^ r ≤ m.descFactorial r := by
    rw [Nat.descFactorial_eq_prod_range]
    have hpow : (m - r) ^ r = ∏ _i ∈ Finset.range r, (m - r) := by simp
    rw [hpow]
    refine Finset.prod_le_prod' fun i hi => ?_
    have : i < r := Finset.mem_range.mp hi
    omega
  have hmul_ch : m.descFactorial r = r.factorial * Nat.choose m r := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  have hm_ge : 2 * r + 1 ≤ m := by
    have hN2 : A * (r.factorial * C + 2 * r + 2) * A ^ K ≤ n := le_trans (le_max_right _ _) hn
    have hA_pow : 1 ≤ A ^ K := Nat.one_le_pow _ _ (by omega)
    have h1 : A * (2 * r + 2) ≤ n := by
      calc A * (2 * r + 2) ≤ A * (r.factorial * C + 2 * r + 2) :=
            Nat.mul_le_mul_left A (by omega)
        _ ≤ A * (r.factorial * C + 2 * r + 2) * A ^ K :=
            Nat.le_mul_of_pos_right _ hA_pow
        _ ≤ n := hN2
    have h2 : (2 * r + 1) * (6 * r) ≤ n := by
      have : (2 * r + 1) * (6 * r) ≤ A * (2 * r + 2) := by
        dsimp only [A]; nlinarith
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h2
  have hAm : n + 1 ≤ A * (m - r) := by
    have hdm : 6 * r * m + n % (6 * r) = n := Nat.div_add_mod n (6 * r)
    have hmod : n % (6 * r) < 6 * r := Nat.mod_lt n (by omega)
    have hlt : n < 6 * r * (m + 1) := by nlinarith
    have h6r : 6 * r * (m + 1) ≤ A * (m - r) := by
      dsimp only [A]
      have : m + 1 ≤ 2 * (m - r) := by omega
      nlinarith
    omega
  have hbig : r.factorial * C * A ^ r ≤ n + 1 := by
    have hN2 : A * (r.factorial * C + 2 * r + 2) * A ^ K ≤ n := le_trans (le_max_right _ _) hn
    have hAr : A ^ r = A * A ^ K := by
      dsimp only [r]; rw [pow_succ']
    rw [hAr]
    calc r.factorial * C * (A * A ^ K)
        = A * (r.factorial * C) * A ^ K := by ring
      _ ≤ A * (r.factorial * C + 2 * r + 2) * A ^ K := by gcongr; omega
      _ ≤ n := hN2
      _ ≤ n + 1 := Nat.le_succ n
  have hkey : r.factorial * (C * (n + 1) ^ K) ≤ r.factorial * Nat.choose m r := by
    have hstep1 : (r.factorial * C * (n + 1) ^ K) * A ^ r ≤ (n + 1) ^ r := by
      have : (n + 1) ^ r = (n + 1) * (n + 1) ^ K := by
        dsimp only [r]; rw [pow_succ']
      rw [this]
      calc (r.factorial * C * (n + 1) ^ K) * A ^ r
          = (r.factorial * C * A ^ r) * (n + 1) ^ K := by ring
        _ ≤ (n + 1) * (n + 1) ^ K := Nat.mul_le_mul_right _ hbig
    have hstep2 : (n + 1) ^ r ≤ (m - r) ^ r * A ^ r := by
      rw [← mul_pow, mul_comm (m - r) A]
      exact Nat.pow_le_pow_left hAm r
    have hApos : 0 < A ^ r := pow_pos (by omega) r
    have hstep3 : r.factorial * C * (n + 1) ^ K ≤ (m - r) ^ r :=
      Nat.le_of_mul_le_mul_right (le_trans hstep1 hstep2) hApos
    calc r.factorial * (C * (n + 1) ^ K)
        = r.factorial * C * (n + 1) ^ K := by ring
      _ ≤ (m - r) ^ r := hstep3
      _ ≤ m.descFactorial r := hdesc
      _ = r.factorial * Nat.choose m r := hmul_ch
  exact le_trans (Nat.le_of_mul_le_mul_left hkey hfac_pos) hch

/-- Part-removal injection: total number of parts `≥ D` in `DO n` is at most `∑_{m ≤ n - D} qStar m`. -/
lemma sum_parts_ge_le_sum_qStar (D n : ℕ) (hDn : D ≤ n) :
    ∑ S ∈ DO n, (S.filter (fun p => D ≤ p)).card ≤ ∑ m ∈ Finset.range (n - D + 1), qStar m := by
  have hlhs : ∑ S ∈ DO n, (S.filter (fun p => D ≤ p)).card =
      ((DO n).sigma (fun S => S.filter (fun p => D ≤ p))).card := by
    simp [Finset.card_sigma]
  have hrhs : ∑ m ∈ Finset.range (n - D + 1), qStar m =
      ((Finset.range (n - D + 1)).sigma DO).card := by
    simp [qStar, Finset.card_sigma]
  rw [hlhs, hrhs]
  refine Finset.card_le_card_of_injOn
    (fun x : Σ _ : Finset ℕ, ℕ => (⟨n - x.2, x.1.erase x.2⟩ : Σ _ : ℕ, Finset ℕ)) ?_ ?_
  · rintro ⟨S, p⟩ hSp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hSp ⊢
    rw [mem_DO] at hSp ⊢
    have hple : p ≤ n := by
      have : p ≤ ∑ x ∈ S, x := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hSp.2.1
      omega
    refine ⟨by omega, fun x hx => hSp.1.1 x (Finset.mem_of_mem_erase hx), ?_⟩
    have hadd := Finset.sum_erase_add S (fun x => x) hSp.2.1
    omega
  · rintro ⟨S₁, p₁⟩ h1 ⟨S₂, p₂⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at h1 h2
    rw [mem_DO] at h1 h2
    have hp1le : p₁ ≤ n := by
      have : p₁ ≤ ∑ x ∈ S₁, x := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) h1.2.1
      omega
    have hp2le : p₂ ≤ n := by
      have : p₂ ≤ ∑ x ∈ S₂, x := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) h2.2.1
      omega
    have hsub : n - p₁ = n - p₂ := by simpa using congrArg Sigma.fst heq
    have hp : p₁ = p₂ := by omega
    subst hp
    have her : S₁.erase p₁ = S₂.erase p₁ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hS : S₁ = S₂ := by
      rw [← Finset.insert_erase h1.2.1, ← Finset.insert_erase h2.2.1, her]
    subst hS
    rfl

/-- Number of `S ∈ DO n` with fewer than `K` parts `≥ D` is at most `2^D * K * (n + 1)^K`. -/
lemma card_few_large_parts_le (D K n : ℕ) :
    ((DO n).filter (fun S => (S.filter (fun p => D ≤ p)).card < K)).card ≤
      2 ^ D * (K * (n + 1) ^ K) := by
  let Small := (Finset.range D).powerset
  let Large := (Finset.range K).biUnion (fun j => (Finset.range (n + 1)).powersetCard j)
  have hcardS : Small.card = 2 ^ D := by simp [Small]
  have hcardL : Large.card ≤ K * (n + 1) ^ K := by
    calc Large.card
        ≤ ∑ j ∈ Finset.range K, ((Finset.range (n + 1)).powersetCard j).card :=
          Finset.card_biUnion_le
      _ = ∑ j ∈ Finset.range K, Nat.choose (n + 1) j := by simp
      _ ≤ ∑ _j ∈ Finset.range K, (n + 1) ^ K := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j ≤ K := le_of_lt (Finset.mem_range.mp hj)
          have hch : Nat.choose (n + 1) j ≤ (n + 1) ^ j := by
            have h1 : Nat.choose (n + 1) j ≤ (n + 1).descFactorial j := by
              rw [Nat.descFactorial_eq_factorial_mul_choose]
              exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
            have h2 : (n + 1).descFactorial j ≤ (n + 1) ^ j := by
              rw [Nat.descFactorial_eq_prod_range]
              have hpow : (n + 1) ^ j = ∏ _i ∈ Finset.range j, (n + 1) := by simp
              rw [hpow]
              exact Finset.prod_le_prod' fun i _ => Nat.sub_le (n + 1) i
            exact le_trans h1 h2
          exact le_trans hch (Nat.pow_le_pow_right (Nat.succ_pos n) hjk)
      _ = K * (n + 1) ^ K := by simp
  calc ((DO n).filter (fun S => (S.filter (fun p => D ≤ p)).card < K)).card
      ≤ (Small ×ˢ Large).card := by
        refine Finset.card_le_card_of_injOn
          (fun S => (S.filter (fun p => p < D), S.filter (fun p => D ≤ p))) ?_ ?_
        · intro S hS
          rw [Finset.mem_coe, Finset.mem_filter] at hS
          rw [Finset.mem_coe, Finset.mem_product]
          have hSdo := mem_DO.mp hS.1
          constructor
          · rw [Finset.mem_powerset]
            intro x hx
            rw [Finset.mem_filter] at hx
            exact Finset.mem_range.mpr hx.2
          · rw [Finset.mem_biUnion]
            refine ⟨(S.filter (fun p => D ≤ p)).card, Finset.mem_range.mpr hS.2, ?_⟩
            rw [Finset.mem_powersetCard]
            refine ⟨?_, rfl⟩
            intro x hx
            rw [Finset.mem_filter] at hx
            rw [Finset.mem_range]
            have hle : x ≤ ∑ y ∈ S, y :=
              Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx.1
            omega
        · intro S₁ _ S₂ _ heq
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp only at h1 h2
          ext x
          by_cases hx : x < D
          · have : x ∈ S₁.filter (fun p => p < D) ↔ x ∈ S₂.filter (fun p => p < D) := by rw [h1]
            simpa [hx] using this
          · have hx' : D ≤ x := not_lt.mp hx
            have : x ∈ S₁.filter (fun p => D ≤ p) ↔ x ∈ S₂.filter (fun p => D ≤ p) := by rw [h2]
            simpa [hx'] using this
    _ = Small.card * Large.card := Finset.card_product _ _
    _ ≤ 2 ^ D * (K * (n + 1) ^ K) := by rw [hcardS]; exact Nat.mul_le_mul_left _ hcardL

/-- Helper: `qStar m ≤ qStar b` when `13 ≤ b` and `m ≤ b` (handling `m < 2` via `qStar 0 = qStar 1 = 1 ≤ qStar 3`). -/
lemma qStar_le_of_ge_13 {m b : ℕ} (hb : 13 ≤ b) (hmb : m ≤ b) : qStar m ≤ qStar b := by
  by_cases h2 : 2 ≤ m
  · exact qStar_mono_le h2 hmb
  · have hq1 : qStar m ≤ 1 := by
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl
      · rw [qStar_zero]
      · rw [qStar_one]
    have hq3 : 1 ≤ qStar 3 :=
      Finset.card_pos.mpr ⟨{3}, mem_DO.mpr ⟨by simp; exact ⟨1, rfl⟩, by simp⟩⟩
    exact le_trans hq1 (le_trans hq3 (qStar_mono_le (by omega) (by omega)))

/-- Step-`D` sum of `qStar (n - D * u)` dominates any constant multiple `M * qStar n`. -/
lemma sum_qStar_step_dominates (D M : ℕ) (hD : 1 ≤ D) :
    ∃ N : ℕ, ∀ n ≥ N, M * qStar n ≤ ∑ u ∈ Finset.Icc 1 ((n - 13) / D), qStar (n - D * u) := by
  let K := D * M + 1
  obtain ⟨N1, hN1⟩ := qStar_superpoly (2 ^ D * K ^ 2 + 15 * 2 ^ 16 + 10) K
  refine ⟨max N1 (2 * D + 20), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 * D + 20 ≤ n := le_trans (le_max_right _ _) hn
  have hstep : ∑ m ∈ Finset.Icc 2 (n - D), qStar m ≤
      D * (∑ u ∈ Finset.Icc 1 ((n - 13) / D), qStar (n - D * u)) + 15 * qStar 15 := by
    have hsplit : ∑ m ∈ Finset.Icc 2 (n - D), qStar m =
        ∑ m ∈ Finset.Icc 2 14, qStar m + ∑ m ∈ Finset.Icc 15 (n - D), qStar m := by
      have hdisj : Disjoint (Finset.Icc 2 14) (Finset.Icc 15 (n - D)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
      have hunion : Finset.Icc 2 (n - D) = Finset.Icc 2 14 ∪ Finset.Icc 15 (n - D) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hunion, Finset.sum_union hdisj]
    rw [hsplit]
    have hlow : ∑ m ∈ Finset.Icc 2 14, qStar m ≤ 15 * qStar 15 := by
      calc ∑ m ∈ Finset.Icc 2 14, qStar m
          ≤ ∑ _m ∈ Finset.Icc 2 14, qStar 15 :=
            Finset.sum_le_sum fun m hm =>
              qStar_mono_le (Finset.mem_Icc.mp hm).1 (by have := (Finset.mem_Icc.mp hm).2; omega)
        _ = (Finset.Icc 2 14).card * qStar 15 := by simp
        _ ≤ 15 * qStar 15 := by simp; omega
    have hhigh : ∑ m ∈ Finset.Icc 15 (n - D), qStar m ≤
        D * ∑ u ∈ Finset.Icc 1 ((n - 13) / D), qStar (n - D * u) := by
      have hcov : Finset.Icc 15 (n - D) ⊆
          (Finset.Icc 1 ((n - 13) / D) ×ˢ Finset.range D).image (fun p => n - D * p.1 - p.2) := by
        intro m hm
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hm ⊢
        let u := (n - m) / D
        let r := (n - m) % D
        refine ⟨(u, r), ⟨⟨?_, ?_⟩, Nat.mod_lt _ (by omega)⟩, ?_⟩
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        · exact Nat.div_le_div_right (by omega)
        · dsimp only
          have hdm : D * u + r = n - m := Nat.div_add_mod (n - m) D
          omega
      calc ∑ m ∈ Finset.Icc 15 (n - D), qStar m
          ≤ ∑ m ∈ (Finset.Icc 1 ((n - 13) / D) ×ˢ Finset.range D).image (fun p => n - D * p.1 - p.2),
              qStar m := Finset.sum_le_sum_of_subset hcov
        _ ≤ ∑ p ∈ Finset.Icc 1 ((n - 13) / D) ×ˢ Finset.range D, qStar (n - D * p.1 - p.2) :=
            Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
        _ ≤ ∑ p ∈ Finset.Icc 1 ((n - 13) / D) ×ˢ Finset.range D, qStar (n - D * p.1) := by
            refine Finset.sum_le_sum fun ⟨u, r⟩ hp => ?_
            simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
            dsimp only
            have hdu : D * u ≤ n - 13 := calc
              D * u ≤ D * ((n - 13) / D) := Nat.mul_le_mul_left D hp.1.2
              _ ≤ n - 13 := Nat.mul_div_le (n - 13) D
            exact qStar_le_of_ge_13 (by omega) (by omega)
        _ = D * ∑ u ∈ Finset.Icc 1 ((n - 13) / D), qStar (n - D * u) := by
            rw [Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => by simp [Finset.sum_const, Finset.card_range]
    omega
  have hpart := sum_parts_ge_le_sum_qStar D n (by omega)
  have hrange_split : ∑ m ∈ Finset.range (n - D + 1), qStar m ≤
      ∑ m ∈ Finset.Icc 2 (n - D), qStar m + 2 := by
    have hunion : Finset.range (n - D + 1) = ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 (n - D) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Icc]; omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 (n - D)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx1 hx2; omega
    rw [hunion, Finset.sum_union hdisj]
    have h01 : ∑ m ∈ ({0, 1} : Finset ℕ), qStar m = 2 := by
      rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), qStar_zero, qStar_one]
    omega
  have hbig_count : K * ((DO n).filter (fun S => K ≤ (S.filter (fun p => D ≤ p)).card)).card ≤
      ∑ S ∈ DO n, (S.filter (fun p => D ≤ p)).card := by
    calc K * ((DO n).filter (fun S => K ≤ (S.filter (fun p => D ≤ p)).card)).card
        = ∑ _S ∈ (DO n).filter (fun S => K ≤ (S.filter (fun p => D ≤ p)).card), K := by
          simp [mul_comm]
      _ ≤ ∑ S ∈ (DO n).filter (fun S => K ≤ (S.filter (fun p => D ≤ p)).card),
            (S.filter (fun p => D ≤ p)).card :=
          Finset.sum_le_sum fun S hS => (Finset.mem_filter.mp hS).2
      _ ≤ ∑ S ∈ DO n, (S.filter (fun p => D ≤ p)).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hcard_split :
      ((DO n).filter (fun S => (S.filter (fun p => D ≤ p)).card < K)).card +
      ((DO n).filter (fun S => K ≤ (S.filter (fun p => D ≤ p)).card)).card = qStar n := by
    have := Finset.card_filter_add_card_filter_not
      (s := DO n) (p := fun S => (S.filter (fun p => D ≤ p)).card < K)
    simpa [qStar, not_lt] using this
  have hfew := card_few_large_parts_le D K n
  have hsuper := hN1 n hn1
  have hq15 : qStar 15 ≤ 2 ^ 16 := by
    calc qStar 15 = (DO 15).card := rfl
      _ ≤ (Finset.range 16).powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ 16 := by simp
  have hpow1 : 1 ≤ (n + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hKfew : K * ((DO n).filter (fun S => (S.filter (fun p => D ≤ p)).card < K)).card +
      15 * qStar 15 + 2 ≤ qStar n := by
    have h1 : K * ((DO n).filter (fun S => (S.filter (fun p => D ≤ p)).card < K)).card ≤
        2 ^ D * K ^ 2 * (n + 1) ^ K := by
      calc K * ((DO n).filter (fun S => (S.filter (fun p => D ≤ p)).card < K)).card
          ≤ K * (2 ^ D * (K * (n + 1) ^ K)) := Nat.mul_le_mul_left K hfew
        _ = 2 ^ D * K ^ 2 * (n + 1) ^ K := by ring
    have h2 : 15 * qStar 15 + 2 ≤ (15 * 2 ^ 16 + 10) * (n + 1) ^ K := by
      have : 15 * qStar 15 + 2 ≤ 15 * 2 ^ 16 + 10 := by omega
      exact le_trans this (Nat.le_mul_of_pos_right _ hpow1)
    have h3 : 2 ^ D * K ^ 2 * (n + 1) ^ K + (15 * 2 ^ 16 + 10) * (n + 1) ^ K =
        (2 ^ D * K ^ 2 + 15 * 2 ^ 16 + 10) * (n + 1) ^ K := by ring
    omega
  have hDM : D * (M * qStar n) ≤ D * ∑ u ∈ Finset.Icc 1 ((n - 13) / D), qStar (n - D * u) := by
    have hmul : K * qStar n =
        K * ((DO n).filter (fun S => (S.filter (fun p => D ≤ p)).card < K)).card +
        K * ((DO n).filter (fun S => K ≤ (S.filter (fun p => D ≤ p)).card)).card := by
      rw [← mul_add, hcard_split]
    have hKeq : K * qStar n = D * (M * qStar n) + qStar n := by
      dsimp only [K]; ring
    omega
  exact Nat.le_of_mul_le_mul_left hDM (by omega)

/-! ### Section 3: The `12`-block upper bound on `bStar t n` and master bias theorem -/

/-- Periodic weights modulo 12 appearing in `∑_{p odd} (q*(n-p) - q*(n-2p) + q*(n-3p))`. -/
def w12 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | 3 => 2
  | 4 => 0
  | 5 => 1
  | 6 => -1
  | 7 => 1
  | 8 => 0
  | 9 => 2
  | 10 => -1
  | 11 => 1
  | _ => 0

lemma w12_eq_indicator (k : ℕ) :
    w12 (k % 12) =
      (if Odd k then 1 else 0) -
      (if k % 4 = 2 then 1 else 0) +
      (if k % 6 = 3 then 1 else 0) := by
  have hmod : k % 12 < 12 := Nat.mod_lt k (by decide)
  have hodd : Odd k ↔ k % 12 % 2 = 1 := by
    rw [Nat.odd_iff]; omega
  have h4 : k % 4 = 2 ↔ k % 12 % 4 = 2 := by omega
  have h6 : k % 6 = 3 ↔ k % 12 % 6 = 3 := by omega
  simp only [hodd, h4, h6]
  generalize k % 12 = r at hmod ⊢
  interval_cases r <;> decide

/-- Rewrite `∑_{p odd} (q*(n-p) - q*(n-2p) + q*(n-3p))` as `∑_{k=1}^n w12(k % 12) * q*(n-k)`. -/
lemma alternating_sum_eq_w12 (n : ℕ) :
    (∑ p ∈ (Finset.range (n + 1)).filter Odd,
      ((qStar (n - p) : ℤ) -
       (if 2 * p ≤ n then (qStar (n - 2 * p) : ℤ) else 0) +
       (if 3 * p ≤ n then (qStar (n - 3 * p) : ℤ) else 0))) =
    ∑ k ∈ Finset.Icc 1 n, w12 (k % 12) * (qStar (n - k) : ℤ) := by
  have h1 : (∑ p ∈ (Finset.range (n + 1)).filter Odd, (qStar (n - p) : ℤ)) =
      ∑ k ∈ Finset.Icc 1 n, if Odd k then (qStar (n - k) : ℤ) else 0 := by
    rw [← Finset.sum_filter]
    have hset : (Finset.range (n + 1)).filter Odd = (Finset.Icc 1 n).filter Odd := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨hk, hodd⟩
        rcases hodd with ⟨m, rfl⟩
        exact ⟨⟨by omega, by omega⟩, ⟨m, rfl⟩⟩
      · rintro ⟨⟨_, hk⟩, hodd⟩
        exact ⟨by omega, hodd⟩
    rw [hset]
  have h2 : (∑ p ∈ (Finset.range (n + 1)).filter Odd,
      if 2 * p ≤ n then (qStar (n - 2 * p) : ℤ) else 0) =
      ∑ k ∈ Finset.Icc 1 n, if k % 4 = 2 then (qStar (n - k) : ℤ) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => 2 * p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      rcases hp.1.2 with ⟨m, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro p₁ _ p₂ _ h; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢
      refine ⟨k / 2, ⟨⟨by omega, ⟨k / 4, by omega⟩⟩, by omega⟩, by omega⟩
    · intro p _; rfl
  have h3 : (∑ p ∈ (Finset.range (n + 1)).filter Odd,
      if 3 * p ≤ n then (qStar (n - 3 * p) : ℤ) else 0) =
      ∑ k ∈ Finset.Icc 1 n, if k % 6 = 3 then (qStar (n - k) : ℤ) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => 3 * p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      rcases hp.1.2 with ⟨m, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro p₁ _ p₂ _ h; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢
      refine ⟨k / 3, ⟨⟨by omega, ⟨k / 6, by omega⟩⟩, by omega⟩, by omega⟩
    · intro p _; rfl
  have hsplit : (∑ p ∈ (Finset.range (n + 1)).filter Odd,
      ((qStar (n - p) : ℤ) -
       (if 2 * p ≤ n then (qStar (n - 2 * p) : ℤ) else 0) +
       (if 3 * p ≤ n then (qStar (n - 3 * p) : ℤ) else 0))) =
      (∑ p ∈ (Finset.range (n + 1)).filter Odd, (qStar (n - p) : ℤ)) -
      (∑ p ∈ (Finset.range (n + 1)).filter Odd, if 2 * p ≤ n then (qStar (n - 2 * p) : ℤ) else 0) +
      (∑ p ∈ (Finset.range (n + 1)).filter Odd, if 3 * p ≤ n then (qStar (n - 3 * p) : ℤ) else 0) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit, h1, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [w12_eq_indicator k]
  split_ifs <;> ring

/-- Single `12`-block upper bound: whenever `12 * m + 13 ≤ n`, the block sum is `≤ 5 * qStar (n - 12 * m)`. -/
lemma block12_le {n m : ℕ} (hmn : 12 * m + 13 ≤ n) :
    (∑ r ∈ Finset.Icc 1 12, w12 ((12 * m + r) % 12) * (qStar (n - (12 * m + r)) : ℤ)) ≤
      5 * (qStar (n - 12 * m) : ℤ) := by
  have hmod : ∀ r, (12 * m + r) % 12 = r % 12 := fun r => by omega
  simp_rw [hmod]
  have hsum : (∑ r ∈ Finset.Icc 1 12, w12 (r % 12) * (qStar (n - (12 * m + r)) : ℤ)) =
      (qStar (n - (12 * m + 1)) : ℤ) -
      (qStar (n - (12 * m + 2)) : ℤ) +
      2 * (qStar (n - (12 * m + 3)) : ℤ) +
      (qStar (n - (12 * m + 5)) : ℤ) -
      (qStar (n - (12 * m + 6)) : ℤ) +
      (qStar (n - (12 * m + 7)) : ℤ) +
      2 * (qStar (n - (12 * m + 9)) : ℤ) -
      (qStar (n - (12 * m + 10)) : ℤ) +
      (qStar (n - (12 * m + 11)) : ℤ) := by
    have hIcc : Finset.Icc 1 12 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, w12, Nat.reduceMod]
    ring
  rw [hsum]
  have h23 : qStar (n - (12 * m + 3)) ≤ qStar (n - (12 * m + 2)) :=
    qStar_mono_le (by omega) (by omega)
  have h67 : qStar (n - (12 * m + 7)) ≤ qStar (n - (12 * m + 6)) :=
    qStar_mono_le (by omega) (by omega)
  have h1011 : qStar (n - (12 * m + 11)) ≤ qStar (n - (12 * m + 10)) :=
    qStar_mono_le (by omega) (by omega)
  have h1 : qStar (n - (12 * m + 1)) ≤ qStar (n - 12 * m) :=
    qStar_mono_le (by omega) (by omega)
  have h3 : qStar (n - (12 * m + 3)) ≤ qStar (n - 12 * m) :=
    qStar_mono_le (by omega) (by omega)
  have h5 : qStar (n - (12 * m + 5)) ≤ qStar (n - 12 * m) :=
    qStar_mono_le (by omega) (by omega)
  have h9 : qStar (n - (12 * m + 9)) ≤ qStar (n - 12 * m) :=
    qStar_mono_le (by omega) (by omega)
  omega

/-- Global `12t`-grouped upper bound on `bStar t n` for any `t ≥ 2` and `n ≥ 12 * t + 13`. -/
lemma bStar_upper_bound {t n : ℕ} (ht : 2 ≤ t) (hn : 12 * t + 13 ≤ n) :
    (bStar t n : ℤ) ≤
      5 * (t : ℤ) * (∑ u ∈ Finset.Icc 1 ((n - 13) / (12 * t)), (qStar (n - 12 * t * u) : ℤ)) +
      5 * ((t : ℤ) + 1) * (qStar n : ℤ) + 2 ^ 18 := by
  have hb1 : (bStar t n : ℤ) ≤ ∑ k ∈ Finset.Icc 1 n, w12 (k % 12) * (qStar (n - k) : ℤ) := by
    calc (bStar t n : ℤ)
        ≤ ((∑ S ∈ DO n, S.card : ℕ) : ℤ) := Int.ofNat_le.mpr (bStar_le_sum_card t n)
      _ = ∑ p ∈ (Finset.range (n + 1)).filter Odd, (qStarExcl p (n - p) : ℤ) := by
          rw [sum_card_DO_eq, Nat.cast_sum]
      _ ≤ ∑ p ∈ (Finset.range (n + 1)).filter Odd,
            ((qStar (n - p) : ℤ) -
             (if 2 * p ≤ n then (qStar (n - 2 * p) : ℤ) else 0) +
             (if 3 * p ≤ n then (qStar (n - 3 * p) : ℤ) else 0)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hple : p ≤ n := by
            have := (Finset.mem_filter.mp hp).1
            rw [Finset.mem_range] at this
            omega
          have hodd : Odd p := (Finset.mem_filter.mp hp).2
          have h := qStarExcl_le_alternating (n := n) hodd
          simpa [hple] using h
      _ = ∑ k ∈ Finset.Icc 1 n, w12 (k % 12) * (qStar (n - k) : ℤ) := alternating_sum_eq_w12 n
  let M := (n - 13) / 12 + 1
  have h12M : 12 * M ≤ n := by
    have : 12 * ((n - 13) / 12) ≤ n - 13 := Nat.mul_div_le (n - 13) 12
    dsimp only [M]; omega
  have htail_len : n - 12 * M ≤ 12 := by
    have hdm : 12 * ((n - 13) / 12) + (n - 13) % 12 = n - 13 := Nat.div_add_mod (n - 13) 12
    have hmod : (n - 13) % 12 < 12 := Nat.mod_lt (n - 13) (by decide)
    dsimp only [M]; omega
  have hsplit : ∑ k ∈ Finset.Icc 1 n, w12 (k % 12) * (qStar (n - k) : ℤ) =
      (∑ k ∈ Finset.Icc 1 (12 * M), w12 (k % 12) * (qStar (n - k) : ℤ)) +
      (∑ k ∈ Finset.Icc (12 * M + 1) n, w12 (k % 12) * (qStar (n - k) : ℤ)) := by
    have hunion : Finset.Icc 1 n = Finset.Icc 1 (12 * M) ∪ Finset.Icc (12 * M + 1) n := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (12 * M)) (Finset.Icc (12 * M + 1) n) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
  have htail : ∑ k ∈ Finset.Icc (12 * M + 1) n, w12 (k % 12) * (qStar (n - k) : ℤ) ≤ 2 ^ 18 := by
    have hwle : ∀ k, w12 (k % 12) ≤ 2 := fun k => by
      have hmod : k % 12 < 12 := Nat.mod_lt k (by decide)
      generalize k % 12 = r at hmod ⊢
      interval_cases r <;> decide
    have hqle : ∀ m ≤ 12, (qStar m : ℤ) ≤ 2 ^ 13 := fun m hm => by
      have hnat : qStar m ≤ 2 ^ 13 := calc
        qStar m = (DO m).card := rfl
        _ ≤ (Finset.range (m + 1)).powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ (m + 1) := by simp
        _ ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast hnat
    calc ∑ k ∈ Finset.Icc (12 * M + 1) n, w12 (k % 12) * (qStar (n - k) : ℤ)
        ≤ ∑ _k ∈ Finset.Icc (12 * M + 1) n, (2 * 2 ^ 13 : ℤ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have h1 : w12 (k % 12) ≤ 2 := hwle k
          have h2 : (qStar (n - k) : ℤ) ≤ 2 ^ 13 := hqle (n - k) (by have := (Finset.mem_Icc.mp hk).1; omega)
          have h3 : (0 : ℤ) ≤ qStar (n - k) := Nat.cast_nonneg _
          nlinarith
      _ = ((Finset.Icc (12 * M + 1) n).card : ℤ) * (2 * 2 ^ 13) := by simp
      _ ≤ 12 * (2 * 2 ^ 13) := by
          have hc : (Finset.Icc (12 * M + 1) n).card ≤ 12 := by simp; omega
          have : ((Finset.Icc (12 * M + 1) n).card : ℤ) ≤ 12 := by exact_mod_cast hc
          nlinarith
      _ ≤ 2 ^ 18 := by norm_num
  have hblocks : ∑ k ∈ Finset.Icc 1 (12 * M), w12 (k % 12) * (qStar (n - k) : ℤ) =
      ∑ m ∈ Finset.range M, ∑ r ∈ Finset.Icc 1 12,
        w12 ((12 * m + r) % 12) * (qStar (n - (12 * m + r)) : ℤ) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun k _ => ((k - 1) / 12, (k - 1) % 12 + 1)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc, Finset.mem_product, Finset.mem_range] at hk ⊢
      exact ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega), by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc] at hk₁ hk₂
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      omega
    · rintro ⟨m, r⟩ hmr
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hmr ⊢
      refine ⟨12 * m + r, ⟨by omega, by omega⟩, ?_⟩
      ext <;> dsimp only <;> omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hkeq : 12 * ((k - 1) / 12) + ((k - 1) % 12 + 1) = k := by omega
      rw [hkeq]
  have hblocks_le : ∑ m ∈ Finset.range M, ∑ r ∈ Finset.Icc 1 12,
      w12 ((12 * m + r) % 12) * (qStar (n - (12 * m + r)) : ℤ) ≤
      ∑ m ∈ Finset.range M, 5 * (qStar (n - 12 * m) : ℤ) := by
    refine Finset.sum_le_sum fun m hm => block12_le ?_
    have hm' : m < M := Finset.mem_range.mp hm
    have hmul : 12 * ((n - 13) / 12) ≤ n - 13 := Nat.mul_div_le (n - 13) 12
    dsimp only [M] at hm'
    omega
  let U := (n - 13) / (12 * t)
  have htM : t + 1 ≤ M := by
    have : 12 * t ≤ n - 13 := by omega
    have hdiv : t ≤ (n - 13) / 12 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    dsimp only [M]; omega
  have hgroup : ∑ m ∈ Finset.range M, 5 * (qStar (n - 12 * m) : ℤ) ≤
      5 * (t : ℤ) * (∑ u ∈ Finset.Icc 1 U, (qStar (n - 12 * t * u) : ℤ)) +
      5 * ((t : ℤ) + 1) * (qStar n : ℤ) := by
    have hsplitM : Finset.range M = Finset.range (t + 1) ∪ Finset.Ico (t + 1) M := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisjM : Disjoint (Finset.range (t + 1)) (Finset.Ico (t + 1) M) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hpart1 : ∑ m ∈ Finset.range (t + 1), 5 * (qStar (n - 12 * m) : ℤ) ≤
        5 * ((t : ℤ) + 1) * (qStar n : ℤ) := by
      calc ∑ m ∈ Finset.range (t + 1), 5 * (qStar (n - 12 * m) : ℤ)
          ≤ ∑ _m ∈ Finset.range (t + 1), 5 * (qStar n : ℤ) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm' : m ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            have hle : qStar (n - 12 * m) ≤ qStar n :=
              qStar_mono_le (by omega) (by omega)
            have : (qStar (n - 12 * m) : ℤ) ≤ qStar n := by exact_mod_cast hle
            linarith
        _ = ((t + 1 : ℕ) : ℤ) * (5 * (qStar n : ℤ)) := by simp
        _ = 5 * ((t : ℤ) + 1) * (qStar n : ℤ) := by push_cast; ring
    have hpart2 : ∑ m ∈ Finset.Ico (t + 1) M, 5 * (qStar (n - 12 * m) : ℤ) ≤
        5 * (t : ℤ) * (∑ u ∈ Finset.Icc 1 U, (qStar (n - 12 * t * u) : ℤ)) := by
      have hcov : Finset.Ico (t + 1) M ⊆
          (Finset.Icc 1 U ×ˢ Finset.range t).image (fun p => t * p.1 + p.2 + 1) := by
        intro m hm
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_range] at hm ⊢
        let u := (m - 1) / t
        let r := (m - 1) % t
        refine ⟨(u, r), ⟨⟨?_, ?_⟩, Nat.mod_lt _ (by omega)⟩, ?_⟩
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        · have h1 : t * u ≤ m - 1 := Nat.mul_div_le (m - 1) t
          have h2 : m - 1 ≤ (n - 13) / 12 := by dsimp only [M] at hm; omega
          have h3 : 12 * (t * u) ≤ 12 * ((n - 13) / 12) := Nat.mul_le_mul_left 12 (le_trans h1 h2)
          have h4 : 12 * ((n - 13) / 12) ≤ n - 13 := Nat.mul_div_le (n - 13) 12
          have h5 : u * (12 * t) ≤ n - 13 := by linarith
          exact (Nat.le_div_iff_mul_le (by omega)).mpr h5
        · dsimp only
          have hdm : t * u + r = m - 1 := Nat.div_add_mod (m - 1) t
          omega
      calc ∑ m ∈ Finset.Ico (t + 1) M, 5 * (qStar (n - 12 * m) : ℤ)
          ≤ ∑ m ∈ (Finset.Icc 1 U ×ˢ Finset.range t).image (fun p => t * p.1 + p.2 + 1),
              5 * (qStar (n - 12 * m) : ℤ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
        _ ≤ ∑ p ∈ Finset.Icc 1 U ×ˢ Finset.range t, 5 * (qStar (n - 12 * (t * p.1 + p.2 + 1)) : ℤ) :=
            Finset.sum_image_le_of_nonneg fun _ _ => by positivity
        _ ≤ ∑ p ∈ Finset.Icc 1 U ×ˢ Finset.range t, 5 * (qStar (n - 12 * t * p.1) : ℤ) := by
            refine Finset.sum_le_sum fun ⟨u, r⟩ hp => ?_
            simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
            have hdu : 12 * t * u ≤ n - 13 := calc
              12 * t * u ≤ 12 * t * U := Nat.mul_le_mul_left (12 * t) hp.1.2
              _ ≤ n - 13 := Nat.mul_div_le (n - 13) (12 * t)
            have hsub : n - 12 * (t * u + r + 1) ≤ n - 12 * t * u := by
              have : 12 * t * u ≤ 12 * (t * u + r + 1) := by ring_nf; omega
              exact Nat.sub_le_sub_left this n
            have hle : qStar (n - 12 * (t * u + r + 1)) ≤ qStar (n - 12 * t * u) :=
              qStar_le_of_ge_13 (by omega) hsub
            have : (qStar (n - 12 * (t * u + r + 1)) : ℤ) ≤ qStar (n - 12 * t * u) := by
              exact_mod_cast hle
            linarith
        _ = 5 * (t : ℤ) * (∑ u ∈ Finset.Icc 1 U, (qStar (n - 12 * t * u) : ℤ)) := by
            rw [Finset.sum_product]
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => by ring
    rw [hsplitM, Finset.sum_union hdisjM]
    linarith
  linarith

/-- Lower bound comparing `t * ∑_{j=1}^{n/(2t)} q*(n - 2tj)` to `6 * t * ∑_{u=1}^{(n-13)/(12t)} q*(n - 12tu)`. -/
lemma six_times_step_le_aStar_sum {t n : ℕ} (ht : 2 ≤ t) :
    6 * t * (∑ u ∈ Finset.Icc 1 ((n - 13) / (12 * t)), qStar (n - 12 * t * u)) ≤
      t * (∑ j ∈ Finset.Icc 1 (n / (2 * t)), qStar (n - 2 * t * j)) := by
  let U := (n - 13) / (12 * t)
  let g : ℕ × ℕ → ℕ := fun p => 6 * (p.1 - 1) + p.2 + 1
  have h1 : 6 * (∑ u ∈ Finset.Icc 1 U, qStar (n - 12 * t * u)) ≤
      ∑ j ∈ Finset.Icc 1 (n / (2 * t)), qStar (n - 2 * t * j) := by
    have hinj : ∀ p ∈ Finset.Icc 1 U ×ˢ Finset.range 6,
        g p ∈ Finset.Icc 1 (n / (2 * t)) := by
      rintro ⟨u, r⟩ hp
      simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp ⊢
      dsimp only [g]
      refine ⟨by omega, ?_⟩
      have hdu : 12 * t * u ≤ n - 13 := calc
        12 * t * u ≤ 12 * t * U := Nat.mul_le_mul_left (12 * t) hp.1.2
        _ ≤ n - 13 := Nat.mul_div_le (n - 13) (12 * t)
      have hmul : (6 * (u - 1) + r + 1) * (2 * t) ≤ 12 * t * u := by
        have : 6 * (u - 1) + r + 1 ≤ 6 * u := by omega
        calc (6 * (u - 1) + r + 1) * (2 * t) ≤ (6 * u) * (2 * t) := Nat.mul_le_mul_right (2 * t) this
          _ = 12 * t * u := by ring
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hmap_inj : Set.InjOn g ↑(Finset.Icc 1 U ×ˢ Finset.range 6) := by
      rintro ⟨u₁, r₁⟩ h1 ⟨u₂, r₂⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at h1 h2
      dsimp only [g] at heq
      ext <;> dsimp only <;> omega
    calc 6 * (∑ u ∈ Finset.Icc 1 U, qStar (n - 12 * t * u))
        = ∑ p ∈ Finset.Icc 1 U ×ˢ Finset.range 6, qStar (n - 12 * t * p.1) := by
          rw [Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by simp [Finset.sum_const, Finset.card_range]
      _ ≤ ∑ p ∈ Finset.Icc 1 U ×ˢ Finset.range 6, qStar (n - 2 * t * g p) := by
          refine Finset.sum_le_sum fun ⟨u, r⟩ hp => ?_
          simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
          dsimp only [g]
          have h13 : 13 ≤ n := by
            by_contra hlt
            have hU0 : U = 0 := by
              dsimp only [U]
              rw [Nat.sub_eq_zero_of_le (by omega)]
              simp
            omega
          have hdu : 12 * t * u ≤ n - 13 := calc
            12 * t * u ≤ 12 * t * U := Nat.mul_le_mul_left (12 * t) hp.1.2
            _ ≤ n - 13 := Nat.mul_div_le (n - 13) (12 * t)
          have hmul : 2 * t * (6 * (u - 1) + r + 1) ≤ 12 * t * u := by
            have : 6 * (u - 1) + r + 1 ≤ 6 * u := by omega
            calc 2 * t * (6 * (u - 1) + r + 1) ≤ 2 * t * (6 * u) := Nat.mul_le_mul_left (2 * t) this
              _ = 12 * t * u := by ring
          exact qStar_mono_le (by omega) (by omega)
      _ = ∑ j ∈ (Finset.Icc 1 U ×ˢ Finset.range 6).image g, qStar (n - 2 * t * j) :=
          (Finset.sum_image (f := fun j => qStar (n - 2 * t * j)) hmap_inj).symm
      _ ≤ ∑ j ∈ Finset.Icc 1 (n / (2 * t)), qStar (n - 2 * t * j) :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hinj)
  calc 6 * t * (∑ u ∈ Finset.Icc 1 U, qStar (n - 12 * t * u))
      = t * (6 * (∑ u ∈ Finset.Icc 1 U, qStar (n - 12 * t * u))) := by ring
    _ ≤ t * (∑ j ∈ Finset.Icc 1 (n / (2 * t)), qStar (n - 2 * t * j)) := Nat.mul_le_mul_left t h1

/-- Master bias deduction: once `aStar t n + 1 ≥ t * ∑_{j=1}^{n/(2t)} qStar (n - 2tj)`,
    Conjecture 7.2 holds for `t`. -/
lemma bias_of_aStar_lower_bound {t : ℕ} (ht : 2 ≤ t)
    (ha : ∀ n : ℕ, t * (∑ j ∈ Finset.Icc 1 (n / (2 * t)), qStar (n - 2 * t * j)) ≤ aStar t n + 1) :
    (∃ N : ℕ, ∀ n : ℕ, N < n → bStar t n ≤ aStar t n) ∧
    Filter.Tendsto (fun n : ℕ => (aStar t n : ℤ) - (bStar t n : ℤ))
      Filter.atTop Filter.atTop := by
  obtain ⟨N1, hN1⟩ := sum_qStar_step_dominates (12 * t) (6 * (t + 1)) (by omega)
  have hdiff : ∀ n ≥ max N1 (12 * t + 13),
      (qStar n : ℤ) - (2 ^ 18 + 1) ≤ (aStar t n : ℤ) - (bStar t n : ℤ) := by
    intro n hn
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 12 * t + 13 ≤ n := le_trans (le_max_right _ _) hn
    have hb := bStar_upper_bound ht hn2
    have h6 : (6 * t * ∑ u ∈ Finset.Icc 1 ((n - 13) / (12 * t)), qStar (n - 12 * t * u) : ℤ) ≤
        (aStar t n : ℤ) + 1 := by
      have hnat := le_trans (six_times_step_le_aStar_sum (n := n) ht) (ha n)
      exact_mod_cast hnat
    have hdom : (6 * (t + 1) * qStar n : ℤ) ≤
        ∑ u ∈ Finset.Icc 1 ((n - 13) / (12 * t)), (qStar (n - 12 * t * u) : ℤ) := by
      have hnat := hN1 n hn1
      exact_mod_cast hnat
    have htZ : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
    have hq0 : (0 : ℤ) ≤ (qStar n : ℤ) := Nat.cast_nonneg _
    push_cast at h6 hdom
    nlinarith
  have htend : Filter.Tendsto (fun n : ℕ => (aStar t n : ℤ) - (bStar t n : ℤ))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    let C : ℕ := B.toNat + 2 ^ 18 + 2
    obtain ⟨N2, hN2⟩ := qStar_superpoly C 0
    refine ⟨max (max N1 (12 * t + 13)) N2, fun n hn => ?_⟩
    have h1 := hdiff n (le_trans (le_max_left _ _) hn)
    have h2 : C ≤ qStar n := by simpa using hN2 n (le_trans (le_max_right _ _) hn)
    have h2Z : (C : ℤ) ≤ (qStar n : ℤ) := by exact_mod_cast h2
    have hB : B ≤ (B.toNat : ℤ) := Int.self_le_toNat B
    dsimp only [C] at h2Z
    push_cast at h2Z
    linarith
  refine ⟨?_, htend⟩
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨N, hN⟩ := htend 0
  refine ⟨N, fun n hn => ?_⟩
  have h0 : 0 ≤ (aStar t n : ℤ) - (bStar t n : ℤ) := hN n (le_of_lt hn)
  omega


/-! #### 4.1. Maya diagrams `(pos, neg) : Finset ℕ × Finset ℕ` and bijection with `YoungDiagram` -/

/-- Membership predicate of a Maya diagram `M = (pos, neg)` at integer `z : ℤ`. -/
def mayaMem (M : Finset ℕ × Finset ℕ) (z : ℤ) : Prop :=
  if 0 ≤ z then z.toNat ∈ M.1 else (-1 - z).toNat ∉ M.2

instance (M : Finset ℕ × Finset ℕ) (z : ℤ) : Decidable (mayaMem M z) := by
  unfold mayaMem; infer_instance

/-- Weight (partition size when charge = 0) of a Maya diagram `M = (pos, neg)`. -/
def mayaWeight (M : Finset ℕ × Finset ℕ) : ℕ :=
  (∑ x ∈ M.1, x) + (∑ k ∈ M.2, (k + 1))

/-- Charge of a Maya diagram `M = (pos, neg)`. -/
def mayaCharge (M : Finset ℕ × Finset ℕ) : ℤ :=
  (M.1.card : ℤ) - (M.2.card : ℤ)

lemma mayaMem_ext {M₁ M₂ : Finset ℕ × Finset ℕ}
    (h : ∀ z : ℤ, mayaMem M₁ z ↔ mayaMem M₂ z) : M₁ = M₂ := by
  rcases M₁ with ⟨p₁, n₁⟩
  rcases M₂ with ⟨p₂, n₂⟩
  ext x
  · have hx := h (x : ℤ)
    simpa [mayaMem] using hx
  · have hx := h (-1 - (x : ℤ))
    have hneg : ¬ (0 : ℤ) ≤ -1 - (x : ℤ) := by omega
    have hto : (-1 - (-1 - (x : ℤ))).toNat = x := by omega
    simp only [mayaMem, hneg, ↓reduceIte, hto, not_iff_not] at hx
    exact hx

lemma mayaMem_swap (M : Finset ℕ × Finset ℕ) (z : ℤ) :
    mayaMem M.swap z ↔ ¬ mayaMem M (-1 - z) := by
  rcases M with ⟨p, n⟩
  unfold mayaMem
  by_cases hz : 0 ≤ z
  · have hneg : ¬ (0 : ℤ) ≤ -1 - z := by omega
    have hto : (-1 - (-1 - z)).toNat = z.toNat := by omega
    simp only [Prod.swap_prod_mk, hz, hneg, ↓reduceIte, hto, not_not]
  · have hpos : (0 : ℤ) ≤ -1 - z := by omega
    simp only [Prod.swap_prod_mk, hz, hpos, ↓reduceIte]

/-- Row edge sequence `i ↦ rowLen i - i - 1` of a Young diagram. -/
def rowEdge (μ : YoungDiagram) (i : ℕ) : ℤ := (μ.rowLen i : ℤ) - (i : ℤ) - 1

/-- Column edge sequence `j ↦ j - colLen j` of a Young diagram. -/
def colEdge (μ : YoungDiagram) (j : ℕ) : ℤ := (j : ℤ) - (μ.colLen j : ℤ)

lemma rowEdge_strictAnti (μ : YoungDiagram) : StrictAnti (rowEdge μ) := by
  intro i₁ i₂ hlt
  have hanti : μ.rowLen i₂ ≤ μ.rowLen i₁ := μ.rowLen_anti i₁ i₂ (le_of_lt hlt)
  unfold rowEdge; omega

lemma colEdge_strictMono (μ : YoungDiagram) : StrictMono (colEdge μ) := by
  intro j₁ j₂ hlt
  have hanti : μ.colLen j₂ ≤ μ.colLen j₁ := μ.colLen_anti j₁ j₂ (le_of_lt hlt)
  unfold colEdge; omega

lemma mem_yd_iff_colEdge_lt_rowEdge (μ : YoungDiagram) (i j : ℕ) :
    (i, j) ∈ μ ↔ colEdge μ j < rowEdge μ i := by
  unfold colEdge rowEdge
  constructor
  · intro hij
    have h1 : j < μ.rowLen i := (YoungDiagram.mem_iff_lt_rowLen).mp hij
    have h2 : i < μ.colLen j := (YoungDiagram.mem_iff_lt_colLen).mp hij
    omega
  · intro hlt
    by_contra hnot
    have h1 : μ.rowLen i ≤ j := not_lt.mp (fun h => hnot ((YoungDiagram.mem_iff_lt_rowLen).mpr h))
    have h2 : μ.colLen j ≤ i := not_lt.mp (fun h => hnot ((YoungDiagram.mem_iff_lt_colLen).mpr h))
    omega

lemma rowEdge_ne_colEdge (μ : YoungDiagram) (i j : ℕ) : rowEdge μ i ≠ colEdge μ j := by
  by_cases h : (i, j) ∈ μ
  · have := (mem_yd_iff_colEdge_lt_rowEdge μ i j).mp h; omega
  · have h1 : μ.rowLen i ≤ j := not_lt.mp (fun hc => h ((YoungDiagram.mem_iff_lt_rowLen).mpr hc))
    have h2 : μ.colLen j ≤ i := not_lt.mp (fun hc => h ((YoungDiagram.mem_iff_lt_colLen).mpr hc))
    unfold rowEdge colEdge; omega

lemma rowEdge_or_colEdge (μ : YoungDiagram) (z : ℤ) :
    (∃ i : ℕ, rowEdge μ i = z) ∨ (∃ j : ℕ, colEdge μ j = z) := by
  by_cases hex : ∃ i : ℕ, rowEdge μ i = z
  · exact Or.inl hex
  · right
    have hex_lt : ∃ i : ℕ, rowEdge μ i < z := by
      refine ⟨(μ.rowLen 0 : ℕ) + (-z).toNat + 2, ?_⟩
      have hle : μ.rowLen ((μ.rowLen 0 : ℕ) + (-z).toNat + 2) ≤ μ.rowLen 0 :=
        μ.rowLen_anti 0 _ (Nat.zero_le _)
      unfold rowEdge; omega
    classical
    let i0 := Nat.find hex_lt
    have hi0_lt : rowEdge μ i0 < z := Nat.find_spec hex_lt
    have hi0_le : (μ.rowLen i0 : ℤ) ≤ z + (i0 : ℤ) := by
      unfold rowEdge at hi0_lt; omega
    have hz_nonneg : 0 ≤ z + (i0 : ℤ) := by omega
    let j : ℕ := (z + (i0 : ℤ)).toNat
    have hj_eq : (j : ℤ) = z + (i0 : ℤ) := Int.toNat_of_nonneg hz_nonneg
    have hcol_eq : μ.colLen j = i0 := by
      apply le_antisymm
      · by_contra hgt
        have hlt : i0 < μ.colLen j := not_le.mp hgt
        have hmem : (i0, j) ∈ μ := (YoungDiagram.mem_iff_lt_colLen).mpr hlt
        have hjlt : j < μ.rowLen i0 := (YoungDiagram.mem_iff_lt_rowLen).mp hmem
        omega
      · cases hi0 : i0 with
        | zero => exact Nat.zero_le _
        | succ k =>
          have hk_not : ¬ rowEdge μ k < z := Nat.find_min hex_lt (by omega)
          have hk_ne : rowEdge μ k ≠ z := fun h => hex ⟨k, h⟩
          have hk_gt : z < rowEdge μ k := by omega
          have hjlt : j < μ.rowLen k := by
            unfold rowEdge at hk_gt; omega
          have hmem : (k, j) ∈ μ := (YoungDiagram.mem_iff_lt_rowLen).mpr hjlt
          have hcol : k < μ.colLen j := (YoungDiagram.mem_iff_lt_colLen).mp hmem
          omega
    refine ⟨j, ?_⟩
    unfold colEdge
    omega

/-- Frobenius arm set `pos(μ)` of a Young diagram. -/
def ydPos (μ : YoungDiagram) : Finset ℕ :=
  ((Finset.range (μ.colLen 0)).filter (fun i => i < μ.rowLen i)).image (fun i => μ.rowLen i - 1 - i)

/-- Frobenius leg set `neg(μ)` of a Young diagram. -/
def ydNeg (μ : YoungDiagram) : Finset ℕ :=
  ((Finset.range (μ.rowLen 0)).filter (fun j => j < μ.colLen j)).image (fun j => μ.colLen j - 1 - j)

/-- The charge-0 Maya diagram associated to a Young diagram `μ`. -/
def ydToMaya (μ : YoungDiagram) : Finset ℕ × Finset ℕ := (ydPos μ, ydNeg μ)

lemma ydPos_eq_colLen_filter (μ : YoungDiagram) :
    (Finset.range (μ.colLen 0)).filter (fun i => i < μ.rowLen i) =
    (Finset.range (μ.rowLen 0)).filter (fun j => j < μ.colLen j) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hi⟩
    have hmem : (i, i) ∈ μ := (YoungDiagram.mem_iff_lt_rowLen).mpr hi
    have hcol : i < μ.colLen i := (YoungDiagram.mem_iff_lt_colLen).mp hmem
    have hrow0 : i < μ.rowLen 0 := lt_of_lt_of_le hi (μ.rowLen_anti 0 i (Nat.zero_le i))
    exact ⟨hrow0, hcol⟩
  · rintro ⟨_, hi⟩
    have hmem : (i, i) ∈ μ := (YoungDiagram.mem_iff_lt_colLen).mpr hi
    have hrow : i < μ.rowLen i := (YoungDiagram.mem_iff_lt_rowLen).mp hmem
    have hcol0 : i < μ.colLen 0 := lt_of_lt_of_le hi (μ.colLen_anti 0 i (Nat.zero_le i))
    exact ⟨hcol0, hrow⟩

lemma ydToMaya_charge_zero (μ : YoungDiagram) : (ydToMaya μ).1.card = (ydToMaya μ).2.card := by
  dsimp only [ydToMaya, ydPos, ydNeg]
  rw [Finset.card_image_of_injOn, Finset.card_image_of_injOn, ydPos_eq_colLen_filter]
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
    dsimp only at heq
    have h1 := hj₁.2; have h2 := hj₂.2
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have := μ.colLen_anti j₁ j₂ (le_of_lt hlt); omega
    · rfl
    · have := μ.colLen_anti j₂ j₁ (le_of_lt hgt); omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
    dsimp only at heq
    have h1 := hi₁.2; have h2 := hi₂.2
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := μ.rowLen_anti i₁ i₂ (le_of_lt hlt); omega
    · rfl
    · have := μ.rowLen_anti i₂ i₁ (le_of_lt hgt); omega

lemma ydToMaya_transpose (μ : YoungDiagram) :
    ydToMaya μ.transpose = (ydToMaya μ).swap := by
  simp only [ydToMaya, ydPos, ydNeg, Prod.swap_prod_mk, YoungDiagram.rowLen_transpose,
    YoungDiagram.colLen_transpose]

lemma mayaMem_ydToMaya_iff_rowEdge (μ : YoungDiagram) (z : ℤ) :
    mayaMem (ydToMaya μ) z ↔ ∃ i : ℕ, rowEdge μ i = z := by
  unfold mayaMem ydToMaya ydPos ydNeg
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨_, hlt⟩, heq⟩
      refine ⟨i, ?_⟩
      unfold rowEdge; omega
    · rintro ⟨i, hi⟩
      unfold rowEdge at hi
      have hlt : i < μ.rowLen i := by omega
      have hcol0 : i < μ.colLen 0 := by
        have hmem : (i, i) ∈ μ := (YoungDiagram.mem_iff_lt_rowLen).mpr hlt
        exact lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).mp hmem) (μ.colLen_anti 0 i (Nat.zero_le i))
      exact ⟨i, ⟨hcol0, hlt⟩, by omega⟩
  · simp only [hz, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    have hcol_iff : (∃ j, (j < μ.rowLen 0 ∧ j < μ.colLen j) ∧ μ.colLen j - 1 - j = (-1 - z).toNat) ↔
        ∃ j : ℕ, colEdge μ j = z := by
      constructor
      · rintro ⟨j, ⟨_, hlt⟩, heq⟩
        refine ⟨j, ?_⟩
        unfold colEdge; omega
      · rintro ⟨j, hj⟩
        unfold colEdge at hj
        have hlt : j < μ.colLen j := by omega
        have hrow0 : j < μ.rowLen 0 := by
          have hmem : (j, j) ∈ μ := (YoungDiagram.mem_iff_lt_colLen).mpr hlt
          exact lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_rowLen).mp hmem) (μ.rowLen_anti 0 j (Nat.zero_le j))
        exact ⟨j, ⟨hrow0, hlt⟩, by omega⟩
    rw [hcol_iff]
    constructor
    · intro hnot
      rcases rowEdge_or_colEdge μ z with h | h
      · exact h
      · exact absurd h hnot
    · rintro ⟨i, hi⟩ ⟨j, hj⟩
      exact rowEdge_ne_colEdge μ i j (hi.trans hj.symm)

lemma not_mayaMem_ydToMaya_iff_colEdge (μ : YoungDiagram) (z : ℤ) :
    ¬ mayaMem (ydToMaya μ) z ↔ ∃ j : ℕ, colEdge μ j = z := by
  rw [mayaMem_ydToMaya_iff_rowEdge]
  constructor
  · intro hnot
    rcases rowEdge_or_colEdge μ z with h | h
    · exact absurd h hnot
    · exact h
  · rintro ⟨j, hj⟩ ⟨i, hi⟩
    exact rowEdge_ne_colEdge μ i j (hi.trans hj.symm)

lemma ydToMaya_injective : Function.Injective ydToMaya := by
  intro μ₁ μ₂ heq
  apply YoungDiagram.ext
  ext ⟨i, j⟩
  have hrow_eq : ∀ k, rowEdge μ₁ k = rowEdge μ₂ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have h1in : ∃ k₂, rowEdge μ₂ k₂ = rowEdge μ₁ k := by
        rw [← mayaMem_ydToMaya_iff_rowEdge, ← heq, mayaMem_ydToMaya_iff_rowEdge]
        exact ⟨k, rfl⟩
      rcases h1in with ⟨k₂, hk₂⟩
      have h2in : ∃ k₁, rowEdge μ₁ k₁ = rowEdge μ₂ k := by
        rw [← mayaMem_ydToMaya_iff_rowEdge, heq, mayaMem_ydToMaya_iff_rowEdge]
        exact ⟨k, rfl⟩
      rcases h2in with ⟨k₁, hk₁⟩
      have hge2 : k ≤ k₂ := by
        by_contra hlt
        have hlt' : k₂ < k := not_le.mp hlt
        have := ih k₂ hlt'
        exact absurd (this.trans hk₂) (ne_of_gt (rowEdge_strictAnti μ₁ hlt'))
      have hge1 : k ≤ k₁ := by
        by_contra hlt
        have hlt' : k₁ < k := not_le.mp hlt
        have := ih k₁ hlt'
        exact absurd (this.symm.trans hk₁) (ne_of_gt (rowEdge_strictAnti μ₂ hlt'))
      have hle1 : rowEdge μ₁ k ≤ rowEdge μ₂ k := by
        rw [← hk₂]
        exact (rowEdge_strictAnti μ₂).antitone hge2
      have hle2 : rowEdge μ₂ k ≤ rowEdge μ₁ k := by
        rw [← hk₁]
        exact (rowEdge_strictAnti μ₁).antitone hge1
      omega
  have hr : μ₁.rowLen i = μ₂.rowLen i := by
    have := hrow_eq i; unfold rowEdge at this; omega
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hr]

lemma yd_card_eq_mayaWeight (μ : YoungDiagram) :
    μ.card = mayaWeight (ydToMaya μ) := by
  let D := (Finset.range (μ.colLen 0)).filter (fun i => i < μ.rowLen i)
  have hD' : D = (Finset.range (μ.rowLen 0)).filter (fun j => j < μ.colLen j) :=
    ydPos_eq_colLen_filter μ
  have hsplit : μ.cells = (μ.cells.filter (fun c => c.1 ≤ c.2)) ∪ (μ.cells.filter (fun c => c.2 < c.1)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h; by_cases hij : i ≤ j <;> [exact Or.inl ⟨h, hij⟩; exact Or.inr ⟨h, by omega⟩]
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint (μ.cells.filter (fun c => c.1 ≤ c.2)) (μ.cells.filter (fun c => c.2 < c.1)) := by
    rw [Finset.disjoint_left]; intro c h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have hupper : (μ.cells.filter (fun c => c.1 ≤ c.2)).card = ∑ i ∈ D, (μ.rowLen i - i) := by
    have hbi : μ.cells.filter (fun c => c.1 ≤ c.2) =
        D.biUnion (fun i => (Finset.Ico i (μ.rowLen i)).image (fun j => (i, j))) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq, D, Finset.mem_range]
      constructor
      · rintro ⟨hj, hij⟩
        have hi : i < μ.rowLen i := lt_of_le_of_lt hij hj
        have hcol0 : i < μ.colLen 0 := by
          have hmem : (i, i) ∈ μ := (YoungDiagram.mem_iff_lt_rowLen).mpr hi
          exact lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).mp hmem) (μ.colLen_anti 0 i (Nat.zero_le i))
        exact ⟨i, ⟨hcol0, hi⟩, j, ⟨hij, hj⟩, rfl, rfl⟩
      · rintro ⟨i', _, j', ⟨hij', hj'⟩, rfl, rfl⟩
        exact ⟨hj', hij'⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Nat.card_Ico]
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rcases Finset.mem_image.mp hc₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hlower : (μ.cells.filter (fun c => c.2 < c.1)).card = ∑ j ∈ D, (μ.colLen j - 1 - j) := by
    have hbi : μ.cells.filter (fun c => c.2 < c.1) =
        D.biUnion (fun j => (Finset.Ico (j + 1) (μ.colLen j)).image (fun i => (i, j))) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq, hD', Finset.mem_range]
      constructor
      · rintro ⟨hi, hji⟩
        have hj : j < μ.colLen j := lt_trans hji hi
        have hrow0 : j < μ.rowLen 0 := by
          have hmem : (j, j) ∈ μ := (YoungDiagram.mem_iff_lt_colLen).mpr hj
          exact lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_rowLen).mp hmem) (μ.rowLen_anti 0 j (Nat.zero_le j))
        exact ⟨j, ⟨hrow0, hj⟩, i, ⟨by omega, hi⟩, rfl, rfl⟩
      · rintro ⟨j', _, i', ⟨hji', hi'⟩, rfl, rfl⟩
        exact ⟨hi', by omega⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Nat.card_Ico]
      omega
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rcases Finset.mem_image.mp hc₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).2.symm
  have hpos_sum : ∑ x ∈ ydPos μ, x = ∑ i ∈ D, (μ.rowLen i - 1 - i) := by
    unfold ydPos
    rw [Finset.sum_image]
    intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
    dsimp only at heq
    have h1 := hi₁.2; have h2 := hi₂.2
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := μ.rowLen_anti i₁ i₂ (le_of_lt hlt); omega
    · rfl
    · have := μ.rowLen_anti i₂ i₁ (le_of_lt hgt); omega
  have hneg_sum : ∑ k ∈ ydNeg μ, (k + 1) = ∑ j ∈ D, (μ.colLen j - j) := by
    unfold ydNeg
    rw [← hD', Finset.sum_image]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ∈ (Finset.range (μ.rowLen 0)).filter (fun j => j < μ.colLen j) := hD' ▸ hj
      have hlt : j < μ.colLen j := (Finset.mem_filter.mp hj').2
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_coe, hD', Finset.mem_filter] at hj₁ hj₂
      dsimp only at heq
      have h1 := hj₁.2; have h2 := hj₂.2
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · have := μ.colLen_anti j₁ j₂ (le_of_lt hlt); omega
      · rfl
      · have := μ.colLen_anti j₂ j₁ (le_of_lt hgt); omega
  have hsum_eq : (∑ i ∈ D, (μ.rowLen i - i)) + (∑ j ∈ D, (μ.colLen j - 1 - j)) =
      (∑ i ∈ D, (μ.rowLen i - 1 - i)) + (∑ j ∈ D, (μ.colLen j - j)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : i < μ.rowLen i := (Finset.mem_filter.mp hi).2
    have hi' : i ∈ (Finset.range (μ.rowLen 0)).filter (fun j => j < μ.colLen j) := hD' ▸ hi
    have hi2 : i < μ.colLen i := (Finset.mem_filter.mp hi').2
    omega
  change μ.cells.card = _
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hupper, hlower]
  unfold mayaWeight ydToMaya
  dsimp only
  rw [hpos_sum, hneg_sum, hsum_eq]

/-- Construct a `YoungDiagram` from any charge-0 Maya diagram `(pos, neg)` via Frobenius coordinates. -/
def mayaToYD (M : Finset ℕ × Finset ℕ) (h0 : M.1.card = M.2.card) : YoungDiagram :=
  let a := M.1.sort (· ≥ ·)
  let b := M.2.sort (· ≥ ·)
  let d := M.1.card
  let ha_len : a.length = d := Finset.length_sort _
  let hb_len : b.length = d := by rw [Finset.length_sort, ← h0]
  let B := d + (M.1.sup id + 1) + (M.2.sup id + 1)
  let S : Finset (ℕ × ℕ) := (Finset.range B ×ˢ Finset.range B).filter fun c =>
    (c.1 ≤ c.2 ∧ ∃ h : c.1 < a.length, c.2 ≤ c.1 + a[c.1]) ∨
    (c.2 ≤ c.1 ∧ ∃ h : c.2 < b.length, c.1 ≤ c.2 + b[c.2])
  { cells := S
    isLowerSet := by
      have ha_strict : ∀ i₁ i₂ (h₁ : i₁ < a.length) (h₂ : i₂ < a.length), i₁ < i₂ → a[i₂] < a[i₁] := by
        intro i₁ i₂ h₁ h₂ hlt
        have hle : a[i₂] ≤ a[i₁] := (List.pairwise_iff_getElem.mp (Finset.pairwise_sort M.1 (· ≥ ·))) i₁ i₂ h₁ h₂ hlt
        have hne : a[i₁] ≠ a[i₂] := fun heq =>
          absurd (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _) |>.mp heq) (ne_of_lt hlt)
        omega
      have hb_strict : ∀ j₁ j₂ (h₁ : j₁ < b.length) (h₂ : j₂ < b.length), j₁ < j₂ → b[j₂] < b[j₁] := by
        intro j₁ j₂ h₁ h₂ hlt
        have hle : b[j₂] ≤ b[j₁] := (List.pairwise_iff_getElem.mp (Finset.pairwise_sort M.2 (· ≥ ·))) j₁ j₂ h₁ h₂ hlt
        have hne : b[j₁] ≠ b[j₂] := fun heq =>
          absurd (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _) |>.mp heq) (ne_of_lt hlt)
        omega
      have ha_gap : ∀ i₁ i₂ (h₁ : i₁ < a.length) (h₂ : i₂ < a.length), i₁ ≤ i₂ → i₂ + a[i₂] ≤ i₁ + a[i₁] := by
        intro i₁ i₂ h₁ h₂ hle
        induction hle with
        | refl => exact le_rfl
        | @step k hk ih =>
          have hlt := ha_strict k (k + 1) (by omega) h₂ (Nat.lt_succ_self k)
          have hih := ih (by omega)
          change (k + 1) + a[k + 1] ≤ i₁ + a[i₁]
          omega
      have hb_gap : ∀ j₁ j₂ (h₁ : j₁ < b.length) (h₂ : j₂ < b.length), j₁ ≤ j₂ → j₂ + b[j₂] ≤ j₁ + b[j₁] := by
        intro j₁ j₂ h₁ h₂ hle
        induction hle with
        | refl => exact le_rfl
        | @step k hk ih =>
          have hlt := hb_strict k (k + 1) (by omega) h₂ (Nat.lt_succ_self k)
          have hih := ih (by omega)
          change (k + 1) + b[k + 1] ≤ j₁ + b[j₁]
          omega
      have ha_lb : ∀ i (h : i < a.length), d - 1 ≤ i + a[i] := by
        intro i hi
        have hd : 1 ≤ d := by omega
        have h1 := ha_gap i (d - 1) hi (by omega) (by omega)
        omega
      have hb_lb : ∀ j (h : j < b.length), d - 1 ≤ j + b[j] := by
        intro j hj
        have hd : 1 ≤ d := by omega
        have h1 := hb_gap j (d - 1) hj (by omega) (by omega)
        omega
      rintro ⟨i, j⟩ ⟨i', j'⟩ hle hmem
      have hi' : i' ≤ i := hle.1
      have hj' : j' ≤ j := hle.2
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases hmem.2 with ⟨hij, hi, hjle⟩ | ⟨hji, hj, hile⟩
      · by_cases h' : i' ≤ j'
        · left
          refine ⟨h', by omega, ?_⟩
          have := ha_gap i' i (by omega) hi hi'
          omega
        · right
          refine ⟨by omega, by omega, ?_⟩
          have := hb_lb j' (by omega)
          omega
      · by_cases h' : j' ≤ i'
        · right
          refine ⟨h', by omega, ?_⟩
          have := hb_gap j' j (by omega) hj hj'
          omega
        · left
          refine ⟨by omega, by omega, ?_⟩
          have := ha_lb i' (by omega)
          omega }

lemma ydToMaya_mayaToYD (M : Finset ℕ × Finset ℕ) (h0 : M.1.card = M.2.card) :
    ydToMaya (mayaToYD M h0) = M := by
  let a := M.1.sort (· ≥ ·)
  let b := M.2.sort (· ≥ ·)
  let d := M.1.card
  let ha_len : a.length = d := Finset.length_sort _
  let hb_len : b.length = d := by rw [Finset.length_sort, ← h0]
  have ha_mem_le : ∀ i (hi : i < a.length), a[i] ≤ M.1.sup id := by
    intro i hi
    have hmem : a[i] ∈ M.1 := (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)
    exact Finset.le_sup (f := id) hmem
  have hb_mem_le : ∀ j (hj : j < b.length), b[j] ≤ M.2.sup id := by
    intro j hj
    have hmem : b[j] ∈ M.2 := (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hj)
    exact Finset.le_sup (f := id) hmem
  let μ := mayaToYD M h0
  have hmem_iff : ∀ i j, (i, j) ∈ μ ↔
      (i ≤ j ∧ ∃ h : i < a.length, j ≤ i + a[i]) ∨
      (j ≤ i ∧ ∃ h : j < b.length, i ≤ j + b[j]) := by
    intro i j
    change (i, j) ∈ μ.cells ↔ _
    simp only [μ, mayaToYD, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rcases h with ⟨hij, hi, hjle⟩ | ⟨hji, hj, hile⟩
      · have := ha_mem_le i hi; omega
      · have := hb_mem_le j hj; omega
  have hrow_lt : ∀ i (hi : i < a.length), μ.rowLen i = i + a[i] + 1 := by
    intro i hi
    apply le_antisymm
    · by_contra hgt
      have hmem : (i, i + a[i] + 1) ∈ μ := (YoungDiagram.mem_iff_lt_rowLen).mpr (not_le.mp hgt)
      rw [hmem_iff] at hmem
      rcases hmem with ⟨_, _, hle⟩ | ⟨hji, _, _⟩ <;> omega
    · by_contra hlt
      have hmem : (i, i + a[i]) ∈ μ := (hmem_iff i (i + a[i])).mpr (Or.inl ⟨by omega, hi, le_rfl⟩)
      have := (YoungDiagram.mem_iff_lt_rowLen).mp hmem
      omega
  have hcol_lt : ∀ j (hj : j < b.length), μ.colLen j = j + b[j] + 1 := by
    intro j hj
    apply le_antisymm
    · by_contra hgt
      have hmem : (j + b[j] + 1, j) ∈ μ := (YoungDiagram.mem_iff_lt_colLen).mpr (not_le.mp hgt)
      rw [hmem_iff] at hmem
      rcases hmem with ⟨hij, _, _⟩ | ⟨_, _, hle⟩ <;> omega
    · by_contra hlt
      have hmem : (j + b[j], j) ∈ μ := (hmem_iff (j + b[j]) j).mpr (Or.inr ⟨by omega, hj, le_rfl⟩)
      have := (YoungDiagram.mem_iff_lt_colLen).mp hmem
      omega
  have hdiag : ∀ i, i < μ.rowLen i ↔ i < d := by
    intro i
    rw [← YoungDiagram.mem_iff_lt_rowLen, hmem_iff]
    constructor
    · rintro (⟨_, hi, _⟩ | ⟨_, hi, _⟩) <;> omega
    · intro hi; exact Or.inl ⟨le_rfl, by omega, by omega⟩
  have hdiag_col : ∀ j, j < μ.colLen j ↔ j < d := by
    intro j
    rw [← YoungDiagram.mem_iff_lt_colLen, hmem_iff]
    constructor
    · rintro (⟨_, hj, _⟩ | ⟨_, hj, _⟩) <;> omega
    · intro hj; exact Or.inr ⟨le_rfl, by omega, by omega⟩
  ext x
  · simp only [ydToMaya, ydPos, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨_, hlt⟩, rfl⟩
      have hid : i < a.length := by have := (hdiag i).mp hlt; omega
      rw [hrow_lt i hid]
      have : i + a[i] + 1 - 1 - i = a[i] := by omega
      rw [this]
      exact (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hid)
    · intro hx
      have hx' : x ∈ a := (Finset.mem_sort (· ≥ ·)).mpr hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx'
      have hlt : i < μ.rowLen i := (hdiag i).mpr (by omega)
      have hcol0 : i < μ.colLen 0 := by
        have hmem : (i, i) ∈ μ := (YoungDiagram.mem_iff_lt_rowLen).mpr hlt
        exact lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).mp hmem) (μ.colLen_anti 0 i (Nat.zero_le i))
      refine ⟨i, ⟨hcol0, hlt⟩, ?_⟩
      rw [hrow_lt i hi]; omega
  · simp only [ydToMaya, ydNeg, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨j, ⟨_, hlt⟩, rfl⟩
      have hjd : j < b.length := by have := (hdiag_col j).mp hlt; omega
      rw [hcol_lt j hjd]
      have : j + b[j] + 1 - 1 - j = b[j] := by omega
      rw [this]
      exact (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hjd)
    · intro hx
      have hx' : x ∈ b := (Finset.mem_sort (· ≥ ·)).mpr hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx'
      have hlt : j < μ.colLen j := (hdiag_col j).mpr (by omega)
      have hrow0 : j < μ.rowLen 0 := by
        have hmem : (j, j) ∈ μ := (YoungDiagram.mem_iff_lt_colLen).mpr hlt
        exact lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_rowLen).mp hmem) (μ.rowLen_anti 0 j (Nat.zero_le j))
      refine ⟨j, ⟨hrow0, hlt⟩, ?_⟩
      rw [hcol_lt j hj]; omega

lemma mayaToYD_ydToMaya (μ : YoungDiagram) :
    mayaToYD (ydToMaya μ) (ydToMaya_charge_zero μ) = μ :=
  ydToMaya_injective (ydToMaya_mayaToYD (ydToMaya μ) (ydToMaya_charge_zero μ))

lemma mayaToYD_card (M : Finset ℕ × Finset ℕ) (h0 : M.1.card = M.2.card) :
    (mayaToYD M h0).card = mayaWeight M := by
  rw [yd_card_eq_mayaWeight, ydToMaya_mayaToYD]

/-- Hooks of length `t ≥ 1` in `μ` correspond bijectively to `z : ℤ` with `z ∈ M` and `z - t ∉ M`. -/
lemma yd_hooks_equiv (μ : YoungDiagram) {t : ℕ} (ht : 1 ≤ t) :
    Nonempty ({c : ℕ × ℕ // c ∈ μ ∧ hook μ c = t} ≃
      {z : ℤ // mayaMem (ydToMaya μ) z ∧ ¬ mayaMem (ydToMaya μ) (z - (t : ℤ))}) := by
  classical
  have hf : ∀ c : {c : ℕ × ℕ // c ∈ μ ∧ hook μ c = t},
      mayaMem (ydToMaya μ) (rowEdge μ c.1.1) ∧
      ¬ mayaMem (ydToMaya μ) (rowEdge μ c.1.1 - (t : ℤ)) := by
    rintro ⟨⟨i, j⟩, hmem, hhook⟩
    dsimp only
    refine ⟨(mayaMem_ydToMaya_iff_rowEdge μ _).mpr ⟨i, rfl⟩, ?_⟩
    rw [not_mayaMem_ydToMaya_iff_colEdge]
    refine ⟨j, ?_⟩
    have h1 : j < μ.rowLen i := (YoungDiagram.mem_iff_lt_rowLen).mp hmem
    have h2 : i < μ.colLen j := (YoungDiagram.mem_iff_lt_colLen).mp hmem
    unfold hook at hhook; dsimp only at hhook
    unfold rowEdge colEdge; omega
  refine ⟨Equiv.ofBijective (fun c => ⟨rowEdge μ c.1.1, hf c⟩) ⟨?_, ?_⟩⟩
  · rintro ⟨⟨i₁, j₁⟩, hm₁, hh₁⟩ ⟨⟨i₂, j₂⟩, hm₂, hh₂⟩ heq
    have hre : rowEdge μ i₁ = rowEdge μ i₂ := congrArg Subtype.val heq
    have hi : i₁ = i₂ := (rowEdge_strictAnti μ).injective hre
    subst hi
    have hj : j₁ = j₂ := by
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · have := hook_strictAnti_in_row μ i₁ j₁ j₂ hlt ((YoungDiagram.mem_iff_lt_rowLen).mp hm₂)
        omega
      · rfl
      · have := hook_strictAnti_in_row μ i₁ j₂ j₁ hgt ((YoungDiagram.mem_iff_lt_rowLen).mp hm₁)
        omega
    subst hj
    rfl
  · rintro ⟨z, hz1, hz2⟩
    obtain ⟨i, hi⟩ := (mayaMem_ydToMaya_iff_rowEdge μ z).mp hz1
    obtain ⟨j, hj⟩ := (not_mayaMem_ydToMaya_iff_colEdge μ (z - (t : ℤ))).mp hz2
    have hmem : (i, j) ∈ μ := (mem_yd_iff_colEdge_lt_rowEdge μ i j).mpr (by omega)
    have hhook : hook μ (i, j) = t := by
      have h1 : j < μ.rowLen i := (YoungDiagram.mem_iff_lt_rowLen).mp hmem
      have h2 : i < μ.colLen j := (YoungDiagram.mem_iff_lt_colLen).mp hmem
      unfold rowEdge at hi; unfold colEdge at hj; unfold hook; dsimp only; omega
    exact ⟨⟨(i, j), hmem, hhook⟩, Subtype.ext hi⟩

/-- Self-conjugate partitions of `n` are in bijection with `SC n` = finite sets `P : Finset ℕ` with `∑ x ∈ P, (2*x + 1) = n`. -/
def SC (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (n + 1)).powerset.filter (fun P => (∑ x ∈ P, (2 * x + 1)) = n)

lemma mem_SC {n : ℕ} {P : Finset ℕ} :
    P ∈ SC n ↔ (∑ x ∈ P, (2 * x + 1)) = n := by
  simp only [SC, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨?_, hsum⟩
    intro x hx
    rw [Finset.mem_range]
    have hle : 2 * x + 1 ≤ ∑ y ∈ P, (2 * y + 1) :=
      Finset.single_le_sum (f := fun y => 2 * y + 1) (fun _ _ => Nat.zero_le _) hx
    omega

/-- Sylvester's bijection: `|SC n| = qStar n`. -/
lemma SC_card_eq_qStar (n : ℕ) : (SC n).card = qStar n := by
  unfold qStar
  refine Finset.card_bij (fun P _ => P.image (fun x => 2 * x + 1)) ?_ ?_ ?_
  · intro P hP
    rw [mem_SC] at hP
    rw [mem_DO]
    constructor
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    · rw [Finset.sum_image (fun a _ b _ h => by omega)]
      exact hP
  · intro P₁ _ P₂ _ heq
    ext x
    have hinj : Function.Injective (fun y : ℕ => 2 * y + 1) := fun a b h => by dsimp only at h; omega
    constructor
    · intro hx
      have : 2 * x + 1 ∈ P₂.image (fun y => 2 * y + 1) := heq ▸ Finset.mem_image_of_mem _ hx
      rcases Finset.mem_image.mp this with ⟨y, hy, hyx⟩
      exact hinj hyx ▸ hy
    · intro hx
      have : 2 * x + 1 ∈ P₁.image (fun y => 2 * y + 1) := heq.symm ▸ Finset.mem_image_of_mem _ hx
      rcases Finset.mem_image.mp this with ⟨y, hy, hyx⟩
      exact hinj hyx ▸ hy
  · intro S hS
    rw [mem_DO] at hS
    refine ⟨S.image (fun y => (y - 1) / 2), ?_, ?_⟩
    · rw [mem_SC]
      rw [Finset.sum_image]
      · rw [← hS.2]
        refine Finset.sum_congr rfl fun y hy => ?_
        rcases hS.1 y hy with ⟨k, rfl⟩; omega
      · intro a ha b hb hab
        dsimp only at hab
        rcases hS.1 a ha with ⟨ka, rfl⟩
        rcases hS.1 b hb with ⟨kb, rfl⟩
        omega
    · ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, ⟨y', hy', rfl⟩, rfl⟩
        rcases hS.1 y' hy' with ⟨k, rfl⟩
        have : 2 * ((2 * k + 1 - 1) / 2) + 1 = 2 * k + 1 := by omega
        rwa [this]
      · intro hy
        rcases hS.1 y hy with ⟨k, rfl⟩
        exact ⟨k, ⟨2 * k + 1, hy, by omega⟩, rfl⟩

/-- `aStar t n` equals the count of `(P, z)` with `P ∈ SC n`, `mayaMem (P, P) z`, and `¬ mayaMem (P, P) (z - t)`. -/
lemma aStar_eq_card_SC_hooks {t n : ℕ} (ht : 1 ≤ t) :
    aStar t n = Nat.card {x : Finset ℕ × ℤ //
      x.1 ∈ SC n ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - (t : ℤ))} := by
  unfold aStar
  have hsc_iff : ∀ μ : YoungDiagram, μ.transpose = μ ↔ (ydToMaya μ).1 = (ydToMaya μ).2 := by
    intro μ
    constructor
    · intro h
      have h1 := congrArg Prod.fst (ydToMaya_transpose μ)
      rw [h] at h1
      exact h1
    · intro h
      apply ydToMaya_injective
      rw [ydToMaya_transpose]
      ext <;> simp [h]
  let e1 : {p : YoungDiagram × (ℕ × ℕ) //
      p.1.card = n ∧ p.1.transpose = p.1 ∧ p.2 ∈ p.1 ∧ hook p.1 p.2 = t} ≃
      Σ μ : {μ : YoungDiagram // μ.card = n ∧ μ.transpose = μ},
        {c : ℕ × ℕ // c ∈ μ.1 ∧ hook μ.1 c = t} :=
    { toFun := fun ⟨⟨μ, c⟩, h1, h2, h3, h4⟩ => ⟨⟨μ, h1, h2⟩, ⟨c, h3, h4⟩⟩
      invFun := fun ⟨⟨μ, h1, h2⟩, ⟨c, h3, h4⟩⟩ => ⟨⟨μ, c⟩, h1, h2, h3, h4⟩
      left_inv := fun ⟨⟨_, _⟩, _, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl }
  let e2 : {μ : YoungDiagram // μ.card = n ∧ μ.transpose = μ} ≃ {P : Finset ℕ // P ∈ SC n} :=
    { toFun := fun ⟨μ, hcard, hsc⟩ => ⟨(ydToMaya μ).1, by
        rw [mem_SC]
        have h1 := (hsc_iff μ).mp hsc
        have hw := yd_card_eq_mayaWeight μ
        unfold mayaWeight at hw
        rw [← h1] at hw
        have hsum : (∑ x ∈ (ydToMaya μ).1, x) + (∑ x ∈ (ydToMaya μ).1, (x + 1)) =
            ∑ x ∈ (ydToMaya μ).1, (2 * x + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by omega
        omega⟩
      invFun := fun ⟨P, hP⟩ => ⟨mayaToYD (P, P) rfl, by
        rw [mayaToYD_card]
        unfold mayaWeight; dsimp only
        rw [mem_SC] at hP
        have hsum : (∑ x ∈ P, x) + (∑ x ∈ P, (x + 1)) = ∑ x ∈ P, (2 * x + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by omega
        omega,
        by
          rw [hsc_iff, ydToMaya_mayaToYD]⟩
      left_inv := fun ⟨μ, _, hsc⟩ => by
        apply Subtype.ext
        have h1 := (hsc_iff μ).mp hsc
        have hpair : ((ydToMaya μ).1, (ydToMaya μ).1) = ydToMaya μ := by
          ext <;> simp [h1]
        simpa [hpair] using mayaToYD_ydToMaya μ
      right_inv := fun ⟨P, _⟩ => by
        apply Subtype.ext
        simp [ydToMaya_mayaToYD] }
  have hfiber : ∀ μ : {μ : YoungDiagram // μ.card = n ∧ μ.transpose = μ},
      Nonempty ({c : ℕ × ℕ // c ∈ μ.1 ∧ hook μ.1 c = t} ≃
        {z : ℤ // mayaMem ((e2 μ).1, (e2 μ).1) z ∧ ¬ mayaMem ((e2 μ).1, (e2 μ).1) (z - (t : ℤ))}) := by
    rintro ⟨μ, hcard, hsc⟩
    have h1 := (hsc_iff μ).mp hsc
    have hpair : ((e2 ⟨μ, hcard, hsc⟩).1, (e2 ⟨μ, hcard, hsc⟩).1) = ydToMaya μ := by
      dsimp only [e2]; ext <;> simp [h1]
    rw [hpair]
    exact yd_hooks_equiv μ ht
  classical
  let e3 : (Σ μ : {μ : YoungDiagram // μ.card = n ∧ μ.transpose = μ},
        {c : ℕ × ℕ // c ∈ μ.1 ∧ hook μ.1 c = t}) ≃
      (Σ P : {P : Finset ℕ // P ∈ SC n},
        {z : ℤ // mayaMem (P.1, P.1) z ∧ ¬ mayaMem (P.1, P.1) (z - (t : ℤ))}) :=
    Equiv.sigmaCongr e2 (fun μ => Classical.choice (hfiber μ))
  let e4 : (Σ P : {P : Finset ℕ // P ∈ SC n},
        {z : ℤ // mayaMem (P.1, P.1) z ∧ ¬ mayaMem (P.1, P.1) (z - (t : ℤ))}) ≃
      {x : Finset ℕ × ℤ // x.1 ∈ SC n ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - (t : ℤ))} :=
    { toFun := fun ⟨⟨P, hP⟩, ⟨z, hz1, hz2⟩⟩ => ⟨⟨P, z⟩, hP, hz1, hz2⟩
      invFun := fun ⟨⟨P, z⟩, hP, hz1, hz2⟩ => ⟨⟨P, hP⟩, ⟨z, hz1, hz2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _, _, _⟩ => rfl }
  exact Nat.card_congr (e1.trans (e3.trans e4))

/-! #### 4.2. Shifting Maya diagrams and 1-hook removal bijection -/

/-- Shift a Maya diagram up by `+1` (`z ∈ shiftUp M ↔ z - 1 ∈ M`). -/
def shiftUp (M : Finset ℕ × Finset ℕ) : Finset ℕ × Finset ℕ :=
  (M.1.image (· + 1) ∪ (if 0 ∈ M.2 then ∅ else {0}), (M.2.erase 0).image (· - 1))

/-- Shift a Maya diagram down by `-1` (`z ∈ shiftDown M ↔ z + 1 ∈ M`). -/
def shiftDown (M : Finset ℕ × Finset ℕ) : Finset ℕ × Finset ℕ :=
  ((M.1.erase 0).image (· - 1), M.2.image (· + 1) ∪ (if 0 ∈ M.1 then ∅ else {0}))

lemma mayaMem_shiftUp (M : Finset ℕ × Finset ℕ) (z : ℤ) :
    mayaMem (shiftUp M) z ↔ mayaMem M (z - 1) := by
  unfold mayaMem shiftUp
  dsimp only
  by_cases hz1 : 1 ≤ z
  · have hz0 : 0 ≤ z := by omega
    have hzm1 : 0 ≤ z - 1 := by omega
    simp only [hz0, hzm1, ↓reduceIte, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨x, hx, heq⟩ | h0)
      · have : x = (z - 1).toNat := by omega
        rwa [← this]
      · split_ifs at h0
        · simp at h0
        · rw [Finset.mem_singleton] at h0; omega
    · intro h
      left
      exact ⟨(z - 1).toNat, h, by omega⟩
  · by_cases hz0 : z = 0
    · subst hz0
      have hneg : ¬ (0 : ℤ) ≤ 0 - 1 := by omega
      simp only [le_refl, ↓reduceIte, hneg, Int.toNat_zero, Finset.mem_union, Finset.mem_image]
      have hnotimg : ¬ ∃ x ∈ M.1, x + 1 = 0 := by intro ⟨x, _, h⟩; omega
      simp only [hnotimg, false_or]
      have hto : (-1 - ((0 : ℤ) - 1)).toNat = 0 := by decide
      rw [hto]
      split_ifs with h0
      · simp [h0]
      · simp [h0]
    · have hlt0 : ¬ (0 : ℤ) ≤ z := by omega
      have hlt1 : ¬ (0 : ℤ) ≤ z - 1 := by omega
      simp only [hlt0, hlt1, ↓reduceIte, Finset.mem_image, Finset.mem_erase, not_iff_not]
      constructor
      · rintro ⟨k, ⟨hk0, hkM⟩, heq⟩
        have : k = (-1 - (z - 1)).toNat := by omega
        rwa [← this]
      · intro h
        exact ⟨(-1 - (z - 1)).toNat, ⟨by omega, h⟩, by omega⟩

lemma mayaMem_shiftDown (M : Finset ℕ × Finset ℕ) (z : ℤ) :
    mayaMem (shiftDown M) z ↔ mayaMem M (z + 1) := by
  have hswap : shiftDown M = (shiftUp M.swap).swap := by
    unfold shiftDown shiftUp; ext <;> simp
  rw [hswap, mayaMem_swap, mayaMem_shiftUp, mayaMem_swap, not_not]
  have : -1 - (-1 - z - 1) = z + 1 := by omega
  rw [this]

lemma shiftDown_shiftUp (M : Finset ℕ × Finset ℕ) : shiftDown (shiftUp M) = M := by
  apply mayaMem_ext; intro z
  rw [mayaMem_shiftDown, mayaMem_shiftUp]
  have : z + 1 - 1 = z := by omega
  rw [this]

lemma shiftUp_shiftDown (M : Finset ℕ × Finset ℕ) : shiftUp (shiftDown M) = M := by
  apply mayaMem_ext; intro z
  rw [mayaMem_shiftUp, mayaMem_shiftDown]
  have : z - 1 + 1 = z := by omega
  rw [this]

lemma mayaCharge_shiftUp (M : Finset ℕ × Finset ℕ) :
    mayaCharge (shiftUp M) = mayaCharge M + 1 := by
  unfold mayaCharge shiftUp
  dsimp only
  have hinj1 : Function.Injective (fun x : ℕ => x + 1) := fun a b h => by dsimp only at h; omega
  have hcard1 : (M.1.image (· + 1)).card = M.1.card := Finset.card_image_of_injective _ hinj1
  have hinj2 : Set.InjOn (fun x : ℕ => x - 1) ↑(M.2.erase 0) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_erase] at ha hb
    dsimp only at hab
    omega
  have hcard2 : ((M.2.erase 0).image (· - 1)).card = (M.2.erase 0).card :=
    Finset.card_image_of_injOn hinj2
  have hdisj : Disjoint (M.1.image (· + 1)) {0} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_image]
    intro ⟨x, _, h⟩; omega
  split_ifs with h0
  · simp only [Finset.union_empty, hcard1, hcard2]
    have her : (M.2.erase 0).card + 1 = M.2.card := Finset.card_erase_add_one h0
    omega
  · rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2, Finset.card_singleton,
      Finset.erase_eq_of_notMem h0]
    omega

lemma mayaWeight_shiftUp (M : Finset ℕ × Finset ℕ) :
    (mayaWeight (shiftUp M) : ℤ) = (mayaWeight M : ℤ) + mayaCharge M := by
  unfold mayaWeight mayaCharge shiftUp
  dsimp only
  have hsum1 : ∑ x ∈ M.1.image (· + 1), x = (∑ x ∈ M.1, x) + M.1.card := by
    rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.sum_add_distrib]
    simp
  have hsum2 : ∑ k ∈ (M.2.erase 0).image (· - 1), (k + 1) = ∑ k ∈ M.2.erase 0, k := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      omega
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_erase] at ha hb
      dsimp only at hab
      omega
  have hdisj : Disjoint (M.1.image (· + 1)) {0} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_image]
    intro ⟨x, _, h⟩; omega
  have hsum_neg : ∑ k ∈ M.2, (k + 1) = (∑ k ∈ M.2.erase 0, k) + M.2.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    by_cases h0 : 0 ∈ M.2
    · have := Finset.sum_erase_add M.2 (fun k => k) h0; omega
    · rw [Finset.erase_eq_of_notMem h0]
  split_ifs with h0
  · simp only [Finset.union_empty, hsum1, hsum2]
    omega
  · rw [Finset.sum_union hdisj, hsum1, hsum2, Finset.sum_singleton]
    omega

/-- Shift a Maya diagram by an arbitrary integer `c : ℤ` (`z ∈ shiftMaya c M ↔ z - c ∈ M`). -/
def shiftMaya : ℤ → Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ
  | Int.ofNat k, M => shiftUp^[k] M
  | Int.negSucc k, M => shiftDown^[k + 1] M

lemma mayaMem_shiftMaya (c : ℤ) (M : Finset ℕ × Finset ℕ) (z : ℤ) :
    mayaMem (shiftMaya c M) z ↔ mayaMem M (z - c) := by
  cases c with
  | ofNat k =>
    induction k generalizing z with
    | zero => simp [shiftMaya]
    | succ k ih =>
      change mayaMem (shiftUp^[k + 1] M) z ↔ _
      rw [Function.iterate_succ_apply', mayaMem_shiftUp]
      change mayaMem (shiftMaya (Int.ofNat k) M) (z - 1) ↔ _
      rw [ih]
      have : z - 1 - Int.ofNat k = z - Int.ofNat (k + 1) := by
        change z - 1 - (k : ℤ) = z - ((k + 1 : ℕ) : ℤ); push_cast; omega
      rw [this]
  | negSucc k =>
    induction k generalizing z with
    | zero =>
      change mayaMem (shiftDown^[1] M) z ↔ _
      rw [Function.iterate_one, mayaMem_shiftDown]
      have : z + 1 = z - Int.negSucc 0 := by omega
      rw [this]
    | succ k ih =>
      change mayaMem (shiftDown^[k + 1 + 1] M) z ↔ _
      rw [Function.iterate_succ_apply', mayaMem_shiftDown]
      change mayaMem (shiftMaya (Int.negSucc k) M) (z + 1) ↔ _
      rw [ih]
      have : z + 1 - Int.negSucc k = z - Int.negSucc (k + 1) := by omega
      rw [this]

lemma shiftMaya_neg (c : ℤ) (M : Finset ℕ × Finset ℕ) :
    shiftMaya (-c) (shiftMaya c M) = M := by
  apply mayaMem_ext; intro z
  rw [mayaMem_shiftMaya, mayaMem_shiftMaya]
  have : z - -c - c = z := by omega
  rw [this]

lemma mayaCharge_shiftDown (M : Finset ℕ × Finset ℕ) :
    mayaCharge (shiftDown M) = mayaCharge M - 1 := by
  have := mayaCharge_shiftUp (shiftDown M)
  rw [shiftUp_shiftDown] at this
  omega

lemma mayaCharge_shiftMaya (c : ℤ) (M : Finset ℕ × Finset ℕ) :
    mayaCharge (shiftMaya c M) = mayaCharge M + c := by
  cases c with
  | ofNat k =>
    induction k with
    | zero => simp [shiftMaya]
    | succ k ih =>
      change mayaCharge (shiftUp^[k + 1] M) = _
      rw [Function.iterate_succ_apply', mayaCharge_shiftUp]
      change mayaCharge (shiftUp^[k] M) = mayaCharge M + (k : ℤ) at ih
      change mayaCharge (shiftUp^[k] M) + 1 = mayaCharge M + ((k + 1 : ℕ) : ℤ)
      push_cast; omega
  | negSucc k =>
    induction k with
    | zero =>
      change mayaCharge (shiftDown^[1] M) = _
      rw [Function.iterate_one, mayaCharge_shiftDown]; omega
    | succ k ih =>
      change mayaCharge (shiftDown^[k + 1 + 1] M) = _
      rw [Function.iterate_succ_apply', mayaCharge_shiftDown]
      change mayaCharge (shiftDown^[k + 1] M) = mayaCharge M + Int.negSucc k at ih
      omega

lemma mayaWeight_shiftDown (M : Finset ℕ × Finset ℕ) :
    (mayaWeight (shiftDown M) : ℤ) = (mayaWeight M : ℤ) - mayaCharge M + 1 := by
  have hw := mayaWeight_shiftUp (shiftDown M)
  have hc := mayaCharge_shiftDown M
  rw [shiftUp_shiftDown] at hw
  omega

/-- Shifting two Maya diagrams of the same charge by `c` preserves their weight difference. -/
lemma mayaWeight_shiftMaya_sub {M₁ M₂ : Finset ℕ × Finset ℕ} (c : ℤ)
    (hch : mayaCharge M₁ = mayaCharge M₂) :
    (mayaWeight (shiftMaya c M₁) : ℤ) - (mayaWeight (shiftMaya c M₂) : ℤ) =
      (mayaWeight M₁ : ℤ) - (mayaWeight M₂ : ℤ) := by
  cases c with
  | ofNat k =>
    induction k with
    | zero => simp [shiftMaya]
    | succ k ih =>
      change (mayaWeight (shiftUp^[k + 1] M₁) : ℤ) - (mayaWeight (shiftUp^[k + 1] M₂) : ℤ) = _
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        mayaWeight_shiftUp, mayaWeight_shiftUp]
      have hck : mayaCharge (shiftUp^[k] M₁) = mayaCharge (shiftUp^[k] M₂) := by
        have h1 := mayaCharge_shiftMaya (Int.ofNat k) M₁
        have h2 := mayaCharge_shiftMaya (Int.ofNat k) M₂
        simp only [shiftMaya] at h1 h2; omega
      change (mayaWeight (shiftUp^[k] M₁) : ℤ) - (mayaWeight (shiftUp^[k] M₂) : ℤ) = _ at ih
      omega
  | negSucc k =>
    induction k with
    | zero =>
      change (mayaWeight (shiftDown^[1] M₁) : ℤ) - (mayaWeight (shiftDown^[1] M₂) : ℤ) = _
      simp only [Function.iterate_one]
      rw [mayaWeight_shiftDown, mayaWeight_shiftDown, hch]; omega
    | succ k ih =>
      change (mayaWeight (shiftDown^[k + 1 + 1] M₁) : ℤ) - (mayaWeight (shiftDown^[k + 1 + 1] M₂) : ℤ) = _
      rw [Function.iterate_succ_apply' shiftDown (k + 1) M₁,
        Function.iterate_succ_apply' shiftDown (k + 1) M₂,
        mayaWeight_shiftDown, mayaWeight_shiftDown]
      have hck : mayaCharge (shiftDown^[k + 1] M₁) = mayaCharge (shiftDown^[k + 1] M₂) := by
        have h1 := mayaCharge_shiftMaya (Int.negSucc k) M₁
        have h2 := mayaCharge_shiftMaya (Int.negSucc k) M₂
        simp only [shiftMaya] at h1 h2; omega
      change (mayaWeight (shiftDown^[k + 1] M₁) : ℤ) - (mayaWeight (shiftDown^[k + 1] M₂) : ℤ) = _ at ih
      omega

/-- Delete row `i` from a Young diagram `μ`. -/
def removeRow (μ : YoungDiagram) (i : ℕ) : YoungDiagram where
  cells := (Finset.range (μ.colLen 0) ×ˢ Finset.range (μ.rowLen 0)).filter fun c =>
    (if c.1 < i then c.1 else c.1 + 1, c.2) ∈ μ
  isLowerSet := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hle hmem
    have ha : a' ≤ a := hle.1
    have hb : b' ≤ b := hle.2
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hidx : (if a' < i then a' else a' + 1) ≤ (if a < i then a else a + 1) := by
      split_ifs <;> omega
    exact μ.isLowerSet (Prod.mk_le_mk.mpr ⟨hidx, hb⟩) hmem.2

lemma mem_removeRow (μ : YoungDiagram) (i a b : ℕ) :
    (a, b) ∈ removeRow μ i ↔ (if a < i then a else a + 1, b) ∈ μ := by
  change (a, b) ∈ (removeRow μ i).cells ↔ _
  simp only [removeRow, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩
    · have hcol : (if a < i then a else a + 1) < μ.colLen 0 :=
        lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).mp h) (μ.colLen_anti 0 b (Nat.zero_le b))
      split_ifs at hcol <;> omega
    · exact lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_rowLen).mp h) (μ.rowLen_anti 0 _ (Nat.zero_le _))

lemma rowLen_removeRow (μ : YoungDiagram) (i a : ℕ) :
    (removeRow μ i).rowLen a = if a < i then μ.rowLen a else μ.rowLen (a + 1) := by
  apply le_antisymm
  · by_contra hgt
    have hmem : (a, if a < i then μ.rowLen a else μ.rowLen (a + 1)) ∈ removeRow μ i :=
      (YoungDiagram.mem_iff_lt_rowLen).mpr (not_le.mp hgt)
    rw [mem_removeRow, YoungDiagram.mem_iff_lt_rowLen] at hmem
    split_ifs at hmem <;> omega
  · by_contra hlt
    have hlt' : (removeRow μ i).rowLen a < if a < i then μ.rowLen a else μ.rowLen (a + 1) := not_le.mp hlt
    have hmem : (a, (removeRow μ i).rowLen a) ∈ removeRow μ i := by
      rw [mem_removeRow, YoungDiagram.mem_iff_lt_rowLen]
      split_ifs at hlt' ⊢ <;> exact hlt'
    have := (YoungDiagram.mem_iff_lt_rowLen).mp hmem
    omega

lemma removeRow_card (μ : YoungDiagram) {i : ℕ} (hi : i < μ.colLen 0) :
    (removeRow μ i).card + μ.rowLen i = μ.card := by
  have hcol : (removeRow μ i).colLen 0 = μ.colLen 0 - 1 := by
    apply le_antisymm
    · by_contra hgt
      have hmem : (μ.colLen 0 - 1, 0) ∈ removeRow μ i :=
        (YoungDiagram.mem_iff_lt_colLen).mpr (not_le.mp hgt)
      rw [mem_removeRow] at hmem
      have hlt : (if μ.colLen 0 - 1 < i then μ.colLen 0 - 1 else μ.colLen 0 - 1 + 1) < μ.colLen 0 :=
        (YoungDiagram.mem_iff_lt_colLen).mp hmem
      split_ifs at hlt <;> omega
    · by_cases h0 : μ.colLen 0 = 1
      · omega
      · have hmem : (μ.colLen 0 - 2, 0) ∈ removeRow μ i := by
          rw [mem_removeRow, YoungDiagram.mem_iff_lt_colLen]
          split_ifs <;> omega
        have := (YoungDiagram.mem_iff_lt_colLen).mp hmem
        omega
  rw [yd_card_eq_sum_rowLen, yd_card_eq_sum_rowLen, hcol]
  simp_rw [rowLen_removeRow]
  have hsplit1 : Finset.range (μ.colLen 0 - 1) = Finset.range i ∪ Finset.Ico i (μ.colLen 0 - 1) := by
    ext a; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.range i) (Finset.Ico i (μ.colLen 0 - 1)) := by
    rw [Finset.disjoint_left]; intro a h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hsplit2 : Finset.range (μ.colLen 0) =
      (Finset.range i ∪ {i}) ∪ Finset.Ico (i + 1) (μ.colLen 0) := by
    ext a; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
  have hdisj2a : Disjoint (Finset.range i) {i} := by simp
  have hdisj2b : Disjoint (Finset.range i ∪ {i}) (Finset.Ico (i + 1) (μ.colLen 0)) := by
    rw [Finset.disjoint_left]; intro a h1 h2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2b,
    Finset.sum_union hdisj2a, Finset.sum_singleton]
  have hA : ∑ a ∈ Finset.range i, (if a < i then μ.rowLen a else μ.rowLen (a + 1)) =
      ∑ a ∈ Finset.range i, μ.rowLen a :=
    Finset.sum_congr rfl fun a ha => if_pos (Finset.mem_range.mp ha)
  have hB : ∑ a ∈ Finset.Ico i (μ.colLen 0 - 1), (if a < i then μ.rowLen a else μ.rowLen (a + 1)) =
      ∑ a ∈ Finset.Ico (i + 1) (μ.colLen 0), μ.rowLen a := by
    refine Finset.sum_bij (fun a _ => a + 1) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_Ico] at ha ⊢; omega
    · intro a₁ _ a₂ _ h; omega
    · intro b hb; simp only [Finset.mem_Ico] at hb ⊢; exact ⟨b - 1, ⟨by omega, by omega⟩, by omega⟩
    · intro a ha
      have hge : ¬ a < i := by have := (Finset.mem_Ico.mp ha).1; omega
      simp [hge]
  rw [hA, hB]; omega

/-- Insert a row of length `s ≥ 1` into `ν` at its unique sorted position `k = ν.colLen (s - 1)`. -/
def insertRow (ν : YoungDiagram) (s : ℕ) : YoungDiagram where
  cells := (Finset.range (ν.colLen 0 + 1) ×ˢ Finset.range (max (ν.rowLen 0) s)).filter fun c =>
    let k := ν.colLen (s - 1)
    if c.1 < k then (c.1, c.2) ∈ ν
    else if c.1 = k then c.2 < s
    else (c.1 - 1, c.2) ∈ ν
  isLowerSet := by
    let k := ν.colLen (s - 1)
    have hlt_k : ∀ a < k, s ≤ ν.rowLen a := by
      intro a ha
      have hmem : (a, s - 1) ∈ ν := (YoungDiagram.mem_iff_lt_colLen).mpr ha
      have hrl := (YoungDiagram.mem_iff_lt_rowLen).mp hmem
      omega
    have hge_k : ∀ a, k ≤ a → ν.rowLen a ≤ s - 1 := by
      intro a ha
      by_contra hgt
      have hmem : (a, s - 1) ∈ ν := (YoungDiagram.mem_iff_lt_rowLen).mpr (by omega)
      have := (YoungDiagram.mem_iff_lt_colLen).mp hmem
      omega
    rintro ⟨a, b⟩ ⟨a', b'⟩ hle hmem
    have ha : a' ≤ a := hle.1
    have hb : b' ≤ b := hle.2
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    change (if a' < k then (a', b') ∈ ν else if a' = k then b' < s else (a' - 1, b') ∈ ν)
    have hm2 : if a < k then (a, b) ∈ ν else if a = k then b < s else (a - 1, b) ∈ ν := hmem.2
    split_ifs at hm2 ⊢ with h1 h2 h3 h4 h5 h6
    · exact ν.isLowerSet (Prod.mk_le_mk.mpr ⟨ha, hb⟩) hm2
    · exact (YoungDiagram.mem_iff_lt_rowLen).mpr (lt_of_le_of_lt hb (lt_of_lt_of_le hm2 (hlt_k a' h1)))
    · have : b < ν.rowLen (a - 1) := (YoungDiagram.mem_iff_lt_rowLen).mp hm2
      have : ν.rowLen (a - 1) ≤ ν.rowLen a' := ν.rowLen_anti a' (a - 1) (by omega)
      exact (YoungDiagram.mem_iff_lt_rowLen).mpr (by omega)
    · omega
    · omega
    · have : b < ν.rowLen (a - 1) := (YoungDiagram.mem_iff_lt_rowLen).mp hm2
      have : ν.rowLen (a - 1) ≤ s - 1 := hge_k (a - 1) (by omega)
      omega
    · omega
    · omega
    · exact ν.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, hb⟩) hm2

lemma mem_insertRow (ν : YoungDiagram) (s a b : ℕ) :
    (a, b) ∈ insertRow ν s ↔
      if a < ν.colLen (s - 1) then (a, b) ∈ ν
      else if a = ν.colLen (s - 1) then b < s
      else (a - 1, b) ∈ ν := by
  change (a, b) ∈ (insertRow ν s).cells ↔ _
  simp only [insertRow, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩
    · have hk0 : ν.colLen (s - 1) ≤ ν.colLen 0 := ν.colLen_anti 0 (s - 1) (Nat.zero_le _)
      split_ifs at h with h1 h2
      · omega
      · omega
      · have := lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).mp h) (ν.colLen_anti 0 b (Nat.zero_le b))
        omega
    · split_ifs at h with h1 h2
      · have := lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_rowLen).mp h) (ν.rowLen_anti 0 a (Nat.zero_le a))
        omega
      · omega
      · have := lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_rowLen).mp h) (ν.rowLen_anti 0 (a - 1) (Nat.zero_le _))
        omega

lemma rowLen_insertRow (ν : YoungDiagram) (s a : ℕ) :
    (insertRow ν s).rowLen a =
      if a < ν.colLen (s - 1) then ν.rowLen a
      else if a = ν.colLen (s - 1) then s
      else ν.rowLen (a - 1) := by
  apply le_antisymm
  · by_contra hgt
    have hmem := (YoungDiagram.mem_iff_lt_rowLen).mpr (not_le.mp hgt)
    rw [mem_insertRow] at hmem
    split_ifs at hmem with h1 h2
    · have := (YoungDiagram.mem_iff_lt_rowLen).mp hmem; omega
    · omega
    · have := (YoungDiagram.mem_iff_lt_rowLen).mp hmem; omega
  · by_contra hlt
    have hlt' := not_le.mp hlt
    have hmem : (a, (insertRow ν s).rowLen a) ∈ insertRow ν s := by
      rw [mem_insertRow]
      split_ifs at hlt' ⊢ with h1 h2
      · exact (YoungDiagram.mem_iff_lt_rowLen).mpr hlt'
      · exact hlt'
      · exact (YoungDiagram.mem_iff_lt_rowLen).mpr hlt'
    have := (YoungDiagram.mem_iff_lt_rowLen).mp hmem
    omega

lemma removeRow_insertRow (ν : YoungDiagram) (s : ℕ) :
    removeRow (insertRow ν s) (ν.colLen (s - 1)) = ν := by
  apply yd_ext_rowLen; intro a
  rw [rowLen_removeRow, rowLen_insertRow, rowLen_insertRow]
  split_ifs with h1 h2 h3
  · rfl
  · omega
  · omega
  · rw [Nat.add_sub_cancel]

lemma insertRow_hook_one (ν : YoungDiagram) {s : ℕ} (hs : 1 ≤ s) :
    (ν.colLen (s - 1), s - 1) ∈ insertRow ν s ∧
    hook (insertRow ν s) (ν.colLen (s - 1), s - 1) = 1 := by
  let k := ν.colLen (s - 1)
  have hmem : (k, s - 1) ∈ insertRow ν s := by
    rw [mem_insertRow]; simp [k]; omega
  refine ⟨hmem, ?_⟩
  have hrl : (insertRow ν s).rowLen k = s := by
    rw [rowLen_insertRow]; simp [k]
  have hcl : (insertRow ν s).colLen (s - 1) = k + 1 := by
    apply le_antisymm
    · by_contra hgt
      have hm := (YoungDiagram.mem_iff_lt_colLen).mpr (not_le.mp hgt)
      rw [mem_insertRow] at hm
      have h1 : ¬ k + 1 < k := by omega
      have h2 : k + 1 ≠ k := by omega
      simp only [k, h1, h2, ↓reduceIte, Nat.add_sub_cancel] at hm
      have := (YoungDiagram.mem_iff_lt_colLen).mp hm
      omega
    · have := (YoungDiagram.mem_iff_lt_colLen).mp hmem
      omega
  unfold hook; dsimp only
  change (insertRow ν s).rowLen k - (s - 1) + ((insertRow ν s).colLen (s - 1) - k) - 1 = 1
  rw [hrl, hcl]; omega

lemma insertRow_removeRow_of_hook_one {μ : YoungDiagram} {i j : ℕ}
    (hmem : (i, j) ∈ μ) (hhook : hook μ (i, j) = 1) :
    j + 1 = μ.rowLen i ∧ i + 1 = μ.colLen j ∧
    (removeRow μ i).colLen (μ.rowLen i - 1) = i ∧
    insertRow (removeRow μ i) (μ.rowLen i) = μ := by
  have h1 : j < μ.rowLen i := (YoungDiagram.mem_iff_lt_rowLen).mp hmem
  have h2 : i < μ.colLen j := (YoungDiagram.mem_iff_lt_colLen).mp hmem
  unfold hook at hhook; dsimp only at hhook
  have hj : j + 1 = μ.rowLen i := by omega
  have hi : i + 1 = μ.colLen j := by omega
  have hcl : (removeRow μ i).colLen (μ.rowLen i - 1) = i := by
    have hj' : μ.rowLen i - 1 = j := by omega
    rw [hj']
    apply le_antisymm
    · by_contra hgt
      have hm := (YoungDiagram.mem_iff_lt_colLen).mpr (not_le.mp hgt)
      rw [mem_removeRow] at hm
      have hlt : ¬ i < i := lt_irrefl i
      simp only [hlt, ↓reduceIte] at hm
      have := (YoungDiagram.mem_iff_lt_colLen).mp hm
      omega
    · cases i with
      | zero => exact Nat.zero_le _
      | succ i' =>
        have hm : (i', j) ∈ removeRow μ (i' + 1) := by
          rw [mem_removeRow]; simp only [Nat.lt_succ_self, ↓reduceIte]
          exact (YoungDiagram.mem_iff_lt_colLen).mpr (by omega)
        have := (YoungDiagram.mem_iff_lt_colLen).mp hm
        omega
  refine ⟨hj, hi, hcl, ?_⟩
  apply yd_ext_rowLen; intro a
  rw [rowLen_insertRow, hcl, rowLen_removeRow, rowLen_removeRow]
  split_ifs with hlt heq hlt2
  · rfl
  · subst heq; rfl
  · omega
  · rw [show a - 1 + 1 = a by omega]

/-- Bijection between 1-hooks of arbitrary Maya diagrams `(M, q)` and pairs `(M', s)` with `1 ≤ s`,
    preserving charge and decreasing weight by `s`. -/
lemma maya_1hook_equiv :
    ∃ e : {x : (Finset ℕ × Finset ℕ) × ℤ // mayaMem x.1 x.2 ∧ ¬ mayaMem x.1 (x.2 - 1)} ≃
          {y : (Finset ℕ × Finset ℕ) × ℕ // 1 ≤ y.2},
      ∀ x, mayaCharge (e x).1.1 = mayaCharge x.1.1 ∧
           mayaWeight (e x).1.1 + (e x).1.2 = mayaWeight x.1.1 := by
  classical
  have hshift_inv : ∀ (c : ℤ) (M : Finset ℕ × Finset ℕ), shiftMaya c (shiftMaya (-c) M) = M := by
    intro c M; apply mayaMem_ext; intro z
    rw [mayaMem_shiftMaya, mayaMem_shiftMaya]
    have : z - c - -c = z := by omega
    rw [this]
  have hzero_ch : ∀ M : Finset ℕ × Finset ℕ,
      (shiftMaya (-mayaCharge M) M).1.card = (shiftMaya (-mayaCharge M) M).2.card := by
    intro M
    have h0 : mayaCharge (shiftMaya (-mayaCharge M) M) = 0 := by rw [mayaCharge_shiftMaya]; omega
    change ((shiftMaya (-mayaCharge M) M).1.card : ℤ) - ((shiftMaya (-mayaCharge M) M).2.card : ℤ) = 0 at h0
    omega
  -- Step 1: split off charge `c = mayaCharge M`, reducing to charge-0 Maya diagrams `(M0, q0)`.
  let e1 : {x : (Finset ℕ × Finset ℕ) × ℤ // mayaMem x.1 x.2 ∧ ¬ mayaMem x.1 (x.2 - 1)} ≃
      ℤ × (Σ M0 : {M : Finset ℕ × Finset ℕ // M.1.card = M.2.card},
        {q0 : ℤ // mayaMem M0.1 q0 ∧ ¬ mayaMem M0.1 (q0 - 1)}) :=
    { toFun := fun x =>
        (mayaCharge x.1.1, ⟨⟨shiftMaya (-mayaCharge x.1.1) x.1.1, hzero_ch x.1.1⟩,
          ⟨x.1.2 - mayaCharge x.1.1, by
            rw [mayaMem_shiftMaya, mayaMem_shiftMaya]
            have ha : x.1.2 - mayaCharge x.1.1 - -mayaCharge x.1.1 = x.1.2 := by omega
            have hb : x.1.2 - mayaCharge x.1.1 - 1 - -mayaCharge x.1.1 = x.1.2 - 1 := by omega
            rw [ha, hb]; exact x.2⟩⟩)
      invFun := fun y =>
        ⟨⟨shiftMaya y.1 y.2.1.1, y.2.2.1 + y.1⟩, by
          rw [mayaMem_shiftMaya, mayaMem_shiftMaya]
          have ha : y.2.2.1 + y.1 - y.1 = y.2.2.1 := by omega
          have hb : y.2.2.1 + y.1 - 1 - y.1 = y.2.2.1 - 1 := by omega
          rw [ha, hb]; exact y.2.2.2⟩
      left_inv := fun ⟨⟨M, q⟩, _, _⟩ => by
        apply Subtype.ext; dsimp only; ext1
        · exact hshift_inv (mayaCharge M) M
        · omega
      right_inv := fun ⟨c, ⟨⟨M0, h0⟩, ⟨q0, h1, h2⟩⟩⟩ => by
        have hch : mayaCharge (shiftMaya c M0) = c := by
          rw [mayaCharge_shiftMaya]; unfold mayaCharge; rw [h0]; omega
        dsimp only
        ext1
        · exact hch
        · have hM : (⟨shiftMaya (-mayaCharge (shiftMaya c M0)) (shiftMaya c M0),
              hzero_ch (shiftMaya c M0)⟩ : {M : Finset ℕ × Finset ℕ // M.1.card = M.2.card}) = ⟨M0, h0⟩ := by
            apply Subtype.ext; dsimp only; rw [hch]; exact shiftMaya_neg c M0
          refine Sigma.ext hM ?_
          have hval : ∀ (A : {M : Finset ℕ × Finset ℕ // M.1.card = M.2.card}) (hA : A = ⟨M0, h0⟩)
              (v : {z : ℤ // mayaMem A.1 z ∧ ¬ mayaMem A.1 (z - 1)}),
              v.1 = q0 → HEq v (⟨q0, h1, h2⟩ : {z : ℤ // mayaMem M0 z ∧ ¬ mayaMem M0 (z - 1)}) := by
            rintro _ rfl ⟨v, hv⟩ rfl; exact HEq.rfl
          exact hval _ hM _ (by dsimp only; omega) }
  -- Step 2: charge-0 Maya diagrams with a 1-hook ≃ `YoungDiagram`s with a 1-hook.
  let eM : {M : Finset ℕ × Finset ℕ // M.1.card = M.2.card} ≃ YoungDiagram :=
    { toFun := fun M => mayaToYD M.1 M.2
      invFun := fun μ => ⟨ydToMaya μ, ydToMaya_charge_zero μ⟩
      left_inv := fun ⟨M, h0⟩ => Subtype.ext (ydToMaya_mayaToYD M h0)
      right_inv := fun μ => mayaToYD_ydToMaya μ }
  let eHook : ∀ M0 : {M : Finset ℕ × Finset ℕ // M.1.card = M.2.card},
      {q0 : ℤ // mayaMem M0.1 q0 ∧ ¬ mayaMem M0.1 (q0 - 1)} ≃
      {c : ℕ × ℕ // c ∈ eM M0 ∧ hook (eM M0) c = 1} := fun M0 =>
    let eq0 := Classical.choice (yd_hooks_equiv (mayaToYD M0.1 M0.2) le_rfl)
    let hM : ydToMaya (mayaToYD M0.1 M0.2) = M0.1 := ydToMaya_mayaToYD M0.1 M0.2
    (Equiv.subtypeEquivRight fun z => by simp [hM]).trans eq0.symm
  let eSigma : (Σ μ : YoungDiagram, {c : ℕ × ℕ // c ∈ μ ∧ hook μ c = 1}) ≃
      {x : YoungDiagram × (ℕ × ℕ) // x.2 ∈ x.1 ∧ hook x.1 x.2 = 1} :=
    { toFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      invFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let e2 : (Σ M0 : {M : Finset ℕ × Finset ℕ // M.1.card = M.2.card},
        {q0 : ℤ // mayaMem M0.1 q0 ∧ ¬ mayaMem M0.1 (q0 - 1)}) ≃
      {x : YoungDiagram × (ℕ × ℕ) // x.2 ∈ x.1 ∧ hook x.1 x.2 = 1} :=
    (Equiv.sigmaCongr eM eHook).trans eSigma
  -- Step 3: `YoungDiagram` with a 1-hook ≃ `(ν, s)` with `1 ≤ s`.
  let e3 : {x : YoungDiagram × (ℕ × ℕ) // x.2 ∈ x.1 ∧ hook x.1 x.2 = 1} ≃
      {y : YoungDiagram × ℕ // 1 ≤ y.2} :=
    { toFun := fun x =>
        ⟨⟨removeRow x.1.1 x.1.2.1, x.1.1.rowLen x.1.2.1⟩, by
          have := (YoungDiagram.mem_iff_lt_rowLen).mp (show (x.1.2.1, x.1.2.2) ∈ x.1.1 from x.2.1)
          omega⟩
      invFun := fun y =>
        ⟨⟨insertRow y.1.1 y.1.2, (y.1.1.colLen (y.1.2 - 1), y.1.2 - 1)⟩,
          insertRow_hook_one y.1.1 y.2⟩
      left_inv := fun ⟨⟨μ, ⟨i, j⟩⟩, hmem, hhook⟩ => by
        dsimp only at hmem hhook
        obtain ⟨hj, _, hcl, hins⟩ := insertRow_removeRow_of_hook_one hmem hhook
        apply Subtype.ext; dsimp only; ext1
        · exact hins
        · ext <;> dsimp only <;> omega
      right_inv := fun ⟨⟨ν, s⟩, _⟩ => by
        apply Subtype.ext; dsimp only; ext1
        · exact removeRow_insertRow ν s
        · rw [rowLen_insertRow]; simp }
  -- Step 4: recombine charge `c` with `(ν, s)`.
  let e4 : ℤ × {y : YoungDiagram × ℕ // 1 ≤ y.2} ≃
      {y : (Finset ℕ × Finset ℕ) × ℕ // 1 ≤ y.2} :=
    { toFun := fun p => ⟨⟨shiftMaya p.1 (ydToMaya p.2.1.1), p.2.1.2⟩, p.2.2⟩
      invFun := fun y =>
        (mayaCharge y.1.1, ⟨⟨mayaToYD (shiftMaya (-mayaCharge y.1.1) y.1.1) (hzero_ch y.1.1),
          y.1.2⟩, y.2⟩)
      left_inv := fun ⟨c, ⟨⟨ν, s⟩, _⟩⟩ => by
        have hch : mayaCharge (shiftMaya c (ydToMaya ν)) = c := by
          rw [mayaCharge_shiftMaya]; unfold mayaCharge; rw [ydToMaya_charge_zero]; omega
        dsimp only
        ext1
        · exact hch
        · apply Subtype.ext; dsimp only; ext1
          · apply ydToMaya_injective; dsimp only; rw [ydToMaya_mayaToYD, hch, shiftMaya_neg]
          · rfl
      right_inv := fun ⟨⟨M, s⟩, _⟩ => by
        apply Subtype.ext; dsimp only; ext1
        · rw [ydToMaya_mayaToYD]; exact hshift_inv (mayaCharge M) M
        · rfl }
  let e := e1.trans ((Equiv.prodCongr (Equiv.refl ℤ) (e2.trans e3)).trans e4)
  refine ⟨e, fun ⟨⟨M, q⟩, h1, h2⟩ => ?_⟩
  let c := mayaCharge M
  let M0 := shiftMaya (-c) M
  have hM0 : M0.1.card = M0.2.card := by
    have h0 : mayaCharge M0 = 0 := by dsimp only [M0]; rw [mayaCharge_shiftMaya]; omega
    unfold mayaCharge at h0; omega
  let μ := mayaToYD M0 hM0
  let p2 := e2 ⟨⟨M0, hM0⟩, ⟨q - c, by
    dsimp only [M0]; rw [mayaMem_shiftMaya, mayaMem_shiftMaya]
    have ha : q - c - -c = q := by omega
    have hb : q - c - 1 - -c = q - 1 := by omega
    rw [ha, hb]; exact ⟨h1, h2⟩⟩⟩
  have hp2_fst : p2.1.1 = μ := rfl
  let p3 := e3 p2
  have he_val : e ⟨⟨M, q⟩, h1, h2⟩ = ⟨⟨shiftMaya c (ydToMaya p3.1.1), p3.1.2⟩, p3.2⟩ := rfl
  rw [he_val]
  dsimp only
  constructor
  · rw [mayaCharge_shiftMaya]
    have : mayaCharge (ydToMaya p3.1.1) = 0 := by unfold mayaCharge; rw [ydToMaya_charge_zero]; omega
    omega
  · have hch0 : mayaCharge (ydToMaya p3.1.1) = mayaCharge M0 := by
      unfold mayaCharge; rw [ydToMaya_charge_zero, hM0]; omega
    have hdiff := mayaWeight_shiftMaya_sub (M₁ := ydToMaya p3.1.1) (M₂ := M0) c hch0
    have hback : shiftMaya c M0 = M := hshift_inv c M
    rw [hback] at hdiff
    have hcard : p3.1.1.card + p3.1.2 = p2.1.1.card := by
      rcases p2 with ⟨⟨μ', ⟨i, j⟩⟩, hm, _⟩
      dsimp only [p3, e3]
      have hi : i < μ'.colLen 0 :=
        lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_colLen).mp hm) (μ'.colLen_anti 0 j (Nat.zero_le j))
      exact removeRow_card μ' hi
    rw [hp2_fst, yd_card_eq_mayaWeight p3.1.1, mayaToYD_card] at hcard
    omega


/-! #### 4.3. Runner decomposition on self-conjugate Maya diagrams `SC n` -/

lemma mul_add_div_eq {q t r : ℕ} (hr : r < t) : (q * t + r) / t = q := by
  rw [mul_comm q t, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]

lemma mul_add_mod_eq {q t r : ℕ} (hr : r < t) : (q * t + r) % t = r := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]

lemma mul_add_inj_div {q₁ q₂ t r : ℕ} (hr : r < t) (h : q₁ * t + r = q₂ * t + r) : q₁ = q₂ := by
  have := congrArg (· / t) h
  rwa [mul_add_div_eq hr, mul_add_div_eq hr] at this

lemma div_mul_add_mod_eq (x t : ℕ) : (x / t) * t + x % t = x := by
  rw [mul_comm]; exact Nat.div_add_mod x t

/-- Weight of a self-conjugate Maya diagram `P : Finset ℕ`. -/
def scWeight (P : Finset ℕ) : ℕ := ∑ x ∈ P, (2 * x + 1)

/-- Positive runner `r` of `P : Finset ℕ` modulo `t`. -/
def runnerPos (t : ℕ) (P : Finset ℕ) (r : ℕ) : Finset ℕ :=
  (P.filter (fun x => x % t = r)).image (fun x => x / t)

/-- Maya diagram on runner `r` of `(P, P)` modulo `t`. -/
def runnerPair (t : ℕ) (P : Finset ℕ) (r : ℕ) : Finset ℕ × Finset ℕ :=
  (runnerPos t P r, runnerPos t P (t - 1 - r))

lemma mem_runnerPos {t r q : ℕ} {P : Finset ℕ} (hr : r < t) :
    q ∈ runnerPos t P r ↔ q * t + r ∈ P := by
  unfold runnerPos
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hxP, hxmod⟩, rfl⟩
    have h1 := div_mul_add_mod_eq x t
    rw [hxmod] at h1
    rwa [h1]
  · intro hmem
    exact ⟨q * t + r, ⟨hmem, mul_add_mod_eq hr⟩, mul_add_div_eq hr⟩

lemma mayaMem_runnerPair {t r : ℕ} (_ht : 1 ≤ t) (hr : r < t) (P : Finset ℕ) (q : ℤ) :
    mayaMem (runnerPair t P r) q ↔ mayaMem (P, P) (q * (t : ℤ) + (r : ℤ)) := by
  unfold mayaMem runnerPair
  dsimp only
  by_cases hq : 0 ≤ q
  · have hqt : 0 ≤ q * (t : ℤ) + (r : ℤ) := by nlinarith
    simp only [hq, hqt, ↓reduceIte]
    rw [mem_runnerPos hr]
    have hto : (q * (t : ℤ) + (r : ℤ)).toNat = q.toNat * t + r := by
      have hqeq : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
      have h1 : ((q.toNat * t + r : ℕ) : ℤ) = q * (t : ℤ) + (r : ℤ) := by
        push_cast; rw [hqeq]
      omega
    rw [hto]
  · have hqt : ¬ (0 : ℤ) ≤ q * (t : ℤ) + (r : ℤ) := by nlinarith
    simp only [hq, hqt, ↓reduceIte, not_iff_not]
    rw [mem_runnerPos (by omega : t - 1 - r < t)]
    have hto : (-1 - (q * (t : ℤ) + (r : ℤ))).toNat = (-1 - q).toNat * t + (t - 1 - r) := by
      have hq' : 0 ≤ -1 - q := by omega
      have hqeq : ((-1 - q).toNat : ℤ) = -1 - q := Int.toNat_of_nonneg hq'
      have htr : ((t - 1 - r : ℕ) : ℤ) = (t : ℤ) - 1 - (r : ℤ) := by omega
      have h1 : (((-1 - q).toNat * t + (t - 1 - r) : ℕ) : ℤ) = -1 - (q * (t : ℤ) + (r : ℤ)) := by
        push_cast; rw [hqeq, htr]; ring
      omega
    rw [hto]

/-- Recombine `P_rest` (avoiding residues `r` and `t - 1 - r` mod `t`) with a Maya diagram `M` on runner `r`. -/
def recombinePair (t r : ℕ) (P_rest : Finset ℕ) (M : Finset ℕ × Finset ℕ) : Finset ℕ :=
  P_rest ∪ M.1.image (fun q => q * t + r) ∪ M.2.image (fun q => q * t + (t - 1 - r))

lemma recombinePair_filter_and_runner {t r : ℕ} (hr : r < t) (hne : r ≠ t - 1 - r)
    {P_rest : Finset ℕ} (hrest : ∀ x ∈ P_rest, x % t ≠ r ∧ x % t ≠ t - 1 - r)
    (M : Finset ℕ × Finset ℕ) :
    (recombinePair t r P_rest M).filter (fun x => x % t ≠ r ∧ x % t ≠ t - 1 - r) = P_rest ∧
    runnerPair t (recombinePair t r P_rest M) r = M := by
  have hr' : t - 1 - r < t := by omega
  constructor
  · ext x
    simp only [Finset.mem_filter, recombinePair, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨(hx | ⟨q, _, rfl⟩) | ⟨q, _, rfl⟩, h1, h2⟩
      · exact hx
      · exact absurd (mul_add_mod_eq hr) h1
      · exact absurd (mul_add_mod_eq hr') h2
    · intro hx
      exact ⟨Or.inl (Or.inl hx), hrest x hx⟩
  · ext q
    · dsimp only [runnerPair]
      rw [mem_runnerPos hr]
      simp only [recombinePair, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ((hx | ⟨q', hq', heq⟩) | ⟨q', _, heq⟩)
        · exact absurd (mul_add_mod_eq hr) (hrest _ hx).1
        · exact mul_add_inj_div hr heq ▸ hq'
        · have := congrArg (· % t) heq
          rw [mul_add_mod_eq hr', mul_add_mod_eq hr] at this
          exact absurd this.symm hne
      · intro hq
        exact Or.inl (Or.inr ⟨q, hq, rfl⟩)
    · dsimp only [runnerPair]
      rw [mem_runnerPos hr']
      simp only [recombinePair, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ((hx | ⟨q', _, heq⟩) | ⟨q', hq', heq⟩)
        · exact absurd (mul_add_mod_eq hr') (hrest _ hx).2
        · have := congrArg (· % t) heq
          rw [mul_add_mod_eq hr, mul_add_mod_eq hr'] at this
          exact absurd this hne
        · exact mul_add_inj_div hr' heq ▸ hq'
      · intro hq
        exact Or.inr ⟨q, hq, rfl⟩

lemma recombinePair_runnerPair {t r : ℕ} (hr : r < t) (P : Finset ℕ) :
    recombinePair t r (P.filter (fun x => x % t ≠ r ∧ x % t ≠ t - 1 - r)) (runnerPair t P r) = P := by
  have hr' : t - 1 - r < t := by omega
  ext x
  simp only [recombinePair, runnerPair, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ((⟨hx, _⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
    · exact hx
    · exact (mem_runnerPos hr).mp hq
    · exact (mem_runnerPos hr').mp hq
  · intro hx
    have hdm := div_mul_add_mod_eq x t
    by_cases h1 : x % t = r
    · left; right
      rw [h1] at hdm
      exact ⟨x / t, (mem_runnerPos hr).mpr (hdm.symm ▸ hx), hdm⟩
    · by_cases h2 : x % t = t - 1 - r
      · right
        rw [h2] at hdm
        exact ⟨x / t, (mem_runnerPos hr').mpr (hdm.symm ▸ hx), hdm⟩
      · left; left; exact ⟨hx, h1, h2⟩

/-- Exact weight decomposition for a non-middle runner pair `(r, t - 1 - r)`. -/
lemma scWeight_recombinePair {t r : ℕ} (hr : r < t) (hne : r ≠ t - 1 - r)
    {P_rest : Finset ℕ} (hrest : ∀ x ∈ P_rest, x % t ≠ r ∧ x % t ≠ t - 1 - r)
    (M : Finset ℕ × Finset ℕ) :
    (scWeight (recombinePair t r P_rest M) : ℤ) =
      (scWeight P_rest : ℤ) +
      2 * (t : ℤ) * (mayaWeight M : ℤ) +
      (2 * (r : ℤ) + 1) * mayaCharge M := by
  have hr' : t - 1 - r < t := by omega
  have hd1 : Disjoint P_rest (M.1.image (fun q => q * t + r)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨q, _, rfl⟩
    exact (hrest _ hx1).1 (mul_add_mod_eq hr)
  have hd2 : Disjoint (P_rest ∪ M.1.image (fun q => q * t + r))
      (M.2.image (fun q => q * t + (t - 1 - r))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨q, _, rfl⟩
    rcases Finset.mem_union.mp hx1 with hx | hx
    · exact (hrest _ hx).2 (mul_add_mod_eq hr')
    · rcases Finset.mem_image.mp hx with ⟨q', _, heq⟩
      have := congrArg (· % t) heq
      rw [mul_add_mod_eq hr, mul_add_mod_eq hr'] at this
      exact hne this
  unfold scWeight recombinePair
  rw [Finset.sum_union hd2, Finset.sum_union hd1]
  have hs1 : ∑ x ∈ M.1.image (fun q => q * t + r), (2 * x + 1) =
      2 * t * (∑ q ∈ M.1, q) + (2 * r + 1) * M.1.card := by
    rw [Finset.sum_image (fun a _ b _ h => mul_add_inj_div hr h)]
    calc ∑ q ∈ M.1, (2 * (q * t + r) + 1)
        = ∑ q ∈ M.1, (2 * t * q + (2 * r + 1)) :=
          Finset.sum_congr rfl fun q _ => by ring
      _ = (∑ q ∈ M.1, 2 * t * q) + ∑ _q ∈ M.1, (2 * r + 1) := Finset.sum_add_distrib
      _ = 2 * t * (∑ q ∈ M.1, q) + (2 * r + 1) * M.1.card := by
          rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm M.1.card]
  have hs2 : ∑ x ∈ M.2.image (fun q => q * t + (t - 1 - r)), (2 * x + 1) =
      2 * t * (∑ q ∈ M.2, q) + (2 * (t - 1 - r) + 1) * M.2.card := by
    rw [Finset.sum_image (fun a _ b _ h => mul_add_inj_div hr' h)]
    calc ∑ q ∈ M.2, (2 * (q * t + (t - 1 - r)) + 1)
        = ∑ q ∈ M.2, (2 * t * q + (2 * (t - 1 - r) + 1)) :=
          Finset.sum_congr rfl fun q _ => by ring
      _ = (∑ q ∈ M.2, 2 * t * q) + ∑ _q ∈ M.2, (2 * (t - 1 - r) + 1) := Finset.sum_add_distrib
      _ = 2 * t * (∑ q ∈ M.2, q) + (2 * (t - 1 - r) + 1) * M.2.card := by
          rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm M.2.card]
  rw [hs1, hs2]
  unfold mayaWeight mayaCharge
  have hsum2 : ∑ k ∈ M.2, (k + 1) = (∑ k ∈ M.2, k) + M.2.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum2]
  have htr : ((t - 1 - r : ℕ) : ℤ) = (t : ℤ) - 1 - (r : ℤ) := by omega
  push_cast
  rw [htr]
  ring

/-- Exact count of `t`-hooks on any non-middle runner `r` (`r ≠ t - 1 - r`). -/
lemma card_runner_hooks_eq {t r n : ℕ} (ht : 1 ≤ t) (hr : r < t) (hne : r ≠ t - 1 - r) :
    Nat.card {x : Finset ℕ × ℤ //
      x.1 ∈ SC n ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - (t : ℤ)) ∧
      x.2 % (t : ℤ) = (r : ℤ)} =
    ∑ j ∈ Finset.Icc 1 (n / (2 * t)), qStar (n - 2 * t * j) := by
  obtain ⟨e1, he1⟩ := maya_1hook_equiv
  let T := (Finset.Icc 1 (n / (2 * t))).sigma (fun j => SC (n - 2 * t * j))
  have hTcard : T.card = ∑ j ∈ Finset.Icc 1 (n / (2 * t)), qStar (n - 2 * t * j) := by
    simp only [T, Finset.card_sigma, SC_card_eq_qStar]
  rw [← hTcard]
  let PValid := {P0 : Finset ℕ // ∀ x ∈ P0, x % t ≠ r ∧ x % t ≠ t - 1 - r}
  let Hook1 := {x : (Finset ℕ × Finset ℕ) × ℤ // mayaMem x.1 x.2 ∧ ¬ mayaMem x.1 (x.2 - 1)}
  let Shift1 := {y : (Finset ℕ × Finset ℕ) × ℕ // 1 ≤ y.2}
  -- Step 1: split `(P, z)` into `(P0, (M_r, q))` with weight `scWeight (recombinePair t r P0 M_r) = n`.
  let e_split : {x : Finset ℕ × ℤ //
      x.1 ∈ SC n ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - (t : ℤ)) ∧
      x.2 % (t : ℤ) = (r : ℤ)} ≃
      {p : PValid × Hook1 // scWeight (recombinePair t r p.1.1 p.2.1.1) = n} :=
    { toFun := fun x =>
        let P0 : PValid := ⟨x.1.1.filter (fun y => y % t ≠ r ∧ y % t ≠ t - 1 - r),
          fun _ hy => (Finset.mem_filter.mp hy).2⟩
        let q : ℤ := x.1.2 / (t : ℤ)
        have hzq : x.1.2 = q * (t : ℤ) + (r : ℤ) := by
          have := Int.ediv_mul_add_emod x.1.2 (t : ℤ)
          rw [x.2.2.2.2] at this; exact this.symm
        have hzq' : x.1.2 - (t : ℤ) = (q - 1) * (t : ℤ) + (r : ℤ) := by linarith
        let h1 : Hook1 := ⟨⟨runnerPair t x.1.1 r, q⟩, by
          rw [mayaMem_runnerPair ht hr, mayaMem_runnerPair ht hr, ← hzq, ← hzq']
          exact ⟨x.2.2.1, x.2.2.2.1⟩⟩
        ⟨(P0, h1), by
          dsimp only [P0, h1]
          rw [recombinePair_runnerPair hr x.1.1]
          exact mem_SC.mp x.2.1⟩
      invFun := fun p =>
        let P := recombinePair t r p.1.1.1 p.1.2.1.1
        let z := p.1.2.1.2 * (t : ℤ) + (r : ℤ)
        have hrun : runnerPair t P r = p.1.2.1.1 :=
          (recombinePair_filter_and_runner hr hne p.1.1.2 p.1.2.1.1).2
        ⟨(P, z), by
          refine ⟨mem_SC.mpr p.2, ?_, ?_, ?_⟩
          · rw [← mayaMem_runnerPair ht hr, hrun]; exact p.1.2.2.1
          · have hzq' : z - (t : ℤ) = (p.1.2.1.2 - 1) * (t : ℤ) + (r : ℤ) := by dsimp only [z]; ring
            rw [hzq', ← mayaMem_runnerPair ht hr, hrun]; exact p.1.2.2.2
          · dsimp only [z]
            rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]⟩
      left_inv := fun ⟨⟨P, z⟩, _, _, _, hmod⟩ => by
        apply Subtype.ext; dsimp only; ext1
        · exact recombinePair_runnerPair hr P
        · have := Int.ediv_mul_add_emod z (t : ℤ); rw [hmod] at this; exact this
      right_inv := fun ⟨⟨⟨P0, hP0⟩, ⟨⟨M, q⟩, _, _⟩⟩, _⟩ => by
        have hrec := recombinePair_filter_and_runner hr hne hP0 M
        apply Subtype.ext; dsimp only; ext1
        · exact Subtype.ext hrec.1
        · apply Subtype.ext; dsimp only; ext1
          · exact hrec.2
          · rw [Int.mul_add_ediv_right _ _ (by omega : (t : ℤ) ≠ 0),
              Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero] }
  -- Step 2: apply `e1 : Hook1 ≃ Shift1` on the second component!
  have hwt_eq : ∀ p : PValid × Hook1,
      (scWeight (recombinePair t r p.1.1 p.2.1.1) = n) ↔
      (scWeight (recombinePair t r p.1.1 (e1 p.2).1.1) + 2 * t * (e1 p.2).1.2 = n) := by
    intro ⟨P0, h1⟩
    have hw1 := scWeight_recombinePair hr hne P0.2 h1.1.1
    have hw2 := scWeight_recombinePair hr hne P0.2 (e1 h1).1.1
    have hc := he1 h1
    have hch : mayaCharge (e1 h1).1.1 = mayaCharge h1.1.1 := hc.1
    have hmw : (mayaWeight (e1 h1).1.1 : ℤ) + ((e1 h1).1.2 : ℤ) = (mayaWeight h1.1.1 : ℤ) := by
      exact_mod_cast hc.2
    have hrel : (scWeight (recombinePair t r P0.1 (e1 h1).1.1) : ℤ) +
        2 * (t : ℤ) * ((e1 h1).1.2 : ℤ) = (scWeight (recombinePair t r P0.1 h1.1.1) : ℤ) := by
      rw [hw1, hw2, hch, ← hmw]; ring
    have hrelN : scWeight (recombinePair t r P0.1 (e1 h1).1.1) + 2 * t * (e1 h1).1.2 =
        scWeight (recombinePair t r P0.1 h1.1.1) := by exact_mod_cast hrel
    dsimp only
    omega
  let e_apply : {p : PValid × Hook1 // scWeight (recombinePair t r p.1.1 p.2.1.1) = n} ≃
      {q : PValid × Shift1 // scWeight (recombinePair t r q.1.1 q.2.1.1) + 2 * t * q.2.1.2 = n} :=
    Equiv.subtypeEquiv (Equiv.prodCongr (Equiv.refl PValid) e1) hwt_eq
  -- Step 3: recombine `(P0, (M', j))` into `⟨j, P'⟩ ∈ T`!
  let e_join : {q : PValid × Shift1 //
      scWeight (recombinePair t r q.1.1 q.2.1.1) + 2 * t * q.2.1.2 = n} ≃ {y // y ∈ T} :=
    { toFun := fun q =>
        ⟨⟨q.1.2.1.2, recombinePair t r q.1.1.1 q.1.2.1.1⟩, by
          simp only [T, Finset.mem_sigma, Finset.mem_Icc]
          refine ⟨⟨q.1.2.2, ?_⟩, mem_SC.mpr (by have hq2 := q.2; unfold scWeight at hq2; omega)⟩
          have hmul : q.1.2.1.2 * (2 * t) ≤ n := by linarith [q.2]
          exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul⟩
      invFun := fun y =>
        have hy := y.2
        have hj : 1 ≤ y.1.1 := by simp only [T, Finset.mem_sigma, Finset.mem_Icc] at hy; exact hy.1.1
        have hjle : 2 * t * y.1.1 ≤ n := by
          simp only [T, Finset.mem_sigma, Finset.mem_Icc] at hy
          calc 2 * t * y.1.1 ≤ 2 * t * (n / (2 * t)) := Nat.mul_le_mul_left (2 * t) hy.1.2
            _ ≤ n := Nat.mul_div_le n (2 * t)
        have hP'n : scWeight y.1.2 = n - 2 * t * y.1.1 := by
          simp only [T, Finset.mem_sigma] at hy; exact mem_SC.mp hy.2
        ⟨(⟨y.1.2.filter (fun x => x % t ≠ r ∧ x % t ≠ t - 1 - r),
            fun _ hx => (Finset.mem_filter.mp hx).2⟩,
          ⟨(runnerPair t y.1.2 r, y.1.1), hj⟩), by
          dsimp only
          rw [recombinePair_runnerPair hr y.1.2]
          omega⟩
      left_inv := fun ⟨⟨⟨P0, hP0⟩, ⟨⟨M', j⟩, _⟩⟩, _⟩ => by
        have hrec := recombinePair_filter_and_runner hr hne hP0 M'
        apply Subtype.ext; dsimp only; ext1
        · exact Subtype.ext hrec.1
        · apply Subtype.ext; dsimp only; ext1; exact hrec.2; rfl
      right_inv := fun ⟨⟨j, P'⟩, _⟩ => by
        apply Subtype.ext; dsimp only
        have hrec := recombinePair_runnerPair hr P'
        simp only [hrec] }
  rw [Nat.card_congr (e_split.trans (e_apply.trans e_join))]
  simp

/-- Partition `aStar t n` as the sum over runners `r ∈ Finset.range t`. -/
lemma aStar_eq_sum_runners {t n : ℕ} (ht : 1 ≤ t) :
    aStar t n = ∑ r ∈ Finset.range t,
      Nat.card {x : Finset ℕ × ℤ //
        x.1 ∈ SC n ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - (t : ℤ)) ∧
        x.2 % (t : ℤ) = (r : ℤ)} := by
  rw [aStar_eq_card_SC_hooks ht]
  let e : {x : Finset ℕ × ℤ //
        x.1 ∈ SC n ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - (t : ℤ))} ≃
      Σ r : Fin t, {x : Finset ℕ × ℤ //
        x.1 ∈ SC n ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - (t : ℤ)) ∧
        x.2 % (t : ℤ) = (r.1 : ℤ)} :=
    { toFun := fun x =>
        ⟨⟨(x.1.2 % (t : ℤ)).toNat, by
          have h1 : 0 ≤ x.1.2 % (t : ℤ) := Int.emod_nonneg _ (by omega)
          have h2 : x.1.2 % (t : ℤ) < (t : ℤ) := Int.emod_lt_of_pos _ (by omega)
          omega⟩,
         ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, by
          have h1 : 0 ≤ x.1.2 % (t : ℤ) := Int.emod_nonneg _ (by omega)
          exact (Int.toNat_of_nonneg h1).symm⟩⟩
      invFun := fun y => ⟨y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨r, hr⟩, ⟨x, hx1, hx2, hx3, hmod⟩⟩ => by
        dsimp only
        have hto : (x.2 % (t : ℤ)).toNat = r := by rw [hmod]; simp
        have hfin : (⟨(x.2 % (t : ℤ)).toNat, by
          have h1 : 0 ≤ x.2 % (t : ℤ) := Int.emod_nonneg _ (by omega)
          have h2 : x.2 % (t : ℤ) < (t : ℤ) := Int.emod_lt_of_pos _ (by omega)
          omega⟩ : Fin t) = ⟨r, hr⟩ := Fin.ext hto
        refine Sigma.ext hfin ?_
        have hval : ∀ (r' : Fin t) (hr' : r' = ⟨r, hr⟩)
            (v : {y : Finset ℕ × ℤ // y.1 ∈ SC n ∧ mayaMem (y.1, y.1) y.2 ∧
              ¬ mayaMem (y.1, y.1) (y.2 - (t : ℤ)) ∧ y.2 % (t : ℤ) = (r'.1 : ℤ)}),
            v.1 = x → HEq v (⟨x, hx1, hx2, hx3, hmod⟩ :
              {y : Finset ℕ × ℤ // y.1 ∈ SC n ∧ mayaMem (y.1, y.1) y.2 ∧
                ¬ mayaMem (y.1, y.1) (y.2 - (t : ℤ)) ∧ y.2 % (t : ℤ) = (r : ℤ)}) := by
          rintro _ rfl ⟨v, hv⟩ rfl; exact HEq.rfl
        exact hval _ hfin _ rfl }
  have hfin : ∀ r : Fin t, Finite {x : Finset ℕ × ℤ //
      x.1 ∈ SC n ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - (t : ℤ)) ∧
      x.2 % (t : ℤ) = (r.1 : ℤ)} := by
    intro r
    let B : ℤ := (n + t + 2 : ℕ)
    let Box := (SC n) ×ˢ Finset.Icc (-B) B
    let f : {x : Finset ℕ × ℤ //
        x.1 ∈ SC n ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - (t : ℤ)) ∧
        x.2 % (t : ℤ) = (r.1 : ℤ)} → {x // x ∈ Box} := fun p =>
      ⟨p.1, by
        simp only [Box, Finset.mem_product, Finset.mem_Icc]
        refine ⟨p.2.1, ?_, ?_⟩
        · by_contra hlt
          have hneg : ¬ (0 : ℤ) ≤ p.1.2 - (t : ℤ) := by dsimp only [B] at hlt; omega
          have hnotP : (-1 - (p.1.2 - (t : ℤ))).toNat ∉ p.1.1 := by
            intro hmem
            have hle : 2 * (-1 - (p.1.2 - (t : ℤ))).toNat + 1 ≤ ∑ y ∈ p.1.1, (2 * y + 1) :=
              Finset.single_le_sum (f := fun y => 2 * y + 1) (fun _ _ => Nat.zero_le _) hmem
            have hsum : ∑ y ∈ p.1.1, (2 * y + 1) = n := mem_SC.mp p.2.1
            dsimp only [B] at hlt; omega
          have hmem : mayaMem (p.1.1, p.1.1) (p.1.2 - (t : ℤ)) := by
            unfold mayaMem; simp only [hneg, ↓reduceIte]; exact hnotP
          exact p.2.2.2.1 hmem
        · by_contra hgt
          have hpos : 0 ≤ p.1.2 := by dsimp only [B] at hgt; omega
          have hin : p.1.2.toNat ∈ p.1.1 := by
            have := p.2.2.1; unfold mayaMem at this; simp only [hpos, ↓reduceIte] at this; exact this
          have hle : 2 * p.1.2.toNat + 1 ≤ ∑ y ∈ p.1.1, (2 * y + 1) :=
            Finset.single_le_sum (f := fun y => 2 * y + 1) (fun _ _ => Nat.zero_le _) hin
          have hsum : ∑ y ∈ p.1.1, (2 * y + 1) = n := mem_SC.mp p.2.1
          dsimp only [B] at hgt; omega⟩
    exact Finite.of_injective f (fun a b h =>
      Subtype.ext (congrArg (Subtype.val : {x // x ∈ Box} → Finset ℕ × ℤ) h))
  rw [Nat.card_congr e]
  have hsig : Nat.card (Σ r : Fin t, {x : Finset ℕ × ℤ //
      x.1 ∈ SC n ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - (t : ℤ)) ∧
      x.2 % (t : ℤ) = (r.1 : ℤ)}) =
      ∑ r : Fin t, Nat.card {x : Finset ℕ × ℤ //
        x.1 ∈ SC n ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - (t : ℤ)) ∧
        x.2 % (t : ℤ) = (r.1 : ℤ)} := by
    classical
    have : ∀ r : Fin t, Fintype {x : Finset ℕ × ℤ //
      x.1 ∈ SC n ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - (t : ℤ)) ∧
      x.2 % (t : ℤ) = (r.1 : ℤ)} := fun r => Fintype.ofFinite _
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [hsig]
  exact Fin.sum_univ_eq_sum_range (fun r : ℕ => Nat.card {x : Finset ℕ × ℤ //
    x.1 ∈ SC n ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - (t : ℤ)) ∧
    x.2 % (t : ℤ) = (r : ℤ)}) t

/-- **Exact formula for even `t = 2 * m`** (proves Conjecture 7.3 immediately!). -/
theorem aStar_even_eq (n m : ℕ) (hm : 1 ≤ m) :
    aStar (2 * m) n = 2 * m * ∑ j ∈ Finset.Icc 1 (n / (4 * m)), qStar (n - 4 * m * j) := by
  rw [aStar_eq_sum_runners (by omega)]
  have hsum : ∑ r ∈ Finset.range (2 * m),
      Nat.card {x : Finset ℕ × ℤ //
        x.1 ∈ SC n ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - ((2 * m : ℕ) : ℤ)) ∧
        x.2 % ((2 * m : ℕ) : ℤ) = (r : ℤ)} =
      ∑ _r ∈ Finset.range (2 * m), ∑ j ∈ Finset.Icc 1 (n / (4 * m)), qStar (n - 4 * m * j) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrlt : r < 2 * m := Finset.mem_range.mp hr
    have hne : r ≠ 2 * m - 1 - r := by omega
    have h := card_runner_hooks_eq (t := 2 * m) (r := r) (n := n) (by omega) hrlt hne
    have h4 : 2 * (2 * m) = 4 * m := by ring
    simpa [h4] using h
  rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! #### 4.4. Middle runner for odd `t`, `aStar 1 k` telescoping, and odd `t` lower bound -/

/-- Off-diagonal 1-hook half-count in `DO k`: number of `(S, p)` with `S ∈ DO k`, `p ∈ S`, `3 ≤ p`, `p - 2 ∉ S`. -/
def h1 (k : ℕ) : ℕ :=
  ∑ S ∈ DO k, (S.filter (fun p => 3 ≤ p ∧ p - 2 ∉ S)).card

/-- Telescoping difference identity: `h1 k = h1 (k - 2) + qStarExcl 1 (k - 3)` for `k ≥ 3`. -/
lemma h1_step {k : ℕ} (hk : 3 ≤ k) :
    h1 k = h1 (k - 2) + qStarExcl 1 (k - 3) := by
  let odds := (Finset.range k).image (fun i => 2 * i + 3)
  have hA_sum : ∀ m ≤ k, h1 m = ∑ p ∈ odds, ((DO m).filter (fun S => p ∈ S ∧ p - 2 ∉ S)).card := by
    intro m hm
    unfold h1
    have h1' : ∑ S ∈ DO m, (S.filter (fun p => 3 ≤ p ∧ p - 2 ∉ S)).card =
        ((DO m).sigma (fun S => S.filter (fun p => 3 ≤ p ∧ p - 2 ∉ S))).card := by
      simp [Finset.card_sigma]
    have h2' : ∑ p ∈ odds, ((DO m).filter (fun S => p ∈ S ∧ p - 2 ∉ S)).card =
        (odds.sigma (fun p => (DO m).filter (fun S => p ∈ S ∧ p - 2 ∉ S))).card := by
      simp [Finset.card_sigma]
    rw [h1', h2']
    refine Finset.card_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_
    · rintro ⟨S, p⟩ hSp
      simp only [Finset.mem_sigma, Finset.mem_filter, odds, Finset.mem_image, Finset.mem_range] at hSp ⊢
      have hSdo := mem_DO.mp hSp.1
      have hpodd := hSdo.1 p hSp.2.1
      have hple : p ≤ m := by
        have := Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hSp.2.1; omega
      rcases hpodd with ⟨j, rfl⟩
      refine ⟨⟨j - 1, by omega, by omega⟩, hSp.1, hSp.2.1, hSp.2.2.2⟩
    · rintro ⟨S₁, p₁⟩ _ ⟨S₂, p₂⟩ _ heq
      have h1' : p₁ = p₂ := by simpa using congrArg Sigma.fst heq
      have h2' : S₁ = S₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      subst h1'; subst h2'; rfl
    · rintro ⟨p, S⟩ hpS
      simp only [Finset.mem_sigma, Finset.mem_filter, odds, Finset.mem_image, Finset.mem_range] at hpS
      rcases hpS.1 with ⟨i, _, rfl⟩
      refine ⟨⟨S, 2 * i + 3⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter]
      exact ⟨hpS.2.1, hpS.2.2.1, by omega, hpS.2.2.2⟩
  have hAB : ∀ i < k,
      ((DO k).filter (fun S => 2 * i + 3 ∈ S ∧ 2 * i + 1 ∉ S)).card =
      ((DO (k - 2)).filter (fun S => 2 * i + 1 ∈ S ∧ 2 * i + 3 ∉ S)).card := by
    intro i _
    refine Finset.card_bij (fun S _ => insert (2 * i + 1) (S.erase (2 * i + 3))) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS ⊢
      have hSdo := mem_DO.mp hS.1
      have hnot : 2 * i + 1 ∉ S.erase (2 * i + 3) := fun hc => hS.2.2 (Finset.mem_of_mem_erase hc)
      refine ⟨mem_DO.mpr ⟨?_, ?_⟩, Finset.mem_insert_self _ _, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨i, rfl⟩
        · exact hSdo.1 x (Finset.mem_of_mem_erase hx')
      · rw [Finset.sum_insert hnot]
        have hadd := Finset.sum_erase_add S (fun x => x) hS.2.1
        omega
      · intro hc
        rcases Finset.mem_insert.mp hc with h | h
        · omega
        · exact Finset.notMem_erase _ _ h
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_filter] at hS₁ hS₂
      have hnot1 : 2 * i + 1 ∉ S₁.erase (2 * i + 3) := fun hc => hS₁.2.2 (Finset.mem_of_mem_erase hc)
      have hnot2 : 2 * i + 1 ∉ S₂.erase (2 * i + 3) := fun hc => hS₂.2.2 (Finset.mem_of_mem_erase hc)
      have her : S₁.erase (2 * i + 3) = S₂.erase (2 * i + 3) := by
        have := congrArg (fun T => T.erase (2 * i + 1)) heq
        rwa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at this
      rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, her]
    · intro T hT
      rw [Finset.mem_filter] at hT
      have hTdo := mem_DO.mp hT.1
      have hnot : 2 * i + 3 ∉ T.erase (2 * i + 1) := fun hc => hT.2.2 (Finset.mem_of_mem_erase hc)
      refine ⟨insert (2 * i + 3) (T.erase (2 * i + 1)), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨mem_DO.mpr ⟨?_, ?_⟩, Finset.mem_insert_self _ _, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ⟨i + 1, by omega⟩
          · exact hTdo.1 x (Finset.mem_of_mem_erase hx')
        · rw [Finset.sum_insert hnot]
          have hadd := Finset.sum_erase_add T (fun x => x) hT.2.1
          omega
        · intro hc
          rcases Finset.mem_insert.mp hc with h | h
          · omega
          · exact Finset.notMem_erase _ _ h
      · rw [Finset.erase_insert hnot, Finset.insert_erase hT.2.1]
  have hident : ∀ i < k,
      qStarExcl (2 * i + 1) (k - 2) + ((DO k).filter (fun S => 2 * i + 3 ∈ S ∧ 2 * i + 1 ∉ S)).card =
      qStarExcl (2 * i + 3) (k - 2) + ((DO (k - 2)).filter (fun S => 2 * i + 3 ∈ S ∧ 2 * i + 1 ∉ S)).card := by
    intro i hi
    rw [hAB i hi]
    unfold qStarExcl
    have hL : ((DO (k - 2)).filter (fun S => 2 * i + 1 ∉ S)).card =
        ((DO (k - 2)).filter (fun S => 2 * i + 1 ∉ S ∧ 2 * i + 3 ∈ S)).card +
        ((DO (k - 2)).filter (fun S => 2 * i + 1 ∉ S ∧ 2 * i + 3 ∉ S)).card := by
      have := (Finset.card_filter_add_card_filter_not
        (s := (DO (k - 2)).filter (fun S => 2 * i + 1 ∉ S)) (p := fun S => 2 * i + 3 ∈ S)).symm
      simpa only [Finset.filter_filter] using this
    have hR : ((DO (k - 2)).filter (fun S => 2 * i + 3 ∉ S)).card =
        ((DO (k - 2)).filter (fun S => 2 * i + 3 ∉ S ∧ 2 * i + 1 ∈ S)).card +
        ((DO (k - 2)).filter (fun S => 2 * i + 3 ∉ S ∧ 2 * i + 1 ∉ S)).card := by
      have := (Finset.card_filter_add_card_filter_not
        (s := (DO (k - 2)).filter (fun S => 2 * i + 3 ∉ S)) (p := fun S => 2 * i + 1 ∈ S)).symm
      simpa only [Finset.filter_filter] using this
    have heq1 : (DO (k - 2)).filter (fun S => 2 * i + 1 ∉ S ∧ 2 * i + 3 ∈ S) =
        (DO (k - 2)).filter (fun S => 2 * i + 3 ∈ S ∧ 2 * i + 1 ∉ S) := by
      ext S; simp [and_comm]
    have heq2 : (DO (k - 2)).filter (fun S => 2 * i + 1 ∉ S ∧ 2 * i + 3 ∉ S) =
        (DO (k - 2)).filter (fun S => 2 * i + 3 ∉ S ∧ 2 * i + 1 ∉ S) := by
      ext S; simp [and_comm]
    have heq3 : (DO (k - 2)).filter (fun S => 2 * i + 3 ∉ S ∧ 2 * i + 1 ∈ S) =
        (DO (k - 2)).filter (fun S => 2 * i + 1 ∈ S ∧ 2 * i + 3 ∉ S) := by
      ext S; simp [and_comm]
    rw [hL, hR, heq1, heq2, heq3]; omega
  have hsum_ident :
      (∑ i ∈ Finset.range k, qStarExcl (2 * i + 1) (k - 2)) +
      (∑ i ∈ Finset.range k, ((DO k).filter (fun S => 2 * i + 3 ∈ S ∧ 2 * i + 1 ∉ S)).card) =
      (∑ i ∈ Finset.range k, qStarExcl (2 * i + 3) (k - 2)) +
      (∑ i ∈ Finset.range k, ((DO (k - 2)).filter (fun S => 2 * i + 3 ∈ S ∧ 2 * i + 1 ∉ S)).card) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => hident i (Finset.mem_range.mp hi)
  have hh1 : ∀ m ≤ k, h1 m = ∑ i ∈ Finset.range k,
      ((DO m).filter (fun S => 2 * i + 3 ∈ S ∧ 2 * i + 1 ∉ S)).card := by
    intro m hm
    rw [hA_sum m hm]
    dsimp only [odds]
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : 2 * i + 3 - 2 = 2 * i + 1 := by omega
    rw [this]
  rw [← hh1 k le_rfl, ← hh1 (k - 2) (by omega)] at hsum_ident
  have htele : (∑ i ∈ Finset.range k, qStarExcl (2 * i + 1) (k - 2)) + qStarExcl (2 * k + 1) (k - 2) =
      qStarExcl 1 (k - 2) + ∑ i ∈ Finset.range k, qStarExcl (2 * i + 3) (k - 2) := by
    have h1' := Finset.sum_range_succ (fun i => qStarExcl (2 * i + 1) (k - 2)) k
    have h2' := Finset.sum_range_succ' (fun i => qStarExcl (2 * i + 1) (k - 2)) k
    have heq : (∑ i ∈ Finset.range k, qStarExcl (2 * (i + 1) + 1) (k - 2)) =
        ∑ i ∈ Finset.range k, qStarExcl (2 * i + 3) (k - 2) :=
      Finset.sum_congr rfl fun i _ => by congr 1
    rw [heq] at h2'
    simp only [mul_zero, zero_add] at h2'
    omega
  have htop : qStarExcl (2 * k + 1) (k - 2) = qStar (k - 2) := by
    unfold qStarExcl qStar
    congr 1
    rw [Finset.filter_eq_self]
    intro S hS hmem
    have hSdo := mem_DO.mp hS
    have hle := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hq1 := qStar_eq_add_excl (p := 1) (m := k - 2) odd_one
  have hk1 : 1 ≤ k - 2 := by omega
  have hksub : k - 2 - 1 = k - 3 := by omega
  simp only [hk1, hksub, ↓reduceIte] at hq1
  omega

/-- Exact formula for `h1 k`: `h1 k = ∑ j ∈ Icc 1 ((k - 1) / 2), qStarExcl 1 (k - (2 * j + 1))`. -/
lemma h1_eq_sum (k : ℕ) :
    h1 k = ∑ j ∈ Finset.Icc 1 ((k - 1) / 2), qStarExcl 1 (k - (2 * j + 1)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk3 : 3 ≤ k
    · rw [h1_step hk3, ih (k - 2) (by omega)]
      have hsplit : Finset.Icc 1 ((k - 1) / 2) = {1} ∪ Finset.Icc 2 ((k - 1) / 2) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      have hdisj : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 ((k - 1) / 2)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
      have hshift : ∑ j ∈ Finset.Icc 1 ((k - 2 - 1) / 2), qStarExcl 1 (k - 2 - (2 * j + 1)) =
          ∑ j ∈ Finset.Icc 2 ((k - 1) / 2), qStarExcl 1 (k - (2 * j + 1)) := by
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ _ j₂ _ h; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
        · intro j _; congr 1; omega
      rw [hshift, add_comm]
    · have hempty : Finset.Icc 1 ((k - 1) / 2) = ∅ := by
        ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.sum_empty]
      unfold h1
      apply Finset.sum_eq_zero
      intro S hS
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp
      have hSdo := mem_DO.mp hS
      have hle := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hp
      omega

/-- Exact formula for `aStar 1 k` in terms of `qStarExcl 1`. -/
lemma aStar_one_eq (k : ℕ) :
    aStar 1 k = (if 1 ≤ k then qStarExcl 1 (k - 1) else 0) + 2 * h1 k := by
  rw [aStar_eq_card_SC_hooks le_rfl]
  let T0 := (DO k).filter (fun S => 1 ∈ S)
  let Tpos := (DO k).sigma (fun S => S.filter (fun p => 3 ≤ p ∧ p - 2 ∉ S))
  have hT0 : T0.card = if 1 ≤ k then qStarExcl 1 (k - 1) else 0 := by
    have hq := qStar_eq_add_excl (p := 1) (m := k) odd_one
    have hsp := Finset.card_filter_add_card_filter_not (s := DO k) (p := fun S => 1 ∈ S)
    change (DO k).card = ((DO k).filter (fun S => 1 ∉ S)).card +
      if 1 ≤ k then qStarExcl 1 (k - 1) else 0 at hq
    dsimp only [T0]; omega
  have hTpos : Tpos.card = h1 k := by
    simp [Tpos, h1, Finset.card_sigma]
  let Target := {S // S ∈ T0} ⊕ ({x // x ∈ Tpos} ⊕ {x // x ∈ Tpos})
  have hTcard : Nat.card Target = (if 1 ≤ k then qStarExcl 1 (k - 1) else 0) + 2 * h1 k := by
    simp only [Target, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, hT0, hTpos]
    omega
  rw [← hTcard]
  let toS : Finset ℕ → Finset ℕ := fun P => P.image (fun x => 2 * x + 1)
  let toP : Finset ℕ → Finset ℕ := fun S => S.image (fun y => (y - 1) / 2)
  have htoS_mem : ∀ P ∈ SC k, toS P ∈ DO k := by
    intro P hP; rw [mem_SC] at hP; rw [mem_DO]
    refine ⟨fun y hy => by rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩, ?_⟩
    rw [Finset.sum_image (fun a _ b _ h => by omega)]; exact hP
  have htoP_mem : ∀ S ∈ DO k, toP S ∈ SC k := by
    intro S hS; rw [mem_DO] at hS; rw [mem_SC]
    rw [Finset.sum_image]
    · rw [← hS.2]; refine Finset.sum_congr rfl fun y hy => by rcases hS.1 y hy with ⟨j, rfl⟩; omega
    · intro a ha b hb h; dsimp only at h; rcases hS.1 a ha with ⟨ja, rfl⟩; rcases hS.1 b hb with ⟨jb, rfl⟩; omega
  have htoP_toS : ∀ P, toP (toS P) = P := by
    intro P; ext x; simp only [toP, toS, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rw [show (2 * y + 1 - 1) / 2 = y by omega]; exact hy
    · intro hx; exact ⟨2 * x + 1, ⟨x, hx, rfl⟩, by omega⟩
  have htoS_toP : ∀ S ∈ DO k, toS (toP S) = S := by
    intro S hS; rw [mem_DO] at hS; ext y; simp only [toS, toP, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩; rcases hS.1 y' hy' with ⟨j, rfl⟩
      rw [show 2 * ((2 * j + 1 - 1) / 2) + 1 = 2 * j + 1 by omega]; exact hy'
    · intro hy; rcases hS.1 y hy with ⟨j, rfl⟩; exact ⟨j, ⟨2 * j + 1, hy, by omega⟩, rfl⟩
  have hmem_toS : ∀ P x, 2 * x + 1 ∈ toS P ↔ x ∈ P := by
    intro P x; simp only [toS, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, heq⟩; rw [show x = y by omega]; exact hy
    · intro hx; exact ⟨x, hx, rfl⟩
  let fwd : {x : Finset ℕ × ℤ // x.1 ∈ SC k ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - 1)} →
      Target := fun x =>
    if hz0 : x.1.2 = 0 then
      Sum.inl ⟨toS x.1.1, by
        rw [Finset.mem_filter]; refine ⟨htoS_mem x.1.1 x.2.1, ?_⟩
        rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, hmem_toS]
        have hz1 := x.2.2.1; rw [hz0] at hz1; unfold mayaMem at hz1; simpa using hz1⟩
    else if hzpos : 0 < x.1.2 then
      Sum.inr (Sum.inl ⟨⟨toS x.1.1, 2 * x.1.2.toNat + 1⟩, by
        simp only [Tpos, Finset.mem_sigma, Finset.mem_filter]
        have hpos : 0 ≤ x.1.2 := by omega
        have hpos1 : 0 ≤ x.1.2 - 1 := by omega
        have hin : x.1.2.toNat ∈ x.1.1 := by
          have hz1 := x.2.2.1; unfold mayaMem at hz1; simp only [hpos, ↓reduceIte] at hz1; exact hz1
        have hnot : x.1.2.toNat - 1 ∉ x.1.1 := by
          have hz2 := x.2.2.2; unfold mayaMem at hz2; simp only [hpos1, ↓reduceIte] at hz2
          have hto : (x.1.2 - 1).toNat = x.1.2.toNat - 1 := by omega
          rwa [← hto]
        refine ⟨htoS_mem x.1.1 x.2.1, (hmem_toS x.1.1 x.1.2.toNat).mpr hin, by omega, ?_⟩
        rw [show 2 * x.1.2.toNat + 1 - 2 = 2 * (x.1.2.toNat - 1) + 1 by omega, hmem_toS]
        exact hnot⟩)
    else
      Sum.inr (Sum.inr ⟨⟨toS x.1.1, 2 * (-x.1.2).toNat + 1⟩, by
        simp only [Tpos, Finset.mem_sigma, Finset.mem_filter]
        have hneg1 : ¬ (0 : ℤ) ≤ x.1.2 := by omega
        have hneg2 : ¬ (0 : ℤ) ≤ x.1.2 - 1 := by omega
        have hnot : (-1 - x.1.2).toNat ∉ x.1.1 := by
          have hz1 := x.2.2.1; unfold mayaMem at hz1; simp only [hneg1, ↓reduceIte] at hz1; exact hz1
        have hin : (-1 - (x.1.2 - 1)).toNat ∈ x.1.1 := by
          have hz2 := x.2.2.2; unfold mayaMem at hz2; simp only [hneg2, ↓reduceIte, not_not] at hz2; exact hz2
        have heq1 : (-1 - (x.1.2 - 1)).toNat = (-x.1.2).toNat := by omega
        have heq2 : (-1 - x.1.2).toNat = (-x.1.2).toNat - 1 := by omega
        rw [heq1] at hin; rw [heq2] at hnot
        refine ⟨htoS_mem x.1.1 x.2.1, (hmem_toS x.1.1 (-x.1.2).toNat).mpr hin, by omega, ?_⟩
        rw [show 2 * (-x.1.2).toNat + 1 - 2 = 2 * ((-x.1.2).toNat - 1) + 1 by omega, hmem_toS]
        exact hnot⟩)
  let bwd : Target → {x : Finset ℕ × ℤ // x.1 ∈ SC k ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - 1)} :=
    fun y => match y with
    | Sum.inl ⟨S, hS⟩ =>
      ⟨⟨toP S, 0⟩, by
        rw [Finset.mem_filter] at hS
        have h0in : 0 ∈ toP S := by rw [← hmem_toS, htoS_toP S hS.1]; exact hS.2
        refine ⟨htoP_mem S hS.1, ?_, ?_⟩
        · unfold mayaMem; simpa using h0in
        · unfold mayaMem; simpa using h0in⟩
    | Sum.inr (Sum.inl ⟨⟨S, p⟩, hSp⟩) =>
      ⟨⟨toP S, (((p - 1) / 2 : ℕ) : ℤ)⟩, by
        simp only [Tpos, Finset.mem_sigma, Finset.mem_filter] at hSp
        have hSdo := mem_DO.mp hSp.1
        rcases hSdo.1 p hSp.2.1 with ⟨j, hjeq⟩
        have hj1 : 1 ≤ j := by omega
        have hdiv : (p - 1) / 2 = j := by omega
        have hin : j ∈ toP S := by rw [← hmem_toS, htoS_toP S hSp.1, ← hjeq]; exact hSp.2.1
        have hnot : j - 1 ∉ toP S := by
          rw [← hmem_toS, htoS_toP S hSp.1, show 2 * (j - 1) + 1 = p - 2 by omega]; exact hSp.2.2.2
        rw [hdiv]
        refine ⟨htoP_mem S hSp.1, ?_, ?_⟩
        · unfold mayaMem; simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]; exact hin
        · unfold mayaMem
          have h0 : (0 : ℤ) ≤ (j : ℤ) - 1 := by omega
          have hto : ((j : ℤ) - 1).toNat = j - 1 := by omega
          simp only [h0, ↓reduceIte, hto]; exact hnot⟩
    | Sum.inr (Sum.inr ⟨⟨S, p⟩, hSp⟩) =>
      ⟨⟨toP S, -(((p - 1) / 2 : ℕ) : ℤ)⟩, by
        simp only [Tpos, Finset.mem_sigma, Finset.mem_filter] at hSp
        have hSdo := mem_DO.mp hSp.1
        rcases hSdo.1 p hSp.2.1 with ⟨j, hjeq⟩
        have hj1 : 1 ≤ j := by omega
        have hdiv : (p - 1) / 2 = j := by omega
        have hin : j ∈ toP S := by rw [← hmem_toS, htoS_toP S hSp.1, ← hjeq]; exact hSp.2.1
        have hnot : j - 1 ∉ toP S := by
          rw [← hmem_toS, htoS_toP S hSp.1, show 2 * (j - 1) + 1 = p - 2 by omega]; exact hSp.2.2.2
        rw [hdiv]
        refine ⟨htoP_mem S hSp.1, ?_, ?_⟩
        · unfold mayaMem
          have hneg : ¬ (0 : ℤ) ≤ -(j : ℤ) := by omega
          have hto : (-1 - -(j : ℤ)).toNat = j - 1 := by omega
          simp only [hneg, ↓reduceIte, hto]; exact hnot
        · unfold mayaMem
          have hneg : ¬ (0 : ℤ) ≤ -(j : ℤ) - 1 := by omega
          have hto : (-1 - (-(j : ℤ) - 1)).toNat = j := by omega
          simp only [hneg, ↓reduceIte, hto, not_not]; exact hin⟩
  have hleft : Function.LeftInverse bwd fwd := by
    rintro ⟨⟨P, z⟩, hP, hz1, hz2⟩
    apply Subtype.ext
    dsimp only [fwd]
    by_cases hz0 : z = 0
    · rw [dif_pos hz0]; subst hz0; dsimp only [bwd]; ext1; exact htoP_toS P; rfl
    · rw [dif_neg hz0]
      by_cases hzpos : 0 < z
      · rw [dif_pos hzpos]; dsimp only [bwd]; ext1; exact htoP_toS P; dsimp only; omega
      · rw [dif_neg hzpos]; dsimp only [bwd]; ext1; exact htoP_toS P; dsimp only; omega
  have hright : Function.RightInverse bwd fwd := by
    rintro (⟨S, hS⟩ | ⟨⟨S, p⟩, hSp⟩ | ⟨⟨S, p⟩, hSp⟩)
    · rw [Finset.mem_filter] at hS
      dsimp only [bwd, fwd]; rw [dif_pos rfl]
      congr 1; apply Subtype.ext; exact htoS_toP S hS.1
    · simp only [Tpos, Finset.mem_sigma, Finset.mem_filter] at hSp
      have hSdo := mem_DO.mp hSp.1
      rcases hSdo.1 p hSp.2.1 with ⟨j, hjeq⟩
      have hdiv : (p - 1) / 2 = j := by omega
      dsimp only [bwd, fwd]
      have hne0 : (((p - 1) / 2 : ℕ) : ℤ) ≠ 0 := by omega
      have hpos : (0 : ℤ) < (((p - 1) / 2 : ℕ) : ℤ) := by omega
      rw [dif_neg hne0, dif_pos hpos]
      congr 2; apply Subtype.ext
      refine Sigma.ext (htoS_toP S hSp.1) (heq_of_eq ?_)
      dsimp only; rw [Int.toNat_natCast]; omega
    · simp only [Tpos, Finset.mem_sigma, Finset.mem_filter] at hSp
      have hSdo := mem_DO.mp hSp.1
      rcases hSdo.1 p hSp.2.1 with ⟨j, hjeq⟩
      have hdiv : (p - 1) / 2 = j := by omega
      dsimp only [bwd, fwd]
      have hne0 : -(((p - 1) / 2 : ℕ) : ℤ) ≠ 0 := by omega
      have hnpos : ¬ (0 : ℤ) < -(((p - 1) / 2 : ℕ) : ℤ) := by omega
      rw [dif_neg hne0, dif_neg hnpos]
      congr 2; apply Subtype.ext
      refine Sigma.ext (htoS_toP S hSp.1) (heq_of_eq ?_)
      dsimp only; rw [neg_neg, Int.toNat_natCast]; omega
  exact Nat.card_congr ⟨fwd, bwd, hleft, hright⟩

/-- Exact recurrence for `aStar 1 k`. -/
lemma aStar_one_add_prev (k : ℕ) :
    aStar 1 k + (if 1 ≤ k then aStar 1 (k - 1) else 0) =
      (if 1 ≤ k then qStar (k - 1) else 0) +
      2 * ∑ j ∈ Finset.Icc 1 ((k - 1) / 2), qStar (k - (2 * j + 1)) := by
  by_cases hk : 1 ≤ k
  · rw [if_pos hk, if_pos hk, aStar_one_eq k, aStar_one_eq (k - 1), if_pos hk, h1_eq_sum k, h1_eq_sum (k - 1)]
    have hq_first : qStar (k - 1) = qStarExcl 1 (k - 1) + if 1 ≤ k - 1 then qStarExcl 1 (k - 2) else 0 := by
      have := qStar_eq_add_excl (p := 1) (m := k - 1) odd_one
      have hsub : k - 1 - 1 = k - 2 := by omega
      simpa [hsub] using this
    have hsum : ∑ j ∈ Finset.Icc 1 ((k - 1) / 2), qStar (k - (2 * j + 1)) =
        (∑ j ∈ Finset.Icc 1 ((k - 1) / 2), qStarExcl 1 (k - (2 * j + 1))) +
        (∑ j ∈ Finset.Icc 1 ((k - 1 - 1) / 2), qStarExcl 1 (k - 1 - (2 * j + 1))) := by
      have h1' : ∀ j ∈ Finset.Icc 1 ((k - 1) / 2),
          qStar (k - (2 * j + 1)) =
            qStarExcl 1 (k - (2 * j + 1)) +
            if 1 ≤ k - (2 * j + 1) then qStarExcl 1 (k - (2 * j + 1) - 1) else 0 :=
        fun j _ => qStar_eq_add_excl odd_one
      rw [Finset.sum_congr rfl h1', Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter]
      have hset : (Finset.Icc 1 ((k - 1) / 2)).filter (fun j => 1 ≤ k - (2 * j + 1)) =
          Finset.Icc 1 ((k - 1 - 1) / 2) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hset]
      refine Finset.sum_congr rfl fun j _ => by congr 1; omega
    have hsub1 : k - 1 - 1 = k - 2 := by omega
    rw [hq_first, hsum, hsub1]; omega
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [aStar_one_eq, h1_eq_sum]

/-- Number of self-conjugate Maya diagrams of weight `w` avoiding residue `m` mod `t`. -/
def nonmidCount (t m w : ℕ) : ℕ :=
  ((SC w).filter (fun P => ∀ x ∈ P, x % t ≠ m)).card

/-- Helper: weight split on the middle runner `m` (`t = 2 * m + 1`). -/
lemma scWeight_split_middle {t m : ℕ} (htm : t = 2 * m + 1) (P : Finset ℕ) :
    scWeight P = scWeight (P.filter (fun x => x % t ≠ m)) + t * scWeight (runnerPos t P m) := by
  have hmlt : m < t := by omega
  have hsp : P = P.filter (fun x => x % t ≠ m) ∪ P.filter (fun x => x % t = m) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (P.filter (fun x => x % t ≠ m)) (P.filter (fun x => x % t = m)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h1.2 h2.2
  unfold scWeight
  conv_lhs => rw [hsp]
  rw [Finset.sum_union hdisj]
  congr 1
  have himg : P.filter (fun x => x % t = m) = (runnerPos t P m).image (fun q => q * t + m) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, mem_runnerPos hmlt]
    constructor
    · rintro ⟨hx, hmod⟩
      have hdm := div_mul_add_mod_eq x t
      rw [hmod] at hdm
      exact ⟨x / t, hdm.symm ▸ hx, hdm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq, mul_add_mod_eq hmlt⟩
  rw [himg, Finset.sum_image (fun a _ b _ h => mul_add_inj_div hmlt h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by subst htm; ring

/-- Convolution decomposition of `qStar n` into non-middle runners and middle runner `m` (where `t = 2*m + 1`). -/
lemma qStar_conv_middle {t m : ℕ} (htm : t = 2 * m + 1) (n : ℕ) :
    qStar n = ∑ k ∈ Finset.range (n / t + 1), nonmidCount t m (n - t * k) * qStar k := by
  have ht : 1 ≤ t := by omega
  have hmlt : m < t := by omega
  rw [← SC_card_eq_qStar n]
  have hrhs : ∑ k ∈ Finset.range (n / t + 1), nonmidCount t m (n - t * k) * qStar k =
      ((Finset.range (n / t + 1)).sigma fun k =>
        ((SC (n - t * k)).filter (fun P => ∀ x ∈ P, x % t ≠ m)) ×ˢ SC k).card := by
    simp only [Finset.card_sigma, Finset.card_product, nonmidCount, SC_card_eq_qStar]
  rw [hrhs]
  refine Finset.card_bij
    (fun P _ => ⟨scWeight (runnerPos t P m), (P.filter (fun x => x % t ≠ m), runnerPos t P m)⟩)
    ?_ ?_ ?_
  · intro P hP
    have hPn : scWeight P = n := mem_SC.mp hP
    have hw := scWeight_split_middle htm P
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter]
    refine ⟨?_, ⟨mem_SC.mpr (by change scWeight (P.filter (fun x => x % t ≠ m)) = _; omega),
      fun _ hx => hx.2⟩, mem_SC.mpr rfl⟩
    have hle : scWeight (runnerPos t P m) ≤ n / t :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    omega
  · intro P₁ _ P₂ _ heq
    have hpair := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have h1 := congrArg Prod.fst hpair
    have h2 := congrArg Prod.snd hpair
    dsimp only at h1 h2
    ext x
    by_cases hm : x % t = m
    · have hdm := div_mul_add_mod_eq x t
      rw [hm] at hdm
      rw [← hdm, ← mem_runnerPos hmlt, ← mem_runnerPos hmlt, h2]
    · have : x ∈ P₁.filter (fun y => y % t ≠ m) ↔ x ∈ P₂.filter (fun y => y % t ≠ m) := by rw [h1]
      simpa [hm] using this
  · rintro ⟨k, ⟨P0, Q⟩⟩ hkPQ
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter] at hkPQ
    let P := P0 ∪ Q.image (fun q => q * t + m)
    have hfilt : P.filter (fun x => x % t ≠ m) = P0 := by
      ext x; simp only [P, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hx | ⟨q, _, rfl⟩, hne⟩
        · exact hx
        · exact absurd (mul_add_mod_eq hmlt) hne
      · intro hx; exact ⟨Or.inl hx, hkPQ.2.1.2 x hx⟩
    have hrun : runnerPos t P m = Q := by
      ext q; rw [mem_runnerPos hmlt]
      simp only [P, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (hx | ⟨q', hq', heq⟩)
        · exact absurd (mul_add_mod_eq hmlt) (hkPQ.2.1.2 _ hx)
        · exact mul_add_inj_div hmlt heq ▸ hq'
      · intro hq; exact Or.inr ⟨q, hq, rfl⟩
    have htk : t * k ≤ n := by
      have : k ≤ n / t := by omega
      calc t * k ≤ t * (n / t) := Nat.mul_le_mul_left t this
        _ ≤ n := Nat.mul_div_le n t
    have hPn : P ∈ SC n := by
      rw [mem_SC]
      change scWeight P = n
      rw [scWeight_split_middle htm P, hfilt, hrun]
      have h1 : scWeight P0 = n - t * k := mem_SC.mp hkPQ.2.1.1
      have h2 : scWeight Q = k := mem_SC.mp hkPQ.2.2
      rw [h1, h2]; omega
    refine ⟨P, hPn, ?_⟩
    have hQ : scWeight Q = k := mem_SC.mp hkPQ.2.2
    simp only [hfilt, hrun, hQ]

/-- Count of `t`-hooks on the middle runner `m` (where `t = 2*m + 1`). -/
noncomputable def midHooks (t m n : ℕ) : ℕ :=
  Nat.card {x : Finset ℕ × ℤ //
    x.1 ∈ SC n ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - (t : ℤ)) ∧
    x.2 % (t : ℤ) = (m : ℤ)}

/-- Convolution decomposition of `midHooks t m n` via `aStar 1 k`. -/
lemma midHooks_conv {t m : ℕ} (htm : t = 2 * m + 1) (n : ℕ) :
    midHooks t m n = ∑ k ∈ Finset.range (n / t + 1), nonmidCount t m (n - t * k) * aStar 1 k := by
  have ht : 1 ≤ t := by omega
  have hmlt : m < t := by omega
  have hpair_mid : ∀ P, runnerPair t P m = (runnerPos t P m, runnerPos t P m) := by
    intro P; unfold runnerPair; rw [show t - 1 - m = m by omega]
  let Target := Σ k : Fin (n / t + 1),
    {P0 : Finset ℕ // P0 ∈ (SC (n - t * k.1)).filter (fun P => ∀ x ∈ P, x % t ≠ m)} ×
    {y : Finset ℕ × ℤ // y.1 ∈ SC k.1 ∧ mayaMem (y.1, y.1) y.2 ∧ ¬ mayaMem (y.1, y.1) (y.2 - 1)}
  have hfin_hook : ∀ k : ℕ, Finite {y : Finset ℕ × ℤ //
      y.1 ∈ SC k ∧ mayaMem (y.1, y.1) y.2 ∧ ¬ mayaMem (y.1, y.1) (y.2 - 1)} := by
    intro k
    let B : ℤ := (k + 3 : ℕ)
    let Box := (SC k) ×ˢ Finset.Icc (-B) B
    let f : {y : Finset ℕ × ℤ // y.1 ∈ SC k ∧ mayaMem (y.1, y.1) y.2 ∧ ¬ mayaMem (y.1, y.1) (y.2 - 1)} →
        {y // y ∈ Box} := fun p =>
      ⟨p.1, by
        simp only [Box, Finset.mem_product, Finset.mem_Icc]
        refine ⟨p.2.1, ?_, ?_⟩
        · by_contra hlt
          have hneg : ¬ (0 : ℤ) ≤ p.1.2 - 1 := by dsimp only [B] at hlt; omega
          have hnotP : (-1 - (p.1.2 - 1)).toNat ∉ p.1.1 := by
            intro hmem
            have hle := Finset.single_le_sum (f := fun y => 2 * y + 1) (fun _ _ => Nat.zero_le _) hmem
            have hsum := mem_SC.mp p.2.1
            dsimp only [B] at hlt; omega
          exact p.2.2.2 (by unfold mayaMem; simp only [hneg, ↓reduceIte]; exact hnotP)
        · by_contra hgt
          have hpos : 0 ≤ p.1.2 := by dsimp only [B] at hgt; omega
          have hin : p.1.2.toNat ∈ p.1.1 := by
            have := p.2.2.1; unfold mayaMem at this; simp only [hpos, ↓reduceIte] at this; exact this
          have hle := Finset.single_le_sum (f := fun y => 2 * y + 1) (fun _ _ => Nat.zero_le _) hin
          have hsum := mem_SC.mp p.2.1
          dsimp only [B] at hgt; omega⟩
    exact Finite.of_injective f (fun a b h =>
      Subtype.ext (congrArg (Subtype.val : {x // x ∈ Box} → Finset ℕ × ℤ) h))
  have hTcard : Nat.card Target = ∑ k ∈ Finset.range (n / t + 1), nonmidCount t m (n - t * k) * aStar 1 k := by
    classical
    have : ∀ k : Fin (n / t + 1), Fintype
        {y : Finset ℕ × ℤ // y.1 ∈ SC k.1 ∧ mayaMem (y.1, y.1) y.2 ∧ ¬ mayaMem (y.1, y.1) (y.2 - 1)} :=
      fun k => Fintype.ofFinite _
    have h1' : Nat.card Target = ∑ k : Fin (n / t + 1),
        nonmidCount t m (n - t * k.1) *
        Nat.card {y : Finset ℕ × ℤ // y.1 ∈ SC k.1 ∧ mayaMem (y.1, y.1) y.2 ∧ ¬ mayaMem (y.1, y.1) (y.2 - 1)} := by
      simp only [Target, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_prod,
        Fintype.card_coe, nonmidCount]
    rw [h1']
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => nonmidCount t m (n - t * k) *
      Nat.card {y : Finset ℕ × ℤ // y.1 ∈ SC k ∧ mayaMem (y.1, y.1) y.2 ∧ ¬ mayaMem (y.1, y.1) (y.2 - 1)}) (n / t + 1)]
    refine Finset.sum_congr rfl fun k _ => by
      rw [aStar_eq_card_SC_hooks le_rfl]; simp only [Nat.cast_one]
  rw [← hTcard]
  unfold midHooks
  have hrecomb_filt : ∀ (P0 Q : Finset ℕ), (∀ x ∈ P0, x % t ≠ m) →
      (P0 ∪ Q.image (fun x => x * t + m)).filter (fun x => x % t ≠ m) = P0 ∧
      runnerPos t (P0 ∪ Q.image (fun x => x * t + m)) m = Q := by
    intro P0 Q hP0
    constructor
    · ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hx | ⟨y, _, rfl⟩, hne⟩
        · exact hx
        · exact absurd (mul_add_mod_eq hmlt) hne
      · intro hx; exact ⟨Or.inl hx, hP0 x hx⟩
    · ext y; rw [mem_runnerPos hmlt]
      simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (hx | ⟨y', hy', heq⟩)
        · exact absurd (mul_add_mod_eq hmlt) (hP0 _ hx)
        · exact mul_add_inj_div hmlt heq ▸ hy'
      · intro hy; exact Or.inr ⟨y, hy, rfl⟩
  let fwd : {x : Finset ℕ × ℤ //
      x.1 ∈ SC n ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - (t : ℤ)) ∧
      x.2 % (t : ℤ) = (m : ℤ)} → Target := fun x =>
    let Q := runnerPos t x.1.1 m
    let k := scWeight Q
    let P0 := x.1.1.filter (fun y => y % t ≠ m)
    let q := x.1.2 / (t : ℤ)
    have hPn : scWeight x.1.1 = n := mem_SC.mp x.2.1
    have hw := scWeight_split_middle htm x.1.1
    have hklt : k < n / t + 1 := by
      have : k ≤ n / t := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      omega
    have hzq : x.1.2 = q * (t : ℤ) + (m : ℤ) := by
      have := Int.ediv_mul_add_emod x.1.2 (t : ℤ)
      rw [x.2.2.2.2] at this; exact this.symm
    have hzq' : x.1.2 - (t : ℤ) = (q - 1) * (t : ℤ) + (m : ℤ) := by linarith
    ⟨⟨k, hklt⟩,
     ⟨P0, Finset.mem_filter.mpr ⟨mem_SC.mpr (by change scWeight P0 = n - t * k; dsimp only [P0, k, Q]; omega),
       fun y hy => (Finset.mem_filter.mp hy).2⟩⟩,
     ⟨⟨Q, q⟩, mem_SC.mpr rfl,
      by rw [← hpair_mid x.1.1, mayaMem_runnerPair ht hmlt, ← hzq]; exact x.2.2.1,
      by rw [← hpair_mid x.1.1, mayaMem_runnerPair ht hmlt, ← hzq']; exact x.2.2.2.1⟩⟩
  let bwd : Target → {x : Finset ℕ × ℤ //
      x.1 ∈ SC n ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - (t : ℤ)) ∧
      x.2 % (t : ℤ) = (m : ℤ)} := fun y =>
    let P0 := y.2.1.1
    let Q := y.2.2.1.1
    let q := y.2.2.1.2
    let P := P0 ∪ Q.image (fun x => x * t + m)
    let z := q * (t : ℤ) + (m : ℤ)
    have hP0' := Finset.mem_filter.mp y.2.1.2
    have hrec := hrecomb_filt P0 Q hP0'.2
    have htk : t * y.1.1 ≤ n := by
      have : y.1.1 ≤ n / t := by omega
      calc t * y.1.1 ≤ t * (n / t) := Nat.mul_le_mul_left t this
        _ ≤ n := Nat.mul_div_le n t
    ⟨⟨P, z⟩, by
      refine ⟨mem_SC.mpr ?_, ?_, ?_, ?_⟩
      · change scWeight P = n
        rw [scWeight_split_middle htm P, hrec.1, hrec.2]
        have h1 : scWeight P0 = n - t * y.1.1 := mem_SC.mp hP0'.1
        have h2 : scWeight Q = y.1.1 := mem_SC.mp y.2.2.2.1
        rw [h1, h2]; omega
      · rw [← mayaMem_runnerPair ht hmlt, hpair_mid P, hrec.2]; exact y.2.2.2.2.1
      · have hzq' : z - (t : ℤ) = (q - 1) * (t : ℤ) + (m : ℤ) := by dsimp only [z]; ring
        rw [hzq', ← mayaMem_runnerPair ht hmlt, hpair_mid P, hrec.2]; exact y.2.2.2.2.2
      · dsimp only [z]
        rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]⟩
  have hleft : Function.LeftInverse bwd fwd := by
    rintro ⟨⟨P, z⟩, hP, hz1, hz2, hmod⟩
    apply Subtype.ext; dsimp only [bwd, fwd]; ext1
    · ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, mem_runnerPos hmlt]
      constructor
      · rintro (⟨hx, _⟩ | ⟨y, hy, rfl⟩)
        · exact hx
        · exact hy
      · intro hx
        by_cases hm : x % t = m
        · right; have hdm := div_mul_add_mod_eq x t; rw [hm] at hdm
          exact ⟨x / t, hdm.symm ▸ hx, hdm⟩
        · left; exact ⟨hx, hm⟩
    · have := Int.ediv_mul_add_emod z (t : ℤ); rw [hmod] at this; exact this
  have hright : Function.RightInverse bwd fwd := by
    rintro ⟨⟨k, hklt⟩, ⟨P0, hP0⟩, ⟨⟨Q, q⟩, hQ, hq1, hq2⟩⟩
    have hP0' := Finset.mem_filter.mp hP0
    have hrec := hrecomb_filt P0 Q hP0'.2
    have hQwt : scWeight Q = k := mem_SC.mp hQ
    have hqeq : (q * (t : ℤ) + (m : ℤ)) / (t : ℤ) = q := by
      rw [Int.mul_add_ediv_right _ _ (by omega : (t : ℤ) ≠ 0),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
    dsimp only [fwd, bwd]
    have hfst : (⟨scWeight (runnerPos t (P0 ∪ Q.image (fun x => x * t + m)) m), by
        have hPn : scWeight (P0 ∪ Q.image (fun x => x * t + m)) = n := by
          rw [scWeight_split_middle htm, hrec.1, hrec.2]
          have h1 : scWeight P0 = n - t * k := mem_SC.mp hP0'.1
          have htk : t * k ≤ n := calc
            t * k ≤ t * (n / t) := Nat.mul_le_mul_left t (by omega)
            _ ≤ n := Nat.mul_div_le n t
          rw [h1, hQwt]; omega
        have hw := scWeight_split_middle htm (P0 ∪ Q.image (fun x => x * t + m))
        have : scWeight (runnerPos t (P0 ∪ Q.image (fun x => x * t + m)) m) ≤ n / t :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        omega⟩ : Fin (n / t + 1)) = ⟨k, hklt⟩ := Fin.ext (by dsimp only; rw [hrec.2, hQwt])
    refine Sigma.ext hfst ?_
    have hval : ∀ (k' : Fin (n / t + 1)) (hk' : k' = ⟨k, hklt⟩)
        (a : {P0' : Finset ℕ // P0' ∈ (SC (n - t * k'.1)).filter (fun P => ∀ x ∈ P, x % t ≠ m)})
        (b : {y : Finset ℕ × ℤ // y.1 ∈ SC k'.1 ∧ mayaMem (y.1, y.1) y.2 ∧ ¬ mayaMem (y.1, y.1) (y.2 - 1)}),
        a.1 = P0 → b.1 = (Q, q) →
        HEq (a, b) ((⟨P0, hP0⟩ : {P0' : Finset ℕ // P0' ∈ (SC (n - t * k)).filter (fun P => ∀ x ∈ P, x % t ≠ m)}),
          (⟨(Q, q), hQ, hq1, hq2⟩ : {y : Finset ℕ × ℤ // y.1 ∈ SC k ∧ mayaMem (y.1, y.1) y.2 ∧ ¬ mayaMem (y.1, y.1) (y.2 - 1)})) := by
      rintro _ rfl ⟨_, _⟩ ⟨_, _⟩ rfl rfl; exact HEq.rfl
    exact hval _ hfst _ _ hrec.1 (Prod.ext hrec.2 hqeq)
  exact Nat.card_congr ⟨fwd, bwd, hleft, hright⟩

/-- Exact formula for `midHooks t m n` via convolving `aStar_one_add_prev` with `nonmidCount` and strong induction. -/
lemma midHooks_eq {t m : ℕ} (htm : t = 2 * m + 1) (n : ℕ) :
    midHooks t m n =
      (if t ≤ n then qStarExcl t (n - t) else 0) +
      2 * ∑ j ∈ Finset.Icc 1 ((n / t - 1) / 2), qStarExcl t (n - (2 * j + 1) * t) := by
  have ht : 1 ≤ t := by omega
  have htodd : Odd t := ⟨m, htm⟩
  have hrec_mid : ∀ N : ℕ,
      midHooks t m N + (if t ≤ N then midHooks t m (N - t) else 0) =
        (if t ≤ N then qStar (N - t) else 0) +
        2 * ∑ j ∈ Finset.Icc 1 ((N / t - 1) / 2), qStar (N - (2 * j + 1) * t) := by
    intro N
    rw [midHooks_conv htm N]
    have hprev : (if t ≤ N then midHooks t m (N - t) else 0) =
        ∑ k ∈ Finset.range (N / t + 1),
          nonmidCount t m (N - t * k) * (if 1 ≤ k then aStar 1 (k - 1) else 0) := by
      split_ifs with hN
      · rw [midHooks_conv htm (N - t)]
        have hdiv : (N - t) / t + 1 = N / t := by
          have : N = (N - t) + t := by omega
          conv_rhs => rw [this, Nat.add_div_right _ (by omega)]
        rw [hdiv, Finset.sum_range_succ']
        simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsub : N - t * (k + 1) = N - t - t * k := by ring_nf; omega
        simp [hsub]
      · have h0 : N / t = 0 := Nat.div_eq_of_lt (not_le.mp hN)
        simp [h0]
    rw [hprev, ← Finset.sum_add_distrib]
    have hcomb : ∑ k ∈ Finset.range (N / t + 1),
        (nonmidCount t m (N - t * k) * aStar 1 k +
          nonmidCount t m (N - t * k) * (if 1 ≤ k then aStar 1 (k - 1) else 0)) =
        (∑ k ∈ Finset.range (N / t + 1),
          nonmidCount t m (N - t * k) * (if 1 ≤ k then qStar (k - 1) else 0)) +
        2 * (∑ k ∈ Finset.range (N / t + 1),
          ∑ j ∈ Finset.Icc 1 ((k - 1) / 2), nonmidCount t m (N - t * k) * qStar (k - (2 * j + 1))) := by
      have hterm : ∀ k ∈ Finset.range (N / t + 1),
          nonmidCount t m (N - t * k) * aStar 1 k +
            nonmidCount t m (N - t * k) * (if 1 ≤ k then aStar 1 (k - 1) else 0) =
          nonmidCount t m (N - t * k) * (if 1 ≤ k then qStar (k - 1) else 0) +
          2 * ∑ j ∈ Finset.Icc 1 ((k - 1) / 2), nonmidCount t m (N - t * k) * qStar (k - (2 * j + 1)) := by
        intro k _
        rw [← mul_add, aStar_one_add_prev k, mul_add, ← mul_assoc, mul_comm (nonmidCount t m (N - t * k)) 2,
          mul_assoc, Finset.mul_sum]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcomb]
    congr 1
    · split_ifs with hN
      · rw [qStar_conv_middle htm (N - t)]
        have hdiv : (N - t) / t + 1 = N / t := by
          have : N = (N - t) + t := by omega
          conv_rhs => rw [this, Nat.add_div_right _ (by omega)]
        rw [hdiv, Finset.sum_range_succ']
        simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsub : N - t * (k + 1) = N - t - t * k := by ring_nf; omega
        simp [hsub]
      · have h0 : N / t = 0 := Nat.div_eq_of_lt (not_le.mp hN)
        simp [h0]
    · congr 1
      have hdiv_sub : ∀ j, 2 * j + 1 ≤ N / t → (N - (2 * j + 1) * t) / t = N / t - (2 * j + 1) := by
        intro j hj
        have hle : (2 * j + 1) * t ≤ N := calc
          (2 * j + 1) * t ≤ (N / t) * t := Nat.mul_le_mul_right t hj
          _ ≤ N := Nat.div_mul_le_self N t
        have h1 : N = (N - (2 * j + 1) * t) + (2 * j + 1) * t := by omega
        have h2 := Nat.add_mul_div_right (N - (2 * j + 1) * t) (2 * j + 1) (by omega : 0 < t)
        rw [← h1] at h2
        omega
      have hswap : (∑ k ∈ Finset.range (N / t + 1),
          ∑ j ∈ Finset.Icc 1 ((k - 1) / 2), nonmidCount t m (N - t * k) * qStar (k - (2 * j + 1))) =
          ∑ j ∈ Finset.Icc 1 ((N / t - 1) / 2),
            ∑ k' ∈ Finset.range ((N - (2 * j + 1) * t) / t + 1),
              nonmidCount t m (N - (2 * j + 1) * t - t * k') * qStar k' := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 - (2 * x.2 + 1)⟩) ?_ ?_ ?_ ?_
        · rintro ⟨k, j⟩ hkj
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hkj ⊢
          have hdiv := hdiv_sub j (by omega)
          refine ⟨⟨hkj.2.1, by omega⟩, by omega⟩
        · rintro ⟨k₁, j₁⟩ h1 ⟨k₂, j₂⟩ h2 heq
          simp only [Finset.mem_sigma, Finset.mem_Icc] at h1 h2
          have hj : j₁ = j₂ := by simpa using congrArg Sigma.fst heq
          subst hj
          have hk : k₁ - (2 * j₁ + 1) = k₂ - (2 * j₁ + 1) := by
            simpa using eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          have : k₁ = k₂ := by omega
          subst this; rfl
        · rintro ⟨j, k'⟩ hjk
          simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hjk ⊢
          have hdiv := hdiv_sub j (by omega)
          refine ⟨⟨k' + (2 * j + 1), j⟩, ?_, ?_⟩
          · dsimp only; exact ⟨by omega, by omega, by omega⟩
          · simp
        · rintro ⟨k, j⟩ hkj
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hkj
          have hsub : N - t * k = N - (2 * j + 1) * t - t * (k - (2 * j + 1)) := by
            have : t * k = (2 * j + 1) * t + t * (k - (2 * j + 1)) := by
              calc t * k = t * ((2 * j + 1) + (k - (2 * j + 1))) := by congr 1; omega
                _ = (2 * j + 1) * t + t * (k - (2 * j + 1)) := by ring
            omega
          simp [hsub]
      rw [hswap]
      refine Finset.sum_congr rfl fun j _ => (qStar_conv_middle htm (N - (2 * j + 1) * t)).symm
  let R : ℕ → ℕ := fun N =>
    (if t ≤ N then qStarExcl t (N - t) else 0) +
    2 * ∑ j ∈ Finset.Icc 1 ((N / t - 1) / 2), qStarExcl t (N - (2 * j + 1) * t)
  have hrec_R : ∀ N : ℕ,
      R N + (if t ≤ N then R (N - t) else 0) =
        (if t ≤ N then qStar (N - t) else 0) +
        2 * ∑ j ∈ Finset.Icc 1 ((N / t - 1) / 2), qStar (N - (2 * j + 1) * t) := by
    intro N
    dsimp only [R]
    by_cases hN : t ≤ N
    · rw [if_pos hN, if_pos hN, if_pos hN]
      have hdiv : (N - t) / t = N / t - 1 := by
        have h1 : (N - t) + t = N := by omega
        have h2 := Nat.add_div_right (N - t) (by omega : 0 < t)
        rw [h1] at h2
        rw [h2, Nat.add_sub_cancel]
      have hq1 : qStar (N - t) = qStarExcl t (N - t) + if t ≤ N - t then qStarExcl t (N - t - t) else 0 :=
        qStar_eq_add_excl htodd
      have hsum : ∑ j ∈ Finset.Icc 1 ((N / t - 1) / 2), qStar (N - (2 * j + 1) * t) =
          (∑ j ∈ Finset.Icc 1 ((N / t - 1) / 2), qStarExcl t (N - (2 * j + 1) * t)) +
          (∑ j ∈ Finset.Icc 1 (((N - t) / t - 1) / 2), qStarExcl t (N - t - (2 * j + 1) * t)) := by
        have hterm : ∀ j ∈ Finset.Icc 1 ((N / t - 1) / 2),
            qStar (N - (2 * j + 1) * t) =
              qStarExcl t (N - (2 * j + 1) * t) +
              if t ≤ N - (2 * j + 1) * t then qStarExcl t (N - (2 * j + 1) * t - t) else 0 :=
          fun j _ => qStar_eq_add_excl htodd
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_filter]
        have hset : (Finset.Icc 1 ((N / t - 1) / 2)).filter (fun j => t ≤ N - (2 * j + 1) * t) =
            Finset.Icc 1 (((N - t) / t - 1) / 2) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hj1, hj2⟩, hle⟩
            have h1 : (2 * j + 1) * t ≤ N := calc
              (2 * j + 1) * t ≤ (N / t) * t := Nat.mul_le_mul_right t (by omega)
              _ ≤ N := Nat.div_mul_le_self N t
            have hmul : (2 * j + 2) * t ≤ N := by
              have : (2 * j + 2) * t = (2 * j + 1) * t + t := by ring
              omega
            have : 2 * j + 2 ≤ N / t := (Nat.le_div_iff_mul_le (by omega)).mpr hmul
            omega
          · rintro ⟨hj1, hj2⟩
            have hmul : (2 * j + 2) * t ≤ N := calc
              (2 * j + 2) * t ≤ (N / t) * t := Nat.mul_le_mul_right t (by omega)
              _ ≤ N := Nat.div_mul_le_self N t
            have hexp : (2 * j + 2) * t = (2 * j + 1) * t + t := by ring
            refine ⟨⟨hj1, by omega⟩, by omega⟩
        rw [hset]
        refine Finset.sum_congr rfl fun j _ => by congr 1; omega
      rw [hq1, hsum]; omega
    · have h0 : N / t = 0 := Nat.div_eq_of_lt (not_le.mp hN)
      simp [hN, h0]
  change midHooks t m n = R n
  induction n using Nat.strong_induction_on with
  | h N ih =>
    have h1' := hrec_mid N
    have h2' := hrec_R N
    by_cases hN : t ≤ N
    · rw [if_pos hN] at h1' h2'
      have hprev : midHooks t m (N - t) = R (N - t) := ih (N - t) (by omega)
      omega
    · rw [if_neg hN] at h1' h2'
      omega

/-- **Lower bound for odd `t ≥ 3`**: `t * ∑ j ∈ Icc 1 (n / (2 * t)), qStar (n - 2 * t * j) ≤ aStar t n + 1`. -/
theorem aStar_odd_ge {t n : ℕ} (htodd : Odd t) (ht3 : 3 ≤ t) :
    t * ∑ j ∈ Finset.Icc 1 (n / (2 * t)), qStar (n - 2 * t * j) ≤ aStar t n + 1 := by
  rcases htodd with ⟨m, htm⟩
  have ht : 1 ≤ t := by omega
  have hmlt : m < t := by omega
  have hsplit : aStar t n =
      (t - 1) * (∑ j ∈ Finset.Icc 1 (n / (2 * t)), qStar (n - 2 * t * j)) + midHooks t m n := by
    rw [aStar_eq_sum_runners ht]
    have hmem : m ∈ Finset.range t := Finset.mem_range.mpr hmlt
    rw [← Finset.sum_erase_add _ _ hmem]
    congr 1
    have her : ∑ r ∈ (Finset.range t).erase m,
        Nat.card {x : Finset ℕ × ℤ //
          x.1 ∈ SC n ∧ mayaMem (x.1, x.1) x.2 ∧ ¬ mayaMem (x.1, x.1) (x.2 - (t : ℤ)) ∧
          x.2 % (t : ℤ) = (r : ℤ)} =
        ∑ _r ∈ (Finset.range t).erase m, ∑ j ∈ Finset.Icc 1 (n / (2 * t)), qStar (n - 2 * t * j) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_erase, Finset.mem_range] at hr
      exact card_runner_hooks_eq ht hr.2 (by omega)
    rw [her, Finset.sum_const, Finset.card_erase_of_mem hmem, Finset.card_range, smul_eq_mul]
  have hmid_lb : ∑ j ∈ Finset.Icc 1 (n / (2 * t)), qStar (n - 2 * t * j) ≤ midHooks t m n + 1 := by
    rw [midHooks_eq htm n]
    let Q := n / (2 * t)
    change ∑ j ∈ Finset.Icc 1 Q, qStar (n - 2 * t * j) ≤ _
    have hexp : ∑ j ∈ Finset.Icc 1 Q, qStar (n - 2 * t * j) =
        (∑ j ∈ Finset.Icc 1 Q, qStarExcl t (n - 2 * t * j)) +
        (∑ j ∈ Finset.Icc 1 ((n / t - 1) / 2), qStarExcl t (n - (2 * j + 1) * t)) := by
      have hterm : ∀ j ∈ Finset.Icc 1 Q,
          qStar (n - 2 * t * j) =
            qStarExcl t (n - 2 * t * j) +
            if t ≤ n - 2 * t * j then qStarExcl t (n - 2 * t * j - t) else 0 :=
        fun j _ => qStar_eq_add_excl ⟨m, htm⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter]
      have hset : (Finset.Icc 1 Q).filter (fun j => t ≤ n - 2 * t * j) =
          Finset.Icc 1 ((n / t - 1) / 2) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc, Q]
        constructor
        · rintro ⟨⟨hj1, hj2⟩, hle⟩
          have h1 : 2 * t * j ≤ n := calc
            2 * t * j ≤ 2 * t * (n / (2 * t)) := Nat.mul_le_mul_left (2 * t) hj2
            _ ≤ n := Nat.mul_div_le n (2 * t)
          have h2 : (2 * j + 1) * t ≤ n := by
            have : (2 * j + 1) * t = 2 * t * j + t := by ring
            omega
          have h3 : 2 * j + 1 ≤ n / t := (Nat.le_div_iff_mul_le (by omega)).mpr h2
          omega
        · rintro ⟨hj1, hj2⟩
          have h1 : (2 * j + 1) * t ≤ n := calc
            (2 * j + 1) * t ≤ (n / t) * t := Nat.mul_le_mul_right t (by omega)
            _ ≤ n := Nat.div_mul_le_self n t
          have hexp2 : (2 * j + 1) * t = 2 * t * j + t := by ring
          have h2 : j * (2 * t) ≤ n := by linarith
          exact ⟨⟨hj1, (Nat.le_div_iff_mul_le (by omega)).mpr h2⟩, by omega⟩
      rw [hset]
      refine Finset.sum_congr rfl fun j _ => by congr 1; ring_nf; omega
    have hfirst : ∑ j ∈ Finset.Icc 1 Q, qStarExcl t (n - 2 * t * j) ≤
        (if t ≤ n then qStarExcl t (n - t) else 0) +
        (∑ j ∈ Finset.Icc 1 ((n / t - 1) / 2), qStarExcl t (n - (2 * j + 1) * t)) + 1 := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero hQ0
        have htlen : t ≤ n := by
          have : 2 * t * 1 ≤ n := calc
            2 * t * 1 ≤ 2 * t * Q := Nat.mul_le_mul_left (2 * t) hQ1
            _ ≤ n := Nat.mul_div_le n (2 * t)
          omega
        rw [if_pos htlen]
        have hle_j : ∀ j ∈ Finset.Icc 1 Q,
            qStarExcl t (n - 2 * t * j) ≤
              qStarExcl t (n - (2 * j - 1) * t) + if j = Q then 1 else 0 := by
          intro j hj
          simp only [Finset.mem_Icc] at hj
          by_cases h2 : 2 ≤ n - 2 * t * j
          · have hst := qStarExcl_mono_step (t := t) (m := n - 2 * t * j) ⟨m, htm⟩ ht3 h2
            have h2tj : 2 * t * j ≤ n := calc
              2 * t * j ≤ 2 * t * Q := Nat.mul_le_mul_left (2 * t) hj.2
              _ ≤ n := Nat.mul_div_le n (2 * t)
            have heq : n - 2 * t * j + t = n - (2 * j - 1) * t := by
              have : (2 * j - 1) * t + t = 2 * t * j := by
                have : 2 * j - 1 + 1 = 2 * j := by omega
                calc (2 * j - 1) * t + t = (2 * j - 1 + 1) * t := by ring
                  _ = 2 * j * t := by rw [this]
                  _ = 2 * t * j := by ring
              omega
            rw [heq] at hst
            omega
          · have hjQ : j = Q := by
              by_contra hne
              have hlt : j + 1 ≤ Q := by omega
              have hle : 2 * t * (j + 1) ≤ n := calc
                2 * t * (j + 1) ≤ 2 * t * Q := Nat.mul_le_mul_left (2 * t) hlt
                _ ≤ n := Nat.mul_div_le n (2 * t)
              have : 2 * t * (j + 1) = 2 * t * j + 2 * t := by ring
              omega
            rw [if_pos hjQ]
            have hq1 : qStarExcl t (n - 2 * t * j) ≤ 1 := by
              have hle_q : qStarExcl t (n - 2 * t * j) ≤ qStar (n - 2 * t * j) :=
                Finset.card_le_card (Finset.filter_subset _ _)
              have hlt2 : n - 2 * t * j = 0 ∨ n - 2 * t * j = 1 := by omega
              rcases hlt2 with h0 | h1
              · rw [h0] at hle_q ⊢; rw [qStar_zero] at hle_q; exact hle_q
              · rw [h1] at hle_q ⊢; rw [qStar_one] at hle_q; exact hle_q
            omega
        calc ∑ j ∈ Finset.Icc 1 Q, qStarExcl t (n - 2 * t * j)
            ≤ ∑ j ∈ Finset.Icc 1 Q, (qStarExcl t (n - (2 * j - 1) * t) + if j = Q then 1 else 0) :=
              Finset.sum_le_sum hle_j
          _ = (∑ j ∈ Finset.Icc 1 Q, qStarExcl t (n - (2 * j - 1) * t)) + 1 := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
              simp [hQ1]
          _ ≤ qStarExcl t (n - t) +
              (∑ j ∈ Finset.Icc 1 ((n / t - 1) / 2), qStarExcl t (n - (2 * j + 1) * t)) + 1 := by
              have hsp : Finset.Icc 1 Q = {1} ∪ Finset.Icc 2 Q := by
                ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
              have hdj : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 Q) := by
                rw [Finset.disjoint_left]; intro j h1 h2
                simp only [Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega
              rw [hsp, Finset.sum_union hdj, Finset.sum_singleton]
              simp only [mul_one, Nat.reduceSub, one_mul]
              have hsub : ∑ j ∈ Finset.Icc 2 Q, qStarExcl t (n - (2 * j - 1) * t) ≤
                  ∑ j ∈ Finset.Icc 1 ((n / t - 1) / 2), qStarExcl t (n - (2 * j + 1) * t) := by
                have hsh : ∑ j ∈ Finset.Icc 2 Q, qStarExcl t (n - (2 * j - 1) * t) =
                    ∑ j ∈ Finset.Icc 1 (Q - 1), qStarExcl t (n - (2 * j + 1) * t) := by
                  refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
                  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
                  · intro j₁ h1 j₂ h2 h; simp only [Finset.mem_Icc] at h1 h2; omega
                  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; exact ⟨j + 1, ⟨by omega, by omega⟩, by omega⟩
                  · intro j hj; simp only [Finset.mem_Icc] at hj; congr 1; congr 1; congr 1; omega
                rw [hsh]
                refine Finset.sum_le_sum_of_subset ?_
                intro j hj
                simp only [Finset.mem_Icc, Q] at hj ⊢
                have h1 : 2 * (n / (2 * t)) ≤ n / t := by
                  have hmul : (2 * (n / (2 * t))) * t ≤ n := by
                    calc (2 * (n / (2 * t))) * t = 2 * t * (n / (2 * t)) := by ring
                      _ ≤ n := Nat.mul_div_le n (2 * t)
                  exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
                omega
              omega
    omega
  rw [hsplit]
  let S := ∑ j ∈ Finset.Icc 1 (n / (2 * t)), qStar (n - 2 * t * j)
  change t * S ≤ (t - 1) * S + midHooks t m n + 1
  have hmul : t * S = (t - 1) * S + S := by
    have : t = (t - 1) + 1 := by omega
    calc t * S = ((t - 1) + 1) * S := by rw [← this]
      _ = (t - 1) * S + S := by ring
  omega

/-- Combined main theorem proving both Conjectures 7.2 and 7.3 of arXiv:2303.16512. -/
theorem main_proved :
    (∀ t : ℕ, 2 ≤ t →
      (∃ N : ℕ, ∀ n : ℕ, N < n → bStar t n ≤ aStar t n) ∧
      Filter.Tendsto (fun n : ℕ => (aStar t n : ℤ) - (bStar t n : ℤ))
        Filter.atTop Filter.atTop) ∧
    (∀ n m : ℕ, 1 ≤ m → 2 * m ∣ aStar (2 * m) n) := by
  constructor
  · intro t ht
    apply bias_of_aStar_lower_bound ht
    intro n
    rcases Nat.even_or_odd t with ⟨m, rfl⟩ | hodd
    · have hm : 1 ≤ m := by omega
      have h2m : m + m = 2 * m := by ring
      rw [h2m, aStar_even_eq n m hm]
      have h4m : 2 * (2 * m) = 4 * m := by ring
      rw [h4m]; omega
    · exact aStar_odd_ge hodd (by rcases hodd with ⟨k, rfl⟩; omega)
  · intro n m hm
    rw [aStar_even_eq n m hm]
    exact dvd_mul_right _ _

end OMA.P_arxiv_2303_16512

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_16512.main :=
  OMA.P_arxiv_2303_16512.main_proved
