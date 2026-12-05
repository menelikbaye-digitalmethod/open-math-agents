import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H1_R1_H1_R1_H2_R1

-- Problem: Erdős Problem 19 — large_n (R1.H1.R1.H1.R1.H2.R1.H1: commonPoint case of bounded-rank linear hypergraph)
-- Target: OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R1_H1_R1_H2_R1.H1

/-!
Proof of `OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R1_H1_R1_H2_R1.H1`:
Every linear hypergraph `L` on `n ≥ 1` vertices whose blocks of size `≠ 2` all share a common
hub `h` is `n`-edge-colorable (in fact with no rank bound and no `nearFull` needed).

Construction (Schauz 2016, Theorem 2.7 specialization):
Delete the hub `h`. Every block through `h` (of any size `≥ 2`) has a nonempty petal inside
`V' = Fin n \ {h}` of size `m = n - 1`, and by linearity these petals are pairwise disjoint.
Order `V'` by `Fin m` so that every petal (and each uncovered vertex as a singleton) is a
contiguous interval `[b, e) ⊆ {0, ..., m - 1}`.
- Color each hub block by the start `b < m` of its petal's interval.
- Every non-hub block has size `2`, corresponding to `i < j < m`. Put `u = i + j + 1`:
  * If `u ≤ m`, color it `u`.
  * If `u > m`, put `t = u - m`. If `t` starts a part, color it by the start of the preceding
    part (`start (t - 1)`); otherwise color it `t`.

For any part `[b, e)`, pairs receiving color `b` satisfy either `i + j + 1 = b` (so `i, j < b`)
or `i + j + 1 = m + e` (so `i, j ≥ e`), which are disjoint from each other and from `[b, e)`.
For any non-start color `c`, pairs receiving color `c` satisfy `i + j + 1 = c` (`i, j < c`) or
`i + j + 1 = m + c` (`i, j ≥ c`), again disjoint and forming matchings by additive cancellation.
-/

namespace Erdos19CommonPoint

open Finset Filter

section ArithmeticColoring

/-- Given a partition of `{0, ..., m - 1}` into contiguous intervals described by `partStart : ℕ → ℕ`,
color an ordered pair `i < j < m` with a color in `{0, ..., m}`. -/
def pairColor (m : ℕ) (partStart : ℕ → ℕ) (i j : ℕ) : ℕ :=
  let u := i + j + 1
  if u ≤ m then u
  else
    let t := u - m
    if partStart t = t then partStart (t - 1) else t

/-- Axioms for a contiguous interval partition of `{0, ..., m - 1}` via `partStart` and `partEnd`:
each `x < m` lies in `[partStart x, partEnd x) ⊆ [0, m)`, and `partStart` / `partEnd` are
constant on each interval. -/
structure IntervalPartition (m : ℕ) where
  partStart : ℕ → ℕ
  partEnd : ℕ → ℕ
  start_le : ∀ x < m, partStart x ≤ x
  lt_end : ∀ x < m, x < partEnd x
  end_le : ∀ x < m, partEnd x ≤ m
  start_eq : ∀ x < m, ∀ y < m, partStart x ≤ y → y < partEnd x → partStart y = partStart x
  end_eq : ∀ x < m, ∀ y < m, partStart x ≤ y → y < partEnd x → partEnd y = partEnd x

lemma IntervalPartition.start_idemp {m : ℕ} (P : IntervalPartition m) {x : ℕ} (hx : x < m) :
    P.partStart (P.partStart x) = P.partStart x :=
  P.start_eq x hx (P.partStart x) (lt_of_le_of_lt (P.start_le x hx) hx) le_rfl
    (lt_of_le_of_lt (P.start_le x hx) (P.lt_end x hx))

lemma IntervalPartition.end_at_start {m : ℕ} (P : IntervalPartition m) {x : ℕ} (hx : x < m) :
    P.partEnd (P.partStart x) = P.partEnd x :=
  P.end_eq x hx (P.partStart x) (lt_of_le_of_lt (P.start_le x hx) hx) le_rfl
    (lt_of_le_of_lt (P.start_le x hx) (P.lt_end x hx))

lemma IntervalPartition.end_pred_eq_of_isStart {m : ℕ} (P : IntervalPartition m)
    {t : ℕ} (ht0 : 0 < t) (htm : t < m) (hstart : P.partStart t = t) :
    P.partEnd (t - 1) = t := by
  have htm1 : t - 1 < m := by omega
  have hlt : t - 1 < P.partEnd (t - 1) := P.lt_end (t - 1) htm1
  by_contra hne
  have hgt : t < P.partEnd (t - 1) := by omega
  have hle : P.partStart (t - 1) ≤ t := by
    have := P.start_le (t - 1) htm1; omega
  have hst := P.start_eq (t - 1) htm1 t htm hle hgt
  have := P.start_le (t - 1) htm1
  omega

lemma pairColor_le {m : ℕ} (P : IntervalPartition m) {i j : ℕ} (hij : i < j) (hjm : j < m) :
    pairColor m P.partStart i j ≤ m := by
  dsimp only [pairColor]
  split_ifs with h1 h2
  · exact h1
  · have htm1 : i + j + 1 - m - 1 < m := by omega
    exact (P.start_le _ htm1).trans (by omega)
  · omega

/-- Every colored pair `i < j < m` satisfies one of three mutually exclusive location regimes:
(1) `i + j + 1 = c` with `i < j < c`,
(2) `i + j + 1 = m + c` with `c ≤ i < j` and `partStart c ≠ c`,
(3) `i + j + 1 = m + partEnd c` with `c < m`, `partStart c = c`, and `partEnd c ≤ i < j`. -/
lemma pairColor_trichotomy {m : ℕ} (P : IntervalPartition m) {i j : ℕ}
    (hij : i < j) (hjm : j < m) :
    let c := pairColor m P.partStart i j
    (i + j + 1 = c ∧ j < c) ∨
    (i + j + 1 = m + c ∧ c ≤ i ∧ (c < m → P.partStart c ≠ c)) ∨
    (c < m ∧ P.partStart c = c ∧ i + j + 1 = m + P.partEnd c ∧ P.partEnd c ≤ i) := by
  dsimp only [pairColor]
  split_ifs with h1 h2
  · left
    exact ⟨rfl, by omega⟩
  · right; right
    set t := i + j + 1 - m with ht_def
    have ht0 : 0 < t := by omega
    have htm : t < m := by omega
    have htm1 : t - 1 < m := by omega
    set c := P.partStart (t - 1) with hc_def
    have hcm : c < m := lt_of_le_of_lt (P.start_le (t - 1) htm1) htm1
    have hc_start : P.partStart c = c := P.start_idemp htm1
    have hc_end : P.partEnd c = t := by
      rw [hc_def, P.end_at_start htm1]
      exact P.end_pred_eq_of_isStart ht0 htm h2
    refine ⟨hcm, hc_start, ?_, ?_⟩ <;> omega
  · right; left
    set t := i + j + 1 - m with ht_def
    have htm : t < m := by omega
    refine ⟨by omega, by omega, fun _ => h2⟩

/-- Two distinct pairs sharing a vertex receive distinct colors. -/
lemma pairColor_proper {m : ℕ} (P : IntervalPartition m)
    {i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ < j₁) (hj1 : j₁ < m) (h2 : i₂ < j₂) (hj2 : j₂ < m)
    (hne : (i₁, j₁) ≠ (i₂, j₂))
    (hshare : i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂) :
    pairColor m P.partStart i₁ j₁ ≠ pairColor m P.partStart i₂ j₂ := by
  intro heq
  set c := pairColor m P.partStart i₁ j₁ with hc_def
  have ht1 := pairColor_trichotomy P h1 hj1
  have ht2 := pairColor_trichotomy P h2 hj2
  dsimp only at ht1 ht2
  rw [← hc_def] at ht1
  rw [← heq] at ht2
  rcases ht1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1, hc1⟩ | ⟨hcm1, hst1, ha1, hb1⟩ <;>
  rcases ht2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2, hc2⟩ | ⟨hcm2, hst2, ha2, hb2⟩
  · rcases hshare with rfl | rfl | rfl | rfl <;>
      first | exact hne (Prod.ext (by omega) (by omega)) | omega
  · rcases hshare with rfl | rfl | rfl | rfl <;> omega
  · have := P.lt_end c hcm2
    rcases hshare with rfl | rfl | rfl | rfl <;> omega
  · rcases hshare with rfl | rfl | rfl | rfl <;> omega
  · rcases hshare with rfl | rfl | rfl | rfl <;>
      first | exact hne (Prod.ext (by omega) (by omega)) | omega
  · exact absurd hst2 (hc1 hcm2)
  · have := P.lt_end c hcm1
    rcases hshare with rfl | rfl | rfl | rfl <;> omega
  · exact absurd hst1 (hc2 hcm1)
  · rcases hshare with rfl | rfl | rfl | rfl <;>
      first | exact hne (Prod.ext (by omega) (by omega)) | omega

/-- No pair incident to a vertex `x` receives the color `P.partStart x`. -/
lemma pairColor_ne_partStart {m : ℕ} (P : IntervalPartition m)
    {i j x : ℕ} (hij : i < j) (hjm : j < m) (hxm : x < m) (hx : x = i ∨ x = j) :
    pairColor m P.partStart i j ≠ P.partStart x := by
  intro heq
  set c := P.partStart x
  have hcm : c < m := lt_of_le_of_lt (P.start_le x hxm) hxm
  have hst : P.partStart c = c := P.start_idemp hxm
  have hend : P.partEnd c = P.partEnd x := P.end_at_start hxm
  have hxlo : c ≤ x := P.start_le x hxm
  have hxhi : x < P.partEnd c := hend ▸ P.lt_end x hxm
  have ht := pairColor_trichotomy P hij hjm
  rw [heq] at ht
  rcases ht with ⟨_, hlt⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hge⟩
  · rcases hx with rfl | rfl <;> omega
  · exact hne hcm hst
  · rcases hx with rfl | rfl <;> omega

end ArithmeticColoring

/-- Given a key function `key : Fin m → α` (with `LinearOrder α`), sorting `Fin m` by `key`
yields a bijection `label : Fin m ≃ Fin m` (mapping vertex `v` to its sorted position) whose
fibers are contiguous intervals, packaged as an `IntervalPartition m`. -/
noncomputable def sortedPartition {m : ℕ} (key : Fin m → ℕ) :
    (Fin m ≃ Fin m) × IntervalPartition m := by
  classical
  let order : Fin m ≃ Fin m := Tuple.sort key
  let label : Fin m ≃ Fin m := order.symm
  let k (i : Fin m) : ℕ := key (order i)
  have hk_mono : Monotone k := Tuple.monotone_sort key
  let partStart (x : ℕ) : ℕ :=
    if hx : x < m then
      ((univ.filter fun y : Fin m => k y = k ⟨x, hx⟩).min'
        ⟨⟨x, hx⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩).val
    else x
  let partEnd (x : ℕ) : ℕ :=
    if hx : x < m then
      ((univ.filter fun y : Fin m => k y = k ⟨x, hx⟩).max'
        ⟨⟨x, hx⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩).val + 1
    else x + 1
  have hstart_le : ∀ x < m, partStart x ≤ x := by
    intro x hx
    simp only [partStart, dif_pos hx]
    exact Finset.min'_le (univ.filter fun y : Fin m => k y = k ⟨x, hx⟩) (⟨x, hx⟩ : Fin m)
      (mem_filter.mpr ⟨mem_univ _, rfl⟩)
  have hlt_end : ∀ x < m, x < partEnd x := by
    intro x hx
    simp only [partEnd, dif_pos hx]
    have hle : (⟨x, hx⟩ : Fin m) ≤ (univ.filter fun y : Fin m => k y = k ⟨x, hx⟩).max'
        ⟨⟨x, hx⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩ :=
      Finset.le_max' (univ.filter fun y : Fin m => k y = k ⟨x, hx⟩) (⟨x, hx⟩ : Fin m)
        (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    exact Nat.lt_succ_of_le hle
  have hend_le : ∀ x < m, partEnd x ≤ m := by
    intro x hx
    simp only [partEnd, dif_pos hx]
    exact ((univ.filter fun y : Fin m => k y = k ⟨x, hx⟩).max' _).isLt
  have hk_eq : ∀ x (hx : x < m) y (hy : y < m),
      partStart x ≤ y → y < partEnd x → k ⟨y, hy⟩ = k ⟨x, hx⟩ := by
    intro x hx y hy hlo hhi
    simp only [partStart, partEnd, dif_pos hx] at hlo hhi
    let S := univ.filter fun z : Fin m => k z = k ⟨x, hx⟩
    have hS : S.Nonempty := ⟨⟨x, hx⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hmin_mem : S.min' hS ∈ S := min'_mem S hS
    have hmax_mem : S.max' hS ∈ S := max'_mem S hS
    have hmin_k : k (S.min' hS) = k ⟨x, hx⟩ := (mem_filter.mp hmin_mem).2
    have hmax_k : k (S.max' hS) = k ⟨x, hx⟩ := (mem_filter.mp hmax_mem).2
    change (S.min' hS).val ≤ y at hlo
    change y < (S.max' hS).val + 1 at hhi
    have hle1 : S.min' hS ≤ ⟨y, hy⟩ := hlo
    have hle2 : ⟨y, hy⟩ ≤ S.max' hS := Nat.le_of_lt_succ hhi
    exact le_antisymm ((hk_mono hle2).trans hmax_k.le) (hmin_k.ge.trans (hk_mono hle1))
  refine ⟨label, ⟨partStart, partEnd, hstart_le, hlt_end, hend_le, ?_, ?_⟩⟩
  · intro x hx y hy hlo hhi
    have heq := hk_eq x hx y hy hlo hhi
    simp only [partStart, dif_pos hx, dif_pos hy]
    congr 1; congr 1
    ext z; simp [heq]
  · intro x hx y hy hlo hhi
    have heq := hk_eq x hx y hy hlo hhi
    simp only [partEnd, dif_pos hx, dif_pos hy]
    congr 1; congr 1; congr 1
    ext z; simp [heq]

lemma sortedPartition_partStart_eq_iff {m : ℕ} (key : Fin m → ℕ)
    {u v : Fin m} :
    let sp := sortedPartition key
    sp.2.partStart (sp.1 u).val = sp.2.partStart (sp.1 v).val ↔ key u = key v := by
  classical
  dsimp only [sortedPartition]
  let order : Fin m ≃ Fin m := Tuple.sort key
  let k : Fin m → ℕ := fun i => key (order i)
  have hku : k (order.symm u) = key u := by simp [k]
  have hkv : k (order.symm v) = key v := by simp [k]
  let Su := univ.filter fun y : Fin m => k y = k (order.symm u)
  let Sv := univ.filter fun y : Fin m => k y = k (order.symm v)
  have hSu : Su.Nonempty := ⟨order.symm u, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hSv : Sv.Nonempty := ⟨order.symm v, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hlu : (if hx : (order.symm u).val < m then
      ((univ.filter fun y : Fin m => k y = k ⟨(order.symm u).val, hx⟩).min'
        ⟨⟨(order.symm u).val, hx⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩).val
      else (order.symm u).val) = (Su.min' hSu).val := by
    rw [dif_pos (order.symm u).isLt]
  have hlv : (if hx : (order.symm v).val < m then
      ((univ.filter fun y : Fin m => k y = k ⟨(order.symm v).val, hx⟩).min'
        ⟨⟨(order.symm v).val, hx⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩).val
      else (order.symm v).val) = (Sv.min' hSv).val := by
    rw [dif_pos (order.symm v).isLt]
  change (if hx : (order.symm u).val < m then _ else _) =
      (if hx : (order.symm v).val < m then _ else _) ↔ key u = key v
  rw [hlu, hlv]
  constructor
  · intro heq
    have hmin_eq : Su.min' hSu = Sv.min' hSv := Fin.ext heq
    have hu_eq : k (Su.min' hSu) = k (order.symm u) := (mem_filter.mp (min'_mem Su hSu)).2
    have hv_eq : k (Sv.min' hSv) = k (order.symm v) := (mem_filter.mp (min'_mem Sv hSv)).2
    rw [← hku, ← hkv, ← hu_eq, ← hv_eq, hmin_eq]
  · intro hkey
    have hk_eq : k (order.symm u) = k (order.symm v) := by rw [hku, hkv, hkey]
    have hS_eq : Su = Sv := by ext z; simp [Su, Sv, hk_eq]
    have hmin : Su.min' hSu = Sv.min' hSv := by simp only [hS_eq]
    exact congrArg Fin.val hmin

/-- Any linear hypergraph `L` on `Fin n` (`n ≥ 1`) whose blocks of size `≠ 2` all contain a common
hub `h` admits a proper edge-coloring using `Fin n`. -/
theorem color_common_hub {n : ℕ} (hn : 1 ≤ n) (L : Finset (Finset (Fin n)))
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (h : Fin n) (hhub : ∀ A ∈ L, A.card ≠ 2 → h ∈ A) :
    ∃ c : Finset (Fin n) → Fin n,
      ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  let m := n - 1
  have hm : m + 1 = n := by omega
  let V' : Finset (Fin n) := univ.erase h
  have hV'_card : Fintype.card V' = m := by
    rw [Fintype.card_coe, card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin]
  let eV : V' ≃ Fin m := Fintype.equivFinOfCardEq hV'_card
  -- Key function on `Fin m`: map each non-hub vertex to the unique hub-block in `L` containing it,
  -- or to `{v}` if none exists.
  let rawKey (v : Fin n) : Finset (Fin n) :=
    if hex : ∃ A ∈ L, h ∈ A ∧ v ∈ A then hex.choose else {v}
  have hrawKey_eq {A : Finset (Fin n)} (hAL : A ∈ L) (hhA : h ∈ A) {v : Fin n}
      (hvA : v ∈ A) (hvh : v ≠ h) : rawKey v = A := by
    have hex : ∃ B ∈ L, h ∈ B ∧ v ∈ B := ⟨A, hAL, hhA, hvA⟩
    simp only [rawKey, dif_pos hex]
    obtain ⟨hBL, hhB, hvB⟩ := hex.choose_spec
    by_contra hne
    have hsub : ({h, v} : Finset (Fin n)) ⊆ hex.choose ∩ A := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hhB, hhA⟩
      · exact mem_inter.mpr ⟨hvB, hvA⟩
    have h2 : 2 ≤ (hex.choose ∩ A).card := by
      rw [← card_pair hvh.symm]
      exact card_le_card hsub
    have h1 := hlin hex.choose hBL A hAL hne
    omega
  let key (u : Fin m) : ℕ := Encodable.encode (rawKey (eV.symm u).val)
  let sp := sortedPartition key
  let label : Fin m ≃ Fin m := sp.1
  let P : IntervalPartition m := sp.2
  -- Map each non-hub vertex `v ≠ h` to its sorted index in `Fin m`.
  let idx (v : Fin n) (hv : v ≠ h) : Fin m :=
    label (eV ⟨v, mem_erase.mpr ⟨hv, mem_univ v⟩⟩)
  have hidx_inj {v₁ v₂ : Fin n} (hv₁ : v₁ ≠ h) (hv₂ : v₂ ≠ h)
      (heq : idx v₁ hv₁ = idx v₂ hv₂) : v₁ = v₂ := by
    have h1 := eV.injective (label.injective heq)
    exact congrArg Subtype.val h1
  -- For any hub block `A ∈ L`, every non-hub vertex `v ∈ A \ {h}` has the same `partStart`.
  have hhub_start_const {A : Finset (Fin n)} (hAL : A ∈ L) (hhA : h ∈ A)
      {v₁ v₂ : Fin n} (hv₁ : v₁ ∈ A) (hvh₁ : v₁ ≠ h) (hv₂ : v₂ ∈ A) (hvh₂ : v₂ ≠ h) :
      P.partStart (idx v₁ hvh₁).val = P.partStart (idx v₂ hvh₂).val := by
    apply (sortedPartition_partStart_eq_iff key).mpr
    simp only [key, Equiv.symm_apply_apply]
    rw [hrawKey_eq hAL hhA hv₁ hvh₁, hrawKey_eq hAL hhA hv₂ hvh₂]
  -- Define the coloring into `Fin n`.
  let colorNat (A : Finset (Fin n)) : ℕ :=
    if h1 : h ∈ A then
      if h2 : (A.erase h).Nonempty then
        let v := h2.choose
        have hvh : v ≠ h := (mem_erase.mp h2.choose_spec).1
        P.partStart (idx v hvh).val
      else 0
    else
      if h2 : A.card = 2 then
        let a := (Finset.card_eq_two.mp h2).choose
        let b := (Finset.card_eq_two.mp h2).choose_spec.choose
        have hab := (Finset.card_eq_two.mp h2).choose_spec.choose_spec
        have haA : a ∈ A := by rw [hab.2]; simp [a]
        have hbA : b ∈ A := by rw [hab.2]; simp [b]
        have hah : a ≠ h := fun he => h1 (he ▸ haA)
        have hbh : b ≠ h := fun he => h1 (he ▸ hbA)
        let ia := (idx a hah).val
        let ib := (idx b hbh).val
        pairColor m P.partStart (min ia ib) (max ia ib)
      else 0
  have hcolorNat_lt (A : Finset (Fin n)) : colorNat A < n := by
    unfold colorNat
    split_ifs with h1 h2 h3
    · dsimp only
      have hvh : h2.choose ≠ h := (mem_erase.mp h2.choose_spec).1
      have hlt : (idx h2.choose hvh).val < m := (idx h2.choose hvh).isLt
      have := P.start_le _ hlt
      omega
    · omega
    · dsimp only
      set a := (Finset.card_eq_two.mp h3).choose
      set b := (Finset.card_eq_two.mp h3).choose_spec.choose
      have hab := (Finset.card_eq_two.mp h3).choose_spec.choose_spec
      have haA : a ∈ A := by rw [hab.2]; simp [a]
      have hbA : b ∈ A := by rw [hab.2]; simp [b]
      have hah : a ≠ h := fun he => h1 (he ▸ haA)
      have hbh : b ≠ h := fun he => h1 (he ▸ hbA)
      have hne_idx : (idx a hah).val ≠ (idx b hbh).val := by
        intro he
        exact hab.1 (hidx_inj hah hbh (Fin.ext he))
      have hmin_lt : min (idx a hah).val (idx b hbh).val < max (idx a hah).val (idx b hbh).val := by
        omega
      have hmax_lt : max (idx a hah).val (idx b hbh).val < m :=
        max_lt (idx a hah).isLt (idx b hbh).isLt
      have hle := pairColor_le P hmin_lt hmax_lt
      exact lt_of_le_of_lt hle (by omega)
    · omega
  -- Helper: compute `colorNat A` on a hub block `A ∈ L` using any `v ∈ A` with `v ≠ h`.
  have hcolor_hub {A : Finset (Fin n)} (hAL : A ∈ L) (hhA : h ∈ A)
      {v : Fin n} (hvA : v ∈ A) (hvh : v ≠ h) :
      colorNat A = P.partStart (idx v hvh).val := by
    have hne : (A.erase h).Nonempty := ⟨v, mem_erase.mpr ⟨hvh, hvA⟩⟩
    simp only [colorNat, dif_pos hhA, dif_pos hne]
    have hspec := mem_erase.mp hne.choose_spec
    exact hhub_start_const hAL hhA hspec.2 hspec.1 hvA hvh
  -- Helper: compute `colorNat A` on a non-hub block `A = {x, y} ∈ L`.
  have hcolor_pair {A : Finset (Fin n)} (hhA : h ∉ A) {x y : Fin n} (hxy : x ≠ y)
      (hAeq : A = {x, y}) :
      colorNat A =
        let hx : x ≠ h := fun he => hhA (by rw [hAeq, he]; simp)
        let hy : y ≠ h := fun he => hhA (by rw [hAeq, he]; simp)
        pairColor m P.partStart (min (idx x hx).val (idx y hy).val)
          (max (idx x hx).val (idx y hy).val) := by
    have hcard : A.card = 2 := by rw [hAeq, card_pair hxy]
    simp only [colorNat, dif_neg hhA, dif_pos hcard]
    set a := (Finset.card_eq_two.mp hcard).choose
    set b := (Finset.card_eq_two.mp hcard).choose_spec.choose
    have hab := (Finset.card_eq_two.mp hcard).choose_spec.choose_spec
    have hpair_eq : ({a, b} : Finset (Fin n)) = {x, y} := hab.2.symm.trans hAeq
    have ha_mem : a ∈ ({x, y} : Finset (Fin n)) := hpair_eq ▸ mem_insert_self a {b}
    have hb_mem : b ∈ ({x, y} : Finset (Fin n)) :=
      hpair_eq ▸ mem_insert_of_mem (mem_singleton_self b)
    have hx : x ≠ h := fun he => hhA (by rw [hAeq, he]; simp)
    have hy : y ≠ h := fun he => hhA (by rw [hAeq, he]; simp)
    have hah : a ≠ h := fun he => hhA (he ▸ (by rw [hab.2]; simp [a] : a ∈ A))
    have hbh : b ≠ h := fun he => hhA (he ▸ (by rw [hab.2]; simp [b] : b ∈ A))
    have hidx_eq : ∀ {u v : Fin n} (hu : u ≠ h) (hv : v ≠ h), u = v → (idx u hu).val = (idx v hv).val := by
      rintro u _ hu hv rfl; rfl
    simp only [mem_insert, mem_singleton] at ha_mem hb_mem
    rcases ha_mem with ha_eq | ha_eq <;> rcases hb_mem with hb_eq | hb_eq
    · exact (hab.1 (ha_eq.trans hb_eq.symm)).elim
    · rw [hidx_eq hah hx ha_eq, hidx_eq hbh hy hb_eq]
    · rw [hidx_eq hah hy ha_eq, hidx_eq hbh hx hb_eq, min_comm, max_comm]
    · exact (hab.1 (ha_eq.trans hb_eq.symm)).elim
  -- Helper: a non-hub block in `L` has cardinality 2.
  have hnonhub_pair {A : Finset (Fin n)} (hAL : A ∈ L) (hhA : h ∉ A) :
      ∃ x y : Fin n, x ≠ y ∧ A = {x, y} := by
    have h2 : A.card = 2 := by
      by_contra hne
      exact hhA (hhub A hAL hne)
    exact Finset.card_eq_two.mp h2
  -- Helper: a hub block in `L` has at least one non-hub vertex.
  have hhub_nonempty {A : Finset (Fin n)} (hAL : A ∈ L) : ∃ v ∈ A, v ≠ h := by
    have h2 := hsize A hAL
    have hne : (A.erase h).Nonempty := by
      rw [← card_pos]
      have := card_erase_le (s := A) (a := h)
      by_cases hh : h ∈ A
      · rw [card_erase_of_mem hh]; omega
      · rw [erase_eq_of_notMem hh]; omega
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩
  -- Assemble the `Fin n` coloring and prove properness.
  refine ⟨fun A => ⟨colorNat A, hcolorNat_lt A⟩, ?_⟩
  intro A hAL B hBL hAB ⟨w, hw⟩ hceq
  have hce : colorNat A = colorNat B := congrArg Fin.val hceq
  obtain ⟨hwA, hwB⟩ := mem_inter.mp hw
  by_cases hhA : h ∈ A <;> by_cases hhB : h ∈ B
  · -- Case 1: Both `A` and `B` contain the hub `h`.
    obtain ⟨u, huA, huh⟩ := hhub_nonempty hAL
    obtain ⟨v, hvB, hvh⟩ := hhub_nonempty hBL
    rw [hcolor_hub hAL hhA huA huh, hcolor_hub hBL hhB hvB hvh] at hce
    have hkey_eq : key (eV ⟨u, mem_erase.mpr ⟨huh, mem_univ u⟩⟩) =
        key (eV ⟨v, mem_erase.mpr ⟨hvh, mem_univ v⟩⟩) :=
      (sortedPartition_partStart_eq_iff key).mp hce
    simp only [key, Equiv.symm_apply_apply] at hkey_eq
    have hraw_eq := Encodable.encode_injective hkey_eq
    rw [hrawKey_eq hAL hhA huA huh, hrawKey_eq hBL hhB hvB hvh] at hraw_eq
    exact hAB hraw_eq
  · -- Case 2: `h ∈ A`, `h ∉ B`.
    have hwh : w ≠ h := fun he => hhB (he ▸ hwB)
    obtain ⟨x, y, hxy, hBeq⟩ := hnonhub_pair hBL hhB
    rw [hcolor_hub hAL hhA hwA hwh, hcolor_pair hhB hxy hBeq] at hce
    have hx : x ≠ h := fun he => hhB (by rw [hBeq, he]; simp)
    have hy : y ≠ h := fun he => hhB (by rw [hBeq, he]; simp)
    have hne_idx : (idx x hx).val ≠ (idx y hy).val := fun he =>
      hxy (hidx_inj hx hy (Fin.ext he))
    have hmin_lt : min (idx x hx).val (idx y hy).val < max (idx x hx).val (idx y hy).val := by
      omega
    have hmax_lt : max (idx x hx).val (idx y hy).val < m := max_lt (idx x hx).isLt (idx y hy).isLt
    have hw_mem : (idx w hwh).val = min (idx x hx).val (idx y hy).val ∨
        (idx w hwh).val = max (idx x hx).val (idx y hy).val := by
      rw [hBeq] at hwB
      simp only [mem_insert, mem_singleton] at hwB
      rcases hwB with rfl | rfl
      · rcases le_total (idx w hx).val (idx y hy).val with hle | hle
        · left; simp [min_eq_left hle]
        · right; simp [max_eq_left hle]
      · rcases le_total (idx x hx).val (idx w hy).val with hle | hle
        · right; simp [max_eq_right hle]
        · left; simp [min_eq_right hle]
    exact pairColor_ne_partStart P hmin_lt hmax_lt (idx w hwh).isLt hw_mem hce.symm
  · -- Case 3: `h ∉ A`, `h ∈ B` (symmetric to Case 2).
    have hwh : w ≠ h := fun he => hhA (he ▸ hwA)
    obtain ⟨x, y, hxy, hAeq⟩ := hnonhub_pair hAL hhA
    rw [hcolor_pair hhA hxy hAeq, hcolor_hub hBL hhB hwB hwh] at hce
    have hx : x ≠ h := fun he => hhA (by rw [hAeq, he]; simp)
    have hy : y ≠ h := fun he => hhA (by rw [hAeq, he]; simp)
    have hne_idx : (idx x hx).val ≠ (idx y hy).val := fun he =>
      hxy (hidx_inj hx hy (Fin.ext he))
    have hmin_lt : min (idx x hx).val (idx y hy).val < max (idx x hx).val (idx y hy).val := by
      omega
    have hmax_lt : max (idx x hx).val (idx y hy).val < m := max_lt (idx x hx).isLt (idx y hy).isLt
    have hw_mem : (idx w hwh).val = min (idx x hx).val (idx y hy).val ∨
        (idx w hwh).val = max (idx x hx).val (idx y hy).val := by
      rw [hAeq] at hwA
      simp only [mem_insert, mem_singleton] at hwA
      rcases hwA with rfl | rfl
      · rcases le_total (idx w hx).val (idx y hy).val with hle | hle
        · left; simp [min_eq_left hle]
        · right; simp [max_eq_left hle]
      · rcases le_total (idx x hx).val (idx w hy).val with hle | hle
        · right; simp [max_eq_right hle]
        · left; simp [min_eq_right hle]
    exact pairColor_ne_partStart P hmin_lt hmax_lt (idx w hwh).isLt hw_mem hce
  · -- Case 4: Neither `A` nor `B` contains `h`.
    have hwh : w ≠ h := fun he => hhA (he ▸ hwA)
    obtain ⟨x₁, y₁, hxy₁, hAeq⟩ := hnonhub_pair hAL hhA
    obtain ⟨x₂, y₂, hxy₂, hBeq⟩ := hnonhub_pair hBL hhB
    rw [hcolor_pair hhA hxy₁ hAeq, hcolor_pair hhB hxy₂ hBeq] at hce
    have hx₁ : x₁ ≠ h := fun he => hhA (by rw [hAeq, he]; simp)
    have hy₁ : y₁ ≠ h := fun he => hhA (by rw [hAeq, he]; simp)
    have hx₂ : x₂ ≠ h := fun he => hhB (by rw [hBeq, he]; simp)
    have hy₂ : y₂ ≠ h := fun he => hhB (by rw [hBeq, he]; simp)
    set i₁ := min (idx x₁ hx₁).val (idx y₁ hy₁).val
    set j₁ := max (idx x₁ hx₁).val (idx y₁ hy₁).val
    set i₂ := min (idx x₂ hx₂).val (idx y₂ hy₂).val
    set j₂ := max (idx x₂ hx₂).val (idx y₂ hy₂).val
    have hne₁ : (idx x₁ hx₁).val ≠ (idx y₁ hy₁).val := fun he =>
      hxy₁ (hidx_inj hx₁ hy₁ (Fin.ext he))
    have hne₂ : (idx x₂ hx₂).val ≠ (idx y₂ hy₂).val := fun he =>
      hxy₂ (hidx_inj hx₂ hy₂ (Fin.ext he))
    have hlt₁ : i₁ < j₁ := by omega
    have hlt₂ : i₂ < j₂ := by omega
    have hjm₁ : j₁ < m := max_lt (idx x₁ hx₁).isLt (idx y₁ hy₁).isLt
    have hjm₂ : j₂ < m := max_lt (idx x₂ hx₂).isLt (idx y₂ hy₂).isLt
    have hpne : (i₁, j₁) ≠ (i₂, j₂) := by
      intro hpeq
      have hi : i₁ = i₂ := congrArg Prod.fst hpeq
      have hj : j₁ = j₂ := congrArg Prod.snd hpeq
      have hset : ({(idx x₁ hx₁).val, (idx y₁ hy₁).val} : Finset ℕ) =
          {(idx x₂ hx₂).val, (idx y₂ hy₂).val} := by
        have hs1 : ({(idx x₁ hx₁).val, (idx y₁ hy₁).val} : Finset ℕ) = {i₁, j₁} := by
          rcases le_total (idx x₁ hx₁).val (idx y₁ hy₁).val with hle | hle
          · simp [i₁, j₁, min_eq_left hle, max_eq_right hle]
          · rw [Finset.pair_comm]; simp [i₁, j₁, min_eq_right hle, max_eq_left hle]
        have hs2 : ({(idx x₂ hx₂).val, (idx y₂ hy₂).val} : Finset ℕ) = {i₂, j₂} := by
          rcases le_total (idx x₂ hx₂).val (idx y₂ hy₂).val with hle | hle
          · simp [i₂, j₂, min_eq_left hle, max_eq_right hle]
          · rw [Finset.pair_comm]; simp [i₂, j₂, min_eq_right hle, max_eq_left hle]
        rw [hs1, hs2, hi, hj]
      have hx1_mem : (idx x₁ hx₁).val ∈ ({(idx x₂ hx₂).val, (idx y₂ hy₂).val} : Finset ℕ) :=
        hset ▸ mem_insert_self _ _
      have hy1_mem : (idx y₁ hy₁).val ∈ ({(idx x₂ hx₂).val, (idx y₂ hy₂).val} : Finset ℕ) :=
        hset ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hx1_mem hy1_mem
      rcases hx1_mem with h1 | h1 <;> rcases hy1_mem with h2 | h2
      · exact hne₁ (h1.trans h2.symm)
      · have ex := hidx_inj hx₁ hx₂ (Fin.ext h1)
        have ey := hidx_inj hy₁ hy₂ (Fin.ext h2)
        exact hAB (by rw [hAeq, hBeq, ex, ey])
      · have ex := hidx_inj hx₁ hy₂ (Fin.ext h1)
        have ey := hidx_inj hy₁ hx₂ (Fin.ext h2)
        exact hAB (by rw [hAeq, hBeq, ex, ey, Finset.pair_comm])
      · exact hne₁ (h1.trans h2.symm)
    have hw1 : (idx w hwh).val = i₁ ∨ (idx w hwh).val = j₁ := by
      rw [hAeq] at hwA
      simp only [mem_insert, mem_singleton] at hwA
      rcases hwA with rfl | rfl
      · rcases le_total (idx w hx₁).val (idx y₁ hy₁).val with hle | hle
        · left; simp [i₁, min_eq_left hle]
        · right; simp [j₁, max_eq_left hle]
      · rcases le_total (idx x₁ hx₁).val (idx w hy₁).val with hle | hle
        · right; simp [j₁, max_eq_right hle]
        · left; simp [i₁, min_eq_right hle]
    have hw2 : (idx w hwh).val = i₂ ∨ (idx w hwh).val = j₂ := by
      rw [hBeq] at hwB
      simp only [mem_insert, mem_singleton] at hwB
      rcases hwB with rfl | rfl
      · rcases le_total (idx w hx₂).val (idx y₂ hy₂).val with hle | hle
        · left; simp [i₂, min_eq_left hle]
        · right; simp [j₂, max_eq_left hle]
      · rcases le_total (idx x₂ hx₂).val (idx w hy₂).val with hle | hle
        · right; simp [j₂, max_eq_right hle]
        · left; simp [i₂, min_eq_right hle]
    have hshare : i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂ := by
      rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
      · exact Or.inl (h1.symm.trans h2)
      · exact Or.inr (Or.inl (h1.symm.trans h2))
      · exact Or.inr (Or.inr (Or.inl (h1.symm.trans h2)))
      · exact Or.inr (Or.inr (Or.inr (h1.symm.trans h2)))
    exact pairColor_proper P hlt₁ hjm₁ hlt₂ hjm₂ hpne hshare hce

end Erdos19CommonPoint

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro R
  refine ⟨2, le_rfl, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn L hsize hlin _ _ hcomm
  obtain ⟨h, hhub⟩ := hcomm
  exact Erdos19CommonPoint.color_common_hub hn L (fun A hA => (hsize A hA).1) hlin h hhub
