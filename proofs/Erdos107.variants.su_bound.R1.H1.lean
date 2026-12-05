import OMAReductions.R_Erdos107_variants_su_bound_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds


-- Reduction Erdos107.variants.su_bound.R1.H1.R1 of step Erdos107.variants.su_bound.R1.H1
-- Credit: @mucoucah

/-! Suk's planar theorem (even n) is reduced to
* H1: the Erdos-Szekeres cups-caps theorem in sampling form (every m-point set in general
  position contains an x-ordered (2k+1)-cup or (2k+1)-cap), and
* H2: Suk's region step: given an x-ordered cup/cap of k+1 anchors such that each of the
  k gaps contains more than 2^((1+e)n) points positioned like a cup/cap insertion, a convex
  n-subset exists.
The weak positive-fraction Erdos-Szekeres step (density of good (2k+1)-sets, double counting,
pigeonhole over anchor chains, completion regions) and the asymptotic bookkeeping are proved. -/

open Filter Finset

namespace OMA.R_Erdos107_variants_su_bound_R1_H1_R1

private theorem q60 {α : Type*} (S : Finset α) {k m : ℕ}
    (hkm : k ≤ m) (hmS : m ≤ S.card) (good : Finset α → Prop) [DecidablePred good]
    (hit : ∀ U ⊆ S, U.card = m → ∃ T ⊆ U, T.card = k ∧ good T) :
    S.card.choose k ≤ ((S.powersetCard k).filter good).card * m.choose k := by
  classical
  let G := (S.powersetCard k).filter good
  have hcount :
      (S.powersetCard m).card * 1 ≤ G.card * (S.card - k).choose (m - k) := by
    apply Finset.card_mul_le_card_mul (fun U T : Finset α => T ⊆ U)
    · intro U hU
      obtain ⟨hUS, hUm⟩ := mem_powersetCard.mp hU
      obtain ⟨T, hTU, hTk, hg⟩ := hit U hUS hUm
      exact card_pos.mpr ⟨T, by
        exact mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_powersetCard.mpr ⟨hTU.trans hUS, hTk⟩, hg⟩, hTU⟩⟩
    · intro T hT
      obtain ⟨hTS, hTk⟩ := mem_powersetCard.mp (mem_filter.mp hT).1
      change ((S.powersetCard m).filter (T ⊆ ·)).card ≤ _
      rw [card_filter_powersetCard_subset T S m hTS (hTk ▸ hkm), hTk]
  rw [card_powersetCard, mul_one] at hcount
  have hp : 0 < (S.card - k).choose (m - k) := Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    S.card.choose k * (S.card - k).choose (m - k) =
        S.card.choose m * m.choose k := (Nat.choose_mul hkm).symm
    _ ≤ (G.card * (S.card - k).choose (m - k)) * m.choose k :=
      Nat.mul_le_mul_right _ hcount
    _ = (G.card * m.choose k) * (S.card - k).choose (m - k) := by ac_rfl

/-- Longest chains below a point stratify a finite strict partial order into
antichains. -/

private theorem q8 {α β γ : Type*}
    {k L : ℕ} (S : Finset α) (G : Finset β) (A : Finset γ)
    (anchor : β → γ) (completion : β → Fin k → α) (R : γ → Fin k → Finset α)
    (hA : ∀ g ∈ G, anchor g ∈ A)
    (hR : ∀ a ∈ A, ∀ i, R a i ⊆ S)
    (hmem : ∀ g ∈ G, ∀ i, completion g i ∈ R (anchor g) i)
    (hinj : ∀ g ∈ G, ∀ g' ∈ G, anchor g = anchor g' →
      completion g = completion g' → g = g')
    (hsize : A.card * (L * S.card ^ (k - 1)) < G.card) :
    ∃ a ∈ A, ∀ i, L < (R a i).card := by
  classical
  obtain ⟨a, haA, ha⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hA hsize
  refine ⟨a, haA, fun i => lt_of_not_ge fun hi => ?_⟩
  let F := G.filter fun g => anchor g = a
  have hm : F.card ≤ (Fintype.piFinset (R a)).card := by
    apply Finset.card_le_card_of_injOn completion
    · intro g hg
      obtain ⟨hgG, hga⟩ := mem_filter.mp hg
      exact Fintype.mem_piFinset.mpr fun j => hga ▸ hmem g hgG j
    · intro g hg g' hg' he
      obtain ⟨hgG, hga⟩ := mem_filter.mp hg
      obtain ⟨hg'G, hg'a⟩ := mem_filter.mp hg'
      exact hinj g hgG g' hg'G (hga.trans hg'a.symm) he
  have hp : (Fintype.piFinset (R a)).card ≤ L * S.card ^ (k - 1) := by
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (mem_univ i)]
    refine Nat.mul_le_mul hi ?_
    calc
      ∏ j ∈ univ.erase i, (R a j).card ≤ ∏ _j ∈ univ.erase i, S.card :=
        Finset.prod_le_prod' fun j _ => card_le_card (hR a haA j)
      _ = S.card ^ (k - 1) := by simp [Finset.prod_const, Finset.card_erase_of_mem]
  exact (not_lt_of_ge (hm.trans hp)) ha

private theorem q39 {N d : ℕ} (h : 2 * (d - 1) ≤ N) :
    N ^ d ≤ (2 ^ d * d.factorial) * N.choose d := by
  have h₁ : N ≤ 2 * (N + 1 - d) := by omega
  calc
    N ^ d ≤ (2 * (N + 1 - d)) ^ d := Nat.pow_le_pow_left h₁ _
    _ = 2 ^ d * (N + 1 - d) ^ d := Nat.mul_pow _ _ _
    _ ≤ 2 ^ d * N.descFactorial d := Nat.mul_le_mul_left _ (N.pow_sub_le_descFactorial d)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_assoc]

private theorem q3 {k : ℕ} {up : Bool}
    (tn : Bool → ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → Prop)
    {e : Fin (2 * k + 1) → ℝ × ℝ}
    (he : StrictMono (fun i => (e i).1) ∧
      ∀ i j l, i < j → j < l → tn up (e i) (e j) (e l)) (i : Fin k) :
    (e ⟨2 * i.val, by omega⟩).1 < (e ⟨2 * i.val + 1, by omega⟩).1 ∧
      (e ⟨2 * i.val + 1, by omega⟩).1 < (e ⟨2 * (i.val + 1), by omega⟩).1 ∧
      ∀ j l : Fin (k + 1), j < l →
        if l.val ≤ i.val then tn up (e ⟨2 * j.val, by omega⟩) (e ⟨2 * l.val, by omega⟩)
          (e ⟨2 * i.val + 1, by omega⟩)
        else if i.val < j.val then tn up (e ⟨2 * i.val + 1, by omega⟩)
          (e ⟨2 * j.val, by omega⟩) (e ⟨2 * l.val, by omega⟩)
        else tn up (e ⟨2 * j.val, by omega⟩) (e ⟨2 * i.val + 1, by omega⟩)
          (e ⟨2 * l.val, by omega⟩) := by
  refine ⟨he.1 (show (⟨2 * i.val, by omega⟩ : Fin (2 * k + 1)) < ⟨2 * i.val + 1, by omega⟩ from
      Fin.mk_lt_mk.mpr (by omega)),
    he.1 (show (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k + 1)) < ⟨2 * (i.val + 1), by omega⟩ from
      Fin.mk_lt_mk.mpr (by omega)), ?_⟩
  intro j l hjl
  have hjl' : (⟨2 * j.val, by omega⟩ : Fin (2 * k + 1)) < ⟨2 * l.val, by omega⟩ :=
    Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hjl; omega)
  by_cases hl : l.val ≤ i.val
  · simp only [if_pos hl]
    exact he.2 _ _ _ hjl' (Fin.mk_lt_mk.mpr (by omega))
  · by_cases hj : i.val < j.val
    · simp only [if_neg hl, if_pos hj]
      exact he.2 _ _ _ (Fin.mk_lt_mk.mpr (by omega)) hjl'
    · simp only [if_neg hl, if_neg hj]
      exact he.2 _ _ _ (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))

private theorem q14 {α : Type*} {k : ℕ} {e f : Fin (2 * k + 1) → α}
    (he : ∀ i : Fin (k + 1), e ⟨2 * i.val, by omega⟩ = f ⟨2 * i.val, by omega⟩)
    (ho : ∀ i : Fin k, e ⟨2 * i.val + 1, by omega⟩ = f ⟨2 * i.val + 1, by omega⟩) :
    e = f := by
  funext i
  by_cases h : i.val % 2 = 0
  · have hj : (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * k + 1)) = i := by
      apply Fin.ext
      change 2 * (i.val / 2) = i.val
      omega
    have := he ⟨i.val / 2, by omega⟩
    simpa only [hj] using this
  · have hj : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * k + 1)) = i := by
      apply Fin.ext
      change 2 * (i.val / 2) + 1 = i.val
      omega
    have := ho ⟨i.val / 2, by omega⟩
    simpa only [hj] using this

private theorem q0 {d : ℕ} {e : Fin d → ℝ × ℝ}
    {T : Finset (ℝ × ℝ)} (hTd : T.card = d) (hsub : ∀ i, e i ∈ T)
    (he : StrictMono (fun i => (e i).1)) : Finset.univ.image e = T := by
  classical
  have hi : Function.Injective e := fun i j hij => he.injective (congrArg Prod.fst hij)
  have hs : Finset.univ.image e ⊆ T := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact hsub i
  apply Finset.eq_of_subset_of_card_le hs
  rw [Finset.card_image_of_injective _ hi, card_univ, Fintype.card_fin, hTd]

open scoped Classical in
/-- Weak positive-fraction Erdos-Szekeres: an ordered chain of k+1 anchors with more than L
insertions in every gap. -/
private theorem q4 (tn : Bool → ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → Prop)
    {k L m : ℕ} (S : Finset (ℝ × ℝ)) (hk : 0 < k)
    (hm : 2 * k + 1 ≤ m) (hmS : m ≤ S.card) (h4k : 4 * k ≤ S.card)
    (hit : ∀ U ⊆ S, U.card = m → ∃ (up : Bool) (e : Fin (2 * k + 1) → ℝ × ℝ),
      (∀ i, e i ∈ U) ∧ StrictMono (fun i => (e i).1) ∧
        ∀ i j l, i < j → j < l → tn up (e i) (e j) (e l))
    (hlarge : 2 * (2 ^ (2 * k + 1) * (2 * k + 1).factorial * m.choose (2 * k + 1)) * L
      < S.card) :
    ∃ (up : Bool) (a : Fin (k + 1) → ℝ × ℝ), (∀ i, a i ∈ S) ∧
      StrictMono (fun i => (a i).1) ∧ (∀ i j l, i < j → j < l → tn up (a i) (a j) (a l)) ∧
      ∀ i : Fin k, L < (S.filter (fun p => (a ⟨i, by omega⟩).1 < p.1 ∧
        p.1 < (a ⟨i.val + 1, by omega⟩).1 ∧
        ∀ j l : Fin (k + 1), j < l →
          if l.val ≤ i.val then tn up (a j) (a l) p
          else if i.val < j.val then tn up p (a j) (a l)
          else tn up (a j) p (a l))).card := by
  classical
  let d := 2 * k + 1
  let good : Finset (ℝ × ℝ) → Prop := fun T => ∃ (up : Bool) (e : Fin d → ℝ × ℝ),
    (∀ i, e i ∈ T) ∧ StrictMono (fun i => (e i).1) ∧
      ∀ i j l, i < j → j < l → tn up (e i) (e j) (e l)
  have hit' : ∀ U ⊆ S, U.card = m → ∃ T ⊆ U, T.card = d ∧ good T := by
    intro U hUS hUm
    obtain ⟨up, e, hem, he1, he2⟩ := hit U hUS hUm
    have hi : Function.Injective e := fun i j hij => he1.injective (congrArg Prod.fst hij)
    refine ⟨Finset.univ.image e, ?_, by simp [d, Finset.card_image_of_injective _ hi],
      up, e, fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, he1, he2⟩
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hem i
  let G := (S.powersetCard d).filter good
  have hgood (T : ↑G) : good T.val := (mem_filter.mp T.property).2
  let up (T : ↑G) := (hgood T).choose
  let e (T : ↑G) := (hgood T).choose_spec.choose
  have he (T : ↑G) : (∀ i, e T i ∈ T.val) ∧ StrictMono (fun i => (e T i).1) ∧
      ∀ i j l, i < j → j < l → tn (up T) (e T i) (e T j) (e T l) :=
    (hgood T).choose_spec.choose_spec
  have hT (T : ↑G) := mem_powersetCard.mp (mem_filter.mp T.property).1
  let anchor (T : ↑G) : Bool × (Fin (k + 1) → ℝ × ℝ) :=
    (up T, fun i : Fin (k + 1) => e T ⟨2 * i.val, by omega⟩)
  let completion (T : ↑G) : Fin k → ℝ × ℝ := fun i => e T ⟨2 * i.val + 1, by omega⟩
  let A := G.attach.image anchor
  let A₀ := (Finset.univ : Finset Bool) ×ˢ Fintype.piFinset (fun _ : Fin (k + 1) => S)
  let R (a : Bool × (Fin (k + 1) → ℝ × ℝ)) (i : Fin k) :=
    S.filter (fun p => (a.2 ⟨i, by omega⟩).1 < p.1 ∧
        p.1 < (a.2 ⟨i.val + 1, by omega⟩).1 ∧
        ∀ j l : Fin (k + 1), j < l →
          if l.val ≤ i.val then tn a.1 (a.2 j) (a.2 l) p
          else if i.val < j.val then tn a.1 p (a.2 j) (a.2 l)
          else tn a.1 (a.2 j) p (a.2 l))
  have hAA₀ : A ⊆ A₀ := by
    intro a ha
    obtain ⟨T, _, rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr
      (fun i => (hT T).1 ((he T).1 _))⟩
  have hAc : A.card ≤ 2 * S.card ^ (k + 1) := by
    simpa [A₀, Fintype.card_piFinset_const] using card_le_card hAA₀
  have hbound : S.card ^ d ≤ G.card * (2 ^ d * d.factorial * m.choose d) := by
    calc
      S.card ^ d ≤ (2 ^ d * d.factorial) * S.card.choose d :=
        q39 (by dsimp [d]; omega)
      _ ≤ (2 ^ d * d.factorial) * (G.card * m.choose d) :=
        Nat.mul_le_mul_left _ (q60 S hm hmS good hit')
      _ = _ := by ac_rfl
  have hexp : k + 1 + (k - 1) = 2 * k := by omega
  have hcount : A.card * (L * S.card ^ (k - 1)) < G.attach.card := by
    rw [card_attach]
    by_contra! hc
    have hab := (Nat.mul_le_mul_right (L * S.card ^ (k - 1)) hAc)
    have hb := hbound.trans (Nat.mul_le_mul_right _ (hc.trans hab))
    exact (lt_irrefl (S.card ^ d)) (calc
      S.card ^ d ≤
          (2 * S.card ^ (k + 1) * (L * S.card ^ (k - 1))) *
            (2 ^ d * d.factorial * m.choose d) := hb
      _ = (2 * (2 ^ d * d.factorial * m.choose d) * L) * S.card ^ (2 * k) := by
        rw [← hexp, pow_add S.card (k + 1) (k - 1)]
        ac_rfl
      _ < S.card * S.card ^ (2 * k) :=
        Nat.mul_lt_mul_of_pos_right hlarge (Nat.pow_pos (by omega))
      _ = S.card ^ d := by dsimp [d]; rw [pow_succ'])
  obtain ⟨a, ha, hLa⟩ := q8 S G.attach A anchor completion R
    (fun T hT' => mem_image.mpr ⟨T, hT', rfl⟩)
    (fun _ _ _ => filter_subset _ _)
    (fun T _ i => mem_filter.mpr ⟨(hT T).1 ((he T).1 _),
      q3 tn ⟨(he T).2.1, (he T).2.2⟩ i⟩)
    (fun T _ U _ ha' hc' => by
      have hfun : e T = e U := q14
        (fun i => congrFun (congrArg Prod.snd ha') i) (fun i => congrFun hc' i)
      apply Subtype.ext
      rw [← q0 (hT T).2 (he T).1 (he T).2.1,
        ← q0 (hT U).2 (he U).1 (he U).2.1, hfun])
    hcount
  obtain ⟨T, -, rfl⟩ := mem_image.mp ha
  refine ⟨up T, fun i : Fin (k + 1) => e T ⟨2 * i.val, by omega⟩,
    fun i => (hT T).1 ((he T).1 _), ?_, ?_, hLa⟩
  · intro i j hij
    exact (he T).2.1 (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hij; omega))
  · intro i j l hij hjl
    exact (he T).2.2 _ _ _ (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hij; omega))
      (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hjl; omega))

private theorem q40 {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ (2 : ℝ) ^ (δ * n) := by
  have h1 : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have ht := tendsto_pow_atTop_atTop_of_one_lt h1
  filter_upwards [tendsto_atTop.mp ht C] with n hn
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact hn

private theorem q51 {ε : ℝ} {n : ℕ} (R L c : ℕ) (hε : 0 ≤ ε)
    (hL : (L : ℝ) ≤ (2 : ℝ) ^ ((1 + ε / 2) * n))
    (hC : ((R : ℝ) + 1 + c) ≤ (2 : ℝ) ^ (ε / 2 * n)) :
    ((R * L + 1 + c : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 + ε) * n) := by
  have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 + ε / 2) * n) := by
    apply Real.one_le_rpow (by norm_num)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    positivity
  have hsplit : (2 : ℝ) ^ ((1 + ε) * n) =
      (2 : ℝ) ^ (ε / 2 * n) * (2 : ℝ) ^ ((1 + ε / 2) * n) := by
    rw [← Real.rpow_add (by norm_num)]
    ring_nf
  rw [hsplit]
  push_cast
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  calc (R : ℝ) * L + 1 + c ≤ R * (2 : ℝ) ^ ((1 + ε / 2) * n) + 1 + c := by
        gcongr
    _ ≤ ((R : ℝ) + 1 + c) * (2 : ℝ) ^ ((1 + ε / 2) * n) := by nlinarith
    _ ≤ _ := by gcongr

/-- Erdos-Szekeres cups-caps in sampling form: for every k there is a sample size m such
that every m-point set with distinct abscissas and no flat x-sorted triple contains an
x-ordered (2k+1)-point cup or cap. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ m : ℕ, 2 * k + 1 ≤ m ∧
    ∀ U : Finset (ℝ × ℝ), U.card = m → Set.InjOn Prod.fst (U : Set (ℝ × ℝ)) →
      (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a.1 < b.1 → b.1 < c.1 →
        (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0) →
      ∃ (up : Bool) (e : Fin (2 * k + 1) → ℝ × ℝ), (∀ i, e i ∈ U) ∧
        StrictMono (fun i => (e i).1) ∧ ∀ i j l, i < j → j < l →
          0 < (if up then (1 : ℝ) else -1) * (((e j).1 - (e i).1) * ((e l).2 - (e j).2) -
            ((e j).2 - (e i).2) * ((e l).1 - (e j).1))

/-- Suk's region step: an x-ordered cup or cap of k+1 anchors whose k gaps each contain more
than 2^((1+e)n) points that complete the anchors to a cup or cap forces a convex n-subset. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, Even n →
    ∀ S : Finset (ℝ × ℝ), Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a.1 < b.1 → b.1 < c.1 →
        (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0) →
      ∀ (up : Bool) (a : Fin (k + 1) → ℝ × ℝ), (∀ i, a i ∈ S) →
        StrictMono (fun i => (a i).1) →
        (∀ i j l, i < j → j < l → 0 < (if up then (1 : ℝ) else -1) *
          (((a j).1 - (a i).1) * ((a l).2 - (a j).2) - ((a j).2 - (a i).2) * ((a l).1 - (a j).1))) →
        (∀ i : Fin k, ∃ T ⊆ S, (2 : ℝ) ^ ((1 + ε) * n) < T.card ∧ ∀ p ∈ T,
          (a ⟨i, by omega⟩).1 < p.1 ∧ p.1 < (a ⟨i.val + 1, by omega⟩).1 ∧
          ∀ j l : Fin (k + 1), j < l →
            let t := fun x y z : ℝ × ℝ => 0 < (if up then (1 : ℝ) else -1) *
              ((y.1 - x.1) * (z.2 - y.2) - (y.2 - x.2) * (z.1 - y.1))
            if l.val ≤ i.val then t (a j) (a l) p
            else if i.val < j.val then t p (a j) (a l) else t (a j) p (a l)) →
        ∃ Y ⊆ S, Y.card = n ∧
          ∀ p ∈ Y, ∃ u v : ℝ, ∀ q ∈ Y, q ≠ p → u * p.1 + v * p.2 < u * q.1 + v * q.2

theorem main : H1 → H2 → OMA.R_Erdos107_variants_su_bound_R1.H1 := by
  classical
  intro h1 h2 ε hε hε1
  obtain ⟨k, hk, hev⟩ := h2 (ε / 2) (by positivity) (by linarith)
  obtain ⟨m, hm, hU⟩ := h1 k hk
  let R := 2 * (2 ^ (2 * k + 1) * (2 * k + 1).factorial * m.choose (2 * k + 1))
  filter_upwards [hev, q40 (half_pos hε) ((R : ℝ) + 1 + (m + 4 * k : ℕ))]
    with n hn hg heven
  let L := ⌊(2 : ℝ) ^ ((1 + ε / 2) * n)⌋₊
  refine ⟨R * L + 1 + (m + 4 * k), q51 R L (m + 4 * k) hε.le
    (Nat.floor_le (by positivity)) hg, ?_⟩
  intro X hX hinj hgen
  obtain ⟨up, a, haS, hmono, hturn, hgap⟩ := q4
    (fun up x y z => 0 < (if up then (1 : ℝ) else -1) *
      ((y.1 - x.1) * (z.2 - y.2) - (y.2 - x.2) * (z.1 - y.1)))
    (L := L) X hk hm (by rw [hX]; omega) (by rw [hX]; omega)
    (fun U hUX hUm => hU U hUm (hinj.mono hUX)
      (fun p hp q hq r hr => hgen p (hUX hp) q (hUX hq) r (hUX hr)))
    (show R * L < X.card by rw [hX]; omega)
  refine hn heven X hinj hgen up a haS hmono hturn (fun i => ⟨_, filter_subset _ _, ?_,
    fun p hp => (mem_filter.mp hp).2⟩)
  have h := hgap i
  calc (2 : ℝ) ^ ((1 + ε / 2) * n) < L + 1 := Nat.lt_floor_add_one _
    _ ≤ _ := by exact_mod_cast h

end OMA.R_Erdos107_variants_su_bound_R1_H1_R1

/- Child proof H1 inlined below -/


/- # The Erdős–Szekeres cups-caps theorem (existence form)

Cups and caps are finite sets in which every x-sorted triple q106 left (respectively right).
The classical induction `f(a, b) ≤ f(a - 1, b) + f(a, b - 1)` uses the set `E` of right
endpoints of `(a - 1)`-cups. Extending a cup by a point, or a cap by a point, rests on two
four-point determinant identities. -/

namespace OMA.Erdos107SuH1

open Finset

def q117 (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)

def q115 (U : Finset (ℝ × ℝ)) : Prop :=
  Set.InjOn Prod.fst (U : Set (ℝ × ℝ)) ∧
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a.1 < b.1 → b.1 < c.1 → q117 a b c ≠ 0

def q113 (C : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a.1 < b.1 → b.1 < c.1 → 0 < q117 a b c

def q114 (C : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a.1 < b.1 → b.1 < c.1 → q117 a b c < 0

lemma q103 (a b c d : ℝ × ℝ) :
    (c.1 - b.1) * q117 a b d = (d.1 - b.1) * q117 a b c + (b.1 - a.1) * q117 b c d := by
  unfold q117; ring

lemma q104 (a b c d : ℝ × ℝ) :
    (c.1 - b.1) * q117 a c d = (c.1 - a.1) * q117 b c d + (d.1 - c.1) * q117 a b c := by
  unfold q117; ring

lemma q93 {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (p1 : 0 < q117 a b c) (p2 : 0 < q117 b c d) : 0 < q117 a b d := by
  have h := q103 a b c d
  have : 0 < (c.1 - b.1) * q117 a b d := by
    rw [h]; exact add_pos (mul_pos (by linarith) p1) (mul_pos (by linarith) p2)
  exact pos_of_mul_pos_right this (by linarith)

lemma q94 {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (p1 : 0 < q117 a b c) (p2 : 0 < q117 b c d) : 0 < q117 a c d := by
  have h := q104 a b c d
  have : 0 < (c.1 - b.1) * q117 a c d := by
    rw [h]; exact add_pos (mul_pos (by linarith) p2) (mul_pos (by linarith) p1)
  exact pos_of_mul_pos_right this (by linarith)

lemma q95 {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (p1 : q117 a b c < 0) (p2 : q117 b c d < 0) : q117 a b d < 0 := by
  have h := q103 a b c d
  have e1 : (d.1 - b.1) * q117 a b c < 0 := mul_neg_of_pos_of_neg (by linarith) p1
  have e2 : (b.1 - a.1) * q117 b c d < 0 := mul_neg_of_pos_of_neg (by linarith) p2
  by_contra hn
  have : 0 ≤ (c.1 - b.1) * q117 a b d := mul_nonneg (by linarith) (not_lt.mp hn)
  linarith

lemma q96 {a b c d : ℝ × ℝ} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1)
    (p1 : q117 a b c < 0) (p2 : q117 b c d < 0) : q117 a c d < 0 := by
  have h := q104 a b c d
  have e1 : (c.1 - a.1) * q117 b c d < 0 := mul_neg_of_pos_of_neg (by linarith) p2
  have e2 : (d.1 - c.1) * q117 a b c < 0 := mul_neg_of_pos_of_neg (by linarith) p1
  by_contra hn
  have : 0 ≤ (c.1 - b.1) * q117 a c d := mul_nonneg (by linarith) (not_lt.mp hn)
  linarith

lemma q97 {U V : Finset (ℝ × ℝ)} (hU : q115 U) (h : V ⊆ U) : q115 V :=
  ⟨hU.1.mono (by exact_mod_cast h), fun a ha b hb c hc => hU.2 a (h ha) b (h hb) c (h hc)⟩

lemma q91 {C : Finset (ℝ × ℝ)} {a b c : ℝ × ℝ} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (h1 : a.1 < b.1) (h2 : b.1 < c.1) : 3 ≤ C.card := by
  have hab : a ≠ b := fun e => by rw [e] at h1; exact lt_irrefl _ h1
  have hbc : b ≠ c := fun e => by rw [e] at h2; exact lt_irrefl _ h2
  have hac : a ≠ c := fun e => by rw [e] at h1; exact lt_irrefl _ (h1.trans h2)
  have hsub : ({a, b, c} : Finset (ℝ × ℝ)) ⊆ C := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]),
    card_singleton] at this
  exact this

lemma q82 {C : Finset (ℝ × ℝ)} (h : C.card ≤ 2) : q113 C := by
  intro a ha b hb c hc h1 h2
  have := q91 ha hb hc h1 h2
  omega

lemma q83 {C : Finset (ℝ × ℝ)} (h : C.card ≤ 2) : q114 C := by
  intro a ha b hb c hc h1 h2
  have := q91 ha hb hc h1 h2
  omega

lemma q64 {U : Finset (ℝ × ℝ)} (hU : q115 U) {x y : ℝ × ℝ} (hx : x ∈ U) (hy : y ∈ U)
    (hne : x ≠ y) (hle : x.1 ≤ y.1) : x.1 < y.1 := by
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exact absurd (hU.1 (by exact_mod_cast hx) (by exact_mod_cast hy) h) hne

/-- Erdős–Szekeres: every large set in general position has an `a`-cup or a `b`-cap. -/
theorem q116 : ∀ n a b : ℕ, a + b = n → ∃ N : ℕ, ∀ U : Finset (ℝ × ℝ), q115 U → N ≤ U.card →
    (∃ C ⊆ U, C.card = a ∧ q113 C) ∨ (∃ C ⊆ U, C.card = b ∧ q114 C) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hab
  classical
  by_cases ha : a ≤ 2
  · refine ⟨a, fun U _ hN => Or.inl ?_⟩
    obtain ⟨C, hC, hc⟩ := Finset.exists_subset_card_eq hN
    exact ⟨C, hC, hc, q82 (by omega)⟩
  by_cases hb : b ≤ 2
  · refine ⟨b, fun U _ hN => Or.inr ?_⟩
    obtain ⟨C, hC, hc⟩ := Finset.exists_subset_card_eq hN
    exact ⟨C, hC, hc, q83 (by omega)⟩
  obtain ⟨N1, hN1⟩ := ih (a - 1 + b) (by omega) (a - 1) b rfl
  obtain ⟨N2, hN2⟩ := ih (a + (b - 1)) (by omega) a (b - 1) rfl
  refine ⟨N1 + N2, fun U hU hN => ?_⟩
  set E := U.filter (fun p => ∃ C ⊆ U, C.card = a - 1 ∧ q113 C ∧ p ∈ C ∧ ∀ q ∈ C, q.1 ≤ p.1)
    with hE
  have hEU : E ⊆ U := filter_subset _ _
  have hcard : (U \ E).card + E.card = U.card := by
    rw [card_sdiff_of_subset hEU]
    have := card_le_card hEU
    omega
  by_cases h1 : N1 ≤ (U \ E).card
  · rcases hN1 (U \ E) (q97 hU sdiff_subset) h1 with ⟨C, hCs, hCc, hCup⟩ | ⟨C, hCs, hCc, hCap⟩
    · exfalso
      have hne : C.Nonempty := by rw [← card_pos]; omega
      obtain ⟨p, hpC, hpmax⟩ := C.exists_max_image Prod.fst hne
      have hpUE := hCs hpC
      rw [Finset.mem_sdiff] at hpUE
      apply hpUE.2
      rw [hE, mem_filter]
      exact ⟨hpUE.1, C, hCs.trans sdiff_subset, hCc, hCup, hpC, hpmax⟩
    · exact Or.inr ⟨C, hCs.trans sdiff_subset, hCc, hCap⟩
  have h2 : N2 ≤ E.card := by omega
  rcases hN2 E (q97 hU hEU) h2 with ⟨C, hCs, hCc, hCup⟩ | ⟨C, hCs, hCc, hCap⟩
  · exact Or.inl ⟨C, hCs.trans hEU, hCc, hCup⟩
  -- a (b-1)-cap inside E
  have hne : C.Nonempty := by rw [← card_pos]; omega
  obtain ⟨p, hpC, hpmin⟩ := C.exists_min_image Prod.fst hne
  have hpE := hCs hpC
  rw [hE, mem_filter] at hpE
  obtain ⟨hpU, D', hD'U, hD'c, hD'cup, hpD', hpmax⟩ := hpE
  have hne1 : (D'.erase p).Nonempty := by
    rw [← card_pos, card_erase_of_mem hpD']; omega
  obtain ⟨q, hqD'', hqmax⟩ := (D'.erase p).exists_max_image Prod.fst hne1
  have hne2 : (C.erase p).Nonempty := by
    rw [← card_pos, card_erase_of_mem hpC]; omega
  obtain ⟨r, hrC', hrmin⟩ := (C.erase p).exists_min_image Prod.fst hne2
  have hqD' : q ∈ D' := mem_of_mem_erase hqD''
  have hqp : q ≠ p := ne_of_mem_erase hqD''
  have hrC : r ∈ C := mem_of_mem_erase hrC'
  have hrp : r ≠ p := ne_of_mem_erase hrC'
  have hCU : C ⊆ U := hCs.trans hEU
  have hqU := hD'U hqD'
  have hrU := hCU hrC
  have hqlt : q.1 < p.1 := q64 hU hqU hpU hqp (hpmax q hqD')
  have hplt : p.1 < r.1 := q64 hU hpU hrU (Ne.symm hrp) (hpmin r hrC)
  -- every other point of D' lies left of q, every other point of C right of r
  have hD'q : ∀ x ∈ D', x ≠ p → x ≠ q → x.1 < q.1 := fun x hx hxp hxq =>
    q64 hU (hD'U hx) hqU hxq (hqmax x (mem_erase.mpr ⟨hxp, hx⟩))
  have hD'p : ∀ x ∈ D', x ≠ p → x.1 < p.1 := fun x hx hxp =>
    q64 hU (hD'U hx) hpU hxp (hpmax x hx)
  have hCr : ∀ x ∈ C, x ≠ p → x ≠ r → r.1 < x.1 := fun x hx hxp hxr =>
    q64 hU hrU (hCU hx) (Ne.symm hxr) (hrmin x (mem_erase.mpr ⟨hxp, hx⟩))
  have hCp : ∀ x ∈ C, x ≠ p → p.1 < x.1 := fun x hx hxp =>
    q64 hU hpU (hCU hx) (Ne.symm hxp) (hpmin x hx)
  have hDne := hU.2 q hqU p hpU r hrU hqlt hplt
  rcases lt_or_gt_of_ne hDne with hneg | hpos
  · -- extend the cap by q on the left
    have claimB : ∀ z ∈ C, p.1 < z.1 → q117 q p z < 0 := by
      intro z hz hpz
      by_cases hzr : z = r
      · rw [hzr]; exact hneg
      have hzp : z ≠ p := fun e => by rw [e] at hpz; exact lt_irrefl _ hpz
      have hrz := hCr z hz hzp hzr
      exact q95 hqlt hplt hrz hneg (hCap p hpC r hrC z hz hplt hrz)
    have key : ∀ y ∈ C, ∀ z ∈ C, y.1 < z.1 → q117 q y z < 0 := by
      intro y hy z hz hyz
      by_cases hyp : y = p
      · rw [hyp] at hyz ⊢; exact claimB z hz hyz
      have hpy := hCp y hy hyp
      exact q96 hqlt hpy hyz (claimB y hy hpy) (hCap p hpC y hy z hz hpy hyz)
    have hqC : q ∉ C := fun h => by
      have := hpmin q h; linarith
    refine Or.inr ⟨insert q C, insert_subset hqU hCU, ?_, ?_⟩
    · rw [card_insert_of_notMem hqC]; omega
    · intro x hx y hy z hz hxy hyz
      have hlt : ∀ w ∈ C, q.1 < w.1 := fun w hw => by have := hpmin w hw; linarith
      rw [mem_insert] at hx hy hz
      rcases hy with rfl | hy
      · rcases hx with rfl | hx
        · exact absurd hxy (lt_irrefl _)
        · have := hlt x hx; linarith
      rcases hz with rfl | hz
      · have := hlt y hy; linarith
      rcases hx with rfl | hx
      · exact key y hy z hz hyz
      · exact hCap x hx y hy z hz hxy hyz
  · -- extend the cup by r on the right
    have claimA : ∀ x ∈ D', x.1 < p.1 → 0 < q117 x p r := by
      intro x hx hxp
      by_cases hxq : x = q
      · rw [hxq]; exact hpos
      have hxp' : x ≠ p := fun e => by rw [e] at hxp; exact lt_irrefl _ hxp
      have hxq' := hD'q x hx hxp' hxq
      exact q94 hxq' hqlt hplt (hD'cup x hx q hqD' p hpD' hxq' hqlt) hpos
    have key : ∀ x ∈ D', ∀ y ∈ D', x.1 < y.1 → 0 < q117 x y r := by
      intro x hx y hy hxy
      by_cases hyp : y = p
      · rw [hyp] at hxy ⊢; exact claimA x hx hxy
      have hyp' := hD'p y hy hyp
      exact q93 hxy hyp' hplt (hD'cup x hx y hy p hpD' hxy hyp') (claimA y hy hyp')
    have hrD : r ∉ D' := fun h => by
      have := hpmax r h; linarith
    refine Or.inl ⟨insert r D', insert_subset hrU hD'U, ?_, ?_⟩
    · rw [card_insert_of_notMem hrD]; omega
    · intro x hx y hy z hz hxy hyz
      have hlt : ∀ w ∈ D', w.1 < r.1 := fun w hw => by have := hpmax w hw; linarith
      rw [mem_insert] at hx hy hz
      rcases hy with rfl | hy
      · rcases hz with rfl | hz
        · exact absurd hyz (lt_irrefl _)
        · have := hlt z hz; linarith
      rcases hx with rfl | hx
      · have := hlt y hy; linarith
      rcases hz with rfl | hz
      · exact key x hx y hy hxy
      · exact hD'cup x hx y hy z hz hxy hyz

lemma q109 (C : Finset (ℝ × ℝ)) (n : ℕ) (hinj : Set.InjOn Prod.fst (C : Set (ℝ × ℝ)))
    (hc : C.card = n) : ∃ e : Fin n → ℝ × ℝ, (∀ i, e i ∈ C) ∧ StrictMono (fun i => (e i).1) := by
  classical
  have hX : (C.image Prod.fst).card = n := by rw [card_image_of_injOn hinj, hc]
  let f := (C.image Prod.fst).orderEmbOfFin hX
  have hmem : ∀ i, ∃ p ∈ C, p.1 = f i := fun i => by
    have := (C.image Prod.fst).orderEmbOfFin_mem hX i
    obtain ⟨p, hp, hp1⟩ := mem_image.mp this
    exact ⟨p, hp, hp1⟩
  choose e he1 he2 using hmem
  refine ⟨e, he1, fun i j hij => ?_⟩
  simp only [he2]
  exact f.strictMono hij

end OMA.Erdos107SuH1

open OMA.Erdos107SuH1 in
theorem q98 : OMA.R_Erdos107_variants_su_bound_R1_H1_R1.H1 := by
  intro k _
  obtain ⟨N, hN⟩ := q116 _ (2 * k + 1) (2 * k + 1) rfl
  refine ⟨max N (2 * k + 1), le_max_right _ _, ?_⟩
  intro U hU hinj hgp
  have hGP : q115 U := ⟨hinj, fun a ha b hb c hc h1 h2 => hgp a ha b hb c hc h1 h2⟩
  rcases hN U hGP (by rw [hU]; exact le_max_left _ _) with ⟨C, hCs, hCc, hCup⟩ | ⟨C, hCs, hCc, hCap⟩
  · obtain ⟨e, he, hmono⟩ := q109 C _ (hinj.mono (by exact_mod_cast hCs)) hCc
    refine ⟨true, e, fun i => hCs (he i), hmono, fun i j l hij hjl => ?_⟩
    simp only [if_true, one_mul]
    exact hCup _ (he i) _ (he j) _ (he l) (hmono hij) (hmono hjl)
  · obtain ⟨e, he, hmono⟩ := q109 C _ (hinj.mono (by exact_mod_cast hCs)) hCc
    refine ⟨false, e, fun i => hCs (he i), hmono, fun i j l hij hjl => ?_⟩
    have := hCap _ (he i) _ (he j) _ (he l) (hmono hij) (hmono hjl)
    unfold q117 at this
    simp only [Bool.false_eq_true, if_false]
    linarith

/- Child proof H2 inlined below -/


-- Step Erdos107.variants.su_bound.R1.H1.R1.H2: hypothesis H2 of reduction Erdos107.variants.su_bound.R1.H1.R1
-- Credit: @<handle>
-- H2 := ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, Even n →     ∀ S : Finset (ℝ × ℝ), Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) →       (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a.1 < b.1 → b.1 < c.1 →         (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0) →       ∀ (up : Bool) (a : Fin (k + 1) → ℝ × ℝ), (∀ i, a i ∈ S) →         StrictMono (fun i => (a i).1) →         (∀ i j l, i < j → j < l → 0 < (if up then (1 : ℝ) else -1) *           (((a j).1 - (a i).1) * ((a l).2 - (a j).2) - ((a j).2 - (a i).2) * ((a l).1 - (a j).1))) →         (∀ i : Fin k, ∃ T ⊆ S, (2 : ℝ) ^ ((1 + ε) * n) < T.card ∧ ∀ p ∈ T,           (a ⟨i, by omega⟩).1 < p.1 ∧ p.1 < (a ⟨i.val + 1, by omega⟩).1 ∧           ∀ j l : Fin (k + 1), j < l →             let t := fun x y z : ℝ × ℝ => 0 < (if up then (1 : ℝ) else -1) *               ((y.1 - x.1) * (z.2 - y.2) - (y.2 - x.2) * (z.1 - y.1))             if l.val ≤ i.val then t (a j) (a l) p             else if i.val < j.val then t p (a j) (a l) else t (a j) p (a l)) →         ∃ Y ⊆ S, Y.card = n ∧           ∀ p ∈ Y, ∃ u v : ℝ, ∀ q ∈ Y, q ≠ p → u * p.1 + v * p.2 < u * q.1 + v * q.2

namespace OMA.SukRegions

open Finset Filter

-- q101 lemmas from the companion Suk reduction by @mucoucah.
private abbrev q105 := ℝ × ℝ

private def q99 (a b c : q105) : ℝ :=
  (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)

private def q65 (Y : Finset q105) : Prop :=
  ∀ p ∈ Y, ∃ u v : ℝ, ∀ q ∈ Y, q ≠ p → u * p.1 + v * p.2 < u * q.1 + v * q.2

private def q61 (X : Finset q105) : Prop :=
  Set.InjOn Prod.fst (X : Set q105) ∧
    ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a.1 < b.1 → b.1 < c.1 → q99 a b c ≠ 0

private theorem q66 (a b c : q105) : q99 a b c = q99 b c a := by
  unfold q99
  ring

private theorem q73 (a b c : q105) : q99 a b c = -q99 b a c := by
  unfold q99
  ring

private theorem q67 (p q a b r : q105) :
    q99 p a b * q99 p q r =
      q99 p r b * q99 p q a + q99 p a r * q99 p q b := by
  unfold q99
  ring

/-- A secant with both anchors to its right also has every point in their angular sector to
its right. -/
private theorem q32 {p q a b r : q105}
    (hab : 0 < q99 p a b) (har : 0 < q99 p a r) (hrb : 0 < q99 p r b)
    (hqa : q99 p q a < 0) (hqb : q99 p q b < 0) :
    q99 p q r < 0 := by
  refine lt_of_not_ge fun h => ?_
  have hnonneg := mul_nonneg hab.le h
  rw [q67] at hnonneg
  apply (not_lt_of_ge hnonneg)
  exact add_neg (mul_neg_of_pos_of_neg hrb hqa) (mul_neg_of_pos_of_neg har hqb)

/-- A secant with opposite anchor signs is consistently oriented toward a point on the
corresponding side of both anchor rays. -/
private theorem q15 {p q a b r : q105}
    (hab : 0 < q99 p a b) (har : q99 p a r < 0) (hrb : 0 < q99 p r b)
    (hqa : q99 p q a < 0) (hqb : 0 < q99 p q b) :
    q99 p q r < 0 := by
  refine lt_of_not_ge fun h => ?_
  have hnonneg := mul_nonneg hab.le h
  rw [q67] at hnonneg
  apply (not_lt_of_ge hnonneg)
  exact add_neg (mul_neg_of_pos_of_neg hrb hqa) (mul_neg_of_neg_of_pos har hqb)

private theorem q10 {p q a b r : q105}
    (hab : 0 < q99 p a b) (har : 0 < q99 p a r) (hrb : q99 p r b < 0)
    (hqa : q99 p q a < 0) (hqb : 0 < q99 p q b) :
    0 < q99 p q r := by
  apply (mul_pos_iff_of_pos_left hab).mp
  rw [q67]
  exact add_pos (mul_pos_of_neg_of_neg hrb hqa) (mul_pos har hqb)

private theorem q62 {X Y : Finset q105} (hYX : Y ⊆ X) (hX : q65 X) :
    q65 Y := by
  intro p hp
  obtain ⟨u, v, huv⟩ := hX p (hYX hp)
  exact ⟨u, v, fun q hq hne => huv q (hYX hq) hne⟩

private theorem q41 {X Y : Finset q105} {n : ℕ}
    (hYX : Y ⊆ X) (hY : q65 Y) (hn : n ≤ Y.card) :
    ∃ Z ⊆ X, Z.card = n ∧ q65 Z := by
  obtain ⟨Z, hZY, hZ⟩ := Finset.exists_subset_card_eq hn
  exact ⟨Z, hZY.trans hYX, hZ, q62 hZY hY⟩

/-- If no consecutive directed pair attains the target, the first summand must
grow by the full surplus at every step. -/
private theorem q33 {a b : ℕ → ℕ} {n d k : ℕ}
    (hlarge : ∀ i ≤ k, n + d ≤ a i + b i)
    (hsmall : ∀ i < k, a i + b (i + 1) < n) :
    a 0 + k * (d + 1) ≤ a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun i hi => hlarge i (by omega)) (fun i hi => hsmall i (by omega))
    have hstep := hlarge (k + 1) le_rfl
    have hpair := hsmall k (by omega)
    rw [Nat.succ_mul]
    omega

private theorem q54 (a b c : q105) : q99 a b c = -q99 c b a := by
  unfold q99
  ring

private theorem q44 (a b c : q105) : q99 a b c = -q99 a c b := by
  unfold q99
  ring

private noncomputable def q76 {ι : Type*} [LinearOrder ι] (origin u : ι) :
    Bool ×ₗ ι :=
  toLex (decide (u < origin), u)

private theorem q29 {ι : Type*} [LinearOrder ι]
    {X : Finset q105} {key : q105 → ι}
    (h : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, key a < key b → key b < key c →
      q99 a b c < 0)
    {p q r : q105} (hp : p ∈ X) (hq : q ∈ X) (hr : r ∈ X)
    (hpq : key q ≠ key p)
    (hqr : q76 (key p) (key q) < q76 (key p) (key r)) :
    q99 p q r < 0 := by
  unfold q76 at hqr
  rw [Prod.Lex.toLex_lt_toLex] at hqr
  by_cases hq' : key q < key p <;> by_cases hr' : key r < key p
  · have he : key q < key r := by simpa [hq', hr'] using hqr
    rw [q66]
    exact h q hq r hr p hp he hr'
  · simp [hq', hr'] at hqr
    exact ((by decide : ¬ (true : Bool) < false) hqr).elim
  · have hpq' := lt_of_le_of_ne (le_of_not_gt hq') hpq.symm
    rw [← q66 r p q]
    exact h r hr p hp q hq hr' hpq'
  · have hpq' := lt_of_le_of_ne (le_of_not_gt hq') hpq.symm
    have he : key q < key r := by simpa [hq', hr'] using hqr
    exact h p hp q hq r hr hpq' he

private theorem q30 {ι : Type*} [LinearOrder ι] (origin : ι) :
    Function.Injective (q76 origin) := by
  intro u v huv
  exact congrArg (fun z => (ofLex z).2) huv

private theorem q77 {p r : q105} (hne : p ≠ r) :
    (r.1 - p.1) * p.1 + (r.2 - p.2) * p.2 <
      (r.1 - p.1) * r.1 + (r.2 - p.2) * r.2 := by
  rcases not_and_or.mp (fun h : p.1 = r.1 ∧ p.2 = r.2 => hne (Prod.ext h.1 h.2)) with h | h
  · nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h) : r.1 - p.1 ≠ 0),
      sq_nonneg (r.2 - p.2)]
  · nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h) : r.2 - p.2 ≠ 0),
      sq_nonneg (r.1 - p.1)]

/-- A cyclic order in which every triple q106 clockwise gives strict support at every point. -/
private theorem q34 {ι : Type*} [LinearOrder ι]
    {X : Finset q105} {key : q105 → ι} (hinj : Set.InjOn key (X : Set q105))
    (h : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, key a < key b → key b < key c →
      q99 a b c < 0) : q65 X := by
  classical
  intro p hp
  let T := X.erase p
  by_cases hT : T.Nonempty
  · let key' := fun q => q76 (key p) (key q)
    obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image T key' hT
    obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image T key' hT
    have hne (q : q105) (hq : q ∈ T) : key q ≠ key p :=
      fun e => (mem_erase.mp hq).1 (hinj (mem_erase.mp hq).2 hp e)
    have hinj' : Set.InjOn key' (T : Set q105) :=
      fun a ha b hb e => hinj (mem_erase.mp ha).2 (mem_erase.mp hb).2
        (q30 (key p) e)
    have hrot {a b : q105} (ha : a ∈ T) (hb : b ∈ T) (hab : key' a < key' b) :
        q99 p a b < 0 :=
      q29 h hp (mem_erase.mp ha).2 (mem_erase.mp hb).2
        (hne a ha) hab
    by_cases hrs : r = s
    · refine ⟨r.1 - p.1, r.2 - p.2, fun q hq hqp => ?_⟩
      have hqT : q ∈ T := mem_erase.mpr ⟨hqp, hq⟩
      have hqr : q = r := hinj' hqT hr (le_antisymm (hrs ▸ hmax q hqT) (hmin q hqT))
      subst q
      exact q77 (mem_erase.mp hr).1.symm
    · refine ⟨r.2 - s.2, s.1 - r.1, fun q hq hqp => ?_⟩
      have hqT : q ∈ T := mem_erase.mpr ⟨hqp, hq⟩
      have hl : q99 p r q ≤ 0 := by
        by_cases hqr : r = q
        · subst q
          simp [q99]
        exact (hrot hr hqT ((hmin q hqT).lt_of_ne (fun e => hqr (hinj' hr hqT e)))).le
      have hu : 0 ≤ q99 p s q := by
        by_cases hqs : q = s
        · subst q
          simp [q99]
        rw [q44]
        exact neg_nonneg.mpr
          (hrot hqT hs ((hmax q hqT).lt_of_ne (fun e => hqs (hinj' hqT hs e)))).le
      have hstrict : q99 p r q < q99 p s q := by
        by_cases hqr : r = q
        · rw [q44 p s q]
          have hpos := hrot hqT hs
            ((hmax q hqT).lt_of_ne (fun e => hrs (hqr.trans (hinj' hqT hs e))))
          subst q
          rw [show q99 p r r = 0 by simp [q99]]
          exact neg_pos.mpr hpos
        exact (hrot hr hqT ((hmin q hqT).lt_of_ne (fun e => hqr (hinj' hr hqT e)))).trans_le hu
      unfold q99 at hstrict
      linarith only [hstrict]
  · exact ⟨0, 0, fun q hq hqp => (hT ⟨q, mem_erase.mpr ⟨hqp, hq⟩⟩).elim⟩

private def q78 (a b : q105) : ℝ :=
  (b.1 - a.1)^2 + (b.2 - a.2)^2

private def q84 (a b p : q105) : ℝ :=
  (b.1 - a.1) * (p.1 - a.1) + (b.2 - a.2) * (p.2 - a.2)

private noncomputable def q85 (a b p : q105) : q105 :=
  (q84 a b p / q99 a b p, (q78 a b - q84 a b p) / q99 a b p)

private theorem q55 {a b : q105} (h : a ≠ b) : 0 < q78 a b := by
  unfold q78
  rcases not_and_or.mp (fun e : a.1 = b.1 ∧ a.2 = b.2 => h (Prod.ext e.1 e.2)) with e | e
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm e))) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm e)))

private theorem q45 {a b p q : q105} (hab : a ≠ b)
    (hp : 0 < q99 a b p) (hq : 0 < q99 a b q) :
    (q85 a b p).1 < (q85 a b q).1 ↔ q99 p q a < 0 := by
  change q84 a b p / q99 a b p < q84 a b q / q99 a b q ↔ _
  rw [div_lt_div_iff₀ hp hq, ← sub_neg]
  have he : q84 a b p * q99 a b q - q84 a b q * q99 a b p =
      q78 a b * q99 p q a := by
    unfold q84 q78 q99
    ring
  rw [he]
  constructor
  · intro hn
    exact lt_of_not_ge fun hn' => (not_lt_of_ge (mul_nonneg (q55 hab).le hn')) hn
  · exact mul_neg_of_pos_of_neg (q55 hab)

private theorem q46 {a b p q : q105} (hab : a ≠ b)
    (hp : 0 < q99 a b p) (hq : 0 < q99 a b q) :
    (q85 a b p).2 < (q85 a b q).2 ↔ 0 < q99 p q b := by
  change (q78 a b - q84 a b p) / q99 a b p <
    (q78 a b - q84 a b q) / q99 a b q ↔ _
  rw [div_lt_div_iff₀ hp hq, ← sub_pos]
  have he : (q78 a b - q84 a b q) * q99 a b p -
      (q78 a b - q84 a b p) * q99 a b q =
      q78 a b * q99 p q b := by
    unfold q84 q78 q99
    ring
  rw [he, mul_pos_iff_of_pos_left (q55 hab)]

private theorem q22 {a b p q r : q105}
    (hp : 0 < q99 a b p) (hq : 0 < q99 a b q) (hr : 0 < q99 a b r) :
    (q99 a b p * q99 a b q * q99 a b r) *
        q99 (q85 a b p) (q85 a b q) (q85 a b r) =
      -(q78 a b)^2 * q99 p q r := by
  simp only [q85, q99] at *
  unfold q78 q84
  field_simp [ne_of_gt hp, ne_of_gt hq, ne_of_gt hr]
  ring

section CupsCaps
open scoped Classical

private def q110 (up : Bool) (a b c : q105) : Prop :=
  if up then 0 < q99 a b c else q99 a b c < 0

private def q106 (up : Bool) : List q105 → Prop
  | a :: b :: c :: l => q110 up a b c ∧ q106 up (b :: c :: l)
  | _ => True

private def q107 (up : Bool) (X : Finset q105) (l : List q105) : Prop :=
  (∀ p ∈ l, p ∈ X) ∧ l.Pairwise (fun p q => p.1 < q.1) ∧ q106 up l

private def q100 (up : Bool) (X : Finset q105) (k : ℕ) : Prop :=
  ∃ l, q107 up X l ∧ l.length = k

private theorem q79 {up : Bool} {X Y : Finset q105} {l : List q105}
    (hl : q107 up X l) (hXY : X ⊆ Y) : q107 up Y l :=
  ⟨fun p hp => hXY (hl.1 p hp), hl.2⟩

private theorem q68 {up : Bool} {a b c : q105} (l : List q105)
    (hl : q106 up (l ++ [a, b])) (hc : q110 up a b c) :
    q106 up (l ++ [a, b, c]) := by
  induction l with
  | nil => simpa [q106] using hc
  | cons x l ih =>
    cases l with
    | nil =>
      have h := (show q110 up x a b ∧ q106 up [a, b] from hl).1
      exact ⟨h, ih (by trivial)⟩
    | cons y l =>
      cases l with
      | nil =>
        exact ⟨(show q110 up x y a ∧ q106 up [y, a, b] from hl).1,
          ih (show q106 up [y, a, b] from hl.2)⟩
      | cons z l =>
        exact ⟨(show q110 up x y z ∧ q106 up ((y :: z :: l) ++ [a, b]) from hl).1,
          ih (show q106 up ((y :: z :: l) ++ [a, b]) from hl.2)⟩

private theorem q69 {up : Bool} {X : Finset q105} {a b c : q105} {l : List q105}
    (hl : q107 up X (l ++ [a, b])) (hc : c ∈ X) (hbc : b.1 < c.1) (ht : q110 up a b c) :
    q107 up X (l ++ [a, b, c]) := by
  rw [show l ++ [a, b, c] = (l ++ [a, b]) ++ [c] by simp]
  refine ⟨?_, List.pairwise_append.2 ⟨hl.2.1, by simp, ?_⟩, ?_⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hl.1 p hp
    · simpa using (List.mem_singleton.1 hp ▸ hc)
  · intro p hp q hq
    have hqc := List.mem_singleton.1 hq
    subst q
    rw [show l ++ [a, b] = (l ++ [a]) ++ [b] by simp] at hp
    rcases List.mem_append.1 hp with hp | hp
    · have hsort := hl.2.1
      rw [show l ++ [a,b] = (l ++ [a]) ++ [b] by simp] at hsort
      exact ((List.pairwise_append.1 hsort).2.2 _ hp _ (by simp)).trans hbc
    · simpa [List.mem_singleton.1 hp] using hbc
  · simpa using q68 l hl.2.2 ht

private theorem q42 {l : List q105} (h : 2 ≤ l.length) :
    ∃ pre a b, l = pre ++ [a, b] := by
  have hrevlen : 2 ≤ l.reverse.length := by simpa using h
  cases hr : l.reverse with
  | nil => simp [hr] at hrevlen
  | cons b r =>
    cases r with
    | nil => simp [hr] at hrevlen
    | cons a pre =>
      exact ⟨pre.reverse, a, b, by
        simpa [List.reverse_cons, List.append_assoc] using congrArg List.reverse hr⟩

private def q108 (s : ℕ) (X : Finset q105) (p : q105) : Prop :=
  ∃ pre a, q107 true X (pre ++ [a, p]) ∧ pre.length = s

private theorem q16 (s : ℕ) (X : Finset q105) :
    ¬ q100 true {p ∈ X | ¬ q108 s X p} (s + 2) := by
  rintro ⟨l, hl, hlen⟩
  obtain ⟨pre, a, p, rfl⟩ := q42 (by omega : 2 ≤ l.length)
  have hp := Finset.mem_filter.1 (hl.1 p (by simp))
  have hpre : pre.length = s := by simpa using hlen
  exact hp.2 ⟨pre, a, q79 hl (Finset.filter_subset _ _), hpre⟩

private theorem q17 (s t : ℕ) (X : Finset q105)
    (hgen : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X,
      a.1 < b.1 → b.1 < c.1 → q99 a b c ≠ 0)
    (hc : ¬ q100 true X (s + 3)) (hd : ¬ q100 false X (t + 3)) :
    ¬ q100 false {p ∈ X | q108 s X p} (t + 2) := by
  rintro ⟨l, hl, hlen⟩
  cases l with
  | nil => simp at hlen
  | cons p l =>
    cases l with
    | nil => simp at hlen
    | cons q tail =>
      obtain ⟨hp, pre, a, hcup, hpre⟩ := Finset.mem_filter.1 (hl.1 p (by simp))
      have hq := (Finset.mem_filter.1 (hl.1 q (by simp))).1
      have ha := hcup.1 a (by simp)
      have hap : a.1 < p.1 :=
        (List.pairwise_cons.1 (List.pairwise_append.1 hcup.2.1).2.1).1 p (by simp)
      have hpq : p.1 < q.1 := (List.pairwise_cons.1 hl.2.1).1 q (by simp)
      by_cases hturn : 0 < q99 a p q
      · apply hc
        exact ⟨pre ++ [a, p, q],
          q69 hcup hq hpq (by simpa [q110] using hturn), by simp [hpre]⟩
      · apply hd
        have hneg : q99 a p q < 0 :=
          lt_of_le_of_ne (le_of_not_gt hturn) (hgen a ha p hp q hq hap hpq)
        have hlX := q79 hl (Finset.filter_subset _ _)
        refine ⟨a :: p :: q :: tail,
          ⟨?_, List.pairwise_cons.2 ⟨?_, hlX.2.1⟩, ?_⟩, ?_⟩
        · intro b hb
          rcases List.mem_cons.1 hb with rfl | hb
          · exact ha
          · exact hlX.1 b hb
        · intro b hb
          rcases List.mem_cons.1 hb with rfl | hb
          · exact hap
          · exact hap.trans ((List.pairwise_cons.1 hlX.2.1).1 _ hb)
        · change q110 false a p q ∧ q106 false (p :: q :: tail)
          exact ⟨by simpa [q110] using hneg, hlX.2.2⟩
        · simp only [List.length_cons] at hlen ⊢
          omega

private theorem q80 {X : Finset q105}
    (hx : Set.InjOn Prod.fst (X : Set q105)) (hX : 1 < X.card) (up : Bool) :
    q100 up X 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hX
  have hne : a.1 ≠ b.1 := fun he => hab (hx ha hb he)
  have hseq {a b : q105} (ha : a ∈ X) (hb : b ∈ X) (hab : a.1 < b.1) :
      q100 up X 2 := by
    refine ⟨[a, b], ⟨?_, ?_, trivial⟩, rfl⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ha
      · exact hb
    · simp [hab]
  rcases lt_or_gt_of_ne hne with h | h
  · exact hseq ha hb h
  · exact hseq hb ha h

private theorem q47 (s t : ℕ) (X : Finset q105)
    (hx : Set.InjOn Prod.fst (X : Set q105))
    (hgen : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X,
      a.1 < b.1 → b.1 < c.1 → q99 a b c ≠ 0)
    (hc : ¬ q100 true X (s + 2)) (hd : ¬ q100 false X (t + 2)) :
    X.card ≤ (s + t).choose s := by
  induction s generalizing t X with
  | zero =>
    simpa using (le_of_not_gt fun h => hc (q80 hx h true))
  | succ s ih =>
    induction t generalizing X with
    | zero =>
      simpa using (le_of_not_gt fun h => hd (q80 hx h false))
    | succ t jt =>
      let T := X.filter (q108 s X)
      let U := X.filter (fun p => ¬ q108 s X p)
      have hTX : T ⊆ X := Finset.filter_subset _ _
      have hUX : U ⊆ X := Finset.filter_subset _ _
      have hT : T.card ≤ (s + 1 + t).choose (s + 1) := by
        apply jt T (hx.mono hTX)
        · exact fun a ha b hb c hc hab hbc => hgen a (hTX ha) b (hTX hb) c (hTX hc) hab hbc
        · rintro ⟨l, hl, hlen⟩
          exact hc ⟨l, q79 hl hTX, hlen⟩
        · exact q17 s t X hgen hc hd
      have hU : U.card ≤ (s + (t + 1)).choose s := by
        apply ih (t + 1) U (hx.mono hUX)
        · exact fun a ha b hb c hc hab hbc => hgen a (hUX ha) b (hUX hb) c (hUX hc) hab hbc
        · exact q16 s X
        · rintro ⟨l, hl, hlen⟩
          exact hd ⟨l, q79 hl hUX, hlen⟩
      have hpart : T.card + U.card = X.card :=
        Finset.card_filter_add_card_filter_not (q108 s X)
      have hchoose :
          ((s + 1) + (t + 1)).choose (s + 1) =
            (s + (t + 1)).choose s + (s + 1 + t).choose (s + 1) := by
        rw [show (s + 1) + (t + 1) = (s + (t + 1)) + 1 by omega,
          Nat.choose_succ_succ', show s + (t + 1) = s + 1 + t by omega]
      rw [hchoose, ← hpart]
      exact (Nat.add_le_add hT hU).trans_eq (Nat.add_comm _ _)

private def q70 (up : Bool) (a b c : q105) : ℝ :=
  (if up then 1 else -1) * q99 a b c

private theorem q52 (up : Bool) (a b c : q105) :
    q110 up a b c ↔ 0 < q70 up a b c := by
  cases up <;> simp [q110, q70]

private theorem q86 {up : Bool} {a b c d : q105}
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1)
    (h₁ : q110 up a b c) (h₂ : q110 up b c d) :
    q110 up a b d ∧ q110 up a c d := by
  rw [q52] at h₁ h₂
  simp only [q52]
  have hleft :
      (c.1 - b.1) * q70 up a b d =
        (d.1 - b.1) * q70 up a b c + (b.1 - a.1) * q70 up b c d := by
    unfold q70 q99
    ring
  have hright :
      (c.1 - b.1) * q70 up a c d =
        (c.1 - a.1) * q70 up b c d + (d.1 - c.1) * q70 up a b c := by
    unfold q70 q99
    ring
  constructor
  · apply (mul_pos_iff_of_pos_left (sub_pos.mpr hbc)).mp
    rw [hleft]
    exact add_pos (mul_pos (sub_pos.mpr (hbc.trans hcd)) h₁) (mul_pos (sub_pos.mpr hab) h₂)
  · apply (mul_pos_iff_of_pos_left (sub_pos.mpr hbc)).mp
    rw [hright]
    exact add_pos (mul_pos (sub_pos.mpr (hab.trans hbc)) h₂) (mul_pos (sub_pos.mpr hcd) h₁)

private theorem q81 {up : Bool} {a : q105} {l : List q105}
    (h : q106 up (a :: l)) : q106 up l := by
  rcases l with _ | ⟨b, _ | ⟨c, l⟩⟩
  · trivial
  · trivial
  · exact h.2

private theorem q87 {a b : q105} {l : List q105}
    (h : (a :: b :: l).Pairwise (fun p q => p.1 < q.1)) : a.1 < b.1 :=
  (List.pairwise_cons.1 h).1 b (by simp)

private theorem q71 {up : Bool} {p : q105} {l : List q105} (pre : List q105)
    (hs : (pre ++ p :: l).Pairwise (fun a b => a.1 < b.1))
    (ht : q106 up (pre ++ p :: l)) : q106 up (pre ++ l) := by
  induction pre with
  | nil => exact q81 ht
  | cons a pre ih =>
    cases pre with
    | nil =>
      rcases l with _ | ⟨b, _ | ⟨c, l⟩⟩
      · trivial
      · trivial
      · have hs' : (a :: p :: b :: c :: l).Pairwise (fun u v => u.1 < v.1) := hs
        have ht' : q106 up (a :: p :: b :: c :: l) := ht
        have hp := q86 (q87 hs') (q87 hs'.tail)
          (q87 hs'.tail.tail) ht'.1 ht'.2.1
        exact ⟨hp.2, ht'.2.2⟩
    | cons b pre =>
      cases pre with
      | nil =>
        cases l with
        | nil => trivial
        | cons c l =>
          have hs' : (a :: b :: p :: c :: l).Pairwise (fun u v => u.1 < v.1) := hs
          have ht' : q106 up (a :: b :: p :: c :: l) := ht
          have hp := q86 (q87 hs') (q87 hs'.tail)
            (q87 hs'.tail.tail) ht'.1 ht'.2.1
          exact ⟨hp.1, ih hs'.tail ht'.2⟩
      | cons c pre =>
        have ht' : q106 up (a :: b :: c :: (pre ++ p :: l)) := ht
        exact ⟨ht'.1, ih hs.tail ht'.2⟩

private theorem q31 {up : Bool} {l₁ l₂ : List q105} (h : List.Sublist l₁ l₂)
    (pre : List q105) (hs : (pre ++ l₂).Pairwise (fun a b => a.1 < b.1))
    (ht : q106 up (pre ++ l₂)) : q106 up (pre ++ l₁) := by
  induction h generalizing pre with
  | slnil => exact ht
  | cons a h ih =>
    apply ih pre
    · apply List.Pairwise.sublist _ hs
      exact (List.Sublist.refl _).append (List.Sublist.cons _ (List.Sublist.refl _))
    · exact q71 pre hs ht
  | cons_cons a h ih =>
    simpa only [List.append_assoc, List.singleton_append] using
      ih (pre ++ [a]) (by simpa only [List.append_assoc, List.singleton_append] using hs)
        (by simpa only [List.append_assoc, List.singleton_append] using ht)

private theorem q74 {up : Bool} {X : Finset q105} {l : List q105}
    (h : q107 up X l) {a b c : q105} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) : q110 up a b c := by
  let r : q105 → q105 → Prop := fun a b => a.1 < b.1
  let : Std.Antisymm r := ⟨fun _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim⟩
  let : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  have htri : [a, b, c].Pairwise r := by simp [r, hab, hbc, hab.trans hbc]
  have hsub : [a, b, c] ⊆ l := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hsublist : List.Sublist [a, b, c] l :=
    List.sublist_of_subperm_of_pairwise (List.subperm_of_subset htri.nodup hsub) htri h.2.1
  have hh := q31 hsublist [] h.2.1 h.2.2
  exact hh.1

/-- Asymmetric cups and caps: more than C(s+t,s) points in general position contain an
(s+2)-cup or a (t+2)-cap. -/
private theorem q48 (s t : ℕ) (X : Finset (ℝ × ℝ)) (hX : q61 X)
    (hcard : (s + t).choose s < X.card) :
    (∃ Y ⊆ X, Y.card = s + 2 ∧ Set.InjOn Prod.fst (Y : Set (ℝ × ℝ)) ∧
        ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a.1 < b.1 → b.1 < c.1 → 0 < q99 a b c) ∨
    (∃ Y ⊆ X, Y.card = t + 2 ∧ Set.InjOn Prod.fst (Y : Set (ℝ × ℝ)) ∧
        ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a.1 < b.1 → b.1 < c.1 → q99 a b c < 0) := by
  have key : ∀ (up : Bool) (k : ℕ), q100 up X k →
      ∃ Y ⊆ X, Y.card = k ∧ Set.InjOn Prod.fst (Y : Set (ℝ × ℝ)) ∧
        ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a.1 < b.1 → b.1 < c.1 → q110 up a b c := by
    rintro up k ⟨l, hl, hlen⟩
    have hnodup : l.Nodup := by
      apply hl.2.1.imp
      intro a b hab he
      subst b
      exact (lt_irrefl _) hab
    have hsub : l.toFinset ⊆ X := fun p hp => hl.1 p (List.mem_toFinset.1 hp)
    refine ⟨l.toFinset, hsub, (List.toFinset_card_of_nodup hnodup).trans hlen,
      hX.1.mono (Finset.coe_subset.mpr hsub), ?_⟩
    intro a ha b hb c hc hab hbc
    exact q74 hl (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb)
      (List.mem_toFinset.1 hc) hab hbc
  by_contra hcon
  rw [not_or] at hcon
  have h1 : ¬ q100 true X (s + 2) := fun h => hcon.1 (by
    obtain ⟨Y, hYX, hYc, hYi, hYt⟩ := key true _ h
    exact ⟨Y, hYX, hYc, hYi, fun a ha b hb c hc hab hbc => by
      simpa [q110] using hYt a ha b hb c hc hab hbc⟩)
  have h2 : ¬ q100 false X (t + 2) := fun h => hcon.2 (by
    obtain ⟨Y, hYX, hYc, hYi, hYt⟩ := key false _ h
    exact ⟨Y, hYX, hYc, hYi, fun a ha b hb c hc hab hbc => by
      simpa [q110] using hYt a ha b hb c hc hab hbc⟩)
  exact absurd (q47 s t X hX.1 hX.2 h1 h2) (not_le.mpr hcard)

end CupsCaps

private theorem q23 {X : Finset q105} (hX : q61 X)
    {a b c : q105} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : q99 a b c ≠ 0 := by
  intro he
  have hcab := (q66 c a b).trans he
  have hbca := (q66 a b c).symm.trans he
  have hbac : q99 b a c = 0 := by rw [q73 b a c, he, neg_zero]
  have hacb : q99 a c b = 0 := by rw [q44 a c b, he, neg_zero]
  have hcba : q99 c b a = 0 := by rw [q54 c b a, he, neg_zero]
  have habx : a.1 ≠ b.1 := fun e => hab (hX.1 ha hb e)
  have hbcx : b.1 ≠ c.1 := fun e => hbc (hX.1 hb hc e)
  have hacx : a.1 ≠ c.1 := fun e => hac (hX.1 ha hc e)
  rcases lt_or_gt_of_ne habx with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne hbcx with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hacx with h₃ | h₃
  all_goals first
    | exact hX.2 a ha b hb c hc h₁ h₂ he
    | exact hX.2 a ha c hc b hb h₃ h₂ hacb
    | exact hX.2 b hb a ha c hc h₁ h₃ hbac
    | exact hX.2 b hb c hc a ha h₂ h₃ hbca
    | exact hX.2 c hc a ha b hb h₃ h₁ hcab
    | exact hX.2 c hc b hb a ha h₂ h₁ hcba

private theorem q35 {a b : q105} {X : Finset q105} (hab : a ≠ b)
    (hpos : ∀ p ∈ X, 0 < q99 a b p)
    (ha : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → q99 p q a ≠ 0) :
    Set.InjOn (fun p => (q85 a b p).1) (X : Set q105) := by
  intro p hp q hq he
  by_contra hne
  rcases lt_or_gt_of_ne (ha p hp q hq hne) with h | h
  · exact (ne_of_lt ((q45 hab (hpos p hp) (hpos q hq)).2 h)) he
  · rw [q73 p q a] at h
    exact (ne_of_lt ((q45 hab (hpos q hq) (hpos p hp)).2 (neg_pos.mp h))) he.symm

private theorem q18 {a b p q : q105} (hab : a ≠ b)
    (hp : 0 < q99 a b p) (hq : 0 < q99 a b q) (h : q99 p q b ≠ 0) :
    (q85 a b p).2 ≠ (q85 a b q).2 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [q73 p q b] at h
    exact (ne_of_lt ((q46 hab hq hp).2 (neg_lt_zero.mp h))).symm
  · exact ne_of_lt ((q46 hab hp hq).2 h)

private theorem q11 {a b : q105} {X : Finset q105}
    (hab : a ≠ b) (hpos : ∀ p ∈ X, 0 < q99 a b p)
    (ha : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → q99 p q a ≠ 0)
    (hX : ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, p ≠ q → q ≠ r → p ≠ r → q99 p q r ≠ 0) :
    q61 (X.image (q85 a b)) := by
  refine ⟨?_, ?_⟩
  · intro p hp q hq he
    obtain ⟨p₀, hp₀, rfl⟩ := mem_image.mp hp
    obtain ⟨q₀, hq₀, rfl⟩ := mem_image.mp hq
    exact congrArg _ (q35 hab hpos ha hp₀ hq₀ he)
  · intro p hp q hq r hr hpq hqr he
    obtain ⟨p₀, hp₀, rfl⟩ := mem_image.mp hp
    obtain ⟨q₀, hq₀, rfl⟩ := mem_image.mp hq
    obtain ⟨r₀, hr₀, rfl⟩ := mem_image.mp hr
    have hn := hX p₀ hp₀ q₀ hq₀ r₀ hr₀
      (fun e => hpq.ne (congrArg (fun p => (q85 a b p).1) e))
      (fun e => hqr.ne (congrArg (fun p => (q85 a b p).1) e))
      (fun e => (hpq.trans hqr).ne (congrArg (fun p => (q85 a b p).1) e))
    have he' := q22 (hpos p₀ hp₀) (hpos q₀ hq₀) (hpos r₀ hr₀)
    rw [he, mul_zero] at he'
    exact (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (q55 hab).ne')) hn) he'.symm

private theorem q56 {a b p q r : q105} (hab : a ≠ b)
    (hp : 0 < q99 a b p) (hq : 0 < q99 a b q) (hr : 0 < q99 a b r) :
    (0 < q99 (q85 a b p) (q85 a b q) (q85 a b r) ↔ q99 p q r < 0) ∧
    (q99 (q85 a b p) (q85 a b q) (q85 a b r) < 0 ↔ 0 < q99 p q r) := by
  have he := q22 hp hq hr
  have hd : 0 < q99 a b p * q99 a b q * q99 a b r := by positivity
  have hm : 0 < (q78 a b)^2 := pow_pos (q55 hab) _
  constructor
  · rw [← mul_pos_iff_of_pos_left hd, he, neg_mul, neg_pos, mul_comm]
    constructor
    · intro hn
      exact lt_of_not_ge fun hn' => (not_lt_of_ge (mul_nonneg hn' hm.le)) hn
    · exact fun h => mul_neg_of_neg_of_pos h hm
  · have fac (x y : ℝ) (hx : 0 < x) : x * y < 0 ↔ y < 0 := by
      exact ⟨fun h => lt_of_not_ge fun h' => (not_lt_of_ge (mul_nonneg hx.le h')) h,
        mul_neg_of_pos_of_neg hx⟩
    rw [← fac _ _ hd, he, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left hm]

private theorem q12 {a p u v r : q105}
    (huv : q99 a u v < 0) (hup : q99 a u p < 0) (hpv : q99 a p v < 0) :
    (q99 a u r < 0 → q99 a v r < 0 → q99 a p r < 0) ∧
    (0 < q99 a u r → 0 < q99 a v r → 0 < q99 a p r) := by
  have he : q99 a u v * q99 a p r =
      q99 a p v * q99 a u r + q99 a u p * q99 a v r := by
    unfold q99
    ring
  constructor
  · intro hur hvr
    have h := add_pos (mul_pos_of_neg_of_neg hpv hur) (mul_pos_of_neg_of_neg hup hvr)
    rw [← he] at h
    exact lt_of_not_ge fun hh => (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg huv.le hh)) h
  · intro hur hvr
    have h := add_neg (mul_neg_of_neg_of_pos hpv hur) (mul_neg_of_neg_of_pos hup hvr)
    rw [← he] at h
    exact lt_of_not_ge fun hh => (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos huv.le hh)) h

private theorem q37 {α : Type*} (S : Finset α) (R : α → α → Prop)
    (hir : ∀ x, ¬ R x x) (ht : ∀ {x y z}, R x y → R y z → R x z)
    {a b : ℕ} (ha : 0 < a) (hsize : a * b < S.card) :
    (∃ C ⊆ S, a ≤ C.card ∧ IsChain R (C : Set α)) ∨
      ∃ A ⊆ S, b < A.card ∧ IsAntichain R (A : Set α) := by
  classical
  by_cases hc : ∃ C ⊆ S, a ≤ C.card ∧ IsChain R (C : Set α)
  · exact Or.inl hc
  right
  let below (p : α) := S.powerset.filter fun (C : Finset α) =>
    IsChain R (C : Set α) ∧ ∀ q ∈ C, R q p
  let rank (p : α) := (below p).sup Finset.card
  have extend {C : Finset α} {p : α} (hC : C ∈ below p) (hp : p ∈ S) :
      insert p C ⊆ S ∧ IsChain R ((insert p C : Finset α) : Set α) ∧
        (insert p C).card = C.card + 1 := by
    obtain ⟨hCS, hchain, hrel⟩ := mem_filter.mp hC
    have hpn : p ∉ C := fun h => hir p (hrel p h)
    refine ⟨insert_subset hp (mem_powerset.mp hCS), ?_, card_insert_of_notMem hpn⟩
    rw [coe_insert]
    exact hchain.insert (fun q hq _ => Or.inr (hrel q hq))
  have hlt p (hp : p ∈ S) : rank p < a := by
    change (below p).sup Finset.card < a
    apply (Finset.sup_lt_iff ha).mpr
    intro C hC
    obtain ⟨hsub, hchain, hcard⟩ := extend hC hp
    have hbound : ¬ a ≤ (insert p C).card := fun hle =>
      hc ⟨insert p C, hsub, hle, hchain⟩
    omega
  have hrank {p q} (hp : p ∈ S) (hpq : R p q) : rank p < rank q := by
    have hne : (below p).Nonempty := ⟨∅, by simp [below]⟩
    obtain ⟨C, hC, he⟩ := Finset.exists_mem_eq_sup (below p) hne Finset.card
    obtain ⟨hsub, hchain, hcard⟩ := extend hC hp
    have hm : insert p C ∈ below q := by
      refine mem_filter.mpr ⟨mem_powerset.mpr hsub, hchain, ?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hpq
      · exact ht ((mem_filter.mp hC).2.2 x hx) hpq
    have hbnd : (insert p C).card ≤ rank q := Finset.le_sup hm
    change rank p = C.card at he
    omega
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S) (t := Finset.range a) (f := rank)
    (fun p hp => mem_range.mpr (hlt p hp)) (by simpa using hsize)
  refine ⟨S.filter (fun p => rank p = j), filter_subset _ _, hj, ?_⟩
  intro p hp q hq _ hpq
  obtain ⟨hpS, hpj⟩ := mem_filter.mp hp
  obtain ⟨_, hqj⟩ := mem_filter.mp hq
  exact (hrank hpS hpq).ne (hpj.trans hqj.symm)

private theorem q1 {X : Finset q105}
    {tag : q105 → ℕ} {key : q105 → ℝ}
    (hinj : Set.InjOn (fun p => toLex (tag p, key p)) (X : Set q105))
    (hone : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, tag a = tag b → tag b = tag c →
      key a < key b → key b < key c → q99 a b c < 0)
    (htwo : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, tag a = tag b → tag a ≠ tag c →
      key a < key b → q99 a b c < 0)
    (hthree : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, tag a < tag b → tag b < tag c →
      q99 a b c < 0) :
    q65 X := by
  refine q34 hinj (fun a ha b hb c hc hab hbc => ?_)
  obtain ⟨hab, hkab⟩ := Prod.Lex.toLex_lt_toLex'.mp hab
  obtain ⟨hbc, hkbc⟩ := Prod.Lex.toLex_lt_toLex'.mp hbc
  rcases hab.eq_or_lt with hab | hab <;> rcases hbc.eq_or_lt with hbc | hbc
  · exact hone a ha b hb c hc hab hbc (hkab hab) (hkbc hbc)
  · exact htwo a ha b hb c hc hab ((hab.le.trans_lt hbc).ne) (hkab hab)
  · rw [q66]
    exact htwo b hb c hc a ha hbc hab.ne' (hkbc hbc)
  · exact hthree a ha b hb c hc hab hbc

private theorem q5 {B C : Finset q105} (hdisj : Disjoint B C)
    {keyB keyC : q105 → ℝ}
    (hBi : Set.InjOn keyB (B : Set q105)) (hCi : Set.InjOn keyC (C : Set q105))
    (hB : ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, keyB p < keyB q → keyB q < keyB r →
      q99 p q r < 0)
    (hC : ∀ p ∈ C, ∀ q ∈ C, ∀ r ∈ C, keyC p < keyC q → keyC q < keyC r →
      q99 p q r < 0)
    (hBC : ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ C, keyB p < keyB q → q99 p q r < 0)
    (hCB : ∀ p ∈ C, ∀ q ∈ C, ∀ r ∈ B, keyC p < keyC q → q99 p q r < 0) :
    q65 (B ∪ C) := by
  classical
  let tag (p : q105) : ℕ := if p ∈ B then 0 else 1
  let key (p : q105) : ℝ := if p ∈ B then keyB p else keyC p
  have hzero {p : q105} (hp : p ∈ B) : tag p = 0 ∧ key p = keyB p := by simp [tag, key, hp]
  have hone {p : q105} (hp : p ∈ C) : tag p = 1 ∧ key p = keyC p := by
    have hnot : p ∉ B := fun h => Finset.disjoint_left.mp hdisj h hp
    simp [tag, key, hnot]
  have hcase (p : q105) (hp : p ∈ B ∪ C) :
      (p ∈ B ∧ tag p = 0 ∧ key p = keyB p) ∨
      (p ∈ C ∧ tag p = 1 ∧ key p = keyC p) := by
    rcases mem_union.mp hp with hp | hp
    · exact Or.inl ⟨hp, hzero hp⟩
    · exact Or.inr ⟨hp, hone hp⟩
  refine q1 (tag := tag) (key := key) ?_ ?_ ?_ ?_
  · intro p hp q hq he
    have he' := congrArg ofLex he
    have ht : tag p = tag q := congrArg Prod.fst he'
    have hk : key p = key q := congrArg Prod.snd he'
    rcases hcase p hp with ⟨hp, htp, hkp⟩ | ⟨hp, htp, hkp⟩ <;>
      rcases hcase q hq with ⟨hq, htq, hkq⟩ | ⟨hq, htq, hkq⟩ <;>
      rw [htp, htq] at ht <;> try contradiction
    · exact hBi hp hq (by simpa [hkp, hkq] using hk)
    · exact hCi hp hq (by simpa [hkp, hkq] using hk)
  · intro a ha b hb c hc hab hbc hka hkb
    rcases hcase a ha with ⟨ha, hta, hxa⟩ | ⟨ha, hta, hxa⟩ <;>
      rcases hcase b hb with ⟨hb, htb, hxb⟩ | ⟨hb, htb, hxb⟩ <;>
      rcases hcase c hc with ⟨hc, htc, hxc⟩ | ⟨hc, htc, hxc⟩ <;>
      rw [hta, htb] at hab <;> rw [htb, htc] at hbc <;> try contradiction
    · exact hB a ha b hb c hc (by simpa [hxa, hxb] using hka) (by simpa [hxb, hxc] using hkb)
    · exact hC a ha b hb c hc (by simpa [hxa, hxb] using hka) (by simpa [hxb, hxc] using hkb)
  · intro a ha b hb c hc hab hac hk
    rcases hcase a ha with ⟨ha, hta, hxa⟩ | ⟨ha, hta, hxa⟩ <;>
      rcases hcase b hb with ⟨hb, htb, hxb⟩ | ⟨hb, htb, hxb⟩ <;>
      rcases hcase c hc with ⟨hc, htc, hxc⟩ | ⟨hc, htc, hxc⟩ <;>
      rw [hta, htb] at hab <;> rw [hta, htc] at hac <;> try contradiction
    · exact hBC a ha b hb c hc (by simpa [hxa, hxb] using hk)
    · exact hCB a ha b hb c hc (by simpa [hxa, hxb] using hk)
  · intro a ha b hb c hc hab hbc
    rcases hcase a ha with ⟨_, hta, _⟩ | ⟨_, hta, _⟩ <;>
      rcases hcase b hb with ⟨_, htb, _⟩ | ⟨_, htb, _⟩ <;>
      rcases hcase c hc with ⟨_, htc, _⟩ | ⟨_, htc, _⟩ <;>
      rw [hta, htb] at hab <;> rw [htb, htc] at hbc <;> omega

private structure q101 (a b : q105) (B : Finset q105) : Prop where
  distinct : a ≠ b
  side : ∀ p ∈ B, 0 < q99 a b p
  first : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → q99 p q a ≠ 0
  second : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → q99 p q b ≠ 0
  triples : ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, p ≠ q → q ≠ r → p ≠ r → q99 p q r ≠ 0

private theorem q101.mono {a b : q105} {B C : Finset q105}
    (hB : q101 a b B) (hCB : C ⊆ B) : q101 a b C :=
  ⟨hB.distinct, fun p hp => hB.side p (hCB hp),
    fun p hp q hq => hB.first p (hCB hp) q (hCB hq),
    fun p hp q hq => hB.second p (hCB hp) q (hCB hq),
    fun p hp q hq r hr => hB.triples p (hCB hp) q (hCB hq) r (hCB hr)⟩

private theorem q43 {a b : q105} {B X : Finset q105}
    (hX : q61 X) (hBX : B ⊆ X) (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
    (hside : ∀ p ∈ B, 0 < q99 a b p) : q101 a b B := by
  have hne {p : q105} (hp : p ∈ B) : p ≠ a ∧ p ≠ b := by
    constructor <;> rintro rfl <;> have ht := hside _ hp <;> unfold q99 at ht <;> nlinarith only [ht]
  exact ⟨hab, hside,
    fun p hp q hq hpq => q23 hX (hBX hp) (hBX hq) ha hpq
      (hne hq).1 (hne hp).1,
    fun p hp q hq hpq => q23 hX (hBX hp) (hBX hq) hb hpq
      (hne hq).2 (hne hp).2,
    fun p hp q hq r hr => q23 hX (hBX hp) (hBX hq) (hBX hr)⟩

private noncomputable def q88 (a b p : q105) : ℝ :=
  (q85 a b p).1

private theorem q101.inj {a b : q105} {B : Finset q105} (h : q101 a b B) :
    Set.InjOn (q88 a b) (B : Set q105) :=
  q35 h.distinct h.side h.first

private def q75 (a b : q105) (up : Bool) (B : Finset q105) : Prop :=
  ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, q88 a b p < q88 a b q →
    q88 a b q < q88 a b r → q110 up p q r

private def q57 (a b : q105) (B : Finset q105) : Prop :=
  ∀ p ∈ B, ∀ q ∈ B, q88 a b p < q88 a b q →
    (q85 a b p).2 < (q85 a b q).2

private def q58 (a b : q105) (B : Finset q105) : Prop :=
  ∀ p ∈ B, ∀ q ∈ B, q88 a b p < q88 a b q →
    (q85 a b q).2 < (q85 a b p).2

private theorem q13 {a b : q105} {B : Finset q105} {h w : ℕ}
    (hB : q101 a b B) (hh : 0 < h) (hcard : h * w < B.card) :
    (∃ C ⊆ B, h ≤ C.card ∧ q57 a b C) ∨
      ∃ C ⊆ B, w < C.card ∧ q58 a b C := by
  let R (p q : q105) := q88 a b p < q88 a b q ∧
    (q85 a b p).2 < (q85 a b q).2
  obtain hchain | hanti := q37 B R
    (fun p h => (lt_irrefl _) h.1)
    (fun hpq hqr => ⟨hpq.1.trans hqr.1, hpq.2.trans hqr.2⟩) hh hcard
  · obtain ⟨C, hCB, hc, hC⟩ := hchain
    refine Or.inl ⟨C, hCB, hc, fun p hp q hq hpq => ?_⟩
    rcases hC hp hq (fun e => hpq.ne (congrArg (q88 a b) e)) with hr | hr
    · exact hr.2
    · exact (hpq.not_gt hr.1).elim
  · obtain ⟨C, hCB, hc, hC⟩ := hanti
    refine Or.inr ⟨C, hCB, hc, fun p hp q hq hpq => ?_⟩
    have hne : p ≠ q := fun e => hpq.ne (congrArg (q88 a b) e)
    have hp' := hCB hp
    have hq' := hCB hq
    rcases lt_or_gt_of_ne (q18 hB.distinct (hB.side p hp')
      (hB.side q hq') (hB.second p hp' q hq' hne)) with hr | hr
    · exact (hC hp hq hne ⟨hpq, hr⟩).elim
    · exact hr

private theorem q63 {a b : q105} {B : Finset q105} {up : Bool}
    (hB : q101 a b B) (hturn : q75 a b up B) : q65 B := by
  cases up
  · exact q34 hB.inj hturn
  · refine q34 (key := fun p => -q88 a b p)
      (fun p hp q hq h => hB.inj hp hq (neg_injective h)) ?_
    intro p hp q hq r hr hpq hqr
    rw [q54 p q r, neg_lt_zero]
    exact hturn r hr q hq p hp (neg_lt_neg_iff.mp hqr) (neg_lt_neg_iff.mp hpq)

private theorem q49 {a b : q105} {B : Finset q105}
    (hB : q101 a b B) (s t : ℕ) (hcard : (s + t).choose s < B.card) :
    (∃ C ⊆ B, C.card = s + 2 ∧ q75 a b false C) ∨
      (∃ C ⊆ B, C.card = t + 2 ∧ q75 a b true C) := by
  classical
  let f := q85 a b
  have hfi : Set.InjOn f (B : Set q105) :=
    fun _ hp _ hq h => hB.inj hp hq (congrArg Prod.fst h)
  have hg : q61 (B.image f) :=
    q11 hB.distinct hB.side hB.first hB.triples
  have hcard' : (s + t).choose s < (B.image f).card := by
    rwa [Finset.card_image_of_injOn hfi]
  have liftImage {q117 : Finset q105} (hD : q117 ⊆ B.image f) :
      ∃ C ⊆ B, C.card = q117.card ∧ ∀ p ∈ C, f p ∈ q117 := by
    let C := B.filter fun p => f p ∈ q117
    have hC : C ⊆ B := filter_subset _ _
    have he : C.image f = q117 := by
      ext z
      constructor
      · intro hz
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp hp).2
      · intro hz
        obtain ⟨p, hp, rfl⟩ := mem_image.mp (hD hz)
        exact mem_image_of_mem f (mem_filter.mpr ⟨hp, hz⟩)
    exact ⟨C, hC, by rw [← he, Finset.card_image_of_injOn (hfi.mono hC)],
      fun p hp => (mem_filter.mp hp).2⟩
  rcases q48 s t _ hg hcard' with
    ⟨q117, hD, hd, _, hturn⟩ | ⟨q117, hD, hd, _, hturn⟩
  · obtain ⟨C, hC, hc, him⟩ := liftImage hD
    refine Or.inl ⟨C, hC, hc.trans hd, fun p hp q hq r hr hpq hqr => ?_⟩
    exact (q56 hB.distinct (hB.side p (hC hp)) (hB.side q (hC hq))
      (hB.side r (hC hr))).1.mp (hturn _ (him p hp) _ (him q hq) _ (him r hr) hpq hqr)
  · obtain ⟨C, hC, hc, him⟩ := liftImage hD
    refine Or.inr ⟨C, hC, hc.trans hd, fun p hp q hq r hr hpq hqr => ?_⟩
    exact (q56 hB.distinct (hB.side p (hC hp)) (hB.side q (hC hq))
      (hB.side r (hC hr))).2.mp (hturn _ (him p hp) _ (him q hq) _ (him r hr) hpq hqr)

private theorem q24 {a b : q105} {B : Finset q105} {m : ℕ}
    (hB : q101 a b B) (hcard : 2 ^ m < B.card) :
    ∃ C ⊆ B, ∃ q117 ⊆ B, q75 a b true C ∧ q75 a b false q117 ∧
      m < C.card + q117.card := by
  classical
  have largest (up : Bool) :
      ∃ C ⊆ B, q75 a b up C ∧
        ∀ Y ⊆ B, q75 a b up Y → Y.card ≤ C.card := by
    let F := B.powerset.filter (q75 a b up)
    have hF : F.Nonempty := ⟨∅, by simp [F, q75]⟩
    obtain ⟨C, hC, hc⟩ := Finset.exists_max_image F Finset.card hF
    exact ⟨C, mem_powerset.mp (mem_filter.mp hC).1, (mem_filter.mp hC).2,
      fun Y hY hy => hc Y (mem_filter.mpr ⟨mem_powerset.mpr hY, hy⟩)⟩
  obtain ⟨C, hC, hc, hmaxC⟩ := largest true
  obtain ⟨q117, hD, hd, hmaxD⟩ := largest false
  refine ⟨C, hC, q117, hD, hc, hd, lt_of_not_ge fun h => ?_⟩
  let s := q117.card - 1
  let t := C.card - 1
  have hst : s + t ≤ m := by dsimp [s, t]; omega
  have hchoose := (Nat.choose_le_two_pow (s + t) s).trans
    (Nat.pow_le_pow_right (by decide) hst)
  rcases q49 hB s t (hchoose.trans_lt hcard) with
    ⟨Y, hY, hy, hturn⟩ | ⟨Y, hY, hy, hturn⟩
  · have hbound := hmaxD Y hY hturn
    dsimp [s] at hy
    omega
  · have hbound := hmaxC Y hY hturn
    dsimp [t] at hy
    omega

private theorem q36 {a b p q : q105} {B : Finset q105}
    (hB : q101 a b B) (hp : p ∈ B) (hq : q ∈ B)
    (h : q88 a b p < q88 a b q) : q99 p q a < 0 :=
  (q45 hB.distinct (hB.side p hp) (hB.side q hq)).mp h

private theorem q25 {a b p q : q105} {B : Finset q105}
    (hB : q101 a b B) (hmono : q57 a b B) (hp : p ∈ B) (hq : q ∈ B)
    (h : q88 a b p < q88 a b q) : 0 < q99 p q b :=
  (q46 hB.distinct (hB.side p hp) (hB.side q hq)).mp (hmono p hp q hq h)

private theorem q26 {a b p q : q105} {B : Finset q105}
    (hB : q101 a b B) (hanti : q58 a b B) (hp : p ∈ B) (hq : q ∈ B)
    (h : q88 a b p < q88 a b q) : q99 p q b < 0 := by
  rw [q73 p q b, neg_lt_zero]
  exact (q46 hB.distinct (hB.side q hq) (hB.side p hp)).mp (hanti p hp q hq h)

/-- A positive-q110 chain in a pocket and a negative-q110 chain in its clockwise successor
join to form a convex set. The anchor pairs span the adjacent pockets. -/
private theorem q6 {a b c d : q105} {B C : Finset q105}
    (hB : q101 a b B) (hC : q101 c d C) (hdisj : Disjoint B C)
    (hmB : q57 a b B) (hmC : q57 c d C)
    (htB : q75 a b true B) (htC : q75 c d false C)
    (hBC : ∀ p ∈ B, ∀ r ∈ C, 0 < q99 p a r ∧ q99 p r b < 0)
    (hCB : ∀ p ∈ C, ∀ r ∈ B, q99 p c r < 0 ∧ 0 < q99 p r d) :
    q65 (B ∪ C) := by
  refine q5 (keyB := fun p => -q88 a b p)
    (keyC := q88 c d) hdisj (fun p hp q hq he => hB.inj hp hq (neg_injective he))
    hC.inj ?_ htC ?_ ?_
  · intro p hp q hq r hr hpq hqr
    rw [q54 p q r, neg_lt_zero]
    exact htB r hr q hq p hp (neg_lt_neg_iff.mp hqr) (neg_lt_neg_iff.mp hpq)
  · intro p hp q hq r hr hpq
    have hqp := neg_lt_neg_iff.mp hpq
    obtain ⟨h₁, h₂⟩ := hBC q hq r hr
    rw [q73 p q r, neg_lt_zero]
    apply q10 (a := a) (b := b) (by rw [q66 q a b]; exact hB.side q hq) h₁ h₂
    · exact q36 hB hq hp hqp
    · exact q25 hB hmB hq hp hqp
  · intro p hp q hq r hr hpq
    obtain ⟨h₁, h₂⟩ := hCB p hp r hr
    apply q15 (a := c) (b := d) (by rw [q66 p c d]; exact hC.side p hp) h₁ h₂
    · exact q36 hC hp hq hpq
    · exact q25 hC hmC hp hq hpq

/-- Outward-facing caps from separated pockets can be joined in their pocket order. -/
private theorem q7 (s : Finset ℕ) (B : ℕ → Finset q105)
    (a b : ℕ → q105)
    (hpocket : ∀ i ∈ s, q101 (a i) (b i) (B i))
    (hanti : ∀ i ∈ s, q58 (a i) (b i) (B i))
    (hturn : ∀ i ∈ s, q75 (a i) (b i) false (B i))
    (hsec : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ∀ p ∈ B i, ∀ r ∈ B j, 0 < q99 p (a i) r ∧ 0 < q99 p r (b i))
    (hthree : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i < j → j < k →
      ∀ p ∈ B i, ∀ q ∈ B j, ∀ r ∈ B k, q99 p q r < 0) :
    q65 (s.biUnion B) := by
  classical
  have hc (p : q105) (hp : p ∈ s.biUnion B) : ∃ i ∈ s, p ∈ B i := mem_biUnion.mp hp
  let tag (p : q105) := if hp : p ∈ s.biUnion B then (hc p hp).choose else 0
  let key (p : q105) := q88 (a (tag p)) (b (tag p)) p
  have htag {p : q105} (hp : p ∈ s.biUnion B) : tag p ∈ s ∧ p ∈ B (tag p) := by
    simpa only [tag, dif_pos hp] using (hc p hp).choose_spec
  refine q1 (tag := tag) (key := key) ?_ ?_ ?_ ?_
  · intro p hp q hq he
    have ht : tag p = tag q := congrArg (fun w => (ofLex w).1) he
    have hk : key p = key q := congrArg (fun w => (ofLex w).2) he
    exact (hpocket _ (htag hp).1).inj (htag hp).2 (ht ▸ (htag hq).2)
      (by simpa only [key, ← ht] using hk)
  · intro p hp q hq r hr he₁ he₂ hpq hqr
    have her : tag p = tag r := he₁.trans he₂
    apply hturn _ (htag hp).1 p (htag hp).2 q (he₁ ▸ (htag hq).2)
      r (her ▸ (htag hr).2)
    · simpa only [key, ← he₁] using hpq
    · simpa only [key, ← he₁, ← her] using hqr
  · intro p hp q hq r hr he hne hk
    have hh := hpocket _ (htag hp).1
    have hq' : q ∈ B (tag p) := he ▸ (htag hq).2
    have hk' : q88 (a (tag p)) (b (tag p)) p < q88 (a (tag p)) (b (tag p)) q := by
      simpa only [key, ← he] using hk
    obtain ⟨h₁, h₂⟩ := hsec _ (htag hp).1 _ (htag hr).1 hne p (htag hp).2 r (htag hr).2
    apply q32 (by rw [q66 p (a (tag p)) (b (tag p))]; exact hh.side p (htag hp).2) h₁ h₂
    · exact q36 hh (htag hp).2 hq' hk'
    · exact q26 hh (hanti _ (htag hp).1) (htag hp).2 hq' hk'
  · intro p hp q hq r hr hpq hqr
    exact hthree _ (htag hp).1 _ (htag hq).1 _ (htag hr).1 hpq hqr
      p (htag hp).2 q (htag hq).2 r (htag hr).2

private theorem q27 {X : Finset q105} {k d n : ℕ}
    (a b : ℕ → q105) (B : ℕ → Finset q105)
    (hsub : ∀ i ≤ k, B i ⊆ X)
    (hpocket : ∀ i ≤ k, q101 (a i) (b i) (B i))
    (hmono : ∀ i ≤ k, q57 (a i) (b i) (B i))
    (hlarge : ∀ i ≤ k, 2 ^ (n + d) < (B i).card)
    (hdisj : ∀ i < k, Disjoint (B i) (B (i + 1)))
    (hforward : ∀ i < k, ∀ p ∈ B i, ∀ r ∈ B (i + 1),
      0 < q99 p (a i) r ∧ q99 p r (b i) < 0)
    (hback : ∀ i < k, ∀ p ∈ B (i + 1), ∀ r ∈ B i,
      q99 p (a (i + 1)) r < 0 ∧ 0 < q99 p r (b (i + 1)))
    (hlen : n ≤ k * (d + 1)) :
    ∃ Y ⊆ X, Y.card = n ∧ q65 Y := by
  classical
  by_contra hn
  have hchoices (i : ℕ) :
      ∃ C q117 : Finset q105, i ≤ k →
        C ⊆ B i ∧ q117 ⊆ B i ∧ q75 (a i) (b i) true C ∧
          q75 (a i) (b i) false q117 ∧ n + d ≤ C.card + q117.card := by
    by_cases hi : i ≤ k
    · obtain ⟨C, hC, q117, hD, hc, hd, hsum⟩ :=
        q24 (hpocket i hi) (hlarge i hi)
      exact ⟨C, q117, fun _ => ⟨hC, hD, hc, hd, hsum.le⟩⟩
    · exact ⟨∅, ∅, fun h => (hi h).elim⟩
  choose C q117 hCD using hchoices
  have hcsmall (i : ℕ) (hi : i ≤ k) : (C i).card < n := by
    obtain ⟨hC, _, hc, _, _⟩ := hCD i hi
    exact lt_of_not_ge fun h => hn
      (q41 (hC.trans (hsub i hi)) (q63 ((hpocket i hi).mono hC) hc) h)
  have hpairs (i : ℕ) (hi : i < k) : (C i).card + (q117 (i + 1)).card < n := by
    have hi' : i + 1 ≤ k := by omega
    obtain ⟨hC, _, hc, _, _⟩ := hCD i hi.le
    obtain ⟨_, hD, _, hd, _⟩ := hCD (i + 1) hi'
    have hsep : Disjoint (C i) (q117 (i + 1)) := (hdisj i hi).mono hC hD
    have hconv := q6
      ((hpocket i hi.le).mono hC) ((hpocket (i + 1) hi').mono hD) hsep
      (fun p hp q hq => hmono i hi.le p (hC hp) q (hC hq))
      (fun p hp q hq => hmono (i + 1) hi' p (hD hp) q (hD hq)) hc hd
      (fun p hp r hr => hforward i hi p (hC hp) r (hD hr))
      (fun p hp r hr => hback i hi p (hD hp) r (hC hr))
    have hsub' : C i ∪ q117 (i + 1) ⊆ X := union_subset (hC.trans (hsub i hi.le))
      (hD.trans (hsub (i + 1) hi'))
    refine lt_of_not_ge fun h => hn (q41 hsub' hconv ?_)
    rwa [Finset.card_union_of_disjoint hsep]
  have hgrow := q33 (a := fun i => (C i).card) (b := fun i => (q117 i).card)
    (fun i hi => (hCD i hi).2.2.2.2) hpairs
  have hsmall := hcsmall k le_rfl
  omega

private theorem q9 {X B : Finset q105} {a b : q105} {s n : ℕ}
    (hBX : B ⊆ X) (hB : q101 a b B) (hanti : q58 a b B)
    (hcard : (s + n).choose s < B.card) :
    (∃ C ⊆ B, C.card = s + 2 ∧ q75 a b false C ∧ q58 a b C) ∨
      ∃ Y ⊆ X, Y.card = n ∧ q65 Y := by
  rcases q49 hB s n hcard with ⟨C, hC, hc, ht⟩ | ⟨C, hC, hc, ht⟩
  · exact Or.inl ⟨C, hC, hc, ht, fun p hp q hq => hanti p (hC hp) q (hC hq)⟩
  · exact Or.inr (q41 (hC.trans hBX) (q63 (hB.mono hC) ht) (by omega))

private theorem q2 {X : Finset q105} {n : ℕ}
    (s : Finset ℕ) (B : ℕ → Finset q105) (a b : ℕ → q105)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j))
    (hsub : ∀ i ∈ s, B i ⊆ X)
    (hpocket : ∀ i ∈ s, q101 (a i) (b i) (B i))
    (hanti : ∀ i ∈ s, q58 (a i) (b i) (B i))
    (hturn : ∀ i ∈ s, q75 (a i) (b i) false (B i))
    (hsec : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ∀ p ∈ B i, ∀ r ∈ B j, 0 < q99 p (a i) r ∧ 0 < q99 p r (b i))
    (hthree : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i < j → j < k →
      ∀ p ∈ B i, ∀ q ∈ B j, ∀ r ∈ B k, q99 p q r < 0)
    (hcard : n ≤ ∑ i ∈ s, (B i).card) :
    ∃ Y ⊆ X, Y.card = n ∧ q65 Y := by
  classical
  refine q41 (Y := s.biUnion B) ?_
    (q7 s B a b hpocket hanti hturn hsec hthree) ?_
  · intro p hp
    obtain ⟨i, hi, hip⟩ := mem_biUnion.mp hp
    exact hsub i hi hip
  · rwa [Finset.card_biUnion (fun i hi j hj h => hdisj i hi j hj h)]

/-- Evaluate the binomial sum at an auxiliary positive weight to bound one coefficient. -/
private theorem q19 (s n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((s + n).choose s : ℝ) * x ^ s ≤ (1 + x) ^ (s + n) := by
  rw [add_comm (1 : ℝ) x, add_pow]
  have h := Finset.single_le_sum
    (f := fun j => x ^ j * (1 : ℝ) ^ (s + n - j) * ((s + n).choose j : ℝ))
    (fun j _ => by positivity) (Finset.mem_range.mpr (show s < s + n + 1 by omega))
  simpa [mul_comm] using h

private theorem q28 {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, 0 < T ∧ ∀ n : ℕ,
      ((n / T + n).choose (n / T) : ℝ) ≤ (2 : ℝ) ^ (δ * n) := by
  have base : (1 : ℝ) < 2 := by norm_num
  have hbase : (0 : ℝ) < 2 := by norm_num
  let x := min ((2 : ℝ) ^ (δ / 4) - 1) 1
  have hx : 0 < x := lt_min (sub_pos.mpr (Real.one_lt_rpow base (by linarith))) zero_lt_one
  have hupper : 1 + x ≤ (2 : ℝ) ^ (δ / 4) := by
    have h := min_le_left ((2 : ℝ) ^ (δ / 4) - 1) 1
    dsimp [x]
    linarith only [h]
  let y := Real.logb 2 x⁻¹
  obtain ⟨T, hT⟩ := exists_nat_gt (max (y / (δ / 2)) 1)
  have hTpos : 0 < T := by
    have h : (1 : ℝ) < T := (le_max_right _ _).trans_lt hT
    exact_mod_cast (zero_lt_one.trans h)
  have hy : y ≤ (δ / 2) * (T : ℝ) := by
    have h : y / (δ / 2) < (T : ℝ) := (le_max_left _ _).trans_lt hT
    linarith only [(div_lt_iff₀ (show 0 < δ / 2 by linarith)).mp h]
  refine ⟨T, hTpos, fun n => ?_⟩
  let s := n / T
  change ((s + n).choose s : ℝ) ≤ _
  have hs : s ≤ n := Nat.div_le_self _ _
  have hsmul : (s : ℝ) * (T : ℝ) ≤ n := by
    exact_mod_cast (Nat.div_mul_le_self n T)
  have hterm₁ : (1 + x) ^ (s + n) ≤ (2 : ℝ) ^ ((δ / 2) * n) := by
    calc
      (1 + x) ^ (s + n) ≤ ((2 : ℝ) ^ (δ / 4)) ^ (s + n) :=
        pow_le_pow_left₀ (by positivity) hupper _
      _ = (2 : ℝ) ^ ((δ / 4) * (↑(s + n) : ℝ)) :=
        (Real.rpow_mul_natCast hbase.le _ _).symm
      _ ≤ (2 : ℝ) ^ ((δ / 2) * n) := by
        apply Real.rpow_le_rpow_of_exponent_le base.le
        have hs' : (s : ℝ) ≤ n := by exact_mod_cast hs
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_left hs' hδ.le]
  have hterm₂ : (x⁻¹) ^ s ≤ (2 : ℝ) ^ ((δ / 2) * n) := by
    have hxy : (2 : ℝ) ^ y = x⁻¹ :=
      Real.rpow_logb hbase base.ne' (inv_pos.mpr hx)
    rw [← hxy, ← Real.rpow_mul_natCast hbase.le]
    apply Real.rpow_le_rpow_of_exponent_le base.le
    calc
      y * (s : ℝ) ≤ (δ / 2 * (T : ℝ)) * (s : ℝ) :=
        mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg s)
      _ = δ / 2 * ((s : ℝ) * (T : ℝ)) := by ring
      _ ≤ δ / 2 * n := mul_le_mul_of_nonneg_left hsmul (by linarith)
  have hw := q19 s n hx.le
  calc
    ((s + n).choose s : ℝ) = (((s + n).choose s : ℝ) * x ^ s) * (x⁻¹) ^ s := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hx.ne', one_pow, mul_one]
    _ ≤ (1 + x) ^ (s + n) * (x⁻¹) ^ s :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ ≤ (2 : ℝ) ^ ((δ / 2) * n) * (2 : ℝ) ^ ((δ / 2) * n) :=
      mul_le_mul hterm₁ hterm₂ (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (δ * n) := by rw [← Real.rpow_add hbase]; congr 1; ring

private structure q72 (X : Finset q105) (k : ℕ) where
  left : ℕ → q105
  right : ℕ → q105
  part : ℕ → Finset q105
  subset : ∀ i < k, part i ⊆ X
  pocket : ∀ i < k, q101 (left i) (right i) (part i)
  disjoint : ∀ i < k, ∀ j < k, i ≠ j → Disjoint (part i) (part j)
  following : ∀ i, i + 1 < k → ∀ p ∈ part i, ∀ r ∈ part (i + 1),
    0 < q99 p (left i) r ∧ q99 p r (right i) < 0
  preceding : ∀ i, i + 1 < k → ∀ p ∈ part (i + 1), ∀ r ∈ part i,
    q99 p (left (i + 1)) r < 0 ∧ 0 < q99 p r (right (i + 1))
  sector : ∀ i < k, ∀ j < k, (i + 1 < j ∨ j + 1 < i) →
    ∀ p ∈ part i, ∀ r ∈ part j, 0 < q99 p (left i) r ∧ 0 < q99 p r (right i)
  clockwise : ∀ i j l, i < j → j < l → l < k →
    ∀ p ∈ part i, ∀ q ∈ part j, ∀ r ∈ part l, q99 p q r < 0

private theorem q50 {X : Finset q105} {L k : ℕ}
    (hX : q61 X) {S : ℕ → Finset q105}
    (hS : (∀ i < 2 * k + 6, S i ⊆ X ∧ L < (S i).card) ∧
      (∀ i < 2 * k + 6, ∀ j < 2 * k + 6, i ≠ j → Disjoint (S i) (S j)) ∧
      ∀ i j l, i < j → j < l → l < 2 * k + 6 →
        ∀ p ∈ S i, ∀ q ∈ S j, ∀ r ∈ S l, q99 p q r < 0) :
    ∃ P : q72 X k, ∀ i < k, L < (P.part i).card := by
  obtain ⟨hsub, hdis, hcw⟩ := hS
  have hne : ∀ n, ∃ g : q105, n < 2 * k + 6 → g ∈ S n := by
    intro n
    by_cases hn : n < 2 * k + 6
    · obtain ⟨g, hg⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le L) (hsub n hn).2)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨(0, 0), fun h => (hn h).elim⟩
  choose g hg using hne
  have cw : ∀ {i j l : ℕ} {p q r : q105}, p ∈ S i → q ∈ S j → r ∈ S l →
      i < j → j < l → l < 2 * k + 6 → q99 p q r < 0 :=
    fun hp hq hr hij hjl hl => hcw _ _ _ hij hjl hl _ hp _ hq _ hr
  refine ⟨⟨fun i => g (2 * i + 1), fun i => g (2 * i + 7), fun i => S (2 * i + 4),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    exact (hsub _ (by omega)).1
  · intro i hi
    have hl := hg (2 * i + 1) (by omega)
    have hr := hg (2 * i + 7) (by omega)
    have hside : ∀ p ∈ S (2 * i + 4), 0 < q99 (g (2 * i + 1)) (g (2 * i + 7)) p := by
      intro p hp
      have h := cw hl hp hr (by omega) (by omega) (by omega)
      rw [q44]
      linarith
    have hab : g (2 * i + 1) ≠ g (2 * i + 7) := by
      intro he
      obtain ⟨p, hp⟩ := Finset.card_pos.mp
        (lt_of_le_of_lt (Nat.zero_le L) (hsub (2 * i + 4) (by omega)).2)
      have h := hside p hp
      rw [he, q99] at h
      ring_nf at h
      exact lt_irrefl _ h
    exact q43 hX (hsub _ (by omega)).1 ((hsub _ (by omega)).1 hl)
      ((hsub _ (by omega)).1 hr) hab hside
  · intro i hi j hj hij
    exact hdis _ (by omega) _ (by omega) (by omega)
  · intro i hi p hp r hr
    have hl := hg (2 * i + 1) (by omega)
    have hR := hg (2 * i + 7) (by omega)
    constructor
    · have h := cw hl hp hr (by omega) (by omega) (by omega)
      rw [q73]
      linarith
    · exact cw hp hr hR (by omega) (by omega) (by omega)
  · intro i hi p hp r hr
    have hl := hg (2 * (i + 1) + 1) (by omega)
    have hR := hg (2 * (i + 1) + 7) (by omega)
    constructor
    · rw [q66]
      exact cw hl hr hp (by omega) (by omega) (by omega)
    · have h := cw hr hp hR (by omega) (by omega) (by omega)
      rw [q73]
      linarith
  · intro i hi j hj hij p hp r hr
    have hl := hg (2 * i + 1) (by omega)
    have hR := hg (2 * i + 7) (by omega)
    rcases hij with hij | hij
    · constructor
      · have h := cw hl hp hr (by omega) (by omega) (by omega)
        rw [q73]
        linarith
      · have h := cw hp hR hr (by omega) (by omega) (by omega)
        rw [q44]
        linarith
    · constructor
      · have h := cw hr hl hp (by omega) (by omega) (by omega)
        rw [q54]
        linarith
      · have h := cw hr hp hR (by omega) (by omega) (by omega)
        rw [q73]
        linarith
  · intro i j l hij hjl hl p hp q hq r hr
    exact cw hp hq hr (by omega) (by omega) (by omega)
  · intro i hi
    exact (hsub _ (by omega)).2

/-- A block of consecutive chain pockets forces a join. In the other case, choose an
outward cap from each block, leaving one unused pocket between blocks. -/
private theorem q20 {X : Finset q105} {T R s n d : ℕ}
    (P : q72 X (T * (R + 2))) (hr : n ≤ R * (d + 1))
    (ht : n ≤ T * (s + 2))
    (hbig : ∀ i < T * (R + 2), (2 ^ (n + d) + 1) * (s + n).choose s < (P.part i).card) :
    ∃ Y ⊆ X, Y.card = n ∧ q65 Y := by
  classical
  by_contra hn
  let M (i : ℕ) := ∃ B ⊆ P.part i, 2 ^ (n + d) < B.card ∧ q57 (P.left i) (P.right i) B
  let A (i : ℕ) := ∃ B ⊆ P.part i, B.card = s + 2 ∧
    q75 (P.left i) (P.right i) false B ∧ q58 (P.left i) (P.right i) B
  let base (j : ℕ) := j * (R + 2)
  have hidx {j i : ℕ} (hj : j < T) (hi : i ≤ R) : base j + i < T * (R + 2) := by
    have h := Nat.mul_le_mul_right (R + 2) (show j + 1 ≤ T by omega)
    rw [Nat.add_mul, one_mul] at h
    change j * (R + 2) + i < _
    omega
  have hlocal (i : ℕ) (hi : i < T * (R + 2)) : M i ∨ A i := by
    rcases q13 (P.pocket i hi) (Nat.succ_pos (2 ^ (n + d)))
      (hbig i hi) with h | ⟨B, hB, hc, hm⟩
    · obtain ⟨B, hB, hc, hm⟩ := h
      exact Or.inl ⟨B, hB, by omega, hm⟩
    · rcases q9 (hB.trans (P.subset i hi)) ((P.pocket i hi).mono hB) hm hc
        with ⟨C, hC, hcc, hct, hca⟩ | h
      · exact Or.inr ⟨C, hC.trans hB, hcc, hct, hca⟩
      · exact (hn h).elim
  have runImpossible (j : ℕ) (hj : j < T) : ¬ ∀ i ≤ R, M (base j + i) := by
    intro hall
    have hx (i : ℕ) : ∃ B : Finset q105, i ≤ R →
        B ⊆ P.part (base j + i) ∧ 2 ^ (n + d) < B.card ∧
          q57 (P.left (base j + i)) (P.right (base j + i)) B := by
      by_cases hi : i ≤ R
      · obtain ⟨B, hB, hc, hm⟩ := hall i hi
        exact ⟨B, fun _ => ⟨hB, hc, hm⟩⟩
      · exact ⟨∅, fun h => (hi h).elim⟩
    choose B hB using hx
    apply hn
    refine q27 (fun i => P.left (base j + i)) (fun i => P.right (base j + i))
      B (fun i hi => (hB i hi).1.trans (P.subset _ (hidx hj hi)))
      (fun i hi => (P.pocket _ (hidx hj hi)).mono (hB i hi).1)
      (fun i hi => (hB i hi).2.2) (fun i hi => (hB i hi).2.1) ?_ ?_ ?_ hr
    · intro i hi
      exact (P.disjoint _ (hidx hj hi.le) _ (hidx hj (show i + 1 ≤ R by omega))
        (by omega)).mono (hB i hi.le).1 (hB (i + 1) (by omega)).1
    · intro i hi p hp r hr'
      exact P.following (base j + i) (by simpa only [Nat.add_assoc] using hidx hj (show i + 1 ≤ R by omega)) p ((hB i hi.le).1 hp)
        r ((hB (i + 1) (by omega)).1 hr')
    · intro i hi p hp r hr'
      exact P.preceding (base j + i) (by simpa only [Nat.add_assoc] using hidx hj (show i + 1 ≤ R by omega)) p ((hB (i + 1) (by omega)).1 hp)
        r ((hB i hi.le).1 hr')
  have hchoose (j : ℕ) : ∃ i : ℕ, ∃ B : Finset q105, j < T →
      i ≤ R ∧ B ⊆ P.part (base j + i) ∧ B.card = s + 2 ∧
        q75 (P.left (base j + i)) (P.right (base j + i)) false B ∧
        q58 (P.left (base j + i)) (P.right (base j + i)) B := by
    by_cases hj : j < T
    · obtain ⟨i, hi, hni⟩ := not_forall.mp (runImpossible j hj) |>.imp fun _ h => Classical.not_imp.mp h
      rcases hlocal _ (hidx hj hi) with hm | ⟨B, hB, hc, ht, ha⟩
      · exact (hni hm).elim
      · exact ⟨i, B, fun _ => ⟨hi, hB, hc, ht, ha⟩⟩
    · exact ⟨0, ∅, fun h => (hj h).elim⟩
  choose offset B hB using hchoose
  let f (i : ℕ) := base i + offset i
  have hf {i : ℕ} (hi : i < T) : f i < T * (R + 2) := hidx hi (hB i hi).1
  have hsep {i j : ℕ} (hi : i < T) (hij : i < j) : f i + 1 < f j := by
    have h := Nat.mul_le_mul_right (R + 2) (show i + 1 ≤ j by omega)
    rw [Nat.add_mul, one_mul] at h
    have hi' := (hB i hi).1
    dsimp [f, base]
    omega
  apply hn
  refine q2 (range T) B (fun i => P.left (f i))
    (fun i => P.right (f i)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi j hj hne
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have h' : f i ≠ f j := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact (lt_of_le_of_lt (Nat.le_succ _) (hsep hi' h)).ne
      · exact (lt_of_le_of_lt (Nat.le_succ _) (hsep hj' h)).ne'
    exact (P.disjoint _ (hf hi') _ (hf hj') h').mono (hB i hi').2.1 (hB j hj').2.1
  · intro i hi
    have hi' := mem_range.mp hi
    exact (hB i hi').2.1.trans (P.subset _ (hf hi'))
  · intro i hi
    have hi' := mem_range.mp hi
    exact (P.pocket _ (hf hi')).mono (hB i hi').2.1
  · exact fun i hi => (hB i (mem_range.mp hi)).2.2.2.2
  · exact fun i hi => (hB i (mem_range.mp hi)).2.2.2.1
  · intro i hi j hj hne p hp r hr'
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have h : f i + 1 < f j ∨ f j + 1 < f i :=
      (lt_or_gt_of_ne hne).imp (hsep hi') (hsep hj')
    exact P.sector _ (hf hi') _ (hf hj') h p ((hB i hi').2.1 hp) r ((hB j hj').2.1 hr')
  · intro i hi j hj l hl hij hjl p hp q hq r hr'
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hl' := mem_range.mp hl
    exact P.clockwise _ _ _ (lt_of_le_of_lt (Nat.le_succ _) (hsep hi' hij))
      (lt_of_le_of_lt (Nat.le_succ _) (hsep hj' hjl)) (hf hl')
      p ((hB i hi').2.1 hp) q ((hB j hj').2.1 hq) r ((hB l hl').2.1 hr')
  · calc
      n ≤ T * (s + 2) := ht
      _ = ∑ i ∈ range T, (s + 2) := by simp
      _ = ∑ i ∈ range T, (B i).card :=
        Finset.sum_congr rfl fun i hi => (hB i (mem_range.mp hi)).2.2.1.symm

private def q111 (up : Bool) : ℝ := if up then 1 else -1

private def q89 (up : Bool) (a b c : q105) : ℝ := q111 up * q99 a b c

private def q112 (up : Bool) (p : q105) : q105 := (p.1, -(q111 up) * p.2)

private theorem q90 (up : Bool) (p : q105) : q112 up (q112 up p) = p := by
  cases up <;> ext <;> simp [q112, q111]

private theorem q59 (up : Bool) : Function.Injective (q112 up) :=
  Function.LeftInverse.injective (q90 up)

private theorem q92 (up : Bool) (a b c : q105) :
    q99 (q112 up a) (q112 up b) (q112 up c) = -q89 up a b c := by
  unfold q89 q99 q112
  dsimp only
  ring

private theorem q38 {up : Bool} {a b p q r : q105}
    (hab : a.1 < b.1) (hpq : p.1 < q.1) (hqr : q.1 < r.1)
    (hp : 0 < q89 up p a b) (hq : 0 < q89 up a q b)
    (hr : 0 < q89 up a b r) : 0 < q89 up p q r := by
  have hid : (b.1 - a.1) * q89 up p q r =
      (r.1 - q.1) * q89 up p a b + (r.1 - p.1) * q89 up a q b +
        (q.1 - p.1) * q89 up a b r := by
    unfold q89 q99
    ring
  apply (mul_pos_iff_of_pos_left (sub_pos.mpr hab)).mp
  rw [hid]
  exact add_pos (add_pos (mul_pos (sub_pos.mpr hqr) hp)
    (mul_pos (sub_pos.mpr (hpq.trans hqr)) hq)) (mul_pos (sub_pos.mpr hpq) hr)

private theorem q53 {up : Bool} {X Y : Finset q105} {n : ℕ}
    (hYX : Y ⊆ X.image (q112 up)) (hcard : Y.card = n)
    (hY : q65 Y) : ∃ Z ⊆ X, Z.card = n ∧ q65 Z := by
  classical
  refine ⟨Y.image (q112 up), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
    obtain ⟨z, hz, hzp⟩ := mem_image.mp (hYX hp')
    have he : q112 up p' = z := by rw [← hzp, q90]
    rwa [he]
  · rwa [card_image_of_injective _ (q59 up)]
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
    obtain ⟨u, v, huv⟩ := hY p' hp'
    refine ⟨u, v * -(q111 up), fun q hq hqp => ?_⟩
    obtain ⟨q', hq', rfl⟩ := mem_image.mp hq
    have h := huv q' hq' (fun he => hqp (congrArg (q112 up) he))
    have he (r : q105) : u * (q112 up r).1 + (v * -(q111 up)) * (q112 up r).2 =
        u * r.1 + v * r.2 := by
      rw [mul_assoc]
      change u * (q112 up (q112 up r)).1 + v * (q112 up (q112 up r)).2 = _
      simp only [q90]
    simpa only [he] using h

private theorem q21 (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (X : Finset q105) (F : ℕ → Finset q105),
        q61 X →
        (∀ i < k, F i ⊆ X ∧ (2 : ℝ) ^ ((1 + ε) * n) < (F i).card) →
        (∀ i < k, ∀ j < k, i ≠ j → Disjoint (F i) (F j)) →
        (∀ i j l, i < j → j < l → l < k →
          ∀ p ∈ F i, ∀ q ∈ F j, ∀ r ∈ F l, q99 p q r < 0) →
        ∃ Y ⊆ X, Y.card = n ∧ q65 Y := by
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨T, hT, hbin⟩ := q28 hη
  obtain ⟨R, hR⟩ := exists_nat_ge (1 / η)
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / η)
  refine ⟨2 * (T * (R + 2)) + 6, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop K] with n hn
  intro X F hX hlarge hdis hcw
  let d := ⌊η * (n : ℝ)⌋₊
  let s := n / T
  let L := (2 ^ (n + d) + 1) * (s + n).choose s
  have hηn : 0 ≤ η * (n : ℝ) := by positivity
  have hd : (d : ℝ) ≤ η * n := Nat.floor_le hηn
  have hd' : η * (n : ℝ) < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr : n ≤ R * (d + 1) := by
    have hR' : 1 ≤ (R : ℝ) * η := (div_le_iff₀ hη).mp hR
    have h₁ := mul_le_mul_of_nonneg_right hR' (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have h₂ := mul_le_mul_of_nonneg_left hd'.le (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
    have h₃ : (n : ℝ) ≤ (R : ℝ) * ((d : ℝ) + 1) := by nlinarith only [h₁, h₂]
    exact_mod_cast h₃
  have ht : n ≤ T * (s + 2) := by
    have hn' := Nat.mod_add_div n T
    have hm := Nat.mod_lt n hT
    rw [Nat.mul_add]
    change n ≤ T * (n / T) + T * 2
    omega
  have hb : (1 : ℝ) ≤ 2 := by norm_num
  have hpow (m : ℕ) : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    norm_num
  have hfirst : ((2 ^ (n + d) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 + η) * n + 1) := by
    have h₁ : 2 ^ (n + d) + 1 ≤ (2 : ℕ) ^ (n + d + 1) := by
      rw [pow_succ]
      have hp : 0 < (2 : ℕ) ^ (n + d) := by positivity
      omega
    have hh : ((2 ^ (n + d) + 1 : ℕ) : ℝ) ≤ ((2 ^ (n + d + 1) : ℕ) : ℝ) := by
      exact_mod_cast h₁
    refine hh.trans ?_
    rw [hpow]
    apply Real.rpow_le_rpow_of_exponent_le hb
    push_cast
    nlinarith only [hd]
  have hL : (L : ℝ) ≤ (2 : ℝ) ^ ((1 + 2 * η) * n + 1) := by
    dsimp only [L]
    rw [Nat.cast_mul]
    calc
      _ ≤ (2 : ℝ) ^ ((1 + η) * n + 1) * (2 : ℝ) ^ (η * n) :=
        mul_le_mul hfirst (hbin n) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hn' : (K : ℝ) ≤ n := by exact_mod_cast hn
  have hone := (div_le_iff₀ hη).mp (hK.trans hn')
  have hL' : (L : ℝ) ≤ (2 : ℝ) ^ ((1 + ε) * n) := by
    refine hL.trans (Real.rpow_le_rpow_of_exponent_le hb ?_)
    have hεeq : ε = 4 * η := by dsimp [η]; ring
    rw [hεeq]
    nlinarith only [hone, hηn]
  have hF : ∀ i < 2 * (T * (R + 2)) + 6, F i ⊆ X ∧ L < (F i).card := by
    intro i hi
    refine ⟨(hlarge i hi).1, ?_⟩
    exact_mod_cast hL'.trans_lt (hlarge i hi).2
  obtain ⟨P, hP⟩ := q50 hX (S := F) ⟨hF, hdis, hcw⟩
  exact q20 P hr ht hP

private theorem region_step : OMA.R_Erdos107_variants_su_bound_R1_H1_R1.H2 := by
  classical
  intro ε hε _
  obtain ⟨k, hk, hev⟩ := q21 ε hε
  refine ⟨k, hk, ?_⟩
  filter_upwards [hev] with n hn
  intro _ X hinj hgen up a _ hmono _ hgap
  choose T hTX hTbig hTgeom using hgap
  let F (i : ℕ) : Finset q105 := if hi : i < k then (T ⟨i, hi⟩).image (q112 up) else ∅
  have hF (i : ℕ) (hi : i < k) : F i = (T ⟨i, hi⟩).image (q112 up) := dif_pos hi
  have hsep {i j : Fin k} (hij : i < j) {p q : q105} (hp : p ∈ T i) (hq : q ∈ T j) :
      p.1 < q.1 := by
    have ha : (⟨i.val + 1, by omega⟩ : Fin (k + 1)) ≤ ⟨j.val, by omega⟩ :=
      Fin.le_def.mpr (by have := Fin.lt_def.mp hij; dsimp; omega)
    exact (hTgeom i p hp).2.1.trans_le ((hmono.monotone ha).trans (hTgeom j q hq).1.le)
  have hturn (i : Fin k) {p : q105} (hp : p ∈ T i) (j l : Fin (k + 1)) (hjl : j < l) :
      if l.val ≤ i.val then 0 < q89 up (a j) (a l) p
      else if i.val < j.val then 0 < q89 up p (a j) (a l)
      else 0 < q89 up (a j) p (a l) :=
    (hTgeom i p hp).2.2 j l hjl
  have htrans (i j l : Fin k) (hij : i < j) (hjl : j < l)
      {p q r : q105} (hp : p ∈ T i) (hq : q ∈ T j) (hr : r ∈ T l) :
      0 < q89 up p q r := by
    let A : Fin (k + 1) := ⟨j.val, by omega⟩
    let B : Fin (k + 1) := ⟨j.val + 1, by omega⟩
    have hab : A < B := Fin.lt_def.mpr (by dsimp [A, B]; omega)
    have hij' := Fin.lt_def.mp hij
    have hjl' := Fin.lt_def.mp hjl
    refine q38 (hmono hab) (hsep hij hp hq) (hsep hjl hq hr) ?_ ?_ ?_
    · simpa only [if_neg (show ¬ B.val ≤ i.val by dsimp [B]; omega),
        if_pos (show i.val < A.val by exact hij')] using hturn i hp A B hab
    · simpa only [if_neg (show ¬ B.val ≤ j.val by dsimp [B]; omega),
        if_neg (show ¬ j.val < A.val by exact lt_irrefl _)] using hturn j hq A B hab
    · simpa only [if_pos (show B.val ≤ l.val by dsimp [B]; omega)] using hturn l hr A B hab
  have hgen' : q61 (X.image (q112 up)) := by
    constructor
    · intro p hp q hq he
      obtain ⟨p', hp', rfl⟩ := mem_image.mp (show p ∈ X.image (q112 up) from hp)
      obtain ⟨q', hq', rfl⟩ := mem_image.mp (show q ∈ X.image (q112 up) from hq)
      exact congrArg (q112 up) (hinj hp' hq' he)
    · intro p hp q hq r hr hpq hqr
      obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
      obtain ⟨q', hq', rfl⟩ := mem_image.mp hq
      obtain ⟨r', hr', rfl⟩ := mem_image.mp hr
      rw [q92, neg_ne_zero, q89]
      exact mul_ne_zero (by cases up <;> simp [q111]) (hgen p' hp' q' hq' r' hr' hpq hqr)
  have hFbig : ∀ i < k, F i ⊆ X.image (q112 up) ∧
      (2 : ℝ) ^ ((1 + ε) * n) < (F i).card := by
    intro i hi
    rw [hF i hi, card_image_of_injective _ (q59 up)]
    exact ⟨image_subset_image (hTX ⟨i, hi⟩), hTbig ⟨i, hi⟩⟩
  have hFdis : ∀ i < k, ∀ j < k, i ≠ j → Disjoint (F i) (F j) := by
    intro i hi j hj hij
    rw [hF i hi, hF j hj, disjoint_left]
    intro p hp hq
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
    obtain ⟨q', hq', he⟩ := mem_image.mp hq
    have he' := q59 up he
    rcases lt_or_gt_of_ne hij with hh | hh
    · have h := hsep (Fin.mk_lt_mk.mpr hh) hp' hq'
      exact h.ne (congrArg Prod.fst he'.symm)
    · have h := hsep (Fin.mk_lt_mk.mpr hh) hq' hp'
      exact h.ne (congrArg Prod.fst he')
  have hFcw : ∀ i j l, i < j → j < l → l < k →
      ∀ p ∈ F i, ∀ q ∈ F j, ∀ r ∈ F l, q99 p q r < 0 := by
    intro i j l hij hjl hl p hp q hq r hr
    rw [hF i (by omega)] at hp
    rw [hF j (by omega)] at hq
    rw [hF l hl] at hr
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
    obtain ⟨q', hq', rfl⟩ := mem_image.mp hq
    obtain ⟨r', hr', rfl⟩ := mem_image.mp hr
    rw [q92, neg_lt_zero]
    exact htrans _ _ _ (Fin.mk_lt_mk.mpr hij) (Fin.mk_lt_mk.mpr hjl) hp' hq' hr'

  obtain ⟨Y, hYsub, hYcard, hY⟩ := hn (X.image (q112 up)) F hgen' hFbig hFdis hFcw
  exact q53 hYsub hYcard hY

end OMA.SukRegions

theorem q102 : OMA.R_Erdos107_variants_su_bound_R1_H1_R1.H2 := by
  exact OMA.SukRegions.region_step


theorem OMA.solution : OMA.R_Erdos107_variants_su_bound_R1.H1 :=
  OMA.R_Erdos107_variants_su_bound_R1_H1_R1.main q98 q102
