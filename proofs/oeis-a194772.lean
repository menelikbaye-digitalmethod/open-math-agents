import OMAStatements.S_oeis_a194772
import Mathlib

/-!
# Proof of OEIS A194772

We prove all four statements of `OMA.S_oeis_a194772.main`: the exact parity closed forms,
the order-5 linear recurrence, and the rational generating function for three-color lower
triangular arrays of size `(n+2) × (n+2)` with canonical first-appearance order `0..2` and
at most one unequal orthogonal neighbor per cell.

## Proof outline
1. **Canonicalization (6-to-1 on non-constant colorings)**: Let `rawValid` drop the row-major
   order condition. The constant colorings contribute `3` raw colorings vs `1` canonical coloring,
   while `Equiv.Perm (Fin 3)` (size 6) acts freely on non-constant raw colorings with the
   non-constant `valid` colorings as exact orbit representatives. Thus
   `Nat.card {w // rawValid w} + 3 = 6 * Nat.card {w // valid w}`.
2. **Exact difference encoding**: For any `rawValid` coloring `w : Cell m → Fin 3`, every `2 × 2`
   block inside `Cell m` has equal vertical differences and equal horizontal differences.
   Hence `w` is uniquely determined by `c0 = w (0, 0)`, column-0 vertical differences
   `dH : Fin (m - 1) → Fin 3`, and bottom-row horizontal differences `dV : Fin (m - 1) → Fin 3`,
   subject to: no adjacent nonzeros in `dH`, no adjacent nonzeros in `dV`, and every nonzero index
   of `dH` strictly precedes every nonzero index of `dV`.
3. **Closed-form counting**: The Jacobsthal count `f N` of `NoAdj` vectors in `Fin N → Fin 3`
   satisfies `f (N + 2) = f (N + 1) + 2 * f N` and `3 * f N = 2^(N + 2) - (-1)^N`.
   The count `S N` of valid pairs `(dH, dV)` satisfies
   `S (N + 2) = S (N + 1) + 2 * S N + 2 * f (N + 1)`, yielding
   `27 * S N = (6 * N + 10) * 2^(N + 2) + (6 * N - 13) * (-1)^N`.
   Since `2 * a n = S (n + 1) + 1`, the parity formulas, order-5 recurrence, and power series
   identity follow directly.
-/

namespace OMA.A194772Proof

open OMA.S_oeis_a194772

/-! ### Part 1: Raw colorings and 6-to-1 canonicalization -/

/-- Row-major linear index of a cell in `Cell m`. -/
def cellIdx {m : ℕ} (u : Cell m) : ℕ :=
  m * u.val.1.val + u.val.2.val

lemma cellIdx_injective {m : ℕ} : Function.Injective (@cellIdx m) := by
  intro u v h
  dsimp [cellIdx] at h
  have hu2 := u.val.2.isLt
  have hv2 := v.val.2.isLt
  have h1 : u.val.1.val = v.val.1.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have h2 : u.val.2.val = v.val.2.val := by rw [h1] at h; omega
  exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

/-- A coloring without the row-major first-appearance constraint. -/
def rawValid {m : ℕ} (w : Cell m → Fin 3) : Prop :=
  ∀ u, Nat.card {v : Cell m // neighbors u v ∧ w u ≠ w v} ≤ 1

lemma rawValid_iff {m : ℕ} (w : Cell m → Fin 3) :
    rawValid w ↔
      ∀ u v₁ v₂ : Cell m, neighbors u v₁ → w u ≠ w v₁ →
        neighbors u v₂ → w u ≠ w v₂ → v₁ = v₂ := by
  unfold rawValid
  constructor
  · intro h u v₁ v₂ hn1 hd1 hn2 hd2
    have hcard := h u
    have hsub : Subsingleton {v : Cell m // neighbors u v ∧ w u ≠ w v} := by
      have : Fintype {v : Cell m // neighbors u v ∧ w u ≠ w v} := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton] at hcard
      exact hcard
    exact congrArg Subtype.val
      (hsub.elim ⟨v₁, hn1, hd1⟩ ⟨v₂, hn2, hd2⟩)
  · intro h u
    have : Fintype {v : Cell m // neighbors u v ∧ w u ≠ w v} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff]
    rintro ⟨v₁, hn1, hd1⟩ ⟨v₂, hn2, hd2⟩
    exact Subtype.ext (h u v₁ v₂ hn1 hd1 hn2 hd2)

lemma rawValid_comp {m : ℕ} (σ : Equiv.Perm (Fin 3)) {w : Cell m → Fin 3} (hw : rawValid w) :
    rawValid (σ ∘ w) := by
  rw [rawValid_iff] at hw ⊢
  intro u v₁ v₂ hn1 hd1 hn2 hd2
  exact hw u v₁ v₂ hn1 (fun h => hd1 (congrArg σ h)) hn2 (fun h => hd2 (congrArg σ h))

def topCell {m : ℕ} (hm : 0 < m) : Cell m :=
  ⟨(⟨0, hm⟩, ⟨0, hm⟩), le_rfl⟩

lemma cellIdx_topCell {m : ℕ} (hm : 0 < m) : cellIdx (topCell hm) = 0 := by
  simp [cellIdx, topCell]

lemma valid_topCell_eq_zero {m : ℕ} (hm : 0 < m) {w : Cell m → Fin 3} (hw : valid w) :
    w (topCell hm) = 0 := by
  by_contra hne
  have hpos : (0 : Fin 3) < w (topCell hm) := Fin.pos_of_ne_zero hne
  obtain ⟨v, hv, _⟩ := hw.2 (topCell hm) 0 hpos
  change cellIdx v < cellIdx (topCell hm) at hv
  rw [cellIdx_topCell] at hv
  omega

/-- The unique permutation of `Fin 3` sending distinct `a, b` to `0, 1`. -/
def permOfDistinct (a b : Fin 3) (hab : a ≠ b) : Equiv.Perm (Fin 3) :=
  let c : Fin 3 := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2
  { toFun := fun x => if x = a then 0 else if x = b then 1 else 2
    invFun := fun y => if y = 0 then a else if y = 1 then b else c
    left_inv := fun x => by
      fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all [c]
    right_inv := fun y => by
      fin_cases a <;> fin_cases b <;> fin_cases y <;> simp_all [c] }

lemma permOfDistinct_apply_fst (a b : Fin 3) (hab : a ≠ b) :
    permOfDistinct a b hab a = 0 := by
  simp [permOfDistinct]

lemma permOfDistinct_apply_snd (a b : Fin 3) (hab : a ≠ b) :
    permOfDistinct a b hab b = 1 := by
  simp [permOfDistinct, hab.symm]

lemma perm_eq_of_eq_zero_one {σ τ : Equiv.Perm (Fin 3)}
    (h0 : σ 0 = τ 0) (h1 : σ 1 = τ 1) : σ = τ := by
  refine Equiv.ext fun x => ?_
  fin_cases x
  · exact h0
  · exact h1
  · have hσ0 : σ 2 ≠ σ 0 := fun h => by have := σ.injective h; exact absurd this (by decide)
    have hσ1 : σ 2 ≠ σ 1 := fun h => by have := σ.injective h; exact absurd this (by decide)
    have hτ0 : τ 2 ≠ τ 0 := fun h => by have := τ.injective h; exact absurd this (by decide)
    have hτ1 : τ 2 ≠ τ 1 := fun h => by have := τ.injective h; exact absurd this (by decide)
    rw [h0] at hσ0
    rw [h1] at hσ1
    have h01 : τ 0 ≠ τ 1 := fun h => by have := τ.injective h; exact absurd this (by decide)
    have : (σ 2).val = (τ 2).val := by
      have := (σ 2).isLt; have := (τ 2).isLt; have := (τ 0).isLt; have := (τ 1).isLt
      have hσ0' : (σ 2).val ≠ (τ 0).val := fun h => hσ0 (Fin.ext h)
      have hσ1' : (σ 2).val ≠ (τ 1).val := fun h => hσ1 (Fin.ext h)
      have hτ0' : (τ 2).val ≠ (τ 0).val := fun h => hτ0 (Fin.ext h)
      have hτ1' : (τ 2).val ≠ (τ 1).val := fun h => hτ1 (Fin.ext h)
      have h01' : (τ 0).val ≠ (τ 1).val := fun h => h01 (Fin.ext h)
      omega
    exact Fin.ext this

/-- Non-constant colorings. -/
def NonConst {m : ℕ} (w : Cell m → Fin 3) : Prop :=
  ∃ u v : Cell m, w u ≠ w v

lemma card_rawValid_eq_six_mul_valid {m : ℕ} (hm : 0 < m) :
    Nat.card {w : Cell m → Fin 3 // rawValid w} + 3 =
      6 * Nat.card {w : Cell m → Fin 3 // valid w} := by
  classical
  let _ : Fintype {w : Cell m → Fin 3 // rawValid w} := Fintype.ofFinite _
  let _ : Fintype {w : Cell m → Fin 3 // valid w} := Fintype.ofFinite _
  let rawFin : Finset (Cell m → Fin 3) := Finset.univ.filter rawValid
  let valFin : Finset (Cell m → Fin 3) := Finset.univ.filter valid
  have hrawCard : Nat.card {w : Cell m → Fin 3 // rawValid w} = rawFin.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hvalCard : Nat.card {w : Cell m → Fin 3 // valid w} = valFin.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hrawCard, hvalCard]
  -- Split rawFin and valFin into constant and non-constant
  let rawConst := rawFin.filter fun w => ¬ NonConst w
  let rawNC := rawFin.filter NonConst
  let valConst := valFin.filter fun w => ¬ NonConst w
  let valNC := valFin.filter NonConst
  have hrawSplit : rawFin.card = rawNC.card + rawConst.card :=
    (Finset.card_filter_add_card_filter_not NonConst).symm
  have hvalSplit : valFin.card = valNC.card + valConst.card :=
    (Finset.card_filter_add_card_filter_not NonConst).symm
  have hrawConst : rawConst.card = 3 := by
    have hbij : rawConst = Finset.univ.image (fun c : Fin 3 => (fun _ : Cell m => c)) := by
      ext w
      simp only [rawConst, rawFin, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨_, hnc⟩
        refine ⟨w (topCell hm), ?_⟩
        funext u
        by_contra hne
        exact hnc ⟨topCell hm, u, hne⟩
      · rintro ⟨c, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [rawValid_iff]
          intro u v₁ v₂ _ hd1 _ _
          exact absurd rfl hd1
        · rintro ⟨u, v, huv⟩
          exact huv rfl
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro c₁ c₂ h
      exact congrFun h (topCell hm)
  have hvalConst : valConst.card = 1 := by
    have hbij : valConst = {fun _ : Cell m => (0 : Fin 3)} := by
      ext w
      simp only [valConst, valFin, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hnc⟩
        have h0 : w (topCell hm) = 0 := valid_topCell_eq_zero hm hv
        funext u
        by_contra hne
        exact hnc ⟨u, topCell hm, by rw [h0]; exact hne⟩
      · rintro rfl
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · have : rawValid (fun _ : Cell m => (0 : Fin 3)) := by
            rw [rawValid_iff]; intro _ _ _ _ h _ _; exact absurd rfl h
          exact this
        · intro u c hc
          exact absurd hc (Fin.not_lt_zero c)
        · rintro ⟨u, v, huv⟩
          exact huv rfl
    rw [hbij, Finset.card_singleton]
  -- Bijection Equiv.Perm (Fin 3) × valNC ≃ rawNC
  have hncCard : rawNC.card = 6 * valNC.card := by
    have hcard6 : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by decide
    rw [← hcard6, ← Finset.card_product]
    symm
    refine Finset.card_bij (fun p _ => (p.1 ∘ p.2)) ?_ ?_ ?_
    · rintro ⟨σ, w⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, valNC, valFin, rawNC, rawFin,
        Finset.mem_filter] at hp ⊢
      refine ⟨rawValid_comp σ hp.1.1, ?_⟩
      obtain ⟨u, v, huv⟩ := hp.2
      exact ⟨u, v, fun h => huv (σ.injective h)⟩
    · rintro ⟨σ₁, w₁⟩ hp1 ⟨σ₂, w₂⟩ hp2 heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, valNC, valFin,
        Finset.mem_filter] at hp1 hp2
      have hw1_top : w₁ (topCell hm) = 0 := valid_topCell_eq_zero hm hp1.1
      have hw2_top : w₂ (topCell hm) = 0 := valid_topCell_eq_zero hm hp2.1
      have hσ0 : σ₁ 0 = σ₂ 0 := by
        have := congrFun heq (topCell hm)
        simpa [hw1_top, hw2_top] using this
      -- Minimum cell where w₁ ≠ 0
      let S₁ : Finset (Cell m) := Finset.univ.filter fun u => w₁ u ≠ 0
      have hS1_ne : S₁.Nonempty := by
        obtain ⟨u, v, huv⟩ := hp1.2
        by_cases hu : w₁ u = 0
        · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by rwa [hu, ne_comm] at huv⟩⟩
        · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
      obtain ⟨u₁, hu₁S, hu₁min⟩ := Finset.exists_min_image S₁ cellIdx hS1_ne
      have hu1_ne : w₁ u₁ ≠ 0 := (Finset.mem_filter.mp hu₁S).2
      have hw1_u1 : w₁ u₁ = 1 := by
        by_contra hne1
        have h2 : w₁ u₁ = 2 := by omega
        obtain ⟨v, hvidx, hv1⟩ := hp1.1.2 u₁ 1 (by rw [h2]; decide)
        have hvS : v ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, by rw [hv1]; decide⟩
        have hle := hu₁min v hvS
        change cellIdx v < cellIdx u₁ at hvidx
        omega
      have hw2_u1_ne : w₂ u₁ ≠ 0 := by
        intro h0
        have := congrFun heq u₁
        dsimp at this
        rw [h0, ← hσ0] at this
        exact hu1_ne (σ₁.injective this)
      have hw2_u1 : w₂ u₁ = 1 := by
        by_contra hne1
        have h2 : w₂ u₁ = 2 := by omega
        obtain ⟨v, hvidx, hv1⟩ := hp2.1.2 u₁ 1 (by rw [h2]; decide)
        have hv_ne : w₁ v ≠ 0 := by
          intro h0
          have := congrFun heq v
          dsimp at this
          rw [h0, hσ0] at this
          have := σ₂.injective this
          rw [hv1] at this
          exact absurd this (by decide)
        have hvS : v ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ne⟩
        have hle := hu₁min v hvS
        change cellIdx v < cellIdx u₁ at hvidx
        omega
      have hσ1 : σ₁ 1 = σ₂ 1 := by
        have := congrFun heq u₁
        simpa [hw1_u1, hw2_u1] using this
      have hσ : σ₁ = σ₂ := perm_eq_of_eq_zero_one hσ0 hσ1
      subst hσ
      have hw : w₁ = w₂ := by
        funext u
        exact σ₁.injective (congrFun heq u)
      exact Prod.ext rfl hw
    · intro w hw
      simp only [rawNC, rawFin, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      let c0 := w (topCell hm)
      let S : Finset (Cell m) := Finset.univ.filter fun u => w u ≠ c0
      have hSne : S.Nonempty := by
        obtain ⟨u, v, huv⟩ := hw.2
        by_cases hu : w u = c0
        · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by rwa [hu, ne_comm] at huv⟩⟩
        · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
      obtain ⟨u₁, hu₁S, hu₁min⟩ := Finset.exists_min_image S cellIdx hSne
      have hc1_ne : w u₁ ≠ c0 := (Finset.mem_filter.mp hu₁S).2
      let σ : Equiv.Perm (Fin 3) := permOfDistinct c0 (w u₁) hc1_ne.symm
      let w₀ : Cell m → Fin 3 := σ ∘ w
      have hw0_top : w₀ (topCell hm) = 0 := by
        dsimp [w₀, c0]
        exact permOfDistinct_apply_fst c0 (w u₁) hc1_ne.symm
      have hw0_u1 : w₀ u₁ = 1 := by
        dsimp [w₀]
        exact permOfDistinct_apply_snd c0 (w u₁) hc1_ne.symm
      have hw0_valid : valid w₀ := by
        refine ⟨rawValid_comp σ hw.1, ?_⟩
        intro u c hc
        fin_cases c
        · -- c = 0 < w₀ u, so w u ≠ c0, hence u ≠ topCell hm
          refine ⟨topCell hm, ?_, hw0_top⟩
          change cellIdx (topCell hm) < cellIdx u
          rw [cellIdx_topCell]
          by_contra h0
          have hidx0 : cellIdx u = 0 := by omega
          have hueq : u = topCell hm := cellIdx_injective (by rw [hidx0, cellIdx_topCell])
          rw [hueq, hw0_top] at hc
          exact absurd hc (by decide)
        · -- c = 1 < w₀ u, so w₀ u = 2, hence w u ≠ c0 and w u ≠ w u₁
          refine ⟨u₁, ?_, hw0_u1⟩
          change cellIdx u₁ < cellIdx u
          have hu_ne_c0 : w u ≠ c0 := by
            intro h
            have h0 : w₀ u = 0 := by dsimp [w₀]; rw [h]; exact permOfDistinct_apply_fst _ _ _
            rw [h0] at hc
            exact absurd hc (by decide)
          have hu_ne_u1 : u ≠ u₁ := by
            intro h
            rw [h, hw0_u1] at hc
            exact absurd hc (by decide)
          have hle : cellIdx u₁ ≤ cellIdx u :=
            hu₁min u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_ne_c0⟩)
          have hne_idx : cellIdx u₁ ≠ cellIdx u := fun h => hu_ne_u1 (cellIdx_injective h.symm)
          omega
        · have hlt := (w₀ u).isLt
          exact absurd hc (by simp [Fin.lt_def]; omega)
      have hw0_nc : NonConst w₀ := ⟨topCell hm, u₁, by rw [hw0_top, hw0_u1]; decide⟩
      refine ⟨(σ.symm, w₀), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, true_and, valNC, valFin, Finset.mem_filter]
        exact ⟨hw0_valid, hw0_nc⟩
      · ext u
        simp [w₀]
  omega

/-! ### Part 2: Exact difference encoding of raw colorings -/

/-- No two adjacent indices in `Fin N` are simultaneously nonzero. -/
def NoAdj {N : ℕ} (d : Fin N → Fin 3) : Prop :=
  ∀ i j : Fin N, i.val + 1 = j.val → d i ≠ 0 → d j = 0

/-- Valid pair of vertical-step (`dH`) and horizontal-step (`dV`) difference vectors. -/
def GoodPair {N : ℕ} (dH dV : Fin N → Fin 3) : Prop :=
  NoAdj dH ∧ NoAdj dV ∧ ∀ i j : Fin N, dH i ≠ 0 → dV j ≠ 0 → i.val < j.val

/-- Evaluate the coloring determined by `(c0, dH, dV)`. -/
def decode {m : ℕ} (c0 : Fin 3) (dH dV : Fin (m - 1) → Fin 3) (u : Cell m) : Fin 3 :=
  c0 +
    (∑ i : Fin (m - 1), if i.val < u.val.1.val then dH i else 0) +
    (∑ j : Fin (m - 1), if j.val < u.val.2.val then dV j else 0)

lemma sum_lt_succ {N : ℕ} (d : Fin N → Fin 3) (k : ℕ) (hk : k < N) :
    (∑ i : Fin N, if i.val < k + 1 then d i else 0) =
      (∑ i : Fin N, if i.val < k then d i else 0) + d ⟨k, hk⟩ := by
  have h1 : ∀ i : Fin N,
      (if i.val < k + 1 then d i else 0) =
        (if i.val < k then d i else 0) + (if i = ⟨k, hk⟩ then d i else 0) := by
    intro i
    by_cases hlt : i.val < k
    · have hne : i ≠ ⟨k, hk⟩ := fun h => by simp [h] at hlt
      simp [hlt, show i.val < k + 1 by omega, hne]
    · by_cases heq : i.val = k
      · have hi : i = ⟨k, hk⟩ := Fin.ext heq
        simp [hi]
      · have hne : i ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
        have hnot : ¬ i.val < k + 1 := by omega
        simp [hlt, hnot, hne]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma decode_step_row {m : ℕ} (c0 : Fin 3) (dH dV : Fin (m - 1) → Fin 3)
    (u v : Cell m) (hr : v.val.1.val = u.val.1.val + 1) (hc : v.val.2.val = u.val.2.val) :
    decode c0 dH dV v - decode c0 dH dV u = dH ⟨u.val.1.val, by have := v.val.1.isLt; omega⟩ := by
  have hlt : u.val.1.val < m - 1 := by have := v.val.1.isLt; omega
  have hsum : (∑ i : Fin (m - 1), if i.val < v.val.1.val then dH i else 0) =
      (∑ i : Fin (m - 1), if i.val < u.val.1.val then dH i else 0) + dH ⟨u.val.1.val, hlt⟩ := by
    rw [hr]
    exact sum_lt_succ dH u.val.1.val hlt
  have hsum2 : (∑ j : Fin (m - 1), if j.val < v.val.2.val then dV j else 0) =
      (∑ j : Fin (m - 1), if j.val < u.val.2.val then dV j else 0) := by
    rw [hc]
  unfold decode
  rw [hsum, hsum2]
  abel

lemma decode_step_col {m : ℕ} (c0 : Fin 3) (dH dV : Fin (m - 1) → Fin 3)
    (u v : Cell m) (hr : v.val.1.val = u.val.1.val) (hc : v.val.2.val = u.val.2.val + 1) :
    decode c0 dH dV v - decode c0 dH dV u = dV ⟨u.val.2.val, by have := v.val.2.isLt; omega⟩ := by
  have hlt : u.val.2.val < m - 1 := by have := v.val.2.isLt; omega
  have hsum : (∑ j : Fin (m - 1), if j.val < v.val.2.val then dV j else 0) =
      (∑ j : Fin (m - 1), if j.val < u.val.2.val then dV j else 0) + dV ⟨u.val.2.val, hlt⟩ := by
    rw [hc]
    exact sum_lt_succ dV u.val.2.val hlt
  have hsum1 : (∑ i : Fin (m - 1), if i.val < v.val.1.val then dH i else 0) =
      (∑ i : Fin (m - 1), if i.val < u.val.1.val then dH i else 0) := by
    rw [hr]
  unfold decode
  rw [hsum, hsum1]
  abel

lemma decode_rawValid {m : ℕ} (c0 : Fin 3) (dH dV : Fin (m - 1) → Fin 3)
    (hgood : GoodPair dH dV) : rawValid (decode c0 dH dV) := by
  rw [rawValid_iff]
  intro u v₁ v₂ hn1 hd1 hn2 hd2
  -- Classify each neighbor step relative to u
  have classify : ∀ v : Cell m, neighbors u v → decode c0 dH dV u ≠ decode c0 dH dV v →
      (∃ h : v.val.1.val + 1 = u.val.1.val, v.val.2.val = u.val.2.val ∧
        dH ⟨v.val.1.val, by have := u.val.1.isLt; omega⟩ ≠ 0) ∨
      (∃ h : u.val.1.val + 1 = v.val.1.val, v.val.2.val = u.val.2.val ∧
        dH ⟨u.val.1.val, by have := v.val.1.isLt; omega⟩ ≠ 0) ∨
      (∃ h : v.val.2.val + 1 = u.val.2.val, v.val.1.val = u.val.1.val ∧
        dV ⟨v.val.2.val, by have := u.val.2.isLt; omega⟩ ≠ 0) ∨
      (∃ h : u.val.2.val + 1 = v.val.2.val, v.val.1.val = u.val.1.val ∧
        dV ⟨u.val.2.val, by have := v.val.2.isLt; omega⟩ ≠ 0) := by
    intro v hn hd
    unfold neighbors at hn
    have hcase : (v.val.1.val + 1 = u.val.1.val ∧ v.val.2.val = u.val.2.val) ∨
        (u.val.1.val + 1 = v.val.1.val ∧ v.val.2.val = u.val.2.val) ∨
        (v.val.2.val + 1 = u.val.2.val ∧ v.val.1.val = u.val.1.val) ∨
        (u.val.2.val + 1 = v.val.2.val ∧ v.val.1.val = u.val.1.val) := by
      rw [Nat.dist, Nat.dist] at hn
      omega
    rcases hcase with ⟨hr, hc⟩ | ⟨hr, hc⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩
    · left
      refine ⟨hr, hc, ?_⟩
      have hdiff := decode_step_row c0 dH dV v u hr.symm hc.symm
      intro h0
      rw [h0, sub_eq_zero] at hdiff
      exact hd hdiff
    · right; left
      refine ⟨hr, hc, ?_⟩
      have hdiff := decode_step_row c0 dH dV u v hr.symm hc
      intro h0
      rw [h0, sub_eq_zero] at hdiff
      exact hd hdiff.symm
    · right; right; left
      refine ⟨hc, hr, ?_⟩
      have hdiff := decode_step_col c0 dH dV v u hr.symm hc.symm
      intro h0
      rw [h0, sub_eq_zero] at hdiff
      exact hd hdiff
    · right; right; right
      refine ⟨hc, hr, ?_⟩
      have hdiff := decode_step_col c0 dH dV u v hr hc.symm
      intro h0
      rw [h0, sub_eq_zero] at hdiff
      exact hd hdiff.symm
  have h1 := classify v₁ hn1 hd1
  have h2 := classify v₂ hn2 hd2
  have huv1 := v₁.property
  have huv2 := v₂.property
  have hu := u.property
  rcases h1 with ⟨r1, c1, nz1⟩ | ⟨r1, c1, nz1⟩ | ⟨c1, r1, nz1⟩ | ⟨c1, r1, nz1⟩ <;>
  rcases h2 with ⟨r2, c2, nz2⟩ | ⟨r2, c2, nz2⟩ | ⟨c2, r2, nz2⟩ | ⟨c2, r2, nz2⟩
  · exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · exact absurd (hgood.1 _ _ (by dsimp; omega) nz1) nz2
  · have := hgood.2.2 _ _ nz1 nz2; dsimp at this; omega
  · have := hgood.2.2 _ _ nz1 nz2; dsimp at this; omega
  · exact absurd (hgood.1 _ _ (by dsimp; omega) nz2) nz1
  · exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · have := hgood.2.2 _ _ nz1 nz2; dsimp at this; omega
  · have := hgood.2.2 _ _ nz1 nz2; dsimp at this; omega
  · have := hgood.2.2 _ _ nz2 nz1; dsimp at this; omega
  · have := hgood.2.2 _ _ nz2 nz1; dsimp at this; omega
  · exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · exact absurd (hgood.2.1 _ _ (by dsimp; omega) nz1) nz2
  · have := hgood.2.2 _ _ nz2 nz1; dsimp at this; omega
  · have := hgood.2.2 _ _ nz2 nz1; dsimp at this; omega
  · exact absurd (hgood.2.1 _ _ (by dsimp; omega) nz2) nz1
  · exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- In any `2 × 2` square inside `Cell m`, vertical differences match and horizontal differences
match. -/
lemma square_diffs_eq {m : ℕ} {w : Cell m → Fin 3} (hw : rawValid w)
    (r c : ℕ) (hcr : c + 1 ≤ r) (hrm : r + 1 < m) :
    let u00 : Cell m := ⟨(⟨r, by omega⟩, ⟨c, by omega⟩), by change c ≤ r; omega⟩
    let u01 : Cell m := ⟨(⟨r, by omega⟩, ⟨c + 1, by omega⟩), by change c + 1 ≤ r; omega⟩
    let u10 : Cell m := ⟨(⟨r + 1, hrm⟩, ⟨c, by omega⟩), by change c ≤ r + 1; omega⟩
    let u11 : Cell m := ⟨(⟨r + 1, hrm⟩, ⟨c + 1, by omega⟩), by change c + 1 ≤ r + 1; omega⟩
    w u11 - w u01 = w u10 - w u00 ∧ w u11 - w u10 = w u01 - w u00 := by
  intro u00 u01 u10 u11
  rw [rawValid_iff] at hw
  have n00_01 : neighbors u00 u01 := by simp [neighbors, u00, u01, Nat.dist]
  have n00_10 : neighbors u00 u10 := by simp [neighbors, u00, u10, Nat.dist]
  have n01_00 : neighbors u01 u00 := by simp [neighbors, u00, u01, Nat.dist]
  have n01_11 : neighbors u01 u11 := by simp [neighbors, u01, u11, Nat.dist]
  have n10_00 : neighbors u10 u00 := by simp [neighbors, u00, u10, Nat.dist]
  have n10_11 : neighbors u10 u11 := by simp [neighbors, u10, u11, Nat.dist]
  have ne01_10 : u01 ≠ u10 := by
    intro h; have := congrArg (fun x : Cell m => x.val.1.val) h; dsimp [u01, u10] at this; omega
  have ne00_11 : u00 ≠ u11 := by
    intro h; have := congrArg (fun x : Cell m => x.val.1.val) h; dsimp [u00, u11] at this; omega
  by_cases h1 : w u00 = w u01
  · by_cases h2 : w u00 = w u10
    · by_cases h3 : w u00 = w u11
      · simp [← h1, ← h2, ← h3]
      · -- u00 = u01 = u10 ≠ u11: impossible since u11 has two unequal neighbors u01, u10
        have n11_01 : neighbors u11 u01 := by simp [neighbors, u01, u11, Nat.dist]
        have n11_10 : neighbors u11 u10 := by simp [neighbors, u10, u11, Nat.dist]
        exact absurd (hw u11 u01 u10 n11_01 (by rwa [← h1, ne_comm])
          n11_10 (by rwa [← h2, ne_comm])) ne01_10
    · -- u00 = u01 ≠ u10: then u10 ≠ u00 forces u10 = u11
      have h3 : w u10 = w u11 := by
        by_contra hne
        exact ne00_11 (hw u10 u00 u11 n10_00 (Ne.symm h2) n10_11 hne)
      rw [← h1, ← h3]
      exact ⟨rfl, by simp⟩
  · -- u00 ≠ u01: then u00 = u10, and u01 ≠ u00 forces u01 = u11
    have h2 : w u00 = w u10 := by
      by_contra hne
      exact ne01_10 (hw u00 u01 u10 n00_01 h1 n00_10 hne)
    have h3 : w u01 = w u11 := by
      by_contra hne
      exact ne00_11 (hw u01 u00 u11 n01_00 (Ne.symm h1) n01_11 hne)
    rw [← h2, ← h3]
    exact ⟨by simp, rfl⟩

/-- Extract `(c0, dH, dV)` from a raw coloring `w : Cell m → Fin 3`. -/
def encodeC0 {m : ℕ} (hm : 0 < m) (w : Cell m → Fin 3) : Fin 3 :=
  w (topCell hm)

def encodeDH {m : ℕ} (w : Cell m → Fin 3) (i : Fin (m - 1)) : Fin 3 :=
  w ⟨(⟨i.val + 1, by have := i.isLt; omega⟩, ⟨0, by have := i.isLt; omega⟩),
    by change 0 ≤ i.val + 1; omega⟩ -
  w ⟨(⟨i.val, by have := i.isLt; omega⟩, ⟨0, by have := i.isLt; omega⟩),
    by change 0 ≤ i.val; omega⟩

def encodeDV {m : ℕ} (w : Cell m → Fin 3) (j : Fin (m - 1)) : Fin 3 :=
  w ⟨(⟨m - 1, by have := j.isLt; omega⟩, ⟨j.val + 1, by have := j.isLt; omega⟩),
    by have := j.isLt; change j.val + 1 ≤ m - 1; omega⟩ -
  w ⟨(⟨m - 1, by have := j.isLt; omega⟩, ⟨j.val, by have := j.isLt; omega⟩),
    by have := j.isLt; change j.val ≤ m - 1; omega⟩

lemma rawValid_row_diff_eq {m : ℕ} {w : Cell m → Fin 3} (hw : rawValid w)
    (r c : ℕ) (hcr : c ≤ r) (hrm : r + 1 < m) :
    w ⟨(⟨r + 1, hrm⟩, ⟨c, by omega⟩), by change c ≤ r + 1; omega⟩ -
      w ⟨(⟨r, by omega⟩, ⟨c, by omega⟩), by change c ≤ r; omega⟩ =
    encodeDH w ⟨r, by omega⟩ := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have hsq := (square_diffs_eq hw r c (by omega) hrm).1
    exact hsq.trans (ih (by omega))

lemma rawValid_col_diff_eq {m : ℕ} {w : Cell m → Fin 3} (hw : rawValid w)
    (c r : ℕ) (hcr : c + 1 ≤ r) (hrm : r < m) :
    w ⟨(⟨r, hrm⟩, ⟨c + 1, by omega⟩), by change c + 1 ≤ r; omega⟩ -
      w ⟨(⟨r, hrm⟩, ⟨c, by omega⟩), by change c ≤ r; omega⟩ =
    encodeDV w ⟨c, by omega⟩ := by
  -- Downward induction on `d = (m - 1) - r`
  have haux : ∀ d r : ℕ, r + d = m - 1 → (hcr' : c + 1 ≤ r) → (hrm' : r < m) →
      w ⟨(⟨r, hrm'⟩, ⟨c + 1, by omega⟩), by change c + 1 ≤ r; omega⟩ -
        w ⟨(⟨r, hrm'⟩, ⟨c, by omega⟩), by change c ≤ r; omega⟩ =
      encodeDV w ⟨c, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro r hr hcr' hrm'
      have hreq : r = m - 1 := by omega
      subst hreq
      rfl
    | succ d ih =>
      intro r hr hcr' hrm'
      have hsq := (square_diffs_eq hw r c hcr' (by omega)).2
      exact hsq.symm.trans (ih (r + 1) (by omega) (by omega) (by omega))
  exact haux ((m - 1) - r) r (by omega) hcr hrm

lemma encode_goodPair {m : ℕ} {w : Cell m → Fin 3} (hw : rawValid w) :
    GoodPair (encodeDH w) (encodeDV w) := by
  have hw' := (rawValid_iff w).mp hw
  refine ⟨?_, ?_, ?_⟩
  · -- NoAdj (encodeDH w)
    intro i j hij hni
    by_contra hnj
    let u0 : Cell m := ⟨(⟨i.val, by omega⟩, ⟨0, by omega⟩), by change 0 ≤ i.val; omega⟩
    let u1 : Cell m := ⟨(⟨i.val + 1, by omega⟩, ⟨0, by omega⟩), by change 0 ≤ i.val + 1; omega⟩
    let u2 : Cell m := ⟨(⟨i.val + 2, by omega⟩, ⟨0, by omega⟩), by change 0 ≤ i.val + 2; omega⟩
    have hn0 : neighbors u1 u0 := by simp [neighbors, u0, u1, Nat.dist]
    have hn2 : neighbors u1 u2 := by simp [neighbors, u1, u2, Nat.dist]
    have hd0 : w u1 ≠ w u0 := fun h => hni (by unfold encodeDH; exact sub_eq_zero.mpr h)
    have hd2 : w u1 ≠ w u2 := fun h => hnj (by
      have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext hij.symm
      rw [hj]; unfold encodeDH; exact sub_eq_zero.mpr h.symm)
    have heq := hw' u1 u0 u2 hn0 hd0 hn2 hd2
    have := congrArg (fun x : Cell m => x.val.1.val) heq
    dsimp [u0, u2] at this
    omega
  · -- NoAdj (encodeDV w)
    intro i j hij hni
    by_contra hnj
    let u0 : Cell m := ⟨(⟨m - 1, by omega⟩, ⟨i.val, by omega⟩), by change i.val ≤ m - 1; omega⟩
    let u1 : Cell m :=
      ⟨(⟨m - 1, by omega⟩, ⟨i.val + 1, by omega⟩), by change i.val + 1 ≤ m - 1; omega⟩
    let u2 : Cell m :=
      ⟨(⟨m - 1, by omega⟩, ⟨i.val + 2, by omega⟩), by change i.val + 2 ≤ m - 1; omega⟩
    have hn0 : neighbors u1 u0 := by simp [neighbors, u0, u1, Nat.dist]
    have hn2 : neighbors u1 u2 := by simp [neighbors, u1, u2, Nat.dist]
    have hd0 : w u1 ≠ w u0 := fun h => hni (by unfold encodeDV; exact sub_eq_zero.mpr h)
    have hd2 : w u1 ≠ w u2 := fun h => hnj (by
      have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext hij.symm
      rw [hj]; unfold encodeDV; exact sub_eq_zero.mpr h.symm)
    have heq := hw' u1 u0 u2 hn0 hd0 hn2 hd2
    have := congrArg (fun x : Cell m => x.val.2.val) heq
    dsimp [u0, u2] at this
    omega
  · -- ∀ i j, encodeDH w i ≠ 0 → encodeDV w j ≠ 0 → i.val < j.val
    intro i j hni hnj
    by_contra hge
    have hji : j.val ≤ i.val := by omega
    let u : Cell m := ⟨(⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩), by change j.val ≤ i.val + 1; omega⟩
    let uUp : Cell m := ⟨(⟨i.val, by omega⟩, ⟨j.val, by omega⟩), by change j.val ≤ i.val; omega⟩
    let uRt : Cell m :=
      ⟨(⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩), by change j.val + 1 ≤ i.val + 1; omega⟩
    have hnUp : neighbors u uUp := by simp [neighbors, u, uUp, Nat.dist]
    have hnRt : neighbors u uRt := by simp [neighbors, u, uRt, Nat.dist]
    have hdUp : w u ≠ w uUp := by
      intro h
      have hdiff := rawValid_row_diff_eq hw i.val j.val hji (by omega)
      have heq : (⟨i.val, by omega⟩ : Fin (m - 1)) = i := Fin.ext rfl
      rw [heq] at hdiff
      exact hni (by rw [← hdiff]; exact sub_eq_zero.mpr h)
    have hdRt : w u ≠ w uRt := by
      intro h
      have hdiff := rawValid_col_diff_eq hw j.val (i.val + 1) (by omega) (by omega)
      have heq : (⟨j.val, by omega⟩ : Fin (m - 1)) = j := Fin.ext rfl
      rw [heq] at hdiff
      exact hnj (by rw [← hdiff]; exact sub_eq_zero.mpr h.symm)
    have heq := hw' u uUp uRt hnUp hdUp hnRt hdRt
    have := congrArg (fun x : Cell m => x.val.1.val) heq
    dsimp [uUp, uRt] at this
    omega

lemma decode_encode {m : ℕ} (hm : 0 < m) {w : Cell m → Fin 3} (hw : rawValid w) :
    decode (encodeC0 hm w) (encodeDH w) (encodeDV w) = w := by
  funext u
  rcases u with ⟨⟨⟨r, hr⟩, ⟨c, hc⟩⟩, hcr⟩
  change c ≤ r at hcr
  -- First prove for c = 0 by induction on r, then for general c by induction on c
  have hcol0 : ∀ r' : ℕ, (hr' : r' < m) →
      decode (encodeC0 hm w) (encodeDH w) (encodeDV w)
        ⟨(⟨r', hr'⟩, ⟨0, hm⟩), by change 0 ≤ r'; omega⟩ =
      w ⟨(⟨r', hr'⟩, ⟨0, hm⟩), by change 0 ≤ r'; omega⟩ := by
    intro r'
    induction r' with
    | zero =>
      intro hr'
      simp [decode, encodeC0, topCell]
    | succ r' ih =>
      intro hr'
      have hstep := decode_step_row (encodeC0 hm w) (encodeDH w) (encodeDV w)
        ⟨(⟨r', by omega⟩, ⟨0, hm⟩), by change 0 ≤ r'; omega⟩
        ⟨(⟨r' + 1, hr'⟩, ⟨0, hm⟩), by change 0 ≤ r' + 1; omega⟩ rfl rfl
      have hprev := ih (by omega)
      rw [hprev] at hstep
      dsimp only at hstep
      have hdh : encodeDH w ⟨r', by omega⟩ =
          w ⟨(⟨r' + 1, hr'⟩, ⟨0, hm⟩), by change 0 ≤ r' + 1; omega⟩ -
            w ⟨(⟨r', by omega⟩, ⟨0, hm⟩), by change 0 ≤ r'; omega⟩ := rfl
      rw [hdh] at hstep
      have := congrArg (· + w ⟨(⟨r', by omega⟩, ⟨0, hm⟩), by change 0 ≤ r'; omega⟩) hstep
      simpa using this
  induction c with
  | zero =>
    exact hcol0 r hr
  | succ c ih =>
    have hstep := decode_step_col (encodeC0 hm w) (encodeDH w) (encodeDV w)
      ⟨(⟨r, hr⟩, ⟨c, by omega⟩), by change c ≤ r; omega⟩
      ⟨(⟨r, hr⟩, ⟨c + 1, hc⟩), by change c + 1 ≤ r; omega⟩ rfl rfl
    have hprev := ih (by omega) (by omega) hcol0
    rw [hprev] at hstep
    have hcol := rawValid_col_diff_eq hw c r (by omega) hr
    rw [← hcol] at hstep
    have := congrArg (· + w ⟨(⟨r, hr⟩, ⟨c, by omega⟩), by change c ≤ r; omega⟩) hstep
    simpa using this

lemma encode_decode {m : ℕ} (hm : 0 < m) (c0 : Fin 3) (dH dV : Fin (m - 1) → Fin 3) :
    encodeC0 hm (decode c0 dH dV) = c0 ∧
    encodeDH (decode c0 dH dV) = dH ∧
    encodeDV (decode c0 dH dV) = dV := by
  refine ⟨?_, ?_, ?_⟩
  · simp [encodeC0, decode, topCell]
  · ext i
    exact congrArg Fin.val (decode_step_row c0 dH dV
      ⟨(⟨i.val, by omega⟩, ⟨0, hm⟩), by change 0 ≤ i.val; omega⟩
      ⟨(⟨i.val + 1, by omega⟩, ⟨0, hm⟩), by change 0 ≤ i.val + 1; omega⟩ rfl rfl)
  · ext j
    exact congrArg Fin.val (decode_step_col c0 dH dV
      ⟨(⟨m - 1, by omega⟩, ⟨j.val, by omega⟩), by change j.val ≤ m - 1; omega⟩
      ⟨(⟨m - 1, by omega⟩, ⟨j.val + 1, by omega⟩), by change j.val + 1 ≤ m - 1; omega⟩ rfl rfl)

/-- Count of `NoAdj` vectors of length `N`. -/
noncomputable def fCount (N : ℕ) : ℕ :=
  Nat.card {d : Fin N → Fin 3 // NoAdj d}

/-- Count of `GoodPair` vector pairs of length `N`. -/
noncomputable def sCount (N : ℕ) : ℕ :=
  Nat.card {p : (Fin N → Fin 3) × (Fin N → Fin 3) // GoodPair p.1 p.2}

lemma card_rawValid_eq_three_mul_sCount {m : ℕ} (hm : 0 < m) :
    Nat.card {w : Cell m → Fin 3 // rawValid w} = 3 * sCount (m - 1) := by
  have heq : {w : Cell m → Fin 3 // rawValid w} ≃
      Fin 3 × {p : (Fin (m - 1) → Fin 3) × (Fin (m - 1) → Fin 3) // GoodPair p.1 p.2} :=
    { toFun := fun ⟨w, hw⟩ => ⟨encodeC0 hm w, ⟨(encodeDH w, encodeDV w), encode_goodPair hw⟩⟩
      invFun := fun ⟨c0, ⟨⟨dH, dV⟩, hg⟩⟩ => ⟨decode c0 dH dV, decode_rawValid c0 dH dV hg⟩
      left_inv := fun ⟨w, hw⟩ => Subtype.ext (decode_encode hm hw)
      right_inv := fun ⟨c0, ⟨⟨dH, dV⟩, _⟩⟩ => by
        obtain ⟨h1, h2, h3⟩ := encode_decode hm c0 dH dV
        exact Prod.ext h1 (Subtype.ext (Prod.ext h2 h3)) }
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin]
  rfl

lemma two_mul_a_eq_sCount_add_one {n : ℕ} (hn : 1 ≤ n) :
    2 * a n = sCount (n + 1) + 1 := by
  have ha : a n = Nat.card {w : Cell (n + 2) → Fin 3 // valid w} := by
    unfold a; rw [if_neg (by omega)]
  have h1 := card_rawValid_eq_six_mul_valid (m := n + 2) (by omega)
  have h2 := card_rawValid_eq_three_mul_sCount (m := n + 2) (by omega)
  have hsub : n + 2 - 1 = n + 1 := by omega
  rw [hsub] at h2
  rw [ha]
  omega

/-! ### Part 3: Recurrences and closed forms for `fCount` and `sCount` -/

/-- Append one value at the end of a `Fin N → Fin 3` vector. -/
def snoc3 {N : ℕ} (d : Fin N → Fin 3) (x : Fin 3) : Fin (N + 1) → Fin 3 :=
  fun i => if h : i.val < N then d ⟨i.val, h⟩ else x

/-- Drop the last coordinate of a `Fin (N + 1) → Fin 3` vector. -/
def init3 {N : ℕ} (d : Fin (N + 1) → Fin 3) : Fin N → Fin 3 :=
  fun i => d i.castSucc

lemma init3_snoc3 {N : ℕ} (d : Fin N → Fin 3) (x : Fin 3) : init3 (snoc3 d x) = d := by
  ext i
  simp [init3, snoc3, i.isLt]

lemma snoc3_last {N : ℕ} (d : Fin N → Fin 3) (x : Fin 3) :
    snoc3 d x (Fin.last N) = x := by
  simp [snoc3]

lemma snoc3_init3 {N : ℕ} (d : Fin (N + 1) → Fin 3) :
    snoc3 (init3 d) (d (Fin.last N)) = d := by
  ext i
  by_cases h : i.val < N
  · simp [snoc3, init3, h]
  · have hi : i = Fin.last N := Fin.ext (by have := i.isLt; simp; omega)
    simp [snoc3, hi]

lemma noAdj_init3 {N : ℕ} {d : Fin (N + 1) → Fin 3} (h : NoAdj d) : NoAdj (init3 d) := by
  intro i j hij hni
  exact h i.castSucc j.castSucc hij hni

lemma noAdj_snoc3_zero {N : ℕ} {d : Fin N → Fin 3} (h : NoAdj d) : NoAdj (snoc3 d 0) := by
  intro i j hij hni
  by_cases hj : j.val < N
  · have hi : i.val < N := by omega
    simp only [snoc3, dif_pos hi, dif_pos hj] at hni ⊢
    exact h ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hni
  · simp [snoc3, hj]

lemma noAdj_snoc3_zero_nz {N : ℕ} {d : Fin N → Fin 3} (h : NoAdj d) (c : Fin 3) :
    NoAdj (snoc3 (snoc3 d 0) c) := by
  intro i j hij hni
  by_cases hj : j.val < N + 1
  · have hi : i.val < N + 1 := by omega
    simp only [snoc3, dif_pos hi, dif_pos hj] at hni ⊢
    exact noAdj_snoc3_zero h ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hni
  · have hiN : i.val = N := by have := j.isLt; omega
    have hi1 : i.val < N + 1 := by omega
    have hi0 : ¬ i.val < N := by omega
    simp only [snoc3, dif_pos hi1, dif_neg hi0] at hni
    exact absurd rfl hni

lemma fCount_zero : fCount 0 = 1 := by
  unfold fCount
  have : Unique {d : Fin 0 → Fin 3 // NoAdj d} :=
    { default := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
      uniq := fun ⟨d, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i) }
  exact Nat.card_unique

lemma fCount_one : fCount 1 = 3 := by
  unfold fCount
  have heq : {d : Fin 1 → Fin 3 // NoAdj d} ≃ Fin 3 :=
    { toFun := fun d => d.1 0
      invFun := fun c => ⟨fun _ => c, fun i j hij => by have := i.isLt; have := j.isLt; omega⟩
      left_inv := fun ⟨d, _⟩ => Subtype.ext (funext fun i => by fin_cases i; rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma fCount_add_two (N : ℕ) : fCount (N + 2) = fCount (N + 1) + 2 * fCount N := by
  classical
  let _ := Fintype.ofFinite {d : Fin (N + 2) → Fin 3 // NoAdj d}
  let _ := Fintype.ofFinite {d : Fin (N + 1) → Fin 3 // NoAdj d}
  let _ := Fintype.ofFinite {d : Fin N → Fin 3 // NoAdj d}
  let A : Finset (Fin (N + 2) → Fin 3) := Finset.univ.filter NoAdj
  let B : Finset (Fin (N + 1) → Fin 3) := Finset.univ.filter NoAdj
  let C : Finset (Fin N → Fin 3) := Finset.univ.filter NoAdj
  have hA : fCount (N + 2) = A.card := by
    unfold fCount; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hB : fCount (N + 1) = B.card := by
    unfold fCount; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hC : fCount N = C.card := by
    unfold fCount; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hA, hB, hC]
  let A0 := A.filter fun d => d (Fin.last (N + 1)) = 0
  let A1 := A.filter fun d => d (Fin.last (N + 1)) ≠ 0
  have hsplit : A.card = A0.card + A1.card :=
    (Finset.card_filter_add_card_filter_not (s := A) (fun d => d (Fin.last (N + 1)) = 0)).symm
  have hA0 : A0.card = B.card := by
    refine Finset.card_bij (fun d _ => init3 d) ?_ ?_ ?_
    · intro d hd
      simp only [A0, A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact noAdj_init3 hd.1
    · intro d₁ h1 d₂ h2 heq
      simp only [A0, Finset.mem_filter] at h1 h2
      rw [← snoc3_init3 d₁, ← snoc3_init3 d₂, heq, h1.2, h2.2]
    · intro d hd
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨snoc3 d 0, ?_, init3_snoc3 d 0⟩
      simp only [A0, A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨noAdj_snoc3_zero hd, snoc3_last d 0⟩
  let NZ : Finset (Fin 3) := Finset.univ.filter fun c => c ≠ 0
  have hNZ : NZ.card = 2 := by decide
  have hA1 : A1.card = 2 * C.card := by
    have hbij : A1.card = (NZ ×ˢ C).card := by
      refine Finset.card_bij (fun d _ => (d (Fin.last (N + 1)), init3 (init3 d))) ?_ ?_ ?_
      · intro d hd
        simp only [A1, A, C, NZ, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and] at hd ⊢
        exact ⟨hd.2, noAdj_init3 (noAdj_init3 hd.1)⟩
      · intro d₁ h1 d₂ h2 heq
        simp only [A1, A, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hlast : d₁ (Fin.last (N + 1)) = d₂ (Fin.last (N + 1)) := congrArg Prod.fst heq
        have hinit : init3 (init3 d₁) = init3 (init3 d₂) := congrArg Prod.snd heq
        have hN1 : d₁ ⟨N, by omega⟩ = 0 := by
          by_contra hne
          exact h1.2 (h1.1 ⟨N, by omega⟩ (Fin.last (N + 1)) (by simp) hne)
        have hN2 : d₂ ⟨N, by omega⟩ = 0 := by
          by_contra hne
          exact h2.2 (h2.1 ⟨N, by omega⟩ (Fin.last (N + 1)) (by simp) hne)
        have hinit1 : init3 d₁ = init3 d₂ := by
          rw [← snoc3_init3 (init3 d₁), ← snoc3_init3 (init3 d₂), hinit]
          have he1 : init3 d₁ (Fin.last N) = 0 := hN1
          have he2 : init3 d₂ (Fin.last N) = 0 := hN2
          rw [he1, he2]
        rw [← snoc3_init3 d₁, ← snoc3_init3 d₂, hinit1, hlast]
      · rintro ⟨c, d⟩ hcd
        simp only [NZ, C, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hcd
        refine ⟨snoc3 (snoc3 d 0) c, ?_, ?_⟩
        · simp only [A1, A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨noAdj_snoc3_zero_nz hcd.2 c, by simp [snoc3_last, hcd.1]⟩
        · exact Prod.ext (snoc3_last _ _) (by rw [init3_snoc3, init3_snoc3])
    rw [hbij, Finset.card_product, hNZ]
  omega

lemma fCount_closed (N : ℕ) :
    3 * (fCount N : ℤ) = 2 ^ (N + 2) - (-1 : ℤ) ^ N := by
  have haux : ∀ k : ℕ,
      3 * (fCount k : ℤ) = 2 ^ (k + 2) - (-1 : ℤ) ^ k ∧
      3 * (fCount (k + 1) : ℤ) = 2 ^ (k + 3) - (-1 : ℤ) ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      rw [fCount_zero, fCount_one]
      norm_num
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hrec := fCount_add_two k
      have hcast : (fCount (k + 2) : ℤ) = (fCount (k + 1) : ℤ) + 2 * (fCount k : ℤ) := by
        exact_mod_cast hrec
      have h1 := ih.1
      have h2 := ih.2
      calc 3 * (fCount (k + 2) : ℤ)
          = 3 * (fCount (k + 1) : ℤ) + 2 * (3 * (fCount k : ℤ)) := by rw [hcast]; ring
        _ = (2 ^ (k + 3) - (-1 : ℤ) ^ (k + 1)) + 2 * (2 ^ (k + 2) - (-1 : ℤ) ^ k) := by
            rw [h1, h2]
        _ = 2 ^ (k + 4) - (-1 : ℤ) ^ (k + 2) := by ring
  exact (haux N).1

lemma sCount_zero : sCount 0 = 1 := by
  unfold sCount
  have : Unique {p : (Fin 0 → Fin 3) × (Fin 0 → Fin 3) // GoodPair p.1 p.2} :=
    { default := ⟨(Fin.elim0, Fin.elim0),
        ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
      uniq := fun ⟨⟨dH, dV⟩, _⟩ =>
        Subtype.ext (Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)) }
  exact Nat.card_unique

lemma sCount_one : sCount 1 = 5 := by
  unfold sCount
  let _ := Fintype.ofFinite {p : (Fin 1 → Fin 3) × (Fin 1 → Fin 3) // GoodPair p.1 p.2}
  have heq : {p : (Fin 1 → Fin 3) × (Fin 1 → Fin 3) // GoodPair p.1 p.2} ≃
      {q : Fin 3 × Fin 3 // q.1 = 0 ∨ q.2 = 0} :=
    { toFun := fun ⟨⟨dH, dV⟩, hg⟩ =>
        ⟨(dH 0, dV 0), by
          by_contra h
          push Not at h
          have := hg.2.2 0 0 h.1 h.2
          omega⟩
      invFun := fun ⟨⟨a, b⟩, hab⟩ =>
        ⟨(fun _ => a, fun _ => b),
          ⟨fun i j hij => by have := i.isLt; have := j.isLt; omega,
           fun i j hij => by have := i.isLt; have := j.isLt; omega,
           fun i j ha hb => by rcases hab with rfl | rfl <;> contradiction⟩⟩
      left_inv := fun ⟨⟨dH, dV⟩, _⟩ =>
        Subtype.ext (Prod.ext (funext fun i => by fin_cases i; rfl)
          (funext fun i => by fin_cases i; rfl))
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  decide

lemma goodPair_init3 {N : ℕ} {dH dV : Fin (N + 1) → Fin 3} (h : GoodPair dH dV) :
    GoodPair (init3 dH) (init3 dV) :=
  ⟨noAdj_init3 h.1, noAdj_init3 h.2.1, fun i j hi hj => h.2.2 i.castSucc j.castSucc hi hj⟩

lemma goodPair_snoc3_zero_zero {N : ℕ} {dH dV : Fin N → Fin 3} (h : GoodPair dH dV) :
    GoodPair (snoc3 dH 0) (snoc3 dV 0) := by
  refine ⟨noAdj_snoc3_zero h.1, noAdj_snoc3_zero h.2.1, fun i j hi hj => ?_⟩
  by_cases hiN : i.val < N
  · by_cases hjN : j.val < N
    · simp only [snoc3, dif_pos hiN, dif_pos hjN] at hi hj
      exact h.2.2 ⟨i.val, hiN⟩ ⟨j.val, hjN⟩ hi hj
    · simp [snoc3, hjN] at hj
  · simp [snoc3, hiN] at hi

lemma goodPair_snoc3_zero_nz {N : ℕ} {dH dV : Fin N → Fin 3} (h : GoodPair dH dV) (c : Fin 3) :
    GoodPair (snoc3 (snoc3 dH 0) 0) (snoc3 (snoc3 dV 0) c) := by
  refine ⟨noAdj_snoc3_zero (noAdj_snoc3_zero h.1), noAdj_snoc3_zero_nz h.2.1 c, fun i j hi hj => ?_⟩
  have hiN : i.val < N := by
    by_contra hge
    by_cases hi1 : i.val < N + 1
    · simp only [snoc3, dif_pos hi1, dif_neg hge] at hi
      exact hi rfl
    · simp only [snoc3, dif_neg hi1] at hi
      exact hi rfl
  by_cases hjN : j.val < N
  · have hi1 : i.val < N + 1 := by omega
    have hj1 : j.val < N + 1 := by omega
    simp only [snoc3, dif_pos hi1, dif_pos hiN, dif_pos hj1, dif_pos hjN] at hi hj
    exact h.2.2 ⟨i.val, hiN⟩ ⟨j.val, hjN⟩ hi hj
  · omega

lemma sCount_add_two (N : ℕ) :
    sCount (N + 2) = sCount (N + 1) + 2 * sCount N + 2 * fCount (N + 1) := by
  classical
  let _ := Fintype.ofFinite {p : (Fin (N + 2) → Fin 3) × (Fin (N + 2) → Fin 3) // GoodPair p.1 p.2}
  let _ := Fintype.ofFinite {p : (Fin (N + 1) → Fin 3) × (Fin (N + 1) → Fin 3) // GoodPair p.1 p.2}
  let _ := Fintype.ofFinite {p : (Fin N → Fin 3) × (Fin N → Fin 3) // GoodPair p.1 p.2}
  let _ := Fintype.ofFinite {d : Fin (N + 1) → Fin 3 // NoAdj d}
  let P2 : Finset ((Fin (N + 2) → Fin 3) × (Fin (N + 2) → Fin 3)) :=
    Finset.univ.filter fun p => GoodPair p.1 p.2
  let P1 : Finset ((Fin (N + 1) → Fin 3) × (Fin (N + 1) → Fin 3)) :=
    Finset.univ.filter fun p => GoodPair p.1 p.2
  let P0 : Finset ((Fin N → Fin 3) × (Fin N → Fin 3)) :=
    Finset.univ.filter fun p => GoodPair p.1 p.2
  let F1 : Finset (Fin (N + 1) → Fin 3) := Finset.univ.filter NoAdj
  have hP2 : sCount (N + 2) = P2.card := by
    unfold sCount; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hP1 : sCount (N + 1) = P1.card := by
    unfold sCount; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hP0 : sCount N = P0.card := by
    unfold sCount; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hF1 : fCount (N + 1) = F1.card := by
    unfold fCount; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hP2, hP1, hP0, hF1]
  let idxLast : Fin (N + 2) := Fin.last (N + 1)
  let idxPen : Fin (N + 2) := ⟨N, by omega⟩
  -- Partition P2 into three disjoint pieces:
  -- Q1: dV last = 0 ∧ dH last = 0  (size P1)
  -- Q2: dV last ≠ 0 ∧ dH N = 0     (size 2 * P0)
  -- Q3: (dV last = 0 ∧ dH last ≠ 0) ∨ (dV last ≠ 0 ∧ dH N ≠ 0)  (size 2 * F1)
  let Q1 := P2.filter fun p => p.2 idxLast = 0 ∧ p.1 idxLast = 0
  let Q2 := P2.filter fun p => p.2 idxLast ≠ 0 ∧ p.1 idxPen = 0
  let Q3 := P2.filter fun p =>
    (p.2 idxLast = 0 ∧ p.1 idxLast ≠ 0) ∨ (p.2 idxLast ≠ 0 ∧ p.1 idxPen ≠ 0)
  have hdisj12 : Disjoint Q1 Q2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Q1, Q2, Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1
  have hdisj13 : Disjoint Q1 Q3 := by
    rw [Finset.disjoint_left]; intro p h1 h3
    simp only [Q1, Q3, Finset.mem_filter] at h1 h3
    rcases h3.2 with ⟨_, hne⟩ | ⟨hne, _⟩
    · exact hne h1.2.2
    · exact hne h1.2.1
  have hdisj23 : Disjoint Q2 Q3 := by
    rw [Finset.disjoint_left]; intro p h2 h3
    simp only [Q2, Q3, Finset.mem_filter] at h2 h3
    rcases h3.2 with ⟨heq, _⟩ | ⟨_, hne⟩
    · exact h2.2.1 heq
    · exact hne h2.2.2
  have hunion : (Q1 ∪ Q2) ∪ Q3 = P2 := by
    ext p
    simp only [Q1, Q2, Q3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hp
      by_cases hv : p.2 idxLast = 0
      · by_cases hh : p.1 idxLast = 0
        · exact Or.inl (Or.inl ⟨hp, hv, hh⟩)
        · exact Or.inr ⟨hp, Or.inl ⟨hv, hh⟩⟩
      · by_cases hpen : p.1 idxPen = 0
        · exact Or.inl (Or.inr ⟨hp, hv, hpen⟩)
        · exact Or.inr ⟨hp, Or.inr ⟨hv, hpen⟩⟩
  have hQ1 : Q1.card = P1.card := by
    refine Finset.card_bij (fun p _ => (init3 p.1, init3 p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Q1, P2, P1, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact goodPair_init3 hp.1
    · intro p₁ h1 p₂ h2 heq
      simp only [Q1, Finset.mem_filter] at h1 h2
      have h1' : init3 p₁.1 = init3 p₂.1 := congrArg Prod.fst heq
      have h2' : init3 p₁.2 = init3 p₂.2 := congrArg Prod.snd heq
      exact Prod.ext
        (by rw [← snoc3_init3 p₁.1, ← snoc3_init3 p₂.1, h1', h1.2.2, h2.2.2])
        (by rw [← snoc3_init3 p₁.2, ← snoc3_init3 p₂.2, h2', h1.2.1, h2.2.1])
    · rintro ⟨dH, dV⟩ hp
      simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(snoc3 dH 0, snoc3 dV 0), ?_, Prod.ext (init3_snoc3 _ _) (init3_snoc3 _ _)⟩
      simp only [Q1, P2, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨goodPair_snoc3_zero_zero hp, snoc3_last _ _, snoc3_last _ _⟩
  let NZ : Finset (Fin 3) := Finset.univ.filter fun c => c ≠ 0
  have hNZ : NZ.card = 2 := by decide
  have hQ2 : Q2.card = 2 * P0.card := by
    have hbij : Q2.card = (NZ ×ˢ P0).card := by
      refine Finset.card_bij
        (fun p _ => (p.2 idxLast, (init3 (init3 p.1), init3 (init3 p.2)))) ?_ ?_ ?_
      · intro p hp
        simp only [Q2, P2, P0, NZ, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp ⊢
        exact ⟨hp.2.1, goodPair_init3 (goodPair_init3 hp.1)⟩
      · intro p₁ h1 p₂ h2 heq
        simp only [Q2, P2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hc : p₁.2 idxLast = p₂.2 idxLast := congrArg Prod.fst heq
        have hH0 : init3 (init3 p₁.1) = init3 (init3 p₂.1) := congrArg (fun x => x.2.1) heq
        have hV0 : init3 (init3 p₁.2) = init3 (init3 p₂.2) := congrArg (fun x => x.2.2) heq
        have hHlast1 : p₁.1 idxLast = 0 := by
          by_contra hne
          have := h1.1.2.2 idxLast idxLast hne h1.2.1; omega
        have hHlast2 : p₂.1 idxLast = 0 := by
          by_contra hne
          have := h2.1.2.2 idxLast idxLast hne h2.2.1; omega
        have hVpen1 : p₁.2 idxPen = 0 := by
          by_contra hne
          exact h1.2.1 (h1.1.2.1 idxPen idxLast (by simp [idxPen, idxLast]) hne)
        have hVpen2 : p₂.2 idxPen = 0 := by
          by_contra hne
          exact h2.2.1 (h2.1.2.1 idxPen idxLast (by simp [idxPen, idxLast]) hne)
        have hH1 : init3 p₁.1 = init3 p₂.1 := by
          rw [← snoc3_init3 (init3 p₁.1), ← snoc3_init3 (init3 p₂.1), hH0]
          change snoc3 _ (p₁.1 idxPen) = snoc3 _ (p₂.1 idxPen)
          rw [h1.2.2, h2.2.2]
        have hV1 : init3 p₁.2 = init3 p₂.2 := by
          rw [← snoc3_init3 (init3 p₁.2), ← snoc3_init3 (init3 p₂.2), hV0]
          change snoc3 _ (p₁.2 idxPen) = snoc3 _ (p₂.2 idxPen)
          rw [hVpen1, hVpen2]
        exact Prod.ext
          (by rw [← snoc3_init3 p₁.1, ← snoc3_init3 p₂.1, hH1, hHlast1, hHlast2])
          (by rw [← snoc3_init3 p₁.2, ← snoc3_init3 p₂.2, hV1, hc])
      · rintro ⟨c, ⟨dH, dV⟩⟩ hcd
        simp only [NZ, P0, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hcd
        refine ⟨(snoc3 (snoc3 dH 0) 0, snoc3 (snoc3 dV 0) c), ?_, ?_⟩
        · simp only [Q2, P2, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨goodPair_snoc3_zero_nz hcd.2 c, ?_, ?_⟩
          · simpa [idxLast, snoc3_last] using hcd.1
          · simp [idxPen, snoc3]
        · exact Prod.ext (by simp [idxLast, snoc3_last])
            (Prod.ext (by simp [init3_snoc3]) (by simp [init3_snoc3]))
    rw [hbij, Finset.card_product, hNZ]
  have hQ3 : Q3.card = 2 * F1.card := by
    have hbij : (NZ ×ˢ F1).card = Q3.card := by
      refine Finset.card_bij
        (fun cd _ =>
          if cd.2 (Fin.last N) = 0 then
            (snoc3 cd.2 cd.1, fun _ => 0)
          else
            (snoc3 cd.2 0, snoc3 (fun _ => 0) cd.1)) ?_ ?_ ?_
      · rintro ⟨c, d⟩ hcd
        simp only [NZ, F1, Q3, P2, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and] at hcd ⊢
        by_cases hlast : d (Fin.last N) = 0
        · rw [if_pos hlast]
          have hNoAdjH : NoAdj (snoc3 d c) := by
            intro i j hij hni
            by_cases hj : j.val < N + 1
            · have hi : i.val < N + 1 := by omega
              simp only [snoc3, dif_pos hi, dif_pos hj] at hni ⊢
              exact hcd.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hni
            · have hi : i.val = N := by have := j.isLt; omega
              have hi1 : i.val < N + 1 := by omega
              simp only [snoc3, dif_pos hi1] at hni
              have hieq : (⟨i.val, hi1⟩ : Fin (N + 1)) = Fin.last N := Fin.ext (by simp [hi])
              rw [hieq, hlast] at hni
              exact absurd rfl hni
          refine ⟨⟨hNoAdjH, fun _ _ _ h => absurd rfl h, fun _ _ _ h => absurd rfl h⟩,
            Or.inl ⟨rfl, by simpa [idxLast, snoc3_last] using hcd.1⟩⟩
        · rw [if_neg hlast]
          have hNoAdjV : NoAdj (snoc3 (fun _ : Fin (N + 1) => (0 : Fin 3)) c) := by
            intro i j hij hni
            by_cases hi : i.val < N + 1
            · simp only [snoc3, dif_pos hi] at hni
              exact absurd rfl hni
            · have := j.isLt; omega
          have hHV : ∀ i j : Fin (N + 2), snoc3 d 0 i ≠ 0 →
              snoc3 (fun _ : Fin (N + 1) => (0 : Fin 3)) c j ≠ 0 → i.val < j.val := by
            intro i j hi hj
            have hi1 : i.val < N + 1 := by
              by_contra h; simp [snoc3, h] at hi
            have hj1 : ¬ j.val < N + 1 := by
              intro h; simp [snoc3, h] at hj
            omega
          refine ⟨⟨noAdj_snoc3_zero hcd.2, hNoAdjV, hHV⟩, Or.inr ⟨?_, ?_⟩⟩
          · simpa [idxLast, snoc3_last] using hcd.1
          · simp only [idxPen, snoc3, dif_pos (Nat.lt_succ_self N)]
            exact hlast
      · rintro ⟨c₁, d₁⟩ h1 ⟨c₂, d₂⟩ h2 heq
        simp only [NZ, F1, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        by_cases hl1 : d₁ (Fin.last N) = 0 <;> by_cases hl2 : d₂ (Fin.last N) = 0
        · rw [if_pos hl1, if_pos hl2] at heq
          have hH := congrArg Prod.fst heq
          have hd : d₁ = d₂ := by
            have := congrArg init3 hH
            rwa [init3_snoc3, init3_snoc3] at this
          have hc : c₁ = c₂ := by
            have := congrFun hH idxLast
            simpa [idxLast, snoc3_last] using this
          exact Prod.ext hc hd
        · rw [if_pos hl1, if_neg hl2] at heq
          have hV := congrFun (congrArg Prod.snd heq) idxLast
          simp only [idxLast, snoc3_last] at hV
          exact absurd hV.symm h2.1
        · rw [if_neg hl1, if_pos hl2] at heq
          have hV := congrFun (congrArg Prod.snd heq) idxLast
          simp only [idxLast, snoc3_last] at hV
          exact absurd hV h1.1
        · rw [if_neg hl1, if_neg hl2] at heq
          have hH := congrArg Prod.fst heq
          have hV := congrArg Prod.snd heq
          have hd : d₁ = d₂ := by
            have := congrArg init3 hH
            rwa [init3_snoc3, init3_snoc3] at this
          have hc : c₁ = c₂ := by
            have := congrFun hV idxLast
            simpa [idxLast, snoc3_last] using this
          exact Prod.ext hc hd
      · rintro ⟨dH, dV⟩ hp
        simp only [Q3, P2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp.2 with ⟨hv0, hhne⟩ | ⟨hvne, hpenne⟩
        · have hVzero : dV = fun _ => 0 := by
            funext j
            by_contra hj
            have hlt := hp.1.2.2 idxLast j hhne hj
            have hjlt := j.isLt
            simp only [idxLast, Fin.val_last] at hlt
            omega
          have hHpen : dH idxPen = 0 := by
            by_contra hne
            exact hhne (hp.1.1 idxPen idxLast (by simp [idxPen, idxLast]) hne)
          refine ⟨(dH idxLast, init3 dH), ?_, ?_⟩
          · simp only [NZ, F1, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hhne, noAdj_init3 hp.1.1⟩
          · have hl : init3 dH (Fin.last N) = 0 := hHpen
            rw [if_pos hl]
            exact Prod.ext (snoc3_init3 dH) hVzero.symm
        · have hHlast : dH idxLast = 0 := by
            by_contra hne
            have := hp.1.2.2 idxLast idxLast hne hvne; omega
          have hVinit : init3 dV = fun _ => 0 := by
            funext j
            by_contra hj
            have hlt := hp.1.2.2 idxPen j.castSucc hpenne hj
            have hjlt := j.isLt
            simp only [idxPen, Fin.val_castSucc] at hlt
            omega
          refine ⟨(dV idxLast, init3 dH), ?_, ?_⟩
          · simp only [NZ, F1, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hvne, noAdj_init3 hp.1.1⟩
          · have hl : init3 dH (Fin.last N) ≠ 0 := hpenne
            rw [if_neg hl]
            exact Prod.ext
              (by rw [← hHlast]; exact snoc3_init3 dH)
              (by rw [← hVinit]; exact snoc3_init3 dV)
    rw [← hbij, Finset.card_product, hNZ]
  rw [← hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
    Finset.card_union_of_disjoint hdisj12, hQ1, hQ2, hQ3]

lemma sCount_closed (N : ℕ) :
    27 * (sCount N : ℤ) = (6 * (N : ℤ) + 10) * 2 ^ (N + 2) + (6 * (N : ℤ) - 13) * (-1 : ℤ) ^ N := by
  have haux : ∀ k : ℕ,
      27 * (sCount k : ℤ) =
        (6 * (k : ℤ) + 10) * 2 ^ (k + 2) + (6 * (k : ℤ) - 13) * (-1 : ℤ) ^ k ∧
      27 * (sCount (k + 1) : ℤ) =
        (6 * ((k + 1 : ℕ) : ℤ) + 10) * 2 ^ (k + 3) +
          (6 * ((k + 1 : ℕ) : ℤ) - 13) * (-1 : ℤ) ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      rw [sCount_zero, sCount_one]
      norm_num
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hrec := sCount_add_two k
      have hcast : (sCount (k + 2) : ℤ) =
          (sCount (k + 1) : ℤ) + 2 * (sCount k : ℤ) + 2 * (fCount (k + 1) : ℤ) := by
        exact_mod_cast hrec
      have hf := fCount_closed (k + 1)
      have h1 := ih.1
      have h2 := ih.2
      calc 27 * (sCount (k + 2) : ℤ)
          = 27 * (sCount (k + 1) : ℤ) + 2 * (27 * (sCount k : ℤ)) +
              18 * (3 * (fCount (k + 1) : ℤ)) := by rw [hcast]; ring
        _ = ((6 * ((k + 1 : ℕ) : ℤ) + 10) * 2 ^ (k + 3) +
              (6 * ((k + 1 : ℕ) : ℤ) - 13) * (-1 : ℤ) ^ (k + 1)) +
            2 * ((6 * (k : ℤ) + 10) * 2 ^ (k + 2) + (6 * (k : ℤ) - 13) * (-1 : ℤ) ^ k) +
            18 * (2 ^ (k + 3) - (-1 : ℤ) ^ (k + 1)) := by rw [h1, h2, hf]
        _ = (6 * ((k + 2 : ℕ) : ℤ) + 10) * 2 ^ (k + 4) +
              (6 * ((k + 2 : ℕ) : ℤ) - 13) * (-1 : ℤ) ^ (k + 2) := by
            push_cast; ring
  exact (haux N).1

/-! ### Part 4: Parity formulas, order-5 recurrence, and power series -/

lemma a_closed_unified {n : ℕ} (hn : 1 ≤ n) :
    54 * (a n : ℤ) = 2 * (3 * (n : ℤ) + 8) * 2 ^ (n + 3) -
      (6 * (n : ℤ) - 7) * (-1 : ℤ) ^ n + 27 := by
  have h2a : 2 * (a n : ℤ) = (sCount (n + 1) : ℤ) + 1 := by
    exact_mod_cast two_mul_a_eq_sCount_add_one hn
  have hS := sCount_closed (n + 1)
  calc 54 * (a n : ℤ) = 27 * (2 * (a n : ℤ)) := by ring
    _ = 27 * (sCount (n + 1) : ℤ) + 27 := by rw [h2a]; ring
    _ = (6 * ((n + 1 : ℕ) : ℤ) + 10) * 2 ^ (n + 3) +
          (6 * ((n + 1 : ℕ) : ℤ) - 13) * (-1 : ℤ) ^ (n + 1) + 27 := by rw [hS]
    _ = 2 * (3 * (n : ℤ) + 8) * 2 ^ (n + 3) - (6 * (n : ℤ) - 7) * (-1 : ℤ) ^ n + 27 := by
          push_cast; ring

lemma a_even (n : ℕ) (hn : 1 ≤ n) (heven : n % 2 = 0) :
    27 * (a n : ℤ) = -3 * (n : ℤ) + (2 : ℤ) ^ (n + 3) * (3 * (n : ℤ) + 8) + 17 := by
  have h := a_closed_unified hn
  have hpow : (-1 : ℤ) ^ n = 1 := Even.neg_one_pow (Nat.even_iff.mpr heven)
  rw [hpow] at h
  linarith

lemma a_odd (n : ℕ) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    27 * (a n : ℤ) = 3 * (n : ℤ) + (2 : ℤ) ^ (n + 3) * (3 * (n : ℤ) + 8) + 10 := by
  have h := a_closed_unified hn
  have hpow : (-1 : ℤ) ^ n = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
  rw [hpow] at h
  linarith

lemma a_recurrence (n : ℕ) (hn : 6 ≤ n) :
    (a n : ℤ) = 3 * a (n - 1) + a (n - 2) - 7 * a (n - 3) + 4 * a (n - 5) := by
  set k := n - 5
  have hk1 : 1 ≤ k := by omega
  have heq0 : n = k + 5 := by omega
  have heq1 : n - 1 = k + 4 := by omega
  have heq2 : n - 2 = k + 3 := by omega
  have heq3 : n - 3 = k + 2 := by omega
  rw [heq1, heq2, heq3, heq0]
  have h5 := a_closed_unified (n := k + 5) (by omega)
  have h4 := a_closed_unified (n := k + 4) (by omega)
  have h3 := a_closed_unified (n := k + 3) (by omega)
  have h2 := a_closed_unified (n := k + 2) (by omega)
  have h0 := a_closed_unified (n := k) hk1
  have h54 : 54 * ((a (k + 5) : ℤ) - (3 * a (k + 4) + a (k + 3) - 7 * a (k + 2) + 4 * a k)) = 0 := by
    calc 54 * ((a (k + 5) : ℤ) - (3 * a (k + 4) + a (k + 3) - 7 * a (k + 2) + 4 * a k))
        = (54 * (a (k + 5) : ℤ)) - 3 * (54 * (a (k + 4) : ℤ)) - (54 * (a (k + 3) : ℤ)) +
            7 * (54 * (a (k + 2) : ℤ)) - 4 * (54 * (a k : ℤ)) := by ring
      _ = (2 * (3 * ((k + 5 : ℕ) : ℤ) + 8) * 2 ^ (k + 8) -
            (6 * ((k + 5 : ℕ) : ℤ) - 7) * (-1 : ℤ) ^ (k + 5) + 27) -
          3 * (2 * (3 * ((k + 4 : ℕ) : ℤ) + 8) * 2 ^ (k + 7) -
            (6 * ((k + 4 : ℕ) : ℤ) - 7) * (-1 : ℤ) ^ (k + 4) + 27) -
          (2 * (3 * ((k + 3 : ℕ) : ℤ) + 8) * 2 ^ (k + 6) -
            (6 * ((k + 3 : ℕ) : ℤ) - 7) * (-1 : ℤ) ^ (k + 3) + 27) +
          7 * (2 * (3 * ((k + 2 : ℕ) : ℤ) + 8) * 2 ^ (k + 5) -
            (6 * ((k + 2 : ℕ) : ℤ) - 7) * (-1 : ℤ) ^ (k + 2) + 27) -
          4 * (2 * (3 * (k : ℤ) + 8) * 2 ^ (k + 3) -
            (6 * (k : ℤ) - 7) * (-1 : ℤ) ^ k + 27) := by rw [h5, h4, h3, h2, h0]
      _ = 0 := by push_cast; ring
  omega

lemma a_zero : (a 0 : ℤ) = 0 := by simp [a]
lemma a_one : (a 1 : ℤ) = 7 := by have := a_odd 1 (by omega) rfl; omega
lemma a_two : (a 2 : ℤ) = 17 := by have := a_even 2 (by omega) rfl; omega
lemma a_three : (a 3 : ℤ) = 41 := by have := a_odd 3 (by omega) rfl; omega
lemma a_four : (a 4 : ℤ) = 95 := by have := a_even 4 (by omega) rfl; omega
lemma a_five : (a 5 : ℤ) = 219 := by have := a_odd 5 (by omega) rfl; omega

open PowerSeries in
lemma a_gf :
    (1 - X) * (1 + X) ^ 2 * (1 - 2 * X) ^ 2 * PowerSeries.mk (fun n => (a n : ℤ)) =
      X * (7 - 4 * X - 17 * X ^ 2 + 4 * X ^ 3 + 12 * X ^ 4) := by
  have hpoly : ((1 - X) * (1 + X) ^ 2 * (1 - 2 * X) ^ 2 : PowerSeries ℤ) =
      1 - 3 * X - X ^ 2 + 7 * X ^ 3 - 4 * X ^ 5 := by ring
  have hrhs : (X * (7 - 4 * X - 17 * X ^ 2 + 4 * X ^ 3 + 12 * X ^ 4) : PowerSeries ℤ) =
      7 * X - 4 * X ^ 2 - 17 * X ^ 3 + 4 * X ^ 4 + 12 * X ^ 5 := by ring
  rw [hpoly, hrhs]
  set F : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
  have hF : ∀ n, PowerSeries.coeff n F = (a n : ℤ) := fun n => PowerSeries.coeff_mk n _
  ext k
  have hLHS :
      PowerSeries.coeff k ((1 - 3 * X - X ^ 2 + 7 * X ^ 3 - 4 * X ^ 5) * F) =
        PowerSeries.coeff k F - 3 * PowerSeries.coeff k (X * F) -
          PowerSeries.coeff k (X ^ 2 * F) + 7 * PowerSeries.coeff k (X ^ 3 * F) -
          4 * PowerSeries.coeff k (X ^ 5 * F) := by
    have hsplit : (1 - 3 * X - X ^ 2 + 7 * X ^ 3 - 4 * X ^ 5) * F =
        F - (3 : ℤ) • (X * F) - X ^ 2 * F + (7 : ℤ) • (X ^ 3 * F) - (4 : ℤ) • (X ^ 5 * F) := by
      simp only [zsmul_eq_mul]; ring
    rw [hsplit]
    simp only [map_sub, map_add, map_zsmul]
    simp only [smul_eq_mul]
  rw [hLHS]
  have hX1 : PowerSeries.coeff k (X * F) = if 1 ≤ k then (a (k - 1) : ℤ) else 0 := by
    rw [← pow_one X, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [hF]
  have hX2 : PowerSeries.coeff k (X ^ 2 * F) = if 2 ≤ k then (a (k - 2) : ℤ) else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [hF]
  have hX3 : PowerSeries.coeff k (X ^ 3 * F) = if 3 ≤ k then (a (k - 3) : ℤ) else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [hF]
  have hX5 : PowerSeries.coeff k (X ^ 5 * F) = if 5 ≤ k then (a (k - 5) : ℤ) else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [hF]
  rw [hF, hX1, hX2, hX3, hX5]
  have hR : PowerSeries.coeff k
      (7 * X - 4 * X ^ 2 - 17 * X ^ 3 + 4 * X ^ 4 + 12 * X ^ 5 : PowerSeries ℤ) =
      (if k = 1 then 7 else 0) - (if k = 2 then 4 else 0) - (if k = 3 then 17 else 0) +
      (if k = 4 then 4 else 0) + (if k = 5 then 12 else 0) := by
    have hsm : (7 * X - 4 * X ^ 2 - 17 * X ^ 3 + 4 * X ^ 4 + 12 * X ^ 5 : PowerSeries ℤ) =
        (7 : ℤ) • X - (4 : ℤ) • X ^ 2 - (17 : ℤ) • X ^ 3 + (4 : ℤ) • X ^ 4 +
          (12 : ℤ) • X ^ 5 := by
      simp [zsmul_eq_mul]
    rw [hsm]
    simp only [map_add, map_sub, map_zsmul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    split_ifs <;> ring
  rw [hR]
  match k with
  | 0 => simp [a_zero]
  | 1 => simp [a_zero, a_one]
  | 2 => simp [a_zero, a_one, a_two]
  | 3 => simp [a_zero, a_one, a_two, a_three]
  | 4 => simp [a_one, a_two, a_three, a_four]
  | 5 => simp [a_zero, a_two, a_three, a_four, a_five]
  | k + 6 =>
    have hrec := a_recurrence (k + 6) (by omega)
    simp only [show 1 ≤ k + 6 by omega, show 2 ≤ k + 6 by omega, show 3 ≤ k + 6 by omega,
      show 5 ≤ k + 6 by omega, show k + 6 ≠ 1 by omega, show k + 6 ≠ 2 by omega,
      show k + 6 ≠ 3 by omega, show k + 6 ≠ 4 by omega, show k + 6 ≠ 5 by omega,
      if_true, if_false]
    linarith

end OMA.A194772Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a194772.main :=
  ⟨OMA.A194772Proof.a_recurrence, OMA.A194772Proof.a_gf,
   OMA.A194772Proof.a_even, OMA.A194772Proof.a_odd⟩
