import OMAStatements.S_oeis_a198256
import Mathlib

namespace OMA.A198256Proof

open OMA.S_oeis_a198256

/-! ### Part 1: 8-state automaton representation and structural theorem for meanders -/

/-- The 8 directed states `(isL, dir)` where `true` = `L`, `false` = `R`, and `dir : ZMod 4`. -/
private abbrev q6 := Bool × ZMod 4

private def q3 : q6 := (true, 0)

/-- Next state given current state `v` and transition bit `flip : Bool`:
- `flip = false` (same letter): `L_d ↦ L_{d+1}`, `R_d ↦ R_{d-1}`
- `flip = true` (change letter): `L_d ↦ R_d`, `R_d ↦ L_d`. -/
private def q4 : q6 → Bool → q6
  | (true, d),  false => (true, d + 1)
  | (true, d),  true  => (false, d)
  | (false, d), false => (false, d - 1)
  | (false, d), true  => (true, d)

private lemma v5 (v : q6) (b : Bool) : (q4 v b).1 = xor v.1 b := by
  rcases v with ⟨_ | _, d⟩ <;> cases b <;> rfl

/-- q6 visited by word `S` at step `i`. -/
private def y4 {n : ℕ} (S : Fin (4 * (n + 1)) → Bool) (i : Fin (4 * (n + 1))) : q6 :=
  (S i, dirAt S i.1)

private lemma x6 {n : ℕ} {S : Fin (4 * (n + 1)) → Bool} (h0 : S ⟨0, by omega⟩ = true) :
    y4 S ⟨0, by omega⟩ = q3 := by
  simp only [y4, q3, dirAt, Prod.mk.injEq, and_true]
  exact h0

private lemma y1 {n : ℕ} (S : Fin (4 * (n + 1)) → Bool) {i : ℕ} (hi : i + 1 < 4 * (n + 1)) :
    y4 S ⟨i + 1, hi⟩ = q4 (y4 S ⟨i, by omega⟩) (xor (S ⟨i, by omega⟩) (S ⟨i + 1, hi⟩)) := by
  unfold y4
  conv_lhs => unfold dirAt
  rw [dif_pos hi]
  cases h1 : S ⟨i, by omega⟩ <;> cases h2 : S ⟨i + 1, hi⟩ <;> simp [q4, h1, h2]

/-- Number of visits to `(true, d)` and `(false, d)`. -/
private def q5 {n : ℕ} (S : Fin (4 * (n + 1)) → Bool) (v : q6) : ℕ :=
  (Finset.univ.filter (fun i : Fin (4 * (n + 1)) => y4 S i = v)).card

private lemma t7 {n : ℕ} (S : Fin (4 * (n + 1)) → Bool) (d : ZMod 4) :
    q5 S (true, d) + q5 S (false, d) =
      (Finset.univ.filter (fun i : Fin (4 * (n + 1)) => dirAt S i.1 = d)).card := by
  unfold q5
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, y4, Prod.mk.injEq]
    cases S i <;> simp
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, y4, Prod.mk.injEq] at h1 h2
    rw [h1.2.1] at h2; cases h2.2.1

/-- Key group-transition characterization:
`q4 v b ∈ {(true, c), (false, c - 1)} ↔ v ∈ {(true, c - 1), (false, c)}`. -/
private lemma v7 (v : q6) (b : Bool) (c : ZMod 4) :
    (q4 v b = (true, c) ∨ q4 v b = (false, c - 1)) ↔
    (v = (true, c - 1) ∨ v = (false, c)) := by
  rcases v with ⟨_ | _, d⟩ <;> cases b <;> fin_cases d <;> fin_cases c <;> decide

/-- Structural theorem for meanders:
every meander has equal number `k + 1` of `L`s in every direction `d : ZMod 4`,
and ends at either `(true, 3)` or `(false, 0)` (so adding one step closes back to `(true, 0)`). -/
private lemma s9 {n : ℕ} {S : Fin (4 * (n + 1)) → Bool} (hM : IsMeander n S) :
    (∀ d : ZMod 4, q5 S (true, d) = q5 S (true, 0)) ∧
    1 ≤ q5 S (true, 0) ∧ q5 S (true, 0) ≤ n + 1 ∧
    (y4 S ⟨4 * (n + 1) - 1, by omega⟩ = (true, 3) ∨
     y4 S ⟨4 * (n + 1) - 1, by omega⟩ = (false, 0)) := by
  have hsum : ∀ d : ZMod 4, q5 S (true, d) + q5 S (false, d) = n + 1 := fun d => by
    rw [t7, hM.2 d]
  have hge1 : 1 ≤ q5 S (true, 0) := by
    have hst0 : y4 S ⟨0, by omega⟩ = (true, 0) := x6 hM.1
    exact Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst0⟩⟩
  have hle : q5 S (true, 0) ≤ n + 1 := by have := hsum 0; omega
  -- For every c : ZMod 4, double-count steps i ∈ Fin (4*(n+1) - 1) entering G c = {(true, c), (false, c-1)}
  have hbal : ∀ c : ZMod 4,
      q5 S (true, c) = q5 S (true, c - 1) ∧
      ((c = 0) ↔ (y4 S ⟨4 * (n + 1) - 1, by omega⟩ = (true, c - 1) ∨
                   y4 S ⟨4 * (n + 1) - 1, by omega⟩ = (false, c))) := by
    intro c
    let L := 4 * (n + 1)
    let P_in : q6 → Prop := fun v => v = (true, c) ∨ v = (false, c - 1)
    let P_out : q6 → Prop := fun v => v = (true, c - 1) ∨ v = (false, c)
    have hstep_iff : ∀ i : Fin (L - 1), P_in (y4 S ⟨i.1 + 1, by omega⟩) ↔ P_out (y4 S ⟨i.1, by omega⟩) := by
      intro i
      rw [y1 S (by omega)]
      exact v7 _ _ c
    have hcard_eq :
        (Finset.univ.filter (fun i : Fin (L - 1) => P_in (y4 S ⟨i.1 + 1, by omega⟩))).card =
        (Finset.univ.filter (fun i : Fin (L - 1) => P_out (y4 S ⟨i.1, by omega⟩))).card := by
      congr 1; ext i; simp [hstep_iff i]
    -- Relate LHS to q5 S (true, c) + q5 S (false, c - 1) - 1_{c = 0}
    have hLHS :
        (Finset.univ.filter (fun i : Fin (L - 1) => P_in (y4 S ⟨i.1 + 1, by omega⟩))).card +
        (if c = 0 then 1 else 0) =
        q5 S (true, c) + q5 S (false, c - 1) := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : Fin L => y4 S i = (true, c)))
          (Finset.univ.filter (fun i : Fin L => y4 S i = (false, c - 1))) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      have hunion :
          (Finset.univ.filter (fun i : Fin L => y4 S i = (true, c))) ∪
          (Finset.univ.filter (fun i : Fin L => y4 S i = (false, c - 1))) =
          Finset.univ.filter (fun i : Fin L => P_in (y4 S i)) := by
        ext i; simp [P_in]
      rw [q5, q5, ← Finset.card_union_of_disjoint hdisj, hunion]
      have hsplit : (Finset.univ : Finset (Fin L)) =
          insert ⟨0, by omega⟩
            ((Finset.univ : Finset (Fin (L - 1))).image (fun i : Fin (L - 1) => ⟨i.1 + 1, by omega⟩)) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        by_cases hx : x.1 = 0
        · exact Or.inl (Fin.ext hx)
        · exact Or.inr ⟨⟨x.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [hsplit, Finset.filter_insert]
      have hnotmem : (⟨0, by omega⟩ : Fin L) ∉
          ((Finset.univ : Finset (Fin (L - 1))).image (fun i : Fin (L - 1) => (⟨i.1 + 1, by omega⟩ : Fin L))).filter
            (fun i => P_in (y4 S i)) := by
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, not_and]
        rintro ⟨i, hi⟩ _; have := congrArg Fin.val hi; dsimp at this; omega
      have hinj : Function.Injective (fun i : Fin (L - 1) => (⟨i.1 + 1, by omega⟩ : Fin L)) := by
        intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
      have himg : (((Finset.univ : Finset (Fin (L - 1))).image
            (fun i : Fin (L - 1) => (⟨i.1 + 1, by omega⟩ : Fin L))).filter
            (fun i => P_in (y4 S i))).card =
          (Finset.univ.filter (fun i : Fin (L - 1) => P_in (y4 S ⟨i.1 + 1, by omega⟩))).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
      have h0iff : P_in (y4 S ⟨0, by omega⟩) ↔ c = 0 := by
        rw [x6 hM.1]; simp [P_in, q3, eq_comm]
      by_cases hc : c = 0
      · rw [if_pos (h0iff.mpr hc), if_pos hc, Finset.card_insert_of_notMem hnotmem, himg]
      · rw [if_neg (fun h => hc (h0iff.mp h)), if_neg hc, himg, add_zero]
    -- Relate RHS to q5 S (true, c - 1) + q5 S (false, c) - 1_{P_out (y4 S last)}
    have hRHS :
        (Finset.univ.filter (fun i : Fin (L - 1) => P_out (y4 S ⟨i.1, by omega⟩))).card +
        (if P_out (y4 S ⟨L - 1, by omega⟩) then 1 else 0) =
        q5 S (true, c - 1) + q5 S (false, c) := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : Fin L => y4 S i = (true, c - 1)))
          (Finset.univ.filter (fun i : Fin L => y4 S i = (false, c))) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      have hunion :
          (Finset.univ.filter (fun i : Fin L => y4 S i = (true, c - 1))) ∪
          (Finset.univ.filter (fun i : Fin L => y4 S i = (false, c))) =
          Finset.univ.filter (fun i : Fin L => P_out (y4 S i)) := by
        ext i; simp [P_out]
      rw [q5, q5, ← Finset.card_union_of_disjoint hdisj, hunion]
      have hsplit : (Finset.univ : Finset (Fin L)) =
          insert ⟨L - 1, by omega⟩
            ((Finset.univ : Finset (Fin (L - 1))).image (fun i : Fin (L - 1) => ⟨i.1, by omega⟩)) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        by_cases hx : x.1 < L - 1
        · exact Or.inr ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
        · exact Or.inl (Fin.ext (by have := x.2; dsimp; omega))
      rw [hsplit, Finset.filter_insert]
      have hnotmem : (⟨L - 1, by omega⟩ : Fin L) ∉
          ((Finset.univ : Finset (Fin (L - 1))).image (fun i : Fin (L - 1) => (⟨i.1, by omega⟩ : Fin L))).filter
            (fun i => P_out (y4 S i)) := by
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, not_and]
        rintro ⟨i, hi⟩ _; have := congrArg Fin.val hi; dsimp at this; omega
      have hinj : Function.Injective (fun i : Fin (L - 1) => (⟨i.1, by omega⟩ : Fin L)) := by
        intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
      have himg : (((Finset.univ : Finset (Fin (L - 1))).image
            (fun i : Fin (L - 1) => (⟨i.1, by omega⟩ : Fin L))).filter
            (fun i => P_out (y4 S i))).card =
          (Finset.univ.filter (fun i : Fin (L - 1) => P_out (y4 S ⟨i.1, by omega⟩))).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
      by_cases hp : P_out (y4 S ⟨L - 1, by omega⟩)
      · rw [if_pos hp, if_pos hp, Finset.card_insert_of_notMem hnotmem, himg]
      · rw [if_neg hp, if_neg hp, himg, add_zero]
    have hs1 := hsum c
    have hs2 := hsum (c - 1)
    by_cases hc : c = 0 <;> by_cases hp : P_out (y4 S ⟨L - 1, by omega⟩)
    · rw [if_pos hc] at hLHS; rw [if_pos hp] at hRHS
      refine ⟨by omega, ?_⟩
      dsimp only [P_out, L] at hp
      exact ⟨fun _ => hp, fun _ => hc⟩
    · rw [if_pos hc] at hLHS; rw [if_neg hp] at hRHS; omega
    · rw [if_neg hc] at hLHS; rw [if_pos hp] at hRHS; omega
    · rw [if_neg hc] at hLHS; rw [if_neg hp] at hRHS
      refine ⟨by omega, ?_⟩
      dsimp only [P_out, L] at hp
      exact ⟨fun h => absurd h hc, fun h => absurd h hp⟩
  refine ⟨?_, hge1, hle, ?_⟩
  · intro d
    have h1 := (hbal 1).1
    have h2 := (hbal 2).1
    have h3 := (hbal 3).1
    rw [show (1 : ZMod 4) - 1 = 0 by decide] at h1
    rw [show (2 : ZMod 4) - 1 = 1 by decide] at h2
    rw [show (3 : ZMod 4) - 1 = 2 by decide] at h3
    fin_cases d
    · rfl
    · exact h1
    · exact h2.trans h1
    · exact h3.trans (h2.trans h1)
  · have h0 := (hbal 0).2.mp rfl
    simpa [show (0 : ZMod 4) - 1 = 3 by decide] using h0

/-! ### Part 2: Case `k = n` (all `L`s) has count 1 -/

private lemma w7 (n : ℕ) :
    (Finset.univ.filter (fun S : Fin (4 * (n + 1)) → Bool =>
      IsMeander n S ∧ q5 S (true, 0) = n + 1)).card = 1 := by
  have huniq : Finset.univ.filter (fun S : Fin (4 * (n + 1)) → Bool =>
      IsMeander n S ∧ q5 S (true, 0) = n + 1) = {fun _ => true} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hM, hx0⟩
      have hst := s9 hM
      funext i
      by_contra hne
      have hfalse : S i = false := by cases h : S i <;> simp_all
      have hy0 : q5 S (false, dirAt S i.1) = 0 := by
        have h1 := t7 S (dirAt S i.1)
        rw [hM.2 (dirAt S i.1), hst.1 (dirAt S i.1), hx0] at h1
        omega
      have hpos : 0 < q5 S (false, dirAt S i.1) :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [y4, hfalse]⟩⟩
      omega
    · rintro rfl
      have hdir : ∀ i : ℕ, i < 4 * (n + 1) → dirAt (fun _ : Fin (4 * (n + 1)) => true) i = (i : ZMod 4) := by
        intro i
        induction i with
        | zero => intro _; simp [dirAt]
        | succ i ih =>
          intro hi
          unfold dirAt
          rw [dif_pos hi, ih (by omega)]
          simp [Nat.cast_add]
      have hcard_d : ∀ d : ZMod 4,
          (Finset.univ.filter (fun i : Fin (4 * (n + 1)) =>
            dirAt (fun _ : Fin (4 * (n + 1)) => true) i.1 = d)).card = n + 1 := by
        intro d
        have hbij : Finset.univ.filter (fun i : Fin (4 * (n + 1)) =>
            dirAt (fun _ : Fin (4 * (n + 1)) => true) i.1 = d) =
            (Finset.univ : Finset (Fin (n + 1))).image
              (fun q : Fin (n + 1) => ⟨4 * q.1 + d.val, by have := q.2; have := d.val_lt; omega⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hdir i.1 i.2]
          constructor
          · intro h
            refine ⟨⟨i.1 / 4, by omega⟩, Fin.ext ?_⟩
            have hmod : i.1 % 4 = d.val := by
              have h1 : ((i.1 : ZMod 4).val) = d.val := congrArg ZMod.val h
              rwa [ZMod.val_natCast] at h1
            dsimp; omega
          · rintro ⟨q, rfl⟩
            dsimp
            have h1 : ((4 * q.1 + d.val : ℕ) : ZMod 4) = (d.val : ZMod 4) := by
              push_cast
              have h4 : (4 : ZMod 4) = 0 := by decide
              rw [h4, zero_mul, zero_add]
            rw [h1, ZMod.natCast_zmod_val]
        rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
          have := congrArg Fin.val hab; dsimp at this; omega)), Finset.card_univ, Fintype.card_fin]
      refine ⟨⟨rfl, hcard_d⟩, ?_⟩
      unfold q5
      have heq : Finset.univ.filter (fun i : Fin (4 * (n + 1)) => y4 (fun _ => true) i = (true, 0)) =
          Finset.univ.filter (fun i : Fin (4 * (n + 1)) => dirAt (fun _ : Fin (4 * (n + 1)) => true) i.1 = 0) := by
        ext i; simp [y4]
      rw [heq, hcard_d 0]
  rw [huniq, Finset.card_singleton]

/-! ### Part 3: Arborescences and BEST bijection for fixed `0 ≤ k < n` -/

/-- Out-degree of each state in a meander with `k + 1` visits to each `L_d` and `n - k` to each `R_d`. -/
private def r6 (n k : ℕ) : q6 → ℕ
  | (true, _)  => k + 1
  | (false, _) => n - k

private lemma u9 {n k : ℕ} (hk : k < n) (v : q6) : 1 ≤ r6 n k v := by
  rcases v with ⟨_ | _, d⟩ <;> simp only [r6] <;> omega

private lemma y2 {n k : ℕ} (hk : k < n) : ∑ v : q6, r6 n k v = 4 * (n + 1) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, r6, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  omega

/-- The 7 non-root states encoded as `Fin 7`:
`0..2` = `(true, 1..3)`, `3..6` = `(false, 0..3)`. -/
private def r0 : Fin 7 → q6
  | ⟨0, _⟩ => (true, 1)
  | ⟨1, _⟩ => (true, 2)
  | ⟨2, _⟩ => (true, 3)
  | ⟨3, _⟩ => (false, 0)
  | ⟨4, _⟩ => (false, 1)
  | ⟨5, _⟩ => (false, 2)
  | ⟨6, _⟩ => (false, 3)

/-- Functional step map on `q6` induced by a 7-bit last-exit choice `T : Fin 7 → Bool`. -/
private def s5 (T : Fin 7 → Bool) : q6 → q6
  | (true, d) =>
    if d = 0 then q3
    else if d = 1 then q4 (true, 1) (T 0)
    else if d = 2 then q4 (true, 2) (T 1)
    else q4 (true, 3) (T 2)
  | (false, d) =>
    if d = 0 then q4 (false, 0) (T 3)
    else if d = 1 then q4 (false, 1) (T 4)
    else if d = 2 then q4 (false, 2) (T 5)
    else q4 (false, 3) (T 6)

private def x3 (T : Fin 7 → Bool) : Bool :=
  decide (∀ v : q6, (s5 T)^[8] v = q3)

private lemma x9 (T : Fin 7 → Bool) :
    x3 T = true ↔ ∀ v : q6, (s5 T)^[8] v = q3 :=
  decide_eq_true_iff

private def q8 {m : ℕ} (f : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun j : Fin m => f j = true)).card

/-- Last-exit 7-bit choice extracted from a full local exit profile `P`. -/
private def q7 {n k : ℕ} (hk : k < n) (P : ∀ v : q6, Fin (r6 n k v) → Bool) :
    Fin 7 → Bool :=
  fun i => P (r0 i) ⟨r6 n k (r0 i) - 1, by have := u9 hk (r0 i); omega⟩

/-- Local exit stack profile for `(n, k)` (`k < n`):
at each state `v`, a list of `r6 n k v` exit bits satisfying flow balance and arborescence. -/
private def r2 {n k : ℕ} (hk : k < n) (P : ∀ v : q6, Fin (r6 n k v) → Bool) : Prop :=
  (∀ d : ZMod 4, q8 (P (false, d)) = q8 (P (true, d - 1))) ∧
  x3 (q7 hk P) = true

private instance {n k : ℕ} (hk : k < n) (P : ∀ v : q6, Fin (r6 n k v) → Bool) :
    Decidable (r2 hk P) := by
  unfold r2; infer_instance

/-- Closing transition bit at step `i` of a meander `S` (wraps last step back to `(true, 0)`). -/
private def r5 {n : ℕ} (S : Fin (4 * (n + 1)) → Bool) (i : Fin (4 * (n + 1))) : Bool :=
  if h : i.1 + 1 < 4 * (n + 1) then
    xor (S i) (S ⟨i.1 + 1, h⟩)
  else
    xor (S i) true

private lemma t8 {n : ℕ} {S : Fin (4 * (n + 1)) → Bool} (hM : IsMeander n S)
    (i : Fin (4 * (n + 1))) :
    q4 (y4 S i) (r5 S i) =
      if h : i.1 + 1 < 4 * (n + 1) then y4 S ⟨i.1 + 1, h⟩ else q3 := by
  unfold r5
  split_ifs with h
  · exact (y1 S h).symm
  · have hlast : i = ⟨4 * (n + 1) - 1, by omega⟩ := Fin.ext (by have := i.2; dsimp; omega)
    rw [hlast]
    have hend := (s9 hM).2.2.2
    rcases hend with h1 | h2
    · rw [h1]; have hS : S ⟨4 * (n + 1) - 1, by omega⟩ = true := congrArg Prod.fst h1
      rw [hS]; decide
    · rw [h2]; have hS : S ⟨4 * (n + 1) - 1, by omega⟩ = false := congrArg Prod.fst h2
      rw [hS]; decide

/-- Sorted list of visit indices to state `v` in a word `S`. -/
private def r1 {n : ℕ} (S : Fin (4 * (n + 1)) → Bool) (v : q6) : List (Fin (4 * (n + 1))) :=
  (List.finRange (4 * (n + 1))).filter (fun i => decide (y4 S i = v))

private lemma r9 {n : ℕ} (S : Fin (4 * (n + 1)) → Bool) (v : q6) :
    (r1 S v).Pairwise (· < ·) := by
  unfold r1
  exact List.Pairwise.filter _ (List.pairwise_lt_finRange (4 * (n + 1)))

private lemma q9 {n : ℕ} (S : Fin (4 * (n + 1)) → Bool) (v : q6) :
    (r1 S v).length = q5 S v := by
  unfold q5
  rw [← List.toFinset_card_of_nodup ((r9 S v).imp ne_of_lt)]
  congr 1; ext i
  simp [r1, List.mem_finRange]

private lemma s4 {n : ℕ} (S : Fin (4 * (n + 1)) → Bool) (v : q6) (i : Fin (4 * (n + 1))) :
    i ∈ r1 S v ↔ y4 S i = v := by
  simp [r1, List.mem_finRange]

/-- Forward map: extract the local exit stack profile from a meander `S` with `q5 S (true, 0) = k + 1`. -/
private def r3 {n k : ℕ} (hk : k < n) (S : Fin (4 * (n + 1)) → Bool)
    (hdeg : ∀ v : q6, q5 S v = r6 n k v) :
    ∀ v : q6, Fin (r6 n k v) → Bool :=
  fun v j =>
    r5 S ((r1 S v)[j.1]'(by rw [q9, hdeg v]; exact j.2))

/-- Helper: every element of a strictly increasing list is ≤ its last element. -/
private lemma v2 {α : Type*} [LinearOrder α] :
    ∀ (l : List α) (hl : l.Pairwise (· < ·)) (hpos : 0 < l.length) (x : α),
      x ∈ l → x ≤ l[l.length - 1] := by
  intro l
  induction l with
  | nil => intro _ hpos; simp at hpos
  | cons a tl ih =>
    intro hl hpos x hx
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx; simp
    | cons b tl' =>
      rw [List.pairwise_cons] at hl
      simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ]
      rcases List.mem_cons.mp hx with rfl | hmem
      · have hlt := hl.1 (b :: tl')[(b :: tl').length - 1] (List.getElem_mem _)
        exact le_of_lt hlt
      · exact ih hl.2 (by simp) x hmem

private lemma s3 {n k : ℕ} {S : Fin (4 * (n + 1)) → Bool}
    (hM : IsMeander n S) (hx0 : q5 S (true, 0) = k + 1) :
    ∀ v : q6, q5 S v = r6 n k v := by
  have hst := s9 hM
  rintro ⟨_ | _, d⟩
  · have hsum := t7 S d
    rw [hM.2 d, hst.1 d, hx0] at hsum
    simp only [r6]; omega
  · rw [hst.1 d, hx0]; rfl

private lemma t9 (d : ZMod 4) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
  revert d; decide

/-- General step-map equality for `q7` of any stack profile `P`. -/
private lemma t5 {n k : ℕ} (hk : k < n)
    (P : ∀ v : q6, Fin (r6 n k v) → Bool) (v : q6) (hv : v ≠ q3) :
    s5 (q7 hk P) v =
      q4 v (P v ⟨r6 n k v - 1, by have := u9 hk v; omega⟩) := by
  rcases v with ⟨_ | _, d⟩
  · rcases t9 d with rfl | rfl | rfl | rfl
    · dsimp only [s5, q7, r0]; rw [if_pos rfl]
    · dsimp only [s5, q7, r0]; rw [if_neg (by decide), if_pos rfl]
    · dsimp only [s5, q7, r0]; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
    · dsimp only [s5, q7, r0]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  · rcases t9 d with rfl | rfl | rfl | rfl
    · exact absurd rfl hv
    · dsimp only [s5, q7, r0]; rw [if_neg (by decide), if_pos rfl]
    · dsimp only [s5, q7, r0]; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
    · dsimp only [s5, q7, r0]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]

/-- The forward map `r3` always produces a valid stack profile! -/
private lemma w3 {n k : ℕ} (hk : k < n) {S : Fin (4 * (n + 1)) → Bool}
    (hM : IsMeander n S) (hx0 : q5 S (true, 0) = k + 1) :
    r2 hk (r3 hk S (s3 hM hx0)) := by
  have hdeg := s3 hM hx0
  let P := r3 hk S hdeg
  constructor
  · -- Flow balance: q8 (P (false, d)) = q8 (P (true, d - 1))
    -- Express q8 (P v) as #{i | y4 S i = v ∧ r5 S i = true}
    have hcnt_eq : ∀ v : q6, q8 (P v) =
        (Finset.univ.filter (fun i : Fin (4 * (n + 1)) => y4 S i = v ∧ r5 S i = true)).card := by
      intro v
      unfold q8 P r3
      refine Finset.card_bij (fun j _ => (r1 S v)[j.1]'(by rw [q9, hdeg v]; exact j.2)) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨(s4 S v _).mp (List.getElem_mem _), hj⟩
      · intro j₁ _ j₂ _ heq
        have hnd : (r1 S v).Nodup := (r9 S v).imp ne_of_lt
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hmem := (s4 S v i).mpr hi.1
        rcases List.getElem_of_mem hmem with ⟨idx, hidx, hget⟩
        refine ⟨⟨idx, by rw [q9, hdeg v] at hidx; exact hidx⟩, ?_, hget⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hget, hi.2]
    have hcnt_false : ∀ v : q6,
        (Finset.univ.filter (fun i : Fin (4 * (n + 1)) => y4 S i = v ∧ r5 S i = false)).card +
        q8 (P v) = r6 n k v := by
      intro v
      rw [hcnt_eq v, ← Finset.card_union_of_disjoint]
      · have hu : Finset.univ.filter (fun i : Fin (4 * (n + 1)) => y4 S i = v ∧ r5 S i = false) ∪
            Finset.univ.filter (fun i : Fin (4 * (n + 1)) => y4 S i = v ∧ r5 S i = true) =
            Finset.univ.filter (fun i : Fin (4 * (n + 1)) => y4 S i = v) := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases r5 S i <;> simp
        rw [hu]; exact hdeg v
      · rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2.2] at h2; cases h2.2.2
    -- In the closed walk, #{i | q4 (y4 S i) (r5 S i) = (true, d)} = q5 S (true, d) = k + 1
    intro d
    let nxt : Fin (4 * (n + 1)) → Fin (4 * (n + 1)) :=
      fun i => if h : i.1 + 1 < 4 * (n + 1) then ⟨i.1 + 1, h⟩ else ⟨0, by omega⟩
    have hnxt_bij : Function.Bijective nxt := by
      refine ⟨fun a b hab => ?_, fun j => ?_⟩
      · simp only [nxt] at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
        · have := congrArg Fin.val hab; dsimp at this; omega
        · have := congrArg Fin.val hab; dsimp at this; omega
        · exact Fin.ext (by have := a.2; have := b.2; omega)
      · by_cases hj : j.1 = 0
        · refine ⟨⟨4 * (n + 1) - 1, by omega⟩, ?_⟩
          simp only [nxt, show ¬(4 * (n + 1) - 1 + 1 < 4 * (n + 1)) by omega, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
          simp only [nxt, show j.1 - 1 + 1 < 4 * (n + 1) by have := j.2; omega, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
    have hst_nxt : ∀ i : Fin (4 * (n + 1)), y4 S (nxt i) = q4 (y4 S i) (r5 S i) := by
      intro i
      rw [t8 hM i]
      simp only [nxt]
      split_ifs with h
      · rfl
      · exact x6 hM.1
    have hin_card : (Finset.univ.filter (fun i : Fin (4 * (n + 1)) =>
        q4 (y4 S i) (r5 S i) = (true, d))).card = k + 1 := by
      have h1 : (Finset.univ.filter (fun i : Fin (4 * (n + 1)) =>
          q4 (y4 S i) (r5 S i) = (true, d))).card =
          (Finset.univ.filter (fun j : Fin (4 * (n + 1)) => y4 S j = (true, d))).card := by
        refine Finset.card_bij (fun i _ => nxt i) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rw [hst_nxt i]; exact hi
        · intro a _ b _ h; exact hnxt_bij.1 h
        · intro j hj; rcases hnxt_bij.2 j with ⟨i, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨i, by rw [← hst_nxt i]; exact hj, rfl⟩
      rw [h1]; exact hdeg (true, d)
    have hpre : Finset.univ.filter (fun i : Fin (4 * (n + 1)) =>
        q4 (y4 S i) (r5 S i) = (true, d)) =
        Finset.univ.filter (fun i : Fin (4 * (n + 1)) => y4 S i = (true, d - 1) ∧ r5 S i = false) ∪
        Finset.univ.filter (fun i : Fin (4 * (n + 1)) => y4 S i = (false, d) ∧ r5 S i = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rcases hst_i : y4 S i with ⟨_ | _, e⟩ <;> cases hcb : r5 S i <;>
        simp [q4]
      constructor <;> intro h <;> [rw [← h]; rw [h]] <;> ring
    rw [hpre, Finset.card_union_of_disjoint] at hin_card
    · rw [← hcnt_eq (false, d)] at hin_card
      have hcf := hcnt_false (true, d - 1)
      simp only [r6] at hcf
      exact Nat.add_left_cancel (hin_card.trans hcf.symm)
    · rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2.1] at h2; cases h2.2.1
  · -- Arborescence: lastVisit strictly increases along s5 until q3!
    rw [x9]
    let lastIdx : q6 → ℕ := fun v =>
      ((r1 S v)[r6 n k v - 1]'(by rw [q9, hdeg v]; have := u9 hk v; omega)).1
    have hinc : ∀ v : q6, v ≠ q3 →
        s5 (q7 hk P) v = q3 ∨ lastIdx v < lastIdx (s5 (q7 hk P) v) := by
      intro v hv
      rw [t5 hk P v hv]
      set i : Fin (4 * (n + 1)) :=
        (r1 S v)[r6 n k v - 1]'(by rw [q9, hdeg v]; have := u9 hk v; omega)
      have hst_i : y4 S i = v := (s4 S v i).mp (List.getElem_mem _)
      have hcb : P v ⟨r6 n k v - 1, by have := u9 hk v; omega⟩ = r5 S i := rfl
      rw [hcb, ← hst_i, t8 hM i]
      split_ifs with hlt
      · right
        set w := y4 S ⟨i.1 + 1, hlt⟩
        have hmem_w : (⟨i.1 + 1, hlt⟩ : Fin (4 * (n + 1))) ∈ r1 S w :=
          (s4 S w _).mpr rfl
        have hle := v2 (r1 S w) (r9 S w)
          (by rw [q9, hdeg w]; exact u9 hk w) _ hmem_w
        have hlen_w : (r1 S w).length - 1 = r6 n k w - 1 := by rw [q9, hdeg w]
        have hle' : i.1 + 1 ≤ lastIdx w := by
          have h1 : i.1 + 1 ≤ ((r1 S w)[(r1 S w).length - 1]'(by rw [q9, hdeg w]; have := u9 hk w; omega)).1 :=
            Fin.le_def.mp hle
          simpa only [lastIdx, hlen_w] using h1
        have hlv : lastIdx (y4 S i) = i.1 := by rw [hst_i]
        rw [hlv]
        omega
      · left; rfl
    -- Show every v reaches q3 in <= 8 steps (by Pigeonhole on 8 states + strict monotonicity of lastIdx!)
    have hstep_root : s5 (q7 hk P) q3 = q3 := by
      simp [s5, q3]
    have hiter_root : ∀ m : ℕ, (s5 (q7 hk P))^[m] q3 = q3 := by
      intro m; induction m with | zero => rfl | succ m ih => simp [Function.iterate_succ_apply', ih, hstep_root]
    intro v
    by_contra hne8
    -- Then for all j <= 8, (s5)^[j] v ≠ q3
    have hall_ne : ∀ j ≤ 8, (s5 (q7 hk P))^[j] v ≠ q3 := by
      intro j hj heq
      have : (s5 (q7 hk P))^[8] v = q3 := by
        rw [show (8 : ℕ) = (8 - j) + j by omega, Function.iterate_add_apply, heq, hiter_root]
      exact hne8 this
    -- Therefore lastIdx ((s5)^[j] v) is strictly increasing on j ∈ Fin 9, so all 9 states are distinct!
    have hmono : ∀ j < 8,
        lastIdx ((s5 (q7 hk P))^[j] v) < lastIdx ((s5 (q7 hk P))^[j + 1] v) := by
      intro j hj
      rw [Function.iterate_succ_apply']
      rcases hinc _ (hall_ne j (by omega)) with h0 | hlt
      · exact absurd h0 (by simpa [Function.iterate_succ_apply'] using hall_ne (j + 1) (by omega))
      · exact hlt
    have hinj : Function.Injective (fun j : Fin 9 => (s5 (q7 hk P))^[j.1] v) := by
      have hsm : StrictMono (fun j : Fin 9 => lastIdx ((s5 (q7 hk P))^[j.1] v)) := by
        intro a b hab
        have hlt_nat : ∀ d : ℕ, a.1 + d + 1 ≤ 8 →
            lastIdx ((s5 (q7 hk P))^[a.1] v) <
            lastIdx ((s5 (q7 hk P))^[a.1 + d + 1] v) := by
          intro d
          induction d with
          | zero => intro h8; exact hmono a.1 (by omega)
          | succ d ih =>
            intro h8
            exact lt_trans (ih (by omega)) (hmono (a.1 + d + 1) (by omega))
        have h := hlt_nat (b.1 - a.1 - 1) (by have := b.2; omega)
        have heq : a.1 + (b.1 - a.1 - 1) + 1 = b.1 := by omega
        rwa [heq] at h
      intro a b hab
      exact hsm.injective (congrArg lastIdx hab)
    have hcard := Fintype.card_le_of_injective _ hinj
    have hcard8 : Fintype.card q6 = 8 := by decide
    simp only [Fintype.card_fin, hcard8] at hcard
    omega

/-- Greedy walk simulator for a local exit profile `P`:
returns `(currentState, pointers)` after `t` steps from `q3`. -/
private def w5 {n k : ℕ} (P : ∀ v : q6, Fin (r6 n k v) → Bool)
    (st_ptr : q6 × (q6 → ℕ)) : q6 × (q6 → ℕ) :=
  let v := st_ptr.1
  let ptr := st_ptr.2
  if h : ptr v < r6 n k v then
    (q4 v (P v ⟨ptr v, h⟩), Function.update ptr v (ptr v + 1))
  else
    st_ptr

private def q1 {n k : ℕ} (P : ∀ v : q6, Fin (r6 n k v) → Bool) :
    ℕ → q6 × (q6 → ℕ)
  | 0 => (q3, fun _ => 0)
  | t + 1 => w5 P (q1 P t)

/-- Number of edges from `u` to `w` used among the first `m` entries of `P u`. -/
private def r4 {n k : ℕ} (P : ∀ v : q6, Fin (r6 n k v) → Bool)
    (u w : q6) (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin (r6 n k u) => j.1 < m ∧ q4 u (P u j) = w)).card

private def u3 {n k : ℕ} (P : ∀ v : q6, Fin (r6 n k v) → Bool)
    (ptr : q6 → ℕ) (w : q6) : ℕ :=
  ∑ u : q6, r4 P u w (ptr u)

/-- Total incoming edges to `w` in a flow-balanced stack profile equals `r6 n k w`. -/
private lemma v3 {n k : ℕ} (hk : k < n) {P : ∀ v : q6, Fin (r6 n k v) → Bool}
    (hbal : ∀ d : ZMod 4, q8 (P (false, d)) = q8 (P (true, d - 1))) (w : q6) :
    u3 P (fun u => r6 n k u) w = r6 n k w := by
  have hfalse : ∀ v : q6,
      (Finset.univ.filter (fun j : Fin (r6 n k v) => P v j = false)).card + q8 (P v) = r6 n k v := by
    intro v
    unfold q8
    rw [← Finset.card_union_of_disjoint]
    · have hu : Finset.univ.filter (fun j : Fin (r6 n k v) => P v j = false) ∪
          Finset.univ.filter (fun j : Fin (r6 n k v) => P v j = true) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases P v j <;> simp
      rw [hu, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
  have hedge_lt : ∀ u : q6, r4 P u w (r6 n k u) =
      (Finset.univ.filter (fun j : Fin (r6 n k u) => q4 u (P u j) = w)).card := by
    intro u; unfold r4; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]; intro _; exact j.2
  unfold u3
  simp_rw [hedge_lt]
  rcases w with ⟨_ | _, d⟩
  · -- w = (false, d): incoming from (false, d + 1) with bit false, and (true, d) with bit true
    have hsplit : ∑ u : q6, (Finset.univ.filter (fun j : Fin (r6 n k u) => q4 u (P u j) = (false, d))).card =
        (Finset.univ.filter (fun j : Fin (r6 n k (false, d + 1)) => P (false, d + 1) j = false)).card +
        (Finset.univ.filter (fun j : Fin (r6 n k (true, d)) => P (true, d) j = true)).card := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      congr 1
      · rw [Finset.sum_eq_single (d + 1)]
        · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases P (false, d + 1) j <;> simp [q4]
        · intro e _ he
          apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]; intro j _
          cases P (false, e) j <;> simp only [q4, Prod.mk.injEq, true_and, Bool.true_eq_false, false_and, not_false_eq_true]
          intro h; exact he (by rw [← h]; ring)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single d]
        · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases P (true, d) j <;> simp [q4]
        · intro e _ he
          apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]; intro j _
          cases P (true, e) j <;> simp only [q4, Prod.mk.injEq, true_and, Bool.true_eq_false, false_and, not_false_eq_true]
          intro h; exact he h
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit]
    have h1 := hfalse (false, d + 1)
    have h2 := hbal (d + 1)
    have hsub : d + 1 - 1 = d := by ring
    rw [hsub] at h2
    simp only [r6] at h1 ⊢
    change _ + q8 (P (true, d)) = n - k
    rw [← h2]
    exact h1
  · -- w = (true, d): incoming from (true, d - 1) with bit false, and (false, d) with bit true
    have hsplit : ∑ u : q6, (Finset.univ.filter (fun j : Fin (r6 n k u) => q4 u (P u j) = (true, d))).card =
        (Finset.univ.filter (fun j : Fin (r6 n k (true, d - 1)) => P (true, d - 1) j = false)).card +
        (Finset.univ.filter (fun j : Fin (r6 n k (false, d)) => P (false, d) j = true)).card := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      congr 1
      · rw [Finset.sum_eq_single (d - 1)]
        · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases P (true, d - 1) j <;> simp [q4]
        · intro e _ he
          apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]; intro j _
          cases P (true, e) j <;> simp only [q4, Prod.mk.injEq, true_and, Bool.false_eq_true, false_and, not_false_eq_true]
          intro h; exact he (by rw [← h]; ring)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single d]
        · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases P (false, d) j <;> simp [q4]
        · intro e _ he
          apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]; intro j _
          cases P (false, e) j <;> simp only [q4, Prod.mk.injEq, true_and, Bool.false_eq_true, false_and, not_false_eq_true]
          intro h; exact he h
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit]
    have h1 := hfalse (true, d - 1)
    have h2 := hbal d
    simp only [r6] at h1 ⊢
    change _ + q8 (P (false, d)) = k + 1
    rw [h2]
    exact h1

private lemma v6 {n k : ℕ} (P : ∀ v : q6, Fin (r6 n k v) → Bool)
    (u w : q6) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    r4 P u w m₁ ≤ r4 P u w m₂ := by
  unfold r4
  exact Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨by omega, hj.2⟩

private lemma w6 {n k : ℕ} (P : ∀ v : q6, Fin (r6 n k v) → Bool)
    (u w : q6) {m : ℕ} (hm : m < r6 n k u) :
    r4 P u w (m + 1) = r4 P u w m + if q4 u (P u ⟨m, hm⟩) = w then 1 else 0 := by
  unfold r4
  have hset : Finset.univ.filter (fun j : Fin (r6 n k u) => j.1 < m + 1 ∧ q4 u (P u j) = w) =
      if q4 u (P u ⟨m, hm⟩) = w then
        insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin (r6 n k u) => j.1 < m ∧ q4 u (P u j) = w))
      else
        Finset.univ.filter (fun j : Fin (r6 n k u) => j.1 < m ∧ q4 u (P u j) = w) := by
    split_ifs with hnext
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hjm : j.1 = m
        · exact Or.inl hjm
        · exact Or.inr ⟨by omega, h2⟩
      · rintro (hjm | ⟨h1, h2⟩)
        · have hj : j = ⟨m, hm⟩ := Fin.ext hjm
          subst hj; exact ⟨by omega, hnext⟩
        · exact ⟨by omega, h2⟩
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hge
        have hj : j = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
        rw [hj] at h2; exact hnext h2
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  rw [hset]
  split_ifs with hnext
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

/-- Key invariant of `q1 P t` for any valid stack profile `P` and `t ≤ 4 * (n + 1)`:
it NEVER gets stuck before `4 * (n + 1)`, maintains pointer balance, and finishes at `q3`
with every pointer equal to `r6 n k v`. -/
private lemma t4 {n k : ℕ} (hk : k < n) {P : ∀ v : q6, Fin (r6 n k v) → Bool}
    (hP : r2 hk P) :
    ∀ t : ℕ, t ≤ 4 * (n + 1) →
      let cur := (q1 P t).1
      let ptr := (q1 P t).2
      (∀ v : q6, ptr v ≤ r6 n k v) ∧
      (∑ v : q6, ptr v = t) ∧
      (∀ w : q6, u3 P ptr w + (if w = q3 then 1 else 0) =
        ptr w + (if w = cur then 1 else 0)) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun v => Nat.zero_le _, by simp [q1], fun w => ?_⟩
    simp only [q1, u3, r4, Nat.not_lt_zero, false_and, Finset.filter_false,
      Finset.card_empty, Finset.sum_const_zero, zero_add]
    rfl
  | succ t ih =>
    intro ht
    obtain ⟨hle, hsum, hbal_w⟩ := ih (by omega)
    set cur := (q1 P t).1
    set ptr := (q1 P t).2
    -- Prove ptr cur < r6 n k cur!
    have hlt_cur : ptr cur < r6 n k cur := by
      by_contra hge
      have heq_cur : ptr cur = r6 n k cur := le_antisymm (hle cur) (by omega)
      by_cases hroot : cur = q3
      · -- If cur = q3 and ptr q3 = r6 q3, arborescence forces ALL ptr v = r6 v!
        have hall_full : ∀ m : ℕ, ∀ v : q6, (s5 (q7 hk P))^[m] v = q3 →
            ptr v = r6 n k v := by
          intro m
          induction m with
          | zero => intro v hv; simp at hv; rw [hv, ← hroot]; exact heq_cur
          | succ m ihm =>
            intro v hv
            by_cases hv0 : v = q3
            · rw [hv0, ← hroot]; exact heq_cur
            · set w := s5 (q7 hk P) v
              have hw_full : ptr w = r6 n k w := ihm w (by simpa [Function.iterate_succ_apply] using hv)
              have hin_w : u3 P ptr w = r6 n k w := by
                have hb := hbal_w w
                rw [hroot, hw_full] at hb; omega
              have htot_w := v3 hk hP.1 w
              have heq_in : ∑ u : q6, r4 P u w (ptr u) =
                  ∑ u : q6, r4 P u w (r6 n k u) := by
                rw [← u3, ← u3, hin_w, htot_w]
              have hle_each : ∀ u ∈ (Finset.univ : Finset q6),
                  r4 P u w (ptr u) ≤ r4 P u w (r6 n k u) :=
                fun u _ => v6 P u w (hle u)
              have heq_v : r4 P v w (ptr v) = r4 P v w (r6 n k v) :=
                (Finset.sum_eq_sum_iff_of_le hle_each).mp heq_in v (Finset.mem_univ v)
              -- Show that s5 (q7 hk P) v = q4 v (P v (r6 v - 1))
              have hstep_v : w = q4 v (P v ⟨r6 n k v - 1, by have := u9 hk v; omega⟩) :=
                t5 hk P v hv0
              -- Since the last entry r6 v - 1 goes to w, if ptr v < r6 v then r4 P v w (ptr v) < r4 P v w (r6 v)!
              by_contra hne_v
              have hlt_v : ptr v < r6 n k v := lt_of_le_of_ne (hle v) hne_v
              have h1 : r4 P v w (ptr v) ≤ r4 P v w (r6 n k v - 1) :=
                v6 P v w (by omega)
              have h2 : r4 P v w (r6 n k v) = r4 P v w (r6 n k v - 1) + 1 := by
                have hpos := u9 hk v
                have hrew : r6 n k v = (r6 n k v - 1) + 1 := by omega
                conv_lhs => rw [hrew]
                rw [w6 P v w (by omega)]
                simp [hstep_v]
              omega
        have hall : ∀ v : q6, ptr v = r6 n k v := fun v =>
          hall_full 8 v ((x9 _).mp hP.2 v)
        have hsum_full : ∑ v : q6, ptr v = 4 * (n + 1) := by
          simp_rw [hall]; exact y2 hk
        omega
      · -- If cur ≠ q3, u3 P ptr cur ≤ r6 n k cur = ptr cur, contradicting hbal_w cur!
        have hb := hbal_w cur
        rw [if_neg hroot, if_pos rfl, add_zero] at hb
        have hin_le : u3 P ptr cur ≤ r6 n k cur := by
          rw [← v3 hk hP.1 cur]
          exact Finset.sum_le_sum fun u _ => v6 P u cur (hle u)
        omega
    -- Now unfold q1 (t + 1) = w5 P (cur, ptr) with dif_pos hlt_cur!
    have hstep_eq : q1 P (t + 1) =
        (q4 cur (P cur ⟨ptr cur, hlt_cur⟩), Function.update ptr cur (ptr cur + 1)) := by
      simp only [q1, w5, cur, ptr, dif_pos hlt_cur]
    rw [hstep_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro v
      by_cases hv : v = cur
      · subst hv; simp; omega
      · simp [hv]; exact hle v
    · rw [Finset.sum_update_of_mem (Finset.mem_univ cur), Finset.sdiff_singleton_eq_erase]
      have h1 := Finset.add_sum_erase Finset.univ ptr (Finset.mem_univ cur)
      rw [hsum] at h1
      omega
    · intro w
      dsimp only
      have hin_upd : u3 P (Function.update ptr cur (ptr cur + 1)) w =
          u3 P ptr w + if q4 cur (P cur ⟨ptr cur, hlt_cur⟩) = w then 1 else 0 := by
        unfold u3
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cur),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ cur)]
        simp only [Function.update_self]
        rw [w6 P cur w hlt_cur]
        have hrest : ∑ x ∈ Finset.univ.erase cur, r4 P x w (Function.update ptr cur (ptr cur + 1) x) =
            ∑ x ∈ Finset.univ.erase cur, r4 P x w (ptr x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
        rw [hrest]; omega
      rw [hin_upd]
      have hb := hbal_w w
      set nxt := q4 cur (P cur ⟨ptr cur, hlt_cur⟩)
      by_cases hw1 : w = cur <;> by_cases hw2 : w = nxt
      · rw [hw1] at hb hw2 ⊢
        rw [if_pos rfl] at hb
        rw [Function.update_self, if_pos hw2, if_pos hw2.symm]; omega
      · rw [hw1] at hb hw2 ⊢
        rw [if_pos rfl] at hb
        rw [Function.update_self, if_neg hw2, if_neg (Ne.symm hw2)]; omega
      · rw [if_neg hw1] at hb
        rw [Function.update_of_ne hw1, if_pos hw2, if_pos hw2.symm]; omega
      · rw [if_neg hw1] at hb
        rw [Function.update_of_ne hw1, if_neg hw2, if_neg (Ne.symm hw2)]; omega

/-- Backward map: build a meander word `S` from a valid stack profile `P`. -/
private def q2 {n k : ℕ} (P : ∀ v : q6, Fin (r6 n k v) → Bool) :
    Fin (4 * (n + 1)) → Bool :=
  fun i => (q1 P i.1).1.1

private lemma u5 {n k : ℕ} (hk : k < n) {P : ∀ v : q6, Fin (r6 n k v) → Bool}
    (hP : r2 hk P) {t : ℕ} (ht : t < 4 * (n + 1)) :
    ∃ hlt : (q1 P t).2 (q1 P t).1 < r6 n k (q1 P t).1,
      q1 P (t + 1) =
        (q4 (q1 P t).1 (P (q1 P t).1 ⟨(q1 P t).2 (q1 P t).1, hlt⟩),
         Function.update (q1 P t).2 (q1 P t).1 ((q1 P t).2 (q1 P t).1 + 1)) := by
  have hinv := t4 hk hP t (by omega)
  have hinv1 := t4 hk hP (t + 1) (by omega)
  have hlt : (q1 P t).2 (q1 P t).1 < r6 n k (q1 P t).1 := by
    by_contra hge
    have hsame : q1 P (t + 1) = q1 P t := by
      simp [q1, w5, hge]
    have hs0 := hinv.2.1
    have hs1 := hinv1.2.1
    rw [hsame] at hs1
    omega
  exact ⟨hlt, by simp [q1, w5, dif_pos hlt]⟩

/-- The state sequence of `q2 P` matches `(q1 P i.1).1`! -/
private lemma u0 {n k : ℕ} (hk : k < n) {P : ∀ v : q6, Fin (r6 n k v) → Bool}
    (hP : r2 hk P) (i : Fin (4 * (n + 1))) :
    y4 (q2 P) i = (q1 P i.1).1 := by
  rcases i with ⟨t, ht⟩
  induction t with
  | zero => simp [y4, q2, dirAt, q1, q3]
  | succ t ih =>
    rw [y1 (q2 P) ht, ih (by omega)]
    obtain ⟨hlt, hstep⟩ := u5 hk hP (by omega : t < 4 * (n + 1))
    have hfst : (q2 P ⟨t + 1, ht⟩) =
        xor (q1 P t).1.1 (P (q1 P t).1 ⟨(q1 P t).2 (q1 P t).1, hlt⟩) := by
      simp only [q2, hstep, v5]
    have hxor : xor (q2 P ⟨t, by omega⟩) (q2 P ⟨t + 1, ht⟩) =
        P (q1 P t).1 ⟨(q1 P t).2 (q1 P t).1, hlt⟩ := by
      rw [hfst]; simp only [q2]
      cases (q1 P t).1.1 <;> cases P (q1 P t).1 ⟨(q1 P t).2 (q1 P t).1, hlt⟩ <;> rfl
    rw [hxor, hstep]

/-- At step `t ≤ 4*(n+1)`, `ptr v` equals the number of visits to `v` strictly before `t`. -/
private lemma u2 {n k : ℕ} (hk : k < n) {P : ∀ v : q6, Fin (r6 n k v) → Bool}
    (hP : r2 hk P) (t : ℕ) (ht : t ≤ 4 * (n + 1)) (v : q6) :
    (q1 P t).2 v = (Finset.univ.filter (fun i : Fin (4 * (n + 1)) => i.1 < t ∧ (q1 P i.1).1 = v)).card := by
  induction t with
  | zero => simp [q1]
  | succ t ih =>
    obtain ⟨hlt, hstep⟩ := u5 hk hP (by omega : t < 4 * (n + 1))
    rw [hstep]
    have hset : Finset.univ.filter (fun i : Fin (4 * (n + 1)) => i.1 < t + 1 ∧ (q1 P i.1).1 = v) =
        if (q1 P t).1 = v then
          insert ⟨t, by omega⟩ (Finset.univ.filter (fun i : Fin (4 * (n + 1)) => i.1 < t ∧ (q1 P i.1).1 = v))
        else
          Finset.univ.filter (fun i : Fin (4 * (n + 1)) => i.1 < t ∧ (q1 P i.1).1 = v) := by
      split_ifs with hv
      · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hit : i.1 = t
          · exact Or.inl hit
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (hit | ⟨h1, h2⟩)
          · have hi_eq : i = ⟨t, by omega⟩ := Fin.ext hit; rw [hi_eq]; exact ⟨by omega, hv⟩
          · exact ⟨by omega, h2⟩
      · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_contra hge
          have hi_eq : i = ⟨t, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq] at h2; exact hv h2
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    rw [hset]
    dsimp only
    by_cases hv : (q1 P t).1 = v
    · rw [if_pos hv, Finset.card_insert_of_notMem (by simp), ← ih (by omega), ← hv, Function.update_self]
    · rw [if_neg hv, Function.update_of_ne (Ne.symm hv), ih (by omega)]

/-- `q2 P` produces a valid meander with `q5 = r6` and is a right-inverse of `r3`. -/
private lemma s6 {n k : ℕ} (hk : k < n) {P : ∀ v : q6, Fin (r6 n k v) → Bool}
    (hP : r2 hk P) :
    IsMeander n (q2 P) ∧ q5 (q2 P) (true, 0) = k + 1 := by
  have hinv := t4 hk hP (4 * (n + 1)) le_rfl
  have hall_full : ∀ v : q6, (q1 P (4 * (n + 1))).2 v = r6 n k v := by
    intro v
    have hsum_eq : ∑ u : q6, (q1 P (4 * (n + 1))).2 u = ∑ u : q6, r6 n k u := by
      rw [hinv.2.1, y2 hk]
    exact (Finset.sum_eq_sum_iff_of_le (fun u _ => hinv.1 u)).mp hsum_eq v (Finset.mem_univ v)
  have hcnt : ∀ v : q6, q5 (q2 P) v = r6 n k v := by
    intro v
    rw [← hall_full v, u2 hk hP (4 * (n + 1)) le_rfl v]
    unfold q5
    congr 1; ext i
    simp [u0 hk hP i, i.2]
  refine ⟨⟨by simp [q2, q1, q3], fun d => ?_⟩, by simpa [r6] using hcnt (true, 0)⟩
  rw [← t7, hcnt (true, d), hcnt (false, d)]
  simp only [r6]; omega

/-- Helper: cardinality of `{r : Fin m | r.1 < j}` equals `j` when `j ≤ m`. -/
private lemma y3 {m j : ℕ} (hj : j ≤ m) :
    (Finset.univ.filter (fun r : Fin m => r.1 < j)).card = j := by
  have hbij : Finset.univ.filter (fun r : Fin m => r.1 < j) =
      (Finset.univ : Finset (Fin j)).image (fun x : Fin j => ⟨x.1, by have := x.2; omega⟩) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => ⟨⟨r.1, h⟩, Fin.ext rfl⟩, fun ⟨x, heq⟩ => by rw [← heq]; exact x.2⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab; dsimp at this; exact this)), Finset.card_univ, Fintype.card_fin]

/-- Helper: in a strictly sorted list `l`, if `l[j] = x`, then the number of elements `< x` in `l` is `j`. -/
private lemma t6 {n k : ℕ} {S : Fin (4 * (n + 1)) → Bool}
    (hdeg : ∀ v : q6, q5 S v = r6 n k v) (v : q6)
    (i : Fin (4 * (n + 1))) (hi : y4 S i = v) :
    let j := (Finset.univ.filter (fun idx : Fin (4 * (n + 1)) => idx.1 < i.1 ∧ y4 S idx = v)).card
    ∃ hj : j < r6 n k v,
      (r1 S v)[j]'(by rw [q9, hdeg v]; exact hj) = i := by
  have hmem : i ∈ r1 S v := (s4 S v i).mpr hi
  rcases List.getElem_of_mem hmem with ⟨r, hr, hget⟩
  have hr_deg : r < r6 n k v := by rw [q9, hdeg v] at hr; exact hr
  have hcard : (Finset.univ.filter (fun idx : Fin (4 * (n + 1)) => idx.1 < i.1 ∧ y4 S idx = v)).card = r := by
    have hbij : (Finset.univ.filter (fun q : Fin (r6 n k v) => q.1 < r)).card =
        (Finset.univ.filter (fun idx : Fin (4 * (n + 1)) => idx.1 < i.1 ∧ y4 S idx = v)).card := by
      refine Finset.card_bij
        (fun q _ => (r1 S v)[q.1]'(by rw [q9, hdeg v]; exact q.2)) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        refine ⟨?_, (s4 S v _).mp (List.getElem_mem _)⟩
        rw [← hget]
        exact (List.pairwise_iff_getElem.mp (r9 S v)) q.1 r
          (by rw [q9, hdeg v]; exact q.2) hr hq
      · intro q₁ _ q₂ _ heq
        have hnd : (r1 S v).Nodup := (r9 S v).imp ne_of_lt
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
        have hmem_idx : idx ∈ r1 S v := (s4 S v idx).mpr hidx.2
        rcases List.getElem_of_mem hmem_idx with ⟨q, hq, hqget⟩
        refine ⟨⟨q, by rw [q9, hdeg v] at hq; exact hq⟩, ?_, hqget⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        have hle : r ≤ q := by omega
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rw [hget] at hqget; rw [hqget] at hidx; exact lt_irrefl _ hidx.1
        · have hgt := (List.pairwise_iff_getElem.mp (r9 S v)) r q hr hq hlt
          rw [hget, hqget] at hgt
          exact not_lt_of_gt hgt hidx.1
    rw [← hbij, y3 (le_of_lt hr_deg)]
  refine ⟨by rw [hcard]; exact hr_deg, ?_⟩
  simp only [hcard, hget]

/-- Round-trip 1: `r3 (q2 P) = P`. -/
private lemma u4 {n k : ℕ} (hk : k < n)
    {P : ∀ v : q6, Fin (r6 n k v) → Bool} (hP : r2 hk P) :
    r3 hk (q2 P)
      (s3 (s6 hk hP).1 (s6 hk hP).2) = P := by
  have hval := s6 hk hP
  have hdeg := s3 hval.1 hval.2
  funext v j
  unfold r3
  set i := (r1 (q2 P) v)[j.1]'(by rw [q9, hdeg v]; exact j.2)
  have hi_st : y4 (q2 P) i = v := (s4 _ v i).mp (List.getElem_mem _)
  have hi_sim : (q1 P i.1).1 = v := by rw [← u0 hk hP i]; exact hi_st
  have hptr_eq : (q1 P i.1).2 v = j.1 := by
    rw [u2 hk hP i.1 (le_of_lt i.2) v]
    have hfilt : Finset.univ.filter (fun idx : Fin (4 * (n + 1)) => idx.1 < i.1 ∧ (q1 P idx.1).1 = v) =
        Finset.univ.filter (fun idx : Fin (4 * (n + 1)) => idx.1 < i.1 ∧ y4 (q2 P) idx = v) := by
      ext idx; simp [u0 hk hP idx]
    rw [hfilt]
    obtain ⟨hj', hget'⟩ := t6 hdeg v i hi_st
    have hnd : (r1 (q2 P) v).Nodup := (r9 _ v).imp ne_of_lt
    exact (List.Nodup.getElem_inj_iff hnd).mp hget'
  obtain ⟨hlt, hstep⟩ := u5 hk hP i.2
  have hbit_eq : P (q1 P i.1).1 ⟨(q1 P i.1).2 (q1 P i.1).1, hlt⟩ = P v j := by
    clear hstep
    have h1 : (q1 P i.1).1 = v := hi_sim
    revert hlt
    rw [h1]
    intro hlt
    have hfin : (⟨(q1 P i.1).2 v, hlt⟩ : Fin (r6 n k v)) = j := Fin.ext hptr_eq
    rw [hfin]
  unfold r5
  split_ifs with hlt_i
  · have hnext_fst : q2 P ⟨i.1 + 1, hlt_i⟩ = xor v.1 (P v j) := by
      dsimp only [q2]
      rw [hstep]
      dsimp only
      rw [hbit_eq, hi_sim, v5]
    have hcur_fst : q2 P i = v.1 := by
      simp only [q2, hi_sim]
    rw [hcur_fst, hnext_fst]
    cases v.1 <;> cases P v j <;> rfl
  · -- Last step: (q1 P (4 * (n + 1))).1 = q3 = (true, 0)
    have hlast_idx : i.1 + 1 = 4 * (n + 1) := by have := i.2; omega
    have hinv_end := t4 hk hP (4 * (n + 1)) le_rfl
    have hall_full : ∀ u : q6, (q1 P (4 * (n + 1))).2 u = r6 n k u := by
      intro u
      have hsum_eq : ∑ w : q6, (q1 P (4 * (n + 1))).2 w = ∑ w : q6, r6 n k w := by
        rw [hinv_end.2.1, y2 hk]
      exact (Finset.sum_eq_sum_iff_of_le (fun w _ => hinv_end.1 w)).mp hsum_eq u (Finset.mem_univ u)
    have hend_root : (q1 P (4 * (n + 1))).1 = q3 := by
      have hb := hinv_end.2.2 q3
      have hin : u3 P (q1 P (4 * (n + 1))).2 q3 = r6 n k q3 := by
        have hfn : (q1 P (4 * (n + 1))).2 = fun u => r6 n k u := funext hall_full
        rw [hfn]; exact v3 hk hP.1 q3
      rw [hin, hall_full q3, if_pos rfl] at hb
      by_contra hne
      rw [if_neg (Ne.symm hne)] at hb; omega
    have hstep_end : q4 v (P v j) = q3 := by
      have h1 : (q1 P (i.1 + 1)).1 = q3 := by rw [hlast_idx]; exact hend_root
      rw [hstep] at h1
      dsimp only at h1
      rw [hbit_eq, hi_sim] at h1
      exact h1
    have hfst : xor v.1 (P v j) = true := by
      have := congrArg Prod.fst hstep_end
      simpa [v5, q3] using this
    have hcur_fst : q2 P i = v.1 := by simp only [q2, hi_sim]
    rw [hcur_fst]
    cases h1 : v.1 <;> cases h2 : P v j <;> simp_all

/-- Round-trip 2: `q2 (r3 S) = S`. -/
private lemma s7 {n k : ℕ} (hk : k < n) {S : Fin (4 * (n + 1)) → Bool}
    (hM : IsMeander n S) (hx0 : q5 S (true, 0) = k + 1) :
    q2 (r3 hk S (s3 hM hx0)) = S := by
  have hdeg := s3 hM hx0
  let P := r3 hk S hdeg
  have hsim : ∀ t : ℕ, t ≤ 4 * (n + 1) →
      (q1 P t).1 = (if h : t < 4 * (n + 1) then y4 S ⟨t, h⟩ else q3) ∧
      ∀ v : q6, (q1 P t).2 v =
        (Finset.univ.filter (fun idx : Fin (4 * (n + 1)) => idx.1 < t ∧ y4 S idx = v)).card := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨?_, fun v => by simp [q1]⟩
      simp only [q1, show (0 : ℕ) < 4 * (n + 1) by omega, ↓reduceDIte]
      exact (x6 hM.1).symm
    | succ t ih =>
      intro ht
      obtain ⟨hcur, hptr⟩ := ih (by omega)
      have ht_lt : t < 4 * (n + 1) := by omega
      rw [dif_pos ht_lt] at hcur
      set v := y4 S ⟨t, ht_lt⟩
      obtain ⟨hj_lt, hget⟩ := t6 hdeg v ⟨t, ht_lt⟩ rfl
      have hptr_v : (q1 P t).2 v =
          (Finset.univ.filter (fun idx : Fin (4 * (n + 1)) => idx.1 < t ∧ y4 S idx = v)).card := hptr v
      have hlt_cur : (q1 P t).2 (q1 P t).1 < r6 n k (q1 P t).1 := by
        rw [hcur, hptr_v]; exact hj_lt
      have hbit : P (q1 P t).1 ⟨(q1 P t).2 (q1 P t).1, hlt_cur⟩ = r5 S ⟨t, ht_lt⟩ := by
        have h1 : (q1 P t).1 = v := hcur
        revert hlt_cur
        rw [h1]
        intro hlt_cur
        change r5 S ((r1 S v)[(q1 P t).2 v]'(by rw [q9, hdeg v]; exact hlt_cur)) =
          r5 S ⟨t, ht_lt⟩
        congr 1
        simp only [hptr_v]
        exact hget
      have hstep : q1 P (t + 1) =
          (q4 v (r5 S ⟨t, ht_lt⟩),
           Function.update (q1 P t).2 v ((q1 P t).2 v + 1)) := by
        rw [q1, w5, dif_pos hlt_cur, hbit, hcur]
      rw [hstep]
      refine ⟨?_, ?_⟩
      · exact t8 hM ⟨t, ht_lt⟩
      · intro w
        dsimp only
        have hset : Finset.univ.filter (fun idx : Fin (4 * (n + 1)) => idx.1 < t + 1 ∧ y4 S idx = w) =
            if v = w then
              insert ⟨t, ht_lt⟩ (Finset.univ.filter (fun idx : Fin (4 * (n + 1)) => idx.1 < t ∧ y4 S idx = w))
            else
              Finset.univ.filter (fun idx : Fin (4 * (n + 1)) => idx.1 < t ∧ y4 S idx = w) := by
          split_ifs with hvw
          · ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            constructor
            · rintro ⟨h1, h2⟩
              by_cases hit : idx.1 = t
              · exact Or.inl hit
              · exact Or.inr ⟨by omega, h2⟩
            · rintro (hit | ⟨h1, h2⟩)
              · have hidx : idx = ⟨t, ht_lt⟩ := Fin.ext hit; rw [hidx]; exact ⟨by omega, hvw⟩
              · exact ⟨by omega, h2⟩
          · ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨?_, h2⟩
              by_contra hge
              have hidx : idx = ⟨t, ht_lt⟩ := Fin.ext (by dsimp; omega)
              rw [hidx] at h2; exact hvw h2
            · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        rw [hset]
        by_cases hvw : v = w
        · rw [if_pos hvw, ← hvw, Function.update_self, Finset.card_insert_of_notMem (by simp), hptr v]
        · rw [if_neg hvw, Function.update_of_ne (Ne.symm hvw), hptr w]
  funext i
  unfold q2
  have h1 := (hsim i.1 (le_of_lt i.2)).1
  rw [dif_pos i.2] at h1
  rw [h1]; rfl

/-- Exact cardinality bijection between meanders with `q5 (true, 0) = k + 1` and `r2 hk`. -/
private lemma u6 {n k : ℕ} (hk : k < n) :
    (Finset.univ.filter (fun S : Fin (4 * (n + 1)) → Bool =>
      IsMeander n S ∧ q5 S (true, 0) = k + 1)).card =
    (Finset.univ.filter (fun P : ∀ v : q6, Fin (r6 n k v) → Bool => r2 hk P)).card := by
  refine Finset.card_bij
    (fun S hS => r3 hk S (s3 (Finset.mem_filter.mp hS).2.1 (Finset.mem_filter.mp hS).2.2))
    ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact w3 hk hS.1 hS.2
  · intro S₁ hS₁ S₂ hS₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
    have h1 := s7 hk hS₁.1 hS₁.2
    have h2 := s7 hk hS₂.1 hS₂.2
    rw [← h1, ← h2, heq]
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    have hval := s6 hk hP
    refine ⟨q2 P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩, ?_⟩
    exact u4 hk hP

/-! ### Part 4: Counting `r2` via Vandermonde and the 32 arborescences -/

/-- Shifted binomial coefficient: number of `f : Fin (m + 1) → Bool` with `f last = bit`
and `q8 f = r`. -/
private def q0 (m r : ℕ) (bit : Bool) : ℕ :=
  if bit then (if 1 ≤ r then Nat.choose m (r - 1) else 0) else Nat.choose m r

private lemma s8 (m r : ℕ) :
    (Finset.univ.filter (fun f : Fin m → Bool => q8 f = r)).card = Nat.choose m r := by
  have hbij : (Finset.univ.filter (fun f : Fin m → Bool => q8 f = r)).card =
      (Finset.powersetCard r (Finset.univ : Finset (Fin m))).card := by
    refine Finset.card_bij (fun f _ => Finset.univ.filter (fun j => f j = true)) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hf⟩
    · intro f₁ _ f₂ _ heq
      funext j
      have hiff : f₁ j = true ↔ f₂ j = true := by
        have := Finset.ext_iff.mp heq j
        simpa using this
      cases h1 : f₁ j <;> cases h2 : f₂ j <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun j => decide (j ∈ s), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold q8
        have heq : Finset.univ.filter (fun j : Fin m => decide (j ∈ s) = true) = s := by
          ext j; simp
        rw [heq, hs.2]
      · ext j; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma r8 (m r : ℕ) (bit : Bool) :
    (Finset.univ.filter (fun f : Fin (m + 1) → Bool =>
      q8 f = r ∧ f ⟨m, by omega⟩ = bit)).card = q0 m r bit := by
  unfold q0
  let drop : (Fin (m + 1) → Bool) → (Fin m → Bool) := fun f j => f ⟨j.1, by omega⟩
  let addBit : (Fin m → Bool) → (Fin (m + 1) → Bool) :=
    fun g j => if h : j.1 < m then g ⟨j.1, h⟩ else bit
  have hcnt_rel : ∀ f : Fin (m + 1) → Bool,
      q8 f = q8 (drop f) + if f ⟨m, by omega⟩ = true then 1 else 0 := by
    intro f
    unfold q8
    have huniv : (Finset.univ : Finset (Fin (m + 1))) =
        insert ⟨m, by omega⟩ ((Finset.univ : Finset (Fin m)).image (fun j : Fin m => ⟨j.1, by omega⟩)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
      by_cases hj : j.1 < m
      · exact Or.inr ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
      · exact Or.inl (Fin.ext (by have := j.2; dsimp; omega))
    rw [huniv, Finset.filter_insert]
    have hnotmem : (⟨m, by omega⟩ : Fin (m + 1)) ∉
        ((Finset.univ : Finset (Fin m)).image (fun j : Fin m => (⟨j.1, by omega⟩ : Fin (m + 1)))).filter
          (fun j => f j = true) := by
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, not_and]
      rintro ⟨j, hj⟩ _; have := congrArg Fin.val hj; dsimp at this; omega
    have hinj : Function.Injective (fun j : Fin m => (⟨j.1, by omega⟩ : Fin (m + 1))) :=
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
    have himg : (((Finset.univ : Finset (Fin m)).image (fun j : Fin m => (⟨j.1, by omega⟩ : Fin (m + 1)))).filter
          (fun j => f j = true)).card = (Finset.univ.filter (fun j : Fin m => drop f j = true)).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
    split_ifs with hlast
    · rw [Finset.card_insert_of_notMem hnotmem, himg]
    · rw [himg, add_zero]
  cases bit with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← s8 m r]
    refine Finset.card_bij (fun f _ => drop f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have := hcnt_rel f; rw [hf.2] at this; simp at this; omega
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
      funext j
      by_cases hj : j.1 < m
      · exact congrFun heq ⟨j.1, hj⟩
      · have hj_eq : j = ⟨m, by omega⟩ := Fin.ext (by have := j.2; dsimp; omega)
        rw [hj_eq, hf₁.2, hf₂.2]
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨addBit g, ?_, by funext j; simp [drop, addBit, j.2]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlast : addBit g ⟨m, by omega⟩ = false := by simp [addBit]
      have hdrop : drop (addBit g) = g := by funext j; simp [drop, addBit, j.2]
      have := hcnt_rel (addBit g); rw [hlast, hdrop] at this; simp at this
      exact ⟨by omega, hlast⟩
  | true =>
    simp only [↓reduceIte]
    by_cases hr : 1 ≤ r
    · rw [if_pos hr, ← s8 m (r - 1)]
      refine Finset.card_bij (fun f _ => drop f) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        have := hcnt_rel f; rw [hf.2] at this; simp at this; omega
      · intro f₁ hf₁ f₂ hf₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
        funext j
        by_cases hj : j.1 < m
        · exact congrFun heq ⟨j.1, hj⟩
        · have hj_eq : j = ⟨m, by omega⟩ := Fin.ext (by have := j.2; dsimp; omega)
          rw [hj_eq, hf₁.2, hf₂.2]
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        refine ⟨addBit g, ?_, by funext j; simp [drop, addBit, j.2]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlast : addBit g ⟨m, by omega⟩ = true := by simp [addBit]
        have hdrop : drop (addBit g) = g := by funext j; simp [drop, addBit, j.2]
        have := hcnt_rel (addBit g); rw [hlast, hdrop] at this; simp at this
        exact ⟨by omega, hlast⟩
    · rw [if_neg hr, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ ⟨hc, hl⟩
      have := hcnt_rel f; rw [hl] at this; simp at this; omega

/-- Vandermonde convolution for `q0`:
`∑ r ∈ range (A + 2), q0 A r bit1 * q0 B r bit2`. -/
private lemma u8 (A B : ℕ) (bit1 bit2 : Bool) :
    ∑ r ∈ Finset.range (A + 2), q0 A r bit1 * q0 B r bit2 =
      match bit1, bit2 with
      | false, false => Nat.choose (A + B) A
      | false, true  => if 1 ≤ A then Nat.choose (A + B) (A - 1) else 0
      | true,  false => Nat.choose (A + B) (A + 1)
      | true,  true  => Nat.choose (A + B) A := by
  have hvand : ∀ s : ℕ, ∑ i ∈ Finset.range (s + 1), Nat.choose A i * Nat.choose B (s - i) =
      Nat.choose (A + B) s := fun s => by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose A i * Nat.choose B j)]
  have hsum_eq : ∑ r ∈ Finset.range (A + 1), Nat.choose A r * Nat.choose B r = Nat.choose (A + B) A := by
    rw [← hvand A]
    refine Finset.sum_bij (fun r _ => A - r) ?_ ?_ ?_ ?_
    · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
    · intro a ha b hb h; have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
    · intro j hj; exact ⟨A - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩
    · intro r hr
      have hrA : r ≤ A := by have := Finset.mem_range.mp hr; omega
      rw [Nat.choose_symm hrA, Nat.sub_sub_self hrA]
  cases bit1 <;> cases bit2
  · -- false, false
    simp only [q0, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega), zero_mul, add_zero]
    exact hsum_eq
  · -- false, true
    simp only [q0, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega), zero_mul, add_zero]
    by_cases hA : 1 ≤ A
    · rw [if_pos hA]
      rw [Finset.sum_range_succ' (fun r => Nat.choose A r * if 1 ≤ r then Nat.choose B (r - 1) else 0) A]
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, mul_zero, add_zero,
        show ∀ x : ℕ, 1 ≤ x + 1 from fun _ => by omega, Nat.add_sub_cancel]
      rw [← hvand (A - 1), show A - 1 + 1 = A by omega]
      refine Finset.sum_bij (fun j _ => A - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      · intro a ha b hb h; have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
      · intro i hi; exact ⟨A - 1 - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
          by have := Finset.mem_range.mp hi; omega⟩
      · intro j hj
        have hjA : j + 1 ≤ A := by have := Finset.mem_range.mp hj; omega
        have hsub1 : A - (j + 1) = A - 1 - j := by omega
        have hsub2 : A - 1 - (A - 1 - j) = j := by omega
        rw [← Nat.choose_symm hjA, hsub1, hsub2]
    · rw [if_neg hA]
      have hA0 : A = 0 := by omega
      subst hA0; simp
  · -- true, false
    simp only [q0, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_range_succ' (fun r => (if 1 ≤ r then Nat.choose A (r - 1) else 0) * Nat.choose B r) (A + 1)]
    simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero,
      show ∀ x : ℕ, 1 ≤ x + 1 from fun _ => by omega, Nat.add_sub_cancel]
    conv_rhs => rw [← hvand (A + 1), Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (show A < A + 1 by omega), zero_mul, add_zero]
    refine Finset.sum_bij (fun j _ => A - j) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    · intro a ha b hb h; have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
    · intro i hi; exact ⟨A - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
        by have := Finset.mem_range.mp hi; omega⟩
    · intro j hj
      have hjA : j ≤ A := by have := Finset.mem_range.mp hj; omega
      have hsub : A + 1 - (A - j) = j + 1 := by omega
      rw [Nat.choose_symm hjA, hsub]
  · -- true, true
    simp only [q0, ↓reduceIte]
    rw [Finset.sum_range_succ' (fun r => (if 1 ≤ r then Nat.choose A (r - 1) else 0) * (if 1 ≤ r then Nat.choose B (r - 1) else 0)) (A + 1)]
    simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero,
      show ∀ x : ℕ, 1 ≤ x + 1 from fun _ => by omega, Nat.add_sub_cancel]
    exact hsum_eq

/-- Signature of a 7-bit arborescence `T : Fin 7 → Bool` in `Fin 2 × Fin 3 × Fin 3 × Fin 3`:
- first coordinate: `0` if `T 4 = false`, `1` if `T 4 = true`
- remaining three coordinates (`0 ↦ -1, 1 ↦ 0, 2 ↦ +1`):
  `1 + T 0 - T 5`, `1 + T 1 - T 6`, `1 + T 2 - T 3`. -/
private def x1 (a b : Bool) : Fin 3 :=
  match a, b with
  | false, true  => 0
  | false, false => 1
  | true,  true  => 1
  | true,  false => 2

private def w0 (T : Fin 7 → Bool) : Fin 2 × Fin 3 × Fin 3 × Fin 3 :=
  (if T 4 then 1 else 0, x1 (T 0) (T 5), x1 (T 1) (T 6), x1 (T 2) (T 3))

private def y5 (x y z : ℕ) : Fin 3 → ℕ
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => z

private def v4 (s : Fin 2 × Fin 3 × Fin 3 × Fin 3) (x y z : ℕ) : ℕ :=
  (if s.1 = 0 then y + z else x + y) * y5 x y z s.2.1 * y5 x y z s.2.2.1 * y5 x y z s.2.2.2

/-- Exact count of arborescences in `Fin 7 → Bool` for each signature `s`. -/
private def u1 (s : Fin 2 × Fin 3 × Fin 3 × Fin 3) : ℕ :=
  match s.1.1, s.2.1.1, s.2.2.1.1, s.2.2.2.1 with
  | 0, 0, 0, 0 => 1 | 0, 0, 0, 1 => 1 | 0, 0, 1, 0 => 1 | 0, 0, 1, 1 => 1
  | 0, 1, 0, 0 => 2 | 0, 1, 0, 1 => 2 | 0, 1, 1, 0 => 3 | 0, 1, 1, 1 => 3
  | 0, 1, 2, 0 => 1 | 0, 1, 2, 1 => 1 | 0, 2, 0, 0 => 1 | 0, 2, 0, 1 => 1
  | 0, 2, 1, 0 => 2 | 0, 2, 1, 1 => 2 | 0, 2, 2, 0 => 1 | 0, 2, 2, 1 => 1
  | 1, 0, 0, 0 => 1 | 1, 0, 0, 1 => 1 | 1, 0, 1, 0 => 1 | 1, 0, 1, 1 => 1
  | 1, 1, 0, 0 => 1 | 1, 1, 0, 1 => 1 | 1, 1, 1, 0 => 1 | 1, 1, 1, 1 => 1
  | _, _, _, _ => 0

/-- Bitmask bijection `Fin 128 ≃ (Fin 7 → Bool)` for fast computable `decide`. -/
private def v8 (m : Fin 128) : Fin 7 → Bool :=
  fun i => Nat.testBit m.1 i.1

private def x7 (T : Fin 7 → Bool) : Fin 128 :=
  ⟨∑ i : Fin 7, if T i then 2 ^ i.1 else 0, by
    have h : ∑ i : Fin 7, (if T i then 2 ^ i.1 else 0) ≤ ∑ i : Fin 7, 2 ^ i.1 :=
      Finset.sum_le_sum fun i _ => by cases T i <;> simp
    have h127 : ∑ i : Fin 7, 2 ^ i.1 = 127 := by decide
    omega⟩

private lemma u7 (T : Fin 7 → Bool) : v8 (x7 T) = T := by
  have h : ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool) (i : Fin 7),
      v8 (x7 (fun j : Fin 7 =>
        match j.1 with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6)) i =
      match i.1 with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6 := by
    decide
  have hT : T = fun j : Fin 7 =>
      match j.1 with | 0 => T 0 | 1 => T 1 | 2 => T 2 | 3 => T 3 | 4 => T 4 | 5 => T 5 | _ => T 6 := by
    funext j; fin_cases j <;> rfl
  conv_lhs => rw [hT]
  conv_rhs => rw [hT]
  funext i
  exact h (T 0) (T 1) (T 2) (T 3) (T 4) (T 5) (T 6) i

private lemma x4 (m : Fin 128) : x7 (v8 m) = m := by
  revert m; decide

private lemma w8 (s : Fin 2 × Fin 3 × Fin 3 × Fin 3) :
    (Finset.univ.filter (fun m : Fin 128 => x3 (v8 m) = true ∧ w0 (v8 m) = s)).card =
      u1 s := by
  revert s; decide

/-- Verified by finite computation on `Fin 128 ≃ (Fin 7 → Bool)`. -/
private lemma x8 (s : Fin 2 × Fin 3 × Fin 3 × Fin 3) :
    ((Finset.univ.filter (fun T : Fin 7 → Bool => x3 T = true)).filter (fun T => w0 T = s)).card =
      u1 s := by
  rw [← w8 s]
  refine Finset.card_bij (fun T _ => x7 T) ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    rw [u7]; exact hT
  · intro T₁ _ T₂ _ heq
    have := congrArg v8 heq
    rwa [u7, u7] at this
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact ⟨v8 m, by simp [hm], x4 m⟩

/-- Pure polynomial identity collapsing the 32-arborescence sum! -/
private lemma x2 (x y z : ℕ) :
    ∑ T ∈ Finset.univ.filter (fun T : Fin 7 → Bool => x3 T = true), v4 (w0 T) x y z =
      (x + y) ^ 4 + (x + y) ^ 3 * (y + z) + (x + y) ^ 2 * (y + z) ^ 2 + (x + y) * (y + z) ^ 3 := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun T : Fin 7 → Bool => x3 T = true))
    (t := (Finset.univ : Finset (Fin 2 × Fin 3 × Fin 3 × Fin 3)))
    (g := w0) (fun _ _ => Finset.mem_univ _) (fun T => v4 (w0 T) x y z)
  rw [← hfib]
  have hcongr : ∑ s : Fin 2 × Fin 3 × Fin 3 × Fin 3,
      ∑ T ∈ (Finset.univ.filter (fun T : Fin 7 → Bool => x3 T = true)).filter (fun T => w0 T = s),
        v4 (w0 T) x y z =
      ∑ s : Fin 2 × Fin 3 × Fin 3 × Fin 3, u1 s * v4 s x y z := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]),
      Finset.sum_const, smul_eq_mul, x8 s]
  rw [hcongr]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
    u1, v4, y5, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  ring

private lemma r7 {N : ℕ} (hN : 1 ≤ N) (r : ℕ) (bit : Bool) :
    (Finset.univ.filter (fun f : Fin N → Bool =>
      q8 f = r ∧ f ⟨N - 1, by omega⟩ = bit)).card = q0 (N - 1) r bit := by
  cases N with
  | zero => omega
  | succ m => exact r8 m r bit

private lemma v9 (f : ZMod 4 → ℕ) : ∏ d : ZMod 4, f d = f 0 * f 1 * f 2 * f 3 := by
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

/-- Counting valid stacks for fixed `0 ≤ k < n`:
`#{P | r2 hk P} = C(n,k)^4 + C(n,k)^3*C(n,k+1) + C(n,k)^2*C(n,k+1)^2 + C(n,k)*C(n,k+1)^3`. -/
private lemma w9 {n k : ℕ} (hk : k < n) :
    (Finset.univ.filter (fun P : ∀ v : q6, Fin (r6 n k v) → Bool => r2 hk P)).card =
      (Nat.choose n k) ^ 4 + (Nat.choose n k) ^ 3 * Nat.choose n (k + 1) +
      (Nat.choose n k) ^ 2 * (Nat.choose n (k + 1)) ^ 2 +
      Nat.choose n k * (Nat.choose n (k + 1)) ^ 3 := by
  let Arbs := Finset.univ.filter (fun T : Fin 7 → Bool => x3 T = true)
  -- Partition valid stacks by their last-exit arborescence T = q7 hk P
  have hpartT : (Finset.univ.filter (fun P : ∀ v : q6, Fin (r6 n k v) → Bool => r2 hk P)).card =
      ∑ T ∈ Arbs,
        (Finset.univ.filter (fun P : ∀ v : q6, Fin (r6 n k v) → Bool =>
          (∀ d : ZMod 4, q8 (P (false, d)) = q8 (P (true, d - 1))) ∧
          q7 hk P = T)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Arbs]
      unfold r2
      exact ⟨fun ⟨h1, h2⟩ => ⟨q7 hk P, h2, h1, rfl⟩,
             fun ⟨T, hT, h1, h2⟩ => ⟨h1, by rw [h2]; exact hT⟩⟩
    · intro T₁ _ T₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro P h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
  rw [hpartT]
  -- For each fixed T ∈ Arbs, count by partitioning by b : ZMod 4 → Fin (k + 2)
  have hfixedT : ∀ T ∈ Arbs,
      (Finset.univ.filter (fun P : ∀ v : q6, Fin (r6 n k v) → Bool =>
        (∀ d : ZMod 4, q8 (P (false, d)) = q8 (P (true, d - 1))) ∧
        q7 hk P = T)).card =
      v4 (w0 T) (if 1 ≤ k then Nat.choose (n - 1) (k - 1) else 0)
        (Nat.choose (n - 1) k) (Nat.choose (n - 1) (k + 1)) := by
    intro T _
    let bOf : (∀ v : q6, Fin (r6 n k v) → Bool) → (ZMod 4 → Fin (k + 2)) :=
      fun P d => ⟨q8 (P (true, d)), by
        have hle : q8 (P (true, d)) ≤ k + 1 := by
          unfold q8
          calc (Finset.univ.filter (fun j : Fin (r6 n k (true, d)) => P (true, d) j = true)).card
              ≤ (Finset.univ : Finset (Fin (r6 n k (true, d)))).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = k + 1 := by rw [Finset.card_univ, Fintype.card_fin]; rfl
        omega⟩
    have hpartB : (Finset.univ.filter (fun P : ∀ v : q6, Fin (r6 n k v) → Bool =>
          (∀ d : ZMod 4, q8 (P (false, d)) = q8 (P (true, d - 1))) ∧
          q7 hk P = T)).card =
        ∑ b : ZMod 4 → Fin (k + 2),
          (Finset.univ.filter (fun P : ∀ v : q6, Fin (r6 n k v) → Bool =>
            (∀ d : ZMod 4, q8 (P (true, d)) = (b d).1) ∧
            (∀ d : ZMod 4, q8 (P (false, d)) = (b (d - 1)).1) ∧
            q7 hk P = T)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · rintro ⟨hbal, hT⟩
          exact ⟨bOf P, fun _ => rfl, fun d => hbal d, hT⟩
        · rintro ⟨b, h1, h2, hT⟩
          exact ⟨fun d => (h2 d).trans (h1 (d - 1)).symm, hT⟩
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro P h1 h2
        simp only [Finset.mem_filter] at h1 h2
        apply hne; funext d; apply Fin.ext
        exact (h1.2.1 d).symm.trans (h2.2.1 d)
    rw [hpartB]
    -- For each fixed b, the 8 state slices are completely independent!
    have hprod_b : ∀ b : ZMod 4 → Fin (k + 2),
        (Finset.univ.filter (fun P : ∀ v : q6, Fin (r6 n k v) → Bool =>
          (∀ d : ZMod 4, q8 (P (true, d)) = (b d).1) ∧
          (∀ d : ZMod 4, q8 (P (false, d)) = (b (d - 1)).1) ∧
          q7 hk P = T)).card =
        (Nat.choose (k + 1) (b 0).1 * q0 (n - k - 1) (b 0).1 (T 4)) *
        (q0 k (b 1).1 (T 0) * q0 (n - k - 1) (b 1).1 (T 5)) *
        (q0 k (b 2).1 (T 1) * q0 (n - k - 1) (b 2).1 (T 6)) *
        (q0 k (b 3).1 (T 2) * q0 (n - k - 1) (b 3).1 (T 3)) := by
      intro b
      -- Express filter as Fintype.piFinset over the 8 states!
      let slice : ∀ v : q6, Finset (Fin (r6 n k v) → Bool)
        | (true, d) =>
          if d = 0 then Finset.univ.filter (fun f => q8 f = (b 0).1)
          else if d = 1 then Finset.univ.filter (fun f => q8 f = (b 1).1 ∧ f ⟨k, by simp [r6]⟩ = T 0)
          else if d = 2 then Finset.univ.filter (fun f => q8 f = (b 2).1 ∧ f ⟨k, by simp [r6]⟩ = T 1)
          else Finset.univ.filter (fun f => q8 f = (b 3).1 ∧ f ⟨k, by simp [r6]⟩ = T 2)
        | (false, d) =>
          if d = 0 then Finset.univ.filter (fun f => q8 f = (b 3).1 ∧ f ⟨n - k - 1, by simp [r6]; omega⟩ = T 3)
          else if d = 1 then Finset.univ.filter (fun f => q8 f = (b 0).1 ∧ f ⟨n - k - 1, by simp [r6]; omega⟩ = T 4)
          else if d = 2 then Finset.univ.filter (fun f => q8 f = (b 1).1 ∧ f ⟨n - k - 1, by simp [r6]; omega⟩ = T 5)
          else Finset.univ.filter (fun f => q8 f = (b 2).1 ∧ f ⟨n - k - 1, by simp [r6]; omega⟩ = T 6)
      have h10 : (1 : ZMod 4) ≠ 0 := by decide
      have h20 : (2 : ZMod 4) ≠ 0 := by decide
      have h21 : (2 : ZMod 4) ≠ 1 := by decide
      have h30 : (3 : ZMod 4) ≠ 0 := by decide
      have h31 : (3 : ZMod 4) ≠ 1 := by decide
      have h32 : (3 : ZMod 4) ≠ 2 := by decide
      have hpi : Finset.univ.filter (fun P : ∀ v : q6, Fin (r6 n k v) → Bool =>
            (∀ d : ZMod 4, q8 (P (true, d)) = (b d).1) ∧
            (∀ d : ZMod 4, q8 (P (false, d)) = (b (d - 1)).1) ∧
            q7 hk P = T) = Fintype.piFinset slice := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
        constructor
        · rintro ⟨h1, h2, hT⟩ ⟨_ | _, d⟩
          · rcases t9 d with rfl | rfl | rfl | rfl
            · simp only [slice, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by simpa [show (0 : ZMod 4) - 1 = 3 by decide] using h2 0,
                     by simpa [q7, r0, r6] using congrFun hT 3⟩
            · simp only [slice, h10, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by simpa [show (1 : ZMod 4) - 1 = 0 by decide] using h2 1,
                     by simpa [q7, r0, r6] using congrFun hT 4⟩
            · simp only [slice, h20, h21, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by simpa [show (2 : ZMod 4) - 1 = 1 by decide] using h2 2,
                     by simpa [q7, r0, r6] using congrFun hT 5⟩
            · simp only [slice, h30, h31, h32, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by simpa [show (3 : ZMod 4) - 1 = 2 by decide] using h2 3,
                     by simpa [q7, r0, r6] using congrFun hT 6⟩
          · rcases t9 d with rfl | rfl | rfl | rfl
            · simp only [slice, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact h1 0
            · simp only [slice, h10, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨h1 1, by simpa [q7, r0, r6] using congrFun hT 0⟩
            · simp only [slice, h20, h21, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨h1 2, by simpa [q7, r0, r6] using congrFun hT 1⟩
            · simp only [slice, h30, h31, h32, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨h1 3, by simpa [q7, r0, r6] using congrFun hT 2⟩
        · intro h
          have ht0 := h (true, 0); simp only [slice, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ht0
          have ht1 := h (true, 1); simp only [slice, h10, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ht1
          have ht2 := h (true, 2); simp only [slice, h20, h21, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ht2
          have ht3 := h (true, 3); simp only [slice, h30, h31, h32, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ht3
          have hf0 := h (false, 0); simp only [slice, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hf0
          have hf1 := h (false, 1); simp only [slice, h10, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hf1
          have hf2 := h (false, 2); simp only [slice, h20, h21, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hf2
          have hf3 := h (false, 3); simp only [slice, h30, h31, h32, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hf3
          refine ⟨?_, ?_, ?_⟩
          · intro d
            rcases t9 d with rfl | rfl | rfl | rfl
            · exact ht0
            · exact ht1.1
            · exact ht2.1
            · exact ht3.1
          · intro d
            rcases t9 d with rfl | rfl | rfl | rfl
            · rw [show (0 : ZMod 4) - 1 = 3 by decide]; exact hf0.1
            · rw [show (1 : ZMod 4) - 1 = 0 by decide]; exact hf1.1
            · rw [show (2 : ZMod 4) - 1 = 1 by decide]; exact hf2.1
            · rw [show (3 : ZMod 4) - 1 = 2 by decide]; exact hf3.1
          · funext i; fin_cases i
            · exact ht1.2
            · exact ht2.2
            · exact ht3.2
            · exact hf0.2
            · exact hf1.2
            · exact hf2.2
            · exact hf3.2
      rw [hpi, Fintype.card_piFinset, Fintype.prod_prod_type, Fintype.prod_bool, v9, v9]
      have cL0 : (slice (true, 0)).card = Nat.choose (k + 1) (b 0).1 := by
        simp only [slice, ↓reduceIte]; exact s8 (k + 1) (b 0).1
      have cL1 : (slice (true, 1)).card = q0 k (b 1).1 (T 0) := by
        simp only [slice, h10, ↓reduceIte]
        exact r8 k (b 1).1 (T 0)
      have cL2 : (slice (true, 2)).card = q0 k (b 2).1 (T 1) := by
        simp only [slice, h20, h21, ↓reduceIte]
        exact r8 k (b 2).1 (T 1)
      have cL3 : (slice (true, 3)).card = q0 k (b 3).1 (T 2) := by
        simp only [slice, h30, h31, h32, ↓reduceIte]
        exact r8 k (b 3).1 (T 2)
      have cR0 : (slice (false, 0)).card = q0 (n - k - 1) (b 3).1 (T 3) := by
        simp only [slice, ↓reduceIte, r6]; exact r7 (by omega) (b 3).1 (T 3)
      have cR1 : (slice (false, 1)).card = q0 (n - k - 1) (b 0).1 (T 4) := by
        simp only [slice, h10, ↓reduceIte, r6]; exact r7 (by omega) (b 0).1 (T 4)
      have cR2 : (slice (false, 2)).card = q0 (n - k - 1) (b 1).1 (T 5) := by
        simp only [slice, h20, h21, ↓reduceIte, r6]; exact r7 (by omega) (b 1).1 (T 5)
      have cR3 : (slice (false, 3)).card = q0 (n - k - 1) (b 2).1 (T 6) := by
        simp only [slice, h30, h31, h32, ↓reduceIte, r6]; exact r7 (by omega) (b 2).1 (T 6)
      rw [cL0, cL1, cL2, cL3, cR0, cR1, cR2, cR3]
      ring
    simp_rw [hprod_b]
    -- Factor sum over b : ZMod 4 → Fin (k + 2) into product of 4 sums over Fin (k + 2)
    let F : ZMod 4 → Fin (k + 2) → ℕ
      | d, r =>
        if d = 0 then Nat.choose (k + 1) r.1 * q0 (n - k - 1) r.1 (T 4)
        else if d = 1 then q0 k r.1 (T 0) * q0 (n - k - 1) r.1 (T 5)
        else if d = 2 then q0 k r.1 (T 1) * q0 (n - k - 1) r.1 (T 6)
        else q0 k r.1 (T 2) * q0 (n - k - 1) r.1 (T 3)
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    have h21 : (2 : ZMod 4) ≠ 1 := by decide
    have h30 : (3 : ZMod 4) ≠ 0 := by decide
    have h31 : (3 : ZMod 4) ≠ 1 := by decide
    have h32 : (3 : ZMod 4) ≠ 2 := by decide
    have hfac : ∑ b : ZMod 4 → Fin (k + 2),
        (Nat.choose (k + 1) (b 0).1 * q0 (n - k - 1) (b 0).1 (T 4)) *
        (q0 k (b 1).1 (T 0) * q0 (n - k - 1) (b 1).1 (T 5)) *
        (q0 k (b 2).1 (T 1) * q0 (n - k - 1) (b 2).1 (T 6)) *
        (q0 k (b 3).1 (T 2) * q0 (n - k - 1) (b 3).1 (T 3)) =
        ∏ d : ZMod 4, ∑ r : Fin (k + 2), F d r := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [v9]
      simp only [F, ↓reduceIte, h10, h20, h21, h30, h31, h32]
    rw [hfac, v9]
    simp only [F, ↓reduceIte, h10, h20, h21, h30, h31, h32]
    -- Evaluate each of the 4 Vandermonde sums!
    have hsum0 : ∑ r : Fin (k + 2), Nat.choose (k + 1) r.1 * q0 (n - k - 1) r.1 (T 4) =
        if (w0 T).1 = 0 then Nat.choose (n - 1) k + Nat.choose (n - 1) (k + 1)
        else (if 1 ≤ k then Nat.choose (n - 1) (k - 1) else 0) + Nat.choose (n - 1) k := by
      rw [Fin.sum_univ_eq_sum_range (fun r => Nat.choose (k + 1) r * q0 (n - k - 1) r (T 4))]
      have hpad : ∑ r ∈ Finset.range (k + 2), Nat.choose (k + 1) r * q0 (n - k - 1) r (T 4) =
          ∑ r ∈ Finset.range (k + 1 + 2), q0 (k + 1) r false * q0 (n - k - 1) r (T 4) := by
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [q0, Bool.false_eq_true, ↓reduceIte,
          Nat.choose_eq_zero_of_lt (show k + 1 < k + 2 by omega), zero_mul, add_zero]
      rw [hpad, u8]
      have hadd : k + 1 + (n - k - 1) = n := by omega
      cases hT4 : T 4
      · simp only [w0, hT4, Bool.false_eq_true, ↓reduceIte, hadd]
        have hch := Nat.choose_succ_succ (n - 1) k
        rw [show (n - 1).succ = n by omega] at hch
        exact hch
      · simp only [w0, hT4, ↓reduceIte, hadd, show 1 ≤ k + 1 by omega, Nat.add_sub_cancel,
          show (1 : Fin 2) ≠ 0 by decide]
        by_cases hk1 : 1 ≤ k
        · rw [if_pos hk1]
          have hch := Nat.choose_succ_succ (n - 1) (k - 1)
          rw [show (n - 1).succ = n by omega, show (k - 1).succ = k by omega] at hch
          omega
        · rw [if_neg hk1]
          have hk0 : k = 0 := by omega
          rw [hk0]; simp
    have hsumD : ∀ (a b : Bool),
        ∑ r : Fin (k + 2), q0 k r.1 a * q0 (n - k - 1) r.1 b =
        y5 (if 1 ≤ k then Nat.choose (n - 1) (k - 1) else 0)
           (Nat.choose (n - 1) k) (Nat.choose (n - 1) (k + 1)) (x1 a b) := by
      intro a b
      rw [Fin.sum_univ_eq_sum_range (fun r => q0 k r a * q0 (n - k - 1) r b)]
      rw [u8]
      have hadd : k + (n - k - 1) = n - 1 := by omega
      rw [hadd]
      cases a <;> cases b <;> simp [x1, y5]
    rw [hsum0, hsumD (T 0) (T 5), hsumD (T 1) (T 6), hsumD (T 2) (T 3)]
    simp only [v4, w0]
  rw [Finset.sum_congr rfl hfixedT, x2]
  have hA : (if 1 ≤ k then Nat.choose (n - 1) (k - 1) else 0) + Nat.choose (n - 1) k = Nat.choose n k := by
    by_cases hk1 : 1 ≤ k
    · rw [if_pos hk1]
      have hch := Nat.choose_succ_succ (n - 1) (k - 1)
      rw [show (n - 1).succ = n by omega, show (k - 1).succ = k by omega] at hch
      omega
    · rw [if_neg hk1]
      have hk0 : k = 0 := by omega
      rw [hk0]; simp
  have hB : Nat.choose (n - 1) k + Nat.choose (n - 1) (k + 1) = Nat.choose n (k + 1) := by
    have hch := Nat.choose_succ_succ (n - 1) k
    rw [show (n - 1).succ = n by omega] at hch
    exact hch.symm
  rw [hA, hB]

/-! ### Part 5: Summing over `k = 0..n` to obtain Peter Bala's formula -/

private lemma x5 (n : ℕ) :
    (∑ k ∈ Finset.range n,
      ((Nat.choose n k) ^ 4 + (Nat.choose n k) ^ 3 * Nat.choose n (k + 1) +
       (Nat.choose n k) ^ 2 * (Nat.choose n (k + 1)) ^ 2 +
       Nat.choose n k * (Nat.choose n (k + 1)) ^ 3)) + 1 =
    ∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) k) ^ 2 * (Nat.choose n k) ^ 2 := by
  let a : ℕ → ℕ := fun k => Nat.choose n k
  have hsym : ∑ k ∈ Finset.range n, a k ^ 3 * a (k + 1) =
      ∑ k ∈ Finset.range n, a k * a (k + 1) ^ 3 := by
    refine Finset.sum_bij (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
    · intro k₁ hk₁ k₂ hk₂ h; have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega
    · intro j hj; exact ⟨n - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩
    · intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      have h1 : a (n - 1 - k) = a (k + 1) := by
        dsimp only [a]; rw [← Nat.choose_symm (by omega : k + 1 ≤ n)]; congr 1; omega
      have h2 : a (n - 1 - k + 1) = a k := by
        dsimp only [a]; rw [← Nat.choose_symm (by omega : k ≤ n)]; congr 1; omega
      rw [h1, h2]; ring
  have hRHS_split : ∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) k) ^ 2 * (a k) ^ 2 =
      1 + ∑ k ∈ Finset.range n, (a k + a (k + 1)) ^ 2 * (a (k + 1)) ^ 2 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, one_pow, mul_one, a]
    rw [add_comm]
    rfl
  have ha_pow4 : ∑ k ∈ Finset.range n, a (k + 1) ^ 4 + 1 = ∑ k ∈ Finset.range n, a k ^ 4 + 1 := by
    have hL : ∑ k ∈ Finset.range (n + 1), a k ^ 4 = ∑ k ∈ Finset.range n, a (k + 1) ^ 4 + 1 := by
      rw [Finset.sum_range_succ']; simp [a]
    have hR : ∑ k ∈ Finset.range (n + 1), a k ^ 4 = ∑ k ∈ Finset.range n, a k ^ 4 + 1 := by
      rw [Finset.sum_range_succ]; simp [a]
    omega
  rw [hRHS_split]
  have hRHS_exp : ∑ k ∈ Finset.range n, (a k + a (k + 1)) ^ 2 * a (k + 1) ^ 2 =
      (∑ k ∈ Finset.range n, a (k + 1) ^ 4) +
      2 * (∑ k ∈ Finset.range n, a k * a (k + 1) ^ 3) +
      (∑ k ∈ Finset.range n, a k ^ 2 * a (k + 1) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hLHS_exp : ∑ k ∈ Finset.range n,
      (a k ^ 4 + a k ^ 3 * a (k + 1) + a k ^ 2 * a (k + 1) ^ 2 + a k * a (k + 1) ^ 3) =
      (∑ k ∈ Finset.range n, a k ^ 4) +
      (∑ k ∈ Finset.range n, a k ^ 3 * a (k + 1)) +
      (∑ k ∈ Finset.range n, a k ^ 2 * a (k + 1) ^ 2) +
      (∑ k ∈ Finset.range n, a k * a (k + 1) ^ 3) := by
    simp only [Finset.sum_add_distrib]
  change (∑ k ∈ Finset.range n,
      (a k ^ 4 + a k ^ 3 * a (k + 1) + a k ^ 2 * a (k + 1) ^ 2 + a k * a (k + 1) ^ 3)) + 1 = _
  rw [hLHS_exp, hRHS_exp, hsym]
  omega

theorem solve :
    ∀ n : ℕ, a198256 n =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) k) ^ 2 * (Nat.choose n k) ^ 2 := by
  intro n
  unfold a198256
  have hpart : (Finset.univ.filter (IsMeander n)).card =
      ∑ k ∈ Finset.range (n + 1),
        (Finset.univ.filter (fun S : Fin (4 * (n + 1)) → Bool =>
          IsMeander n S ∧ q5 S (true, 0) = k + 1)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro hM
        have hst := s9 hM
        exact ⟨q5 S (true, 0) - 1, by omega, hM, by omega⟩
      · rintro ⟨_, _, hM, _⟩; exact hM
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro S h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
  rw [hpart, Finset.sum_range_succ, w7 n]
  have hlt : ∑ k ∈ Finset.range n,
      (Finset.univ.filter (fun S : Fin (4 * (n + 1)) → Bool =>
        IsMeander n S ∧ q5 S (true, 0) = k + 1)).card =
      ∑ k ∈ Finset.range n,
        ((Nat.choose n k) ^ 4 + (Nat.choose n k) ^ 3 * Nat.choose n (k + 1) +
         (Nat.choose n k) ^ 2 * (Nat.choose n (k + 1)) ^ 2 +
         Nat.choose n k * (Nat.choose n (k + 1)) ^ 3) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    rw [u6 hkn, w9 hkn]
  rw [hlt]
  exact x5 n

end OMA.A198256Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a198256.main :=
  OMA.A198256Proof.solve
