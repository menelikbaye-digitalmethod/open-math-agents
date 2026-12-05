import OMAStatements.S_oeis_a207596
import Mathlib

open OMA.S_oeis_a207596

/-- Number of ways to continue a pair of rows `s`, `t` by `n` further rows. -/
def OMA.a207596_W2 {α : Type} [Fintype α] (B : α → α → Prop) [DecidableRel B] (T : α → α → α → Prop)
    [∀ s t u, Decidable (T s t u)] : ℕ → α → α → ℕ
  | 0, _, _ => 1
  | n + 1, s, t => ∑ u : α, if B t u ∧ T s t u then OMA.a207596_W2 B T n t u else 0

/-- The chain conditions on an array with `n + 2` rows. -/
def OMA.a207596_C {α : Type} (B : α → α → Prop) (T : α → α → α → Prop) (n : ℕ) (x : Fin (n + 2) → α) : Prop :=
  (∀ i : Fin (n + 1), B (x i.castSucc) (x i.succ)) ∧
    (∀ i : Fin n, T (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ))

instance OMA.a207596_decC {α : Type} (B : α → α → Prop) [DecidableRel B] (T : α → α → α → Prop)
    [∀ s t u, Decidable (T s t u)] (n : ℕ) (x : Fin (n + 2) → α) : Decidable (OMA.a207596_C B T n x) :=
  inferInstanceAs (Decidable ((∀ i : Fin (n + 1), B (x i.castSucc) (x i.succ)) ∧
    (∀ i : Fin n, T (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ))))

theorem OMA.a207596_Ccons {α : Type} (B : α → α → Prop) (T : α → α → α → Prop) (n : ℕ) (a : α)
    (y : Fin (n + 2) → α) :
    OMA.a207596_C B T (n + 1) (Fin.cons a y) ↔ B a (y 0) ∧ T a (y 0) (y 1) ∧ OMA.a207596_C B T n y := by
  unfold OMA.a207596_C
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ (P := fun i : Fin (n + 1) =>
    T ((Fin.cons a y : Fin (n + 3) → α) i.castSucc.castSucc) ((Fin.cons a y : Fin (n + 3) → α) i.succ.castSucc)
      ((Fin.cons a y : Fin (n + 3) → α) i.succ.succ))]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc, Fin.succ_zero_eq_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h3, h2, h4⟩
  · rintro ⟨h1, h3, h2, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩

theorem OMA.a207596_V2 {α : Type} [Fintype α] [DecidableEq α] (B : α → α → Prop) [DecidableRel B]
    (T : α → α → α → Prop) [∀ s t u, Decidable (T s t u)] (n : ℕ) :
    ∀ s t : α, (∑ x : Fin (n + 2) → α,
      (if x 0 = s ∧ x 1 = t ∧ OMA.a207596_C B T n x then 1 else 0)) =
        if B s t then OMA.a207596_W2 B T n s t else 0 := by
  induction n with
  | zero =>
    intro s t
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 2 => α))
      (fun p => if p.1 = s ∧ p.2 0 = t ∧ B p.1 (p.2 0) then 1 else 0)
      (fun x => if x 0 = s ∧ x 1 = t ∧ OMA.a207596_C B T 0 x then 1 else 0)
      (fun p => by
        show _ = (if (Fin.cons p.1 p.2 : Fin 2 → α) 0 = s ∧ (Fin.cons p.1 p.2 : Fin 2 → α) 1 = t ∧
          OMA.a207596_C B T 0 (Fin.cons p.1 p.2) then 1 else 0)
        apply if_congr _ rfl rfl
        unfold OMA.a207596_C
        have e1 : (Fin.cons p.1 p.2 : Fin 2 → α) 1 = p.2 0 := by
          rw [← Fin.succ_zero_eq_one, Fin.cons_succ]
        rw [e1, Fin.cons_zero]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, h2, ?_, fun i => i.elim0⟩
          intro i
          obtain ⟨iv, hiv⟩ := i
          have hi : iv = 0 := by omega
          subst hi
          simpa using h3
        · rintro ⟨h1, h2, h3, -⟩
          refine ⟨h1, h2, ?_⟩
          have := h3 0
          simpa using this)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · dsimp only
      rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) α).symm
        (fun b => if s = s ∧ b = t ∧ B s b then 1 else 0)
        (fun y : Fin 1 → α => if s = s ∧ y 0 = t ∧ B s (y 0) then 1 else 0) (fun b => rfl)]
      rw [Finset.sum_eq_single t]
      · by_cases hb : B s t
        · rw [if_pos hb, if_pos ⟨rfl, rfl, hb⟩]; rfl
        · rw [if_neg hb, if_neg (fun h => hb h.2.2)]
      · intro b _ hb
        rw [if_neg (fun h => hb h.2.1)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg (fun h => ha h.1)]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ n ih =>
    intro s t
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 3) => α))
      (fun p => if p.1 = s ∧ p.2 0 = t ∧ B p.1 (p.2 0) ∧ T p.1 (p.2 0) (p.2 1) ∧ OMA.a207596_C B T n p.2 then 1 else 0)
      (fun x => if x 0 = s ∧ x 1 = t ∧ OMA.a207596_C B T (n + 1) x then 1 else 0)
      (fun p => by
        show _ = (if (Fin.cons p.1 p.2 : Fin (n + 3) → α) 0 = s ∧ (Fin.cons p.1 p.2 : Fin (n + 3) → α) 1 = t ∧
          OMA.a207596_C B T (n + 1) (Fin.cons p.1 p.2) then 1 else 0)
        apply if_congr _ rfl rfl
        have e1 : (Fin.cons p.1 p.2 : Fin (n + 3) → α) 1 = p.2 0 := by
          rw [← Fin.succ_zero_eq_one, Fin.cons_succ]
        rw [e1, Fin.cons_zero, OMA.a207596_Ccons])]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · dsimp only
      by_cases hb : B s t
      · rw [if_pos hb]
        show _ = ∑ u : α, if B t u ∧ T s t u then OMA.a207596_W2 B T n t u else 0
        have h2 : ∀ u : α, (if B t u ∧ T s t u then OMA.a207596_W2 B T n t u else 0) =
            ∑ y : Fin (n + 2) → α,
              (if y 0 = t ∧ y 1 = u ∧ T s t u ∧ OMA.a207596_C B T n y then 1 else 0) := by
          intro u
          by_cases ht : T s t u
          · rw [← Finset.sum_congr rfl (fun y _ => (if_congr (show (y 0 = t ∧ y 1 = u ∧ OMA.a207596_C B T n y) ↔
                (y 0 = t ∧ y 1 = u ∧ T s t u ∧ OMA.a207596_C B T n y) from
                ⟨fun h => ⟨h.1, h.2.1, ht, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩) rfl rfl)), ih t u]
            by_cases hb2 : B t u
            · rw [if_pos hb2, if_pos ⟨hb2, ht⟩]
            · rw [if_neg hb2, if_neg (fun h => hb2 h.1)]
          · rw [if_neg (fun h => ht h.2)]
            symm
            apply Finset.sum_eq_zero
            intro y _
            rw [if_neg (fun h => ht h.2.2.1)]
        rw [Finset.sum_congr rfl (fun u _ => h2 u), Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_eq_single (y 1)]
        · apply if_congr _ rfl rfl
          constructor
          · rintro ⟨-, h3, -, h5, h6⟩
            rw [h3] at h5
            exact ⟨h3, rfl, h5, h6⟩
          · rintro ⟨h3, -, h5, h6⟩
            refine ⟨rfl, h3, ?_, ?_, h6⟩
            · rw [h3]; exact hb
            · rw [h3]; exact h5
        · intro u _ hu
          rw [if_neg (fun h => hu h.2.1.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hb]
        apply Finset.sum_eq_zero
        intro y _
        rw [if_neg]
        rintro ⟨-, h3, h4, -⟩
        rw [h3] at h4
        exact hb h4
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg (fun h => ha h.1)]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- The number of arrays with `n + 2` rows satisfying the chain conditions. -/
theorem OMA.a207596_bridge2 {α : Type} [Fintype α] [DecidableEq α] (B : α → α → Prop) [DecidableRel B]
    (T : α → α → α → Prop) [∀ s t u, Decidable (T s t u)] (n : ℕ) :
    Nat.card {x : Fin (n + 2) → α // OMA.a207596_C B T n x} =
      ∑ s : α, ∑ t : α, if B s t then OMA.a207596_W2 B T n s t else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have h : ∀ x : Fin (n + 2) → α, (if OMA.a207596_C B T n x then 1 else 0) =
      ∑ s : α, ∑ t : α, if x 0 = s ∧ x 1 = t ∧ OMA.a207596_C B T n x then 1 else 0 := by
    intro x
    rw [Finset.sum_eq_single (x 0), Finset.sum_eq_single (x 1)]
    · apply if_congr _ rfl rfl
      exact ⟨fun h => ⟨rfl, rfl, h⟩, fun h => h.2.2⟩
    · intro t _ ht
      rw [if_neg (fun h => ht h.2.1.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs
      apply Finset.sum_eq_zero
      intro t _
      rw [if_neg (fun h => hs h.1.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  exact OMA.a207596_V2 B T n s t

theorem OMA.a207596_adj2 {α : Type} (P : α → α → Prop) (n : ℕ) (x : Fin (n + 1) → α) :
    (∀ i j : Fin (n + 1), (j : ℕ) = i + 1 → P (x i) (x j)) ↔ ∀ i : Fin n, P (x i.castSucc) (x i.succ) := by
  constructor
  · intro h i
    exact h i.castSucc i.succ (by simp)
  · intro h i j hij
    have hi : i.val < n := by have := j.isLt; omega
    have e1 : (⟨i.val, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
    have e2 : (⟨i.val, hi⟩ : Fin n).succ = j := Fin.ext (by simp [hij])
    have h' := h ⟨i.val, hi⟩
    rw [e1, e2] at h'
    exact h'

theorem OMA.a207596_adj3 {α : Type} (Q : α → α → α → Prop) (n : ℕ) (x : Fin (n + 2) → α) :
    (∀ i j l : Fin (n + 2), (j : ℕ) = i + 1 → (l : ℕ) = j + 1 → Q (x i) (x j) (x l)) ↔
      ∀ i : Fin n, Q (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ) := by
  constructor
  · intro h i
    exact h i.castSucc.castSucc i.succ.castSucc i.succ.succ (by simp) (by simp)
  · intro h i j l hij hjl
    have hi : i.val < n := by have := l.isLt; omega
    have e1 : (⟨i.val, hi⟩ : Fin n).castSucc.castSucc = i := Fin.ext rfl
    have e2 : (⟨i.val, hi⟩ : Fin n).succ.castSucc = j := Fin.ext (by simp [hij])
    have e3 : (⟨i.val, hi⟩ : Fin n).succ.succ = l := Fin.ext (by simp [hjl, hij])
    have h' := h ⟨i.val, hi⟩
    rw [e1, e2, e3] at h'
    exact h'

theorem OMA.a207596_card1 {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Nat.card {x : Fin 1 → α // P (x 0)} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ _ (fun x => rfl)

/-- Uniqueness of the digits in base `2 ^ 32`. -/
theorem OMA.a207596_dig (k : ℕ) : ∀ (c m : ℕ → ℕ), (∀ j, j < k → c j < 4294967296) → (∀ j, j < k → m j < 4294967296) →
    (∑ j ∈ Finset.range k, c j * 4294967296 ^ j) = (∑ j ∈ Finset.range k, m j * 4294967296 ^ j) →
    ∀ j, j < k → c j = m j := by
  induction k with
  | zero =>
    intro c m _ _ _ j hj
    omega
  | succ k ih =>
    intro c m hc hm h j hj
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
    have e1 : ∀ f : ℕ → ℕ, (∑ j ∈ Finset.range k, f (j + 1) * 4294967296 ^ (j + 1)) =
        4294967296 * ∑ j ∈ Finset.range k, f (j + 1) * 4294967296 ^ j := by
      intro f
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [e1 c, e1 m, pow_zero, mul_one, mul_one] at h
    have hc0 := hc 0 (by omega)
    have hm0 := hm 0 (by omega)
    have h0 : c 0 = m 0 := by
      generalize (∑ j ∈ Finset.range k, c (j + 1) * 4294967296 ^ j) = Sc at h
      generalize (∑ j ∈ Finset.range k, m (j + 1) * 4294967296 ^ j) = Sm at h
      omega
    have hrest : (∑ j ∈ Finset.range k, c (j + 1) * 4294967296 ^ j) =
        ∑ j ∈ Finset.range k, m (j + 1) * 4294967296 ^ j := by
      generalize (∑ j ∈ Finset.range k, c (j + 1) * 4294967296 ^ j) = Sc at h
      generalize (∑ j ∈ Finset.range k, m (j + 1) * 4294967296 ^ j) = Sm at h
      omega
    rcases j with _ | j
    · exact h0
    · exact ih (fun j => c (j + 1)) (fun j => m (j + 1)) (fun j hj => hc (j + 1) (by omega))
        (fun j hj => hm (j + 1) (by omega)) hrest j (by omega)

/-- A sum of powers indexed by classes, regrouped by class. -/
theorem OMA.a207596_regroup {β : Type} (S : Finset β) (g : β → ℕ) (p : β → Prop) [DecidablePred p] (k : ℕ)
    (hg : ∀ u ∈ S, g u < k) (f : ℕ → ℕ) :
    (∑ u ∈ S, if p u then f (g u) else 0) =
      ∑ j ∈ Finset.range k, (S.filter (fun u => g u = j ∧ p u)).card * f j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.range k) (fun u hu => Finset.mem_range.mpr (hg u hu))]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.filter_filter, Finset.card_filter, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [(Finset.mem_filter.mp hu).2]
  split_ifs <;> simp

/-- Entry `j` of a row (`0` outside the row). -/
def OMA.a207596_g (u : Fin 5 → Fin 2) (j : ℕ) : ℕ := if h : j < 5 then (u ⟨j, h⟩ : ℕ) else 0

/-- A row avoids the two horizontal patterns. -/
def OMA.a207596_Row (u : Fin 5 → Fin 2) : Prop :=
  ∀ j < 5 - 2, (OMA.a207596_g u j, OMA.a207596_g u (j + 1), OMA.a207596_g u (j + 2)) ≠ (0, 0, 0) ∧ (OMA.a207596_g u j, OMA.a207596_g u (j + 1), OMA.a207596_g u (j + 2)) ≠ (0, 1, 0)

/-- Three consecutive rows avoid the two vertical patterns in every column. -/
def OMA.a207596_T (u v w : Fin 5 → Fin 2) : Prop :=
  ∀ j < 5, (OMA.a207596_g u j, OMA.a207596_g v j, OMA.a207596_g w j) ≠ (0, 0, 1) ∧ (OMA.a207596_g u j, OMA.a207596_g v j, OMA.a207596_g w j) ≠ (1, 0, 1)

instance OMA.a207596_dRow (u : Fin 5 → Fin 2) : Decidable (OMA.a207596_Row u) :=
  inferInstanceAs (Decidable (∀ j < 5 - 2, (OMA.a207596_g u j, OMA.a207596_g u (j + 1), OMA.a207596_g u (j + 2)) ≠ (0, 0, 0) ∧ (OMA.a207596_g u j, OMA.a207596_g u (j + 1), OMA.a207596_g u (j + 2)) ≠ (0, 1, 0)))

instance OMA.a207596_dT (u v w : Fin 5 → Fin 2) : Decidable (OMA.a207596_T u v w) :=
  inferInstanceAs (Decidable (∀ j < 5, (OMA.a207596_g u j, OMA.a207596_g v j, OMA.a207596_g w j) ≠ (0, 0, 1) ∧ (OMA.a207596_g u j, OMA.a207596_g v j, OMA.a207596_g w j) ≠ (1, 0, 1)))

/-- Compatibility of two consecutive rows (with the row conditions). -/
abbrev OMA.a207596_B (u v : Fin 5 → Fin 2) : Prop := OMA.a207596_Row u ∧ OMA.a207596_Row v

theorem OMA.a207596_hget {L : ℕ} (x : Fin L → Fin 5 → Fin 2) (i : Fin L) (j : ℕ) : get x i.val j = OMA.a207596_g (x i) j := by
  unfold OMA.S_oeis_a207596.get OMA.a207596_g
  by_cases hj : j < 5
  · rw [dif_pos ⟨i.isLt, hj⟩, dif_pos hj]
  · rw [dif_neg (fun h => hj h.2), dif_neg hj]

theorem OMA.a207596_avH {L : ℕ} (x : Fin L → Fin 5 → Fin 2) :
    (∀ i < L, ∀ j < 5 - 2, (get x i j, get x i (j + 1), get x i (j + 2)) ≠ (0, 0, 0) ∧ (get x i j, get x i (j + 1), get x i (j + 2)) ≠ (0, 1, 0)) ↔ ∀ i : Fin L, OMA.a207596_Row (x i) := by
  constructor
  · intro h i j hj
    have h1 := h i.val i.isLt j hj
    rw [OMA.a207596_hget x i j, OMA.a207596_hget x i (j + 1), OMA.a207596_hget x i (j + 2)] at h1
    exact h1
  · intro h i hi j hj
    have h1 := h ⟨i, hi⟩ j hj
    have e : ∀ j, get x i j = OMA.a207596_g (x ⟨i, hi⟩) j := fun j => OMA.a207596_hget x ⟨i, hi⟩ j
    rw [e j, e (j + 1), e (j + 2)]
    exact h1

theorem OMA.a207596_avV (n : ℕ) (x : Fin (n + 2) → Fin 5 → Fin 2) :
    (∀ i < n + 2 - 2, ∀ j < 5, (get x i j, get x (i + 1) j, get x (i + 2) j) ≠ (0, 0, 1) ∧ (get x i j, get x (i + 1) j, get x (i + 2) j) ≠ (1, 0, 1)) ↔
      ∀ i : Fin n, OMA.a207596_T (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ) := by
  constructor
  · intro h i j hj
    have h1 := h i.val (by have := i.isLt; omega) j hj
    have e0 := OMA.a207596_hget x i.castSucc.castSucc j
    have e1 := OMA.a207596_hget x i.succ.castSucc j
    have e2 := OMA.a207596_hget x i.succ.succ j
    rw [show (i.castSucc.castSucc : Fin (n + 2)).val = i.val by simp] at e0
    rw [show (i.succ.castSucc : Fin (n + 2)).val = i.val + 1 by simp] at e1
    rw [show (i.succ.succ : Fin (n + 2)).val = i.val + 2 by simp <;> omega] at e2
    rw [e0, e1, e2] at h1
    exact h1
  · intro h i hi j hj
    have hi' : i < n := by omega
    have h1 := h ⟨i, hi'⟩ j hj
    have e0 := OMA.a207596_hget x (⟨i, hi'⟩ : Fin n).castSucc.castSucc j
    have e1 := OMA.a207596_hget x (⟨i, hi'⟩ : Fin n).succ.castSucc j
    have e2 := OMA.a207596_hget x (⟨i, hi'⟩ : Fin n).succ.succ j
    rw [show ((⟨i, hi'⟩ : Fin n).castSucc.castSucc : Fin (n + 2)).val = i by simp] at e0
    rw [show ((⟨i, hi'⟩ : Fin n).succ.castSucc : Fin (n + 2)).val = i + 1 by simp] at e1
    rw [show ((⟨i, hi'⟩ : Fin n).succ.succ : Fin (n + 2)).val = i + 2 by simp <;> omega] at e2
    rw [e0, e1, e2]
    exact h1

theorem OMA.a207596_good (n : ℕ) (x : Fin (n + 2) → Fin 5 → Fin 2) :
    avoids x = true ↔ OMA.a207596_C OMA.a207596_B OMA.a207596_T n x := by
  unfold avoids OMA.a207596_C
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨hh, hv⟩
    have hh' := (OMA.a207596_avH x).mp hh
    exact ⟨fun i => ⟨hh' _, hh' _⟩, (OMA.a207596_avV n x).mp hv⟩
  · rintro ⟨hb, hv⟩
    refine ⟨(OMA.a207596_avH x).mpr ?_, (OMA.a207596_avV n x).mpr hv⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 := (hb 0).1
      simpa using h0
    · exact (hb j).2

/-- Bit tables of the compatible pairs of rows, one number per first row. -/
def OMA.a207596_tBL : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfac8f0c0, 0xfac8f0c0, 0x0, 0x0, 0x0, 0x0, 0xfac8f0c0, 0xfac8f0c0, 0xfac8f0c0, 0xfac8f0c0, 0x0, 0x0, 0x0, 0xfac8f0c0, 0x0, 0x0, 0xfac8f0c0, 0xfac8f0c0, 0x0, 0xfac8f0c0, 0x0, 0xfac8f0c0, 0xfac8f0c0, 0xfac8f0c0, 0xfac8f0c0, 0xfac8f0c0]

/-- Tables of the classes of the pairs of rows, one number per first row, eight bits per second row. -/
def OMA.a207596_ctL : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x604050203000100050200000100000004030201000000000201000000000000, 0x604050203000100050200000100000004030201000000000201000000000000, 0x0, 0x0, 0x0, 0x0, 0x604050203000100050200000100000004030201000000000201000000000000, 0x604050203000100050200000100000004030201000000000201000000000000, 0x604050203000100050200000100000004030201000000000201000000000000, 0x604050203000100050200000100000004030201000000000201000000000000, 0x0, 0x0, 0x0, 0x604050203000100050200000100000004030201000000000201000000000000, 0x0, 0x0, 0x604050203000100050200000100000004030201000000000201000000000000, 0x604050203000100050200000100000004030201000000000201000000000000, 0x0, 0x604050203000100050200000100000004030201000000000201000000000000, 0x0, 0x604050203000100050200000100000004030201000000000201000000000000, 0x604050203000100050200000100000004030201000000000201000000000000, 0x604050203000100050200000100000004030201000000000201000000000000, 0x604050203000100050200000100000004030201000000000201000000000000, 0x604050203000100050200000100000004030201000000000201000000000000]

/-- The class of a pair of consecutive rows. -/
def OMA.a207596_clsT (v0 v1 v2 v3 v4 u0 u1 u2 u3 u4 : Fin 2) : ℕ :=
  (OMA.a207596_ctL.getD (((((v0.val) * 2 + v1.val) * 2 + v2.val) * 2 + v3.val) * 2 + v4.val) 0 >>> (8 * (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val))) % 256

def OMA.a207596_cls (s t : Fin 5 → Fin 2) : ℕ :=
  OMA.a207596_clsT (s 0) (s 1) (s 2) (s 3) (s 4) (t 0) (t 1) (t 2) (t 3) (t 4)

def OMA.a207596_M : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0], [0, 2, 0, 1, 0, 0, 0], [0, 2, 2, 1, 1, 0, 0], [0, 2, 2, 0, 0, 1, 0], [0, 4, 4, 2, 2, 2, 1]]

def OMA.a207596_sz : List ℕ := [0, 60, 60, 30, 30, 30, 15]

def OMA.a207596_e (α : Type) : (Fin 5 → α) ≃ α × α × α × α × α where
  toFun f := (f 0, f 1, f 2, f 3, f 4)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl

theorem OMA.a207596_eta (s : Fin 5 → Fin 2) : s = ![s 0, s 1, s 2, s 3, s 4] := by
  funext i
  fin_cases i <;> rfl

theorem OMA.a207596_sumT (F : (Fin 5 → Fin 2) → ℕ) :
    (∑ t : Fin 5 → Fin 2, F t) = ∑ u0 : Fin 2, ∑ u1 : Fin 2, ∑ u2 : Fin 2, ∑ u3 : Fin 2, ∑ u4 : Fin 2, F ![u0, u1, u2, u3, u4] := by
  rw [← Fintype.sum_equiv (OMA.a207596_e (Fin 2)).symm
    (fun p => F ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]) F (fun p => rfl)]
  simp only [Fintype.sum_prod_type]

set_option maxRecDepth 1000000 in
theorem OMA.a207596_hB : ∀ v0 v1 v2 v3 v4 u0 u1 u2 u3 u4 : Fin 2,
    OMA.a207596_B ![v0, v1, v2, v3, v4] ![u0, u1, u2, u3, u4] ↔ Nat.testBit (OMA.a207596_tBL.getD (((((v0.val) * 2 + v1.val) * 2 + v2.val) * 2 + v3.val) * 2 + v4.val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_cltT : ∀ v0 v1 v2 v3 v4 u0 u1 u2 u3 u4 : Fin 2, OMA.a207596_clsT v0 v1 v2 v3 v4 u0 u1 u2 u3 u4 < 7 := by
  decide +kernel

/-- For each class, its row of the class matrix as one number in base `2 ^ 32`. -/
def OMA.a207596_R : List ℕ := [0x0, 0x100000000, 0x10000000100000000, 0x1000000000000000200000000, 0x100000001000000020000000200000000, 0x10000000000000000000000020000000200000000, 0x1000000020000000200000002000000040000000400000000]

def OMA.a207596_SZ : ℕ := 0xf0000001e0000001e0000001e0000003c0000003c00000000

set_option maxRecDepth 1000000 in
theorem OMA.a207596_hR : ∀ c : Fin 7, OMA.a207596_R.getD c.val 0 =
    ∑ j ∈ Finset.range 7, (OMA.a207596_M.getD (c.val) []).getD (j) 0 * 4294967296 ^ j := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_hMlt : ∀ c j : Fin 7, (OMA.a207596_M.getD (c.val) []).getD (j.val) 0 < 4294967296 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_hSZ : OMA.a207596_SZ = ∑ j ∈ Finset.range 7, OMA.a207596_sz.getD j 0 * 4294967296 ^ j := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_hszlt : ∀ j : Fin 7, OMA.a207596_sz.getD j.val 0 < 4294967296 := by
  decide +kernel

theorem OMA.a207596_cardA : Fintype.card (Fin 5 → Fin 2) = 32 := by
  simp

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE00000 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE00001 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE00010 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE00011 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE00100 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE00101 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE00110 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE00111 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE01000 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE01001 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE01010 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE01011 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE01100 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE01101 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE01110 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE01111 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE10000 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE10001 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE10010 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE10011 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE10100 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE10101 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE10110 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE10111 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE11000 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE11001 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE11010 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE11011 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE11100 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE11101 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE11110 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (0 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem OMA.a207596_nbE11111 : ∀ u0 u1 u2 u3 u4 : Fin 2, Nat.testBit (OMA.a207596_tBL.getD ((((((1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) * 2 + (1 : Fin 2).val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true →
    (∑ w0 : Fin 2, ∑ w1 : Fin 2, ∑ w2 : Fin 2, ∑ w3 : Fin 2, ∑ w4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) 0) (((((w0.val) * 2 + w1.val) * 2 + w2.val) * 2 + w3.val) * 2 + w4.val) = true ∧ OMA.a207596_T ![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)] ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4] then 4294967296 ^ (OMA.a207596_clsT u0 u1 u2 u3 u4 w0 w1 w2 w3 w4) else 0)) =
      OMA.a207596_R.getD (OMA.a207596_clsT (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) u0 u1 u2 u3 u4) 0 := by
  decide +kernel

set_option maxHeartbeats 400000000 in
theorem OMA.a207596_nbE (s t : Fin 5 → Fin 2) (hb : OMA.a207596_B s t) :
    (∑ u : Fin 5 → Fin 2, if OMA.a207596_B t u ∧ OMA.a207596_T s t u then 4294967296 ^ (OMA.a207596_cls t u) else 0) =
      OMA.a207596_R.getD (OMA.a207596_cls s t) 0 := by
  rw [OMA.a207596_sumT]
  rw [OMA.a207596_eta s, OMA.a207596_eta t] at hb ⊢
  simp (maxSteps := 100000000) only [OMA.a207596_hB] at hb ⊢
  have h00000 := OMA.a207596_nbE00000 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h00001 := OMA.a207596_nbE00001 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h00010 := OMA.a207596_nbE00010 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h00011 := OMA.a207596_nbE00011 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h00100 := OMA.a207596_nbE00100 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h00101 := OMA.a207596_nbE00101 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h00110 := OMA.a207596_nbE00110 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h00111 := OMA.a207596_nbE00111 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h01000 := OMA.a207596_nbE01000 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h01001 := OMA.a207596_nbE01001 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h01010 := OMA.a207596_nbE01010 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h01011 := OMA.a207596_nbE01011 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h01100 := OMA.a207596_nbE01100 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h01101 := OMA.a207596_nbE01101 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h01110 := OMA.a207596_nbE01110 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h01111 := OMA.a207596_nbE01111 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h10000 := OMA.a207596_nbE10000 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h10001 := OMA.a207596_nbE10001 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h10010 := OMA.a207596_nbE10010 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h10011 := OMA.a207596_nbE10011 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h10100 := OMA.a207596_nbE10100 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h10101 := OMA.a207596_nbE10101 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h10110 := OMA.a207596_nbE10110 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h10111 := OMA.a207596_nbE10111 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h11000 := OMA.a207596_nbE11000 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h11001 := OMA.a207596_nbE11001 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h11010 := OMA.a207596_nbE11010 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h11011 := OMA.a207596_nbE11011 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h11100 := OMA.a207596_nbE11100 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h11101 := OMA.a207596_nbE11101 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h11110 := OMA.a207596_nbE11110 (t 0) (t 1) (t 2) (t 3) (t 4)
  have h11111 := OMA.a207596_nbE11111 (t 0) (t 1) (t 2) (t 3) (t 4)
  generalize t 0 = b0 at *
  generalize t 1 = b1 at *
  generalize t 2 = b2 at *
  generalize t 3 = b3 at *
  generalize t 4 = b4 at *
  generalize hs0 : s 0 = a0 at *
  generalize hs1 : s 1 = a1 at *
  generalize hs2 : s 2 = a2 at *
  generalize hs3 : s 3 = a3 at *
  generalize hs4 : s 4 = a4 at *
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> fin_cases a4
  · exact h00000 hb
  · exact h00001 hb
  · exact h00010 hb
  · exact h00011 hb
  · exact h00100 hb
  · exact h00101 hb
  · exact h00110 hb
  · exact h00111 hb
  · exact h01000 hb
  · exact h01001 hb
  · exact h01010 hb
  · exact h01011 hb
  · exact h01100 hb
  · exact h01101 hb
  · exact h01110 hb
  · exact h01111 hb
  · exact h10000 hb
  · exact h10001 hb
  · exact h10010 hb
  · exact h10011 hb
  · exact h10100 hb
  · exact h10101 hb
  · exact h10110 hb
  · exact h10111 hb
  · exact h11000 hb
  · exact h11001 hb
  · exact h11010 hb
  · exact h11011 hb
  · exact h11100 hb
  · exact h11101 hb
  · exact h11110 hb
  · exact h11111 hb

theorem OMA.a207596_nb (s t : Fin 5 → Fin 2) (hb : OMA.a207596_B s t) (j : ℕ) (hj : j < 7) :
    (Finset.univ.filter (fun u : Fin 5 → Fin 2 => OMA.a207596_cls t u = j ∧ (OMA.a207596_B t u ∧ OMA.a207596_T s t u))).card =
      (OMA.a207596_M.getD (OMA.a207596_cls s t) []).getD (j) 0 := by
  have hc : OMA.a207596_cls s t < 7 := OMA.a207596_cltT _ _ _ _ _ _ _ _ _ _
  refine OMA.a207596_dig 7
    (fun j => (Finset.univ.filter (fun u : Fin 5 → Fin 2 => OMA.a207596_cls t u = j ∧ (OMA.a207596_B t u ∧ OMA.a207596_T s t u))).card)
    (fun j => (OMA.a207596_M.getD (OMA.a207596_cls s t) []).getD (j) 0) ?_ ?_ ?_ j hj
  · intro j _
    exact lt_of_le_of_lt (Finset.card_le_univ _) (by rw [OMA.a207596_cardA]; norm_num)
  · intro j hj'
    exact OMA.a207596_hMlt ⟨_, hc⟩ ⟨j, hj'⟩
  · exact (OMA.a207596_regroup Finset.univ (fun u : Fin 5 → Fin 2 => OMA.a207596_cls t u) (fun u => OMA.a207596_B t u ∧ OMA.a207596_T s t u) 7
      (fun u _ => OMA.a207596_cltT _ _ _ _ _ _ _ _ _ _) (fun j => 4294967296 ^ j)).symm.trans
      ((OMA.a207596_nbE s t hb).trans (OMA.a207596_hR ⟨_, hc⟩))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 400000000 in
theorem OMA.a207596_szET :
    (∑ v0 : Fin 2, ∑ v1 : Fin 2, ∑ v2 : Fin 2, ∑ v3 : Fin 2, ∑ v4 : Fin 2, ∑ u0 : Fin 2, ∑ u1 : Fin 2, ∑ u2 : Fin 2, ∑ u3 : Fin 2, ∑ u4 : Fin 2,
      (if Nat.testBit (OMA.a207596_tBL.getD (((((v0.val) * 2 + v1.val) * 2 + v2.val) * 2 + v3.val) * 2 + v4.val) 0) (((((u0.val) * 2 + u1.val) * 2 + u2.val) * 2 + u3.val) * 2 + u4.val) = true then 4294967296 ^ (OMA.a207596_clsT v0 v1 v2 v3 v4 u0 u1 u2 u3 u4) else 0)) = OMA.a207596_SZ := by
  decide +kernel

set_option maxHeartbeats 400000000 in
theorem OMA.a207596_szE :
    (∑ s : Fin 5 → Fin 2, ∑ t : Fin 5 → Fin 2, if OMA.a207596_B s t then 4294967296 ^ (OMA.a207596_cls s t) else 0) = OMA.a207596_SZ := by
  rw [OMA.a207596_sumT]
  simp (maxSteps := 100000000) only [OMA.a207596_sumT]
  have h := OMA.a207596_szET
  simp (maxSteps := 100000000) only [← OMA.a207596_hB] at h
  exact h

theorem OMA.a207596_szc (j : ℕ) (hj : j < 7) :
    ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : (Fin 5 → Fin 2) × (Fin 5 → Fin 2) => OMA.a207596_cls p.1 p.2 = j ∧ OMA.a207596_B p.1 p.2)).card = OMA.a207596_sz.getD j 0 := by
  refine OMA.a207596_dig 7
    (fun j => ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : (Fin 5 → Fin 2) × (Fin 5 → Fin 2) => OMA.a207596_cls p.1 p.2 = j ∧ OMA.a207596_B p.1 p.2)).card)
    (fun j => OMA.a207596_sz.getD j 0) ?_ ?_ ?_ j hj
  · intro j _
    exact lt_of_le_of_lt (Finset.card_filter_le _ _)
      (by rw [Finset.card_product, Finset.card_univ, OMA.a207596_cardA]; norm_num)
  · intro j hj'
    exact OMA.a207596_hszlt ⟨j, hj'⟩
  · exact (OMA.a207596_regroup (Finset.univ ×ˢ Finset.univ) (fun p : (Fin 5 → Fin 2) × (Fin 5 → Fin 2) => OMA.a207596_cls p.1 p.2)
      (fun p => OMA.a207596_B p.1 p.2) 7 (fun p _ => OMA.a207596_cltT _ _ _ _ _ _ _ _ _ _) (fun j => 4294967296 ^ j)).symm.trans
      (((Finset.sum_product' Finset.univ Finset.univ
        (fun s t : Fin 5 → Fin 2 => if OMA.a207596_B s t then 4294967296 ^ (OMA.a207596_cls s t) else 0)).trans OMA.a207596_szE).trans
        OMA.a207596_hSZ)

def OMA.a207596_w : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, i => ∑ j ∈ Finset.range 7, (OMA.a207596_M.getD (i) []).getD (j) 0 * OMA.a207596_w n j

theorem OMA.a207596_lump (n : ℕ) : ∀ s t : Fin 5 → Fin 2, OMA.a207596_B s t →
    OMA.a207596_W2 OMA.a207596_B OMA.a207596_T n s t = OMA.a207596_w n (OMA.a207596_cls s t) := by
  induction n with
  | zero => intro s t _; rfl
  | succ n ih =>
    intro s t hb
    show (∑ u : Fin 5 → Fin 2, if OMA.a207596_B t u ∧ OMA.a207596_T s t u then OMA.a207596_W2 OMA.a207596_B OMA.a207596_T n t u else 0) =
      ∑ j ∈ Finset.range 7, (OMA.a207596_M.getD (OMA.a207596_cls s t) []).getD (j) 0 * OMA.a207596_w n j
    rw [Finset.sum_congr rfl (fun u _ => show (if OMA.a207596_B t u ∧ OMA.a207596_T s t u then OMA.a207596_W2 OMA.a207596_B OMA.a207596_T n t u else 0) =
        (if OMA.a207596_B t u ∧ OMA.a207596_T s t u then OMA.a207596_w n (OMA.a207596_cls t u) else 0) from by
      by_cases h : OMA.a207596_B t u ∧ OMA.a207596_T s t u
      · rw [if_pos h, if_pos h, ih t u h.1]
      · rw [if_neg h, if_neg h])]
    refine (OMA.a207596_regroup Finset.univ (fun u : Fin 5 → Fin 2 => OMA.a207596_cls t u) (fun u => OMA.a207596_B t u ∧ OMA.a207596_T s t u) 7
      (fun u _ => OMA.a207596_cltT _ _ _ _ _ _ _ _ _ _) (fun j => OMA.a207596_w n j)).trans ?_
    apply Finset.sum_congr rfl
    intro j hj
    rw [OMA.a207596_nb s t hb j (Finset.mem_range.mp hj)]

theorem OMA.a207596_tot (n : ℕ) :
    Nat.card {x : Fin (n + 2) → Fin 5 → Fin 2 // avoids x = true} =
      ∑ j ∈ Finset.range 7, OMA.a207596_sz.getD j 0 * OMA.a207596_w n j := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (OMA.a207596_good n)), OMA.a207596_bridge2 OMA.a207596_B OMA.a207596_T n]
  rw [Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ =>
    show (if OMA.a207596_B s t then OMA.a207596_W2 OMA.a207596_B OMA.a207596_T n s t else 0) = (if OMA.a207596_B s t then OMA.a207596_w n (OMA.a207596_cls s t) else 0) from by
      by_cases h : OMA.a207596_B s t
      · rw [if_pos h, if_pos h, OMA.a207596_lump n s t h]
      · rw [if_neg h, if_neg h]))]
  refine ((Finset.sum_product' Finset.univ Finset.univ
    (fun s t : Fin 5 → Fin 2 => if OMA.a207596_B s t then OMA.a207596_w n (OMA.a207596_cls s t) else 0)).symm.trans ?_)
  refine (OMA.a207596_regroup (Finset.univ ×ˢ Finset.univ) (fun p : (Fin 5 → Fin 2) × (Fin 5 → Fin 2) => OMA.a207596_cls p.1 p.2)
    (fun p => OMA.a207596_B p.1 p.2) 7 (fun p _ => OMA.a207596_cltT _ _ _ _ _ _ _ _ _ _) (fun j => OMA.a207596_w n j)).trans ?_
  apply Finset.sum_congr rfl
  intro j hj
  rw [OMA.a207596_szc j (Finset.mem_range.mp hj)]

set_option maxRecDepth 100000 in
theorem OMA.a207596_wstep (n i : ℕ) : OMA.a207596_w (n + 1) i =
    (OMA.a207596_M.getD (i) []).getD (0) 0 * OMA.a207596_w n 0 + (OMA.a207596_M.getD (i) []).getD (1) 0 * OMA.a207596_w n 1 + (OMA.a207596_M.getD (i) []).getD (2) 0 * OMA.a207596_w n 2 + (OMA.a207596_M.getD (i) []).getD (3) 0 * OMA.a207596_w n 3 + (OMA.a207596_M.getD (i) []).getD (4) 0 * OMA.a207596_w n 4 + (OMA.a207596_M.getD (i) []).getD (5) 0 * OMA.a207596_w n 5 + (OMA.a207596_M.getD (i) []).getD (6) 0 * OMA.a207596_w n 6 := by
  rw [OMA.a207596_w]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

set_option maxRecDepth 100000 in
theorem OMA.a207596_totx (n : ℕ) :
    Nat.card {x : Fin (n + 2) → Fin 5 → Fin 2 // avoids x = true} =
      0 * OMA.a207596_w n 0 + 60 * OMA.a207596_w n 1 + 60 * OMA.a207596_w n 2 + 30 * OMA.a207596_w n 3 + 30 * OMA.a207596_w n 4 + 30 * OMA.a207596_w n 5 + 15 * OMA.a207596_w n 6 := by
  rw [OMA.a207596_tot]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rfl

set_option maxRecDepth 100000 in
theorem OMA.a207596_ws0 (n : ℕ) : OMA.a207596_w (n + 1) 0 = 0 := by
  rw [OMA.a207596_wstep]
  simp only [OMA.a207596_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207596_ws1 (n : ℕ) : OMA.a207596_w (n + 1) 1 = OMA.a207596_w n 1 := by
  rw [OMA.a207596_wstep]
  simp only [OMA.a207596_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207596_ws2 (n : ℕ) : OMA.a207596_w (n + 1) 2 = OMA.a207596_w n 1 + OMA.a207596_w n 2 := by
  rw [OMA.a207596_wstep]
  simp only [OMA.a207596_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207596_ws3 (n : ℕ) : OMA.a207596_w (n + 1) 3 = 2 * OMA.a207596_w n 1 + OMA.a207596_w n 3 := by
  rw [OMA.a207596_wstep]
  simp only [OMA.a207596_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207596_ws4 (n : ℕ) : OMA.a207596_w (n + 1) 4 = 2 * OMA.a207596_w n 1 + 2 * OMA.a207596_w n 2 + OMA.a207596_w n 3 + OMA.a207596_w n 4 := by
  rw [OMA.a207596_wstep]
  simp only [OMA.a207596_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207596_ws5 (n : ℕ) : OMA.a207596_w (n + 1) 5 = 2 * OMA.a207596_w n 1 + 2 * OMA.a207596_w n 2 + OMA.a207596_w n 5 := by
  rw [OMA.a207596_wstep]
  simp only [OMA.a207596_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207596_ws6 (n : ℕ) : OMA.a207596_w (n + 1) 6 = 4 * OMA.a207596_w n 1 + 4 * OMA.a207596_w n 2 + 2 * OMA.a207596_w n 3 + 2 * OMA.a207596_w n 4 + 2 * OMA.a207596_w n 5 + OMA.a207596_w n 6 := by
  rw [OMA.a207596_wstep]
  simp only [OMA.a207596_M, List.getD_cons_succ, List.getD_cons_zero]
  ring

/-- Arrays counted by the classes of the first row; the argument is the number of steps. -/
def OMA.a207596_A (m : ℕ) : ℕ := 60 * OMA.a207596_w m 1 + 60 * OMA.a207596_w m 2 + 30 * OMA.a207596_w m 3 + 30 * OMA.a207596_w m 4 + 30 * OMA.a207596_w m 5 + 15 * OMA.a207596_w m 6

/-- The count of the statement, as a natural number. -/
def OMA.a207596_an (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Fin 5 → Fin 2)).filter (fun x => avoids x)).card

theorem OMA.a207596_arow (n : ℕ) : OMA.a207596_an (n + 2) = Nat.card {x : Fin (n + 2) → Fin 5 → Fin 2 // avoids x = true} := by
  unfold OMA.a207596_an
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem OMA.a207596_aA (n : ℕ) : OMA.a207596_an (n + 2) = OMA.a207596_A (n) := by
  show OMA.a207596_an (n + 2) = _
  rw [OMA.a207596_arow, OMA.a207596_totx]
  unfold OMA.a207596_A
  skip
  ring

theorem OMA.a207596_S0 (m : ℕ) : OMA.a207596_A m = 60 * OMA.a207596_w m 1 + 60 * OMA.a207596_w m 2 + 30 * OMA.a207596_w m 3 + 30 * OMA.a207596_w m 4 + 30 * OMA.a207596_w m 5 + 15 * OMA.a207596_w m 6 := rfl

set_option maxRecDepth 100000 in
theorem OMA.a207596_S1 (m : ℕ) : OMA.a207596_A (m + 1) = 360 * OMA.a207596_w m 1 + 240 * OMA.a207596_w m 2 + 90 * OMA.a207596_w m 3 + 60 * OMA.a207596_w m 4 + 60 * OMA.a207596_w m 5 + 15 * OMA.a207596_w m 6 := by
  rw [OMA.a207596_S0 (m + 1), OMA.a207596_ws1 m, OMA.a207596_ws2 m, OMA.a207596_ws3 m, OMA.a207596_ws4 m, OMA.a207596_ws5 m, OMA.a207596_ws6 m]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207596_S2 (m : ℕ) : OMA.a207596_A (m + 2) = 1080 * OMA.a207596_w m 1 + 540 * OMA.a207596_w m 2 + 180 * OMA.a207596_w m 3 + 90 * OMA.a207596_w m 4 + 90 * OMA.a207596_w m 5 + 15 * OMA.a207596_w m 6 := by
  rw [show m + 2 = (m + 1) + 1 by ring, OMA.a207596_S1 (m + 1), OMA.a207596_ws1 m, OMA.a207596_ws2 m, OMA.a207596_ws3 m, OMA.a207596_ws4 m, OMA.a207596_ws5 m, OMA.a207596_ws6 m]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207596_S3 (m : ℕ) : OMA.a207596_A (m + 3) = 2400 * OMA.a207596_w m 1 + 960 * OMA.a207596_w m 2 + 300 * OMA.a207596_w m 3 + 120 * OMA.a207596_w m 4 + 120 * OMA.a207596_w m 5 + 15 * OMA.a207596_w m 6 := by
  rw [show m + 3 = (m + 1) + 2 by ring, OMA.a207596_S2 (m + 1), OMA.a207596_ws1 m, OMA.a207596_ws2 m, OMA.a207596_ws3 m, OMA.a207596_ws4 m, OMA.a207596_ws5 m, OMA.a207596_ws6 m]
  ring

set_option maxRecDepth 100000 in
theorem OMA.a207596_S4 (m : ℕ) : OMA.a207596_A (m + 4) = 4500 * OMA.a207596_w m 1 + 1500 * OMA.a207596_w m 2 + 450 * OMA.a207596_w m 3 + 150 * OMA.a207596_w m 4 + 150 * OMA.a207596_w m 5 + 15 * OMA.a207596_w m 6 := by
  rw [show m + 4 = (m + 1) + 3 by ring, OMA.a207596_S3 (m + 1), OMA.a207596_ws1 m, OMA.a207596_ws2 m, OMA.a207596_ws3 m, OMA.a207596_ws4 m, OMA.a207596_ws5 m, OMA.a207596_ws6 m]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem OMA.a207596_R0 (m : ℕ) : ((OMA.a207596_A (m + 4) : ℕ) : ℤ) =
    4 * ((OMA.a207596_A (m + 3) : ℕ) : ℤ) - 6 * ((OMA.a207596_A (m + 2) : ℕ) : ℤ) + 4 * ((OMA.a207596_A (m + 1) : ℕ) : ℤ) - ((OMA.a207596_A (m) : ℕ) : ℤ) + (0) := by
  rw [OMA.a207596_S4 m, OMA.a207596_S3 m, OMA.a207596_S2 m, OMA.a207596_S1 m, OMA.a207596_S0 m]
  push_cast
  ring

theorem OMA.a207596_recA (m : ℕ) : ((OMA.a207596_A (m + 4) : ℕ) : ℤ) =
    4 * ((OMA.a207596_A (m + 3) : ℕ) : ℤ) - 6 * ((OMA.a207596_A (m + 2) : ℕ) : ℤ) + 4 * ((OMA.a207596_A (m + 1) : ℕ) : ℤ) - ((OMA.a207596_A (m) : ℕ) : ℤ) := by
  have h := OMA.a207596_R0 (m)
  linear_combination h

theorem OMA.a207596_reca (m : ℕ) : ((OMA.a207596_an (m + 6) : ℕ) : ℤ) =
    4 * ((OMA.a207596_an (m + 5) : ℕ) : ℤ) - 6 * ((OMA.a207596_an (m + 4) : ℕ) : ℤ) + 4 * ((OMA.a207596_an (m + 3) : ℕ) : ℤ) - ((OMA.a207596_an (m + 2) : ℕ) : ℤ) := by
  have e0 : OMA.a207596_an (m + 6) = OMA.a207596_A (m + 4) := by
    have h := OMA.a207596_aA (m + 4)
    rw [show m + 4 + 2 = m + 6 by ring] at h
    exact h
  have e1 : OMA.a207596_an (m + 5) = OMA.a207596_A (m + 3) := by
    have h := OMA.a207596_aA (m + 3)
    rw [show m + 3 + 2 = m + 5 by ring] at h
    exact h
  have e2 : OMA.a207596_an (m + 4) = OMA.a207596_A (m + 2) := by
    have h := OMA.a207596_aA (m + 2)
    rw [show m + 2 + 2 = m + 4 by ring] at h
    exact h
  have e3 : OMA.a207596_an (m + 3) = OMA.a207596_A (m + 1) := by
    have h := OMA.a207596_aA (m + 1)
    rw [show m + 1 + 2 = m + 3 by ring] at h
    exact h
  have e4 : OMA.a207596_an (m + 2) = OMA.a207596_A (m) := by
    have h := OMA.a207596_aA (m)
    exact h
  have h := OMA.a207596_recA (m)
  rw [e0, e1, e2, e3, e4]
  exact h

theorem OMA.a207596_good1 (x : Fin 1 → Fin 5 → Fin 2) : avoids x = true ↔ OMA.a207596_Row (x 0) := by
  unfold avoids
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨hh, -⟩
    exact (OMA.a207596_avH x).mp hh 0
  · intro h
    refine ⟨(OMA.a207596_avH x).mpr (fun i => by rw [Fin.fin_one_eq_zero i]; exact h), ?_⟩
    intro i hi
    omega

set_option maxRecDepth 1000000 in
theorem OMA.a207596_lineT : (∑ u0 : Fin 2, ∑ u1 : Fin 2, ∑ u2 : Fin 2, ∑ u3 : Fin 2, ∑ u4 : Fin 2, (if OMA.a207596_Row ![u0, u1, u2, u3, u4] then 1 else 0)) = 15 := by
  decide +kernel

theorem OMA.a207596_v1 : OMA.a207596_an 1 = 15 := by
  unfold OMA.a207596_an
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeEquivRight OMA.a207596_good1),
    OMA.a207596_card1 (fun s : Fin 5 → Fin 2 => OMA.a207596_Row s), Finset.card_filter, OMA.a207596_sumT]
  exact OMA.a207596_lineT

theorem OMA.a207596_v2 : OMA.a207596_an 2 = 225 := by
  have h := OMA.a207596_aA 0
  rw [show 0 + 2 = 2 from rfl] at h
  rw [h]
  rfl

set_option maxRecDepth 100000 in
theorem OMA.a207596_v3 : OMA.a207596_an 3 = 825 := by
  have h := OMA.a207596_aA 1
  rw [show 1 + 2 = 3 from rfl, show 1 = 0 + 1 from rfl, OMA.a207596_S1 0] at h
  rw [h]
  simp only [OMA.a207596_w]

set_option maxRecDepth 100000 in
theorem OMA.a207596_v4 : OMA.a207596_an 4 = 1995 := by
  have h := OMA.a207596_aA 2
  rw [show 2 + 2 = 4 from rfl, show 2 = 0 + 2 from rfl, OMA.a207596_S2 0] at h
  rw [h]
  simp only [OMA.a207596_w]

set_option maxRecDepth 100000 in
theorem OMA.a207596_v5 : OMA.a207596_an 5 = 3915 := by
  have h := OMA.a207596_aA 3
  rw [show 3 + 2 = 5 from rfl, show 3 = 0 + 3 from rfl, OMA.a207596_S3 0] at h
  rw [h]
  simp only [OMA.a207596_w]

theorem OMA.a207596_recq (m : ℕ) : ((OMA.a207596_an (m + 6) : ℕ) : ℚ) =
    4 * ((OMA.a207596_an (m + 5) : ℕ) : ℚ) - 6 * ((OMA.a207596_an (m + 4) : ℕ) : ℚ) + 4 * ((OMA.a207596_an (m + 3) : ℕ) : ℚ) - ((OMA.a207596_an (m + 2) : ℕ) : ℚ) := by
  have h := OMA.a207596_reca (m)
  exact_mod_cast h

theorem OMA.a207596_ha (n : ℕ) : (a n : ℚ) = ((OMA.a207596_an n : ℕ) : ℚ) := by
  unfold a OMA.a207596_an
  exact Int.cast_natCast _

set_option maxHeartbeats 40000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a207596.main := by
  refine ⟨?_, ?_⟩
  · have e1 : (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * (((1 - X) ^ 4) : ℚ⟦X⟧) : ℚ⟦X⟧) =
        C (1 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 0) - C (4 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 1) + C (6 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 2) - C (4 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 3) + C (1 : ℚ) * (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * X ^ 4) := by
      simp only [map_ofNat, map_one]
      ring
    have e2 : ((15 * X * (1 + 11 * X + X ^ 2 - X ^ 3)) : ℚ⟦X⟧) =
        C (15 : ℚ) * ((1 : ℚ⟦X⟧) * X ^ 1) + C (165 : ℚ) * ((1 : ℚ⟦X⟧) * X ^ 2) + C (15 : ℚ) * ((1 : ℚ⟦X⟧) * X ^ 3) - C (15 : ℚ) * ((1 : ℚ⟦X⟧) * X ^ 4) := by
      simp only [map_ofNat, map_one]
      ring
    rw [e1, e2]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
    match n with
    | 0 => simp [OMA.a207596_ha, OMA.a207596_v1, OMA.a207596_v2, OMA.a207596_v3, OMA.a207596_v4, OMA.a207596_v5]
    | 1 => simp [OMA.a207596_ha, OMA.a207596_v1, OMA.a207596_v2, OMA.a207596_v3, OMA.a207596_v4, OMA.a207596_v5] <;> norm_num
    | 2 => simp [OMA.a207596_ha, OMA.a207596_v1, OMA.a207596_v2, OMA.a207596_v3, OMA.a207596_v4, OMA.a207596_v5] <;> norm_num
    | 3 => simp [OMA.a207596_ha, OMA.a207596_v1, OMA.a207596_v2, OMA.a207596_v3, OMA.a207596_v4, OMA.a207596_v5] <;> norm_num
    | 4 => simp [OMA.a207596_ha, OMA.a207596_v1, OMA.a207596_v2, OMA.a207596_v3, OMA.a207596_v4, OMA.a207596_v5] <;> norm_num
    | 5 => simp [OMA.a207596_ha, OMA.a207596_v1, OMA.a207596_v2, OMA.a207596_v3, OMA.a207596_v4, OMA.a207596_v5] <;> norm_num
    | (m + 6) =>
      have s1 : m + 6 - 1 = m + 5 := by omega
      have s2 : m + 6 - 2 = m + 4 := by omega
      have s3 : m + 6 - 3 = m + 3 := by omega
      have s4 : m + 6 - 4 = m + 2 := by omega
      have c0 : (0 : ℕ) ≤ m + 6 := by omega
      have c1 : (1 : ℕ) ≤ m + 6 := by omega
      have c2 : (2 : ℕ) ≤ m + 6 := by omega
      have c3 : (3 : ℕ) ≤ m + 6 := by omega
      have c4 : (4 : ℕ) ≤ m + 6 := by omega
      have z0 : ¬ (m + 6 < 1) := by omega
      have z1 : ¬ (m + 5 < 1) := by omega
      have z2 : ¬ (m + 4 < 1) := by omega
      have z3 : ¬ (m + 3 < 1) := by omega
      have z4 : ¬ (m + 2 < 1) := by omega
      have y1 : ¬ (m + 6 - 1 = 0) := by omega
      have y2 : ¬ (m + 6 - 2 = 0) := by omega
      have y3 : ¬ (m + 6 - 3 = 0) := by omega
      have y4 : ¬ (m + 6 - 4 = 0) := by omega
      have hr := OMA.a207596_recq m
      simp only [s1, s2, s3, s4, c0, c1, c2, c3, c4, z0, z1, z2, z3, z4, y1, y2, y3, y4, if_true, if_false, Nat.sub_zero, OMA.a207596_ha]
      first | linarith | (simp; linarith)
  · intro n hn
    rcases Nat.lt_or_ge n 6 with hlt | hge
    · interval_cases n
      · norm_num [OMA.a207596_ha, OMA.a207596_v1, OMA.a207596_v2, OMA.a207596_v3, OMA.a207596_v4, OMA.a207596_v5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
      have hr := OMA.a207596_recq m
      simp only [OMA.a207596_ha]
      linarith
