import OMAStatements.S_mo_463479

-- Problem: Non-adjacent permutations of an N by N table
-- Upstream: statements/mo-463479.lean (declaration OMA.S_mo_463479.main)
-- Credit: @eoin-or
-- Method: Bonferroni inequalities with factorial moment convergence via
-- vertex-disjoint edge counting and BFS-ordered injective encoding of
-- overlapping consistent edge configurations.

namespace OMA.Mo463479

open Finset Filter Topology OMA.S_mo_463479

/-! ### Section 1: Bonferroni Inequalities -/

lemma alt_choose_sum_succ (n m : ℕ) :
    ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * ((Nat.choose (n + 1) k : ℕ) : ℝ) =
      (-1 : ℝ) ^ m * ((Nat.choose n m : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

lemma alt_choose_sum_zero (m : ℕ) :
    ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * ((Nat.choose 0 k : ℕ) : ℝ) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.choose_zero_succ]
    simp

lemma bonferroni_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Ω : Finset α) (E : Finset β) (P : α → β → Prop) [∀ a b, Decidable (P a b)] (m : ℕ) :
    ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k *
      (∑ S ∈ E.powersetCard k, ((Ω.filter (fun a => ∀ b ∈ S, P a b)).card : ℝ)) =
    ∑ a ∈ Ω, ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k *
      (((E.filter (fun b => P a b)).card.choose k : ℕ) : ℝ) := by
  have hinner : ∀ k : ℕ,
      ∑ S ∈ E.powersetCard k, ((Ω.filter (fun a => ∀ b ∈ S, P a b)).card : ℝ) =
      ∑ a ∈ Ω, (((E.filter (fun b => P a b)).card.choose k : ℕ) : ℝ) := by
    intro k
    have hnat :
        ∑ S ∈ E.powersetCard k, (Ω.filter (fun a => ∀ b ∈ S, P a b)).card =
        ∑ a ∈ Ω, (E.filter (fun b => P a b)).card.choose k := by
      calc ∑ S ∈ E.powersetCard k, (Ω.filter (fun a => ∀ b ∈ S, P a b)).card
          = ∑ S ∈ E.powersetCard k, ∑ a ∈ Ω, if ∀ b ∈ S, P a b then 1 else 0 := by
              congr 1; ext S; rw [card_filter]
        _ = ∑ a ∈ Ω, ∑ S ∈ E.powersetCard k, if ∀ b ∈ S, P a b then 1 else 0 := sum_comm
        _ = ∑ a ∈ Ω, ((E.powersetCard k).filter (fun S => ∀ b ∈ S, P a b)).card := by
              congr 1; ext a; rw [card_filter]
        _ = ∑ a ∈ Ω, ((E.filter (fun b => P a b)).powersetCard k).card := by
              congr 1; ext a; congr 1; ext S
              simp only [mem_filter, mem_powersetCard, subset_iff]
              exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun x hx => ⟨h1 hx, h3 x hx⟩, h2⟩,
                fun ⟨h1, h2⟩ => ⟨⟨fun x hx => (h1 hx).1, h2⟩, fun x hx => (h1 hx).2⟩⟩
        _ = ∑ a ∈ Ω, (E.filter (fun b => P a b)).card.choose k := by
              congr 1; ext a; exact card_powersetCard k _
    exact_mod_cast hnat
  calc ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k *
          (∑ S ∈ E.powersetCard k, ((Ω.filter (fun a => ∀ b ∈ S, P a b)).card : ℝ))
      = ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k *
          (∑ a ∈ Ω, (((E.filter (fun b => P a b)).card.choose k : ℕ) : ℝ)) := by
          congr 1; ext k; rw [hinner k]
    _ = ∑ k ∈ range (m + 1), ∑ a ∈ Ω,
          (-1 : ℝ) ^ k * (((E.filter (fun b => P a b)).card.choose k : ℕ) : ℝ) := by
          congr 1; ext k; rw [mul_sum]
    _ = ∑ a ∈ Ω, ∑ k ∈ range (m + 1),
          (-1 : ℝ) ^ k * (((E.filter (fun b => P a b)).card.choose k : ℕ) : ℝ) := sum_comm

lemma bonferroni_upper {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Ω : Finset α) (E : Finset β) (P : α → β → Prop) [∀ a b, Decidable (P a b)] (r : ℕ) :
    ((Ω.filter (fun a => ∀ b ∈ E, ¬ P a b)).card : ℝ) ≤
      ∑ k ∈ range (2 * r + 1), (-1 : ℝ) ^ k *
        (∑ S ∈ E.powersetCard k, ((Ω.filter (fun a => ∀ b ∈ S, P a b)).card : ℝ)) := by
  rw [bonferroni_swap, card_filter, Nat.cast_sum]
  apply sum_le_sum
  intro a _
  by_cases h0 : (E.filter (fun b => P a b)).card = 0
  · have hgood : ∀ b ∈ E, ¬ P a b := by
      intro b hb hp
      have hne : (E.filter (fun b => P a b)).Nonempty := ⟨b, mem_filter.mpr ⟨hb, hp⟩⟩
      exact (card_pos.mpr hne).ne' h0
    rw [if_pos hgood, h0, alt_choose_sum_zero]
    simp
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hbad : ¬ ∀ b ∈ E, ¬ P a b := by
      intro hall
      have hemp : E.filter (fun b => P a b) = ∅ := by
        rw [filter_eq_empty_iff]; exact hall
      rw [hemp, card_empty] at h0; exact h0 rfl
    rw [if_neg hbad, hn, alt_choose_sum_succ]
    simp only [Nat.cast_zero, Even.neg_one_pow (even_two_mul r), one_mul]
    exact Nat.cast_nonneg _

lemma bonferroni_lower {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Ω : Finset α) (E : Finset β) (P : α → β → Prop) [∀ a b, Decidable (P a b)] (r : ℕ) :
    ∑ k ∈ range (2 * r + 2), (-1 : ℝ) ^ k *
        (∑ S ∈ E.powersetCard k, ((Ω.filter (fun a => ∀ b ∈ S, P a b)).card : ℝ)) ≤
      ((Ω.filter (fun a => ∀ b ∈ E, ¬ P a b)).card : ℝ) := by
  rw [bonferroni_swap, card_filter, Nat.cast_sum]
  apply sum_le_sum
  intro a _
  by_cases h0 : (E.filter (fun b => P a b)).card = 0
  · have hgood : ∀ b ∈ E, ¬ P a b := by
      intro b hb hp
      have hne : (E.filter (fun b => P a b)).Nonempty := ⟨b, mem_filter.mpr ⟨hb, hp⟩⟩
      exact (card_pos.mpr hne).ne' h0
    rw [if_pos hgood, h0, alt_choose_sum_zero]
    simp
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hbad : ¬ ∀ b ∈ E, ¬ P a b := by
      intro hall
      have hemp : E.filter (fun b => P a b) = ∅ := by
        rw [filter_eq_empty_iff]; exact hall
      rw [hemp, card_empty] at h0; exact h0 rfl
    rw [if_neg hbad, hn, alt_choose_sum_succ]
    simp only [Nat.cast_zero, Odd.neg_one_pow (odd_two_mul_add_one r), neg_one_mul,
      Left.neg_nonpos_iff]
    exact Nat.cast_nonneg _

/-! ### Section 2: Permutations Fixing a Subset -/

noncomputable def permFixEquiv {V : Type*} [DecidableEq V] (D : Finset V) :
    {σ : Equiv.Perm V // ∀ u ∈ D, σ u = u} ≃ Equiv.Perm {u : V // u ∉ D} where
  toFun := fun ⟨σ, hσ⟩ =>
    { toFun := fun ⟨u, hu⟩ => ⟨σ u, fun hmem => hu (by
        have h1 : σ (σ u) = σ u := hσ (σ u) hmem
        have h2 : σ u = u := σ.injective h1
        rwa [← h2])⟩
      invFun := fun ⟨u, hu⟩ => ⟨σ⁻¹ u, fun hmem => hu (by
        have h1 : σ (σ⁻¹ u) = σ⁻¹ u := hσ (σ⁻¹ u) hmem
        have h2 : σ (σ⁻¹ u) = u := σ.apply_symm_apply u
        rw [h2] at h1
        rwa [h1])⟩
      left_inv := fun ⟨u, _⟩ => by ext; simp
      right_inv := fun ⟨u, _⟩ => by ext; simp }
  invFun := fun τ =>
    ⟨{ toFun := fun u => if h : u ∈ D then u else (τ ⟨u, h⟩).1
       invFun := fun u => if h : u ∈ D then u else (τ.symm ⟨u, h⟩).1
       left_inv := fun u => by
         by_cases h : u ∈ D
         · simp [h]
         · simp only [dif_neg h]
           have h2 : (τ ⟨u, h⟩).1 ∉ D := (τ ⟨u, h⟩).2
           simp [dif_neg h2]
       right_inv := fun u => by
         by_cases h : u ∈ D
         · simp [h]
         · simp only [dif_neg h]
           have h2 : (τ.symm ⟨u, h⟩).1 ∉ D := (τ.symm ⟨u, h⟩).2
           simp [dif_neg h2] },
     fun u hu => by simp [hu]⟩
  left_inv := fun ⟨σ, hσ⟩ => by
    ext u
    by_cases h : u ∈ D
    · simp [h, hσ u h]
    · simp [h]
  right_inv := fun τ => by
    ext ⟨u, hu⟩
    simp [hu]

lemma card_perm_agree {V : Type*} [Fintype V] [DecidableEq V]
    (D : Finset V) (π₀ : Equiv.Perm V) :
    (Finset.univ.filter (fun π : Equiv.Perm V => ∀ u ∈ D, π u = π₀ u)).card =
      (Fintype.card V - D.card).factorial := by
  classical
  have h1 : (Finset.univ.filter (fun π : Equiv.Perm V => ∀ u ∈ D, π u = π₀ u)).card =
      Fintype.card {σ : Equiv.Perm V // ∀ u ∈ D, σ u = u} := by
    rw [← Fintype.card_subtype]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨π, hπ⟩ => ⟨π₀⁻¹ * π, fun u hu => by
          change π₀⁻¹ (π u) = u
          rw [hπ u hu]
          exact π₀.symm_apply_apply u⟩
        invFun := fun ⟨σ, hσ⟩ => ⟨π₀ * σ, fun u hu => by
          change π₀ (σ u) = π₀ u
          rw [hσ u hu]⟩
        left_inv := fun ⟨π, _⟩ => by ext u; simp
        right_inv := fun ⟨σ, _⟩ => by ext u; simp }
  rw [h1, Fintype.card_congr (permFixEquiv D), Fintype.card_perm]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-! ### Section 3: Grid Events and Consistency -/

abbrev Cell (N : ℕ) := Fin N × Fin N
abbrev Event (N : ℕ) := Bool × Cell N × Cell N

def isValid (N : ℕ) (d : Bool) (x : Cell N) : Prop :=
  if d then x.1.val + 1 < N else x.2.val + 1 < N

instance (N : ℕ) (d : Bool) (x : Cell N) : Decidable (isValid N d x) := by
  unfold isValid; infer_instance

def step (N : ℕ) (d : Bool) (x : Cell N) : Cell N :=
  if d then
    if h : x.1.val + 1 < N then (⟨x.1.val + 1, h⟩, x.2) else x
  else
    if h : x.2.val + 1 < N then (x.1, ⟨x.2.val + 1, h⟩) else x

lemma step_valid_false {N : ℕ} {x : Cell N} (h : x.2.val + 1 < N) :
    step N false x = (x.1, ⟨x.2.val + 1, h⟩) := by
  simp [step, h]

lemma step_valid_true {N : ℕ} {x : Cell N} (h : x.1.val + 1 < N) :
    step N true x = (⟨x.1.val + 1, h⟩, x.2) := by
  simp [step, h]

lemma step_coord_sum {N : ℕ} {d : Bool} {x : Cell N} (h : isValid N d x) :
    (step N d x).1.val + (step N d x).2.val = x.1.val + x.2.val + 1 := by
  cases d
  · simp only [isValid, Bool.false_eq_true, ↓reduceIte] at h
    rw [step_valid_false h]; simp; omega
  · simp only [isValid, ↓reduceIte] at h
    rw [step_valid_true h]; simp; omega

lemma step_ne_self {N : ℕ} {d : Bool} {x : Cell N} (h : isValid N d x) :
    step N d x ≠ x := by
  intro heq
  have hsum := step_coord_sum h
  rw [heq] at hsum
  omega

lemma step_inj {N : ℕ} {d : Bool} {x₁ x₂ : Cell N}
    (h₁ : isValid N d x₁) (h₂ : isValid N d x₂) (heq : step N d x₁ = step N d x₂) :
    x₁ = x₂ := by
  cases d
  · simp only [isValid, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
    rw [step_valid_false h₁, step_valid_false h₂] at heq
    have hf := congr_arg Prod.fst heq
    have hs := congr_arg (fun p => p.2.val) heq
    simp only at hf hs
    exact Prod.ext hf (Fin.ext (by omega))
  · simp only [isValid, ↓reduceIte] at h₁ h₂
    rw [step_valid_true h₁, step_valid_true h₂] at heq
    have hf := congr_arg (fun p => p.1.val) heq
    have hs := congr_arg Prod.snd heq
    simp only at hf hs
    exact Prod.ext (Fin.ext (by omega)) hs

lemma step_dir_eq {N : ℕ} {d₁ d₂ : Bool} {x : Cell N}
    (h₁ : isValid N d₁ x) (h₂ : isValid N d₂ x) (heq : step N d₁ x = step N d₂ x) :
    d₁ = d₂ := by
  cases d₁ <;> cases d₂
  · rfl
  · simp only [isValid, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
    rw [step_valid_false h₁, step_valid_true h₂] at heq
    have hf := congr_arg (fun p => p.1.val) heq
    simp only at hf; omega
  · simp only [isValid, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
    rw [step_valid_true h₁, step_valid_false h₂] at heq
    have hf := congr_arg (fun p => p.1.val) heq
    simp only at hf; omega
  · rfl

def cellEdge (N : ℕ) (d : Bool) (x : Cell N) : Finset (Cell N) := {x, step N d x}

lemma card_cellEdge {N : ℕ} {d : Bool} {x : Cell N} (h : isValid N d x) :
    (cellEdge N d x).card = 2 := by
  rw [cellEdge, card_pair (step_ne_self h).symm]

lemma cellEdge_eq_iff {N : ℕ} {d₁ d₂ : Bool} {x₁ x₂ : Cell N}
    (h₁ : isValid N d₁ x₁) (h₂ : isValid N d₂ x₂)
    (heq : cellEdge N d₁ x₁ = cellEdge N d₂ x₂) :
    d₁ = d₂ ∧ x₁ = x₂ := by
  have hx₁ : x₁ ∈ cellEdge N d₂ x₂ := by rw [← heq]; simp [cellEdge]
  have hx₂ : x₂ ∈ cellEdge N d₁ x₁ := by rw [heq]; simp [cellEdge]
  simp only [cellEdge, mem_insert, mem_singleton] at hx₁ hx₂
  have hxeq : x₁ = x₂ := by
    rcases hx₁ with rfl | h1
    · rfl
    · rcases hx₂ with rfl | h2
      · rfl
      · have s1 := step_coord_sum h₁
        have s2 := step_coord_sum h₂
        have e1 : x₁.1.val + x₁.2.val = (step N d₂ x₂).1.val + (step N d₂ x₂).2.val :=
          congr_arg (fun p : Cell N => p.1.val + p.2.val) h1
        have e2 : x₂.1.val + x₂.2.val = (step N d₁ x₁).1.val + (step N d₁ x₁).2.val :=
          congr_arg (fun p : Cell N => p.1.val + p.2.val) h2
        omega
  subst hxeq
  have hs₁ : step N d₁ x₁ ∈ cellEdge N d₂ x₁ := by rw [← heq]; simp [cellEdge]
  simp only [cellEdge, mem_insert, mem_singleton] at hs₁
  rcases hs₁ with hbad | hok
  · exact absurd hbad (step_ne_self h₁)
  · exact ⟨step_dir_eq h₁ h₂ hok, rfl⟩

def validEvents (N : ℕ) : Finset (Event N) :=
  Finset.univ.filter (fun e => isValid N e.1 e.2.1 ∧ isValid N e.1 e.2.2)

def Satisfies (N : ℕ) (π : Equiv.Perm (Cell N)) (e : Event N) : Prop :=
  π e.2.1 = e.2.2 ∧ π (step N e.1 e.2.1) = step N e.1 e.2.2

instance (N : ℕ) (π : Equiv.Perm (Cell N)) (e : Event N) : Decidable (Satisfies N π e) := by
  unfold Satisfies; infer_instance

def domEdge (N : ℕ) (e : Event N) : Finset (Cell N) := cellEdge N e.1 e.2.1
def codEdge (N : ℕ) (e : Event N) : Finset (Cell N) := cellEdge N e.1 e.2.2
def domVerts (N : ℕ) (S : Finset (Event N)) : Finset (Cell N) := S.biUnion (domEdge N)
def codVerts (N : ℕ) (S : Finset (Event N)) : Finset (Cell N) := S.biUnion (codEdge N)

lemma nonAdj_iff_forall_not_satisfies (N : ℕ) (π : Equiv.Perm (Cell N)) :
    NonAdj π ↔ ∀ e ∈ validEvents N, ¬ Satisfies N π e := by
  constructor
  · intro hna e he hsat
    simp only [validEvents, mem_filter, mem_univ, true_and] at he
    apply hna
    refine ⟨e.2.1, step N e.1 e.2.1, ?_⟩
    cases hd : e.1
    · left
      unfold Satisfies at hsat
      rw [hd] at he hsat
      simp only [isValid, Bool.false_eq_true, ↓reduceIte] at he
      rcases he with ⟨h1, h2⟩
      rw [step_valid_false h1] at hsat ⊢
      rw [step_valid_false h2] at hsat
      refine ⟨⟨rfl, rfl⟩, ?_⟩
      rw [hsat.1, hsat.2]
      exact ⟨rfl, rfl⟩
    · right
      unfold Satisfies at hsat
      rw [hd] at he hsat
      simp only [isValid, ↓reduceIte] at he
      rcases he with ⟨h1, h2⟩
      rw [step_valid_true h1] at hsat ⊢
      rw [step_valid_true h2] at hsat
      refine ⟨⟨rfl, rfl⟩, ?_⟩
      rw [hsat.1, hsat.2]
      exact ⟨rfl, rfl⟩
  · intro hno ⟨x, x', hhv⟩
    rcases hhv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hv1 : isValid N false x := by
        simp only [isValid, Bool.false_eq_true, ↓reduceIte]
        have := x'.2.isLt; rw [h1.2] at this; exact this
      have hv2 : isValid N false (π x) := by
        simp only [isValid, Bool.false_eq_true, ↓reduceIte]
        have := (π x').2.isLt; rw [h2.2] at this; exact this
      have hx' : step N false x = x' := by
        rw [step_valid_false hv1]
        exact Prod.ext h1.1.symm (Fin.ext h1.2.symm)
      have hπx' : step N false (π x) = π x' := by
        rw [step_valid_false hv2]
        exact Prod.ext h2.1.symm (Fin.ext h2.2.symm)
      exact hno (false, x, π x) (by simp [validEvents, hv1, hv2]) ⟨rfl, by rw [hx', hπx']⟩
    · have hv1 : isValid N true x := by
        simp only [isValid, ↓reduceIte]
        have := x'.1.isLt; rw [h1.1] at this; exact this
      have hv2 : isValid N true (π x) := by
        simp only [isValid, ↓reduceIte]
        have := (π x').1.isLt; rw [h2.1] at this; exact this
      have hx' : step N true x = x' := by
        rw [step_valid_true hv1]
        exact Prod.ext (Fin.ext h1.1.symm) h1.2.symm
      have hπx' : step N true (π x) = π x' := by
        rw [step_valid_true hv2]
        exact Prod.ext (Fin.ext h2.1.symm) h2.2.symm
      exact hno (true, x, π x) (by simp [validEvents, hv1, hv2]) ⟨rfl, by rw [hx', hπx']⟩

lemma consistent_satisfies_iff {N : ℕ} {S : Finset (Event N)} {π₀ π : Equiv.Perm (Cell N)}
    (h₀ : ∀ e ∈ S, Satisfies N π₀ e) :
    (∀ e ∈ S, Satisfies N π e) ↔ (∀ u ∈ domVerts N S, π u = π₀ u) := by
  constructor
  · intro h u hu
    simp only [domVerts, mem_biUnion, domEdge, cellEdge, mem_insert, mem_singleton] at hu
    rcases hu with ⟨e, he, rfl | rfl⟩
    · rw [(h e he).1, (h₀ e he).1]
    · rw [(h e he).2, (h₀ e he).2]
  · intro h e he
    have h1 : π e.2.1 = π₀ e.2.1 :=
      h _ (mem_biUnion.mpr ⟨e, he, by simp [domEdge, cellEdge]⟩)
    have h2 : π (step N e.1 e.2.1) = π₀ (step N e.1 e.2.1) :=
      h _ (mem_biUnion.mpr ⟨e, he, by simp [domEdge, cellEdge]⟩)
    exact ⟨h1.trans (h₀ e he).1, h2.trans (h₀ e he).2⟩

lemma card_perms_satisfying_of_consistent {N : ℕ} {S : Finset (Event N)}
    (hcons : ∃ π₀ : Equiv.Perm (Cell N), ∀ e ∈ S, Satisfies N π₀ e) :
    (Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ S, Satisfies N π e)).card =
      (N * N - (domVerts N S).card).factorial := by
  rcases hcons with ⟨π₀, h₀⟩
  have heq : Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ S, Satisfies N π e) =
      Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ u ∈ domVerts N S, π u = π₀ u) := by
    ext π
    simp only [mem_filter, mem_univ, true_and]
    exact consistent_satisfies_iff h₀
  rw [heq, card_perm_agree]
  simp [Fintype.card_prod]

lemma codVerts_eq_image_of_consistent {N : ℕ} {S : Finset (Event N)} {π₀ : Equiv.Perm (Cell N)}
    (h₀ : ∀ e ∈ S, Satisfies N π₀ e) :
    codVerts N S = (domVerts N S).image π₀ := by
  ext v
  simp only [codVerts, domVerts, mem_image, mem_biUnion, codEdge, domEdge, cellEdge,
    mem_insert, mem_singleton]
  constructor
  · rintro ⟨e, he, rfl | rfl⟩
    · exact ⟨e.2.1, ⟨e, he, Or.inl rfl⟩, (h₀ e he).1⟩
    · exact ⟨step N e.1 e.2.1, ⟨e, he, Or.inr rfl⟩, (h₀ e he).2⟩
  · rintro ⟨u, ⟨e, he, rfl | rfl⟩, rfl⟩
    · exact ⟨e, he, Or.inl (h₀ e he).1⟩
    · exact ⟨e, he, Or.inr (h₀ e he).2⟩

lemma card_domVerts_le {N : ℕ} (S : Finset (Event N)) :
    (domVerts N S).card ≤ 2 * S.card := by
  calc (domVerts N S).card
      ≤ ∑ e ∈ S, (domEdge N e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ S, 2 := sum_le_sum fun e _ => by
        rw [domEdge, cellEdge]; exact card_le_two
    _ = 2 * S.card := by simp [mul_comm]

lemma card_biUnion_eq_two_mul_imp_pairwiseDisjoint {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {f : α → Finset β}
    (h2 : ∀ e ∈ S, (f e).card = 2) (hcard : (S.biUnion f).card = 2 * S.card) :
    (S : Set α).PairwiseDisjoint f := by
  intro e₁ he₁ e₂ he₂ hne
  change Disjoint (f e₁) (f e₂)
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hinter
  have hpos : 0 < (f e₁ ∩ f e₂).card := card_pos.mpr (nonempty_iff_ne_empty.mpr hinter)
  let S' := (S.erase e₁).erase e₂
  have he₂' : e₂ ∈ S.erase e₁ := mem_erase.mpr ⟨hne.symm, he₂⟩
  have hS : S = insert e₁ (insert e₂ S') := by
    rw [insert_erase he₂', insert_erase he₁]
  have hS'card : S.card = S'.card + 2 := by
    have h1 : (S.erase e₁).card = S.card - 1 := card_erase_of_mem he₁
    have h2' : S'.card = (S.erase e₁).card - 1 := card_erase_of_mem he₂'
    have hge : 2 ≤ S.card := by
      have : ({e₁, e₂} : Finset α) ⊆ S := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      exact (card_pair hne).symm.le.trans (card_le_card this)
    omega
  have hlt : (S.biUnion f).card < 2 * S.card := by
    calc (S.biUnion f).card
        = ((f e₁ ∪ f e₂) ∪ S'.biUnion f).card := by
            conv_lhs => rw [hS]
            rw [biUnion_insert, biUnion_insert, union_assoc]
      _ ≤ (f e₁ ∪ f e₂).card + (S'.biUnion f).card := card_union_le _ _
      _ < 4 + 2 * S'.card := by
            have hu : (f e₁ ∪ f e₂).card < 4 := by
              have := card_union_add_card_inter (f e₁) (f e₂)
              rw [h2 e₁ he₁, h2 e₂ he₂] at this
              omega
            have hrest : (S'.biUnion f).card ≤ 2 * S'.card := by
              calc (S'.biUnion f).card ≤ ∑ e ∈ S', (f e).card := card_biUnion_le
                _ = ∑ _e ∈ S', 2 := sum_congr rfl fun e he =>
                      h2 e (mem_of_mem_erase (mem_of_mem_erase he))
                _ = 2 * S'.card := by simp [mul_comm]
            omega
      _ = 2 * S.card := by omega
  omega

/-! ### Section 4: Disjoint k-Sets (Main Term → 2^k / k!) -/

def isDisjointSet (N k : ℕ) (S : Finset (Event N)) : Prop :=
  (domVerts N S).card = 2 * k ∧ (codVerts N S).card = 2 * k

instance (N k : ℕ) (S : Finset (Event N)) : Decidable (isDisjointSet N k S) := by
  unfold isDisjointSet; infer_instance

lemma disjointSet_consistent {N k : ℕ} {S : Finset (Event N)}
    (hS : S ∈ (validEvents N).powersetCard k) (hd : isDisjointSet N k S) :
    ∃ π : Equiv.Perm (Cell N), ∀ e ∈ S, Satisfies N π e := by
  classical
  rw [mem_powersetCard] at hS
  rcases hS with ⟨hsub, hcard⟩
  have hdom2 : ∀ e ∈ S, (domEdge N e).card = 2 := fun e he => by
    have hv := (mem_filter.mp (hsub he)).2.1
    exact card_cellEdge hv
  have hcod2 : ∀ e ∈ S, (codEdge N e).card = 2 := fun e he => by
    have hv := (mem_filter.mp (hsub he)).2.2
    exact card_cellEdge hv
  have hpwd : (S : Set (Event N)).PairwiseDisjoint (domEdge N) :=
    card_biUnion_eq_two_mul_imp_pairwiseDisjoint hdom2 (by rw [hcard]; exact hd.1)
  have hpwc : (S : Set (Event N)).PairwiseDisjoint (codEdge N) :=
    card_biUnion_eq_two_mul_imp_pairwiseDisjoint hcod2 (by rw [hcard]; exact hd.2)
  -- Define φ on domVerts N S → codVerts N S
  have hdom_uniq : ∀ u ∈ domVerts N S, ∃! e, e ∈ S ∧ u ∈ domEdge N e := by
    intro u hu
    rcases mem_biUnion.mp hu with ⟨e, he, hue⟩
    refine ⟨e, ⟨he, hue⟩, ?_⟩
    rintro e' ⟨he', hue'⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hpwd he' he hne) hue' hue
  have hcod_uniq : ∀ v ∈ codVerts N S, ∃! e, e ∈ S ∧ v ∈ codEdge N e := by
    intro v hv
    rcases mem_biUnion.mp hv with ⟨e, he, hve⟩
    refine ⟨e, ⟨he, hve⟩, ?_⟩
    rintro e' ⟨he', hve'⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hpwc he' he hne) hve' hve
  let mapD : {u : Cell N // u ∈ domVerts N S} → {v : Cell N // v ∈ codVerts N S} := fun ⟨u, hu⟩ =>
    let e := (hdom_uniq u hu).choose
    have he : e ∈ S ∧ u ∈ domEdge N e := (hdom_uniq u hu).choose_spec.1
    if u = e.2.1 then
      ⟨e.2.2, mem_biUnion.mpr ⟨e, he.1, by simp [codEdge, cellEdge]⟩⟩
    else
      ⟨step N e.1 e.2.2, mem_biUnion.mpr ⟨e, he.1, by simp [codEdge, cellEdge]⟩⟩
  let mapC : {v : Cell N // v ∈ codVerts N S} → {u : Cell N // u ∈ domVerts N S} := fun ⟨v, hv⟩ =>
    let e := (hcod_uniq v hv).choose
    have he : e ∈ S ∧ v ∈ codEdge N e := (hcod_uniq v hv).choose_spec.1
    if v = e.2.2 then
      ⟨e.2.1, mem_biUnion.mpr ⟨e, he.1, by simp [domEdge, cellEdge]⟩⟩
    else
      ⟨step N e.1 e.2.1, mem_biUnion.mpr ⟨e, he.1, by simp [domEdge, cellEdge]⟩⟩
  have hmapD_e1 : ∀ e (he : e ∈ S),
      (mapD ⟨e.2.1, mem_biUnion.mpr ⟨e, he, by simp [domEdge, cellEdge]⟩⟩).1 = e.2.2 := by
    intro e he
    have hu : e.2.1 ∈ domVerts N S := mem_biUnion.mpr ⟨e, he, by simp [domEdge, cellEdge]⟩
    have hch : (hdom_uniq e.2.1 hu).choose = e :=
      (hdom_uniq e.2.1 hu).choose_spec.2 e ⟨he, by simp [domEdge, cellEdge]⟩ |>.symm
    simp only [mapD, hch, ↓reduceIte]
  have hmapD_e2 : ∀ e (he : e ∈ S),
      (mapD ⟨step N e.1 e.2.1, mem_biUnion.mpr ⟨e, he, by simp [domEdge, cellEdge]⟩⟩).1 =
        step N e.1 e.2.2 := by
    intro e he
    have hu : step N e.1 e.2.1 ∈ domVerts N S :=
      mem_biUnion.mpr ⟨e, he, by simp [domEdge, cellEdge]⟩
    have hch : (hdom_uniq (step N e.1 e.2.1) hu).choose = e :=
      (hdom_uniq (step N e.1 e.2.1) hu).choose_spec.2 e ⟨he, by simp [domEdge, cellEdge]⟩ |>.symm
    have hne : step N e.1 e.2.1 ≠ e.2.1 := step_ne_self (mem_filter.mp (hsub he)).2.1
    simp only [mapD, hch, if_neg hne]
  have hmapC_e1 : ∀ e (he : e ∈ S),
      (mapC ⟨e.2.2, mem_biUnion.mpr ⟨e, he, by simp [codEdge, cellEdge]⟩⟩).1 = e.2.1 := by
    intro e he
    have hv : e.2.2 ∈ codVerts N S := mem_biUnion.mpr ⟨e, he, by simp [codEdge, cellEdge]⟩
    have hch : (hcod_uniq e.2.2 hv).choose = e :=
      (hcod_uniq e.2.2 hv).choose_spec.2 e ⟨he, by simp [codEdge, cellEdge]⟩ |>.symm
    simp only [mapC, hch, ↓reduceIte]
  have hmapC_e2 : ∀ e (he : e ∈ S),
      (mapC ⟨step N e.1 e.2.2, mem_biUnion.mpr ⟨e, he, by simp [codEdge, cellEdge]⟩⟩).1 =
        step N e.1 e.2.1 := by
    intro e he
    have hv : step N e.1 e.2.2 ∈ codVerts N S :=
      mem_biUnion.mpr ⟨e, he, by simp [codEdge, cellEdge]⟩
    have hch : (hcod_uniq (step N e.1 e.2.2) hv).choose = e :=
      (hcod_uniq (step N e.1 e.2.2) hv).choose_spec.2 e ⟨he, by simp [codEdge, cellEdge]⟩ |>.symm
    have hne : step N e.1 e.2.2 ≠ e.2.2 := step_ne_self (mem_filter.mp (hsub he)).2.2
    simp only [mapC, hch, if_neg hne]
  let eDC : {u : Cell N // u ∈ domVerts N S} ≃ {v : Cell N // v ∈ codVerts N S} :=
    { toFun := mapD
      invFun := mapC
      left_inv := fun ⟨u, hu⟩ => by
        rcases mem_biUnion.mp hu with ⟨e, he, hue⟩
        simp only [domEdge, cellEdge, mem_insert, mem_singleton] at hue
        rcases hue with rfl | rfl
        · apply Subtype.ext
          have h1 := hmapD_e1 e he
          have h2 := hmapC_e1 e he
          have hsub1 : mapD ⟨e.2.1, hu⟩ = ⟨e.2.2, mem_biUnion.mpr ⟨e, he, by simp [codEdge, cellEdge]⟩⟩ :=
            Subtype.ext h1
          rw [hsub1]; exact h2
        · apply Subtype.ext
          have h1 := hmapD_e2 e he
          have h2 := hmapC_e2 e he
          have hsub1 : mapD ⟨step N e.1 e.2.1, hu⟩ =
              ⟨step N e.1 e.2.2, mem_biUnion.mpr ⟨e, he, by simp [codEdge, cellEdge]⟩⟩ :=
            Subtype.ext h1
          rw [hsub1]; exact h2
      right_inv := fun ⟨v, hv⟩ => by
        rcases mem_biUnion.mp hv with ⟨e, he, hve⟩
        simp only [codEdge, cellEdge, mem_insert, mem_singleton] at hve
        rcases hve with rfl | rfl
        · apply Subtype.ext
          have h1 := hmapC_e1 e he
          have h2 := hmapD_e1 e he
          have hsub1 : mapC ⟨e.2.2, hv⟩ = ⟨e.2.1, mem_biUnion.mpr ⟨e, he, by simp [domEdge, cellEdge]⟩⟩ :=
            Subtype.ext h1
          rw [hsub1]; exact h2
        · apply Subtype.ext
          have h1 := hmapC_e2 e he
          have h2 := hmapD_e2 e he
          have hsub1 : mapC ⟨step N e.1 e.2.2, hv⟩ =
              ⟨step N e.1 e.2.1, mem_biUnion.mpr ⟨e, he, by simp [domEdge, cellEdge]⟩⟩ :=
            Subtype.ext h1
          rw [hsub1]; exact h2 }
  have hcomp_card : Fintype.card {u : Cell N // u ∉ domVerts N S} =
      Fintype.card {v : Cell N // v ∉ codVerts N S} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
      hd.1, hd.2]
  let eCompl : {u : Cell N // u ∉ domVerts N S} ≃ {v : Cell N // v ∉ codVerts N S} :=
    Fintype.equivOfCardEq hcomp_card
  let π : Equiv.Perm (Cell N) :=
    { toFun := fun u => if h : u ∈ domVerts N S then (eDC ⟨u, h⟩).1 else (eCompl ⟨u, h⟩).1
      invFun := fun v => if h : v ∈ codVerts N S then (eDC.symm ⟨v, h⟩).1 else (eCompl.symm ⟨v, h⟩).1
      left_inv := fun u => by
        by_cases h : u ∈ domVerts N S
        · simp only [dif_pos h]
          have h2 : (eDC ⟨u, h⟩).1 ∈ codVerts N S := (eDC ⟨u, h⟩).2
          simp [h2]
        · simp only [dif_neg h]
          have h2 : (eCompl ⟨u, h⟩).1 ∉ codVerts N S := (eCompl ⟨u, h⟩).2
          simp [dif_neg h2]
      right_inv := fun v => by
        by_cases h : v ∈ codVerts N S
        · simp only [dif_pos h]
          have h2 : (eDC.symm ⟨v, h⟩).1 ∈ domVerts N S := (eDC.symm ⟨v, h⟩).2
          simp [h2]
        · simp only [dif_neg h]
          have h2 : (eCompl.symm ⟨v, h⟩).1 ∉ domVerts N S := (eCompl.symm ⟨v, h⟩).2
          simp [dif_neg h2] }
  refine ⟨π, fun e he => ?_⟩
  have h1 : e.2.1 ∈ domVerts N S := mem_biUnion.mpr ⟨e, he, by simp [domEdge, cellEdge]⟩
  have h2 : step N e.1 e.2.1 ∈ domVerts N S := mem_biUnion.mpr ⟨e, he, by simp [domEdge, cellEdge]⟩
  refine ⟨?_, ?_⟩
  · change (if h : e.2.1 ∈ domVerts N S then (eDC ⟨e.2.1, h⟩).1 else _) = e.2.2
    rw [dif_pos h1]
    exact hmapD_e1 e he
  · change (if h : step N e.1 e.2.1 ∈ domVerts N S then (eDC ⟨step N e.1 e.2.1, h⟩).1 else _) =
      step N e.1 e.2.2
    rw [dif_pos h2]
    exact hmapD_e2 e he

def disjointSets (N k : ℕ) : Finset (Finset (Event N)) :=
  ((validEvents N).powersetCard k).filter (isDisjointSet N k)

def orderedDisjoint (N k : ℕ) : Finset (Fin k → Event N) :=
  Finset.univ.filter (fun L =>
    (∀ i, L i ∈ validEvents N) ∧
    (∀ i j, i ≠ j → Disjoint (domEdge N (L i)) (domEdge N (L j))) ∧
    (∀ i j, i ≠ j → Disjoint (codEdge N (L i)) (codEdge N (L j))))

lemma card_orderedDisjoint_eq_factorial_mul (N k : ℕ) :
    (orderedDisjoint N k).card = k.factorial * (disjointSets N k).card := by
  classical
  have hmaps : ∀ L ∈ orderedDisjoint N k, Finset.univ.image L ∈ disjointSets N k := by
    intro L hL
    simp only [orderedDisjoint, mem_filter, mem_univ, true_and] at hL
    rcases hL with ⟨hval, hdom, hcod⟩
    have hinj : Function.Injective L := by
      intro i j hij
      by_contra hne
      have hdisj := hdom i j hne
      have hne_edge : (domEdge N (L i)).Nonempty := ⟨(L i).2.1, by simp [domEdge, cellEdge]⟩
      rcases hne_edge with ⟨u, hu⟩
      exact Finset.disjoint_left.mp hdisj hu (by rwa [← hij])
    simp only [disjointSets, mem_filter, mem_powersetCard]
    refine ⟨⟨?_, by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]⟩, ?_, ?_⟩
    · intro e he
      rcases mem_image.mp he with ⟨i, _, rfl⟩
      exact hval i
    · have hbu : domVerts N (Finset.univ.image L) = Finset.univ.biUnion (fun i => domEdge N (L i)) := by
        ext u; simp [domVerts]
      rw [hbu, card_biUnion (fun i _ j _ hij => hdom i j hij)]
      calc ∑ i : Fin k, (domEdge N (L i)).card
          = ∑ _i : Fin k, 2 := sum_congr rfl fun i _ =>
              card_cellEdge (mem_filter.mp (hval i)).2.1
        _ = 2 * k := by simp [mul_comm]
    · have hbu : codVerts N (Finset.univ.image L) = Finset.univ.biUnion (fun i => codEdge N (L i)) := by
        ext u; simp [codVerts]
      rw [hbu, card_biUnion (fun i _ j _ hij => hcod i j hij)]
      calc ∑ i : Fin k, (codEdge N (L i)).card
          = ∑ _i : Fin k, 2 := sum_congr rfl fun i _ =>
              card_cellEdge (mem_filter.mp (hval i)).2.2
        _ = 2 * k := by simp [mul_comm]
  rw [card_eq_sum_card_fiberwise (f := fun L : Fin k → Event N => Finset.univ.image L)
    (t := disjointSets N k) hmaps]
  calc ∑ S ∈ disjointSets N k,
          ((orderedDisjoint N k).filter (fun L => Finset.univ.image L = S)).card
      = ∑ _S ∈ disjointSets N k, k.factorial := by
          apply sum_congr rfl
          intro S hS
          simp only [disjointSets, mem_filter, mem_powersetCard] at hS
          rcases hS with ⟨⟨hsub, hcard⟩, hd1, hd2⟩
          have hpwd : (S : Set (Event N)).PairwiseDisjoint (domEdge N) :=
            card_biUnion_eq_two_mul_imp_pairwiseDisjoint
              (fun e he => card_cellEdge (mem_filter.mp (hsub he)).2.1) (by rw [hcard]; exact hd1)
          have hpwc : (S : Set (Event N)).PairwiseDisjoint (codEdge N) :=
            card_biUnion_eq_two_mul_imp_pairwiseDisjoint
              (fun e he => card_cellEdge (mem_filter.mp (hsub he)).2.2) (by rw [hcard]; exact hd2)
          let base : Fin k ≃ S := (S.equivFinOfCardEq hcard).symm
          have hbij : ((orderedDisjoint N k).filter (fun L => Finset.univ.image L = S)).card =
              Fintype.card (Equiv.Perm (Fin k)) := by
            rw [← Fintype.card_coe]
            apply Fintype.card_congr
            refine
              { toFun := fun ⟨L, hL⟩ =>
                  have hL' := mem_filter.mp hL
                  have hval := (mem_filter.mp hL'.1).2
                  have hinj : Function.Injective L := by
                    intro i j hij
                    by_contra hne
                    exact Finset.disjoint_left.mp (hval.2.1 i j hne)
                      (show (L i).2.1 ∈ domEdge N (L i) by simp [domEdge, cellEdge])
                      (by rw [← hij]; simp [domEdge, cellEdge])
                  have hmem : ∀ i, L i ∈ S := fun i => by
                    rw [← hL'.2]; exact mem_image_of_mem L (mem_univ i)
                  let fS : Fin k → Fin k := fun i => base.symm ⟨L i, hmem i⟩
                  Equiv.ofBijective fS (Finite.injective_iff_bijective.mp fun i j hij => by
                    have h1 := base.symm.injective hij
                    exact hinj (congr_arg Subtype.val h1))
                invFun := fun σ =>
                  ⟨fun i => (base (σ i)).1, by
                    rw [mem_filter]
                    refine ⟨?_, ?_⟩
                    · simp only [orderedDisjoint, mem_filter, mem_univ, true_and]
                      refine ⟨fun i => hsub (base (σ i)).2, ?_, ?_⟩
                      · intro i j hij
                        apply hpwd (base (σ i)).2 (base (σ j)).2
                        intro heq
                        exact hij (σ.injective (base.injective (Subtype.ext heq)))
                      · intro i j hij
                        apply hpwc (base (σ i)).2 (base (σ j)).2
                        intro heq
                        exact hij (σ.injective (base.injective (Subtype.ext heq)))
                    · ext e
                      simp only [mem_image, mem_univ, true_and]
                      constructor
                      · rintro ⟨i, rfl⟩; exact (base (σ i)).2
                      · intro he
                        refine ⟨σ.symm (base.symm ⟨e, he⟩), ?_⟩
                        simp⟩
                left_inv := fun ⟨L, hL⟩ => by
                  apply Subtype.ext
                  funext i
                  simp
                right_inv := fun σ => by
                  ext i; simp }
          rw [hbij, Fintype.card_perm, Fintype.card_fin]
    _ = k.factorial * (disjointSets N k).card := by simp [mul_comm]

def validDomTuples (N : ℕ) {k : ℕ} (dirs : Fin k → Bool) : Finset (Fin k → Cell N) :=
  Finset.univ.filter (fun xs =>
    (∀ i, isValid N (dirs i) (xs i)) ∧
    (∀ i j, i ≠ j → Disjoint (cellEdge N (dirs i) (xs i)) (cellEdge N (dirs j) (xs j))))

lemma card_orderedDisjoint_eq_sum_sq (N k : ℕ) :
    (orderedDisjoint N k).card =
      ∑ dirs : Fin k → Bool, (validDomTuples N dirs).card ^ 2 := by
  classical
  rw [← Fintype.card_coe]
  have heq : Fintype.card {L // L ∈ orderedDisjoint N k} =
      Fintype.card (Σ dirs : Fin k → Bool,
        {xs // xs ∈ validDomTuples N dirs} × {ys // ys ∈ validDomTuples N dirs}) := by
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨L, hL⟩ =>
          have h := (mem_filter.mp hL).2
          ⟨fun i => (L i).1,
            ⟨fun i => (L i).2.1, mem_filter.mpr ⟨mem_univ _,
              fun i => (mem_filter.mp (h.1 i)).2.1, h.2.1⟩⟩,
            ⟨fun i => (L i).2.2, mem_filter.mpr ⟨mem_univ _,
              fun i => (mem_filter.mp (h.1 i)).2.2, h.2.2⟩⟩⟩
        invFun := fun ⟨dirs, ⟨xs, hxs⟩, ⟨ys, hys⟩⟩ =>
          have hx := (mem_filter.mp hxs).2
          have hy := (mem_filter.mp hys).2
          ⟨fun i => (dirs i, xs i, ys i), mem_filter.mpr ⟨mem_univ _,
            fun i => mem_filter.mpr ⟨mem_univ _, hx.1 i, hy.1 i⟩, hx.2, hy.2⟩⟩
        left_inv := fun ⟨L, _⟩ => by ext i <;> rfl
        right_inv := fun ⟨dirs, ⟨xs, _⟩, ⟨ys, _⟩⟩ => by rfl }
  rw [heq, Fintype.card_sigma]
  apply sum_congr rfl
  intro dirs _
  rw [Fintype.card_prod, Fintype.card_coe, sq]

lemma card_valid_cells (N : ℕ) (d : Bool) :
    (Finset.univ.filter (fun x : Cell N => isValid N d x)).card = N * (N - 1) := by
  cases d
  · have h : (Finset.univ.filter (fun x : Cell N => isValid N false x)) =
        (Finset.univ : Finset (Fin N)) ×ˢ
          (Finset.univ.filter (fun b : Fin N => b.val + 1 < N)) := by
      ext ⟨a, b⟩; simp [isValid]
    rw [h, card_product, card_univ, Fintype.card_fin]
    congr 1
    cases N with
    | zero => simp
    | succ M =>
      have hf : (Finset.univ.filter (fun b : Fin (M + 1) => b.val + 1 < M + 1)) =
          Finset.univ.erase (Fin.last M) := by
        ext b
        have hb : b.val < M + 1 := b.isLt
        simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, Fin.ext_iff, Fin.val_last,
          and_true]
        constructor <;> intro h <;> omega
      rw [hf, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  · have h : (Finset.univ.filter (fun x : Cell N => isValid N true x)) =
        (Finset.univ.filter (fun a : Fin N => a.val + 1 < N)) ×ˢ
          (Finset.univ : Finset (Fin N)) := by
      ext ⟨a, b⟩; simp [isValid]
    rw [h, card_product, card_univ, Fintype.card_fin, mul_comm]
    congr 1
    cases N with
    | zero => simp
    | succ M =>
      have hf : (Finset.univ.filter (fun a : Fin (M + 1) => a.val + 1 < M + 1)) =
          Finset.univ.erase (Fin.last M) := by
        ext a
        have ha : a.val < M + 1 := a.isLt
        simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, Fin.ext_iff, Fin.val_last,
          and_true]
        constructor <;> intro h <;> omega
      rw [hf, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

lemma card_validDomTuples_bounds (N : ℕ) : ∀ (k : ℕ) (dirs : Fin k → Bool),
    (N * (N - 1) - 4 * k) ^ k ≤ (validDomTuples N dirs).card ∧
      (validDomTuples N dirs).card ≤ (N * (N - 1)) ^ k := by
  intro k
  induction k with
  | zero =>
    intro dirs
    have h1 : validDomTuples N dirs = Finset.univ := by
      ext xs; simp [validDomTuples]
    rw [h1, card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    simp
  | succ k ih =>
    intro dirs
    let dirs0 : Fin k → Bool := fun i => dirs i.castSucc
    let dlast : Bool := dirs (Fin.last k)
    let proj : (Fin (k + 1) → Cell N) → (Fin k → Cell N) := fun xs i => xs i.castSucc
    have hmaps : ∀ xs ∈ validDomTuples N dirs, proj xs ∈ validDomTuples N dirs0 := by
      intro xs hxs
      simp only [validDomTuples, mem_filter, mem_univ, true_and] at hxs ⊢
      exact ⟨fun i => hxs.1 i.castSucc, fun i j hij => hxs.2 _ _ (Fin.castSucc_injective k |>.ne hij)⟩
    rw [card_eq_sum_card_fiberwise (f := proj) (t := validDomTuples N dirs0) hmaps]
    have hfiber : ∀ xs0 ∈ validDomTuples N dirs0,
        let U : Finset (Cell N) := Finset.univ.biUnion (fun i : Fin k => cellEdge N (dirs0 i) (xs0 i))
        ((validDomTuples N dirs).filter (fun xs => proj xs = xs0)).card =
          ((Finset.univ.filter (fun x : Cell N => isValid N dlast x)).filter
            (fun x => Disjoint (cellEdge N dlast x) U)).card := by
      intro xs0 hxs0 U
      have hx0 := (mem_filter.mp hxs0).2
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨xs, hxs⟩ =>
            have h1 := mem_filter.mp hxs
            have h2 := (mem_filter.mp h1.1).2
            ⟨xs (Fin.last k), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h2.1 (Fin.last k)⟩, by
              rw [Finset.disjoint_biUnion_right]
              intro i _
              have hne : Fin.last k ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
              have hdj := h2.2 (Fin.last k) i.castSucc hne
              have hpeq : xs i.castSucc = xs0 i := congr_fun h1.2 i
              simpa only [dlast, dirs0, hpeq] using hdj⟩⟩
          invFun := fun ⟨x, hx⟩ =>
            have hx1 := mem_filter.mp hx
            have hxvalid := (mem_filter.mp hx1.1).2
            have hxdj := hx1.2
            ⟨Fin.snoc xs0 x, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
              fun i => Fin.lastCases (by simpa [dlast] using hxvalid)
                (fun j => by simpa [dirs0] using hx0.1 j) i,
              fun i j => by
                refine Fin.lastCases ?_ ?_ i
                · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
                  simp only [Fin.snoc_last, Fin.snoc_castSucc]
                  rw [Finset.disjoint_biUnion_right] at hxdj
                  exact hxdj j' (mem_univ j')
                · intro i'
                  refine Fin.lastCases (fun _ => ?_) (fun j' hij' => ?_) j
                  · simp only [Fin.snoc_last, Fin.snoc_castSucc]
                    rw [Finset.disjoint_biUnion_right] at hxdj
                    exact (hxdj i' (mem_univ i')).symm
                  · simp only [Fin.snoc_castSucc]
                    exact hx0.2 i' j' (fun h => hij' (congr_arg Fin.castSucc h))⟩,
              by funext i; simp [proj]⟩⟩
          left_inv := fun ⟨xs, hxs⟩ => by
            have hpeq := (mem_filter.mp hxs).2
            apply Subtype.ext
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro j
              simp [← hpeq, proj]
          right_inv := fun ⟨x, _⟩ => by apply Subtype.ext; simp }
    have hfib_bounds : ∀ xs0 ∈ validDomTuples N dirs0,
        N * (N - 1) - 4 * k ≤
          ((validDomTuples N dirs).filter (fun xs => proj xs = xs0)).card ∧
        ((validDomTuples N dirs).filter (fun xs => proj xs = xs0)).card ≤ N * (N - 1) := by
      intro xs0 hxs0
      rw [hfiber xs0 hxs0]
      set Vd := Finset.univ.filter (fun x : Cell N => isValid N dlast x)
      set U := Finset.univ.biUnion (fun i : Fin k => cellEdge N (dirs0 i) (xs0 i))
      have hVd : Vd.card = N * (N - 1) := card_valid_cells N dlast
      constructor
      · have hUcard : U.card ≤ 2 * k := by
          calc U.card ≤ ∑ i : Fin k, (cellEdge N (dirs0 i) (xs0 i)).card := card_biUnion_le
            _ ≤ ∑ _i : Fin k, 2 := sum_le_sum fun _ _ => card_le_two
            _ = 2 * k := by simp [mul_comm]
        have hbad : (Vd.filter (fun x => ¬ Disjoint (cellEdge N dlast x) U)).card ≤ 4 * k := by
          have hsub : Vd.filter (fun x => ¬ Disjoint (cellEdge N dlast x) U) ⊆
              (Vd.filter (fun x => x ∈ U)) ∪ (Vd.filter (fun x => step N dlast x ∈ U)) := by
            intro x hx
            simp only [mem_filter, mem_union] at hx ⊢
            rcases Finset.not_disjoint_iff.mp hx.2 with ⟨u, hu1, hu2⟩
            simp only [cellEdge, mem_insert, mem_singleton] at hu1
            rcases hu1 with rfl | rfl
            · left; exact ⟨hx.1, hu2⟩
            · right; exact ⟨hx.1, hu2⟩
          have hc1 : (Vd.filter (fun x => x ∈ U)).card ≤ U.card := by
            apply card_le_card; intro x hx; exact (mem_filter.mp hx).2
          have hc2 : (Vd.filter (fun x => step N dlast x ∈ U)).card ≤ U.card := by
            calc (Vd.filter (fun x => step N dlast x ∈ U)).card
                = ((Vd.filter (fun x => step N dlast x ∈ U)).image (step N dlast)).card := by
                    symm; apply card_image_of_injOn
                    intro x₁ hx₁ x₂ hx₂ heq
                    exact step_inj (mem_filter.mp (mem_filter.mp hx₁).1).2
                      (mem_filter.mp (mem_filter.mp hx₂).1).2 heq
              _ ≤ U.card := card_le_card fun y hy => by
                    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
                    exact (mem_filter.mp hx).2
          calc (Vd.filter (fun x => ¬ Disjoint (cellEdge N dlast x) U)).card
              ≤ ((Vd.filter (fun x => x ∈ U)) ∪ (Vd.filter (fun x => step N dlast x ∈ U))).card :=
                card_le_card hsub
            _ ≤ (Vd.filter (fun x => x ∈ U)).card + (Vd.filter (fun x => step N dlast x ∈ U)).card :=
                card_union_le _ _
            _ ≤ U.card + U.card := add_le_add hc1 hc2
            _ ≤ 4 * k := by omega
        have hcomp := card_filter_add_card_filter_not (s := Vd)
          (p := fun x => Disjoint (cellEdge N dlast x) U)
        omega
      · rw [← hVd]; exact card_filter_le _ _
    have hih := ih dirs0
    constructor
    · calc (N * (N - 1) - 4 * (k + 1)) ^ (k + 1)
          = (N * (N - 1) - 4 * (k + 1)) ^ k * (N * (N - 1) - 4 * (k + 1)) := pow_succ _ k
        _ ≤ (N * (N - 1) - 4 * k) ^ k * (N * (N - 1) - 4 * k) := by
            apply Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) k) (by omega)
        _ ≤ (validDomTuples N dirs0).card * (N * (N - 1) - 4 * k) :=
            Nat.mul_le_mul_right _ hih.1
        _ = ∑ _xs0 ∈ validDomTuples N dirs0, (N * (N - 1) - 4 * k) := by simp
        _ ≤ ∑ xs0 ∈ validDomTuples N dirs0,
              ((validDomTuples N dirs).filter (fun xs => proj xs = xs0)).card :=
            sum_le_sum fun xs0 hxs0 => (hfib_bounds xs0 hxs0).1
    · calc ∑ xs0 ∈ validDomTuples N dirs0,
              ((validDomTuples N dirs).filter (fun xs => proj xs = xs0)).card
          ≤ ∑ _xs0 ∈ validDomTuples N dirs0, (N * (N - 1)) :=
            sum_le_sum fun xs0 hxs0 => (hfib_bounds xs0 hxs0).2
        _ = (validDomTuples N dirs0).card * (N * (N - 1)) := by simp
        _ ≤ (N * (N - 1)) ^ k * (N * (N - 1)) := Nat.mul_le_mul_right _ hih.2
        _ = (N * (N - 1)) ^ (k + 1) := (pow_succ _ k).symm

lemma card_disjointSets_bounds (N k : ℕ) :
    2 ^ k * (N * (N - 1) - 4 * k) ^ (2 * k) ≤ k.factorial * (disjointSets N k).card ∧
    k.factorial * (disjointSets N k).card ≤ 2 ^ k * (N * (N - 1)) ^ (2 * k) := by
  rw [← card_orderedDisjoint_eq_factorial_mul, card_orderedDisjoint_eq_sum_sq]
  have hcard_dirs : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by
    simp
  constructor
  · calc 2 ^ k * (N * (N - 1) - 4 * k) ^ (2 * k)
        = ∑ _dirs : Fin k → Bool, ((N * (N - 1) - 4 * k) ^ k) ^ 2 := by
            rw [sum_const, hcard_dirs, smul_eq_mul, ← pow_mul, mul_comm k 2]
      _ ≤ ∑ dirs : Fin k → Bool, (validDomTuples N dirs).card ^ 2 :=
            sum_le_sum fun dirs _ => Nat.pow_le_pow_left (card_validDomTuples_bounds N k dirs).1 2
  · calc ∑ dirs : Fin k → Bool, (validDomTuples N dirs).card ^ 2
        ≤ ∑ _dirs : Fin k → Bool, ((N * (N - 1)) ^ k) ^ 2 :=
            sum_le_sum fun dirs _ => Nat.pow_le_pow_left (card_validDomTuples_bounds N k dirs).2 2
      _ = 2 ^ k * (N * (N - 1)) ^ (2 * k) := by
            rw [sum_const, hcard_dirs, smul_eq_mul, ← pow_mul, mul_comm k 2]

lemma factorial_div_bounds {M v : ℕ} (hv : v ≤ M) :
    (M - v) ^ v * (M - v).factorial ≤ M.factorial ∧
    M.factorial ≤ M ^ v * (M - v).factorial := by
  induction v with
  | zero => simp
  | succ v ih =>
    have hv' : v ≤ M := Nat.le_of_succ_le hv
    have hih := ih hv'
    have hstep : (M - v).factorial = (M - v) * (M - (v + 1)).factorial := by
      have : M - v = (M - (v + 1)) + 1 := by omega
      rw [this, Nat.factorial_succ]
    constructor
    · calc (M - (v + 1)) ^ (v + 1) * (M - (v + 1)).factorial
          = (M - (v + 1)) ^ v * ((M - (v + 1)) * (M - (v + 1)).factorial) := by
              rw [pow_succ]; ring
        _ ≤ (M - v) ^ v * ((M - v) * (M - (v + 1)).factorial) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) v)
              (Nat.mul_le_mul_right _ (by omega))
        _ = (M - v) ^ v * (M - v).factorial := by rw [hstep]
        _ ≤ M.factorial := hih.1
    · calc M.factorial
          ≤ M ^ v * (M - v).factorial := hih.2
        _ = M ^ v * ((M - v) * (M - (v + 1)).factorial) := by rw [hstep]
        _ ≤ M ^ v * (M * (M - (v + 1)).factorial) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        _ = M ^ (v + 1) * (M - (v + 1)).factorial := by rw [pow_succ]; ring

noncomputable def disjointTerm (N k : ℕ) : ℝ :=
  (∑ S ∈ disjointSets N k,
    ((Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ S, Satisfies N π e)).card : ℝ)) /
    ((N * N).factorial : ℝ)

lemma tendsto_disjointTerm (k : ℕ) :
    Tendsto (fun N : ℕ => disjointTerm N k) atTop (𝓝 ((2 : ℝ) ^ k / (k.factorial : ℝ))) := by
  have heq : ∀ N : ℕ, disjointTerm N k =
      ((disjointSets N k).card : ℝ) * (((N * N - 2 * k).factorial : ℝ) / ((N * N).factorial : ℝ)) := by
    intro N
    unfold disjointTerm
    have hsum : ∑ S ∈ disjointSets N k,
        ((Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ S, Satisfies N π e)).card : ℝ) =
        ∑ _S ∈ disjointSets N k, ((N * N - 2 * k).factorial : ℝ) := by
      apply sum_congr rfl
      intro S hS
      have hS' := mem_filter.mp hS
      rw [card_perms_satisfying_of_consistent (disjointSet_consistent hS'.1 hS'.2), hS'.2.1]
    rw [hsum, sum_const, nsmul_eq_mul, mul_div_assoc]
  have hlo : Tendsto (fun N : ℕ =>
      ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
        (((N : ℝ) * ((N : ℝ) - 1) - 4 * (k : ℝ)) / ((N : ℝ) ^ 2)) ^ (2 * k))
      atTop (𝓝 ((2 : ℝ) ^ k / (k.factorial : ℝ))) := by
    have hrat : Tendsto (fun N : ℕ =>
        (((N : ℝ) * ((N : ℝ) - 1) - 4 * (k : ℝ)) / ((N : ℝ) ^ 2))) atTop (𝓝 1) := by
      have hrew : ∀ᶠ N : ℕ in atTop,
          ((N : ℝ) * ((N : ℝ) - 1) - 4 * (k : ℝ)) / ((N : ℝ) ^ 2) =
            1 - (1 : ℝ) / (N : ℝ) - (4 * (k : ℝ)) / ((N : ℝ) ^ 2) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN0 : (N : ℝ) ≠ 0 := by positivity
        field_simp
      refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
      have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat 1
      have h2 : Tendsto (fun N : ℕ => (4 * (k : ℝ)) / ((N : ℝ) ^ 2)) atTop (𝓝 0) := by
        have hp : Tendsto (fun N : ℕ => ((N : ℝ) ^ 2)) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
        exact tendsto_const_nhds.div_atTop hp
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub h1).sub h2
    simpa using tendsto_const_nhds.mul (hrat.pow (2 * k))
  have hhi : Tendsto (fun N : ℕ =>
      ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
        (((N : ℝ) * ((N : ℝ) - 1)) / ((N : ℝ) ^ 2 - 2 * (k : ℝ))) ^ (2 * k))
      atTop (𝓝 ((2 : ℝ) ^ k / (k.factorial : ℝ))) := by
    have hrat : Tendsto (fun N : ℕ =>
        ((N : ℝ) * ((N : ℝ) - 1)) / ((N : ℝ) ^ 2 - 2 * (k : ℝ))) atTop (𝓝 1) := by
      have hrew : ∀ᶠ N : ℕ in atTop,
          ((N : ℝ) * ((N : ℝ) - 1)) / ((N : ℝ) ^ 2 - 2 * (k : ℝ)) =
            (1 - (1 : ℝ) / (N : ℝ)) / (1 - (2 * (k : ℝ)) / ((N : ℝ) ^ 2)) := by
        filter_upwards [eventually_ge_atTop (2 * k + 2)] with N hN
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
        have hN0 : (N : ℝ) ≠ 0 := by linarith
        have hden : (N : ℝ) ^ 2 - 2 * (k : ℝ) ≠ 0 := by
          have : (2 * k + 2 : ℝ) ≤ N := by exact_mod_cast hN
          nlinarith
        field_simp
      refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
      have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat 1
      have h2 : Tendsto (fun N : ℕ => (2 * (k : ℝ)) / ((N : ℝ) ^ 2)) atTop (𝓝 0) := by
        have hp : Tendsto (fun N : ℕ => ((N : ℝ) ^ 2)) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
        exact tendsto_const_nhds.div_atTop hp
      have hnum : Tendsto (fun N : ℕ => (1 : ℝ) - (1 : ℝ) / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h1
      have hden : Tendsto (fun N : ℕ => (1 : ℝ) - (2 * (k : ℝ)) / ((N : ℝ) ^ 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h2
      have hdiv : Tendsto (fun N : ℕ => ((1 : ℝ) - (1 : ℝ) / (N : ℝ)) /
          ((1 : ℝ) - (2 * (k : ℝ)) / ((N : ℝ) ^ 2))) atTop (𝓝 ((1 - 0) / (1 - 0))) :=
        hnum.div hden (by norm_num)
      simpa using hdiv
    simpa using tendsto_const_nhds.mul (hrat.pow (2 * k))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (4 * k + 2)] with N hN
    rw [heq N]
    have hN1 : 1 ≤ N := by omega
    have hNN : 2 * k ≤ N * N := by nlinarith
    have h4k : 4 * k ≤ N * (N - 1) := by
      have : 4 * k + 1 ≤ N - 1 := by omega
      nlinarith
    have hfb := factorial_div_bounds (M := N * N) (v := 2 * k) hNN
    have hdb := card_disjointSets_bounds N k
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hfac : (0 : ℝ) < ((N * N).factorial : ℝ) := by positivity
    have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have hfac_lo : (1 : ℝ) / ((N : ℝ) ^ 2) ^ (2 * k) ≤
        ((N * N - 2 * k).factorial : ℝ) / ((N * N).factorial : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hfac, one_mul]
      have hcast : ((N * N).factorial : ℝ) ≤
          ((N * N : ℕ) : ℝ) ^ (2 * k) * ((N * N - 2 * k).factorial : ℝ) := by
        exact_mod_cast hfb.2
      have hsq : ((N * N : ℕ) : ℝ) = (N : ℝ) ^ 2 := by push_cast; ring
      rw [hsq] at hcast
      linarith
    have hcard_lo : ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
        ((N : ℝ) * ((N : ℝ) - 1) - 4 * (k : ℝ)) ^ (2 * k) ≤ ((disjointSets N k).card : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hkf]
      have hcast : ((2 : ℝ) ^ k) * ((N * (N - 1) - 4 * k : ℕ) : ℝ) ^ (2 * k) ≤
          (k.factorial : ℝ) * ((disjointSets N k).card : ℝ) := by
        exact_mod_cast hdb.1
      have hsub : ((N * (N - 1) - 4 * k : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) - 4 * (k : ℝ) := by
        rw [Nat.cast_sub h4k, Nat.cast_mul, Nat.cast_sub hN1]
        push_cast; ring
      rw [hsub] at hcast
      linarith
    have hnonneg : 0 ≤ ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
        ((N : ℝ) * ((N : ℝ) - 1) - 4 * (k : ℝ)) ^ (2 * k) := by
      have : (0 : ℝ) ≤ (N : ℝ) * ((N : ℝ) - 1) - 4 * (k : ℝ) := by
        have hsub : ((N * (N - 1) - 4 * k : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) - 4 * (k : ℝ) := by
          rw [Nat.cast_sub h4k, Nat.cast_mul, Nat.cast_sub hN1]; push_cast; ring
        rw [← hsub]; exact Nat.cast_nonneg _
      positivity
    calc ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
            (((N : ℝ) * ((N : ℝ) - 1) - 4 * (k : ℝ)) / ((N : ℝ) ^ 2)) ^ (2 * k)
        = (((2 : ℝ) ^ k / (k.factorial : ℝ)) *
            ((N : ℝ) * ((N : ℝ) - 1) - 4 * (k : ℝ)) ^ (2 * k)) *
            (1 / ((N : ℝ) ^ 2) ^ (2 * k)) := by rw [div_pow]; ring
      _ ≤ ((disjointSets N k).card : ℝ) *
            (((N * N - 2 * k).factorial : ℝ) / ((N * N).factorial : ℝ)) :=
          mul_le_mul hcard_lo hfac_lo (by positivity) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (4 * k + 2)] with N hN
    rw [heq N]
    have hN1 : 1 ≤ N := by omega
    have hNN : 2 * k < N * N := by nlinarith
    have hfb := factorial_div_bounds (M := N * N) (v := 2 * k) hNN.le
    have hdb := card_disjointSets_bounds N k
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hfac : (0 : ℝ) < ((N * N).factorial : ℝ) := by positivity
    have hden_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 2 * (k : ℝ) := by
      have : (2 * k : ℝ) < (N * N : ℕ) := by exact_mod_cast hNN
      push_cast at this; nlinarith
    have hfac_hi : ((N * N - 2 * k).factorial : ℝ) / ((N * N).factorial : ℝ) ≤
        (1 : ℝ) / ((N : ℝ) ^ 2 - 2 * (k : ℝ)) ^ (2 * k) := by
      rw [div_le_div_iff₀ hfac (by positivity), one_mul]
      have hcast : ((N * N - 2 * k : ℕ) : ℝ) ^ (2 * k) * ((N * N - 2 * k).factorial : ℝ) ≤
          ((N * N).factorial : ℝ) := by
        exact_mod_cast hfb.1
      have hsub : ((N * N - 2 * k : ℕ) : ℝ) = (N : ℝ) ^ 2 - 2 * (k : ℝ) := by
        rw [Nat.cast_sub hNN.le]; push_cast; ring
      rw [hsub] at hcast
      linarith
    have hcard_hi : ((disjointSets N k).card : ℝ) ≤
        ((2 : ℝ) ^ k / (k.factorial : ℝ)) * ((N : ℝ) * ((N : ℝ) - 1)) ^ (2 * k) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hkf]
      have hcast : (k.factorial : ℝ) * ((disjointSets N k).card : ℝ) ≤
          (2 : ℝ) ^ k * ((N * (N - 1) : ℕ) : ℝ) ^ (2 * k) := by
        exact_mod_cast hdb.2
      have hsub : ((N * (N - 1) : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hN1]; push_cast; ring
      rw [hsub] at hcast
      linarith
    calc ((disjointSets N k).card : ℝ) *
            (((N * N - 2 * k).factorial : ℝ) / ((N * N).factorial : ℝ))
        ≤ (((2 : ℝ) ^ k / (k.factorial : ℝ)) * ((N : ℝ) * ((N : ℝ) - 1)) ^ (2 * k)) *
            (1 / ((N : ℝ) ^ 2 - 2 * (k : ℝ)) ^ (2 * k)) :=
          mul_le_mul hcard_hi hfac_hi (by positivity) (by
            have : (0 : ℝ) ≤ (N : ℝ) - 1 := by
              have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
              linarith
            positivity)
      _ = ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
            (((N : ℝ) * ((N : ℝ) - 1)) / ((N : ℝ) ^ 2 - 2 * (k : ℝ))) ^ (2 * k) := by
          rw [div_pow]; ring

/-! ### Section 5: Overlapping Consistent k-Sets (O(1/N²) → 0 via BFS Encoding) -/

def seenVerts {N k : ℕ} (L : Fin k → Event N) (i : Fin k) : Finset (Cell N) :=
  (Finset.univ.filter (fun j : Fin k => j < i)).biUnion (fun j => domEdge N (L j))

def IsBfsOrder {N k : ℕ} (L : Fin k → Event N) : Prop :=
  Function.Injective L ∧
  ∀ i r : Fin k, i ≤ r → Disjoint (domEdge N (L i)) (seenVerts L i) →
    Disjoint (domEdge N (L r)) (seenVerts L i)

lemma exists_bfs_order {N : ℕ} : ∀ {k : ℕ} (S : Finset (Event N)), S.card = k →
    ∃ L : Fin k → Event N, IsBfsOrder L ∧ Finset.univ.image L = S := by
  classical
  -- Build a BFS prefix of length m inside S by induction on m ≤ k
  have hbuild : ∀ (S : Finset (Event N)) (m : ℕ), m ≤ S.card →
      ∃ L : Fin m → Event N,
        Function.Injective L ∧
        (∀ i, L i ∈ S) ∧
        (∀ i : Fin m, Disjoint (domEdge N (L i)) (seenVerts L i) →
          ∀ e ∈ S, (∀ j : Fin m, j < i → e ≠ L j) → Disjoint (domEdge N e) (seenVerts L i)) := by
    intro S m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨L0, hinj0, hmem0, hbfs0⟩ := ih (Nat.le_of_succ_le hm)
      let used : Finset (Event N) := Finset.univ.image L0
      have hused_sub : used ⊆ S := by
        intro e he; rcases mem_image.mp he with ⟨j, _, rfl⟩; exact hmem0 j
      have hused_card : used.card = m := by
        rw [card_image_of_injective _ hinj0, card_univ, Fintype.card_fin]
      let rem : Finset (Event N) := S \ used
      have hrem_ne : rem.Nonempty := by
        rw [← card_pos, card_sdiff, inter_eq_left.mpr hused_sub, hused_card]; omega
      let V0 : Finset (Cell N) := Finset.univ.biUnion (fun j : Fin m => domEdge N (L0 j))
      let touch : Finset (Event N) := rem.filter (fun e => ¬ Disjoint (domEdge N e) V0)
      let nxt : Event N := if h : touch.Nonempty then h.choose else hrem_ne.choose
      have hnxt_rem : nxt ∈ rem := by
        dsimp only [nxt]
        split_ifs with h
        · exact (mem_filter.mp h.choose_spec).1
        · exact hrem_ne.choose_spec
      have hnxt_S : nxt ∈ S := (mem_sdiff.mp hnxt_rem).1
      have hnxt_not_used : ∀ j : Fin m, nxt ≠ L0 j := fun j heq =>
        (mem_sdiff.mp hnxt_rem).2 (mem_image.mpr ⟨j, mem_univ j, heq.symm⟩)
      let L : Fin (m + 1) → Event N := Fin.snoc L0 nxt
      have hseen_cast : ∀ i : Fin m, seenVerts L i.castSucc = seenVerts L0 i := by
        intro i
        ext u
        simp only [seenVerts, mem_biUnion, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, hu⟩
          refine Fin.lastCases ?_ ?_ j hj hu
          · intro hlt; exact absurd hlt (not_lt.mpr (Fin.castSucc_lt_last i).le)
          · intro j' hlt hu'
            refine ⟨j', Fin.castSucc_lt_castSucc_iff.mp hlt, ?_⟩
            simpa only [L, Fin.snoc_castSucc] using hu'
        · rintro ⟨j, hj, hu⟩
          exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj, by simpa only [L, Fin.snoc_castSucc]⟩
      have hseen_last : seenVerts L (Fin.last m) = V0 := by
        ext u
        simp only [seenVerts, V0, mem_biUnion, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, hu⟩
          refine Fin.lastCases ?_ ?_ j hj hu
          · intro hlt; exact absurd hlt (lt_irrefl _)
          · intro j' _ hu'
            exact ⟨j', by simpa only [L, Fin.snoc_castSucc] using hu'⟩
        · rintro ⟨j, hu⟩
          exact ⟨j.castSucc, Fin.castSucc_lt_last j, by simpa only [L, Fin.snoc_castSucc]⟩
      refine ⟨L, ?_, ?_, ?_⟩
      · intro i j hij
        refine Fin.lastCases ?_ ?_ i hij
        · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
          simp only [L, Fin.snoc_last, Fin.snoc_castSucc] at h
          exact absurd h (hnxt_not_used j')
        · intro i'
          refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
          · simp only [L, Fin.snoc_last, Fin.snoc_castSucc] at h
            exact absurd h.symm (hnxt_not_used i')
          · simp only [L, Fin.snoc_castSucc] at h
            exact congr_arg Fin.castSucc (hinj0 h)
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa only [L, Fin.snoc_last] using hnxt_S
        · intro j; simpa only [L, Fin.snoc_castSucc] using hmem0 j
      · intro i hdisj e he hnotprev
        refine Fin.lastCases ?_ ?_ i hdisj hnotprev
        · intro hdisj' hnotprev'
          rw [hseen_last] at hdisj' ⊢
          simp only [L, Fin.snoc_last] at hdisj'
          have he_rem : e ∈ rem := by
            rw [Finset.mem_sdiff]
            refine ⟨he, fun hmem => ?_⟩
            rcases mem_image.mp hmem with ⟨j, _, rfl⟩
            exact hnotprev' j.castSucc (Fin.castSucc_lt_last j) (by simp [L])
          by_contra hnt
          have htouch : touch.Nonempty := ⟨e, mem_filter.mpr ⟨he_rem, hnt⟩⟩
          have hnxt_touch : ¬ Disjoint (domEdge N nxt) V0 := by
            dsimp only [nxt]
            rw [dif_pos htouch]
            exact (mem_filter.mp htouch.choose_spec).2
          exact hnxt_touch hdisj'
        · intro i' hdisj' hnotprev'
          rw [hseen_cast i'] at hdisj' ⊢
          simp only [L, Fin.snoc_castSucc] at hdisj'
          apply hbfs0 i' hdisj' e he
          intro j hj
          have := hnotprev' j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
          simpa only [L, Fin.snoc_castSucc] using this
  intro k S hcard
  obtain ⟨L, hinj, hmem, hbfs⟩ := hbuild S k hcard.symm.le
  refine ⟨L, ⟨hinj, ?_⟩, ?_⟩
  · intro i r hir hdisj
    apply hbfs i hdisj (L r) (hmem r)
    intro j hj heq
    have := hinj heq
    subst this
    exact (lt_of_lt_of_le hj hir).false
  · apply eq_of_subset_of_card_le
    · intro e he; rcases mem_image.mp he with ⟨i, _, rfl⟩; exact hmem i
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hcard]

lemma domVerts_card_eq_sum_new {N k : ℕ} (L : Fin k → Event N) :
    (domVerts N (Finset.univ.image L)).card =
      ∑ i : Fin k, (domEdge N (L i) \ seenVerts L i).card := by
  have haux : ∀ m : ℕ, m ≤ k →
      ((Finset.univ.filter (fun j : Fin k => j.val < m)).biUnion (fun j => domEdge N (L j))).card =
        ∑ i ∈ Finset.univ.filter (fun j : Fin k => j.val < m),
          (domEdge N (L i) \ seenVerts L i).card := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : Finset.univ.filter (fun j : Fin k => j.val < 0) = ∅ := by ext j; simp
      rw [h0]; simp
    | succ m ih =>
      intro hm
      let im : Fin k := ⟨m, hm⟩
      have hfilt : Finset.univ.filter (fun j : Fin k => j.val < m + 1) =
          insert im (Finset.univ.filter (fun j : Fin k => j.val < m)) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, im]
        omega
      have hnotmem : im ∉ Finset.univ.filter (fun j : Fin k => j.val < m) := by
        simp [im]
      have hseen_eq : seenVerts L im =
          (Finset.univ.filter (fun j : Fin k => j.val < m)).biUnion (fun j => domEdge N (L j)) := rfl
      rw [hfilt, biUnion_insert, sum_insert hnotmem, ← hseen_eq,
        ← ih (Nat.le_of_succ_le hm), ← hseen_eq]
      rw [← sdiff_union_self_eq_union, card_union_of_disjoint disjoint_sdiff_self_left]
  have hall : Finset.univ.filter (fun j : Fin k => j.val < k) = Finset.univ := by
    ext j; simp
  have hdom : domVerts N (Finset.univ.image L) =
      Finset.univ.biUnion (fun j : Fin k => domEdge N (L j)) := by
    ext u; simp [domVerts]
  rw [hdom, ← hall, haux k le_rfl]

def rootSet {N k : ℕ} (L : Fin k → Event N) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k => Disjoint (domEdge N (L i)) (seenVerts L i))

lemma bfs_domVerts_ge {N k : ℕ} {L : Fin k → Event N}
    (hval : ∀ i, L i ∈ validEvents N)
    (hcons : ∃ π₀ : Equiv.Perm (Cell N), ∀ i, Satisfies N π₀ (L i))
    (hbfs : IsBfsOrder L)
    (hlt : (domVerts N (Finset.univ.image L)).card < 2 * k) :
    (rootSet L).card < k ∧ 2 * (rootSet L).card + 1 ≤ (domVerts N (Finset.univ.image L)).card := by
  have hroot_new : ∀ i ∈ rootSet L, (domEdge N (L i) \ seenVerts L i).card = 2 := by
    intro i hi
    have hdisj : Disjoint (domEdge N (L i)) (seenVerts L i) := (mem_filter.mp hi).2
    rw [sdiff_eq_self_of_disjoint hdisj]
    exact card_cellEdge (mem_filter.mp (hval i)).2.1
  have hnonroot : (Finset.univ \ rootSet L).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
    have hall : rootSet L = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun i => hemp (mem_univ i)
    have hcard : (domVerts N (Finset.univ.image L)).card = 2 * k := by
      rw [domVerts_card_eq_sum_new]
      calc ∑ i : Fin k, (domEdge N (L i) \ seenVerts L i).card
          = ∑ _i : Fin k, 2 := sum_congr rfl fun i _ => hroot_new i (by rw [hall]; exact mem_univ i)
        _ = 2 * k := by simp [mul_comm]
    omega
  have hrcard_lt : (rootSet L).card < k := by
    have : (rootSet L).card < (Finset.univ : Finset (Fin k)).card := by
      apply card_lt_card
      rw [ssubset_iff_of_subset (subset_univ _)]
      rcases hnonroot with ⟨i, hi⟩
      exact ⟨i, mem_univ i, (mem_sdiff.mp hi).2⟩
    simpa using this
  let i₀ : Fin k := (Finset.univ \ rootSet L).min' hnonroot
  have hi₀_mem : i₀ ∈ Finset.univ \ rootSet L := min'_mem _ hnonroot
  have hi₀_not_root : i₀ ∉ rootSet L := (mem_sdiff.mp hi₀_mem).2
  have hi₀_pos : 0 < i₀.val := by
    by_contra h0
    have hval0 : i₀.val = 0 := by omega
    have hseen0 : seenVerts L i₀ = ∅ := by
      ext u
      simp only [seenVerts, mem_biUnion, mem_filter, mem_univ, true_and, notMem_empty, iff_false,
        not_exists, not_and]
      intro j hj _
      have hltj : j.val < i₀.val := hj
      omega
    exact hi₀_not_root (mem_filter.mpr ⟨mem_univ i₀, by rw [hseen0]; exact disjoint_empty_right _⟩)
  let p : Fin k := ⟨i₀.val - 1, by omega⟩
  have hp_lt : p < i₀ := by simp [Fin.lt_def, p]; omega
  have hp_root : p ∈ rootSet L := by
    by_contra hnp
    have hmem : p ∈ Finset.univ \ rootSet L := mem_sdiff.mpr ⟨mem_univ p, hnp⟩
    have hle : i₀ ≤ p := min'_le _ p hmem
    exact (not_lt.mpr hle) hp_lt
  have hp_disj_p : Disjoint (domEdge N (L p)) (seenVerts L p) := (mem_filter.mp hp_root).2
  have hi₀_disj_p : Disjoint (domEdge N (L i₀)) (seenVerts L p) :=
    hbfs.2 p i₀ hp_lt.le hp_disj_p
  have hseen_i₀ : seenVerts L i₀ = domEdge N (L p) ∪ seenVerts L p := by
    have hfilt : Finset.univ.filter (fun j : Fin k => j < i₀) =
        insert p (Finset.univ.filter (fun j : Fin k => j < p)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff, p]
      omega
    rw [seenVerts, hfilt, biUnion_insert]; rfl
  have hi₀_ge1 : 1 ≤ (domEdge N (L i₀) \ seenVerts L i₀).card := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, card_eq_zero, sdiff_eq_empty_iff_subset]
    intro hsub
    have hsub_p : domEdge N (L i₀) ⊆ domEdge N (L p) := by
      intro u hu
      have hu' := hsub hu
      rw [hseen_i₀, mem_union] at hu'
      rcases hu' with h1 | h2
      · exact h1
      · exact absurd h2 (Finset.disjoint_left.mp hi₀_disj_p hu)
    have heq_edge : domEdge N (L i₀) = domEdge N (L p) :=
      eq_of_subset_of_card_le hsub_p (by
        rw [domEdge, domEdge, card_cellEdge (mem_filter.mp (hval i₀)).2.1,
          card_cellEdge (mem_filter.mp (hval p)).2.1])
    have ⟨hd, hx⟩ := cellEdge_eq_iff (mem_filter.mp (hval i₀)).2.1
      (mem_filter.mp (hval p)).2.1 heq_edge
    rcases hcons with ⟨π₀, hπ₀⟩
    have hy : (L i₀).2.2 = (L p).2.2 := by
      rw [← (hπ₀ i₀).1, ← (hπ₀ p).1, hx]
    have hLeq : L i₀ = L p := Prod.ext hd (Prod.ext hx hy)
    exact hp_lt.ne' (hbfs.1 hLeq)
  refine ⟨hrcard_lt, ?_⟩
  rw [domVerts_card_eq_sum_new]
  have hsub_all : insert i₀ (rootSet L) ⊆ Finset.univ := subset_univ _
  calc 2 * (rootSet L).card + 1
      = 1 + ∑ _i ∈ rootSet L, 2 := by simp [mul_comm, add_comm]
    _ ≤ (domEdge N (L i₀) \ seenVerts L i₀).card +
          ∑ i ∈ rootSet L, (domEdge N (L i) \ seenVerts L i).card :=
        add_le_add hi₀_ge1 (le_of_eq (sum_congr rfl fun i hi => (hroot_new i hi).symm))
    _ = ∑ i ∈ insert i₀ (rootSet L), (domEdge N (L i) \ seenVerts L i).card :=
        (sum_insert (f := fun i => (domEdge N (L i) \ seenVerts L i).card) hi₀_not_root).symm
    _ ≤ ∑ i : Fin k, (domEdge N (L i) \ seenVerts L i).card :=
        sum_le_sum_of_subset hsub_all

def consistentWithRoots (N k : ℕ) (R : Finset (Fin k)) : Finset (Fin k → Event N) :=
  Finset.univ.filter (fun L =>
    (∀ i, L i ∈ validEvents N) ∧
    (∃ π₀ : Equiv.Perm (Cell N), ∀ i, Satisfies N π₀ (L i)) ∧
    rootSet L = R)

lemma card_consistentWithRoots_le (N k : ℕ) (R : Finset (Fin k)) :
    (consistentWithRoots N k R).card ≤
      (2 * N ^ 4) ^ R.card * (8 * k) ^ (k - R.card) := by
  classical
  -- Explicit injective encoding into (R → Event N) × (Rᶜ → Fin k × Bool × Bool × Bool)
  let Code := ({i : Fin k // i ∈ R} → Event N) ×
      ({i : Fin k // i ∉ R} → Fin k × Bool × Bool × Bool)
  have hcode_card : Fintype.card Code = (2 * N ^ 4) ^ R.card * (8 * k) ^ (k - R.card) := by
    dsimp only [Code]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    have hE : Fintype.card (Event N) = 2 * N ^ 4 := by
      simp only [Event, Cell, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    have hB : Fintype.card (Fin k × Bool × Bool × Bool) = 8 * k := by
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    rw [hE, hB]
  rw [← hcode_card, ← Fintype.card_coe]
  have htouch : ∀ (L : Fin k → Event N), L ∈ consistentWithRoots N k R →
      ∀ (i : Fin k), i ∉ R →
        ∃ w : Fin k × Bool × Bool × Bool,
          w.1 < i ∧
          w.2.2.1 = (L i).1 ∧
          (let u_prev := if w.2.1 then step N (L w.1).1 (L w.1).2.1 else (L w.1).2.1
           let u_cur := if w.2.2.2 then step N (L i).1 (L i).2.1 else (L i).2.1
           u_prev = u_cur) := by
    intro L hL i hi
    have hroot : rootSet L = R := (mem_filter.mp hL).2.2.2
    have hnd : ¬ Disjoint (domEdge N (L i)) (seenVerts L i) := by
      intro hd; exact hi (hroot ▸ mem_filter.mpr ⟨mem_univ i, hd⟩)
    rcases Finset.not_disjoint_iff.mp hnd with ⟨u, hu1, hu2⟩
    rcases mem_biUnion.mp hu2 with ⟨j, hj, huj⟩
    have hjlt : j < i := (mem_filter.mp hj).2
    simp only [domEdge, cellEdge, mem_insert, mem_singleton] at hu1 huj
    rcases huj with rfl | rfl <;> rcases hu1 with hcur | hcur
    · exact ⟨(j, false, (L i).1, false), hjlt, rfl, by simpa using hcur⟩
    · exact ⟨(j, false, (L i).1, true), hjlt, rfl, by simpa using hcur⟩
    · exact ⟨(j, true, (L i).1, false), hjlt, rfl, by simpa using hcur⟩
    · exact ⟨(j, true, (L i).1, true), hjlt, rfl, by simpa using hcur⟩
  let enc : {L // L ∈ consistentWithRoots N k R} → Code := fun ⟨L, hL⟩ =>
    (fun ⟨i, _⟩ => L i, fun ⟨i, hi⟩ => (htouch L hL i hi).choose)
  apply Fintype.card_le_of_injective enc
  intro ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩ henc
  have h1 := congr_arg Prod.fst henc
  have h2 := congr_arg Prod.snd henc
  have hL₁' := (mem_filter.mp hL₁).2
  have hL₂' := (mem_filter.mp hL₂).2
  rcases hL₁'.2.1 with ⟨π₁, hπ₁⟩
  rcases hL₂'.2.1 with ⟨π₂, hπ₂⟩
  -- Strong induction on i.val
  have hall : ∀ (m : ℕ) (i : Fin k), i.val = m → L₁ i = L₂ i := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i him
      by_cases hi : i ∈ R
      · exact congr_fun h1 ⟨i, hi⟩
      · have hw_eq : (htouch L₁ hL₁ i hi).choose = (htouch L₂ hL₂ i hi).choose :=
          congr_fun h2 ⟨i, hi⟩
        set w := (htouch L₁ hL₁ i hi).choose
        have hs1 := (htouch L₁ hL₁ i hi).choose_spec
        have hs2 : w.1 < i ∧ w.2.2.1 = (L₂ i).1 ∧
            (let u_prev := if w.2.1 then step N (L₂ w.1).1 (L₂ w.1).2.1 else (L₂ w.1).2.1
             let u_cur := if w.2.2.2 then step N (L₂ i).1 (L₂ i).2.1 else (L₂ i).2.1
             u_prev = u_cur) := hw_eq ▸ (htouch L₂ hL₂ i hi).choose_spec
        have hj_eq : L₁ w.1 = L₂ w.1 := ih w.1.val (by rw [← him]; exact hs1.1) w.1 rfl
        have hd_eq : (L₁ i).1 = (L₂ i).1 := hs1.2.1.symm.trans hs2.2.1
        have hu_prev_eq :
            (if w.2.1 then step N (L₁ w.1).1 (L₁ w.1).2.1 else (L₁ w.1).2.1) =
            (if w.2.1 then step N (L₂ w.1).1 (L₂ w.1).2.1 else (L₂ w.1).2.1) := by
          rw [hj_eq]
        have hu_cur_eq :
            (if w.2.2.2 then step N (L₁ i).1 (L₁ i).2.1 else (L₁ i).2.1) =
            (if w.2.2.2 then step N (L₂ i).1 (L₂ i).2.1 else (L₂ i).2.1) :=
          hs1.2.2.symm.trans (hu_prev_eq.trans hs2.2.2)
        have hv_cur_eq :
            (if w.2.2.2 then step N (L₁ i).1 (L₁ i).2.2 else (L₁ i).2.2) =
            (if w.2.2.2 then step N (L₂ i).1 (L₂ i).2.2 else (L₂ i).2.2) := by
          have hπ1_prev :
              π₁ (if w.2.1 then step N (L₁ w.1).1 (L₁ w.1).2.1 else (L₁ w.1).2.1) =
              if w.2.1 then step N (L₁ w.1).1 (L₁ w.1).2.2 else (L₁ w.1).2.2 := by
            cases w.2.1
            · exact (hπ₁ w.1).1
            · exact (hπ₁ w.1).2
          have hπ2_prev :
              π₂ (if w.2.1 then step N (L₂ w.1).1 (L₂ w.1).2.1 else (L₂ w.1).2.1) =
              if w.2.1 then step N (L₂ w.1).1 (L₂ w.1).2.2 else (L₂ w.1).2.2 := by
            cases w.2.1
            · exact (hπ₂ w.1).1
            · exact (hπ₂ w.1).2
          have hπ1_cur :
              π₁ (if w.2.2.2 then step N (L₁ i).1 (L₁ i).2.1 else (L₁ i).2.1) =
              if w.2.2.2 then step N (L₁ i).1 (L₁ i).2.2 else (L₁ i).2.2 := by
            cases w.2.2.2
            · exact (hπ₁ i).1
            · exact (hπ₁ i).2
          have hπ2_cur :
              π₂ (if w.2.2.2 then step N (L₂ i).1 (L₂ i).2.1 else (L₂ i).2.1) =
              if w.2.2.2 then step N (L₂ i).1 (L₂ i).2.2 else (L₂ i).2.2 := by
            cases w.2.2.2
            · exact (hπ₂ i).1
            · exact (hπ₂ i).2
          calc (if w.2.2.2 then step N (L₁ i).1 (L₁ i).2.2 else (L₁ i).2.2)
              = π₁ (if w.2.2.2 then step N (L₁ i).1 (L₁ i).2.1 else (L₁ i).2.1) := hπ1_cur.symm
            _ = π₁ (if w.2.1 then step N (L₁ w.1).1 (L₁ w.1).2.1 else (L₁ w.1).2.1) := by
                rw [hs1.2.2]
            _ = (if w.2.1 then step N (L₁ w.1).1 (L₁ w.1).2.2 else (L₁ w.1).2.2) := hπ1_prev
            _ = (if w.2.1 then step N (L₂ w.1).1 (L₂ w.1).2.2 else (L₂ w.1).2.2) := by rw [hj_eq]
            _ = π₂ (if w.2.1 then step N (L₂ w.1).1 (L₂ w.1).2.1 else (L₂ w.1).2.1) := hπ2_prev.symm
            _ = π₂ (if w.2.2.2 then step N (L₂ i).1 (L₂ i).2.1 else (L₂ i).2.1) := by
                rw [hs2.2.2]
            _ = (if w.2.2.2 then step N (L₂ i).1 (L₂ i).2.2 else (L₂ i).2.2) := hπ2_cur
        have hx_eq : (L₁ i).2.1 = (L₂ i).2.1 := by
          cases hb : w.2.2.2
          · simpa only [hb, Bool.false_eq_true, ↓reduceIte] using hu_cur_eq
          · simp only [hb, ↓reduceIte] at hu_cur_eq
            have hv1 := (mem_filter.mp (hL₁'.1 i)).2.1
            have hv2 := (mem_filter.mp (hL₂'.1 i)).2.1
            rw [← hd_eq] at hu_cur_eq hv2
            exact step_inj hv1 hv2 hu_cur_eq
        have hy_eq : (L₁ i).2.2 = (L₂ i).2.2 := by
          cases hb : w.2.2.2
          · simpa only [hb, Bool.false_eq_true, ↓reduceIte] using hv_cur_eq
          · simp only [hb, ↓reduceIte] at hv_cur_eq
            have hv1 := (mem_filter.mp (hL₁'.1 i)).2.2
            have hv2 := (mem_filter.mp (hL₂'.1 i)).2.2
            rw [← hd_eq] at hv_cur_eq hv2
            exact step_inj hv1 hv2 hv_cur_eq
        exact Prod.ext hd_eq (Prod.ext hx_eq hy_eq)
  apply Subtype.ext
  funext i
  exact hall i.val i rfl

def overlapSets (N k : ℕ) : Finset (Finset (Event N)) :=
  ((validEvents N).powersetCard k).filter (fun S => ¬ isDisjointSet N k S)

noncomputable def overlapTerm (N k : ℕ) : ℝ :=
  (∑ S ∈ overlapSets N k,
    ((Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ S, Satisfies N π e)).card : ℝ)) /
    ((N * N).factorial : ℝ)

lemma tendsto_overlapTerm (k : ℕ) :
    Tendsto (fun N : ℕ => overlapTerm N k) atTop (𝓝 0) := by
  classical
  let C : ℝ := ∑ R ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun R => R.card < k),
      ((2 : ℝ) ^ R.card * ((8 * k : ℕ) : ℝ) ^ (k - R.card) * (2 : ℝ) ^ (2 * R.card + 1))
  have hhi : Tendsto (fun N : ℕ => C / ((N : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hp : Tendsto (fun N : ℕ => (N : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · exact Eventually.of_forall fun N => div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (4 * k + 2)] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have h4k_le : 4 * k ≤ N * N := by nlinarith
    have h2k_le : 2 * k ≤ N * N := by omega
    -- Restrict sum to consistent overlap sets
    let consOverlap : Finset (Finset (Event N)) :=
      (overlapSets N k).filter (fun S => ∃ π₀ : Equiv.Perm (Cell N), ∀ e ∈ S, Satisfies N π₀ e)
    have hsum_eq : overlapTerm N k =
        ∑ S ∈ consOverlap,
          (((N * N - (domVerts N S).card).factorial : ℝ) / ((N * N).factorial : ℝ)) := by
      unfold overlapTerm
      rw [sum_div]
      calc ∑ S ∈ overlapSets N k,
              ((Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ S, Satisfies N π e)).card : ℝ) /
                ((N * N).factorial : ℝ)
          = ∑ S ∈ consOverlap,
              ((Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ S, Satisfies N π e)).card : ℝ) /
                ((N * N).factorial : ℝ) := by
              symm
              apply sum_subset (filter_subset _ _)
              intro S hS hnc
              have hno : ¬ ∃ π₀ : Equiv.Perm (Cell N), ∀ e ∈ S, Satisfies N π₀ e := fun hc =>
                hnc (mem_filter.mpr ⟨hS, hc⟩)
              have hemp : Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ S, Satisfies N π e) = ∅ := by
                rw [filter_eq_empty_iff]
                intro π _ hsat; exact hno ⟨π, hsat⟩
              rw [hemp, card_empty, Nat.cast_zero, zero_div]
        _ = ∑ S ∈ consOverlap,
              (((N * N - (domVerts N S).card).factorial : ℝ) / ((N * N).factorial : ℝ)) := by
              apply sum_congr rfl
              intro S hS
              rw [card_perms_satisfying_of_consistent (mem_filter.mp hS).2]
    rw [hsum_eq]
    -- For each S ∈ consOverlap, pick a BFS order L_S
    have hexL : ∀ S ∈ consOverlap,
        ∃ L : Fin k → Event N, IsBfsOrder L ∧ Finset.univ.image L = S := fun S hS =>
      exists_bfs_order S (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hS).1).1).2
    let defaultCell : Cell N := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let bfsOf : Finset (Event N) → Fin k → Event N := fun S =>
      if h : S ∈ consOverlap then (hexL S h).choose else fun _ => (false, defaultCell, defaultCell)
    let rootOf : Finset (Event N) → Finset (Fin k) := fun S => rootSet (bfsOf S)
    have hbfs_props : ∀ S ∈ consOverlap,
        (IsBfsOrder (bfsOf S) ∧ Finset.univ.image (bfsOf S) = S) ∧
        bfsOf S ∈ consistentWithRoots N k (rootOf S) ∧
        (rootOf S).card < k ∧
        2 * (rootOf S).card + 1 ≤ (domVerts N S).card := by
      intro S hS
      set L := bfsOf S
      have hspec : IsBfsOrder L ∧ Finset.univ.image L = S := by
        simp only [L, bfsOf, dif_pos hS]
        exact (hexL S hS).choose_spec
      have hS_ov := (mem_filter.mp hS).1
      have hS_pc := (mem_filter.mp hS_ov).1
      have hS_nd := (mem_filter.mp hS_ov).2
      have hS_cons := (mem_filter.mp hS).2
      have hS_sub : S ⊆ validEvents N := (mem_powersetCard.mp hS_pc).1
      have hS_card : S.card = k := (mem_powersetCard.mp hS_pc).2
      have hmemL : ∀ i, L i ∈ S := fun i =>
        Finset.mem_of_subset (Eq.subset hspec.2) (mem_image_of_mem L (mem_univ i))
      have hvalL : ∀ i, L i ∈ validEvents N := fun i => hS_sub (hmemL i)
      have hconsL : ∃ π₀ : Equiv.Perm (Cell N), ∀ i, Satisfies N π₀ (L i) := by
        rcases hS_cons with ⟨π₀, hπ₀⟩
        exact ⟨π₀, fun i => hπ₀ _ (hmemL i)⟩
      have hlt : (domVerts N S).card < 2 * k := by
        have hle : (domVerts N S).card ≤ 2 * k := by
          rw [← hS_card]; exact card_domVerts_le S
        rcases hS_cons with ⟨π₀, hπ₀⟩
        have hcod_eq : (codVerts N S).card = (domVerts N S).card := by
          rw [codVerts_eq_image_of_consistent hπ₀, card_image_of_injective _ π₀.injective]
        by_contra hge
        have heq2k : (domVerts N S).card = 2 * k := by omega
        exact hS_nd ⟨heq2k, hcod_eq.trans heq2k⟩
      have hge := bfs_domVerts_ge hvalL hconsL hspec.1 (by rw [hspec.2]; exact hlt)
      rw [hspec.2] at hge
      refine ⟨hspec, mem_filter.mpr ⟨mem_univ _, hvalL, hconsL, rfl⟩, hge.1, hge.2⟩
    -- Group sum by R = rootOf S
    have hmaps : ∀ S ∈ consOverlap,
        rootOf S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun R => R.card < k) :=
      fun S hS => mem_filter.mpr ⟨mem_univ _, (hbfs_props S hS).2.2.1⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    dsimp only [C]
    rw [sum_div]
    apply sum_le_sum
    intro R hR
    have hRlt : R.card < k := (mem_filter.mp hR).2
    -- Bound each term in fiber by (2 / N^2)^(2 * R.card + 1)
    have hterm : ∀ S ∈ consOverlap.filter (fun S => rootOf S = R),
        ((N * N - (domVerts N S).card).factorial : ℝ) / ((N * N).factorial : ℝ) ≤
          (2 / ((N : ℝ) ^ 2)) ^ (2 * R.card + 1) := by
      intro S hS
      have hSc := (mem_filter.mp hS).1
      have hSR := (mem_filter.mp hS).2
      have hv_ge : 2 * R.card + 1 ≤ (domVerts N S).card := by
        rw [← hSR]; exact (hbfs_props S hSc).2.2.2
      have hS_card : S.card = k := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hSc).1).1).2
      have hv_le : (domVerts N S).card ≤ 2 * k := by
        rw [← hS_card]; exact card_domVerts_le S
      set v := (domVerts N S).card
      have hv_le_NN : v ≤ N * N := hv_le.trans h2k_le
      have hfb := (factorial_div_bounds (M := N * N) (v := v) hv_le_NN).1
      have hhalf : (N : ℝ) ^ 2 / 2 ≤ ((N * N - v : ℕ) : ℝ) := by
        have hnat : N * N ≤ 2 * (N * N - v) := by omega
        have hcast : ((N * N : ℕ) : ℝ) ≤ 2 * ((N * N - v : ℕ) : ℝ) := by exact_mod_cast hnat
        have hsq : ((N * N : ℕ) : ℝ) = (N : ℝ) ^ 2 := by push_cast; ring
        rw [hsq] at hcast; linarith
      have hratio : ((N * N - v).factorial : ℝ) / ((N * N).factorial : ℝ) ≤
          (2 / ((N : ℝ) ^ 2)) ^ v := by
        have hfac : (0 : ℝ) < ((N * N).factorial : ℝ) := by positivity
        have hden : (0 : ℝ) < ((N : ℝ) ^ 2 / 2) ^ v := by positivity
        have hstep : ((N : ℝ) ^ 2 / 2) ^ v * ((N * N - v).factorial : ℝ) ≤ ((N * N).factorial : ℝ) := by
          calc ((N : ℝ) ^ 2 / 2) ^ v * ((N * N - v).factorial : ℝ)
              ≤ ((N * N - v : ℕ) : ℝ) ^ v * ((N * N - v).factorial : ℝ) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hhalf v) (Nat.cast_nonneg _)
            _ ≤ ((N * N).factorial : ℝ) := by exact_mod_cast hfb
        have hinv : (2 / ((N : ℝ) ^ 2)) ^ v = 1 / ((N : ℝ) ^ 2 / 2) ^ v := by
          rw [← one_div_pow]; congr 1; field_simp
        rw [hinv, div_le_div_iff₀ hfac hden, one_mul, mul_comm]
        exact hstep
      have hle1 : 2 / ((N : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one hN2pos]
        have : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
        nlinarith
      exact hratio.trans (pow_le_pow_of_le_one (by positivity) hle1 hv_ge)
    -- Fiber cardinality ≤ (consistentWithRoots N k R).card
    have hfib_card : (consOverlap.filter (fun S => rootOf S = R)).card ≤
        (consistentWithRoots N k R).card := by
      apply card_le_card_of_injOn bfsOf
      · intro S hS
        have hSc := (mem_filter.mp hS).1
        have hSR := (mem_filter.mp hS).2
        rw [← hSR]; exact (hbfs_props S hSc).2.1
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 := (hbfs_props S₁ (mem_filter.mp hS₁).1).1.2
        have h2 := (hbfs_props S₂ (mem_filter.mp hS₂).1).1.2
        rw [← h1, ← h2, heq]
    calc ∑ S ∈ consOverlap.filter (fun S => rootOf S = R),
            (((N * N - (domVerts N S).card).factorial : ℝ) / ((N * N).factorial : ℝ))
        ≤ ∑ _S ∈ consOverlap.filter (fun S => rootOf S = R),
            (2 / ((N : ℝ) ^ 2)) ^ (2 * R.card + 1) := sum_le_sum hterm
      _ = ((consOverlap.filter (fun S => rootOf S = R)).card : ℝ) *
            (2 / ((N : ℝ) ^ 2)) ^ (2 * R.card + 1) := by simp
      _ ≤ ((consistentWithRoots N k R).card : ℝ) *
            (2 / ((N : ℝ) ^ 2)) ^ (2 * R.card + 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_card) (by positivity)
      _ ≤ (((2 * N ^ 4) ^ R.card * (8 * k) ^ (k - R.card) : ℕ) : ℝ) *
            (2 / ((N : ℝ) ^ 2)) ^ (2 * R.card + 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_consistentWithRoots_le N k R) (by positivity)
      _ = ((2 : ℝ) ^ R.card * ((8 * k : ℕ) : ℝ) ^ (k - R.card) * (2 : ℝ) ^ (2 * R.card + 1)) /
            ((N : ℝ) ^ 2) := by
          have hN0 : (N : ℝ) ≠ 0 := by positivity
          push_cast
          rw [mul_pow, div_pow, pow_add, pow_one, ← pow_mul, ← pow_mul]
          have h4 : 4 * R.card = 2 * (2 * R.card) := by ring
          rw [h4]
          field_simp
          rw [← pow_add]
          congr 1

/-! ### Section 6: Combine Bonferroni, Moments, and Exponential Series -/

noncomputable def bonfTerm (N k : ℕ) : ℝ :=
  (∑ S ∈ (validEvents N).powersetCard k,
    ((Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ S, Satisfies N π e)).card : ℝ)) /
    ((N * N).factorial : ℝ)

lemma bonfTerm_eq_add (N k : ℕ) :
    bonfTerm N k = disjointTerm N k + overlapTerm N k := by
  unfold bonfTerm disjointTerm overlapTerm disjointSets overlapSets
  rw [← add_div, sum_filter_add_sum_filter_not]

lemma tendsto_bonfTerm (k : ℕ) :
    Tendsto (fun N : ℕ => bonfTerm N k) atTop (𝓝 ((2 : ℝ) ^ k / (k.factorial : ℝ))) := by
  have heq : (fun N => bonfTerm N k) = (fun N => disjointTerm N k + overlapTerm N k) :=
    funext fun N => bonfTerm_eq_add N k
  rw [heq]
  simpa using (tendsto_disjointTerm k).add (tendsto_overlapTerm k)

lemma f_le_bonf_even (N r : ℕ) :
    f N N ≤ ∑ k ∈ range (2 * r + 1), (-1 : ℝ) ^ k * bonfTerm N k := by
  classical
  unfold f bonfTerm
  have hna : Finset.univ.filter (NonAdj (N := N) (M := N)) =
      Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ validEvents N, ¬ Satisfies N π e) := by
    ext π
    simp only [mem_filter, mem_univ, true_and]
    exact nonAdj_iff_forall_not_satisfies N π
  rw [hna]
  have hfac : (0 : ℝ) < ((N * N).factorial : ℝ) := by positivity
  have hup := bonferroni_upper (Finset.univ : Finset (Equiv.Perm (Cell N)))
    (validEvents N) (Satisfies N) r
  calc ((Finset.univ.filter (fun π : Equiv.Perm (Cell N) =>
          ∀ e ∈ validEvents N, ¬ Satisfies N π e)).card : ℝ) / ((N * N).factorial : ℝ)
      ≤ (∑ k ∈ range (2 * r + 1), (-1 : ℝ) ^ k *
          (∑ S ∈ (validEvents N).powersetCard k,
            ((Finset.univ.filter (fun π : Equiv.Perm (Cell N) =>
              ∀ e ∈ S, Satisfies N π e)).card : ℝ))) / ((N * N).factorial : ℝ) :=
        div_le_div_of_nonneg_right hup hfac.le
    _ = ∑ k ∈ range (2 * r + 1), (-1 : ℝ) ^ k *
          ((∑ S ∈ (validEvents N).powersetCard k,
            ((Finset.univ.filter (fun π : Equiv.Perm (Cell N) =>
              ∀ e ∈ S, Satisfies N π e)).card : ℝ)) / ((N * N).factorial : ℝ)) := by
        rw [sum_div]
        apply sum_congr rfl
        intro k _; rw [mul_div_assoc]

lemma bonf_odd_le_f (N r : ℕ) :
    ∑ k ∈ range (2 * r + 2), (-1 : ℝ) ^ k * bonfTerm N k ≤ f N N := by
  classical
  unfold f bonfTerm
  have hna : Finset.univ.filter (NonAdj (N := N) (M := N)) =
      Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ validEvents N, ¬ Satisfies N π e) := by
    ext π
    simp only [mem_filter, mem_univ, true_and]
    exact nonAdj_iff_forall_not_satisfies N π
  rw [hna]
  have hfac : (0 : ℝ) < ((N * N).factorial : ℝ) := by positivity
  have hlo := bonferroni_lower (Finset.univ : Finset (Equiv.Perm (Cell N)))
    (validEvents N) (Satisfies N) r
  calc ∑ k ∈ range (2 * r + 2), (-1 : ℝ) ^ k *
          ((∑ S ∈ (validEvents N).powersetCard k,
            ((Finset.univ.filter (fun π : Equiv.Perm (Cell N) =>
              ∀ e ∈ S, Satisfies N π e)).card : ℝ)) / ((N * N).factorial : ℝ))
      = (∑ k ∈ range (2 * r + 2), (-1 : ℝ) ^ k *
          (∑ S ∈ (validEvents N).powersetCard k,
            ((Finset.univ.filter (fun π : Equiv.Perm (Cell N) =>
              ∀ e ∈ S, Satisfies N π e)).card : ℝ))) / ((N * N).factorial : ℝ) := by
        rw [sum_div]
        apply sum_congr rfl
        intro k _; rw [mul_div_assoc]
    _ ≤ ((Finset.univ.filter (fun π : Equiv.Perm (Cell N) =>
          ∀ e ∈ validEvents N, ¬ Satisfies N π e)).card : ℝ) / ((N * N).factorial : ℝ) :=
        div_le_div_of_nonneg_right hlo hfac.le

theorem main_proof :
    Tendsto (fun N : ℕ => f N N) atTop (𝓝 (Real.exp (-2))) := by
  have hsum : HasSum (fun k : ℕ => (-2 : ℝ) ^ k / (k.factorial : ℝ)) (Real.exp (-2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-2 : ℝ)
  have hpartial : Tendsto (fun m : ℕ => ∑ k ∈ range m, (-1 : ℝ) ^ k * ((2 : ℝ) ^ k / (k.factorial : ℝ)))
      atTop (𝓝 (Real.exp (-2))) := by
    convert hsum.tendsto_sum_nat using 1
    ext m
    apply sum_congr rfl
    intro k _
    rw [← mul_div_assoc, ← mul_pow]
    norm_num
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hpartial (ε / 2) (half_pos hε)
  let r := M
  have hS_even : |∑ k ∈ range (2 * r + 1), (-1 : ℝ) ^ k * ((2 : ℝ) ^ k / (k.factorial : ℝ)) -
      Real.exp (-2)| < ε / 2 := by
    simpa [Real.dist_eq] using hM (2 * r + 1) (by omega)
  have hS_odd : |∑ k ∈ range (2 * r + 2), (-1 : ℝ) ^ k * ((2 : ℝ) ^ k / (k.factorial : ℝ)) -
      Real.exp (-2)| < ε / 2 := by
    simpa [Real.dist_eq] using hM (2 * r + 2) (by omega)
  have hlim_even : Tendsto (fun N : ℕ => ∑ k ∈ range (2 * r + 1), (-1 : ℝ) ^ k * bonfTerm N k)
      atTop (𝓝 (∑ k ∈ range (2 * r + 1), (-1 : ℝ) ^ k * ((2 : ℝ) ^ k / (k.factorial : ℝ)))) :=
    tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (tendsto_bonfTerm k)
  have hlim_odd : Tendsto (fun N : ℕ => ∑ k ∈ range (2 * r + 2), (-1 : ℝ) ^ k * bonfTerm N k)
      atTop (𝓝 (∑ k ∈ range (2 * r + 2), (-1 : ℝ) ^ k * ((2 : ℝ) ^ k / (k.factorial : ℝ)))) :=
    tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (tendsto_bonfTerm k)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim_even (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlim_odd (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have h1 : |∑ k ∈ range (2 * r + 1), (-1 : ℝ) ^ k * bonfTerm N k -
      ∑ k ∈ range (2 * r + 1), (-1 : ℝ) ^ k * ((2 : ℝ) ^ k / (k.factorial : ℝ))| < ε / 2 := by
    simpa [Real.dist_eq] using hN₁ N (le_of_max_le_left hN)
  have h2 : |∑ k ∈ range (2 * r + 2), (-1 : ℝ) ^ k * bonfTerm N k -
      ∑ k ∈ range (2 * r + 2), (-1 : ℝ) ^ k * ((2 : ℝ) ^ k / (k.factorial : ℝ))| < ε / 2 := by
    simpa [Real.dist_eq] using hN₂ N (le_of_max_le_right hN)
  have hup := f_le_bonf_even N r
  have hlo := bonf_odd_le_f N r
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at hS_even hS_odd h1 h2
  constructor <;> linarith

end OMA.Mo463479

theorem OMA.solution : type_of% @OMA.S_mo_463479.main :=
  OMA.Mo463479.main_proof
