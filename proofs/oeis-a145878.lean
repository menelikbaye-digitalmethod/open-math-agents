import OMAStatements.S_oeis_a145878
import Mathlib

/-!
Proof for A145878 (McGinnis recurrence and polynomial formulas).
Decomposition at the last strong fixed point m: a permutation of Fin (m+1+b) whose last strong fixed
point is m is a block sum of a permutation of Fin m, the fixed point m, and a permutation of Fin b with
no strong fixed point; strong fixed points of a block sum are those of the blocks.
The polynomial formulas follow from the recurrence by induction on k, with the values of T(r,0), r < 8,
from the row sum identity.
-/

namespace OMA.P_oeis_a145878
open OMA.S_oeis_a145878 Equiv Finset
open scoped Classical

/-- block sum of permutations -/
def bs {a b : ℕ} (σ : Perm (Fin a)) (τ : Perm (Fin b)) : Perm (Fin (a + b)) :=
  finSumFinEquiv.permCongr (σ.sumCongr τ)

@[simp] lemma bs_left {a b : ℕ} (σ : Perm (Fin a)) (τ : Perm (Fin b)) (i : Fin a) :
    bs σ τ (Fin.castAdd b i) = Fin.castAdd b (σ i) := by
  simp [bs, permCongr_apply]

@[simp] lemma bs_right {a b : ℕ} (σ : Perm (Fin a)) (τ : Perm (Fin b)) (i : Fin b) :
    bs σ τ (Fin.natAdd a i) = Fin.natAdd a (τ i) := by
  simp [bs, permCongr_apply]

lemma sf_left {a b : ℕ} (σ : Perm (Fin a)) (τ : Perm (Fin b)) (j : Fin a) :
    IsStrongFixed (bs σ τ) (Fin.castAdd b j) ↔ IsStrongFixed σ j := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h1 (Fin.castAdd b i) (by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega)
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega
    · have := h2 (Fin.castAdd b i) (by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega)
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · induction i using Fin.addCases with
      | left i =>
        have := h1 i (by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega)
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega
      | right i => simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega
    · induction i using Fin.addCases with
      | left i =>
        have := h2 i (by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega)
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega
      | right i => simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega

lemma sf_right {a b : ℕ} (σ : Perm (Fin a)) (τ : Perm (Fin b)) (j : Fin b) :
    IsStrongFixed (bs σ τ) (Fin.natAdd a j) ↔ IsStrongFixed τ j := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h1 (Fin.natAdd a i) (by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega)
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega
    · have := h2 (Fin.natAdd a i) (by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega)
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · induction i using Fin.addCases with
      | left i => simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega
      | right i =>
        have := h1 i (by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega)
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega
    · induction i using Fin.addCases with
      | left i => simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega
      | right i =>
        have := h2 i (by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega)
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, bs_left, bs_right] at *; omega

lemma sfix_eq_sum {n : ℕ} (p : Perm (Fin n)) :
    sfix p = ∑ j, if IsStrongFixed p j then 1 else 0 := by
  rw [sfix, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

lemma sfix_bs {a b : ℕ} (σ : Perm (Fin a)) (τ : Perm (Fin b)) :
    sfix (bs σ τ) = sfix σ + sfix τ := by
  rw [sfix_eq_sum, sfix_eq_sum, sfix_eq_sum, Fin.sum_univ_add]
  simp only [sf_left, sf_right]

lemma sfix_one : sfix (1 : Perm (Fin 1)) = 1 := by
  rw [sfix_eq_sum]
  have : IsStrongFixed (1 : Perm (Fin 1)) 0 := ⟨fun i hi => by fin_cases i; simp at hi,
    fun i hi => by fin_cases i; simp at hi⟩
  rw [Fin.sum_univ_one, if_pos this]

lemma T_eq (n k : ℕ) : T n k = (univ.filter (fun p : Perm (Fin n) => sfix p = k)).card := by
  rw [T, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- a permutation mapping a finset into itself maps the complement into the complement -/
lemma back {α : Type*} [Fintype α] (p : Perm α) (s : Finset α) (h : ∀ x ∈ s, p x ∈ s)
    (x : α) (hx : p x ∈ s) : x ∈ s := by
  have hsub : s.image p ⊆ s := by
    intro y hy; obtain ⟨z, hz, rfl⟩ := mem_image.1 hy; exact h z hz
  have heq : s.image p = s := eq_of_subset_of_card_le hsub
    (by rw [card_image_of_injective _ p.injective])
  rw [← heq] at hx
  obtain ⟨z, hz, hzx⟩ := mem_image.1 hx
  rwa [← p.injective hzx]

lemma castAdd_val {a b : ℕ} (x : Fin (a + b)) (hx : (x : ℕ) < a) :
    Fin.castAdd b (⟨x, hx⟩ : Fin a) = x := Fin.ext rfl

lemma natAdd_val {a b : ℕ} (x : Fin (a + b)) (hx : a ≤ (x : ℕ)) :
    Fin.natAdd a (⟨(x : ℕ) - a, by omega⟩ : Fin b) = x := Fin.ext (by simp; omega)

lemma split {a b : ℕ} (p : Perm (Fin (a + b))) (h : ∀ i : Fin a, (p (Fin.castAdd b i) : ℕ) < a) :
    ∃ σ τ, bs σ τ = p := by
  let s : Finset (Fin (a + b)) := univ.filter (fun x => (x : ℕ) < a)
  have hs : ∀ x ∈ s, p x ∈ s := by
    intro x hx
    simp only [s, mem_filter, mem_univ, true_and] at hx ⊢
    have := h ⟨x, hx⟩
    rwa [castAdd_val] at this
  have hb : ∀ x, (p x : ℕ) < a → (x : ℕ) < a := fun x hx => by
    have := back p s hs x (by simp [s, hx])
    simpa [s] using this
  have hl : ∀ i : Fin a, (p.symm (Fin.castAdd b i) : ℕ) < a := fun i => hb _ (by simp)
  have hr : ∀ j : Fin b, a ≤ (p (Fin.natAdd a j) : ℕ) := fun j => by
    by_contra hc
    have := hb (Fin.natAdd a j) (by omega)
    simp at this
  have hr' : ∀ j : Fin b, a ≤ (p.symm (Fin.natAdd a j) : ℕ) := fun j => by
    by_contra hc
    have := h ⟨(p.symm (Fin.natAdd a j) : ℕ), by omega⟩
    rw [castAdd_val, Equiv.apply_symm_apply] at this
    simp at this
  refine ⟨⟨fun i => ⟨p (Fin.castAdd b i), h i⟩, fun i => ⟨p.symm (Fin.castAdd b i), hl i⟩,
      fun i => ?_, fun i => ?_⟩,
    ⟨fun j => ⟨(p (Fin.natAdd a j) : ℕ) - a, by have := (p (Fin.natAdd a j)).isLt; have := hr j; omega⟩,
      fun j => ⟨(p.symm (Fin.natAdd a j) : ℕ) - a, by have := (p.symm (Fin.natAdd a j)).isLt; have := hr' j; omega⟩, fun j => ?_, fun j => ?_⟩, ?_⟩
  · apply Fin.ext; simp only [castAdd_val, Equiv.symm_apply_apply, Fin.val_castAdd]
  · apply Fin.ext; simp only [castAdd_val, Equiv.apply_symm_apply, Fin.val_castAdd]
  · apply Fin.ext
    have := natAdd_val (p (Fin.natAdd a j)) (hr j)
    simp only [this, Equiv.symm_apply_apply, Fin.val_natAdd]; omega
  · apply Fin.ext
    have := natAdd_val (p.symm (Fin.natAdd a j)) (hr' j)
    simp only [this, Equiv.apply_symm_apply, Fin.val_natAdd]; omega
  · ext x
    induction x using Fin.addCases with
    | left i => simp only [bs_left]; rfl
    | right j =>
      rw [bs_right]
      simp only [Equiv.coe_fn_mk, Fin.val_natAdd]
      have := hr j
      omega

lemma sf_fixed {n : ℕ} (p : Perm (Fin n)) (j : Fin n) (h : IsStrongFixed p j) : p j = j := by
  rcases lt_trichotomy (p j) j with hlt | heq | hgt
  · have := back p (univ.filter (· < j)) (fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact h.1 x hx) j (by simp [hlt])
    simp at this
  · exact heq
  · have := back p (univ.filter (j < ·)) (fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact h.2 x hx) j (by simp [hgt])
    simp at this

lemma bs_inj {a b : ℕ} {σ σ' : Perm (Fin a)} {τ τ' : Perm (Fin b)} (h : bs σ τ = bs σ' τ') :
    σ = σ' ∧ τ = τ' := by
  constructor
  · ext i
    have := congrArg (fun q => q (Fin.castAdd b i)) h
    simp only [bs_left] at this
    rw [Fin.castAdd_inj] at this
    rw [this]
  · ext i
    have := congrArg (fun q => q (Fin.natAdd a i)) h
    simp only [bs_right] at this
    rw [Fin.natAdd_inj] at this
    rw [this]

def IsLast {n : ℕ} (p : Perm (Fin n)) (m : Fin n) : Prop :=
  IsStrongFixed p m ∧ ∀ j, m < j → ¬ IsStrongFixed p j

def pos (m b : ℕ) : Fin (m + 1 + b) := Fin.castAdd b (Fin.natAdd m (0 : Fin 1))

lemma pos_val (m b : ℕ) : (pos m b : ℕ) = m := by simp [pos]

def phi {m b : ℕ} (x : Perm (Fin m) × Perm (Fin b)) : Perm (Fin (m + 1 + b)) := bs (bs x.1 1) x.2

lemma sfix_phi {m b : ℕ} (x : Perm (Fin m) × Perm (Fin b)) :
    sfix (phi x) = sfix x.1 + 1 + sfix x.2 := by
  rw [phi, sfix_bs, sfix_bs, sfix_one]

lemma sfix_zero_iff {n : ℕ} (p : Perm (Fin n)) : sfix p = 0 ↔ ∀ j, ¬ IsStrongFixed p j := by
  rw [sfix, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff, isEmpty_subtype]

lemma isLast_phi {m b : ℕ} (x : Perm (Fin m) × Perm (Fin b)) :
    IsLast (phi x) (pos m b) ↔ sfix x.2 = 0 := by
  rw [sfix_zero_iff, IsLast, phi, pos, sf_left, sf_right]
  have h1 : IsStrongFixed (1 : Perm (Fin 1)) 0 := ⟨fun i hi => by fin_cases i; simp at hi,
    fun i hi => by fin_cases i; simp at hi⟩
  simp only [h1, true_and]
  constructor
  · intro h j hj
    exact h (Fin.natAdd (m + 1) j) (by simp [Fin.lt_def]; omega) ((sf_right _ _ _).2 hj)
  · intro h j hj
    induction j using Fin.addCases with
    | left i =>
      intro _
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hj
      have := i.isLt
      simp at hj; omega
    | right i => rw [sf_right]; exact h i

lemma key (m b k : ℕ) :
    (univ.filter (fun p : Perm (Fin (m + 1 + b)) => sfix p = k + 1 ∧ IsLast p (pos m b))).card
      = T m k * T b 0 := by
  rw [T_eq, T_eq, ← card_product]
  symm
  apply card_bij (fun x _ => phi x)
  · intro x hx
    simp only [mem_product, mem_filter, mem_univ, true_and] at hx ⊢
    rw [sfix_phi, isLast_phi, hx.1, hx.2]
    simp
  · intro x _ y _ hxy
    obtain ⟨h1, h2⟩ := bs_inj hxy
    obtain ⟨h3, -⟩ := bs_inj h1
    exact Prod.ext h3 h2
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨hk, hl⟩ := hp
    have hfix := sf_fixed p _ hl.1
    obtain ⟨ρ, τ, rfl⟩ := split p (fun i => by
      by_cases hi : (i : ℕ) < m
      · have := hl.1.1 (Fin.castAdd b i) (by simp [Fin.lt_def, pos_val, hi])
        simp only [Fin.lt_def, pos_val] at this; omega
      · have : Fin.castAdd b i = pos m b := Fin.ext (by simp [pos_val]; omega)
        rw [this, hfix, pos_val]; omega)
    obtain ⟨σ, ρ', rfl⟩ := split ρ (fun i => by
      have := hl.1.1 (Fin.castAdd b (Fin.castAdd 1 i)) (by simp [Fin.lt_def, pos_val])
      simp only [bs_left, Fin.lt_def, pos_val, Fin.val_castAdd] at this
      exact this)
    have hρ : ρ' = 1 := Subsingleton.elim _ _
    subst hρ
    refine ⟨(σ, τ), ?_, rfl⟩
    have hl' : IsLast (phi (σ, τ)) (pos m b) := hl
    have hk' : sfix (phi (σ, τ)) = k + 1 := hk
    rw [isLast_phi] at hl'
    rw [sfix_phi] at hk'
    simp only [mem_product, mem_filter, mem_univ, true_and] at hl' hk' ⊢
    omega

lemma sfix_le {n : ℕ} (p : Perm (Fin n)) : sfix p ≤ n := by
  rw [sfix, Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_le _).trans (by simp)

lemma T_zero_of_lt {n k : ℕ} (h : n < k) : T n k = 0 := by
  rw [T_eq, card_eq_zero, filter_eq_empty_iff]
  intro p _
  have := sfix_le p
  omega

lemma last_unique {n : ℕ} (p : Perm (Fin n)) (m m' : Fin n) (h : IsLast p m) (h' : IsLast p m') :
    m = m' := by
  rcases lt_trichotomy m m' with hl | he | hg
  · exact absurd h'.1 (h.2 m' hl)
  · exact he
  · exact absurd h.1 (h'.2 m hg)

lemma last_exists {n : ℕ} (p : Perm (Fin n)) (hp : sfix p ≠ 0) : ∃ m, IsLast p m := by
  rw [Ne, sfix_zero_iff] at hp
  push_neg at hp
  have hne : (univ.filter (IsStrongFixed p)).Nonempty := by
    obtain ⟨j, hj⟩ := hp
    exact ⟨j, by simp [hj]⟩
  refine ⟨_, (mem_filter.1 (max'_mem _ hne)).2, fun j hj hsf => ?_⟩
  have := le_max' _ j (mem_filter.2 ⟨mem_univ _, hsf⟩)
  exact absurd hj (not_lt.2 this)

lemma fiber (n k : ℕ) : T n (k + 1) =
    ∑ m : Fin n, (univ.filter (fun p : Perm (Fin n) => sfix p = k + 1 ∧ IsLast p m)).card := by
  rw [T_eq, ← card_biUnion]
  · congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · intro h
      obtain ⟨m, hm⟩ := last_exists p (by omega)
      exact ⟨m, h, hm⟩
    · rintro ⟨_, h, _⟩
      exact h
  · intro x _ y _ hxy
    rw [Function.onFun, disjoint_filter]
    intro p _ h1 h2
    exact hxy (last_unique p x y h1.2 h2.2)

lemma fiber_card (n m k : ℕ) (hm : m < n) :
    (univ.filter (fun p : Perm (Fin n) => sfix p = k + 1 ∧ IsLast p ⟨m, hm⟩)).card
      = T m k * T (n - 1 - m) 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, n = m + 1 + b := ⟨n - 1 - m, by omega⟩
  have : (⟨m, hm⟩ : Fin (m + 1 + b)) = pos m b := Fin.ext (pos_val m b).symm
  rw [this, key]
  congr 2
  omega

lemma recR (n k : ℕ) : T n (k + 1) = ∑ m ∈ range n, T m k * T (n - 1 - m) 0 := by
  rw [fiber, ← Fin.sum_univ_eq_sum_range (fun m => T m k * T (n - 1 - m) 0) n]
  exact Finset.sum_congr rfl (fun m _ => fiber_card n m k m.isLt)

lemma recur (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    T n k = ∑ i ∈ Finset.Icc 1 (n - k + 1), T (n - i) (k - 1) * T (i - 1) 0 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [recR, show n - (k + 1) + 1 = n - k by omega]
  rw [Finset.sum_subset (Finset.Icc_subset_Icc_right (show n - k ≤ n by omega)) (fun i hi hi' => by
    simp at hi hi'
    rw [T_zero_of_lt (by omega), zero_mul])]
  apply Finset.sum_nbij' (fun m => n - m) (fun i => n - i)
  · intro m hm; simp at hm ⊢; omega
  · intro i hi; simp at hi ⊢; omega
  · intro m hm; simp at hm ⊢; omega
  · intro i hi; simp at hi ⊢; omega
  · intro m hm
    simp at hm
    rw [show n - (n - m) = m by omega, show n - m - 1 = n - 1 - m by omega]

lemma rowsum (m : ℕ) : ∑ k ∈ range (m + 1), T m k = m.factorial := by
  simp only [T_eq]
  rw [← card_eq_sum_card_fiberwise (f := sfix) (s := univ) (t := range (m + 1))]
  · simp [Fintype.card_perm]
  · intro p _
    have := sfix_le p
    simp; omega

lemma row0 (n : ℕ) : T n 0 + ∑ m ∈ range n, m.factorial * T (n - 1 - m) 0 = n.factorial := by
  rw [← rowsum n, Finset.sum_range_succ']
  simp only [recR]
  rw [Finset.sum_comm, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  simp at hm
  rw [← Finset.sum_mul, ← rowsum m]
  congr 1
  apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
  intro k _ hk
  simp at hk
  exact T_zero_of_lt (by omega)

lemma row0vals : T 0 0 = 1 ∧ T 1 0 = 0 ∧ T 2 0 = 1 ∧ T 3 0 = 3 ∧ T 4 0 = 14 ∧ T 5 0 = 77 ∧
    T 6 0 = 497 ∧ T 7 0 = 3676 := by
  have h0 := row0 0
  have h1 := row0 1
  have h2 := row0 2
  have h3 := row0 3
  have h4 := row0 4
  have h5 := row0 5
  have h6 := row0 6
  have h7 := row0 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h0 h1 h2 h3 h4 h5 h6 h7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  omega

lemma rec2 (r k : ℕ) : T (r + (k + 1)) (k + 1) = ∑ j ∈ range (r + 1), T (r - j + k) k * T j 0 := by
  rw [recR, ← Finset.sum_range_reflect]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show r + 1 ≤ r + (k + 1) by omega))
    (fun j hj hj' => by
      simp at hj hj'
      rw [T_zero_of_lt (by omega), zero_mul])]
  apply Finset.sum_congr rfl
  intro j hj
  simp at hj
  rw [show r + (k + 1) - 1 - j = r - j + k by omega,
    show r + (k + 1) - 1 - (r - j + k) = j by omega]

lemma polys (k : ℕ) : (T (0 + k) k : ℚ) = 1 ∧ (T (1 + k) k : ℚ) = 0 ∧ (T (2 + k) k : ℚ) = k + 1 ∧
    (T (3 + k) k : ℚ) = 3 * k + 3 ∧
    (T (4 + k) k : ℚ) = (k + 1) * (k + 28) / 2 ∧
    (T (5 + k) k : ℚ) = (k + 1) * (3 * k + 77) ∧
    (T (6 + k) k : ℚ) = (k + 1) * (k ^ 2 + 110 * k + 2982) / 6 ∧
    (T (7 + k) k : ℚ) = (k + 1) * (3 * k ^ 2 + 235 * k + 7352) / 2 := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := row0vals
  induction k with
  | zero => simp [v0, v1, v2, v3, v4, v5, v6, v7]; norm_num
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := ih
    simp only [zero_add] at h0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [rec2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero,
        Nat.sub_self, zero_add, v0, v1, v2, v3, v4, v5, v6, v7]
      push_cast
      simp only [h0, h1, h2, h3, h4, h5, h6, h7]
      ring


end OMA.P_oeis_a145878

theorem OMA.solution : type_of% @OMA.S_oeis_a145878.main :=
  ⟨OMA.P_oeis_a145878.recur, fun k => (OMA.P_oeis_a145878.polys k).2.2.2.1,
    fun k => (OMA.P_oeis_a145878.polys k).2.2.2.2.1, fun k => (OMA.P_oeis_a145878.polys k).2.2.2.2.2.1,
    fun k => (OMA.P_oeis_a145878.polys k).2.2.2.2.2.2.1, fun k => (OMA.P_oeis_a145878.polys k).2.2.2.2.2.2.2⟩
