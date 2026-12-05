import OMAReductions.R_Erdos535_erdos_535_variants_sunflower_strong_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Encode rooted directed tours by Boolean clauses and use signed vertex weights
to realize the clauses in a bipartite independent-set polynomial. -/

noncomputable section

open scoped BigOperators Classical
open Equiv Finset MvPolynomial Filter

namespace OMA.HamiltonianProjection

private abbrev CPoly (α : Type) := MvPolynomial α ℂ

private def bipartiteValue {L R K : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] [CommRing K] (E : L → R → Prop)
    (u : L → Bool → K) (v : R → Bool → K) : K :=
  ∑ b : (L → Bool) × (R → Bool),
    if ∀ x y, E x y → b.1 x = true → b.2 y ≠ true then
      (∏ x, u x (b.1 x)) * ∏ y, v y (b.2 y)
    else 0

/-- Summing a right vertex with weights `1,-1` forces its neighborhood to be hit. -/
private theorem right_cancellation {L R K : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [CommRing K]
    (E : L → R → Prop) (w : L → Bool → K) :
    bipartiteValue E w (fun _ b => if b then -1 else 1) =
    ∑ a : L → Bool, (∏ x, w x (a x)) *
      ∏ y, if ∃ x, E x y ∧ a x = true then 1 else 0 := by
  rw [bipartiteValue, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  let localWeight (y : R) (b : Bool) : K :=
    if b then (if ∃ x, E x y ∧ a x = true then 0 else -1) else 1
  calc
    _ = ∑ b : R → Bool, (∏ x, w x (a x)) * ∏ y, localWeight y (b y) := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : ∀ x y, E x y → a x = true → b y ≠ true
      · rw [if_pos h]
        congr 1
        apply Finset.prod_congr rfl
        intro y _
        cases hy : b y
        · simp [localWeight, hy]
        · have hn : ¬ ∃ x, E x y ∧ a x = true := by
            rintro ⟨x, hx, ha⟩
            exact h x y hx ha hy
          simp [localWeight, hy, hn]
      · rw [if_neg h]
        push Not at h
        obtain ⟨x, y, he, ha, hb⟩ := h
        have hz : localWeight y (b y) = 0 := by
          simp [localWeight, hb, show ∃ z, E z y ∧ a z = true from ⟨x, he, ha⟩]
        rw [Finset.prod_eq_zero (Finset.mem_univ y) hz, mul_zero]
    _ = (∏ x, w x (a x)) * ∏ y, ∑ b : Bool, localWeight y b := by
      rw [Fintype.prod_sum, Finset.mul_sum]
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro y _
      by_cases h : ∃ x, E x y ∧ a x = true <;>
        simp [localWeight, h]

private abbrev Left (ι : Type) := (ι × Bool) ⊕ ι
private abbrev Right (ι κ : Type) := κ ⊕ (ι × Option Bool)

/-- The three right vertices for a variable test the union of its literals, and each
literal separately together with an auxiliary left vertex. -/
private def clauseEdge {ι κ : Type} (lit : κ → ι → Bool → Prop) :
    Left ι → Right ι κ → Prop
  | .inl (i, b), .inl c => lit c i b
  | .inr _, .inl _ => False
  | .inl (i, _), .inr (j, none) => i = j
  | .inr _, .inr (_, none) => False
  | .inl (i, b), .inr (j, some t) => i = j ∧ b = t
  | .inr i, .inr (j, some _) => i = j

private def clauseWeight {ι K : Type} [CommRing K] (w : ι → Bool → K) :
    Left ι → Bool → K
  | .inl (i, b), a => if a then w i b else 1
  | .inr _, a => if a then 1 else -1

private def hitFactor {κ ι K : Type} [CommRing K] (lit : κ → ι → Bool → Prop)
    (a : ι → Bool → Bool) (c : κ) : K :=
  if ∃ i b, lit c i b ∧ a i b = true then 1 else 0

private def pairFactor {K : Type} [CommRing K] (w : Bool → K)
    (a : Bool → Bool) (z : Bool) : K :=
  (if a true then w true else 1) * (if a false then w false else 1) *
    (if a true = true ∨ a false = true then 1 else 0) *
    (if z = true ∨ a true = true then 1 else 0) *
    (if z = true ∨ a false = true then 1 else 0) *
    (if z then 1 else -1)

private theorem pairFactor_sum {K : Type} [CommRing K] (w : Bool → K)
    (a : Bool → Bool) :
    (∑ z : Bool, pairFactor w a z) =
      if a true = a false then 0 else w (a true) := by
  cases ht : a true <;> cases hf : a false <;>
    simp [pairFactor, ht, hf]

private def clauseValue {ι κ K : Type} [Fintype ι] [DecidableEq ι] [CommRing K]
    (lit : κ → ι → Bool → Prop) (w : ι → Bool → K) : K :=
  ∑ a : ι → Bool, if ∀ c, ∃ i b, lit c i b ∧ a i = b then ∏ i, w i (a i) else 0

private theorem weighted_clauses {ι κ K : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [CommRing K]
    (lit : κ → ι → Bool → Prop) (w : ι → Bool → K) :
    bipartiteValue (clauseEdge lit) (clauseWeight w) (fun _ b => if b then -1 else 1) =
      clauseValue lit w := by
  unfold clauseValue
  refine (right_cancellation (clauseEdge lit) (clauseWeight w)).trans ?_
  let e : (Left ι → Bool) ≃ (ι → Bool → Bool) × (ι → Bool) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.curry _ _ _).prodCongr (Equiv.refl _))
  have pack (a : Left ι → Bool) :
      e a = (fun i b => a (.inl (i, b)), fun i => a (.inr i)) := rfl
  have split :
      (∑ a : Left ι → Bool, (∏ x, clauseWeight w x (a x)) *
        ∏ y, (if ∃ x, clauseEdge lit x y ∧ a x = true then 1 else 0 : K)) =
      ∑ az : (ι → Bool → Bool) × (ι → Bool),
        (∏ c, hitFactor lit az.1 c) * ∏ i, pairFactor (w i) (az.1 i) (az.2 i) := by
    apply Fintype.sum_equiv e
    intro a
    rw [pack, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type,
      Fintype.prod_prod_type]
    have hc (c : κ) :
        (∃ x, clauseEdge lit x (.inl c) ∧ a x = true) ↔
          ∃ i b, lit c i b ∧ a (.inl (i, b)) = true := by
      constructor
      · rintro ⟨x | x, hx, ha⟩
        · exact ⟨x.1, x.2, hx, ha⟩
        · exact False.elim hx
      · rintro ⟨i, b, hi, ha⟩
        exact ⟨.inl (i, b), hi, ha⟩
    have hn (i : ι) :
        (∃ x, clauseEdge lit x (.inr (i, none)) ∧ a x = true) ↔
          a (.inl (i, true)) = true ∨ a (.inl (i, false)) = true := by
      constructor
      · rintro ⟨⟨j, b⟩ | j, hj, ha⟩
        · change j = i at hj
          subst j
          cases b
          · exact Or.inr ha
          · exact Or.inl ha
        · exact False.elim hj
      · rintro (h | h)
        · exact ⟨.inl (i, true), rfl, h⟩
        · exact ⟨.inl (i, false), rfl, h⟩
    have hs (i : ι) (b : Bool) :
        (∃ x, clauseEdge lit x (.inr (i, some b)) ∧ a x = true) ↔
          a (.inr i) = true ∨ a (.inl (i, b)) = true := by
      constructor
      · rintro ⟨⟨j, t⟩ | j, h, ha⟩
        · change j = i ∧ t = b at h
          obtain ⟨rfl, rfl⟩ := h
          exact Or.inr ha
        · change j = i at h
          subst j
          exact Or.inl ha
      · rintro (h | h)
        · exact ⟨.inr i, rfl, h⟩
        · exact ⟨.inl (i, b), ⟨rfl, rfl⟩, h⟩
    simp only [Fintype.prod_bool, Fintype.prod_option, hc, hn, hs, hitFactor, pairFactor,
      clauseWeight]
    simp only [Finset.prod_mul_distrib]
    ac_rfl
  rw [split, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Fintype.prod_sum, pairFactor_sum]
  let encode : (ι → Bool) → ι → Bool → Bool := fun a i b => decide (a i = b)
  have he (a : ι → Bool) (i : ι) : encode a i true = a i := by
    cases ha : a i <;> simp [encode, ha]
  have hne (a : ι → Bool) (i : ι) : encode a i true ≠ encode a i false := by
    cases ha : a i <;> simp [encode, ha]
  have hencode (a : ι → Bool) (i : ι) (b : Bool) :
      encode a i b = true ↔ a i = b := by simp [encode]
  let good (a : ι → Bool → Bool) : Prop := ∀ i, a i true ≠ a i false
  let value (a : ι → Bool → Bool) : K :=
    (∏ c, hitFactor lit a c) * ∏ i, if a i true = a i false then 0 else w i (a i true)
  change ∑ a, value a = _
  calc
    _ = ∑ a ∈ Finset.univ.filter good, value a := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : good a
      · rw [if_pos h]
      · rw [if_neg h]
        change ¬ ∀ i, a i true ≠ a i false at h
        push Not at h
        obtain ⟨i, hi⟩ := h
        have hz : (if a i true = a i false then (0 : K) else w i (a i true)) = 0 :=
          if_pos hi
        unfold value
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
    _ = _ := by
      symm
      apply Finset.sum_bij (fun a _ => encode a)
      · intro a _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne a⟩
      · intro a _ b _ h
        funext i
        simpa only [he] using congrFun (congrFun h i) true
      · intro a ha
        have h : good a := (Finset.mem_filter.mp ha).2
        refine ⟨fun i => a i true, Finset.mem_univ _, ?_⟩
        funext i b
        have hi := h i
        cases ht : a i true <;> cases hf : a i false <;> cases b <;> simp_all [encode]
      · intro a _
        have hne' (i : ι) : a i ≠ encode a i false := (he a i) ▸ hne a i
        simp only [value, hitFactor, he, hne', if_false, hencode]
        by_cases h : ∀ c, ∃ i b, lit c i b ∧ a i = b
        · rw [if_pos h, Finset.prod_eq_one (fun c _ => if_pos (h c)), one_mul]
        · rw [if_neg h]
          obtain ⟨c, hc⟩ := not_forall.mp h
          rw [Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc), zero_mul]

private abbrev Step (V : Type) := V × (V × V)
private abbrev Clause (V : Type) := ((V ⊕ V) ⊕ Unit) ⊕ (V × (V × V) × (V × V) × Bool)

private def tourLiteral {j : ℕ} (r : Fin j) : Clause (Fin j) → Step (Fin j) → Bool → Prop
  | .inl (.inl (.inl t)), (q, _, _), s => q = t ∧ s = true
  | .inl (.inl (.inr a)), (_, u, _), s => u = a ∧ s = true
  | .inl (.inr ()), (q, u, _), s => q = r ∧ u = r ∧ s = true
  | .inr (t, e, e', false), i, s =>
      e = e' ∨ (i = (t, e) ∨ i = (t, e')) ∧ s = false
  | .inr (t, e, e', true), i, s =>
      e.2 = e'.1 ∨ (i = (t, e) ∨ i = (finRotate j t, e')) ∧ s = false

private def tourValid {j : ℕ} (r : Fin j) (x : Step (Fin j) → Bool) : Prop :=
  (∃ b, x (r, r, b) = true) ∧
  (∀ t, ∃ e, x (t, e) = true) ∧
  (∀ a, ∃ t b, x (t, a, b) = true) ∧
  (∀ t e e', x (t, e) = true → x (t, e') = true → e = e') ∧
  (∀ t e e', x (t, e) = true → x (finRotate j t, e') = true → e.2 = e'.1)

private theorem pair_clause {ι : Type} (x : ι → Bool) (i j : ι) (P : Prop) :
    (∃ k b, (P ∨ (k = i ∨ k = j) ∧ b = false) ∧ x k = b) ↔
      (x i = true → x j = true → P) := by
  constructor
  · rintro ⟨k, b, h, hkb⟩ hi hj
    rcases h with hp | ⟨rfl | rfl, rfl⟩
    · exact hp
    · simp_all
    · simp_all
  · intro h
    cases hi : x i
    · exact ⟨i, false, Or.inr ⟨Or.inl rfl, rfl⟩, hi⟩
    cases hj : x j
    · exact ⟨j, false, Or.inr ⟨Or.inr rfl, rfl⟩, hj⟩
    exact ⟨i, true, Or.inl (h hi hj), hi⟩

private theorem tour_clauses {j : ℕ} (r : Fin j) (x : Step (Fin j) → Bool) :
    (∀ c, ∃ i b, tourLiteral r c i b ∧ x i = b) ↔ tourValid r x := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨⟨t, a, b⟩, s, hl, hs⟩ := h (.inl (.inr ()))
      change t = r ∧ a = r ∧ s = true at hl
      obtain ⟨rfl, rfl, rfl⟩ := hl
      exact ⟨b, hs⟩
    · intro t
      obtain ⟨⟨q, e⟩, s, hl, hs⟩ := h (.inl (.inl (.inl t)))
      change q = t ∧ s = true at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨e, hs⟩
    · intro a
      obtain ⟨⟨t, u, b⟩, s, hl, hs⟩ := h (.inl (.inl (.inr a)))
      change u = a ∧ s = true at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨t, b, hs⟩
    · intro t e e'
      exact (pair_clause x (t, e) (t, e') (e = e')).mp (h (.inr (t, e, e', false)))
    · intro t e e'
      exact (pair_clause x (t, e) (finRotate j t, e') (e.2 = e'.1)).mp
        (h (.inr (t, e, e', true)))
  · rintro ⟨hr, ht, ha, hu, hc⟩ c
    rcases c with ((((t | a) | _) | ⟨t, e, e', s⟩))
    · obtain ⟨e, he⟩ := ht t
      exact ⟨(t, e), true, ⟨rfl, rfl⟩, he⟩
    · obtain ⟨t, b, h⟩ := ha a
      exact ⟨(t, a, b), true, ⟨rfl, rfl⟩, h⟩
    · obtain ⟨⟨⟩⟩ := ‹Unit›
      obtain ⟨b, h⟩ := hr
      exact ⟨(r, r, b), true, ⟨rfl, rfl, rfl⟩, h⟩
    · cases s
      · exact (pair_clause x (t, e) (t, e') (e = e')).mpr (hu t e e')
      · exact (pair_clause x (t, e) (finRotate j t, e') (e.2 = e'.1)).mpr (hc t e e')

private def rooted {j : ℕ} (r : Fin j) : Finset (Perm (Fin j)) :=
  Finset.univ.filter fun p => p r = r

private def tourCode {j : ℕ} (p : Perm (Fin j)) : Step (Fin j) → Bool :=
  fun i => decide ((p i.1, p (finRotate j i.1)) = i.2)

private theorem tourCode_injective {j : ℕ} : Function.Injective (tourCode (j := j)) := by
  intro p q h
  apply Equiv.ext
  intro t
  have he := congrFun h (t, p t, p (finRotate j t))
  simp [tourCode] at he
  exact he.1.symm

private theorem tourCode_image {j : ℕ} (r : Fin j) (x : Step (Fin j) → Bool) :
    x ∈ (rooted r).image tourCode ↔ tourValid r x := by
  constructor
  · intro hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hpr : p r = r := (Finset.mem_filter.mp hp).2
    refine ⟨⟨p (finRotate j r), by simp [tourCode, hpr]⟩,
      fun t => ⟨(p t, p (finRotate j t)), by simp [tourCode]⟩,
      fun a => ⟨p.symm a, p (finRotate j (p.symm a)), by simp [tourCode]⟩, ?_, ?_⟩
    · intro t e e' he he'
      simpa only [tourCode, decide_eq_true_eq] using
        (of_decide_eq_true he).symm.trans (of_decide_eq_true he')
    · intro t e e' he he'
      have h₁ : (p t, p (finRotate j t)) = e := of_decide_eq_true he
      have h₂ : (p (finRotate j t), p (finRotate j (finRotate j t))) = e' :=
        of_decide_eq_true he'
      rw [← h₁, ← h₂]
  · rintro ⟨hr, ht, ha, hu, hc⟩
    choose ed hed using ht
    let f : Fin j → Fin j := fun t => (ed t).1
    have hf : Function.Surjective f := by
      intro a
      obtain ⟨t, b, h⟩ := ha a
      exact ⟨t, congrArg Prod.fst (hu t _ _ (hed t) h)⟩
    let p : Perm (Fin j) := Equiv.ofBijective f hf.bijective_of_finite
    have he (t : Fin j) : (p t, p (finRotate j t)) = ed t :=
      Prod.ext rfl (hc _ _ _ (hed t) (hed (finRotate j t))).symm
    refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · obtain ⟨b, h⟩ := hr
      exact congrArg Prod.fst (hu r _ _ (hed r) h)
    · funext ⟨t, e⟩
      change decide ((p t, p (finRotate j t)) = e) = x (t, e)
      rw [he]
      by_cases h : x (t, e) = true
      · simp [h, hu t _ _ (hed t) h]
      · have hn : ed t ≠ e := fun h' => h (h' ▸ hed t)
        simp [hn, h]

private def stepWeight {V K : Type} [One K] (W : V × V → K)
    (i : Step V) (b : Bool) : K := if b then W i.2 else 1

private theorem tour_products {j : ℕ} {K : Type} [CommRing K] (r : Fin j)
    (W : Fin j × Fin j → K) :
    clauseValue (tourLiteral r) (stepWeight W) =
      ∑ p ∈ rooted r, ∏ t, W (p t, p (finRotate j t)) := by
  unfold clauseValue
  simp_rw [tour_clauses, ← tourCode_image]
  rw [Fintype.sum_ite_mem, Finset.sum_image tourCode_injective.injOn]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro t _
  simp [stepWeight, tourCode, Finset.prod_ite_eq]

-- The rotation and rooted-ordering argument is from wpc-vp-vs-vnp.R1.H1.
private theorem rot_val (m : ℕ) (i : Fin (m + 1)) :
    ((finRotate (m + 1)) i).val = (i.val + 1) % (m + 1) := by
  by_cases h : i = Fin.last m
  · subst h; simp
  · rw [coe_finRotate_of_ne_last h, Nat.mod_eq_of_lt]
    have := Fin.val_lt_last h
    omega

private theorem rot_pow_val (m t : ℕ) (i : Fin (m + 1)) :
    ((finRotate (m + 1) ^ t) i).val = (i.val + t) % (m + 1) := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih => rw [pow_succ', Perm.mul_apply, rot_val, ih, Nat.mod_add_mod, Nat.add_assoc]

private theorem rot_isCycleOn (m : ℕ) : (finRotate (m + 1)).IsCycleOn Set.univ := by
  refine ⟨(finRotate (m + 1)).bijective.bijOn_univ, fun i _ j _ =>
    ⟨((j.val + (m + 1 - i.val) : ℕ) : ℤ), ?_⟩⟩
  rw [zpow_natCast]
  ext
  rw [rot_pow_val, show i.val + (j.val + (m + 1 - i.val)) = j.val + (m + 1) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private theorem conj_root {m : ℕ} (σ : Perm (Fin (m + 1))) (h0 : σ 0 = 0)
    (k : Fin (m + 1)) :
    ((σ * finRotate (m + 1) * σ⁻¹) ^ k.val) 0 = σ k := by
  have hinv : σ⁻¹ 0 = 0 := by rw [Perm.inv_eq_iff_eq, h0]
  rw [conj_pow, Perm.mul_apply, Perm.mul_apply, hinv]
  congr 1
  ext
  rw [rot_pow_val, Fin.val_zero, zero_add, Nat.mod_eq_of_lt k.isLt]

private theorem rooted_sum (m : ℕ) {K : Type} [CommMonoid K] [AddCommMonoid K]
    (W : Fin (m + 1) × Fin (m + 1) → K) :
    ∑ σ ∈ rooted (0 : Fin (m + 1)), ∏ k, W (σ k, σ (finRotate (m + 1) k)) =
      ∑ π ∈ Finset.univ.filter (fun π : Perm (Fin (m + 1)) => π.IsCycleOn Set.univ),
        ∏ i, W (i, π i) := by
  refine Finset.sum_bij (fun σ _ => σ * finRotate (m + 1) * σ⁻¹) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h := (rot_isCycleOn m).conj (g := σ)
    rwa [Set.image_univ_of_surjective σ.surjective] at h
  · intro σ hσ τ hτ h
    simp only [rooted, Finset.mem_filter, Finset.mem_univ, true_and] at hσ hτ
    ext k
    rw [← conj_root σ hσ k, ← conj_root τ hτ k, h]
  · intro π hπ
    have hc : π.IsCycleOn ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))) := by
      simpa using (Finset.mem_filter.mp hπ).2
    let f : Fin (m + 1) → Fin (m + 1) := fun k => (π ^ k.val) 0
    have hsurj : Function.Surjective f := by
      intro j
      obtain ⟨t, ht, hj⟩ := hc.exists_pow_eq (Finset.mem_univ 0) (Finset.mem_univ j)
      exact ⟨⟨t, by simpa using ht⟩, hj⟩
    let σ : Perm (Fin (m + 1)) := Equiv.ofBijective f hsurj.bijective_of_finite
    have hstep (k : Fin (m + 1)) : σ (finRotate (m + 1) k) = π (σ k) := by
      show (π ^ (finRotate (m + 1) k).val) 0 = π ((π ^ k.val) 0)
      rw [← Perm.mul_apply, ← pow_succ']
      by_cases hk : k = Fin.last m
      · subst hk
        rw [finRotate_last, Fin.val_zero, pow_zero, Fin.val_last]
        have := hc.pow_card_apply (Finset.mem_univ (0 : Fin (m + 1)))
        simpa using this.symm
      · rw [coe_finRotate_of_ne_last hk]
    refine ⟨σ, ?_, ?_⟩
    · simp only [rooted, Finset.mem_filter, Finset.mem_univ, true_and]
      show (π ^ (0 : Fin (m + 1)).val) 0 = 0
      simp
    · refine Equiv.ext fun i => ?_
      obtain ⟨k, rfl⟩ := σ.surjective i
      simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply, hstep]
  · intro σ _
    refine Fintype.prod_equiv σ _ _ fun k => ?_
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]

/-- A substitution by affine polynomials is degree nonincreasing. -/
private theorem degree_aeval {α β : Type} (w : α → CPoly β)
    (hw : ∀ i, (w i).totalDegree ≤ 1) (p : CPoly α) :
    (aeval w p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  change (C (coeff d p) : CPoly β).totalDegree + (d.prod fun i k => w i ^ k).totalDegree ≤
    p.totalDegree
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
    (le_totalDegree hd))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hw i))

-- The homogeneous convolution is from wpc-vp-vs-vnp.R1.H2.R1.H2.R1.H1.
private theorem component_mul {α : Type} (d : ℕ) (p q : CPoly α) :
    homogeneousComponent d (p * q) = ∑ k ∈ range (d + 1),
      homogeneousComponent k p * homogeneousComponent (d - k) q := by
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => homogeneousComponent i p * homogeneousComponent j q) d]
  let _ : GradedAlgebra (homogeneousSubmodule α ℂ) := MvPolynomial.gradedAlgebra
  let A := homogeneousSubmodule α ℂ
  have component (p : CPoly α) (i : ℕ) :
      (DirectSum.decompose A p i : CPoly α) = homogeneousComponent i p :=
    decomposition.decompose'_apply p i
  simp_rw [← component]
  rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply]
  apply Finset.sum_subset
  · intro ij hij
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (Finset.mem_filter.mp hij).2
  · intro ij hsum hout
    have h : ij.1 ∉ (DirectSum.decompose A p).support ∨
        ij.2 ∉ (DirectSum.decompose A q).support := by
      by_contra! hin
      exact hout (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hin,
        Finset.HasAntidiagonal.mem_antidiagonal.mp hsum⟩)
    rcases h with h | h <;> simp [DFinsupp.notMem_support_iff.mp h]

private def Legal {α : Type} {s : ℕ} (g : Fin s → CPoly α) : Prop :=
  ∀ i, ∃ p q, (p.totalDegree ≤ 1 ∨ ∃ a < i, p = g a) ∧
    (q.totalDegree ≤ 1 ∨ ∃ a < i, q = g a) ∧ (g i = p + q ∨ g i = p * q)

private def Available {α : Type} {s : ℕ} (g : Fin s → CPoly α) (p : CPoly α) : Prop :=
  p.totalDegree ≤ 1 ∨ ∃ i, p = g i

private def Extends {α : Type} {s t : ℕ} (g : Fin s → CPoly α) (h : Fin t → CPoly α) : Prop :=
  ∀ p, Available g p → Available h p

private theorem append_gate {α : Type} {s : ℕ} {g : Fin s → CPoly α} (hg : Legal g)
    {p q r : CPoly α} (hp : Available g p) (hq : Available g q) (hr : r = p + q ∨ r = p * q) :
    ∃ h : Fin (s + 1) → CPoly α, Legal h ∧ Extends g h ∧ h (Fin.last s) = r := by
  let h : Fin (s + 1) → CPoly α := Fin.lastCases r g
  have hcast (i : Fin s) : h i.castSucc = g i := Fin.lastCases_castSucc i
  have hlast : h (Fin.last s) = r := Fin.lastCases_last
  have hinput (u : CPoly α) (hu : Available g u) :
      u.totalDegree ≤ 1 ∨ ∃ a < Fin.last s, u = h a := by
    rcases hu with hu | ⟨i, hi⟩
    · exact Or.inl hu
    · exact Or.inr ⟨i.castSucc, Fin.castSucc_lt_last i, hi.trans (hcast i).symm⟩
  refine ⟨h, ?_, ?_, hlast⟩
  · intro i
    induction i using Fin.lastCases with
    | last => exact ⟨p, q, hinput p hp, hinput q hq, hlast ▸ hr⟩
    | cast i =>
      obtain ⟨u, v, hu, hv, huv⟩ := hg i
      have liftInput (w : CPoly α) (hw : w.totalDegree ≤ 1 ∨ ∃ a < i, w = g a) :
          w.totalDegree ≤ 1 ∨ ∃ a < i.castSucc, w = h a := by
        rcases hw with hw | ⟨a, ha, he⟩
        · exact Or.inl hw
        · exact Or.inr ⟨a.castSucc, Fin.castSucc_lt_castSucc_iff.mpr ha, he.trans (hcast a).symm⟩
      exact ⟨u, v, liftInput u hu, liftInput v hv, by rw [hcast]; exact huv⟩
  · intro u hu
    rcases hu with hu | ⟨i, hi⟩
    · exact Or.inl hu
    · exact Or.inr ⟨i.castSucc, hi.trans (hcast i).symm⟩

/-- Process a finite sequence of batches, retaining all outputs from earlier batches. -/
private theorem build_range {α : Type} (B : ℕ → CPoly α → Prop) (m c : ℕ)
    {s : ℕ} {g : Fin s → CPoly α} (hg : Legal g)
    (step : ∀ i < m, ∀ {u : ℕ} (v : Fin u → CPoly α), Legal v → Extends g v →
      (∀ a < i, ∀ p, B a p → Available v p) →
      ∃ (t : ℕ) (h : Fin t → CPoly α), t ≤ u + c ∧ Legal h ∧ Extends v h ∧
        ∀ p, B i p → Available h p) :
    ∃ (t : ℕ) (h : Fin t → CPoly α), t ≤ s + m * c ∧ Legal h ∧ Extends g h ∧
      ∀ a < m, ∀ p, B a p → Available h p := by
  induction m with
  | zero =>
    exact ⟨s, g, by simp, hg, fun _ hp => hp, fun a ha => (Nat.not_lt_zero a ha).elim⟩
  | succ m ih =>
    obtain ⟨t, h, hlen, hh, hgh, hb⟩ := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    obtain ⟨u, v, hvlen, hv, hhv, hm⟩ := step m (Nat.lt_succ_self m) h hh hgh hb
    refine ⟨u, v, ?_, hv, fun p hp => hhv p (hgh p hp), ?_⟩
    · rw [Nat.succ_mul]
      omega
    · intro a ha p hp
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with ha' | rfl
      · exact hhv p (hb a ha' p hp)
      · exact hm p hp

private theorem append_sum_products {α : Type} {s : ℕ} {g : Fin s → CPoly α}
    (hg : Legal g) (u v : ℕ → CPoly α) (k : ℕ)
    (hu : ∀ i < k, Available g (u i)) (hv : ∀ i < k, Available g (v i)) :
    ∃ (t : ℕ) (h : Fin t → CPoly α), t ≤ s + 2 * k ∧ Legal h ∧ Extends g h ∧
      Available h (∑ i ∈ range k, u i * v i) := by
  induction k with
  | zero =>
    exact ⟨s, g, by simp, hg, fun _ hp => hp, Or.inl (by simp)⟩
  | succ k ih =>
    obtain ⟨t, h, hlen, hh, hgh, hsum⟩ :=
      ih (fun i hi => hu i (Nat.lt_succ_of_lt hi)) (fun i hi => hv i (Nat.lt_succ_of_lt hi))
    obtain ⟨h', hh', hext, hprod⟩ :=
      append_gate hh (hgh _ (hu k (Nat.lt_succ_self k))) (hgh _ (hv k (Nat.lt_succ_self k)))
        (Or.inr rfl : u k * v k = u k + v k ∨ u k * v k = u k * v k)
    obtain ⟨h'', hh'', hext', hlast⟩ :=
      append_gate hh' (hext _ hsum) (Or.inr ⟨Fin.last t, hprod.symm⟩)
        (Or.inl rfl : (∑ i ∈ range k, u i * v i) + u k * v k =
          (∑ i ∈ range k, u i * v i) + u k * v k ∨ _)
    refine ⟨t + 1 + 1, h'', by omega, hh'', fun p hp => hext' p (hext p (hgh p hp)), ?_⟩
    rw [Finset.sum_range_succ]
    exact Or.inr ⟨Fin.last (t + 1), hlast.symm⟩

private def componentCost (N : ℕ) : ℕ := (N + 1) * (2 * (N + 1))

private theorem append_components {α β : Type} {s : ℕ} {g : Fin s → CPoly β} (hg : Legal g)
    (F : CPoly α →ₐ[ℂ] CPoly β) (N : ℕ) {p q r : CPoly α}
    (hp : ∀ d ≤ N, Available g (F (homogeneousComponent d p)))
    (hq : ∀ d ≤ N, Available g (F (homogeneousComponent d q)))
    (hr : r = p + q ∨ r = p * q) :
    ∃ (t : ℕ) (h : Fin t → CPoly β), t ≤ s + componentCost N ∧ Legal h ∧ Extends g h ∧
      ∀ d ≤ N, Available h (F (homogeneousComponent d r)) := by
  have step (d : ℕ) (hd : d < N + 1) {u : ℕ} (v : Fin u → CPoly β) (hv : Legal v)
      (he : Extends g v) :
      ∃ (t : ℕ) (h : Fin t → CPoly β), t ≤ u + 2 * (N + 1) ∧ Legal h ∧ Extends v h ∧
        ∀ w, w = F (homogeneousComponent d r) → Available h w := by
    have hpd (i : ℕ) (hi : i ≤ N) : Available v (F (homogeneousComponent i p)) :=
      he _ (hp i hi)
    have hqd (i : ℕ) (hi : i ≤ N) : Available v (F (homogeneousComponent i q)) :=
      he _ (hq i hi)
    rcases hr with rfl | rfl
    · have heq : F (homogeneousComponent d (p + q)) =
          F (homogeneousComponent d p) + F (homogeneousComponent d q) := by
        simp
      obtain ⟨h, hh, hext, heq'⟩ :=
        append_gate hv (hpd d (by omega)) (hqd d (by omega)) (Or.inl heq)
      exact ⟨u + 1, h, by omega, hh, hext, fun w hw =>
        Or.inr ⟨Fin.last u, hw.trans heq'.symm⟩⟩
    · have heq : F (homogeneousComponent d (p * q)) = ∑ i ∈ range (d + 1),
          F (homogeneousComponent i p) * F (homogeneousComponent (d - i) q) := by
        rw [component_mul, map_sum]
        simp only [map_mul]
      obtain ⟨t, h, hlen, hh, hext, hsum⟩ := append_sum_products hv
        (fun i => F (homogeneousComponent i p)) (fun i => F (homogeneousComponent (d - i) q))
        (d + 1) (fun i hi => hpd i (by omega)) (fun i hi => hqd (d - i) (by omega))
      exact ⟨t, h, by omega, hh, hext, fun w hw => (hw.trans heq).symm ▸ hsum⟩
  obtain ⟨t, h, hlen, hh, hext, hd⟩ :=
    build_range (fun d v => v = F (homogeneousComponent d r)) (N+1) (2*(N+1)) hg
      (fun d hd {_} v hv he _ => step d hd v hv he)
  exact ⟨t, h, hlen, hh, hext, fun d hd' => hd d (Nat.lt_succ_of_le hd') _ rfl⟩

/-- Extracting a homogeneous component and then substituting affine weights
requires only a polynomial number of new gates for each original gate. -/
private theorem project_component {α β : Type} {s : ℕ} {g : Fin s → CPoly α} (hg : Legal g)
    (N : ℕ) (w : α → CPoly β) (hw : ∀ a, (w a).totalDegree ≤ 1) (i : Fin s) :
    ∃ (t : ℕ) (h : Fin t → CPoly β), t ≤ s * componentCost N + 1 ∧ Legal h ∧
      ∃ j, h j = aeval w (homogeneousComponent N (g i)) := by
  let F : CPoly α →ₐ[ℂ] CPoly β := aeval w
  let B (a : ℕ) (p : CPoly β) : Prop :=
    ∃ ha : a < s, ∃ d ≤ N, p = F (homogeneousComponent d (g ⟨a, ha⟩))
  let empty : Fin 0 → CPoly β := Fin.elim0
  have he : Legal empty := fun j => j.elim0
  have step (a : ℕ) (ha : a < s) {u : ℕ} (v : Fin u → CPoly β) (hv : Legal v)
      (hprev : ∀ b < a, ∀ p, B b p → Available v p) :
      ∃ (t : ℕ) (h : Fin t → CPoly β), t ≤ u + componentCost N ∧ Legal h ∧ Extends v h ∧
        ∀ p, B a p → Available h p := by
    obtain ⟨p, q, hp, hq, hop⟩ := hg ⟨a, ha⟩
    have operand (p : CPoly α)
        (hp : p.totalDegree ≤ 1 ∨ ∃ b < (⟨a, ha⟩ : Fin s), p = g b) :
        ∀ d ≤ N, Available v (F (homogeneousComponent d p)) := by
      intro d hd
      rcases hp with hp | ⟨b, hb, rfl⟩
      · apply Or.inl
        apply (degree_aeval w hw _).trans
        by_cases h : d ≤ 1
        · exact (homogeneousComponent_isHomogeneous _ _).totalDegree_le.trans h
        · rw [homogeneousComponent_eq_zero d p (by omega : p.totalDegree < d), totalDegree_zero]
          exact Nat.zero_le _
      · exact hprev b.val hb _ ⟨b.isLt, d, hd, rfl⟩
    obtain ⟨t, h, hlen, hh, hext, hall⟩ :=
      append_components hv F N (operand p hp) (operand q hq) hop
    refine ⟨t, h, hlen, hh, hext, ?_⟩
    rintro r ⟨_, d, hd, rfl⟩
    exact hall d hd
  obtain ⟨t, h, hlen, hh, _, hall⟩ :=
    build_range B s (componentCost N) he (fun a ha {_} v hv _ hp => step a ha v hv hp)
  let p := F (homogeneousComponent N (g i))
  have hp : Available h p := hall i.val i.isLt _ ⟨i.isLt, N, le_rfl, rfl⟩
  have hz : Available h (0 : CPoly β) := Or.inl (by simp)
  obtain ⟨h', hh', _, heq⟩ := append_gate hh hp hz (Or.inl (add_zero p).symm)
  exact ⟨t+1, h', by omega, hh', Fin.last t, heq⟩

private def bipoly {m k : ℕ} (E : Fin m → Fin k → Bool) : CPoly ((Fin m ⊕ Fin k) × Bool) :=
  ∑ b : (Fin m → Bool) × (Fin k → Bool),
    if ∀ x y, E x y = true → b.1 x = true → b.2 y ≠ true then
      (∏ x, X (Sum.inl x, b.1 x)) * ∏ y, X (Sum.inr y, b.2 y)
    else 0

private def labeledEdge {L R : Type} {m k : ℕ} (el : L ≃ Fin m) (er : R ≃ Fin k)
    (P : L → R → Prop) (x : Fin m) (y : Fin k) : Bool :=
  decide (P (el.symm x) (er.symm y))

private def labeledWeight {L R β : Type} {m k : ℕ} (el : L ≃ Fin m) (er : R ≃ Fin k)
    (u : L → Bool → CPoly β) (v : R → Bool → CPoly β) :
    (Fin m ⊕ Fin k) × Bool → CPoly β
  | (.inl x, b) => u (el.symm x) b
  | (.inr y, b) => v (er.symm y) b

private theorem eval_bipoly {L R β : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {m k : ℕ} (el : L ≃ Fin m) (er : R ≃ Fin k)
    (P : L → R → Prop) (u : L → Bool → CPoly β) (v : R → Bool → CPoly β) :
    aeval (labeledWeight el er u v) (bipoly (labeledEdge el er P)) =
      bipartiteValue P u v := by
  unfold bipoly bipartiteValue
  simp only [map_sum, apply_ite, map_mul, map_prod, aeval_X, map_zero]
  let e := (el.symm.arrowCongr (Equiv.refl Bool)).prodCongr
    (er.symm.arrowCongr (Equiv.refl Bool))
  apply Fintype.sum_equiv e
  intro b
  have he : e b = (fun x => b.1 (el x), fun y => b.2 (er y)) := rfl
  rw [he]
  have hiff :
      (∀ x y, labeledEdge el er P x y = true → b.1 x = true → b.2 y ≠ true) ↔
      (∀ x y, P x y → b.1 (el x) = true → b.2 (er y) ≠ true) := by
    constructor
    · intro h x y hp
      exact h (el x) (er y) (by simpa [labeledEdge] using hp)
    · intro h x y hp
      simpa using h (el.symm x) (er.symm y) (of_decide_eq_true hp)
  by_cases h : ∀ x y, P x y → b.1 (el x) = true → b.2 (er y) ≠ true
  · rw [if_pos h, if_pos (hiff.mpr h)]
    congr 1
    · exact Fintype.prod_equiv el.symm _ _ fun x => by simp [labeledWeight]
    · exact Fintype.prod_equiv er.symm _ _ fun y => by simp [labeledWeight]
  · rw [if_neg h, if_neg (hiff.not.mpr h)]

private theorem eval_clause_graph {ι κ β : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {m k : ℕ} (el : Left ι ≃ Fin m) (er : Right ι κ ≃ Fin k)
    (lit : κ → ι → Bool → Prop) (w : ι → Bool → CPoly β) :
    aeval (labeledWeight el er (clauseWeight w) (fun _ b => if b then -1 else 1))
      (bipoly (labeledEdge el er (clauseEdge lit))) = clauseValue lit w :=
  (eval_bipoly el er (clauseEdge lit) (clauseWeight w) (fun _ b => if b then -1 else 1)).trans
    (weighted_clauses lit w)

private def vertexCount (j : ℕ) : ℕ := 2 * j ^ 5 + 6 * j ^ 3 + 2 * j + 1

private theorem hamiltonian_as_independent {β : Type} {j : ℕ} (hj : 0 < j)
    (W : Fin j × Fin j → CPoly β) (hW : ∀ e, (W e).totalDegree ≤ 1) :
    ∃ (m k : ℕ) (E : Fin m → Fin k → Bool) (w : (Fin m ⊕ Fin k) × Bool → CPoly β),
      m + k = vertexCount j ∧ (∀ i, (w i).totalDegree ≤ 1) ∧
      aeval w (bipoly E) =
        ∑ p ∈ Finset.univ.filter (fun p : Perm (Fin j) => p.IsCycleOn Set.univ),
          ∏ i, W (i, p i) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let r : Fin (q + 1) := 0
  let el := Fintype.equivFin (Left (Step (Fin (q + 1))))
  let er := Fintype.equivFin (Right (Step (Fin (q + 1))) (Clause (Fin (q + 1))))
  let P := clauseEdge (tourLiteral r)
  let u := clauseWeight (stepWeight W)
  let v : Right (Step (Fin (q + 1))) (Clause (Fin (q + 1))) → Bool → CPoly β :=
    fun _ b => if b then -1 else 1
  refine ⟨_, _, labeledEdge el er P, labeledWeight el er u v, ?_, ?_, ?_⟩
  · simp [vertexCount]
    ring
  · rintro ⟨x | y, b⟩
    · change (clauseWeight (stepWeight W) (el.symm x) b).totalDegree ≤ 1
      rcases el.symm x with ⟨i, t⟩ | i
      · cases b <;> cases t <;> simp [clauseWeight, stepWeight, hW]
      · cases b <;> simp [clauseWeight]
    · change (v (er.symm y) b).totalDegree ≤ 1
      cases b <;> simp [v]
  · exact (eval_clause_graph el er (tourLiteral r) (stepWeight W)).trans
      ((tour_products r W).trans (rooted_sum q W))

private theorem le_vertexCount (j : ℕ) : j ≤ vertexCount j := by
  unfold vertexCount
  omega

private theorem vertexCount_le {j : ℕ} (hj : 1 ≤ j) :
    vertexCount j ≤ 11 * j ^ 5 := by
  have h₃ : j ^ 3 ≤ j ^ 5 := Nat.pow_le_pow_right hj (by decide)
  have h₁ : j ≤ j ^ 5 := by
    simpa using (Nat.pow_le_pow_right hj (by decide : 1 ≤ 5))
  have h₀ : 1 ≤ j ^ 5 := hj.trans h₁
  unfold vertexCount
  omega

private theorem eventual_power_le (a : ℝ) (ha : 0 < a) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k ≤ (2 : ℝ) ^ (n : ℝ) ^ a := by
  let c : ℝ := Real.log 2 / ((k : ℝ) + 1)
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hsmall := (isLittleO_log_rpow_atTop ha).bound hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall, eventually_ge_atTop (1 : ℕ)]
    with n hn hn1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr : 0 ≤ (n : ℝ) ^ a := Real.rpow_nonneg hn0.le _
  have hlog : Real.log (n : ℝ) ≤ c * (n : ℝ) ^ a := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hn)
  have hkc : (k : ℝ) * c ≤ Real.log 2 := by
    dsimp [c]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1), mul_add, mul_one]
    rw [mul_comm (k : ℝ)]
    exact le_add_of_nonneg_right (Real.log_nonneg (by norm_num))
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos (by norm_num : 0 < (2:ℝ))]
  apply Real.exp_le_exp.mpr
  rw [mul_comm (Real.log (n : ℝ))]
  calc
    _ ≤ (k : ℝ) * (c * (n : ℝ) ^ a) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = ((k : ℝ) * c) * (n : ℝ) ^ a := by rw [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hkc hr

private theorem componentCost_le {n D N : ℕ} (hn : 2 ≤ n) (hN : N ≤ n ^ D) :
    componentCost N + 1 ≤ n ^ (2 * D + 4) := by
  have hq : 1 ≤ n ^ D := Nat.one_le_pow _ _ (by omega)
  have hN' : N + 1 ≤ 2 * n ^ D := by omega
  have hq₂ : 1 ≤ (n ^ D) ^ 2 := Nat.one_le_pow _ _ hq
  have h16 : 9 ≤ n ^ 4 := (by decide : 9 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hn 4)
  calc
    _ ≤ (2 * n ^ D) * (2 * (2 * n ^ D)) + 1 := by
      unfold componentCost
      gcongr
    _ = 8 * (n ^ D) ^ 2 + 1 := by ring
    _ ≤ 9 * (n ^ D) ^ 2 := by omega
    _ ≤ (n ^ D) ^ 2 * n ^ 4 := by
      rw [mul_comm 9]
      exact Nat.mul_le_mul_left _ h16
    _ = _ := by rw [← pow_mul, Nat.mul_comm D 2, ← pow_add]

private theorem eventual_size_comparison (ε : ℝ) (hε : 0 < ε) (D : ℕ) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ N ≤ n ^ D, ∀ s : ℕ,
      (s : ℝ) ≤ 2 ^ (N : ℝ) ^ (ε / (2 * (D : ℝ))) →
      ((s * componentCost N + 1 : ℕ) : ℝ) < 2 ^ (n : ℝ) ^ ε := by
  let a := ε / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hinfty : Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventual_power_le a ha (2 * D + 4),
    hinfty.eventually_ge_atTop 3] with n hn hpoly hthree
  intro N hN s hs
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hexp : (N : ℝ) ^ (ε / (2 * (D : ℝ))) ≤ (n : ℝ) ^ a := calc
    _ ≤ ((n : ℝ) ^ D) ^ (ε / (2 * (D : ℝ))) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      congr 1
      dsimp [a]
      field_simp
  have hs' : (s : ℝ) ≤ 2 ^ (n : ℝ) ^ a :=
    hs.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
  have hC : (componentCost N : ℝ) + 1 ≤ (n : ℝ) ^ (2 * D + 4 : ℕ) := by
    exact_mod_cast componentCost_le hn hN
  have hone : (1 : ℝ) ≤ 2 ^ (n : ℝ) ^ a :=
    Real.one_le_rpow (by norm_num) (Real.rpow_nonneg hn0.le _)
  have hstrong : (n : ℝ) ^ a + (n : ℝ) ^ a < (n : ℝ) ^ ε := by
    rw [show ε = a + a by dsimp [a]; ring, Real.rpow_add hn0]
    nlinarith
  calc
    _ = (s : ℝ) * (componentCost N : ℝ) + 1 := by push_cast; rfl
    _ ≤ (2 : ℝ) ^ (n : ℝ) ^ a * ((componentCost N : ℝ) + 1) := by
      rw [mul_add, mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_right hs' (by positivity)) hone
    _ ≤ (2 : ℝ) ^ (n : ℝ) ^ a * (2 : ℝ) ^ (n : ℝ) ^ a :=
      mul_le_mul_of_nonneg_left (hC.trans hpoly) (by positivity)
    _ = 2 ^ ((n : ℝ) ^ a + (n : ℝ) ^ a) := (Real.rpow_add (by norm_num) _ _).symm
    _ < _ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hstrong

private def hamiltonian (j : ℕ) : CPoly (Fin j × Fin j) :=
  ∑ p ∈ Finset.univ.filter (fun p : Perm (Fin j) => p.IsCycleOn Set.univ),
    ∏ i, X (i, p i)

private theorem hamiltonian_degree (j : ℕ) : (hamiltonian j).totalDegree ≤ j := by
  apply totalDegree_finsetSum_le
  intro p _
  exact (totalDegree_finsetProd _ _).trans (by simp)

end OMA.HamiltonianProjection

open OMA.HamiltonianProjection in
set_option maxHeartbeats 1600000 in
theorem OMA.solution :
    OMA.R_Erdos535_erdos_535_variants_sunflower_strong_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos535_erdos_535_variants_sunflower_strong_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3
  rintro ⟨ε, A, b, j, f, hε, _, _, hj, hf, horder, hproj, hlower⟩ hupper
  let D := b * 5 + 1
  let δ := ε / (2 * (D : ℝ))
  have hD : 0 < D := by dsimp [D]; omega
  have hδ : 0 < δ := by
    have : (0 : ℝ) < D := by exact_mod_cast hD
    dsimp [δ]
    positivity
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hupper δ hδ)
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [horder, hlower, eventually_ge_atTop (1 : ℕ),
      eventually_ge_atTop M, eventually_ge_atTop (11 * A ^ 5),
      eventual_size_comparison ε hε D hD] with n hnorder hnlower hn hnM hnA hsize
    have hfn : f n ≠ 0 := by
      intro hz
      let g : Fin 1 → CPoly (Fin n × Bool) := fun _ => 0
      have hg : Legal g := by
        intro i
        exact ⟨0, 0, Or.inl (by simp), Or.inl (by simp), Or.inl (by simp [g])⟩
      have hbad := hnlower 1 g hg ⟨0, by simp [g, hz]⟩
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hone : 1 < (2 : ℝ) ^ (n : ℝ) ^ ε :=
        Real.one_lt_rpow (by norm_num) (Real.rpow_pos_of_pos hn0 _)
      exact hone.not_ge (by simpa using hbad)
    obtain ⟨p, hp⟩ := hproj n
    let W (e : Fin (j n) × Fin (j n)) : CPoly (Fin n × Bool) := Sum.elim X C (p e)
    have hW (e) : (W e).totalDegree ≤ 1 := by
      cases he : p e <;> simp [W, he]
    change f n = aeval W (hamiltonian (j n)) at hp
    have hnj : n ≤ j n := by
      have h := (degree_aeval W hW (hamiltonian (j n))).trans (hamiltonian_degree (j n))
      rwa [← hp, (hf n).totalDegree hfn] at h
    obtain ⟨m, k, E, w, hmk, hw, hgraph⟩ :=
      hamiltonian_as_independent (by have := hj n; omega) W hW
    have hN : m + k ≤ n ^ D := calc
      _ = vertexCount (j n) := hmk
      _ ≤ 11 * (j n) ^ 5 := vertexCount_le (by have := hj n; omega)
      _ ≤ 11 * (A * n ^ b) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnorder 5)
      _ = (11 * A ^ 5) * n ^ (b * 5) := by rw [mul_pow, pow_mul, mul_assoc]
      _ ≤ n ^ D := by
        dsimp [D]
        rw [pow_succ n (b * 5), mul_comm (n ^ (b * 5)) n]
        exact Nat.mul_le_mul_right _ hnA
    have hMmk : M ≤ m + k := by
      rw [hmk]
      exact hnM.trans (hnj.trans (le_vertexCount _))
    obtain ⟨s, g, hs, hg, i, hi⟩ := hM (m + k) hMmk m k E rfl
    change homogeneousComponent (m + k) (g i) = bipoly E at hi
    obtain ⟨t, v, ht, hv, a, ha⟩ := project_component hg (m + k) w hw i
    have hav : v a = f n := by
      rw [ha, hi, hgraph, hp]
      simp only [hamiltonian, map_sum, map_prod, aeval_X]
    have hlow := hnlower t v hv ⟨a, by
      rw [hav]
      exact homogeneousComponent_eq_self (hf n)⟩
    exact (hsize (m + k) hN s hs).not_ge (hlow.trans (by exact_mod_cast ht))
  exact hfalse.exists.choose_spec
