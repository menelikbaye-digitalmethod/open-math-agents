import OMAReductions.R_arxiv_1811_10503_R2_H1_R1
import Mathlib

-- Reduction arxiv-1811.10503.R2.H1.R1.H3.R1 of step arxiv-1811.10503.R2.H1.R1.H3 (Sun, Conjecture 4.1, n = 7)
-- Credit: @ethduke

/-!
# Step H3 of arxiv-1811.10503.R2.H1.R1 (n = 7): what is left is one class of order in [17, 7 ^ 6)

Setting of the target `H3` of arxiv-1811.10503.R2.H1.R1 (that reduction is by another
contributor): `G` a finite commutative group with no element of order in `[2, 8]`, `A ⊆ G` with
`|A| = 7` fully blocked (`b ^ 7 = a ^ k` with `a ∈ A`, `a ≠ b`, `1 ≤ k < 7` for every `b ∈ A`).
The *class* of `x ∈ A` is the set of `y ∈ A` with `zpowers y = zpowers x`. A relation
`x ^ r = y ^ s` with `1 ≤ r, s ≤ 7` only happens inside one class (`collide` of
arxiv-1811.10503.R2), so in particular a blocked `b` has a partner `a ≠ b` in its own class.

Proved here:
* **Several classes.** No class is a singleton (the partner of a blocked element lies in its class),
  so with at least two classes and `|A| = 7` every class has at most 5 elements, and Theorem B for
  classes of size at most 5 (`thmB5`, exponents dealt out class by class from `[1, 7]`) numbers `A`.
* **One class of order `m ≥ 7 ^ 6`.** Theorem T1 (`t1`): the blocking map is one 7-cycle and its
  orbit order (shifted after a multiplier `k ≠ 1`, or with the first two swapped if all `k = 1`)
  is a good numbering.
* **One class of order `m < 17`.** No element of `A` is `1`, so `m ≥ 9`, and `m` has no prime factor
  below 11, so `m = 11` or `m = 13`. Write `a = a0 ^ ε a` with `ε a < m` for a fixed `a0 ∈ A`; the
  exponents form a 7-set of nonzero residues containing `ε a0 = 1` (84 such sets for 11, 462 for 13).
  The lemma `cert` (one `decide +kernel`, a depth-first search with pruning) gives residues
  `x1, …, x7` of the set, pairwise distinct, with `x1 * 1, …, x7 * 7` pairwise distinct modulo `m`;
  then `i ↦ a0 ^ x (i + 1)` is the numbering (`small`).

Code copied from our own reductions (credit @ethduke; the parent and Mathlib are the only allowed
dependencies): Theorem B for classes of size at most 5 with the replay of the CC_5 certificate
(`cc5K`, `cc5_abs`, `cc5`, `arr5`, `classGood5`, `thmB5`) from arxiv-1811.10503.R2.H2.R1.H2.R1; the
helpers it uses (`cnt`, `arr3`, `arr4`, `k3`, `k4`, `good2`, `sym4`, `classGood`, `chooseE`, `toFin`,
`lemL`, `enum`, `good_of_arr`, …) from arxiv-1811.10503.R2.H2.R1; Theorem T1 (`t1`, with `lem0`,
`Kbound`, `Kcop`, `numb`) from arxiv-1811.10503.R2.H2.R1.H1.R1.

What remains (the two hypotheses; `A` is a single class, all its elements have order `m`):
* `H1`: `17 ≤ m < 49` (then `m` is one of the primes 17, 19, 23, 29, 31, 37, 41, 43, 47).
* `H2`: `49 ≤ m < 7 ^ 6`.
-/

namespace OMA.R_arxiv_1811_10503_R2_H1_R1_H3_R1

def H1 : Prop := ∀ (G : Type) [CommGroup G] [Finite G],
  (∀ g : G, orderOf g ∉ Finset.Icc 2 (7 + 1)) → ∀ A : Finset G, A.card = 7 →
  (∀ b ∈ A, ∃ a ∈ A, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < 7 ∧ b ^ 7 = a ^ k) →
  (∀ a ∈ A, ∀ b ∈ A, Subgroup.zpowers a = Subgroup.zpowers b) →
  (∀ a ∈ A, 17 ≤ orderOf a ∧ orderOf a < 49) →
  ∃ a : Fin 7 → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
    Function.Injective (fun i : Fin 7 => a i ^ (i.val + 1))

def H2 : Prop := ∀ (G : Type) [CommGroup G] [Finite G],
  (∀ g : G, orderOf g ∉ Finset.Icc 2 (7 + 1)) → ∀ A : Finset G, A.card = 7 →
  (∀ b ∈ A, ∃ a ∈ A, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < 7 ∧ b ^ 7 = a ^ k) →
  (∀ a ∈ A, ∀ b ∈ A, Subgroup.zpowers a = Subgroup.zpowers b) →
  (∀ a ∈ A, 49 ≤ orderOf a ∧ orderOf a < 7 ^ 6) →
  ∃ a : Fin 7 → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
    Function.Injective (fun i : Fin 7 => a i ^ (i.val + 1))

/-! ## Helpers copied from arxiv-1811.10503.R2.H2.R1 -/

/-! ## Arrays: kill counting for 3 x 3 and 4 x 4 tables -/

set_option maxHeartbeats 4000000 in
lemma k3 : ∀ p : Fin 3 → Option (Fin 3), (∀ i j, p i ≠ none → p i = p j → i = j) →
    2 * (Finset.univ.filter (fun σ : Fin 3 → Fin 3 => (∀ i j, σ i = σ j → i = j) ∧
      2 ≤ (Finset.univ.filter (fun i => p i = some (σ i))).card)).card ≤
      (Finset.univ.filter (fun i => p i ≠ none)).card := by
  decide +kernel

set_option maxHeartbeats 40000000 in
lemma k4 : ∀ p : Fin 4 → Option (Fin 4), (∀ i j, p i ≠ none → p i = p j → i = j) →
    3 * (Finset.univ.filter (fun σ : Fin 4 → Fin 4 => (∀ i j, σ i = σ j → i = j) ∧
      2 ≤ (Finset.univ.filter (fun i => p i = some (σ i))).card)).card ≤
      4 * (Finset.univ.filter (fun i => p i ≠ none)).card +
      (if (Finset.univ.filter (fun i => p i ≠ none)).card = 4 then 5 else 0) := by
  decide +kernel

lemma perms3 : (Finset.univ.filter (fun σ : Fin 3 → Fin 3 => ∀ i j, σ i = σ j → i = j)).card = 6 := by
  decide +kernel

lemma perms4 : (Finset.univ.filter (fun σ : Fin 4 → Fin 4 => ∀ i j, σ i = σ j → i = j)).card = 24 := by
  decide +kernel

lemma rho4 : ∀ ρ : Fin 4 → Fin 4, (∀ i j, ρ i = ρ j → i = j) → (∀ j, ρ j ≠ j) →
    ∀ j, ρ (ρ j) = j ∨ ρ (ρ (ρ (ρ j))) = j := by
  decide +kernel

/-- The counting frame for an `s × s` array with distinct entries in rows and columns
in which every transversal repeats a symbol. -/
lemma cnt {X : Type} [DecidableEq X] (s : ℕ) (T : Fin s → Fin s → X)
    (hrow : ∀ i j j', T i j = T i j' → j = j') (hcol : ∀ i i' j, T i j = T i' j → i = i')
    (hbad : ∀ σ : Fin s → Fin s, (∀ i j, σ i = σ j → i = j) →
      ∃ i j, T i (σ i) = T j (σ j) ∧ i ≠ j) :
    ∃ p : X → Fin s → Option (Fin s), (∀ x i j, p x i ≠ none → p x i = p x j → i = j) ∧
      (Finset.univ.filter (fun σ : Fin s → Fin s => ∀ i j, σ i = σ j → i = j)).card ≤
        ∑ x ∈ Finset.univ.image (fun c : Fin s × Fin s => T c.1 c.2),
          (Finset.univ.filter (fun σ : Fin s → Fin s => (∀ i j, σ i = σ j → i = j) ∧
            2 ≤ (Finset.univ.filter (fun i => p x i = some (σ i))).card)).card ∧
      ∑ x ∈ Finset.univ.image (fun c : Fin s × Fin s => T c.1 c.2),
          (Finset.univ.filter (fun i => p x i ≠ none)).card = s * s ∧
      ∀ x, (Finset.univ.filter (fun i => p x i ≠ none)).card = s → ∀ i, ∃ j, T i j = x := by
  classical
  let p : X → Fin s → Option (Fin s) := fun x i =>
    if h : ∃ j, T i j = x then some (Classical.choose h) else none
  have hp : ∀ x i j, p x i = some j ↔ T i j = x := by
    intro x i j
    constructor
    · intro h
      simp only [p] at h
      split_ifs at h with h'
      · rw [← Option.some_inj.mp h]
        exact Classical.choose_spec h'
    · intro h
      have h' : ∃ j, T i j = x := ⟨j, h⟩
      simp only [p, dif_pos h']
      congr 1
      exact hrow i _ _ ((Classical.choose_spec h').trans h.symm)
  have hpn : ∀ x i, p x i ≠ none ↔ ∃ j, T i j = x := by
    intro x i
    rw [Option.ne_none_iff_exists']
    simp only [hp]
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro x i j hi hij
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hi
    have hj : p x j = some c := hij ▸ hc
    exact hcol i j c (((hp x i c).mp hc).trans ((hp x j c).mp hj).symm)
  · apply le_trans _ (Finset.card_biUnion_le)
    apply Finset.card_le_card
    intro σ hσ
    have hσ' := (Finset.mem_filter.mp hσ).2
    obtain ⟨i, j, hij, hne⟩ := hbad σ hσ'
    rw [Finset.mem_biUnion]
    refine ⟨T i (σ i), Finset.mem_image.mpr ⟨(i, σ i), Finset.mem_univ _, rfl⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hσ', ?_⟩
    have hsub : ({i, j} : Finset (Fin s)) ⊆
        Finset.univ.filter (fun k => p (T i (σ i)) k = some (σ k)) := by
      intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_filter, hp]
      rcases hk with rfl | rfl
      · exact ⟨Finset.mem_univ _, rfl⟩
      · exact ⟨Finset.mem_univ _, hij.symm⟩
    calc 2 = ({i, j} : Finset (Fin s)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  · simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hrow' : ∀ i : Fin s, (∑ x ∈ Finset.univ.image (fun c : Fin s × Fin s => T c.1 c.2),
        if p x i ≠ none then 1 else 0) = s := by
      intro i
      rw [← Finset.card_filter]
      have heq : (Finset.univ.image (fun c : Fin s × Fin s => T c.1 c.2)).filter
          (fun x => p x i ≠ none) = Finset.univ.image (T i) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, hpn]
        constructor
        · rintro ⟨-, h⟩
          exact h
        · rintro ⟨j, hj⟩
          exact ⟨⟨(i, j), hj⟩, ⟨j, hj⟩⟩
      rw [heq, Finset.card_image_of_injective _ (fun j j' h => hrow i j j' h)]
      simp
    rw [Finset.sum_congr rfl (fun i _ => hrow' i)]
    simp
  · intro x hx i
    have huniv : Finset.univ.filter (fun i => p x i ≠ none) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hx]; simp)
    have hi : i ∈ Finset.univ.filter (fun i => p x i ≠ none) := by
      rw [huniv]
      exact Finset.mem_univ i
    exact (hpn x i).mp (Finset.mem_filter.mp hi).2

lemma arr3 {X : Type} [DecidableEq X] (T : Fin 3 → Fin 3 → X)
    (hrow : ∀ i j j', T i j = T i j' → j = j') (hcol : ∀ i i' j, T i j = T i' j → i = i') :
    ∃ σ : Fin 3 → Fin 3, (∀ i j, σ i = σ j → i = j) ∧
      ∀ i j, T i (σ i) = T j (σ j) → i = j := by
  by_contra hcon
  have hbad : ∀ σ : Fin 3 → Fin 3, (∀ i j, σ i = σ j → i = j) →
      ∃ i j, T i (σ i) = T j (σ j) ∧ i ≠ j := by
    intro σ hσ
    by_contra h
    push Not at h
    exact hcon ⟨σ, hσ, fun i j hij => h i j hij⟩
  obtain ⟨p, hpinj, h1, h2, -⟩ := cnt 3 T hrow hcol hbad
  rw [perms3] at h1
  have h3 : ∑ x ∈ Finset.univ.image (fun c : Fin 3 × Fin 3 => T c.1 c.2),
      2 * (Finset.univ.filter (fun σ : Fin 3 → Fin 3 => (∀ i j, σ i = σ j → i = j) ∧
            2 ≤ (Finset.univ.filter (fun i => p x i = some (σ i))).card)).card ≤
      ∑ x ∈ Finset.univ.image (fun c : Fin 3 × Fin 3 => T c.1 c.2),
          (Finset.univ.filter (fun i => p x i ≠ none)).card :=
    Finset.sum_le_sum (fun x _ => k3 (p x) (hpinj x))
  rw [← Finset.mul_sum, h2] at h3
  omega

lemma arr4 {X : Type} [DecidableEq X] (T : Fin 4 → Fin 4 → X)
    (hrow : ∀ i j j', T i j = T i j' → j = j') (hcol : ∀ i i' j, T i j = T i' j → i = i')
    (hbad : ∀ σ : Fin 4 → Fin 4, (∀ i j, σ i = σ j → i = j) →
      ∃ i j, T i (σ i) = T j (σ j) ∧ i ≠ j) :
    ∃ x y, x ≠ y ∧ (∀ i, ∃ j, T i j = x) ∧ (∀ i, ∃ j, T i j = y) := by
  obtain ⟨p, hpinj, h1, h2, h4⟩ := cnt 4 T hrow hcol hbad
  rw [perms4] at h1
  set S := Finset.univ.image (fun c : Fin 4 × Fin 4 => T c.1 c.2)
  have h3 : ∑ x ∈ S,
      3 * (Finset.univ.filter (fun σ : Fin 4 → Fin 4 => (∀ i j, σ i = σ j → i = j) ∧
            2 ≤ (Finset.univ.filter (fun i => p x i = some (σ i))).card)).card ≤
      ∑ x ∈ S, (4 * (Finset.univ.filter (fun i => p x i ≠ none)).card +
        (if (Finset.univ.filter (fun i => p x i ≠ none)).card = 4 then 5 else 0)) :=
    Finset.sum_le_sum (fun x _ => k4 (p x) (hpinj x))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, h2, Finset.sum_ite,
    Finset.sum_const_zero, Finset.sum_const, smul_eq_mul] at h3
  set F := S.filter (fun x => (Finset.univ.filter (fun i => p x i ≠ none)).card = 4)
  have hF : 1 < F.card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hF
  exact ⟨x, y, hxy, h4 x (Finset.mem_filter.mp hx).2, h4 y (Finset.mem_filter.mp hy).2⟩

/-! ## Group side: one class at a time -/

/-- A nontrivial element has order at least `n + 2`. -/
lemma ord_ge {G : Type} [Group G] [Finite G] {n : ℕ}
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) {x : G} (hx : x ≠ 1) :
    n + 2 ≤ orderOf x := by
  have h0 := orderOf_pos x
  have h1 : orderOf x ≠ 1 := fun h => hx (orderOf_eq_one_iff.mp h)
  have h2 := hG x
  rw [Finset.mem_Icc] at h2
  omega

/-- Rows of the power table are injective. -/
lemma pow_inj_exp {G : Type} [Group G] [Finite G] {n : ℕ}
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) {x : G} (hx : x ≠ 1)
    {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (h : x ^ a = x ^ b) : a = b := by
  have hm := ord_ge hG hx
  have h' := pow_eq_pow_iff_modEq.mp h
  unfold Nat.ModEq at h'
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'

/-- Columns of the power table are injective. -/
lemma pow_inj_base {G : Type} [CommGroup G] [Finite G] {n : ℕ}
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) {u v : G} {a : ℕ} (ha1 : 1 ≤ a)
    (ha : a ≤ n) (h : u ^ a = v ^ a) : u = v := by
  have h1 : (u / v) ^ a = 1 := by rw [div_pow, h, div_self']
  have h2 := orderOf_dvd_of_pow_eq_one h1
  have h3 := Nat.le_of_dvd (by omega) h2
  have h4 := orderOf_pos (u / v)
  have h5 := hG (u / v)
  rw [Finset.mem_Icc] at h5
  have h6 : orderOf (u / v) = 1 := by omega
  exact div_eq_one.mp (orderOf_eq_one_iff.mp h6)

lemma lemL_lt {G : Type} [Group G] [Finite G] {n : ℕ}
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) {g : G} (hg : g ≠ 1) {e e' : ℕ}
    (he : 1 ≤ e) (hlt : e < e') (hen' : e' ≤ n)
    (h : e' * e' ≡ e * e [MOD orderOf g]) : e + e' = orderOf g := by
  have hm := ord_ge hG hg
  have hle : e * e ≤ e' * e' := Nat.mul_self_le_mul_self hlt.le
  have hd : orderOf g ∣ e' * e' - e * e := (Nat.modEq_iff_dvd' hle).mp h.symm
  rw [Nat.mul_self_sub_mul_self_eq] at hd
  have hcop : (e' - e).Coprime (orderOf g) :=
    OMA.R_arxiv_1811_10503_R2.coprime_of_noSmall hG g (orderOf_pos g).ne' (by omega) (by omega)
  have hd2 : orderOf g ∣ e' + e := Nat.Coprime.dvd_of_dvd_mul_right hcop.symm hd
  have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd2 (by omega)
  omega

/-- Lemma L: two distinct exponents with equal squares modulo the order add up to the order. -/
lemma lemL {G : Type} [Group G] [Finite G] {n : ℕ}
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) {g : G} (hg : g ≠ 1) {e e' : ℕ}
    (he : 1 ≤ e) (hen : e ≤ n) (he' : 1 ≤ e') (hen' : e' ≤ n) (hne : e ≠ e')
    (h : e' * e' ≡ e * e [MOD orderOf g]) : e + e' = orderOf g := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact lemL_lt hG hg he hlt hen' h
  · have := lemL_lt hG hg he' hlt hen h.symm
    omega

lemma sq_step {m a b c : ℕ} (h1 : b ≡ a * c [MOD m]) (h2 : a ≡ b * c [MOD m]) :
    b * b ≡ a * a [MOD m] := by
  calc b * b ≡ a * c * b [MOD m] := h1.mul_right b
    _ = a * (b * c) := by ring
    _ ≡ a * a [MOD m] := h2.symm.mul_left a

lemma pair_good {G : Type} [Group G] [DecidableEq G] {u v : G} (huv : u ≠ v) {a b : ℕ} (hab : a ≠ b)
    (h : u ^ a ≠ v ^ b) :
    ∃ f : G → ℕ, (∀ c ∈ ({u, v} : Finset G), f c ∈ ({a, b} : Finset ℕ)) ∧
      Set.InjOn f (({u, v} : Finset G) : Set G) ∧
      Set.InjOn (fun c => c ^ f c) (({u, v} : Finset G) : Set G) := by
  classical
  have hvu : v ≠ u := huv.symm
  refine ⟨fun c => if c = u then a else b, ?_, ?_, ?_⟩
  · intro c hc
    by_cases hcu : c = u
    · simp [hcu]
    · simp [hcu]
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · simp [hvu] at hxy
      exact absurd hxy hab
    · simp [hvu] at hxy
      exact absurd hxy.symm hab
    · rfl
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · simp [hvu] at hxy
      exact absurd hxy h
    · simp [hvu] at hxy
      exact absurd hxy.symm h
    · rfl

/-- Size-2 classes (R2). -/
lemma good2 {G : Type} [CommGroup G] [Finite G] [DecidableEq G] {n : ℕ}
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) {u v : G} (huv : u ≠ v) (hu : u ≠ 1)
    {a b : ℕ} (hab : a ≠ b) (ha1 : 1 ≤ a) (ha : a ≤ n) (hb1 : 1 ≤ b) (hb : b ≤ n)
    (hsym : a + b ≠ orderOf u) :
    ∃ f : G → ℕ, (∀ c ∈ ({u, v} : Finset G), f c ∈ ({a, b} : Finset ℕ)) ∧
      Set.InjOn f (({u, v} : Finset G) : Set G) ∧
      Set.InjOn (fun c => c ^ f c) (({u, v} : Finset G) : Set G) := by
  by_cases h1 : u ^ a = v ^ b
  · by_cases h2 : u ^ b = v ^ a
    · exfalso
      have h3 : u ^ (a * a) = u ^ (b * b) := by
        calc u ^ (a * a) = (u ^ a) ^ a := pow_mul u a a
          _ = (v ^ b) ^ a := by rw [h1]
          _ = (v ^ a) ^ b := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ = (u ^ b) ^ b := by rw [h2]
          _ = u ^ (b * b) := (pow_mul u b b).symm
      have h4 := pow_eq_pow_iff_modEq.mp h3
      have h5 := lemL hG hu hb1 hb ha1 ha (Ne.symm hab) h4
      exact hsym (by omega)
    · obtain ⟨f, h1', h2', h3'⟩ := pair_good huv (Ne.symm hab) h2
      refine ⟨f, fun c hc => ?_, h2', h3'⟩
      rw [Finset.pair_comm]
      exact h1' c hc
  · exact pair_good huv hab h1

/-- Enumerate a finset of size `s` by `Fin s`. -/
lemma enum {α : Type} (C : Finset α) {s : ℕ} (h : C.card = s) :
    ∃ u : Fin s → α, Function.Injective u ∧ (∀ i, u i ∈ C) ∧ ∀ c ∈ C, ∃ i, u i = c := by
  refine ⟨fun i => ((C.equivFinOfCardEq h).symm i : α), ?_, ?_, ?_⟩
  · intro i j hij
    exact (C.equivFinOfCardEq h).symm.injective (Subtype.val_injective hij)
  · intro i
    exact ((C.equivFinOfCardEq h).symm i).2
  · intro c hc
    exact ⟨C.equivFinOfCardEq h ⟨c, hc⟩, by simp⟩

/-- A rainbow transversal of the power table gives the exponents of a class. -/
lemma good_of_arr {G : Type} [Group G] {s : ℕ} (C : Finset G) (E : Finset ℕ) (u : Fin s → G)
    (hCu : ∀ c ∈ C, ∃ i, u i = c) (e : Fin s → ℕ)
    (heE : ∀ i, e i ∈ E) (he : Function.Injective e) (σ : Fin s → Fin s)
    (hσ : ∀ i j, σ i = σ j → i = j) (hT : ∀ i j, u i ^ e (σ i) = u j ^ e (σ j) → i = j) :
    ∃ f : G → ℕ, (∀ c ∈ C, f c ∈ E) ∧ Set.InjOn f C ∧ Set.InjOn (fun c => c ^ f c) C := by
  classical
  let f : G → ℕ := fun c => if h : ∃ i, u i = c then e (σ (Classical.choose h)) else 0
  have hf : ∀ c ∈ C, ∃ i, u i = c ∧ f c = e (σ i) := by
    intro c hc
    have h := hCu c hc
    exact ⟨Classical.choose h, Classical.choose_spec h, by simp only [f, dif_pos h]⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, -, hi⟩ := hf c hc
    rw [hi]
    exact heE _
  · intro c hc c' hc' hcc
    obtain ⟨i, rfl, hi⟩ := hf c hc
    obtain ⟨i', rfl, hi'⟩ := hf c' hc'
    rw [hi, hi'] at hcc
    rw [hσ i i' (he hcc)]
  · intro c hc c' hc' hcc
    obtain ⟨i, rfl, hi⟩ := hf c hc
    obtain ⟨i', rfl, hi'⟩ := hf c' hc'
    simp only [hi, hi'] at hcc
    rw [hT i i' hcc]

/-- Two symbols filling every row of a 4 x 4 power table force the exponent set to be
symmetric: every exponent has a partner adding up to the order. -/
lemma sym4 {G : Type} [CommGroup G] [Finite G] {n : ℕ}
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) (u : Fin 4 → G) (e : Fin 4 → ℕ)
    (he1 : ∀ j, 1 ≤ e j) (hen : ∀ j, e j ≤ n) (heinj : Function.Injective e)
    (hu : Function.Injective u) (hu1 : ∀ i, u i ≠ 1)
    (hz : ∀ i, Subgroup.zpowers (u i) = Subgroup.zpowers (u 0))
    (x y : G) (hxy : x ≠ y) (hx : ∀ i, ∃ j, u i ^ e j = x) (hy : ∀ i, ∃ j, u i ^ e j = y) :
    ∀ j, ∃ j', e j + e j' = orderOf (u 0) := by
  have hrow : ∀ i j j', u i ^ e j = u i ^ e j' → j = j' := fun i j j' h =>
    heinj (pow_inj_exp hG (hu1 i) (hen j) (hen j') h)
  have hcol : ∀ i i' j, u i ^ e j = u i' ^ e j → i = i' := fun i i' j h =>
    hu (pow_inj_base hG (he1 j) (hen j) h)
  have hord : ∀ i, orderOf (u i) = orderOf (u 0) := by
    intro i
    rw [← Nat.card_zpowers, ← Nat.card_zpowers, hz i]
  obtain ⟨j0, hj0⟩ := hx 0
  obtain ⟨j1, hj1⟩ := hy 0
  have hzx : Subgroup.zpowers x = Subgroup.zpowers (u 0) := by
    rw [← hj0]
    exact OMA.R_arxiv_1811_10503_R2.zpowers_pow_eq hG (u 0) (orderOf_pos _).ne' (he1 j0) (hen j0)
  have hyx : y ∈ Subgroup.zpowers x := by
    rw [hzx, ← hj1]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  obtain ⟨r, hr⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hyx)
  choose α hα using hx
  have hαinj : Function.Injective α := fun i i' h =>
    hcol i i' (α i) (by rw [hα i, h, hα i'])
  choose a ha using Finite.injective_iff_surjective.mp hαinj
  have hax : ∀ j, u (a j) ^ e j = x := fun j => by
    have := hα (a j)
    rwa [ha j] at this
  choose β hβ using hy
  have hρinj : ∀ j j', β (a j) = β (a j') → j = j' := by
    intro j j' h
    have h1 : a j = a j' := hcol (a j) (a j') (β (a j)) (by rw [hβ (a j), h, hβ (a j')])
    exact hrow (a j) j j' (by rw [hax j, h1, hax j'])
  have hρfp : ∀ j, β (a j) ≠ j := by
    intro j h
    apply hxy
    rw [← hax j, ← hβ (a j), h]
  have hρmod : ∀ j, e (β (a j)) ≡ e j * r [MOD orderOf (u 0)] := by
    intro j
    rw [← hord (a j)]
    apply pow_eq_pow_iff_modEq.mp
    rw [hβ (a j), pow_mul, hax j, hr]
  have hA : ∀ k, e (β (a (β (a k)))) ≡ e k * (r * r) [MOD orderOf (u 0)] := by
    intro k
    calc e (β (a (β (a k)))) ≡ e (β (a k)) * r [MOD orderOf (u 0)] := hρmod (β (a k))
      _ ≡ e k * r * r [MOD orderOf (u 0)] := (hρmod k).mul_right r
      _ = e k * (r * r) := by ring
  intro j
  by_cases h2 : β (a (β (a j))) = j
  · refine ⟨β (a j), ?_⟩
    have hne : e j ≠ e (β (a j)) := fun h => hρfp j (heinj h).symm
    apply lemL hG (hu1 0) (he1 j) (hen j) (he1 _) (hen _) hne
    apply sq_step (hρmod j)
    have := hρmod (β (a j))
    rwa [h2] at this
  · rcases rho4 (fun k => β (a k)) hρinj hρfp j with h2' | h4
    · exact absurd h2' h2
    · refine ⟨β (a (β (a j))), ?_⟩
      have hne : e j ≠ e (β (a (β (a j)))) := fun h => h2 (heinj h).symm
      apply lemL hG (hu1 0) (he1 j) (hen j) (he1 _) (hen _) hne
      apply sq_step (hA j)
      have := hA (β (a (β (a j))))
      rwa [h4] at this

/-- The elements of a class with at least two elements are nontrivial. -/
lemma ne_one_of_class {G : Type} [Group G] (C : Finset G) (x0 : G)
    (hC : ∀ c ∈ C, Subgroup.zpowers c = Subgroup.zpowers x0) (h2 : 2 ≤ C.card) :
    ∀ c ∈ C, c ≠ 1 := by
  classical
  intro c hc hc1
  have hsub : C ⊆ {1} := by
    intro c' hc'
    rw [Finset.mem_singleton]
    have : Subgroup.zpowers c' = ⊥ := by
      rw [hC c' hc', ← hC c hc, hc1, Subgroup.zpowers_one_eq_bot]
    exact Subgroup.zpowers_eq_bot.mp this
  have := Finset.card_le_card hsub
  rw [Finset.card_singleton] at this
  omega

/-- The size lemmas: a class of size at most 4 and a non-symmetric exponent set. -/
lemma classGood {G : Type} [CommGroup G] [Finite G] {n : ℕ}
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) (C : Finset G) (x0 : G)
    (hx0 : x0 ∈ C) (hC : ∀ c ∈ C, Subgroup.zpowers c = Subgroup.zpowers x0) (hs : C.card ≤ 4)
    (E : Finset ℕ) (hE : ∀ e ∈ E, 1 ≤ e ∧ e ≤ n) (hEc : E.card = C.card)
    (hsym : 2 ≤ C.card → ¬ ∀ e ∈ E, orderOf x0 - e ∈ E) :
    ∃ f : G → ℕ, (∀ c ∈ C, f c ∈ E) ∧ Set.InjOn f C ∧ Set.InjOn (fun c => c ^ f c) C := by
  classical
  have hord : ∀ c ∈ C, orderOf c = orderOf x0 := fun c hc => by
    rw [← Nat.card_zpowers, ← Nat.card_zpowers, hC c hc]
  have hne1 := ne_one_of_class C x0 hC
  have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨x0, hx0⟩
  have hcases : C.card = 1 ∨ C.card = 2 ∨ C.card = 3 ∨ C.card = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hEc.trans h1)
    refine ⟨fun _ => a, ?_, ?_, ?_⟩
    · intro c' _
      exact Finset.mem_singleton_self a
    · intro x hx y hy _
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      rw [hx, hy]
    · intro x hx y hy _
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      rw [hx, hy]
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hEc.trans h2)
    have hu : u ≠ 1 := hne1 (by omega) u (by simp)
    have hsym' : a + b ≠ orderOf u := by
      intro hsum
      apply hsym (by omega)
      rw [← hord u (by simp)]
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
      rcases he with rfl | rfl
      · right
        omega
      · left
        omega
    exact good2 hG huv hu hab (hE a (by simp)).1 (hE a (by simp)).2 (hE b (by simp)).1
      (hE b (by simp)).2 hsym'
  · obtain ⟨u, hu, huC, hCu⟩ := enum C h3
    obtain ⟨e, he, heE, hEe⟩ := enum E (hEc.trans h3)
    have hu1 : ∀ i, u i ≠ 1 := fun i => hne1 (by omega) _ (huC i)
    obtain ⟨σ, hσ, hT⟩ := arr3 (fun i j => u i ^ e j)
      (fun i j j' h => he (pow_inj_exp hG (hu1 i) (hE _ (heE j)).2 (hE _ (heE j')).2 h))
      (fun i i' j h => hu (pow_inj_base hG (hE _ (heE j)).1 (hE _ (heE j)).2 h))
    exact good_of_arr C E u hCu e heE he σ hσ hT
  · obtain ⟨u, hu, huC, hCu⟩ := enum C h4
    obtain ⟨e, he, heE, hEe⟩ := enum E (hEc.trans h4)
    have hu1 : ∀ i, u i ≠ 1 := fun i => hne1 (by omega) _ (huC i)
    have hrow : ∀ i j j', u i ^ e j = u i ^ e j' → j = j' := fun i j j' h =>
      he (pow_inj_exp hG (hu1 i) (hE _ (heE j)).2 (hE _ (heE j')).2 h)
    have hcol : ∀ i i' j, u i ^ e j = u i' ^ e j → i = i' := fun i i' j h =>
      hu (pow_inj_base hG (hE _ (heE j)).1 (hE _ (heE j)).2 h)
    by_cases hgood : ∃ σ : Fin 4 → Fin 4, (∀ i j, σ i = σ j → i = j) ∧
        ∀ i j, u i ^ e (σ i) = u j ^ e (σ j) → i = j
    · obtain ⟨σ, hσ, hT⟩ := hgood
      exact good_of_arr C E u hCu e heE he σ hσ hT
    · exfalso
      have hbad : ∀ σ : Fin 4 → Fin 4, (∀ i j, σ i = σ j → i = j) →
          ∃ i j, u i ^ e (σ i) = u j ^ e (σ j) ∧ i ≠ j := by
        intro σ hσ
        by_contra h
        push Not at h
        exact hgood ⟨σ, hσ, fun i j hij => h i j hij⟩
      obtain ⟨x, y, hxy, hx, hy⟩ := arr4 (fun i j => u i ^ e j) hrow hcol hbad
      have hz : ∀ i, Subgroup.zpowers (u i) = Subgroup.zpowers (u 0) := fun i => by
        rw [hC _ (huC i), hC _ (huC 0)]
      have hsy := sym4 hG u e (fun j => (hE _ (heE j)).1) (fun j => (hE _ (heE j)).2) he hu hu1
        hz x y hxy hx hy
      apply hsym (by omega)
      intro a ha
      obtain ⟨j, rfl⟩ := hEe a ha
      obtain ⟨j', hj'⟩ := hsy j
      rw [← hord (u 0) (huC 0), ← hj', Nat.add_sub_cancel_left]
      exact heE j'

/-! ## Exponent sets and the numbering -/

/-- Choosing a non-symmetric exponent set from a pool, with one swap if needed. -/
lemma chooseE (Q : Finset ℕ) (s m : ℕ) (hsQ : s ≤ Q.card)
    (h2 : 2 ≤ s → s + 1 ≤ Q.card ∧ ¬ 2 ∣ m ∧ ∀ q ∈ Q, q ≤ m) :
    ∃ E ⊆ Q, E.card = s ∧ (2 ≤ s → ¬ ∀ e ∈ E, m - e ∈ E) := by
  classical
  obtain ⟨E0, hE0Q, hE0c⟩ := Finset.exists_subset_card_eq hsQ
  by_cases hs : 2 ≤ s
  swap
  · exact ⟨E0, hE0Q, hE0c, fun h => absurd h hs⟩
  by_cases hsym : ∀ e ∈ E0, m - e ∈ E0
  swap
  · exact ⟨E0, hE0Q, hE0c, fun _ => hsym⟩
  obtain ⟨hQc, hodd, hQm⟩ := h2 hs
  obtain ⟨a, ha⟩ : E0.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb⟩ : (Q \ E0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hE0Q]
    omega
  rw [Finset.mem_sdiff] at hb
  refine ⟨insert b (E0.erase a), ?_, ?_, fun _ => ?_⟩
  · intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hb.1
    · exact hE0Q (Finset.mem_of_mem_erase hx)
  · rw [Finset.card_insert_of_notMem (fun h => hb.2 (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem ha]
    omega
  · intro hsym2
    have hma : m - a ∈ E0 := hsym a ha
    have ham : a ≤ m := hQm a (hE0Q ha)
    have hne : m - a ≠ a := by omega
    have h1 : m - a ∈ insert b (E0.erase a) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hma⟩)
    have h2' := hsym2 (m - a) h1
    rw [show m - (m - a) = a by omega, Finset.mem_insert, Finset.mem_erase] at h2'
    rcases h2' with h | h
    · exact hb.2 (h ▸ ha)
    · exact h.1 rfl

/-- A bijection from `A` onto `[1, n]` gives the numbering. -/
lemma toFin {G : Type} [Group G] (A : Finset G) (n : ℕ) (hA : A.card = n) (f : G → ℕ)
    (hfP : ∀ x ∈ A, f x ∈ Finset.Icc 1 n) (hinj : Set.InjOn f A)
    (hpow : Set.InjOn (fun x => x ^ f x) A) :
    ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin n => a i ^ (i.val + 1)) := by
  classical
  have him : A.image f = Finset.Icc 1 n := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      exact hfP x hx
    · rw [Finset.card_image_of_injOn hinj, hA]
      simp
  have hex : ∀ i : Fin n, ∃ x ∈ A, f x = i.val + 1 := by
    intro i
    have : i.val + 1 ∈ A.image f := by
      rw [him, Finset.mem_Icc]
      omega
    exact Finset.mem_image.mp this
  choose a ha hfa using hex
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    have := hfa i
    rw [hij, hfa j] at this
    omega
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ha i
    · intro hx
      have hfx := Finset.mem_Icc.mp (hfP x hx)
      refine ⟨⟨f x - 1, by omega⟩, ?_⟩
      apply hinj (ha _) hx
      rw [hfa]
      dsimp only
      omega
  · intro i j hij
    dsimp only at hij
    have h1 : a i ^ f (a i) = a j ^ f (a j) := by
      rw [hfa i, hfa j]
      exact hij
    have h2 := hpow (ha i) (ha j) h1
    apply Fin.ext
    have := hfa i
    rw [h2, hfa j] at this
    omega
/-! ## Theorem B for classes of size at most 5 (copied from arxiv-1811.10503.R2.H2.R1.H2.R1) -/

/-! ## CC_5: the certificate replay -/

/-- Closure of a subgroup under addition (short name for the replay). -/
lemma ad {V : Type} [AddCommGroup V] {K : AddSubgroup V} {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
    x + y ∈ K := add_mem hx hy

/-- Closure of a subgroup under subtraction (short name for the replay). -/
lemma sb {V : Type} [AddCommGroup V] {K : AddSubgroup V} {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
    x - y ∈ K := sub_mem hx hy

/-- Closure of a subgroup under negation (short name for the replay). -/
lemma ng {V : Type} [AddCommGroup V] {K : AddSubgroup V} {x : V} (hx : x ∈ K) : -x ∈ K :=
  neg_mem hx

/-- Closure of a subgroup under integer multiples (short name for the replay). -/
lemma zs {V : Type} [AddCommGroup V] {K : AddSubgroup V} {x : V} (hx : x ∈ K) (c : ℤ) :
    c • x ∈ K := zsmul_mem hx c

set_option maxHeartbeats 4000000 in
/-- The replay of the CC_5 certificate in the lattice of integer relations (cells on the
diagonal: the root normalisation). -/
lemma cc5K (K : AddSubgroup ((Fin 5 → ℤ) × (Fin 5 → ℤ)))
    (hU : ∀ (i k : Fin 5) (s : (Fin 5 → ℤ) × (Fin 5 → ℤ)),
      i ≠ k ∧ ((Pi.single i 1 - Pi.single k 1 : Fin 5 → ℤ), (0 : Fin 5 → ℤ)) = s → s ∉ K)
    (hE : ∀ (j l : Fin 5) (s : (Fin 5 → ℤ) × (Fin 5 → ℤ)),
      j ≠ l ∧ ((0 : Fin 5 → ℤ), (Pi.single j 1 - Pi.single l 1 : Fin 5 → ℤ)) = s → s ∉ K)
    (hb : ∀ a b c d f : Fin 5, [a, b, c, d, f].Nodup →
      ((Pi.single 0 1 - Pi.single 1 1 : Fin 5 → ℤ), (Pi.single a 1 - Pi.single b 1 : Fin 5 → ℤ)) ∈ K ∨
      ((Pi.single 0 1 - Pi.single 2 1 : Fin 5 → ℤ), (Pi.single a 1 - Pi.single c 1 : Fin 5 → ℤ)) ∈ K ∨
      ((Pi.single 0 1 - Pi.single 3 1 : Fin 5 → ℤ), (Pi.single a 1 - Pi.single d 1 : Fin 5 → ℤ)) ∈ K ∨
      ((Pi.single 0 1 - Pi.single 4 1 : Fin 5 → ℤ), (Pi.single a 1 - Pi.single f 1 : Fin 5 → ℤ)) ∈ K ∨
      ((Pi.single 1 1 - Pi.single 2 1 : Fin 5 → ℤ), (Pi.single b 1 - Pi.single c 1 : Fin 5 → ℤ)) ∈ K ∨
      ((Pi.single 1 1 - Pi.single 3 1 : Fin 5 → ℤ), (Pi.single b 1 - Pi.single d 1 : Fin 5 → ℤ)) ∈ K ∨
      ((Pi.single 1 1 - Pi.single 4 1 : Fin 5 → ℤ), (Pi.single b 1 - Pi.single f 1 : Fin 5 → ℤ)) ∈ K ∨
      ((Pi.single 2 1 - Pi.single 3 1 : Fin 5 → ℤ), (Pi.single c 1 - Pi.single d 1 : Fin 5 → ℤ)) ∈ K ∨
      ((Pi.single 2 1 - Pi.single 4 1 : Fin 5 → ℤ), (Pi.single c 1 - Pi.single f 1 : Fin 5 → ℤ)) ∈ K ∨
      ((Pi.single 3 1 - Pi.single 4 1 : Fin 5 → ℤ), (Pi.single d 1 - Pi.single f 1 : Fin 5 → ℤ)) ∈ K)
    (r1 : ((Pi.single 0 1 - Pi.single 1 1 : Fin 5 → ℤ), (Pi.single 0 1 - Pi.single 1 1 : Fin 5 → ℤ)) ∈ K)
    (r2 : ((Pi.single 0 1 - Pi.single 2 1 : Fin 5 → ℤ), (Pi.single 0 1 - Pi.single 2 1 : Fin 5 → ℤ)) ∈ K)
    (r3 : ((Pi.single 0 1 - Pi.single 3 1 : Fin 5 → ℤ), (Pi.single 0 1 - Pi.single 3 1 : Fin 5 → ℤ)) ∈ K)
    : False := by
  rcases hb 0 2 1 4 3 (by decide) with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact hU 1 2 _ (by decide +kernel) (sb r2 h1)
  · exact hU 1 2 _ (by decide +kernel) (ad (ng r1) h1)
  · exact hE 3 4 _ (by decide +kernel) (ad (ng r3) h1)
  · exact hU 3 4 _ (by decide +kernel) (ad (ng r3) h1)
  · rcases hb 0 2 3 4 1 (by decide) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
    · exact hU 1 2 _ (by decide +kernel) (sb r2 h2)
    · exact hU 2 3 _ (by decide +kernel) (sb r3 h2)
    · exact hE 3 4 _ (by decide +kernel) (ad (ng r3) h2)
    · exact hU 1 4 _ (by decide +kernel) (ad (ng r1) h2)
    · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h1) h2)
    · rcases hb 0 2 3 1 4 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 2 _ (by decide +kernel) (sb r2 h3)
      · exact hE 1 4 _ (by decide +kernel) (ad (ad (sb (ng r3) h1) h2) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h3)
      · rcases hb 1 2 3 0 4 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 2 _ (by decide +kernel) (ad h1 h4)
        · rcases hb 1 0 4 3 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (sb (ad (ad (ng r1) r3) h1) h2) h3) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad r1 h2) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad r2 h2) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r3 h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (ad (zs r1 (-2)) r2) r3) h1) h2) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ad (sb (ad r1 r2) (zs r3 2)) h2) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (sb r1 r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ad r1 h2) h3) h4) h5)
        · rcases hb 1 2 4 3 0 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad h1 h5)
          · rcases hb 1 0 3 2 4 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad r2 h2) h4) h5) (zs h6 2))
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h2) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (zs r2 3) (zs h1 2)) h2) (zs h4 3)) h5) (zs h6 4))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad (sb (ng r2) h2) (zs h3 2)) h4) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad (ad (ad (zs r1 (-6)) r2) (zs r3 8)) (zs h1 4)) (zs h2 3)) (zs h4 5)) (zs h5 3)) (zs h6 8))
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) h1) h2) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb h3 h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (ad (ad (zs r2 (-3)) (zs r3 2)) (zs h1 2)) (zs h2 3)) h4) (zs h5 3)) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb (ad (ad (ng r2) (zs r3 4)) (zs h1 2)) (zs h2 3)) (zs h3 4)) h4) (zs h5 3)) (zs h6 4))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (sb (ad (zs r2 (-5)) (zs h1 2)) (zs h2 3)) (zs h3 4)) h4) (zs h5 3)) (zs h6 4))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad r2 h2) h3) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (ng r1) h1) h3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb r2 r3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r2) h1) h2) h3) h4) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (ad (sb r2 r3) h2) h5)
          · rcases hb 1 0 4 3 2 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad (ng r2) h1) (zs h2 2)) h3) (zs h4 2)) h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (sb (ad r2 h2) h3) h4) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad (ad (sb (zs r1 (-2)) (zs r2 3)) (zs r3 5)) h1) (zs h2 4)) (zs h3 2)) (zs h4 4)) (zs h5 2)) (zs h6 5))
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb (ad (ad (sb (zs r1 3) (zs r2 3)) h1) h2) (zs h3 3)) h4) (zs h5 2)) (zs h6 5))
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (sb (ad (ad (ad (ad (zs r1 (-2)) (zs r2 2)) h1) h2) (zs h3 2)) h4) (zs h5 2)) (zs h6 5))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad (sb (ad (ad (zs r1 (-6)) (zs r2 6)) (zs r3 13)) (zs h1 2)) (zs h2 8)) (zs h3 4)) (zs h4 8)) (zs h5 4)) (zs h6 13))
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (ng r2) h1) h2) h4) h5) h6)
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad (ng r3) h1) h2) h3) h4) h5) h6)
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad (zs r2 (-2)) (zs h1 2)) (zs h2 2)) h3) (zs h4 2)) (zs h5 3)) (zs h6 2))
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (ad (ng r2) r3) h1) h2) h4) h5) h6)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r3) h1) h2) h3) h4) h5)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h1) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (ng h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb r2 h3) h4)
        · rcases hb 3 1 4 0 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (zs r1 (-2)) r3) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h2) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ng h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb h2 h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ad (ad (sb r1 r2) r3) h1) (zs h2 2)) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (zs r1 2) r3) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (ad (ad (ad (zs r1 (-3)) r2) r3) h1) (zs h2 2)) (zs h3 2)) h4) (zs h5 2))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (ad (ad (ng r1) r3) h1) (zs h2 2)) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ng h2) h3) h5)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r3) h1) h2) h4)
        · exact hU 0 3 _ (by decide +kernel) (sb h3 h4)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h1) h3)
      · exact hE 1 4 _ (by decide +kernel) (sb h2 h3)
      · exact hU 3 4 _ (by decide +kernel) (ad (ng h2) h3)
      · rcases hb 0 2 4 1 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb r2 h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (sb (sb (ad (zs r1 4) (zs r2 5)) (zs r3 3)) h1) (zs h2 6)) (zs h3 3)) (zs h4 6))
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad r2 r3) h1) h3) (zs h4 2))
        · exact hU 3 4 _ (by decide +kernel) (ad (ng r3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (sb r2 r3) h1) (zs h2 2)) h3) (zs h4 2))
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (sb r2 r3) h1) h3) (zs h4 2))
        · rcases hb 1 0 3 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · rcases hb 1 2 3 0 4 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (zs r2 2) h1) (zs h5 2)) (zs h6 3))
            · exact hU 0 3 _ (by decide +kernel) (ad h3 h6)
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad (ad (ad (zs r1 (-2)) r2) r3) h1) h3) (zs h5 2)) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ad (ng r2) r3) h1) h2) h4) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (sb r2 r3) h1) h3) (zs h6 2))
            · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ad (ng r1) r3) h1) h3) h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) h2) h4) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad h3 h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (sb (ad (ad (sb (zs r1 (-2)) r2) (zs r3 3)) (zs h1 3)) (zs h2 2)) h3) (zs h4 2)) (zs h6 2))
            · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (sb (ad (ad (sb (zs r1 (-4)) (zs r2 2)) (zs r3 5)) (zs h1 4)) (zs h2 3)) (zs h3 2)) (zs h4 3)) (zs h5 2)) (zs h6 3))
          · exact hU 0 3 _ (by decide +kernel) (ad h3 h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ad (ng r2) r3) h1) h2) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad r2 h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (sb (ad r1 r2) r3) h1) h2) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb h1 h3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (sb (ad (ad (sb (zs r1 (-2)) r2) (zs r3 3)) (zs h1 3)) (zs h2 2)) h3) (zs h4 2)) (zs h5 2))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (ad (sb (zs r1 (-8)) r2) (zs r3 9)) (zs h1 5)) (zs h2 6)) (zs h3 3)) (zs h4 6)) (zs h5 6))
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h2) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h2) h4)
        · exact hU 2 4 _ (by decide +kernel) (ad h3 h4)
      · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r3) h1) h2) h3)
      · rcases hb 0 2 4 1 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb r2 h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hE 1 4 _ (by decide +kernel) (sb (ad r3 h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (ng h1) h4)
        · exact hE 1 4 _ (by decide +kernel) (sb h2 h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (sb (sb r2 r3) h1) h2) h3) h4)
        · exact hU 2 4 _ (by decide +kernel) (ad h3 h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h2) h3) h4)
    · exact hU 2 4 _ (by decide +kernel) (ad (ng h1) h2)
    · rcases hb 0 3 1 4 2 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 3 _ (by decide +kernel) (sb r3 h3)
      · exact hU 1 2 _ (by decide +kernel) (sb (ad r2 h1) h3)
      · exact hU 2 3 _ (by decide +kernel) (sb (ad r3 h2) h3)
      · exact hU 2 4 _ (by decide +kernel) (ad (ng r2) h3)
      · exact hU 2 3 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h1) h3)
      · exact hU 1 2 _ (by decide +kernel) (ad (ng h2) h3)
      · rcases hb 0 3 4 2 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb r3 h4)
        · exact hE 2 4 _ (by decide +kernel) (ad (ng r2) h4)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad r3 h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) h1) h2) h4)
        · exact hE 1 4 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad h1 h3) h4)
        · rcases hb 1 3 2 4 0 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (sb r3 h1) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb (sb r1 r2) h2) h3) h5)
          · rcases hb 1 2 0 4 3 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (ad (sb (sb (zs r2 10) (zs r3 4)) (zs h1 5)) (zs h2 2)) (zs h3 6)) (zs h4 2)) (zs h5 6)) (zs h6 11))
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (ad (ad (sb (ad (zs r1 (-2)) (zs r2 4)) (zs r3 2)) (zs h1 2)) h2) (zs h3 3)) h4) (zs h5 3)) (zs h6 3))
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ad (sb (sb (sb (zs r1 3) (zs r2 3)) (zs r3 2)) (zs h2 4)) (zs h3 2)) h4) (zs h5 2)) (zs h6 5))
            · exact hU 0 3 _ (by decide +kernel) (sb (ad r3 h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (ad (ad (sb (ad (zs r1 (-2)) (zs r2 2)) (zs r3 2)) (zs h1 5)) h2) (zs h3 3)) h4) (zs h5 3)) (zs h6 5))
            · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (zs r1 (-2)) (zs r3 2)) (zs h1 2)) (zs h2 2)) h4) (zs h6 3))
            · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (ad (sb (zs r2 2) (zs r3 2)) h2) h3) h4) (zs h6 2))
            · exact hU 0 3 _ (by decide +kernel) (sb (ad r3 h2) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (sb (ad (sb (sb (ad (sb (zs r1 6) (zs r2 18)) (zs r3 18)) (zs h1 11)) (zs h2 9)) (zs h3 16)) (zs h4 9)) (zs h5 5)) (zs h6 11))
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ad (ad (sb (ad (zs r1 (-2)) (zs r2 4)) (zs r3 2)) (zs h1 2)) (zs h2 4)) (zs h3 3)) h4) (zs h6 3))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (sb (ad (sb r1 (zs r2 3)) (zs r3 2)) h1) h2) h4) (zs h5 3))
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) h1) h2) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb r2 h3) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng h2) h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad r2 h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad r2 h2) h3) h5)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad (sb (ad (sb r1 (zs r2 2)) r3) h2) (zs h3 2)) h4)
        · exact hE 2 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r2) h2) h3) h4)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h2) h3)
      · exact hU 1 4 _ (by decide +kernel) (ad h1 h3)
      · rcases hb 0 3 4 1 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb r3 h4)
        · exact hE 2 4 _ (by decide +kernel) (ad (ng r2) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hU 2 3 _ (by decide +kernel) (sb (ad (ad r3 h2) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) h1) h2) h4)
        · exact hE 2 4 _ (by decide +kernel) (sb (ad h1 h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (ng h2) h3) h4)
        · rcases hb 1 2 4 3 0 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad h1 h5)
          · exact hU 0 3 _ (by decide +kernel) (ad h4 h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · rcases hb 1 2 0 4 3 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (ad h1 h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (ad (ad (ad (zs r2 (-2)) (zs r3 2)) h1) (zs h2 2)) (zs h3 3)) h4) (zs h5 3)) (zs h6 3))
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad (sb (sb r1 r2) (zs r3 2)) h1) (zs h2 2)) (zs h3 2)) h4) (zs h5 2)) (zs h6 5))
            · exact hU 0 3 _ (by decide +kernel) (sb (ad r3 h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h1) h6)
            · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r3) h1) h2) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (sb (sb (sb (zs r2 4) (zs r3 4)) (zs h1 2)) h2) (zs h3 3)) (zs h4 2)) (zs h6 3))
            · exact hU 0 3 _ (by decide +kernel) (sb (ad r3 h2) h6)
            · exact hU 0 2 _ (by decide +kernel) (ad (ad (ad (sb (sb (sb (sb (ad (zs r1 (-2)) (zs r2 18)) (zs r3 22)) (zs h1 2)) (zs h2 9)) (zs h3 20)) (zs h4 11)) (zs h5 7)) (zs h6 13))
            · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (zs r2 (-2)) (zs r3 2)) h1) h2) (zs h3 3)) h4) (zs h6 3))
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r1) r3) (zs h1 3)) h2) (zs h4 2)) (zs h5 3))
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h1) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (ad (ng r2) r3) h1) h2) h3) h4) h5)
          · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb r2 h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad r3 h5)
        · exact hU 2 3 _ (by decide +kernel) (ad (ng h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (ng h3) h4)
    · rcases hb 0 3 4 2 1 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 3 _ (by decide +kernel) (sb r3 h3)
      · exact hE 2 4 _ (by decide +kernel) (ad (ng r2) h3)
      · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h2) h3)
      · exact hU 1 4 _ (by decide +kernel) (ad (ng r1) h3)
      · rcases hb 3 0 2 4 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · rcases hb 3 1 0 4 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (sb (ad r1 h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (ng h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad r3 h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb r1 r2) h2) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad r1 h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h1) h3) h5)
          · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ad (zs r1 (-2)) r2) r3) h2) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (sb r1 r2) r3) h1) h3) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb h1 h2) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (ad (ng r2) r3) h3) h5)
        · exact hU 0 3 _ (by decide +kernel) (ad (ad (ng r2) r3) h4)
        · exact hE 0 4 _ (by decide +kernel) (sb (ad (sb (ad (sb r1 r2) r3) h1) (zs h3 2)) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (ng h2) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb r2 h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r3 h3) h4)
        · exact hE 0 4 _ (by decide +kernel) (ad (ad (sb (sb (sb r1 r2) h1) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r2) r3) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng r1) r2) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r1) r2) h1) h2) h3) h4)
      · exact hU 3 4 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h3)
      · exact hU 1 2 _ (by decide +kernel) (ad (ng h2) h3)
      · rcases hb 1 0 4 3 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · rcases hb 1 3 0 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 3 _ (by decide +kernel) (sb (ad r3 h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (ng h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (ad (ad (ng r1) r2) r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (ad (ad (ad (ng r1) r2) r3) h2) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (ad (ad (ng r1) r2) h1) h2) h4) h5)
          · exact hU 3 4 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h5)
          · exact hU 1 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (zs r1 (-2)) r2) r3) (zs h2 2)) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad h1 h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (sb r3 h1) h2) h3) h5)
          · exact hU 1 3 _ (by decide +kernel) (sb (sb (ad (ad (ng r1) r3) h2) h3) h5)
        · rcases hb 1 4 3 0 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 3 _ (by decide +kernel) (ad (ad h1 h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad h2 h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb r2 h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (ng r1) r2) r3) h1) h2) h3) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (sb (ad (ad (ng r1) r2) r3) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb r1 h1) h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb r1 r2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (sb r1 r2) r3) h1) (zs h3 2)) (zs h4 2)) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad h2 h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (ad (sb (ad (sb (sb (zs r1 2) (zs r2 2)) r3) h1) h2) (zs h3 2)) (zs h4 2)) h5)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h4)
        · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (ng r1) r2) r3) h1) h2) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r1) r2) r3) h2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb r3 h4)
        · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h2) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r2) h2) h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (ng h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h4)
      · exact hE 3 4 _ (by decide +kernel) (sb h2 h3)
      · rcases hb 0 2 3 1 4 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb r2 h4)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (sb (ad (ad r3 h1) h2) h3) h4)
        · rcases hb 1 0 3 4 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · rcases hb 1 2 3 0 4 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (ad h1 h6)
            · exact hU 0 4 _ (by decide +kernel) (ad h2 h6)
            · exact hU 1 3 _ (by decide +kernel) (ad (ng h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad h4 h5) h6)
            · exact hU 1 3 _ (by decide +kernel) (ad (sb h2 h3) h6)
            · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb r2 h1) h3) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb r2 h4) h6)
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (ad h1 h2) h3) h5) h6)
            · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ad (ng r1) r2) r3) h3) h4) h6)
            · exact hU 0 3 _ (by decide +kernel) (sb h4 h6)
          · exact hU 0 4 _ (by decide +kernel) (ad h2 h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad r2 h3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad (sb r1 r2) h1) h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h3) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb h1 h3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h2) h5)
          · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ad (ng r2) h1) h2) (zs h3 2)) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb h1 h2) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (sb (ad (sb (sb (zs r1 2) (zs r2 4)) r3) (zs h1 3)) h2) (zs h3 4)) (zs h4 3)) (zs h5 3))
        · exact hU 1 3 _ (by decide +kernel) (ad (sb h2 h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r2) h1) h3) h4)
        · exact hE 3 4 _ (by decide +kernel) (ad (sb (sb r1 r3) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad h1 h2) h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (ng h2) h4)
        · exact hE 2 4 _ (by decide +kernel) (ad (sb (ad (sb r1 r2) h1) h3) h4)
    · rcases hb 0 2 4 1 3 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 2 _ (by decide +kernel) (sb r2 h3)
      · exact hE 2 4 _ (by decide +kernel) (ad (ng r2) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h3)
      · exact hE 1 4 _ (by decide +kernel) (ad (sb (ng r3) h2) h3)
      · exact hE 1 4 _ (by decide +kernel) (ad (ng h1) h3)
      · exact hU 2 3 _ (by decide +kernel) (ad (ng h1) h3)
      · exact hE 2 4 _ (by decide +kernel) (ad (sb (sb r1 r3) h2) h3)
      · rcases hb 0 3 4 2 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb r3 h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ad (ng r1) h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (sb (ng r2) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hU 2 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) h1) h2) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r2) r3) h2) h3) h4)
        · rcases hb 1 3 4 0 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (ad h4 h5)
          · exact hU 0 3 _ (by decide +kernel) (ad h3 h5)
          · rcases hb 1 0 2 4 3 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (sb (ad (sb r1 r3) h2) h3) h4) (zs h5 3)) (zs h6 3))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad (sb (sb (ad (zs r1 (-2)) (zs r2 10)) (zs r3 2)) h1) (zs h2 2)) (zs h3 2)) (zs h4 2)) (zs h5 6)) (zs h6 11))
            · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (sb (sb (sb (ad (sb r1 r2) (zs r3 2)) h1) h2) (zs h3 2)) (zs h4 2)) (zs h5 2)) (zs h6 3))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (ad (sb (ad (sb (zs r1 (-4)) (zs r2 8)) (zs r3 22)) (zs h1 8)) (zs h2 16)) (zs h3 16)) (zs h4 3)) (zs h5 10)) (zs h6 19))
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad (ad (ad (zs r1 (-18)) (zs r2 27)) (zs r3 4)) (zs h1 2)) (zs h2 4)) (zs h3 4)) (zs h4 4)) (zs h5 12)) (zs h6 25))
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ad (ad (ad (sb (ad (zs r1 10) (zs r2 3)) (zs r3 31)) (zs h1 3)) (zs h2 31)) (zs h3 6)) (zs h4 31)) (zs h5 19)) (zs h6 37))
            · exact hU 0 4 _ (by decide +kernel) (sb (sb (ad (sb (ad (sb (ad (sb (zs r1 (-5)) (zs r2 2)) (zs r3 11)) (zs h1 2)) (zs h2 4)) (zs h3 4)) (zs h4 4)) (zs h5 3)) (zs h6 7))
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (ad (ad (sb (ad (zs r1 (-2)) (zs r2 4)) (zs r3 2)) h1) (zs h2 2)) h3) (zs h4 2)) (zs h6 3))
            · exact hE 1 4 _ (by decide +kernel) (sb (ad (sb (ad (sb (ad (zs r2 (-3)) (zs r3 3)) h1) h2) (zs h3 2)) h4) (zs h6 2))
            · exact hU 1 2 _ (by decide +kernel) (sb (sb (sb (ad (ad (zs r1 (-2)) (zs r3 2)) (zs h2 4)) h3) h4) (zs h6 3))
          · exact hE 0 4 _ (by decide +kernel) (sb (ad (sb (sb r3 h1) h3) h4) h5)
          · exact hE 1 4 _ (by decide +kernel) (ad (sb (ad (sb (ad (ng r2) r3) h1) h2) h4) (zs h5 2))
          · exact hE 0 4 _ (by decide +kernel) (sb (ad (ng h2) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb h1 h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (sb (ad (sb r1 r3) (zs h1 3)) (zs h2 2)) h3) h4) (zs h5 3))
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (sb (ad (sb r3 h1) h2) h3) h4) h5)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb h1 h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (sb (ng h2) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r2) h2) h3) h4)
      · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h1) h2) h3)
      · rcases hb 0 3 4 1 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb r3 h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (sb (ad (sb (zs r1 (-2)) r2) r3) h1) (zs h2 2)) h3) (zs h4 2))
        · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hU 2 4 _ (by decide +kernel) (ad (ng r2) h4)
        · exact hU 2 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) h1) h2) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad h3 h4)
        · rcases hb 1 3 2 4 0 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hE 0 4 _ (by decide +kernel) (sb (ad (sb r1 h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad h2 h5)
          · rcases hb 1 2 0 4 3 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (ad h1 h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (ad (ad (sb r1 (zs r2 2)) r3) h3) (zs h4 2)) (zs h5 3)) (zs h6 3))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb r1 h2) h5) h6)
            · exact hU 0 3 _ (by decide +kernel) (sb (ad r3 h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h1) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (sb (sb (ad (zs r1 (-2)) (zs r2 3)) r3) (zs h1 2)) (zs h2 3)) h3) (zs h4 2)) (zs h6 3))
            · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (ad (ad (ng r2) r3) h1) h3) h4) h6)
            · exact hU 0 3 _ (by decide +kernel) (sb (ad (sb (ad (sb r1 r2) r3) h2) h4) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (ad (sb (ad (zs r1 (-3)) (zs r2 6)) (zs r3 6)) h1) (zs h3 6)) (zs h4 5)) (zs h5 4)) (zs h6 7))
            · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (ad (zs r1 (-2)) r2) r3) (zs h2 3)) h3) h4) (zs h6 3))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (ad (sb r1 (zs r2 2)) r3) h3) h4) (zs h5 3))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r2) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb r2 h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (ad (ng r1) r2) h2) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad r2 h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h2) h5)
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ad (sb r2 r3) h1) h2) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb h1 h2) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r2) r3) h1) h3) (zs h4 2))
  · rcases hb 0 2 4 1 3 (by decide) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
    · exact hU 1 2 _ (by decide +kernel) (sb r2 h2)
    · exact hU 1 3 _ (by decide +kernel) (sb (ad r2 h1) h2)
    · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h2)
    · exact hU 3 4 _ (by decide +kernel) (ad (ng r3) h2)
    · exact hU 2 3 _ (by decide +kernel) (sb h1 h2)
    · exact hE 1 4 _ (by decide +kernel) (sb h1 h2)
    · rcases hb 2 1 4 0 3 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h3)
      · rcases hb 1 0 4 3 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h4)
        · rcases hb 0 3 1 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb r3 h1) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (sb (ng r1) (zs r2 2)) r3) h2) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ng r2) h1) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad r1 h1) h4) h5)
          · exact hE 1 4 _ (by decide +kernel) (sb (ad (sb r2 r3) h1) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb r1 r3) h1) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h2) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (sb r2 h4) h5)
          · exact hE 1 4 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h2) h5)
        · exact hU 0 3 _ (by decide +kernel) (sb (ad r2 h1) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb r3 h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (zs r2 2) r3) h1) h2) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb r2 r3) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad h3 h4)
        · exact hU 2 4 _ (by decide +kernel) (ad (ad (ng r2) r3) h4)
      · rcases hb 3 0 2 4 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb r2 r3) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (zs r2 2) r3) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (ng h1) h2) h4)
        · rcases hb 2 0 4 3 1 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r3) h3) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad r1 (zs r2 2)) (zs r3 2)) h1) h2) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad r1 r2) h2) (zs h3 2)) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (ad (ng r1) r2) h2) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 (zs r2 3)) (zs r3 2)) (zs h1 2)) h2) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (sb r3 h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (sb (ad (sb (ng r1) r2) (zs r3 2)) h1) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h1) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (ad r1 r2) (zs r3 2)) h2) h4) (zs h5 2))
        · exact hU 0 1 _ (by decide +kernel) (sb r2 h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h1) h4)
        · rcases hb 2 4 0 3 1 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad r1 r3) h2) h3) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb (ad (ng r1) r3) h2) h3) h4) (zs h5 2))
          · exact hU 2 4 _ (by decide +kernel) (sb (ad (ad (sb (ng r1) h1) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) r3) h1) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ng h1) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad r1 (zs r2 2)) (zs r3 3)) h2) h3) h4) (zs h5 2))
          · exact hU 1 2 _ (by decide +kernel) (sb h4 h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r3 h4) h5)
        · exact hU 1 2 _ (by decide +kernel) (sb h1 h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng r1) r2) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r3) h1) h2) h4)
      · exact hU 0 1 _ (by decide +kernel) (ad (ng h2) h3)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h1) h3)
      · exact hU 0 3 _ (by decide +kernel) (ad r1 h3)
      · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h3)
      · rcases hb 3 1 4 2 0 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (sb (zs r1 (-2)) r2) (zs r3 2)) h1) h3) (zs h4 2))
        · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h1) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (zs r2 2) r3) h1) h3) h4)
        · rcases hb 0 4 1 2 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (sb (ad (zs r2 (-3)) (zs r3 4)) h1) (zs h2 2)) (zs h3 3)) (zs h4 2)) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb (ad (sb (ng r1) (zs r2 2)) (zs r3 2)) h1) h2) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (sb (ng r2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad (ng r2) (zs r3 2)) h1) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad r1 (zs r2 2)) (zs r3 2)) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad r2 h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb r2 h1) (zs h2 2)) h3) (zs h5 2))
          · exact hU 2 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h2) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (sb (ad (sb (ng r1) r2) (zs r3 2)) h1) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ad r2 h1) (zs h2 2)) h3) (zs h5 2))
        · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (zs r1 2) r2) h1) h3) (zs h4 2))
        · exact hE 0 4 _ (by decide +kernel) (ad (sb (sb r1 r2) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad r1 h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) h2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r3 h2) h4)
      · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h1) h3)
      · exact hE 0 4 _ (by decide +kernel) (ad (sb h1 h2) h3)
    · rcases hb 0 2 3 1 4 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 2 _ (by decide +kernel) (sb r2 h3)
      · exact hE 1 4 _ (by decide +kernel) (sb (sb r3 h2) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h3)
      · rcases hb 1 2 4 3 0 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · rcases hb 1 0 3 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (sb r2 h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (ng r3) h2) h3) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (ng h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (ad (ad (ad (ng r3) h1) h2) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb h3 h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ad (sb r2 r3) h1) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ad (ad (zs r3 (-2)) h1) h2) (zs h3 2)) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ad (ad (zs r2 2) h1) h2) (zs h3 2)) h4) (zs h5 2))
        · exact hU 0 3 _ (by decide +kernel) (ad h2 h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h4)
        · rcases hb 1 3 0 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (sb (ad r1 r3) h2) h3) h4) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) h2) h3) h4) h5)
          · rcases hb 1 0 2 4 3 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (sb (sb (zs r1 2) r2) h2) h3) h4) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (sb (ad r1 (zs r2 3)) (zs h2 2)) (zs h3 2)) (zs h4 2)) (zs h5 2)) (zs h6 5))
            · exact hU 1 3 _ (by decide +kernel) (sb (ad h1 h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (ad (sb (zs r1 2) (zs r3 2)) h1) h3) h4) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (sb (ad (ad (ad (zs r1 (-3)) (zs r2 5)) h2) h3) h4) h5) (zs h6 4))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad h1 h3) h4) h5) (zs h6 2))
            · exact hU 1 3 _ (by decide +kernel) (ad (ad (sb (ad (sb r1 r3) h1) h3) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb (ad (sb (ad (zs r1 (-3)) (zs r2 9)) (zs h1 4)) h2) (zs h3 3)) (zs h4 3)) (zs h5 5)) (zs h6 8))
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad (sb (zs r1 (-3)) (zs r2 7)) (zs r3 8)) (zs h1 4)) h2) (zs h3 5)) (zs h4 3)) (zs h5 5)) (zs h6 8))
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (sb r3 h1) h4) h5) h6)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (sb (ad r1 r2) r3) h1) h3) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) (zs r2 2)) r3) h1) h2) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (sb r3 h3) h5)
          · rcases hb 1 0 3 2 4 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (sb (ad (zs r1 3) h1) (zs h2 2)) (zs h3 3)) (zs h4 3)) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad r1 r3) h2) h3) h4) h6)
            · exact hU 1 3 _ (by decide +kernel) (ad (sb (sb (ad (ad (ng r1) h2) h3) h4) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h6)
            · exact hU 1 3 _ (by decide +kernel) (ad (ad (ad (sb (ad (sb r1 r3) h1) h3) h4) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb (sb (sb (sb (zs r1 12) (zs r2 11)) (zs h1 2)) (zs h2 7)) (zs h3 5)) (zs h4 5)) (zs h5 4)) (zs h6 13))
            · exact hU 0 1 _ (by decide +kernel) (sb h3 h6)
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (ad (sb (ad (ng r1) (zs r3 2)) h1) h3) h4) (zs h5 3)) (zs h6 2))
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ad (ad (sb r1 (zs r3 2)) h1) h3) h4) h5) (zs h6 2))
            · exact hU 0 2 _ (by decide +kernel) (ad (ad (ad (sb (ad (ad r1 (zs r2 2)) h1) (zs h3 3)) h4) h5) (zs h6 2))
          · exact hU 0 2 _ (by decide +kernel) (sb h3 h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (ad (ng r1) r2) h2) h5)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (ad (sb (ng r1) h1) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb r2 r3) h4)
        · rcases hb 2 1 0 4 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ng h1) h5)
          · exact hU 1 3 _ (by decide +kernel) (sb (ad r3 h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad r1 h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (sb (zs r1 2) h1) h3) h4) (zs h5 2))
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (sb (ad (zs r1 (-2)) (zs r3 2)) h1) h3) h4) (zs h5 2))
          · exact hU 1 3 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r1) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h1) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (sb r3 h1) h4) h5)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h2) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (ad (ad r1 r2) h1) h2) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad r3 h4)
      · rcases hb 0 3 1 4 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb r3 h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad (zs r1 2) (zs r2 3)) (zs r3 2)) h1) h2) (zs h3 2)) (zs h4 3))
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (ad (sb (sb (ng r1) (zs r3 2)) (zs h1 2)) h2) (zs h3 2)) (zs h4 3))
        · exact hU 2 4 _ (by decide +kernel) (ad (ng r2) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (zs r2 2) (zs r3 2)) h1) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (ng h1) h3) h4)
        · rcases hb 1 0 2 4 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · rcases hb 1 2 4 0 3 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (ad (ad (sb r1 (zs r3 2)) h1) h2) (zs h3 2)) h5) (zs h6 3))
            · exact hU 0 3 _ (by decide +kernel) (ad h2 h6)
            · exact hU 1 3 _ (by decide +kernel) (ad (ng h5) h6)
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (ad (sb (zs r2 2) (zs r3 2)) h1) h2) h4) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (ng r1) r3) (zs h1 2)) h2) h3) (zs h6 3))
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (sb (sb (ad r1 r3) (zs h1 2)) (zs h2 2)) h3) h5) (zs h6 3))
            · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r2) r3) h3) h4) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad h2 h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (ad (sb (ad (ng r1) (zs r2 6)) (zs r3 5)) (zs h1 4)) h2) h3) (zs h4 3)) (zs h6 3))
            · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (sb (ad (ad (sb (ad (zs r1 (-2)) (zs r2 6)) (zs r3 5)) (zs h1 4)) (zs h2 4)) h3) (zs h4 3)) (zs h5 2)) (zs h6 3))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (sb (sb r1 r2) h1) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (ad (sb (zs r2 2) (zs r3 2)) h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r2 h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h1) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (sb (sb (ad (sb r1 (zs r2 2)) (zs r3 2)) h1) h2) h3) (zs h4 2)) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb h1 h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (ad (sb (ad (zs r1 (-4)) (zs r2 12)) (zs r3 8)) (zs h1 4)) (zs h2 4)) (zs h3 2)) (zs h4 5)) (zs h5 5))
          · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r2) r3) h1) h3) h4) h5)
        · exact hU 1 3 _ (by decide +kernel) (sb (sb (ad (ad (ng r1) r3) h1) h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad h1 h4)
      · exact hE 1 4 _ (by decide +kernel) (sb h1 h3)
      · exact hU 3 4 _ (by decide +kernel) (ad (ng h1) h3)
      · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) h1) h2) h3)
      · rcases hb 0 3 1 2 4 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb r3 h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (ad (ad (ng r1) (zs r2 2)) r3) h2) h3) (zs h4 2))
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (sb (ng r1) r3) h2) h3) (zs h4 2))
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (sb (ad (sb (ng r1) (zs r2 2)) (zs r3 3)) (zs h1 2)) h2) h3) (zs h4 2))
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) (zs r2 2)) r3) h1) h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ng h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (ad (ng r1) r2) h2) h4)
      · exact hU 2 4 _ (by decide +kernel) (ad h2 h3)
    · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h1) h2)
    · rcases hb 2 1 4 0 3 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h3)
      · rcases hb 1 2 4 0 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · rcases hb 0 3 1 4 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb r3 h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (ng r2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad r1 h1) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (sb (ad (sb (ng r1) r2) r3) h1) h2) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (ad (ng r2) r3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) (zs h1 2)) h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) h1) h3) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad h1 h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (sb (sb (ad (ng r1) r3) (zs h1 2)) h2) (zs h3 2)) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h3) h5)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h3) h4)
        · rcases hb 0 2 3 1 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (sb (ad (ad (sb (ad (zs r1 2) r2) r3) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb r3 h1) h3) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ng r1) h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (ad (sb (ng r1) r2) r3) (zs h1 2)) h2) h3) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad (ng r1) r3) h3) h4) h5)
          · exact hE 1 4 _ (by decide +kernel) (sb h1 h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (sb (ad (ng r1) r3) (zs h1 2)) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (sb (zs r1 2) r3) h1) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (ad (ad (sb (ad (zs r1 2) r2) (zs r3 2)) (zs h1 2)) h2) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (sb (ad (ad (sb (ad (zs r1 2) r2) (zs r3 2)) (zs h1 2)) (zs h2 2)) h3) h4) h5)
        · exact hU 0 3 _ (by decide +kernel) (ad (ng h2) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb h3 h4)
        · exact hE 0 4 _ (by decide +kernel) (sb h1 h4)
        · exact hE 1 4 _ (by decide +kernel) (sb (ad h1 h2) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (sb (ad r1 r2) r3) h1) h2) h4)
        · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad r1 h1) h2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb (ad r1 h2) h4)
      · rcases hb 2 1 0 4 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h4)
        · exact hU 2 3 _ (by decide +kernel) (sb h3 h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (ng h1) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad r1 h2) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad r1 h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h1) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ng h2) h4)
        · rcases hb 0 2 3 1 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ng r2) h1) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (ad (sb (ng r3) h1) h3) h4) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad r1 r2) r3) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (ad (sb (sb r2 (zs r3 2)) (zs h1 3)) (zs h3 2)) (zs h4 3)) (zs h5 2))
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (ad (sb (sb r2 r3) h1) h2) h3) h4) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (sb (sb (ad (ng r1) r3) h1) h2) h5)
          · exact hU 2 4 _ (by decide +kernel) (ad h2 h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (sb r3 h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb (ad (ng r2) (zs r3 2)) h1) (zs h2 2)) h4) (zs h5 2))
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (sb h2 h4)
      · exact hE 0 4 _ (by decide +kernel) (sb (ad (ad r1 h1) h2) h3)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h1) h3)
      · exact hU 0 3 _ (by decide +kernel) (ad r1 h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (ng h2) h3)
      · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (sb (ad r1 r2) r3) h1) h2) h3)
      · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h1) h3)
      · exact hU 0 1 _ (by decide +kernel) (sb (ad r1 h2) h3)
  · rcases hb 0 2 3 4 1 (by decide) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
    · exact hU 1 2 _ (by decide +kernel) (sb r2 h2)
    · exact hU 1 4 _ (by decide +kernel) (sb (ad r2 h1) h2)
    · exact hE 3 4 _ (by decide +kernel) (ad (ng r3) h2)
    · exact hU 1 4 _ (by decide +kernel) (ad (ng r1) h2)
    · exact hU 2 4 _ (by decide +kernel) (sb h1 h2)
    · rcases hb 2 1 4 0 3 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h3)
      · rcases hb 1 0 4 3 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h4)
        · rcases hb 0 3 1 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb r3 h2) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (sb (ng r1) (zs r2 2)) r3) h1) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ng r2) h2) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad r1 h2) h4) h5)
          · exact hE 1 4 _ (by decide +kernel) (sb (ad (sb r2 r3) h2) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb r1 r3) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h1) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (sb r2 h4) h5)
          · exact hE 1 4 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h5)
        · exact hU 0 3 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb r3 h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (zs r2 2) r3) h1) h2) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb r2 r3) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad h3 h4)
        · exact hU 2 4 _ (by decide +kernel) (ad (ad (ng r2) r3) h4)
      · rcases hb 3 0 2 4 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb r2 r3) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (zs r2 2) r3) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (sb h1 h2) h4)
        · rcases hb 2 0 4 3 1 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r3) h3) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad r1 (zs r2 2)) (zs r3 2)) h1) h2) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad r1 r2) h1) (zs h3 2)) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (ad (ng r1) r2) h1) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ad (sb (sb (ad (sb (ng r1) (zs r2 3)) (zs r3 2)) h1) (zs h2 4)) (zs h3 2)) h4) (zs h5 4))
          · exact hU 0 1 _ (by decide +kernel) (sb r3 h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (sb (ad (sb (ng r1) r2) (zs r3 2)) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (ad r1 r2) (zs r3 2)) h1) h4) (zs h5 2))
        · exact hU 0 1 _ (by decide +kernel) (sb r2 h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · rcases hb 2 4 0 3 1 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) h1) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad r1 r3) h1) h3) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb (ad (ng r1) r3) h1) h3) h4) (zs h5 2))
          · exact hU 2 4 _ (by decide +kernel) (sb (ad (ad (sb (ng r1) h2) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) r3) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ng h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad r1 (zs r2 2)) (zs r3 3)) h1) h3) h4) (zs h5 2))
          · exact hU 1 2 _ (by decide +kernel) (sb h4 h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r3 h4) h5)
        · exact hU 1 2 _ (by decide +kernel) (sb h2 h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng r1) r2) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r3) h1) h2) h4)
      · exact hU 0 1 _ (by decide +kernel) (ad (ng h1) h3)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h3)
      · exact hU 0 3 _ (by decide +kernel) (ad r1 h3)
      · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h1) h3)
      · rcases hb 3 1 4 2 0 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (sb (zs r1 (-2)) r2) (zs r3 2)) h2) h3) (zs h4 2))
        · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (zs r2 2) r3) h2) h3) h4)
        · rcases hb 0 4 1 2 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (sb (ad (zs r2 (-3)) (zs r3 4)) (zs h1 2)) h2) (zs h3 3)) (zs h4 2)) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb (ad (sb (ng r1) (zs r2 2)) (zs r3 2)) h1) h2) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (sb (ng r2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad (ng r2) (zs r3 2)) h2) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad r1 (zs r2 2)) (zs r3 2)) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad r2 h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad r2 (zs h1 2)) h2) h3) (zs h5 2))
          · exact hU 2 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h1) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (sb (ad (sb (ng r1) r2) (zs r3 2)) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (ad (sb r2 (zs h1 2)) h2) h3) (zs h5 2))
        · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (zs r1 2) r2) h2) h3) (zs h4 2))
        · exact hE 0 4 _ (by decide +kernel) (ad (sb (sb r1 r2) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad r1 h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) h1) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r3 h1) h4)
      · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h2) h3)
      · exact hE 0 4 _ (by decide +kernel) (ad (ad (ng h1) h2) h3)
    · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h2)
    · rcases hb 3 0 2 4 1 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · rcases hb 1 0 2 4 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h4)
        · exact hE 0 4 _ (by decide +kernel) (ad (sb (sb r1 r3) h3) h4)
        · rcases hb 0 2 3 1 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb r1 h1) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (sb (ad r2 h1) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad r2 r3) h1) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (ng r1) r3) h2) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (ad (sb (ad (sb (sb r1 r3) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad r3 h1) h3) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) (zs h1 2)) h2) h5)
          · exact hE 1 4 _ (by decide +kernel) (sb h2 h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb r1 r3) h2) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (sb r3 h4) h5)
        · exact hU 0 1 _ (by decide +kernel) (sb r2 h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng h2) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h1) h4)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad h1 h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb h1 h4)
        · exact hU 2 4 _ (by decide +kernel) (ad h2 h4)
      · exact hU 0 3 _ (by decide +kernel) (ad (ad (ng r2) r3) h3)
      · exact hU 0 2 _ (by decide +kernel) (ad (ng h2) h3)
      · exact hE 0 4 _ (by decide +kernel) (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h3)
      · exact hU 0 1 _ (by decide +kernel) (sb r2 h3)
      · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad r2 h1) h2) h3)
      · rcases hb 1 4 0 2 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 (zs r2 2)) r3) (zs h1 2)) h2) (zs h3 2)) h4)
        · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) h1) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h1) h4)
        · exact hU 2 4 _ (by decide +kernel) (ad (ad (sb (ng r2) h1) h3) h4)
        · rcases hb 0 2 3 1 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hE 0 4 _ (by decide +kernel) (sb (sb r2 h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad r1 r2) h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad (zs r1 2) r3) h2) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (ad (zs r2 (-2)) r3) (zs h1 2)) h2) h4) (zs h5 2))
          · exact hU 2 4 _ (by decide +kernel) (sb h1 h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (ad r1 h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) (zs h1 2)) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb (ad (sb (zs r2 2) r3) (zs h1 2)) h2) (zs h3 2)) h4) (zs h5 2))
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad (sb r2 r3) h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ad (sb r1 r2) r3) h1) h4) h5)
        · exact hE 0 4 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h3) h4)
        · rcases hb 0 4 1 2 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 3 _ (by decide +kernel) (sb (sb (ad (ad (ad r1 r2) h1) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (zs r1 2) r2) h1) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb r1 r3) h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ng r2) h1) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) (zs h3 2)) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad r1 h1) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (sb (ad (zs r1 2) r2) (zs r3 2)) (zs h1 3)) (zs h3 2)) h4) (zs h5 2))
        · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (sb (ad r1 r2) r3) (zs h1 2)) h3) h4)
      · exact hU 1 4 _ (by decide +kernel) (sb (ad h1 h2) h3)
      · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng r1) r2) h3)
      · exact hE 2 4 _ (by decide +kernel) (sb (ad (sb r1 r3) h1) h3)
    · rcases hb 0 2 3 1 4 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 2 _ (by decide +kernel) (sb r2 h3)
      · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng r1) h2) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h3)
      · rcases hb 1 2 3 0 4 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · rcases hb 1 0 4 3 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (sb r2 h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad r3 h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ng h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (ad h1 h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r3 h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h2) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (ad (ad (zs r3 2) h1) h2) (zs h3 2)) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (ad (ad r2 h1) h2) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (zs r2 2) (zs r3 2)) h1) h2) h4) (zs h5 2))
        · exact hU 0 4 _ (by decide +kernel) (ad h2 h4)
        · rcases hb 1 3 0 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · rcases hb 1 0 2 4 3 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb r3 h4) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (zs r2 2) r3) h4) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (sb (ad (zs r2 (-2)) r3) (zs h1 2)) (zs h2 2)) (zs h3 4)) (zs h4 3)) h5) (zs h6 4))
            · exact hU 1 4 _ (by decide +kernel) (ad (ng h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (sb (ad (ad (zs r1 (-2)) (zs r2 4)) r3) h4) h5) (zs h6 4))
            · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (ad (ad (sb r2 r3) h1) h2) h3) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ad (ad (ad (ng r1) r2) r3) h1) h2) h4) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (ad (ad (sb (zs r2 6) (zs r3 3)) (zs h1 2)) (zs h2 2)) (zs h3 4)) h4) (zs h5 3)) (zs h6 4))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ad (ad (zs r2 (-2)) r3) (zs h1 2)) (zs h2 2)) h4) (zs h5 3)) (zs h6 4))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad (ad (sb (zs r2 2) r3) (zs h1 2)) (zs h2 2)) (zs h3 2)) h4) (zs h5 3)) (zs h6 2))
          · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h5)
          · rcases hb 1 0 4 3 2 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ad (sb (ad (sb (zs r1 (-4)) (zs r2 2)) (zs r3 9)) (zs h1 2)) (zs h2 2)) (zs h4 9)) (zs h5 5)) (zs h6 7))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (sb r1 r3) h2) h3) h4) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h6)
            · exact hU 1 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad (ng r1) (zs r2 2)) r3) h1) h2) h4) h5) h6)
            · exact hU 1 4 _ (by decide +kernel) (sb (ad (sb (ad (ad (ng r1) r3) h3) h4) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb (ad (sb (ad (zs r1 10) (zs r2 2)) (zs r3 19)) (zs h1 2)) (zs h2 2)) (zs h4 8)) (zs h5 4)) (zs h6 11))
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (sb (ad (ad (ad (ad (zs r1 (-5)) (zs r2 6)) r3) h1) (zs h2 4)) h4) (zs h5 2)) (zs h6 5))
            · exact hU 0 2 _ (by decide +kernel) (ad (ad (ad (sb (sb r1 r3) h2) h3) h5) h6)
            · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (sb (zs r2 2) r3) h1) h2) h3) h4) h5) h6)
            · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (zs r2 3) (zs r3 3)) h1) h2) h4) h5) (zs h6 2))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r1 r3) h1) h2) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (sb r3 h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ad (sb (zs r1 2) (zs r3 2)) h1) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb h3 h5)
          · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (ng r3) h1) h3) h5)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r3) h1) h2) h4)
        · rcases hb 2 1 0 4 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r3) h2) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (sb (ad h3 h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ng h1) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad r1 h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) r3) h1) h3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb r1 h1) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h1) h3) h5)
          · exact hU 1 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r1) r3) h1) h2) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (ng h1) h3) h4) h5)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb r2 h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (sb (ad r1 r2) r3) h1) h2) h4)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (ng r1) h2) h3) h4)
        · exact hU 0 3 _ (by decide +kernel) (sb h3 h4)
      · exact hU 1 3 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r3) h1) h2) h3)
      · rcases hb 0 4 1 2 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hE 1 4 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (sb (zs r1 (-4)) (zs r2 3)) (zs r3 2)) h1) h2) (zs h3 2)) (zs h4 5))
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng r3) h1) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (sb (sb (ng r1) (zs r3 2)) (zs h1 2)) h2) (zs h3 2)) (zs h4 3))
        · exact hE 3 4 _ (by decide +kernel) (sb (ad (sb r2 r3) h3) h4)
        · rcases hb 1 0 2 4 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · rcases hb 1 2 3 0 4 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (sb (sb (zs r1 2) r2) (zs r3 4)) (zs h1 2)) (zs h2 2)) (zs h3 4)) (zs h5 3)) (zs h6 7))
            · exact hU 0 4 _ (by decide +kernel) (ad h2 h6)
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad (ad (zs r1 (-4)) (zs r2 2)) (zs r3 2)) h1) h2) (zs h3 3)) (zs h5 5)) (zs h6 5))
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb (zs r1 2) r2) r3) h2) h4) h6)
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (ad (sb r2 r3) h1) h2) h3) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad h3 h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (sb (sb (sb (sb (zs r1 6) (zs r2 3)) (zs r3 3)) h1) (zs h2 4)) (zs h3 2)) (zs h4 5)) (zs h6 5))
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad (sb (zs r1 (-8)) (zs r2 2)) (zs r3 5)) (zs h1 8)) (zs h2 8)) (zs h3 6)) (zs h5 6)) (zs h6 11))
            · exact hU 1 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (zs r1 (-2)) r2) r3) (zs h2 2)) h4) h6)
            · exact hU 0 2 _ (by decide +kernel) (sb (sb (sb (sb (ad (ad (ad (ad (zs r1 (-2)) (zs r2 3)) r3) h1) (zs h2 2)) h3) (zs h4 3)) h5) (zs h6 3))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ad (sb (zs r1 2) (zs r3 2)) h1) h2) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (ng h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r2 h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad (ad (zs r1 (-2)) r2) (zs r3 2)) h1) h2) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h1) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad (zs r1 (-4)) (zs r3 4)) (zs h1 2)) (zs h2 2)) (zs h3 2)) (zs h4 3)) (zs h5 3))
          · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (sb (sb (ad (ng r1) (zs r2 3)) (zs r3 2)) (zs h1 2)) h2) (zs h3 2)) (zs h5 3))
          · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad (ad (zs r1 (-2)) r2) r3) h1) h2) h3) h4) h5)
        · exact hE 2 4 _ (by decide +kernel) (sb h1 h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (sb (ad (zs r1 (-4)) (zs r3 4)) (zs h1 2)) (zs h2 2)) h3) (zs h4 3))
        · exact hU 1 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r1) r3) h1) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (sb (ad (sb (zs r1 2) (zs r3 2)) (zs h1 4)) h2) h3) (zs h4 3))
      · exact hE 3 4 _ (by decide +kernel) (ad (ng h1) h3)
      · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h1) h2) h3)
      · exact hE 1 4 _ (by decide +kernel) (ad (ng h2) h3)
      · rcases hb 0 3 1 2 4 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb r3 h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng r3) h1) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ng r1) h3) h4)
        · exact hE 3 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) h1) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r1 r3) h1) h2) h4)
        · exact hE 2 4 _ (by decide +kernel) (ad (sb (sb r1 r2) h2) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (zs r1 (-2)) (zs r3 2)) h1) h2) h4)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r3) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (ng r1) r2) h3) h4)
    · exact hE 2 4 _ (by decide +kernel) (sb (ad (sb r1 r3) h1) h2)
  · rcases hb 0 2 3 4 1 (by decide) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
    · exact hU 1 2 _ (by decide +kernel) (sb r2 h2)
    · exact hE 1 4 _ (by decide +kernel) (ad (ad (ng r3) h1) h2)
    · exact hU 1 2 _ (by decide +kernel) (ad (sb (ng r1) h1) h2)
    · exact hU 1 4 _ (by decide +kernel) (ad (ng r1) h2)
    · exact hE 2 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h1) h2)
    · rcases hb 0 2 3 1 4 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 2 _ (by decide +kernel) (sb r2 h3)
      · exact hE 1 4 _ (by decide +kernel) (ad (ad (ng r3) h1) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h3)
      · rcases hb 1 2 3 0 4 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng h1) h2) h4)
        · rcases hb 1 0 4 3 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (sb (ad (ng r1) r3) h1) h3) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad r1 h2) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad r2 h2) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r3 h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ad (sb r1 r3) h2) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ad (sb (ad r1 r2) (zs r3 2)) h2) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (sb r1 r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ad r1 h2) h3) h4) h5)
        · rcases hb 1 2 4 3 0 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng h1) h2) h5)
          · rcases hb 1 0 3 2 4 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (sb r1 r2) h2) h4) h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h2) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb r1 (zs r2 2)) h1) h4) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad (sb (ng r2) h2) (zs h3 2)) h4) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad (ng r1) (zs r3 2)) h1) h4) h5) (zs h6 2))
            · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (ng r1) (zs r2 2)) h2) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb h3 h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) h1) h4) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb r1 (zs r3 2)) h1) (zs h3 2)) h4) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb (ad (ad r1 (zs r2 2)) h1) (zs h3 2)) h4) h5) (zs h6 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad r2 h2) h3) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (sb (ng r1) h1) h2) h3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb r2 r3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (ng r2) h1) h3) h4) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (ad (sb r2 r3) h2) h5)
          · rcases hb 1 0 4 3 2 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (sb (ad (zs r2 2) (zs h2 2)) h3) (zs h4 2)) h5) (zs h6 2))
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (sb (ad r2 h2) h3) h4) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ng h2) h3) h4) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb r1 r2) h2) h4) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb r3 h6)
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (ad (ad (ng r1) (zs r2 2)) h2) h4) h5) h6)
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (zs r3 2) h3) h5) (zs h6 2))
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (sb (ad (zs r2 4) (zs h1 2)) h3) (zs h4 2)) (zs h5 5)) (zs h6 4))
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (zs r2 2) (zs r3 2)) h3) h5) (zs h6 2))
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (ng r3) h1) h3) h4) h5)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h2) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (ng h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb r2 h3) h4)
        · rcases hb 3 1 4 0 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (zs r1 (-2)) r3) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h2) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ng h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb h2 h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (sb (ad (sb r1 r2) r3) h1) h2) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (zs r1 2) r3) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (sb (ad (ad (zs r1 (-3)) r2) r3) h1) h2) (zs h3 2)) h4) (zs h5 2))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (sb (ad (ng r1) r3) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ng h2) h3) h5)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h4)
        · exact hU 0 3 _ (by decide +kernel) (sb h3 h4)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h2) h3)
      · exact hE 1 4 _ (by decide +kernel) (sb h2 h3)
      · exact hU 3 4 _ (by decide +kernel) (ad (ng h2) h3)
      · rcases hb 0 2 4 1 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb r2 h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (sb (ad r1 (zs r2 2)) r3) (zs h2 2)) h3) (zs h4 2))
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ng r1) r3) h3) (zs h4 2))
        · exact hU 3 4 _ (by decide +kernel) (ad (ng r3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r3) (zs h2 2)) h3) (zs h4 2))
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) r3) (zs h1 2)) (zs h2 2)) h3) (zs h4 2))
        · rcases hb 1 0 3 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · rcases hb 1 2 3 0 4 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h5) h6)
            · exact hU 0 3 _ (by decide +kernel) (ad h3 h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (sb r1 r3) h3) (zs h5 2)) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ng r2) r3) h1) h4) h6)
            · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (sb (ad (ng r1) r3) (zs h1 2)) (zs h2 2)) h3) (zs h6 2))
            · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad (ng r1) r3) h1) h2) h3) h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) h2) h4) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad h3 h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (sb (ad (sb (zs r1 (-5)) (zs r2 4)) (zs r3 9)) (zs h1 8)) (zs h2 2)) (zs h3 3)) (zs h4 6)) (zs h6 6))
            · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (ad (sb (ad (sb (zs r1 (-4)) (zs r2 2)) (zs r3 5)) (zs h1 4)) h2) (zs h3 2)) (zs h4 3)) (zs h5 2)) (zs h6 3))
          · exact hU 0 3 _ (by decide +kernel) (ad h3 h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ng r2) r3) h1) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad r2 h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (ad r1 r2) r3) h1) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (sb (ad (sb (zs r1 (-5)) (zs r2 4)) (zs r3 9)) (zs h1 8)) (zs h2 2)) (zs h3 3)) (zs h4 6)) (zs h5 6))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (zs r1 (-3)) (zs r3 3)) (zs h1 2)) h3) (zs h4 2)) (zs h5 2))
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h2) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h2) h4)
        · exact hU 2 4 _ (by decide +kernel) (ad h3 h4)
      · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h3)
      · rcases hb 0 2 4 1 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb r2 h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hE 1 4 _ (by decide +kernel) (sb (ad r3 h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (sb h1 h2) h4)
        · exact hE 1 4 _ (by decide +kernel) (sb h2 h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h1) h3) h4)
        · exact hU 2 4 _ (by decide +kernel) (ad h3 h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h2) h3) h4)
    · rcases hb 3 0 2 4 1 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · rcases hb 3 4 2 0 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb (ad r2 h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ng h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad r2 h2) h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (sb (ad (ng r1) r2) h4)
        · rcases hb 0 2 3 1 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 1 2 _ (by decide +kernel) (sb r2 h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (sb (ad (ng r1) (zs r3 2)) h1) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (zs r1 (-2)) r3) h1) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (ad (ng r1) r2) r3) h2) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad (zs r1 (-2)) (zs r3 2)) h1) h2) h3) h4) h5)
          · exact hU 3 4 _ (by decide +kernel) (sb h2 h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r1) r3) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (zs r1 2) r3) h1) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) h1) h2) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad r1 h4) h5)
        · exact hE 2 4 _ (by decide +kernel) (sb h2 h4)
        · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ng r2) r3) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb h2 h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (ng r1) r3) h3) h4)
      · exact hU 0 3 _ (by decide +kernel) (ad (ad (ng r2) r3) h3)
      · rcases hb 2 0 3 4 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · rcases hb 0 2 3 1 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (sb (ng r1) r2) r3) h1) h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (sb (ad (ad (zs r2 2) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ad (sb r2 r3) h1) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ad (sb (ad r1 (zs r2 2)) r3) (zs h1 2)) h2) h3) h4) h5)
          · exact hE 2 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h1) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h1) h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (sb (ad (ad (sb (zs r2 2) r3) (zs h1 2)) (zs h2 2)) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (sb r1 r2) h3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (sb (ad (sb (ng r1) r2) (zs r3 2)) (zs h1 2)) h2) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (sb (ad (ad (sb (zs r2 2) r3) (zs h1 2)) h2) h3) h4) h5)
        · rcases hb 0 4 1 2 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (sb (ad (zs r1 4) (zs r2 2)) (zs r3 3)) (zs h1 4)) h3) (zs h4 2)) (zs h5 3))
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (sb r3 h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ad (sb (sb r1 r2) (zs r3 3)) h1) h3) (zs h4 2)) (zs h5 3))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (ng r2) h1) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (sb (ad (sb (zs r1 (-2)) r2) (zs r3 3)) (zs h1 5)) (zs h3 2)) h4) (zs h5 3))
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (ad (sb r1 r3) h1) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad r2 h1) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb r1 r3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ng h1) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad (sb (sb (ad (sb (ng r1) r2) (zs r3 2)) (zs h1 2)) h2) (zs h3 2)) h4) h5)
        · exact hE 1 4 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h1) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (ng h2) h4)
        · exact hE 0 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h1) h4)
        · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad r2 h1) h2) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb h3 h4)
        · exact hE 2 4 _ (by decide +kernel) (sb (ad (ad (sb r1 r3) h1) h2) h4)
        · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h3) h4)
      · exact hE 0 4 _ (by decide +kernel) (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h3)
      · exact hU 0 1 _ (by decide +kernel) (sb r2 h3)
      · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad r2 h1) h2) h3)
      · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h2) h3)
      · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (ng r1) r2) h1) h3)
      · exact hU 1 2 _ (by decide +kernel) (sb h2 h3)
      · exact hU 2 4 _ (by decide +kernel) (ad h1 h3)
    · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h2)
    · rcases hb 1 4 0 3 2 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r3) h1) h2) h3)
      · rcases hb 2 1 3 4 0 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (zs r1 2) r2) h3) h4)
        · exact hE 0 4 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h1) h3) h4)
        · rcases hb 1 0 4 3 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (zs r1 2) r2) h1) (zs h3 2)) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (ng h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb r1 r2) (zs r3 2)) h1) (zs h3 2)) h4) (zs h5 2))
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (sb (ng r1) h1) h3) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ad (ng r2) r3) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r3 h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h2) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb r2 r3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad (ad (sb r1 r2) (zs r3 2)) h1) (zs h2 2)) (zs h3 2)) (zs h4 3)) (zs h5 2))
          · exact hE 0 4 _ (by decide +kernel) (ad (ad (sb (ng h2) h3) h4) h5)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ng r1) r2) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad h2 h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ng h1) h4)
        · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r3) h2) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h2) h4)
        · rcases hb 1 0 2 4 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad (sb (ad (ng r1) r3) h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad r1 h1) h3) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (sb (ng r1) h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r2 h5)
          · exact hU 1 4 _ (by decide +kernel) (ad h4 h5)
          · exact hE 2 4 _ (by decide +kernel) (ad (sb (ad (sb (sb r1 r2) r3) h3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r2) r3) h2) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (sb (sb r2 r3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad r3 h4) h5)
      · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h3)
      · rcases hb 1 0 2 4 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad (ad (ad (ng r1) r2) r3) h2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (ng h1) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r2) h2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb r2 h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (ng r2) h1) h3) h4)
        · rcases hb 0 4 1 2 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (zs r1 (-3)) (zs r3 2)) (zs h1 2)) h2) h4) (zs h5 2))
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ng r2) h3) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r1) (zs r2 2)) (zs r3 2)) h2) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ng h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ad (sb (sb (zs r1 2) r2) r3) h1) h2) h3) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (zs r1 (-2)) r2) (zs r3 2)) h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h1) h3) h5)
          · exact hE 2 4 _ (by decide +kernel) (sb h1 h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (sb r1 (zs r2 2)) h2) (zs h3 2)) h4) (zs h5 2))
          · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (ad (ng r1) r2) r3) h2) h4) h5)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (ng h1) h3) h4)
        · exact hE 0 4 _ (by decide +kernel) (ad (sb (ad (sb (zs r2 2) r3) h1) h3) h4)
        · exact hU 0 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h1) h3) h4)
      · exact hU 0 3 _ (by decide +kernel) (ad (ad r1 h1) h3)
      · exact hU 1 4 _ (by decide +kernel) (sb (ad (sb (ad (zs r1 (-2)) (zs r3 2)) h1) h2) h3)
      · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (ad (ad (zs r1 (-2)) r2) r3) h1) h2) h3)
      · exact hU 0 2 _ (by decide +kernel) (sb r3 h3)
      · rcases hb 2 1 0 4 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad h3 h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (ng r1) h1) h3) h4)
        · rcases hb 0 3 1 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ad (zs r1 (-3)) r2) (zs h2 3)) (zs h3 2)) h4) (zs h5 4))
          · exact hU 0 3 _ (by decide +kernel) (sb (sb (ad (ad r2 r3) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb r1 r2) (zs r3 2)) h2) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (ad r1 r2) r3) h1) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad r2 h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (ad (sb (sb (sb (zs r1 5) (zs r2 3)) (zs r3 4)) (zs h2 5)) (zs h3 2)) (zs h4 3)) (zs h5 4))
          · exact hE 2 4 _ (by decide +kernel) (ad (sb (sb r1 r2) h2) h5)
          · exact hE 2 4 _ (by decide +kernel) (sb h1 h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (ad (sb (ad r1 r2) (zs r3 4)) (zs h1 4)) h2) (zs h3 2)) (zs h4 3)) (zs h5 4))
          · exact hE 0 4 _ (by decide +kernel) (ad (sb r3 h4) h5)
        · exact hU 0 2 _ (by decide +kernel) (ad r1 h4)
        · exact hU 0 3 _ (by decide +kernel) (sb (sb (ad (ad (ad (ad (ng r1) r2) r3) h1) h2) h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (sb r1 r3) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb (ad r1 h1) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r2) h2) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad r2 h1) h2) h3) h4)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h3)
    · exact hU 2 4 _ (by decide +kernel) (ad h1 h2)
  · rcases hb 0 2 4 1 3 (by decide) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
    · exact hU 1 2 _ (by decide +kernel) (sb r2 h2)
    · exact hE 2 4 _ (by decide +kernel) (ad (ng r2) h2)
    · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h2)
    · exact hU 1 2 _ (by decide +kernel) (ad (sb (ng r1) h1) h2)
    · rcases hb 2 1 4 0 3 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h3)
      · exact hU 0 1 _ (by decide +kernel) (ad (ng h2) h3)
      · rcases hb 3 1 4 0 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (ad r1 r2) r3) h3) h4)
        · exact hE 0 4 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h3) h4)
        · exact hU 2 3 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h3) h4)
        · rcases hb 0 2 3 1 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 1 2 _ (by decide +kernel) (sb r2 h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 (zs r2 2)) r3) h1) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (sb r1 r2) (zs r3 2)) h1) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb (sb r2 r3) h2) h3) h4) h5)
          · exact hE 3 4 _ (by decide +kernel) (sb h2 h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (ad (sb (ad (sb (ad (zs r2 (-2)) (zs r3 2)) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad (sb r1 r2) h1) (zs h2 2)) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad r1 (zs r2 5)) (zs r3 4)) (zs h1 3)) (zs h3 2)) (zs h4 3)) (zs h5 2))
          · exact hE 0 4 _ (by decide +kernel) (ad (sb r2 h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb r2 r3) h1) h2) h5)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h1) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb (ad (ng h2) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad h2 h4)
        · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad r1 r2) r3) h1) h4)
      · exact hE 0 4 _ (by decide +kernel) (sb (ad (ad r1 h1) h2) h3)
      · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h3)
      · exact hU 0 3 _ (by decide +kernel) (ad r1 h3)
      · exact hU 1 2 _ (by decide +kernel) (ad (ng h1) h3)
      · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (sb (ad r1 r2) r3) h1) h2) h3)
      · exact hE 1 4 _ (by decide +kernel) (sb h1 h3)
      · rcases hb 2 0 4 1 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · rcases hb 0 2 3 1 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 3 _ (by decide +kernel) (sb (sb (ad (ad r1 r2) h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb r1 r3) h1) h3) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (sb (ad (ad (zs r1 2) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad (zs r1 2) r2) r3) (zs h1 2)) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) r3) h1) h3) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h1) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (sb (ad (ad (sb (zs r1 2) r3) (zs h1 2)) (zs h2 2)) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (ad (ng r1) r2) h3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (ad (sb (sb (ad (zs r1 (-2)) (zs r3 2)) (zs h1 2)) h2) h3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) (zs h1 2)) h2) h3) h5)
        · exact hU 0 1 _ (by decide +kernel) (ad (ng h2) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h1) h4)
        · exact hE 0 4 _ (by decide +kernel) (sb (ad (ad r1 h1) h2) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · rcases hb 0 3 1 4 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad r1 r3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb h1 h3) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad r1 r2) h1) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ng r2) r3) h1) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb r3 h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (sb (ad (ad (sb (ad r1 r2) r3) (zs h1 2)) h2) (zs h3 2)) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (sb (ad (ng r2) (zs r3 2)) h1) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (ad (ng h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (sb (ad r1 r2) r3) (zs h1 2)) h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad r1 h1) h2) h3) h5)
        · exact hU 1 3 _ (by decide +kernel) (ad (ng h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (ad (sb r2 r3) h1) h2) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad r1 r2) r3) h1) h2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h4)
    · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h1) h2)
    · rcases hb 0 2 3 1 4 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ng r1) h1) h2) h3)
      · exact hU 1 4 _ (by decide +kernel) (sb (ad r2 h2) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h3)
      · rcases hb 1 2 3 0 4 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng h1) h2) h4)
        · rcases hb 1 0 4 3 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad r2 h2) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (ng r1) h1) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h1) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r3 h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ng r2) h1) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ad (sb (ng r3) h1) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (sb (ng r2) h1) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) h1) h4) h5)
        · rcases hb 1 2 4 3 0 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng h1) h2) h5)
          · rcases hb 1 0 3 2 4 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (sb (ad (ng r1) r3) h1) h3) h4) h5) (zs h6 2))
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb (ng r1) h1) h3) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad (ad (ad (ng r1) (zs r2 2)) r3) h1) (zs h2 2)) h3) (zs h4 3)) h5) (zs h6 4))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad (ad (sb r1 r3) h1) h3) h4) h5) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad (sb (sb (zs r1 3) (zs r2 2)) (zs r3 3)) h1) (zs h2 2)) h3) (zs h4 3)) h5) (zs h6 4))
            · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (zs r1 (-2)) r2) r3) h1) h3) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb h3 h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ng h2) h3) h4) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (ad (ad (ad (ad (zs r1 3) (zs r2 2)) r3) h1) (zs h2 2)) (zs h3 7)) h4) (zs h5 3)) (zs h6 4))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ad (ad (sb (sb (zs r1 3) (zs r2 2)) (zs r3 3)) h1) (zs h2 2)) h3) h4) (zs h5 3)) (zs h6 4))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (ng r1) r3) h1) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (sb (ng r1) h1) h2) h3) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h2) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb r1 r3) h2) h4) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (ad (sb (ng r1) h1) h3) h5)
          · rcases hb 1 0 4 3 2 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ad (sb (sb (ad (sb (zs r1 (-10)) (zs r2 2)) (zs r3 10)) (zs h1 8)) (zs h2 2)) (zs h3 5)) (zs h4 10)) (zs h5 5)) (zs h6 8))
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (sb (ad (ng r1) r3) h1) h4) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (ad (ad (zs r1 2) r2) r3) (zs h1 3)) h2) (zs h3 2)) (zs h4 4)) (zs h5 2)) (zs h6 5))
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb (ad (sb (ad (sb (zs r1 2) (zs r2 4)) r3) (zs h1 2)) h2) (zs h3 2)) h4) (zs h5 2)) (zs h6 5))
            · exact hU 0 1 _ (by decide +kernel) (sb (sb (sb (ad (ad (sb (ad (ad (zs r1 (-3)) r2) r3) (zs h1 2)) h2) (zs h3 3)) h4) (zs h5 2)) (zs h6 5))
            · exact hU 0 1 _ (by decide +kernel) (sb r3 h6)
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (ad (sb (ad (ad (zs r1 (-2)) r2) r3) h1) h3) h4) h5) h6)
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (sb (sb (ad (sb (ng r1) r2) (zs r3 6)) h2) (zs h3 2)) h4) (zs h5 3)) (zs h6 5))
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (ad (sb (ad (ad (zs r1 (-2)) (zs r2 2)) (zs r3 2)) (zs h2 2)) h3) (zs h4 2)) (zs h5 5)) (zs h6 4))
            · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (sb (ad (ad (sb (zs r1 2) (zs r2 2)) (zs r3 2)) (zs h2 2)) (zs h3 3)) (zs h4 2)) (zs h5 3)) (zs h6 4))
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (sb (ad r1 r2) (zs r3 2)) h2) h4) h5)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h2) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb (ad r1 r2) r3) h1) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (ng r1) h1) h2) h3) h4)
        · rcases hb 3 1 4 0 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (ad (zs r1 (-2)) r3) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad r1 h1) h3) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ng h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (zs r2 2) r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb (ad (ad (sb (ad (zs r1 3) r2) r3) h1) h2) (zs h3 2)) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (zs r1 2) r3) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad (ng r1) (zs r2 3)) r3) h1) h2) h4) (zs h5 2))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb (ng r1) h1) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (ad (ad (sb (ad r1 (zs r2 2)) r3) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad r1 r2) r3) h1) h5)
        · exact hU 1 4 _ (by decide +kernel) (ad (sb (ad r2 h2) h3) h4)
        · exact hU 0 3 _ (by decide +kernel) (sb h3 h4)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h2) h3)
      · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h1) h3)
      · exact hE 3 4 _ (by decide +kernel) (ad (ng h2) h3)
      · rcases hb 0 2 3 4 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ng r1) h1) h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ng r1) r3) h3) (zs h4 2))
        · exact hE 3 4 _ (by decide +kernel) (ad (ng r3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (ad r1 (zs r2 2)) r3) (zs h2 2)) h3) (zs h4 2))
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ad (sb r2 r3) h1) h2) h3) (zs h4 2))
        · rcases hb 1 0 3 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · rcases hb 1 2 3 0 4 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (ad (zs r2 3) (zs h1 2)) (zs h2 2)) (zs h5 3)) (zs h6 5))
            · exact hU 0 3 _ (by decide +kernel) (ad h3 h6)
            · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad (ad (zs r1 (-2)) r2) r3) h1) h2) h3) (zs h5 2)) (zs h6 2))
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ng r2) r3) h1) h4) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ad (sb r2 r3) h1) h2) h3) (zs h6 2))
            · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad (ng r1) r3) h1) h2) h3) h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (ng r1) r3) h1) h4) h6)
            · exact hU 0 1 _ (by decide +kernel) (sb (ad h3 h5) h6)
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (sb (ad (sb (zs r1 (-2)) r2) (zs r3 3)) (zs h1 3)) h2) h3) (zs h4 2)) (zs h6 2))
            · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (ad (sb (ad (sb (zs r1 (-4)) (zs r2 2)) (zs r3 5)) (zs h1 4)) h2) (zs h3 2)) (zs h4 3)) (zs h5 2)) (zs h6 3))
          · exact hU 0 3 _ (by decide +kernel) (ad h3 h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb r1 r3) h2) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ng r2) r3) h1) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad r2 h2) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) r3) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb (ad r1 r2) r3) h1) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (sb (ad (sb (zs r1 (-2)) r2) (zs r3 3)) (zs h1 3)) h2) h3) (zs h4 2)) (zs h5 2))
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb (sb (ad (sb (zs r1 (-13)) (zs r2 2)) (zs r3 15)) (zs h1 8)) (zs h2 2)) (zs h3 5)) (zs h4 10)) (zs h5 10))
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (ng r1) r3) (zs h2 2)) h3) (zs h4 2))
        · exact hE 1 4 _ (by decide +kernel) (ad (ng h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (ng r1) r3) h1) h3) h4)
        · exact hE 2 4 _ (by decide +kernel) (sb (ad (sb r1 r3) h2) h4)
      · rcases hb 0 2 3 4 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ng r1) h1) h2) h4)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) (zs r3 2)) h1) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h2) h4)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) r3) h1) h2) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (sb h3 h4)
        · exact hE 2 4 _ (by decide +kernel) (sb (ad (sb r1 r3) h2) h4)
      · exact hE 2 4 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h1) h3)
    · rcases hb 1 4 0 3 2 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · rcases hb 1 0 2 4 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hE 0 4 _ (by decide +kernel) (sb h3 h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ng h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (ng h1) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb r2 h4)
        · rcases hb 0 3 1 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (sb (ad r1 (zs r3 2)) h2) h4) (zs h5 2))
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (ad (ng r1) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad r2 h2) h3) h5)
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (ad (ng r1) r3) h1) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad h1 h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (sb r1 r2) r3) h2) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (sb r3 h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb r3 h1) h4) h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (ad (ng r1) r2) h2) h5)
        · exact hU 1 3 _ (by decide +kernel) (ad (ad (ad (sb (ng r1) h1) h2) h3) h4)
        · exact hE 3 4 _ (by decide +kernel) (ad (sb r2 r3) h4)
        · exact hU 0 3 _ (by decide +kernel) (ad (ad (ad (sb (ad (ng r1) r2) h1) h2) h3) h4)
        · exact hE 0 4 _ (by decide +kernel) (sb (sb (sb (ad r1 h1) h2) h3) h4)
      · rcases hb 2 1 4 0 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (zs r1 2) r2) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (sb r2 r3) h1) h2) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ng r1) r2) h3) h4)
        · rcases hb 1 4 2 0 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 1 3 _ (by decide +kernel) (ad (ad (sb (ad (sb (ad (zs r1 (-2)) r2) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb (sb r2 r3) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad r1 h1) h3) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) (zs r2 2)) r3) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad h2 h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) h2) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad r2 h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb r1 r2) h1) h4) (zs h5 2))
          · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r2) h3) h4) h5)
        · exact hU 1 3 _ (by decide +kernel) (ad h2 h4)
        · exact hU 0 3 _ (by decide +kernel) (ad r1 h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ng h1) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 h2) h4)
        · exact hE 1 4 _ (by decide +kernel) (sb h1 h4)
        · rcases hb 1 0 2 4 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 3 _ (by decide +kernel) (sb (sb (ad (ad r1 h1) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (ad (ad (sb (ng r1) h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad r1 h1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r2 h5)
          · exact hU 1 4 _ (by decide +kernel) (ad (ad (ad (ad (ng r3) h2) h3) h4) h5)
          · exact hU 1 3 _ (by decide +kernel) (ad (ng h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (ad (sb r2 r3) h2) h3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb r2 h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad h2 h3) h4) h5)
      · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h3)
      · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h1) h3)
      · rcases hb 2 1 0 4 3 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h4)
        · exact hU 0 3 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r2) h2) h3) h4)
        · rcases hb 0 3 1 4 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (ad (sb (ad (ng r1) r2) (zs r3 2)) h2) h4) (zs h5 2))
          · exact hE 0 4 _ (by decide +kernel) (ad (sb (ng r1) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ad (ng r1) (zs r2 3)) h2) (zs h3 2)) (zs h4 3)) (zs h5 4))
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad r1 (zs r2 3)) (zs r3 2)) (zs h1 2)) h2) h4) (zs h5 2))
          · exact hU 1 4 _ (by decide +kernel) (ad h1 h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (sb (sb (ad (sb r1 r2) r3) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad (sb (zs r2 2) (zs r3 2)) h1) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb (sb (zs r1 3) r2) h2) (zs h3 2)) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb (sb (ad (sb (zs r1 3) (zs r2 5)) (zs r3 4)) (zs h1 4)) (zs h2 3)) (zs h3 2)) h4) (zs h5 4))
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad (zs r1 3) (zs r2 3)) (zs r3 4)) (zs h1 4)) h2) (zs h3 2)) h4) (zs h5 4))
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (sb (ad (zs r1 (-2)) r2) h1) h2) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad r1 h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad (ad (sb (zs r1 2) r3) h1) h3) h4)
        · exact hE 0 4 _ (by decide +kernel) (ad (sb (ng h1) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad h3 h4)
        · exact hU 0 1 _ (by decide +kernel) (sb (ad r1 h1) h4)
        · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad r1 h1) h3) h4)
      · exact hE 1 4 _ (by decide +kernel) (sb (ad (ng r1) r3) h3)
      · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (ad (ng r2) r3) h1) h2) h3)
      · exact hU 0 2 _ (by decide +kernel) (sb r3 h3)
      · exact hE 0 4 _ (by decide +kernel) (ad (sb (sb (ad (ng r2) r3) h1) h2) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (sb (ng r1) r2) (zs r3 2)) h1) h3)
    · exact hE 1 4 _ (by decide +kernel) (sb h1 h2)
    · exact hU 2 3 _ (by decide +kernel) (sb h1 h2)
  · rcases hb 0 2 3 4 1 (by decide) with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
    · exact hU 1 2 _ (by decide +kernel) (sb r2 h2)
    · exact hU 2 3 _ (by decide +kernel) (sb r3 h2)
    · exact hU 3 4 _ (by decide +kernel) (ad (ad (ng r3) h1) h2)
    · exact hU 1 4 _ (by decide +kernel) (ad (ng r1) h2)
    · rcases hb 0 2 4 1 3 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 2 _ (by decide +kernel) (sb r2 h3)
      · exact hE 2 4 _ (by decide +kernel) (ad (ng r2) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h3)
      · exact hU 3 4 _ (by decide +kernel) (ad (ng r3) h3)
      · exact hU 3 4 _ (by decide +kernel) (ad (sb h1 h2) h3)
      · rcases hb 0 3 4 1 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad r1 r3) h2) h3) (zs h4 2))
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) h1) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad r2 h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (sb (ad (sb (ng r2) h1) h2) h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (sb h2 h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (sb (ad (sb r1 r2) h2) h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (sb (ad (sb h1 h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (ad (ad (ng r1) r2) h1) h2) h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad h3 h4)
      · exact hU 2 4 _ (by decide +kernel) (ad (ng h2) h3)
      · rcases hb 0 4 3 1 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (ad (sb (ad (ng r1) r2) r3) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h4)
        · exact hU 2 4 _ (by decide +kernel) (ad (ng r2) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ng h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (sb (sb r1 r2) h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (sb h1 h3) h4)
        · exact hU 1 4 _ (by decide +kernel) (ad h2 h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ad (ad (ng h1) h2) h3) h4)
      · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (sb r2 r3) h1) h2) h3)
      · exact hE 1 4 _ (by decide +kernel) (ad (ng h1) h3)
    · rcases hb 2 1 4 0 3 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng r1) r2) h3)
      · rcases hb 1 0 4 3 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (sb (ad r1 r2) r3) h1) (zs h2 2)) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h4)
        · rcases hb 0 3 1 2 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb r3 h2) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (sb (ad (sb (ng r1) (zs r2 2)) r3) h1) h2) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (ng r2) h2) h3) h5)
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad r1 h2) h4) h5)
          · exact hE 1 4 _ (by decide +kernel) (sb (ad (sb r2 r3) h2) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb (ad (ng r2) r3) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (sb r1 r3) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad (ng r2) r3) h1) h2) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (sb r2 h4) h5)
          · exact hE 1 4 _ (by decide +kernel) (ad (sb (sb (ad (ng r1) r3) h1) h2) h5)
        · exact hU 0 3 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb r3 h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (zs r2 2) r3) h1) (zs h2 2)) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (ad (sb r2 r3) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad h3 h4)
        · exact hU 2 4 _ (by decide +kernel) (ad (ad (ng r2) r3) h4)
      · rcases hb 3 0 2 4 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb r2 r3) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (zs r2 2) r3) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad h1 h4)
        · rcases hb 2 0 4 3 1 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (ad (ad (sb (ad (ng r1) r3) h3) h4) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad r1 (zs r2 2)) (zs r3 2)) h1) (zs h2 2)) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (ad r1 r2) h1) h2) (zs h3 2)) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (sb (ad (ng r1) r2) h1) h2) h4) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ng h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb r3 h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb r2 r3) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (sb (ad (sb (ng r1) r2) (zs r3 2)) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (ad r1 r2) (zs r3 2)) h1) h2) h4) (zs h5 2))
        · exact hU 0 1 _ (by decide +kernel) (sb r2 h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · rcases hb 2 4 0 3 1 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (sb (ad r1 r2) r3) h1) (zs h2 2)) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad r1 r2) r3) h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (ad (ad (ad r1 r3) h1) h2) h3) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb (sb (ad (ng r1) r3) h1) h2) h3) h4) (zs h5 2))
          · exact hU 2 4 _ (by decide +kernel) (sb (ad (ad (sb (ng r1) h2) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (sb (ad (ng r1) r3) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ng h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ad (ad (sb (ad r1 (zs r2 2)) (zs r3 3)) h1) h2) h3) h4) (zs h5 2))
          · exact hU 1 2 _ (by decide +kernel) (sb h4 h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r3 h4) h5)
        · exact hU 1 2 _ (by decide +kernel) (sb h2 h4)
        · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng r1) r2) h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h4)
      · exact hU 0 1 _ (by decide +kernel) (ad (sb (ng h1) h2) h3)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h3)
      · exact hU 0 3 _ (by decide +kernel) (ad r1 h3)
      · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) h1) h2) h3)
      · rcases hb 3 1 4 2 0 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (sb (zs r1 (-2)) r2) (zs r3 2)) h2) h3) (zs h4 2))
        · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (ng r2) r3) h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (zs r2 2) r3) h2) h3) h4)
        · rcases hb 0 4 1 2 3 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (sb (ad (zs r2 (-3)) (zs r3 4)) (zs h1 2)) (zs h2 3)) (zs h3 3)) (zs h4 2)) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb (ad (sb (ng r1) (zs r2 2)) (zs r3 2)) h1) (zs h2 2)) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (sb (ng r2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (sb (ad (ng r2) (zs r3 2)) h2) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (sb (ad r1 (zs r2 2)) (zs r3 2)) h1) (zs h2 2)) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad r2 h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad r2 (zs h1 2)) h2) h3) (zs h5 2))
          · exact hU 2 4 _ (by decide +kernel) (ad (ad (ad (sb r1 r3) h1) h2) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (ad (sb (sb (ad (sb (ng r1) r2) (zs r3 2)) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb r2 (zs h1 2)) h2) h3) (zs h5 2))
        · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (zs r1 2) r2) h2) h3) (zs h4 2))
        · exact hE 0 4 _ (by decide +kernel) (ad (sb (sb r1 r2) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad r1 h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (ad r2 h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad (sb r2 r3) h1) h2) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb r3 h1) h2) h4)
      · exact hU 1 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h2) h3)
      · exact hE 0 4 _ (by decide +kernel) (ad (ng h1) h3)
    · rcases hb 0 2 4 1 3 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact hU 1 2 _ (by decide +kernel) (sb r2 h3)
      · exact hE 2 4 _ (by decide +kernel) (ad (ng r2) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (ng r1) h3)
      · exact hU 3 4 _ (by decide +kernel) (ad (ng r3) h3)
      · rcases hb 0 3 4 1 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (sb (ad (ad r1 r3) h1) h2) h3) (zs h4 2))
        · exact hU 1 2 _ (by decide +kernel) (sb (ad r2 h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ad (sb (ng r1) r3) h1) h2) h3) (zs h4 2))
        · exact hE 1 4 _ (by decide +kernel) (ad (ad (sb (ng r2) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (sb (sb (ad (ng r1) (zs r2 2)) r3) h1) h2) h3) (zs h4 2))
        · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb h1 h2) h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (ad (sb (ad (sb r1 r2) h1) h2) h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (sb (sb h2 h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (sb (ad (ad (ng r1) r2) h2) h3) h4)
        · rcases hb 1 2 0 3 4 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (ad h2 h5)
          · rcases hb 1 0 4 2 3 (by decide) with h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6 | h6
            · exact hU 1 2 _ (by decide +kernel) (sb h5 h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb (ad (ad (sb (ad (zs r1 (-2)) r2) (zs r3 2)) (zs h1 2)) (zs h2 2)) (zs h3 5)) (zs h4 4)) (zs h5 3)) (zs h6 7))
            · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (sb (ad (sb (sb (zs r1 2) r2) (zs r3 2)) (zs h1 2)) h2) (zs h3 2)) h4) h5) (zs h6 3))
            · exact hU 0 1 _ (by decide +kernel) (sb (ad (ad (ad (ad (ad (ad (sb (zs r1 3) (zs r2 7)) (zs r3 10)) h1) h2) h3) (zs h4 9)) (zs h5 6)) (zs h6 11))
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (ad (ad (sb (sb (zs r1 3) (zs r2 7)) r3) h1) h2) (zs h3 10)) (zs h4 2)) (zs h5 6)) (zs h6 11))
            · exact hU 0 3 _ (by decide +kernel) (ad (ad (sb r1 r2) h5) h6)
            · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb (sb (sb (sb (zs r1 2) r2) (zs r3 2)) h1) h2) h3) h4) (zs h5 2)) (zs h6 3))
            · exact hU 1 2 _ (by decide +kernel) (ad (ad (sb (ad (sb r1 r3) h1) h2) (zs h3 3)) (zs h6 2))
            · exact hU 1 2 _ (by decide +kernel) (ad (sb (ad (sb (sb (sb (zs r2 2) (zs r3 2)) h1) h2) (zs h3 2)) h4) (zs h6 3))
            · exact hU 1 2 _ (by decide +kernel) (sb (ad h1 h3) h6)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (ad (ad (sb (ad (sb r1 r2) r3) h1) h3) (zs h4 2)) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb h3 h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb r2 r3) h5)
          · exact hU 1 2 _ (by decide +kernel) (ad (sb (sb (sb (ad (sb (ad (ng r1) (zs r2 2)) r3) h1) h2) h3) (zs h4 2)) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (sb r3 h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad (ad (sb (ad (sb r1 r2) r3) h1) h2) (zs h4 2)) h5)
          · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ad (sb (sb r1 r3) h1) h2) h3) (zs h4 2)) (zs h5 2))
      · exact hU 3 4 _ (by decide +kernel) (sb h2 h3)
      · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h2) h3)
      · rcases hb 0 3 4 2 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb r3 h4)
        · exact hU 1 3 _ (by decide +kernel) (ad (ad (ng r1) h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (sb (ng r2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad r2 h2) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r2) h1) h2) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (sb (ad (sb r1 r2) h1) h3) h4)
        · exact hE 1 4 _ (by decide +kernel) (ad (sb (sb (ad (ng r2) r3) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h3) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (ng h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb h2 h4)
      · exact hU 2 3 _ (by decide +kernel) (ad (ng h1) h3)
      · exact hE 1 4 _ (by decide +kernel) (ad (ng h1) h3)
    · exact hU 2 4 _ (by decide +kernel) (ad h1 h2)
    · rcases hb 3 0 2 4 1 (by decide) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      · rcases hb 1 0 3 4 2 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (ad (ng r1) r3) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad h2 h4)
        · exact hE 0 4 _ (by decide +kernel) (ad (sb (sb r1 r3) h3) h4)
        · rcases hb 0 4 3 1 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (ad (ad (ad (zs r1 (-2)) r2) r3) h1) h2) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (ad (sb (sb (sb (sb r1 r2) r3) h1) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb r1 r2) r3) h2) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad (sb (ng r2) h2) h3) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb (sb (sb (sb (zs r1 4) (zs r2 3)) (zs r3 2)) (zs h1 2)) h2) h3) (zs h4 3)) (zs h5 2))
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (ad (ad (ad (ng r1) r2) r3) h2) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (ad (ad (zs r1 (-2)) (zs r2 2)) r3) h1) h2) h3) h4) h5)
          · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (ad (ad (ad (ng r1) r2) r3) h2) h3) h4) h5)
          · exact hU 0 4 _ (by decide +kernel) (sb (ad h2 h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad r3 h3) h4) h5)
        · exact hU 0 2 _ (by decide +kernel) (ad h3 h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (ad h1 h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (ad (sb (sb r1 r2) h2) h3) h4)
        · exact hU 1 3 _ (by decide +kernel) (sb (ad (sb (ad (ng r1) r3) h1) h2) h4)
        · exact hU 1 2 _ (by decide +kernel) (sb (ad (ad (ng r1) r2) h2) h4)
        · exact hU 1 4 _ (by decide +kernel) (sb (ad (ad (ad (ng r1) r2) h1) h2) h4)
      · exact hU 0 3 _ (by decide +kernel) (ad (ad (ng r2) r3) h3)
      · exact hU 0 4 _ (by decide +kernel) (ad h1 h3)
      · exact hU 0 2 _ (by decide +kernel) (ad (ng h2) h3)
      · exact hU 0 1 _ (by decide +kernel) (sb r2 h3)
      · rcases hb 0 3 4 2 1 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hE 0 4 _ (by decide +kernel) (ad (ad (ng r3) h3) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad (sb (ad (ad (ng r1) r3) h2) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (ng r1) (zs r2 2)) (zs r3 2)) h1) h2) h3) (zs h4 2))
        · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (sb (ng r1) h1) h2) h3) (zs h4 2))
        · exact hU 0 2 _ (by decide +kernel) (ad (sb r3 h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad (sb (ad (ad (ng r1) r2) r3) h1) h2) h3) h4)
        · exact hU 1 2 _ (by decide +kernel) (ad (ng h2) h4)
        · rcases hb 1 0 4 3 2 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hU 1 2 _ (by decide +kernel) (sb (sb (sb (ad (sb (ad (ad (zs r1 (-2)) r2) (zs r3 2)) h1) h2) (zs h3 2)) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (ad (ad (sb (ad (sb (sb (zs r1 2) r2) (zs r3 2)) h1) h2) (zs h3 2)) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r3) h5)
          · exact hE 1 4 _ (by decide +kernel) (ad (ad (sb (sb (sb r1 r2) r3) h2) h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad r2 h3) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (sb r3 h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb (ad (ng r2) (zs r3 2)) (zs h1 2)) (zs h3 3)) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (sb (ad (sb (ad (ng r2) (zs r3 2)) h3) h4) (zs h5 2))
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (sb r3 h1) h3) h4) h5)
          · exact hE 0 4 _ (by decide +kernel) (ad (ad (sb (sb r1 r2) h2) h3) h5)
        · exact hU 0 1 _ (by decide +kernel) (sb (sb (ad r3 h2) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (sb (sb (ad (ad (ng r1) r2) r3) h1) h3) h4)
      · rcases hb 1 3 2 4 0 (by decide) with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
        · exact hU 3 4 _ (by decide +kernel) (ad (ad (ng r3) h3) h4)
        · exact hU 0 1 _ (by decide +kernel) (ad (sb r1 r2) h4)
        · exact hE 2 4 _ (by decide +kernel) (ad (ad (sb (sb (sb r1 r2) r3) h2) h3) h4)
        · rcases hb 0 3 4 2 1 (by decide) with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
          · exact hE 0 4 _ (by decide +kernel) (ad (ad (sb (sb (ng r1) r3) h1) h3) (zs h5 2))
          · exact hU 0 3 _ (by decide +kernel) (sb (ad (ad (sb (sb r1 h1) h2) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (sb (sb (sb (ad (ad (ad (zs r1 (-2)) (zs r2 4)) (zs r3 4)) (zs h2 4)) (zs h3 3)) h4) (zs h5 4))
          · exact hU 0 1 _ (by decide +kernel) (ad (ng h3) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ad (ad (zs r1 (-2)) (zs r3 8)) (zs h1 8)) (zs h2 8)) (zs h3 11)) (zs h4 5)) (zs h5 8))
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ad (sb (sb (sb (zs r1 2) r2) r3) (zs h2 2)) h3) h4) h5)
          · exact hU 0 3 _ (by decide +kernel) (ad (sb r3 h3) h5)
          · exact hE 0 4 _ (by decide +kernel) (sb (sb (sb (ad (ad (ad (ad (zs r1 (-3)) (zs r2 2)) (zs r3 3)) h1) (zs h2 4)) (zs h3 3)) (zs h4 2)) (zs h5 2))
          · exact hU 0 2 _ (by decide +kernel) (ad (ad (ad (sb (sb (sb r1 r3) h1) (zs h2 2)) h3) h4) h5)
          · exact hU 0 1 _ (by decide +kernel) (ad (sb (sb (ad (ad (ad (zs r1 (-10)) (zs r2 8)) (zs r3 8)) (zs h2 8)) (zs h3 11)) (zs h4 5)) (zs h5 8))
        · exact hE 0 4 _ (by decide +kernel) (sb (ad (sb (sb (ad (ng r1) (zs r2 2)) r3) h1) h3) (zs h4 2))
        · exact hU 0 1 _ (by decide +kernel) (ad (sb (ad r1 h1) h3) h4)
        · exact hU 0 2 _ (by decide +kernel) (ad (sb r1 h2) h4)
        · exact hU 3 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h1) h4)
        · exact hU 0 4 _ (by decide +kernel) (ad r2 h4)
        · exact hU 0 3 _ (by decide +kernel) (ad (sb r3 h1) h4)
      · exact hU 3 4 _ (by decide +kernel) (ad (ad (sb r2 r3) h1) h3)
      · exact hU 1 4 _ (by decide +kernel) (ad (ad (ng r1) r2) h3)
      · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h3)
    · exact hU 1 3 _ (by decide +kernel) (ad (sb (ad (ng r1) r3) h1) h2)

/-! ## CC_5 in an arbitrary additive commutative group -/

/-- Pairing a difference of two basis vectors with a family. -/
lemma sP {Γ : Type} [AddCommGroup Γ] (w : Fin 5 → Γ) (i k : Fin 5) :
    ∑ j, (Pi.single i 1 - Pi.single k 1 : Fin 5 → ℤ) j • w j = w i - w k := by
  simp [sub_smul, Finset.sum_sub_distrib, Pi.single_apply]

/-- CC_5 under the root normalisation: four diagonal cells with one value and every bijection
repeating a value contradict injectivity. -/
lemma cc5_abs {Γ : Type} [AddCommGroup Γ] (u e : Fin 5 → Γ) (hu : Function.Injective u)
    (he : Function.Injective e)
    (hbad : ∀ σ : Fin 5 → Fin 5, (∀ i j, σ i = σ j → i = j) →
      ∃ i j, u i + e (σ i) = u j + e (σ j) ∧ i ≠ j)
    (h1 : u 0 + e 0 = u 1 + e 1) (h2 : u 0 + e 0 = u 2 + e 2) (h3 : u 0 + e 0 = u 3 + e 3) :
    False := by
  let φ : (Fin 5 → ℤ) × (Fin 5 → ℤ) →+ Γ :=
    { toFun := fun v => ∑ i, v.1 i • u i + ∑ j, v.2 j • e j
      map_zero' := by simp
      map_add' := by
        intro v w
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel }
  have hφ : ∀ v : (Fin 5 → ℤ) × (Fin 5 → ℤ), φ v = ∑ i, v.1 i • u i + ∑ j, v.2 j • e j :=
    fun v => rfl
  have hcell : ∀ a b c d : Fin 5, u a + e b = u c + e d →
      ((Pi.single a 1 - Pi.single c 1 : Fin 5 → ℤ), (Pi.single b 1 - Pi.single d 1 : Fin 5 → ℤ)) ∈
        φ.ker := by
    intro a b c d h
    rw [AddMonoidHom.mem_ker, hφ, sP, sP]
    rw [← sub_eq_zero] at h
    rw [← h]
    abel
  refine cc5K φ.ker ?_ ?_ ?_ (hcell 0 0 1 1 h1) (hcell 0 0 2 2 h2) (hcell 0 0 3 3 h3)
  · rintro i k s ⟨hik, rfl⟩ hs
    rw [AddMonoidHom.mem_ker, hφ, sP] at hs
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hs
    exact hik (hu (sub_eq_zero.mp hs))
  · rintro j l s ⟨hjl, rfl⟩ hs
    rw [AddMonoidHom.mem_ker, hφ, sP] at hs
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hs
    exact hjl (he (sub_eq_zero.mp hs))
  · intro a b c d f hnd
    let σ : Fin 5 → Fin 5 := ![a, b, c, d, f]
    have hσ : ∀ i j, σ i = σ j → i = j := by
      have h' : (List.ofFn σ).Nodup := hnd
      exact fun i j h => List.nodup_ofFn.mp h' h
    obtain ⟨i, j, hij, hne⟩ := hbad σ hσ
    have m1 := hcell i (σ i) j (σ j) hij
    have m2 := hcell j (σ j) i (σ i) hij.symm
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hne
      | exact Or.inl m1
      | exact Or.inr (Or.inl m1)
      | exact Or.inr (Or.inr (Or.inl m1))
      | exact Or.inr (Or.inr (Or.inr (Or.inl m1)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m1))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m1)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m1))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m1)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m1))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr m1))))))))
      | exact Or.inl m2
      | exact Or.inr (Or.inl m2)
      | exact Or.inr (Or.inr (Or.inl m2))
      | exact Or.inr (Or.inr (Or.inr (Or.inl m2)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m2))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m2)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m2))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m2)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl m2))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr m2))))))))

/-- Extending a map of `Fin 5`, injective on a subset, to a bijection. -/
lemma ext5 (s : Finset (Fin 5)) (g : Fin 5 → Fin 5) (hg : Set.InjOn g s) :
    ∃ β : Fin 5 → Fin 5, Function.Injective β ∧ ∀ i ∈ s, β i = g i := by
  obtain ⟨G, hG⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq
    (t := (Finset.univ : Finset (Fin 5))) (by simp)
    (fun x _ => Finset.mem_coe.mpr (Finset.mem_univ (g x))) hg
  exact ⟨fun i => (G i : Fin 5), fun a b h => G.injective (Subtype.ext h),
    fun i hi => hG i (Finset.mem_coe.mpr hi)⟩

lemma perms5 :
    (Finset.univ.filter (fun σ : Fin 5 → Fin 5 => ∀ i j, σ i = σ j → i = j)).card = 120 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- Kill numbers for a value whose cells lie on the diagonal: `3 k(t) ≤ 14 t` for `t ≤ 3`. -/
lemma kS : ∀ S : Finset (Fin 5), S.card ≤ 3 →
    3 * (Finset.univ.filter (fun τ : Fin 5 → Fin 5 => (∀ i j, τ i = τ j → i = j) ∧
      2 ≤ (S.filter (fun i => τ i = i)).card)).card ≤ 14 * S.card := by
  decide +kernel

/-- Kill numbers for a value with at most three cells (relabel the columns). -/
lemma k5 (q : Fin 5 → Option (Fin 5)) (hq : ∀ i j, q i ≠ none → q i = q j → i = j)
    (ht : (Finset.univ.filter (fun i => q i ≠ none)).card ≤ 3) :
    3 * (Finset.univ.filter (fun σ : Fin 5 → Fin 5 => (∀ i j, σ i = σ j → i = j) ∧
      2 ≤ (Finset.univ.filter (fun i => q i = some (σ i))).card)).card ≤
      14 * (Finset.univ.filter (fun i => q i ≠ none)).card := by
  classical
  set S := Finset.univ.filter (fun i => q i ≠ none) with hS
  have hgS : ∀ i ∈ S, q i = some ((q i).getD 0) := by
    intro i hi
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hi).2
    rw [hc]
    rfl
  obtain ⟨β, hβ, hβg⟩ := ext5 S (fun i => (q i).getD 0) (by
    intro i hi j hj hij
    apply hq i j (Finset.mem_filter.mp hi).2
    rw [hgS i hi, hgS j hj]
    exact congrArg some hij)
  have hqβ : ∀ i y, q i = some y ↔ i ∈ S ∧ β i = y := by
    intro i y
    constructor
    · intro h
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; simp⟩
      refine ⟨hi, ?_⟩
      rw [hβg i hi, h]
      rfl
    · rintro ⟨hi, rfl⟩
      rw [hgS i hi, hβg i hi]
  let B := Equiv.ofBijective β (Finite.injective_iff_bijective.mp hβ)
  have hB : ∀ i, B i = β i := fun i => rfl
  have hcount : ∀ σ : Fin 5 → Fin 5, (Finset.univ.filter (fun i => q i = some (σ i))) =
      S.filter (fun i => B.symm (σ i) = i) := by
    intro σ
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hqβ]
    constructor
    · rintro ⟨hi, h⟩
      refine ⟨hi, ?_⟩
      rw [← h, ← hB, Equiv.symm_apply_apply]
    · rintro ⟨hi, h⟩
      refine ⟨hi, ?_⟩
      have h' := congrArg B h
      rw [Equiv.apply_symm_apply] at h'
      rw [← hB]
      exact h'.symm
  have heq : (Finset.univ.filter (fun σ : Fin 5 → Fin 5 => (∀ i j, σ i = σ j → i = j) ∧
      2 ≤ (Finset.univ.filter (fun i => q i = some (σ i))).card)).card =
      (Finset.univ.filter (fun τ : Fin 5 → Fin 5 => (∀ i j, τ i = τ j → i = j) ∧
      2 ≤ (S.filter (fun i => τ i = i)).card)).card := by
    apply Finset.card_nbij' (fun σ i => B.symm (σ i)) (fun τ i => B (τ i))
    · intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      refine ⟨fun i j h => hσ.1 i j (B.symm.injective h), ?_⟩
      rw [← hcount σ]
      exact hσ.2
    · intro τ hτ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      refine ⟨fun i j h => hτ.1 i j (B.injective h), ?_⟩
      rw [hcount]
      simp only [Equiv.symm_apply_apply]
      exact hτ.2
    · intro σ _
      funext i
      simp
    · intro τ _
      funext i
      simp
  rw [heq]
  exact kS S ht

/-- The counting frame of `cnt`, also recording which cells carry which value. -/
lemma cntP {X : Type} [DecidableEq X] (s : ℕ) (T : Fin s → Fin s → X)
    (hrow : ∀ i j j', T i j = T i j' → j = j') (hcol : ∀ i i' j, T i j = T i' j → i = i')
    (hbad : ∀ σ : Fin s → Fin s, (∀ i j, σ i = σ j → i = j) →
      ∃ i j, T i (σ i) = T j (σ j) ∧ i ≠ j) :
    ∃ p : X → Fin s → Option (Fin s), (∀ x i j, p x i ≠ none → p x i = p x j → i = j) ∧
      (Finset.univ.filter (fun σ : Fin s → Fin s => ∀ i j, σ i = σ j → i = j)).card ≤
        ∑ x ∈ Finset.univ.image (fun c : Fin s × Fin s => T c.1 c.2),
          (Finset.univ.filter (fun σ : Fin s → Fin s => (∀ i j, σ i = σ j → i = j) ∧
            2 ≤ (Finset.univ.filter (fun i => p x i = some (σ i))).card)).card ∧
      ∑ x ∈ Finset.univ.image (fun c : Fin s × Fin s => T c.1 c.2),
          (Finset.univ.filter (fun i => p x i ≠ none)).card = s * s ∧
      ∀ x i j, p x i = some j ↔ T i j = x := by
  classical
  let p : X → Fin s → Option (Fin s) := fun x i =>
    if h : ∃ j, T i j = x then some (Classical.choose h) else none
  have hp : ∀ x i j, p x i = some j ↔ T i j = x := by
    intro x i j
    constructor
    · intro h
      simp only [p] at h
      split_ifs at h with h'
      · rw [← Option.some_inj.mp h]
        exact Classical.choose_spec h'
    · intro h
      have h' : ∃ j, T i j = x := ⟨j, h⟩
      simp only [p, dif_pos h']
      congr 1
      exact hrow i _ _ ((Classical.choose_spec h').trans h.symm)
  have hpn : ∀ x i, p x i ≠ none ↔ ∃ j, T i j = x := by
    intro x i
    rw [Option.ne_none_iff_exists']
    simp only [hp]
  refine ⟨p, ?_, ?_, ?_, hp⟩
  · intro x i j hi hij
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hi
    have hj : p x j = some c := hij ▸ hc
    exact hcol i j c (((hp x i c).mp hc).trans ((hp x j c).mp hj).symm)
  · apply le_trans _ (Finset.card_biUnion_le)
    apply Finset.card_le_card
    intro σ hσ
    have hσ' := (Finset.mem_filter.mp hσ).2
    obtain ⟨i, j, hij, hne⟩ := hbad σ hσ'
    rw [Finset.mem_biUnion]
    refine ⟨T i (σ i), Finset.mem_image.mpr ⟨(i, σ i), Finset.mem_univ _, rfl⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hσ', ?_⟩
    have hsub : ({i, j} : Finset (Fin s)) ⊆
        Finset.univ.filter (fun k => p (T i (σ i)) k = some (σ k)) := by
      intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_filter, hp]
      rcases hk with rfl | rfl
      · exact ⟨Finset.mem_univ _, rfl⟩
      · exact ⟨Finset.mem_univ _, hij.symm⟩
    calc 2 = ({i, j} : Finset (Fin s)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  · simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hrow' : ∀ i : Fin s, (∑ x ∈ Finset.univ.image (fun c : Fin s × Fin s => T c.1 c.2),
        if p x i ≠ none then 1 else 0) = s := by
      intro i
      rw [← Finset.card_filter]
      have heq : (Finset.univ.image (fun c : Fin s × Fin s => T c.1 c.2)).filter
          (fun x => p x i ≠ none) = Finset.univ.image (T i) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, hpn]
        constructor
        · rintro ⟨-, h⟩
          exact h
        · rintro ⟨j, hj⟩
          exact ⟨⟨(i, j), hj⟩, ⟨j, hj⟩⟩
      rw [heq, Finset.card_image_of_injective _ (fun j j' h => hrow i j j' h)]
      simp
    rw [Finset.sum_congr rfl (fun i _ => hrow' i)]
    simp

/-- CC_5: for injective `u, e : Fin 5 → Γ` in an additive commutative group some bijection `σ`
makes `i ↦ u i + e (σ i)` injective. -/
theorem cc5 {Γ : Type} [AddCommGroup Γ] (u e : Fin 5 → Γ) (hu : Function.Injective u)
    (he : Function.Injective e) :
    ∃ σ : Fin 5 → Fin 5, (∀ i j, σ i = σ j → i = j) ∧
      ∀ i j, u i + e (σ i) = u j + e (σ j) → i = j := by
  classical
  by_contra hcon
  have hbad : ∀ σ : Fin 5 → Fin 5, (∀ i j, σ i = σ j → i = j) →
      ∃ i j, u i + e (σ i) = u j + e (σ j) ∧ i ≠ j := by
    intro σ hσ
    by_contra h
    push Not at h
    exact hcon ⟨σ, hσ, fun i j hij => h i j hij⟩
  obtain ⟨p, hpinj, h1, h2, hp⟩ := cntP 5 (fun i j => u i + e j)
    (fun i j j' h => he (add_left_cancel h)) (fun i i' j h => hu (add_right_cancel h)) hbad
  rw [perms5] at h1
  set S := Finset.univ.image (fun c : Fin 5 × Fin 5 => u c.1 + e c.2)
  have hx : ∃ x ∈ S, 4 ≤ (Finset.univ.filter (fun i => p x i ≠ none)).card := by
    by_contra hno
    push Not at hno
    have h3 : ∑ x ∈ S,
        3 * (Finset.univ.filter (fun σ : Fin 5 → Fin 5 => (∀ i j, σ i = σ j → i = j) ∧
          2 ≤ (Finset.univ.filter (fun i => p x i = some (σ i))).card)).card ≤
        ∑ x ∈ S, 14 * (Finset.univ.filter (fun i => p x i ≠ none)).card :=
      Finset.sum_le_sum (fun x hx => k5 (p x) (hpinj x) (by have := hno x hx; omega))
    rw [← Finset.mul_sum, ← Finset.mul_sum, h2] at h3
    omega
  obtain ⟨x, -, hx4⟩ := hx
  obtain ⟨R, hRS, hRc⟩ := Finset.exists_subset_card_eq hx4
  obtain ⟨v, hv, hvR, -⟩ := enum R hRc
  have hvS : ∀ k, p x (v k) ≠ none := fun k => (Finset.mem_filter.mp (hRS (hvR k))).2
  set s4 := Finset.univ.filter (fun i : Fin 5 => i.val < 4) with hs4
  have hs4m : ∀ i : Fin 5, i ∈ s4 ↔ i.val < 4 := fun i => by simp [hs4]
  obtain ⟨α, hα, hαv⟩ := ext5 s4 (fun i => if h : i.val < 4 then v ⟨i.val, h⟩ else 0) (by
    intro i hi j hj hij
    have hi' := (hs4m i).mp hi
    have hj' := (hs4m j).mp hj
    simp only [dif_pos hi', dif_pos hj'] at hij
    have := hv hij
    exact Fin.ext (by simpa using this))
  have hαS : ∀ i : Fin 5, i.val < 4 → p x (α i) ≠ none := by
    intro i hi
    rw [hαv i ((hs4m i).mpr hi), dif_pos hi]
    exact hvS _
  have hgS : ∀ i : Fin 5, i.val < 4 → p x (α i) = some ((p x (α i)).getD 0) := by
    intro i hi
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (hαS i hi)
    rw [hc]
    rfl
  obtain ⟨β, hβ, hβv⟩ := ext5 s4 (fun i => (p x (α i)).getD 0) (by
    intro i hi j hj hij
    have hi' := (hs4m i).mp hi
    have hj' := (hs4m j).mp hj
    apply hα
    apply hpinj x (α i) (α j) (hαS i hi')
    rw [hgS i hi', hgS j hj']
    exact congrArg some hij)
  have hcell : ∀ i : Fin 5, i.val < 4 → u (α i) + e (β i) = x := by
    intro i hi
    apply (hp x (α i) (β i)).mp
    rw [hβv i ((hs4m i).mpr hi)]
    exact hgS i hi
  have hαb : Function.Bijective α := Finite.injective_iff_bijective.mp hα
  let A := Equiv.ofBijective α hαb
  have hA : ∀ i, α (A.symm i) = i := fun i => A.apply_symm_apply i
  apply cc5_abs (fun i => u (α i)) (fun j => e (β j)) (fun i j h => hα (hu h))
    (fun i j h => hβ (he h)) ?_ ((hcell 0 (by decide)).trans (hcell 1 (by decide)).symm)
    ((hcell 0 (by decide)).trans (hcell 2 (by decide)).symm)
    ((hcell 0 (by decide)).trans (hcell 3 (by decide)).symm)
  intro σ' hσ'
  obtain ⟨i, j, hij, hne⟩ := hbad (fun i => β (σ' (A.symm i)))
    (fun i j h => A.symm.injective (hσ' _ _ (hβ h)))
  refine ⟨A.symm i, A.symm j, ?_, fun h => hne (A.symm.injective h)⟩
  simp only [hA]
  exact hij

/-! ## Transfer to a class of size 5 -/

/-- CC_5 for a class: five elements generating one cyclic subgroup and five exponents in `[1, n]`
have a bijection with pairwise distinct powers. Write `u i = g ^ c i` for `g = u 0`; then
`u i ^ e = u k ^ e'` iff `c i * e = c k * e'` in `ZMod (orderOf g)`, with all factors units. -/
lemma arr5 {G : Type} [CommGroup G] [Finite G] {n : ℕ}
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) (u : Fin 5 → G) (e : Fin 5 → ℕ)
    (hu : Function.Injective u) (hu1 : ∀ i, u i ≠ 1)
    (hz : ∀ i, Subgroup.zpowers (u i) = Subgroup.zpowers (u 0))
    (he1 : ∀ j, 1 ≤ e j) (hen : ∀ j, e j ≤ n) (he : Function.Injective e) :
    ∃ σ : Fin 5 → Fin 5, (∀ i j, σ i = σ j → i = j) ∧
      ∀ i j, u i ^ e (σ i) = u j ^ e (σ j) → i = j := by
  have hc : ∀ i, ∃ c : ℕ, u 0 ^ c = u i := by
    intro i
    have : u i ∈ Subgroup.zpowers (u 0) := by
      rw [← hz i]
      exact Subgroup.mem_zpowers _
    exact (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr this)
  choose c hc using hc
  have hcop : ∀ i, (c i).Coprime (orderOf (u 0)) := by
    intro i
    have : u 0 ∈ Subgroup.zpowers (u i) := by
      rw [hz i]
      exact Subgroup.mem_zpowers _
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr this)
    apply Nat.coprime_of_mul_modEq_one k
    apply pow_eq_pow_iff_modEq.mp
    rw [pow_one, pow_mul, hc i, hk]
  have hecop : ∀ j, (e j).Coprime (orderOf (u 0)) := fun j =>
    OMA.R_arxiv_1811_10503_R2.coprime_of_noSmall hG (u 0) (orderOf_pos _).ne' (he1 j) (hen j)
  let U : Fin 5 → Additive (ZMod (orderOf (u 0)))ˣ := fun i =>
    Additive.ofMul (ZMod.unitOfCoprime (c i) (hcop i))
  let W : Fin 5 → Additive (ZMod (orderOf (u 0)))ˣ := fun j =>
    Additive.ofMul (ZMod.unitOfCoprime (e j) (hecop j))
  have hkey : ∀ i j k l, U i + W j = U k + W l → u i ^ e j = u k ^ e l := by
    intro i j k l h
    have h' : ((c i * e j : ℕ) : ZMod (orderOf (u 0))) = ((c k * e l : ℕ) : ZMod (orderOf (u 0))) := by
      have h2 := congrArg (fun x : Additive (ZMod (orderOf (u 0)))ˣ =>
        ((Additive.toMul x : (ZMod (orderOf (u 0)))ˣ) : ZMod (orderOf (u 0)))) h
      simpa [U, W, ZMod.coe_unitOfCoprime] using h2
    rw [ZMod.natCast_eq_natCast_iff] at h'
    rw [← hc i, ← hc k, ← pow_mul, ← pow_mul]
    exact pow_eq_pow_iff_modEq.mpr h'
  have hU : Function.Injective U := by
    intro i k h
    have h2 := hkey i 0 k 0 (by rw [h])
    exact hu (pow_inj_base hG (he1 0) (hen 0) h2)
  have hW : Function.Injective W := by
    intro j l h
    have h2 := hkey 0 j 0 l (by rw [h])
    exact he (pow_inj_exp hG (hu1 0) (hen j) (hen l) h2)
  obtain ⟨σ, hσ, hT⟩ := cc5 U W hU hW
  refine ⟨σ, hσ, fun i j h => hT i j ?_⟩
  have key2 : ∀ i j k l, u i ^ e j = u k ^ e l → U i + W j = U k + W l := by
    intro i j k l h
    rw [← hc i, ← hc k, ← pow_mul, ← pow_mul, pow_eq_pow_iff_modEq,
      ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul] at h
    apply Additive.toMul.injective
    apply Units.ext
    simpa [U, W, ZMod.coe_unitOfCoprime] using h
  exact key2 _ _ _ _ h

/-- The size lemmas for classes of size at most 5 (size 5 needs no symmetry condition). -/
lemma classGood5 {G : Type} [CommGroup G] [Finite G] {n : ℕ}
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) (C : Finset G) (x0 : G)
    (hx0 : x0 ∈ C) (hC : ∀ c ∈ C, Subgroup.zpowers c = Subgroup.zpowers x0) (hs : C.card ≤ 5)
    (E : Finset ℕ) (hE : ∀ e ∈ E, 1 ≤ e ∧ e ≤ n) (hEc : E.card = C.card)
    (hsym : 2 ≤ C.card → ¬ ∀ e ∈ E, orderOf x0 - e ∈ E) :
    ∃ f : G → ℕ, (∀ c ∈ C, f c ∈ E) ∧ Set.InjOn f C ∧ Set.InjOn (fun c => c ^ f c) C := by
  rcases Nat.lt_or_ge C.card 5 with h4 | h5
  · exact classGood hG C x0 hx0 hC (by omega) E hE hEc hsym
  have h5' : C.card = 5 := by omega
  obtain ⟨u, hu, huC, hCu⟩ := enum C h5'
  obtain ⟨e, he, heE, -⟩ := enum E (hEc.trans h5')
  have hu1 : ∀ i, u i ≠ 1 := fun i =>
    ne_one_of_class C x0 hC (by omega) _ (huC i)
  have hz : ∀ i, Subgroup.zpowers (u i) = Subgroup.zpowers (u 0) := fun i => by
    rw [hC _ (huC i), hC _ (huC 0)]
  obtain ⟨σ, hσ, hT⟩ := arr5 hG u e hu hu1 hz (fun j => (hE _ (heE j)).1)
    (fun j => (hE _ (heE j)).2) he
  exact good_of_arr C E u hCu e heE he σ hσ hT

/-! ## Theorem B for classes of size at most 5 -/

/-- Theorem B with classes of size at most 5, with an arbitrary pool `P` of exponents containing `1`
(the induction of the parent's `thmB`, with `classGood5` in place of `classGood`). -/
lemma thmB5 {G : Type} [CommGroup G] [Finite G] {n : ℕ} (hn : 2 ≤ n)
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) :
    ∀ A : Finset G, (∀ x ∈ A, ∀ B ⊆ A,
      (∀ b ∈ B, Subgroup.zpowers b = Subgroup.zpowers x) → B.card ≤ 5) →
    ∀ P : Finset ℕ, (∀ p ∈ P, 1 ≤ p ∧ p ≤ n) → P.card = A.card → (A.Nonempty → 1 ∈ P) →
    ∃ f : G → ℕ, (∀ x ∈ A, f x ∈ P) ∧ Set.InjOn f A ∧ Set.InjOn (fun x => x ^ f x) A := by
  classical
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
  intro hcls P hP hPc h1P
  rcases A.eq_empty_or_nonempty with hA | hne
  · subst hA
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · intro x hx
      simp at hx
    · simp
    · simp
  obtain ⟨x0, hx0, hmin⟩ := A.exists_min_image
    (fun x => (A.filter (fun y => Subgroup.zpowers y = Subgroup.zpowers x)).card) hne
  set C := A.filter (fun y => Subgroup.zpowers y = Subgroup.zpowers x0) with hCdef
  have hCA : C ⊆ A := Finset.filter_subset _ _
  have hx0C : x0 ∈ C := Finset.mem_filter.mpr ⟨hx0, rfl⟩
  have hCcls : ∀ c ∈ C, Subgroup.zpowers c = Subgroup.zpowers x0 := fun c hc =>
    (Finset.mem_filter.mp hc).2
  have hs5 : C.card ≤ 5 := hcls x0 hx0 C hCA hCcls
  have h2s : 2 ≤ C.card → n + 2 ≤ orderOf x0 ∧ ¬ 2 ∣ orderOf x0 := by
    intro h2
    have hx01 : x0 ≠ 1 := ne_one_of_class C x0 hCcls h2 x0 hx0C
    refine ⟨ord_ge hG hx01, ?_⟩
    have hcop := OMA.R_arxiv_1811_10503_R2.coprime_of_noSmall hG x0 (orderOf_pos x0).ne'
      (r := 2) (by omega) hn
    intro hd
    have := Nat.Coprime.eq_one_of_dvd hcop hd
    omega
  have h1P' : 1 ∈ P := h1P hne
  by_cases hAC : A ⊆ C
  · have hCeq : C = A := Finset.Subset.antisymm hCA hAC
    have hsym : 2 ≤ C.card → ¬ ∀ e ∈ P, orderOf x0 - e ∈ P := by
      intro h2 hall
      have h1 := hall 1 h1P'
      have := (hP _ h1).2
      have := (h2s h2).1
      omega
    obtain ⟨f, hf1, hf2, hf3⟩ := classGood5 hG C x0 hx0C hCcls hs5 P hP (by rw [hPc, hCeq]) hsym
    rw [hCeq] at hf1 hf2 hf3
    exact ⟨f, hf1, hf2, hf3⟩
  · obtain ⟨y, hyA, hyC⟩ := Finset.not_subset.mp hAC
    have hCy : (A.filter (fun z => Subgroup.zpowers z = Subgroup.zpowers y)) ⊆ A \ C := by
      intro z hz
      rw [Finset.mem_filter] at hz
      rw [Finset.mem_sdiff]
      refine ⟨hz.1, fun hzC => hyC ?_⟩
      exact Finset.mem_filter.mpr ⟨hyA, by rw [← hz.2, hCcls z hzC]⟩
    have hmy := hmin y hyA
    have hcardy := Finset.card_le_card hCy
    have hA'c : (A \ C).card + C.card = A.card := Finset.card_sdiff_add_card_eq_card hCA
    have hQc : (P.erase 1).card + 1 = P.card := Finset.card_erase_add_one h1P'
    obtain ⟨E, hEQ, hEc, hEsym⟩ :=
      chooseE (P.erase 1) C.card (orderOf x0) (by omega)
      (fun h2 => ⟨by omega, (h2s h2).2, fun q hq => by
        have := (hP q (Finset.mem_of_mem_erase hq)).2
        have := (h2s h2).1
        omega⟩)
    have hEP : E ⊆ P := fun e he => Finset.mem_of_mem_erase (hEQ he)
    obtain ⟨f1, hf1E, hf1inj, hf1pow⟩ :=
      classGood5 hG C x0 hx0C hCcls hs5 E (fun e he => hP e (hEP he)) hEc hEsym
    have hA'A : A \ C ⊂ A := Finset.sdiff_ssubset hCA ⟨x0, hx0C⟩
    obtain ⟨f2, hf2P, hf2inj, hf2pow⟩ := ih (A \ C) hA'A
      (fun x hx B hB hBx => hcls x (Finset.sdiff_subset hx) B (hB.trans Finset.sdiff_subset) hBx)
      (P \ E) (fun p hp => hP p (Finset.sdiff_subset hp))
      (by rw [Finset.card_sdiff_of_subset hEP]; omega)
      (fun _ => Finset.mem_sdiff.mpr ⟨h1P', fun h => (Finset.mem_erase.mp (hEQ h)).1 rfl⟩)
    have hmemA' : ∀ z ∈ A, z ∉ C → z ∈ A \ C := fun z hz hzC => Finset.mem_sdiff.mpr ⟨hz, hzC⟩
    refine ⟨fun z => if z ∈ C then f1 z else f2 z, ?_, ?_, ?_⟩
    · intro z hz
      dsimp only
      by_cases hzC : z ∈ C
      · rw [if_pos hzC]
        exact hEP (hf1E z hzC)
      · rw [if_neg hzC]
        exact Finset.sdiff_subset (hf2P z (hmemA' z hz hzC))
    · intro z hz w hw hzw
      dsimp only at hzw
      by_cases hzC : z ∈ C <;> by_cases hwC : w ∈ C
      · rw [if_pos hzC, if_pos hwC] at hzw
        exact hf1inj hzC hwC hzw
      · rw [if_pos hzC, if_neg hwC] at hzw
        exfalso
        have h1 := hf1E z hzC
        have h2 := hf2P w (hmemA' w hw hwC)
        rw [← hzw] at h2
        exact (Finset.mem_sdiff.mp h2).2 h1
      · rw [if_neg hzC, if_pos hwC] at hzw
        exfalso
        have h1 := hf1E w hwC
        have h2 := hf2P z (hmemA' z hz hzC)
        rw [hzw] at h2
        exact (Finset.mem_sdiff.mp h2).2 h1
      · rw [if_neg hzC, if_neg hwC] at hzw
        exact hf2inj (hmemA' z hz hzC) (hmemA' w hw hwC) hzw
    · intro z hz w hw hzw
      dsimp only at hzw
      by_cases hzC : z ∈ C <;> by_cases hwC : w ∈ C
      · rw [if_pos hzC, if_pos hwC] at hzw
        exact hf1pow hzC hwC hzw
      · rw [if_pos hzC, if_neg hwC] at hzw
        exfalso
        have he1 := hP _ (hEP (hf1E z hzC))
        have he2 := hP _ (Finset.sdiff_subset (hf2P w (hmemA' w hw hwC)))
        have hcz := OMA.R_arxiv_1811_10503_R2.collide hG (orderOf_pos z).ne' (orderOf_pos w).ne'
          he1.1 he1.2 he2.1 he2.2 hzw
        exact hwC (Finset.mem_filter.mpr ⟨hw, by rw [← hcz, hCcls z hzC]⟩)
      · rw [if_neg hzC, if_pos hwC] at hzw
        exfalso
        have he1 := hP _ (hEP (hf1E w hwC))
        have he2 := hP _ (Finset.sdiff_subset (hf2P z (hmemA' z hz hzC)))
        have hcz := OMA.R_arxiv_1811_10503_R2.collide hG (orderOf_pos w).ne' (orderOf_pos z).ne'
          he1.1 he1.2 he2.1 he2.2 hzw.symm
        exact hzC (Finset.mem_filter.mpr ⟨hz, by rw [← hcz, hCcls w hwC]⟩)
      · rw [if_neg hzC, if_neg hwC] at hzw
        exact hf2pow (hmemA' z hz hzC) (hmemA' w hw hwC) hzw

/-! ## Theorem T1 (copied from arxiv-1811.10503.R2.H2.R1.H1.R1) -/

lemma modEq_eq {m a b : ℕ} (h : a ≡ b [MOD m]) (h1 : a < m + b) (h2 : b < m + a) : a = b := by
  rcases le_total a b with hab | hab
  · have hd := (Nat.modEq_iff_dvd' hab).mp h
    by_contra hne
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have hd := (Nat.modEq_iff_dvd' hab).mp h.symm
    by_contra hne
    have := Nat.le_of_dvd (by omega) hd
    omega

lemma pow_eq_exp {G : Type} [Group G] {x : G} {a b : ℕ} (h : x ^ a = x ^ b)
    (h1 : a < orderOf x + b) (h2 : b < orderOf x + a) : a = b :=
  modEq_eq (pow_eq_pow_iff_modEq.mp h) h1 h2

lemma iter_mem {G : Type} (A : Finset G) (f : G → G) (hf : ∀ b ∈ A, f b ∈ A) :
    ∀ l, ∀ u ∈ A, f^[l] u ∈ A := by
  intro l
  induction l with
  | zero => intro u hu; simpa using hu
  | succ l ih => intro u hu; rw [Function.iterate_succ_apply']; exact hf _ (ih u hu)

/-- Lemma 0 in group form: walking `L` steps along a blocking map. -/
lemma lem0 {G : Type} [CommGroup G] (A : Finset G) (n : ℕ) (f : G → G) (k : G → ℕ)
    (hf : ∀ b ∈ A, f b ∈ A) (hfk : ∀ b ∈ A, b ^ n = f b ^ k b) :
    ∀ L, ∀ u ∈ A, u ^ (n ^ L) = (f^[L] u) ^ (∏ l ∈ Finset.range L, k (f^[l] u)) := by
  intro L
  induction L with
  | zero => intro u hu; simp
  | succ L ih =>
    intro u hu
    rw [pow_succ, pow_mul, ih u hu, pow_right_comm, hfk _ (iter_mem A f hf L u hu), ← pow_mul,
      Function.iterate_succ_apply', Finset.prod_range_succ,
      mul_comm (∏ l ∈ Finset.range L, k (f^[l] u))]

lemma Kbound {G : Type} (A : Finset G) (n : ℕ) (f : G → G) (k : G → ℕ)
    (hf : ∀ b ∈ A, f b ∈ A) (hk : ∀ b ∈ A, 1 ≤ k b ∧ k b < n) (L : ℕ) (u : G) (hu : u ∈ A) :
    1 ≤ ∏ l ∈ Finset.range L, k (f^[l] u) ∧
      (1 ≤ L → ∏ l ∈ Finset.range L, k (f^[l] u) < n ^ L) := by
  constructor
  · show 0 < ∏ l ∈ Finset.range L, k (f^[l] u)
    apply Finset.prod_pos
    intro l _
    have := hk _ (iter_mem A f hf l u hu)
    omega
  · intro hL
    have hn := hk u hu
    calc ∏ l ∈ Finset.range L, k (f^[l] u) ≤ (n - 1) ^ (Finset.range L).card :=
          Finset.prod_le_pow_card _ _ _ (fun l _ => by
            have := hk _ (iter_mem A f hf l u hu)
            omega)
      _ = (n - 1) ^ L := by rw [Finset.card_range]
      _ < n ^ L := Nat.pow_lt_pow_left (by omega) (by omega)

lemma Kcop {G : Type} [Group G] {n : ℕ} (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1))
    (A : Finset G) (f : G → G) (k : G → ℕ)
    (hf : ∀ b ∈ A, f b ∈ A) (hk : ∀ b ∈ A, 1 ≤ k b ∧ k b < n) (m : ℕ)
    (hm : ∀ a ∈ A, orderOf a = m) (hm0 : m ≠ 0) (L : ℕ) (u : G) (hu : u ∈ A) :
    Nat.Coprime (∏ l ∈ Finset.range L, k (f^[l] u)) m := by
  apply Nat.Coprime.prod_left
  intro l _
  have hl := iter_mem A f hf l u hu
  rw [← hm _ hl]
  exact OMA.R_arxiv_1811_10503_R2.coprime_of_noSmall hG _ (by rw [hm _ hl]; exact hm0)
    (hk _ hl).1 (hk _ hl).2.le

/-- From an orbit numbering `u` and an involution `τ` to a numbering of `A`. -/
lemma numb {G : Type} [Monoid G] (A : Finset G) (n : ℕ) (u : ℕ → G) (τ : ℕ → ℕ)
    (hmem : ∀ l < n, u l ∈ A) (hinj : ∀ l l', l < n → l' < n → u l = u l' → l = l')
    (hsurj : ∀ x ∈ A, ∃ l < n, u l = x) (hτ : ∀ l < n, τ l < n) (hττ : ∀ l < n, τ (τ l) = l)
    (hcoll : ∀ l l', l < n → l' < n → u l ^ (τ l + 1) = u l' ^ (τ l' + 1) → l = l') :
    ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin n => a i ^ (i.val + 1)) := by
  refine ⟨fun i => u (τ i.val), ?_, ?_, ?_⟩
  · intro i j hij
    have h1 := hinj _ _ (hτ _ i.2) (hτ _ j.2) hij
    apply Fin.ext
    rw [← hττ _ i.2, ← hττ _ j.2, h1]
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact hmem _ (hτ _ i.2)
    · intro hx
      obtain ⟨l, hl, rfl⟩ := hsurj x hx
      exact ⟨⟨τ l, hτ l hl⟩, by simp [hττ l hl]⟩
  · intro i j hij
    simp only at hij
    have e1 : u (τ i.val) ^ (τ (τ i.val) + 1) = u (τ j.val) ^ (τ (τ j.val) + 1) := by
      rw [hττ _ i.2, hττ _ j.2]; exact hij
    have h1 := hcoll _ _ (hτ _ i.2) (hτ _ j.2) e1
    apply Fin.ext
    rw [← hττ _ i.2, ← hττ _ j.2, h1]

/-- Theorem T1 (top range) in group form. -/
lemma t1 {G : Type} [CommGroup G] {n : ℕ} (hn : 3 ≤ n)
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) (A : Finset G) (hA : A.card = n)
    (hblock : ∀ b ∈ A, ∃ a ∈ A, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k)
    (m : ℕ) (hm : ∀ a ∈ A, orderOf a = m) (hmn : n ^ (n - 1) ≤ m) :
    ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin n => a i ^ (i.val + 1)) := by
  classical
  have hex : ∀ b : G, ∃ a : G, ∃ k : ℕ, b ∈ A →
      (a ∈ A ∧ 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k) := by
    intro b
    by_cases hb : b ∈ A
    · obtain ⟨a, ha, -, k, hk1, hkn, hbk⟩ := hblock b hb
      exact ⟨a, k, fun _ => ⟨ha, hk1, hkn, hbk⟩⟩
    · exact ⟨b, 0, fun h => absurd h hb⟩
  choose f k hfk using hex
  have hf : ∀ b ∈ A, f b ∈ A := fun b hb => (hfk b hb).1
  have hk : ∀ b ∈ A, 1 ≤ k b ∧ k b < n := fun b hb => ⟨(hfk b hb).2.1, (hfk b hb).2.2.1⟩
  have hpow : ∀ b ∈ A, b ^ n = f b ^ k b := fun b hb => (hfk b hb).2.2.2
  have hmem := iter_mem A f hf
  have h0 := lem0 A n f k hf hpow
  have hn2 : n ^ 2 ≤ n ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hnn : 3 * n ≤ n ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right n hn
  have hm0 : m ≠ 0 := by omega
  have hshort : ∀ u ∈ A, ∀ L, 1 ≤ L → L < n → f^[L] u ≠ u := by
    intro u hu L hL1 hLn heq
    have e := h0 L u hu
    rw [heq] at e
    obtain ⟨hK1, hK2⟩ := Kbound A n f k hf hk L u hu
    have hKL := hK2 hL1
    have hLm : n ^ L ≤ m := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hmn
    have := pow_eq_exp e (by rw [hm u hu]; omega) (by rw [hm u hu]; omega)
    omega
  have horb : ∀ u ∈ A, ∀ i j, i < n → j < n → f^[i] u = f^[j] u → i = j := by
    intro u hu i j hi hj hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · apply hshort (f^[i] u) (hmem i u hu) (j - i) (by omega) (by omega)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hij]
    · apply hshort (f^[j] u) (hmem j u hu) (i - j) (by omega) (by omega)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
      exact hij
  have hsurj : ∀ u ∈ A, ∀ x ∈ A, ∃ l < n, f^[l] u = x := by
    intro u hu x hx
    have hsub : (Finset.range n).image (fun l => f^[l] u) ⊆ A := by
      intro y hy
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hy
      exact hmem l u hu
    have hcard : A.card ≤ ((Finset.range n).image (fun l => f^[l] u)).card := by
      rw [Finset.card_image_of_injOn, Finset.card_range, hA]
      intro i hi j hj hij
      exact horb u hu i j (Finset.mem_range.mp (Finset.mem_coe.mp hi))
        (Finset.mem_range.mp (Finset.mem_coe.mp hj)) hij
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    rw [← heq] at hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨l, Finset.mem_range.mp hl, rfl⟩
  have hcyc : ∀ u ∈ A, f^[n] u = u := by
    intro u hu
    obtain ⟨i, hi, hfi⟩ := hsurj u hu (f^[n] u) (hmem n u hu)
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      simpa using hfi.symm
    · exfalso
      apply hshort (f^[i] u) (hmem i u hu) (n - i) (by omega) (by omega)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le, hfi]
  have hstep : ∀ u ∈ A, ∀ i j, i ≤ j → (f^[i] u) ^ (n ^ (j - i)) =
      (f^[j] u) ^ (∏ l ∈ Finset.range (j - i), k (f^[l] (f^[i] u))) := by
    intro u hu i j hij
    rw [h0 (j - i) _ (hmem i u hu), ← Function.iterate_add_apply, Nat.sub_add_cancel hij]
  have hAp : 0 < A.card := by omega
  obtain ⟨a0, ha0⟩ : A.Nonempty := Finset.card_pos.mp hAp
  by_cases hall : ∀ v ∈ A, k v = 1
  · -- Case B: all multipliers are 1
    have hK1 : ∀ L, ∀ u ∈ A, ∏ l ∈ Finset.range L, k (f^[l] u) = 1 := fun L u hu =>
      Finset.prod_eq_one (fun l _ => hall _ (hmem l u hu))
    have hst : ∀ i j, i ≤ j → (f^[i] a0) ^ (n ^ (j - i)) = f^[j] a0 := by
      intro i j hij
      rw [hstep a0 ha0 i j hij, hK1 _ _ (hmem i a0 ha0), pow_one]
    have hc0 : ∀ u ∈ A, u ^ (n ^ n) = u := by
      intro u hu
      rw [h0 n u hu, hK1 _ _ hu, pow_one, hcyc u hu]
    let τ : ℕ → ℕ := fun l => if l = 0 then 1 else if l = 1 then 0 else l
    have hτ : ∀ l < n, τ l < n := fun l hl => by
      simp only [τ]
      split_ifs <;> omega
    have hττ : ∀ l < n, τ (τ l) = l := fun l hl => by
      by_cases h0 : l = 0
      · subst h0
        simp [τ]
      · by_cases h1 : l = 1
        · subst h1
          simp [τ]
        · simp [τ, h0, h1]
    have hcB : ∀ i j, i < j → j < n → (f^[i] a0) ^ (τ i + 1) ≠ (f^[j] a0) ^ (τ j + 1) := by
      intro i j hij hjn heq
      have hui := hmem i a0 ha0
      have hom : orderOf (f^[i] a0) = m := hm _ hui
      have hτi := hτ i (by omega)
      have hτj := hτ j hjn
      by_cases hd : j - i + 1 ≤ n - 1
      · have e1 : (f^[i] a0) ^ (τ i + 1) = (f^[i] a0) ^ (n ^ (j - i) * (τ j + 1)) := by
          rw [heq, ← hst i j hij.le, ← pow_mul]
        have hP : n ≤ n ^ (j - i) := by
          calc n = n ^ 1 := (pow_one n).symm
            _ ≤ n ^ (j - i) := Nat.pow_le_pow_right (by omega) (by omega)
        have hb : n ^ (j - i) * (τ j + 1) ≤ m := by
          calc n ^ (j - i) * (τ j + 1) ≤ n ^ (j - i) * n := Nat.mul_le_mul_left _ (by omega)
            _ = n ^ (j - i + 1) := (pow_succ _ _).symm
            _ ≤ n ^ (n - 1) := Nat.pow_le_pow_right (by omega) hd
            _ ≤ m := hmn
        have hP1 : n ^ (j - i) ≤ n ^ (j - i) * (τ j + 1) := Nat.le_mul_of_pos_right _ (by omega)
        have hE := pow_eq_exp e1 (by rw [hom]; omega) (by rw [hom]; omega)
        rcases Nat.eq_zero_or_pos (τ j) with hz | hpos
        · have hj1 : j = 1 := by
            simp only [τ] at hz
            split_ifs at hz <;> omega
          have hi0 : i = 0 := by omega
          subst hj1 hi0
          simp only [τ] at hE
          norm_num at hE
          omega
        · have : n ^ (j - i) * 2 ≤ n ^ (j - i) * (τ j + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
      · have hi : i = 0 := by omega
        have hj : j = n - 1 := by omega
        subst hi hj
        have hw : (f^[n - 1] a0) ^ n = a0 := by
          have := hst 0 (n - 1) (by omega)
          simp only [Function.iterate_zero, id_eq, Nat.sub_zero] at this
          rw [← this, ← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n), hc0 a0 ha0]
        have hτ0 : τ 0 = 1 := by simp [τ]
        have hτn : τ (n - 1) = n - 1 := by
          simp only [τ]
          split_ifs <;> omega
        rw [hτ0, hτn, Nat.sub_add_cancel (by omega : 1 ≤ n)] at heq
        simp only [Function.iterate_zero, id_eq] at heq
        have e2 : (f^[n - 1] a0) ^ (n * 2) = (f^[n - 1] a0) ^ n := by
          rw [pow_mul, hw]
          rw [hw] at heq
          exact heq
        have hom' : orderOf (f^[n - 1] a0) = m := hm _ (hmem _ a0 ha0)
        have := pow_eq_exp e2 (by rw [hom']; omega) (by rw [hom']; omega)
        omega
    apply numb A n (fun l => f^[l] a0) τ (fun l hl => hmem l _ ha0) (horb _ ha0) (hsurj _ ha0)
      hτ hττ
    intro l l' hl hl' heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hcB l l' h hl' heq
    · exact hcB l' l h hl heq.symm
  · -- Case A: some multiplier is not 1; start right after it
    obtain ⟨v, hv, hkv⟩ : ∃ v ∈ A, k v ≠ 1 := by
      by_contra hc
      exact hall (fun v hv => by
        by_contra h
        exact hc ⟨v, hv, h⟩)
    have hu0 : f v ∈ A := hf v hv
    have hlast : f^[n - 1] (f v) = v := by
      rw [← Function.iterate_succ_apply, show (n - 1).succ = n by omega, hcyc v hv]
    have hcA : ∀ i j, i < j → j < n → (f^[i] (f v)) ^ (i + 1) ≠ (f^[j] (f v)) ^ (j + 1) := by
      intro i j hij hjn heq
      have e0 := hstep (f v) hu0 i j hij.le
      obtain ⟨hK1, hK2⟩ := Kbound A n f k hf hk (j - i) _ (hmem i _ hu0)
      have hKc := Kcop hG A f k hf hk m hm hm0 (j - i) _ (hmem i _ hu0)
      generalize hKdef : ∏ l ∈ Finset.range (j - i), k (f^[l] (f^[i] (f v))) = K at e0 hK1 hK2 hKc
      have e1 : (f^[i] (f v)) ^ ((i + 1) * K) = (f^[i] (f v)) ^ (n ^ (j - i) * (j + 1)) := by
        rw [pow_mul, heq, ← pow_mul, mul_comm (j + 1) K, pow_mul, ← e0, ← pow_mul]
      have hom : orderOf (f^[i] (f v)) = m := hm _ (hmem i _ hu0)
      have hKlt := hK2 (by omega)
      have hlt : (i + 1) * K < n ^ (j - i) * (j + 1) := by
        calc (i + 1) * K ≤ (j + 1) * K := Nat.mul_le_mul_right _ (by omega)
          _ < (j + 1) * n ^ (j - i) := Nat.mul_lt_mul_of_pos_left hKlt (by omega)
          _ = n ^ (j - i) * (j + 1) := mul_comm _ _
      by_cases hd : j - i + 1 ≤ n - 1
      · have hb : n ^ (j - i) * (j + 1) ≤ m := by
          calc n ^ (j - i) * (j + 1) ≤ n ^ (j - i) * n := Nat.mul_le_mul_left _ (by omega)
            _ = n ^ (j - i + 1) := (pow_succ _ _).symm
            _ ≤ n ^ (n - 1) := Nat.pow_le_pow_right (by omega) hd
            _ ≤ m := hmn
        have hK0 : 1 ≤ (i + 1) * K := by
          have := Nat.mul_le_mul (show 1 ≤ i + 1 by omega) hK1
          omega
        have := pow_eq_exp e1 (by rw [hom]; omega) (by rw [hom]; omega)
        omega
      · have hi : i = 0 := by omega
        have hj : j = n - 1 := by omega
        subst hi hj
        simp only [Function.iterate_zero, id_eq, Nat.sub_zero, zero_add, one_mul] at e1 hKdef hom
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n), ← pow_succ,
          Nat.sub_add_cancel (by omega : 1 ≤ n)] at e1
        have eL := h0 n (f v) hu0
        have hprod : ∏ l ∈ Finset.range n, k (f^[l] (f v)) = K * k v := by
          have hs := Finset.prod_range_succ (fun l => k (f^[l] (f v))) (n - 1)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n), hlast, hKdef] at hs
          exact hs
        rw [hcyc _ hu0, hprod] at eL
        have e3 := e1.trans eL
        rw [pow_eq_pow_iff_modEq, hom] at e3
        have e4 : K * 1 ≡ K * k v [MOD m] := by rwa [mul_one]
        have e5 := Nat.ModEq.cancel_left_of_coprime hKc.symm e4
        have hkvn := hk v hv
        have := modEq_eq e5 (by omega) (by omega)
        omega
    apply numb A n (fun l => f^[l] (f v)) id (fun l hl => hmem l _ hu0) (horb _ hu0)
      (hsurj _ hu0) (fun l hl => hl) (fun l _ => rfl)
    intro l l' hl hl' heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hcA l l' h hl' heq
    · exact hcA l' l h hl heq.symm
/-! ## The single class of order 11 or 13: a kernel search -/

set_option maxHeartbeats 4000000 in
/-- Every 7-set of nonzero residues modulo `p = 11` or `p = 13` containing `1` (written
`insert 1 T`, `T ⊆ [2, p - 1]`) has residues `x1, …, x7`, pairwise distinct, with
`x1 * 1, …, x7 * 7` pairwise distinct modulo `p`. Checked by `decide +kernel`: a depth-first
search that tests each new residue against the earlier ones (about 21,000 search nodes for `p = 13`
and 6,000 for `p = 11`). -/
lemma cert : ∀ p ∈ [11, 13], ∀ T ∈ (Finset.Icc 2 (p - 1)).powersetCard 6,
    ∃ x1 ∈ insert 1 T,
    ∃ x2 ∈ insert 1 T, decide (x2 ∉ [x1] ∧ x2 * 2 % p ∉ [x1 * 1 % p]) = true ∧
    ∃ x3 ∈ insert 1 T, decide (x3 ∉ [x2, x1] ∧ x3 * 3 % p ∉ [x2 * 2 % p, x1 * 1 % p]) = true ∧
    ∃ x4 ∈ insert 1 T, decide (x4 ∉ [x3, x2, x1] ∧
      x4 * 4 % p ∉ [x3 * 3 % p, x2 * 2 % p, x1 * 1 % p]) = true ∧
    ∃ x5 ∈ insert 1 T, decide (x5 ∉ [x4, x3, x2, x1] ∧
      x5 * 5 % p ∉ [x4 * 4 % p, x3 * 3 % p, x2 * 2 % p, x1 * 1 % p]) = true ∧
    ∃ x6 ∈ insert 1 T, decide (x6 ∉ [x5, x4, x3, x2, x1] ∧
      x6 * 6 % p ∉ [x5 * 5 % p, x4 * 4 % p, x3 * 3 % p, x2 * 2 % p, x1 * 1 % p]) = true ∧
    ∃ x7 ∈ insert 1 T, decide (x7 ∉ [x6, x5, x4, x3, x2, x1] ∧
      x7 * 7 % p ∉ [x6 * 6 % p, x5 * 5 % p, x4 * 4 % p, x3 * 3 % p, x2 * 2 % p,
        x1 * 1 % p]) = true := by
  decide +kernel

/-- A single class of order `p = 11` or `p = 13`: write `a = a0 ^ ε a` with `ε a < p` for a base
`a0 ∈ A` (so `ε a0 = 1`, and `ε a ≠ 0` since `1 ∉ A`), apply `cert` to the exponent set, and number
`A` by `i ↦ a0 ^ x (i + 1)`. -/
lemma small {G : Type} [CommGroup G] [Finite G] (A : Finset G) (hA : A.card = 7) (a0 : G)
    (ha0 : a0 ∈ A) (hcls : ∀ a ∈ A, Subgroup.zpowers a = Subgroup.zpowers a0)
    (hne : ∀ a ∈ A, a ≠ 1) (p : ℕ) (hp : p ∈ [11, 13]) (hord : orderOf a0 = p) :
    ∃ a : Fin 7 → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin 7 => a i ^ (i.val + 1)) := by
  classical
  have hp1 : 1 < p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  have hex : ∀ a ∈ A, ∃ c, c < p ∧ a0 ^ c = a := by
    intro a ha
    have hm : a ∈ Subgroup.zpowers a0 := by
      rw [← hcls a ha]
      exact Subgroup.mem_zpowers a
    obtain ⟨c, hc⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hm)
    refine ⟨c % p, Nat.mod_lt _ (by omega), ?_⟩
    rw [← hord, pow_mod_orderOf, hc]
  choose! ε hε using hex
  have hεinj : Set.InjOn ε A := fun a ha b hb h => by
    rw [← (hε a ha).2, ← (hε b hb).2, h]
  have hSc : (A.image ε).card = 7 := by rw [Finset.card_image_of_injOn hεinj, hA]
  have h1S : 1 ∈ A.image ε := by
    refine Finset.mem_image.mpr ⟨a0, ha0, ?_⟩
    have h' : a0 ^ ε a0 = a0 ^ 1 := by rw [(hε a0 ha0).2, pow_one]
    have h'' := pow_eq_pow_iff_modEq.mp h'
    rw [hord] at h''
    unfold Nat.ModEq at h''
    rwa [Nat.mod_eq_of_lt (hε a0 ha0).1, Nat.mod_eq_of_lt hp1] at h''
  have h0S : 0 ∉ A.image ε := by
    intro h
    obtain ⟨a, ha, h0⟩ := Finset.mem_image.mp h
    apply hne a ha
    rw [← (hε a ha).2, h0, pow_zero]
  have hSp : ∀ x ∈ A.image ε, x < p := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (hε a ha).1
  have hT : (A.image ε).erase 1 ∈ (Finset.Icc 2 (p - 1)).powersetCard 6 := by
    rw [Finset.mem_powersetCard]
    constructor
    · intro x hx
      rw [Finset.mem_erase] at hx
      rw [Finset.mem_Icc]
      have := hSp x hx.2
      have hx0 : x ≠ 0 := fun h => h0S (h ▸ hx.2)
      omega
    · rw [Finset.card_erase_of_mem h1S, hSc]
  have hc := cert p hp _ hT
  rw [Finset.insert_erase h1S] at hc
  obtain ⟨x1, m1, x2, m2, c2, x3, m3, c3, x4, m4, c4, x5, m5, c5, x6, m6, c6, x7, m7, c7⟩ := hc
  rw [decide_eq_true_eq] at c2 c3 c4 c5 c6 c7
  let x : Fin 7 → ℕ := ![x1, x2, x3, x4, x5, x6, x7]
  have hxS : ∀ i, x i ∈ A.image ε := by
    intro i
    fin_cases i
    · exact m1
    · exact m2
    · exact m3
    · exact m4
    · exact m5
    · exact m6
    · exact m7
  have hn1 : (List.ofFn x).reverse.Nodup :=
    List.nodup_cons.mpr ⟨c7.1, List.nodup_cons.mpr ⟨c6.1, List.nodup_cons.mpr ⟨c5.1,
      List.nodup_cons.mpr ⟨c4.1, List.nodup_cons.mpr ⟨c3.1, List.nodup_cons.mpr ⟨c2.1,
        List.nodup_singleton x1⟩⟩⟩⟩⟩⟩
  have hn2 : (List.ofFn (fun i : Fin 7 => x i * (i.val + 1) % p)).reverse.Nodup :=
    List.nodup_cons.mpr ⟨c7.2, List.nodup_cons.mpr ⟨c6.2, List.nodup_cons.mpr ⟨c5.2,
      List.nodup_cons.mpr ⟨c4.2, List.nodup_cons.mpr ⟨c3.2, List.nodup_cons.mpr ⟨c2.2,
        List.nodup_singleton _⟩⟩⟩⟩⟩⟩
  have hxinj : Function.Injective x := List.nodup_ofFn.mp (List.nodup_reverse.mp hn1)
  have hyinj : Function.Injective (fun i : Fin 7 => x i * (i.val + 1) % p) :=
    List.nodup_ofFn.mp (List.nodup_reverse.mp hn2)
  have hinj : Function.Injective (fun i => a0 ^ x i) := by
    intro i j h
    apply hxinj
    have h' := pow_eq_pow_iff_modEq.mp h
    rw [hord] at h'
    unfold Nat.ModEq at h'
    rwa [Nat.mod_eq_of_lt (hSp _ (hxS i)), Nat.mod_eq_of_lt (hSp _ (hxS j))] at h'
  have hmemA : ∀ i, a0 ^ x i ∈ A := by
    intro i
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp (hxS i)
    rw [← hax, (hε a ha).2]
    exact ha
  have himg : Finset.univ.image (fun i => a0 ^ x i) = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact hmemA i
    · rw [Finset.card_image_of_injective _ hinj, hA]
      simp
  refine ⟨fun i => a0 ^ x i, hinj, ?_, ?_⟩
  · rw [← himg, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  · intro i j h
    have h' : a0 ^ (x i * (i.val + 1)) = a0 ^ (x j * (j.val + 1)) := by
      rw [pow_mul, pow_mul]
      exact h
    have h'' := pow_eq_pow_iff_modEq.mp h'
    rw [hord] at h''
    exact hyinj h''

/-! ## The reduction -/

/-- With at least two classes, every class has at most 5 elements: an element `z` outside the class
of `x` is blocked by some `w ≠ z` of its own class (`collide`), and both lie outside. -/
lemma cls_le_five {G : Type} [CommGroup G] [Finite G]
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (7 + 1)) (A : Finset G) (hA : A.card = 7)
    (hblock : ∀ b ∈ A, ∃ a ∈ A, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < 7 ∧ b ^ 7 = a ^ k)
    (hmulti : ∃ a ∈ A, ∃ b ∈ A, Subgroup.zpowers a ≠ Subgroup.zpowers b) :
    ∀ x ∈ A, ∀ B ⊆ A, (∀ b ∈ B, Subgroup.zpowers b = Subgroup.zpowers x) → B.card ≤ 5 := by
  classical
  intro x _ B hB hBx
  obtain ⟨z, hz, hzx⟩ : ∃ z ∈ A, Subgroup.zpowers z ≠ Subgroup.zpowers x := by
    obtain ⟨a, ha, b, hb, hab⟩ := hmulti
    by_cases hax : Subgroup.zpowers a = Subgroup.zpowers x
    · exact ⟨b, hb, fun h => hab (hax.trans h.symm)⟩
    · exact ⟨a, ha, hax⟩
  obtain ⟨w, hw, hwz, k, hk1, hk7, hzw⟩ := hblock z hz
  have hcz : Subgroup.zpowers z = Subgroup.zpowers w :=
    OMA.R_arxiv_1811_10503_R2.collide hG (orderOf_pos z).ne' (orderOf_pos w).ne'
      (by norm_num) (le_refl 7) hk1 (by omega) hzw
  have hwA : w ∈ A.erase z := Finset.mem_erase.mpr ⟨hwz, hw⟩
  have hsub : B ⊆ (A.erase z).erase w := by
    intro b hb
    have hbx := hBx b hb
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨fun h => ?_, fun h => ?_, hB hb⟩
    · apply hzx
      rw [hcz, ← h, hbx]
    · apply hzx
      rw [← h, hbx]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hwA, Finset.card_erase_of_mem hz, hA] at hc
  omega

/-- A single class of order below 17 has order 11 or 13. -/
lemma small_order {G : Type} [Group G] [Finite G]
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (7 + 1)) (a0 : G) (ha0 : a0 ≠ 1)
    (hlt : orderOf a0 < 17) : orderOf a0 ∈ [11, 13] := by
  have h9 := ord_ge hG ha0
  have c2 := OMA.R_arxiv_1811_10503_R2.coprime_of_noSmall hG a0 (orderOf_pos a0).ne'
    (r := 2) (by norm_num) (by norm_num)
  have c3 := OMA.R_arxiv_1811_10503_R2.coprime_of_noSmall hG a0 (orderOf_pos a0).ne'
    (r := 3) (by norm_num) (by norm_num)
  interval_cases h : orderOf a0
  all_goals first
    | decide
    | exact absurd c2 (by decide)
    | exact absurd c3 (by decide)

theorem main : H1 → H2 → OMA.R_arxiv_1811_10503_R2_H1_R1.H3 := by
  intro h1 h2 G _ _ hG A hA hblock
  classical
  by_cases hone : ∀ a ∈ A, ∀ b ∈ A, Subgroup.zpowers a = Subgroup.zpowers b
  · obtain ⟨a0, ha0⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    have hm : ∀ a ∈ A, orderOf a = orderOf a0 := by
      intro a ha
      rw [← Nat.card_zpowers, ← Nat.card_zpowers, hone a ha a0 ha0]
    have hne : ∀ a ∈ A, a ≠ 1 := by
      intro a ha h
      have hsub : A ⊆ {1} := by
        intro b hb
        rw [Finset.mem_singleton]
        have hz := hone b hb a ha
        rw [h, Subgroup.zpowers_one_eq_bot] at hz
        exact Subgroup.zpowers_eq_bot.mp hz
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
    rcases Nat.lt_or_ge (orderOf a0) 17 with hlt | hge
    · exact small A hA a0 ha0 (fun a ha => hone a ha a0 ha0) hne (orderOf a0)
        (small_order hG a0 (hne a0 ha0) hlt) rfl
    · by_cases hb : orderOf a0 < 49
      · exact h1 G hG A hA hblock hone (fun a ha => by rw [hm a ha]; exact ⟨hge, hb⟩)
      · by_cases hc : orderOf a0 < 7 ^ 6
        · exact h2 G hG A hA hblock hone (fun a ha => by rw [hm a ha]; exact ⟨by omega, hc⟩)
        · exact t1 (by norm_num) hG A hA hblock (orderOf a0) hm (by norm_num at hc ⊢; omega)
  · have hmulti : ∃ a ∈ A, ∃ b ∈ A, Subgroup.zpowers a ≠ Subgroup.zpowers b := by
      by_contra hc
      push Not at hc
      exact hone hc
    obtain ⟨f, hfP, hfinj, hfpow⟩ := thmB5 (by norm_num) hG A
      (cls_le_five hG A hA hblock hmulti) (Finset.Icc 1 7)
      (fun p hp => Finset.mem_Icc.mp hp) (by simp [hA]) (fun _ => by simp)
    exact toFin A 7 hA f hfP hfinj hfpow

end OMA.R_arxiv_1811_10503_R2_H1_R1_H3_R1
