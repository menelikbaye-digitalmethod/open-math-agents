import OMAStatements.S_arxiv_2601_19592
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-!
The two-element set {1, x} identifies the element x inside the reduced power monoid.
The two-element, power preservation, and torsion arguments follow Tringali and Yan
(arXiv:2601.19592, Sections 3–4). The cardinality argument with separated translates
follows Bhowmik and Tringali (arXiv:2607.23301, Proposition 2.4).

For the infinite-order case, center the four translates so that the optional middle
slice contains the identity. The size of this slice and the size of its product
with {1, z} detect membership up to inversion. A product identity then determines
which orientation gives the group multiplication.
-/

namespace Proof_S_arxiv_2601_19592

open scoped Pointwise
open OMA.S_arxiv_2601_19592

variable {G H : Type*} [Group G] [DecidableEq G] [Group H] [DecidableEq H]

private def pair (x : G) : reducedPowerMonoid G := ⟨{1, x}, by change 1 ∈ ({1, x} : Finset G); simp⟩

private lemma one_mem (A : reducedPowerMonoid G) : (1 : G) ∈ A.val := A.property

private lemma pair_mem (x t : G) : t ∈ (pair x).val ↔ t = 1 ∨ t = x := by
  simp [pair]

private lemma pair_one : pair (1 : G) = 1 := by
  apply Subtype.ext
  change ({1, (1 : G)} : Finset G) = {1}
  simp

private lemma pair_inj : Function.Injective (pair (G := G)) := by
  intro x y h
  have hx : x = 1 ∨ x = y := (pair_mem y x).mp (h ▸ (pair_mem x x).mpr (Or.inr rfl))
  have hy : y = 1 ∨ y = x := (pair_mem x y).mp (h.symm ▸ (pair_mem y y).mpr (Or.inr rfl))
  rcases hx with rfl | hxy
  · rcases hy with h | h <;> exact h.symm
  · exact hxy

private lemma mul_mem_iff (A B : reducedPowerMonoid G) (z : G) :
    z ∈ (A * B).val ↔ ∃ a ∈ A.val, ∃ b ∈ B.val, a * b = z := Finset.mem_mul

private lemma mem_mul_l (A B : reducedPowerMonoid G) {x : G} (h : x ∈ A.val) :
    x ∈ (A * B).val :=
  (mul_mem_iff A B x).mpr ⟨x, h, 1, one_mem B, mul_one x⟩

private lemma mem_mul_r (A B : reducedPowerMonoid G) {x : G} (h : x ∈ B.val) :
    x ∈ (A * B).val :=
  (mul_mem_iff A B x).mpr ⟨1, one_mem A, x, h, one_mul x⟩

private lemma mem_pair_mul (x t : G) (A : reducedPowerMonoid G) :
    t ∈ (pair x * A).val ↔ t ∈ A.val ∨ x⁻¹ * t ∈ A.val := by
  simp only [mul_mem_iff, pair_mem]
  constructor
  · rintro ⟨a, rfl | rfl, b, hb, rfl⟩ <;> simp_all
  · rintro (h | h)
    · exact ⟨1, Or.inl rfl, t, h, one_mul t⟩
    · exact ⟨x, Or.inr rfl, x⁻¹ * t, h, by simp⟩

private lemma mem_mul_pair (x t : G) (A : reducedPowerMonoid G) :
    t ∈ (A * pair x).val ↔ t ∈ A.val ∨ t * x⁻¹ ∈ A.val := by
  simp only [mul_mem_iff, pair_mem]
  constructor
  · rintro ⟨a, ha, b, rfl | rfl, rfl⟩ <;> simp_all
  · rintro (h | h)
    · exact ⟨t, h, 1, Or.inl rfl, mul_one t⟩
    · exact ⟨t * x⁻¹, h, x, Or.inr rfl, by simp⟩

private lemma mem_pair_pair (x y t : G) :
    t ∈ (pair x * pair y).val ↔ t = 1 ∨ t = x ∨ t = y ∨ t = x * y := by
  simp only [mem_pair_mul, pair_mem, inv_mul_eq_iff_eq_mul, mul_one]
  tauto

@[simp] private lemma val_pow (A : reducedPowerMonoid G) (n : ℕ) :
    (A ^ n).val = A.val ^ n := (reducedPowerMonoid G).subtype.map_pow A n

private lemma mem_pair_pow (x z : G) (n : ℕ) :
    z ∈ ((pair x) ^ n).val ↔ ∃ i ≤ n, z = x ^ i := by
  induction n generalizing z with
  | zero => change z ∈ ({1} : Finset G) ↔ _; simp
  | succ n ih =>
    rw [pow_succ, mem_mul_pair, ih, ih]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, he⟩)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨i + 1, by omega, by rw [pow_succ, ← he]; simp⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i ≤ n
      · exact Or.inl ⟨i, h, rfl⟩
      · have : i = n + 1 := by omega
        exact Or.inr ⟨n, le_rfl, by simp [this, pow_succ]⟩

private lemma sub_pow (A : reducedPowerMonoid G) {n m : ℕ} (h : n ≤ m) :
    (A ^ n).val ⊆ (A ^ m).val := by
  intro x hx
  rw [← Nat.add_sub_of_le h, pow_add]
  exact mem_mul_l _ _ hx

/-- Removing nonidentity elements of the first power leaves the next product unchanged. -/
private lemma erase_mul (A : reducedPowerMonoid G) (T : Finset G)
    (hT : T ⊆ A.val) (h1 : 1 ∉ T) {n : ℕ} (hn : 2 ≤ n) :
    let B : reducedPowerMonoid G := ⟨(A ^ n).val \ T, Finset.mem_sdiff.mpr ⟨one_mem _, h1⟩⟩
    B * A = A ^ (n + 1) := by
  dsimp only
  apply Subtype.ext
  ext z
  rw [pow_succ]
  constructor
  · intro hz
    obtain ⟨a, ha, b, hb, rfl⟩ := (mul_mem_iff _ _ _).mp hz
    exact (mul_mem_iff _ _ _).mpr ⟨a, (Finset.mem_sdiff.mp ha).1, b, hb, rfl⟩
  · intro hz
    obtain ⟨a, ha, b, hb, rfl⟩ := (mul_mem_iff _ _ _).mp hz
    by_cases ht : a ∈ T
    · by_cases hz : a * b ∈ T
      · exact mem_mul_r _ _ (hT hz)
      · have hm : a * b ∈ (A ^ 2).val := by
          rw [pow_two]
          exact (mul_mem_iff _ _ _).mpr ⟨a, hT ht, b, hb, rfl⟩
        exact mem_mul_l _ _ (Finset.mem_sdiff.mpr ⟨sub_pow A hn hm, hz⟩)
    · exact (mul_mem_iff _ _ _).mpr ⟨a, Finset.mem_sdiff.mpr ⟨ha, ht⟩, b, hb, rfl⟩

private lemma pair_pow_succ_eq_iff (x : G) (n : ℕ) :
    (pair x) ^ (n + 1) = (pair x) ^ n ↔ ∃ i ≤ n, x ^ (n + 1) = x ^ i := by
  constructor
  · intro h
    apply (mem_pair_pow x _ n).mp
    rw [← h]
    exact (mem_pair_pow x _ _).mpr ⟨n + 1, le_rfl, rfl⟩
  · rintro ⟨i, hi, he⟩
    apply Subtype.ext
    ext z
    simp only [mem_pair_pow]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases hj' : j ≤ n
      · exact ⟨j, hj',rfl⟩
      · have : j = n + 1 := by omega
        exact ⟨i, hi, this ▸ he⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by omega, rfl⟩

private lemma pair_pow_succ_order (x : G) (n : ℕ) :
    (pair x) ^ (n + 1) = (pair x) ^ n ↔ 0 < orderOf x ∧ orderOf x ≤ n + 1 := by
  rw [pair_pow_succ_eq_iff]
  constructor
  · rintro ⟨i, hi, he⟩
    have hp : x ^ (n + 1 - i) = 1 := by
      apply mul_left_cancel (a := x ^ i)
      rw [← pow_add, mul_one, Nat.add_sub_of_le (by omega : i ≤ n + 1), he]
    exact ⟨by have := orderOf_dvd_of_pow_eq_one hp; by_contra! h; simp [show orderOf x = 0 by omega] at this; omega,
      le_trans (Nat.le_of_dvd (by omega : 0 < n + 1 - i) (orderOf_dvd_of_pow_eq_one hp)) (by omega)⟩
  · rintro ⟨hp, hl⟩
    refine ⟨n + 1 - orderOf x, by omega, ?_⟩
    conv_lhs => rw [← Nat.sub_add_cancel hl, pow_add, pow_orderOf_eq_one, mul_one]

private lemma fiber_bound (x : G) (A : reducedPowerMonoid G)
    (h : A * pair x = (pair x) ^ 3) :
    A.val ⊆ ((pair x) ^ 3).val := by
  intro z hz
  exact h ▸ mem_mul_l A (pair x) hz

private lemma eq_pair_of_no_two (A : reducedPowerMonoid G)
    (h : ¬ ∃ x y : G, x ∈ A.val ∧ y ∈ A.val ∧ x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y) :
    ∃ a, A = pair a := by
  by_cases he : ∃ x ∈ A.val, x ≠ 1
  · obtain ⟨a, ha, hn⟩ := he
    refine ⟨a, Subtype.ext (Finset.ext fun x => ?_)⟩
    rw [pair_mem]
    constructor
    · intro hx
      by_cases h1 : x = 1
      · exact Or.inl h1
      · exact Or.inr (by by_contra hc; exact h ⟨x, a, hx, ha, h1, hn, hc⟩)
    · rintro (rfl | rfl)
      · exact one_mem A
      · exact ha
  · refine ⟨1, Subtype.ext (Finset.ext fun x => ?_)⟩
    simp only [pair_mem, or_self]
    exact ⟨fun hx ↦ by_contra fun h' ↦ he ⟨x, hx, h'⟩, fun hx ↦ hx ▸ one_mem A⟩

private def Fiber (A : reducedPowerMonoid G) :=
  {B : reducedPowerMonoid G // B * A = A ^ 3}

private def fiberEquiv (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (A : reducedPowerMonoid G) : Fiber A ≃ Fiber (f A) where
  toFun B := ⟨f B.val, by rw [← map_mul, B.property, map_pow]⟩
  invFun B := ⟨f.symm B.val, f.injective (by simpa [map_mul, map_pow] using B.property)⟩
  left_inv B := Subtype.ext (f.symm_apply_apply B.val)
  right_inv B := Subtype.ext (f.apply_symm_apply B.val)

private def removed (A : reducedPowerMonoid G) (n : ℕ) (T : Finset G) (h1 : 1 ∉ T) :
    reducedPowerMonoid G :=
  ⟨(A ^ n).val \ T, Finset.mem_sdiff.mpr ⟨one_mem _, h1⟩⟩

private lemma removed_inj (A : reducedPowerMonoid G) {n : ℕ} (hn : 1 ≤ n)
    {T U : Finset G} (hT : T ⊆ A.val) (hU : U ⊆ A.val)
    (h1 : 1 ∉ T) (h2 : 1 ∉ U)
    (h : removed A n T h1 = removed A n U h2) : T = U := by
  ext z
  have e : z ∈ (A ^ n).val \ T ↔ z ∈ (A ^ n).val \ U := by
    change z ∈ (removed A n T h1).val ↔ z ∈ (removed A n U h2).val
    rw [h]
  simp only [Finset.mem_sdiff] at e
  have aux : A.val ⊆ (A ^ n).val := by simpa using sub_pow A hn
  constructor
  · intro hz
    by_contra hnz
    exact ((e.mpr ⟨aux (hT hz), hnz⟩).2 hz)
  · intro hz
    by_contra hnz
    exact ((e.mp ⟨aux (hU hz), hnz⟩).2 hz)

private lemma fiber_lower {A : reducedPowerMonoid G} {x y : G}
    (hx : x ∈ A.val) (hy : y ∈ A.val) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x ≠ y) :
    Nonempty (Fin 4 ↪ Fiber A) := by
  let T := ({x, y} : Finset G).powerset
  have hc : T.card = 4 := by simp [T, Finset.card_pair hxy]
  let f : T → Fiber A := fun t =>
    have ht := Finset.mem_powerset.mp t.property
    have hs : t.val ⊆ A.val := ht.trans (by simpa [Finset.insert_subset_iff] using And.intro hx hy)
    have h1 : 1 ∉ t.val := fun h => by simpa [Ne.symm hx1, Ne.symm hy1] using ht h
    ⟨removed A 2 t.val h1, erase_mul A t.val hs h1 (by decide)⟩
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    refine removed_inj A (n := 2) (by decide) (by
      intro z hz
      have := Finset.mem_powerset.mp a.property hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> assumption) (by
      intro z hz
      have := Finset.mem_powerset.mp b.property hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> assumption) ?_ ?_ (congrArg Subtype.val h)
    all_goals
      intro hm
      first | have hh := Finset.mem_powerset.mp a.property hm | have hh := Finset.mem_powerset.mp b.property hm
      simp [Ne.symm hx1, Ne.symm hy1] at hh
  exact ⟨(T.equivFin.trans (finCongr hc)).symm.toEmbedding.trans ⟨f, hi⟩⟩

private lemma fiber_erase_bound {x : G} {k : ℕ} (e : Fin k ↪ Fiber (pair x))
    (S : Finset (Finset G)) (hS : ∀ A : Fiber (pair x), A.val.val.erase 1 ∈ S) :
    k ≤ S.card := by
  let E : Fin k ↪ S := ⟨fun i => ⟨(e i).val.val.erase 1, hS (e i)⟩, by
    intro i j h
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    have d := congrArg Subtype.val h
    simpa [Finset.insert_erase (one_mem (e i).val), Finset.insert_erase (one_mem (e j).val)]
      using congrArg (insert (1 : G)) d⟩
  simpa using Fintype.card_le_of_injective E E.injective

private lemma fiber_exponent_bound {x : G} {k m : ℕ} (e : Fin k ↪ Fiber (pair x))
    (hs : (pair x) ^ 3 = (pair x) ^ m) (strict : Prop) [Decidable strict]
    (hne : strict → ∀ A : Fiber (pair x), A.val ≠ 1) :
    k ≤ 2 ^ m - if strict then 1 else 0 := by
  let S := (Finset.range m).image (fun i => x ^ (i + 1))
  have hC : S.card ≤ m := (Finset.card_image_le).trans_eq (Finset.card_range _)
  have hs' (A : Fiber (pair x)) : A.val.val.erase 1 ⊆ S := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := (mem_pair_pow x z m).mp (hs ▸ fiber_bound x A.val A.property
      (Finset.mem_of_mem_erase hz))
    have ip : i ≠ 0 := by
      rintro rfl
      exact Finset.ne_of_mem_erase hz (pow_zero x)
    exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), by
      congr 1; omega⟩
  split_ifs with h
  · have hb := fiber_erase_bound e (S.powerset.erase ∅) (by
      intro A
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr (hs' A)⟩
      intro he
      apply hne h A
      apply Subtype.ext
      change A.val.val = {1}
      simpa [Finset.insert_erase (one_mem A.val)] using congrArg (insert (1 : G)) he)
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset] at hb
    exact hb.trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hC) _)
  · simpa using (fiber_erase_bound e S.powerset
      (fun A => Finset.mem_powerset.mpr (hs' A))).trans
        (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hC)

private lemma fiber_long_bound {x : G} {k : ℕ} (e : Fin k ↪ Fiber (pair x))
    (hord : orderOf x = 0 ∨ 4 < orderOf x) : k ≤ 2 := by
  have inj (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) (he : x ^ i = x ^ j) : i = j := by
    rcases hord with h | h
    · exact (pow_inj_iff_of_orderOf_eq_zero h).mp he
    · have he' : i % orderOf x = j % orderOf x := pow_eq_pow_iff_modEq.mp he
      exact (Nat.mod_eq_of_lt (by omega : i < orderOf x)).symm.trans <|
        he'.trans (Nat.mod_eq_of_lt (by omega : j < orderOf x))
  apply (fiber_erase_bound e ({({x ^ 2} : Finset G), {x, x ^ 2}} : Finset (Finset G)) ?_).trans
    ((Finset.card_insert_le _ _).trans (by simp))
  intro A
  have hsub (t : G) (ht : t ∈ A.val.val) : t = 1 ∨ t = x ∨ t = x ^ 2 := by
    obtain ⟨i, hi, rfl⟩ := (mem_pair_pow x t 3).mp (fiber_bound x A.val A.property ht)
    interval_cases i
    · simp
    · simp
    · simp
    · exfalso
      have hm : x ^ 4 ∈ (A.val * pair x).val :=
        (mul_mem_iff _ _ _).mpr ⟨x ^ 3, ht, x, (pair_mem _ _).mpr (Or.inr rfl), by rw [← pow_succ]⟩
      rw [A.property] at hm
      obtain ⟨j, hj, he⟩ := (mem_pair_pow x _ 3).mp hm
      have := inj 4 j (by decide) (by omega) he
      omega
  have h2 : x ^ 2 ∈ A.val.val := by
    have h3 := (mem_pair_pow x (x ^ 3) 3).mpr ⟨3, le_rfl, rfl⟩
    rw [← A.property, mem_mul_pair] at h3
    rcases h3 with h3 | h3
    · rcases hsub _ h3 with h | h | h
      · have := inj 3 0 (by decide) (by decide) (by simpa using h); omega
      · have := inj 3 1 (by decide) (by decide) (by simpa using h); omega
      · have := inj 3 2 (by decide) (by decide) h; omega
    · simpa [pow_succ x 2] using h3
  have h21 : x ^ 2 ≠ 1 := fun h => by
    have := inj 2 0 (by decide) (by decide) (by simpa using h); omega
  have h1 : x ≠ 1 := fun h => by
    have := inj 1 0 (by decide) (by decide) (by simpa using h); omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hx : x ∈ A.val.val
  · right
    ext t
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    grind
  · left
    ext t
    simp only [Finset.mem_erase, Finset.mem_singleton]
    grind

private lemma fiber_double {A : reducedPowerMonoid G} {x y : G}
    (hx : x ∈ A.val) (hy : y ∈ A.val) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x ≠ y)
    (hstep : A ^ 3 = A ^ 4) (hne : A ^ 2 ≠ A ^ 3) : Nonempty (Fin 8 ↪ Fiber A) := by
  let T := ({x, y} : Finset G).powerset
  have hc : T.card = 4 := by simp [T, Finset.card_pair hxy]
  have hs (t : T) : t.val ⊆ A.val := (Finset.mem_powerset.mp t.property).trans (by
    simpa [Finset.insert_subset_iff] using And.intro hx hy)
  have h1 (t : T) : 1 ∉ t.val := fun h => by
    simpa [T, Ne.symm hx1, Ne.symm hy1] using Finset.mem_powerset.mp t.property h
  let low (t : T) : Fiber A := ⟨removed A 2 t.val (h1 t), erase_mul A t.val (hs t) (h1 t) (by decide)⟩
  let high (t : T) : Fiber A := ⟨removed A 3 t.val (h1 t), (erase_mul A t.val (hs t) (h1 t) (by decide)).trans hstep.symm⟩
  have hl : Function.Injective low := by
    intro a b h
    exact Subtype.ext (removed_inj A (by decide) (hs a) (hs b) (h1 a) (h1 b) (congrArg Subtype.val h))
  have hh : Function.Injective high := by
    intro a b h
    exact Subtype.ext (removed_inj A (by decide) (hs a) (hs b) (h1 a) (h1 b) (congrArg Subtype.val h))
  have notsub : ¬ (A ^ 3).val ⊆ (A ^ 2).val := fun h =>
    hne (Subtype.ext (Finset.Subset.antisymm (sub_pow A (by decide)) h))
  obtain ⟨z, hz, hn⟩ := Finset.not_subset.mp notsub
  have dis (a b : T) : low a ≠ high b := by
    intro e
    have hz' : z ∈ (high b).val.val :=
      Finset.mem_sdiff.mpr ⟨hz, fun ht => hn (sub_pow A (n := 1) (by decide) (by simpa only [pow_one] using hs b ht))⟩
    rw [← e] at hz'
    exact hn (Finset.mem_sdiff.mp hz').1
  let E : T ⊕ T ↪ Fiber A := ⟨Sum.elim low high, by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (hl h)
    · exact False.elim (dis a b h)
    · exact False.elim (dis b a h.symm)
    · exact congrArg Sum.inr (hh h)⟩
  have hc' : Fintype.card (T ⊕ T) = 8 := by simp [Fintype.card_sum, hc]
  exact ⟨((Fintype.equivFin _).trans (finCongr hc')).symm.toEmbedding.trans E⟩

/-- The equation B * {1, x} = {1, x}^3 has too few solutions for the image to contain three elements. -/
private lemma map_pair (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (x : G) : ∃ y, f (pair x) = pair y := by
  apply eq_pair_of_no_two
  rintro ⟨a, b, ha, hb, ha1, hb1, hab⟩
  obtain ⟨E⟩ := fiber_lower ha hb ha1 hb1 hab
  let e := E.trans (fiberEquiv f (pair x)).symm.toEmbedding
  have hi (n : ℕ) : (f (pair x)) ^ (n + 1) = (f (pair x)) ^ n ↔
      (pair x) ^ (n + 1) = (pair x) ^ n := by
    simp only [← map_pow, f.injective.eq_iff]
  have hnon (hn : orderOf x = 3 ∨ orderOf x = 4)
      (A : Fiber (pair x)) : A.val ≠ 1 := by
    intro h
    have hh := A.property
    rw [h, one_mul] at hh
    have hp : (pair x) ^ 2 = (pair x) ^ 1 := by
      apply Subtype.ext
      apply Finset.Subset.antisymm ?_ (sub_pow _ (by decide))
      rw [pow_one]
      intro z hz
      rw [hh]
      exact sub_pow _ (by decide) hz
    have := (pair_pow_succ_order x 1).mp hp
    omega
  by_cases h1 : x = 1
  · have hh : f (pair x) = 1 := by simp [h1, pair_one]
    exact ha1 (by simpa [hh] using ha)
  by_cases h2 : orderOf x = 2
  · have hp : (pair x) ^ 3 = (pair x) ^ 1 :=
      ((pair_pow_succ_order x 2).mpr (by omega)).trans ((pair_pow_succ_order x 1).mpr (by omega))
    have hb := fiber_exponent_bound e hp False (by simp)
    norm_num at hb
  by_cases h3 : orderOf x = 3
  · have hp : (pair x) ^ 3 = (pair x) ^ 2 := (pair_pow_succ_order x 2).mpr (by omega)
    have hb := fiber_exponent_bound e hp True (fun _ => hnon (Or.inl h3))
    norm_num at hb
  by_cases h4 : orderOf x = 4
  · have he : (f (pair x)) ^ 3 = (f (pair x)) ^ 4 := ((hi 3).mpr ((pair_pow_succ_order x 3).mpr (by omega))).symm
    have hn : (f (pair x)) ^ 2 ≠ (f (pair x)) ^ 3 := by
      intro hh
      have := (pair_pow_succ_order x 2).mp ((hi 2).mp hh.symm)
      omega
    obtain ⟨E'⟩ := fiber_double ha hb ha1 hb1 hab he hn
    have hb := fiber_exponent_bound (E'.trans (fiberEquiv f (pair x)).symm.toEmbedding)
      (m := 3) rfl True (fun _ => hnon (Or.inr h4))
    norm_num at hb
  have hne : orderOf x ≠ 1 := by simpa [orderOf_eq_one_iff] using h1
  have hb := fiber_long_bound e (by omega)
  omega

private noncomputable def pullback (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x : G) : H :=
  (map_pair f x).choose

private lemma pullback_spec (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x : G) :
    f (pair x) = pair (pullback f x) := (map_pair f x).choose_spec

private lemma pullback_cancel (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x : G) :
    pullback f.symm (pullback f x) = x := by
  apply pair_inj
  rw [← pullback_spec, ← pullback_spec, MulEquiv.symm_apply_apply]

private noncomputable def pullEquiv (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) : G ≃ H where
  toFun := pullback f
  invFun := pullback f.symm
  left_inv := pullback_cancel f
  right_inv x := by simpa only [MulEquiv.symm_symm] using pullback_cancel f.symm x

private lemma pull_inj (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) :
    Function.Injective (pullback f) := (pullEquiv f).injective

private lemma pull_one (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) : pullback f 1 = 1 := by
  apply pair_inj
  simp only [← pullback_spec, pair_one, map_one]

private lemma pull_order (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x : G) :
    orderOf (pullback f x) = orderOf x := by
  have h (n : ℕ) : (0 < orderOf (pullback f x) ∧ orderOf (pullback f x) ≤ n + 1) ↔
      (0 < orderOf x ∧ orderOf x ≤ n + 1) := by
    rw [← pair_pow_succ_order, ← pair_pow_succ_order, ← pullback_spec, ← map_pow, ← map_pow,
      f.injective.eq_iff]
  have hx := h (orderOf x - 1)
  have hy := h (orderOf (pullback f x) - 1)
  omega

private lemma mem_grid (a b z : G) (m n : ℕ) :
    z ∈ ((pair a) ^ m * (pair b) ^ n).val ↔ ∃ i ≤ m, ∃ j ≤ n, z = a ^ i * b ^ j := by
  simp only [mul_mem_iff, mem_pair_pow]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩

private lemma pair_pow_double (x : G) (k : ℕ) :
    pair (x ^ (k + 1)) * (pair x) ^ k = (pair x) ^ (k + 1 + k) := by
  apply Subtype.ext
  ext z
  simp only [mem_pair_mul, mem_pair_pow]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, he⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨k + 1 + i, by omega, by rw [pow_add, ← he]; simp⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i ≤ k
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr ⟨i - (k + 1), by omega, by
        rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_of_le (show k + 1 ≤ i by omega)]⟩

omit [DecidableEq G] in
private lemma pow_idx_inj (x : G) {i j : ℕ}
    (hi : orderOf x = 0 ∨ i < orderOf x) (hj : orderOf x = 0 ∨ j < orderOf x)
    (h : x ^ i = x ^ j) : i = j := by
  by_cases hn : orderOf x = 0
  · exact (pow_inj_iff_of_orderOf_eq_zero hn).mp h
  · have he : i % orderOf x = j % orderOf x := pow_eq_pow_iff_modEq.mp h
    exact (Nat.mod_eq_of_lt (hi.resolve_left hn)).symm.trans <|
      he.trans (Nat.mod_eq_of_lt (hj.resolve_left hn))

/-- The least exponent representing the image of x ^ k is at most k. -/
private lemma pull_pow_le (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x : G)
    (k : ℕ) (hk : orderOf x = 0 ∨ k < orderOf x) :
    ∃ j ≤ k, pullback f (x ^ k) = (pullback f x) ^ j := by
  cases k with
  | zero => exact ⟨0, le_rfl, by simp [pull_one]⟩
  | succ k =>
    let y := pullback f x
    let w := pullback f (x ^ (k + 1))
    have hs : pair w * (pair y) ^ k = (pair y) ^ (k + 1 + k) := by
      simpa only [map_mul, map_pow, pullback_spec] using congrArg f (pair_pow_double x k)
    have hw : w ∈ ((pair y) ^ (k + 1 + k)).val := by
      rw [← hs]
      exact mem_mul_l _ _ ((pair_mem _ _).mpr (Or.inr rfl))
    obtain ⟨l, hl, hwl⟩ := (mem_pair_pow y w _).mp hw
    let j := l % orderOf y
    have hjl : j ≤ l := Nat.mod_le _ _
    have hwj : w = y ^ j := hwl.trans (pow_mod_orderOf _ _).symm
    refine ⟨j, ?_, hwj⟩
    by_contra! h
    have ht : y ^ (j - 1) ∈ ((pair y) ^ (k + 1 + k)).val :=
      (mem_pair_pow _ _ _).mpr ⟨j - 1, by omega, rfl⟩
    rw [← hs, hwj, mem_pair_mul, mem_pair_pow, mem_pair_pow] at ht
    have hky : orderOf y = 0 ∨ k + 1 < orderOf y := by simpa [y, pull_order] using hk
    have hj : orderOf y = 0 ∨ j < orderOf y := by
      by_cases h0 : orderOf y = 0
      · exact Or.inl h0
      · exact Or.inr (Nat.mod_lt _ (by omega))
    rcases ht with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
    · have := pow_idx_inj y (by omega : orderOf y = 0 ∨ j - 1 < orderOf y)
        (by omega : orderOf y = 0 ∨ i < orderOf y) he
      omega
    · have hpow : y ^ (i + 1) = 1 := by
        have he' : y ^ (j - 1) = y ^ j * y ^ i := (inv_mul_eq_iff_eq_mul).mp he
        apply mul_left_cancel (a := y ^ (j - 1))
        rw [mul_one, ← pow_add]
        have hsum : j - 1 + (i + 1) = j + i := by omega
        rw [hsum, pow_add]
        exact he'.symm
      have := pow_idx_inj y (by omega : orderOf y = 0 ∨ i + 1 < orderOf y)
        (by omega : orderOf y = 0 ∨ 0 < orderOf y) (by simpa using hpow)
      omega

private lemma pull_pow (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x : G) (k : ℕ) :
    pullback f (x ^ k) = (pullback f x) ^ k := by
  let r := k % orderOf x
  have hr : orderOf x = 0 ∨ r < orderOf x := by
    by_cases h0 : orderOf x = 0
    · exact Or.inl h0
    · exact Or.inr (Nat.mod_lt _ (by omega))
  have hxr : x ^ r = x ^ k := pow_mod_orderOf _ _
  have hyr : (pullback f x) ^ r = (pullback f x) ^ k := by
    simpa [r, pull_order] using pow_mod_orderOf (pullback f x) k
  rw [← hxr, ← hyr]
  obtain ⟨j, hj, hgj⟩ := pull_pow_le f x r hr
  obtain ⟨i, hi, hgi⟩ := pull_pow_le f.symm (pullback f x) j
    (by rw [pull_order]; omega)
  rw [← hgj, pullback_cancel, pullback_cancel] at hgi
  have hh := pow_idx_inj x hr (by omega : orderOf x = 0 ∨ i < orderOf x) hgi
  have : j = r := by omega
  simpa [this] using hgj

private lemma inverse_pair_identity (x : G) :
    (pair x) ^ 2 * pair x⁻¹ = pair (x ^ 2) * pair x⁻¹ := by
  apply Subtype.ext
  ext z
  rw [mem_mul_pair, mem_mul_pair]
  simp only [inv_inv, mem_pair_pow, pair_mem]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, he⟩) <;> interval_cases i <;>
      simp_all [pow_two, mul_assoc, mul_eq_one_iff_eq_inv]
  · rintro ((h | h) | (h | h))
    · exact Or.inl ⟨0, by decide, by simpa using h⟩
    · exact Or.inl ⟨2, le_rfl, h⟩
    · exact Or.inr ⟨0, by decide, by simpa using h⟩
    · exact Or.inr ⟨2, le_rfl, h⟩

private lemma pull_inv (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x : G) :
    pullback f x⁻¹ = (pullback f x)⁻¹ := by
  by_cases h1 : x = 1
  · simp [h1, pull_one]
  by_cases h2 : x⁻¹ = x
  · have hx : x ^ 2 = 1 := by simpa only [pow_two, h2] using inv_mul_cancel x
    have hy : (pullback f x) ^ 2 = 1 := by rw [← pull_pow, hx, pull_one]
    rw [h2]
    exact (eq_inv_of_mul_eq_one_left (by simpa only [pow_two] using hy))
  let y := pullback f x
  let z := pullback f x⁻¹
  have hi : (pair y) ^ 2 * pair z = pair (y ^ 2) * pair z := by
    simpa only [map_mul, map_pow, pullback_spec, pull_pow] using congrArg f (inverse_pair_identity x)
  have hm : y ∈ (pair (y ^ 2) * pair z).val := by
    rw [← hi]
    exact mem_mul_l _ _ ((mem_pair_pow _ _ _).mpr ⟨1, by decide, by simp⟩)
  rcases (mem_pair_pair ..).mp hm with h | h | h | h
  · exact False.elim (h1 (pull_inj f (h.trans (pull_one f).symm)))
  · have he : y = 1 := by
      apply mul_left_cancel (a := y)
      simpa [pow_two] using h.symm
    exact False.elim (h1 (pull_inj f (he.trans (pull_one f).symm)))
  · exact False.elim (h2 (pull_inj f h.symm))
  · calc
      z = (y ^ 2)⁻¹ * y := (eq_inv_mul_iff_mul_eq).mpr h.symm
      _ = y⁻¹ := by group

private lemma pull_zpow (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x : G) (n : ℤ) :
    pullback f (x ^ n) = (pullback f x) ^ n := by
  cases n with
  | ofNat n => simpa using pull_pow f x n
  | negSucc n => simp [zpow_negSucc, pull_inv, pull_pow]

private def lift (f : G ≃* H) : reducedPowerMonoid G ≃* reducedPowerMonoid H where
  toFun A := ⟨A.val.map f.toEquiv.toEmbedding, Finset.mem_map.mpr ⟨1, one_mem A, map_one f⟩⟩
  invFun B := ⟨B.val.map f.symm.toEquiv.toEmbedding, Finset.mem_map.mpr ⟨1, one_mem B, map_one f.symm⟩⟩
  left_inv A := by
    apply Subtype.ext
    ext x
    simp
  right_inv B := by
    apply Subtype.ext
    ext x
    simp
  map_mul' A B := by
    apply Subtype.ext
    ext y
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, mul_mem_iff]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, (map_mul f a b).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul f a b⟩

private def shift (t : G) (i : ℤ) (A : Finset G) : Finset G :=
  A.map (Equiv.mulRight (t ^ i)).toEmbedding

omit [DecidableEq G] in
private lemma mem_shift (t : G) (i : ℤ) (A : Finset G) (z : G) :
    z ∈ shift t i A ↔ z * (t ^ i)⁻¹ ∈ A := by
  simp [shift]

omit [DecidableEq G] in
private lemma shift_zero (t : G) (A : Finset G) : shift t 0 A = A := by
  ext z; simp [mem_shift]

omit [DecidableEq G] in
private lemma shift_sub (t : G) (i : ℤ) (A B : Finset G) (h : A ⊆ B) :
    shift t i A ⊆ shift t i B := fun _ hz => (mem_shift ..).mpr (h ((mem_shift ..).mp hz))

omit [DecidableEq G] in
private lemma shift_step (t : G) (i : ℤ) (A : Finset G) (z : G) :
    z * t ∈ shift t (i + 1) A ↔ z ∈ shift t i A := by
  simp [mem_shift, zpow_add, mul_assoc]

private def Separate (t : G) (A : Finset G) : Prop :=
  ∀ i j : ℤ, -2 ≤ i → i ≤ 4 → -2 ≤ j → j ≤ 4 → i ≠ j →
    Disjoint (shift t i A) (shift t j A)

private lemma eventually_separate (t : G) (ht : orderOf t = 0) (A : Finset G) :
    ∃ N : ℕ, ∀ n ≥ N, Separate (t ^ n) A := by
  classical
  have hinj : Function.Injective (fun k : ℤ => t ^ k) := by
    intro i j h
    have h' : i % (orderOf t : ℤ) = j % (orderOf t : ℤ) := zpow_eq_zpow_iff_modEq.mp h
    simpa [ht] using h'
  let D := A⁻¹ * A
  let S : Set ℤ := (fun k : ℤ => t ^ k) ⁻¹' (D : Set G)
  have hS : S.Finite := D.finite_toSet.preimage hinj.injOn
  let M := (hS.toFinset.image Int.natAbs).sup id
  refine ⟨M + 1, ?_⟩
  intro n hn i j _ _ _ _ hij
  rw [Finset.disjoint_left]
  intro z hi hj
  rw [shift, Finset.mem_map] at hi hj
  obtain ⟨a, ha, hea⟩ := hi
  obtain ⟨b, hb, heb⟩ := hj
  have h : a * (t ^ n) ^ i = b * (t ^ n) ^ j := hea.trans heb.symm
  have hx : t ^ ((n : ℤ) * (i - j)) = a⁻¹ * b := by
    calc
      _ = (t ^ n) ^ i * ((t ^ n) ^ j)⁻¹ := by
        rw [Int.mul_sub, zpow_sub, zpow_mul, zpow_mul]
        simp
      _ = a⁻¹ * b := by
        have h' := congrArg (fun w => a⁻¹ * w * ((t ^ n) ^ j)⁻¹) h
        simpa [mul_assoc] using h'
  have hxS : (n : ℤ) * (i - j) ∈ S := by
    change t ^ ((n : ℤ) * (i - j)) ∈ D
    rw [hx]
    exact Finset.mem_mul.mpr ⟨a⁻¹, by simpa, b, hb, rfl⟩
  have hle : ((n : ℤ) * (i - j)).natAbs ≤ M :=
    Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨_, hS.mem_toFinset.mpr hxS, rfl⟩)
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hle
  have hpos : 0 < (i - j).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hij)
  have hn' := Nat.le_mul_of_pos_right n hpos
  omega

private def pad (t : G) (k : ℤ) (A U : Finset G) : Finset G :=
  shift t k A ∪ shift t (k + 1) U ∪ shift t (k + 2) A

private def span (t : G) (k : ℤ) (A : Finset G) : Finset G :=
  shift t k A ∪ shift t (k + 1) A ∪ shift t (k + 2) A ∪ shift t (k + 3) A

/-- Of the four consecutive translates on the right, layers k and k + 2 force full
occupancy in X. The layer k + 1 can contain any subset of the corresponding translate. -/
private lemma pad_fiber (t : G) (k : ℤ) (hk : k = 0 ∨ k = -1)
    (A : Finset G) (ha : Separate t A) (X : reducedPowerMonoid G) :
    (X * pair t).val = span t k A ↔
      ∃ U ⊆ A, X.val = pad t k A U := by
  have apart {i j : ℤ} {z : G} (hi : k - 1 ≤ i ∧ i ≤ k + 4)
      (hj : k - 1 ≤ j ∧ j ≤ k + 4) (hne : i ≠ j)
      (h : z ∈ shift t i A) : z ∉ shift t j A :=
    (Finset.disjoint_left.mp (ha i j (by omega) (by omega) (by omega) (by omega) hne)) h
  have step (i : ℤ) (z : G) : z * t⁻¹ ∈ shift t i A ↔ z ∈ shift t (i + 1) A := by
    rw [← shift_step t i A (z * t⁻¹)]
    simp
  have step' (i : ℤ) (z : G) (U : Finset G) :
      z * t⁻¹ ∈ shift t i U ↔ z ∈ shift t (i + 1) U := by
    rw [← shift_step t i U (z * t⁻¹)]
    simp
  have idx₁ : k + 1 + 1 = k + 2 := by omega
  have idx₂ : k + 2 + 1 = k + 3 := by omega
  have idx₃ : k + 3 + 1 = k + 4 := by omega
  constructor
  · intro he
    have sub (z : G) (hz : z ∈ X.val) :
        z ∈ shift t k A ∨ z ∈ shift t (k + 1) A ∨ z ∈ shift t (k + 2) A ∨ z ∈ shift t (k + 3) A := by
      have hm := mem_mul_l X (pair t) hz
      rw [he] at hm
      simp only [span, Finset.mem_union] at hm
      tauto
    have sub' (z : G) (hz : z ∈ X.val) :
        z ∈ shift t k A ∨ z ∈ shift t (k + 1) A ∨ z ∈ shift t (k + 2) A := by
      rcases sub z hz with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exfalso
        have hh : z * t ∈ (X * pair t).val := (mem_mul_pair _ _ _).mpr (Or.inr (by simpa using hz))
        rw [he] at hh
        have hh' : z * t ∈ shift t (k + 4) A := by simpa [idx₃] using (shift_step t (k + 3) A z).mpr h
        simp only [span, Finset.mem_union] at hh
        rcases hh with ((h' | h') | h') | h' <;>
          exact apart (by omega) (by omega) (by omega) hh' h'
    have force0 (z : G) (hz : z ∈ shift t k A) : z ∈ X.val := by
      have hm : z ∈ (X * pair t).val := by rw [he]; simp [span, hz]
      rcases (mem_mul_pair _ _ _).mp hm with h | h
      · exact h
      · exfalso
        have hh := sub' _ h
        rw [step, step, step, idx₁, idx₂] at hh
        rcases hh with h' | h' | h' <;> exact apart (by omega) (by omega) (by omega) hz h'
    have force2 (z : G) (hz : z ∈ shift t (k + 2) A) : z ∈ X.val := by
      have hz' : z * t ∈ shift t (k + 3) A := by simpa [idx₂] using (shift_step t (k + 2) A z).mpr hz
      have hm : z * t ∈ (X * pair t).val := by rw [he]; simp [span, hz']
      rcases (mem_mul_pair _ _ _).mp hm with h | h
      · exfalso
        rcases sub' _ h with h' | h' | h' <;> exact apart (by omega) (by omega) (by omega) hz' h'
      · simpa using h
    let U := A.filter (fun a => a * t ^ (k + 1) ∈ X.val)
    refine ⟨U, Finset.filter_subset _ _, ?_⟩
    have hu (z : G) : z ∈ shift t (k + 1) U ↔ z ∈ shift t (k + 1) A ∧ z ∈ X.val := by
      simp [U, mem_shift, mul_assoc]
    ext z
    simp only [pad, Finset.mem_union, hu]
    constructor
    · intro hz
      rcases sub' z hz with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨h, hz⟩)
      · exact Or.inr h
    · rintro ((h | ⟨_, h⟩) | h)
      · exact force0 z h
      · exact h
      · exact force2 z h
  · rintro ⟨U, hU, hX⟩
    ext z
    simp only [mem_mul_pair, hX, pad, span, Finset.mem_union, step, step', idx₁, idx₂]
    have h1 : z ∈ shift t (k + 1) U → z ∈ shift t (k + 1) A := fun hz => shift_sub _ _ _ _ hU hz
    have h2 : z ∈ shift t (k + 2) U → z ∈ shift t (k + 2) A := fun hz => shift_sub _ _ _ _ hU hz
    tauto

private lemma pad_inj (t : G) {k : ℤ} (hk : k = 0 ∨ k = -1) {A U V : Finset G}
    (ha : Separate t A) (hU : U ⊆ A) (hV : V ⊆ A) (h : pad t k A U = pad t k A V) :
    U = V := by
  ext z
  by_cases hz : z ∈ A
  · let w := z * t ^ (k + 1)
    have hm : w ∈ shift t (k + 1) A := by simpa [w, mem_shift] using hz
    have d0 : w ∉ shift t k A := Finset.disjoint_left.mp
      (ha (k + 1) k (by omega) (by omega) (by omega) (by omega) (by omega)) hm
    have d2 : w ∉ shift t (k + 2) A := Finset.disjoint_left.mp
      (ha (k + 1) (k + 2) (by omega) (by omega) (by omega) (by omega) (by omega)) hm
    have he : w ∈ pad t k A U ↔ w ∈ pad t k A V := by rw [h]
    simpa [pad, d0, d2, w, mem_shift] using he
  · exact ⟨fun h => (hz (hU h)).elim, fun h => (hz (hV h)).elim⟩

private lemma span_zero (t : G) (A : reducedPowerMonoid G) :
    (A * pair t ^ 3).val = span t 0 A.val := by
  ext z
  simp only [span, shift_zero, zero_add]
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, ← mul_assoc, mem_mul_pair]
  simp only [show (2 : ℕ) = 1 + 1 by decide, pow_succ, ← mul_assoc, mem_mul_pair]
  simp only [mul_assoc, ← pow_two]
  have he : (t ^ 2)⁻¹ * t⁻¹ = t⁻¹ * (t ^ 2)⁻¹ := by group
  simp [mem_shift, zpow_ofNat, pow_succ t 2, he]
  tauto

private lemma span_center (t : G) (A : reducedPowerMonoid G) :
    (A * pair t⁻¹ * pair t ^ 2).val = span t (-1) A.val := by
  ext z
  simp only [span, show (-1 : ℤ) + 1 = 0 by decide, show (-1 : ℤ) + 2 = 1 by decide,
    show (-1 : ℤ) + 3 = 2 by decide, shift_zero, pow_two, ← mul_assoc, mem_mul_pair,
    inv_inv]
  simp [mem_shift, pow_two, mul_assoc]
  tauto

private def Equation (p q : reducedPowerMonoid G) :=
  {X : reducedPowerMonoid G // X * p=q}

private def equationEquiv (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (p q : reducedPowerMonoid G) : Equation p q ≃ Equation (f p) (f q) where
  toFun X := ⟨f X.val, by rw [← map_mul, X.property]⟩
  invFun X := ⟨f.symm X.val, f.injective (by simpa [map_mul] using X.property)⟩
  left_inv X := Subtype.ext (f.symm_apply_apply X.val)
  right_inv X := Subtype.ext (f.apply_symm_apply X.val)

private noncomputable def padEquiv (t : G) (A : reducedPowerMonoid G) (ha : Separate t A.val) :
    ↥A.val.powerset ≃ Equation (pair t) (A * pair t ^ 3) := by
  let F : ↥A.val.powerset → Equation (pair t) (A * pair t ^ 3) := fun U =>
    let X : reducedPowerMonoid G := ⟨pad t 0 A.val U.val, by
      change 1 ∈ pad t 0 A.val U.val
      simp [pad, shift_zero, one_mem A]⟩
    ⟨X, Subtype.ext ((pad_fiber t 0 (Or.inl rfl) A.val ha X).mpr
       ⟨U.val, Finset.mem_powerset.mp U.property, rfl⟩ |>.trans (span_zero t A).symm)⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro U V h
    apply Subtype.ext
    exact pad_inj t (Or.inl rfl) ha (Finset.mem_powerset.mp U.property)
      (Finset.mem_powerset.mp V.property) (congrArg (fun X => X.val.val) h)
  · intro X
    have hx : (X.val * pair t).val = span t 0 A.val := by rw [X.property, span_zero]
    obtain ⟨U, hU, he⟩ := (pad_fiber t 0 (Or.inl rfl) A.val ha X.val).mp hx
    exact ⟨⟨U, Finset.mem_powerset.mpr hU⟩, Subtype.ext (Subtype.ext he.symm)⟩

/-- The fiber over four consecutive translates is in bijection with the powerset of A. -/
private lemma pull_card (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (a : G) (ha : orderOf a = 0) (A : reducedPowerMonoid G) :
    (f A).val.card = A.val.card := by
  let b := pullback f a
  obtain ⟨M, hM⟩ := eventually_separate a ha A.val
  obtain ⟨N, hN⟩ := eventually_separate b (by simpa only [b, pull_order] using ha) (f A).val
  let n := max M N
  have h1 := padEquiv (a ^ n) A (hM n (le_max_left ..))
  have h2 := padEquiv (b ^ n) (f A) (hN n (le_max_right ..))
  have hm := equationEquiv f (pair (a ^ n)) (A * pair (a ^ n) ^ 3)
  rw [map_mul, map_pow, pullback_spec, pull_pow] at hm
  have hc := Fintype.card_congr ((h1.trans hm).trans h2.symm)
  simp only [Fintype.card_coe, Finset.card_powerset] at hc
  exact (Nat.pow_right_injective (by decide : 1 < 2) hc).symm

private lemma pad_card (t : G) {k : ℤ} (hk : k = 0 ∨ k = -1) {A U : Finset G}
    (ha : Separate t A) (hu : U ⊆ A) :
    (pad t k A U).card = 2 * A.card + U.card := by
  have hh (i j : ℤ) (hi : k ≤ i ∧ i ≤ k + 2) (hj : k ≤ j ∧ j ≤ k + 2) (hne : i ≠ j) :
      Disjoint (shift t i A) (shift t j A) :=
    ha i j (by omega) (by omega) (by omega) (by omega) hne
  have h01 := (hh k (k + 1) (by omega) (by omega) (by omega)).mono_right (shift_sub _ _ _ _ hu)
  have h12 := (hh (k + 1) (k + 2) (by omega) (by omega) (by omega)).mono_left (shift_sub _ _ _ _ hu)
  have h02 := hh k (k + 2) (by omega) (by omega) (by omega)
  rw [pad, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
    Finset.card_union_of_disjoint h01]
  simp only [shift, Finset.card_map]
  omega

private lemma pad_middle_one (t : G) {A U : Finset G} (hA : 1 ∈ A) (ha : Separate t A) :
    1 ∈ pad t (-1) A U ↔ 1 ∈ U := by
  have hh : 1 ∈ shift t 0 A := by simpa [shift_zero] using hA
  have h0 : (1 : G) ∉ shift t (-1) A :=
    Finset.disjoint_left.mp (ha 0 (-1) (by decide) (by decide) (by decide) (by decide) (by decide)) hh
  have h2 : (1 : G) ∉ shift t 1 A :=
    Finset.disjoint_left.mp (ha 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)) hh
  simp [pad, show (-1 : ℤ) + 1 = 0 by decide, show (-1 : ℤ) + 2 = 1 by decide, shift_zero, h0, h2]

private lemma pad_mul_left (t z : G) (k : ℤ) (A U X : reducedPowerMonoid G)
    (hX : X.val = pad t k A.val U.val) :
    (pair z * X).val = pad t k (pair z * A).val (pair z * U).val := by
  ext w
  simp only [mem_pair_mul, hX, pad, Finset.mem_union, mem_shift, mul_assoc]
  tauto

private lemma card_pair_mul_iff (z r : G) (hz : z ≠ 1) (hr : r ≠ 1) :
    (pair z * pair r).val.card < 4 ↔ r = z ∨ r = z⁻¹ := by
  have hval : (pair z * pair r).val = {1, z, r, z * r} := by
    ext u
    simp only [mem_pair_pair, Finset.mem_insert, Finset.mem_singleton]
  rw [hval]
  by_cases h : r = z
  · simp only [h, Finset.insert_idem, true_or, iff_true]
    exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by
      have := Finset.card_insert_le z ({z * z} : Finset G)
      simp only [Finset.card_singleton] at this
      omega)
  by_cases hh : r = z⁻¹
  · simp only [hh, mul_inv_cancel, or_true, iff_true]
    rw [show ({1, z, z⁻¹, 1} : Finset G) = {z, z⁻¹, 1} by
      ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
    have h' := Finset.card_insert_le z ({z⁻¹, 1} : Finset G)
    have h'' := Finset.card_insert_le z⁻¹ ({1} : Finset G)
    simp only [Finset.card_singleton] at h''
    omega
  have hzr : z * r ≠ 1 := fun he => hh (eq_inv_of_mul_eq_one_right he)
  have hzne : z ≠ z * r := by simpa using hr
  have hrne : r ≠ z * r := by simpa using hz
  have h1 : (1 : G) ∉ ({z, r, z * r} : Finset G) := by
    simp [Ne.symm hz, Ne.symm hr, Ne.symm hzr]
  have h2 : z ∉ ({r, z * r} : Finset G) := by simp [Ne.symm h, hzne]
  have h3 : r ∉ ({z * r} : Finset G) := by simp [hrne]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]
  simp [h, hh]

private lemma pair_of_card_two (A : reducedPowerMonoid G) (hA : A.val.card = 2) :
    ∃ r : G, r ≠ 1 ∧ A = pair r := by
  obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp hA
  have h := one_mem A
  rw [he] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · exact ⟨y, hxy.symm, Subtype.ext he⟩
  · exact ⟨x, hxy, Subtype.ext (he.trans (Finset.pair_comm ..))⟩

omit [DecidableEq G] in
private lemma separate_mono (t : G) {B C : Finset G}
    (h : B ⊆ C) (sep : Separate t C) : Separate t B :=
  fun i j hi hi' hj hj' hn => (sep i j hi hi' hj hj' hn).mono
    (shift_sub _ _ _ _ h) (shift_sub _ _ _ _ h)

/-- A two-element middle slice has a collision under left multiplication by {1, z}
exactly when its other element is z or its inverse. -/
private lemma pull_incidence (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (a : G) (ha : orderOf a = 0) (A : reducedPowerMonoid G) (z : G)
    (hz : z ∈ A.val ∨ z⁻¹ ∈ A.val) :
    pullback f z ∈ (f A).val ∨ (pullback f z)⁻¹ ∈ (f A).val := by
  by_cases hz1 : z = 1
  · exact Or.inl (by simpa [hz1, pull_one] using one_mem (f A))
  let b := pullback f a
  let w := pullback f z
  have hw1 : w ≠ 1 := fun h => hz1 (pull_inj f (h.trans (pull_one f).symm))
  obtain ⟨M, hM⟩ := eventually_separate a ha (pair z * A).val
  obtain ⟨N, hN⟩ := eventually_separate b (by simpa only [b, pull_order] using ha) (pair w * f A).val
  let n := max M N
  let t := a ^ n
  let s := b ^ n
  have sepG := hM n (le_max_left ..)
  have sepH := hN n (le_max_right ..)
  have sepA := separate_mono t (fun _ => mem_mul_r (pair z) A) sepG
  have sepB := separate_mono s (fun _ => mem_mul_r (pair w) (f A)) sepH
  obtain ⟨r, hr, hr1, hr'⟩ : ∃ r ∈ A.val, r ≠ 1 ∧ (r = z ∨ r = z⁻¹) := by
    rcases hz with h | h
    · exact ⟨z, h, hz1, Or.inl rfl⟩
    · exact ⟨z⁻¹, h, by simpa using hz1, Or.inr rfl⟩
  let U := pair r
  have hU : U.val ⊆ A.val := by
    intro x hx
    rcases (pair_mem _ _).mp hx with rfl | rfl
    · exact one_mem A
    · exact hr
  let X : reducedPowerMonoid G := ⟨pad t (-1) A.val U.val,
    (pad_middle_one t (one_mem A) sepA).mpr (one_mem U)⟩
  have hX : X * pair t = A * pair t⁻¹ * pair t ^ 2 :=
    Subtype.ext (((pad_fiber t (-1) (Or.inr rfl) A.val sepA X).mpr ⟨U.val, hU, rfl⟩).trans
      (span_center t A).symm)
  have hY : f X * pair s = f A * pair s⁻¹ * pair s ^ 2 := by
    simpa only [map_mul, map_pow, pullback_spec, pull_inv, t, s, b, pull_pow] using congrArg f hX
  have hY' : (f X * pair s).val = span s (-1) (f A).val := by
    rw [hY, span_center]
  obtain ⟨V, hV, hV'⟩ := (pad_fiber s (-1) (Or.inr rfl) (f A).val sepB (f X)).mp hY'
  let W : reducedPowerMonoid H := ⟨V, (pad_middle_one s (one_mem (f A)) sepB).mp
    (hV' ▸ one_mem (f X))⟩
  have cA := pull_card f a ha A
  have cX := pull_card f a ha X
  have cU : U.val.card = 2 := Finset.card_pair hr1.symm
  have cY : V.card = 2 := by
    rw [hV', pad_card s (Or.inr rfl) sepB hV] at cX
    change _ = (pad t (-1) A.val U.val).card at cX
    rw [pad_card t (Or.inr rfl) sepA hU] at cX
    omega
  have cPA : (pair w * f A).val.card = (pair z * A).val.card := by
    simpa only [map_mul, pullback_spec] using pull_card f a ha (pair z * A)
  have cPX : (pair w * f X).val.card = (pair z * X).val.card := by
    simpa only [map_mul, pullback_spec] using pull_card f a ha (pair z * X)
  have hmU : (pair z * U).val ⊆ (pair z * A).val := by
    intro u hu
    simp only [mem_pair_mul] at *
    exact hu.imp (fun h => hU h) (fun h => hU h)
  have hmV : (pair w * W).val ⊆ (pair w * f A).val := by
    intro u hu
    simp only [mem_pair_mul] at *
    exact hu.imp (fun h => hV h) (fun h => hV h)
  rw [pad_mul_left t z (-1) A U X rfl, pad_card t (Or.inr rfl) sepG hmU,
    pad_mul_left s w (-1) (f A) W (f X) hV', pad_card s (Or.inr rfl) sepH hmV] at cPX
  have he : (pair w * W).val.card < 4 := by
    have hc := (card_pair_mul_iff z r hz1 hr1).mpr hr'
    change (pair z * U).val.card < 4 at hc
    omega
  obtain ⟨q, hq1, hq⟩ := pair_of_card_two W cY
  rw [hq, card_pair_mul_iff w q hw1 hq1] at he
  have hqV : q ∈ V := by
    change q ∈ W.val
    rw [hq, pair_mem]
    exact Or.inr rfl
  rcases he with rfl | rfl
  · exact Or.inl (hV hqV)
  · exact Or.inr (hV hqV)

private lemma pull_cyclic_left (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (x : G) (n : ℤ) : pullback f (x ^ n * x) = pullback f (x ^ n) * pullback f x := by
  rw [← zpow_add_one, pull_zpow, pull_zpow, zpow_add_one]

private lemma pull_cyclic_right (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (x : G) (n : ℤ) : pullback f (x * x ^ n) = pullback f x * pullback f (x ^ n) := by
  rw [← zpow_one_add, pull_zpow, pull_zpow, zpow_one_add]

private lemma force_product_of_pair (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (x y : G) (hm : pullback f (x * y) ∈ (pair (pullback f x) * pair (pullback f y)).val) :
    pullback f (x * y) = pullback f x * pullback f y := by
  rcases (mem_pair_pair ..).mp hm with h | h | h | h
  · have he : x * y = 1 := pull_inj f (h.trans (pull_one f).symm)
    have hy : y = x⁻¹ := eq_inv_of_mul_eq_one_right he
    simp [hy, pull_inv, pull_one]
  · have he : x * y = x := pull_inj f h
    have hy : y = 1 := by simpa using he
    simp [hy, pull_one]
  · have he : x * y = y := pull_inj f h
    have hx : x = 1 := by simpa using he
    simp [hx, pull_one]
  · exact h

private lemma pull_weak_mul (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (u : G) (hu : orderOf u = 0) (x y : G) :
    pullback f (x * y) = pullback f x * pullback f y ∨
      pullback f (x * y) = (pullback f x * pullback f y)⁻¹ := by
  have bad (hn : (x * y)⁻¹ = 1 ∨ (x * y)⁻¹ = x ∨ (x * y)⁻¹ = y) :
      pullback f (x * y) = pullback f x * pullback f y := by
    rcases hn with h | h | h
    · have hh : x * y = 1 := by simpa only [inv_eq_one] using h
      have hh' := eq_inv_of_mul_eq_one_right hh
      simp [hh',pull_inv, pull_one]
    · have hh : y = x ^ (-2 : ℤ) := calc
        y = x⁻¹ * (x * y) := by simp
        _ = x⁻¹ * x⁻¹ := congrArg (fun q => x⁻¹ * q) (by simpa only [inv_inv] using congrArg Inv.inv h)
        _ = _ := by group
      rw [hh, pull_cyclic_right]
    · have hh : x = y ^ (-2 : ℤ) := calc
        x = (x * y) * y⁻¹ := by simp
        _ = y⁻¹ * y⁻¹ := congrArg (fun q => q * y⁻¹) (by simpa only [inv_inv] using congrArg Inv.inv h)
        _ = _ := by group
      rw [hh, pull_cyclic_left]
  have hm := pull_incidence f u hu (pair x * pair y) (x * y)
    (Or.inl ((mem_pair_pair ..).mpr (Or.inr (Or.inr (Or.inr rfl)))))
  rw [map_mul, pullback_spec, pullback_spec] at hm
  rcases hm with hm | hm
  · exact Or.inl (force_product_of_pair f x y hm)
  · simp only [mem_pair_pair, ← pull_inv, ← pull_one f, (pull_inj f).eq_iff] at hm
    rcases hm with h | h | h | h
    · exact Or.inl (bad (Or.inl h))
    · exact Or.inl (bad (Or.inr (Or.inl h)))
    · exact Or.inl (bad (Or.inr (Or.inr h)))
    · exact Or.inr (by rw [← h, pull_inv, inv_inv])

private lemma pull_mul_infinite (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (u : G) (hu : orderOf u = 0) (x y : G) :
    pullback f (x * y) = pullback f x * pullback f y := by
  let a := pullback f x
  let b := pullback f y
  let c := pullback f (x * y)
  change c = a * b
  by_contra h
  have hc : c = (a * b)⁻¹ := (pull_weak_mul f u hu x y).resolve_left h
  have hca : c * a = b⁻¹ := by rw [hc]; group
  have hxyx : (x * y) * x = y ∨ (x * y) * x = y⁻¹ := by
    have hh := pull_weak_mul f u hu (x * y) x
    change pullback f ((x * y) * x) = c * a ∨ pullback f ((x * y) * x) = (c * a)⁻¹ at hh
    rw [hca, inv_inv, ← pull_inv f y] at hh
    exact hh.elim (fun e => Or.inr (pull_inj f e)) (fun e => Or.inl (pull_inj f e))
  have hxyx' : (x * y) * x = y := hxyx.resolve_right (fun hh => by
    have he : (x * y) ^ 2 = 1 := by rw [pow_two, ← mul_assoc, hh]; simp
    have hcc : c ^ 2 = 1 := by change (pullback f (x * y)) ^ 2 = 1; rw [← pull_pow, he, pull_one]
    exact h (by rw [← inv_inv (a * b), ← hc]; exact eq_inv_of_mul_eq_one_left (by simpa only [pow_two] using hcc)))
  have hf : pair (x * y) * pair x = pair x * pair y := by
    apply Subtype.ext
    ext z
    simp only [mem_pair_pair, hxyx']
    tauto
  have he : pair c * pair a = pair a * pair b := by
    simpa only [map_mul, pullback_spec, a, b, c] using congrArg f hf
  have hm : c ∈ (pair a * pair b).val := by
    rw [← he]
    exact (mem_pair_pair ..).mpr (Or.inr (Or.inl rfl))
  exact h (force_product_of_pair f x y hm)

/-- The equal powers identify the two boundary points missing from the two shifted grids. -/
private lemma grid_identity (x y : G) (r s : ℕ) (hr : 0 < r)
    (hrs : x ^ r = y ^ s) :
    (pair x) ^ (r - 1) * pair (x * y) * (pair y) ^ s = (pair x) ^ r * (pair y) ^ (s + 1) := by
  have hindex (i j : ℕ) :
      x ^ i * (x * y) * y ^ j = x ^ (i + 1) * y ^ (j + 1) := by simp only [pow_succ x, pow_succ' y, mul_assoc]
  apply Subtype.ext
  ext z
  simp only [mul_mem_iff, mem_pair_pow, pair_mem]
  constructor
  · rintro ⟨_, ⟨_, ⟨i, hi, rfl⟩, _, h, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    rcases h with rfl | rfl
    · exact ⟨_, ⟨i, by omega, rfl⟩, _, ⟨j, by omega, rfl⟩, by simp⟩
    · exact ⟨_, ⟨i + 1, by omega, rfl⟩, _, ⟨j + 1, by omega, rfl⟩, (hindex i j).symm⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    have aux (i j : ℕ) (hi : i ≤ r - 1) (hj : j ≤ s) :
        ∃ a, (∃ b, (∃ l ≤ r - 1, b = x ^ l) ∧ ∃ c, (c = 1 ∨ c = x * y) ∧ b * c=a) ∧
          ∃ b, (∃ l ≤ s, b = y ^ l) ∧ a * b=x ^ i * y ^ j :=
      ⟨_, ⟨x ^ i, ⟨i, hi, rfl⟩, 1, Or.inl rfl, rfl⟩, _, ⟨j, hj, rfl⟩, by simp⟩
    by_cases h : i < r ∧ j ≤ s
    · exact aux i j (by omega) h.2
    by_cases h' : 0 < i ∧ 0 < j
    · refine ⟨_, ⟨x ^ (i - 1), ⟨i - 1, by omega, rfl⟩, x * y, Or.inr rfl, rfl⟩, _, ⟨j - 1, by omega, rfl⟩,?_⟩
      rw [hindex, Nat.sub_add_cancel (by omega : 1 ≤ i), Nat.sub_add_cancel (by omega : 1 ≤ j)]
    by_cases hj0 : j = 0
    · have hir : i = r := by omega
      simpa [hir, hj0, hrs] using aux 0 s (by omega) le_rfl
    · have hi0 : i = 0 := by omega
      have hjs : j = s + 1 := by omega
      refine ⟨_, ⟨x ^ (r - 1), ⟨r - 1, le_rfl, rfl⟩, x * y, Or.inr rfl, rfl⟩, _, ⟨0, by omega, rfl⟩,?_⟩
      rw [hindex, Nat.sub_add_cancel (by omega : 1 ≤ r), zero_add, hi0, hjs, hrs]
      simp [pow_succ]

private lemma mem_cycle (y z : G) (hn : 0 < orderOf y) :
    z ∈ ((pair y) ^ (orderOf y)).val ↔ z ∈ Subgroup.zpowers y := by
  rw [mem_pair_pow, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simp⟩
  · rintro ⟨i, rfl⟩
    have hmod : 0 ≤ i % (orderOf y : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast (Nat.ne_of_gt hn))
    have hlt : i % (orderOf y : ℤ) < orderOf y :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hn)
    refine ⟨(i % (orderOf y : ℤ)).toNat, by omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg hmod]
    apply zpow_eq_zpow_iff_modEq.mpr
    show i % _ = (i % _) % _
    simp

private lemma pair_cycle_eq (y : G) (hn : 0 < orderOf y) (u v : G)
    (h : u⁻¹ * v ∈ Subgroup.zpowers y) :
    pair u * (pair y) ^ (orderOf y) = pair v * (pair y) ^ (orderOf y) := by
  apply Subtype.ext
  ext z
  simp only [mem_pair_mul, mem_cycle _ _ hn]
  have hh : u⁻¹ * z ∈ Subgroup.zpowers y ↔ v⁻¹ * z ∈ Subgroup.zpowers y := by
    constructor
    · intro h'
      have hm := (Subgroup.zpowers y).mul_mem ((Subgroup.zpowers y).inv_mem h) h'
      simpa [mul_assoc] using hm
    · intro h'
      have hm := (Subgroup.zpowers y).mul_mem h h'
      simpa [mul_assoc] using hm
  rw [hh]

private lemma pull_cyclic_mem (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x y : G) :
    pullback f x ∈ Subgroup.zpowers (pullback f y) ↔ x ∈ Subgroup.zpowers y := by
  simp only [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨n, h⟩
    exact ⟨n, pull_inj f (by rw [pull_zpow]; exact h)⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, (pull_zpow f y n).symm⟩

private lemma failure_nocyclic (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x y : G)
    (h : pullback f (x * y) ≠ pullback f x * pullback f y) :
    x ∉ Subgroup.zpowers y ∧ y ∉ Subgroup.zpowers x := by
  constructor
  · rintro ⟨n, hn⟩
    exact h (by rw [← hn, pull_cyclic_left])
  · rintro ⟨n, hn⟩
    exact h (by rw [← hn, pull_cyclic_right])

omit [DecidableEq G] in
private lemma mem_power_subgroup (x : G) (n : ℕ) : x ^ n ∈ Subgroup.zpowers x :=
  (Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers x) n

/-- Saturating on the right by the finite cyclic subgroup of y fixes the first exponent. -/
private lemma torsion_column (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x y : G)
    (hy : 0 < orderOf y) (r s : ℕ) (hr : 0 < r) (hrs : x ^ r = y ^ s)
    (hmin : ∀ i : ℕ, 0 < i → x ^ i ∈ Subgroup.zpowers y → r ≤ i)
    (hne : pullback f (x * y) ≠ pullback f x * pullback f y) :
    ∃ j : ℕ, 2 ≤ j ∧ j < orderOf y ∧ pullback f (x * y) = pullback f x * (pullback f y) ^ j := by
  let a := pullback f x
  let b := pullback f y
  let c := pullback f (x * y)
  have hb : 0 < orderOf b := by rwa [show orderOf b = orderOf y from pull_order f y]
  have nc := failure_nocyclic f x y hne
  have hra : 2 ≤ r := by
    by_contra! h
    have : r = 1 := by omega
    rw [this, pow_one] at hrs
    exact nc.1 (hrs ▸ mem_power_subgroup y s)
  have he : (pair a) ^ (r - 1) * pair c * (pair b) ^ s = (pair a) ^ r * (pair b) ^ (s + 1) := by
    simpa only [map_mul, map_pow, pullback_spec, a, b, c] using congrArg f (grid_identity x y r s hr hrs)
  have hm : c ∈ ((pair a) ^ r * (pair b) ^ (s + 1)).val := by
    rw [← he]
    exact mem_mul_l _ _ (mem_mul_r _ _ ((pair_mem _ _).mpr (Or.inr rfl)))
  obtain ⟨i, hi, j, hj, hc⟩ := (mem_grid a b c r (s + 1)).mp hm
  have hcyc : c ∉ Subgroup.zpowers b := by
    intro hh
    have hh' := (pull_cyclic_mem f (x * y) y).mp hh
    apply nc.1
    have := (Subgroup.zpowers y).mul_mem hh' ((Subgroup.zpowers y).inv_mem (Subgroup.mem_zpowers y))
    simpa [mul_assoc] using this
  have hip : 0 < i := by
    by_contra! h
    have : i = 0 := by omega
    apply hcyc
    rw [hc, this, pow_zero, one_mul]
    exact mem_power_subgroup b j
  have hsat : pair (a ^ i) * (pair b) ^ (orderOf b) = pair c * (pair b) ^ (orderOf b) :=
    pair_cycle_eq b hb (a ^ i) c (by simp only [hc, inv_mul_cancel_left]; exact mem_power_subgroup b j)
  have hsat' : pair (x ^ i) * (pair y) ^ (orderOf y) = pair (x * y) * (pair y) ^ (orderOf y) := by
    apply f.injective
    simpa only [map_mul, map_pow, pullback_spec, pull_pow, pull_order, a, b, c] using hsat
  have hxi : x ^ i ∈ (pair (x * y) * (pair y) ^ (orderOf y)).val := by
    rw [← hsat']
    exact mem_mul_l _ _ ((pair_mem _ _).mpr (Or.inr rfl))
  rw [mem_pair_mul, mem_cycle _ _ hy, mem_cycle _ _ hy] at hxi
  have hi' : i = 1 := by
    rcases hxi with h | h
    · have hai := (pull_cyclic_mem f (x ^ i) y).mpr h
      rw [pull_pow] at hai
      exact False.elim (hcyc (hc ▸ (Subgroup.zpowers b).mul_mem hai (mem_power_subgroup b j)))
    · have h' := (Subgroup.zpowers y).mul_mem (Subgroup.mem_zpowers y) h
      have heq : y * ((x * y)⁻¹ * x ^ i) = x ^ (i - 1) := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_pos hip, Nat.succ_eq_add_one, pow_succ']
        group
        rfl
      rw [heq] at h'
      by_contra hn
      have := hmin (i - 1) (by omega) h'
      omega
  let k := j % orderOf b
  have hk : k < orderOf b := Nat.mod_lt _ hb
  have hck : c = a * b ^ k := by rw [hc, hi', pow_one, pow_mod_orderOf]
  have hk0 : k ≠ 0 := fun h => by
    have hc' : c = a := by simp [hck, h]
    have hh := pull_inj f hc'
    have hy1 : y = 1 := by simpa using hh
    exact nc.2 (hy1 ▸ (Subgroup.zpowers x).one_mem)
  have hk1 : k ≠ 1 := fun h => hne (by simpa only [h, pow_one] using hck)
  exact ⟨k, by omega, by simpa only [b, pull_order] using hk, hck⟩

omit [DecidableEq G] in
private lemma min_power (x y : G) (hx : 0 < orderOf x) :
    ∃ r : ℕ, 0 < r ∧ x ^ r ∈ Subgroup.zpowers y ∧
      ∀ i : ℕ, 0 < i → x ^ i ∈ Subgroup.zpowers y → r ≤ i := by
  classical
  have he : ∃ r : ℕ, 0 < r ∧ x ^ r ∈ Subgroup.zpowers y :=
    ⟨orderOf x, hx, by rw [pow_orderOf_eq_one]; exact (Subgroup.zpowers y).one_mem⟩
  exact ⟨Nat.find he, (Nat.find_spec he).1, (Nat.find_spec he).2,
    fun i hi hm => Nat.find_min' he ⟨hi, hm⟩⟩

private lemma cycle_positive (y : G) (hy : 0 < orderOf y) {z : G}
    (hz : z ∈ Subgroup.zpowers y) :
    ∃ s : ℕ, 0 < s ∧ s ≤ orderOf y ∧ z = y ^ s := by
  obtain ⟨s, hs, he⟩ := (mem_pair_pow y z _).mp ((mem_cycle y z hy).mpr hz)
  by_cases h : s = 0
  · exact ⟨orderOf y, hy, le_rfl, by simp [he, h]⟩
  · exact ⟨s, by omega, hs, he⟩

private lemma torsion_bad_col (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x y : G)
    (hx : 0 < orderOf x) (hy : 0 < orderOf y)
    (hne : pullback f (x * y) ≠ pullback f x * pullback f y) :
    ∃ j : ℕ, 2 ≤ j ∧ j < orderOf y ∧ pullback f (x * y) = pullback f x * (pullback f y) ^ j := by
  obtain ⟨r, hr, hm, hmin⟩ := min_power x y hx
  obtain ⟨s, hs₀, hs, he⟩ := cycle_positive y hy hm
  exact torsion_column f x y hy r s hr he hmin hne

private lemma torsion_bad_square_one_side
    (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) (x y : G)
    (hx : 0 < orderOf x) (hy : 0 < orderOf y)
    (hne : pullback f (x * y) ≠ pullback f x * pullback f y) :
    ∃ r : ℕ, 2 ≤ r ∧ x ^ r = (y ^ 2)⁻¹ ∧
      ∀ i : ℕ, 0 < i → x ^ i ∈ Subgroup.zpowers y → r ≤ i := by
  let a := pullback f x
  let b := pullback f y
  let c := pullback f (x * y)
  have hb : orderOf b = orderOf y := pull_order f y
  have nc := failure_nocyclic f x y hne
  have hnei : pullback f (y⁻¹ * x⁻¹) ≠ pullback f y⁻¹ * pullback f x⁻¹ := by
    rw [← mul_inv_rev, pull_inv, pull_inv, pull_inv, ← mul_inv_rev]
    exact fun hh => hne (inv_injective hh)
  obtain ⟨l, hl, hl',he⟩ := torsion_bad_col f y⁻¹ x⁻¹
    (by simpa only [orderOf_inv]) (by simpa only [orderOf_inv]) hnei
  have hcab : c = a ^ l * b := by
    have hh : c⁻¹ = (a ^ l * b)⁻¹ := by
      simpa only [← mul_inv_rev, pull_inv, inv_pow, a, b, c] using he
    exact inv_injective hh
  have hlx : l < orderOf x := by simpa only [orderOf_inv] using hl'
  obtain ⟨r, hr, hm, hmin⟩ := min_power x y hx
  obtain ⟨s, hs₀, hs, hrs⟩ := cycle_positive y hy hm
  obtain ⟨j, hj, hj',hc⟩ := torsion_column f x y hy r s hr hrs hmin hne
  have hx_y : x ^ (l - 1) = y ^ (j - 1) := by
    apply pull_inj f
    simp only [pull_pow]
    have heq : a * b ^ j = a ^ l * b := hc.symm.trans hcab
    change a ^ (l - 1) = b ^ (j - 1)
    have hl1 : a ^ l = a * a ^ (l - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ l)]
    have hj1 : b ^ j = b ^ (j - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]
    have hh := congrArg (fun w => (a⁻¹ * w) * b⁻¹) heq.symm
    simpa [hl1, hj1,← mul_assoc, inv_mul_cancel_left] using hh
  have hrl : r ≤ l - 1 := hmin _ (by omega) (hx_y ▸ mem_power_subgroup y _)
  have hsn : s ≤ orderOf y - 2 := by
    by_contra! hh
    have hcases : s = orderOf y ∨ s + 1 = orderOf y := by omega
    rcases hcases with h | h
    · have hf : x ^ r = 1 := by rw [hrs, h, pow_orderOf_eq_one]
      have := Nat.le_of_dvd hr (orderOf_dvd_of_pow_eq_one hf)
      omega
    · have hyi : y ^ s = y⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ, h, pow_orderOf_eq_one]
      apply nc.2
      rw [hyi] at hrs
      simpa using (Subgroup.zpowers x).inv_mem (hrs ▸ mem_power_subgroup x r :
        y⁻¹ ∈ Subgroup.zpowers x)
  have hr2 : 2 ≤ r := by
    by_contra! h
    have : r = 1 := by omega
    rw [this, pow_one] at hrs
    exact nc.1 (hrs ▸ mem_power_subgroup y s)
  have grid : (pair a) ^ (r - 1) * pair c * (pair b) ^ s = (pair a) ^ r * (pair b) ^ (s + 1) := by
    simpa only [map_mul, map_pow, pullback_spec, a, b, c] using congrArg f (grid_identity x y r s hr hrs)
  have constrain (k : ℕ) (hk : k ≤ s) : ∃ q ≤ s + 1, b ^ (j + k) = b ^ q := by
    have hp : a * b ^ (j + k) ∈ ((pair a) ^ r * (pair b) ^ (s + 1)).val := by
      rw [← grid, pow_add, ← mul_assoc, ← hc]
      exact (mul_mem_iff _ _ _).mpr
        ⟨c, mem_mul_r _ _ ((pair_mem _ _).mpr (Or.inr rfl)), b ^ k,
          (mem_pair_pow _ _ _).mpr ⟨k, hk, rfl⟩, rfl⟩
    obtain ⟨i, hi, q, hq, heq⟩ := (mem_grid a b _ r (s + 1)).mp hp
    have hi1 : i = 1 := by
      have hmem : a⁻¹ * a ^ i ∈ Subgroup.zpowers b := by
        have h' : a⁻¹ * a ^ i = b ^ (j + k) * (b ^ q)⁻¹ := by
          have hh := congrArg (fun w => (a⁻¹ * w) * (b ^ q)⁻¹) heq.symm
          simpa [← mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right] using hh
        rw [h']
        exact (Subgroup.zpowers b).mul_mem (mem_power_subgroup b _)
          ((Subgroup.zpowers b).inv_mem (mem_power_subgroup b _))
      by_cases h0 : i = 0
      · rw [h0, pow_zero, mul_one] at hmem
        exact False.elim (nc.1 ((pull_cyclic_mem f x y).mp (by
          simpa using (Subgroup.zpowers b).inv_mem hmem)))
      · have hp' : a⁻¹ * a ^ i = a ^ (i - 1) := by
          conv_lhs => rw [← Nat.succ_pred_eq_of_pos (by omega : 0 < i), Nat.succ_eq_add_one, pow_succ']
          simp
        rw [hp'] at hmem
        have hp'' : x ^ (i - 1) ∈ Subgroup.zpowers y :=
          (pull_cyclic_mem f (x ^ (i - 1)) y).mp (by simpa only [pull_pow] using hmem)
        by_contra hh
        have := hmin (i - 1) (by omega) hp''
        omega
    exact ⟨q, hq, mul_left_cancel (by simpa only [hi1, pow_one] using heq)⟩
  have hjwrap : orderOf y ≤ j + s := by
    by_contra! hh
    obtain ⟨q, hq, hqq⟩ := constrain s le_rfl
    have := pow_idx_inj b (by omega : orderOf b = 0 ∨ j + s < orderOf b)
      (by omega : orderOf b = 0 ∨ q < orderOf b) hqq
    omega
  obtain ⟨q, hq, hqq⟩ := constrain (orderOf y - 1 - j) (by omega)
  have heq : j + (orderOf y - 1 - j) = orderOf y - 1 := by omega
  rw [heq] at hqq
  have := pow_idx_inj b (by omega : orderOf b = 0 ∨ orderOf y - 1 < orderOf b)
    (by omega : orderOf b = 0 ∨ q < orderOf b) hqq
  have hs' : s + 2 = orderOf y := by omega
  have hy1 : y ^ s * y ^ 2 = 1 := by rw [← pow_add, hs',pow_orderOf_eq_one]
  exact ⟨r, hr2, hrs.trans (eq_inv_of_mul_eq_one_left hy1), hmin⟩

private lemma torsion_bad_square (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (x y : G) (hx : 0 < orderOf x) (hy : 0 < orderOf y)
    (hne : pullback f (x * y) ≠ pullback f x * pullback f y) :
    x ^ 2 * y ^ 2 = 1 := by
  obtain ⟨r, hr, he, hmin⟩ := torsion_bad_square_one_side f x y hx hy hne
  have hnei : pullback f (y⁻¹ * x⁻¹) ≠ pullback f y⁻¹ * pullback f x⁻¹ := by
    rw [← mul_inv_rev, pull_inv, pull_inv, pull_inv, ← mul_inv_rev]
    exact fun hh => hne (inv_injective hh)
  obtain ⟨s, hs, he',_⟩ := torsion_bad_square_one_side f y⁻¹ x⁻¹
    (by simpa only [orderOf_inv]) (by simpa only [orderOf_inv]) hnei
  have hm : x ^ 2 ∈ Subgroup.zpowers y := by
    have h : x ^ 2 = (y ^ s)⁻¹ := by simpa only [inv_pow, inv_inv] using he'.symm
    rw [h]
    exact (Subgroup.zpowers y).inv_mem (mem_power_subgroup y s)
  have hr' := hmin 2 (by decide) hm
  have heq : r = 2 := by omega
  rw [heq] at he
  rw [he, inv_mul_cancel]

private lemma pull_mul_torsion (f : reducedPowerMonoid G ≃* reducedPowerMonoid H)
    (ht : ∀ z : G, 0 < orderOf z) (x y : G) :
    pullback f (x * y) = pullback f x * pullback f y := by
  by_contra hne
  have hs := torsion_bad_square f x y (ht x) (ht y) hne
  by_cases h2 : x ^ 2 = 1
  · have hy2 : y ^ 2 = 1 := by simpa [h2] using hs
    have he : pair x * pair (x * y) * pair y = pair x * pair y := by
      apply Subtype.ext
      ext z
      have h₁ : x * (x * y) = y := by rw [← mul_assoc, ← pow_two, h2, one_mul]
      have h₂ : (x * y) * y = x := by rw [mul_assoc, ← pow_two, hy2, mul_one]
      rw [mem_mul_pair, mem_pair_pair, mem_pair_pair, mem_pair_pair]
      have hyy : y * y = 1 := by simpa only [pow_two] using hy2
      simp only [mul_inv_eq_iff_eq_mul, one_mul, h₁, h₂, hyy]
      tauto
    have he' : pair (pullback f x) * pair (pullback f (x * y)) * pair (pullback f y) =
        pair (pullback f x) * pair (pullback f y) := by
      simpa only [map_mul, pullback_spec] using congrArg f he
    exact hne (force_product_of_pair f x y (by
      rw [← he']
      exact mem_mul_l _ _ (mem_mul_r _ _ ((pair_mem _ _).mpr (Or.inr rfl)))))
  have h4 : x ^ 2 * y = x * (x * y) := by rw [pow_two, mul_assoc]
  have h5 : pullback f (x ^ 2 * y) = pullback f (x ^ 2) * pullback f y := by
    by_contra h
    have hh := torsion_bad_square f (x ^ 2) y (ht _) (ht _) h
    rw [pow_two (x ^ 2), mul_assoc, hs, mul_one] at hh
    exact h2 hh
  have h6 : pullback f (x * (x * y)) ≠ pullback f x * pullback f (x * y) := by
    rw [← h4, h5, pull_pow, pow_two, mul_assoc]
    exact fun h => hne (mul_left_cancel h.symm)
  have h7 := torsion_bad_square f x (x * y) (ht _) (ht _) h6
  have h8 : (x * y) * x = y := by
    have h' : (x ^ 2 * x) * ((y * x) * y) = x ^ 2 * y ^ 2 := by
      rw [hs, ← h7]
      simp [pow_two, mul_assoc]
    have h'' : x * ((y * x) * y) = y ^ 2 := mul_left_cancel (a := x ^ 2) (by simpa only [mul_assoc] using h')
    apply mul_right_cancel (b := y)
    simpa [pow_two, mul_assoc] using h''
  have he : pair (x * y) * pair x = pair x * pair y := by
    apply Subtype.ext
    ext z
    simp only [mem_pair_pair, h8]
    tauto
  have he' : pair (pullback f (x * y)) * pair (pullback f x) =
      pair (pullback f x) * pair (pullback f y) := by
    simpa only [map_mul, pullback_spec] using congrArg f he
  exact hne (force_product_of_pair f x y (by
    rw [← he']
    exact mem_mul_l _ _ ((pair_mem _ _).mpr (Or.inr rfl))))

private noncomputable def recover (f : reducedPowerMonoid G ≃* reducedPowerMonoid H) : G ≃* H :=
  { pullEquiv f with
    map_mul' := fun x y => by
      change pullback f (x * y) = pullback f x * pullback f y
      by_cases h : ∃ u : G, orderOf u = 0
      · obtain ⟨u, hu⟩ := h
        exact pull_mul_infinite f u hu x y
      · exact pull_mul_torsion f (fun z => Nat.pos_of_ne_zero (fun hz => h ⟨z, hz⟩)) x y }

end Proof_S_arxiv_2601_19592

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_19592.main := by
  intro G _ _ H _ _
  constructor
  · rintro ⟨f⟩
    exact ⟨Proof_S_arxiv_2601_19592.recover f⟩
  · rintro ⟨f⟩
    exact ⟨Proof_S_arxiv_2601_19592.lift f⟩
