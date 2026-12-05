import OMAStatements.S_mo_459955
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_459955

/-- Signed crossing counts modulo four for pairs of original strand labels. -/
private abbrev Counts := ℕ → ℕ → ZMod 4

private def reindex : Equiv.Perm ℕ →* MulAut (Multiplicative Counts) where
  toFun p :=
    { toFun := fun f ↦ Multiplicative.ofAdd (fun a b ↦ f.toAdd (p⁻¹ a) (p⁻¹ b))
      invFun := fun f ↦ Multiplicative.ofAdd (fun a b ↦ f.toAdd (p a) (p b))
      left_inv := by intro f; change Multiplicative.ofAdd _ = f; funext a b; simp
      right_inv := by intro f; change Multiplicative.ofAdd _ = f; funext a b; simp
      map_mul' := by intros; rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

private abbrev CrossingData := SemidirectProduct (φ := reindex)

private def weight (x y : ℕ) : Counts :=
  fun a b ↦ if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then 1 else 0

private theorem weight_comm (x y : ℕ) : weight x y = weight y x := by
  funext a b
  simp only [weight, or_comm]

private theorem weight_reindex (p : Equiv.Perm ℕ) (x y a b : ℕ) :
    weight x y (p⁻¹ a) (p⁻¹ b) = weight (p x) (p y) a b := by
  simp only [weight, show ∀ c d, p⁻¹ c = d ↔ c = p d from
    fun c d ↦ p.symm_apply_eq]

private def crossingData (x y : ℕ) (d : ZMod 4) : CrossingData :=
  ⟨Multiplicative.ofAdd (fun a b ↦ d * weight x y a b), Equiv.swap x y⟩

private def generatorData {n : ℕ} (i : Crossing n) : CrossingData :=
  crossingData i.val (i.val + 1) 1

@[simp] private theorem crossingData_right (x y : ℕ) (d : ZMod 4) :
    (crossingData x y d).right = Equiv.swap x y := rfl

private def count (g : CrossingData) : Counts := g.left.toAdd

@[simp] private theorem count_one (a b : ℕ) : count 1 a b = 0 := rfl

@[simp] private theorem count_crossing (x y a b : ℕ) (d : ZMod 4) :
    count (crossingData x y d) a b = d * weight x y a b := rfl

@[simp] private theorem count_mul (g h : CrossingData) (a b : ℕ) :
    count (g * h) a b = count g a b + count h (g.right⁻¹ a) (g.right⁻¹ b) := rfl

private theorem data_ext {g h : CrossingData} (hc : ∀ a b, count g a b = count h a b)
    (hp : g.right = h.right) : g = h :=
  SemidirectProduct.ext (congrArg Multiplicative.ofAdd (funext fun a ↦ funext (hc a))) hp

private theorem crossingData_inv (x y : ℕ) (d : ZMod 4) :
    (crossingData x y d)⁻¹ = crossingData x y (-d) := by
  apply data_ext
  · intro a b
    change -(d * weight x y ((Equiv.swap x y) a) ((Equiv.swap x y) b)) = _
    rw [← Equiv.swap_inv x y, weight_reindex]
    simp [weight_comm]
  · simp

private theorem crossingData_distant (x y z t : ℕ)
    (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t) :
    crossingData x y 1 * crossingData z t 1 = crossingData z t 1 * crossingData x y 1 := by
  apply data_ext
  · intro a b
    simp only [count_mul, count_crossing, crossingData_right, weight_reindex, one_mul,
      Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm,
      Equiv.swap_apply_of_ne_of_ne hxt.symm hyt.symm,
      Equiv.swap_apply_of_ne_of_ne hxz hxt, Equiv.swap_apply_of_ne_of_ne hyz hyt, add_comm]
  · simp only [SemidirectProduct.mul_right, crossingData_right]
    conv_lhs => rw [Equiv.mul_swap_eq_swap_mul]
    rw [Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm,
      Equiv.swap_apply_of_ne_of_ne hxt.symm hyt.symm]

private theorem crossingData_adjacent (x y z : ℕ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    crossingData x y 1 * crossingData y z 1 * crossingData x y 1 =
      crossingData y z 1 * crossingData x y 1 * crossingData y z 1 := by
  apply data_ext
  · intro a b
    simp only [count_mul, count_crossing, SemidirectProduct.mul_right, crossingData_right,
      weight_reindex, Equiv.Perm.mul_apply, one_mul, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm,
      Equiv.swap_apply_of_ne_of_ne hxy hxz]
    abel
  · simp only [SemidirectProduct.mul_right, crossingData_right]
    rw [Equiv.swap_mul_swap_mul_swap hxy hxz]
    rw [Equiv.swap_comm x y, Equiv.swap_comm y z]
    rw [Equiv.swap_mul_swap_mul_swap hyz.symm hxz.symm, Equiv.swap_comm]

/-- Record the crossing counts and endpoint permutation of an Artin braid. -/
private def braidData (n : ℕ) : Braid n →* CrossingData :=
  PresentedGroup.toGroup (f := generatorData) (by
    intro r hr
    rcases hr with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one, generatorData]
      exact crossingData_distant _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one, generatorData]
      rw [← hij]
      exact crossingData_adjacent _ _ _ (by omega) (by omega) (by omega))

private def wordData {n : ℕ} (w : Word n) : CrossingData := wordValue generatorData w

private theorem braidValue_surjective (n : ℕ) : Function.Surjective (@braidValue n) := by
  intro b
  obtain ⟨⟨w⟩, rfl⟩ := PresentedGroup.mk_surjective (artinRelations n) b
  refine ⟨w, ?_⟩
  change wordValue _ w = PresentedGroup.mk _ (FreeGroup.mk w)
  induction w with
  | nil => exact (map_one (PresentedGroup.mk (artinRelations n))).symm
  | cons s w ih =>
    obtain ⟨i, sign⟩ := s
    cases sign <;>
      change _ * wordValue _ w = PresentedGroup.mk _ (FreeGroup.mk [(i, _) ] * FreeGroup.mk w) <;>
      rw [map_mul, ← ih]
    · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv]
      rfl
    · rfl

@[simp] private theorem wordValue_nil {G α : Type*} [Group G] (f : α → G) :
    wordValue f [] = 1 := rfl

@[simp] private theorem wordValue_cons {G α : Type*} [Group G] (f : α → G)
    (s : α × Bool) (w : List (α × Bool)) :
    wordValue f (s :: w) = signedGenerator f s * wordValue f w := rfl

@[simp] private theorem wordValue_append {G α : Type*} [Group G] (f : α → G)
    (w v : List (α × Bool)) :
    wordValue f (w ++ v) = wordValue f w * wordValue f v := by
  simp [wordValue, List.prod_append]

@[simp] private theorem braidData_of (n : ℕ) (i : Crossing n) :
    braidData n (PresentedGroup.of i) = generatorData i :=
  PresentedGroup.toGroup.of _

@[simp] private theorem braidData_word (n : ℕ) (w : Word n) :
    braidData n (braidValue w) = wordData w := by
  change braidData n (wordValue _ w) = wordValue _ w
  induction w with
  | nil => simp
  | cons s w ih =>
    rcases s with ⟨i, sign⟩
    cases sign <;> simp [signedGenerator, ih]

private def crossingSign (b : Bool) : ZMod 4 := if b then 1 else -1

@[simp] private theorem letterData {n : ℕ} (s : Crossing n × Bool) :
    signedGenerator generatorData s = crossingData s.1.val (s.1.val + 1) (crossingSign s.2) := by
  obtain ⟨i, sign⟩ := s
  cases sign <;> simp [signedGenerator, generatorData, crossingSign, crossingData_inv]

@[simp] private theorem wordData_nil (n : ℕ) : wordData ([] : Word n) = 1 := rfl

@[simp] private theorem wordData_cons {n : ℕ} (s : Crossing n × Bool) (w : Word n) :
    wordData (s :: w) = crossingData s.1.val (s.1.val + 1) (crossingSign s.2) * wordData w := by
  simp [wordData]

@[simp] private theorem wordData_append {n : ℕ} (u v : Word n) :
    wordData (u ++ v) = wordData u * wordData v := by simp [wordData]

@[simp] private theorem wordPermutation_cons {n : ℕ} (s : Crossing n × Bool) (w : Word n) :
    wordPermutation (s :: w) = swapAt s.1.val * wordPermutation w := by
  rcases s with ⟨i, sign⟩
  cases sign <;> simp [wordPermutation, signedGenerator, swapAt]

@[simp] private theorem wordData_right {n : ℕ} (w : Word n) :
    (wordData w).right = wordPermutation w := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [ih, swapAt]

/-- Each position has a first copy, and the bifurcating position has a second copy. -/
private def liftPosition (k a : ℕ) (second : Bool) : ℕ :=
  if a < k ∨ (a = k ∧ second = false) then a else a + 1

private theorem liftPosition_surjective (k x : ℕ) :
    ∃ a e, liftPosition k a e = x := by
  by_cases h : x ≤ k
  · refine ⟨x, false, if_pos ?_⟩
    rcases lt_or_eq_of_le h with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, rfl⟩
  · refine ⟨x - 1, true, ?_⟩
    unfold liftPosition
    rw [if_neg]
    · omega
    · rintro (hlt | ⟨_, heq⟩)
      · omega
      · cases heq

private theorem cloneCrossing_endpoint {n : ℕ} (s : Crossing n × Bool) (k a : ℕ) (e : Bool) :
    (wordData (cloneCrossing k s)).right⁻¹ (liftPosition k a e) =
      liftPosition (swapAt s.1.val k) (swapAt s.1.val a) e := by
  unfold cloneCrossing
  dsimp only
  split_ifs with h₁ h₂ h₃ <;>
    simp only [wordData_cons, wordData_nil, SemidirectProduct.mul_right, crossingData_right,
      mul_one, mul_inv_rev, Equiv.swap_inv,
      Equiv.Perm.mul_apply, swapAt, Equiv.swap_apply_def, liftPosition]
  all_goals
    cases e <;> simp only [Bool.true_eq_false, and_false, or_false, and_true] <;>
      split_ifs <;> omega

private theorem liftPosition_eq_before {k a x : ℕ} (h : x < k) (e : Bool) :
    liftPosition k a e = x ↔ a = x := by
  unfold liftPosition
  split_ifs <;> omega

private theorem liftPosition_eq_after {k a x : ℕ} (h : k < x) (e : Bool) :
    liftPosition k a e = x + 1 ↔ a = x := by
  unfold liftPosition
  split_ifs <;> omega

private theorem liftPosition_eq_at {k a : ℕ} (e : Bool) :
    liftPosition k a e = k ↔ a = k ∧ e = false := by
  cases e <;> unfold liftPosition <;> split_ifs <;> simp_all <;> omega

private theorem liftPosition_eq_next {k a : ℕ} (e : Bool) :
    liftPosition k a e = k + 1 ↔ a = k ∧ e = true := by
  cases e <;> unfold liftPosition <;> split_ifs <;> simp_all <;> omega

private theorem cloneCrossing_count {n : ℕ} (s : Crossing n × Bool) (k a b : ℕ) (e f : Bool) :
    count (wordData (cloneCrossing k s)) (liftPosition k a e) (liftPosition k b f) =
      crossingSign s.2 * weight s.1.val (s.1.val + 1) a b := by
  obtain ⟨⟨i, hi⟩, sign⟩ := s
  unfold cloneCrossing
  dsimp only
  split_ifs with h₁ h₂ h₃ <;>
    simp (disch := omega) only [wordData_cons, wordData_nil, mul_one, count_mul, count_crossing,
      crossingData_right, weight_reindex, Equiv.swap_apply_right, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne]
  · subst k
    simp only [weight, liftPosition_eq_at, liftPosition_eq_next,
      liftPosition_eq_after (by omega : i < i + 1)]
    cases e <;> cases f <;> simp <;> split_ifs <;> simp_all <;> omega
  · subst k
    simp only [weight, liftPosition_eq_at, liftPosition_eq_next,
      liftPosition_eq_before (by omega : i < i + 1)]
    cases e <;> cases f <;> simp <;> split_ifs <;> simp_all <;> omega
  · simp only [weight, liftPosition_eq_after h₃, liftPosition_eq_after (by omega : k < i + 1)]
  · simp only [weight, liftPosition_eq_before (by omega : i < k),
      liftPosition_eq_before (by omega : i + 1 < k)]

private theorem cloneWord_endpoint {n : ℕ} (w : Word n) (k a : ℕ) (e : Bool) :
    (wordData (cloneWord k w)).right⁻¹ (liftPosition k a e) =
      liftPosition ((wordData w).right⁻¹ k) ((wordData w).right⁻¹ a) e := by
  induction w generalizing k a with
  | nil => rfl
  | cons s w ih =>
    simp only [cloneWord, wordData_append, wordData_cons, SemidirectProduct.mul_right,
      mul_inv_rev, Equiv.Perm.mul_apply, crossingData_right, Equiv.swap_inv,
      cloneCrossing_endpoint, ih, swapAt]

private theorem cloneWord_count {n : ℕ} (w : Word n) (k a b : ℕ) (e f : Bool) :
    count (wordData (cloneWord k w)) (liftPosition k a e) (liftPosition k b f) =
      count (wordData w) a b := by
  induction w generalizing k a b with
  | nil => rfl
  | cons s w ih =>
    simp only [cloneWord, wordData_append, wordData_cons, count_mul, cloneCrossing_count,
      cloneCrossing_endpoint, ih, count_crossing, crossingData_right, Equiv.swap_inv, swapAt]

private theorem cloneWord_data_eq_one_iff {n : ℕ} (w : Word n) (k : ℕ)
    (hp : wordPermutation w = 1) :
    wordData (cloneWord k w) = 1 ↔ wordData w = 1 := by
  constructor
  · intro h
    apply data_ext
    · intro a b
      simp only [← cloneWord_count w k a b false false, h, count_one]
    · simpa only [wordData_right, SemidirectProduct.one_right] using hp
  · intro h
    apply data_ext
    · intro x y
      obtain ⟨a, e, rfl⟩ := liftPosition_surjective k x
      obtain ⟨b, f, rfl⟩ := liftPosition_surjective k y
      rw [cloneWord_count, h, count_one, count_one]
    · apply inv_injective
      apply Equiv.ext
      intro x
      obtain ⟨a, e, rfl⟩ := liftPosition_surjective k x
      rw [cloneWord_endpoint, h]
      rfl

private def firstCrossing : Crossing 2 := ⟨0, by decide⟩

private def twice : Word 2 := [(firstCrossing, true), (firstCrossing, true)]

private def fourTimes : Word 2 := twice ++ twice

private theorem twice_right : (wordData twice).right = 1 := by
  simp [twice, firstCrossing]

private theorem twice_count (a b : ℕ) : count (wordData twice) a b = 2 * weight 0 1 a b := by
  simp only [twice, wordData_cons, wordData_nil, mul_one, count_mul, count_crossing,
    crossingData_right, weight_reindex, Equiv.swap_apply_left, Equiv.swap_apply_right,
    firstCrossing, crossingSign, if_true, one_mul, weight_comm 1 0, two_mul]

private theorem twice_data_ne_one : wordData twice ≠ 1 := by
  intro heq
  have hc := congrArg (fun g ↦ count g 0 1) heq
  simp only [twice_count, count_one, weight, true_and, true_or, if_true, mul_one] at hc
  exact (by decide : (2 : ZMod 4) ≠ 0) hc

private theorem fourTimes_data_eq_one : wordData fourTimes = 1 := by
  rw [fourTimes, wordData_append]
  apply data_ext
  · intro a b
    simp only [count_mul, twice_right, inv_one, Equiv.Perm.one_apply, twice_count, count_one,
      ← add_mul, show (2 : ZMod 4) + 2 = 0 by decide, zero_mul]
  · simp only [SemidirectProduct.mul_right, twice_right, mul_one, SemidirectProduct.one_right]

/-- The total signed exponent of an Artin word is a braid invariant. -/
private def writhe (n : ℕ) : Braid n →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ ↦ Multiplicative.ofAdd (1 : ℤ)) (by
    intro r hr
    rcases hr with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ <;>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_cancel])

private theorem fourTimes_ne_one : braidValue fourTimes ≠ 1 := by
  intro heq
  have hh := congrArg (fun g ↦ (writhe 2 g).toAdd) heq
  have h4 : (writhe 2 (braidValue fourTimes)).toAdd = 4 := rfl
  exact (by decide : (4 : ℤ) ≠ 0) (h4 ▸ hh)

private theorem mLoose_two_of_lt {m : ℕ} (hm : m < 2) (x : Braid 2) : mLoose m x := by
  rw [mLoose, if_neg (by omega)]
  intro w keep _ _
  cases h : deleteWord (m := m) keep w with
  | nil => rfl
  | cons s rest =>
    exfalso
    have hs := s.1.property
    omega

private theorem fourTimes_not_mLoose {m : ℕ} (hm : 2 ≤ m) :
    ¬ mLoose m (braidValue fourTimes) := by
  rcases lt_or_eq_of_le hm with hlt | heq
  · rw [mLoose, if_pos hlt]
    exact fourTimes_ne_one
  · subst m
    rw [mLoose, if_neg (by decide : ¬ (2 : ℕ) < 2)]
    intro h
    have hkeep : (Finset.univ.filter fun _ : Fin 2 ↦ true = true).card = 2 := by decide
    have hdelete : deleteWord (m := 2) (fun _ ↦ true) fourTimes = fourTimes := by decide
    exact fourTimes_ne_one (hdelete ▸ h fourTimes (fun _ ↦ true) rfl hkeep)

theorem OMA.solution : type_of% @OMA.S_mo_459955.main := by
  refine ⟨fun n ↦ (braidData n).ker, fun _ ↦ inferInstance, ?_, ?_, ?_⟩
  · intro n x hx
    obtain ⟨w, rfl⟩ := braidValue_surjective n x
    refine ⟨w, rfl, ?_⟩
    have h : wordData w = 1 := by simpa using (MonoidHom.mem_ker.mp hx)
    rw [← wordData_right, h, SemidirectProduct.one_right]
  · intro n k w hp
    simpa only [MonoidHom.mem_ker, braidData_word] using cloneWord_data_eq_one_iff w k.val hp
  · intro m
    by_cases hm : m < 2
    · refine ⟨2, twice, wordData_right twice ▸ twice_right, ?_⟩
      intro h
      apply twice_data_ne_one
      simpa only [MonoidHom.mem_ker, braidData_word] using h.mpr (mLoose_two_of_lt hm _)
    · refine ⟨2, fourTimes, ?_, ?_⟩
      · rw [← wordData_right, fourTimes_data_eq_one, SemidirectProduct.one_right]
      · intro h
        apply fourTimes_not_mLoose (by omega : 2 ≤ m)
        apply h.mp
        simpa only [MonoidHom.mem_ker, braidData_word] using fourTimes_data_eq_one
