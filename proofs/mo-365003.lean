import OMAStatements.S_mo_365003

/-!
# A counterexample to sparse lower regularity

The support graph is the coordinate-disagreement graph used in Section 3 of
Peng, Rödl and Ruciński, Holes in Graphs, doi:10.37236/1618.
A weighted count controls pairs with no large empty rectangle. A separate
fixed-size sampling argument bounds the edge counts of the smaller pairs.
-/

open scoped BigOperators
open Finset

namespace SparseRegularCounterexample

/-! ## Coordinate fibers and the size of a pair with no large empty rectangle -/

abbrev Word (d : ℕ) := Fin d → Fin 16

private def fiber {d : ℕ} (A : Finset (Word d)) (j : Fin d) (a : Fin 16) : Finset (Word d) :=
  A.filter fun x => x j = a

private def misses {d : ℕ} (S : Fin d → Finset (Fin 16)) (x : Word d) : ℕ :=
  (univ.filter fun j => x j ∉ S j).card

private theorem misses_le {d : ℕ} (S : Fin d → Finset (Fin 16)) (x : Word d) :
    misses S x ≤ d :=
  (card_filter_le _ _).trans_eq (Fintype.card_fin d)

private theorem few_misses_coordinate {d : ℕ} {A : Finset (Word d)}
    {j : Fin d} {S : Finset (Fin 16)}
    (h : ∀ a ∉ S, 1024 * (fiber A j a).card ≤ A.card) :
    64 * (A.filter fun x => x j ∉ S).card ≤ A.card := by
  have hsum := sum_fiberwise_eq_sum_filter A Sᶜ (fun x => x j) (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one, mem_compl] at hsum
  change (∑ a ∈ Sᶜ, (fiber A j a).card) = _ at hsum
  have hcnt : Sᶜ.card ≤ 16 := (card_le_univ (s := Sᶜ)).trans_eq (Fintype.card_fin 16)
  have hbound : 1024 * (A.filter fun x => x j ∉ S).card ≤ 16 * A.card := by
    rw [← hsum, mul_sum]
    calc
      _ ≤ ∑ _a ∈ Sᶜ, A.card := sum_le_sum fun a ha => h a (mem_compl.mp ha)
      _ = Sᶜ.card * A.card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hcnt
  omega

private theorem few_misses_total {d : ℕ} {A : Finset (Word d)}
    {S : Fin d → Finset (Fin 16)}
    (h : ∀ j a, a ∉ S j → 1024 * (fiber A j a).card ≤ A.card) :
    64 * (∑ x ∈ A, misses S x) ≤ A.card * d := by
  have heq : (∑ x ∈ A, misses S x) = ∑ j, (A.filter fun x => x j ∉ S j).card := by
    simp only [misses, card_filter]
    exact sum_comm
  rw [heq, mul_sum]
  calc
    _ ≤ ∑ _j : Fin d, A.card := sum_le_sum fun j _ => few_misses_coordinate (h j)
    _ = _ := by simp [Nat.mul_comm]

private theorem many_good_words {d : ℕ} (hd : 0 < d) {A : Finset (Word d)}
    {S : Fin d → Finset (Fin 16)}
    (h : ∀ j a, a ∉ S j → 1024 * (fiber A j a).card ≤ A.card) :
    A.card ≤ 2 * (A.filter fun x => 32 * misses S x ≤ d).card := by
  let Bad := A.filter fun x => ¬32 * misses S x ≤ d
  have hbad : Bad ⊆ A := filter_subset _ _
  have hstep : Bad.card * d ≤ 32 * ∑ x ∈ Bad, misses S x := by
    rw [mul_sum]
    calc
      _ = ∑ _x ∈ Bad, d := by simp
      _ ≤ _ := sum_le_sum fun x hx => by have := (mem_filter.mp hx).2; omega
  have htotal := few_misses_total h
  have hsub : (∑ x ∈ Bad, misses S x) ≤ ∑ x ∈ A, misses S x :=
    sum_le_sum_of_subset hbad
  have hprod : (2 * Bad.card) * d ≤ A.card * d := by
    calc
      _ = 2 * (Bad.card * d) := Nat.mul_assoc _ _ _
      _ ≤ 2 * (32 * ∑ x ∈ Bad, misses S x) := Nat.mul_le_mul_left _ hstep
      _ = 64 * ∑ x ∈ Bad, misses S x := by ring
      _ ≤ 64 * ∑ x ∈ A, misses S x := Nat.mul_le_mul_left _ hsub
      _ ≤ _ := htotal
  have hle := Nat.le_of_mul_le_mul_right hprod hd
  have hcard := card_filter_add_card_filter_not (s := A) (fun x => 32 * misses S x ≤ d)
  change (A.filter fun x => 32 * misses S x ≤ d).card + Bad.card = A.card at hcard
  omega

private def letterWeight (S : Finset (Fin 16)) (a : Fin 16) : ℝ :=
  if a ∈ S then 4 else 1

private noncomputable def wordWeight {d : ℕ} (S : Fin d → Finset (Fin 16)) (x : Word d) : ℝ :=
  ∏ j, letterWeight (S j) (x j)

private theorem letterWeight_nonneg (S : Finset (Fin 16)) (a : Fin 16) :
    0 ≤ letterWeight S a := by unfold letterWeight; split <;> norm_num

private theorem wordWeight_nonneg {d : ℕ} (S : Fin d → Finset (Fin 16)) (x : Word d) :
    0 ≤ wordWeight S x :=
  prod_nonneg fun j _ => letterWeight_nonneg (S j) (x j)

private theorem wordWeight_eq {d : ℕ} (S : Fin d → Finset (Fin 16)) (x : Word d) :
    wordWeight S x = (4 : ℝ) ^ (d - misses S x) := by
  rw [wordWeight]
  simp only [letterWeight, prod_ite, prod_const, one_pow, mul_one]
  congr 1
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) (fun j => x j ∈ S j)
  simp only [misses, card_univ, Fintype.card_fin] at h ⊢
  omega

private theorem good_word_weight {d : ℕ} {S : Fin d → Finset (Fin 16)} {x : Word d}
    (hx : 32 * misses S x ≤ d) :
    (4 : ℝ) ^ d ≤ (11 / 10 : ℝ) ^ d * wordWeight S x := by
  have hbase : (4 : ℝ) ≤ (11 / 10 : ℝ) ^ 32 := by norm_num
  have hpow : ((4 : ℝ) ^ misses S x) ^ 32 ≤ ((11 / 10 : ℝ) ^ d) ^ 32 := by
    calc
      _ = (4 : ℝ) ^ (32 * misses S x) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (4 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hx
      _ ≤ ((11 / 10 : ℝ) ^ 32) ^ d := pow_le_pow_left₀ (by norm_num) hbase d
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hp : (4 : ℝ) ^ misses S x ≤ (11 / 10 : ℝ) ^ d := by
    by_contra! hlt
    exact (not_lt_of_ge hpow) (pow_lt_pow_left₀ hlt (by positivity) (by decide))
  rw [wordWeight_eq]
  calc
    _ = (4 : ℝ) ^ misses S x * (4 : ℝ) ^ (d - misses S x) := by
      rw [← pow_add, Nat.add_sub_of_le (misses_le S x)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)

private theorem weight_bound {d : ℕ} (hd : 0 < d) {A : Finset (Word d)}
    {S : Fin d → Finset (Fin 16)}
    (h : ∀ j a, a ∉ S j → 1024 * (fiber A j a).card ≤ A.card) :
    (A.card : ℝ) * 4 ^ d ≤
      (2 * (11 / 10 : ℝ) ^ d) * ∏ j, ∑ a, letterWeight (S j) a := by
  let Good := A.filter fun x => 32 * misses S x ≤ d
  have hg : A.card ≤ 2 * Good.card := many_good_words hd h
  have hgR : (A.card : ℝ) ≤ 2 * (Good.card : ℝ) := by exact_mod_cast hg
  calc
    _ ≤ (2 * (Good.card : ℝ)) * 4 ^ d := mul_le_mul_of_nonneg_right hgR (by positivity)
    _ = 2 * (∑ _x ∈ Good, (4 : ℝ) ^ d) := by simp; ring
    _ ≤ 2 * (∑ x ∈ Good, (11 / 10 : ℝ) ^ d * wordWeight S x) := by
      gcongr with x hx
      exact good_word_weight (mem_filter.mp hx).2
    _ = (2 * (11 / 10 : ℝ) ^ d) * ∑ x ∈ Good, wordWeight S x := by rw [← mul_sum]; ring
    _ ≤ (2 * (11 / 10 : ℝ) ^ d) * ∑ x : Word d, wordWeight S x :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => wordWeight_nonneg S x)
        (by positivity)
    _ = _ := by rw [Fintype.prod_sum]; rfl

private theorem paired_letter_weight (S : Finset (Fin 16)) :
    (∑ a, letterWeight S a) * (∑ a, letterWeight Sᶜ a) ≤ (40 : ℝ) ^ 2 := by
  have heq : (∑ a, letterWeight S a) + (∑ a, letterWeight Sᶜ a) = 80 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _a : Fin 16, (5 : ℝ) := sum_congr rfl fun a _ => by
        by_cases ha : a ∈ S <;> simp [letterWeight, ha] <;> norm_num
      _ = _ := by norm_num
  nlinarith [sq_nonneg ((∑ a, letterWeight S a) - (∑ a, letterWeight Sᶜ a))]

theorem balanced_size_bound {d : ℕ} (hd : 0 < d) {A B : Finset (Word d)}
    (heq : A.card = B.card)
    (h : ∀ j a, 1024 * (fiber A j a).card < A.card ∨
                1024 * (fiber B j a).card < B.card) :
    A.card ≤ 2 * 11 ^ d := by
  classical
  let S (j : Fin d) := univ.filter fun a => A.card ≤ 1024 * (fiber A j a).card
  have ha := weight_bound (A := A) (S := S) hd (by
    intro j a ha
    have hn : ¬ A.card ≤ 1024 * (fiber A j a).card := by simpa [S] using ha
    omega)
  have hb := weight_bound (A := B) (S := fun j => (S j)ᶜ) hd (by
    intro j a hb
    have hge : A.card ≤ 1024 * (fiber A j a).card := by simpa [S] using hb
    rcases h j a with hlt | hlt <;> omega)
  rw [← heq] at hb
  have hpa : 0 ≤ ∏ j, ∑ a, letterWeight (S j) a :=
    prod_nonneg fun j _ => sum_nonneg fun a _ => letterWeight_nonneg _ a
  have hpb : 0 ≤ ∏ j, ∑ a, letterWeight (S j)ᶜ a :=
    prod_nonneg fun j _ => sum_nonneg fun a _ => letterWeight_nonneg _ a
  have hprod : (∏ j, ∑ a, letterWeight (S j) a) *
      (∏ j, ∑ a, letterWeight (S j)ᶜ a) ≤ ((40 : ℝ) ^ 2) ^ d := by
    rw [← prod_mul_distrib]
    calc
      _ ≤ ∏ _j : Fin d, (40 : ℝ) ^ 2 := prod_le_prod
        (fun j _ => mul_nonneg (sum_nonneg fun a _ => letterWeight_nonneg _ a)
          (sum_nonneg fun a _ => letterWeight_nonneg _ a))
        (fun j _ => paired_letter_weight (S j))
      _ = ((40 : ℝ) ^ 2) ^ d := by simp
  have hsquare : ((A.card : ℝ) * 4 ^ d) ^ 2 ≤ ((2 * (11 : ℝ) ^ d) * 4 ^ d) ^ 2 := by
    calc
      _ ≤ ((2 * (11 / 10 : ℝ) ^ d) * ∏ j, ∑ a, letterWeight (S j) a) *
          ((2 * (11 / 10 : ℝ) ^ d) * ∏ j, ∑ a, letterWeight (S j)ᶜ a) := by
        rw [sq]
        exact mul_le_mul ha hb (by positivity) (mul_nonneg (by positivity) hpa)
      _ = (2 * (11 / 10 : ℝ) ^ d) ^ 2 *
          ((∏ j, ∑ a, letterWeight (S j) a) * ∏ j, ∑ a, letterWeight (S j)ᶜ a) := by ring
      _ ≤ (2 * (11 / 10 : ℝ) ^ d) ^ 2 * ((40 : ℝ) ^ 2) ^ d :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by
        rw [pow_right_comm (40 : ℝ) 2 d, ← mul_pow]
        congr 1
        rw [mul_assoc, ← mul_pow, mul_assoc, ← mul_pow]
        norm_num
  have hR := (sq_le_sq₀ (by positivity : 0 ≤ (A.card : ℝ) * 4 ^ d)
      (by positivity : 0 ≤ (2 * (11 : ℝ) ^ d) * 4 ^ d)).1 hsquare
  exact_mod_cast le_of_mul_le_mul_right hR (by positivity : 0 < (4 : ℝ) ^ d)

/-! ## Counting fixed-size samples that contain prescribed edges -/

private theorem choose_ratio {M E : ℕ} (hE : 0 < E) (hME : M ≤ E)
    {m : ℕ} (hm : m ≤ M) :
    (M.choose m : ℝ) ≤ (E.choose m : ℝ) * ((M : ℝ) / E) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmM : m ≤ M := by omega
    have hmE : m ≤ E := hmM.trans hME
    have hEpos : (0 : ℝ) < E := by exact_mod_cast hE
    have hrecM : (M.choose (m + 1) : ℝ) * (m + 1) = (M.choose m : ℝ) * (M - (m : ℝ)) := by
      rw [← Nat.cast_sub hmM]
      exact_mod_cast Nat.choose_succ_right_eq M m
    have hrecE : (E.choose (m + 1) : ℝ) * (m + 1) = (E.choose m : ℝ) * (E - (m : ℝ)) := by
      rw [← Nat.cast_sub hmE]
      exact_mod_cast Nat.choose_succ_right_eq E m
    have hsub : (M : ℝ) - m ≤ ((E : ℝ) - m) * ((M : ℝ) / E) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hEpos).2
      have h' : (0 : ℝ) ≤ (m : ℝ) * ((E : ℝ) - M) :=
        mul_nonneg (by positivity) (sub_nonneg.2 (by exact_mod_cast hME))
      nlinarith only [h']
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < (m : ℝ) + 1)
    calc
      _ = (M.choose m : ℝ) * ((M : ℝ) - m) := hrecM
      _ ≤ ((E.choose m : ℝ) * ((M : ℝ) / E) ^ m) * ((M : ℝ) - m) :=
        mul_le_mul_of_nonneg_right (ih hmM) (sub_nonneg.2 (by exact_mod_cast hmM))
      _ ≤ ((E.choose m : ℝ) * ((M : ℝ) / E) ^ m) * (((E : ℝ) - m) * ((M : ℝ) / E)) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = ((E.choose m : ℝ) * ((E : ℝ) - m)) * ((M : ℝ) / E) ^ (m + 1) := by
        rw [pow_succ]; ring
      _ = _ := by rw [← hrecE]; ring

private theorem choose_upper {L m : ℕ} (hm : 0 < m) :
    (L.choose m : ℝ) ≤ (3 * (L : ℝ) / m) ^ m := by
  by_cases h : L < m
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero]
    positivity
  have hL : 0 < L := by omega
  let x : ℝ := (m : ℝ) / L
  have hx : 0 < x := by dsimp [x]; positivity
  have hterm : x ^ m * (L.choose m : ℝ) ≤ (1 + x) ^ L := by
    rw [add_comm, add_pow]
    simpa only [one_pow, mul_one] using
      (single_le_sum (f := fun i => x ^ i * (1 : ℝ) ^ (L - i) * (L.choose i : ℝ))
        (fun i _ => by positivity) (mem_range.mpr (by omega : m < L + 1)))
  have hpower : (1 + x) ^ L ≤ (3 : ℝ) ^ m := by
    calc
      _ ≤ (Real.exp x) ^ L := pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp x) L
      _ = Real.exp (m : ℝ) := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp [x]
        field_simp
      _ = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) (le_of_lt Real.exp_one_lt_three) m
  apply le_of_mul_le_mul_left _ (pow_pos hx m)
  calc
    _ ≤ (3 : ℝ) ^ m := hterm.trans hpower
    _ = _ := by rw [← mul_pow]; congr 1; dsimp [x]; field_simp

private def containing [DecidableEq α] (E W : Finset α) (M : ℕ) : Finset (Finset α) :=
  (E.powersetCard M).filter fun F => W ⊆ F

private theorem containing_card_le [DecidableEq α] {E W : Finset α} {M : ℕ}
    (hWE : W ⊆ E) :
    (containing E W M).card ≤ (E.card - W.card).choose (M - W.card) := by
  rw [← card_sdiff_of_subset hWE, ← card_powersetCard (M - W.card) (E \ W)]
  apply card_le_card_of_injOn (fun F : Finset α => F \ W)
  · intro F hF
    obtain ⟨hFs, hFW⟩ := mem_filter.mp hF
    obtain ⟨he, hc⟩ := mem_powersetCard.mp hFs
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left W he, by rw [card_sdiff_of_subset hFW, hc]⟩
  · intro F hF G hG heq
    have hf := (mem_filter.mp hF).2
    have hg := (mem_filter.mp hG).2
    change F \ W = G \ W at heq
    rw [← sdiff_union_of_subset hf, ← sdiff_union_of_subset hg, heq]

private theorem containing_bound [DecidableEq α] {E W : Finset α} {M : ℕ}
    (hE : 0 < E.card) (hME : M ≤ E.card) (hWE : W ⊆ E) (hW : W.card ≤ M) :
    ((containing E W M).card : ℝ) ≤
      (E.card.choose M : ℝ) * ((M : ℝ) / E.card) ^ W.card := by
  have h := choose_ratio hE hME hW
  have hpos : (0 : ℝ) < E.card.choose W.card := by
    exact_mod_cast Nat.choose_pos (hW.trans hME)
  have heq : (E.card.choose M : ℝ) * (M.choose W.card : ℝ) =
      (E.card.choose W.card : ℝ) * ((E.card - W.card).choose (M - W.card) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := E.card) hW
  have hr : ((E.card - W.card).choose (M - W.card) : ℝ) ≤
      (E.card.choose M : ℝ) * ((M : ℝ) / E.card) ^ W.card := by
    apply le_of_mul_le_mul_left _ hpos
    calc
      _ = (E.card.choose M : ℝ) * (M.choose W.card : ℝ) := heq.symm
      _ ≤ (E.card.choose M : ℝ) * ((E.card.choose W.card : ℝ) *
          ((M : ℝ) / E.card) ^ W.card) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  exact (by exact_mod_cast containing_card_le (M := M) hWE : _ ≤ _).trans hr

private def badSamples [DecidableEq α] (E C : Finset α) (M m : ℕ) : Finset (Finset α) :=
  (C.powersetCard m).biUnion fun W => containing E W M

private theorem mem_badSamples [DecidableEq α] {E C F : Finset α} {M m : ℕ}
    (hF : F ∈ E.powersetCard M) (hbad : m ≤ (C ∩ F).card) :
    F ∈ badSamples E C M m := by
  obtain ⟨W, hW, hc⟩ := exists_subset_card_eq hbad
  exact mem_biUnion.mpr ⟨W, mem_powersetCard.mpr ⟨hW.trans inter_subset_left, hc⟩,
    mem_filter.mpr ⟨hF, hW.trans inter_subset_right⟩⟩

private theorem badSamples_bound [DecidableEq α] {E C : Finset α} {M m : ℕ}
    (hE : 0 < E.card) (hME : M ≤ E.card) (hCE : C ⊆ E)
    (hmM : m ≤ M) (hm : 0 < m) :
    ((badSamples E C M m).card : ℝ) ≤
      (E.card.choose M : ℝ) * ((3 * (C.card : ℝ) / m) * ((M : ℝ) / E.card)) ^ m := by
  calc
    _ ≤ (∑ W ∈ C.powersetCard m, ((containing E W M).card : ℝ)) := by
      exact_mod_cast card_biUnion_le (s := C.powersetCard m) (t := fun W => containing E W M)
    _ ≤ ∑ W ∈ C.powersetCard m, (E.card.choose M : ℝ) * ((M : ℝ) / E.card) ^ m := by
      apply sum_le_sum
      intro W hW
      obtain ⟨hWC, hWc⟩ := mem_powersetCard.mp hW
      rw [← hWc]
      exact containing_bound hE hME (hWC.trans hCE) (hWc ▸ hmM)
    _ = (C.card.choose m : ℝ) * ((E.card.choose M : ℝ) * ((M : ℝ) / E.card) ^ m) := by
      simp [card_powersetCard]
    _ ≤ (3 * (C.card : ℝ) / m) ^ m * ((E.card.choose M : ℝ) * ((M : ℝ) / E.card) ^ m) :=
      mul_le_mul_of_nonneg_right (choose_upper hm) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-! ## Support graph and crossing edge counts -/

private theorem word_card (d : ℕ) : Fintype.card (Word d) = 16 ^ d := by
  simp [Fintype.card_pi]

private noncomputable def label (d : ℕ) : Fin (16 ^ d) ≃ Word d :=
  (Fintype.equivFinOfCardEq (word_card d)).symm

private noncomputable def support (d : ℕ) (hd : 0 < d) : SimpleGraph (Fin (16 ^ d)) where
  Adj x y := ∀ j, label d x j ≠ label d y j
  symm := ⟨by intro x y h j; exact (h j).symm⟩
  loopless := ⟨fun x h => h ⟨0, hd⟩ rfl⟩

private def distinctLetters := {p : Fin 16 × Fin 16 // p.1 ≠ p.2}

private instance : Fintype distinctLetters := inferInstanceAs
  (Fintype {p : Fin 16 × Fin 16 // p.1 ≠ p.2})

private theorem ordered_support_count (d : ℕ) (hd : 0 < d) [DecidableRel (support d hd).Adj] :
    Fintype.card {p : Fin (16 ^ d) × Fin (16 ^ d) // (support d hd).Adj p.1 p.2} = 240 ^ d := by
  let e : {p : Fin (16 ^ d) × Fin (16 ^ d) // (support d hd).Adj p.1 p.2} ≃
      (Fin d → distinctLetters) :=
    { toFun := fun p j => ⟨(label d p.1.1 j, label d p.1.2 j), p.2 j⟩
      invFun := fun z =>
        ⟨((label d).symm (fun j => (z j).1.1), (label d).symm (fun j => (z j).1.2)), by
          intro j
          simp only [Equiv.apply_symm_apply]
          exact (z j).2⟩
      left_inv := by intro p; apply Subtype.ext; apply Prod.ext <;> simp
      right_inv := by intro z; funext j; apply Subtype.ext; apply Prod.ext <;> simp }
  have hn : Fintype.card distinctLetters = 240 := by decide +kernel
  rw [Fintype.card_congr e, Fintype.card_pi]
  simp [hn]

private theorem support_count (d : ℕ) (hd : 0 < d)
    [DecidableRel (support d hd).Adj] :
    2 * (support d hd).edgeFinset.card = 240 ^ d := by
  rw [SimpleGraph.two_mul_card_edgeFinset]
  have h := ordered_support_count d hd
  rw [← h]
  simp [Fintype.card_subtype]

private def candidateEdges {α : Type*} [DecidableEq α] {E : Finset (Sym2 α)}
    (A B : Finset α) : Finset (Sym2 α) :=
  E ∩ (A ×ˢ B).image fun p => s(p.1, p.2)

private theorem candidate_card_le {α : Type*} [DecidableEq α] {E : Finset (Sym2 α)}
    (A B : Finset α) : (candidateEdges (E := E) A B).card ≤ A.card * B.card :=
  (card_le_card inter_subset_right).trans (card_image_le.trans_eq (card_product A B))

private theorem edgeSet_selected {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    [Fintype G.edgeSet] {F : Finset (Sym2 α)} (hF : F ⊆ G.edgeFinset) :
    (SimpleGraph.fromEdgeSet (↑F : Set (Sym2 α))).edgeSet = (↑F : Set (Sym2 α)) := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  constructor
  · exact fun he => he.1
  · intro he
    refine ⟨he, fun hd => ?_⟩
    have hG : e ∈ G.edgeSet := by
      rw [← G.coe_edgeFinset]
      exact hF he
    induction e using Sym2.inductionOn
    rename_i x y
    have hAdj : G.Adj x y := by simpa only [SimpleGraph.mem_edgeSet] using hG
    exact (G.ne_of_adj hAdj) (Sym2.mk_isDiag_iff.mp hd)

private theorem cross_le_selected {n : ℕ} {G : SimpleGraph (Fin n)}
    [Fintype G.edgeSet] {F : Finset (Sym2 (Fin n))} (hF : F ⊆ G.edgeFinset)
    {A B : Finset (Fin n)} (hd : Disjoint A B) :
    OMA.S_mo_365003.crossEdges (SimpleGraph.fromEdgeSet (↑F : Set (Sym2 (Fin n)))) A B ≤
      (candidateEdges (E := G.edgeFinset) A B ∩ F).card := by
  classical
  let H := SimpleGraph.fromEdgeSet (↑F : Set (Sym2 (Fin n)))
  let P := (A ×ˢ B).filter fun p => H.Adj p.1 p.2
  have hP : (↑P : Set (Fin n × Fin n)) =
    {p | p.1 ∈ A ∧ p.2 ∈ B ∧ H.Adj p.1 p.2} := by ext p; simp [P, and_assoc]
  change OMA.S_mo_365003.crossEdges H A B ≤ _
  rw [OMA.S_mo_365003.crossEdges, ← hP, Set.ncard_coe_finset]
  have hH : H.edgeSet = (↑F : Set (Sym2 (Fin n))) := edgeSet_selected hF
  apply card_le_card_of_injOn (fun p : Fin n × Fin n => s(p.1, p.2))
  · intro p hp
    obtain ⟨hpAB, hpAdj⟩ := mem_filter.mp hp
    have hpF : s(p.1, p.2) ∈ F := by
      change s(p.1, p.2) ∈ (↑F : Set (Sym2 (Fin n)))
      rw [← hH, SimpleGraph.mem_edgeSet]
      exact hpAdj
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hF hpF, mem_image_of_mem _ hpAB⟩, hpF⟩
  · intro p hp q hq he
    rcases Sym2.eq_iff.mp he with h | h
    · exact Prod.ext h.1 h.2
    have hpa := (mem_product.mp (mem_filter.mp hp).1).1
    have hqb := (mem_product.mp (mem_filter.mp hq).1).2
    exact False.elim ((Finset.disjoint_left.mp hd) hpa (h.1 ▸ hqb))

private theorem cross_zero_of_nonadj {n : ℕ} {G : SimpleGraph (Fin n)}
    (A B : Finset (Fin n)) (h : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    OMA.S_mo_365003.crossEdges G A B = 0 := by
  unfold OMA.S_mo_365003.crossEdges
  have hemp : {p : Fin n × Fin n | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x, y⟩ ⟨hx, hy, hadj⟩
    exact h x hx y hy hadj
  simp [hemp]

private theorem only_small_pairs {d : ℕ} (hd : 0 < d)
    (G : SimpleGraph (Fin (16 ^ d))) (hG : G ≤ support d hd)
    {A B : Finset (Fin (16 ^ d))} {k : ℕ} (ha : A.card = k) (hb : B.card = k)
    (h : ∀ A' B', A' ⊆ A → B' ⊆ B → k ≤ 1024 * A'.card → k ≤ 1024 * B'.card →
      0 < OMA.S_mo_365003.crossEdges G A' B') :
    k ≤ 2 * 11 ^ d := by
  have fiber_map (X : Finset (Fin (16 ^ d))) (j : Fin d) (a : Fin 16) :
      fiber (X.map (label d).toEmbedding) j a =
        (X.filter fun x => label d x j = a).map (label d).toEmbedding := by
    ext z
    simp only [fiber, mem_filter, mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hj⟩
      exact ⟨x, ⟨hx, hj⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hj⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hj⟩
  have hcard : (A.map (label d).toEmbedding).card = (B.map (label d).toEmbedding).card := by
    simp [ha, hb]
  have hbound := balanced_size_bound hd hcard (by
    intro j a
    rw [fiber_map, fiber_map, card_map, card_map, card_map, card_map, ha, hb]
    by_contra! hc
    let A' := A.filter fun x => label d x j = a
    let B' := B.filter fun y => label d y j = a
    have hp := h A' B' (filter_subset _ _) (filter_subset _ _) hc.1 hc.2
    have hz := cross_zero_of_nonadj (G := G) A' B' (by
      intro x hx y hy hadj
      exact (hG hadj j) ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
    omega)
  simpa [ha] using hbound

/-! ## Union bound over balanced pairs and choice of size parameters -/

private def balancedPairs (n k : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (univ.powersetCard k) ×ˢ (univ.powersetCard k)

private theorem balancedPairs_card (n k : ℕ) :
    ((balancedPairs n k).card : ℝ) ≤ (n : ℝ) ^ (2 * k) := by
  have h := Nat.choose_le_pow n k
  have hnat : (balancedPairs n k).card ≤ n ^ (2 * k) := by
    simp only [balancedPairs, card_product, card_powersetCard, card_univ, Fintype.card_fin]
    rw [Nat.mul_comm 2 k, pow_mul, pow_two]
    exact Nat.mul_le_mul h h
  exact_mod_cast hnat

private theorem fixed_size_bad_bound {n : ℕ} (hn : 2 ≤ n)
    {E : Finset (Sym2 (Fin n))} {M k m : ℕ} (hE : 0 < E.card)
    (hME : M ≤ E.card) (hmM : m ≤ M) (hm : 0 < m) (hk : 2 ≤ k)
    (hratio : ((3 * (k : ℝ)^2 / m) * ((M : ℝ) / E.card)) ^ m ≤ (1 / (n : ℝ)) ^ (3 * k)) :
    (((balancedPairs n k).biUnion fun p =>
      badSamples E (candidateEdges (E := E) p.1 p.2) M m).card : ℝ) ≤
      (E.card.choose M : ℝ) * (1 / (n : ℝ)) ^ 2 := by
  let T : ℝ := E.card.choose M
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hunit : 1 / (n : ℝ) ≤ 1 := (div_le_iff₀ hnpos).2 (by linarith)
  calc
    _ ≤ ∑ p ∈ balancedPairs n k,
        ((badSamples E (candidateEdges (E := E) p.1 p.2) M m).card : ℝ) := by
      exact_mod_cast card_biUnion_le
        (s := balancedPairs n k) (t := fun p => badSamples E (candidateEdges (E := E) p.1 p.2) M m)
    _ ≤ ∑ _p ∈ balancedPairs n k, T * (1 / (n : ℝ)) ^ (3 * k) := by
      apply sum_le_sum
      intro p hp
      have hp' := mem_product.mp hp
      have hA := (mem_powersetCard.mp hp'.1).2
      have hB := (mem_powersetCard.mp hp'.2).2
      have hc : ((candidateEdges (E := E) p.1 p.2).card : ℝ) ≤ (k : ℝ)^2 := by
        rw [sq, ← Nat.cast_mul]
        exact_mod_cast (candidate_card_le (E := E) p.1 p.2).trans (by rw [hA, hB] : _ ≤ k * k)
      have hs := badSamples_bound hE hME
        (inter_subset_left : candidateEdges (E := E) p.1 p.2 ⊆ E) hmM hm
      refine hs.trans (mul_le_mul_of_nonneg_left (?_ : _ ≤ _) (by positivity : 0 ≤ T))
      apply le_trans _ hratio
      apply pow_le_pow_left₀ (by positivity)
      gcongr
      simpa only [candidateEdges] using hc
    _ = ((balancedPairs n k).card : ℝ) * (T * (1 / (n : ℝ)) ^ (3 * k)) := by simp
    _ ≤ (n : ℝ) ^ (2 * k) * (T * (1 / (n : ℝ)) ^ (3 * k)) :=
      mul_le_mul_of_nonneg_right (balancedPairs_card n k) (by positivity)
    _ = T * (1 / (n : ℝ)) ^ k := by
      rw [show 3 * k = 2 * k + k by omega, pow_add, div_pow, one_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hunit hk) (by positivity)

private theorem choose_sample {n : ℕ} (hn : 2 ≤ n)
    {E : Finset (Sym2 (Fin n))} {M : ℕ} (hE : 0 < E.card) (hME : M ≤ E.card)
    (Ks : Finset ℕ) (hKs : Ks ⊆ range (n + 1)) (m : ℕ → ℕ)
    (h : ∀ k ∈ Ks, 2 ≤ k ∧ m k ≤ M ∧ 0 < m k ∧
      ((3 * (k : ℝ)^2 / m k) * ((M : ℝ) / E.card)) ^ (m k) ≤ (1 / (n : ℝ)) ^ (3 * k)) :
    ∃ F ⊆ E, F.card = M ∧ ∀ k ∈ Ks, ∀ A B : Finset (Fin n),
      A.card = k → B.card = k → (candidateEdges (E := E) A B ∩ F).card < m k := by
  let bad := Ks.biUnion fun k => (balancedPairs n k).biUnion fun p =>
    badSamples E (candidateEdges (E := E) p.1 p.2) M (m k)
  let T : ℝ := E.card.choose M
  have hT : 0 < T := by dsimp [T]; exact_mod_cast Nat.choose_pos hME
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hKc : Ks.card ≤ n + 1 := (card_le_card hKs).trans_eq (card_range (n + 1))
  have hKcR : (Ks.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hKc
  have hsmall : ((n : ℝ) + 1) * (1 / (n : ℝ)) ^ 2 < 1 := by
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
    apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ)^2)).2
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
  have hbad : (bad.card : ℝ) < T := by
    calc
      _ ≤ ∑ k ∈ Ks, (((balancedPairs n k).biUnion fun p =>
          badSamples E (candidateEdges (E := E) p.1 p.2) M (m k)).card : ℝ) := by
        exact_mod_cast card_biUnion_le (s := Ks) (t := fun k =>
          (balancedPairs n k).biUnion fun p => badSamples E (candidateEdges (E := E) p.1 p.2) M (m k))
      _ ≤ ∑ _k ∈ Ks, T * (1 / (n : ℝ)) ^ 2 := by
        apply sum_le_sum
        intro k hk
        rcases h k hk with ⟨hk2, hmM, hm, hr⟩
        exact fixed_size_bad_bound hn hE hME hmM hm hk2 hr
      _ = (Ks.card : ℝ) * (T * (1 / (n : ℝ)) ^ 2) := by simp
      _ ≤ ((n : ℝ) + 1) * (T * (1 / (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hKcR (by positivity)
      _ = T * (((n : ℝ) + 1) * (1 / (n : ℝ)) ^ 2) := by ring
      _ < _ := by simpa only [mul_one] using mul_lt_mul_of_pos_left hsmall hT
  have hnsub : ¬ E.powersetCard M ⊆ bad := by
    intro hsub
    have hl := card_le_card hsub
    rw [card_powersetCard] at hl
    have hlR : T ≤ (bad.card : ℝ) := by dsimp [T]; exact_mod_cast hl
    exact (not_lt_of_ge hlR) hbad
  obtain ⟨F, hF, hFb⟩ := Finset.not_subset.mp hnsub
  obtain ⟨hFE, hFM⟩ := mem_powersetCard.mp hF
  refine ⟨F, hFE, hFM, ?_⟩
  intro k hk A B hA hB
  by_contra! hlarge
  apply hFb
  apply mem_biUnion.mpr
  refine ⟨k, hk, mem_biUnion.mpr ⟨(A, B), ?_, mem_badSamples hF hlarge⟩⟩
  simp [balancedPairs, mem_powersetCard, hA, hB]

private theorem exponent_eq {x : ℝ} (hx : 0 < x) :
    x ^ (2 - 1 / (2 : ℝ)) = x * √x := by
  rw [show (2 - 1 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

private theorem density_eq {d : ℕ} :
    ((16 ^ d : ℕ) : ℝ) ^ (2 - 1 / (2 : ℝ)) = (64 ^ d : ℕ) := by
  rw [exponent_eq (by positivity), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  have hs := Real.sqrt_sq (x := (4 : ℝ) ^ d) (by positivity)
  rw [pow_right_comm (4 : ℝ) d 2, show (4 : ℝ)^2 = 16 by norm_num] at hs
  rw [hs, ← mul_pow]
  norm_num

private theorem size_probability {D k m E : ℕ} (hE : 0 < E) (hk : 2 ≤ k)
    (hSize : k ≤ 2 * 11 ^ (2 * D)) (hEdges : 2 * E = 240 ^ (2 * D))
    {C : ℝ} (hC : 0 < C) (hD : 12 / C ≤ (45 / 44 : ℝ) ^ D)
    (hm : C * k * √(k : ℝ) ≤ (m : ℝ)) (hmLin : 128 * k ≤ m) :
    ((3 * (k : ℝ)^2 / m) * (((64 ^ (2 * D) : ℕ) : ℝ) / E)) ^ m ≤
      (1 / ((16 ^ (2 * D) : ℕ) : ℝ)) ^ (3 * k) := by
  have hmp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hEp : (0 : ℝ) < E := by exact_mod_cast hE
  have hkv : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hks : (k : ℝ) ≤ 2 * (11 : ℝ) ^ (2 * D) := by exact_mod_cast hSize
  have hsqrt : √(k : ℝ) ≤ 2 * (11 : ℝ) ^ D := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, ← pow_mul, Nat.mul_comm D 2]
    exact hks.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hEvalue : (E : ℝ) = (240 : ℝ) ^ (2 * D) / 2 := by
    have he : (2 : ℝ) * E = (240 : ℝ) ^ (2 * D) := by exact_mod_cast hEdges
    linarith
  have hratio : (((64 ^ (2 * D) : ℕ) : ℝ) / E) = 2 * (16 / 225 : ℝ) ^ D := by
    rw [hEvalue, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ = 2 * ((64 : ℝ) ^ (2 * D) / (240 : ℝ) ^ (2 * D)) := by ring
      _ = _ := by rw [← div_pow, pow_mul]; norm_num
  have hdiv : (k : ℝ)^2 / m ≤ √(k : ℝ) / C := by
    apply (div_le_div_iff₀ hmp hC).2
    calc
      _ = √(k : ℝ) * (C * k * √(k : ℝ)) := by
        rw [show √(k : ℝ) * (C * k * √(k : ℝ)) = (C * k) * (√(k : ℝ))^2 by ring,
          Real.sq_sqrt (by positivity)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _)
  have hterm : (3 * (k : ℝ)^2 / m) * (((64 ^ (2 * D) : ℕ) : ℝ) / E) ≤ (4 / 5 : ℝ) ^ D := by
    rw [hratio]
    calc
      _ = (3 * ((k : ℝ)^2 / m)) * (2 * (16 / 225 : ℝ) ^ D) := by ring
      _ ≤ (3 * (√(k : ℝ) / C)) * (2 * (16 / 225 : ℝ) ^ D) := by gcongr
      _ ≤ (3 * ((2 * (11 : ℝ) ^ D) / C)) * (2 * (16 / 225 : ℝ) ^ D) := by gcongr
      _ = (12 / C) * (176 / 225 : ℝ) ^ D := by
        rw [show (176 / 225 : ℝ) = 11 * (16 / 225) by norm_num, mul_pow]
        ring
      _ ≤ (45 / 44 : ℝ) ^ D * (176 / 225 : ℝ) ^ D :=
        mul_le_mul_of_nonneg_right hD (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  calc
    _ ≤ ((4 / 5 : ℝ) ^ D) ^ m := pow_le_pow_left₀ (by positivity) hterm m
    _ ≤ ((4 / 5 : ℝ) ^ D) ^ (128 * k) :=
      pow_le_pow_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hmLin
    _ = ((4 / 5 : ℝ) ^ 128) ^ (D * k) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    _ ≤ ((1 / 256 : ℝ) ^ 3) ^ (D * k) := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = _ := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul (16 : ℝ) 2 D,
        show (16 : ℝ)^2 = 256 by norm_num, ← one_pow D, ← div_pow, ← pow_mul, ← pow_mul]
      rw [Nat.mul_left_comm 3 D k, one_pow]

end SparseRegularCounterexample

open SparseRegularCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365003.main) := by
  classical
  intro h
  obtain ⟨C, hC, h⟩ := h 2 (by decide) (1 / 1024) 1 (by norm_num) (by norm_num)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((128 / C) ^ 2)
  let K := max 2 K₀
  have hK2 : 2 ≤ K := le_max_left _ _
  have hKpos : 0 < K := by omega
  let m (k : ℕ) : ℕ := ⌈C * (k : ℝ) * √(k : ℝ)⌉₊
  have mLinear {k : ℕ} (hk : K ≤ k) : 128 * k ≤ m k := by
    have hkK₀ : K₀ ≤ k := (le_max_right _ _).trans hk
    have hs : (128 / C : ℝ) ≤ √(k : ℝ) := by
      calc
        _ = √((128 / C : ℝ)^2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (hK₀.le.trans (by exact_mod_cast hkK₀))
    have hmul : (128 : ℝ) ≤ C * √(k : ℝ) := by
      simpa only [mul_comm] using (div_le_iff₀ hC).1 hs
    have hs' : (128 : ℝ) * k ≤ C * (k : ℝ) * √(k : ℝ) := by
      calc
        _ ≤ (C * √(k : ℝ)) * k := mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = _ := by ring
    exact_mod_cast hs'.trans (Nat.le_ceil (C * (k : ℝ) * √(k : ℝ)))
  obtain ⟨N, hN⟩ := h K hKpos
  obtain ⟨D₀, hD₀⟩ := pow_unbounded_of_one_lt (12 / C) (show (1 : ℝ) < 45 / 44 by norm_num)
  let D := max 1 (max D₀ N)
  have hDpos : 0 < D := by dsimp [D]; omega
  have hDle : D₀ ≤ D := by dsimp [D]; omega
  have hDN : N ≤ D := by dsimp [D]; omega
  have hD : 12 / C ≤ (45 / 44 : ℝ)^D :=
    hD₀.le.trans (pow_le_pow_right₀ (by norm_num) hDle)
  let d := 2 * D
  have hd : 0 < d := by dsimp [d]; omega
  let n := 16 ^ d
  have hn2 : 2 ≤ n := by
    calc
      2 ≤ (16 : ℕ) ^ 1 := by decide
      _ ≤ _ := pow_le_pow_right₀ (by decide : 1 ≤ (16 : ℕ)) hd
  have hn : N ≤ n := by
    calc
      _ ≤ D := hDN
      _ ≤ d := by dsimp [d]; omega
      _ ≤ 2 ^ d := Nat.lt_two_pow_self.le
      _ ≤ _ := pow_le_pow_left₀ (by decide) (by decide : (2 : ℕ) ≤ 16) d
  let G₀ := support d hd
  let E := G₀.edgeFinset
  let M := 64 ^ d
  have hEcount : 2 * E.card = 240 ^ d := support_count d hd
  have hEpos : 0 < E.card := by
    have hpos : 0 < (240 : ℕ)^d := by positivity
    omega
  have hME : M ≤ E.card := by
    have h : 2 * M ≤ 2 * E.card := by
      rw [hEcount]
      calc
        _ ≤ (2 : ℕ)^d * 64 ^ d := mul_le_mul_of_nonneg_right
          (show (2 : ℕ) ≤ 2 ^ d from pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hd) (by positivity)
        _ = (128 : ℕ)^d := by rw [← mul_pow]; norm_num
        _ ≤ _ := pow_le_pow_left₀ (by decide) (by decide) d
    omega
  let Ks := (range (n + 1)).filter fun k => K ≤ k ∧ k ≤ 2 * 11 ^ d ∧ m k ≤ M
  obtain ⟨F, hFE, hFM, hsample⟩ := choose_sample hn2 hEpos hME Ks (filter_subset _ _) m (by
    intro k hk
    have hk' := (mem_filter.mp hk).2
    have hk2 := hK2.trans hk'.1
    have hlin := mLinear hk'.1
    refine ⟨hk2, hk'.2.2, by omega, size_probability hEpos hk2 hk'.2.1 hEcount hC hD ?_ hlin⟩
    exact Nat.le_ceil _)
  let G := SimpleGraph.fromEdgeSet (↑F : Set (Sym2 (Fin n)))
  have hEdgeSet : G.edgeSet = (↑F : Set (Sym2 (Fin n))) := edgeSet_selected hFE
  have hG : G ≤ G₀ := by
    intro x y hxy
    rw [← SimpleGraph.mem_edgeSet, ← G₀.coe_edgeFinset]
    apply hFE
    rw [← Finset.mem_coe, ← hEdgeSet, SimpleGraph.mem_edgeSet]
    exact hxy
  have hEdgeCard : G.edgeSet.ncard = M := by rw [hEdgeSet, Set.ncard_coe_finset, hFM]
  have hDensity :
      (1 : ℝ) * (n : ℝ) ^ (2 - 1 / ((2 : ℕ) : ℝ)) ≤ (G.edgeSet.ncard : ℝ) := by
    rw [hEdgeCard, one_mul, Nat.cast_ofNat]
    exact le_of_eq (density_eq (d := d))
  obtain ⟨k, A, B, hKk, hab, ha, hb, hcross, hregular⟩ := hN n hn G hDensity
  have hk2 : 2 ≤ k := hK2.trans hKk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hmasspos : 0 < C * (k : ℝ) ^ (2 - 1 / ((2 : ℕ) : ℝ)) :=
    mul_pos hC (Real.rpow_pos_of_pos hkpos _)
  have hSize : k ≤ 2 * 11 ^ d := only_small_pairs hd G hG ha hb (by
    intro A' B' hA hB hcardA hcardB
    have hAreal : (1 / 1024 : ℝ) * (k : ℝ) ≤ A'.card := by
      have h' : (k : ℝ) ≤ 1024 * (A'.card : ℝ) := by exact_mod_cast hcardA
      linarith
    have hBreal : (1 / 1024 : ℝ) * (k : ℝ) ≤ B'.card := by
      have h' : (k : ℝ) ≤ 1024 * (B'.card : ℝ) := by exact_mod_cast hcardB
      linarith
    exact_mod_cast hmasspos.trans_le (hregular A' B' hA hB hAreal hBreal))
  have hcross' : C * (k : ℝ) * √(k : ℝ) ≤ (OMA.S_mo_365003.crossEdges G A B : ℝ) := by
    simpa only [Nat.cast_ofNat, exponent_eq hkpos, mul_assoc] using hcross
  have hmCross : m k ≤ OMA.S_mo_365003.crossEdges G A B := Nat.ceil_le.mpr hcross'
  have hSelected := cross_le_selected hFE hab
  change OMA.S_mo_365003.crossEdges G A B ≤ (candidateEdges (E := E) A B ∩ F).card at hSelected
  have hmM : m k ≤ M :=
    hmCross.trans (hSelected.trans ((card_le_card inter_subset_right).trans_eq hFM))
  have hkMax : k ≤ n := by simpa [ha] using card_le_univ (s := A)
  have hkKs : k ∈ Ks := mem_filter.mpr ⟨mem_range.mpr (by omega), hKk, hSize, hmM⟩
  exact (not_lt_of_ge (hmCross.trans hSelected)) (hsample k hkKs A B ha hb)
