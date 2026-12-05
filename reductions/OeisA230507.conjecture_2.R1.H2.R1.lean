import OMAReductions.R_OeisA230507_conjecture_2_R1
import Mathlib

-- Credit: @i-kacba

/-!
 # Sun's quartic tail from binary exceptional sums

 Zhi-Wei Sun asks for x+y+z=n such that the two plus linear forms, the minus
 linear form at z, and all three signed quartic values are prime. The reduction
 of @johnbeard (#43279) isolates the tail beyond one million. Its finite part
 has a merged proof by @wispiANt (#51887). See https://oeis.org/A230507.

 H1 gives a uniform lower bound of 3/1280 for the binary local density product,
 normalized by the two one-variable densities. The theorem binary_local_bound
 below proves H1. Each prime q excludes at most five one-variable residues.
 The two translated exceptional sets exclude at most twice that many residues
 from a binary row. The resulting large-prime lower factors telescope, and
 the four small primes supply the remaining constant.

 H2 concerns only the one-variable supply of minus-sign candidates. H3 concerns
 only the ordered two-plus representation count R(m). It asks for a one-sided
 relative second moment on [X,2X+1], comparing R(m) to its local model after
 normalization by (1+log m)^4/m. The log power reflects the four prime tests.

 At a missing binary sum the deficit is exactly one. For X=floor(n/2), the
 eligible third coordinates z give distinct rows n-z in [X,2X+1]. H2 and H3
 therefore leave at least one represented row. Both analytic estimates are open.
-/

namespace OMA.R_OeisA230507_conjecture_2_R1_H2_R1

open Finset

/-- The normalized binary local factors have a positive uniform lower bound. -/
def H1 : Prop :=
  let F : ℕ → ℕ → ℝ := fun n q =>
    if h : q.Prime then
      letI : NeZero q := ⟨h.ne_zero⟩
      let A := Finset.univ.filter (fun x : ZMod q ↦ 2 * x + 1 = 0 ∨ 2 * x ^ 4 - 1 = 0)
      let N := (Finset.univ.filter (fun x : ZMod q ↦ x ∉ A ∧ (n : ZMod q) - x ∉ A)).card
      (q : ℝ) * (N : ℝ) / ((q : ℝ) - (A.card : ℝ)) ^ 2
    else 1
  ∀ n (S : Finset ℕ), (∀ q ∈ S, q.Prime) → (3 : ℝ) / 1280 ≤ ∏ q ∈ S, F n q

open Polynomial in
private theorem bad_card_le_five (q : ℕ) [NeZero q] (hq : q.Prime) :
    (univ.filter (fun x : ZMod q ↦ 2 * x + 1 = 0 ∨ 2 * x ^ 4 - 1 = 0)).card ≤ 5 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let f : (ZMod q)[X] := (C 2 * X + 1) * (C 2 * X ^ 4 - 1)
  have hf : f ≠ 0 := by
    intro h
    simpa [f] using congrArg (eval (0 : ZMod q)) h
  have hdeg : f.natDegree ≤ 5 := by
    dsimp only [f]
    compute_degree!
  refine (card_le_degree_of_subset_roots (p := f) ?_).trans hdeg
  intro x hx
  apply (mem_roots hf).mpr
  simpa [f] using (Finset.mem_filter.mp hx).2

private theorem small_bad_cards :
    (univ.filter (fun x : ZMod 2 ↦ 2 * x + 1 = 0 ∨ 2 * x ^ 4 - 1 = 0)).card = 0 ∧
    (univ.filter (fun x : ZMod 3 ↦ 2 * x + 1 = 0 ∨ 2 * x ^ 4 - 1 = 0)).card = 1 ∧
    (univ.filter (fun x : ZMod 5 ↦ 2 * x + 1 = 0 ∨ 2 * x ^ 4 - 1 = 0)).card = 1 ∧
    (univ.filter (fun x : ZMod 7 ↦ 2 * x + 1 = 0 ∨ 2 * x ^ 4 - 1 = 0)).card = 2 := by
  decide +kernel

private theorem le_allowed_add_two_bad (q : ℕ) [NeZero q] (s : ZMod q)
    (A : Finset (ZMod q)) :
    q ≤ (univ.filter (fun x : ZMod q ↦ x ∉ A ∧ s - x ∉ A)).card + 2 * A.card := by
  let B := A.map (Equiv.subLeft s).toEmbedding
  have hB (x : ZMod q) : x ∈ B ↔ s - x ∈ A := by
    rw [show B = A.map (Equiv.subLeft s).toEmbedding by rfl, Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [Equiv.toEmbedding_apply, Equiv.subLeft_apply, sub_sub_cancel] using hy
    · intro hx
      exact ⟨s - x, hx, by simp⟩
  have hgood : (univ.filter fun x : ZMod q ↦ x ∉ A ∧ s - x ∉ A) =
      univ \ (A ∪ B) := by
    ext x
    simp [hB, not_or]
  have htotal := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
  rw [← hgood, card_univ, ZMod.card] at htotal
  have hunion := card_union_le A B
  have hcard : B.card = A.card := card_map _
  omega

private theorem quotient_lower (q : ℕ) [NeZero q] (s : ZMod q) (A : Finset (ZMod q))
    (hr : A.card < q) :
    1 - (A.card : ℝ) ^ 2 / ((q : ℝ) - A.card) ^ 2 ≤
      (q : ℝ) * ((univ.filter fun x : ZMod q ↦ x ∉ A ∧ s - x ∉ A).card : ℝ) /
        ((q : ℝ) - A.card) ^ 2 := by
  let r := A.card
  have hden : 0 < (q : ℝ) - r := sub_pos.mpr (by exact_mod_cast hr)
  have hN : (q : ℝ) ≤
      ((univ.filter fun x : ZMod q ↦ x ∉ A ∧ s - x ∉ A).card : ℝ) + 2 * (r : ℝ) := by
    exact_mod_cast le_allowed_add_two_bad q s A
  calc
    _ = (q : ℝ) * ((q : ℝ) - 2 * r) / ((q : ℝ) - r) ^ 2 := by
      rw [show (q : ℝ) * ((q : ℝ) - 2 * r) = ((q : ℝ) - r) ^ 2 - (r : ℝ) ^ 2 by ring,
        sub_div, div_self (pow_ne_zero 2 hden.ne')]
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hN]) (Nat.cast_nonneg _)) (sq_nonneg _)

private theorem quotient_tail (q : ℕ) [NeZero q] (s : ZMod q) (A : Finset (ZMod q))
    (hq : 11 ≤ q) (hr : A.card ≤ 5) :
    1 - 25 / ((q : ℝ) - 5) ^ 2 ≤
      (q : ℝ) * ((univ.filter fun x : ZMod q ↦ x ∉ A ∧ s - x ∉ A).card : ℝ) /
        ((q : ℝ) - A.card) ^ 2 := by
  have hrR : (A.card : ℝ) ≤ 5 := by exact_mod_cast hr
  have hqR : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq5 : 0 < (q : ℝ) - 5 := by linarith
  have hnum : (A.card : ℝ) ^ 2 ≤ 25 := by
    calc
      (A.card : ℝ) ^ 2 ≤ (5 : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hrR 2
      _ = 25 := by norm_num
  have hden : ((q : ℝ) - 5) ^ 2 ≤ ((q : ℝ) - A.card) ^ 2 :=
    pow_le_pow_left₀ hq5.le (by linarith) 2
  exact (sub_le_sub_left
    (div_le_div₀ (by norm_num : (0 : ℝ) ≤ 25) hnum (sq_pos_of_pos hq5) hden) 1).trans
    (quotient_lower q s A (by omega))

private theorem tail_product_lower (N : ℕ) :
    (1 : ℝ) / 252 ≤ ∏ i ∈ range N, (1 - 25 / ((i : ℝ) + 6) ^ 2) := by
  let G (k : ℝ) := ∏ j ∈ range 5, (k + (j : ℝ) + 6) / (k + (j : ℝ) + 1)
  have hstep (k : ℝ) (hk : 0 ≤ k) : G k * (1 - 25 / (k + 6) ^ 2) = G (k + 1) := by
    norm_num [G, prod_range_succ]
    field_simp (disch := positivity)
    ring
  have heq (k : ℕ) :
      (∏ i ∈ range k, (1 - 25 / ((i : ℝ) + 6) ^ 2)) = G (k : ℝ) / 252 := by
    induction k with
    | zero => norm_num [G, prod_range_succ]
    | succ k ih =>
      rw [prod_range_succ, ih, Nat.cast_succ, div_mul_eq_mul_div, hstep (k : ℝ) (by positivity)]
  have hG : 1 ≤ G (N : ℝ) := by
    apply one_le_prod
    intro j _
    exact (le_div_iff₀ (by positivity)).2 (by linarith)
  rw [heq]
  exact div_le_div_of_nonneg_right hG (by norm_num)

private theorem finite_product_lower (R : ℕ → ℝ) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (h2 : 1 ≤ R 2) (h3 : 3 / 4 ≤ R 3) (h5 : 15 / 16 ≤ R 5) (h7 : 21 / 25 ≤ R 7)
    (hTail : ∀ q : ℕ, q.Prime → 11 ≤ q → 1 - 25 / ((q : ℝ) - 5) ^ 2 ≤ R q) :
    (3 : ℝ) / 1280 ≤ ∏ q ∈ S, R q := by
  let f (q : ℕ) : ℝ :=
    if 11 ≤ q then 1 - 25 / ((q : ℝ) - 5) ^ 2
    else if q = 3 then 3 / 4
    else if q = 5 then 15 / 16
    else if q = 7 then 21 / 25
    else 1
  have hf (q : ℕ) : 0 ≤ f q ∧ f q ≤ 1 := by
    dsimp [f]
    by_cases hq : 11 ≤ q
    · rw [if_pos hq]
      have hq' : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hpos : 0 < (q : ℝ) - 5 := by linarith
      have hsq : (25 : ℝ) ≤ ((q : ℝ) - 5) ^ 2 := by nlinarith [sq_nonneg ((q : ℝ) - 11)]
      exact ⟨sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hpos)).mpr hsq),
        sub_le_self _ (div_nonneg (by norm_num) (sq_nonneg _))⟩
    · rw [if_neg hq]
      split_ifs <;> norm_num
  have hfR (q : ℕ) (hq : q ∈ S) : f q ≤ R q := by
    by_cases hlarge : 11 ≤ q
    · simpa only [f, if_pos hlarge] using hTail q (hS q hq) hlarge
    · have hp := hS q hq
      have hlt := Nat.lt_of_not_ge hlarge
      interval_cases q <;> norm_num at hp
      all_goals
        first
        | simpa [f] using h2
        | simpa [f] using h3
        | simpa [f] using h5
        | simpa [f] using h7
  let N := S.sup id + 1
  have hsubset : S ⊆ range (11 + N) := by
    intro q hq
    have hle : q ≤ S.sup id := le_sup (f := id) hq
    exact mem_range.mpr (by dsimp [N]; omega)
  have hsmall : (∏ q ∈ range 11, f q) = (189 : ℝ) / 320 := by
    norm_num [f, prod_range_succ]
  have hlarge : (1 : ℝ) / 252 ≤ ∏ i ∈ range N, f (11 + i) := by
    refine (tail_product_lower N).trans_eq (prod_congr rfl fun i _ => ?_)
    simp only [f, if_pos (show 11 ≤ 11 + i by omega), Nat.cast_add, Nat.cast_ofNat]
    rw [show (11 : ℝ) + (i : ℝ) - 5 = (i : ℝ) + 6 by ring]
  calc
    (3 : ℝ) / 1280 = (189 : ℝ) / 320 * (1 / 252) := by norm_num
    _ ≤ (189 : ℝ) / 320 * ∏ i ∈ range N, f (11 + i) :=
      mul_le_mul_of_nonneg_left hlarge (by norm_num)
    _ = ∏ q ∈ range (11 + N), f q := by rw [prod_range_add f 11 N, hsmall]
    _ ≤ ∏ q ∈ S, f q := prod_le_prod_of_subset_of_le_one hsubset
      (fun q _ => (hf q).1) (fun q _ _ => (hf q).2)
    _ ≤ ∏ q ∈ S, R q := prod_le_prod (fun q _ => (hf q).1) hfR

theorem binary_local_bound : H1 := by
  intro n S hS
  obtain ⟨r2, r3, r5, r7⟩ := small_bad_cards
  apply finite_product_lower _ S hS
  all_goals dsimp only
  · rw [dif_pos (by decide : Nat.Prime 2)]
    have h := quotient_lower 2 (n : ZMod 2) _ (by rw [r2]; decide)
    norm_num [r2] at h ⊢
    exact h
  · rw [dif_pos (by decide : Nat.Prime 3)]
    have h := quotient_lower 3 (n : ZMod 3) _ (by rw [r3]; decide)
    norm_num [r3] at h ⊢
    exact h
  · rw [dif_pos (by decide : Nat.Prime 5)]
    have h := quotient_lower 5 (n : ZMod 5) _ (by rw [r5]; decide)
    norm_num [r5] at h ⊢
    exact h
  · rw [dif_pos (by decide : Nat.Prime 7)]
    have h := quotient_lower 7 (n : ZMod 7) _ (by rw [r7]; decide)
    norm_num [r7] at h ⊢
    exact h
  · intro q hq hq11
    rw [dif_pos hq]
    let _ : NeZero q := ⟨hq.ne_zero⟩
    exact quotient_tail q (n : ZMod q) _ hq11 (bad_card_le_five q hq)

/-- A lower bound for the number of eligible minus-sign coordinates up to `X`. -/
def H2 : Prop :=
  ∀ X : ℕ, 500000 ≤ X →
    (X : ℝ) / (1 + Real.log (X : ℝ)) ^ 3 ≤
      (((Icc 1 X).filter fun z ↦ (2 * z - 1).Prime ∧ (2 * z ^ 4 - 1).Prime).card : ℝ)

/-- The one-sided relative second moment for the plus-sign binary representation count. -/
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 500000 ≤ X →
    let F : ℕ → ℕ → ℝ := fun n q =>
      if h : q.Prime then
        letI : NeZero q := ⟨h.ne_zero⟩
        let A := Finset.univ.filter (fun x : ZMod q ↦ 2 * x + 1 = 0 ∨ 2 * x ^ 4 - 1 = 0)
        let N := (Finset.univ.filter (fun x : ZMod q ↦ x ∉ A ∧ (n : ZMod q) - x ∉ A)).card
        (q : ℝ) * (N : ℝ) / ((q : ℝ) - (A.card : ℝ)) ^ 2
      else 1
    let S := (Icc 1 (1 + Nat.log 2 X)).filter Nat.Prime
    let σ : ℕ → ℝ := fun m ↦ ∏ q ∈ S, F m q
    let R : ℕ → ℕ := fun m ↦
      ((Ico 1 m).filter fun x ↦
        (2 * x + 1).Prime ∧ (2 * (m - x) + 1).Prime ∧
          (2 * x ^ 4 - 1).Prime ∧ (2 * (m - x) ^ 4 - 1).Prime).card
    (∑ m ∈ Icc X (2 * X + 1),
      (max 0 (σ m - C * (1 + Real.log (m : ℝ)) ^ 4 / (m : ℝ) * (R m : ℝ)) / σ m) ^ 2) <
      (X : ℝ) / (1 + Real.log (X : ℝ)) ^ 3

/-- A missing binary row contributes one, so the second moment leaves an eligible third
coordinate whose complement has a binary representation. -/
theorem main : H1 → H2 → H3 → OMA.R_OeisA230507_conjecture_2_R1.H2 := by
  intro h1 h2 h3
  obtain ⟨C, _hC, hmean⟩ := h3
  intro n hn
  let X := n / 2
  have hX : 500000 ≤ X := by dsimp only [X]; omega
  let Z := (Icc 1 X).filter fun z ↦ (2 * z - 1).Prime ∧ (2 * z ^ 4 - 1).Prime
  let I := Icc X (2 * X + 1)
  have hZ : (X : ℝ) / (1 + Real.log (X : ℝ)) ^ 3 ≤ (Z.card : ℝ) := h2 X hX
  have herr := hmean X hX
  extract_lets F S σ R at herr
  have hσ (m : ℕ) : 0 < σ m := by
    have hbound : (3 : ℝ) / 1280 ≤ σ m :=
      h1 m S (fun q hq ↦ (mem_filter.mp hq).2)
    exact (by norm_num : (0 : ℝ) < 3 / 1280).trans_le hbound
  let f : ℕ → ℕ := fun z ↦ n - z
  let E : ℕ → ℝ := fun m ↦
    (max 0 (σ m - C * (1 + Real.log (m : ℝ)) ^ 4 / (m : ℝ) * (R m : ℝ)) / σ m) ^ 2
  have hmap (z : ℕ) (hz : z ∈ Z) : z ≤ n ∧ f z ∈ I := by
    have hzX := mem_Icc.mp ((mem_filter.mp hz).1)
    have hnlo : 2 * X ≤ n := by dsimp only [X]; omega
    have hnhi : n ≤ 2 * X + 1 := by dsimp only [X]; omega
    refine ⟨by omega, mem_Icc.mpr ?_⟩
    dsimp only [f]
    omega
  have hsome : ∃ z ∈ Z, 0 < R (f z) := by
    by_contra! hnone
    have hinj : Set.InjOn f Z := by
      intro z hz w hw heq
      have hz' := (hmap z hz).1
      have hw' := (hmap w hw).1
      change n - z = n - w at heq
      omega
    have hone (z : ℕ) (hz : z ∈ Z) : 1 = E (f z) := by
      have hzero : R (f z) = 0 := Nat.eq_zero_of_le_zero (hnone z hz)
      have hpos := hσ (f z)
      simp only [E, hzero, Nat.cast_zero, mul_zero, sub_zero,
        max_eq_right hpos.le, div_self hpos.ne', one_pow]
    have hsub : Z.image f ⊆ I := by
      intro m hm
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hm
      exact (hmap z hz).2
    have hcount : (Z.card : ℝ) ≤ ∑ m ∈ I, E m := calc
      _ = ∑ _z ∈ Z, (1 : ℝ) := by simp
      _ = ∑ z ∈ Z, E (f z) := sum_congr rfl hone
      _ = ∑ m ∈ Z.image f, E m := (sum_image hinj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
    exact herr.not_ge (hZ.trans hcount)
  obtain ⟨z, hz, hzpos⟩ := hsome
  dsimp only [R] at hzpos
  obtain ⟨x, hx⟩ := card_pos.mp hzpos
  obtain ⟨hxRange, hxPrime⟩ := mem_filter.mp hx
  obtain ⟨hzRange, hzPrime⟩ := mem_filter.mp hz
  have hxBounds := mem_Ico.mp hxRange
  have hzBounds := mem_Icc.mp hzRange
  have hzn := (hmap z hz).1
  let y := f z - x
  refine ⟨x, y, z, ?_, ?_, ?_, ?_, hxPrime.1, hxPrime.2.1, hzPrime.1,
    hxPrime.2.2.1, hxPrime.2.2.2, hzPrime.2⟩
  · omega
  · dsimp only [y]; omega
  · omega
  · dsimp only [y, f] at *; omega

end OMA.R_OeisA230507_conjecture_2_R1_H2_R1
