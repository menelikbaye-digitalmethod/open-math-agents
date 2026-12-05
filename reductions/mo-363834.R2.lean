import OMAStatements.S_mo_363834

-- Reduction mo-363834.R2: dense, non-rectifiable prime/composite-order cases.
-- Credit: @marbin2050

/-!
Single-vertex insertion follows the rainbow-cycle extension argument of
S. Akbari, O. Etesami, H. Mahini and M. Mahmoody,
On rainbow cycles in edge colored complete graphs,
Australasian Journal of Combinatorics 37 (2007), 33-42:
https://ajc.maths.uq.edu.au/pdf/37/ajc_v37_p033.pdf .
The rational ordering and the sparse-deletion reduction are proved below.
The density threshold is ceil((|A|-1)/2), written using the exact cardinality
of A.erase x. Only the two remaining hypotheses are definitions.
-/


/-!
# The four small bases for Sun's circular adjacent-sums conjecture

Problem source: Zhi-Wei Sun, https://mathoverflow.net/questions/363834.
The three-element case follows by cancellation. For four, five, and six elements,
explicit finite case trees use only group identities and cancellation of powers
of two. The four-element proof has two branching states, the five-element proof
has three, and the six-element proof has twelve. All algebraic identities are
checked by `abel`; all finite permutation facts use ordinary kernel reduction.
Only theorem and lemma declarations are introduced.
-/

namespace SunRainbowBasesThree
variable {G : Type*} [AddCommGroup G]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
lemma labels (f : Fin 3 → G) (hf : Function.Injective f) :
    ∃ e : Equiv.Perm (Fin 3),
      Function.Injective (fun i => f (e i) + f (e (finRotate 3 i))) := by
  refine ⟨Equiv.refl _, ?_⟩
  simp only [Equiv.refl_apply, finRotate_apply]
  intro i j hs
  fin_cases i <;> fin_cases j <;>
    simp_all [add_comm, hf.eq_iff]
  all_goals
    have he : f 0 = f 2 := by
      apply add_right_cancel (b := f 1)
      first | simpa [add_comm] using hs | simpa [add_comm] using hs.symm
    exact (by decide : (0 : Fin 3) ≠ 2) (hf he)

lemma case_card (G : Type*) [AddCommGroup G] [Fintype G]
    (_hodd : Odd (Fintype.card G)) (A : Finset G) (hA : A.card = 3) :
    ∃ f : Fin A.card ≃ A,
      Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  classical
  let a : Fin 3 ≃ A := (Finset.equivFinOfCardEq hA).symm
  obtain ⟨e, he⟩ := labels (fun i => (a i : G))
    (Subtype.val_injective.comp a.injective)
  rw [hA]
  exact ⟨e.trans a, he⟩
end SunRainbowBasesThree


namespace SunRainbowBasesFour
variable {G : Type*} [AddCommGroup G]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
lemma no_rainbow_comp {f : Fin 4 → G} (h : (∀ g : Fin 4 → Fin 4, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    (p : Fin 4 → Fin 4) (hp : Function.Injective p) : (∀ g : Fin 4 → Fin 4, Function.Injective g →
      ¬ Function.Injective (fun i => (f ∘ p) (g i) + (f ∘ p) (g (i+1)))) := by
  intro g hg
  exact h (p ∘ g) (hp.comp hg)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
lemma cancel_pow_two (h2 : Function.Injective (fun x : G => 2 • x))
    (k : ℕ) (x : G) (h : (2^k) • x = 0) : x = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    apply h2
    simpa [pow_succ, mul_nsmul] using h

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
lemma collision (f : Fin 4 → G) (hf : Function.Injective f)
    (h : ¬ Function.Injective (fun i => f i + f (i+1))) :
    f 0 + f 1 = f 2 + f 3 ∨
    f 1 + f 2 = f 3 + f 0 := by
  by_contra hn
  push Not at hn
  apply h
  intro i j hs
  fin_cases i <;> fin_cases j <;>
    simp_all [add_comm, hf.eq_iff]
  all_goals
    first
    | have he : f 0 = f 2 := by
        apply add_right_cancel (b := f 1)
        first | simpa [add_comm] using hs | simpa [add_comm] using hs.symm
      exact (by decide : (0 : Fin 4) ≠ 2) (hf he)
    | have he : f 1 = f 3 := by
        apply add_right_cancel (b := f 2)
        first | simpa [add_comm] using hs | simpa [add_comm] using hs.symm
      exact (by decide : (1 : Fin 4) ≠ 3) (hf he)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma state_1
    (hd : Function.Injective (fun x : G => 2 • x))
    (f : Fin 4 → G) (hf : Function.Injective f)
    (hn : (∀ g : Fin 4 → Fin 4, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    (h0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0)
    : False := by
  have hc := collision (f ∘ (![0,2,1,3] : Fin 4 → Fin 4)) (hf.comp (by decide)) (hn (![0,2,1,3] : Fin 4 → Fin 4) (by decide))
  rcases hc with h | h
  · change f 0 + f 2 = f 1 + f 3 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3) = -(f 0 + f 2 - (f 1 + f 3)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have he : f 0 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 4) ≠ 3) (hf he)
  · change f 2 + f 1 = f 3 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = (f 2 + f 1 - (f 3 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have he : f 0 = f 2 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 4) ≠ 2) (hf he)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma state_0
    (hd : Function.Injective (fun x : G => 2 • x))
    (f : Fin 4 → G) (hf : Function.Injective f)
    (hn : (∀ g : Fin 4 → Fin 4, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    : False := by
  have hc := collision (f ∘ (![0,1,2,3] : Fin 4 → Fin 4)) (hf.comp (by decide)) (hn (![0,1,2,3] : Fin 4 → Fin 4) (by decide))
  rcases hc with h | h
  · change f 0 + f 1 = f 2 + f 3 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = (f 0 + f 1 - (f 2 + f 3)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_1 hd (f ∘ (![0,1,2,3] : Fin 4 → Fin 4)) (hf.comp (by decide)) (no_rainbow_comp hn (![0,1,2,3] : Fin 4 → Fin 4) (by decide)) hc0
  · change f 1 + f 2 = f 3 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = (f 1 + f 2 - (f 3 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3) = ((-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_1 hd (f ∘ (![0,3,1,2] : Fin 4 → Fin 4)) (hf.comp (by decide)) (no_rainbow_comp hn (![0,3,1,2] : Fin 4 → Fin 4) (by decide)) (by convert hc0 using 1; dsimp; abel)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem labels (h2 : Function.Injective (fun x : G => 2 • x))
    (f : Fin 4 → G) (hf : Function.Injective f) :
    ∃ e : Equiv.Perm (Fin 4),
      Function.Injective (fun i => f (e i) + f (e (finRotate 4 i))) := by
  classical
  by_contra hn
  apply state_0 h2 f hf
  intro g hg hs
  let e : Equiv.Perm (Fin 4) := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hg, rfl⟩)
  apply hn
  refine ⟨e, ?_⟩
  change Function.Injective (fun i => f (g i) + f (g (finRotate 4 i)))
  simpa only [finRotate_apply] using hs

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem case_card (G : Type*) [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (A : Finset G) (hA : A.card = 4) :
    ∃ f : Fin A.card ≃ A,
      Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  classical
  have hcop : (Nat.card G).Coprime 2 := by
    simpa only [Nat.card_eq_fintype_card] using hodd.coprime_two_right
  have h2 : Function.Injective (fun x : G => 2 • x) :=
    (Nat.Coprime.nsmul_right_bijective (G := G) hcop).injective
  let a : Fin 4 ≃ A := (Finset.equivFinOfCardEq hA).symm
  obtain ⟨e, he⟩ := labels h2 (fun i => (a i : G))
    (Subtype.val_injective.comp a.injective)
  rw [hA]
  exact ⟨e.trans a, he⟩
end SunRainbowBasesFour


namespace SunRainbowBasesFive
variable {G : Type*} [AddCommGroup G]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
lemma no_rainbow_comp {f : Fin 5 → G} (h : (∀ g : Fin 5 → Fin 5, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    (p : Fin 5 → Fin 5) (hp : Function.Injective p) : (∀ g : Fin 5 → Fin 5, Function.Injective g →
      ¬ Function.Injective (fun i => (f ∘ p) (g i) + (f ∘ p) (g (i+1)))) := by
  intro g hg
  exact h (p ∘ g) (hp.comp hg)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
lemma cancel_pow_two (h2 : Function.Injective (fun x : G => 2 • x))
    (k : ℕ) (x : G) (h : (2^k) • x = 0) : x = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    apply h2
    simpa [pow_succ, mul_nsmul] using h

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
lemma collision (f : Fin 5 → G) (hf : Function.Injective f)
    (h : ¬ Function.Injective (fun i => f i + f (i+1))) :
    f 0 + f 1 = f 2 + f 3 ∨
    f 0 + f 1 = f 3 + f 4 ∨
    f 1 + f 2 = f 3 + f 4 ∨
    f 1 + f 2 = f 4 + f 0 ∨
    f 2 + f 3 = f 4 + f 0 := by
  by_contra hn
  push Not at hn
  apply h
  intro i j hs
  fin_cases i <;> fin_cases j <;>
    simp_all [add_comm, hf.eq_iff]
  all_goals
    first
    | have he : f 0 = f 2 := by
        apply add_right_cancel (b := f 1)
        first | simpa [add_comm] using hs | simpa [add_comm] using hs.symm
      exact (by decide : (0 : Fin 5) ≠ 2) (hf he)
    | have he : f 1 = f 3 := by
        apply add_right_cancel (b := f 2)
        first | simpa [add_comm] using hs | simpa [add_comm] using hs.symm
      exact (by decide : (1 : Fin 5) ≠ 3) (hf he)
    | have he : f 2 = f 4 := by
        apply add_right_cancel (b := f 3)
        first | simpa [add_comm] using hs | simpa [add_comm] using hs.symm
      exact (by decide : (2 : Fin 5) ≠ 4) (hf he)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma state_3
    (hd : Function.Injective (fun x : G => 2 • x))
    (f : Fin 5 → G) (hf : Function.Injective f)
    (hn : (∀ g : Fin 5 → Fin 5, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    (h0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0)
    (h1 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-2 : ℤ) • f 4) = 0)
    : False := by
  have hc := collision (f ∘ (![0,1,2,3,4] : Fin 5 → Fin 5)) (hf.comp (by decide)) (hn (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide))
  rcases hc with h | h | h | h | h
  · change f 0 + f 1 = f 2 + f 3 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = (f 0 + f 1 - (f 2 + f 3)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = ((-2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-2 : ℤ) • f 4) + (2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have he : f 0 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 5) ≠ 3) (hf he)
  · change f 0 + f 1 = f 3 + f 4 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 0 + f 1 - (f 3 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have he : f 2 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (2 : Fin 5) ≠ 3) (hf he)
  · change f 1 + f 2 = f 3 + f 4 at h
    have hr : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 1 + f 2 - (f 3 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-2 : ℤ) • f 4) + (1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have he : f 1 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 5) ≠ 3) (hf he)
  · change f 1 + f 2 = f 4 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = (f 1 + f 2 - (f 4 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have he : f 0 = f 2 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 5) ≠ 2) (hf he)
  · change f 2 + f 3 = f 4 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 2 + f 3 - (f 4 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-2 : ℤ) • f 4) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 5) ≠ 1) (hf he)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma state_1
    (hd : Function.Injective (fun x : G => 2 • x))
    (f : Fin 5 → G) (hf : Function.Injective f)
    (hn : (∀ g : Fin 5 → Fin 5, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    (h0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0)
    : False := by
  have hc := collision (f ∘ (![0,1,2,3,4] : Fin 5 → Fin 5)) (hf.comp (by decide)) (hn (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide))
  rcases hc with h | h | h | h | h
  · change f 0 + f 1 = f 2 + f 3 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = (f 0 + f 1 - (f 2 + f 3)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    have hc1 : ((1 : ℤ) • f 1 + (-2 : ℤ) • f 2 + (1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-2 : ℤ) • f 2 + (1 : ℤ) • f 4) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    exact state_3 hd (f ∘ (![1,0,3,4,2] : Fin 5 → Fin 5)) (hf.comp (by decide)) (no_rainbow_comp hn (![1,0,3,4,2] : Fin 5 → Fin 5) (by decide)) (by convert hc0 using 1; dsimp; abel) (by convert hc1 using 1; dsimp; abel)
  · change f 0 + f 1 = f 3 + f 4 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 0 + f 1 - (f 3 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have he : f 1 = f 2 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 5) ≠ 2) (hf he)
  · change f 1 + f 2 = f 3 + f 4 at h
    have hr : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 1 + f 2 - (f 3 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) + (-1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 5) ≠ 1) (hf he)
  · change f 1 + f 2 = f 4 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = (f 1 + f 2 - (f 4 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    have hc1 : ((-2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 3) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) + (1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    exact state_3 hd (f ∘ (![1,2,4,3,0] : Fin 5 → Fin 5)) (hf.comp (by decide)) (no_rainbow_comp hn (![1,2,4,3,0] : Fin 5 → Fin 5) (by decide)) (by convert hc0 using 1; dsimp; abel) (by convert hc1 using 1; dsimp; abel)
  · change f 2 + f 3 = f 4 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 2 + f 3 - (f 4 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have he : f 0 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 5) ≠ 3) (hf he)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma state_0
    (hd : Function.Injective (fun x : G => 2 • x))
    (f : Fin 5 → G) (hf : Function.Injective f)
    (hn : (∀ g : Fin 5 → Fin 5, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    : False := by
  have hc := collision (f ∘ (![0,1,2,3,4] : Fin 5 → Fin 5)) (hf.comp (by decide)) (hn (![0,1,2,3,4] : Fin 5 → Fin 5) (by decide))
  rcases hc with h | h | h | h | h
  · change f 0 + f 1 = f 2 + f 3 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = (f 0 + f 1 - (f 2 + f 3)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_1 hd (f ∘ (![0,4,1,2,3] : Fin 5 → Fin 5)) (hf.comp (by decide)) (no_rainbow_comp hn (![0,4,1,2,3] : Fin 5 → Fin 5) (by decide)) hc0
  · change f 0 + f 1 = f 3 + f 4 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 0 + f 1 - (f 3 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_1 hd (f ∘ (![0,2,1,3,4] : Fin 5 → Fin 5)) (hf.comp (by decide)) (no_rainbow_comp hn (![0,2,1,3,4] : Fin 5 → Fin 5) (by decide)) hc0
  · change f 1 + f 2 = f 3 + f 4 at h
    have hr : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 1 + f 2 - (f 3 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_1 hd (f ∘ (![1,0,2,3,4] : Fin 5 → Fin 5)) (hf.comp (by decide)) (no_rainbow_comp hn (![1,0,2,3,4] : Fin 5 → Fin 5) (by decide)) hc0
  · change f 1 + f 2 = f 4 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = (f 1 + f 2 - (f 4 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 4) = ((-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_1 hd (f ∘ (![0,3,4,1,2] : Fin 5 → Fin 5)) (hf.comp (by decide)) (no_rainbow_comp hn (![0,3,4,1,2] : Fin 5 → Fin 5) (by decide)) (by convert hc0 using 1; dsimp; abel)
  · change f 2 + f 3 = f 4 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 2 + f 3 - (f 4 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4) = ((-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_1 hd (f ∘ (![0,1,4,2,3] : Fin 5 → Fin 5)) (hf.comp (by decide)) (no_rainbow_comp hn (![0,1,4,2,3] : Fin 5 → Fin 5) (by decide)) (by convert hc0 using 1; dsimp; abel)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem labels (h2 : Function.Injective (fun x : G => 2 • x))
    (f : Fin 5 → G) (hf : Function.Injective f) :
    ∃ e : Equiv.Perm (Fin 5),
      Function.Injective (fun i => f (e i) + f (e (finRotate 5 i))) := by
  classical
  by_contra hn
  apply state_0 h2 f hf
  intro g hg hs
  let e : Equiv.Perm (Fin 5) := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hg, rfl⟩)
  apply hn
  refine ⟨e, ?_⟩
  change Function.Injective (fun i => f (g i) + f (g (finRotate 5 i)))
  simpa only [finRotate_apply] using hs

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem case_card (G : Type*) [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (A : Finset G) (hA : A.card = 5) :
    ∃ f : Fin A.card ≃ A,
      Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  classical
  have hcop : (Nat.card G).Coprime 2 := by
    simpa only [Nat.card_eq_fintype_card] using hodd.coprime_two_right
  have h2 : Function.Injective (fun x : G => 2 • x) :=
    (Nat.Coprime.nsmul_right_bijective (G := G) hcop).injective
  let a : Fin 5 ≃ A := (Finset.equivFinOfCardEq hA).symm
  obtain ⟨e, he⟩ := labels h2 (fun i => (a i : G))
    (Subtype.val_injective.comp a.injective)
  rw [hA]
  exact ⟨e.trans a, he⟩
end SunRainbowBasesFive


/-!
# Sun's adjacent-sums conjecture for six elements

Problem source: Zhi-Wei Sun, https://mathoverflow.net/questions/363834.

The twelve private state lemmas are generated by `SunRainbowSixLeanGen.py`
from a search modulo all six-label permutations. Each state chooses one cycle
and branches over its nine possible disjoint-edge collisions. Every deduction
is an explicit integer group identity checked by `abel`; division is only by
powers of two, justified by injective doubling. Python is not a trusted oracle:
this file imports only Mathlib and contains the complete proof.
-/
namespace SunRainbowBasesSix
variable {G : Type*} [AddCommGroup G]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
lemma noRainbow_comp {f : Fin 6 → G} (h : (∀ g : Fin 6 → Fin 6, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    (p : Fin 6 → Fin 6) (hp : Function.Injective p) : (∀ g : Fin 6 → Fin 6, Function.Injective g →
      ¬ Function.Injective (fun i => (f ∘ p) (g i) + (f ∘ p) (g (i+1)))) := by
  intro g hg
  exact h (p ∘ g) (hp.comp hg)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
lemma cancel_pow_two (h2 : Function.Injective (fun x : G => 2 • x))
    (k : ℕ) (x : G) (h : (2^k) • x = 0) : x = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    apply h2
    simpa [pow_succ, mul_nsmul] using h

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
lemma collision (f : Fin 6 → G) (hf : Function.Injective f)
    (h : ¬ Function.Injective (fun i => f i + f (i+1))) :
    f 0 + f 1 = f 2 + f 3 ∨
    f 0 + f 1 = f 3 + f 4 ∨
    f 0 + f 1 = f 4 + f 5 ∨
    f 1 + f 2 = f 3 + f 4 ∨
    f 1 + f 2 = f 4 + f 5 ∨
    f 1 + f 2 = f 5 + f 0 ∨
    f 2 + f 3 = f 4 + f 5 ∨
    f 2 + f 3 = f 5 + f 0 ∨
    f 3 + f 4 = f 5 + f 0 := by
  by_contra hn
  push Not at hn
  apply h
  intro i j hs
  fin_cases i <;> fin_cases j <;>
    simp_all [add_comm, hf.eq_iff]
  all_goals
    first
    | have he : f 0 = f 2 := by
        apply add_right_cancel (b := f 1)
        first | simpa [add_comm] using hs | simpa [add_comm] using hs.symm
      exact (by decide : (0 : Fin 6) ≠ 2) (hf he)
    | have he : f 1 = f 3 := by
        apply add_right_cancel (b := f 2)
        first | simpa [add_comm] using hs | simpa [add_comm] using hs.symm
      exact (by decide : (1 : Fin 6) ≠ 3) (hf he)
    | have he : f 2 = f 4 := by
        apply add_right_cancel (b := f 3)
        first | simpa [add_comm] using hs | simpa [add_comm] using hs.symm
      exact (by decide : (2 : Fin 6) ≠ 4) (hf he)
    | have he : f 3 = f 5 := by
        apply add_right_cancel (b := f 4)
        first | simpa [add_comm] using hs | simpa [add_comm] using hs.symm
      exact (by decide : (3 : Fin 6) ≠ 5) (hf he)



set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma state_10
    (hd : Function.Injective (fun x : G => 2 • x))
    (f : Fin 6 → G) (hf : Function.Injective f) (hn : (∀ g : Fin 6 → Fin 6, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    (h0 : ((5 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-6 : ℤ) • f 5) = 0)
    (h1 : ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) = 0)
    (h2 : ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) = 0)
    (h3 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = 0)
    : False := by
  have hc := collision (f ∘ (![0,2,4,3,1,5] : Fin 6 → Fin 6)) (hf.comp (by decide)) (hn (![0,2,4,3,1,5] : Fin 6 → Fin 6) (by decide))
  rcases hc with h | h | h | h | h | h | h | h | h
  · change f 0 + f 2 = f 4 + f 3 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 0 + f 2 - (f 4 + f 3)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((-1 : ℤ) • ((5 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-6 : ℤ) • f 5) + (-6 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (6 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (6 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (6 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h1, h2, h3, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)
  · change f 0 + f 2 = f 3 + f 1 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3) = -(f 0 + f 2 - (f 3 + f 1)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 5) = ((1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (-1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3)) := by abel
        _ = 0 := by simp only [h1, h2, hr, smul_zero, add_zero]
    have he : f 1 = f 5 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 6) ≠ 5) (hf he)
  · change f 0 + f 2 = f 1 + f 5 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 5) = -(f 0 + f 2 - (f 1 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((1 : ℤ) • ((5 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-6 : ℤ) • f 5) + (-2 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (-2 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)
  · change f 2 + f 4 = f 3 + f 1 at h
    have hr : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = -(f 2 + f 4 - (f 3 + f 1)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((1 : ℤ) • ((5 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-6 : ℤ) • f 5) + (-2 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (2 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (-2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-2 : ℤ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h1, h2, h3, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)
  · change f 2 + f 4 = f 1 + f 5 at h
    have hr : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = -(f 2 + f 4 - (f 1 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((5 : ℤ) • ((5 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-6 : ℤ) • f 5) + (-6 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (-6 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-6 : ℤ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, h3, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)
  · change f 2 + f 4 = f 5 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 2 + f 4 - (f 5 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 5) = ((1 : ℤ) • ((5 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-6 : ℤ) • f 5) + (-1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, h3, hr, smul_zero, add_zero]
    have he : f 1 = f 5 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 6) ≠ 5) (hf he)
  · change f 4 + f 3 = f 1 + f 5 at h
    have hr : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = -(f 4 + f 3 - (f 1 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((4 : ℤ) • ((5 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-6 : ℤ) • f 5) + (-6 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (-6 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-6 : ℤ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h2, h3, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)
  · change f 4 + f 3 = f 5 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 4 + f 3 - (f 5 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 2
      calc
        (2^2 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((-4 : ℤ) • ((5 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-6 : ℤ) • f 5) + (6 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (6 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-6 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h2, h3, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)
  · change f 3 + f 1 = f 5 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = (f 3 + f 1 - (f 5 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 3
      calc
        (2^3 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((-2 : ℤ) • ((5 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-6 : ℤ) • f 5) + (6 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (-6 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma state_14
    (hd : Function.Injective (fun x : G => 2 • x))
    (f : Fin 6 → G) (hf : Function.Injective f) (hn : (∀ g : Fin 6 → Fin 6, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    (h0 : ((4 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-5 : ℤ) • f 5) = 0)
    (h1 : ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) = 0)
    (h2 : ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) = 0)
    (h3 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = 0)
    : False := by
  have hc := collision (f ∘ (![0,2,3,1,5,4] : Fin 6 → Fin 6)) (hf.comp (by decide)) (hn (![0,2,3,1,5,4] : Fin 6 → Fin 6) (by decide))
  rcases hc with h | h | h | h | h | h | h | h | h
  · change f 0 + f 2 = f 3 + f 1 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3) = -(f 0 + f 2 - (f 3 + f 1)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 2
      calc
        (2^2 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((1 : ℤ) • ((4 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-5 : ℤ) • f 5) + (-5 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (5 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (-5 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)
  · change f 0 + f 2 = f 1 + f 5 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 5) = -(f 0 + f 2 - (f 1 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((3 : ℤ) • ((4 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-5 : ℤ) • f 5) + (-5 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (-5 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)
  · change f 0 + f 2 = f 5 + f 4 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 0 + f 2 - (f 5 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((-1 : ℤ) • ((4 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-5 : ℤ) • f 5) + (5 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (-5 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-5 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, h3, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)
  · change f 2 + f 3 = f 1 + f 5 at h
    have hr : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 5) = -(f 2 + f 3 - (f 1 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((-6 : ℤ) • ((4 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-5 : ℤ) • f 5) + (5 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (5 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (5 : ℤ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)
  · change f 2 + f 3 = f 5 + f 4 at h
    have hr : ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 2 + f 3 - (f 5 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 2
      calc
        (2^2 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((-4 : ℤ) • ((4 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-5 : ℤ) • f 5) + (5 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (5 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (-5 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-5 : ℤ) • ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, h2, h3, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)
  · change f 2 + f 3 = f 4 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 2 + f 3 - (f 4 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((-1 : ℤ) • ((4 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-5 : ℤ) • f 5) + (1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h1, h2, h3, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)
  · change f 3 + f 1 = f 5 + f 4 at h
    have hr : ((1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 3 + f 1 - (f 5 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h2, h3, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)
  · change f 3 + f 1 = f 4 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 3 + f 1 - (f 4 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = ((1 : ℤ) • ((4 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-5 : ℤ) • f 5) + (-1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h2, h3, hr, smul_zero, add_zero]
    have he : f 0 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 3) (hf he)
  · change f 1 + f 5 = f 4 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = (f 1 + f 5 - (f 4 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 2
      calc
        (2^2 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((1 : ℤ) • ((4 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-5 : ℤ) • f 5) + (-5 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-5 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h3, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma state_7
    (hd : Function.Injective (fun x : G => 2 • x))
    (f : Fin 6 → G) (hf : Function.Injective f) (hn : (∀ g : Fin 6 → Fin 6, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    (h0 : ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) = 0)
    (h1 : ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) = 0)
    (h2 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = 0)
    : False := by
  have hc := collision (f ∘ (![0,1,4,2,5,3] : Fin 6 → Fin 6)) (hf.comp (by decide)) (hn (![0,1,4,2,5,3] : Fin 6 → Fin 6) (by decide))
  rcases hc with h | h | h | h | h | h | h | h | h
  · change f 0 + f 1 = f 4 + f 2 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = (f 0 + f 1 - (f 4 + f 2)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((5 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-6 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((5 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-6 : ℤ) • f 5) = ((1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h2, hr, smul_zero, add_zero]
    have hc1 : ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) = ((1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, smul_zero]
    have hc2 : ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) = ((1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, smul_zero]
    have hc3 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h2, smul_zero]
    exact state_10 hd (f ∘ (![0,1,2,3,4,5] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![0,1,2,3,4,5] : Fin 6 → Fin 6) (by decide)) hc0 hc1 hc2 hc3
  · change f 0 + f 1 = f 2 + f 5 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 5) = (f 0 + f 1 - (f 2 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((4 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-5 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((4 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-5 : ℤ) • f 5) = ((1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have hc1 : ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) = ((1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, smul_zero]
    have hc2 : ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) = ((1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, smul_zero]
    have hc3 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h2, smul_zero]
    exact state_14 hd (f ∘ (![0,1,2,3,4,5] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![0,1,2,3,4,5] : Fin 6 → Fin 6) (by decide)) hc0 hc1 hc2 hc3
  · change f 0 + f 1 = f 5 + f 3 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = (f 0 + f 1 - (f 5 + f 3)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2) = ((-1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have he : f 1 = f 2 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 6) ≠ 2) (hf he)
  · change f 1 + f 4 = f 2 + f 5 at h
    have hr : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 1 + f 4 - (f 2 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3) = ((1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (-1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have he : f 1 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 6) ≠ 3) (hf he)
  · change f 1 + f 4 = f 5 + f 3 at h
    have hr : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 1 + f 4 - (f 5 + f 3)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (-2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, h2, hr, smul_zero, add_zero]
    have he : f 1 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 6) ≠ 4) (hf he)
  · change f 1 + f 4 = f 3 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4) = (f 1 + f 4 - (f 3 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 5) = ((1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h1, h2, hr, smul_zero, add_zero]
    have he : f 1 = f 5 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 6) ≠ 5) (hf he)
  · change f 4 + f 2 = f 5 + f 3 at h
    have hr : ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 4 + f 2 - (f 5 + f 3)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2) = ((2 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (-4 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (4 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-4 : ℤ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 2 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 2) (hf he)
  · change f 4 + f 2 = f 3 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4) = (f 4 + f 2 - (f 3 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = ((1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (-2 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 3) (hf he)
  · change f 2 + f 5 = f 3 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 5) = (f 2 + f 5 - (f 3 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2) = ((2 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-4 : ℤ) • f 5) + (-4 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (-4 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have he : f 0 = f 2 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 2) (hf he)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma state_21
    (hd : Function.Injective (fun x : G => 2 • x))
    (f : Fin 6 → G) (hf : Function.Injective f) (hn : (∀ g : Fin 6 → Fin 6, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    (h0 : ((3 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-3 : ℤ) • f 5) = 0)
    (h1 : ((2 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) = 0)
    (h2 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = 0)
    : False := by
  have hc := collision (f ∘ (![0,1,3,5,4,2] : Fin 6 → Fin 6)) (hf.comp (by decide)) (hn (![0,1,3,5,4,2] : Fin 6 → Fin 6) (by decide))
  rcases hc with h | h | h | h | h | h | h | h | h
  · change f 0 + f 1 = f 3 + f 5 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = (f 0 + f 1 - (f 3 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = ((2 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (-2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 4) (hf he)
  · change f 0 + f 1 = f 5 + f 4 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 0 + f 1 - (f 5 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = ((1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 3) (hf he)
  · change f 0 + f 1 = f 4 + f 2 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = (f 0 + f 1 - (f 4 + f 2)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = ((-2 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (2 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 4) (hf he)
  · change f 1 + f 3 = f 5 + f 4 at h
    have hr : ((1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 1 + f 3 - (f 5 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = ((1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 3) (hf he)
  · change f 1 + f 3 = f 4 + f 2 at h
    have hr : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 1 + f 3 - (f 4 + f 2)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = ((-1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have he : f 3 = f 5 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (3 : Fin 6) ≠ 5) (hf he)
  · change f 1 + f 3 = f 2 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3) = (f 1 + f 3 - (f 2 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3)) := by abel
        _ = 0 := by simp only [h1, h2, hr, smul_zero, add_zero]
    have he : f 1 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 6) ≠ 4) (hf he)
  · change f 3 + f 5 = f 4 + f 2 at h
    have hr : ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = -(f 3 + f 5 - (f 4 + f 2)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3) = ((1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-3 : ℤ) • f 5) + (-1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have he : f 1 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 6) ≠ 3) (hf he)
  · change f 3 + f 5 = f 2 + f 0 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = -(f 3 + f 5 - (f 2 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = ((2 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 4) (hf he)
  · change f 5 + f 4 = f 2 + f 0 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = -(f 5 + f 4 - (f 2 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = ((-1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, h2, hr, smul_zero, add_zero]
    have he : f 3 = f 5 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (3 : Fin 6) ≠ 5) (hf he)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma state_27
    (hd : Function.Injective (fun x : G => 2 • x))
    (f : Fin 6 → G) (hf : Function.Injective f) (hn : (∀ g : Fin 6 → Fin 6, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    (h0 : ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) = 0)
    (h1 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0)
    (h2 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = 0)
    : False := by
  have hc := collision (f ∘ (![0,1,2,3,5,4] : Fin 6 → Fin 6)) (hf.comp (by decide)) (hn (![0,1,2,3,5,4] : Fin 6 → Fin 6) (by decide))
  rcases hc with h | h | h | h | h | h | h | h | h
  · change f 0 + f 1 = f 2 + f 3 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = (f 0 + f 1 - (f 2 + f 3)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3)) := by abel
        _ = 0 := by simp only [h0, h2, hr, smul_zero, add_zero]
    have he : f 2 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (2 : Fin 6) ≠ 4) (hf he)
  · change f 0 + f 1 = f 3 + f 5 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = (f 0 + f 1 - (f 3 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = ((2 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 4) (hf he)
  · change f 0 + f 1 = f 5 + f 4 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 0 + f 1 - (f 5 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = ((-1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have he : f 2 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (2 : Fin 6) ≠ 4) (hf he)
  · change f 1 + f 2 = f 3 + f 5 at h
    have hr : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = (f 1 + f 2 - (f 3 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)
  · change f 1 + f 2 = f 5 + f 4 at h
    have hr : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 1 + f 2 - (f 5 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = ((1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 3) (hf he)
  · change f 1 + f 2 = f 4 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = (f 1 + f 2 - (f 4 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((-5 : ℤ) • f 0 + (4 : ℤ) • f 3 + (1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-5 : ℤ) • f 0 + (4 : ℤ) • f 3 + (1 : ℤ) • f 4) = ((-2 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (-2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (3 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (2 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have hc1 : ((-4 : ℤ) • f 0 + (1 : ℤ) • f 1 + (3 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-4 : ℤ) • f 0 + (1 : ℤ) • f 1 + (3 : ℤ) • f 3) = ((-1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (-2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (2 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have hc2 : ((-3 : ℤ) • f 0 + (2 : ℤ) • f 3 + (1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-3 : ℤ) • f 0 + (2 : ℤ) • f 3 + (1 : ℤ) • f 5) = ((-1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have hc3 : ((-2 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-2 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3) = ((-1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h2, hr, smul_zero, add_zero]
    exact state_14 hd (f ∘ (![3,4,1,5,2,0] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![3,4,1,5,2,0] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel) (by convert hc1 using 1; dsimp; abel) (by convert hc2 using 1; dsimp; abel) (by convert hc3 using 1; dsimp; abel)
  · change f 2 + f 3 = f 5 + f 4 at h
    have hr : ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 2 + f 3 - (f 5 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, h2, hr, smul_zero, add_zero]
    have he : f 2 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (2 : Fin 6) ≠ 4) (hf he)
  · change f 2 + f 3 = f 4 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 2 + f 3 - (f 4 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((4 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-5 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((4 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-5 : ℤ) • f 3) = ((1 : ℤ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (-2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-2 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have hc1 : ((3 : ℤ) • f 0 + (-4 : ℤ) • f 3 + (1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((3 : ℤ) • f 0 + (-4 : ℤ) • f 3 + (1 : ℤ) • f 4) = ((2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-2 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h1, h2, hr, smul_zero, add_zero]
    have hc2 : ((2 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-3 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-3 : ℤ) • f 3) = ((2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h1, h2, hr, smul_zero, add_zero]
    have hc3 : ((1 : ℤ) • f 0 + (-2 : ℤ) • f 3 + (1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-2 : ℤ) • f 3 + (1 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h1, h2, hr, smul_zero, add_zero]
    exact state_14 hd (f ∘ (![0,1,4,2,5,3] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![0,1,4,2,5,3] : Fin 6 → Fin 6) (by decide)) hc0 (by convert hc1 using 1; dsimp; abel) hc2 (by convert hc3 using 1; dsimp; abel)
  · change f 3 + f 5 = f 4 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = (f 3 + f 5 - (f 4 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, hr, smul_zero, add_zero]
    have he : f 2 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (2 : Fin 6) ≠ 4) (hf he)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma state_34
    (hd : Function.Injective (fun x : G => 2 • x))
    (f : Fin 6 → G) (hf : Function.Injective f) (hn : (∀ g : Fin 6 → Fin 6, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    (h0 : ((3 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-2 : ℤ) • f 3 + (-2 : ℤ) • f 5) = 0)
    (h1 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0)
    (h2 : ((-2 : ℤ) • f 0 + (1 : ℤ) • f 4 + (1 : ℤ) • f 5) = 0)
    : False := by
  have hc := collision (f ∘ (![0,1,5,3,2,4] : Fin 6 → Fin 6)) (hf.comp (by decide)) (hn (![0,1,5,3,2,4] : Fin 6 → Fin 6) (by decide))
  rcases hc with h | h | h | h | h | h | h | h | h
  · change f 0 + f 1 = f 5 + f 3 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = (f 0 + f 1 - (f 5 + f 3)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-2 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (-2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)
  · change f 0 + f 1 = f 3 + f 2 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = (f 0 + f 1 - (f 3 + f 2)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = ((-1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-2 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (-1 : ℤ) • ((-2 : ℤ) • f 0 + (1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 4) (hf he)
  · change f 0 + f 1 = f 2 + f 4 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = (f 0 + f 1 - (f 2 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((-2 : ℤ) • f 0 + (1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h1, h2, hr, smul_zero, add_zero]
    have he : f 1 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 6) ≠ 3) (hf he)
  · change f 1 + f 5 = f 3 + f 2 at h
    have hr : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 5) = (f 1 + f 5 - (f 3 + f 2)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = ((-1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-2 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (-2 : ℤ) • ((-2 : ℤ) • f 0 + (1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 4) (hf he)
  · change f 1 + f 5 = f 2 + f 4 at h
    have hr : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = (f 1 + f 5 - (f 2 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((4 : ℤ) • f 1 + (-5 : ℤ) • f 3 + (1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((4 : ℤ) • f 1 + (-5 : ℤ) • f 3 + (1 : ℤ) • f 5) = ((1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-2 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (3 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (3 : ℤ) • ((-2 : ℤ) • f 0 + (1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (3 : ℤ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have hc1 : ((1 : ℤ) • f 0 + (3 : ℤ) • f 1 + (-4 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (3 : ℤ) • f 1 + (-4 : ℤ) • f 3) = ((1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-2 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (2 : ℤ) • ((-2 : ℤ) • f 0 + (1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (2 : ℤ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have hc2 : ((2 : ℤ) • f 1 + (-3 : ℤ) • f 3 + (1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((2 : ℤ) • f 1 + (-3 : ℤ) • f 3 + (1 : ℤ) • f 4) = ((1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-2 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (2 : ℤ) • ((-2 : ℤ) • f 0 + (1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have hc3 : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-2 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-2 : ℤ) • f 3) = ((2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((-2 : ℤ) • f 0 + (1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, h2, hr, smul_zero, add_zero]
    exact state_14 hd (f ∘ (![1,5,0,4,2,3] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![1,5,0,4,2,3] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel) (by convert hc1 using 1; dsimp; abel) (by convert hc2 using 1; dsimp; abel) hc3
  · change f 1 + f 5 = f 4 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = (f 1 + f 5 - (f 4 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3) = ((1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-2 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((-2 : ℤ) • f 0 + (1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h2, hr, smul_zero, add_zero]
    have he : f 1 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 6) ≠ 3) (hf he)
  · change f 5 + f 3 = f 2 + f 4 at h
    have hr : ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = -(f 5 + f 3 - (f 2 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, hr, smul_zero, add_zero]
    have he : f 0 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 4) (hf he)
  · change f 5 + f 3 = f 4 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = (f 5 + f 3 - (f 4 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3) = ((1 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-2 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((-2 : ℤ) • f 0 + (1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h2, hr, smul_zero, add_zero]
    have he : f 1 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 6) ≠ 3) (hf he)
  · change f 3 + f 2 = f 4 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 3 + f 2 - (f 4 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((-2 : ℤ) • ((3 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-2 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (-2 : ℤ) • ((-2 : ℤ) • f 0 + (1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (-2 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma state_4
    (hd : Function.Injective (fun x : G => 2 • x))
    (f : Fin 6 → G) (hf : Function.Injective f) (hn : (∀ g : Fin 6 → Fin 6, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    (h0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0)
    (h1 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = 0)
    : False := by
  have hc := collision (f ∘ (![0,1,2,4,3,5] : Fin 6 → Fin 6)) (hf.comp (by decide)) (hn (![0,1,2,4,3,5] : Fin 6 → Fin 6) (by decide))
  rcases hc with h | h | h | h | h | h | h | h | h
  · change f 0 + f 1 = f 2 + f 4 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = (f 0 + f 1 - (f 2 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((-1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (3 : ℤ) • f 4 + (-3 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (3 : ℤ) • f 4 + (-3 : ℤ) • f 5) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have hc1 : ((-1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (2 : ℤ) • f 4 + (-2 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (2 : ℤ) • f 4 + (-2 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h1, hr, smul_zero, add_zero]
    have hc2 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, smul_zero]
    exact state_21 hd (f ∘ (![4,3,2,1,0,5] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![4,3,2,1,0,5] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel) (by convert hc1 using 1; dsimp; abel) (by convert hc2 using 1; dsimp; abel)
  · change f 0 + f 1 = f 4 + f 3 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 0 + f 1 - (f 4 + f 3)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-2 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h1, hr, smul_zero, add_zero]
    have hc1 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, smul_zero]
    have hc2 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, smul_zero]
    exact state_27 hd (f ∘ (![0,1,2,3,4,5] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![0,1,2,3,4,5] : Fin 6 → Fin 6) (by decide)) hc0 hc1 hc2
  · change f 0 + f 1 = f 3 + f 5 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = (f 0 + f 1 - (f 3 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have he : f 1 = f 2 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 6) ≠ 2) (hf he)
  · change f 1 + f 2 = f 4 + f 3 at h
    have hr : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 1 + f 2 - (f 4 + f 3)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 5) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have he : f 1 = f 5 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 6) ≠ 5) (hf he)
  · change f 1 + f 2 = f 3 + f 5 at h
    have hr : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = (f 1 + f 2 - (f 3 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)
  · change f 1 + f 2 = f 5 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 5) = (f 1 + f 2 - (f 5 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((3 : ℤ) • f 0 + (-2 : ℤ) • f 1 + (-2 : ℤ) • f 2 + (1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((3 : ℤ) • f 0 + (-2 : ℤ) • f 1 + (-2 : ℤ) • f 2 + (1 : ℤ) • f 4) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-2 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, hr, smul_zero, add_zero]
    have hc1 : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 5) = ((-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    have hc2 : ((-2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 3) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    exact state_34 hd (f ∘ (![0,4,5,2,3,1] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![0,4,5,2,3,1] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel) (by convert hc1 using 1; dsimp; abel) (by convert hc2 using 1; dsimp; abel)
  · change f 2 + f 4 = f 3 + f 5 at h
    have hr : ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 2 + f 4 - (f 3 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = ((2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (-2 : ℤ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have he : f 0 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 4) (hf he)
  · change f 2 + f 4 = f 5 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 2 + f 4 - (f 5 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((-4 : ℤ) • f 2 + (3 : ℤ) • f 3 + (1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-4 : ℤ) • f 2 + (3 : ℤ) • f 3 + (1 : ℤ) • f 4) = ((-3 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have hc1 : ((-3 : ℤ) • f 2 + (2 : ℤ) • f 3 + (1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-3 : ℤ) • f 2 + (2 : ℤ) • f 3 + (1 : ℤ) • f 5) = ((-2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have hc2 : ((1 : ℤ) • f 0 + (-2 : ℤ) • f 2 + (1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-2 : ℤ) • f 2 + (1 : ℤ) • f 3) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    exact state_7 hd (f ∘ (![3,1,4,5,0,2] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![3,1,4,5,0,2] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel) (by convert hc1 using 1; dsimp; abel) (by convert hc2 using 1; dsimp; abel)
  · change f 4 + f 3 = f 5 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 4 + f 3 - (f 5 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have he : f 0 = f 2 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 2) (hf he)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma state_44
    (hd : Function.Injective (fun x : G => 2 • x))
    (f : Fin 6 → G) (hf : Function.Injective f) (hn : (∀ g : Fin 6 → Fin 6, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    (h0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0)
    (h1 : ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-2 : ℤ) • f 5) = 0)
    (h2 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = 0)
    : False := by
  have hc := collision (f ∘ (![0,1,4,3,2,5] : Fin 6 → Fin 6)) (hf.comp (by decide)) (hn (![0,1,4,3,2,5] : Fin 6 → Fin 6) (by decide))
  rcases hc with h | h | h | h | h | h | h | h | h
  · change f 0 + f 1 = f 4 + f 3 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 0 + f 1 - (f 4 + f 3)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = ((-2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 4) (hf he)
  · change f 0 + f 1 = f 3 + f 2 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = (f 0 + f 1 - (f 3 + f 2)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3)) := by abel
        _ = 0 := by simp only [h1, h2, hr, smul_zero, add_zero]
    have he : f 1 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 6) ≠ 4) (hf he)
  · change f 0 + f 1 = f 2 + f 5 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 5) = (f 0 + f 1 - (f 2 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (-2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have he : f 1 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 6) ≠ 4) (hf he)
  · change f 1 + f 4 = f 3 + f 2 at h
    have hr : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4) = (f 1 + f 4 - (f 3 + f 2)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((-1 : ℤ) • ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h1, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)
  · change f 1 + f 4 = f 2 + f 5 at h
    have hr : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 1 + f 4 - (f 2 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 3) (hf he)
  · change f 1 + f 4 = f 5 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 1 + f 4 - (f 5 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((-6 : ℤ) • f 1 + (1 : ℤ) • f 2 + (5 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-6 : ℤ) • f 1 + (1 : ℤ) • f 2 + (5 : ℤ) • f 3) = ((-4 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-2 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, h2, hr, smul_zero, add_zero]
    have hc1 : ((-4 : ℤ) • f 1 + (3 : ℤ) • f 3 + (1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-4 : ℤ) • f 1 + (3 : ℤ) • f 3 + (1 : ℤ) • f 4) = ((-3 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h2, hr, smul_zero, add_zero]
    have hc2 : ((-3 : ℤ) • f 1 + (2 : ℤ) • f 3 + (1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-3 : ℤ) • f 1 + (2 : ℤ) • f 3 + (1 : ℤ) • f 5) = ((-2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h2, hr, smul_zero, add_zero]
    have hc3 : ((1 : ℤ) • f 0 + (-2 : ℤ) • f 1 + (1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-2 : ℤ) • f 1 + (1 : ℤ) • f 3) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h2, hr, smul_zero, add_zero]
    exact state_10 hd (f ∘ (![3,2,4,5,0,1] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![3,2,4,5,0,1] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel) (by convert hc1 using 1; dsimp; abel) (by convert hc2 using 1; dsimp; abel) (by convert hc3 using 1; dsimp; abel)
  · change f 4 + f 3 = f 2 + f 5 at h
    have hr : ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = -(f 4 + f 3 - (f 2 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h2, hr, smul_zero, add_zero]
    have he : f 1 = f 2 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 6) ≠ 2) (hf he)
  · change f 4 + f 3 = f 5 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 4 + f 3 - (f 5 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 1 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 1) (hf he)
  · change f 3 + f 2 = f 5 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = (f 3 + f 2 - (f 5 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = ((2 : ℤ) • ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-2 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) + (-2 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, h2, hr, smul_zero, add_zero]
    have he : f 0 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 4) (hf he)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma state_38
    (hd : Function.Injective (fun x : G => 2 • x))
    (f : Fin 6 → G) (hf : Function.Injective f) (hn : (∀ g : Fin 6 → Fin 6, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    (h0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-2 : ℤ) • f 4 + (1 : ℤ) • f 5) = 0)
    (h1 : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0)
    : False := by
  have hc := collision (f ∘ (![0,1,3,4,5,2] : Fin 6 → Fin 6)) (hf.comp (by decide)) (hn (![0,1,3,4,5,2] : Fin 6 → Fin 6) (by decide))
  rcases hc with h | h | h | h | h | h | h | h | h
  · change f 0 + f 1 = f 3 + f 4 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 0 + f 1 - (f 3 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 5) = ((1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h1, hr, smul_zero, add_zero]
    have he : f 1 = f 5 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 6) ≠ 5) (hf he)
  · change f 0 + f 1 = f 4 + f 5 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 0 + f 1 - (f 4 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    have hc1 : ((1 : ℤ) • f 2 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 2 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-2 : ℤ) • f 4 + (1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have hc2 : ((1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (-2 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (-2 : ℤ) • f 5) = ((1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, hr, smul_zero, add_zero]
    exact state_44 hd (f ∘ (![1,0,2,4,3,5] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![1,0,2,4,3,5] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel) hc1 hc2
  · change f 0 + f 1 = f 5 + f 2 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 5) = (f 0 + f 1 - (f 5 + f 2)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-2 : ℤ) • f 4 + (1 : ℤ) • f 5) + (-2 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have he : f 0 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 3) (hf he)
  · change f 1 + f 3 = f 4 + f 5 at h
    have hr : ((1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 1 + f 3 - (f 4 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 2 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 5) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-2 : ℤ) • f 4 + (1 : ℤ) • f 5) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have he : f 2 = f 5 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (2 : Fin 6) ≠ 5) (hf he)
  · change f 1 + f 3 = f 5 + f 2 at h
    have hr : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = (f 1 + f 3 - (f 5 + f 2)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-2 : ℤ) • f 4 + (1 : ℤ) • f 5) + (-2 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have he : f 0 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 3) (hf he)
  · change f 1 + f 3 = f 2 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3) = (f 1 + f 3 - (f 2 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-2 : ℤ) • f 4 + (1 : ℤ) • f 5) + (1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have he : f 0 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 4) (hf he)
  · change f 3 + f 4 = f 5 + f 2 at h
    have hr : ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = -(f 3 + f 4 - (f 5 + f 2)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2) = ((-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, hr, smul_zero, add_zero]
    have he : f 0 = f 2 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 2) (hf he)
  · change f 3 + f 4 = f 2 + f 0 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = -(f 3 + f 4 - (f 2 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 2 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 5) = ((1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h1, hr, smul_zero, add_zero]
    have he : f 2 = f 5 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (2 : Fin 6) ≠ 5) (hf he)
  · change f 4 + f 5 = f 2 + f 0 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = -(f 4 + f 5 - (f 2 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1 + (3 : ℤ) • f 2 + (-3 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1 + (3 : ℤ) • f 2 + (-3 : ℤ) • f 5) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-2 : ℤ) • f 4 + (1 : ℤ) • f 5) + (2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have hc1 : ((-1 : ℤ) • f 1 + (2 : ℤ) • f 2 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-1 : ℤ) • f 1 + (2 : ℤ) • f 2 + (1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-2 : ℤ) • f 4 + (1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have hc2 : ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-2 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-2 : ℤ) • f 5) = ((1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, hr, smul_zero, add_zero]
    exact state_21 hd (f ∘ (![2,0,4,1,3,5] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![2,0,4,1,3,5] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel) (by convert hc1 using 1; dsimp; abel) hc2

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma state_51
    (hd : Function.Injective (fun x : G => 2 • x))
    (f : Fin 6 → G) (hf : Function.Injective f) (hn : (∀ g : Fin 6 → Fin 6, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    (h0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0)
    (h1 : ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = 0)
    : False := by
  have hc := collision (f ∘ (![0,1,2,3,5,4] : Fin 6 → Fin 6)) (hf.comp (by decide)) (hn (![0,1,2,3,5,4] : Fin 6 → Fin 6) (by decide))
  rcases hc with h | h | h | h | h | h | h | h | h
  · change f 0 + f 1 = f 2 + f 3 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = (f 0 + f 1 - (f 2 + f 3)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) + (-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have he : f 2 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (2 : Fin 6) ≠ 4) (hf he)
  · change f 0 + f 1 = f 3 + f 5 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = (f 0 + f 1 - (f 3 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) + (1 : ℤ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have he : f 2 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (2 : Fin 6) ≠ 3) (hf he)
  · change f 0 + f 1 = f 5 + f 4 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 0 + f 1 - (f 5 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) + (1 : ℤ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have he : f 2 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (2 : Fin 6) ≠ 4) (hf he)
  · change f 1 + f 2 = f 3 + f 5 at h
    have hr : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = (f 1 + f 2 - (f 3 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-2 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-2 : ℤ) • f 2 + (-1 : ℤ) • f 4) = ((2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) + (-1 : ℤ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have hc1 : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) + (-1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have hc2 : ((1 : ℤ) • f 0 + (-2 : ℤ) • f 2 + (1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-2 : ℤ) • f 2 + (1 : ℤ) • f 3) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) + (-1 : ℤ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    exact state_27 hd (f ∘ (![0,1,5,4,3,2] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![0,1,5,4,3,2] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel) (by convert hc1 using 1; dsimp; abel) (by convert hc2 using 1; dsimp; abel)
  · change f 1 + f 2 = f 5 + f 4 at h
    have hr : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 1 + f 2 - (f 5 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-2 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-2 : ℤ) • f 2 + (-1 : ℤ) • f 3) = ((2 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) + (-1 : ℤ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have hc1 : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) + (-1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have hc2 : ((1 : ℤ) • f 0 + (-2 : ℤ) • f 2 + (1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-2 : ℤ) • f 2 + (1 : ℤ) • f 4) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) + (-1 : ℤ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    exact state_27 hd (f ∘ (![0,1,5,3,4,2] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![0,1,5,3,4,2] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel) (by convert hc1 using 1; dsimp; abel) (by convert hc2 using 1; dsimp; abel)
  · change f 1 + f 2 = f 4 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = (f 1 + f 2 - (f 4 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((-2 : ℤ) • f 0 + (2 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-2 : ℤ) • f 0 + (2 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) + (1 : ℤ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, h1, hr, smul_zero, add_zero]
    have hc1 : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    have hc2 : ((-2 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-2 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) + (1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    exact state_27 hd (f ∘ (![2,5,1,4,3,0] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![2,5,1,4,3,0] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel) (by convert hc1 using 1; dsimp; abel) (by convert hc2 using 1; dsimp; abel)
  · change f 2 + f 3 = f 5 + f 4 at h
    have hr : ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 2 + f 3 - (f 5 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, hr, smul_zero, add_zero]
    have he : f 2 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (2 : Fin 6) ≠ 4) (hf he)
  · change f 2 + f 3 = f 4 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 2 + f 3 - (f 4 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-2 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-2 : ℤ) • f 3) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have hc1 : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4) = ((-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    have hc2 : ((1 : ℤ) • f 0 + (-2 : ℤ) • f 3 + (1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-2 : ℤ) • f 3 + (1 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h1, hr, smul_zero, add_zero]
    exact state_27 hd (f ∘ (![0,1,4,2,5,3] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![0,1,4,2,5,3] : Fin 6 → Fin 6) (by decide)) hc0 (by convert hc1 using 1; dsimp; abel) (by convert hc2 using 1; dsimp; abel)
  · change f 3 + f 5 = f 4 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = (f 3 + f 5 - (f 4 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-2 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((2 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-2 : ℤ) • f 3 + (-1 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have hc1 : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = ((-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    have hc2 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-2 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (-2 : ℤ) • f 3) = ((1 : ℤ) • ((1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h1, hr, smul_zero, add_zero]
    exact state_27 hd (f ∘ (![0,1,4,5,2,3] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![0,1,4,5,2,3] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel) (by convert hc1 using 1; dsimp; abel) hc2

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma state_1
    (hd : Function.Injective (fun x : G => 2 • x))
    (f : Fin 6 → G) (hf : Function.Injective f) (hn : (∀ g : Fin 6 → Fin 6, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    (h0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0)
    : False := by
  have hc := collision (f ∘ (![0,1,2,3,4,5] : Fin 6 → Fin 6)) (hf.comp (by decide)) (hn (![0,1,2,3,4,5] : Fin 6 → Fin 6) (by decide))
  rcases hc with h | h | h | h | h | h | h | h | h
  · change f 0 + f 1 = f 2 + f 3 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = (f 0 + f 1 - (f 2 + f 3)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-2 : ℤ) • f 3 + (1 : ℤ) • f 4 + (1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-2 : ℤ) • f 3 + (1 : ℤ) • f 4 + (1 : ℤ) • f 5) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have hc1 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, smul_zero]
    exact state_38 hd (f ∘ (![4,1,2,0,3,5] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![4,1,2,0,3,5] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel) (by convert hc1 using 1; dsimp; abel)
  · change f 0 + f 1 = f 3 + f 4 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 0 + f 1 - (f 3 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    have hc1 : ((1 : ℤ) • f 1 + (-2 : ℤ) • f 3 + (1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-2 : ℤ) • f 3 + (1 : ℤ) • f 5) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    exact state_4 hd (f ∘ (![1,2,0,4,5,3] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![1,2,0,4,5,3] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel) (by convert hc1 using 1; dsimp; abel)
  · change f 0 + f 1 = f 4 + f 5 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 0 + f 1 - (f 4 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (-1 : ℤ) • f 3) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have he : f 1 = f 3 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (1 : Fin 6) ≠ 3) (hf he)
  · change f 1 + f 2 = f 3 + f 4 at h
    have hr : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 1 + f 2 - (f 3 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-2 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-2 : ℤ) • f 4 + (-1 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have hc1 : ((-1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4) = ((-1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_38 hd (f ∘ (![1,0,5,3,4,2] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![1,0,5,3,4,2] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel) (by convert hc1 using 1; dsimp; abel)
  · change f 1 + f 2 = f 4 + f 5 at h
    have hr : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 1 + f 2 - (f 4 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, smul_zero]
    have hc1 : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_51 hd (f ∘ (![0,3,1,4,5,2] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![0,3,1,4,5,2] : Fin 6 → Fin 6) (by decide)) hc0 (by convert hc1 using 1; dsimp; abel)
  · change f 1 + f 2 = f 5 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 5) = (f 1 + f 2 - (f 5 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-2 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have hc1 : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 5) = ((-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_38 hd (f ∘ (![1,3,4,0,5,2] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![1,3,4,0,5,2] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel) (by convert hc1 using 1; dsimp; abel)
  · change f 2 + f 3 = f 4 + f 5 at h
    have hr : ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 2 + f 3 - (f 4 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) + (-1 : ℤ) • ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have he : f 0 = f 2 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 2) (hf he)
  · change f 2 + f 3 = f 5 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = (f 2 + f 3 - (f 5 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = ((1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    have hc1 : ((-2 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((-2 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 4) = ((-1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) + (1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    exact state_4 hd (f ∘ (![2,1,3,5,4,0] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![2,1,3,5,4,0] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel) (by convert hc1 using 1; dsimp; abel)
  · change f 3 + f 4 = f 5 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 3 + f 4 - (f 5 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hz : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 1
      calc
        (2^1 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) + (-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [h0, hr, smul_zero, add_zero]
    have he : f 0 = f 4 := sub_eq_zero.mp (by simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz)
    exact (by decide : (0 : Fin 6) ≠ 4) (hf he)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma state_0
    (hd : Function.Injective (fun x : G => 2 • x))
    (f : Fin 6 → G) (hf : Function.Injective f) (hn : (∀ g : Fin 6 → Fin 6, Function.Injective g →
      ¬ Function.Injective (fun i => f (g i) + f (g (i+1)))))
    : False := by
  have hc := collision (f ∘ (![0,1,2,3,4,5] : Fin 6 → Fin 6)) (hf.comp (by decide)) (hn (![0,1,2,3,4,5] : Fin 6 → Fin 6) (by decide))
  rcases hc with h | h | h | h | h | h | h | h | h
  · change f 0 + f 1 = f 2 + f 3 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = (f 0 + f 1 - (f 2 + f 3)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_1 hd (f ∘ (![0,4,5,1,2,3] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![0,4,5,1,2,3] : Fin 6 → Fin 6) (by decide)) hc0
  · change f 0 + f 1 = f 3 + f 4 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 0 + f 1 - (f 3 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_1 hd (f ∘ (![0,2,5,1,3,4] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![0,2,5,1,3,4] : Fin 6 → Fin 6) (by decide)) hc0
  · change f 0 + f 1 = f 4 + f 5 at h
    have hr : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 0 + f 1 - (f 4 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_1 hd (f ∘ (![0,2,3,1,4,5] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![0,2,3,1,4,5] : Fin 6 → Fin 6) (by decide)) hc0
  · change f 1 + f 2 = f 3 + f 4 at h
    have hr : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = (f 1 + f 2 - (f 3 + f 4)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4) = ((1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_1 hd (f ∘ (![1,0,5,2,3,4] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![1,0,5,2,3,4] : Fin 6 → Fin 6) (by decide)) hc0
  · change f 1 + f 2 = f 4 + f 5 at h
    have hr : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 1 + f 2 - (f 4 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_1 hd (f ∘ (![1,0,3,2,4,5] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![1,0,3,2,4,5] : Fin 6 → Fin 6) (by decide)) hc0
  · change f 1 + f 2 = f 5 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 5) = (f 1 + f 2 - (f 5 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 1 + (-1 : ℤ) • f 2 + (1 : ℤ) • f 5) = ((-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 1 + (1 : ℤ) • f 2 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_1 hd (f ∘ (![0,3,4,5,1,2] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![0,3,4,5,1,2] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel)
  · change f 2 + f 3 = f 4 + f 5 at h
    have hr : ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 2 + f 3 - (f 4 + f 5)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = ((1 : ℤ) • ((1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_1 hd (f ∘ (![2,0,1,3,4,5] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![2,0,1,3,4,5] : Fin 6 → Fin 6) (by decide)) hc0
  · change f 2 + f 3 = f 5 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 5) = (f 2 + f 3 - (f 5 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 2 + (-1 : ℤ) • f 3 + (1 : ℤ) • f 5) = ((-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 2 + (1 : ℤ) • f 3 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_1 hd (f ∘ (![0,1,4,5,2,3] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![0,1,4,5,2,3] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel)
  · change f 3 + f 4 = f 5 + f 0 at h
    have hr : ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = 0 := by
      calc
        ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5) = (f 3 + f 4 - (f 5 + f 0)) := by abel
        _ = 0 := by rw [h]; simp
    have hc0 : ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = 0 := by
      apply cancel_pow_two hd 0
      calc
        (2^0 : ℕ) • ((1 : ℤ) • f 0 + (-1 : ℤ) • f 3 + (-1 : ℤ) • f 4 + (1 : ℤ) • f 5) = ((-1 : ℤ) • ((-1 : ℤ) • f 0 + (1 : ℤ) • f 3 + (1 : ℤ) • f 4 + (-1 : ℤ) • f 5)) := by abel
        _ = 0 := by simp only [hr, smul_zero]
    exact state_1 hd (f ∘ (![0,1,2,5,3,4] : Fin 6 → Fin 6)) (hf.comp (by decide)) (noRainbow_comp hn (![0,1,2,5,3,4] : Fin 6 → Fin 6) (by decide)) (by convert hc0 using 1; dsimp; abel)

/- Six labelled distinct elements admit a rainbow cycle when doubling is injective. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem labels_six (h2 : Function.Injective (fun x : G => 2 • x))
    (f : Fin 6 → G) (hf : Function.Injective f) :
    ∃ e : Equiv.Perm (Fin 6),
      Function.Injective (fun i => f (e i) + f (e (finRotate 6 i))) := by
  classical
  by_contra hn
  apply state_0 h2 f hf
  intro g hg hs
  let e : Equiv.Perm (Fin 6) := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hg, rfl⟩)
  apply hn
  refine ⟨e, ?_⟩
  change Function.Injective (fun i => f (g i) + f (g (finRotate 6 i)))
  simpa only [finRotate_apply] using hs

/- Sun's adjacent-sums conjecture for every six-element subset of a finite
abelian group of odd order. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem six (G : Type*) [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (A : Finset G) (hA : A.card = 6) :
    ∃ f : Fin A.card ≃ A,
      Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  classical
  have hcop : (Nat.card G).Coprime 2 := by
    simpa only [Nat.card_eq_fintype_card] using hodd.coprime_two_right
  have h2 : Function.Injective (fun x : G => 2 • x) :=
    (Nat.Coprime.nsmul_right_bijective (G := G) hcop).injective
  let a : Fin 6 ≃ A := (Finset.equivFinOfCardEq hA).symm
  obtain ⟨e, he⟩ := labels_six h2 (fun i => (a i : G))
    (Subtype.val_injective.comp a.injective)
  rw [hA]
  exact ⟨e.trans a, he⟩
end SunRainbowBasesSix

namespace SunRainbowBases

/-- Sun's adjacent-sums conclusion for all subset cardinalities from three to six. -/
theorem small_card (G : Type*) [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (A : Finset G)
    (hlo : 2 < A.card) (hhi : A.card ≤ 6) :
    ∃ f : Fin A.card ≃ A,
      Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  have hcard : A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 := by omega
  rcases hcard with h | h | h | h
  · exact SunRainbowBasesThree.case_card G hodd A h
  · exact SunRainbowBasesFour.case_card G hodd A h
  · exact SunRainbowBasesFive.case_card G hodd A h
  · exact SunRainbowBasesSix.six G hodd A h
end SunRainbowBases


namespace OMA.R_mo_363834_R2

variable {G : Type*} [AddCommGroup G]

lemma rotate_val {m : ℕ} (i : Fin m) :
    (finRotate m i).val = if i.val + 1 < m then i.val + 1 else 0 := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    simp only [coe_finRotate, Fin.ext_iff, Fin.val_last]
    split_ifs <;> omega

lemma cons_edge_zero {n : ℕ} (x : G) (f : Fin (n+1) → G) :
    (Fin.cons x f : _ → G) 0 + (Fin.cons x f : _ → G) (finRotate (n+2) 0) = x + f 0 := by
  simp []

lemma cons_edge_succ {n : ℕ} (x : G) (f : Fin (n+1) → G) (i : Fin (n+1)) :
    (Fin.cons x f : _ → G) i.succ + (Fin.cons x f : _ → G) (finRotate (n+2) i.succ) =
      if i = Fin.last n then f i + x else f i + f (finRotate (n+1) i) := by
  by_cases hi : i = Fin.last n
  · subst i
    simp []
  · have hrot : finRotate (n+2) i.succ = (finRotate (n+1) i).succ := by
      apply Fin.ext
      simp only [rotate_val, Fin.val_succ]
      have hi' : i.val ≠ n := fun h => hi (Fin.ext h)
      split_ifs <;> omega
    simp [hrot, hi]

/-- Insert a new first vertex when both new boundary sums avoid all old sums. -/
lemma head_splice {m : ℕ} (hm : 3 ≤ m) (f : Fin m → G)
    (hf : Function.Injective f) (hr : Function.Injective (fun i => f i + f (finRotate _ i))) (x : G)
    (hhead : ∀ j, x + f ⟨0, by omega⟩ ≠ f j + f (finRotate m j))
    (htail : ∀ j, x + f ((finRotate m).symm ⟨0, by omega⟩) ≠
      f j + f (finRotate m j)) : Function.Injective (fun i => (Fin.cons x f : _ → G) i + (Fin.cons x f : _ → G) (finRotate _ i)) := by
  cases m with
  | zero => omega
  | succ n =>
    have hlast : (finRotate (n+1)).symm 0 = Fin.last n := by
      apply (finRotate (n+1)).injective
      simp only [Equiv.apply_symm_apply, finRotate_last]
    simp only [Fin.mk_zero, hlast] at hhead htail
    have h0 : (0 : Fin (n+1)) ≠ Fin.last n := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_last] at this
      omega
    have hzero : ∀ j : Fin (n+1),
        (Fin.cons x f : _ → G) 0 + (Fin.cons x f : _ → G) (finRotate (n+2) 0) ≠
        (Fin.cons x f : _ → G) j.succ + (Fin.cons x f : _ → G) (finRotate (n+2) j.succ) := by
      intro j h
      rw [cons_edge_zero, cons_edge_succ] at h
      split_ifs at h with hj
      · subst j
        have heq : f 0 = f (Fin.last n) := add_left_cancel (by
          simpa only [add_comm] using h : x + f 0 = x + f (Fin.last n))
        exact h0 (hf heq)
      · exact hhead j h
    intro i j h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact False.elim (hzero j h)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim (hzero i h.symm)
      | succ j =>
        apply congrArg Fin.succ
        dsimp only at h
        rw [cons_edge_succ, cons_edge_succ] at h
        by_cases hi : i = Fin.last n
        · by_cases hj : j = Fin.last n
          · exact hi.trans hj.symm
          · rw [if_pos hi, if_neg hj] at h
            exact False.elim (htail j (by simpa only [hi, add_comm] using h))
        · by_cases hj : j = Fin.last n
          · rw [if_neg hi, if_pos hj] at h
            exact False.elim (htail i (by simpa only [hj, add_comm] using h.symm))
          · rw [if_neg hi, if_neg hj] at h
            exact hr h

/-- A single-vertex insertion, stated first for an injective indexed cycle. -/
theorem insert_labels {m : ℕ} (hm : 3 ≤ m) (f : Fin m → G)
    (hf : Function.Injective f) (hr : Function.Injective (fun i => f i + f (finRotate _ i))) (x : G) (hx : x ∉ Set.range f)
    (i : Fin m)
    (hi : ∀ j, x + f i ≠ f j + f (finRotate m j))
    (hinext : ∀ j, x + f (finRotate m i) ≠ f j + f (finRotate m j)) :
    ∃ g : Fin (m+1) → G, Function.Injective g ∧
      Set.range g = insert x (Set.range f) ∧ Function.Injective (fun i => g i + g (finRotate _ i)) := by
  let : NeZero m := ⟨by omega⟩
  let q : Equiv.Perm (Fin m) := Equiv.addRight (finRotate m i)
  have hq (j : Fin m) : q (finRotate m j) = finRotate m (q j) := by
    change finRotate m j + finRotate m i = finRotate m (j + finRotate m i)
    simp only [finRotate_apply]
    abel
  have hz : (⟨0, by omega⟩ : Fin m) = 0 := by apply Fin.ext; simp
  have hq0 : q ⟨0, by omega⟩ = finRotate m i := by rw [hz]; simp [q]
  have hqt : q ((finRotate m).symm ⟨0, by omega⟩) = i := by
    rw [hz]
    change (finRotate m).symm 0 + finRotate m i = i
    simp only [finRotate_symm_apply, finRotate_apply]
    abel
  let b : Fin m → G := fun j => f (q j)
  have hb : Function.Injective b := hf.comp q.injective
  have hbr : Function.Injective (fun i => b i + b (finRotate _ i)) := by
    intro a c hac
    apply q.injective
    apply hr
    simpa only [b, hq] using hac
  have hbx : x ∉ Set.range b := by
    rintro ⟨j, hj⟩
    exact hx ⟨q j, hj⟩
  refine ⟨Fin.cons x b, Fin.cons_injective_of_injective hbx hb, ?_, ?_⟩
  · rw [Fin.range_cons]
    congr 1
    exact q.surjective.range_comp f
  · apply head_splice hm b hb hbr x
    · intro j
      simpa only [b, hq0, hq] using hinext (q j)
    · intro j
      simpa only [b, hqt, hq] using hi (q j)

/-- If fewer than half the positions are bad, two consecutive positions are good. -/
theorem good_neighbors {m : ℕ} (bad : Finset (Fin m)) (hsmall : 2 * bad.card < m) :
    ∃ i : Fin m, i ∉ bad ∧ finRotate m i ∉ bad := by
  classical
  by_contra h
  push Not at h
  have hmap : Set.MapsTo (finRotate m) (badᶜ : Finset (Fin m)) bad := by
    intro i hi
    exact h i (by simpa only [Finset.mem_coe, Finset.mem_compl] using hi)
  have hle : badᶜ.card ≤ bad.card :=
    Finset.card_le_card_of_injOn (finRotate m) hmap (finRotate m).injective.injOn
  have htotal : badᶜ.card + bad.card = m := by
    simp
  omega

lemma order_of_labels [DecidableEq G] (B : Finset G) (x : G) (hx : x ∉ B)
    (g : Fin (B.card+1) → G) (hg : Function.Injective g)
    (hgr : Set.range g = insert x (B : Set G)) (hr : Function.Injective (fun i => g i + g (finRotate _ i))) :
    ∃ e : Fin (insert x B).card ≃ ↥(insert x B : Finset G),
      Function.Injective (fun i => (e i : G) + (e (finRotate _ i) : G)) := by
  classical
  have hgr' : Set.range g = (insert x B : Finset G) := by
    simpa only [Finset.coe_insert] using hgr
  let e : Fin (B.card+1) → ↥(insert x B : Finset G) := fun i => ⟨g i, by
    change g i ∈ (↑(insert x B) : Set G)
    rw [← hgr']
    exact ⟨i, rfl⟩⟩
  have he : Function.Bijective e := by
    constructor
    · intro i j h
      exact hg (congrArg Subtype.val h)
    · intro a
      have ha : (a : G) ∈ Set.range g := by rw [hgr']; exact a.property
      obtain ⟨i, hi⟩ := ha
      exact ⟨i, Subtype.ext hi⟩
  rw [Finset.card_insert_of_notMem hx]
  exact ⟨Equiv.ofBijective e he, hr⟩

/-- Splice `x` into the specified edge of a rainbow order on `B`. -/
theorem insert_vertex [DecidableEq G] (B : Finset G) (hm : 3 ≤ B.card)
    (f : Fin B.card ≃ B) (hr : Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)))
    (x : G) (hx : x ∉ B) (i : Fin B.card)
    (hi : ∀ j, x + (f i : G) ≠ (f j : G) + (f (finRotate _ j) : G))
    (hinext : ∀ j, x + (f (finRotate _ i) : G) ≠
      (f j : G) + (f (finRotate _ j) : G)) :
    ∃ e : Fin (insert x B).card ≃ ↥(insert x B : Finset G),
      Function.Injective (fun i => (e i : G) + (e (finRotate _ i) : G)) := by
  have hfr : Set.range (fun i => (f i : G)) = (B : Set G) := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact (f j).property
    · intro hy
      obtain ⟨j, hj⟩ := f.surjective ⟨y, hy⟩
      exact ⟨j, congrArg Subtype.val hj⟩
  obtain ⟨g, hg, hgr, hrg⟩ := insert_labels hm (fun i => (f i : G))
    (Subtype.val_injective.comp f.injective) hr x (by rwa [hfr]) i hi hinext
  apply order_of_labels B x hx g hg _ hrg
  simpa only [hfr] using hgr

lemma rotate_ne_self {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : i ≠ finRotate m i := by
  intro h
  have hv := congrArg Fin.val h
  rw [rotate_val] at hv
  split_ifs at hv <;> omega

/-- The increasing rational order admits the odd-up/even-down circular order. -/
lemma sorted_order {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℚ) (hf : StrictMono f) :
    ∃ p : Equiv.Perm (Fin n),
      Function.Injective (fun i => f (p i) + f (p (finRotate n i))) := by
  let zig : Fin n → Fin n := fun i =>
    ⟨if 2 * i.val < n then 2 * i.val else 2 * (n - i.val) - 1, by
      split_ifs <;> omega⟩
  let left : Fin n → Fin n := fun i =>
    ⟨if i.val = 0 then 0 else i.val - 1, by split_ifs <;> omega⟩
  let right : Fin n → Fin n := fun i =>
    ⟨if i.val + 1 = n then n - 1 else i.val + 1, by split_ifs <;> omega⟩
  let same : Fin n → Fin n → Fin n → Fin n → Prop :=
    fun a b c d => (a = c ∧ b = d) ∨ (a = d ∧ b = c)
  have hinj : Function.Injective zig := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp [zig] at hv
    split_ifs at hv <;> omega
  have hsymm {a b c d : Fin n} (h : same a b c d) : same c d a b := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have htrans {a b c d e g : Fin n} (h : same a b c d) (h' : same c d e g) :
      same a b e g := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  have hedge (i : Fin n) :
      ∃ k : Fin n, same (zig i) (zig (finRotate n i)) (left k) (right k) := by
    have hrot := rotate_val i
    by_cases h0 : 2 * i.val + 2 < n
    · refine ⟨⟨2 * i.val + 1, by omega⟩, Or.inl ⟨?_, ?_⟩⟩ <;>
        apply Fin.ext <;> dsimp [zig, left, right] <;>
        (try simp only [hrot]) <;> split_ifs <;> omega
    · by_cases h1 : 2 * i.val < n
      · by_cases htop : 2 * i.val + 1 = n
        · refine ⟨⟨n - 1, by omega⟩, Or.inr ⟨?_, ?_⟩⟩ <;>
            apply Fin.ext <;> dsimp [zig, left, right] <;>
            (try simp only [hrot]) <;> split_ifs <;> omega
        · refine ⟨⟨n - 1, by omega⟩, Or.inl ⟨?_, ?_⟩⟩ <;>
            apply Fin.ext <;> dsimp [zig, left, right] <;>
            (try simp only [hrot]) <;> split_ifs <;> omega
      · by_cases h2 : i.val + 1 < n
        · refine ⟨⟨2 * (n - i.val) - 2, by omega⟩, Or.inr ⟨?_, ?_⟩⟩ <;>
            apply Fin.ext <;> dsimp [zig, left, right] <;>
            (try simp only [hrot]) <;> split_ifs <;> omega
        · refine ⟨⟨0, by omega⟩, Or.inr ⟨?_, ?_⟩⟩ <;>
            apply Fin.ext <;> dsimp [zig, left, right] <;>
            (try simp only [hrot]) <;> split_ifs <;> omega
  have hrotinj {i j : Fin n} (h : same i (finRotate n i) j (finRotate n j)) : i = j := by
    rcases h with ⟨h, _⟩ | ⟨h1, h2⟩
    · exact h
    · have hv1 := congrArg Fin.val h1
      have hv2 := congrArg Fin.val h2
      rw [rotate_val] at hv1 hv2
      apply Fin.ext
      split_ifs at hv1 hv2 <;> omega
  have hmono : StrictMono (fun i => f (left i) + f (right i)) := by
    intro i j hij
    have hle : left i ≤ left j ∧ right i ≤ right j := by
      simp only [Fin.le_def]
      dsimp [left, right]
      split_ifs <;> omega
    have hlt : left i < left j ∨ right i < right j := by
      simp only [Fin.lt_def]
      dsimp [left, right]
      split_ifs <;> omega
    rcases hlt with h | h
    · exact add_lt_add_of_lt_of_le (hf h) (hf.monotone hle.2)
    · exact add_lt_add_of_le_of_lt (hf.monotone hle.1) (hf h)
  have hsum {a b c d : Fin n} (h : same a b c d) : f a + f b = f c + f d := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact add_comm _ _
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective zig
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  refine ⟨p, ?_⟩
  intro i j hs
  obtain ⟨k, hk⟩ := hedge i
  obtain ⟨l, hl⟩ := hedge j
  have hkl : k = l := hmono.injective ((hsum hk).symm.trans (hs.trans (hsum hl)))
  subst l
  have he := htrans hk (hsymm hl)
  apply hrotinj
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hinj h1, hinj h2⟩
  · exact Or.inr ⟨hinj h1, hinj h2⟩

lemma transfer_sum (A : Finset G) (label : A → ℚ)
    (hsum : ∀ a b c d : A,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (a : G) + b = (c : G) + d → label a + label b = label c + label d)
    (a b c d : A) (hab : a ≠ b) (hcd : c ≠ d)
    (heq : (a : G) + b = (c : G) + d) : label a + label b = label c + label d := by
  by_cases hac : a = c
  · subst c
    have hbd : b = d := Subtype.ext (add_left_cancel heq)
    subst d
    rfl
  by_cases had : a = d
  · subst d
    have hbc : b = c := Subtype.ext (add_left_cancel
      (by simpa [add_comm] using heq : (a : G) + b = (a : G) + c))
    subst c
    exact add_comm _ _
  by_cases hbc : b = c
  · subst c
    have had : a = d := Subtype.ext (add_right_cancel
      (by simpa [add_comm] using heq : (a : G) + b = (d : G) + b))
    subst d
    exact add_comm _ _
  by_cases hbd : b = d
  · subst d
    have hac : a = c := Subtype.ext (add_right_cancel heq)
    subst c
    rfl
  exact hsum a b c d hab hac had hbc hbd hcd heq

lemma rectifiable (A : Finset G) (hn : 2 < A.card) (label : A → ℚ)
    (hinj : Function.Injective label)
    (hsum : ∀ a b c d : A,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (a : G) + b = (c : G) + d → label a + label b = label c + label d) :
    ∃ f : Fin A.card ≃ A,
      Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  classical
  let : LinearOrder A := LinearOrder.lift' label hinj
  let e : Fin A.card ≃o A := Fintype.orderIsoFinOfCardEq A (Fintype.card_coe A)
  have hmono : StrictMono (fun i => label (e i)) := by
    intro i j hij
    exact e.strictMono hij
  obtain ⟨z, hz⟩ := sorted_order (by omega) (fun i => label (e i)) hmono
  let p : Fin A.card ≃ A := z.trans e.toEquiv
  have hlabels : Function.Injective
      (fun i => label (p i) + label (p (finRotate _ i))) := hz
  refine ⟨p, ?_⟩
  intro i j hij
  apply hlabels
  exact transfer_sum A label hsum _ _ _ _
    (p.injective.ne (rotate_ne_self (by omega) i))
    (p.injective.ne (rotate_ne_self (by omega) j)) hij

lemma sparse_extension [DecidableEq G] (B : Finset G) (hm : 3 ≤ B.card)
    (f : Fin B.card ≃ B)
    (hr : Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)))
    (x : G) (hx : x ∉ B)
    (hsmall : ({v : G | v ∈ B ∧ ∃ u ∈ B, ∃ w ∈ B,
      u ≠ w ∧ x + v = u + w} : Set G).ncard < (B.card+1)/2) :
    ∃ e : Fin (insert x B).card ≃ ↥(insert x B : Finset G),
      Function.Injective (fun i => (e i : G) + (e (finRotate _ i) : G)) := by
  classical
  let T := B.filter (fun v => ∃ u ∈ B, ∃ w ∈ B, u ≠ w ∧ x + v = u + w)
  let S := Finset.univ.filter (fun i : Fin B.card =>
    ∃ j, x + (f i : G) = (f j : G) + (f (finRotate _ j) : G))
  have hT : T.card = ({v : G | v ∈ B ∧ ∃ u ∈ B, ∃ w ∈ B,
      u ≠ w ∧ x + v = u + w} : Set G).ncard := by
    have hset : (T : Set G) = {v : G | v ∈ B ∧ ∃ u ∈ B, ∃ w ∈ B,
        u ≠ w ∧ x + v = u + w} := by
      ext v
      simp only [T, Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq]
    rw [← hset]
    simp
  have hf : Function.Injective (fun i => (f i : G)) :=
    Subtype.val_injective.comp f.injective
  have hcard : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun i => (f i : G)) _ hf.injOn
    intro i hi
    obtain ⟨_, j, hj⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨(f i).property, ?_⟩
    exact ⟨f j, (f j).property, f (finRotate _ j), (f (finRotate _ j)).property,
      hf.ne (rotate_ne_self hm j), hj⟩
  obtain ⟨i, hi, hinext⟩ := good_neighbors S (by omega)
  apply insert_vertex B hm f hr x hx i
  · intro j h
    apply hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, h⟩
  · intro j h
    apply hinext
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, h⟩

lemma relation_distinct [DecidableEq G] (B : Finset G) (x : G) (hx : x ∉ B)
    (v u w : G) (hv : v ∈ B) (hu : u ∈ B) (hw : w ∈ B)
    (huw : u ≠ w) (heq : x + v = u + w) :
    x ≠ v ∧ x ≠ u ∧ x ≠ w ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w := by
  have hxv : x ≠ v := by intro h; subst v; exact hx hv
  have hxu : x ≠ u := by intro h; subst u; exact hx hu
  have hxw : x ≠ w := by intro h; subst w; exact hx hw
  refine ⟨hxv, hxu, hxw, ?_, ?_, huw⟩
  · intro h
    subst v
    exact hxw (add_right_cancel (by simpa only [add_comm] using heq : x + u = w + u))
  · intro h
    subst v
    exact hxu (add_right_cancel heq)

lemma relation_sets_equal [DecidableEq G] (B : Finset G) (x : G) (hx : x ∉ B) :
    {v : G | v ∈ B ∧ ∃ u ∈ B, ∃ w ∈ B, u ≠ w ∧ x + v = u + w} =
    {v : G | v ∈ B ∧ ∃ u ∈ B, ∃ w ∈ B,
      x ≠ v ∧ x ≠ u ∧ x ≠ w ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w ∧ x + v = u + w} := by
  ext v
  constructor
  · rintro ⟨hv, u, hu, w, hw, huw, heq⟩
    exact ⟨hv, u, hu, w, hw, (relation_distinct B x hx v u w hv hu hw huw heq).1,
      (relation_distinct B x hx v u w hv hu hw huw heq).2.1,
      (relation_distinct B x hx v u w hv hu hw huw heq).2.2.1,
      (relation_distinct B x hx v u w hv hu hw huw heq).2.2.2.1,
      (relation_distinct B x hx v u w hv hu hw huw heq).2.2.2.2.1, huw, heq⟩
  · rintro ⟨hv, u, hu, w, hw, _, _, _, _, _, huw, heq⟩
    exact ⟨hv, u, hu, w, hw, huw, heq⟩

/-- Dense non-rectifiable subsets in groups of prime order. -/
def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    Odd (Fintype.card G) → (Fintype.card G).Prime →
    ∀ A : Finset G, 7 ≤ A.card →
      (∀ x ∈ A, ((A.erase x).card+1)/2 ≤
        ({v : G | v ∈ A.erase x ∧ ∃ u ∈ A.erase x, ∃ w ∈ A.erase x,
          x ≠ v ∧ x ≠ u ∧ x ≠ w ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w ∧
          x + v = u + w} : Set G).ncard) →
      (¬∃ label : A → ℚ, Function.Injective label ∧
        ∀ a b c d : A,
          a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          (a : G) + b = (c : G) + d → label a + label b = label c + label d) →
      ∃ f : Fin A.card ≃ A,
        Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))

/-- The analogous core in nonprime-order groups. The seven-element lower
bound already forces the group order to exceed one, so its order is composite. -/
def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    Odd (Fintype.card G) → ¬(Fintype.card G).Prime →
    ∀ A : Finset G, 7 ≤ A.card →
      (∀ x ∈ A, ((A.erase x).card+1)/2 ≤
        ({v : G | v ∈ A.erase x ∧ ∃ u ∈ A.erase x, ∃ w ∈ A.erase x,
          x ≠ v ∧ x ≠ u ∧ x ≠ w ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w ∧
          x + v = u + w} : Set G).ncard) →
      (¬∃ label : A → ℚ, Function.Injective label ∧
        ∀ a b c d : A,
          a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          (a : G) + b = (c : G) + d → label a + label b = label c + label d) →
      ∃ f : Fin A.card ≃ A,
        Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))

theorem main : H1 → H2 → type_of% @OMA.S_mo_363834.main := by
  classical
  intro h1 h2 G _ _ hodd A hA
  have hall : ∀ k : ℕ, ∀ A : Finset G, A.card = k → 2 < A.card →
      ∃ f : Fin A.card ≃ A,
        Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A hcard hA
      by_cases hrect : ∃ label : A → ℚ, Function.Injective label ∧
          ∀ a b c d : A,
            a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
            (a : G) + b = (c : G) + d → label a + label b = label c + label d
      · obtain ⟨label, hinj, hsum⟩ := hrect
        exact rectifiable A hA label hinj hsum
      by_cases hsmall : A.card ≤ 6
      · exact SunRainbowBases.small_card G hodd A hA hsmall
      have hseven : 7 ≤ A.card := by omega
      by_cases hdense : ∀ x ∈ A, ((A.erase x).card+1)/2 ≤
          ({v : G | v ∈ A.erase x ∧ ∃ u ∈ A.erase x, ∃ w ∈ A.erase x,
            x ≠ v ∧ x ≠ u ∧ x ≠ w ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w ∧
            x + v = u + w} : Set G).ncard
      · by_cases hp : (Fintype.card G).Prime
        · exact h1 G hodd hp A hseven hdense hrect
        · exact h2 G hodd hp A hseven hdense hrect
      · push Not at hdense
        obtain ⟨x, hx, hsmall⟩ := hdense
        have hBcard : (A.erase x).card = A.card - 1 := Finset.card_erase_of_mem hx
        have hm : 3 ≤ (A.erase x).card := by omega
        obtain ⟨f, hf⟩ := ih (A.erase x).card (by omega) (A.erase x) rfl (by omega)
        have hsmall' : ({v : G | v ∈ A.erase x ∧ ∃ u ∈ A.erase x,
            ∃ w ∈ A.erase x, u ≠ w ∧ x + v = u + w} : Set G).ncard <
            ((A.erase x).card+1)/2 := by
          rw [relation_sets_equal (A.erase x) x (by simp)]
          exact hsmall
        have hex := sparse_extension (A.erase x) hm f hf x (by simp) hsmall'
        have hins : insert x (A.erase x) = A := Finset.insert_erase hx
        rw [hins] at hex
        exact hex
  exact hall A.card A rfl hA

end OMA.R_mo_363834_R2

