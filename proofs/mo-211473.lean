import OMAStatements.S_mo_211473
import Mathlib

/-
Words of length 2N are walks; a word is balanced at the time s if its first 2s letters contain s letters 1. For a finite set D of times let v(D) be the probability that
a random word avoids the balance at all times of D. We show v(D) <= v({N - k + 1, ..., N}) for every set D of k times in {1, ..., N}; this holds for all k <= N.
1. Renewal. If A < a < B' and B' = B + a, then v(A u B') - v(A u {a} u B') is the probability that the word is balanced at a and avoids A and B', and this
   is (v(A) - v(A u {a})) v(B), because at a balanced time the word starts again.
2. The probability u(a) = 1 - v({a}) = binomial(2a, a) / 4^a is decreasing in a.
3. Shift. v(D) <= v(D + d). Induction on D: let a be the smallest element, D = {a} u (B + a). By 1 (with A empty), v(D) = v(B + a) - u(a) v(B) and
   v(D + d) = v(B + a + d) - u(a + d) v(B). Now use induction for B + a and 2.
4. Let A + d < B. Then v(A u B) <= v((A + d) u B). More precisely, v((A + d) u B) - v(A u B) >= y (v(A + d) - v(A)) for every number y >= 0 with y <= v(B - x) for all x in A.
   Induction on A, removing the largest element a (first-hit decomposition): by 1 the difference changes by x Y - x' Y' with x = v(A) - v(A u {a}), x' = v(A + d) - v((A + d) u {a + d}),
   Y = v(B - a) and Y' = v(B - a - d). By 3, Y' <= Y, and Y <= v(B - x) for the smaller x in A, so the induction hypothesis can be used with Y in place of y.
5. Let D be a set of k times in {1, ..., N}. By 4 one can shift D until its largest element is N, then all but the largest element until the second largest element
   is N - 1, and so on. The probability v does not decrease, and the last set is {N - k + 1, ..., N}.
6. For k the integer part of t sqrt(N), the inequality k <= N holds as soon as N >= t^2.
Reference: MathOverflow question 211473. We are not aware of an earlier proof.
Credit: the Lean proof is by yohann-bearzi (Claude Opus 5.5 in Claude Code).
-/

namespace M2.p211473

open Finset

/-- The number of the letters `true` among the first `n` letters. -/
def c (x : ℕ → Bool) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (x i).toNat

/-- A finite word, continued by `false`. -/
def ext {n : ℕ} (w : Fin n → Bool) : ℕ → Bool := fun i => if h : i < n then w ⟨i, h⟩ else false

/-- The word avoids the balance at all times of `D`. -/
def av (D : Finset ℕ) (x : ℕ → Bool) : Prop := ∀ s ∈ D, c x (2 * s) ≠ s

/-- The words of length `n` with a property. -/
noncomputable def cs (n : ℕ) (p : (ℕ → Bool) → Prop) : Finset (Fin n → Bool) :=
  (Set.toFinite {w : Fin n → Bool | p (ext w)}).toFinset

lemma mem_cs {n : ℕ} {p : (ℕ → Bool) → Prop} {w : Fin n → Bool} : w ∈ cs n p ↔ p (ext w) :=
  Set.Finite.mem_toFinset _

/-- The number of the words of length `n` with a property. -/
noncomputable def cnt (n : ℕ) (p : (ℕ → Bool) → Prop) : ℕ := (cs n p).card

lemma c_add (x : ℕ → Bool) (n m : ℕ) : c x (n + m) = c x n + c (fun i => x (n + i)) m := by
  unfold c
  rw [Finset.sum_range_add]

lemma c_congr {x y : ℕ → Bool} {n : ℕ} (h : ∀ i < n, x i = y i) : c x n = c y n := by
  unfold c
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.1 hi)]

lemma cnt_congr {n : ℕ} {p q : (ℕ → Bool) → Prop} (h : ∀ x, p x ↔ q x) : cnt n p = cnt n q := by
  have hpq : p = q := funext (fun x => propext (h x))
  rw [hpq]

lemma cnt_split (n : ℕ) (p q : (ℕ → Bool) → Prop) :
    cnt n p = cnt n (fun x => p x ∧ q x) + cnt n (fun x => p x ∧ ¬ q x) := by
  have h1 : cs n p = cs n (fun x => p x ∧ q x) ∪ cs n (fun x => p x ∧ ¬ q x) := by
    ext w
    rw [Finset.mem_union, mem_cs, mem_cs, mem_cs]
    tauto
  have h2 : Disjoint (cs n (fun x => p x ∧ q x)) (cs n (fun x => p x ∧ ¬ q x)) :=
    Finset.disjoint_left.2 (fun w h h' => (mem_cs.1 h').2 (mem_cs.1 h).2)
  unfold cnt
  rw [h1, Finset.card_union_of_disjoint h2]

lemma cnt_true (n : ℕ) : cnt n (fun _ => True) = 2 ^ n := by
  have h1 : cs n (fun _ => True) = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro w
    exact mem_cs.2 trivial
  unfold cnt
  rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Splitting a word into two words. -/
def splitEquiv (n m : ℕ) : (Fin (n + m) → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) where
  toFun w := (fun i => w (Fin.castAdd m i), fun i => w (Fin.natAdd n i))
  invFun uv := Fin.append uv.1 uv.2
  left_inv w := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  right_inv uv := by
    refine Prod.ext ?_ ?_
    · funext i
      exact Fin.append_left _ _ _
    · funext i
      exact Fin.append_right _ _ _

lemma cnt_mul (n m : ℕ) (p q : (ℕ → Bool) → Prop) (hp : ∀ x y : ℕ → Bool, (∀ i < n, x i = y i) → (p x ↔ p y)) :
    cnt (n + m) (fun x => p x ∧ q (fun i => x (n + i))) = cnt n p * cnt m q := by
  unfold cnt
  rw [← Finset.card_product]
  apply Finset.card_equiv (splitEquiv n m)
  intro w
  have h1 : p (ext w) ↔ p (ext (fun i : Fin n => w (Fin.castAdd m i))) := by
    apply hp
    intro i hi
    unfold ext
    rw [dif_pos (show i < n + m by omega), dif_pos hi]
    rfl
  have h2 : (fun i => ext w (n + i)) = ext (fun j : Fin m => w (Fin.natAdd n j)) := by
    funext i
    unfold ext
    by_cases hi : i < m
    · rw [dif_pos (show n + i < n + m by omega), dif_pos hi]
      rfl
    · rw [dif_neg (show ¬ n + i < n + m by omega), dif_neg hi]
  constructor
  · intro hw
    have hw' := mem_cs.1 hw
    refine Finset.mem_product.2 ⟨mem_cs.2 (h1.1 hw'.1), mem_cs.2 ?_⟩
    have h3 := hw'.2
    rw [h2] at h3
    exact h3
  · intro hw
    have hw' := Finset.mem_product.1 hw
    have a1 := mem_cs.1 hw'.1
    have a2 := mem_cs.1 hw'.2
    refine mem_cs.2 ⟨h1.2 a1, ?_⟩
    rw [h2]
    exact a2

lemma av_dep {D : Finset ℕ} {n : ℕ} (hD : ∀ s ∈ D, 2 * s ≤ n) {x y : ℕ → Bool} (h : ∀ i < n, x i = y i) :
    av D x ↔ av D y := by
  unfold av
  have h1 : ∀ s ∈ D, c x (2 * s) = c y (2 * s) := by
    intro s hs
    apply c_congr
    intro i hi
    exact h i (lt_of_lt_of_le hi (hD s hs))
  constructor
  · intro hx s hs
    rw [← h1 s hs]
    exact hx s hs
  · intro hy s hs
    rw [h1 s hs]
    exact hy s hs

lemma av_shift {B : Finset ℕ} {a : ℕ} {x : ℕ → Bool} (hx : c x (2 * a) = a) :
    av (B.image (· + a)) x ↔ av B (fun i => x (2 * a + i)) := by
  have h1 : ∀ s, c x (2 * (s + a)) = a + c (fun i => x (2 * a + i)) (2 * s) := by
    intro s
    rw [show 2 * (s + a) = 2 * a + 2 * s by ring, c_add, hx]
  constructor
  · intro h s hs hcon
    have h2 := h (s + a) (Finset.mem_image_of_mem _ hs)
    apply h2
    rw [h1, hcon, add_comm]
  · intro h s hs hcon
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    apply h t ht
    have h3 : c x (2 * (t + a)) = t + a := hcon
    rw [h1] at h3
    omega

lemma av_union (A B : Finset ℕ) (x : ℕ → Bool) : av (A ∪ B) x ↔ av A x ∧ av B x := by
  constructor
  · intro h
    exact ⟨fun s hs => h s (Finset.mem_union_left _ hs), fun s hs => h s (Finset.mem_union_right _ hs)⟩
  · rintro ⟨h1, h2⟩ s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · exact h1 s hs
    · exact h2 s hs

lemma av_insert (a : ℕ) (A : Finset ℕ) (x : ℕ → Bool) : av (insert a A) x ↔ av A x ∧ ¬ c x (2 * a) = a := by
  constructor
  · intro h
    exact ⟨fun s hs => h s (Finset.mem_insert_of_mem hs), h a (Finset.mem_insert_self _ _)⟩
  · rintro ⟨h1, h2⟩ s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact h2
    · exact h1 s hs

/-- The words that are balanced at `a` and avoid `A`. -/
noncomputable def X (a : ℕ) (A : Finset ℕ) : ℕ := cnt (2 * a) (fun x => av A x ∧ c x (2 * a) = a)

lemma key {N a : ℕ} (ha : a ≤ N) {A B : Finset ℕ} (hA : ∀ s ∈ A, s ≤ a) :
    cnt (2 * N) (av (A ∪ B.image (· + a))) =
      X a A * cnt (2 * (N - a)) (av B) + cnt (2 * N) (av (insert a (A ∪ B.image (· + a)))) := by
  rw [cnt_split (2 * N) (av (A ∪ B.image (· + a))) (fun x => c x (2 * a) = a)]
  congr 1
  · rw [show 2 * N = 2 * a + 2 * (N - a) by omega]
    unfold X
    rw [← cnt_mul (2 * a) (2 * (N - a)) (fun x => av A x ∧ c x (2 * a) = a) (av B)]
    · apply cnt_congr
      intro x
      rw [av_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h3⟩, (av_shift h3).1 h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩
        exact ⟨⟨h1, (av_shift h3).2 h2⟩, h3⟩
    · intro x y hxy
      have h1 : av A x ↔ av A y := av_dep (n := 2 * a) (fun s hs => by have := hA s hs; omega) hxy
      rw [h1, c_congr hxy]
  · apply cnt_congr
    intro x
    rw [av_insert]

lemma pow_two_mul (n : ℕ) : 2 ^ (2 * n) = 4 ^ n := by
  rw [pow_mul]
  norm_num

lemma av_empty (x : ℕ → Bool) : av ∅ x ↔ True := by
  constructor
  · intro _
    trivial
  · intro _ s hs
    exact absurd hs (Finset.notMem_empty s)

lemma cnt_empty (N : ℕ) : cnt (2 * N) (av ∅) = 4 ^ N := by
  rw [cnt_congr av_empty, cnt_true, pow_two_mul]

lemma key' {N a : ℕ} (ha : a ≤ N) {A : Finset ℕ} (hA : ∀ s ∈ A, s ≤ a) :
    cnt (2 * N) (av A) = X a A * 4 ^ (N - a) + cnt (2 * N) (av (insert a A)) := by
  have h := key ha (A := A) (B := ∅) hA
  rw [Finset.image_empty, Finset.union_empty, cnt_empty] at h
  exact h

lemma extend {N a : ℕ} (ha : a ≤ N) {B : Finset ℕ} (hB : ∀ s ∈ B, a + s ≤ N) :
    cnt (2 * N) (av B) = cnt (2 * (N - a)) (av B) * 4 ^ a := by
  rw [← pow_two_mul, ← cnt_true, ← cnt_mul (2 * (N - a)) (2 * a) (av B) (fun _ => True)]
  · rw [show 2 * (N - a) + 2 * a = 2 * N by omega]
    apply cnt_congr
    intro x
    exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  · intro x y hxy
    exact av_dep (n := 2 * (N - a)) (fun s hs => by have := hB s hs; omega) hxy

lemma c_ext {n : ℕ} (w : Fin n → Bool) {k : ℕ} (hk : k ≤ n) :
    c (ext w) k = (Finset.univ.filter (fun i : Fin n => i.val < k ∧ w i = true)).card := by
  rw [Finset.card_filter]
  have h1 : ∀ i : Fin n, (if i.val < k ∧ w i = true then 1 else 0) =
      (fun j : ℕ => if j < k then (ext w j).toNat else 0) i.val := by
    intro i
    have h2 : ext w i.val = w i := by
      unfold ext
      rw [dif_pos i.isLt]
    change _ = if i.val < k then (ext w i.val).toNat else 0
    rw [h2]
    by_cases h3 : i.val < k
    · rw [if_pos h3]
      cases h4 : w i
      · rw [if_neg (by simp)]
        rfl
      · rw [if_pos ⟨h3, rfl⟩]
        rfl
    · rw [if_neg h3, if_neg (fun h => h3 h.1)]
  rw [Finset.sum_congr rfl (fun i _ => h1 i),
    Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < k then (ext w j).toNat else 0) n, ← Finset.sum_filter]
  unfold c
  apply Finset.sum_congr
  · ext j
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    omega
  · intro j _
    rfl

/-- Words and subsets. -/
def subsetEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun w := Finset.univ.filter (fun i => w i = true)
  invFun s := fun i => decide (i ∈ s)
  left_inv w := by
    funext i
    cases h : w i <;> simp [h]
  right_inv s := by
    ext i
    simp

lemma cnt_bal (a : ℕ) : X a ∅ = Nat.centralBinom a := by
  unfold X
  have h0 : cnt (2 * a) (fun x => av ∅ x ∧ c x (2 * a) = a) = cnt (2 * a) (fun x => c x (2 * a) = a) := by
    apply cnt_congr
    intro x
    rw [av_empty, true_and]
  rw [h0, Nat.centralBinom_eq_two_mul_choose]
  have h1 : (Finset.powersetCard a (Finset.univ : Finset (Fin (2 * a)))).card = (2 * a).choose a := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← h1]
  unfold cnt
  apply Finset.card_equiv (subsetEquiv (2 * a))
  intro w
  rw [mem_cs, Finset.mem_powersetCard, c_ext w le_rfl]
  have h2 : (Finset.univ.filter (fun i : Fin (2 * a) => i.val < 2 * a ∧ w i = true)) = subsetEquiv (2 * a) w := by
    change _ = Finset.univ.filter (fun i : Fin (2 * a) => w i = true)
    apply Finset.filter_congr
    intro i _
    exact ⟨fun h => h.2, fun h => ⟨i.isLt, h⟩⟩
  rw [h2]
  exact ⟨fun h => ⟨Finset.subset_univ _, h⟩, fun h => h.2⟩

lemma centralBinom_succ_le (n : ℕ) : Nat.centralBinom (n + 1) ≤ 4 * Nat.centralBinom n := by
  have h := Nat.succ_mul_centralBinom_succ n
  have h1 : (n + 1) * Nat.centralBinom (n + 1) ≤ (n + 1) * (4 * Nat.centralBinom n) := by
    rw [h]
    nlinarith [Nat.zero_le (Nat.centralBinom n)]
  exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos n)

lemma single_mono {N a a' : ℕ} (h : a ≤ a') (ha' : a' ≤ N) :
    cnt (2 * N) (av {a}) ≤ cnt (2 * N) (av {a'}) := by
  induction a', h using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    refine (ih (by omega)).trans ?_
    have h1 := key' (N := N) (a := b) (by omega) (A := ∅) (fun s hs => absurd hs (Finset.notMem_empty s))
    have h2 := key' (N := N) (a := b + 1) ha' (A := ∅) (fun s hs => absurd hs (Finset.notMem_empty s))
    rw [cnt_bal] at h1 h2
    have e1 : insert b (∅ : Finset ℕ) = {b} := rfl
    have e2 : insert (b + 1) (∅ : Finset ℕ) = {b + 1} := rfl
    rw [e1] at h1
    rw [e2] at h2
    have h3 : (4 : ℕ) ^ (N - b) = 4 * 4 ^ (N - (b + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have h4 := centralBinom_succ_le b
    have h5 : Nat.centralBinom (b + 1) * 4 ^ (N - (b + 1)) ≤ Nat.centralBinom b * 4 ^ (N - b) := by
      rw [h3]
      calc Nat.centralBinom (b + 1) * 4 ^ (N - (b + 1)) ≤ (4 * Nat.centralBinom b) * 4 ^ (N - (b + 1)) :=
            Nat.mul_le_mul_right _ h4
        _ = Nat.centralBinom b * (4 * 4 ^ (N - (b + 1))) := by ring
    omega

/-- The probability to avoid the balance at the times of `D`. -/
noncomputable def v (N : ℕ) (D : Finset ℕ) : ℝ := (cnt (2 * N) (av D) : ℝ) / 4 ^ N

lemma v_nonneg (N : ℕ) (D : Finset ℕ) : 0 ≤ v N D := by
  unfold v
  positivity

lemma v_empty (N : ℕ) : v N ∅ = 1 := by
  unfold v
  rw [cnt_empty]
  push_cast
  exact div_self (by positivity)

lemma v_single {N a a' : ℕ} (h : a ≤ a') (ha' : a' ≤ N) : v N {a} ≤ v N {a'} := by
  unfold v
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast single_mono h ha'

lemma v_insert_le {N a : ℕ} (ha : a ≤ N) {A : Finset ℕ} (hA : ∀ s ∈ A, s ≤ a) : v N (insert a A) ≤ v N A := by
  unfold v
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := key' ha hA
  have h1 : cnt (2 * N) (av (insert a A)) ≤ cnt (2 * N) (av A) := by omega
  exact_mod_cast h1

lemma v_key {N a : ℕ} (ha : a ≤ N) {A B : Finset ℕ} (hA : ∀ s ∈ A, s ≤ a) (hB : ∀ s ∈ B, a + s ≤ N) :
    v N (A ∪ B.image (· + a)) - v N (insert a (A ∪ B.image (· + a))) = (v N A - v N (insert a A)) * v N B := by
  unfold v
  have e1 : (cnt (2 * N) (av (A ∪ B.image (· + a))) : ℝ) =
      X a A * cnt (2 * (N - a)) (av B) + cnt (2 * N) (av (insert a (A ∪ B.image (· + a)))) := by
    exact_mod_cast key ha hA
  have e2 : (cnt (2 * N) (av A) : ℝ) = X a A * 4 ^ (N - a) + cnt (2 * N) (av (insert a A)) := by
    exact_mod_cast key' ha hA
  have e3 : (cnt (2 * N) (av B) : ℝ) = cnt (2 * (N - a)) (av B) * 4 ^ a := by
    exact_mod_cast extend ha hB
  have hp : (4 : ℝ) ^ (N - a) * 4 ^ a = 4 ^ N := by
    rw [← pow_add]
    congr 1
    omega
  have hP : (4 : ℝ) ^ N ≠ 0 := by positivity
  rw [e1, e2, e3, ← sub_div, ← sub_div, add_sub_cancel_right, add_sub_cancel_right, div_mul_div_comm,
    div_eq_div_iff hP (mul_ne_zero hP hP), ← hp]
  ring

lemma image_sub {B : Finset ℕ} {a : ℕ} (h : ∀ x ∈ B, a ≤ x) : (B.image (· - a)).image (· + a) = B := by
  rw [Finset.image_image]
  have h1 : ∀ x ∈ B, ((· + a) ∘ (· - a)) x = x := by
    intro x hx
    change x - a + a = x
    exact Nat.sub_add_cancel (h x hx)
  rw [Finset.image_congr h1]
  exact Finset.image_id

lemma image_add_add (B : Finset ℕ) (a d : ℕ) : (B.image (· + a)).image (· + d) = B.image (· + (a + d)) := by
  rw [Finset.image_image]
  apply Finset.image_congr
  intro x _
  change x + a + d = x + (a + d)
  rw [add_assoc]

lemma shift (N d : ℕ) (D : Finset ℕ) : (∀ x ∈ D, x + d ≤ N) → v N D ≤ v N (D.image (· + d)) := by
  induction D using Finset.induction_on_min with
  | empty =>
    intro _
    rw [Finset.image_empty]
  | insert a s hs ih =>
    intro h
    have had : a + d ≤ N := h a (Finset.mem_insert_self _ _)
    have hs' : ∀ x ∈ s, x + d ≤ N := fun x hx => h x (Finset.mem_insert_of_mem hx)
    have h0 := ih hs'
    let B := s.image (· - a)
    have hBs : B.image (· + a) = s := image_sub (fun x hx => (hs x hx).le)
    have hB : ∀ t ∈ B, (a + d) + t ≤ N := by
      intro t ht
      obtain ⟨x, hx, hxt⟩ := Finset.mem_image.1 ht
      have h1 := hs x hx
      have h2 := hs' x hx
      have h3 : x - a = t := hxt
      omega
    have hem : ∀ b : ℕ, ∀ t ∈ (∅ : Finset ℕ), t ≤ b := fun b t ht => absurd ht (Finset.notMem_empty t)
    have k1 := v_key (N := N) (a := a) (by omega) (A := ∅) (B := B) (hem a) (fun t ht => by have := hB t ht; omega)
    have k2 := v_key (N := N) (a := a + d) had (A := ∅) (B := B) (hem (a + d)) hB
    rw [Finset.empty_union, hBs, v_empty] at k1
    rw [Finset.empty_union, ← image_add_add, hBs, v_empty] at k2
    rw [Finset.image_insert]
    have hu := v_single (N := N) (a := a) (a' := a + d) (by omega) had
    have e1 : insert a (∅ : Finset ℕ) = {a} := rfl
    have e2 : insert (a + d) (∅ : Finset ℕ) = {a + d} := rfl
    rw [e1] at k1
    rw [e2] at k2
    have hb := v_nonneg N B
    have hm := mul_nonneg (sub_nonneg.2 hu) hb
    have e3 : v N (insert (a + d) (s.image (· + d))) = v N (s.image (· + d)) - (1 - v N {a + d}) * v N B := by
      linarith
    have e4 : v N (insert a s) = v N s - (1 - v N {a}) * v N B := by linarith
    change v N (insert a s) ≤ v N (insert (a + d) (s.image (· + d)))
    rw [e3, e4]
    nlinarith

lemma gap (N d : ℕ) (B : Finset ℕ) (hB : ∀ y ∈ B, y ≤ N) (A : Finset ℕ) :
    (∀ x ∈ A, x + d ≤ N) → (∀ x ∈ A, ∀ y ∈ B, x + d < y) → ∀ z : ℝ, 0 ≤ z →
      (∀ x ∈ A, z ≤ v N (B.image (· - x))) →
      z * (v N (A.image (· + d)) - v N A) ≤ v N (A.image (· + d) ∪ B) - v N (A ∪ B) := by
  induction A using Finset.induction_on_max with
  | empty =>
    intro _ _ z _ _
    rw [Finset.image_empty, sub_self, sub_self, mul_zero]
  | insert a s hs ih =>
    intro h1 h2 z hz h3
    have had : a + d ≤ N := h1 a (Finset.mem_insert_self _ _)
    have hs1 : ∀ x ∈ s, x + d ≤ N := fun x hx => h1 x (Finset.mem_insert_of_mem hx)
    have hs2 : ∀ x ∈ s, ∀ y ∈ B, x + d < y := fun x hx => h2 x (Finset.mem_insert_of_mem hx)
    have ha2 : ∀ y ∈ B, a + d < y := h2 a (Finset.mem_insert_self _ _)
    let Y := B.image (· - a)
    let Y' := B.image (· - (a + d))
    have hY : Y.image (· + a) = B := image_sub (fun y hy => by have := ha2 y hy; omega)
    have hY' : Y'.image (· + (a + d)) = B := image_sub (fun y hy => by have := ha2 y hy; omega)
    have hYN : ∀ t ∈ Y, a + t ≤ N := by
      intro t ht
      obtain ⟨y, hy, hyt⟩ := Finset.mem_image.1 ht
      have e1 := ha2 y hy
      have e2 := hB y hy
      have e3 : y - a = t := hyt
      omega
    have hYN' : ∀ t ∈ Y', (a + d) + t ≤ N := by
      intro t ht
      obtain ⟨y, hy, hyt⟩ := Finset.mem_image.1 ht
      have e1 := ha2 y hy
      have e2 := hB y hy
      have e3 : y - (a + d) = t := hyt
      omega
    have hYY : Y'.image (· + d) = Y := by
      change (B.image (· - (a + d))).image (· + d) = B.image (· - a)
      rw [Finset.image_image]
      apply Finset.image_congr
      intro y hy
      have e1 := ha2 y hy
      change y - (a + d) + d = y - a
      omega
    have hle : v N Y' ≤ v N Y := by
      have := shift N d Y' (fun t ht => by have := hYN' t ht; omega)
      rw [hYY] at this
      exact this
    have hle2 : ∀ x ∈ s, v N Y ≤ v N (B.image (· - x)) := by
      intro x hx
      have e0 := hs x hx
      have e1 : Y.image (· + (a - x)) = B.image (· - x) := by
        change (B.image (· - a)).image (· + (a - x)) = B.image (· - x)
        rw [Finset.image_image]
        apply Finset.image_congr
        intro y hy
        have e2 := ha2 y hy
        change y - a + (a - x) = y - x
        omega
      have e3 := shift N (a - x) Y (fun t ht => by have := hYN t ht; omega)
      rw [e1] at e3
      exact e3
    have h4 := ih hs1 hs2 (v N Y) (v_nonneg N Y) hle2
    have hsa : ∀ t ∈ s, t ≤ a := fun t ht => (hs t ht).le
    have hsa' : ∀ t ∈ s.image (· + d), t ≤ a + d := by
      intro t ht
      obtain ⟨y, hy, hyt⟩ := Finset.mem_image.1 ht
      have e1 := hs y hy
      have e3 : y + d = t := hyt
      omega
    have k1 := v_key (N := N) (a := a) (by omega) (A := s) (B := Y) hsa hYN
    have k2 := v_key (N := N) (a := a + d) had (A := s.image (· + d)) (B := Y') hsa' hYN'
    rw [hY] at k1
    rw [hY'] at k2
    have m2 := v_insert_le (N := N) had hsa'
    have e5 : (insert a s).image (· + d) = insert (a + d) (s.image (· + d)) := Finset.image_insert _ _ _
    have hsh := shift N d (insert a s) h1
    rw [e5] at hsh
    rw [e5, Finset.insert_union, Finset.insert_union]
    have hz3 := h3 a (Finset.mem_insert_self _ _)
    have hzY : z ≤ v N Y := hz3
    have p1 : 0 ≤ (v N Y - v N Y') * (v N (s.image (· + d)) - v N (insert (a + d) (s.image (· + d)))) :=
      mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 m2)
    have p2 : 0 ≤ (v N Y - z) * (v N (insert (a + d) (s.image (· + d))) - v N (insert a s)) :=
      mul_nonneg (sub_nonneg.2 hzY) (sub_nonneg.2 hsh)
    nlinarith

lemma final (N : ℕ) (j : ℕ) : ∀ M ≤ N, ∀ A : Finset ℕ, (∀ x ∈ A, 1 ≤ x ∧ x ≤ M) → A.card = j →
    v N (A ∪ Finset.Icc (M + 1) N) ≤ v N (Finset.Icc (M + 1 - j) N) := by
  induction j with
  | zero =>
    intro M _ A _ hc
    rw [Finset.card_eq_zero.1 hc, Finset.empty_union, Nat.sub_zero]
  | succ j ih =>
    intro M hM A hA hc
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    let a := A.max' hne
    have haA : a ∈ A := Finset.max'_mem A hne
    have hamax : ∀ x ∈ A, x ≤ a := fun x hx => Finset.le_max' A x hx
    have ha := hA a haA
    let d := M - a
    have had : a + d = M := by
      change a + (M - a) = M
      omega
    have h1 := gap N d (Finset.Icc (M + 1) N) (fun y hy => (Finset.mem_Icc.1 hy).2) A
      (fun x hx => by have := hamax x hx; omega)
      (fun x hx y hy => by
        have e1 := hamax x hx
        have e2 := (Finset.mem_Icc.1 hy).1
        omega) 0 le_rfl (fun x _ => v_nonneg N _)
    rw [zero_mul] at h1
    have h2 : A.image (· + d) ∪ Finset.Icc (M + 1) N = (A.erase a).image (· + d) ∪ Finset.Icc (M - 1 + 1) N := by
      ext x
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image, Finset.mem_Icc, Finset.mem_Icc]
      constructor
      · rintro (⟨y, hy, hyx⟩ | hx)
        · have e1 : y + d = x := hyx
          by_cases hya : y = a
          · right
            have e2 := hamax y hy
            omega
          · left
            exact ⟨y, Finset.mem_erase.2 ⟨hya, hy⟩, hyx⟩
        · right
          omega
      · rintro (⟨y, hy, hyx⟩ | hx)
        · left
          exact ⟨y, Finset.mem_of_mem_erase hy, hyx⟩
        · by_cases hxM : x = M
          · left
            exact ⟨a, haA, by omega⟩
          · right
            omega
    have h3 := ih (M - 1) (by omega) ((A.erase a).image (· + d)) (by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx
      have e1 : y + d = x := hyx
      have e2 := hA y (Finset.mem_of_mem_erase hy)
      have e3 := hamax y (Finset.mem_of_mem_erase hy)
      have e4 := (Finset.mem_erase.1 hy).1
      omega) (by
      rw [Finset.card_image_of_injective _ (add_left_injective d), Finset.card_erase_of_mem haA, hc]
      omega)
    rw [← h2, show M - 1 + 1 - j = M + 1 - (j + 1) by omega] at h3
    linarith

lemma main_ineq {N k : ℕ} {D : Finset ℕ} (hD : D ⊆ Finset.Icc 1 N) (hk : D.card = k) :
    cnt (2 * N) (av D) ≤ cnt (2 * N) (av (Finset.Icc (N + 1 - k) N)) := by
  have h := final N k N le_rfl D (fun x hx => Finset.mem_Icc.1 (hD hx)) hk
  rw [Finset.Icc_eq_empty (by omega : ¬ N + 1 ≤ N), Finset.union_empty] at h
  unfold v at h
  have h4 : (0 : ℝ) < 4 ^ N := by positivity
  have h1 := (div_le_div_iff_of_pos_right h4).1 h
  exact_mod_cast h1

lemma hit_eq {N : ℕ} {D : Finset ℕ} (hD : D ⊆ Finset.Icc 1 N) :
    OMA.S_mo_211473.hitCount N D + cnt (2 * N) (av D) = 2 ^ (2 * N) := by
  classical
  have h1 : OMA.S_mo_211473.hitCount N D = cnt (2 * N) (fun x => True ∧ ¬ av D x) := by
    unfold OMA.S_mo_211473.hitCount cnt
    congr 1
    ext w
    rw [Finset.mem_filter, mem_cs]
    have h2 : ∀ s ∈ D, (OMA.S_mo_211473.BalancedAt w s ↔ c (ext w) (2 * s) = s) := by
      intro s hs
      have h3 := (Finset.mem_Icc.1 (hD hs)).2
      rw [c_ext w (show 2 * s ≤ 2 * N by omega)]
      rfl
    constructor
    · rintro ⟨_, s, hs, hb⟩
      refine ⟨trivial, fun hav => ?_⟩
      exact hav s hs ((h2 s hs).1 hb)
    · rintro ⟨_, hn⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hcon
      apply hn
      intro s hs hb
      exact hcon ⟨s, hs, (h2 s hs).2 hb⟩
  have h4 := cnt_split (2 * N) (fun _ => True) (av D)
  have h5 : cnt (2 * N) (fun x => True ∧ av D x) = cnt (2 * N) (av D) := cnt_congr (fun x => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
  rw [cnt_true, h5] at h4
  rw [h1]
  omega

end M2.p211473

theorem OMA.solution : type_of% @OMA.S_mo_211473.main := by
  intro t ht
  refine ⟨⌈t ^ 2⌉₊, fun N hN => ?_⟩
  have h1 : t ^ 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have h2 : t ≤ Real.sqrt N := by
    rw [← Real.sqrt_sq ht.le]
    exact Real.sqrt_le_sqrt h1
  have h3 : t * Real.sqrt N ≤ N := by
    calc t * Real.sqrt N ≤ Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      _ = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hk : ⌊t * Real.sqrt (N : ℝ)⌋₊ ≤ N := by
    have := Nat.floor_le_floor h3
    rwa [Nat.floor_natCast] at this
  refine ⟨hk, fun D hD hc => ?_⟩
  have hT : OMA.S_mo_211473.terminalTimes N ⌊t * Real.sqrt (N : ℝ)⌋₊ ⊆ Finset.Icc 1 N := by
    intro x hx
    have := Finset.mem_Icc.1 hx
    rw [Finset.mem_Icc]
    omega
  have e1 := M2.p211473.hit_eq hD
  have e2 := M2.p211473.hit_eq hT
  have e3 := M2.p211473.main_ineq hD hc
  have e4 : OMA.S_mo_211473.terminalTimes N ⌊t * Real.sqrt (N : ℝ)⌋₊ =
      Finset.Icc (N + 1 - ⌊t * Real.sqrt (N : ℝ)⌋₊) N := rfl
  rw [e4] at e2 ⊢
  omega
