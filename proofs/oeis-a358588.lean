import OMAStatements.S_oeis_a358588

/-!
# OEIS A358588: proof of Chai Wah Wu's recurrence and generating function

Proof: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Outline.
1. A forest is read off a binary tree (left subtree: the children of the first tree; right
   subtree: the rest of the forest). This is a bijection, so `a (n + 1)` is the number of binary
   trees with `n` nodes whose forest `f` satisfies `1 + height f = [f nonempty] + internal f`.
2. A forest always has at least `height - 1` internal nodes. A seven-state automaton on binary
   trees tracks the height (capped at 3) and the excess of internal nodes over `height - 1`
   (capped at 2); the trees counted are those in the two classes of excess 1.
3. The transition table turns into four linear equations between generating functions, which are
   solved by `linear_combination`. This gives the generating function.
4. Taking coefficients gives the recurrence, and the entry's first terms as controls.
-/

open OMA.S_oeis_a358588

namespace OMA.P_oeis_a358588

/-! ## Part 1. Forests as binary trees

A forest is read off a binary tree: the left subtree is the forest of children of the first tree,
the right subtree is the rest of the forest. -/

/-- The forest of a binary tree. -/
def toF : BinaryTree Unit → OForest
  | .nil => .nil
  | .node _ l r => .cons (.node (toF l)) (toF r)

/-- Height of the forest of a binary tree. -/
def bh : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l r => max (1 + bh l) (bh r)

/-- `0` for the empty binary tree, `1` otherwise. -/
def ne : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ _ _ => 1

/-- Number of internal nodes of the forest of a binary tree. -/
def bi : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l r => ne l + bi l + bi r

theorem toF_nodes (b : BinaryTree Unit) : (toF b).nodes = b.numNodes := by
  induction b with
  | nil => simp [toF, OForest.nodes]
  | node _ l r ihl ihr =>
    simp only [toF, OForest.nodes, OTree.nodes, BinaryTree.numNodes, ihl, ihr]
    omega

theorem toF_height (b : BinaryTree Unit) : (toF b).height = bh b := by
  induction b with
  | nil => simp [toF, OForest.height, bh]
  | node _ l r ihl ihr =>
    simp only [toF, OForest.height, OTree.height, bh, ihl, ihr]

theorem node_internal (b : BinaryTree Unit) :
    (OTree.node (toF b)).internal = ne b + (toF b).internal := by
  cases b with
  | nil => simp [toF, OTree.internal, OForest.internal, ne]
  | node _ l r => simp only [toF, OTree.internal, OForest.internal, ne]

theorem toF_internal (b : BinaryTree Unit) : (toF b).internal = bi b := by
  induction b with
  | nil => simp [toF, OForest.internal, bi]
  | node _ l r ihl ihr =>
    have h := node_internal l
    simp only [toF, OForest.internal, bi] at h ⊢
    rw [h, ihl, ihr]

theorem toF_inj : ∀ b c : BinaryTree Unit, toF b = toF c → b = c
  | .nil, .nil, _ => rfl
  | .nil, .node _ _ _, h => by simp [toF] at h
  | .node _ _ _, .nil, h => by simp [toF] at h
  | .node () l r, .node () l' r', h => by
    simp only [toF, OForest.cons.injEq, OTree.node.injEq] at h
    rw [toF_inj l l' h.1, toF_inj r r' h.2]

mutual
  theorem surjT : ∀ t : OTree, ∃ b : BinaryTree Unit, OTree.node (toF b) = t
    | .node cs => by
      obtain ⟨b, hb⟩ := surjF cs
      exact ⟨b, by rw [hb]⟩
  theorem surjF : ∀ f : OForest, ∃ b : BinaryTree Unit, toF b = f
    | .nil => ⟨.nil, rfl⟩
    | .cons t r => by
      obtain ⟨b, hb⟩ := surjT t
      obtain ⟨c, hc⟩ := surjF r
      exact ⟨.node () b c, by simp only [toF, hb, hc]⟩
end

/-- The condition "height = number of internal nodes" for the tree whose forest of children is
the forest of `b`. -/
def Good (b : BinaryTree Unit) : Prop := 1 + bh b = ne b + bi b

instance : DecidablePred Good := fun b => by unfold Good; infer_instance

theorem phi_inj : Function.Injective (fun b : BinaryTree Unit => OTree.node (toF b)) := by
  intro b c h
  simp only [OTree.node.injEq] at h
  exact toF_inj b c h

theorem set_eq (n : ℕ) :
    {t : OTree | t.nodes = n + 1 ∧ t.height = t.internal} =
      (fun b : BinaryTree Unit => OTree.node (toF b)) ''
        (((BinaryTree.treesOfNumNodesEq n).filter Good : Finset (BinaryTree Unit)) : Set (BinaryTree Unit)) := by
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_image, Finset.coe_filter, BinaryTree.mem_treesOfNumNodesEq]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨b, rfl⟩ := surjT t
    refine ⟨b, ⟨?_, ?_⟩, rfl⟩
    · simp only [OTree.nodes, toF_nodes] at h1
      omega
    · rw [node_internal, toF_internal] at h2
      simp only [OTree.height, toF_height] at h2
      exact h2
  · rintro ⟨b, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [OTree.nodes, toF_nodes]
      omega
    · rw [node_internal, toF_internal]
      simp only [OTree.height, toF_height]
      exact h2

theorem a_succ (n : ℕ) : a (n + 1) = ((BinaryTree.treesOfNumNodesEq n).filter Good).card := by
  unfold a
  rw [set_eq n, Set.ncard_image_of_injective _ phi_inj, Set.ncard_coe_finset]

theorem a_zero : a 0 = 0 := by
  unfold a
  have h : {t : OTree | t.nodes = 0 ∧ t.height = t.internal} = ∅ := by
    ext t
    cases t with
    | node cs =>
      simp only [Set.mem_setOf_eq, OTree.nodes, Set.mem_empty_iff_false, iff_false]
      omega
  rw [h, Set.ncard_empty]

/-! ## Part 2. A finite automaton on binary trees -/

/-- The classes of forests that matter. `Z`: empty. `P1`: only leaves. `P2`: height 2 with one
internal node. `P3`: height `h ≥ 3` with `h - 1` internal nodes. `Q2`: height 2 with two internal
nodes. `Q3`: height `h ≥ 3` with `h` internal nodes. `B`: more internal nodes than the height. -/
inductive St
  | Z | P1 | P2 | P3 | Q2 | Q3 | B

/-- The class of the forest `cons (node l) r` from the classes of `l` and `r`. -/
def δ : St → St → St
  | .Z, .Z => .P1
  | .Z, .P1 => .P1
  | .Z, .P2 => .P2
  | .Z, .P3 => .P3
  | .Z, .Q2 => .Q2
  | .Z, .Q3 => .Q3
  | .P1, .Z => .P2
  | .P2, .Z => .P3
  | .P3, .Z => .P3
  | .Q2, .Z => .Q3
  | .Q3, .Z => .Q3
  | .P1, .P1 => .P2
  | .P1, .P2 => .Q2
  | .P1, .P3 => .Q3
  | .P2, .P1 => .P3
  | .P2, .P2 => .Q3
  | .P3, .P1 => .P3
  | .P3, .P2 => .Q3
  | .Q2, .P1 => .Q3
  | .Q3, .P1 => .Q3
  | _, _ => .B

/-- The class of the forest of a binary tree. -/
def st : BinaryTree Unit → St
  | .nil => .Z
  | .node _ l r => δ (st l) (st r)

/-- What a class says about the height `h`, the number of internal nodes `i` and the
nonemptiness indicator `k` of a forest. -/
def inv : St → ℕ → ℕ → ℕ → Prop
  | .Z, h, i, k => h = 0 ∧ i = 0 ∧ k = 0
  | .P1, h, i, k => h = 1 ∧ i = 0 ∧ k = 1
  | .P2, h, i, k => h = 2 ∧ i = 1 ∧ k = 1
  | .P3, h, i, k => 3 ≤ h ∧ i + 1 = h ∧ k = 1
  | .Q2, h, i, k => h = 2 ∧ i = 2 ∧ k = 1
  | .Q3, h, i, k => 3 ≤ h ∧ i = h ∧ k = 1
  | .B, h, i, k => 1 ≤ h ∧ h + 1 ≤ i ∧ k = 1

theorem inv_step (s1 s2 : St) (h1 i1 k1 h2 i2 k2 : ℕ)
    (H1 : inv s1 h1 i1 k1) (H2 : inv s2 h2 i2 k2) :
    inv (δ s1 s2) (max (1 + h1) h2) (k1 + i1 + i2) 1 := by
  cases s1 <;> cases s2 <;> simp only [inv] at H1 H2 <;> (show _ ∧ _ ∧ _) <;> omega

theorem inv_st (b : BinaryTree Unit) : inv (st b) (bh b) (bi b) (ne b) := by
  induction b with
  | nil => simp [st, bh, bi, ne, inv]
  | node _ l r ihl ihr => exact inv_step _ _ _ _ _ _ _ _ ihl ihr

theorem good_step (s : St) (h i k : ℕ) (H : inv s h i k) :
    (1 + h = k + i) ↔ (s = .Q2 ∨ s = .Q3) := by
  cases s <;> simp only [inv] at H <;> simp <;> omega

theorem good_iff (b : BinaryTree Unit) : Good b ↔ (st b = .Q2 ∨ st b = .Q3) :=
  good_step _ _ _ _ (inv_st b)

/-! ## Part 3. Counting by generating functions -/

open PowerSeries

/-- The generating function of a weight on binary trees, by number of nodes. -/
noncomputable def G (f : BinaryTree Unit → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ∑ b ∈ BinaryTree.treesOfNumNodesEq n, f b

/-- The product weight: `g` on the left subtree times `h` on the right one. -/
def pr (g h : BinaryTree Unit → ℤ) : BinaryTree Unit → ℤ
  | .nil => 0
  | .node _ l r => g l * h r

theorem G_congr {f g : BinaryTree Unit → ℤ} (h : ∀ b, f b = g b) : G f = G g := by
  rw [show f = g from funext h]

theorem G_add (f g : BinaryTree Unit → ℤ) : G (fun b => f b + g b) = G f + G g := by
  ext n
  simp [G, Finset.sum_add_distrib]

theorem G_pr (g h : BinaryTree Unit → ℤ) : G (pr g h) = X * (G g * G h) := by
  ext n
  cases n with
  | zero => simp [G, pr]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
    simp only [G, PowerSeries.coeff_mk]
    rw [BinaryTree.treesOfNumNodesEq_succ, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun ij _ => ?_
      rw [Finset.sum_mul_sum]
      simp only [BinaryTree.pairwiseNode, Finset.sum_map, Finset.sum_product]
      rfl
    · intro ij _ ij' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t h1 h2
      apply hne
      simp only [BinaryTree.pairwiseNode, Finset.mem_map, Finset.mem_product,
        Prod.exists, BinaryTree.mem_treesOfNumNodesEq] at h1 h2
      obtain ⟨l, r, ⟨hl, hr⟩, rfl⟩ := h1
      obtain ⟨l', r', ⟨hl', hr'⟩, heq⟩ := h2
      have heq' : BinaryTree.node () l' r' = BinaryTree.node () l r := heq
      rw [BinaryTree.node.injEq] at heq'
      obtain ⟨-, rfl, rfl⟩ := heq'
      exact Prod.ext (hl.symm.trans hl') (hr.symm.trans hr')

def wZ : St → ℤ
  | .Z => 1
  | _ => 0
def w1 : St → ℤ
  | .P1 => 1
  | _ => 0
def w2 : St → ℤ
  | .P2 => 1
  | _ => 0
def wS : St → ℤ
  | .P2 => 1
  | .P3 => 1
  | _ => 0
def wA : St → ℤ
  | .Q2 => 1
  | .Q3 => 1
  | _ => 0

theorem wZ_δ (s1 s2 : St) : wZ (δ s1 s2) = 0 := by
  cases s1 <;> cases s2 <;> rfl
theorem w1_δ (s1 s2 : St) : w1 (δ s1 s2) = wZ s1 * wZ s2 + wZ s1 * w1 s2 := by
  cases s1 <;> cases s2 <;> rfl
theorem w2_δ (s1 s2 : St) :
    w2 (δ s1 s2) = wZ s1 * w2 s2 + w1 s1 * wZ s2 + w1 s1 * w1 s2 := by
  cases s1 <;> cases s2 <;> rfl
theorem wS_δ (s1 s2 : St) :
    wS (δ s1 s2) =
      wZ s1 * wS s2 + w1 s1 * wZ s2 + w1 s1 * w1 s2 + wS s1 * wZ s2 + wS s1 * w1 s2 := by
  cases s1 <;> cases s2 <;> rfl
theorem wA_δ (s1 s2 : St) :
    wA (δ s1 s2) =
      wZ s1 * wA s2 + wA s1 * wZ s2 + wA s1 * w1 s2 + w1 s1 * wS s2 + wS s1 * w2 s2 := by
  cases s1 <;> cases s2 <;> rfl

def fZ (b : BinaryTree Unit) : ℤ := wZ (st b)
def f1 (b : BinaryTree Unit) : ℤ := w1 (st b)
def f2 (b : BinaryTree Unit) : ℤ := w2 (st b)
def fS (b : BinaryTree Unit) : ℤ := wS (st b)
def fA (b : BinaryTree Unit) : ℤ := wA (st b)

theorem GZ : G fZ = 1 := by
  ext n
  cases n with
  | zero => simp [G, fZ, st, wZ]
  | succ n =>
    have h : ∑ b ∈ BinaryTree.treesOfNumNodesEq (n + 1), fZ b = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      cases b with
      | nil => simp [BinaryTree.mem_treesOfNumNodesEq] at hb
      | node _ l r => exact wZ_δ (st l) (st r)
    simp [G, h]

theorem f1_eq (b : BinaryTree Unit) : f1 b = pr fZ fZ b + pr fZ f1 b := by
  cases b with
  | nil => rfl
  | node _ l r => exact w1_δ (st l) (st r)
theorem f2_eq (b : BinaryTree Unit) : f2 b = pr fZ f2 b + pr f1 fZ b + pr f1 f1 b := by
  cases b with
  | nil => rfl
  | node _ l r => exact w2_δ (st l) (st r)
theorem fS_eq (b : BinaryTree Unit) :
    fS b = pr fZ fS b + pr f1 fZ b + pr f1 f1 b + pr fS fZ b + pr fS f1 b := by
  cases b with
  | nil => rfl
  | node _ l r => exact wS_δ (st l) (st r)
theorem fA_eq (b : BinaryTree Unit) :
    fA b = pr fZ fA b + pr fA fZ b + pr fA f1 b + pr f1 fS b + pr fS f2 b := by
  cases b with
  | nil => rfl
  | node _ l r => exact wA_δ (st l) (st r)

theorem E1 : G f1 = X * (1 * 1) + X * (1 * G f1) := by
  conv_lhs => rw [G_congr f1_eq]
  simp only [G_add, G_pr, GZ]
theorem E2 : G f2 = X * (1 * G f2) + X * (G f1 * 1) + X * (G f1 * G f1) := by
  conv_lhs => rw [G_congr f2_eq]
  simp only [G_add, G_pr, GZ]
theorem ES : G fS = X * (1 * G fS) + X * (G f1 * 1) + X * (G f1 * G f1) + X * (G fS * 1)
    + X * (G fS * G f1) := by
  conv_lhs => rw [G_congr fS_eq]
  simp only [G_add, G_pr, GZ]
theorem EA : G fA = X * (1 * G fA) + X * (G fA * 1) + X * (G fA * G f1) + X * (G f1 * G fS)
    + X * (G fS * G f2) := by
  conv_lhs => rw [G_congr fA_eq]
  simp only [G_add, G_pr, GZ]

/-- The linear algebra: the four equations determine the series of the good class. -/
theorem alg {R : Type*} [CommRing R] (x P1 P2 S A : R)
    (e1 : P1 = x * (1 * 1) + x * (1 * P1))
    (e2 : P2 = x * (1 * P2) + x * (P1 * 1) + x * (P1 * P1))
    (eS : S = x * (1 * S) + x * (P1 * 1) + x * (P1 * P1) + x * (S * 1) + x * (S * P1))
    (eA : A = x * (1 * A) + x * (A * 1) + x * (A * P1) + x * (P1 * S) + x * (S * P2)) :
    (1 - x) ^ 3 * (1 - 3 * x + x ^ 2) ^ 2 * A = x ^ 4 * ((1 - x) ^ 2 + x) := by
  have h1 : (1 - x) * P1 = x := by linear_combination e1
  have h2 : (1 - x) ^ 3 * P2 = x ^ 2 := by
    linear_combination (1 - x) ^ 2 * e2 + x * (1 + (1 - x) * P1) * h1
  have hS : (1 - x) * (1 - 3 * x + x ^ 2) * S = x ^ 2 := by
    linear_combination (1 - x) ^ 2 * eS + (x * (1 - x) * S + x * (1 + (1 - x) * P1)) * h1
  linear_combination ((1 - x) ^ 4 * (1 - 3 * x + x ^ 2)) * eA
    + ((1 - x) ^ 3 * (1 - 3 * x + x ^ 2) * x * A
        + x * (1 - x) * (1 - 3 * x + x ^ 2) * S * (1 - x) ^ 2) * h1
    + (x * (1 - x) * (1 - 3 * x + x ^ 2) * S) * h2
    + (x * ((1 - x) ^ 2 * x + x ^ 2)) * hS

theorem fA_good (b : BinaryTree Unit) : ((if Good b then 1 else 0 : ℕ) : ℤ) = fA b := by
  have h := good_iff b
  unfold fA
  revert h
  generalize st b = s
  intro h
  cases s <;> simp_all [wA]

/-- The generating function of the sequence is `X` times that of the good class. -/
theorem mk_a : PowerSeries.mk (fun n : ℕ => (a n : ℤ)) = X * G fA := by
  ext n
  cases n with
  | zero => simp [a_zero]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [G, PowerSeries.coeff_mk]
    rw [a_succ, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun b _ => fA_good b

theorem gf :
    PowerSeries.mk (fun n : ℕ => (a n : ℤ)) *
        (((X : PowerSeries ℤ) - 1) ^ 3 * ((X : PowerSeries ℤ) ^ 2 - 3 * X + 1) ^ 2) =
      (X : PowerSeries ℤ) ^ 5 * (-(X : PowerSeries ℤ) ^ 2 + X - 1) := by
  have h := alg (X : PowerSeries ℤ) (G f1) (G f2) (G fS) (G fA) E1 E2 ES EA
  rw [mk_a]
  linear_combination (-(X : PowerSeries ℤ)) * h

/-! ## Part 4. Coefficients -/

theorem coeff_natmul (k : ℕ) (p : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n ((k : PowerSeries ℤ) * p) = (k : ℤ) * PowerSeries.coeff n p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, map_add, ih]
    push_cast
    ring

theorem cf (k d : ℕ) :
    PowerSeries.coeff (d + k) (PowerSeries.mk (fun n : ℕ => (a n : ℤ)) * X ^ k) = (a d : ℤ) := by
  rw [PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_mk]

/-- The generating function identity with the denominator expanded. -/
theorem gf_expanded :
    PowerSeries.mk (fun n : ℕ => (a n : ℤ)) * X ^ 7
      - ((9 : ℕ) : PowerSeries ℤ) * (PowerSeries.mk (fun n : ℕ => (a n : ℤ)) * X ^ 6)
      + ((32 : ℕ) : PowerSeries ℤ) * (PowerSeries.mk (fun n : ℕ => (a n : ℤ)) * X ^ 5)
      - ((58 : ℕ) : PowerSeries ℤ) * (PowerSeries.mk (fun n : ℕ => (a n : ℤ)) * X ^ 4)
      + ((58 : ℕ) : PowerSeries ℤ) * (PowerSeries.mk (fun n : ℕ => (a n : ℤ)) * X ^ 3)
      - ((32 : ℕ) : PowerSeries ℤ) * (PowerSeries.mk (fun n : ℕ => (a n : ℤ)) * X ^ 2)
      + ((9 : ℕ) : PowerSeries ℤ) * (PowerSeries.mk (fun n : ℕ => (a n : ℤ)) * X ^ 1)
      - PowerSeries.mk (fun n : ℕ => (a n : ℤ)) * X ^ 0
      = (X : PowerSeries ℤ) ^ 6 - X ^ 5 - X ^ 7 := by
  push_cast
  linear_combination gf

/-- The recurrence with its inhomogeneous term, valid for every index: coefficient `m + 7` of the
expanded identity. -/
theorem rec7 (m : ℕ) :
    (a m : ℤ) - 9 * a (m + 1) + 32 * a (m + 2) - 58 * a (m + 3) + 58 * a (m + 4)
      - 32 * a (m + 5) + 9 * a (m + 6) - a (m + 7)
      = -(if m = 0 then 1 else 0) := by
  have h := congrArg (PowerSeries.coeff (m + 7)) gf_expanded
  simp only [map_sub, map_add, coeff_natmul, PowerSeries.coeff_X_pow] at h
  rw [cf 7 m, show m + 7 = (m + 1) + 6 from rfl, cf 6 (m + 1)] at h
  rw [show m + 1 + 6 = (m + 2) + 5 from rfl, cf 5 (m + 2)] at h
  rw [show m + 2 + 5 = (m + 3) + 4 from rfl, cf 4 (m + 3)] at h
  rw [show m + 3 + 4 = (m + 4) + 3 from rfl, cf 3 (m + 4)] at h
  rw [show m + 4 + 3 = (m + 5) + 2 from rfl, cf 2 (m + 5)] at h
  rw [show m + 5 + 2 = (m + 6) + 1 from rfl, cf 1 (m + 6)] at h
  rw [show m + 6 + 1 = (m + 7) + 0 from rfl, cf 0 (m + 7)] at h
  push_cast at h
  linarith

/-- Every coefficient of the expanded identity. -/
theorem cf' (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk (fun n : ℕ => (a n : ℤ)) * X ^ k) =
      if k ≤ n then (a (n - k) : ℤ) else 0 := by
  rw [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]

theorem recAll (n : ℕ) :
    (if 7 ≤ n then (a (n - 7) : ℤ) else 0) - 9 * (if 6 ≤ n then (a (n - 6) : ℤ) else 0)
      + 32 * (if 5 ≤ n then (a (n - 5) : ℤ) else 0) - 58 * (if 4 ≤ n then (a (n - 4) : ℤ) else 0)
      + 58 * (if 3 ≤ n then (a (n - 3) : ℤ) else 0) - 32 * (if 2 ≤ n then (a (n - 2) : ℤ) else 0)
      + 9 * (if 1 ≤ n then (a (n - 1) : ℤ) else 0) - (if 0 ≤ n then (a (n - 0) : ℤ) else 0)
      = (if n = 6 then 1 else 0) - (if n = 5 then 1 else 0) - (if n = 7 then 1 else 0) := by
  have h := congrArg (PowerSeries.coeff n) gf_expanded
  simp only [map_sub, map_add, coeff_natmul, cf', PowerSeries.coeff_X_pow] at h
  push_cast at h
  linarith

/-! ## Controls: the entry's first terms, from the definition -/

theorem a1 : a 1 = 0 := by
  have h := recAll 1
  norm_num [a_zero] at h
  omega


end OMA.P_oeis_a358588

/-- A358588: Chai Wah Wu's recurrence and generating function. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a358588.main := by
  refine ⟨?_, OMA.P_oeis_a358588.gf⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  have h := OMA.P_oeis_a358588.rec7 (m + 1)
  have h0 : ¬ (m + 1 = 0) := by omega
  rw [if_neg h0] at h
  simp only [Nat.add_assoc, Nat.reduceAdd] at h
  have e1 : m + 8 - 1 = m + 7 := by omega
  have e2 : m + 8 - 2 = m + 6 := by omega
  have e3 : m + 8 - 3 = m + 5 := by omega
  have e4 : m + 8 - 4 = m + 4 := by omega
  have e5 : m + 8 - 5 = m + 3 := by omega
  have e6 : m + 8 - 6 = m + 2 := by omega
  have e7 : m + 8 - 7 = m + 1 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7]
  linarith
