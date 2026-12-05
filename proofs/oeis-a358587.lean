import OMAStatements.S_oeis_a358587

/-!
# OEIS A358587: proof of Chai Wah Wu's recurrence and generating function

Proof: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Outline.
1. A forest is read off a binary tree (left subtree: the children of the first tree; right
   subtree: the rest of the forest). This is a bijection, so `a (n + 1)` is the number of binary
   trees with `n` nodes whose forest `f` is sorted and satisfies
   `1 + height f = [f nonempty] + internal f`.
2. Sortedness, height and the number of internal nodes are followed by a six-state automaton on
   binary trees (`rs`). Its invariant (`rinv`) is checked case by case by `omega`; the facts about
   the comparison of trees it uses are `hcA` to `hcE`. The trees counted are those in class `G`.
3. The transition table gives linear equations between generating functions. One transition
   compares the sizes of two stars; its series is computed separately (`hD`).
4. The equations are solved by `linear_combination`; taking coefficients gives the recurrence,
   and the entry's first terms as controls.
-/

open OMA.S_oeis_a358587

namespace OMA.P_oeis_a358587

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

theorem phi_inj : Function.Injective (fun b : BinaryTree Unit => OTree.node (toF b)) := by
  intro b c h
  simp only [OTree.node.injEq] at h
  exact toF_inj b c h


/-! ## Part 2. Sortedness on binary trees -/

/-- Comparison of the forests of two binary trees. -/
def cmpB (l m : BinaryTree Unit) : Ordering := (toF l).cmp (toF m)

theorem cmpB_nil_nil : cmpB .nil .nil = .eq := by
  simp only [cmpB, toF, OForest.cmp]
theorem cmpB_nil_node (v : Unit) (l r : BinaryTree Unit) : cmpB .nil (.node v l r) = .lt := by
  simp only [cmpB, toF, OForest.cmp]
theorem cmpB_node_nil (v : Unit) (l r : BinaryTree Unit) : cmpB (.node v l r) .nil = .gt := by
  simp only [cmpB, toF, OForest.cmp]
theorem cmpB_node_node (v w : Unit) (l1 r1 l2 r2 : BinaryTree Unit) :
    cmpB (.node v l1 r1) (.node w l2 r2) = (cmpB l1 l2).then (cmpB r1 r2) := by
  simp only [cmpB, toF, OForest.cmp, OTree.cmp]

/-- The left subtree (the children of the first tree of the forest). -/
def lft : BinaryTree Unit → BinaryTree Unit
  | .nil => .nil
  | .node _ l _ => l

/-- The head condition: the tree with children `l` is not smaller than the first tree of `r`. -/
def hc (l : BinaryTree Unit) : BinaryTree Unit → Prop
  | .nil => True
  | .node _ l2 _ => cmpB l l2 ≠ .lt

/-- Sortedness of the forest of a binary tree. -/
def bcan : BinaryTree Unit → Prop
  | .nil => True
  | .node _ l r => bcan l ∧ bcan r ∧ hc l r

theorem below_iff (l r : BinaryTree Unit) :
    OForest.Below (OTree.node (toF l)) (toF r) ↔ hc l r := by
  cases r with
  | nil => simp only [toF, OForest.Below, hc]
  | node v l2 r2 => simp only [toF, OForest.Below, hc, cmpB, OTree.cmp]

theorem sorted_iff (b : BinaryTree Unit) : (toF b).Sorted ↔ bcan b := by
  induction b with
  | nil => simp only [toF, OForest.Sorted, bcan]
  | node v l r ihl ihr =>
    simp only [toF, OForest.Sorted, OTree.Sorted, bcan, below_iff, ihl, ihr]

theorem gen (b : BinaryTree Unit) :
    bh b ≤ bi b + 1 ∧ ne b ≤ bh b ∧ ne b ≤ 1 ∧ (bh b = 0 → bi b = 0) ∧ (bh b = 0 ∨ ne b = 1) := by
  induction b with
  | nil => simp [bh, bi, ne]
  | node v l r ihl ihr =>
    obtain ⟨a1, a2, a3, a4, a5⟩ := ihl
    obtain ⟨b1, b2, b3, b4, b5⟩ := ihr
    have hne : ne (BinaryTree.node v l r) = 1 := rfl
    have hbh : bh (BinaryTree.node v l r) = max (1 + bh l) (bh r) := rfl
    have hbi : bi (BinaryTree.node v l r) = ne l + bi l + bi r := rfl
    rw [hne, hbh, hbi]
    have m1 := le_max_left (1 + bh l) (bh r)
    have m2 : max (1 + bh l) (bh r) ≤ ne l + bi l + bi r + 1 := max_le (by omega) (by omega)
    exact ⟨m2, by omega, le_refl 1, fun h => by omega, Or.inr rfl⟩

theorem bh_zero (b : BinaryTree Unit) (h : bh b = 0) : b = .nil := by
  cases b with
  | nil => rfl
  | node v l r =>
    simp only [bh] at h
    omega

/-- Comparing a forest of leaves with any forest. -/
theorem cmp_comb : ∀ (l c : BinaryTree Unit), bh l ≤ 1 →
    (cmpB l c ≠ .lt ↔ (bh c ≤ 1 ∧ c.numNodes ≤ l.numNodes))
  | .nil, .nil, _ => by
    rw [cmpB_nil_nil]
    exact ⟨fun _ => ⟨by simp [bh], le_refl _⟩, fun _ => by decide⟩
  | .nil, .node v c1 c2, _ => by
    rw [cmpB_nil_node]
    constructor
    · intro h'
      exact absurd rfl h'
    · rintro ⟨_, h'⟩
      simp only [BinaryTree.numNodes] at h'
      omega
  | .node v l1 r1, .nil, _ => by
    rw [cmpB_node_nil]
    exact ⟨fun _ => ⟨by simp [bh], by simp [BinaryTree.numNodes]⟩, fun _ => by decide⟩
  | .node v l1 r1, .node w c1 c2, h => by
    simp only [bh] at h
    have hl1 : l1 = .nil := bh_zero l1 (by omega)
    subst hl1
    have hr1 : bh r1 ≤ 1 := by omega
    have ih := cmp_comb r1 c2 hr1
    cases c1 with
    | nil =>
      rw [cmpB_node_node, cmpB_nil_nil]
      show cmpB r1 c2 ≠ .lt ↔ _
      rw [ih]
      simp only [bh, BinaryTree.numNodes]
      omega
    | node x c11 c12 =>
      rw [cmpB_node_node, cmpB_nil_node]
      show Ordering.lt ≠ .lt ↔ _
      constructor
      · intro h'
        exact absurd rfl h'
      · rintro ⟨h', _⟩
        exfalso
        simp only [bh] at h'
        omega

theorem hc_right_nil (l : BinaryTree Unit) : cmpB l .nil ≠ .lt := by
  cases l with
  | nil => rw [cmpB_nil_nil]; decide
  | node v a b => rw [cmpB_node_nil]; decide

theorem hcA (l r : BinaryTree Unit) (h : ne r = 0) : hc l r := by
  cases r with
  | nil => simp only [hc]
  | node v l2 r2 => simp [ne] at h

theorem hcB (l r : BinaryTree Unit) (h : bh (lft r) = 0) : hc l r := by
  cases r with
  | nil => simp only [hc]
  | node v l2 r2 =>
    have h2 : l2 = .nil := bh_zero l2 h
    subst h2
    exact hc_right_nil l

theorem hcC (l r : BinaryTree Unit) (h : bh l = 0) : hc l r ↔ bh (lft r) = 0 := by
  have hl : l = .nil := bh_zero l h
  subst hl
  cases r with
  | nil => exact ⟨fun _ => rfl, fun _ => trivial⟩
  | node v l2 r2 =>
    show cmpB .nil l2 ≠ .lt ↔ bh l2 = 0
    cases l2 with
    | nil =>
      rw [cmpB_nil_nil]
      exact ⟨fun _ => rfl, fun _ => by decide⟩
    | node w c d =>
      rw [cmpB_nil_node]
      constructor
      · intro h'
        exact absurd rfl h'
      · intro h'
        exfalso
        simp only [bh] at h'
        omega

theorem hcD (l r : BinaryTree Unit) (h : bh l = 1) (hr : ne r = 1) :
    hc l r ↔ (bh (lft r) ≤ 1 ∧ (lft r).numNodes ≤ l.numNodes) := by
  cases r with
  | nil => simp [ne] at hr
  | node v l2 r2 => exact cmp_comb l l2 (by omega)

theorem hcE (l r : BinaryTree Unit) (h1 : 1 ≤ bh (lft l)) (h2 : bh (lft r) ≤ 1) : hc l r := by
  cases r with
  | nil => simp only [hc]
  | node v l2 r2 =>
    show cmpB l l2 ≠ .lt
    cases l with
    | nil => simp [lft, bh] at h1
    | node w a b =>
      have h1' : 1 ≤ bh a := h1
      have h2' : bh l2 ≤ 1 := h2
      cases l2 with
      | nil => rw [cmpB_node_nil]; decide
      | node x c d =>
        simp only [bh] at h2'
        have hc0 : c = .nil := bh_zero c (by omega)
        subst hc0
        cases a with
        | nil => simp [bh] at h1'
        | node y a1 a2 =>
          rw [cmpB_node_node, cmpB_node_nil]
          show Ordering.gt ≠ .lt
          decide

open Classical in
/-- `1` if the forest is sorted, else `0`. -/
noncomputable def cn (b : BinaryTree Unit) : ℕ := if bcan b then 1 else 0
open Classical in
/-- `1` if the head condition holds, else `0`. -/
noncomputable def xn (l r : BinaryTree Unit) : ℕ := if hc l r then 1 else 0
/-- `1` if the first tree of `r` has at most as many children as `l` has nodes. -/
def fn (l r : BinaryTree Unit) : ℕ := if (lft r).numNodes ≤ l.numNodes then 1 else 0

theorem cn_eq_one (b : BinaryTree Unit) : cn b = 1 ↔ bcan b := by
  unfold cn
  split_ifs with h <;> simp [h]
theorem cn_le (b : BinaryTree Unit) : cn b ≤ 1 := by
  unfold cn
  split_ifs <;> omega
theorem xn_eq_one (l r : BinaryTree Unit) : xn l r = 1 ↔ hc l r := by
  unfold xn
  split_ifs with h <;> simp [h]
theorem fn_eq_one (l r : BinaryTree Unit) : fn l r = 1 ↔ (lft r).numNodes ≤ l.numNodes := by
  unfold fn
  split_ifs with h <;> simp [h]
theorem cn_node (v : Unit) (l r : BinaryTree Unit) :
    cn (.node v l r) = 1 ↔ (cn l = 1 ∧ cn r = 1 ∧ xn l r = 1) := by
  simp only [cn_eq_one, xn_eq_one, bcan]

/-! ## Part 3. The automaton -/

/-- Classes of sorted forests. `Z`: empty. `L`: leaves only. `S1`: a star, then leaves. `S2`: a
tree of height at least 3 with all internal nodes on one path, then leaves. `G`: the forests of
children of the trees counted. `B`: everything else. -/
inductive RS
  | Z | L | S1 | S2 | G | B
  deriving DecidableEq

/-- The class of `cons (node l) r`; the flag says that the first tree of `r` has at most as many
children as `l` has nodes. -/
def rδ : RS → RS → Bool → RS
  | .Z, .Z, _ => .L
  | .Z, .L, _ => .L
  | .Z, .S1, _ => .B
  | .Z, .S2, _ => .B
  | .Z, .G, _ => .B
  | .Z, .B, _ => .B
  | .L, .Z, _ => .S1
  | .L, .L, _ => .S1
  | .L, .S1, true => .G
  | .L, .S1, false => .B
  | .L, .S2, _ => .B
  | .L, .G, _ => .B
  | .L, .B, _ => .B
  | .S1, .Z, _ => .S2
  | .S1, .L, _ => .S2
  | .S1, .S1, _ => .G
  | .S1, .S2, _ => .B
  | .S1, .G, _ => .B
  | .S1, .B, _ => .B
  | .S2, .Z, _ => .S2
  | .S2, .L, _ => .S2
  | .S2, .S1, _ => .G
  | .S2, .S2, _ => .B
  | .S2, .G, _ => .B
  | .S2, .B, _ => .B
  | .G, .Z, _ => .G
  | .G, .L, _ => .G
  | .G, .S1, _ => .B
  | .G, .S2, _ => .B
  | .G, .G, _ => .B
  | .G, .B, _ => .B
  | .B, .Z, _ => .B
  | .B, .L, _ => .B
  | .B, .S1, _ => .B
  | .B, .S2, _ => .B
  | .B, .G, _ => .B
  | .B, .B, _ => .B

/-- The class of the forest of a binary tree. -/
def rs : BinaryTree Unit → RS
  | .nil => .Z
  | .node _ l r => rδ (rs l) (rs r) (decide ((lft r).numNodes ≤ l.numNodes))

/-- What a class says about: sortedness `c` (1 or 0), height `h`, internal nodes `i`,
nonemptiness `k`, and the height `e` of the forest of children of the first tree. -/
def RInv : RS → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | .Z, c, h, i, k, e => c = 1 ∧ h = 0 ∧ i = 0 ∧ k = 0 ∧ e = 0
  | .L, c, h, i, k, e => c = 1 ∧ h = 1 ∧ i = 0 ∧ k = 1 ∧ e = 0
  | .S1, c, h, i, k, e => c = 1 ∧ h = 2 ∧ i = 1 ∧ k = 1 ∧ e = 1
  | .S2, c, h, i, k, e => c = 1 ∧ 3 ≤ h ∧ i + 1 = h ∧ k = 1 ∧ 2 ≤ e
  | .G, c, h, i, k, e => c = 1 ∧ 2 ≤ h ∧ i = h ∧ k = 1 ∧ 1 ≤ e
  | .B, c, h, i, k, _ => (c = 0 ∨ h + 1 ≤ i) ∧ k = 1

theorem rstep (s1 s2 : RS) (fb : Bool) (c1 h1 i1 k1 e1 c2 h2 i2 k2 e2 c x fl : ℕ)
    (H1 : RInv s1 c1 h1 i1 k1 e1) (H2 : RInv s2 c2 h2 i2 k2 e2)
    (g1 : h1 ≤ i1 + 1 ∧ k1 ≤ h1 ∧ k1 ≤ 1 ∧ (h1 = 0 → i1 = 0) ∧ (h1 = 0 ∨ k1 = 1))
    (g2 : h2 ≤ i2 + 1 ∧ k2 ≤ h2 ∧ k2 ≤ 1 ∧ (h2 = 0 → i2 = 0) ∧ (h2 = 0 ∨ k2 = 1))
    (hcle : c ≤ 1) (hc' : c = 1 ↔ (c1 = 1 ∧ c2 = 1 ∧ x = 1))
    (hfb : fb = true ↔ fl = 1)
    (ha : k2 = 0 → x = 1) (hb : e2 = 0 → x = 1) (hcc : h1 = 0 → (x = 1 ↔ e2 = 0))
    (hd : h1 = 1 → k2 = 1 → (x = 1 ↔ (e2 ≤ 1 ∧ fl = 1)))
    (he : 1 ≤ e1 → e2 ≤ 1 → x = 1) :
    RInv (rδ s1 s2 fb) c (max (1 + h1) h2) (k1 + i1 + i2) 1 h1 := by
  cases fb <;> simp at hfb <;> cases s1 <;> cases s2 <;>
    simp only [RInv, rδ, and_true, true_and] at H1 H2 ⊢ <;> omega

theorem rinv (b : BinaryTree Unit) :
    RInv (rs b) (cn b) (bh b) (bi b) (ne b) (bh (lft b)) := by
  induction b with
  | nil => simp [rs, RInv, cn, bcan, bh, bi, ne, lft]
  | node v l r ihl ihr =>
    exact rstep (rs l) (rs r) (decide ((lft r).numNodes ≤ l.numNodes))
      _ _ _ _ _ _ _ _ _ _ (cn (.node v l r)) (xn l r) (fn l r) ihl ihr (gen l) (gen r)
      (cn_le _) (cn_node v l r)
      (by rw [decide_eq_true_iff, fn_eq_one])
      (fun h => (xn_eq_one l r).mpr (hcA l r h))
      (fun h => (xn_eq_one l r).mpr (hcB l r h))
      (fun h => (xn_eq_one l r).trans (hcC l r h))
      (fun h h' => (xn_eq_one l r).trans
        ((hcD l r h h').trans (and_congr Iff.rfl (fn_eq_one l r).symm)))
      (fun h h' => (xn_eq_one l r).mpr (hcE l r h h'))

/-- The trees counted are exactly those whose forest of children is in class `G`. -/
theorem good_iff (b : BinaryTree Unit) :
    (bcan b ∧ 1 + bh b = ne b + bi b) ↔ rs b = .G := by
  have H := rinv b
  have g := gen b
  have hl := cn_le b
  rw [← cn_eq_one b]
  revert H
  generalize rs b = s
  intro H
  cases s <;> simp only [RInv] at H <;> simp <;> omega

theorem set_eq (n : ℕ) :
    {t : OTree | t.Sorted ∧ t.nodes = n + 1 ∧ t.height = t.internal} =
      (fun b : BinaryTree Unit => OTree.node (toF b)) ''
        (((BinaryTree.treesOfNumNodesEq n).filter (fun b => rs b = .G) :
          Finset (BinaryTree Unit)) : Set (BinaryTree Unit)) := by
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_image, Finset.coe_filter,
    BinaryTree.mem_treesOfNumNodesEq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨b, rfl⟩ := surjT t
    refine ⟨b, ⟨?_, ?_⟩, rfl⟩
    · simp only [OTree.nodes, toF_nodes] at h1
      omega
    · rw [node_internal, toF_internal] at h2
      simp only [OTree.height, toF_height] at h2
      simp only [OTree.Sorted, sorted_iff] at h0
      exact (good_iff b).mp ⟨h0, h2⟩
  · rintro ⟨b, ⟨h1, h2⟩, rfl⟩
    have hg := (good_iff b).mpr h2
    refine ⟨?_, ?_, ?_⟩
    · simp only [OTree.Sorted, sorted_iff]
      exact hg.1
    · simp only [OTree.nodes, toF_nodes]
      omega
    · rw [node_internal, toF_internal]
      simp only [OTree.height, toF_height]
      exact hg.2

theorem a_succ (n : ℕ) :
    a (n + 1) = ((BinaryTree.treesOfNumNodesEq n).filter (fun b => rs b = .G)).card := by
  unfold a
  rw [set_eq n, Set.ncard_image_of_injective _ phi_inj, Set.ncard_coe_finset]

theorem a_zero : a 0 = 0 := by
  unfold a
  have h : {t : OTree | t.Sorted ∧ t.nodes = 0 ∧ t.height = t.internal} = ∅ := by
    ext t
    cases t with
    | node cs =>
      simp only [Set.mem_setOf_eq, OTree.nodes, Set.mem_empty_iff_false, iff_false]
      omega
  rw [h, Set.ncard_empty]

/-! ## Part 4. Counting by generating functions -/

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


theorem G_coeff (f : BinaryTree Unit → ℤ) (n : ℕ) :
    PowerSeries.coeff n (G f) = ∑ b ∈ BinaryTree.treesOfNumNodesEq n, f b := by
  simp only [G, PowerSeries.coeff_mk]

/-- A weight on pairs of subtrees, as a weight on trees. -/
def prF (F : BinaryTree Unit → BinaryTree Unit → ℤ) : BinaryTree Unit → ℤ
  | .nil => 0
  | .node _ l r => F l r

theorem sum_prF (F : BinaryTree Unit → BinaryTree Unit → ℤ) (n : ℕ) :
    ∑ b ∈ BinaryTree.treesOfNumNodesEq (n + 1), prF F b =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1,
        ∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2, F l r := by
  rw [BinaryTree.treesOfNumNodesEq_succ, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ij _ => ?_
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

def wZ : RS → ℤ
  | .Z => 1
  | _ => 0
def wL : RS → ℤ
  | .L => 1
  | _ => 0
def wS1 : RS → ℤ
  | .S1 => 1
  | _ => 0
def wS : RS → ℤ
  | .S1 => 1
  | .S2 => 1
  | _ => 0
def wG : RS → ℤ
  | .G => 1
  | _ => 0

theorem wZ_δ (s1 s2 : RS) (f : Bool) : wZ (rδ s1 s2 f) = 0 := by
  cases s1 <;> cases s2 <;> cases f <;> rfl
theorem wL_δ (s1 s2 : RS) (f : Bool) : wL (rδ s1 s2 f) = wZ s1 * wZ s2 + wZ s1 * wL s2 := by
  cases s1 <;> cases s2 <;> cases f <;> rfl
theorem wS1_δ (s1 s2 : RS) (f : Bool) : wS1 (rδ s1 s2 f) = wL s1 * wZ s2 + wL s1 * wL s2 := by
  cases s1 <;> cases s2 <;> cases f <;> rfl
theorem wS_δ (s1 s2 : RS) (f : Bool) :
    wS (rδ s1 s2 f) = wL s1 * wZ s2 + wL s1 * wL s2 + wS s1 * wZ s2 + wS s1 * wL s2 := by
  cases s1 <;> cases s2 <;> cases f <;> rfl
theorem wG_δ (s1 s2 : RS) (f : Bool) :
    wG (rδ s1 s2 f) =
      wG s1 * wZ s2 + wG s1 * wL s2 + wS s1 * wS1 s2 + wL s1 * wS1 s2 * cond f 1 0 := by
  cases s1 <;> cases s2 <;> cases f <;> rfl

def fZ (b : BinaryTree Unit) : ℤ := wZ (rs b)
def fL (b : BinaryTree Unit) : ℤ := wL (rs b)
def fS1 (b : BinaryTree Unit) : ℤ := wS1 (rs b)
def fS (b : BinaryTree Unit) : ℤ := wS (rs b)
def fG (b : BinaryTree Unit) : ℤ := wG (rs b)

/-- The weight of the forests `star, star, leaves` with the first star at least as large as the
second: the one place where two subtrees are compared by size. -/
def fD : BinaryTree Unit → ℤ
  | .nil => 0
  | .node _ l r => fL l * fS1 r * cond (decide ((lft r).numNodes ≤ l.numNodes)) 1 0

theorem GZ : G fZ = 1 := by
  ext n
  cases n with
  | zero => simp [G, fZ, rs, wZ]
  | succ n =>
    have h : ∑ b ∈ BinaryTree.treesOfNumNodesEq (n + 1), fZ b = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      cases b with
      | nil => simp [BinaryTree.mem_treesOfNumNodesEq] at hb
      | node _ l r => exact wZ_δ (rs l) (rs r) _
    simp [G, h]

theorem fL_eq (b : BinaryTree Unit) : fL b = pr fZ fZ b + pr fZ fL b := by
  cases b with
  | nil => rfl
  | node _ l r => exact wL_δ (rs l) (rs r) _
theorem fS1_eq (b : BinaryTree Unit) : fS1 b = pr fL fZ b + pr fL fL b := by
  cases b with
  | nil => rfl
  | node _ l r => exact wS1_δ (rs l) (rs r) _
theorem fS_eq (b : BinaryTree Unit) :
    fS b = pr fL fZ b + pr fL fL b + pr fS fZ b + pr fS fL b := by
  cases b with
  | nil => rfl
  | node _ l r => exact wS_δ (rs l) (rs r) _
theorem fG_eq (b : BinaryTree Unit) :
    fG b = pr fG fZ b + pr fG fL b + pr fS fS1 b + fD b := by
  cases b with
  | nil => rfl
  | node _ l r => exact wG_δ (rs l) (rs r) _

theorem EL : G fL = X * (1 * 1) + X * (1 * G fL) := by
  conv_lhs => rw [G_congr fL_eq]
  simp only [G_add, G_pr, GZ]
theorem ES1 : G fS1 = X * (G fL * 1) + X * (G fL * G fL) := by
  conv_lhs => rw [G_congr fS1_eq]
  simp only [G_add, G_pr, GZ]
theorem ES : G fS = X * (G fL * 1) + X * (G fL * G fL) + X * (G fS * 1) + X * (G fS * G fL) := by
  conv_lhs => rw [G_congr fS_eq]
  simp only [G_add, G_pr, GZ]
theorem EG : G fG = X * (G fG * 1) + X * (G fG * G fL) + X * (G fS * G fS1) + G fD := by
  conv_lhs => rw [G_congr fG_eq]
  simp only [G_add, G_pr, GZ]

/-! ### The compared pair of stars -/

/-- Coefficients of the series of forests of leaves. -/
theorem ell (a : ℕ) : PowerSeries.coeff a (G fL) = if a = 0 then 0 else 1 := by
  induction a with
  | zero =>
    rw [EL]
    simp
  | succ n ih =>
    rw [EL, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    simp only [mul_one, one_mul, ih, PowerSeries.coeff_one]
    cases n <;> simp

/-- Forests of at most `i` leaves, nonempty. -/
def fLi (i : ℕ) (l : BinaryTree Unit) : ℤ := fL l * cond (decide (l.numNodes ≤ i)) 1 0

/-- Forests `star, leaves` whose star has at most `i` leaves. -/
def gi (i : ℕ) (r : BinaryTree Unit) : ℤ := fS1 r * cond (decide ((lft r).numNodes ≤ i)) 1 0

theorem gi_eq (i : ℕ) (b : BinaryTree Unit) : gi i b = pr (fLi i) fZ b + pr (fLi i) fL b := by
  cases b with
  | nil => simp [gi, fS1, rs, wS1, pr]
  | node v l r =>
    show wS1 (rδ (rs l) (rs r) _) * cond (decide (l.numNodes ≤ i)) 1 0 =
      fL l * cond (decide (l.numNodes ≤ i)) 1 0 * fZ r
        + fL l * cond (decide (l.numNodes ≤ i)) 1 0 * fL r
    rw [wS1_δ]
    simp only [fL, fZ]
    ring

theorem cLi (i a : ℕ) :
    PowerSeries.coeff a (G (fLi i)) = if a = 0 then 0 else if a ≤ i then 1 else 0 := by
  rw [G_coeff]
  have h : ∀ l ∈ BinaryTree.treesOfNumNodesEq a,
      fLi i l = fL l * cond (decide (a ≤ i)) 1 0 := by
    intro l hl
    rw [BinaryTree.mem_treesOfNumNodesEq] at hl
    simp only [fLi, hl]
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul, ← G_coeff, ell]
  by_cases h0 : a = 0 <;> by_cases h1 : a ≤ i <;> simp [h0, h1]

/-- `star, leaves` with a bounded star, without the root factor. -/
noncomputable def Pi (i : ℕ) : PowerSeries ℤ := G (fLi i) * (1 + G fL)

theorem hP (i : ℕ) : (1 - X) * Pi i = G (fLi i) := by
  unfold Pi
  linear_combination (G (fLi i)) * EL

theorem Ggi (i : ℕ) : G (gi i) = X * Pi i := by
  conv_lhs => rw [G_congr (gi_eq i)]
  simp only [G_add, G_pr, GZ]
  unfold Pi
  ring

/-- `min i j` as an integer. -/
def mn (i j : ℕ) : ℤ := if i ≤ j then (i : ℤ) else (j : ℤ)

theorem cP (i j : ℕ) : PowerSeries.coeff j (Pi i) = mn i j := by
  induction j with
  | zero =>
    have h := congrArg (PowerSeries.coeff 0) (hP i)
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero, cLi] at h
    rw [h, if_pos rfl]
    unfold mn
    split_ifs with h' <;> omega
  | succ j ih =>
    have h := congrArg (PowerSeries.coeff (j + 1)) (hP i)
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, cLi, ih] at h
    rw [if_neg (Nat.succ_ne_zero j)] at h
    simp only [mn] at h ⊢
    split_ifs at h ⊢ <;> omega

theorem gamma0 (i : ℕ) : PowerSeries.coeff 0 (G (gi i)) = 0 := by
  rw [Ggi, PowerSeries.coeff_zero_X_mul]
theorem gamma (i j : ℕ) : PowerSeries.coeff (j + 1) (G (gi i)) = mn i j := by
  rw [Ggi, PowerSeries.coeff_succ_X_mul, cP]

theorem term (k m : ℕ) :
    PowerSeries.coeff k (G fL) * PowerSeries.coeff m (G (gi k)) = ((min k (m - 1) : ℕ) : ℤ) := by
  rw [ell]
  cases m with
  | zero =>
    rw [gamma0]
    simp
  | succ m =>
    rw [gamma]
    have hm : m + 1 - 1 = m := by omega
    rw [hm]
    simp only [mn]
    by_cases hk : k ≤ m
    · rw [Nat.min_eq_left hk, if_pos hk]
      by_cases h0 : k = 0
      · simp [h0]
      · simp [h0]
    · rw [Nat.min_eq_right (by omega), if_neg hk]
      have h0 : k ≠ 0 := by omega
      simp [h0]

/-- The number of forests `star, star, leaves` with `n + 1` nodes and the stars in order. -/
def q (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), min k (n - k - 1)

theorem cD0 : PowerSeries.coeff 0 (G fD) = 0 := by
  simp [G, fD]

theorem cD (n : ℕ) : PowerSeries.coeff (n + 1) (G fD) = (q n : ℤ) := by
  have hfD : ∀ b, fD b = prF (fun l r =>
      fL l * fS1 r * cond (decide ((lft r).numNodes ≤ l.numNodes)) 1 0) b := by
    intro b
    cases b <;> rfl
  rw [G_coeff, Finset.sum_congr rfl (fun b _ => hfD b), sum_prF]
  have hin : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      (∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1, ∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2,
        fL l * fS1 r * cond (decide ((lft r).numNodes ≤ l.numNodes)) 1 0)
      = PowerSeries.coeff ij.1 (G fL) * PowerSeries.coeff ij.2 (G (gi ij.1)) := by
    intro ij _
    have h1 : ∀ l ∈ BinaryTree.treesOfNumNodesEq ij.1,
        (∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2,
          fL l * fS1 r * cond (decide ((lft r).numNodes ≤ l.numNodes)) 1 0)
        = fL l * PowerSeries.coeff ij.2 (G (gi ij.1)) := by
      intro l hl
      rw [BinaryTree.mem_treesOfNumNodesEq] at hl
      rw [G_coeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hl]
      simp only [gi]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← G_coeff]
  rw [Finset.sum_congr rfl hin, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold q
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ => term k (n - k)

theorem q_zero : q 0 = 0 := by decide
theorem q_one : q 1 = 0 := by decide

theorem q_step (n : ℕ) : q (n + 2) = q n + n := by
  have hq : q (n + 2) = ∑ k ∈ Finset.range (n + 2 + 1), min k (n + 2 - k - 1) := rfl
  have hq0 : q n = ∑ k ∈ Finset.range (n + 1), min k (n - k - 1) := rfl
  have h1 : ∑ k ∈ Finset.range (n + 1), min (k + 1) (n + 2 - (k + 1) - 1) =
      ∑ k ∈ Finset.range (n + 1), (min k (n - k - 1) + if k < n then 1 else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    split_ifs <;> omega
  have h2 : ∑ k ∈ Finset.range (n + 1), (if k < n then 1 else 0) = n := by
    rw [Finset.sum_range_succ, if_neg (lt_irrefl n), add_zero,
      Finset.sum_congr rfl (fun k hk => if_pos (Finset.mem_range.mp hk))]
    simp
  rw [hq, Finset.sum_range_succ', Finset.sum_range_succ, h1, Finset.sum_add_distrib, h2, hq0]
  omega

theorem coeff_natmul (k : ℕ) (p : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n ((k : PowerSeries ℤ) * p) = (k : ℤ) * PowerSeries.coeff n p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, map_add, ih]
    push_cast
    ring


/-- Coefficients of the compared-stars series. -/
def dd : ℕ → ℤ
  | 0 => 0
  | n + 1 => (q n : ℤ)

theorem dd_coeff (k : ℕ) : PowerSeries.coeff k (G fD) = dd k := by
  cases k with
  | zero => exact cD0
  | succ n => exact cD n

theorem hD : G fD * ((1 - X) ^ 2 * (1 - X ^ 2)) = X ^ 4 := by
  have e : G fD * ((1 - X) ^ 2 * (1 - X ^ 2)) =
      G fD * X ^ 0 - ((2 : ℕ) : PowerSeries ℤ) * (G fD * X ^ 1)
        + ((2 : ℕ) : PowerSeries ℤ) * (G fD * X ^ 3) - G fD * X ^ 4 := by
    push_cast
    ring
  rw [e]
  ext k
  simp only [map_sub, map_add, coeff_natmul, PowerSeries.coeff_mul_X_pow', dd_coeff,
    PowerSeries.coeff_X_pow]
  have s0 := q_zero
  have s1 := q_one
  have s2 : q 2 = q 0 + 0 := q_step 0
  have s3 : q 3 = q 1 + 1 := q_step 1
  rcases k with _ | _ | _ | _ | _ | m
  · simp [dd]
  · simp [dd, s0]
  · simp [dd, s0, s1]
  · simp [dd, s0, s1, s2]
  · simp [dd, s0, s1, s2, s3]
  · have t1 : q (m + 4) = q (m + 2) + (m + 2) := q_step (m + 2)
    have t2 : q (m + 3) = q (m + 1) + (m + 1) := q_step (m + 1)
    have t3 : q (m + 2) = q m + m := q_step m
    have c0 : (0 : ℕ) ≤ m + 5 := by omega
    have c1 : (1 : ℕ) ≤ m + 5 := by omega
    have c3 : (3 : ℕ) ≤ m + 5 := by omega
    have c4 : (4 : ℕ) ≤ m + 5 := by omega
    have c5 : ¬ (m + 5 = 4) := by omega
    have r0 : m + 5 - 0 = (m + 4) + 1 := by omega
    have r1 : m + 5 - 1 = (m + 3) + 1 := by omega
    have r3 : m + 5 - 3 = (m + 1) + 1 := by omega
    have r4 : m + 5 - 4 = m + 1 := by omega
    show (if 0 ≤ m + 5 then dd (m + 5 - 0) else 0)
        - ((2 : ℕ) : ℤ) * (if 1 ≤ m + 5 then dd (m + 5 - 1) else 0)
        + ((2 : ℕ) : ℤ) * (if 3 ≤ m + 5 then dd (m + 5 - 3) else 0)
        - (if 4 ≤ m + 5 then dd (m + 5 - 4) else 0) = if m + 5 = 4 then 1 else 0
    rw [if_pos c0, if_pos c1, if_pos c3, if_pos c4, if_neg c5, r0, r1, r3, r4]
    simp only [dd]
    push_cast
    omega

/-- The linear algebra. -/
theorem alg {R : Type*} [CommRing R] (x L S1 S Gs D : R)
    (eL : L = x * (1 * 1) + x * (1 * L))
    (e1 : S1 = x * (L * 1) + x * (L * L))
    (eS : S = x * (L * 1) + x * (L * L) + x * (S * 1) + x * (S * L))
    (eG : Gs = x * (Gs * 1) + x * (Gs * L) + x * (S * S1) + D)
    (hD : D * ((1 - x) ^ 2 * (1 - x ^ 2)) = x ^ 4) :
    (1 - x) ^ 2 * (1 + x) * (1 - 2 * x) ^ 2 * Gs = x ^ 4 * (1 - x + x ^ 2) := by
  have h1 : (1 - x) * L = x := by linear_combination eL
  have h2 : (1 - x) ^ 2 * S1 = x ^ 2 := by
    linear_combination (1 - x) ^ 2 * e1 + x * (1 + (1 - x) * L) * h1
  have hS : (1 - x) * (1 - 2 * x) * S = x ^ 2 := by
    linear_combination (1 - x) ^ 2 * eS + (x * (1 - x) * S + x * (1 + (1 - x) * L)) * h1
  linear_combination ((1 - x) ^ 3 * (1 + x) * (1 - 2 * x)) * eG
    + ((1 - x) ^ 2 * (1 + x) * (1 - 2 * x) * x * Gs) * h1
    + (x ^ 3 * (1 + x)) * h2
    + (x * (1 + x) * (1 - x) ^ 2 * S1) * hS
    + (1 - 2 * x) * hD

theorem fG_ind (b : BinaryTree Unit) : ((if rs b = RS.G then 1 else 0 : ℕ) : ℤ) = fG b := by
  unfold fG
  generalize rs b = s
  cases s <;> simp [wG]

theorem mk_a : PowerSeries.mk (fun n : ℕ => (a n : ℤ)) = X * G fG := by
  ext n
  cases n with
  | zero => simp [a_zero]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [G, PowerSeries.coeff_mk]
    rw [a_succ, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun b _ => fG_ind b

theorem gf :
    PowerSeries.mk (fun n : ℕ => (a n : ℤ)) *
        (((X : PowerSeries ℤ) - 1) ^ 2 * ((X : PowerSeries ℤ) + 1) *
          (2 * (X : PowerSeries ℤ) - 1) ^ 2) =
      (X : PowerSeries ℤ) ^ 5 * ((X : PowerSeries ℤ) ^ 2 - X + 1) := by
  have h := alg (X : PowerSeries ℤ) (G fL) (G fS1) (G fS) (G fG) (G fD) EL ES1 ES EG hD
  rw [mk_a]
  linear_combination (X : PowerSeries ℤ) * h

/-! ## Part 5. Coefficients -/

/-- Every coefficient of `mk a * X ^ k`. -/
theorem cf' (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk (fun n : ℕ => (a n : ℤ)) * X ^ k) =
      if k ≤ n then (a (n - k) : ℤ) else 0 := by
  rw [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]

/-- The generating function identity with the denominator expanded. -/
theorem gf_expanded :
    ((4 : ℕ) : PowerSeries ℤ) * (PowerSeries.mk (fun n : ℕ => (a n : ℤ)) * X ^ 5)
      - ((8 : ℕ) : PowerSeries ℤ) * (PowerSeries.mk (fun n : ℕ => (a n : ℤ)) * X ^ 4)
      + PowerSeries.mk (fun n : ℕ => (a n : ℤ)) * X ^ 3
      + ((7 : ℕ) : PowerSeries ℤ) * (PowerSeries.mk (fun n : ℕ => (a n : ℤ)) * X ^ 2)
      - ((5 : ℕ) : PowerSeries ℤ) * (PowerSeries.mk (fun n : ℕ => (a n : ℤ)) * X ^ 1)
      + PowerSeries.mk (fun n : ℕ => (a n : ℤ)) * X ^ 0
      = (X : PowerSeries ℤ) ^ 7 - X ^ 6 + X ^ 5 := by
  push_cast
  linear_combination gf

/-- The recurrence with its inhomogeneous term, at every index. -/
theorem recAll (n : ℕ) :
    4 * (if 5 ≤ n then (a (n - 5) : ℤ) else 0) - 8 * (if 4 ≤ n then (a (n - 4) : ℤ) else 0)
      + (if 3 ≤ n then (a (n - 3) : ℤ) else 0) + 7 * (if 2 ≤ n then (a (n - 2) : ℤ) else 0)
      - 5 * (if 1 ≤ n then (a (n - 1) : ℤ) else 0) + (if 0 ≤ n then (a (n - 0) : ℤ) else 0)
      = (if n = 7 then 1 else 0) - (if n = 6 then 1 else 0) + (if n = 5 then 1 else 0) := by
  have h := congrArg (PowerSeries.coeff n) gf_expanded
  simp only [map_sub, map_add, coeff_natmul, cf', PowerSeries.coeff_X_pow] at h
  push_cast at h
  linarith

/-! ## Controls: the entry's first terms, from the definition -/

theorem a1 : a 1 = 0 := by
  have h := recAll 1
  norm_num [a_zero] at h
  omega
theorem a2 : a 2 = 0 := by
  have h := recAll 2
  norm_num [a_zero, a1] at h
  omega
theorem a3 : a 3 = 0 := by
  have h := recAll 3
  norm_num [a_zero, a1, a2] at h
  omega
theorem a4 : a 4 = 0 := by
  have h := recAll 4
  norm_num [a_zero, a1, a2, a3] at h
  omega
theorem a5 : a 5 = 1 := by
  have h := recAll 5
  norm_num [a_zero, a1, a2, a3, a4] at h
  omega
theorem a6 : a 6 = 4 := by
  have h := recAll 6
  norm_num [a_zero, a1, a2, a3, a4, a5] at h
  omega
theorem a7 : a 7 = 14 := by
  have h := recAll 7
  norm_num [a_zero, a1, a2, a3, a4, a5, a6] at h
  omega
theorem a8 : a 8 = 41 := by
  have h := recAll 8
  norm_num [a_zero, a1, a2, a3, a4, a5, a6, a7] at h
  omega

/-- The entry's first listed terms a(1), ..., a(8). -/
theorem controls :
    a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 1 ∧ a 6 = 4 ∧ a 7 = 14 ∧ a 8 = 41 :=
  ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩

end OMA.P_oeis_a358587

/-- A358587: Chai Wah Wu's recurrence and generating function. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a358587.main := by
  refine ⟨?_, OMA.P_oeis_a358587.gf⟩
  intro n hn
  have h := OMA.P_oeis_a358587.recAll n
  rw [if_pos (by omega : 5 ≤ n), if_pos (by omega : 4 ≤ n), if_pos (by omega : 3 ≤ n),
    if_pos (by omega : 2 ≤ n), if_pos (by omega : 1 ≤ n), if_pos (by omega : 0 ≤ n),
    if_neg (by omega : ¬ n = 7), if_neg (by omega : ¬ n = 6), if_neg (by omega : ¬ n = 5),
    Nat.sub_zero] at h
  linarith
