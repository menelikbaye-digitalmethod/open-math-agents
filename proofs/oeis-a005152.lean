import OMAStatements.S_oeis_a005152
import Mathlib.Data.Nat.Find
import Mathlib.Order.Lattice.Nat

/-! The diameter of the binary-tree rotation graph.

The upper bound is the fan argument in Sleator, Tarjan and Thurston, Rotation distance,
triangulations, and hyperbolic geometry, Journal of the American Mathematical Society 1
(1988), 647–681, Lemma 2.

The lower bound follows Pournin, The diameter of associahedra, Advances in Mathematics
259 (2014), 13–42, https://arxiv.org/abs/1207.6296. The proof implements the four-way
deletion recurrence of Theorem 11 directly on binary trees. It constructs the alternating
spines from Section 3 and roots each at the polygon side from vertex 2 to vertex 3.
The finite starting distances are verified by kernel evaluation of labels on rotation graphs.
-/

namespace OMA.RotationUpper

open OMA.S_oeis_a005152

/-- The right endpoint of the interval of leaves of a tree. -/
def endpoint (lo : Nat) (t : BinTree) : Nat := lo + t.size + 1

theorem endpoint_leaf (lo : Nat) : endpoint lo .leaf = lo + 1 := by
  simp [endpoint, BinTree.size]

theorem endpoint_node (lo : Nat) (l r : BinTree) :
    endpoint lo (.node l r) = endpoint (endpoint lo l) r := by
  simp only [endpoint, BinTree.size] <;> omega

theorem lt_endpoint (lo : Nat) (t : BinTree) : lo < endpoint lo t := by
  dsimp [endpoint]
  omega

/-- The three vertices of the triangle for a node are its leaf-interval endpoints and split. -/
def atVertex (v i : Nat) : Nat := if v = i then 1 else 0

def score : BinTree → Nat → Nat → Nat
  | .leaf, _, _ => 0
  | .node l r, lo, v =>
    atVertex v lo + atVertex v (endpoint lo l) + atVertex v (endpoint lo (.node l r)) +
      (score l lo v + score r (endpoint lo l) v)

theorem score_le_size (t : BinTree) (lo v : Nat) : score t lo v ≤ t.size := by
  induction t generalizing lo with
  | leaf => exact Nat.zero_le _
  | node l r il ir =>
    have h₁ := lt_endpoint lo l
    have h₂ := lt_endpoint (endpoint lo l) r
    have hl := il lo
    have hr := ir (endpoint lo l)
    simp only [BinTree.size, score, endpoint_node]
    simp only [atVertex]
    split <;> split <;> split <;> omega

theorem step_size {t u : BinTree} (h : RotStep t u) : t.size = u.size := by
  induction h with
  | rotRight => simp only [BinTree.size] <;> omega
  | rotLeft => simp only [BinTree.size] <;> omega
  | inLeft h ih => simp only [BinTree.size, ih]
  | inRight h ih => simp only [BinTree.size, ih]

theorem lift_left {l l' : BinTree} (lo v : Nat) (r : BinTree)
    (h : RotStep l l') (hs : score l' lo v = score l lo v + 1) :
    score (.node l' r) lo v = score (.node l r) lo v + 1 := by
  have hmid : endpoint lo l' = endpoint lo l := by simp [endpoint, ← step_size h]
  simp only [score, endpoint_node, hmid, hs] <;> omega

theorem lift_right {r r' : BinTree} (lo v : Nat) (l : BinTree)
    (h : RotStep r r') (hs : score r' (endpoint lo l) v = score r (endpoint lo l) v + 1) :
    score (.node l r') lo v = score (.node l r) lo v + 1 := by
  have hend : endpoint (endpoint lo l) r' = endpoint (endpoint lo l) r := by
    simp [endpoint, ← step_size h]
  simp only [score, endpoint_node, hend, hs] <;> omega

theorem root_score_balance (a b c : BinTree) (lo v : Nat) :
    score (.node (.node a b) c) lo v +
      (atVertex v (endpoint lo a) + atVertex v (endpoint (endpoint (endpoint lo a) b) c)) =
    score (.node a (.node b c)) lo v +
      (atVertex v lo + atVertex v (endpoint (endpoint lo a) b)) := by
  simp only [score, endpoint_node] <;> omega

theorem rotLeft_gain (a b c : BinTree) (lo v : Nat)
    (hv : v = lo ∨ v = endpoint (endpoint lo a) b) :
    score (.node (.node a b) c) lo v = score (.node a (.node b c)) lo v + 1 := by
  have h₁ := lt_endpoint lo a
  have h₂ := lt_endpoint (endpoint lo a) b
  have h₃ := lt_endpoint (endpoint (endpoint lo a) b) c
  have bal := root_score_balance a b c lo v
  simp only [atVertex] at bal
  split at bal <;> split at bal <;> split at bal <;> split at bal <;> omega

theorem rotRight_gain (a b c : BinTree) (lo v : Nat)
    (hv : v = endpoint lo a ∨ v = endpoint (endpoint (endpoint lo a) b) c) :
    score (.node a (.node b c)) lo v = score (.node (.node a b) c) lo v + 1 := by
  have h₁ := lt_endpoint lo a
  have h₂ := lt_endpoint (endpoint lo a) b
  have h₃ := lt_endpoint (endpoint (endpoint lo a) b) c
  have bal := root_score_balance a b c lo v
  simp only [atVertex] at bal
  split at bal <;> split at bal <;> split at bal <;> split at bal <;> omega


/-- A tree with all internal nodes on its leftmost branch. -/
def leftComb : Nat → BinTree
  | 0 => .leaf
  | n + 1 => .node (leftComb n) .leaf

/-- A tree with all internal nodes on its rightmost branch. -/
def rightComb : Nat → BinTree
  | 0 => .leaf
  | n + 1 => .node .leaf (rightComb n)

theorem leftComb_size (n : Nat) : (leftComb n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [leftComb, BinTree.size, ih] <;> omega

theorem rightComb_size (n : Nat) : (rightComb n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rightComb, BinTree.size, ih] <;> omega

theorem left_fan_step (t : BinTree) (lo : Nat) : t = leftComb t.size ∨
    ∃ u, RotStep t u ∧ score u lo lo = score t lo lo + 1 := by
  induction t with
  | leaf => exact Or.inl rfl
  | node l r il _ =>
    cases r with
    | leaf =>
      rcases il with heq | ⟨u, h, hs⟩
      · left
        have sz : (BinTree.node l .leaf).size = l.size + 1 := by
          simp only [BinTree.size] <;> omega
        rw [sz, leftComb]
        exact congrArg (fun w => BinTree.node w .leaf) heq
      · exact Or.inr ⟨.node u .leaf, .inLeft h, lift_left lo lo .leaf h hs⟩
    | node a b =>
      exact Or.inr ⟨.node (.node l a) b, .rotLeft l a b, rotLeft_gain l a b lo lo (Or.inl rfl)⟩

theorem right_fan_step (t : BinTree) (lo : Nat) : t = rightComb t.size ∨
    ∃ u, RotStep t u ∧ score u lo (endpoint lo t) = score t lo (endpoint lo t) + 1 := by
  induction t generalizing lo with
  | leaf => exact Or.inl rfl
  | node l r _ ir =>
    cases l with
    | leaf =>
      rcases ir (endpoint lo .leaf) with heq | ⟨u, h, hs⟩
      · left
        have sz : (BinTree.node .leaf r).size = r.size + 1 := by
          simp only [BinTree.size] <;> omega
        rw [sz, rightComb]
        exact congrArg (BinTree.node .leaf) heq
      · rw [endpoint_node]
        exact Or.inr ⟨.node .leaf u, .inRight h,
          lift_right lo (endpoint (endpoint lo .leaf) r) .leaf h hs⟩
    | node a b =>
      rw [endpoint_node, endpoint_node]
      exact Or.inr ⟨.node a (.node b r), .rotRight a b r,
        rotRight_gain a b r lo _ (Or.inr rfl)⟩

/-- The common fan at an interior vertex is a right comb followed by a left comb. -/
theorem inner_fan_step (t : BinTree) (lo v : Nat)
    (hlo : lo < v) (hhi : v < endpoint lo t) :
    t = .node (rightComb (v - lo - 1)) (leftComb (endpoint lo t - v - 1)) ∨
      ∃ u, RotStep t u ∧ score u lo v = score t lo v + 1 := by
  induction t generalizing lo with
  | leaf =>
    rw [endpoint_leaf] at hhi
    omega
  | node l r il ir =>
    rw [endpoint_node] at hhi ⊢
    rcases Nat.lt_trichotomy v (endpoint lo l) with hlt | heq | hgt
    · rcases il lo hlo hlt with can | ⟨u, h, hs⟩
      · obtain ⟨a, b, hl, ha⟩ : ∃ a b : BinTree, l = .node a b ∧ endpoint lo a = v := by
          refine ⟨rightComb (v - lo - 1), leftComb (endpoint lo l - v - 1), can, ?_⟩
          simp only [endpoint, rightComb_size] <;> omega
        subst l
        exact Or.inr ⟨.node a (.node b r), .rotRight a b r,
          rotRight_gain a b r lo v (Or.inl ha.symm)⟩
      · exact Or.inr ⟨.node u r, .inLeft h, lift_left lo v r h hs⟩
    · subst v
      rcases right_fan_step l lo with lc | ⟨u, h, hs⟩
      · rcases left_fan_step r (endpoint lo l) with rc | ⟨u, h, hs⟩
        · left
          have ls : endpoint lo l - lo - 1 = l.size := by
            dsimp [endpoint]
            omega
          have rs : endpoint (endpoint lo l) r - endpoint lo l - 1 = r.size := by
            dsimp [endpoint]
            omega
          rw [ls, rs]
          rw [← lc, ← rc]
        · exact Or.inr ⟨.node l u, .inRight h, lift_right lo _ l h hs⟩
      · exact Or.inr ⟨.node u r, .inLeft h, lift_left lo _ r h hs⟩
    · rcases ir _ hgt hhi with can | ⟨u, h, hs⟩
      · obtain ⟨a,b,hr,ha⟩ : ∃ a b : BinTree, r = .node a b ∧ endpoint (endpoint lo l) a = v := by
          refine ⟨rightComb (v - endpoint lo l - 1), leftComb (endpoint (endpoint lo l) r - v - 1), can, ?_⟩
          change endpoint lo l + (rightComb _).size + 1 = v
          rw [rightComb_size]
          omega
        subst r
        exact Or.inr ⟨.node (.node l a) b, .rotLeft l a b,
          rotLeft_gain l a b lo v (Or.inr ha.symm)⟩
      · exact Or.inr ⟨.node l u, .inRight h, lift_right lo v l h hs⟩

/-- The fan for an n-node tree at vertex v in the leaf interval starting at lo. -/
def fan (n lo v : Nat) : BinTree :=
  if v = lo then leftComb n
  else if v = lo + n + 1 then rightComb n
  else .node (rightComb (v - lo - 1)) (leftComb (lo + n + 1 - v - 1))

theorem fan_step (t : BinTree) (lo v : Nat) (hl : lo ≤ v) (hr : v ≤ endpoint lo t) :
    t = fan t.size lo v ∨ ∃ u, RotStep t u ∧ score u lo v = score t lo v + 1 := by
  by_cases he : v = lo
  · subst v
    rw [fan, if_pos rfl]
    exact left_fan_step t lo
  · by_cases hd : v = endpoint lo t
    · subst v
      have hne : endpoint lo t ≠ lo := by have := lt_endpoint lo t <;> omega
      have heq : endpoint lo t = lo + t.size + 1 := rfl
      rw [fan, if_neg hne, if_pos heq]
      exact right_fan_step t lo
    · have h₁ : lo < v := by omega
      have h₂ : v < endpoint lo t := by omega
      have hd' : v ≠ lo + t.size + 1 := hd
      simpa only [fan, if_neg he, if_neg hd', endpoint] using inner_fan_step t lo v h₁ h₂

theorem steps_to_fan (budget : Nat) (t : BinTree) (lo v : Nat)
    (hl : lo ≤ v) (hr : v ≤ endpoint lo t) (hb : t.size ≤ score t lo v + budget) :
    ∃ k ≤ budget, RotSteps k t (fan t.size lo v) := by
  induction budget generalizing t with
  | zero =>
    rcases fan_step t lo v hl hr with heq | ⟨u, h, hs⟩
    · exact ⟨0, Nat.le_refl _, heq ▸ RotSteps.refl _⟩
    · have hsz := step_size h
      have hscore := score_le_size u lo v
      omega
  | succ budget ih =>
    rcases fan_step t lo v hl hr with heq | ⟨u, h, hs⟩
    · exact ⟨0, Nat.zero_le _, heq ▸ RotSteps.refl _⟩
    · have hsz := step_size h
      have hr' : v ≤ endpoint lo u := by simpa only [endpoint, ← hsz] using hr
      obtain ⟨k, hk, steps⟩ := ih u hr' (by omega)
      refine ⟨k + 1, by omega, ?_⟩
      rw [hsz]
      exact .step h steps


/-- Sum the scores over vertices 0 through m-1. -/
def sumVertices (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumVertices f m + f m

theorem sumVertices_add (f g : Nat → Nat) (m : Nat) :
    sumVertices (fun v => f v + g v) m = sumVertices f m + sumVertices g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumVertices, ih] <;> omega

theorem sumVertices_atVertex (i m : Nat) : sumVertices (fun v => atVertex v i) m =
    (if i < m then 1 else 0) := by
  induction m with
  | zero => simp [sumVertices]
  | succ m ih =>
    rw [sumVertices, ih, atVertex]
    split <;> split <;> split <;> omega

theorem sumVertices_le (f : Nat → Nat) (m c : Nat) (h : ∀ v < m, f v ≤ c) :
    sumVertices f m ≤ c * m := by
  induction m with
  | zero => simp [sumVertices]
  | succ m ih =>
    have hm : f m ≤ c := h m (Nat.lt_succ_self _)
    have ht := ih (fun v hv => h v (by omega))
    simp only [sumVertices, Nat.mul_succ] <;> omega

/-- Each node is counted at exactly three vertices. -/
theorem sumVertices_score (t : BinTree) (lo m : Nat) (hm : endpoint lo t < m) :
    sumVertices (score t lo) m = 3 * t.size := by
  induction t generalizing lo with
  | leaf =>
    have zero : sumVertices (fun _ => 0) m = 0 := by
      clear hm lo
      induction m with
      | zero => rfl
      | succ m ih => simp [sumVertices, ih]
    exact zero
  | node l r ihl ihr =>
    have hl := lt_endpoint lo l
    have hr := lt_endpoint (endpoint lo l) r
    have hm' : endpoint (endpoint lo l) r < m := by simpa only [endpoint_node] using hm
    have hleft := ihl lo (by omega)
    have hright := ihr (endpoint lo l) hm'
    have hlo : lo < m := by omega
    have hmid : endpoint lo l < m := by omega
    simp only [score, sumVertices_add, sumVertices_atVertex, if_pos hlo, if_pos hmid,
      if_pos hm, hleft, hright, BinTree.size]
    omega

theorem exists_shared_fan_vertex (a b : BinTree) (n : Nat)
    (ha : a.size = n) (hb : b.size = n) (hn : 11 ≤ n) :
    ∃ v < n + 2, 6 ≤ score a 0 v + score b 0 v := by
  by_cases hv : ∃ v < n + 2, 6 ≤ score a 0 v + score b 0 v
  · exact hv
  · have h5 : ∀ v < n + 2, score a 0 v + score b 0 v ≤ 5 := by
      intro v hv'
      by_cases h : 6 ≤ score a 0 v + score b 0 v
      · exact False.elim (hv ⟨v, hv', h⟩)
      · omega
    have hs := sumVertices_le (fun v => score a 0 v + score b 0 v) (n + 2) 5 h5
    have hA : endpoint 0 a < n + 2 := by simp [endpoint, ha]
    have hB : endpoint 0 b < n + 2 := by simp [endpoint, hb]
    rw [sumVertices_add, sumVertices_score a 0 _ hA, sumVertices_score b 0 _ hB, ha, hb] at hs
    omega

theorem step_symm {a b : BinTree} (h : RotStep a b) : RotStep b a := by
  induction h with
  | rotRight => exact .rotLeft _ _ _
  | rotLeft => exact .rotRight _ _ _
  | inLeft _ ih => exact .inLeft ih
  | inRight _ ih => exact .inRight ih

theorem steps_trans {i j : Nat} {a b c : BinTree} (h : RotSteps i a b) (g : RotSteps j b c) :
    RotSteps (i + j) a c := by
  induction h with
  | refl => simpa only [Nat.zero_add] using g
  | @step k a b c h h' ih =>
    have hh : RotSteps (k + j + 1) a _ := RotSteps.step h (ih g)
    have he : k + j + 1 = k + 1 + j := by omega
    rw [he] at hh
    exact hh

theorem steps_symm {i : Nat} {a b : BinTree} (h : RotSteps i a b) : RotSteps i b a := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact steps_trans ih (.step (step_symm h) (.refl _))

/-- The fan at a vertex of combined incidence at least six gives the diameter upper bound. -/
theorem short_path (a b : BinTree) (n : Nat)
    (ha : a.size = n) (hb : b.size = n) (hn : 11 ≤ n) :
    ∃ k ≤ 2 * n - 6, RotSteps k a b := by
  obtain ⟨v, hv, hvsum⟩ := exists_shared_fan_vertex a b n ha hb hn
  have hA : v ≤ endpoint 0 a := by simp only [endpoint, ha] <;> omega
  have hB : v ≤ endpoint 0 b := by simp only [endpoint, hb] <;> omega
  have hsA := score_le_size a 0 v
  have hsB := score_le_size b 0 v
  obtain ⟨i, hi, hpathA⟩ := steps_to_fan (n - score a 0 v) a 0 v (Nat.zero_le _) hA (by omega)
  obtain ⟨j, hj, hpathB⟩ := steps_to_fan (n - score b 0 v) b 0 v (Nat.zero_le _) hB (by omega)
  rw [ha] at hpathA
  rw [hb] at hpathB
  exact ⟨i + j, by omega, steps_trans hpathA (steps_symm hpathB)⟩

end OMA.RotationUpper

namespace OMA.RotationProjection

open OMA.S_oeis_a005152

/-- Combine surviving left and right subtrees, suppressing a node when one side is gone. -/
def joinTrees : Option BinTree → Option BinTree → Option BinTree
  | none, r => r
  | some l, none => some l
  | some l, some r => some (.node l r)

def finish (lo : Nat) (t : BinTree) : Nat := lo + t.size + 1

theorem finish_node (lo : Nat) (l r : BinTree) :
    finish lo (.node l r) = finish (finish lo l) r := by
  simp only [finish, BinTree.size] <;> omega

theorem lt_finish (lo : Nat) (t : BinTree) : lo < finish lo t := by
  dsimp [finish]
  omega

/-- Keep the selected leaves and replace each with the assigned tree. -/
def selectLeaves (f : Nat → Option BinTree) : BinTree → Nat → Option BinTree
  | .leaf, lo => f lo
  | .node l r, lo => joinTrees (selectLeaves f l lo) (selectLeaves f r (finish lo l))

theorem select_congr {f g : Nat → Option BinTree} (t : BinTree) (lo : Nat)
    (h : ∀ i, lo ≤ i → i < finish lo t → f i = g i) :
    selectLeaves f t lo = selectLeaves g t lo := by
  induction t generalizing lo with
  | leaf => exact h lo (Nat.le_refl _) (lt_finish lo _)
  | node l r il ir =>
    have hl := lt_finish lo l
    have hr := lt_finish (finish lo l) r
    rw [finish_node] at h
    simp only [selectLeaves]
    rw [il lo (fun i h₁ h₂ => h i h₁ (by omega)),
        ir (finish lo l) (fun i h₁ h₂ => h i (by omega) h₂)]

theorem joinTrees_none_iff (a b : Option BinTree) : joinTrees a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [joinTrees]

theorem select_none_iff (f : Nat → Option BinTree) (t : BinTree) (lo : Nat) :
    selectLeaves f t lo = none ↔ ∀ i, lo ≤ i → i < finish lo t → f i = none := by
  induction t generalizing lo with
  | leaf =>
    constructor
    · intro h i h₁ h₂
      have hi : i = lo := by simp only [finish, BinTree.size] at h₂ <;> omega
      subst i
      exact h
    · intro h
      exact h lo (Nat.le_refl _) (lt_finish lo _)
  | node l r il ir =>
    have hl := lt_finish lo l
    have hr := lt_finish (finish lo l) r
    simp only [selectLeaves, joinTrees_none_iff, il, ir, finish_node]
    constructor
    · rintro ⟨h₁,h₂⟩ i h₃ h₄
      by_cases hi : i < finish lo l
      · exact h₁ i h₃ hi
      · exact h₂ i (by omega) h₄
    · intro h
      exact ⟨fun i h₁ h₂ => h i h₁ (by omega), fun i h₁ h₂ => h i (by omega) h₂⟩

theorem select_kept (f : Nat → Option BinTree) (t : BinTree) (lo : Nat)
    (h : ∀ i, lo ≤ i → i < finish lo t → f i = some .leaf) : selectLeaves f t lo = some t := by
  induction t generalizing lo with
  | leaf => exact h lo (Nat.le_refl _) (lt_finish lo _)
  | node l r il ir =>
    have hl := lt_finish lo l
    have hr := lt_finish (finish lo l) r
    rw [finish_node] at h
    simp only [selectLeaves]
    rw [il lo (fun i h₁ h₂ => h i h₁ (by omega)),
      ir (finish lo l) (fun i h₁ h₂ => h i (by omega) h₂)]
    rfl

theorem select_single (f : Nat → Option BinTree) (t : BinTree) (lo i : Nat) (u : BinTree)
    (hl : lo ≤ i) (hr : i < finish lo t) (hi : f i = some u)
    (h : ∀ j, lo ≤ j → j < finish lo t → j ≠ i → f j = none) :
    selectLeaves f t lo = some u := by
  induction t generalizing lo with
  | leaf =>
    have eq : i = lo := by simp only [finish, BinTree.size] at hr <;> omega
    subst i
    exact hi
  | node l r il ir =>
    have h₁ := lt_finish lo l
    have h₂ := lt_finish (finish lo l) r
    rw [finish_node] at hr h
    simp only [selectLeaves]
    by_cases hleft : i < finish lo l
    · rw [il lo hl hleft (fun j hj₁ hj₂ hj₃ => h j hj₁ (by omega) hj₃)]
      rw [(select_none_iff f r (finish lo l)).2 (fun j hj₁ hj₂ => h j (by omega) hj₂ (by omega))]
      rfl
    · rw [ir (finish lo l) (by omega) hr (fun j hj₁ hj₂ hj₃ => h j (by omega) hj₂ hj₃)]
      rw [(select_none_iff f l lo).2 (fun j hj₁ hj₂ => h j hj₁ (by omega) (by omega))]
      rfl

/-- A rotation that survives selection, or an unchanged projection. -/
def ImageStep (a b : Option BinTree) : Prop :=
  a = b ∨ ∃ s t, a = some s ∧ b = some t ∧ RotStep s t

theorem ImageStep.same (a : Option BinTree) : ImageStep a a := Or.inl rfl

theorem ImageStep.symm {a b : Option BinTree} (h : ImageStep a b) : ImageStep b a := by
  rcases h with e | ⟨s,t,hs,ht,hr⟩
  · exact Or.inl e.symm
  · exact Or.inr ⟨t,s,ht,hs,OMA.RotationUpper.step_symm hr⟩

theorem ImageStep.left {a b : Option BinTree} (h : ImageStep a b) (c : Option BinTree) :
    ImageStep (joinTrees a c) (joinTrees b c) := by
  rcases h with rfl | ⟨s,t,rfl,rfl,hr⟩
  · exact ImageStep.same _
  · cases c with
    | none => exact Or.inr ⟨s,t,rfl,rfl,hr⟩
    | some c => exact Or.inr ⟨.node s c,.node t c,rfl,rfl,.inLeft hr⟩

theorem ImageStep.right {a b : Option BinTree} (h : ImageStep a b) (c : Option BinTree) :
    ImageStep (joinTrees c a) (joinTrees c b) := by
  rcases h with rfl | ⟨s,t,rfl,rfl,hr⟩
  · exact ImageStep.same _
  · cases c with
    | none => exact Or.inr ⟨s,t,rfl,rfl,hr⟩
    | some c => exact Or.inr ⟨.node c s,.node c t,rfl,rfl,.inRight hr⟩

theorem joinTrees_rotate (a b c : Option BinTree) :
    ImageStep (joinTrees (joinTrees a b) c) (joinTrees a (joinTrees b c)) := by
  cases a <;> cases b <;> cases c
  all_goals first | exact Or.inl rfl | exact Or.inr ⟨_,_,rfl,rfl,.rotRight _ _ _⟩

theorem joinTrees_rotate_cancel (a b c : Option BinTree) (h : a = none ∨ b = none ∨ c = none) :
    joinTrees (joinTrees a b) c = joinTrees a (joinTrees b c) := by
  cases a <;> cases b <;> cases c <;> simp [joinTrees] at h ⊢

theorem select_step (f : Nat → Option BinTree) {s t : BinTree} (h : RotStep s t) (lo : Nat) :
    ImageStep (selectLeaves f s lo) (selectLeaves f t lo) := by
  induction h generalizing lo with
  | rotRight a b c =>
    simp only [selectLeaves, finish_node]
    exact joinTrees_rotate _ _ _
  | rotLeft a b c =>
    simp only [selectLeaves, finish_node]
    exact (joinTrees_rotate _ _ _).symm
  | @inLeft l l' r h ih =>
    have hm : finish lo l' = finish lo l := by rw [finish, ← OMA.RotationUpper.step_size h]; rfl
    simp only [selectLeaves, hm]
    exact (ih lo).left _
  | inRight h ih =>
    simp only [selectLeaves]
    exact (ih _).right _


def insideMap (a b i : Nat) : Option BinTree :=
  if a ≤ i ∧ i < b then some .leaf else none

def outsideMap (a b : Nat) (u : BinTree) (i : Nat) : Option BinTree :=
  if i = a then some u else if i < a ∨ b ≤ i then some .leaf else none

theorem retained_leaf {f : Nat → Option BinTree} (t : BinTree) (lo : Nat)
    (h : selectLeaves f t lo ≠ none) : ∃ i, lo ≤ i ∧ i < finish lo t ∧ f i ≠ none := by
  classical
  by_cases hex : ∃ i, lo ≤ i ∧ i < finish lo t ∧ f i ≠ none
  · exact hex
  · exfalso
    apply h
    refine (select_none_iff f t lo).2 ?_
    intro i hlo hhi
    by_cases hi : f i = none
    · exact hi
    · exact False.elim (hex ⟨i,hlo,hhi,hi⟩)

theorem insideMap_bounds {a b i : Nat} (h : insideMap a b i ≠ none) : a ≤ i ∧ i < b := by
  by_cases h' : a ≤ i ∧ i < b
  · exact h'
  · simp [insideMap, h'] at h

theorem root_one_projection_constant (l m r : BinTree) (lo a b : Nat) :
    selectLeaves (insideMap a b) (.node (.node l m) r) lo =
      selectLeaves (insideMap a b) (.node l (.node m r)) lo ∨
    ∀ u, selectLeaves (outsideMap a b u) (.node (.node l m) r) lo =
      selectLeaves (outsideMap a b u) (.node l (.node m r)) lo := by
  simp only [selectLeaves, finish_node]
  by_cases hl : selectLeaves (insideMap a b) l lo = none
  · exact Or.inl (joinTrees_rotate_cancel _ _ _ (Or.inl hl))
  by_cases hr : selectLeaves (insideMap a b) r (finish (finish lo l) m) = none
  · exact Or.inl (joinTrees_rotate_cancel _ _ _ (Or.inr (Or.inr hr)))
  obtain ⟨i, _, hi, hii⟩ := retained_leaf l lo hl
  obtain ⟨j, hj, _, hjj⟩ := retained_leaf r (finish (finish lo l) m) hr
  have ha := (insideMap_bounds hii).1
  have hb := (insideMap_bounds hjj).2
  right
  intro u
  apply joinTrees_rotate_cancel
  right; left
  apply (select_none_iff _ _ _).2
  intro k hkl hkr
  have hne : k ≠ a := by omega
  have houtside : ¬ (k < a ∨ b ≤ k) := by omega
  simp [outsideMap, hne, houtside]

theorem one_projection_constant {s t : BinTree} (h : RotStep s t) (lo a b : Nat) :
    selectLeaves (insideMap a b) s lo = selectLeaves (insideMap a b) t lo ∨
    ∀ u, selectLeaves (outsideMap a b u) s lo = selectLeaves (outsideMap a b u) t lo := by
  induction h generalizing lo with
  | rotRight l m r => exact root_one_projection_constant l m r lo a b
  | rotLeft l m r =>
    rcases root_one_projection_constant l m r lo a b with he | he
    · exact Or.inl he.symm
    · exact Or.inr (fun u => (he u).symm)
  | @inLeft l l' r h ih =>
    have hm : finish lo l' = finish lo l := by rw [finish, ← OMA.RotationUpper.step_size h]; rfl
    rcases ih lo with he | he
    · left
      simp only [selectLeaves, he, hm]
    · right
      intro u
      simp only [selectLeaves, he u, hm]
  | @inRight l r r' h ih =>
    rcases ih (finish lo l) with he | he
    · left
      simp only [selectLeaves, he]
    · right
      intro u
      simp only [selectLeaves, he u]

theorem replaced_leaf_step {f g : Nat → Option BinTree} (t : BinTree) (lo a : Nat)
    (hx : ImageStep (f a) (g a)) (h : ∀ i, i ≠ a → f i = g i) :
    ImageStep (selectLeaves f t lo) (selectLeaves g t lo) := by
  induction t generalizing lo with
  | leaf =>
    by_cases he : lo = a
    · subst lo
      exact hx
    · exact Or.inl (h _ he)
  | node l r il ir =>
    simp only [selectLeaves]
    by_cases ha : a < finish lo l
    · have he := select_congr r (finish lo l) (fun i hi _ => h i (by omega))
      rw [← he]
      exact (il lo).left _
    · have he := select_congr l lo (fun i _ hi => h i (by omega))
      rw [← he]
      exact (ir (finish lo l)).right _

theorem outside_replace_step (t : BinTree) (lo a b : Nat) {u v : BinTree} (h : RotStep u v) :
    ImageStep (selectLeaves (outsideMap a b u) t lo) (selectLeaves (outsideMap a b v) t lo) := by
  apply replaced_leaf_step t lo a
  · exact Or.inr ⟨u, v, by simp [outsideMap], by simp [outsideMap], h⟩
  · intro i hi
    simp [outsideMap, hi]

theorem ImageStep.getD {a b : Option BinTree} (h : ImageStep a b) :
    a.getD .leaf = b.getD .leaf ∨ RotStep (a.getD .leaf) (b.getD .leaf) := by
  rcases h with rfl | ⟨s,t,rfl,rfl,hr⟩
  · exact Or.inl rfl
  · exact Or.inr hr

/-- Normalize a tree to the face containing the interval edge from a to b. -/
def normalize (t : BinTree) (lo a b : Nat) : BinTree :=
  let inside := (selectLeaves (insideMap a b) t lo).getD .leaf
  (selectLeaves (outsideMap a b inside) t lo).getD .leaf

theorem normalize_step {s t : BinTree} (h : RotStep s t) (lo a b : Nat) :
    normalize s lo a b = normalize t lo a b ∨
      RotStep (normalize s lo a b) (normalize t lo a b) := by
  simp only [normalize]
  rcases one_projection_constant h lo a b with he | he
  · rw [he]
    exact (select_step _ h lo).getD
  · rw [he]
    rcases (select_step (insideMap a b) h lo).getD with he' | hr
    · rw [he']
      exact Or.inl rfl
    · exact (outside_replace_step t lo a b hr).getD


theorem inside_all (t : BinTree) {lo a b : Nat} (ha : a ≤ lo) (hb : finish lo t ≤ b) :
    selectLeaves (insideMap a b) t lo = some t := by
  apply select_kept
  intro i hi hj
  have hgood : a ≤ i ∧ i < b := by omega
  simp [insideMap, hgood]

theorem inside_empty (t : BinTree) {lo a b : Nat} (h : finish lo t ≤ a ∨ b ≤ lo) :
    selectLeaves (insideMap a b) t lo = none := by
  apply (select_none_iff _ _ _).2
  intro i hi hj
  have hout : ¬ (a ≤ i ∧ i < b) := by omega
  simp [insideMap, hout]

theorem outside_all_left (t u : BinTree) {lo a b : Nat} (h : finish lo t ≤ a) :
    selectLeaves (outsideMap a b u) t lo = some t := by
  apply select_kept
  intro i hi hj
  have hlt : i < a := by omega
  have hne : i ≠ a := by omega
  simp [outsideMap, hne, hlt]

theorem outside_all_right (t u : BinTree) {lo a b : Nat} (hab : a < b) (h : b ≤ lo) :
    selectLeaves (outsideMap a b u) t lo = some t := by
  apply select_kept
  intro i hi hj
  have hge : b ≤ i := by omega
  have hne : i ≠ a := by omega
  simp [outsideMap, hne, hge]

theorem outside_single (t u : BinTree) (lo b : Nat) (hb : finish lo t ≤ b) :
    selectLeaves (outsideMap lo b u) t lo = some u := by
  apply select_single _ _ _ lo _ (Nat.le_refl _) (lt_finish lo t)
  · simp [outsideMap]
  · intro i hi hj hne
    have hout : ¬ (i < lo ∨ b ≤ i) := by omega
    simp [outsideMap, hne, hout]

theorem outside_empty (t u : BinTree) {lo a b : Nat} (ha : a < lo) (hb : finish lo t ≤ b) :
    selectLeaves (outsideMap a b u) t lo = none := by
  apply (select_none_iff _ _ _).2
  intro i hi hj
  have hne : i ≠ a := by omega
  have hout : ¬ (i < a ∨ b ≤ i) := by omega
  simp [outsideMap, hne, hout]

theorem outside_present (t u : BinTree) {lo a b : Nat} (ha : lo ≤ a) (hb : a < finish lo t) :
    selectLeaves (outsideMap a b u) t lo ≠ none := by
  intro h
  have hnone := (select_none_iff _ _ _).1 h a ha hb
  simp [outsideMap] at hnone

/-- The indexed interval appears as the root interval of some internal subtree. -/
def hasInterval (a b : Nat) : BinTree → Nat → Prop
  | .leaf, _ => False
  | .node l r, lo => (a = lo ∧ b = finish lo (.node l r)) ∨
      hasInterval a b l lo ∨ hasInterval a b r (finish lo l)

theorem hasInterval_bounds (t : BinTree) (lo a b : Nat) (h : hasInterval a b t lo) :
    lo ≤ a ∧ a + 1 < b ∧ b ≤ finish lo t := by
  induction t generalizing lo with
  | leaf => exact False.elim h
  | node l r il ir =>
    have hl := lt_finish lo l
    have hr := lt_finish (finish lo l) r
    rcases h with ⟨rfl,rfl⟩ | h | h
    · simp only [finish, BinTree.size]
      omega
    · have := il lo h
      rw [finish_node]
      omega
    · have := ir (finish lo l) h
      rw [finish_node]
      omega

theorem normalize_left (l r : BinTree) {lo a b : Nat}
    (hlo : lo ≤ a) (hmid : a < b) (hi : b ≤ finish lo l) :
    normalize (.node l r) lo a b = .node (normalize l lo a b) r := by
  simp only [normalize, selectLeaves]
  rw [inside_empty r (Or.inr hi)]
  change (joinTrees
    (selectLeaves (outsideMap a b ((joinTrees (selectLeaves (insideMap a b) l lo) none).getD .leaf)) l lo)
    (selectLeaves (outsideMap a b ((joinTrees (selectLeaves (insideMap a b) l lo) none).getD .leaf)) r (finish lo l))).getD .leaf = _
  have hnone (w : Option BinTree) : joinTrees w none = w := by cases w <;> rfl
  rw [hnone, outside_all_right r _ hmid hi]
  generalize ht : selectLeaves (outsideMap a b ((selectLeaves (insideMap a b) l lo).getD .leaf)) l lo = t
  cases t with
  | none => exact False.elim (outside_present l _ hlo (by omega) ht)
  | some t => rfl

theorem normalize_right (l r : BinTree) {lo a b : Nat}
    (hlo : finish lo l ≤ a) (hmid : a < b) (hi : b ≤ finish (finish lo l) r) :
    normalize (.node l r) lo a b = .node l (normalize r (finish lo l) a b) := by
  simp only [normalize, selectLeaves]
  rw [inside_empty l (Or.inl hlo)]
  change (joinTrees
    (selectLeaves (outsideMap a b ((selectLeaves (insideMap a b) r (finish lo l)).getD .leaf)) l lo)
    (selectLeaves (outsideMap a b ((selectLeaves (insideMap a b) r (finish lo l)).getD .leaf)) r (finish lo l))).getD .leaf = _
  rw [outside_all_left l _ hlo]
  generalize ht : selectLeaves (outsideMap a b ((selectLeaves (insideMap a b) r (finish lo l)).getD .leaf)) r (finish lo l) = t
  cases t with
  | none => exact False.elim (outside_present r _ hlo (by omega) ht)
  | some t => rfl

theorem normalize_fixes (t : BinTree) (lo a b : Nat) (h : hasInterval a b t lo) :
    normalize t lo a b = t := by
  induction t generalizing lo with
  | leaf => exact False.elim h
  | node l r il ir =>
    rcases h with ⟨rfl,rfl⟩ | hl | hr
    · simp only [normalize]
      rw [inside_all (.node l r) (Nat.le_refl _) (Nat.le_refl _)]
      have hh := outside_single (BinTree.node l r) (BinTree.node l r)
        a _ (Nat.le_refl (finish a (.node l r)))
      exact congrArg (fun z => Option.getD z .leaf) hh
    · obtain ⟨h₁,h₂,h₃⟩ := hasInterval_bounds l lo a b hl
      rw [normalize_left l r h₁ (by omega) h₃, il lo hl]
    · obtain ⟨h₁,h₂,h₃⟩ := hasInterval_bounds r (finish lo l) a b hr
      rw [normalize_right l r h₁ (by omega) h₃, ir (finish lo l) hr]


theorem normalize_rotRight_new (l m r : BinTree) (lo : Nat) :
    normalize (.node (.node l m) r) lo (finish lo l) (finish (finish (finish lo l) m) r) =
      .node l (.node m r) := by
  have hl := lt_finish lo l
  have hm := lt_finish (finish lo l) m
  have hr := lt_finish (finish (finish lo l) m) r
  simp only [normalize, selectLeaves, finish_node]
  rw [inside_empty l (Or.inl (Nat.le_refl _)),
      inside_all m (Nat.le_refl _) (by omega), inside_all r (by omega) (Nat.le_refl _)]
  change (joinTrees
    (joinTrees (selectLeaves (outsideMap (finish lo l) _ (.node m r)) l lo)
      (selectLeaves (outsideMap (finish lo l) _ (.node m r)) m (finish lo l)))
    (selectLeaves (outsideMap (finish lo l) _ (.node m r)) r (finish (finish lo l) m))).getD .leaf = _
  rw [outside_all_left l _ (Nat.le_refl _), outside_single m _ _ _ (by omega),
    outside_empty r _ hm (Nat.le_refl _)]
  rfl

theorem normalize_rotLeft_new (l m r : BinTree) (lo : Nat) :
    normalize (.node l (.node m r)) lo lo (finish (finish lo l) m) = .node (.node l m) r := by
  have hl := lt_finish lo l
  have hm := lt_finish (finish lo l) m
  simp only [normalize, selectLeaves]
  rw [inside_all l (Nat.le_refl _) (by omega), inside_all m (by omega) (Nat.le_refl _),
    inside_empty r (Or.inr (Nat.le_refl _))]
  change (joinTrees
    (selectLeaves (outsideMap lo _ (.node l m)) l lo)
    (joinTrees (selectLeaves (outsideMap lo _ (.node l m)) m (finish lo l))
      (selectLeaves (outsideMap lo _ (.node l m)) r (finish (finish lo l) m)))).getD .leaf = _
  rw [outside_single l _ _ _ (by omega), outside_empty m _ hl (Nat.le_refl _),
    outside_all_right r _ (by omega) (Nat.le_refl _)]
  rfl

/-- A rotation that inserts the normalization edge projects to its endpoint. -/
theorem normalize_enters {s t : BinTree} (h : RotStep s t) (lo a b : Nat)
    (hs : ¬ hasInterval a b s lo) (ht : hasInterval a b t lo) : normalize s lo a b = t := by
  induction h generalizing lo with
  | rotRight l m r =>
    simp only [hasInterval, finish_node] at hs ht
    rcases ht with hroot | hl | ⟨rfl,rfl⟩ | hm | hr
    · exact False.elim (hs (Or.inl hroot))
    · exact False.elim (hs (Or.inr (Or.inl (Or.inr (Or.inl hl)))))
    · exact normalize_rotRight_new l m r lo
    · exact False.elim (hs (Or.inr (Or.inl (Or.inr (Or.inr hm)))))
    · exact False.elim (hs (Or.inr (Or.inr hr)))
  | rotLeft l m r =>
    simp only [hasInterval, finish_node] at hs ht
    rcases ht with hroot | (⟨rfl,rfl⟩ | hl | hm) | hr
    · exact False.elim (hs (Or.inl hroot))
    · exact normalize_rotLeft_new l m r a
    · exact False.elim (hs (Or.inr (Or.inl hl)))
    · exact False.elim (hs (Or.inr (Or.inr (Or.inr (Or.inl hm)))))
    · exact False.elim (hs (Or.inr (Or.inr (Or.inr (Or.inr hr)))))
  | @inLeft l l' r h ih =>
    have hm : finish lo l' = finish lo l := by rw [finish, ← OMA.RotationUpper.step_size h]; rfl
    have hend : finish lo (.node l' r) = finish lo (.node l r) := by
      rw [finish_node, finish_node, hm]
    simp only [hasInterval, hend, hm] at hs ht
    rcases ht with hroot | hl | hr
    · exact False.elim (hs (Or.inl hroot))
    · obtain ⟨h₁,h₂,h₃⟩ := hasInterval_bounds l' lo a b hl
      rw [hm] at h₃
      rw [normalize_left l r h₁ (by omega) h₃,
        ih lo (fun h' => hs (Or.inr (Or.inl h'))) hl]
    · exact False.elim (hs (Or.inr (Or.inr hr)))
  | @inRight l r r' h ih =>
    have hend : finish (finish lo l) r' = finish (finish lo l) r := by
      rw [finish, ← OMA.RotationUpper.step_size h]
      rfl
    simp only [hasInterval, finish_node, hend] at hs ht
    rcases ht with hroot | hl | hr
    · exact False.elim (hs (Or.inl hroot))
    · exact False.elim (hs (Or.inr (Or.inl hl)))
    · obtain ⟨h₁,h₂,h₃⟩ := hasInterval_bounds r' (finish lo l) a b hr
      rw [hend] at h₃
      rw [normalize_right l r h₁ (by omega) h₃,
        ih (finish lo l) (fun h' => hs (Or.inr (Or.inr h'))) hr]

/-- Projection of a rotation path omits the collapsed steps. -/
theorem normalize_path {s t : BinTree} {k : Nat} (h : RotSteps k s t) (lo a b : Nat) :
    ∃ j ≤ k, RotSteps j (normalize s lo a b) (normalize t lo a b) := by
  induction h with
  | refl => exact ⟨0, Nat.le_refl _, .refl _⟩
  | step h _ ih =>
    obtain ⟨j, hj, path⟩ := ih
    rcases normalize_step h lo a b with he | step
    · exact ⟨j, by omega, he ▸ path⟩
    · exact ⟨j + 1, by omega, .step step path⟩

theorem normalize_path_entered {s t : BinTree} {k : Nat} (h : RotSteps k s t)
    (lo a b : Nat) (hs : ¬ hasInterval a b s lo) (ht : hasInterval a b t lo) :
    ∃ j, j + 1 ≤ k ∧ RotSteps j (normalize s lo a b) (normalize t lo a b) := by
  induction h with
  | refl => exact False.elim (hs ht)
  | @step k s u t h rest ih =>
    by_cases hu : hasInterval a b u lo
    · obtain ⟨j,hj,path⟩ := normalize_path rest lo a b
      have he : normalize s lo a b = normalize u lo a b :=
        (normalize_enters h lo a b hs hu).trans (normalize_fixes u lo a b hu).symm
      exact ⟨j, by omega, he ▸ path⟩
    · obtain ⟨j, hj, path⟩ := ih hu ht
      rcases normalize_step h lo a b with he | step
      · exact ⟨j, by omega, he ▸ path⟩
      · exact ⟨j + 1, by omega, .step step path⟩

/-- The insertion of a target edge that is already flippable can be chosen first. -/
theorem prefer_insertion {s u t : BinTree} {k : Nat} (h : RotSteps k s t) (first : RotStep s u)
    (lo a b : Nat) (hs : ¬ hasInterval a b s lo) (hu : hasInterval a b u lo)
    (ht : hasInterval a b t lo) : ∃ j, j + 1 ≤ k ∧ RotSteps j u t := by
  obtain ⟨j, hj, path⟩ := normalize_path_entered h lo a b hs ht
  rw [normalize_enters first lo a b hs hu, normalize_fixes t lo a b ht] at path
  exact ⟨j,hj,path⟩

/-- A step leaving a face that contains both endpoints cannot start a shortest path. -/
theorem shorten_departure {s u t : BinTree} {k : Nat} (first : RotStep s u) (h : RotSteps k u t)
    (lo a b : Nat) (hs : hasInterval a b s lo) (hu : ¬ hasInterval a b u lo)
    (ht : hasInterval a b t lo) : ∃ j ≤ k, RotSteps j s t := by
  obtain ⟨j, hj, path⟩ := normalize_path h lo a b
  rw [normalize_enters (OMA.RotationUpper.step_symm first) lo a b hu hs,
    normalize_fixes t lo a b ht] at path
  exact ⟨j,hj,path⟩

end OMA.RotationProjection

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

/-- Delete the indexed leaf, in left-to-right order, and suppress its parent. -/
def prune (t : BinTree) (i : Nat) : BinTree :=
  match t with
  | .leaf => .leaf
  | .node l r =>
    if i ≤ l.size then
      if l.size = 0 then r else .node (prune l i) r
    else
      if r.size = 0 then l else .node l (prune r (i - l.size - 1))

private theorem prune_left_keep (l r : BinTree) (i : Nat) (hi : i ≤ l.size)
    (hl : l.size ≠ 0) : prune (.node l r) i = .node (prune l i) r := by
  simp [prune, hi, hl]

private theorem prune_left_drop (l r : BinTree) (i : Nat) (hi : i ≤ l.size)
    (hl : l.size = 0) : prune (.node l r) i = r := by
  have h : i = 0 := by omega
  simp [prune, h, hl]

private theorem prune_right_keep (l r : BinTree) (i : Nat) (hi : ¬ i ≤ l.size)
    (hr : r.size ≠ 0) : prune (.node l r) i = .node l (prune r (i - l.size - 1)) := by
  simp [prune, hi, hr]

private theorem prune_right_drop (l r : BinTree) (i : Nat) (hi : ¬ i ≤ l.size)
    (hr : r.size = 0) : prune (.node l r) i = l := by
  simp [prune, hi, hr]

theorem prune_size (t : BinTree) (i : Nat) : (prune t i).size = t.size - 1 := by
  induction t generalizing i with
  | leaf => rfl
  | node l r il ir =>
    by_cases hi : i ≤ l.size
    · by_cases hl : l.size = 0
      · rw [prune_left_drop _ _ _ hi hl, BinTree.size, hl]
        omega
      · rw [prune_left_keep _ _ _ hi hl, BinTree.size, BinTree.size, il]
        omega
    · by_cases hr : r.size = 0
      · rw [prune_right_drop _ _ _ hi hr, BinTree.size, hr]
        omega
      · rw [prune_right_keep _ _ _ hi hr, BinTree.size, BinTree.size, ir]
        omega

theorem step_symm {s t : BinTree} (h : RotStep s t) : RotStep t s := by
  induction h with
  | rotRight a b c => exact RotStep.rotLeft a b c
  | rotLeft a b c => exact RotStep.rotRight a b c
  | inLeft _ ih => exact RotStep.inLeft ih
  | inRight _ ih => exact RotStep.inRight ih

theorem step_size {s t : BinTree} (h : RotStep s t) : s.size = t.size := by
  induction h with
  | rotRight a b c => simp only [BinTree.size] <;> omega
  | rotLeft a b c => simp only [BinTree.size] <;> omega
  | inLeft _ ih => simp only [BinTree.size, ih]
  | inRight _ ih => simp only [BinTree.size, ih]

private theorem step_size_pos {s t : BinTree} (h : RotStep s t) : s.size ≠ 0 := by
  cases h <;> simp [BinTree.size]

private theorem prune_rotate (a b c : BinTree) (i : Nat) :
    prune (.node (.node a b) c) i = prune (.node a (.node b c)) i ∨
      RotStep (prune (.node (.node a b) c) i) (prune (.node a (.node b c)) i) := by
  have hab : (.node a b : BinTree).size = 1 + a.size + b.size := rfl
  have hbc : (.node b c : BinTree).size = 1 + b.size + c.size := rfl
  by_cases ha : i ≤ a.size
  · rw [prune_left_keep (.node a b) c i (by omega) (by omega)]
    by_cases ha0 : a.size = 0
    · rw [prune_left_drop a b i ha ha0, prune_left_drop a (.node b c) i ha ha0]
      exact Or.inl rfl
    · rw [prune_left_keep a b i ha ha0, prune_left_keep a (.node b c) i ha ha0]
      exact Or.inr (RotStep.rotRight _ _ _)
  · rw [prune_right_keep a (.node b c) i ha (by omega)]
    by_cases hi : i ≤ (.node a b : BinTree).size
    · have hj : i - a.size - 1 ≤ b.size := by omega
      rw [prune_left_keep (.node a b) c i hi (by omega)]
      by_cases hb0 : b.size = 0
      · rw [prune_right_drop a b i ha hb0, prune_left_drop b c _ hj hb0]
        exact Or.inl rfl
      · rw [prune_right_keep a b i ha hb0, prune_left_keep b c _ hj hb0]
        exact Or.inr (RotStep.rotRight _ _ _)
    · have hj : ¬ i - a.size - 1 ≤ b.size := by omega
      by_cases hc0 : c.size = 0
      · rw [prune_right_drop (.node a b) c i hi hc0, prune_right_drop b c _ hj hc0]
        exact Or.inl rfl
      · rw [prune_right_keep (.node a b) c i hi hc0, prune_right_keep b c _ hj hc0]
        have h_index : i - (.node a b : BinTree).size - 1 = i - a.size - 1 - b.size - 1 := by
          omega
        rw [h_index]
        exact Or.inr (RotStep.rotRight _ _ _)

theorem prune_step {s t : BinTree} (h : RotStep s t) (i : Nat) :
    prune s i = prune t i ∨ RotStep (prune s i) (prune t i) := by
  induction h generalizing i with
  | rotRight a b c => exact prune_rotate a b c i
  | rotLeft a b c => exact (prune_rotate a b c i).elim (Or.inl ∘ Eq.symm) (Or.inr ∘ step_symm)
  | @inLeft l l' r h ih =>
    have hs := step_size h
    by_cases hi : i ≤ l.size
    · have hi' : i ≤ l'.size := hs ▸ hi
      rw [prune_left_keep l r i hi (step_size_pos h),
        prune_left_keep l' r i hi' (step_size_pos (step_symm h))]
      rcases ih i with he | he
      · exact Or.inl (congrArg (fun q => BinTree.node q r) he)
      · exact Or.inr (RotStep.inLeft he)
    · have hi' : ¬ i ≤ l'.size := hs ▸ hi
      by_cases hr : r.size = 0
      · rw [prune_right_drop l r i hi hr, prune_right_drop l' r i hi' hr]
        exact Or.inr h
      · rw [prune_right_keep l r i hi hr, prune_right_keep l' r i hi' hr, hs]
        exact Or.inr (RotStep.inLeft h)
  | @inRight l r r' h ih =>
    by_cases hi : i ≤ l.size
    · by_cases hl : l.size = 0
      · rw [prune_left_drop l r i hi hl, prune_left_drop l r' i hi hl]
        exact Or.inr h
      · rw [prune_left_keep l r i hi hl, prune_left_keep l r' i hi hl]
        exact Or.inr (RotStep.inRight h)
    · rw [prune_right_keep l r i hi (step_size_pos h),
        prune_right_keep l r' i hi (step_size_pos (step_symm h))]
      rcases ih (i - l.size - 1) with he | he
      · exact Or.inl (congrArg (BinTree.node l) he)
      · exact Or.inr (RotStep.inRight he)

/-- Pruning commutes with a rotation path up to removal of constant steps. -/
theorem prune_steps {s t : BinTree} {k : Nat} (h : RotSteps k s t) (i : Nat) :
    ∃ m ≤ k, RotSteps m (prune s i) (prune t i) := by
  induction h with
  | refl s => exact ⟨0, Nat.le_refl 0, RotSteps.refl _⟩
  | step h _ ih =>
    obtain ⟨m, hm, hp⟩ := ih
    rcases prune_step h i with he | he
    · exact ⟨m, Nat.le_succ_of_le hm, he ▸ hp⟩
    · exact ⟨m + 1, Nat.succ_le_succ hm, RotSteps.step he hp⟩

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

/-- An alternating right-left spine, rooted at the side from 2 to 3. -/
def zig : Nat → Bool → BinTree
  | 0, _ => .leaf
  | n + 1, true => .node .leaf (zig n false)
  | n + 1, false => .node (zig n true) .leaf

theorem zig_size (n : Nat) (right : Bool) : (zig n right).size = n := by
  induction n generalizing right with
  | zero => rfl
  | succ n ih => cases right <;> simp [zig, BinTree.size, ih, Nat.add_comm]

/-- Follow the leftmost branch, reversing each edge on the way to the new root. -/
def rerootLeft (t outside : BinTree) : BinTree :=
  match t with
  | .leaf => outside
  | .node l r => rerootLeft l (.node r outside)

theorem rerootLeft_size (t outside : BinTree) :
    (rerootLeft t outside).size = t.size + outside.size := by
  induction t generalizing outside with
  | leaf => simp [rerootLeft, BinTree.size]
  | node l r il ir => simp only [rerootLeft, il, BinTree.size] <;> omega

/-- In Section 3.1 of Pournin, contract vertices 0, 1, and their barred counterparts. -/
def aMinus (n : Nat) : BinTree :=
  let z := zig (n + 2) true
  let first := prune (prune z (n + 1)) (n + 1)
  let k := (n + 4) / 2 - 3
  prune (prune first k) k

/-- Contract 4, 5 and their barred counterparts, then shift the root to side 2,3. -/
def aPlus (n : Nat) : BinTree :=
  let z := zig (n + 2) true
  let first := prune (prune z 1) 1
  let k := (n + 4) / 2 - 1
  rerootLeft (prune (prune first k) k) .leaf

theorem aMinus_size (n : Nat) : (aMinus n).size = n - 2 := by
  simp [aMinus, prune_size, zig_size] <;> omega

theorem aPlus_size (n : Nat) : (aPlus n).size = n - 2 := by
  simp [aPlus, rerootLeft_size, BinTree.size, prune_size, zig_size] <;> omega

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

/-- Follow the rightmost branch to move the root one side in the opposite direction. -/
def rerootRight (t outside : BinTree) : BinTree :=
  match t with
  | .leaf => outside
  | .node l r => rerootRight r (.node outside l)

def replaceLeftLeaf (t next : BinTree) : BinTree :=
  match t with
  | .leaf => next
  | .node l r => .node (replaceLeftLeaf l next) r

def replaceRightLeaf (t next : BinTree) : BinTree :=
  match t with
  | .leaf => next
  | .node l r => .node l (replaceRightLeaf r next)

theorem rerootLeft_outside_step (t : BinTree) {a b : BinTree} (h : RotStep a b) :
    RotStep (rerootLeft t a) (rerootLeft t b) := by
  induction t generalizing a b with
  | leaf => exact h
  | node l r ih _ => exact ih (RotStep.inRight h)

theorem rerootRight_outside_step (t : BinTree) {a b : BinTree} (h : RotStep a b) :
    RotStep (rerootRight t a) (rerootRight t b) := by
  induction t generalizing a b with
  | leaf => exact h
  | node l r _ ih => exact ih (RotStep.inLeft h)

theorem rerootLeft_step {t u : BinTree} (h : RotStep t u) (o : BinTree) :
    RotStep (rerootLeft t o) (rerootLeft u o) := by
  induction h generalizing o with
  | rotRight a b c => exact rerootLeft_outside_step a (RotStep.rotLeft b c o)
  | rotLeft a b c => exact rerootLeft_outside_step a (RotStep.rotRight b c o)
  | @inLeft _ _ r _ ih => exact ih (.node r o)
  | @inRight l _ _ h _ => exact rerootLeft_outside_step l (RotStep.inLeft h)

theorem rerootRight_step {t u : BinTree} (h : RotStep t u) (o : BinTree) :
    RotStep (rerootRight t o) (rerootRight u o) := by
  induction h generalizing o with
  | rotRight a b c => exact rerootRight_outside_step c (RotStep.rotLeft o a b)
  | rotLeft a b c => exact rerootRight_outside_step c (RotStep.rotRight o a b)
  | @inLeft _ _ r h _ => exact rerootRight_outside_step r (RotStep.inRight h)
  | @inRight l _ _ _ ih => exact ih (.node o l)

theorem rerootRight_rerootLeft (t outside inside : BinTree) :
    rerootRight (rerootLeft t outside) inside =
      rerootRight outside (replaceLeftLeaf t inside) := by
  induction t generalizing outside inside with
  | leaf => rfl
  | node l r ih _ => exact ih (.node r outside) inside

theorem rerootLeft_rerootRight (t outside inside : BinTree) :
    rerootLeft (rerootRight t outside) inside =
      rerootLeft outside (replaceRightLeaf t inside) := by
  induction t generalizing outside inside with
  | leaf => rfl
  | node l r _ ih => exact ih (.node outside l) inside

theorem reroot_inverse (t : BinTree) : rerootRight (rerootLeft t .leaf) .leaf = t := by
  rw [rerootRight_rerootLeft]
  change replaceLeftLeaf t .leaf = t
  induction t with
  | leaf => rfl
  | node l r ih _ => exact congrArg (fun u => BinTree.node u r) ih

theorem reroot_preserves_path_length (t u : BinTree) (k : Nat) :
    RotSteps k (rerootLeft t .leaf) (rerootLeft u .leaf) ↔ RotSteps k t u := by
  have mapLeft {v w : BinTree} {j : Nat} (p : RotSteps j v w) :
      RotSteps j (rerootLeft v .leaf) (rerootLeft w .leaf) := by
    induction p with
    | refl v => exact .refl _
    | step h _ ih => exact .step (rerootLeft_step h .leaf) ih
  have mapRight {v w : BinTree} {j : Nat} (p : RotSteps j v w) :
      RotSteps j (rerootRight v .leaf) (rerootRight w .leaf) := by
    induction p with
    | refl v => exact .refl _
    | step h _ ih => exact .step (rerootRight_step h .leaf) ih
  refine ⟨fun p => ?_, mapLeft⟩
  simpa only [reroot_inverse] using mapRight p

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

/-- The third vertex of the triangle containing the indexed boundary side. -/
def link (t : BinTree) (i : Nat) : Nat :=
  match t with
  | .leaf => 0
  | .node l r =>
    if i ≤ l.size then
      if l.size = 0 then 1 + (BinTree.node l r).size else link l i
    else
      if r.size = 0 then 0 else l.size + 1 + link r (i - l.size - 1)

private theorem link_left_keep (l r : BinTree) (i : Nat) (hi : i ≤ l.size)
    (hl : l.size ≠ 0) : link (.node l r) i = link l i := by
  simp only [link, if_pos hi, if_neg hl]

private theorem link_left_tip (l r : BinTree) (i : Nat) (hi : i ≤ l.size)
    (hl : l.size = 0) : link (.node l r) i = 1 + (BinTree.node l r).size := by
  simp only [link, if_pos hi, if_pos hl]

private theorem link_right_keep (l r : BinTree) (i : Nat) (hi : ¬ i ≤ l.size)
    (hr : r.size ≠ 0) : link (.node l r) i = l.size + 1 + link r (i - l.size - 1) := by
  simp only [link, if_neg hi, if_neg hr]

private theorem link_right_tip (l r : BinTree) (i : Nat) (hi : ¬ i ≤ l.size)
    (hr : r.size = 0) : link (.node l r) i = 0 := by
  simp only [link, if_neg hi, if_pos hr]

private theorem prune_rotate_link (a b c : BinTree) (i : Nat) :
    (link (.node (.node a b) c) i ≠ link (.node a (.node b c)) i ∧
      prune (.node (.node a b) c) i = prune (.node a (.node b c)) i) ∨
    (link (.node (.node a b) c) i = link (.node a (.node b c)) i ∧
      RotStep (prune (.node (.node a b) c) i) (prune (.node a (.node b c)) i)) := by
  have hab : (.node a b : BinTree).size = 1 + a.size + b.size := rfl
  have hbc : (.node b c : BinTree).size = 1 + b.size + c.size := rfl
  by_cases ha : i ≤ a.size
  · have hi : i ≤ (.node a b : BinTree).size := by omega
    have hab0 : (.node a b : BinTree).size ≠ 0 := by omega
    rw [prune_left_keep _ _ _ hi hab0, link_left_keep _ _ _ hi hab0]
    by_cases ha0 : a.size = 0
    · rw [prune_left_drop a b i ha ha0, prune_left_drop a (.node b c) i ha ha0]
      rw [link_left_tip a b i ha ha0, link_left_tip a (.node b c) i ha ha0]
      exact Or.inl ⟨by simp only [BinTree.size] <;> omega, rfl⟩
    · rw [prune_left_keep a b i ha ha0, prune_left_keep a (.node b c) i ha ha0]
      rw [link_left_keep a b i ha ha0, link_left_keep a (.node b c) i ha ha0]
      exact Or.inr ⟨rfl, RotStep.rotRight _ _ _⟩
  · have hbc0 : (.node b c : BinTree).size ≠ 0 := by omega
    rw [prune_right_keep a (.node b c) i ha hbc0, link_right_keep a (.node b c) i ha hbc0]
    by_cases hi : i ≤ (.node a b : BinTree).size
    · have hj : i - a.size - 1 ≤ b.size := by omega
      have hab0 : (.node a b : BinTree).size ≠ 0 := by omega
      rw [prune_left_keep _ _ _ hi hab0, link_left_keep _ _ _ hi hab0]
      by_cases hb0 : b.size = 0
      · rw [prune_right_drop a b i ha hb0, prune_left_drop b c _ hj hb0]
        rw [link_right_tip a b i ha hb0, link_left_tip b c _ hj hb0]
        exact Or.inl ⟨by omega, rfl⟩
      · rw [prune_right_keep a b i ha hb0, prune_left_keep b c _ hj hb0]
        rw [link_right_keep a b i ha hb0, link_left_keep b c _ hj hb0]
        exact Or.inr ⟨rfl, RotStep.rotRight _ _ _⟩
    · have hj : ¬ i - a.size - 1 ≤ b.size := by omega
      by_cases hc0 : c.size = 0
      · rw [prune_right_drop _ _ _ hi hc0, prune_right_drop b c _ hj hc0]
        rw [link_right_tip _ _ _ hi hc0, link_right_tip b c _ hj hc0]
        exact Or.inl ⟨by omega, rfl⟩
      · rw [prune_right_keep _ _ _ hi hc0, prune_right_keep b c _ hj hc0]
        rw [link_right_keep _ _ _ hi hc0, link_right_keep b c _ hj hc0]
        have h_index : i - (.node a b : BinTree).size - 1 = i - a.size - 1 - b.size - 1 := by
          omega
        rw [h_index]
        exact Or.inr ⟨by omega, RotStep.rotRight _ _ _⟩

/-- A rotation incident to the selected side disappears on contracting that side. -/
theorem prune_step_link {s t : BinTree} (h : RotStep s t) (i : Nat) :
    (link s i ≠ link t i ∧ prune s i = prune t i) ∨
      (link s i = link t i ∧ RotStep (prune s i) (prune t i)) := by
  induction h generalizing i with
  | rotRight a b c => exact prune_rotate_link a b c i
  | rotLeft a b c =>
    rcases prune_rotate_link a b c i with ⟨hne, hp⟩ | ⟨heq, hp⟩
    · exact Or.inl ⟨Ne.symm hne, hp.symm⟩
    · exact Or.inr ⟨heq.symm, step_symm hp⟩
  | @inLeft l l' r h ih =>
    have hs := step_size h
    by_cases hi : i ≤ l.size
    · have hi' : i ≤ l'.size := hs ▸ hi
      rw [prune_left_keep l r i hi (step_size_pos h),
        prune_left_keep l' r i hi' (step_size_pos (step_symm h)),
        link_left_keep l r i hi (step_size_pos h),
        link_left_keep l' r i hi' (step_size_pos (step_symm h))]
      rcases ih i with ⟨hne, hp⟩ | ⟨heq, hp⟩
      · exact Or.inl ⟨hne, congrArg (fun q => BinTree.node q r) hp⟩
      · exact Or.inr ⟨heq, RotStep.inLeft hp⟩
    · have hi' : ¬ i ≤ l'.size := hs ▸ hi
      by_cases hr : r.size = 0
      · rw [prune_right_drop l r i hi hr, prune_right_drop l' r i hi' hr,
          link_right_tip l r i hi hr, link_right_tip l' r i hi' hr]
        exact Or.inr ⟨rfl, h⟩
      · rw [prune_right_keep l r i hi hr, prune_right_keep l' r i hi' hr,
          link_right_keep l r i hi hr, link_right_keep l' r i hi' hr, hs]
        exact Or.inr ⟨rfl, RotStep.inLeft h⟩
  | @inRight l r r' h ih =>
    by_cases hi : i ≤ l.size
    · by_cases hl : l.size = 0
      · rw [prune_left_drop l r i hi hl, prune_left_drop l r' i hi hl,
          link_left_tip l r i hi hl, link_left_tip l r' i hi hl]
        exact Or.inr ⟨by simp only [BinTree.size, step_size h], h⟩
      · rw [prune_left_keep l r i hi hl, prune_left_keep l r' i hi hl,
          link_left_keep l r i hi hl, link_left_keep l r' i hi hl]
        exact Or.inr ⟨rfl, RotStep.inRight h⟩
    · rw [prune_right_keep l r i hi (step_size_pos h),
        prune_right_keep l r' i hi (step_size_pos (step_symm h)),
        link_right_keep l r i hi (step_size_pos h),
        link_right_keep l r' i hi (step_size_pos (step_symm h))]
      rcases ih (i - l.size - 1) with ⟨hne, hp⟩ | ⟨heq, hp⟩
      · exact Or.inl ⟨fun e => hne (Nat.add_left_cancel e), congrArg (BinTree.node l) hp⟩
      · exact Or.inr ⟨congrArg (l.size + 1 + ·) heq, RotStep.inRight hp⟩

/-- Distinct endpoint links force at least one lost rotation. -/
theorem prune_steps_of_link_ne {s t : BinTree} {k : Nat} (h : RotSteps k s t)
    {i : Nat} (hne : link s i ≠ link t i) : ∃ m < k, RotSteps m (prune s i) (prune t i) := by
  induction h with
  | refl s => exact False.elim (hne rfl)
  | step h rest ih =>
    rcases prune_step_link h i with ⟨_, hp⟩ | ⟨hl, hp⟩
    · obtain ⟨m, hm, hq⟩ := prune_steps rest i
      exact ⟨m, Nat.lt_succ_of_le hm, hp ▸ hq⟩
    · obtain ⟨m, hm, hq⟩ := ih (fun h' => hne (hl.trans h'))
      exact ⟨m + 1, Nat.succ_lt_succ hm, RotSteps.step hp hq⟩

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

/-- A path with its length and the number of changes of link at side `i`. -/
inductive LinkSteps (i : Nat) : Nat → Nat → BinTree → BinTree → Prop
  | refl (t : BinTree) : LinkSteps i 0 0 t t
  | stay {k j : Nat} {s t u : BinTree} : RotStep s t → link s i = link t i →
      LinkSteps i k j t u → LinkSteps i (k + 1) j s u
  | change {k j : Nat} {s t u : BinTree} : RotStep s t → link s i ≠ link t i →
      LinkSteps i k j t u → LinkSteps i (k + 1) (j + 1) s u

/-- Attaching the link-change count requires no choices of rotations beyond the path. -/
theorem mark_steps {k : Nat} {s t : BinTree} (h : RotSteps k s t) (i : Nat) :
    ∃ j, LinkSteps i k j s t := by
  induction h with
  | refl t => exact ⟨0, LinkSteps.refl t⟩
  | @step k s t u step rest ih =>
    obtain ⟨j, mark⟩ := ih
    if h : link s i = link t i then
      exact ⟨j, LinkSteps.stay step h mark⟩
    else
      exact ⟨j + 1, LinkSteps.change step h mark⟩

/-- The projected path is shorter by exactly the number of incident rotations. -/
theorem prune_marked_steps {i k j : Nat} {s t : BinTree} (h : LinkSteps i k j s t) :
    j ≤ k ∧ RotSteps (k - j) (prune s i) (prune t i) := by
  induction h with
  | refl t => exact ⟨Nat.le_refl 0, RotSteps.refl _⟩
  | @stay k j s t u step hs rest ih =>
    obtain ⟨hle, hp⟩ := ih
    rcases prune_step_link step i with ⟨hne, _⟩ | ⟨_, hprune⟩
    · exact False.elim (hne hs)
    · have eq : k + 1 - j = (k - j) + 1 := by omega
      rw [eq]
      exact ⟨Nat.le_succ_of_le hle, RotSteps.step hprune hp⟩
  | @change k j s t u step hs rest ih =>
    obtain ⟨hle, hp⟩ := ih
    rcases prune_step_link step i with ⟨_, he⟩ | ⟨he, _⟩
    · rw [show k + 1 - (j + 1) = k - j by omega]
      exact ⟨Nat.succ_le_succ hle, he ▸ hp⟩
    · exact False.elim (hs he)

/-- No link changes means the selected side has the same link at both endpoints. -/
theorem link_eq_of_no_changes {i k : Nat} {s t : BinTree} (h : LinkSteps i k 0 s t) :
    link s i = link t i := by
  generalize hj : (0 : Nat) = j at h
  induction h with
  | refl t => rfl
  | stay _ hlink _ ih => exact hlink.trans (ih hj)
  | change _ _ _ _ => omega

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

/-- The third vertex of the indexed side is still in the interval of the tree. -/
theorem link_le (t : BinTree) (i : Nat) : link t i ≤ t.size + 1 := by
  induction t generalizing i with
  | leaf => simp [link, BinTree.size]
  | node l r il ir =>
    by_cases hi : i ≤ l.size
    · by_cases hl : l.size = 0
      · rw [link_left_tip _ _ _ hi hl] <;> omega
      · rw [link_left_keep _ _ _ hi hl]
        have := il i
        simp only [BinTree.size] <;> omega
    · by_cases hr : r.size = 0
      · rw [link_right_tip _ _ _ hi hr] <;> omega
      · rw [link_right_keep _ _ _ hi hr]
        have := ir (i - l.size - 1)
        simp only [BinTree.size] <;> omega

/-- At the boundary between the two subtrees, both leaves meet only at a cherry. -/
theorem ear_cases (l r : BinTree) (i : Nat) :
    link (.node l r) i = i + 2 ↔
      (i < l.size ∧ link l i = i + 2) ∨
      (i = l.size ∧ l.size = 0 ∧ r.size = 0) ∨
      (l.size < i ∧ link r (i - l.size - 1) = (i - l.size - 1) + 2) := by
  rcases Nat.lt_trichotomy i l.size with h | h | h
  · have hl : l.size ≠ 0 := by omega
    rw [link_left_keep _ _ _ (by omega) hl]
    constructor
    · exact fun he => Or.inl ⟨h,he⟩
    · rintro (⟨_,he⟩ | ⟨he,_,_⟩ | ⟨he,_⟩)
      · exact he
      · omega
      · omega
  · have hi : i ≤ l.size := by omega
    by_cases hl : l.size = 0
    · rw [link_left_tip _ _ _ hi hl]
      simp only [BinTree.size]
      constructor
      · intro e
        exact Or.inr (Or.inl ⟨h,hl,by omega⟩)
      · rintro (⟨he,_⟩ | ⟨_,_,e⟩ | ⟨he,_⟩) <;> omega
    · rw [link_left_keep _ _ _ hi hl]
      have hb := link_le l i
      constructor
      · omega
      · rintro (⟨he,_⟩ | ⟨_,he,_⟩ | ⟨he,_⟩)
        · omega
        · exact False.elim (hl he)
        · omega
  · have hi : ¬ i ≤ l.size := by omega
    have i' : i = l.size + 1 + (i - l.size - 1) := by omega
    by_cases hr : r.size = 0
    · rw [link_right_tip _ _ _ hi hr]
      cases r with
      | leaf => simp only [link, BinTree.size] <;> omega
      | node x y => simp only [BinTree.size] at hr <;> omega
    · rw [link_right_keep _ _ _ hi hr]
      constructor
      · intro e
        exact Or.inr (Or.inr ⟨h, by omega⟩)
      · rintro (⟨he,_⟩ | ⟨he,_,_⟩ | ⟨_,he⟩) <;> omega

/-- Either boundary side of an ear determines the other. -/
theorem earlink_equiv (t : BinTree) (i : Nat) (hi : i + 1 ≤ t.size) :
    link t i = i + 2 ↔ link t (i + 1) = i := by
  induction t generalizing i with
  | leaf => simp [BinTree.size] at hi
  | node l r il ir =>
    have hs : (.node l r : BinTree).size = 1 + l.size + r.size := rfl
    rcases Nat.lt_trichotomy i l.size with h | h | h
    · have hl : l.size ≠ 0 := by omega
      rw [link_left_keep _ _ _ (by omega) hl, link_left_keep _ _ _ (by omega) hl]
      exact il i (by omega)
    · have hle : i ≤ l.size := by omega
      have hgt : ¬ i + 1 ≤ l.size := by omega
      by_cases hl : l.size = 0
      · rw [link_left_tip _ _ _ hle hl]
        by_cases hr : r.size = 0
        · rw [link_right_tip _ _ _ hgt hr]
          constructor <;> intro <;> omega
        · rw [link_right_keep _ _ _ hgt hr]
          constructor <;> intro <;> omega
      · rw [link_left_keep _ _ _ hle hl]
        have hb := link_le l i
        by_cases hr : r.size = 0
        · rw [link_right_tip _ _ _ hgt hr]
          constructor <;> intro <;> omega
        · rw [link_right_keep _ _ _ hgt hr]
          constructor <;> intro <;> omega
    · have hn : ¬ i ≤ l.size := by omega
      have hn' : ¬ i + 1 ≤ l.size := by omega
      have hr : r.size ≠ 0 := by omega
      rw [link_right_keep _ _ _ hn hr, link_right_keep _ _ _ hn' hr]
      have hpos : i - l.size - 1 + 1 ≤ r.size := by omega
      have hindex : i + 1 - l.size - 1 = (i - l.size - 1) + 1 := by omega
      rw [hindex]
      have he := ir (i - l.size - 1) hpos
      constructor
      · intro hleft
        have hlocal := he.mp (show link r (i - l.size - 1) = i - l.size - 1 + 2 by omega)
        omega
      · intro hright
        have hlocal := he.mpr (show link r (i - l.size - 1 + 1) = i - l.size - 1 by omega)
        omega

private theorem ear_after_rotateRight {a b c : BinTree} {i : Nat}
    (he : link (.node a (.node b c)) i = i + 2)
    (hn : link (.node (.node a b) c) i ≠ i + 2) :
    link (.node (.node a b) c) i = link (.node (.node a b) c) (i + 1) := by
  have hab : (.node a b : BinTree).size = 1 + a.size + b.size := rfl
  have hbc : (.node b c : BinTree).size = 1 + b.size + c.size := rfl
  rcases (ear_cases a (.node b c) i).mp he with ⟨hi,hlocal⟩ | ⟨_,_,h0⟩ | ⟨hi,hlocal⟩
  · exact False.elim (hn ((ear_cases (.node a b) c i).mpr (Or.inl ⟨by omega,
      (ear_cases a b i).mpr (Or.inl ⟨hi,hlocal⟩)⟩)))
  · omega
  · let j := i - a.size - 1
    change link (.node b c) j = j + 2 at hlocal
    have hj : i = a.size + 1 + j := by dsimp [j] <;> omega
    rcases (ear_cases b c j).mp hlocal with ⟨hjb,hinside⟩ | ⟨hjb,hb,hc⟩ | ⟨hjb,hinside⟩
    · exact False.elim (hn ((ear_cases (.node a b) c i).mpr (Or.inl ⟨by omega,
        (ear_cases a b i).mpr (Or.inr (Or.inr ⟨hi,hinside⟩))⟩)))
    · have hiAB : i ≤ (.node a b : BinTree).size := by omega
      have hab0 : (.node a b : BinTree).size ≠ 0 := by omega
      rw [link_left_keep _ _ _ hiAB hab0,
          link_right_tip a b i (by omega) hb,
          link_right_tip (.node a b) c (i + 1) (by omega) hc]
    · have hid : i - (.node a b : BinTree).size - 1 = j - b.size - 1 := by omega
      exact False.elim (hn ((ear_cases (.node a b) c i).mpr (Or.inr (Or.inr ⟨by omega,
        by rw [hid]; exact hinside⟩))))

private theorem ear_after_rotateLeft {a b c : BinTree} {i : Nat}
    (he : link (.node (.node a b) c) i = i + 2)
    (hn : link (.node a (.node b c)) i ≠ i + 2) :
    link (.node a (.node b c)) i = link (.node a (.node b c)) (i + 1) := by
  have hab : (.node a b : BinTree).size = 1 + a.size + b.size := rfl
  have hbc : (.node b c : BinTree).size = 1 + b.size + c.size := rfl
  rcases (ear_cases (.node a b) c i).mp he with ⟨hi,hlocal⟩ | ⟨_,h0,_⟩ | ⟨hi,hlocal⟩
  · rcases (ear_cases a b i).mp hlocal with ⟨hia,hinside⟩ | ⟨hia,ha,hb⟩ | ⟨hia,hinside⟩
    · exact False.elim (hn ((ear_cases a (.node b c) i).mpr (Or.inl ⟨hia,hinside⟩)))
    · have hbc0 : (.node b c : BinTree).size ≠ 0 := by omega
      rw [link_left_tip a (.node b c) i (by omega) ha,
          link_right_keep a (.node b c) (i + 1) (by omega) hbc0,
          link_left_tip b c _ (by omega) hb]
      simp only [BinTree.size] <;> omega
    · exact False.elim (hn ((ear_cases a (.node b c) i).mpr (Or.inr (Or.inr ⟨hia,
        (ear_cases b c (i - a.size - 1)).mpr (Or.inl ⟨by omega,hinside⟩)⟩))))
  · omega
  · let j := i - a.size - 1
    have hj : b.size < j := by dsimp [j] <;> omega
    have hid : j - b.size - 1 = i - (.node a b : BinTree).size - 1 := by
      dsimp [j] <;> omega
    exact False.elim (hn ((ear_cases a (.node b c) i).mpr (Or.inr (Or.inr ⟨by omega,
      (ear_cases b c j).mpr (Or.inr (Or.inr ⟨hj, by rw [hid]; exact hlocal⟩))⟩))))

/-- A rotation that introduces an ear had a common link on its two sides. -/
theorem source_links_eq_of_ear_intro {s t : BinTree} (h : RotStep s t) (i : Nat)
    (he : link t i = i + 2) (hn : link s i ≠ i + 2) :
    link s i = link s (i + 1) := by
  induction h generalizing i with
  | rotRight _ _ _ => exact ear_after_rotateRight he hn
  | rotLeft _ _ _ => exact ear_after_rotateLeft he hn
  | @inLeft l l' r step ih =>
    have hs := step_size step
    rcases (ear_cases l' r i).mp he with ⟨hi,hlocal⟩ | ⟨heq,h0,hr⟩ | ⟨hi,hlocal⟩
    · have hi' : i < l.size := by omega
      have hl : l.size ≠ 0 := by omega
      have hlocaln : link l i ≠ i + 2 := by
        intro e
        exact hn ((ear_cases l r i).mpr (Or.inl ⟨hi', e⟩))
      rw [link_left_keep _ _ _ (by omega) hl, link_left_keep _ _ _ (by omega) hl]
      exact ih i hlocal hlocaln
    · exact False.elim (hn ((ear_cases l r i).mpr (Or.inr (Or.inl ⟨by omega,by omega,hr⟩))))
    · exact False.elim (hn ((ear_cases l r i).mpr (Or.inr (Or.inr ⟨by omega,
        by rw [hs]; exact hlocal⟩))))
  | @inRight l r r' step ih =>
    have hs := step_size step
    rcases (ear_cases l r' i).mp he with ⟨hi,hlocal⟩ | ⟨heq,h0,hr⟩ | ⟨hi,hlocal⟩
    · exact False.elim (hn ((ear_cases l r i).mpr (Or.inl ⟨hi,hlocal⟩)))
    · exact False.elim (hn ((ear_cases l r i).mpr (Or.inr (Or.inl ⟨heq,h0,by omega⟩))))
    · have hlocaln : link r (i - l.size - 1) ≠ (i - l.size - 1) + 2 := by
        intro e
        exact hn ((ear_cases l r i).mpr (Or.inr (Or.inr ⟨hi,e⟩)))
      have hr : r.size ≠ 0 := step_size_pos step
      rw [link_right_keep _ _ _ (by omega) hr, link_right_keep _ _ _ (by omega) hr,
        show i + 1 - l.size - 1 = (i - l.size - 1) + 1 by omega, ih _ hlocal hlocaln]

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

/-- Every intermediate tree on a rotation path has the same number of nodes. -/
theorem steps_size {s t : BinTree} {k : Nat} (h : RotSteps k s t) : s.size = t.size := by
  induction h with
  | refl _ => rfl
  | step h _ ih => exact (step_size h).trans ih

private theorem mark_positive {s t : BinTree} {k : Nat} (h : RotSteps k s t)
    (i : Nat) (hne : link s i ≠ link t i) : ∃ j, 0 < j ∧ LinkSteps i k j s t := by
  obtain ⟨j, marks⟩ := mark_steps h i
  cases j with
  | zero => exact False.elim (hne (link_eq_of_no_changes marks))
  | succ j => exact ⟨j + 1, Nat.succ_pos j, marks⟩

/-- Creating an ear from distinct links forces two incident flips on one side. -/
theorem adjacent_ear_changes {s t : BinTree} {k : Nat} (h : RotSteps k s t) (i : Nat)
    (valid : i + 1 ≤ t.size) (goalEar : link t i = i + 2)
    (startNoEar : link s i ≠ i + 2) (startDistinct : link s i ≠ link s (i + 1)) :
    (∃ j, 2 ≤ j ∧ LinkSteps i k j s t) ∨
      (∃ j, 2 ≤ j ∧ LinkSteps (i + 1) k j s t) := by
  induction h with
  | refl _ => exact False.elim (startNoEar goalEar)
  | @step k s t u face rest ih =>
    have tailNoEar : link t i ≠ i + 2 := by
      intro ear
      exact startDistinct (source_links_eq_of_ear_intro face i ear startNoEar)
    by_cases first : link s i = link t i
    · by_cases second : link s (i + 1) = link t (i + 1)
      · have tailDistinct : link t i ≠ link t (i + 1) := by
          intro eq
          exact startDistinct (first.trans (eq.trans second.symm))
        rcases ih valid goalEar tailNoEar tailDistinct with ⟨j, hbound, marked⟩ | ⟨j, hbound, marked⟩
        · exact Or.inl ⟨j, hbound, LinkSteps.stay face first marked⟩
        · exact Or.inr ⟨j, hbound, LinkSteps.stay face second marked⟩
      · have tailValid : i + 1 ≤ t.size := (steps_size rest).symm ▸ valid
        have tailNeedsChange : link t (i + 1) ≠ link u (i + 1) := by
          intro eq
          apply tailNoEar
          exact (earlink_equiv t i tailValid).mpr (eq.trans ((earlink_equiv u i valid).mp goalEar))
        obtain ⟨j, hj, marked⟩ := mark_positive rest (i + 1) tailNeedsChange
        exact Or.inr ⟨j + 1, by omega, LinkSteps.change face second marked⟩
    · have tailNeedsChange : link t i ≠ link u i := fun eq => tailNoEar (eq.trans goalEar)
      obtain ⟨j, hj, marked⟩ := mark_positive rest i tailNeedsChange
      exact Or.inl ⟨j + 1, by omega, LinkSteps.change face first marked⟩

/-- On one side of the ear, contraction saves at least two rotations. -/
theorem prune_ear_boundary {s t : BinTree} {k : Nat} (h : RotSteps k s t) (i : Nat)
    (valid : i + 1 ≤ t.size) (goalEar : link t i = i + 2)
    (startNoEar : link s i ≠ i + 2) (startDistinct : link s i ≠ link s (i + 1)) :
    ∃ d, (d = i ∨ d = i + 1) ∧ ∃ m, m + 2 ≤ k ∧ RotSteps m (prune s d) (prune t d) := by
  rcases adjacent_ear_changes h i valid goalEar startNoEar startDistinct with
    ⟨j, hj, marked⟩ | ⟨j, hj, marked⟩
  · obtain ⟨hk, projected⟩ := prune_marked_steps marked
    exact ⟨i, Or.inl rfl, k - j, by omega, projected⟩
  · obtain ⟨hk, projected⟩ := prune_marked_steps marked
    exact ⟨i + 1, Or.inr rfl, k - j, by omega, projected⟩

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

/-- Contracting two different boundary sides is independent of their order. -/
theorem prune_commute (t : BinTree) (i j : Nat) (hij : i < j) (hj : j ≤ t.size) :
    prune (prune t j) i = prune (prune t i) (j - 1) := by
  induction t generalizing i j with
  | leaf => simp [BinTree.size] at hj <;> omega
  | node l r il ir =>
    have hsize : (.node l r : BinTree).size = 1 + l.size + r.size := rfl
    by_cases hjLeft : j ≤ l.size
    · have hiLeft : i ≤ l.size := by omega
      have hl : l.size ≠ 0 := by omega
      rw [prune_left_keep l r j hjLeft hl, prune_left_keep l r i hiLeft hl]
      have hi' : i ≤ (prune l j).size := by rw [prune_size] <;> omega
      have hj' : j - 1 ≤ (prune l i).size := by rw [prune_size] <;> omega
      by_cases hl1 : l.size = 1
      · rw [prune_left_drop _ _ _ hi' (by rw [prune_size, hl1]),
          prune_left_drop _ _ _ hj' (by rw [prune_size, hl1])]
      · rw [prune_left_keep _ _ _ hi' (by rw [prune_size] <;> omega),
          prune_left_keep _ _ _ hj' (by rw [prune_size] <;> omega), il i j hij hjLeft]
    · by_cases hiLeft : i ≤ l.size
      · by_cases hl : l.size = 0 <;> by_cases hr : r.size = 0
        · rw [prune_right_drop l r j hjLeft hr, prune_left_drop l r i hiLeft hl]
          cases l <;> cases r <;> simp [BinTree.size, prune] at hl hr ⊢
        · rw [prune_right_keep l r j hjLeft hr, prune_left_drop l r i hiLeft hl,
            prune_left_drop _ _ _ hiLeft hl, hl]
          simp only [Nat.sub_zero]
        · rw [prune_right_drop l r j hjLeft hr, prune_left_keep l r i hiLeft hl,
            prune_right_drop _ _ _ (by rw [prune_size] <;> omega) hr]
        · rw [prune_right_keep l r j hjLeft hr, prune_left_keep l r i hiLeft hl,
            prune_left_keep _ _ _ hiLeft hl,
            prune_right_keep _ _ _ (by rw [prune_size] <;> omega) hr, prune_size]
          congr 2
          omega
      · have hr : r.size ≠ 0 := by omega
        rw [prune_right_keep l r j hjLeft hr, prune_right_keep l r i hiLeft hr]
        have hsub : i - l.size - 1 < j - l.size - 1 := by omega
        have hjr : j - l.size - 1 ≤ r.size := by omega
        have hj' : ¬ j - 1 ≤ l.size := by omega
        by_cases hr1 : r.size = 1
        · rw [prune_right_drop _ _ _ hiLeft (by rw [prune_size, hr1]),
            prune_right_drop _ _ _ hj' (by rw [prune_size, hr1])]
        · rw [prune_right_keep _ _ _ hiLeft (by rw [prune_size] <;> omega),
            prune_right_keep _ _ _ hj' (by rw [prune_size] <;> omega),
            ir (i - l.size - 1) (j - l.size - 1) hsub hjr]
          congr 2
          omega

/-- Consecutive sides can all be contracted using the original first-side index. -/
theorem prune_three_commute (t : BinTree) (i d e : Nat) (valid : i + 2 ≤ t.size)
    (hd : d = i + 1 ∨ d = i + 2) (he : e = i ∨ e = i + 1) :
    prune (prune (prune t d) e) i = prune (prune (prune t i) i) i := by
  have h1 : prune (prune t (i + 1)) i = prune (prune t i) i := by
    rw [prune_commute t i (i + 1) (by omega) (by omega), Nat.add_sub_cancel]
  have h2 : prune (prune t (i + 2)) i = prune (prune t i) (i + 1) := by
    rw [prune_commute t i (i + 2) (by omega) (by omega), show i + 2 - 1 = i + 1 by omega]
  have h3 (x : Nat) : prune (prune (prune t x) (i + 1)) i = prune (prune (prune t x) i) i := by
    rw [prune_commute (prune t x) i (i + 1) (by omega) (by rw [prune_size] <;> omega), Nat.add_sub_cancel]
  rcases hd with rfl | rfl <;> rcases he with rfl | rfl
  · rw [h1]
  · rw [h3, h1]
  · rw [h2, h3]
  · rw [h3, h2, h3]

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

/-- A chain of two newly formed ears and a final link change saves five steps. -/
theorem prune_three_saves_five {s t : BinTree} {k : Nat} (path : RotSteps k s t) (i : Nat)
    (valid : i + 2 ≤ t.size)
    (firstEar : link t (i + 1) = (i + 1) + 2)
    (firstNoEar : link s (i + 1) ≠ (i + 1) + 2)
    (firstLinks : link s (i + 1) ≠ link s (i + 1 + 1))
    (second : ∀ d, d = i + 1 ∨ d = i + 2 →
      link (prune t d) i = i + 2 ∧ link (prune s d) i ≠ i + 2 ∧
        link (prune s d) i ≠ link (prune s d) (i + 1))
    (third : ∀ d e, (d = i + 1 ∨ d = i + 2) → (e = i ∨ e = i + 1) →
      link (prune (prune s d) e) i ≠ link (prune (prune t d) e) i) :
    ∃ p, p + 5 ≤ k ∧ RotSteps p (prune (prune (prune s i) i) i)
      (prune (prune (prune t i) i) i) := by
  obtain ⟨d, hd, k', hk', first⟩ := prune_ear_boundary path (i + 1) valid firstEar firstNoEar firstLinks
  have vd : i + 1 ≤ (prune t d).size := by rw [prune_size] <;> omega
  obtain ⟨ear, hn, distinct⟩ := second d hd
  obtain ⟨e, he, k'', hk'', next⟩ := prune_ear_boundary first i vd ear hn distinct
  obtain ⟨p, hp, last⟩ := prune_steps_of_link_ne next (third d e hd he)
  have vs : i + 2 ≤ s.size := (steps_size path).symm ▸ valid
  have hNormS := prune_three_commute s i d e vs hd he
  have hNormT := prune_three_commute t i d e valid hd he
  exact ⟨p, by omega, by simpa only [hNormS, hNormT] using last⟩

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

private theorem size_zero_eq_leaf (t : BinTree) (h : t.size = 0) : t = .leaf := by
  cases t with
  | leaf => rfl
  | node a b => simp only [BinTree.size] at h <;> omega

private theorem size_one_eq_cherry (t : BinTree) (h : t.size = 1) : t = .node .leaf .leaf := by
  cases t with
  | leaf => simp [BinTree.size] at h
  | node a b =>
    simp only [BinTree.size] at h
    rw [size_zero_eq_leaf a (by omega), size_zero_eq_leaf b (by omega)]

/-- If the first side's link jumps from vertex 3 to the far side, the next two sides form an ear. -/
theorem first_link_pivot {s t : BinTree} (step : RotStep s t) (hs : link s 0 = 3)
    (ht : 3 < link t 0) :
    link t 1 = 3 ∧ link (prune t 1) 1 = link t 0 - 1 ∧
      link (prune t 2) 1 = link t 0 - 1 := by
  induction step with
  | rotRight a b c =>
    by_cases ha : a.size = 0
    · have hA : a = .leaf := size_zero_eq_leaf a ha
      subst a
      rw [link_left_keep (.node .leaf b) c 0 (Nat.zero_le _) (by simp [BinTree.size]),
        link_left_tip .leaf b 0 (Nat.zero_le _) rfl] at hs
      simp only [BinTree.size] at hs
      have hb : b.size = 1 := by omega
      have hB : b = .node .leaf .leaf := size_one_eq_cherry b hb
      subst b
      have htree : (BinTree.node (BinTree.node .leaf .leaf) c).size ≠ 0 := by simp [BinTree.size]
      have hkeep : (BinTree.node .leaf c).size ≠ 0 := by simp [BinTree.size]
      have ht0 : link (.node .leaf (.node (.node .leaf .leaf) c)) 0 = c.size + 4 := by
        rw [link_left_tip _ _ _ (Nat.zero_le _) rfl]
        simp only [BinTree.size] <;> omega
      have h1 : link (.node .leaf (.node (.node .leaf .leaf) c)) 1 = 3 := by
        rw [link_right_keep _ _ _ (by decide : ¬ 1 ≤ BinTree.leaf.size) htree]
        change 1 + link (.node (.node .leaf .leaf) c) 0 = 3
        rw [link_left_keep _ _ _ (by decide : 0 ≤ (BinTree.node .leaf .leaf).size)
          (by decide : (BinTree.node .leaf .leaf).size ≠ 0), link_left_tip _ _ _ (Nat.zero_le _) rfl]
        rfl
      have hproj (i : Nat) (hi : i = 1 ∨ i = 2) :
          prune (.node .leaf (.node (.node .leaf .leaf) c)) i = .node .leaf (.node .leaf c) := by
        have hi_pos : ¬ i ≤ BinTree.leaf.size := by change ¬ i ≤ 0 <;> omega
        rw [prune_right_keep .leaf _ i hi_pos htree]
        rw [prune_left_keep _ c _ (by change i - 0 - 1 ≤ 1 <;> omega) (by decide)]
        rcases hi with rfl | rfl <;> rfl
      refine ⟨h1, ?_, ?_⟩
      all_goals
        rw [hproj _ (by omega), ht0, link_right_keep _ _ _ (by decide : ¬ 1 ≤ BinTree.leaf.size) hkeep]
        change 1 + link (.node .leaf c) 0 = c.size + 4 - 1
        rw [link_left_tip _ _ _ (Nat.zero_le _) rfl]
        simp only [BinTree.size] <;> omega
    · rw [link_left_keep _ _ _ (Nat.zero_le _) (by simp [BinTree.size]),
        link_left_keep _ _ _ (Nat.zero_le _) ha] at hs
      rw [link_left_keep _ _ _ (Nat.zero_le _) ha] at ht
      omega
  | rotLeft a b c =>
    by_cases ha : a.size = 0
    · rw [link_left_tip _ _ _ (Nat.zero_le _) ha] at hs
      rw [link_left_keep _ _ _ (Nat.zero_le _) (by simp [BinTree.size]),
        link_left_tip _ _ _ (Nat.zero_le _) ha] at ht
      simp only [BinTree.size] at hs ht <;> omega
    · rw [link_left_keep _ _ _ (Nat.zero_le _) ha] at hs
      rw [link_left_keep _ _ _ (Nat.zero_le _) (by simp [BinTree.size]),
        link_left_keep _ _ _ (Nat.zero_le _) ha] at ht
      omega
  | @inLeft l l' r step ih =>
    have hls := step_size step
    rw [link_left_keep _ _ _ (Nat.zero_le _) (step_size_pos step)] at hs
    rw [link_left_keep _ _ _ (Nat.zero_le _) (step_size_pos (step_symm step))] at ht
    have hlarge := link_le l' 0
    obtain ⟨h1,h2,h3⟩ := ih hs ht
    rw [link_left_keep _ _ _ (Nat.zero_le _) (by omega),
      link_left_keep _ _ _ (by omega : 1 ≤ l'.size) (by omega),
      prune_left_keep _ _ _ (by omega : 1 ≤ l'.size) (by omega),
      prune_left_keep _ _ _ (by omega : 2 ≤ l'.size) (by omega),
      link_left_keep _ _ _ (by rw [prune_size] <;> omega) (by rw [prune_size] <;> omega),
      link_left_keep _ _ _ (by rw [prune_size] <;> omega) (by rw [prune_size] <;> omega)]
    exact ⟨h1,h2,h3⟩
  | @inRight l r r' step ih =>
    by_cases hl : l.size = 0
    · rw [link_left_tip _ _ _ (Nat.zero_le _) hl] at hs ht
      simp only [BinTree.size, step_size step] at hs ht <;> omega
    · rw [link_left_keep _ _ _ (Nat.zero_le _) hl] at hs ht
      omega

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

theorem steps_append {j k : Nat} {s t u : BinTree} (a : RotSteps j s t)
    (b : RotSteps k t u) : RotSteps (j + k) s u := by
  induction a with
  | refl _ => simpa only [Nat.zero_add] using b
  | @step j s t v step rest ih =>
    rw [show j + 1 + k = (j + k) + 1 by omega]
    exact RotSteps.step step (ih b)

theorem steps_reverse {k : Nat} {s t : BinTree} (h : RotSteps k s t) : RotSteps k t s := by
  induction h with
  | refl t => exact RotSteps.refl t
  | @step k s t u step rest ih => exact steps_append ih (RotSteps.step (step_symm step) (RotSteps.refl s))

theorem marked_path {i k j : Nat} {s t : BinTree} (p : LinkSteps i k j s t) : RotSteps k s t := by
  induction p with
  | refl t => exact RotSteps.refl t
  | stay h _ _ ih => exact RotSteps.step h ih
  | change h _ _ ih => exact RotSteps.step h ih

theorem marked_append {i a b j k : Nat} {s t u : BinTree} (p : LinkSteps i a j s t)
    (q : LinkSteps i b k t u) : LinkSteps i (a+b) (j+k) s u := by
  induction p with
  | refl _ => simpa only [Nat.zero_add] using q
  | @stay a j s t v step link rest ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact LinkSteps.stay step link (ih q)
  | @change a j s t v step link rest ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, show j + 1 + k = (j + k) + 1 by omega]
    exact LinkSteps.change step link (ih q)

theorem marked_reverse {i k j : Nat} {s t : BinTree} (p : LinkSteps i k j s t) :
    LinkSteps i k j t s := by
  induction p with
  | refl t => exact LinkSteps.refl t
  | stay step same rest ih => exact marked_append ih (LinkSteps.stay (step_symm step) same.symm (LinkSteps.refl _))
  | change step diff rest ih => exact marked_append ih (LinkSteps.change (step_symm step) (Ne.symm diff) (LinkSteps.refl _))

/-- A marked path with a single incidence decomposes at that rotation. -/
theorem split_single_change {i k : Nat} {s t : BinTree} (p : LinkSteps i k 1 s t) :
    ∃ a b u v, k = a + 1 + b ∧ LinkSteps i a 0 s u ∧ RotStep u v ∧ LinkSteps i b 0 v t := by
  generalize hcount : (1 : Nat) = j at p
  induction p with
  | refl t => omega
  | @stay k j s t x step same rest ih =>
    obtain ⟨a,b,u,v,hk,pre,pivot,post⟩ := ih hcount
    exact ⟨a+1,b,u,v,by omega,LinkSteps.stay step same pre,pivot,post⟩
  | @change k j s t x step diff rest ih =>
    have hj : j = 0 := by omega
    subst j
    exact ⟨0,k,s,t,by omega,LinkSteps.refl s,step,rest⟩

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

/-- If the first side has at most one incidence, the neighboring side saves two. -/
theorem prune_second_of_first_sparse {s t : BinTree} {k : Nat} (path : RotSteps k s t)
    (limit : ∀ j, LinkSteps 0 k j s t → j ≤ 1)
    (valid : 1 ≤ s.size) (startEar : link s 0 = 2) (goalNoEar : link t 0 ≠ 2)
    (goalDistinct : link t 0 ≠ link t 1) :
    ∃ p, p + 2 ≤ k ∧ RotSteps p (prune s 1) (prune t 1) := by
  rcases adjacent_ear_changes (steps_reverse path) 0 valid startEar goalNoEar goalDistinct with
    ⟨j, hj, hm⟩ | ⟨j, hj, hm⟩
  · have := limit j (marked_reverse hm)
    omega
  · obtain ⟨hjk, short⟩ := prune_marked_steps (marked_reverse hm)
    exact ⟨k - j, by omega, short⟩

/-- Pournin's two-deletion pivot in Lemma 5, expressed using boundary link profiles. -/
theorem prune_second_twice_of_first_one {s t : BinTree} {k : Nat} (path : LinkSteps 0 k 1 s t)
    (valid : 2 ≤ t.size) (startFirst : link s 0 = 3) (goalFirst : 3 < link t 0)
    (goalNoEar : link t 1 ≠ 3) (goalDistinct : link t 1 ≠ link t 2)
    (prunedStart : link (prune s 1) 1 ≠ link t 0 - 1)
    (prunedGoal : ∀ d, d = 1 ∨ d = 2 → link (prune t d) 1 ≠ link t 0 - 1) :
    ∃ p, p + 4 ≤ k ∧ RotSteps p (prune (prune s 1) 1) (prune (prune t 1) 1) := by
  obtain ⟨a,b,u,v,hk,pre,pivot,post⟩ := split_single_change path
  have firstU : link u 0 = 3 := (link_eq_of_no_changes pre).symm.trans startFirst
  have firstV := link_eq_of_no_changes post
  have hV : 3 < link v 0 := by rwa [firstV]
  obtain ⟨ear, v1, v2⟩ := first_link_pivot pivot firstU hV
  have vertV : 2 ≤ v.size := (steps_size (marked_path post)).symm ▸ valid
  have upToPivot : RotSteps (a + 1) s v := steps_append (marked_path pre)
    (RotSteps.step pivot (RotSteps.refl v))
  obtain ⟨ap, ha, headPruned⟩ := prune_steps upToPivot 1
  have hdiff : link (prune s 1) 1 ≠ link (prune v 1) 1 := by rwa [v1, firstV]
  obtain ⟨a',ha',headShort⟩ := prune_steps_of_link_ne headPruned hdiff
  have postRev := steps_reverse (marked_path post)
  obtain ⟨d,hd,b',hb',oneSide⟩ := prune_ear_boundary postRev 1 vertV ear goalNoEar goalDistinct
  have diff' : link (prune t d) 1 ≠ link (prune v d) 1 := by
    refine fun he => prunedGoal d hd (he.trans ?_)
    rcases hd with rfl | rfl
    · exact v1.trans (by rw [firstV])
    · exact v2.trans (by rw [firstV])
  obtain ⟨b'', hb'', otherSide⟩ := prune_steps_of_link_ne oneSide diff'
  have tailShort : RotSteps b'' (prune (prune v 1) 1) (prune (prune t 1) 1) := by
    rcases hd with rfl | rfl
    · exact steps_reverse otherSide
    · rw [prune_commute t 1 2 (by decide) valid, prune_commute v 1 2 (by decide) vertV] at otherSide
      exact steps_reverse otherSide
  exact ⟨a' + b'', by omega, steps_append headShort tailShort⟩

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

/-- The internal branch follows the given directions. Here true is right. -/
def spine : List Bool → BinTree
  | [] => .node .leaf .leaf
  | true :: ds => .node .leaf (spine ds)
  | false :: ds => .node (spine ds) .leaf

def mirror : BinTree → BinTree
  | .leaf => .leaf
  | .node l r => .node (mirror r) (mirror l)

def alternatingPair (b : Bool) (m : Nat) : List Bool :=
  Nat.rec [] (fun _ ds => b :: (!b) :: ds) m

theorem alternatingPair_succ (b : Bool) (m : Nat) :
    alternatingPair b (m + 1) = b :: (!b) :: alternatingPair b m := rfl

def removeFirstLeft : List Bool → List Bool
  | [] => []
  | true :: ds => true :: removeFirstLeft ds
  | false :: ds => ds

theorem mirror_spine (ds : List Bool) : mirror (spine ds) = spine (ds.map (!·)) := by
  induction ds with
  | nil => rfl
  | cons b ds ih => cases b <;> simp only [spine, List.map_cons, mirror, ih, Bool.not_true, Bool.not_false]

theorem mirror_alternating (b : Bool) (m : Nat) :
    (alternatingPair b m).map (!·) = alternatingPair (!b) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [alternatingPair_succ, ih]

theorem spine_size (ds : List Bool) : (spine ds).size = ds.length + 1 := by
  induction ds with
  | nil => rfl
  | cons b ds ih => cases b <;> simp [spine, BinTree.size, ih, Nat.add_comm]

theorem prune_spine_last (ds : List Bool) (hLeft : false ∈ ds) :
    prune (spine ds) (spine ds).size = spine (removeFirstLeft ds) := by
  induction ds with
  | nil => simp at hLeft
  | cons b ds ih =>
      cases b with
      | false => simp [spine, BinTree.size, prune, removeFirstLeft] <;> omega
      | true =>
          have hd : false ∈ ds := by simpa using hLeft
          have hsize := spine_size ds
          simpa [spine, BinTree.size, prune, removeFirstLeft, hsize] using ih hd

/-- Pournin's alternating spine with its two longer end combs, for an odd polygon. -/
def oddMinus (m : Nat) : List Bool :=
  [true, true, true] ++ alternatingPair false m ++ [false, false, false]

def oddPlus (m : Nat) : List Bool :=
  [false, false, false, false] ++ alternatingPair true m ++ [true, true]

def evenMinus (m : Nat) : List Bool :=
  [true, true, true] ++ alternatingPair false (m + 1) ++ [false, false]

def evenPlus (m : Nat) : List Bool :=
  [false, false, false, false] ++ alternatingPair true m ++ [true, true, true]

theorem even_minus_deletion_word (m : Nat) :
    (removeFirstLeft (evenMinus m)).map (!·) = oddPlus m := by
  simp [evenMinus, oddPlus, alternatingPair_succ, removeFirstLeft, mirror_alternating]

theorem even_plus_deletion_word (m : Nat) :
    (removeFirstLeft (evenPlus m)).map (!·) = oddMinus m := by
  simp [evenPlus, oddMinus, removeFirstLeft, mirror_alternating]

theorem odd_minus_deletion_word (m : Nat) :
    (removeFirstLeft (oddMinus (m + 1))).map (!·) = evenPlus m := by
  simp [oddMinus, evenPlus, alternatingPair_succ, removeFirstLeft, mirror_alternating]

theorem odd_plus_deletion_word (m : Nat) :
    (removeFirstLeft (oddPlus (m + 1))).map (!·) = evenMinus m := by
  simp [oddPlus, evenMinus, removeFirstLeft, mirror_alternating]

theorem even_deletion (m : Nat) :
    mirror (prune (spine (evenMinus m)) (spine (evenMinus m)).size) = spine (oddPlus m) ∧
    mirror (prune (spine (evenPlus m)) (spine (evenPlus m)).size) = spine (oddMinus m) := by
  constructor
  · rw [prune_spine_last _ (by simp [evenMinus]), mirror_spine, even_minus_deletion_word]
  · rw [prune_spine_last _ (by simp [evenPlus]), mirror_spine, even_plus_deletion_word]

theorem odd_deletion (m : Nat) :
    mirror (prune (spine (oddMinus (m + 1))) (spine (oddMinus (m + 1))).size) =
        spine (evenPlus m) ∧
    mirror (prune (spine (oddPlus (m + 1))) (spine (oddPlus (m + 1))).size) =
        spine (evenMinus m) := by
  constructor
  · rw [prune_spine_last _ (by simp [oddMinus]), mirror_spine, odd_minus_deletion_word]
  · rw [prune_spine_last _ (by simp [oddPlus]), mirror_spine, odd_plus_deletion_word]

theorem mirror_step {t u : BinTree} (h : RotStep t u) : RotStep (mirror t) (mirror u) := by
  induction h with
  | rotRight a b c => exact RotStep.rotLeft (mirror c) (mirror b) (mirror a)
  | rotLeft a b c => exact RotStep.rotRight (mirror c) (mirror b) (mirror a)
  | inLeft _ ih => exact RotStep.inRight ih
  | inRight _ ih => exact RotStep.inLeft ih

theorem mirror_steps {t u : BinTree} {k : Nat} (h : RotSteps k t u) :
    RotSteps k (mirror t) (mirror u) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (mirror_step h) ih

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

theorem spine_size_positive (ds : List Bool) : 0 < (spine ds).size := by
  rw [spine_size]
  omega

theorem prune_spine_right_zero (ds : List Bool) : prune (spine (true :: ds)) 0 = spine ds := rfl

theorem prune_spine_right_succ (ds : List Bool) (i : Nat) :
    prune (spine (true :: ds)) (i + 1) = .node .leaf (prune (spine ds) i) := by
  have h := Nat.ne_of_gt (spine_size_positive ds)
  simp [spine, prune, BinTree.size, h]

theorem prune_spine_left_keep (ds : List Bool) (i : Nat) (hi : i ≤ (spine ds).size) :
    prune (spine (false :: ds)) i = .node (prune (spine ds) i) .leaf := by
  have h := Nat.ne_of_gt (spine_size_positive ds)
  simp [spine, prune, hi, h]

theorem prune_spine_left_drop (ds : List Bool) (i : Nat) (hi : (spine ds).size < i) :
    prune (spine (false :: ds)) i = spine ds := by
  simp [spine, prune, Nat.not_le_of_lt hi, BinTree.size]

theorem prune_spine_prefix (p u v : List Bool) (i : Nat) (hi : i ≤ (spine u).size)
    (h : prune (spine u) i = spine v) :
    prune (spine (p ++ u)) (p.count true + i) = spine (p ++ v) := by
  induction p with
  | nil => simpa using h
  | cons b p ih =>
      have hc : p.count true ≤ p.length := List.count_le_length
      cases b with
      | false =>
          simp
          rw [prune_spine_left_keep, ih]
          · rfl
          · simp only [spine_size, List.length_append] at hi ⊢
            omega
      | true =>
          simp
          rw [show p.count true + 1 + i = p.count true + i + 1 by omega,
            prune_spine_right_succ, ih]
          rfl

theorem alternate_count (b : Bool) (m : Nat) : (alternatingPair b m).count true = m := by
  induction m with
  | zero => rfl
  | succ m ih => cases b <;> simp [alternatingPair_succ, ih]

theorem alternate_length (b : Bool) (m : Nat) : (alternatingPair b m).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [alternatingPair_succ, List.length_cons, ih] <;> omega

theorem alternate_append (b : Bool) (i j : Nat) :
    alternatingPair b (i + j) = alternatingPair b i ++ alternatingPair b j := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih =>
      rw [show i + 1 + j = (i + j) + 1 by omega, alternatingPair_succ, ih,
        alternatingPair_succ]
      rfl

theorem zig_spine_even (m : Nat) (b : Bool) :
    zig (2 * m + 2) b = spine (alternatingPair b m ++ [b]) := by
  induction m with
  | zero => cases b <;> rfl
  | succ m ih =>
      rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by omega, alternatingPair_succ]
      cases b
      · change BinTree.node (.node .leaf (zig (2 * m + 2) false)) .leaf = _
        rw [ih]
        rfl
      · change BinTree.node .leaf (.node (zig (2 * m + 2) true) .leaf) = _
        rw [ih]
        rfl

theorem zig_spine_odd (m : Nat) (b : Bool) :
    zig (2 * m + 1) b = spine (alternatingPair b m) := by
  induction m with
  | zero => cases b <;> rfl
  | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, alternatingPair_succ]
      cases b
      · change BinTree.node (.node .leaf (zig (2 * m + 1) false)) .leaf = _
        rw [ih]
        rfl
      · change BinTree.node .leaf (.node (zig (2 * m + 1) true) .leaf) = _
        rw [ih]
        rfl

theorem minus_first_contractions (ds : List Bool) :
    let i := ds.length + 4
    prune (prune (spine (true :: false :: true :: false :: ds)) i) i =
      spine (true :: true :: ds) := by
  intro i
  have iEq : i = ds.length + 3 + 1 := by omega
  have first : prune (spine (true :: false :: true :: false :: ds)) i =
      spine (true :: false :: true :: ds) := by
    rw [iEq, prune_spine_right_succ, prune_spine_left_keep]
    · rw [show ds.length + 3 = ds.length + 2 + 1 by omega, prune_spine_right_succ,
        prune_spine_left_drop]
      · rfl
      · rw [spine_size] <;> omega
    · simp [spine_size]
  rw [first]
  have eq : i = (spine (true :: false :: true :: ds)).size := by
    dsimp [i]; simp [spine_size]
  rw [eq, prune_spine_last _ (by simp)]
  rfl

theorem plus_first_contractions (ds : List Bool) :
    prune (prune (spine (true :: false :: true :: false :: true :: false :: ds)) 1) 1 =
      spine (true :: false :: false :: false :: ds) := by
  have first : prune (spine (true :: false :: true :: false :: true :: false :: ds)) 1 =
      spine (true :: false :: false :: true :: false :: ds) := by
    rw [show 1 = 0 + 1 by rfl, prune_spine_right_succ,
      prune_spine_left_keep _ _ (Nat.zero_le _), prune_spine_right_zero]
    rfl
  rw [first, show 1 = 0 + 1 by rfl, prune_spine_right_succ,
    prune_spine_left_keep _ _ (Nat.zero_le _), prune_spine_left_keep _ _ (Nat.zero_le _),
    prune_spine_right_zero]
  rfl

theorem prune_twice_spine_prefix (p u v w : List Bool) (i : Nat)
    (hu : i ≤ (spine u).size) (hv : i ≤ (spine v).size)
    (h1 : prune (spine u) i = spine v) (h2 : prune (spine v) i = spine w) :
    prune (prune (spine (p ++ u)) (p.count true + i)) (p.count true + i) =
      spine (p ++ w) := by
  rw [prune_spine_prefix p u v i hu h1, prune_spine_prefix p v w i hv h2]

theorem shift_alternating (b : Bool) (m : Nat) :
    b :: alternatingPair (!b) m = alternatingPair b m ++ [b] := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [alternatingPair_succ, Bool.not_not, List.cons_append, ← ih]

theorem shift_alternating_with_last (b : Bool) (m : Nat) :
    b :: (alternatingPair (!b) m ++ [!b]) = alternatingPair b (m + 1) := by
  rw [← List.cons_append, shift_alternating, List.append_assoc, alternate_append]
  rfl

theorem generated_odd_minus (m : Nat) : aMinus (2 * m + 9) = spine (oddMinus m) := by
  have hz : zig (2 * m + 9 + 2) true =
      spine (true :: false :: true :: false :: true :: false :: alternatingPair true (m + 2)) := by
    rw [show 2 * m + 9 + 2 = 2 * (m + 5) + 1 by omega, zig_spine_odd]
    rfl
  have hfirst := minus_first_contractions (true :: false :: alternatingPair true (m + 2))
  dsimp only at hfirst
  rw [show (true :: false :: alternatingPair true (m + 2)).length + 4 =
      2 * m + 9 + 1 by simp [alternate_length] <;> omega] at hfirst
  unfold aMinus
  dsimp only
  rw [hz, hfirst]
  have hs := shift_alternating false (m + 2)
  simp only [Bool.not_false] at hs
  rw [hs, alternate_append false m 2, List.append_assoc]
  let p := [true, true, true] ++ alternatingPair false m
  have hk : (2 * m + 9 + 4) / 2 - 3 = p.count true + 0 := by
    simp [p, alternate_count] <;> omega
  rw [hk]
  change prune (prune (spine (p ++ [false, true, false, true, false])) (p.count true + 0))
    (p.count true + 0) = spine (p ++ [false, false, false])
  exact prune_twice_spine_prefix p [false, true, false, true, false] [false, false, true, false]
    [false, false, false] 0 (by decide) (by decide) rfl rfl

theorem generated_even_minus (m : Nat) : aMinus (2 * m + 10) = spine (evenMinus m) := by
  have hz : zig (2 * m + 10 + 2) true =
      spine (true :: false :: true :: false :: true :: false ::
        (alternatingPair true (m + 2) ++ [true])) := by
    rw [show 2 * m + 10 + 2 = 2 * (m + 5) + 2 by omega, zig_spine_even]
    rfl
  have hfirst :=
    minus_first_contractions (true :: false :: (alternatingPair true (m + 2) ++ [true]))
  dsimp only at hfirst
  rw [show (true :: false :: (alternatingPair true (m + 2) ++ [true])).length + 4 =
      2 * m + 10 + 1 by simp [alternate_length] <;> omega] at hfirst
  unfold aMinus
  dsimp only
  rw [hz, hfirst]
  have hs := shift_alternating_with_last false (m + 2)
  simp only [Bool.not_false] at hs
  rw [hs, show m + 2 + 1 = (m + 1) + 2 by omega, alternate_append false (m + 1) 2]
  let p := [true, true, true] ++ alternatingPair false (m + 1)
  have hk : (2 * m + 10 + 4) / 2 - 3 = p.count true + 0 := by
    simp [p, alternate_count] <;> omega
  rw [hk]
  change prune (prune (spine (p ++ [false, true, false, true])) (p.count true + 0))
    (p.count true + 0) = spine (p ++ [false, false])
  exact prune_twice_spine_prefix p [false, true, false, true] [false, false, true]
    [false, false] 0 (by decide) (by decide) rfl rfl

theorem generated_odd_plus (m : Nat) : aPlus (2 * m + 9) = spine (oddPlus m) := by
  have hz : zig (2 * m + 9 + 2) true =
      spine (true :: false :: true :: false :: true :: false :: alternatingPair true (m + 2)) := by
    rw [show 2 * m + 9 + 2 = 2 * (m + 5) + 1 by omega, zig_spine_odd]
    rfl
  unfold aPlus
  dsimp only
  rw [hz, plus_first_contractions, alternate_append true m 2]
  let p := [true, false, false, false] ++ alternatingPair true m
  have hk : (2 * m + 9 + 4) / 2 - 1 = p.count true + 4 := by
    simp [p, alternate_count] <;> omega
  rw [hk]
  change rerootLeft (prune (prune (spine (p ++ [true, false, true, false])) (p.count true + 4))
    (p.count true + 4)) .leaf = spine (oddPlus m)
  rw [prune_twice_spine_prefix p [true, false, true, false] [true, false, true] [true, true]
    4 (by decide) (by decide) rfl rfl]
  rfl

theorem generated_even_plus (m : Nat) : aPlus (2 * m + 10) = spine (evenPlus m) := by
  have hz : zig (2 * m + 10 + 2) true =
      spine (true :: false :: true :: false :: true :: false ::
        (alternatingPair true (m + 2) ++ [true])) := by
    rw [show 2 * m + 10 + 2 = 2 * (m + 5) + 2 by omega, zig_spine_even]
    rfl
  unfold aPlus
  dsimp only
  rw [hz, plus_first_contractions, alternate_append true m 2, List.append_assoc]
  let p := [true, false, false, false] ++ alternatingPair true m
  have hk : (2 * m + 10 + 4) / 2 - 1 = p.count true + 5 := by
    simp [p, alternate_count] <;> omega
  rw [hk]
  change rerootLeft (prune (prune (spine (p ++ [true, false, true, false, true])) (p.count true + 5))
    (p.count true + 5)) .leaf = spine (evenPlus m)
  rw [prune_twice_spine_prefix p [true, false, true, false, true] [true, false, true, true]
    [true, true, true] 5 (by decide) (by decide) rfl rfl]
  rfl

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

theorem even_family_first_deletion (m : Nat) {k j : Nat}
    (h : LinkSteps (2 * m + 8) k j (aMinus (2 * m + 10)) (aPlus (2 * m + 10))) :
    j ≤ k ∧ RotSteps (k - j) (aMinus (2 * m + 9)) (aPlus (2 * m + 9)) := by
  have hm : (aMinus (2 * m + 10)).size = 2 * m + 8 := by rw [aMinus_size] <;> omega
  have hp : (aPlus (2 * m + 10)).size = 2 * m + 8 := by rw [aPlus_size] <;> omega
  obtain ⟨hle, hpath⟩ := prune_marked_steps h
  have a : mirror (prune (aMinus (2 * m + 10)) (2 * m + 8)) = aPlus (2 * m + 9) := by
    rw [← hm, generated_even_minus, generated_odd_plus, (even_deletion m).1]
  have b : mirror (prune (aPlus (2 * m + 10)) (2 * m + 8)) = aMinus (2 * m + 9) := by
    rw [← hp, generated_even_plus, generated_odd_minus, (even_deletion m).2]
  exact ⟨hle, by simpa only [a, b] using mirror_steps (steps_reverse hpath)⟩

theorem odd_family_first_deletion (m : Nat) {k j : Nat}
    (h : LinkSteps (2 * m + 9) k j (aMinus (2 * m + 11)) (aPlus (2 * m + 11))) :
    j ≤ k ∧ RotSteps (k - j) (aMinus (2 * m + 10)) (aPlus (2 * m + 10)) := by
  have hm : (aMinus (2 * m + 11)).size = 2 * m + 9 := by rw [aMinus_size] <;> omega
  have hp : (aPlus (2 * m + 11)).size = 2 * m + 9 := by rw [aPlus_size] <;> omega
  have eq : 2 * m + 11 = 2 * (m + 1) + 9 := by omega
  obtain ⟨hle, hpath⟩ := prune_marked_steps h
  have a : mirror (prune (aMinus (2 * m + 11)) (2 * m + 9)) = aPlus (2 * m + 10) := by
    rw [← hm, eq, generated_odd_minus, generated_even_plus, (odd_deletion m).1]
  have b : mirror (prune (aPlus (2 * m + 11)) (2 * m + 9)) = aMinus (2 * m + 10) := by
    rw [← hp, eq, generated_odd_plus, generated_even_minus, (odd_deletion m).2]
  exact ⟨hle, by simpa only [a, b] using mirror_steps (steps_reverse hpath)⟩

/-- The first deletion in Pournin's recurrence, tracking the number of incident rotations. -/
theorem family_first_deletion (n : Nat) (hn : 10 ≤ n) {k j : Nat}
    (h : LinkSteps (n - 2) k j (aMinus n) (aPlus n)) :
    j ≤ k ∧ RotSteps (k - j) (aMinus (n - 1)) (aPlus (n - 1)) := by
  let p := (n - 10) / 2
  have alternatives : n = 2 * p + 10 ∨ n = 2 * p + 11 := by dsimp [p] <;> omega
  rcases alternatives with e | e
  · rw [e] at h ⊢
    have e2 : 2 * p + 10 - 2 = 2 * p + 8 := by omega
    have e1 : 2 * p + 10 - 1 = 2 * p + 9 := by omega
    rw [e2] at h
    rw [e1]
    exact even_family_first_deletion p h
  · rw [e] at h ⊢
    have e2 : 2 * p + 11 - 2 = 2 * p + 9 := by omega
    have e1 : 2 * p + 11 - 1 = 2 * p + 10 := by omega
    rw [e2] at h
    rw [e1]
    exact odd_family_first_deletion p h

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

def removeFirstRight : List Bool → List Bool
  | [] => []
  | true :: ds => ds
  | false :: ds => false :: removeFirstRight ds

theorem prune_spine_first (ds : List Bool) (hRight : true ∈ ds) :
    prune (spine ds) 0 = spine (removeFirstRight ds) := by
  induction ds with
  | nil => simp at hRight
  | cons b ds ih =>
    cases b with
    | false =>
      have hd : true ∈ ds := by simpa using hRight
      have hsize := spine_size ds
      simpa [spine, prune, removeFirstRight, hsize] using congrArg (fun q => BinTree.node q .leaf) (ih hd)
    | true => rfl

theorem link_spine_last (ds : List Bool) :
    link (spine ds) (spine ds).size = (ds.takeWhile id).length := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
    cases b with
    | false => simp [spine, BinTree.size, link] <;> omega
    | true =>
      have hsize := spine_size ds
      simpa [spine, BinTree.size, link, hsize] using congrArg (1 + ·) ih |>.trans
        (Nat.add_comm 1 _)

private theorem odd_minus_double_word (m : Nat) :
    removeFirstLeft (removeFirstRight (oddMinus (m + 1))) = oddMinus m := by
  simp [oddMinus, alternatingPair_succ, removeFirstLeft, removeFirstRight]

private theorem odd_plus_double_word (m : Nat) :
    removeFirstLeft (removeFirstRight (oddPlus (m + 1))) = oddPlus m := by
  simp [oddPlus, alternatingPair_succ, removeFirstLeft, removeFirstRight]

private theorem even_minus_double_word (m : Nat) :
    removeFirstLeft (removeFirstRight (evenMinus (m + 1))) = evenMinus m := by
  simp [evenMinus, alternatingPair_succ, removeFirstLeft, removeFirstRight]

private theorem even_plus_double_word (m : Nat) :
    removeFirstLeft (removeFirstRight (evenPlus (m + 1))) = evenPlus m := by
  simp [evenPlus, alternatingPair_succ, removeFirstLeft, removeFirstRight]

/-- Delete side 3 and then side 1 of the odd pair in Section 3.1. -/
theorem odd_double_prune (m : Nat) :
    let s := prune (spine (oddMinus (m + 1))) 0
    let t := prune (spine (oddPlus (m + 1))) 0
    prune s s.size = spine (oddMinus m) ∧ prune t t.size = spine (oddPlus m) := by
  dsimp only
  rw [prune_spine_first _ (by simp [oddMinus]), prune_spine_first _ (by simp [oddPlus])]
  rw [prune_spine_last _ (by simp [oddMinus, alternatingPair_succ, removeFirstRight]),
    prune_spine_last _ (by simp [oddPlus, alternatingPair_succ, removeFirstRight])]
  rw [odd_minus_double_word, odd_plus_double_word]
  exact ⟨rfl, rfl⟩

/-- Delete side 3 and then side 1 of the even pair in Section 3.1. -/
theorem even_double_prune (m : Nat) :
    let s := prune (spine (evenMinus (m + 1))) 0
    let t := prune (spine (evenPlus (m + 1))) 0
    prune s s.size = spine (evenMinus m) ∧ prune t t.size = spine (evenPlus m) := by
  dsimp only
  rw [prune_spine_first _ (by simp [evenMinus]), prune_spine_first _ (by simp [evenPlus])]
  rw [prune_spine_last _ (by simp [evenMinus, alternatingPair_succ, removeFirstRight]),
    prune_spine_last _ (by simp [evenPlus, alternatingPair_succ, removeFirstRight])]
  rw [even_minus_double_word, even_plus_double_word]
  exact ⟨rfl, rfl⟩

private theorem odd_last_links (m : Nat) :
    let s := prune (spine (oddMinus (m + 1))) 0
    let t := prune (spine (oddPlus (m + 1))) 0
    link s s.size = 2 ∧ link t t.size = 0 := by
  dsimp only
  rw [prune_spine_first _ (by simp [oddMinus]), prune_spine_first _ (by simp [oddPlus]),
    link_spine_last, link_spine_last]
  simp [oddMinus, oddPlus, alternatingPair_succ, removeFirstRight]

private theorem even_last_links (m : Nat) :
    let s := prune (spine (evenMinus (m + 1))) 0
    let t := prune (spine (evenPlus (m + 1))) 0
    link s s.size = 2 ∧ link t t.size = 0 := by
  dsimp only
  rw [prune_spine_first _ (by simp [evenMinus]), prune_spine_first _ (by simp [evenPlus]),
    link_spine_last, link_spine_last]
  simp [evenMinus, evenPlus, alternatingPair_succ, removeFirstRight]

private theorem prune_3_then_1 {s t : BinTree} {k j : Nat} (h : LinkSteps 0 k j s t)
    (hj : 3 ≤ j)
    (different : link (prune s 0) (prune s 0).size ≠ link (prune t 0) (prune t 0).size) :
    ∃ p, p + 4 ≤ k ∧ RotSteps p (prune (prune s 0) (prune s 0).size)
      (prune (prune t 0) (prune t 0).size) := by
  obtain ⟨hle, path⟩ := prune_marked_steps h
  have sizes := steps_size path
  have hlink : link (prune s 0) (prune s 0).size ≠ link (prune t 0) (prune s 0).size := by
    rwa [← sizes] at different
  obtain ⟨p, hp, short⟩ := prune_steps_of_link_ne path hlink
  refine ⟨p, by omega, ?_⟩
  simpa only [sizes] using short

/-- The three-incident-rotations branch of Pournin Theorem 7 for odd polygons. -/
theorem odd_prune_3_then_1 (m : Nat) {k j : Nat}
    (h : LinkSteps 0 k j (spine (oddMinus (m + 1))) (spine (oddPlus (m + 1))))
    (hj : 3 ≤ j) : ∃ p, p + 4 ≤ k ∧ RotSteps p (spine (oddMinus m)) (spine (oddPlus m)) := by
  obtain ⟨hA, hB⟩ := odd_last_links m
  obtain ⟨p, hp, path⟩ := prune_3_then_1 h hj (by rw [hA, hB]; decide)
  obtain ⟨hs, ht⟩ := odd_double_prune m
  exact ⟨p, hp, by simpa only [hs, ht] using path⟩

/-- The three-incident-rotations branch of Pournin Theorem 7 for even polygons. -/
theorem even_prune_3_then_1 (m : Nat) {k j : Nat}
    (h : LinkSteps 0 k j (spine (evenMinus (m + 1))) (spine (evenPlus (m + 1))))
    (hj : 3 ≤ j) : ∃ p, p + 4 ≤ k ∧ RotSteps p (spine (evenMinus m)) (spine (evenPlus m)) := by
  obtain ⟨hA, hB⟩ := even_last_links m
  obtain ⟨p, hp, path⟩ := prune_3_then_1 h hj (by rw [hA, hB]; decide)
  obtain ⟨hs, ht⟩ := even_double_prune m
  exact ⟨p, hp, by simpa only [hs, ht] using path⟩

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

theorem family_second_deletion (n : Nat) (hn : 13 ≤ n) {k j : Nat}
    (h : LinkSteps 0 k j (aMinus n) (aPlus n)) (hj : 3 ≤ j) :
    ∃ l, l + 4 ≤ k ∧ RotSteps l (aMinus (n - 2)) (aPlus (n - 2)) := by
  let p := (n - 11) / 2
  have cases : n = 2 * (p + 1) + 9 ∨ n = 2 * (p + 1) + 10 := by dsimp [p] <;> omega
  rcases cases with he | he
  · rw [he, generated_odd_minus, generated_odd_plus] at h
    obtain ⟨l, hl, path⟩ := odd_prune_3_then_1 p h hj
    rw [show n - 2 = 2 * p + 9 by omega, generated_odd_minus, generated_odd_plus]
    exact ⟨l, hl, path⟩
  · rw [he, generated_even_minus, generated_even_plus] at h
    obtain ⟨l, hl, path⟩ := even_prune_3_then_1 p h hj
    rw [show n - 2 = 2 * p + 10 by omega, generated_even_minus, generated_even_plus]
    exact ⟨l, hl, path⟩

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

/-- Erase the indicated occurrence of `true` from a spine word. -/
def eraseRight : List Bool → Nat → List Bool
  | [], _ => []
  | true :: ds, 0 => ds
  | true :: ds, i + 1 => true :: eraseRight ds i
  | false :: ds, i => false :: eraseRight ds i

theorem prune_low_spine (ds : List Bool) (i : Nat) (hi : i < ds.count true) :
    prune (spine ds) i = spine (eraseRight ds i) := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons b ds ih =>
    cases b with
    | false =>
      have hCount : ds.count true ≤ ds.length := List.count_le_length
      have hd : i < ds.count true := by simpa using hi
      rw [prune_spine_left_keep _ _ (by rw [spine_size] <;> omega), ih _ hd]
      rfl
    | true =>
      cases i with
      | zero => exact prune_spine_right_zero ds
      | succ i =>
        have hd : i + 1 < ds.count true + 1 := by simpa using hi
        rw [prune_spine_right_succ, ih _ (by omega)]
        rfl

/-- Locate the third vertex of the indexed early side from the remaining spine suffix. -/
def earlySpineLink : List Bool → Nat → Nat
  | [], _ => 0
  | true :: ds, 0 => ds.length + 3
  | true :: ds, i + 1 => 1 + earlySpineLink ds i
  | false :: ds, i => earlySpineLink ds i

theorem link_low_spine (ds : List Bool) (i : Nat) (hi : i < ds.count true) :
    link (spine ds) i = earlySpineLink ds i := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons b ds ih =>
    cases b with
    | false =>
      have hCount : ds.count true ≤ ds.length := List.count_le_length
      have hd : i < ds.count true := by simpa using hi
      change link (.node (spine ds) .leaf) i = earlySpineLink ds i
      rw [link_left_keep _ _ _ (by rw [spine_size] <;> omega) (by rw [spine_size] <;> omega), ih _ hd]
    | true =>
      cases i with
      | zero =>
        change link (.node .leaf (spine ds)) 0 = ds.length + 3
        rw [link_left_tip _ _ _ (by decide : 0 ≤ BinTree.leaf.size) (by decide)]
        simp only [BinTree.size, spine_size] <;> omega
      | succ i =>
        have hd : i + 1 < ds.count true + 1 := by simpa using hi
        change link (.node .leaf (spine ds)) (i + 1) = 1 + earlySpineLink ds i
        rw [link_right_keep _ _ _ (by change ¬ i + 1 ≤ 0 <;> omega) (by rw [spine_size] <;> omega)]
        change 1 + link (spine ds) (i + 1 - 0 - 1) = 1 + earlySpineLink ds i
        rw [show i + 1 - 0 - 1 = i by omega, ih _ (by omega)]

/-- Erase the indicated occurrence of `false` when indexing from the last leaf. -/
def eraseLeft : List Bool → Nat → List Bool
  | [], _ => []
  | false :: ds, 0 => ds
  | false :: ds, i + 1 => false :: eraseLeft ds i
  | true :: ds, i => true :: eraseLeft ds i

theorem prune_high_spine (ds : List Bool) (i : Nat) (hi : i < ds.count false) :
    prune (spine ds) ((spine ds).size - i) = spine (eraseLeft ds i) := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons b ds ih =>
    have hCount : ds.count false ≤ ds.length := List.count_le_length
    have hSize : (spine ds).size = ds.length + 1 := spine_size ds
    cases b with
    | false =>
      cases i with
      | zero =>
        apply prune_spine_left_drop
        simp [spine_size]
      | succ i =>
        have hd : i + 1 < ds.count false + 1 := by simpa using hi
        have h : (spine (false :: ds)).size - (i + 1) = (spine ds).size - i := by
          simp only [spine_size, List.length_cons] <;> omega
        rw [h, prune_spine_left_keep _ _ (by omega), ih _ (by omega)]
        rfl
    | true =>
      have hd : i < ds.count false := by simpa using hi
      have h : (spine (true :: ds)).size - i = ((spine ds).size - i) + 1 := by
        simp only [spine_size, List.length_cons] <;> omega
      rw [h, prune_spine_right_succ, ih _ hd]
      rfl

/-- The number of earlier right branches gives the third vertex of a late side. -/
def lateSpineLink : List Bool → Nat → Nat
  | [], _ => 0
  | false :: _, 0 => 0
  | false :: ds, i + 1 => lateSpineLink ds i
  | true :: ds, i => 1 + lateSpineLink ds i

theorem link_high_spine (ds : List Bool) (i : Nat) (hi : i < ds.count false) :
    link (spine ds) ((spine ds).size - i) = lateSpineLink ds i := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons b ds ih =>
    have hCount : ds.count false ≤ ds.length := List.count_le_length
    have hSize : (spine ds).size = ds.length + 1 := spine_size ds
    cases b with
    | false =>
      cases i with
      | zero =>
        change link (.node (spine ds) .leaf) ((BinTree.node (spine ds) .leaf).size - 0) = 0
        rw [link_right_tip _ _ _ (by simp only [BinTree.size] <;> omega) (by decide)]
      | succ i =>
        have hd : i + 1 < ds.count false + 1 := by simpa using hi
        have h : (spine (false :: ds)).size - (i + 1) = (spine ds).size - i := by
          simp only [spine_size, List.length_cons] <;> omega
        rw [h]
        change link (.node (spine ds) .leaf) ((spine ds).size - i) = lateSpineLink ds i
        rw [link_left_keep _ _ _ (by omega) (by omega), ih _ (by omega)]
    | true =>
      have hd : i < ds.count false := by simpa using hi
      have h : (spine (true :: ds)).size - i = ((spine ds).size - i) + 1 := by
        simp only [spine_size, List.length_cons] <;> omega
      rw [h]
      change link (.node .leaf (spine ds)) ((spine ds).size - i + 1) = 1 + lateSpineLink ds i
      rw [link_right_keep _ _ _ (by change ¬ (spine ds).size - i + 1 ≤ 0 <;> omega) (by omega)]
      change 1 + link (spine ds) ((spine ds).size - i + 1 - 0 - 1) = 1 + lateSpineLink ds i
      rw [show (spine ds).size - i + 1 - 0 - 1 = (spine ds).size - i by omega, ih _ hd]

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

def bMinus (d : BinTree) : BinTree := .node (.node .leaf (.node .leaf .leaf)) d

def cMinus (d : BinTree) : BinTree := .node (.node (.node .leaf .leaf) .leaf) d

def bPlus (w : List Bool) : BinTree :=
  spine ([false, false, false, true, false, true, false, true] ++ w)

private theorem bPlus_prune1 (w : List Bool) :
    prune (bPlus w) 1 = spine ([false, false, false, true, false, false, true] ++ w) := by
  rw [bPlus, prune_low_spine _ _ (by simp <;> omega)]
  rfl

private theorem bPlus_prune2 (w : List Bool) :
    prune (bPlus w) 2 = spine ([false, false, false, true, false, true, false] ++ w) := by
  rw [bPlus, prune_low_spine _ _ (by simp <;> omega)]
  rfl

private theorem bPlus_prune11 (w : List Bool) :
    prune (prune (bPlus w) 1) 1 = spine ([false, false, false, true, false, false] ++ w) := by
  rw [bPlus_prune1, prune_low_spine _ _ (by simp <;> omega)]
  rfl

private theorem bPlus_link0 (w : List Bool) : link (bPlus w) 0 = w.length + 7 := by
  rw [bPlus, link_low_spine _ _ (by simp <;> omega)]
  simp [earlySpineLink] <;> omega

private theorem bPlus_link1 (w : List Bool) : link (bPlus w) 1 = w.length + 6 := by
  rw [bPlus, link_low_spine _ _ (by simp <;> omega)]
  simp [earlySpineLink] <;> omega

private theorem bPlus_link2 (w : List Bool) : link (bPlus w) 2 = w.length + 5 := by
  rw [bPlus, link_low_spine _ _ (by simp <;> omega)]
  simp [earlySpineLink] <;> omega

private theorem bPlus_prune1_link1 (w : List Bool) : link (prune (bPlus w) 1) 1 = w.length + 4 := by
  rw [bPlus_prune1, link_low_spine _ _ (by simp <;> omega)]
  simp [earlySpineLink] <;> omega

private theorem bPlus_prune2_link1 (w : List Bool) : link (prune (bPlus w) 2) 1 = w.length + 5 := by
  rw [bPlus_prune2, link_low_spine _ _ (by simp <;> omega)]
  simp [earlySpineLink] <;> omega

private theorem bPlus_size (w : List Bool) : (bPlus w).size = w.length + 9 := by
  simp [bPlus, spine_size] <;> omega

private theorem bMinus_link0 (d : BinTree) : link (bMinus d) 0 = 3 := by
  rw [bMinus, link_left_keep _ _ _ (Nat.zero_le _) (by decide),
    link_left_tip _ _ _ (Nat.zero_le _) (by decide)]
  rfl

private theorem cMinus_link0 (d : BinTree) : link (cMinus d) 0 = 2 := by
  rw [cMinus, link_left_keep _ _ _ (Nat.zero_le _) (by decide),
    link_left_keep _ _ _ (Nat.zero_le _) (by decide),
    link_left_tip _ _ _ (Nat.zero_le _) (by decide)]
  rfl

private theorem bMinus_prune1 (d : BinTree) : prune (bMinus d) 1 = .node (.node .leaf .leaf) d := by
  rw [bMinus, prune_left_keep _ _ _ (by decide : 1 ≤ (BinTree.node .leaf (.node .leaf .leaf)).size)
    (by decide)]
  rfl

private theorem bMinus_prune11 (d : BinTree) : prune (prune (bMinus d) 1) 1 = .node .leaf d := by
  rw [bMinus_prune1, prune_left_keep _ _ _ (by decide : 1 ≤ (BinTree.node .leaf .leaf).size)
    (by decide)]
  rfl

private theorem cMinus_prune1 (d : BinTree) : prune (cMinus d) 1 = .node (.node .leaf .leaf) d := by
  rw [cMinus, prune_left_keep _ _ _ (by decide : 1 ≤ (BinTree.node (.node .leaf .leaf) .leaf).size)
    (by decide)]
  rfl

/-- The first two deletions of the concrete B pair, followed by moving the root past side 3. -/
theorem b_first_reduction (d : BinTree) (w : List Bool) {k : Nat}
    (p : RotSteps k (bMinus d) (bPlus w))
    (limit : ∀ j, LinkSteps 0 k j (bMinus d) (bPlus w) → j ≤ 1) :
    ∃ r, r + 4 ≤ k ∧ RotSteps r (.node d .leaf)
      (.node (spine ([false,false] ++ w)) (spine [true,true])) := by
  obtain ⟨j, marks⟩ := mark_steps p 0
  have hBound := limit j marks
  have hNe : link (bMinus d) 0 ≠ link (bPlus w) 0 := by rw [bMinus_link0, bPlus_link0] <;> omega
  have hOne : j = 1 := by
    cases j with
    | zero => exact False.elim (hNe (link_eq_of_no_changes marks))
    | succ j => omega
  subst j
  have base : link (prune (bMinus d) 1) 1 = 0 := by
    rw [bMinus_prune1, link_left_keep _ _ _ (by decide : 1 ≤ (BinTree.node .leaf .leaf).size)
      (by decide), link_right_tip _ _ _ (by decide : ¬ 1 ≤ BinTree.leaf.size) (by decide)]
  obtain ⟨r, hr, short⟩ := prune_second_twice_of_first_one marks (by rw [bPlus_size] <;> omega)
    (bMinus_link0 d) (by rw [bPlus_link0] <;> omega) (by rw [bPlus_link1] <;> omega)
    (by rw [bPlus_link1, bPlus_link2] <;> omega) (by rw [base, bPlus_link0] <;> omega)
    (fun i hi => by
      rcases hi with rfl | rfl
      · rw [bPlus_prune1_link1, bPlus_link0] <;> omega
      · rw [bPlus_prune2_link1, bPlus_link0] <;> omega)
  rw [bMinus_prune11, bPlus_prune11] at short
  have shifted := (reroot_preserves_path_length _ _ _).mpr short
  exact ⟨r, hr, shifted⟩

/-- The first deletion of the concrete C pair, followed by moving the root past side 3. -/
theorem c_first_reduction (d : BinTree) (w : List Bool) {k : Nat}
    (p : RotSteps k (cMinus d) (bPlus w))
    (limit : ∀ j, LinkSteps 0 k j (cMinus d) (bPlus w) → j ≤ 1) :
    ∃ r, r + 2 ≤ k ∧ RotSteps r (.node .leaf (.node d .leaf))
      (.node (spine ([false,false,true] ++ w)) (spine [true,true])) := by
  obtain ⟨r, hr, short⟩ := prune_second_of_first_sparse p limit
    (by simp [cMinus, BinTree.size] <;> omega) (cMinus_link0 d) (by rw [bPlus_link0] <;> omega)
    (by rw [bPlus_link0, bPlus_link1] <;> omega)
  rw [cMinus_prune1, bPlus_prune1] at short
  have shifted := (reroot_preserves_path_length _ _ _).mpr short
  exact ⟨r, hr, shifted⟩

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

private theorem link_at_right (l r : BinTree) (i : Nat) (hr : r.size ≠ 0) :
    link (.node l r) (l.size + 1 + i) = l.size + 1 + link r i := by
  rw [link_right_keep _ _ _ (by omega) hr, show l.size + 1 + i - l.size - 1 = i by omega]

private theorem prune_at_right (l r : BinTree) (i : Nat) (hr : r.size ≠ 0) :
    prune (.node l r) (l.size + 1 + i) = .node l (prune r i) := by
  rw [prune_right_keep _ _ _ (by omega) hr, show l.size + 1 + i - l.size - 1 = i by omega]

private theorem right_comb_ear (l : BinTree) :
    link (.node l (spine [true,true])) (l.size + 2 + 1) = (l.size + 2 + 1) + 2 := by
  rw [show l.size + 2 + 1 = l.size + 1 + 2 by omega, link_at_right _ _ _ (by decide)]
  have h : link (spine [true,true]) 2 = 4 := rfl
  rw [h]

private theorem right_comb_prune (l : BinTree) (d : Nat)
    (hd : d = l.size + 2 + 1 ∨ d = l.size + 2 + 2) :
    prune (.node l (spine [true,true])) d = .node l (spine [true]) := by
  rcases hd with rfl | rfl
  · rw [show l.size + 2 + 1 = l.size + 1 + 2 by omega, prune_at_right _ _ _ (by decide)]
    rfl
  · rw [show l.size + 2 + 2 = l.size + 1 + 3 by omega, prune_at_right _ _ _ (by decide)]
    rfl

private theorem right_comb_ear2 (l : BinTree) :
    link (.node l (spine [true])) (l.size + 2) = l.size + 2 + 2 := by
  rw [show l.size + 2 = l.size + 1 + 1 by omega, link_at_right _ _ _ (by decide)]
  have h : link (spine [true]) 1 = 3 := rfl
  rw [h]

private theorem right_comb_prune2 (l : BinTree) (e : Nat)
    (he : e = l.size + 2 ∨ e = l.size + 2 + 1) :
    prune (.node l (spine [true])) e = .node l (spine []) := by
  rcases he with rfl | rfl
  · rw [show l.size + 2 = l.size + 1 + 1 by omega, prune_at_right _ _ _ (by decide)]
    rfl
  · rw [show l.size + 2 + 1 = l.size + 1 + 2 by omega, prune_at_right _ _ _ (by decide)]
    rfl

private theorem right_comb_final_link (l : BinTree) :
    link (.node l (spine [])) (l.size + 2) = l.size + 1 := by
  rw [show l.size + 2 = l.size + 1 + 1 by omega, link_at_right _ _ _ (by decide)]
  rfl

private theorem right_comb_triple (l : BinTree) :
    let t := BinTree.node l (spine [true,true])
    let i := l.size + 2
    prune (prune (prune t i) i) i = .node l .leaf := by
  dsimp only
  rw [show l.size + 2 = l.size + 1 + 1 by omega, prune_at_right _ _ _ (by decide)]
  change prune (prune (.node l (spine [true])) (l.size + 1 + 1)) (l.size + 1 + 1) = _
  rw [prune_at_right _ _ _ (by decide)]
  change prune (.node l (spine [])) (l.size + 1 + 1) = _
  rw [prune_at_right _ _ _ (by decide)]
  rfl

private def bTail (extra : Bool) (w : List Bool) : List Bool :=
  (if extra then [true] else []) ++ [false,true,false,true,false] ++ w

private def bTailResult (extra : Bool) (w : List Bool) : List Bool :=
  (if extra then [true] else []) ++ [true,true] ++ w

private theorem bTail_count (extra : Bool) (w : List Bool) : 3 ≤ (bTail extra w).count false := by
  cases extra <;> simp [bTail] <;> omega

private theorem bTail_link_first (extra : Bool) (w : List Bool) :
    let s := spine (bTail extra w)
    link s (s.size - 1) ≤ 2 ∧ link s (s.size - 1) ≠ link s (s.size - 0) := by
  dsimp only
  rw [link_high_spine _ _ (by have := bTail_count extra w <;> omega),
    link_high_spine _ _ (by have := bTail_count extra w <;> omega)]
  cases extra <;> simp [bTail, lateSpineLink]

private theorem bTail_pruned_count (extra : Bool) (w : List Bool) (j : Nat) (hj : j = 0 ∨ j = 1) :
    2 ≤ (eraseLeft (bTail extra w) j).count false := by
  cases extra <;> rcases hj with rfl | rfl <;> simp [bTail, eraseLeft] <;> omega

private theorem bTail_pruned_link (extra : Bool) (w : List Bool) (j : Nat) (hj : j = 0 ∨ j = 1) :
    let s := spine (eraseLeft (bTail extra w) j)
    link s (s.size - 1) ≤ 3 ∧ link s (s.size - 1) ≠ link s (s.size - 0) := by
  dsimp only
  have hc := bTail_pruned_count extra w j hj
  rw [link_high_spine _ _ (by omega), link_high_spine _ _ (by omega)]
  cases extra <;> rcases hj with rfl | rfl <;> simp [bTail, eraseLeft, lateSpineLink]

private theorem bTail_pruned2_count (extra : Bool) (w : List Bool) (j e : Nat)
    (hj : j = 0 ∨ j = 1) (he : e = 0 ∨ e = 1) :
    1 ≤ (eraseLeft (eraseLeft (bTail extra w) j) e).count false := by
  cases extra <;> rcases hj with rfl | rfl <;> rcases he with rfl | rfl <;>
    simp [bTail, eraseLeft]

private theorem bTail_pruned2_link (extra : Bool) (w : List Bool) (j e : Nat)
    (hj : j = 0 ∨ j = 1) (he : e = 0 ∨ e = 1) :
    let s := spine (eraseLeft (eraseLeft (bTail extra w) j) e)
    link s (s.size - 0) ≤ 3 := by
  dsimp only
  rw [link_high_spine _ _ (bTail_pruned2_count extra w j e hj he)]
  cases extra <;> rcases hj with rfl | rfl <;> rcases he with rfl | rfl <;> simp [bTail, eraseLeft, lateSpineLink]

private theorem bTail_final (extra : Bool) (w : List Bool) :
    let s := spine (bTail extra w)
    let i := s.size - 2
    prune (prune (prune s i) i) i = spine (bTailResult extra w) := by
  dsimp only
  have hc := bTail_count extra w
  have hc' := List.count_le_length (l := bTail extra w) (a := false)
  have hs : 3 ≤ (spine (bTail extra w)).size := by rw [spine_size] <;> omega
  let a := bTail extra w
  let b := eraseLeft a 2
  let c := eraseLeft b 1
  have hca : 3 ≤ a.count false := hc
  have p1 : prune (spine a) ((spine a).size - 2) = spine b := prune_high_spine _ _ (by omega)
  have hb : 2 ≤ b.count false := by
    cases extra <;> simp [b, a, bTail, eraseLeft] <;> omega
  have hc : 1 ≤ c.count false := by
    cases extra <;> simp [c, b, a, bTail, eraseLeft]
  have s1 := congrArg BinTree.size p1
  change (prune (spine a) ((spine a).size - 2)).size = (spine b).size at s1
  rw [prune_size] at s1
  have p2 : prune (spine b) ((spine a).size - 2) = spine c := by
    rw [show (spine a).size - 2 = (spine b).size - 1 by omega]
    exact prune_high_spine _ _ (by omega)
  have s2 := congrArg BinTree.size p2
  change (prune (spine b) ((spine a).size - 2)).size = (spine c).size at s2
  rw [prune_size] at s2
  have p3 : prune (spine c) ((spine a).size - 2) = spine (bTailResult extra w) := by
    have he : eraseLeft c 0 = bTailResult extra w := by cases extra <;> rfl
    rw [show (spine a).size - 2 = (spine c).size - 0 by omega, prune_high_spine _ _ hc, he]
  rw [p1, p2, p3]

/-- The last three deletions of the B and C pairs, with their full five-rotation saving. -/
theorem finish_bc_reduction (extra : Bool) (w : List Bool) (l : BinTree) (large : 3 ≤ l.size)
    {k : Nat} (path : RotSteps k (spine (bTail extra w)) (.node l (spine [true,true]))) :
    ∃ p, p + 5 ≤ k ∧ RotSteps p (spine (bTailResult extra w)) (.node l .leaf) := by
  let s := spine (bTail extra w)
  let t := BinTree.node l (spine [true,true])
  let i := l.size + 2
  have ht : t.size = i + 2 := by
    change 1 + l.size + 3 = (l.size + 2) + 2
    omega
  have hs : s.size = i + 2 := (steps_size path).trans ht
  have hi : 5 ≤ i := by dsimp [i] <;> omega
  have first : link s (i + 1) ≤ 2 ∧ link s (i + 1) ≠ link s (i + 1 + 1) := by
    have h := bTail_link_first extra w
    change link s (s.size - 1) ≤ 2 ∧ link s (s.size - 1) ≠ link s (s.size - 0) at h
    rwa [show s.size - 1 = i + 1 by omega, show s.size - 0 = i + 1 + 1 by omega] at h
  have prunedS (d : Nat) (hd : d = i + 1 ∨ d = i + 2) :
      ∃ x, (x = 0 ∨ x = 1) ∧ prune s d = spine (eraseLeft (bTail extra w) x) := by
    have hc := bTail_count extra w
    rcases hd with rfl | rfl
    · refine ⟨1, Or.inr rfl, ?_⟩
      rw [show i + 1 = s.size - 1 by omega]
      exact prune_high_spine _ _ (by omega)
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [show i + 2 = s.size - 0 by omega]
      exact prune_high_spine _ _ (by omega)
  have second (d : Nat) (hd : d = i + 1 ∨ d = i + 2) :
      link (prune t d) i = i + 2 ∧ link (prune s d) i ≠ i + 2 ∧
        link (prune s d) i ≠ link (prune s d) (i + 1) := by
    have g : link (prune t d) i = i + 2 := by
      rw [right_comb_prune l d hd]
      exact right_comb_ear2 l
    obtain ⟨x,hx, eq⟩ := prunedS d hd
    have hp : (prune s d).size = i + 1 := by rw [prune_size, hs] <;> omega
    have hlink := bTail_pruned_link extra w x hx
    change link (spine (eraseLeft (bTail extra w) x)) _ ≤ _ ∧
      link (spine (eraseLeft (bTail extra w) x)) _ ≠ link (spine (eraseLeft (bTail extra w) x)) _ at hlink
    rw [← eq, hp, show i + 1 - 1 = i by omega, Nat.sub_zero] at hlink
    exact ⟨g, by omega, hlink.2⟩
  have third (d e : Nat) (hd : d = i + 1 ∨ d = i + 2) (he : e = i ∨ e = i + 1) :
      link (prune (prune s d) e) i ≠ link (prune (prune t d) e) i := by
    have right : link (prune (prune t d) e) i = l.size + 1 := by
      rw [right_comb_prune l d hd, right_comb_prune2 l e he]
      exact right_comb_final_link l
    obtain ⟨x,hx,eq⟩ := prunedS d hd
    have hc := bTail_pruned_count extra w x hx
    have hp : (prune s d).size = i + 1 := by rw [prune_size, hs] <;> omega
    have hp2 : (prune (prune s d) e).size = i := by rw [prune_size, hp] <;> omega
    have proj : ∃ y, (y=0 ∨ y=1) ∧ prune (prune s d) e = spine (eraseLeft (eraseLeft (bTail extra w) x) y) := by
      rcases he with rfl | rfl
      · refine ⟨1, Or.inr rfl, ?_⟩
        rw [show i = (prune s d).size - 1 by omega, eq]
        exact prune_high_spine _ _ (by omega)
      · refine ⟨0, Or.inl rfl, ?_⟩
        rw [show i + 1 = (prune s d).size - 0 by omega, eq]
        exact prune_high_spine _ _ (by omega)
    obtain ⟨y,hy,proj⟩ := proj
    have hlink := bTail_pruned2_link extra w x y hx hy
    change link (spine (eraseLeft (eraseLeft (bTail extra w) x) y)) _ ≤ _ at hlink
    rw [← proj, hp2, Nat.sub_zero] at hlink
    rw [right]
    dsimp [i] at hi
    omega
  obtain ⟨p,hp,short⟩ := prune_three_saves_five (show RotSteps k s t from path) i (Nat.le_of_eq ht.symm)
    (right_comb_ear l) (by have := first.1 <;> omega) first.2 second third
  have eq : prune (prune (prune s i) i) i = spine (bTailResult extra w) := by
    rw [show i = s.size - 2 by omega]
    exact bTail_final extra w
  rw [eq, right_comb_triple] at short
  exact ⟨p,hp,short⟩

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

private theorem b_short_words (w v : List Bool) {k : Nat}
    (path : RotSteps k (bMinus (spine ([true,false,true,false] ++ w))) (bPlus v))
    (limit : ∀ j, LinkSteps 0 k j (bMinus (spine ([true,false,true,false] ++ w))) (bPlus v) → j ≤ 1) :
    ∃ q, q + 9 ≤ k ∧ RotSteps q (spine ([true,true] ++ w)) (spine ([false,false,false] ++ v)) := by
  obtain ⟨r,hr,next⟩ := b_first_reduction _ _ path limit
  let l := spine ([false,false] ++ v)
  have shape : RotSteps r (spine (bTail false w)) (.node l (spine [true,true])) := next
  obtain ⟨q,hq,last⟩ := finish_bc_reduction false w l (by simp [l, spine_size] <;> omega) shape
  exact ⟨q, by omega, last⟩

private theorem c_short_words (w v : List Bool) {k : Nat}
    (path : RotSteps k (cMinus (spine ([true,false,true,false] ++ w))) (bPlus v))
    (limit : ∀ j, LinkSteps 0 k j (cMinus (spine ([true,false,true,false] ++ w))) (bPlus v) → j ≤ 1) :
    ∃ q, q + 7 ≤ k ∧ RotSteps q (spine ([true,true,true] ++ w)) (spine ([false,false,false,true] ++ v)) := by
  obtain ⟨r,hr,next⟩ := c_first_reduction _ _ path limit
  let l := spine ([false,false,true] ++ v)
  have shape : RotSteps r (spine (bTail true w)) (.node l (spine [true,true])) := next
  obtain ⟨q,hq,last⟩ := finish_bc_reduction true w l (by simp [l, spine_size] <;> omega) shape
  exact ⟨q, by omega, last⟩

private def oddTail : Nat → List Bool
  | 0 => [false,false]
  | p + 1 => true :: alternatingPair false p ++ [false,false,false]

private def evenTail (p : Nat) : List Bool := true :: alternatingPair false p ++ [false,false]

def oddD (p : Nat) : BinTree := spine ([true,false,true,false] ++ oddTail p)

def evenD (p : Nat) : BinTree := spine ([true,false,true,false] ++ evenTail p)

def oddW : Nat → List Bool
  | 0 => [true]
  | p + 1 => false :: alternatingPair true p ++ [true,true]

def evenW : Nat → List Bool
  | 0 => [true,true]
  | p + 1 => false :: alternatingPair true p ++ [true,true,true]

/-- The odd A family has a three-flip prefix into the displayed B/C source and target shapes. -/
theorem odd_root_bc (p : Nat) :
    aMinus (2*p+13) = .node .leaf (.node .leaf (.node .leaf (.node (oddD p) .leaf))) ∧
    aPlus (2*p+13) = .node (bPlus (oddW p)) .leaf := by
  rw [show 2*p+13 = 2*(p+2)+9 by omega, generated_odd_minus, generated_odd_plus]
  cases p with
  | zero => exact ⟨rfl,rfl⟩
  | succ p =>
    constructor <;> simp [oddMinus, oddPlus, oddD, oddTail, bPlus, oddW, alternatingPair_succ, spine]

/-- The even A family has a three-flip prefix into the displayed B/C source and target shapes. -/
theorem even_root_bc (p : Nat) :
    aMinus (2*p+14) = .node .leaf (.node .leaf (.node .leaf (.node (evenD p) .leaf))) ∧
    aPlus (2*p+14) = .node (bPlus (evenW p)) .leaf := by
  rw [show 2*p+14 = 2*(p+2)+10 by omega, generated_even_minus, generated_even_plus]
  cases p with
  | zero => exact ⟨rfl,rfl⟩
  | succ p =>
    constructor <;> simp [evenMinus, evenPlus, evenD, evenTail, bPlus, evenW, alternatingPair_succ, spine]

theorem odd_b_short (p : Nat) {k : Nat}
    (path : RotSteps k (bMinus (oddD p)) (bPlus (oddW p)))
    (limit : ∀ j, LinkSteps 0 k j (bMinus (oddD p)) (bPlus (oddW p)) → j ≤ 1) :
    ∃ q, q + 9 ≤ k ∧ RotSteps q (aMinus (2*p+7)) (aPlus (2*p+7)) := by
  obtain ⟨q,hq,next⟩ := b_short_words (oddTail p) (oddW p) path limit
  refine ⟨q,hq,?_⟩
  cases p with
  | zero => exact next
  | succ p =>
    rw [show 2*(p+1)+7 = 2*p+9 by omega, generated_odd_minus, generated_odd_plus]
    exact next

theorem even_b_short (p : Nat) {k : Nat}
    (path : RotSteps k (bMinus (evenD p)) (bPlus (evenW p)))
    (limit : ∀ j, LinkSteps 0 k j (bMinus (evenD p)) (bPlus (evenW p)) → j ≤ 1) :
    ∃ q, q + 9 ≤ k ∧ RotSteps q (aMinus (2*p+8)) (aPlus (2*p+8)) := by
  obtain ⟨q,hq,next⟩ := b_short_words (evenTail p) (evenW p) path limit
  refine ⟨q,hq,?_⟩
  cases p with
  | zero => exact next
  | succ p =>
    rw [show 2*(p+1)+8 = 2*p+10 by omega, generated_even_minus, generated_even_plus]
    exact next

theorem odd_c_short (p : Nat) {k : Nat}
    (path : RotSteps k (cMinus (oddD p)) (bPlus (oddW p)))
    (limit : ∀ j, LinkSteps 0 k j (cMinus (oddD p)) (bPlus (oddW p)) → j ≤ 1) :
    ∃ q, q + 7 ≤ k ∧ RotSteps q (aMinus (2*p+8)) (aPlus (2*p+8)) := by
  obtain ⟨q,hq,next⟩ := c_short_words (oddTail p) (oddW p) path limit
  refine ⟨q,hq,?_⟩
  cases p with
  | zero => exact next
  | succ p =>
    rw [show 2*(p+1)+8 = 2*p+10 by omega, generated_even_minus, generated_even_plus]
    have h := steps_reverse (mirror_steps next)
    simpa [mirror_spine, oddTail, oddW, mirror_alternating, evenMinus, evenPlus, alternatingPair_succ] using h

theorem even_c_short (p : Nat) {k : Nat}
    (path : RotSteps k (cMinus (evenD p)) (bPlus (evenW p)))
    (limit : ∀ j, LinkSteps 0 k j (cMinus (evenD p)) (bPlus (evenW p)) → j ≤ 1) :
    ∃ q, q + 7 ≤ k ∧ RotSteps q (aMinus (2*p+9)) (aPlus (2*p+9)) := by
  obtain ⟨q,hq,next⟩ := c_short_words (evenTail p) (evenW p) path limit
  refine ⟨q,hq,?_⟩
  rw [generated_odd_minus, generated_odd_plus]
  have h := steps_reverse (mirror_steps next)
  cases p with
  | zero => exact h
  | succ p =>
    simpa [mirror_spine, evenTail, evenW, mirror_alternating, oddMinus, oddPlus, alternatingPair_succ] using h

end OMA.A005152Rotation

namespace OMA.RotationProjection

open OMA.S_oeis_a005152
open OMA.A005152Rotation (link prune LinkSteps mark_steps link_eq_of_no_changes prune_marked_steps)

/-- Crossing of ordered interval edges. -/
def CrossOrder (p q r s : Nat) : Prop :=
  (p < r ∧ r < q ∧ q < s) ∨ (r < p ∧ p < s ∧ s < q)

/-- Laminarity of leaf intervals means that two present edges cannot cross. -/
theorem intervals_noncross (t : BinTree) (lo p q r s : Nat)
    (hp : hasInterval p q t lo) (hr : hasInterval r s t lo) : ¬ CrossOrder p q r s := by
  induction t generalizing lo with
  | leaf => exact False.elim hp
  | node l u il iu =>
    have hb := hasInterval_bounds (.node l u) lo p q hp
    have hc := hasInterval_bounds (.node l u) lo r s hr
    rcases hp with hp | hp | hp
    · rcases hp with ⟨hp,hq⟩
      intro h
      rcases h with h | h <;> omega
    · rcases hr with hr | hr | hr
      · rcases hr with ⟨hr,hs⟩
        intro h
        rcases h with h | h <;> omega
      · exact il lo hp hr
      · have h₁ := hasInterval_bounds l lo p q hp
        have h₂ := hasInterval_bounds u (finish lo l) r s hr
        intro h
        rcases h with h | h <;> omega
    · rcases hr with hr | hr | hr
      · rcases hr with ⟨hr,hs⟩
        intro h
        rcases h with h | h <;> omega
      · have h₁ := hasInterval_bounds u (finish lo l) p q hp
        have h₂ := hasInterval_bounds l lo r s hr
        intro h
        rcases h with h | h <;> omega
      · exact iu (finish lo l) hp hr

theorem has_root_interval (t : BinTree) (lo : Nat) (h : 0 < t.size) :
    hasInterval lo (finish lo t) t lo := by
  cases t with
  | leaf => exact False.elim (Nat.lt_irrefl 0 h)
  | node l r => exact Or.inl ⟨rfl,rfl⟩

theorem path_preserves_size {s t : BinTree} {k : Nat} (h : RotSteps k s t) : s.size = t.size := by
  induction h with
  | refl => rfl
  | step h _ ih => exact (OMA.RotationUpper.step_size h).trans ih

theorem at_least_one_change {s t : BinTree} {k : Nat} (h : RotSteps k s t)
    (i : Nat) (hne : link s i ≠ link t i) : ∃ j, 0 < j ∧ LinkSteps i k j s t := by
  obtain ⟨j, marked⟩ := mark_steps h i
  cases j with
  | zero => exact False.elim (hne (link_eq_of_no_changes marked))
  | succ j => exact ⟨j + 1, Nat.succ_pos _, marked⟩


end OMA.RotationProjection

namespace OMA.RotationProjection

open OMA.S_oeis_a005152
open OMA.A005152Rotation (link prune LinkSteps link_eq_of_no_changes)

/-- A prescribed prefix introduces only edges that already appear in a checkpoint tree. -/
inductive ChosenSteps (goal : BinTree) : Nat → BinTree → BinTree → Prop
  | refl (t : BinTree) : ChosenSteps goal 0 t t
  | step {s u v : BinTree} {k a b : Nat} : RotStep s u →
      ¬ hasInterval a b s 0 → hasInterval a b u 0 → hasInterval a b goal 0 →
      ChosenSteps goal k u v → ChosenSteps goal (k + 1) s v

/-- Pournin, Theorem 2. The prescribed prefix may be used without increasing the total length. -/
theorem prefer_prefix {checkpoint s u t : BinTree} {p q r : Nat}
    (prior : RotSteps p s checkpoint) (after : RotSteps q checkpoint t)
    (guided : ChosenSteps checkpoint r s u) :
    ∃ j, j + r ≤ p + q ∧ RotSteps j u t := by
  have reorder : ∃ j, j + r ≤ p ∧ RotSteps j u checkpoint := by
    induction guided generalizing p with
    | refl _ => exact ⟨p, by omega, prior⟩
    | step first hs hu hg _ ih =>
      obtain ⟨j, hj, path⟩ := prefer_insertion prior first 0 _ _ hs hu hg
      obtain ⟨m, hm, path'⟩ := ih path
      exact ⟨m, by omega, path'⟩
  obtain ⟨j, hj, path⟩ := reorder
  exact ⟨j + q, by omega, OMA.RotationUpper.steps_trans path after⟩

/-- An annotated path with a single change splits at that rotation. -/
theorem split_at_single_change {i k : Nat} {s t : BinTree} (h : LinkSteps i k 1 s t) :
    ∃ (p q : Nat) (u v : BinTree), k = p + q + 1 ∧ RotSteps p s u ∧
      RotStep u v ∧ RotSteps q v t ∧ link s i = link u i ∧ link v i = link t i := by
  have straight {m j : Nat} {a b : BinTree} (h : LinkSteps i m j a b) : RotSteps m a b := by
    induction h with
    | refl => exact .refl _
    | stay first _ _ ih => exact .step first ih
    | change first _ _ ih => exact .step first ih
  generalize hz : (1 : Nat) = w at h
  induction h with
  | refl => omega
  | @stay k w s u t first unchanged rest ih =>
    obtain ⟨p,q,a,b,hk,prior,f,after,hs,ht⟩ := ih hz
    exact ⟨p+1,q,a,b,by omega,.step first prior,f,after,unchanged.trans hs,ht⟩
  | @change k w s u t first changed rest ih =>
    have eq : w = 0 := by omega
    subst w
    exact ⟨0,k,s,u,by omega,.refl _,first,straight rest,rfl,link_eq_of_no_changes rest⟩

/-- A subtree on three leaves consists of its root and exactly one of its two possible diagonals. -/
theorem triangle_span_has_diagonal (t : BinTree) (lo i : Nat)
    (h : hasInterval i (i + 3) t lo) :
    hasInterval i (i + 2) t lo ∨ hasInterval (i + 1) (i + 3) t lo := by
  induction t generalizing lo with
  | leaf => exact False.elim h
  | node l r il ir =>
    rcases h with ⟨hl,hr⟩ | h | h
    · have hsz : (.node l r : BinTree).size = 1 + l.size + r.size := rfl
      have hab : l.size + r.size = 1 := by dsimp only [finish] at hr <;> omega
      by_cases hl' : l.size = 0
      · right
        have hm : i + 1 = finish lo l := by dsimp only [finish] <;> omega
        have hf : i + 3 = finish (finish lo l) r := by rw [← finish_node]; exact hr
        rw [hm, hf]
        exact Or.inr (Or.inr (has_root_interval r _ (by omega)))
      · left
        have hm : i + 2 = finish lo l := by dsimp only [finish] <;> omega
        rw [hm, hl]
        exact Or.inr (Or.inl (has_root_interval l _ (by omega)))
    · exact (il lo h).elim (fun a => Or.inl (Or.inr (Or.inl a))) (fun b => Or.inr (Or.inr (Or.inl b)))
    · exact (ir (finish lo l) h).elim (fun a => Or.inl (Or.inr (Or.inr a))) (fun b => Or.inr (Or.inr (Or.inr b)))


end OMA.RotationProjection

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

theorem size_zero_leaf (t : BinTree) (h : t.size = 0) : t = .leaf := by
  cases t with
  | leaf => rfl
  | node l r => simp [BinTree.size] at h


end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152
open OMA.RotationProjection

/-- The rightmost side either meets the root triangle or is inside the right subtree. -/
theorem link_rightmost (l r : BinTree) :
    link (.node l r) (BinTree.node l r).size =
      if r.size = 0 then 0 else l.size + 1 + link r r.size := by
  have hsz : (.node l r : BinTree).size = 1 + l.size + r.size := rfl
  have hr : ¬ (.node l r : BinTree).size ≤ l.size := by omega
  simp only [link, if_neg hr]
  have hi : (.node l r : BinTree).size - l.size - 1 = r.size := by omega
  rw [hi]

theorem link_rightmost_eq_zero (l r : BinTree) :
    link (.node l r) (BinTree.node l r).size = 0 ↔ r.size = 0 := by
  rw [link_rightmost]
  split <;> omega

theorem rightmost_ear_shape (t : BinTree) (hpos : 0 < t.size)
    (h : link t t.size = 0) : ∃ l, t = .node l .leaf := by
  cases t with
  | leaf => exact False.elim (Nat.lt_irrefl 0 hpos)
  | node l r => exact ⟨l, congrArg (BinTree.node l) (size_zero_leaf r ((link_rightmost_eq_zero l r).mp h))⟩

/-- The flip introducing the ear at the base edge is a root rotation with a final leaf. -/
theorem rightmost_ear_intro {s t : BinTree} (h : RotStep s t)
    (hx : link s s.size = 3) (he : link t t.size = 0) :
    ∃ a b, s = .node a (.node b .leaf) ∧ t = .node (.node a b) .leaf ∧ a.size = 2 := by
  cases h with
  | rotRight l m r =>
    have hz := (link_rightmost_eq_zero l (.node m r)).mp he
    simp [BinTree.size] at hz
  | rotLeft l m r =>
    have hz := (link_rightmost_eq_zero (.node l m) r).mp he
    have hr := size_zero_leaf r hz
    subst r
    have hsz : (.node m .leaf : BinTree).size ≠ 0 := by simp [BinTree.size]
    have hlink := (link_rightmost_eq_zero m .leaf).mpr rfl
    rw [link_rightmost, if_neg hsz, hlink] at hx
    exact ⟨l,m,rfl,rfl,by omega⟩
  | @inLeft l l' r first =>
    have hz := (link_rightmost_eq_zero l' r).mp he
    have hlink := (link_rightmost_eq_zero l r).mpr hz
    omega
  | @inRight l r r' first =>
    have hr := (link_rightmost_eq_zero l r').mp he
    have hsize := step_size first
    have hz : r.size = 0 := by omega
    have hlink := (link_rightmost_eq_zero l r).mpr hz
    omega

/-- The checkpoint on Pournin's path where the final side first reaches its ear link. -/
theorem rooted_ear_checkpoint {s t : BinTree} {i k : Nat} (h : LinkSteps i k 1 s t)
    (sizei : s.size = i) (start : link s i = 3) (goal : link t i = 0) :
    ∃ p q w, k = p + q ∧ RotSteps p s w ∧ RotSteps q w t ∧
      hasInterval 0 i w 0 ∧ hasInterval 0 3 w 0 ∧
      (hasInterval 0 2 w 0 ∨ hasInterval 1 3 w 0) := by
  obtain ⟨p,q,u,v,hlen,prior,first,after,hs,ht⟩ := split_at_single_change h
  have usize : u.size = i := (path_preserves_size prior).symm.trans sizei
  have vsize : v.size = i := (step_size first).symm.trans usize
  have hx : link u u.size = 3 := by rw [usize, ← hs]; exact start
  have he : link v v.size = 0 := by rw [vsize, ht]; exact goal
  obtain ⟨a,b,_,hv,ha⟩ := rightmost_ear_intro first hx he
  have ha' : finish 0 a = 3 := by simp [finish, ha]
  have hab' : finish 0 (.node a b) = i := by
    rw [hv] at vsize
    simp only [finish, BinTree.size] at vsize ⊢ <;> omega
  have hl : hasInterval 0 3 v 0 := by
    rw [hv, ← ha']
    exact Or.inr (Or.inl (Or.inr (Or.inl (has_root_interval a 0 (by omega)))))
  have hv' : hasInterval 0 i v 0 := by
    rw [hv, ← hab']
    exact Or.inr (Or.inl (has_root_interval (.node a b) 0 (by simp only [BinTree.size] <;> omega)))
  exact ⟨p + 1,q,v,by omega,OMA.RotationUpper.steps_trans prior (.step first (.refl _)),
    after,hv',hl,triangle_span_has_diagonal v 0 0 hl⟩

/-- Contracting the final side of an ear discards the root and its final leaf. -/
theorem prune_right_tip (t : BinTree) : prune (.node t .leaf) (BinTree.node t .leaf).size = t := by
  apply prune_right_drop
  · simp [BinTree.size]
  · rfl

theorem left_steps_fixed_right {s t : BinTree} {k : Nat} (h : RotSteps k s t) (r : BinTree) :
    RotSteps k (.node s r) (.node t r) := by
  induction h with
  | refl => exact .refl _
  | step one _ ih => exact .step (.inLeft one) ih

/-- A marked path can be lifted without changing its marks away from the restored ear. -/
theorem left_marked_fixed_right {s t : BinTree} {i k m : Nat}
    (h : LinkSteps i k m s t) (r : BinTree) (hi : i ≤ t.size) (hpos : 0 < t.size) :
    LinkSteps i k m (.node s r) (.node t r) := by
  have marked_size {s t : BinTree} {k m : Nat} (h : LinkSteps i k m s t) : s.size = t.size := by
    induction h with
    | refl => rfl
    | stay first _ rest ih => exact (step_size first).trans ih
    | change first _ rest ih => exact (step_size first).trans ih
  induction h with
  | refl => exact .refl _
  | @stay k m s u t first same tail ih =>
    have sizeU := marked_size tail
    have sizeS := step_size first
    have same' : link (.node s r) i = link (.node u r) i := by
      rw [link_left_keep _ _ _ (by omega) (by omega), link_left_keep _ _ _ (by omega) (by omega), same]
    exact .stay (.inLeft first) same' (ih hi hpos)
  | @change k m s u t first neq tail ih =>
    have sizeU := marked_size tail
    have sizeS := step_size first
    have neq' : link (.node s r) i ≠ link (.node u r) i := by
      rw [link_left_keep _ _ _ (by omega) (by omega), link_left_keep _ _ _ (by omega) (by omega)]
      exact neq
    exact .change (.inLeft first) neq' (ih hi hpos)

end OMA.A005152Rotation

namespace OMA.RotationProjection

open OMA.S_oeis_a005152
open OMA.A005152Rotation

/-- An internal right child supplies its interval edge. -/
theorem right_child_interval (l r : BinTree) (lo : Nat) (hr : 0 < r.size) :
    hasInterval (finish lo l) (finish lo (.node l r)) (.node l r) lo := by
  rw [finish_node]
  exact Or.inr (Or.inr (has_root_interval r _ hr))

theorem left_child_interval (l r : BinTree) (lo : Nat) (hl : 0 < l.size) :
    hasInterval lo (finish lo l) (.node l r) lo :=
  Or.inr (Or.inl (has_root_interval l _ hl))

theorem node_pos (l r : BinTree) : 0 < (BinTree.node l r).size := by
  simp only [BinTree.size] <;> omega

/-- Rooted local form of the two possible three-rotation prefixes in Pournin's Theorem 8. -/
theorem three_chosen_rotations (m checkpoint : BinTree)
    (h₃ : hasInterval 0 3 checkpoint 0)
    (hE : hasInterval 0 (m.size + 4) checkpoint 0)
    (hdiag : hasInterval 0 2 checkpoint 0 ∨ hasInterval 1 3 checkpoint 0) :
    let z := BinTree.leaf
    let s := z.node (z.node (z.node (m.node z)))
    let l := (z.node z).node z
    let r := z.node (z.node z)
    ∃ u, (u = l.node m ∨ u = r.node m) ∧
      ChosenSteps checkpoint 3 s (.node u .leaf) ∧ LinkSteps 0 3 1 s (.node u .leaf) := by
  dsimp only
  let z := BinTree.leaf
  let cherry := z.node z
  let side := m.node z
  let s := z.node (z.node (z.node side))
  let l := cherry.node z
  let r := z.node cherry
  let u₁ := cherry.node (z.node side)
  let u₂ := z.node (cherry.node side)
  let v₁ := l.node side
  let v₂ := r.node side
  let w₁ := (l.node m).node z
  let w₂ := (r.node m).node z
  have sRight : hasInterval 1 (m.size + 5) s 0 := by
    have h := right_child_interval z (z.node (z.node side)) 0 (node_pos _ _)
    have eq : finish 0 s = m.size + 5 := by simp only [s, side, z, finish, BinTree.size] <;> omega
    rw [eq] at h
    exact h
  have sRightRight : hasInterval 2 (m.size + 5) s 0 := by
    have h := right_child_interval z (z.node side) 1 (node_pos _ _)
    have eq : finish 1 (z.node (z.node side)) = m.size + 5 := by
      simp only [side, z, finish, BinTree.size] <;> omega
    rw [eq] at h
    exact Or.inr (Or.inr h)
  have u₁Right : hasInterval 2 (m.size + 5) u₁ 0 := by
    have h := right_child_interval cherry (z.node side) 0 (node_pos _ _)
    have eq : finish 0 u₁ = m.size + 5 := by
      simp only [u₁, cherry, side, z, finish, BinTree.size] <;> omega
    rw [eq] at h
    exact h
  have u₂Right : hasInterval 1 (m.size + 5) u₂ 0 := by
    have h := right_child_interval z (cherry.node side) 0 (node_pos _ _)
    have eq : finish 0 u₂ = m.size + 5 := by
      simp only [u₂, cherry, side, z, finish, BinTree.size] <;> omega
    rw [eq] at h
    exact h
  have v₁Right : hasInterval 3 (m.size + 5) v₁ 0 := by
    have h := right_child_interval l side 0 (node_pos _ _)
    have eq : finish 0 v₁ = m.size + 5 := by
      simp only [v₁, l, cherry, side, z, finish, BinTree.size] <;> omega
    rw [eq] at h
    exact h
  have v₂Right : hasInterval 3 (m.size + 5) v₂ 0 := by
    have h := right_child_interval r side 0 (node_pos _ _)
    have eq : finish 0 v₂ = m.size + 5 := by
      simp only [v₂, r, cherry, side, z, finish, BinTree.size] <;> omega
    rw [eq] at h
    exact h
  have w₁Left : hasInterval 0 (m.size + 4) w₁ 0 := by
    have h := left_child_interval (l.node m) z 0 (node_pos _ _)
    have eq : finish 0 (l.node m) = m.size + 4 := by
      simp only [l, cherry, z, finish, BinTree.size] <;> omega
    exact eq ▸ h
  have w₂Left : hasInterval 0 (m.size + 4) w₂ 0 := by
    have h := left_child_interval (r.node m) z 0 (node_pos _ _)
    have eq : finish 0 (r.node m) = m.size + 4 := by
      simp only [r, cherry, z, finish, BinTree.size] <;> omega
    exact eq ▸ h
  have u₁Edge : hasInterval 0 2 u₁ 0 := left_child_interval cherry (z.node side) 0 (by decide)
  have u₂Edge : hasInterval 1 3 u₂ 0 :=
    Or.inr (Or.inr (left_child_interval cherry side 1 (by decide)))
  have v₁Edge : hasInterval 0 3 v₁ 0 := left_child_interval l side 0 (by decide)
  have v₂Edge : hasInterval 0 3 v₂ 0 := left_child_interval r side 0 (by decide)
  have sNo₁ : ¬ hasInterval 0 2 s 0 := fun h =>
    intervals_noncross s 0 _ _ _ _ h sRight (Or.inl ⟨by decide, by decide, by omega⟩)
  have sNo₂ : ¬ hasInterval 1 3 s 0 := fun h =>
    intervals_noncross s 0 _ _ _ _ h sRightRight (Or.inl ⟨by decide, by decide, by omega⟩)
  have u₁No : ¬ hasInterval 0 3 u₁ 0 := fun h =>
    intervals_noncross u₁ 0 _ _ _ _ h u₁Right (Or.inl ⟨by decide, by decide, by omega⟩)
  have u₂No : ¬ hasInterval 0 3 u₂ 0 := fun h =>
    intervals_noncross u₂ 0 _ _ _ _ h u₂Right (Or.inl ⟨by decide, by decide, by omega⟩)
  have v₁No : ¬ hasInterval 0 (m.size + 4) v₁ 0 := fun h =>
    intervals_noncross v₁ 0 _ _ _ _ h v₁Right (Or.inl ⟨by decide, by omega, by omega⟩)
  have v₂No : ¬ hasInterval 0 (m.size + 4) v₂ 0 := fun h =>
    intervals_noncross v₂ 0 _ _ _ _ h v₂Right (Or.inl ⟨by decide, by omega, by omega⟩)
  have sLink : link s 0 = m.size + 5 := by
    simp only [s, side, z, link, BinTree.size, Nat.le_refl, if_true] <;> omega
  have u₁Link : link u₁ 0 = 2 := rfl
  have u₂Link : link u₂ 0 = m.size + 5 := by
    simp only [u₂, side, cherry, z, link, BinTree.size, Nat.le_refl, if_true] <;> omega
  have v₁Link : link v₁ 0 = 2 := rfl
  have v₂Link : link v₂ 0 = 3 := rfl
  have w₁Link : link w₁ 0 = 2 := by
    change link (.node (.node l m) z) 0 = 2
    rw [link_left_keep _ _ _ (Nat.zero_le _) (Nat.ne_of_gt (node_pos l m))]
    rfl
  have w₂Link : link w₂ 0 = 3 := by
    change link (.node (.node r m) z) 0 = 3
    rw [link_left_keep _ _ _ (Nat.zero_le _) (Nat.ne_of_gt (node_pos r m))]
    rfl
  rcases hdiag with hdiag | hdiag
  · have first : RotStep s u₁ := .rotLeft z z (z.node side)
    have second : RotStep u₁ v₁ := .rotLeft cherry z side
    have third : RotStep v₁ w₁ := .rotLeft l m z
    refine ⟨l.node m, Or.inl rfl, ?_, ?_⟩
    · exact .step first sNo₁ u₁Edge hdiag (.step second u₁No v₁Edge h₃
        (.step third v₁No w₁Left hE (.refl _)))
    · have diff : link s 0 ≠ link u₁ 0 := by rw [sLink, u₁Link] <;> omega
      exact .change first diff (.stay second (u₁Link.trans v₁Link.symm)
        (.stay third (v₁Link.trans w₁Link.symm) (.refl _)))
  · have first : RotStep s u₂ := .inRight (.rotLeft z z side)
    have second : RotStep u₂ v₂ := .rotLeft z cherry side
    have third : RotStep v₂ w₂ := .rotLeft r m z
    refine ⟨r.node m, Or.inr rfl, ?_, ?_⟩
    · exact .step first sNo₂ u₂Edge hdiag (.step second u₂No v₂Edge h₃
        (.step third v₂No w₂Left hE (.refl _)))
    · have diff : link u₂ 0 ≠ link v₂ 0 := by rw [u₂Link, v₂Link] <;> omega
      exact .stay first (sLink.trans u₂Link.symm) (.change second diff
        (.stay third (v₂Link.trans w₂Link.symm) (.refl _)))

end OMA.RotationProjection

namespace OMA.RotationProjection

open OMA.S_oeis_a005152
open OMA.A005152Rotation

theorem ChosenSteps.rotations {q s t : BinTree} {k : Nat} (h : ChosenSteps q k s t) : RotSteps k s t := by
  induction h with
  | refl => exact .refl _
  | step first _ _ _ _ ih => exact .step first ih

theorem marked_append {i k l m n : Nat} {s t u : BinTree}
    (first : LinkSteps i k m s t) (next : LinkSteps i l n t u) :
    LinkSteps i (k + l) (m + n) s u := by
  induction first with
  | refl => simpa only [Nat.zero_add] using next
  | @stay k m s v t step eq rest ih =>
    have h : k + l + 1 = k + 1 + l := by omega
    have hh := LinkSteps.stay step eq (ih next)
    rw [h] at hh
    exact hh
  | @change k m s v t step ne rest ih =>
    have h : k + l + 1 = k + 1 + l := by omega
    have hm : m + n + 1 = m + 1 + n := by omega
    have hh := LinkSteps.change step ne (ih next)
    rw [h, hm] at hh
    exact hh

/-- Pournin's Theorem 8 in coordinates rooted at side (2,3). The tail trees are the two
possible contracted starts and the contracted target, before identifying the named families. -/
theorem rooted_forced_prefix (m t : BinTree) (k : Nat)
    (startLink : link (.node .leaf (.node .leaf (.node .leaf (.node m .leaf)))) (m.size + 4) = 3)
    (endLink : link t (m.size + 4) = 0)
    (marks : LinkSteps (m.size + 4) k 1 (.node .leaf (.node .leaf (.node .leaf (.node m .leaf)))) t)
    (shortest : ∀ q, RotSteps q (.node .leaf (.node .leaf (.node .leaf (.node m .leaf)))) t → k ≤ q) :
    3 ≤ k ∧ ∃ u v, (u = .node (.node (.node .leaf .leaf) .leaf) m ∨
            u = .node (.node .leaf (.node .leaf .leaf)) m) ∧
      t = .node v .leaf ∧ RotSteps (k - 3) u v ∧
      (∀ d, RotSteps d u v → k ≤ d + 3) ∧
      (∀ d c, LinkSteps 0 d c u v →
        LinkSteps 0 (3 + d) (1 + c) (.node .leaf (.node .leaf (.node .leaf (.node m .leaf)))) t) := by
  let s := BinTree.node .leaf (.node .leaf (.node .leaf (.node m .leaf)))
  have hs : s.size = m.size + 4 := by simp only [s, BinTree.size] <;> omega
  have straight {i k m : Nat} {a b : BinTree} (h : LinkSteps i k m a b) : RotSteps k a b := by
    induction h with
    | refl => exact .refl _
    | stay step _ _ ih => exact .step step ih
    | change step _ _ ih => exact .step step ih
  have sr : RotSteps k s t := straight marks
  have ht : t.size = m.size + 4 := (path_preserves_size sr).symm.trans hs
  have endPos : 0 < t.size := by omega
  obtain ⟨v, hv⟩ := rightmost_ear_shape t endPos (ht.symm ▸ endLink)
  obtain ⟨p,q,checkpoint,hLen,prior,after,ear,long,diag⟩ :=
    rooted_ear_checkpoint marks hs startLink endLink
  obtain ⟨u,hform,chosen,hmarks⟩ := three_chosen_rotations m checkpoint long ear diag
  obtain ⟨j,hj,path⟩ := prefer_prefix prior after chosen
  have h3 : j + 3 ≤ k := by omega
  have pref : RotSteps 3 s (.node u .leaf) := chosen.rotations
  have huSize : (.node u .leaf : BinTree).size = t.size := path_preserves_size path
  have pruneU : prune (.node u .leaf) (m.size + 4) = u := by
    rw [← ht, ← huSize]
    exact prune_right_tip u
  have pruneV : prune t (m.size + 4) = v := by
    rw [← ht, hv]
    exact prune_right_tip v
  obtain ⟨d,hd,contracted⟩ := prune_steps path (m.size + 4)
  rw [pruneU, pruneV] at contracted
  have lowerBound : ∀ a, RotSteps a u v → k ≤ a + 3 := by
    intro a ha
    have pp : RotSteps (3 + a) s t := by
      rw [hv]
      exact OMA.RotationUpper.steps_trans pref (left_steps_fixed_right ha .leaf)
    have hlow := shortest _ pp
    omega
  have hd' : d = k - 3 := by have := lowerBound d contracted <;> omega
  refine ⟨by omega,u,v,hform,hv,hd' ▸ contracted,lowerBound,?_⟩
  intro d c marked
  have hpos : 0 < v.size := by rw [hv, BinTree.size, BinTree.size] at ht <;> omega
  rw [hv]
  exact marked_append hmarks (left_marked_fixed_right marked .leaf (Nat.zero_le _) hpos)

end OMA.RotationProjection

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152
open OMA.RotationProjection

/-- Pournin's minus tree before the three prescribed rotations. -/
def beforeE (d : BinTree) : BinTree :=
  .node .leaf (.node .leaf (.node .leaf (.node d .leaf)))

/-- Number of internal vertices of the rooted initial shape. -/
theorem beforeE_size (d : BinTree) : (beforeE d).size = d.size + 4 := by
  simp only [beforeE, BinTree.size] <;> omega

private theorem last_link_add (t : BinTree) (ht : t.size ≠ 0) :
    link (.node .leaf t) (BinTree.node .leaf t).size = 1 + link t t.size := by
  rw [link_rightmost, if_neg ht]
  rfl

private theorem beforeE_last_link (d : BinTree) : link (beforeE d) (d.size + 4) = 3 := by
  rw [← beforeE_size, beforeE]
  rw [last_link_add _ (Nat.ne_of_gt (node_pos _ _)), last_link_add _ (Nat.ne_of_gt (node_pos _ _)),
    last_link_add _ (Nat.ne_of_gt (node_pos _ _)), (link_rightmost_eq_zero d .leaf).mpr rfl]

/-- The complementary branch of Theorems 6 and 7 gives a B or C pair with sparse first-side marks. -/
theorem bc_of_sparse_ends (d : BinTree) (w : List Bool) (k : Nat)
    (path : RotSteps k (beforeE d) (.node (bPlus w) .leaf))
    (shortest : ∀ q, RotSteps q (beforeE d) (.node (bPlus w) .leaf) → k ≤ q)
    (limitLast : ∀ j, LinkSteps (d.size + 4) k j (beforeE d) (.node (bPlus w) .leaf) → j ≤ 1)
    (limitFirst : ∀ j, LinkSteps 0 k j (beforeE d) (.node (bPlus w) .leaf) → j ≤ 2) :
    3 ≤ k ∧
      ((RotSteps (k - 3) (bMinus d) (bPlus w) ∧
        ∀ j, LinkSteps 0 (k - 3) j (bMinus d) (bPlus w) → j ≤ 1) ∨
       (RotSteps (k - 3) (cMinus d) (bPlus w) ∧
        ∀ j, LinkSteps 0 (k - 3) j (cMinus d) (bPlus w) → j ≤ 1)) := by
  have sized : (BinTree.node (bPlus w) .leaf).size = d.size + 4 :=
    (path_preserves_size path).symm.trans (beforeE_size d)
  have endLink : link (.node (bPlus w) .leaf) (d.size + 4) = 0 :=
    sized ▸ (link_rightmost_eq_zero (bPlus w) .leaf).mpr rfl
  have startLink := beforeE_last_link d
  obtain ⟨j, hj, marked⟩ := at_least_one_change path (d.size + 4) (by omega)
  have bound := limitLast j marked
  have one : j = 1 := by omega
  subst j
  obtain ⟨h3,u,v,hform,ht,contracted,_,lift⟩ :=
    rooted_forced_prefix d (.node (bPlus w) .leaf) k startLink endLink marked shortest
  have hv : bPlus w = v := (BinTree.node.inj ht).1
  subst v
  have tailLimit (j : Nat) (hm : LinkSteps 0 (k - 3) j u (bPlus w)) : j ≤ 1 := by
    have hlong := lift (k - 3) j hm
    rw [show 3 + (k - 3) = k by omega] at hlong
    have hbound := limitFirst (1 + j) hlong
    omega
  refine ⟨h3,?_⟩
  rcases hform with rfl | rfl
  · exact Or.inr ⟨contracted,tailLimit⟩
  · exact Or.inl ⟨contracted,tailLimit⟩

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

/-- The path-length induction used to turn the four deletion cases into a lower bound. -/
theorem lower_bound_from_path_shortening
    (base : ∀ n, 7 ≤ n → n ≤ 12 → ∀ k,
      RotSteps k (aMinus n) (aPlus n) → 2 * n - 10 ≤ k)
    (shorten : ∀ n, 13 ≤ n → ∀ k, RotSteps k (aMinus n) (aPlus n) →
      ∃ i l : Nat, (i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6) ∧
        l + 2 * i ≤ k ∧ RotSteps l (aMinus (n - i)) (aPlus (n - i))) :
    ∀ n, 7 ≤ n → ∀ k, RotSteps k (aMinus n) (aPlus n) → 2 * n - 10 ≤ k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hn k h
      by_cases hsmall : n ≤ 12
      · exact base n hn hsmall k h
      · obtain ⟨i, l, hi, hlength, hpath⟩ := shorten n (by omega) k h
        have hmin : 1 ≤ i := by rcases hi with rfl | rfl | rfl | rfl <;> omega
        have hmax : i ≤ 6 := by rcases hi with rfl | rfl | rfl | rfl <;> omega
        have hl := ih (n - i) (by omega) (by omega) l hpath
        omega

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

/-- Once the sparse-link branches are analyzed, every path admits a deletion saving. -/
theorem path_shortening_of_sparse_branches
    (sparse : ∀ n, 13 ≤ n → ∀ k, RotSteps k (aMinus n) (aPlus n) →
      (∀ l, RotSteps l (aMinus n) (aPlus n) → k ≤ l) →
      (∀ j, LinkSteps (n - 2) k j (aMinus n) (aPlus n) → j ≤ 1) →
      (∀ j, LinkSteps 0 k j (aMinus n) (aPlus n) → j ≤ 2) →
      (∃ l, l + 10 ≤ k ∧ RotSteps l (aMinus (n - 5)) (aPlus (n - 5))) ∨
      (∃ l, l + 12 ≤ k ∧ RotSteps l (aMinus (n - 6)) (aPlus (n - 6)))) :
    ∀ n, 13 ≤ n → ∀ k, RotSteps k (aMinus n) (aPlus n) →
      ∃ i l : Nat, (i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6) ∧
        l + 2 * i ≤ k ∧ RotSteps l (aMinus (n - i)) (aPlus (n - i)) := by
  classical
  intro n hn k path
  have reachable : ∃ q, RotSteps q (aMinus n) (aPlus n) := ⟨k, path⟩
  let q := Nat.find reachable
  have hq : RotSteps q (aMinus n) (aPlus n) := Nat.find_spec reachable
  have minimal : ∀ l, RotSteps l (aMinus n) (aPlus n) → q ≤ l :=
    fun _ h => Nat.find_min' reachable h
  have hqk := minimal k path
  by_cases manyLast : ∃ j, 2 ≤ j ∧ LinkSteps (n - 2) q j (aMinus n) (aPlus n)
  · obtain ⟨j, hj, h⟩ := manyLast
    obtain ⟨hj', projected⟩ := family_first_deletion n (by omega) h
    exact ⟨1, q - j, Or.inl rfl, by omega, projected⟩
  by_cases manyFirst : ∃ j, 3 ≤ j ∧ LinkSteps 0 q j (aMinus n) (aPlus n)
  · obtain ⟨j, hj, h⟩ := manyFirst
    obtain ⟨l, hl, projected⟩ := family_second_deletion n hn h hj
    exact ⟨2, l, Or.inr (Or.inl rfl), by omega, projected⟩
  have lastLimit j (h : LinkSteps (n - 2) q j (aMinus n) (aPlus n)) : j ≤ 1 := by
    exact Nat.le_of_not_gt fun hj => manyLast ⟨j, hj, h⟩
  have firstLimit j (h : LinkSteps 0 q j (aMinus n) (aPlus n)) : j ≤ 2 := by
    exact Nat.le_of_not_gt fun hj => manyFirst ⟨j, hj, h⟩
  rcases sparse n hn q hq minimal lastLimit firstLimit with ⟨l, hl, projected⟩ | ⟨l, hl, projected⟩
  · exact ⟨5, l, Or.inr (Or.inr (Or.inl rfl)), by omega, projected⟩
  · exact ⟨6, l, Or.inr (Or.inr (Or.inr rfl)), by omega, projected⟩

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

private theorem sparse_aligned (n : Nat) (d : BinTree) (w : List Bool)
    (hs : aMinus n = beforeE d) (ht : aPlus n = .node (bPlus w) .leaf)
    (bShort : ∀ k, RotSteps k (bMinus d) (bPlus w) →
      (∀ j, LinkSteps 0 k j (bMinus d) (bPlus w) → j ≤ 1) →
      ∃ l, l + 9 ≤ k ∧ RotSteps l (aMinus (n - 6)) (aPlus (n - 6)))
    (cShort : ∀ k, RotSteps k (cMinus d) (bPlus w) →
      (∀ j, LinkSteps 0 k j (cMinus d) (bPlus w) → j ≤ 1) →
      ∃ l, l + 7 ≤ k ∧ RotSteps l (aMinus (n - 5)) (aPlus (n - 5)))
    (k : Nat) (path : RotSteps k (aMinus n) (aPlus n))
    (minimal : ∀ l, RotSteps l (aMinus n) (aPlus n) → k ≤ l)
    (lastLimit : ∀ j, LinkSteps (n - 2) k j (aMinus n) (aPlus n) → j ≤ 1)
    (firstLimit : ∀ j, LinkSteps 0 k j (aMinus n) (aPlus n) → j ≤ 2) :
    (∃ l, l + 10 ≤ k ∧ RotSteps l (aMinus (n - 5)) (aPlus (n - 5))) ∨
    (∃ l, l + 12 ≤ k ∧ RotSteps l (aMinus (n - 6)) (aPlus (n - 6))) := by
  have hSize := aMinus_size n
  rw [hs] at hSize
  have hIndex : n - 2 = d.size + 4 := by
    simp only [beforeE, BinTree.size] at hSize <;> omega
  rw [hs, ht] at path minimal firstLimit
  rw [hs, ht, hIndex] at lastLimit
  obtain ⟨hk, hB | hC⟩ := bc_of_sparse_ends d w k path minimal lastLimit firstLimit
  · obtain ⟨p, hp, next⟩ := bShort _ hB.1 hB.2
    exact Or.inr ⟨p, by omega, next⟩
  · obtain ⟨p, hp, next⟩ := cShort _ hC.1 hC.2
    exact Or.inl ⟨p, by omega, next⟩

/-- The complementary low-incidence case gives the five- and six-deletion branches. -/
theorem family_sparse_branches (n : Nat) (hn : 13 ≤ n) (k : Nat)
    (path : RotSteps k (aMinus n) (aPlus n))
    (minimal : ∀ l, RotSteps l (aMinus n) (aPlus n) → k ≤ l)
    (lastLimit : ∀ j, LinkSteps (n - 2) k j (aMinus n) (aPlus n) → j ≤ 1)
    (firstLimit : ∀ j, LinkSteps 0 k j (aMinus n) (aPlus n) → j ≤ 2) :
    (∃ l, l + 10 ≤ k ∧ RotSteps l (aMinus (n - 5)) (aPlus (n - 5))) ∨
    (∃ l, l + 12 ≤ k ∧ RotSteps l (aMinus (n - 6)) (aPlus (n - 6))) := by
  let p := (n - 13) / 2
  have parity : n = 2 * p + 13 ∨ n = 2 * p + 14 := by dsimp [p] <;> omega
  rcases parity with eq | eq
  · obtain ⟨hs, ht⟩ := odd_root_bc p
    refine sparse_aligned n (oddD p) (oddW p) (eq.symm ▸ hs) (eq.symm ▸ ht) ?_ ?_
        k path minimal lastLimit firstLimit
    · intro l hl limit
      rw [show n - 6 = 2 * p + 7 by omega]
      exact odd_b_short p hl limit
    · intro l hl limit
      rw [show n - 5 = 2 * p + 8 by omega]
      exact odd_c_short p hl limit
  · obtain ⟨hs, ht⟩ := even_root_bc p
    refine sparse_aligned n (evenD p) (evenW p) (eq.symm ▸ hs) (eq.symm ▸ ht) ?_ ?_
        k path minimal lastLimit firstLimit
    · intro l hl limit
      rw [show n - 6 = 2 * p + 8 by omega]
      exact even_b_short p hl limit
    · intro l hl limit
      rw [show n - 5 = 2 * p + 9 by omega]
      exact even_c_short p hl limit

/-- Direct tree form of the four-way deletion recurrence of Pournin's Theorem 11. -/
theorem family_path_shortening (n : Nat) (hn : 13 ≤ n) (k : Nat)
    (path : RotSteps k (aMinus n) (aPlus n)) :
    ∃ i l : Nat, (i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6) ∧
      l + 2 * i ≤ k ∧ RotSteps l (aMinus (n - i)) (aPlus (n - i)) :=
  path_shortening_of_sparse_branches family_sparse_branches n hn k path

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

private def rotationNeighbors : BinTree → List BinTree
  | .leaf => []
  | .node a b =>
    (match a with
      | .leaf => []
      | .node x y => [.node x (.node y b)]) ++
    (match b with
      | .leaf => []
      | .node y z => [.node (.node a y) z]) ++
    (rotationNeighbors a).map (fun q => .node q b) ++
    (rotationNeighbors b).map (BinTree.node a)

private theorem neighbors_sound {s t : BinTree} (h : RotStep s t) : t ∈ rotationNeighbors s := by
  induction h with
  | rotRight a b c => simp [rotationNeighbors]
  | rotLeft a b c => simp [rotationNeighbors]
  | inLeft h ih => simp only [rotationNeighbors, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨_,ih,rfl⟩)
  | inRight h ih => simp only [rotationNeighbors, List.mem_append, List.mem_map]; exact Or.inr ⟨_,ih,rfl⟩

private def rotationBall : Nat → BinTree → List BinTree
  | 0, t => [t]
  | k+1, t => t :: (rotationNeighbors t).flatMap (rotationBall k)

private theorem ball_sound {s t : BinTree} {k : Nat} (h : RotSteps k s t) (r : Nat)
    (bound : k ≤ r) : t ∈ rotationBall r s := by
  induction h generalizing r with
  | refl t => cases r <;> simp [rotationBall]
  | @step k s t u move rest ih =>
    cases r with
    | zero => omega
    | succ r =>
      simp only [rotationBall, List.mem_cons, List.mem_flatMap]
      exact Or.inr ⟨t, neighbors_sound move, ih r (by omega)⟩

private def bitCode : BinTree → List Bool
  | .leaf => [false]
  | .node x y => true :: bitCode x ++ bitCode y

private theorem ball5_lower {s t : BinTree} {k : Nat} (h : RotSteps k s t)
    (cert : bitCode t ∉ (rotationBall 5 s).map bitCode) : 6 ≤ k := by
  by_cases hlt : 6 ≤ k
  · exact hlt
  ·
    exact False.elim (cert (List.mem_map.mpr ⟨t, ball_sound h 5 (by omega), rfl⟩))

private theorem two_prune_profile {s t : BinTree} {k : Nat} (h : RotSteps k s t) (i : Nat)
    (valid : i + 1 ≤ t.size) (ear : link t i = i + 2)
    (notEar : link s i ≠ i + 2) (distinct : link s i ≠ link s (i + 1))
    (afterFirst : ∀ d, d = i ∨ d = i + 1 → link (prune s d) i ≠ link (prune t d) i) :
    ∃ r, r + 3 ≤ k ∧ RotSteps r (prune (prune s i) i) (prune (prune t i) i) := by
  obtain ⟨d,hd,r,hr,short⟩ := prune_ear_boundary h i valid ear notEar distinct
  obtain ⟨q,hq,next⟩ := prune_steps_of_link_ne short (afterFirst d hd)
  refine ⟨q, by omega, ?_⟩
  rcases hd with rfl | rfl
  · exact next
  · have sSize : i + 1 ≤ s.size := (steps_size h).symm ▸ valid
    rw [prune_commute s i (i+1) (by omega) sSize,
      prune_commute t i (i+1) (by omega) valid, Nat.add_sub_cancel] at next
    exact next

private def bSmallMinus (big ccase : Bool) : BinTree :=
  .node (if ccase then .node (.node .leaf .leaf) .leaf else .node .leaf (.node .leaf .leaf))
    (spine (if big then [true,false,true,false,false] else [true,false,false,false]))

private def bSmallPlus (big : Bool) : BinTree :=
  spine (if big then [false,false,false,true,false,true,true,true] else [false,false,false,true,false,true,true])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem b_small_ten (ccase : Bool) {k : Nat}
    (path : RotSteps k (bSmallMinus false ccase) (bSmallPlus false)) : 9 ≤ k := by
  have shifted := (reroot_preserves_path_length _ _ _).mpr path
  let s := rerootLeft (bSmallMinus false ccase) .leaf
  let t := rerootLeft (bSmallPlus false) .leaf
  have p : RotSteps k s t := shifted
  have valid : 7 + 1 ≤ t.size := by decide
  have ear : link t 7 = 7 + 2 := by decide
  have noEar : link s 7 ≠ 7 + 2 := by cases ccase <;> decide
  have different : link s 7 ≠ link s (7 + 1) := by cases ccase <;> decide
  have tail (d : Nat) (hd : d = 7 ∨ d = 7 + 1) : link (prune s d) 7 ≠ link (prune t d) 7 := by
    rcases hd with rfl | rfl <;> cases ccase <;> decide
  obtain ⟨r,hr,short⟩ := two_prune_profile p 7 valid ear noEar different tail
  have hl := ball5_lower short (by cases ccase <;> decide +kernel)
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem b_small_eleven (ccase : Bool) {k : Nat}
    (path : RotSteps k (bSmallMinus true ccase) (bSmallPlus true)) : 11 ≤ k := by
  have shifted := (reroot_preserves_path_length _ _ _).mpr path
  let s := rerootLeft (bSmallMinus true ccase) .leaf
  let t := rerootLeft (bSmallPlus true) .leaf
  have p : RotSteps k s t := shifted
  have valid : 7 + 2 ≤ t.size := by decide
  have ear : link t (7 + 1) = (7 + 1) + 2 := by decide
  have noEar : link s (7 + 1) ≠ (7 + 1) + 2 := by cases ccase <;> decide
  have different : link s (7 + 1) ≠ link s (7 + 1 + 1) := by cases ccase <;> decide
  have second (d : Nat) (hd : d = 7 + 1 ∨ d = 7 + 2) :
      link (prune t d) 7 = 7 + 2 ∧ link (prune s d) 7 ≠ 7 + 2 ∧
        link (prune s d) 7 ≠ link (prune s d) (7 + 1) := by
    rcases hd with rfl | rfl <;> cases ccase <;> decide
  have third (d e : Nat) (hd : d = 7 + 1 ∨ d = 7 + 2) (he : e = 7 ∨ e = 7 + 1) :
      link (prune (prune s d) e) 7 ≠ link (prune (prune t d) e) 7 := by
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> cases ccase <;> decide
  obtain ⟨r,hr,short⟩ := prune_three_saves_five p 7 valid ear noEar different second third
  have hl := ball5_lower short (by cases ccase <;> decide +kernel)
  omega

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152
open OMA.RotationProjection (rooted_forced_prefix)

/-- The small odd case of the deletion argument only uses paths on at most six internal nodes. -/
theorem lower_eleven_of_shortest {k : Nat} (path : RotSteps k (aMinus 11) (aPlus 11))
    (minimal : ∀ l, RotSteps l (aMinus 11) (aPlus 11) → k ≤ l)
    (lower9 : ∀ l, RotSteps l (aMinus 9) (aPlus 9) → 8 ≤ l)
    (lower10 : ∀ l, RotSteps l (aMinus 10) (aPlus 10) → 10 ≤ l) : 12 ≤ k := by
  by_cases manyLast : ∃ j, 2 ≤ j ∧ LinkSteps 9 k j (aMinus 11) (aPlus 11)
  · obtain ⟨j,hj,marked⟩ := manyLast
    obtain ⟨hjk,projected⟩ := family_first_deletion 11 (by decide) marked
    have := lower10 _ projected
    omega
  by_cases manyFirst : ∃ j, 3 ≤ j ∧ LinkSteps 0 k j (aMinus 11) (aPlus 11)
  · obtain ⟨j,hj,marked⟩ := manyFirst
    have md : LinkSteps 0 k j (spine (oddMinus (0 + 1))) (spine (oddPlus (0 + 1))) := by
      simpa only [← generated_odd_minus 1, ← generated_odd_plus 1] using marked
    obtain ⟨l,hl,projected⟩ := odd_prune_3_then_1 0 md hj
    have hp : RotSteps l (aMinus 9) (aPlus 9) := by
      rw [show (9:Nat) = 2 * 0 + 9 by rfl, generated_odd_minus, generated_odd_plus]
      exact projected
    have := lower9 _ hp
    omega
  · obtain ⟨j,marked⟩ := mark_steps path 9
    have hj : j = 1 := by
      cases j with
      | zero => exact False.elim ((by decide : link (aMinus 11) 9 ≠ link (aPlus 11) 9)
          (link_eq_of_no_changes marked))
      | succ j =>
        by_cases positive : 1 ≤ j
        · exact False.elim (manyLast ⟨j+1,by omega,marked⟩)
        · omega
    subst j
    let d := spine [true,false,false,false]
    let s := BinTree.node .leaf (.node .leaf (.node .leaf (.node d .leaf)))
    let t := BinTree.node (bSmallPlus false) .leaf
    have m : LinkSteps (d.size+4) k 1 s t := marked
    have m0 : ∀ l, RotSteps l s t → k ≤ l := minimal
    obtain ⟨_,u,v,form,hV,tail,_,_⟩ := rooted_forced_prefix d t k (by decide) (by decide) m m0
    have eq : v = bSmallPlus false := by
      change BinTree.node (bSmallPlus false) .leaf = BinTree.node v .leaf at hV
      injection hV with he
      exact he.symm
    subst v
    rcases form with hC | hB
    · have hp : RotSteps (k-3) (bSmallMinus false true) (bSmallPlus false) := by rw [hC] at tail; exact tail
      have := b_small_ten true hp
      omega
    · have hp : RotSteps (k-3) (bSmallMinus false false) (bSmallPlus false) := by rw [hB] at tail; exact tail
      have := b_small_ten false hp
      omega

/-- The small even case also reduces the sparse branch to six internal nodes. -/
theorem lower_twelve_of_shortest {k : Nat} (path : RotSteps k (aMinus 12) (aPlus 12))
    (minimal : ∀ l, RotSteps l (aMinus 12) (aPlus 12) → k ≤ l)
    (lower10 : ∀ l, RotSteps l (aMinus 10) (aPlus 10) → 10 ≤ l)
    (lower11 : ∀ l, RotSteps l (aMinus 11) (aPlus 11) → 12 ≤ l) : 14 ≤ k := by
  by_cases manyLast : ∃ j, 2 ≤ j ∧ LinkSteps 10 k j (aMinus 12) (aPlus 12)
  · obtain ⟨j,hj,marked⟩ := manyLast
    obtain ⟨hjk,projected⟩ := family_first_deletion 12 (by decide) marked
    have := lower11 _ projected
    omega
  by_cases manyFirst : ∃ j, 3 ≤ j ∧ LinkSteps 0 k j (aMinus 12) (aPlus 12)
  · obtain ⟨j,hj,marked⟩ := manyFirst
    have md : LinkSteps 0 k j (spine (evenMinus (0 + 1))) (spine (evenPlus (0 + 1))) := by
      simpa only [← generated_even_minus 1, ← generated_even_plus 1] using marked
    obtain ⟨l,hl,projected⟩ := even_prune_3_then_1 0 md hj
    have hp : RotSteps l (aMinus 10) (aPlus 10) := by
      rw [show (10:Nat) = 2 * 0 + 10 by rfl, generated_even_minus, generated_even_plus]
      exact projected
    have := lower10 _ hp
    omega
  · obtain ⟨j,marked⟩ := mark_steps path 10
    have hj : j = 1 := by
      cases j with
      | zero => exact False.elim ((by decide : link (aMinus 12) 10 ≠ link (aPlus 12) 10)
          (link_eq_of_no_changes marked))
      | succ j =>
        by_cases positive : 1 ≤ j
        · exact False.elim (manyLast ⟨j+1,by omega,marked⟩)
        · omega
    subst j
    let d := spine [true,false,true,false,false]
    let s := BinTree.node .leaf (.node .leaf (.node .leaf (.node d .leaf)))
    let t := BinTree.node (bSmallPlus true) .leaf
    have m : LinkSteps (d.size+4) k 1 s t := marked
    have m0 : ∀ l, RotSteps l s t → k ≤ l := minimal
    obtain ⟨_,u,v,form,hV,tail,_,_⟩ := rooted_forced_prefix d t k (by decide) (by decide) m m0
    have eq : v = bSmallPlus true := by
      change BinTree.node (bSmallPlus true) .leaf = BinTree.node v .leaf at hV
      injection hV with he
      exact he.symm
    subst v
    rcases form with hC | hB
    · have hp : RotSteps (k-3) (bSmallMinus true true) (bSmallPlus true) := by rw [hC] at tail; exact tail
      have := b_small_eleven true hp
      omega
    · have hp : RotSteps (k-3) (bSmallMinus true false) (bSmallPlus true) := by rw [hB] at tail; exact tail
      have := b_small_eleven false hp
      omega

end OMA.A005152Rotation

/-!
Finite starting cases for Pournin's deletion recurrence for polygon sizes 7 through 12.
Lionel Pournin, The diameter of associahedra, Advances in Mathematics 259
(2014), 13–42, Proposition 7 and Theorems 11–12, arXiv:1207.6296.

A distance label is a natural-valued function on the finite graph of binary trees of
one fixed size. Every rotation changes the label by at most one in the forward
direction. The start label is zero and the end label is the claimed lower bound.
The labels were found by breadth-first search and verified against every possible
rotation. Kernel evaluation is grouped into blocks.
-/

namespace OMA.A005152Base

open OMA.S_oeis_a005152
open BinTree

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem finitePourninCases :
    (∀ k, RotSteps k (node (leaf) (node (leaf) (node (node (node (leaf) (leaf)) (leaf)) (leaf)))) (node (node (node (node (leaf) (node (leaf) (leaf))) (leaf)) (leaf)) (leaf)) → 4 ≤ k) ∧
    (∀ k, RotSteps k (node (leaf) (node (leaf) (node (leaf) (node (node (node (leaf) (leaf)) (leaf)) (leaf))))) (node (node (node (node (leaf) (node (leaf) (node (leaf) (leaf)))) (leaf)) (leaf)) (leaf)) → 6 ≤ k) ∧
    (∀ k, RotSteps k (node (leaf) (node (leaf) (node (leaf) (node (node (node (node (leaf) (leaf)) (leaf)) (leaf)) (leaf))))) (node (node (node (node (node (leaf) (node (leaf) (node (leaf) (leaf)))) (leaf)) (leaf)) (leaf)) (leaf)) → 8 ≤ k) := by
  let neighbors : BinTree → List BinTree :=
    BinTree.rec []
      (fun l r left right =>
        (match l with
          | .leaf => []
          | .node a b => [.node a (.node b r)]) ++
        (match r with
          | .leaf => []
          | .node b c => [.node (.node l b) c]) ++
        left.map (fun a => .node a r) ++ right.map (fun b => .node l b))
  have mem_neighbors : ∀ {u v}, RotStep u v → v ∈ neighbors u := by
    intro u v h
    induction h with
    | rotRight => simp [neighbors]
    | rotLeft => simp [neighbors]
    | inLeft _ ih =>
      simp only [neighbors, List.mem_append]
      exact Or.inl (Or.inr (List.mem_map_of_mem ih))
    | inRight _ ih =>
      simp only [neighbors, List.mem_append]
      exact Or.inr (List.mem_map_of_mem ih)
  let allTrees : Nat → Nat → List BinTree :=
    Nat.rec (fun n => match n with | 0 => [.leaf] | _ + 1 => [])
      (fun _ prev n => match n with
        | 0 => [.leaf]
        | n + 1 => (List.range (n + 1)).flatMap fun left =>
          (prev left).flatMap fun l =>
            (prev (n - left)).map fun r => .node l r)
  have mem_allTrees : ∀ (t : BinTree) (fuel : Nat), t.size ≤ fuel →
      t ∈ allTrees fuel t.size := by
    intro t fuel h
    induction t generalizing fuel with
    | leaf =>
      cases fuel <;> (change BinTree.leaf ∈ [BinTree.leaf]; simp)
    | node l r hl hr =>
      cases fuel with
      | zero => simp [BinTree.size] at h
      | succ fuel =>
        have hlF : l.size ≤ fuel := by simp only [BinTree.size] at h <;> omega
        have hrF : r.size ≤ fuel := by simp only [BinTree.size] at h <;> omega
        have e : (BinTree.node l r).size = l.size + r.size + 1 := by simp [BinTree.size] <;> omega
        rw [e]
        change .node l r ∈ (List.range (l.size + r.size + 1)).flatMap
          (fun left => (allTrees fuel left).flatMap fun l' =>
            (allTrees fuel (l.size + r.size - left)).map fun r' => BinTree.node l' r')
        rw [List.mem_flatMap]
        refine ⟨l.size, List.mem_range.mpr (by omega), ?_⟩
        rw [Nat.add_sub_cancel_left, List.mem_flatMap]
        exact ⟨l, hl _ hlF, List.mem_map_of_mem (hr _ hrF)⟩
  have rot_size : ∀ {u v}, RotStep u v → u.size = v.size := by
    intro u v h
    induction h with
    | rotLeft => simp [BinTree.size] <;> omega
    | rotRight => simp [BinTree.size] <;> omega
    | inLeft _ hi => simp [BinTree.size, hi]
    | inRight _ hi => simp [BinTree.size, hi]
  have path_bound : ∀ {size : Nat} (weight : BinTree → Nat),
      (∀ u : BinTree, u.size = size → ∀ v, RotStep u v → weight v ≤ weight u + 1) →
      ∀ {u v : BinTree} {k : Nat}, u.size = size → RotSteps k u v →
        weight v ≤ weight u + k := by
    intro size weight localBound u v k hu h
    induction h with
    | refl => omega
    | @step k a b c hab _ ih =>
      have hlocal := localBound a hu b hab
      have hb := (rot_size hab).symm.trans hu
      have htail := ih hb
      omega
  let checkBlock (size : Nat) (weight : BinTree → Nat) (chunk : Nat) (i : Nat) : Bool :=
    (((allTrees size size).drop (i * chunk)).take chunk).all fun u =>
      (neighbors u).all fun v => decide (weight v ≤ weight u + 1)
  have checked_bound_of_blocks : ∀ {size chunk blocks : Nat}, 0 < chunk →
      ∀ (weight : BinTree → Nat), (allTrees size size).length ≤ blocks * chunk →
      (∀ i < blocks, checkBlock size weight chunk i = true) →
      ∀ {u v : BinTree} {k : Nat}, u.size = size → RotSteps k u v →
        weight v ≤ weight u + k := by
    intro size chunk blocks hc weight hsz hcheck u v k hu h
    apply path_bound weight ?_ hu h
    intro a ha b hab
    have hm : a ∈ allTrees size size := by
      simpa only [ha] using mem_allTrees a size (by omega)
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
    have hbound : i / chunk < blocks := (Nat.div_lt_iff_lt_mul hc).2 (Nat.lt_of_lt_of_le hi hsz)
    let start := i / chunk * chunk
    have hiStart : start ≤ i := by
      dsimp [start]
      simpa only [Nat.mul_comm] using Nat.div_mul_le_self i chunk
    have heq : start + (i - start) = i := by omega
    have hwithin : i - start < chunk := by
      apply Nat.lt_of_le_of_lt _ (Nat.mod_lt i hc)
      have hmod := Nat.mod_add_div i chunk
      rw [Nat.mul_comm chunk (i / chunk)] at hmod
      change i % chunk + start = i at hmod
      omega
    have hd : i - start < ((allTrees size size).drop start).length := by
      rw [List.length_drop]
      omega
    have hd' : ((allTrees size size).drop start)[i - start] = a := by
      simpa only [List.getElem_drop, heq] using he
    have hm' : a ∈ (((allTrees size size).drop start).take chunk) :=
      List.mem_take_iff_getElem.mpr ⟨i - start, Nat.lt_min.mpr ⟨hwithin, hd⟩, hd'⟩
    have hlocal := List.all_eq_true.mp (hcheck _ hbound) a hm'
    exact of_decide_eq_true (List.all_eq_true.mp hlocal b (mem_neighbors hab))
  let catalan (n : Nat) : Nat := #[1,1,2,5,14,42,132,429,1430,4862,16796][n]!
  let rank : BinTree → Nat :=
    BinTree.rec 0 (fun l r rl rr =>
      ((List.range l.size).foldl
        (fun sum i => sum + catalan i * catalan (l.size + r.size - i)) 0) +
        rl * catalan r.size + rr)
  let label (words : Array (Array Nat)) (t : BinTree) : Nat :=
    let index := rank t
    (((words[index / 256]!)[(index / 16) % 16]!) >>> (4 * (index % 16))) % 16
  have base7 : (∀ k, RotSteps k (node (leaf) (node (leaf) (node (node (node (leaf) (leaf)) (leaf)) (leaf)))) (node (node (node (node (leaf) (node (leaf) (leaf))) (leaf)) (leaf)) (leaf)) → 4 ≤ k) := by
    intro k h
    let weights : Array (Array Nat) := #[
      #[
        3689065071753826594, 3756921505163002146, 292934664756
      ]
    ]
    have hcheck : ∀ i < 1, checkBlock 5 (label weights) 128 i = true := by
      intro i
      match i with
      | 0 => intro _; decide +kernel
      | i+1 => omega
    have hb := checked_bound_of_blocks (by decide : 0 < 128) (label weights) (by decide +kernel) hcheck rfl h
    have eStart : label weights (node (leaf) (node (leaf) (node (node (node (leaf) (leaf)) (leaf)) (leaf)))) = 0 := by decide +kernel
    have eEnd : label weights (node (node (node (node (leaf) (node (leaf) (leaf))) (leaf)) (leaf)) (leaf)) = 4 := by decide +kernel
    rw [eStart, eEnd, Nat.zero_add] at hb
    exact hb
  have base8 : (∀ k, RotSteps k (node (leaf) (node (leaf) (node (leaf) (node (node (node (leaf) (leaf)) (leaf)) (leaf))))) (node (node (node (node (leaf) (node (leaf) (node (leaf) (leaf)))) (leaf)) (leaf)) (leaf)) → 6 ≤ k) := by
    intro k h
    let weights : Array (Array Nat) := #[
      #[
        3689065071753826594, 3756922604674629922, 4693370134012908084, 3765628606714360884, 7229497126828725539,
        4991453303404774725, 4847356665022272867, 7225557645654320739, 21862
      ]
    ]
    have hcheck : ∀ i < 2, checkBlock 6 (label weights) 128 i = true := by
      intro i
      match i with
      | 0 => intro _; decide +kernel
      | 1 => intro _; decide +kernel
      | i+2 => omega
    have hb := checked_bound_of_blocks (by decide : 0 < 128) (label weights) (by decide +kernel) hcheck rfl h
    have eStart : label weights (node (leaf) (node (leaf) (node (leaf) (node (node (node (leaf) (leaf)) (leaf)) (leaf))))) = 0 := by decide +kernel
    have eEnd : label weights (node (node (node (node (leaf) (node (leaf) (node (leaf) (leaf)))) (leaf)) (leaf)) (leaf)) = 6 := by decide +kernel
    rw [eStart, eEnd, Nat.zero_add] at hb
    exact hb
  have base9 : (∀ k, RotSteps k (node (leaf) (node (leaf) (node (leaf) (node (node (node (node (leaf) (leaf)) (leaf)) (leaf)) (leaf))))) (node (node (node (node (node (leaf) (node (leaf) (node (leaf) (leaf)))) (leaf)) (leaf)) (leaf)) (leaf)) → 8 ≤ k) := by
    intro k h
    let weights : Array (Array Nat) := #[
      #[
        4900217803071763251, 2464387372725515332, 3766210244052792385, 6148914690109157939, 4986704585127445589,
        5923153072260211525, 6224594003544982853, 6152838852262643285, 2536145839739655750, 6076276550495720722,
        6148630948248433476, 6148859573618099541, 7378697340879848517, 7378697629483820646, 7302137599486154342,
        6225777297689236822
      ],
      #[
        7230095403189101924, 8676015801721242981, 7364587528063047030, 7383427586503099749, 8531864394154800502,
        6216486350292866677, 8608475950066451798, 8670966917074675303, 9693849035688207975, 8531920257990161767,
        1802616387827816
      ]
    ]
    have hcheck : ∀ i < 4, checkBlock 7 (label weights) 128 i = true := by
      intro i
      match i with
      | 0 => intro _; decide +kernel
      | 1 => intro _; decide +kernel
      | 2 => intro _; decide +kernel
      | 3 => intro _; decide +kernel
      | i+4 => omega
    have hb := checked_bound_of_blocks (by decide : 0 < 128) (label weights) (by decide +kernel) hcheck rfl h
    have eStart : label weights (node (leaf) (node (leaf) (node (leaf) (node (node (node (node (leaf) (leaf)) (leaf)) (leaf)) (leaf))))) = 0 := by decide +kernel
    have eEnd : label weights (node (node (node (node (node (leaf) (node (leaf) (node (leaf) (leaf)))) (leaf)) (leaf)) (leaf)) (leaf)) = 8 := by decide +kernel
    rw [eStart, eEnd, Nat.zero_add] at hb
    exact hb
  exact ⟨base7, base8, base9⟩

end OMA.A005152Base

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152
open OMA.RotationProjection (rooted_forced_prefix)

private def bNineMinus (ccase : Bool) : BinTree :=
  .node (if ccase then .node (.node .leaf .leaf) .leaf else .node .leaf (.node .leaf .leaf))
    (spine [true,false,false])

private def bNinePlus : BinTree := spine [false,false,false,true,true,true]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem b_small_nine (ccase : Bool) {k : Nat}
    (path : RotSteps k (bNineMinus ccase) bNinePlus) : 7 ≤ k := by
  let s := rerootLeft (bNineMinus ccase) .leaf
  let t := rerootLeft bNinePlus .leaf
  have p : RotSteps k s t := (reroot_preserves_path_length _ _ _).mpr path
  have valid : 6 + 1 ≤ t.size := by decide
  have ear : link t 6 = 6 + 2 := by decide
  have noEar : link s 6 ≠ 6 + 2 := by cases ccase <;> decide
  have distinct : link s 6 ≠ link s (6 + 1) := by cases ccase <;> decide
  have next (d : Nat) (hd : d = 6 ∨ d = 6 + 1) : link (prune s d) 6 ≠ link (prune t d) 6 := by
    rcases hd with rfl | rfl <;> cases ccase <;> decide
  obtain ⟨r,hr,short⟩ := two_prune_profile p 6 valid ear noEar distinct next
  have good : bitCode (prune (prune t 6) 6) ∉ (rotationBall 3 (prune (prune s 6) 6)).map bitCode := by
    cases ccase <;> decide +kernel
  have notSmall : ¬ r ≤ 3 := fun h =>
    good (List.mem_map.mpr ⟨_,ball_sound short 3 h,rfl⟩)
  omega

/-- A10 uses the same two-deletion proof, with a four-step finite bound. -/
theorem lower_ten_of_shortest {k : Nat} (path : RotSteps k (aMinus 10) (aPlus 10))
    (minimal : ∀ l, RotSteps l (aMinus 10) (aPlus 10) → k ≤ l)
    (lower8 : ∀ l, RotSteps l (aMinus 8) (aPlus 8) → 6 ≤ l)
    (lower9 : ∀ l, RotSteps l (aMinus 9) (aPlus 9) → 8 ≤ l) : 10 ≤ k := by
  by_cases manyLast : ∃ j, 2 ≤ j ∧ LinkSteps 8 k j (aMinus 10) (aPlus 10)
  · obtain ⟨j,hj,marked⟩ := manyLast
    obtain ⟨hjk,projected⟩ := family_first_deletion 10 (by decide) marked
    have := lower9 _ projected
    omega
  by_cases manyFirst : ∃ j, 3 ≤ j ∧ LinkSteps 0 k j (aMinus 10) (aPlus 10)
  · obtain ⟨j,hj,marked⟩ := manyFirst
    have hlinks : link (prune (aMinus 10) 0) (prune (aMinus 10) 0).size ≠
      link (prune (aPlus 10) 0) (prune (aPlus 10) 0).size := by decide
    obtain ⟨l,hl,projected⟩ := prune_3_then_1 marked hj hlinks
    have hp : RotSteps l (aMinus 8) (aPlus 8) := projected
    have := lower8 _ hp
    omega
  · obtain ⟨j,marked⟩ := mark_steps path 8
    have hj : j = 1 := by
      cases j with
      | zero => exact False.elim ((by decide : link (aMinus 10) 8 ≠ link (aPlus 10) 8)
          (link_eq_of_no_changes marked))
      | succ j =>
        by_cases positive : 1 ≤ j
        · exact False.elim (manyLast ⟨j+1,by omega,marked⟩)
        · omega
    subst j
    let d := spine [true,false,false]
    let s := BinTree.node .leaf (.node .leaf (.node .leaf (.node d .leaf)))
    let t := BinTree.node bNinePlus .leaf
    have m : LinkSteps (d.size+4) k 1 s t := marked
    have m0 : ∀ l, RotSteps l s t → k ≤ l := minimal
    obtain ⟨_,u,v,form,hV,tail,_,_⟩ := rooted_forced_prefix d t k (by decide) (by decide) m m0
    have eq : v = bNinePlus := by
      change BinTree.node bNinePlus .leaf = BinTree.node v .leaf at hV
      injection hV with he
      exact he.symm
    subst v
    rcases form with hC | hB
    · have hp : RotSteps (k-3) (bNineMinus true) bNinePlus := by rw [hC] at tail; exact tail
      have := b_small_nine true hp
      omega
    · have hp : RotSteps (k-3) (bNineMinus false) bNinePlus := by rw [hB] at tail; exact tail
      have := b_small_nine false hp
      omega

end OMA.A005152Rotation

namespace OMA.A005152Rotation

open OMA.S_oeis_a005152

private theorem of_shortest_path {t u : BinTree} (bound : Nat)
    (h : ∀ k, RotSteps k t u → (∀ l, RotSteps l t u → k ≤ l) → bound ≤ k) :
    ∀ l, RotSteps l t u → bound ≤ l := by
  classical
  intro l path
  have reachable : ∃ k, RotSteps k t u := ⟨l, path⟩
  let k := Nat.find reachable
  have least : ∀ j, RotSteps j t u → k ≤ j := fun _ p => Nat.find_min' reachable p
  exact Nat.le_trans (h k (Nat.find_spec reachable) least) (least l path)

private theorem finite_initial_cases (m : Nat) (hm : 7 ≤ m) (h12 : m ≤ 12) (k : Nat)
    (path : RotSteps k (aMinus m) (aPlus m)) : 2 * m - 10 ≤ k := by
  have cases : m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  obtain ⟨h7, h8, h9⟩ := OMA.A005152Base.finitePourninCases
  have lower9 : ∀ l, RotSteps l (aMinus 9) (aPlus 9) → 8 ≤ l := h9
  have lower8 : ∀ l, RotSteps l (aMinus 8) (aPlus 8) → 6 ≤ l := h8
  have lower10 : ∀ l, RotSteps l (aMinus 10) (aPlus 10) → 10 ≤ l :=
    of_shortest_path 10 fun _ p minimal => lower_ten_of_shortest p minimal lower8 lower9
  have lower11 : ∀ l, RotSteps l (aMinus 11) (aPlus 11) → 12 ≤ l :=
    of_shortest_path 12 fun _ p minimal => lower_eleven_of_shortest p minimal lower9 lower10
  have lower12 : ∀ l, RotSteps l (aMinus 12) (aPlus 12) → 14 ≤ l :=
    of_shortest_path 14 fun _ p minimal => lower_twelve_of_shortest p minimal lower10 lower11
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h7 k path
  · exact h8 k path
  · exact lower9 k path
  · exact lower10 k path
  · exact lower11 k path
  · exact lower12 k path

private theorem far_pair (n : Nat) (hn : 11 ≤ n) :
    ∃ t u : BinTree, t.size = n ∧ u.size = n ∧ ∀ k < 2 * n - 6, ¬ RotSteps k t u := by
  refine ⟨aMinus (n + 2), aPlus (n + 2), ?_, ?_, ?_⟩
  · rw [aMinus_size]; omega
  · rw [aPlus_size]; omega
  · intro k hk hpath
    have h := lower_bound_from_path_shortening finite_initial_cases family_path_shortening
      (n + 2) (by omega) k hpath
    omega

theorem rotation_diameter : ∀ n : Nat, 11 ≤ n → maxRotDist n = 2 * n - 6 := by
  intro n hn
  obtain ⟨t, u, ht, hu, hLower⟩ := far_pair n hn
  obtain ⟨k, -, hk⟩ := OMA.RotationUpper.short_path t u n ht hu hn
  have hdist : 2 * n - 6 ≤ rotDist t u := by
    unfold rotDist
    refine le_csInf ⟨k, hk⟩ ?_
    intro j hj
    exact Nat.le_of_not_gt fun hlt => hLower j hlt hj
  have member : rotDist t u ∈ {d : ℕ | ∃ v w : BinTree,
      v.size = n ∧ w.size = n ∧ rotDist v w = d} := ⟨t, u, ht, hu, rfl⟩
  have bound : ∀ d ∈ {d : ℕ | ∃ v w : BinTree,
      v.size = n ∧ w.size = n ∧ rotDist v w = d}, d ≤ 2 * n - 6 := by
    rintro _ ⟨v, w, hv, hw, rfl⟩
    obtain ⟨j, hj, hpath⟩ := OMA.RotationUpper.short_path v w n hv hw hn
    exact (csInf_le' (s := {k : ℕ | RotSteps k v w}) hpath).trans hj
  unfold maxRotDist
  exact le_antisymm (csSup_le ⟨_, member⟩ bound)
    (hdist.trans (le_csSup ⟨_, bound⟩ member))

end OMA.A005152Rotation

theorem OMA.solution : type_of% @OMA.S_oeis_a005152.main := by
  exact OMA.A005152Rotation.rotation_diameter
