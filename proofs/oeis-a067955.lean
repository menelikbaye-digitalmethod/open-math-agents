import OMAStatements.S_oeis_a067955

/-!
Proof. Code a tree by its postorder list of steps: a leaf gives 1, a node with k children gives
1 - k, so for the trees of the statement the steps are 1 or -z with z even and positive. A stack
machine reads such a list: 1 pushes a leaf, 1 - k pops k trees and pushes their node. Reading the
code of t onto a stack s yields t :: s (mutual induction over the tree). Conversely, while the
machine runs, the codes of the stack (bottom first) concatenate to the input read so far, and
nodes built from odd outdegree at least 3 keep the branching condition. Starting from one leaf,
the machine succeeds on p with a one-tree result exactly when every prefix of p has a nonnegative
sum and p sums to 0. The first step of every code is 1 (a leaf), so dropping it is a bijection
from the trees with n - 1 edges (n nodes, code length n) onto the paths with n - 1 steps.
-/
namespace A067955Aux
open OMA.S_oeis_a067955

/-- The step of a node: `1` for a leaf, `1 - k` for a node with `k` children. -/
def step : OTree → ℤ
  | .node cs => if cs = [] then 1 else 1 - (cs.length : ℤ)

mutual
def post : OTree → List ℤ
  | .node cs => postF cs ++ [step (.node cs)]
def postF : List OTree → List ℤ
  | [] => []
  | t :: ts => post t ++ postF ts
end

theorem postF_append (a b : List OTree) : postF (a ++ b) = postF a ++ postF b := by
  induction a with
  | nil => simp [postF]
  | cons t ts ih => simp [postF, ih]

/-- The stack machine: `1` pushes a leaf, `x ≤ -1` pops `1 - x` trees and pushes their node. -/
def run : List OTree → List ℤ → Option (List OTree)
  | st, [] => some st
  | st, x :: w =>
    if x = 1 then run (.node [] :: st) w
    else if (1 - x).toNat ≤ st.length then
      run (.node (st.take (1 - x).toNat).reverse :: st.drop (1 - x).toNat) w
    else none

def Allowed (s : ℤ) : Prop := s = 1 ∨ ∃ z : ℕ, 0 < z ∧ Even z ∧ s = -(z : ℤ)

mutual
theorem run_post (t : OTree) (ht : t.OddBranching) (st : List OTree) (w : List ℤ) :
    run st (post t ++ w) = run (t :: st) w := by
  match t, ht with
  | .node cs, ht =>
    unfold OTree.OddBranching at ht
    rw [post, List.append_assoc, run_postF cs ht.2 st]
    rcases ht.1 with h | ⟨hodd, h3⟩
    · subst h; simp [step, run]
    · have hne : cs ≠ [] := by rintro rfl; simp at h3
      have hs : step (.node cs) = 1 - (cs.length : ℤ) := by simp [step, hne]
      rw [List.singleton_append, run, hs, if_neg (by omega)]
      have hk : (1 - (1 - (cs.length : ℤ))).toNat = cs.length := by omega
      rw [hk, if_pos (by simp)]
      simp
termination_by sizeOf t
theorem run_postF (cs : List OTree) (hc : forestOddBranching cs) (st : List OTree) (w : List ℤ) :
    run st (postF cs ++ w) = run (cs.reverse ++ st) w := by
  match cs, hc with
  | [], _ => simp [postF]
  | t :: ts, hc =>
    unfold forestOddBranching at hc
    rw [postF, List.append_assoc, run_post t hc.1 st, run_postF ts hc.2 (t :: st)]
    simp
termination_by sizeOf cs
end


theorem forestOB_iff (cs : List OTree) : forestOddBranching cs ↔ ∀ t ∈ cs, t.OddBranching := by
  induction cs with
  | nil => simp [forestOddBranching]
  | cons t ts ih => simp [forestOddBranching, ih]

mutual
theorem len_post (t : OTree) : (post t).length = t.edges + 1 := by
  match t with
  | .node cs => rw [post, List.length_append, len_postF cs]; simp [OTree.edges]
termination_by sizeOf t
theorem len_postF (cs : List OTree) : (postF cs).length = forestEdges cs := by
  match cs with
  | [] => simp [postF, forestEdges]
  | t :: ts => rw [postF, List.length_append, len_post t, len_postF ts, forestEdges]; omega
termination_by sizeOf cs
end

mutual
theorem post_allowed (t : OTree) (ht : t.OddBranching) : ∀ s ∈ post t, Allowed s := by
  match t, ht with
  | .node cs, ht =>
    unfold OTree.OddBranching at ht
    intro s hs
    rw [post, List.mem_append] at hs
    rcases hs with hs | hs
    · exact postF_allowed cs ht.2 s hs
    · rw [List.mem_singleton] at hs
      subst hs
      rcases ht.1 with h | ⟨hodd, h3⟩
      · subst h; left; simp [step]
      · have hne : cs ≠ [] := by rintro rfl; simp at h3
        right
        refine ⟨cs.length - 1, by omega, ?_, ?_⟩
        · obtain ⟨r, hr⟩ := hodd; exact ⟨r, by omega⟩
        · simp [step, hne]; omega
termination_by sizeOf t
theorem postF_allowed (cs : List OTree) (hc : forestOddBranching cs) : ∀ s ∈ postF cs, Allowed s := by
  match cs, hc with
  | [], _ => simp [postF]
  | t :: ts, hc =>
    unfold forestOddBranching at hc
    intro s hs
    rw [postF, List.mem_append] at hs
    rcases hs with hs | hs
    · exact post_allowed t hc.1 s hs
    · exact postF_allowed ts hc.2 s hs
termination_by sizeOf cs
end

theorem allowed_ne_one {x : ℤ} (hx : Allowed x) (h1 : x ≠ 1) :
    ∃ z : ℕ, 2 ≤ z ∧ Even z ∧ x = -(z : ℤ) := by
  rcases hx with h | ⟨z, hz, hev, rfl⟩
  · exact absurd h h1
  · refine ⟨z, ?_, hev, rfl⟩
    obtain ⟨r, hr⟩ := hev; omega

theorem run_inv (w : List ℤ) : ∀ (st st' : List OTree), (∀ s ∈ w, Allowed s) →
    (∀ t ∈ st, t.OddBranching) → run st w = some st' →
    postF st'.reverse = postF st.reverse ++ w ∧ ∀ t ∈ st', t.OddBranching := by
  induction w with
  | nil => intro st st' _ hst h; simp [run] at h; subst h; simpa using hst
  | cons x w ih =>
    intro st st' hw hst h
    have hx := hw x (by simp)
    have hw' : ∀ s ∈ w, Allowed s := fun s hs => hw s (by simp [hs])
    by_cases h1 : x = 1
    · subst h1
      rw [run, if_pos rfl] at h
      have := ih _ _ hw' (by
        intro t ht; rcases List.mem_cons.1 ht with rfl | ht
        · simp [OTree.OddBranching, forestOddBranching]
        · exact hst t ht) h
      refine ⟨?_, this.2⟩
      rw [this.1]; simp [postF_append, postF, post, step]
    · obtain ⟨z, hz2, hev, rfl⟩ := allowed_ne_one hx h1
      rw [run, if_neg h1] at h
      have hk : (1 - -(z : ℤ)).toNat = z + 1 := by omega
      rw [hk] at h
      split_ifs at h with hle
      set cs := (st.take (z + 1)).reverse
      have hcl : cs.length = z + 1 := by simp [cs]; omega
      have hob : (OTree.node cs).OddBranching := by
        unfold OTree.OddBranching
        refine ⟨Or.inr ⟨?_, by omega⟩, ?_⟩
        · rw [hcl]; obtain ⟨r, hr⟩ := hev; exact ⟨r, by omega⟩
        · rw [forestOB_iff]; intro t ht
          exact hst t (List.mem_of_mem_take (List.mem_reverse.1 ht))
      have := ih _ _ hw' (by
        intro t ht; rcases List.mem_cons.1 ht with rfl | ht
        · exact hob
        · exact hst t (List.mem_of_mem_drop ht)) h
      refine ⟨?_, this.2⟩
      rw [this.1]
      have hsplit : st.reverse = (st.drop (z + 1)).reverse ++ cs := by
        simp only [cs, ← List.reverse_append, List.take_append_drop]
      have hne : cs ≠ [] := by intro h; rw [h] at hcl; simp at hcl
      have hstep : step (OTree.node cs) = -(z : ℤ) := by simp [step, hne, hcl]
      rw [hsplit, postF_append, List.reverse_cons, postF_append]
      simp [postF, post, hstep, postF_append]

theorem run_cond (w : List ℤ) : ∀ (st st' : List OTree), (∀ s ∈ w, Allowed s) →
    1 ≤ st.length → run st w = some st' →
    (∀ q : List ℤ, q <+: w → 0 ≤ (st.length : ℤ) - 1 + q.sum) ∧
      (st'.length : ℤ) = st.length + w.sum := by
  induction w with
  | nil =>
    intro st st' _ hl h; simp [run] at h; subst h
    refine ⟨fun q hq => ?_, by simp⟩
    rw [List.prefix_nil.1 hq]; simp; omega
  | cons x w ih =>
    intro st st' hw hl h
    have hx := hw x (by simp)
    have hw' : ∀ s ∈ w, Allowed s := fun s hs => hw s (by simp [hs])
    by_cases h1 : x = 1
    · subst h1
      rw [run, if_pos rfl] at h
      obtain ⟨hp, hlen⟩ := ih _ _ hw' (by simp) h
      refine ⟨fun q hq => ?_, by simp at hlen ⊢; omega⟩
      rcases List.prefix_cons_iff.1 hq with rfl | ⟨q', rfl, hq'⟩
      · simp; omega
      · have := hp q' hq'; simp at this ⊢; omega
    · obtain ⟨z, hz2, hev, rfl⟩ := allowed_ne_one hx h1
      rw [run, if_neg h1] at h
      have hk : (1 - -(z : ℤ)).toNat = z + 1 := by omega
      rw [hk] at h
      split_ifs at h with hle
      obtain ⟨hp, hlen⟩ := ih _ _ hw' (by simp) h
      have hdl : ((OTree.node (st.take (z + 1)).reverse :: st.drop (z + 1)).length : ℤ) =
          st.length - (z + 1) + 1 := by simp; omega
      rw [hdl] at hp hlen
      refine ⟨fun q hq => ?_, by simp; omega⟩
      rcases List.prefix_cons_iff.1 hq with rfl | ⟨q', rfl, hq'⟩
      · simp; omega
      · have := hp q' hq'; simp at this ⊢; omega

theorem run_some (w : List ℤ) : ∀ (st : List OTree), (∀ s ∈ w, Allowed s) →
    (∀ q : List ℤ, q <+: w → 0 ≤ (st.length : ℤ) - 1 + q.sum) →
    ∃ st', run st w = some st' ∧ (st'.length : ℤ) = st.length + w.sum := by
  induction w with
  | nil => intro st _ _; exact ⟨st, by simp [run]⟩
  | cons x w ih =>
    intro st hw hp
    have hx := hw x (by simp)
    have hw' : ∀ s ∈ w, Allowed s := fun s hs => hw s (by simp [hs])
    by_cases h1 : x = 1
    · subst h1
      obtain ⟨st', h, hlen⟩ := ih (.node [] :: st) hw' (fun q hq => by
        have := hp (1 :: q) (List.cons_prefix_cons.2 ⟨rfl, hq⟩); simp at this ⊢; omega)
      refine ⟨st', by rw [run, if_pos rfl]; exact h, by simp at hlen ⊢; omega⟩
    · obtain ⟨z, hz2, hev, rfl⟩ := allowed_ne_one hx h1
      have h0 := hp [-(z : ℤ)] (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩)
      simp at h0
      have hle : z + 1 ≤ st.length := by omega
      obtain ⟨st', h, hlen⟩ := ih (.node (st.take (z + 1)).reverse :: st.drop (z + 1)) hw'
        (fun q hq => by
          have := hp (-(z : ℤ) :: q) (List.cons_prefix_cons.2 ⟨rfl, hq⟩)
          simp at this ⊢; omega)
      refine ⟨st', ?_, ?_⟩
      · rw [run, if_neg h1, show (1 - -(z : ℤ)).toNat = z + 1 by omega, if_pos hle]; exact h
      · simp at hlen ⊢; omega


theorem post_run (t : OTree) (ht : t.OddBranching) :
    ∃ p, post t = 1 :: p ∧ run [.node []] p = some [t] := by
  have h := run_post t ht [] []
  simp only [List.append_nil] at h
  have hr : run [] (post t) = some [t] := by rw [h]; rfl
  have hal := post_allowed t ht
  rcases hpt : post t with _ | ⟨x, p⟩
  · have := len_post t; rw [hpt] at this; simp at this
  · rw [hpt] at hr hal
    by_cases h1 : x = 1
    · subst h1; refine ⟨p, rfl, ?_⟩; rw [run, if_pos rfl] at hr; exact hr
    · exfalso
      obtain ⟨z, hz2, _, rfl⟩ := allowed_ne_one (hal _ (by simp)) h1
      rw [run, if_neg h1, if_neg (by simp; omega)] at hr
      exact absurd hr (by simp)

def decode (p : List ℤ) : OTree :=
  match run [.node []] p with
  | some [t] => t
  | _ => .node []

theorem decode_spec (p : List ℤ) (hp : IsPath p) :
    run [.node []] p = some [decode p] ∧ post (decode p) = 1 :: p ∧ (decode p).OddBranching := by
  obtain ⟨hs, hpre, hsum⟩ := hp
  obtain ⟨st', h, hlen⟩ := run_some p [.node []] hs (fun q hq => by simpa using hpre q hq)
  rw [hsum] at hlen
  simp at hlen
  obtain ⟨t, rfl⟩ : ∃ t, st' = [t] := by
    rcases st' with _ | ⟨t, _ | ⟨_, _⟩⟩ <;> simp at hlen ⊢
  have hd : decode p = t := by unfold decode; rw [h]
  rw [hd]
  have inv := run_inv p [.node []] [t] hs (by simp [OTree.OddBranching, forestOddBranching]) h
  refine ⟨h, ?_, inv.2 t (by simp)⟩
  have := inv.1
  simp [postF, post, step] at this
  exact this

def equiv (n : ℕ) :
    {t : OTree // t.edges = n - 1 ∧ t.OddBranching} ≃ {p : List ℤ // p.length = n - 1 ∧ IsPath p} where
  toFun t := ⟨(post t.1).tail, by
    obtain ⟨p, hp, hr⟩ := post_run t.1 t.2.2
    rw [hp, List.tail_cons]
    have hl := len_post t.1
    rw [hp, t.2.1] at hl
    have hal := post_allowed t.1 t.2.2
    rw [hp] at hal
    obtain ⟨hpre, hlen⟩ := run_cond p _ _ (fun s hs => hal s (by simp [hs])) (by simp) hr
    refine ⟨by simpa using hl, fun s hs => hal s (by simp [hs]), fun q hq => by simpa using hpre q hq, ?_⟩
    simp at hlen; omega⟩
  invFun p := ⟨decode p.1, by
    obtain ⟨_, hpost, hob⟩ := decode_spec p.1 p.2.2
    refine ⟨?_, hob⟩
    have hl := len_post (decode p.1)
    rw [hpost] at hl
    simp at hl; omega⟩
  left_inv t := by
    obtain ⟨p, hp, hr⟩ := post_run t.1 t.2.2
    apply Subtype.ext
    simp only [hp, List.tail_cons]
    unfold decode; rw [hr]
  right_inv p := by
    apply Subtype.ext
    obtain ⟨_, hpost, _⟩ := decode_spec p.1 p.2.2
    simp only [hpost, List.tail_cons]

end A067955Aux

open A067955Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a067955.main := by
  intro n _
  exact Nat.card_congr (equiv n)
