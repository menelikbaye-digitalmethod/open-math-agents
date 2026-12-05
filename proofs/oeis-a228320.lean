import OMAStatements.S_oeis_a228320
import Mathlib

/-!
Proof of the conjectured Hosoya-Wiener polynomial of the Mycielskian of the cycle C(n), n >= 7
(OEIS A228320).

1. `dist_eq_of_level`: a function that vanishes only at a vertex s, changes by at most one along
   every edge, and has at every other vertex a neighbour one level lower, is the distance from s.
2. `lev` is an explicit candidate for the distance, written with the forward cyclic difference
   `cd` of the indices; `lev_zero`, `lev_lip` and `lev_pred` verify the three properties, so
   `dist_myc` identifies all distances: two cycle vertices at cyclic distance c are at distance
   min(c, 4); a shadow and a cycle vertex are at distance 1, 2, 2 or 3 according to whether their
   cyclic distance is 1, 0, 2 or larger; two shadows are at distance 2; the apex is at distance 1
   from the shadows and 2 from the cycle vertices.
3. `sum_cd` turns a sum over the n vertices of the cycle into a sum over the n cyclic differences,
   `sum_lvv` and `sum_lvu` evaluate those sums, and the three row sums `row_v`, `row_u`, `row_w`
   add up to the stated polynomial.

Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)
-/

namespace OMA.S_oeis_a228320

open SimpleGraph

/-- Forward cyclic difference of two residues below `n`. -/
def cd (n a b : ℕ) : ℕ := if a ≤ b then b - a else b + n - a

lemma fin_sub_val {n : ℕ} (i j : Fin n) : (j - i).val = cd n i.val j.val := by
  have hi := i.isLt
  have hj := j.isLt
  rw [Fin.coe_sub]
  unfold cd
  split_ifs with h
  · have e : n - i.val + j.val = (j.val - i.val) + n := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

lemma cyc_adj {n : ℕ} (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ cd n j.val i.val = 1 ∨ cd n i.val j.val = 1 := by
  rw [cycleGraph_adj', fin_sub_val, fin_sub_val]

lemma myc_adj_vv {α : Type} (G : SimpleGraph α) (i j : α) :
    (mycielskian G).Adj (Sum.inl i) (Sum.inl j) ↔ G.Adj i j := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨fun e => G.ne_of_adj h (Sum.inl.inj e), Or.inl h⟩

lemma myc_adj_vu {α : Type} (G : SimpleGraph α) (i j : α) :
    (mycielskian G).Adj (Sum.inl i) (Sum.inr (Sum.inl j)) ↔ G.Adj i j := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h.elim
    · exact h.symm
  · intro h
    exact ⟨by simp, Or.inr h.symm⟩

lemma myc_adj_uv {α : Type} (G : SimpleGraph α) (i j : α) :
    (mycielskian G).Adj (Sum.inr (Sum.inl i)) (Sum.inl j) ↔ G.Adj i j := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.elim
  · intro h
    exact ⟨by simp, Or.inl h⟩

lemma myc_adj_uw {α : Type} (G : SimpleGraph α) (i : α) :
    (mycielskian G).Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())) :=
  ⟨by simp, Or.inr trivial⟩

lemma myc_adj_wu {α : Type} (G : SimpleGraph α) (i : α) :
    (mycielskian G).Adj (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl i)) :=
  ⟨by simp, Or.inl trivial⟩

lemma myc_not_adj_uu {α : Type} (G : SimpleGraph α) (i j : α) :
    ¬ (mycielskian G).Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) := by
  rintro ⟨_, h | h⟩ <;> exact h

lemma myc_not_adj_vw {α : Type} (G : SimpleGraph α) (i : α) :
    ¬ (mycielskian G).Adj (Sum.inl i) (Sum.inr (Sum.inr ())) := by
  rintro ⟨_, h | h⟩ <;> exact h

lemma myc_not_adj_wv {α : Type} (G : SimpleGraph α) (i : α) :
    ¬ (mycielskian G).Adj (Sum.inr (Sum.inr ())) (Sum.inl i) := by
  rintro ⟨_, h | h⟩ <;> exact h

lemma myc_not_adj_ww {α : Type} (G : SimpleGraph α) :
    ¬ (mycielskian G).Adj (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) := by
  rintro ⟨h, _⟩
  exact h rfl

/-- A level function that vanishes only at `s`, changes by at most one along edges and always has
a neighbour one level down computes the distance from `s`. -/
lemma dist_eq_of_level {W : Type} (G : SimpleGraph W) (s : W) (δ : W → ℕ)
    (h0 : δ s = 0) (hz : ∀ b, δ b = 0 → b = s)
    (hlip : ∀ a b, G.Adj a b → δ b ≤ δ a + 1)
    (hpred : ∀ b, δ b ≠ 0 → ∃ a, G.Adj a b ∧ δ a + 1 = δ b) :
    ∀ b, G.dist s b = δ b := by
  have hwalk : ∀ k b, δ b = k → ∃ p : G.Walk s b, p.length = k := by
    intro k
    induction k with
    | zero =>
      intro b hb
      obtain rfl := hz b hb
      exact ⟨Walk.nil, rfl⟩
    | succ k ih =>
      intro b hb
      obtain ⟨a, hab, ha⟩ := hpred b (by omega)
      obtain ⟨p, hp⟩ := ih a (by omega)
      exact ⟨p.concat hab, by rw [Walk.length_concat, hp]⟩
  have hlow : ∀ a b (p : G.Walk a b), δ b ≤ δ a + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | cons h p ih =>
      have := hlip _ _ h
      simp only [Walk.length_cons]
      omega
  intro b
  obtain ⟨p, hp⟩ := hwalk (δ b) b rfl
  apply le_antisymm
  · exact (dist_le p).trans hp.le
  · obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
    have := hlow s b q
    omega

/-- Distance between two cycle vertices at forward difference `d`. -/
def lvv (n d : ℕ) : ℕ := if d = 0 then 0 else min (min d (n - d)) 4

/-- Distance between a cycle vertex and a shadow vertex at forward difference `d`. -/
def lvu (n d : ℕ) : ℕ :=
  if d = 0 then 2 else if d = 1 ∨ d = n - 1 then 1 else if d = 2 ∨ d = n - 2 then 2 else 3

/-- The distance function of the Mycielskian of the cycle. -/
def lev (n : ℕ) : Fin n ⊕ Fin n ⊕ Unit → Fin n ⊕ Fin n ⊕ Unit → ℕ
  | Sum.inl i, Sum.inl j => lvv n (cd n i.val j.val)
  | Sum.inl i, Sum.inr (Sum.inl j) => lvu n (cd n i.val j.val)
  | Sum.inl _, Sum.inr (Sum.inr _) => 2
  | Sum.inr (Sum.inl i), Sum.inl j => lvu n (cd n i.val j.val)
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => if i.val = j.val then 0 else 2
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 1
  | Sum.inr (Sum.inr _), Sum.inl _ => 2
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => 0

variable {n : ℕ}

/-- The next vertex on the cycle. -/
def nxt (j : Fin n) : Fin n :=
  ⟨if j.val + 1 < n then j.val + 1 else 0, by have := j.isLt; split_ifs <;> first | omega | contradiction⟩

/-- The previous vertex on the cycle. -/
def prv (j : Fin n) : Fin n :=
  ⟨if j.val = 0 then n - 1 else j.val - 1, by have := j.isLt; split_ifs <;> first | omega | contradiction⟩

lemma cd_lt {a b : ℕ} (ha : a < n) (hb : b < n) : cd n a b < n := by
  unfold cd; split_ifs <;> first | omega | contradiction

lemma cd_self (a : ℕ) : cd n a a = 0 := by
  unfold cd; split_ifs <;> first | omega | contradiction

lemma cd_eq_zero {a b : ℕ} (ha : a < n) (hb : b < n) (h : cd n a b = 0) : a = b := by
  unfold cd at h; split_ifs at h <;> first | omega | contradiction

lemma cd_nxt (hn : 7 ≤ n) (a : ℕ) (ha : a < n) (j : Fin n) :
    cd n a (nxt j).val = if cd n a j.val + 1 < n then cd n a j.val + 1 else 0 := by
  have := j.isLt
  simp only [nxt, cd]
  split_ifs <;> first | omega | contradiction

lemma cd_prv (hn : 7 ≤ n) (a : ℕ) (ha : a < n) (j : Fin n) :
    cd n a (prv j).val = if cd n a j.val = 0 then n - 1 else cd n a j.val - 1 := by
  have := j.isLt
  simp only [prv, cd]
  split_ifs <;> first | omega | contradiction

lemma cd_nxt_self (hn : 7 ≤ n) (j : Fin n) : cd n j.val (nxt j).val = 1 := by
  have := j.isLt
  simp only [nxt, cd]
  split_ifs <;> first | omega | contradiction

lemma cd_prv_self (hn : 7 ≤ n) (j : Fin n) : cd n (prv j).val j.val = 1 := by
  have := j.isLt
  simp only [prv, cd]
  split_ifs <;> first | omega | contradiction

lemma cd_rev {a b : ℕ} (ha : a < n) (hb : b < n) (h : cd n a b ≠ 0) :
    cd n b a = n - cd n a b := by
  unfold cd at *; split_ifs at * <;> first | omega | contradiction

/-- `d'` is next to `d` on a cycle of length `n`. -/
def near (n d d' : ℕ) : Prop :=
  d' = d + 1 ∨ d = d' + 1 ∨ (d = 0 ∧ d' + 1 = n) ∨ (d' = 0 ∧ d + 1 = n)

lemma near_of_adj {a j k : ℕ} (ha : a < n) (hj : j < n) (hk : k < n)
    (h : cd n k j = 1 ∨ cd n j k = 1) : near n (cd n a j) (cd n a k) := by
  unfold near cd at *
  split_ifs at * <;> first | omega | contradiction

lemma lvu_pos (n d : ℕ) : 1 ≤ lvu n d := by
  unfold lvu; split_ifs <;> first | omega | contradiction

lemma lvu_le (n d : ℕ) : lvu n d ≤ 3 := by
  unfold lvu; split_ifs <;> first | omega | contradiction

lemma lvv_near (hn : 7 ≤ n) {d d' : ℕ} (hd : d < n) (hd' : d' < n) (h : near n d d') :
    lvv n d' ≤ lvv n d + 1 := by
  unfold near at h; unfold lvv; split_ifs <;> first | omega | contradiction

lemma lvu_near (hn : 7 ≤ n) {d d' : ℕ} (hd : d < n) (hd' : d' < n) (h : near n d d') :
    lvu n d' ≤ lvu n d + 1 := by
  unfold near at h; unfold lvu; split_ifs <;> first | omega | contradiction

lemma lvu_le_lvv (hn : 7 ≤ n) {d d' : ℕ} (hd : d < n) (hd' : d' < n) (h : near n d d') :
    lvu n d' ≤ lvv n d + 1 := by
  unfold near at h; unfold lvu lvv; split_ifs <;> first | omega | contradiction

lemma lvv_le_lvu (hn : 7 ≤ n) {d d' : ℕ} (hd : d < n) (hd' : d' < n) (h : near n d d') :
    lvv n d' ≤ lvu n d + 1 := by
  unfold near at h; unfold lvu lvv; split_ifs <;> first | omega | contradiction

lemma lev_self (s : Fin n ⊕ Fin n ⊕ Unit) : lev n s s = 0 := by
  rcases s with i | i | ⟨⟩
  · show lvv n (cd n i.val i.val) = 0
    rw [cd_self]; rfl
  · show (if i.val = i.val then 0 else 2) = 0
    simp
  · rfl

lemma lev_zero (hn : 7 ≤ n) (s b : Fin n ⊕ Fin n ⊕ Unit) (h : lev n s b = 0) : b = s := by
  rcases s with i | i | ⟨⟩ <;> rcases b with j | j | ⟨⟩
  · have h' : lvv n (cd n i.val j.val) = 0 := h
    have hd := cd_lt i.isLt j.isLt
    have h0 : cd n i.val j.val = 0 := by
      unfold lvv at h'; split_ifs at h' <;> first | omega | contradiction
    have := cd_eq_zero i.isLt j.isLt h0
    exact congrArg Sum.inl (Fin.ext this.symm)
  · have h' : lvu n (cd n i.val j.val) = 0 := h
    have := lvu_pos n (cd n i.val j.val); omega
  · have h' : (2 : ℕ) = 0 := h
    omega
  · have h' : lvu n (cd n i.val j.val) = 0 := h
    have := lvu_pos n (cd n i.val j.val); omega
  · have h' : (if i.val = j.val then 0 else 2) = 0 := h
    have : i.val = j.val := by split_ifs at h' <;> first | omega | contradiction
    exact congrArg (fun x => Sum.inr (Sum.inl x)) (Fin.ext this.symm)
  · have h' : (1 : ℕ) = 0 := h
    omega
  · have h' : (2 : ℕ) = 0 := h
    omega
  · have h' : (1 : ℕ) = 0 := h
    omega
  · rfl

lemma lev_lip (hn : 7 ≤ n) (s a b : Fin n ⊕ Fin n ⊕ Unit)
    (h : (mycielskian (cycleGraph n)).Adj a b) : lev n s b ≤ lev n s a + 1 := by
  rcases a with j | j | ⟨⟩ <;> rcases b with k | k | ⟨⟩
  · rw [myc_adj_vv, cyc_adj] at h
    rcases s with i | i | ⟨⟩
    · exact lvv_near hn (cd_lt i.isLt j.isLt) (cd_lt i.isLt k.isLt)
        (near_of_adj i.isLt j.isLt k.isLt h)
    · exact lvu_near hn (cd_lt i.isLt j.isLt) (cd_lt i.isLt k.isLt)
        (near_of_adj i.isLt j.isLt k.isLt h)
    · show 2 ≤ 2 + 1
      omega
  · rw [myc_adj_vu, cyc_adj] at h
    rcases s with i | i | ⟨⟩
    · exact lvu_le_lvv hn (cd_lt i.isLt j.isLt) (cd_lt i.isLt k.isLt)
        (near_of_adj i.isLt j.isLt k.isLt h)
    · show (if i.val = k.val then 0 else 2) ≤ lvu n (cd n i.val j.val) + 1
      have := lvu_pos n (cd n i.val j.val)
      split_ifs <;> first | omega | contradiction
    · show 1 ≤ 2 + 1
      omega
  · exact absurd h (myc_not_adj_vw _ _)
  · rw [myc_adj_uv, cyc_adj] at h
    rcases s with i | i | ⟨⟩
    · exact lvv_le_lvu hn (cd_lt i.isLt j.isLt) (cd_lt i.isLt k.isLt)
        (near_of_adj i.isLt j.isLt k.isLt h)
    · show lvu n (cd n i.val k.val) ≤ (if i.val = j.val then 0 else 2) + 1
      have hi := i.isLt
      have hj := j.isLt
      have hk := k.isLt
      have := lvu_le n (cd n i.val k.val)
      split_ifs with hij
      · rw [hij]
        unfold lvu cd at *
        split_ifs at * <;> first | omega | contradiction
      · omega
    · show 2 ≤ 1 + 1
      omega
  · exact absurd h (myc_not_adj_uu _ _ _)
  · rcases s with i | i | ⟨⟩
    · show 2 ≤ lvu n (cd n i.val j.val) + 1
      have := lvu_pos n (cd n i.val j.val)
      omega
    · show 1 ≤ (if i.val = j.val then 0 else 2) + 1
      split_ifs <;> first | omega | contradiction
    · show 0 ≤ 1 + 1
      omega
  · exact absurd h (myc_not_adj_wv _ _)
  · rcases s with i | i | ⟨⟩
    · show lvu n (cd n i.val k.val) ≤ 2 + 1
      have := lvu_le n (cd n i.val k.val)
      omega
    · show (if i.val = k.val then 0 else 2) ≤ 1 + 1
      split_ifs <;> first | omega | contradiction
    · show 1 ≤ 0 + 1
      omega
  · exact absurd h (myc_not_adj_ww _)

lemma cyc_adj_nxt (hn : 7 ≤ n) (j : Fin n) : (cycleGraph n).Adj (nxt j) j := by
  rw [cyc_adj]; left; exact cd_nxt_self hn j

lemma cyc_adj_prv (hn : 7 ≤ n) (j : Fin n) : (cycleGraph n).Adj (prv j) j := by
  rw [cyc_adj]; right; exact cd_prv_self hn j

lemma lev_pred (hn : 7 ≤ n) (s b : Fin n ⊕ Fin n ⊕ Unit) (h : lev n s b ≠ 0) :
    ∃ a, (mycielskian (cycleGraph n)).Adj a b ∧ lev n s a + 1 = lev n s b := by
  rcases s with i | i | ⟨⟩ <;> rcases b with j | j | ⟨⟩
  · -- from a cycle vertex to a cycle vertex
    have h' : lvv n (cd n i.val j.val) ≠ 0 := h
    have hd := cd_lt i.isLt j.isLt
    by_cases h1 : cd n i.val j.val ≤ 3
    · refine ⟨Sum.inl (prv j), (myc_adj_vv _ _ _).mpr (cyc_adj_prv hn j), ?_⟩
      show lvv n (cd n i.val (prv j).val) + 1 = lvv n (cd n i.val j.val)
      rw [cd_prv hn _ i.isLt j]
      generalize cd n i.val j.val = d at *
      unfold lvv at *
      split_ifs at * <;> first | omega | contradiction
    · by_cases h2 : n - cd n i.val j.val ≤ 3
      · refine ⟨Sum.inl (nxt j), (myc_adj_vv _ _ _).mpr (cyc_adj_nxt hn j), ?_⟩
        show lvv n (cd n i.val (nxt j).val) + 1 = lvv n (cd n i.val j.val)
        rw [cd_nxt hn _ i.isLt j]
        generalize cd n i.val j.val = d at *
        unfold lvv at *
        split_ifs at * <;> first | omega | contradiction
      · refine ⟨Sum.inr (Sum.inl (nxt j)), (myc_adj_uv _ _ _).mpr (cyc_adj_nxt hn j), ?_⟩
        show lvu n (cd n i.val (nxt j).val) + 1 = lvv n (cd n i.val j.val)
        rw [cd_nxt hn _ i.isLt j]
        generalize cd n i.val j.val = d at *
        unfold lvv lvu at *
        split_ifs at * <;> first | omega | contradiction
  · -- from a cycle vertex to a shadow vertex
    have hd := cd_lt i.isLt j.isLt
    by_cases h0 : cd n i.val j.val = 0
    · have hij : i.val = j.val := cd_eq_zero i.isLt j.isLt h0
      refine ⟨Sum.inl (nxt i), (myc_adj_vu _ _ _).mpr ?_, ?_⟩
      · rw [cyc_adj]; left; rw [← hij]; exact cd_nxt_self hn i
      · show lvv n (cd n i.val (nxt i).val) + 1 = lvu n (cd n i.val j.val)
        rw [cd_nxt_self hn i, h0]
        unfold lvv lvu; split_ifs <;> first | omega | contradiction
    · by_cases h1 : cd n i.val j.val = 1 ∨ cd n i.val j.val = n - 1
      · refine ⟨Sum.inl i, (myc_adj_vu _ _ _).mpr ?_, ?_⟩
        · rw [cyc_adj]
          have hr := cd_rev i.isLt j.isLt h0
          rcases h1 with h1 | h1
          · right; exact h1
          · left; rw [hr, h1]; omega
        · show lvv n (cd n i.val i.val) + 1 = lvu n (cd n i.val j.val)
          rw [cd_self]
          generalize cd n i.val j.val = d at *
          unfold lvv lvu; split_ifs <;> first | omega | contradiction
      · by_cases h2 : cd n i.val j.val = 2
        · refine ⟨Sum.inl (prv j), (myc_adj_vu _ _ _).mpr (cyc_adj_prv hn j), ?_⟩
          show lvv n (cd n i.val (prv j).val) + 1 = lvu n (cd n i.val j.val)
          rw [cd_prv hn _ i.isLt j]
          generalize cd n i.val j.val = d at *
          unfold lvv lvu; split_ifs <;> first | omega | contradiction
        · by_cases h3 : cd n i.val j.val = n - 2
          · refine ⟨Sum.inl (nxt j), (myc_adj_vu _ _ _).mpr (cyc_adj_nxt hn j), ?_⟩
            show lvv n (cd n i.val (nxt j).val) + 1 = lvu n (cd n i.val j.val)
            rw [cd_nxt hn _ i.isLt j]
            generalize cd n i.val j.val = d at *
            unfold lvv lvu; split_ifs <;> first | omega | contradiction
          · refine ⟨Sum.inr (Sum.inr ()), myc_adj_wu _ _, ?_⟩
            show 2 + 1 = lvu n (cd n i.val j.val)
            generalize cd n i.val j.val = d at *
            unfold lvu; split_ifs <;> first | omega | contradiction
  · -- from a cycle vertex to the apex
    refine ⟨Sum.inr (Sum.inl (nxt i)), myc_adj_uw _ _, ?_⟩
    show lvu n (cd n i.val (nxt i).val) + 1 = 2
    rw [cd_nxt_self hn i]
    unfold lvu; split_ifs <;> first | omega | contradiction
  · -- from a shadow vertex to a cycle vertex
    have hd := cd_lt i.isLt j.isLt
    by_cases h0 : cd n i.val j.val = 0
    · have hij : i.val = j.val := cd_eq_zero i.isLt j.isLt h0
      refine ⟨Sum.inl (nxt i), (myc_adj_vv _ _ _).mpr ?_, ?_⟩
      · rw [cyc_adj]; left; rw [← hij]; exact cd_nxt_self hn i
      · show lvu n (cd n i.val (nxt i).val) + 1 = lvu n (cd n i.val j.val)
        rw [cd_nxt_self hn i, h0]
        unfold lvu; split_ifs <;> first | omega | contradiction
    · by_cases h1 : cd n i.val j.val = 1 ∨ cd n i.val j.val = n - 1
      · refine ⟨Sum.inr (Sum.inl i), (myc_adj_uv _ _ _).mpr ?_, ?_⟩
        · rw [cyc_adj]
          have hr := cd_rev i.isLt j.isLt h0
          rcases h1 with h1 | h1
          · right; exact h1
          · left; rw [hr, h1]; omega
        · show (if i.val = i.val then 0 else 2) + 1 = lvu n (cd n i.val j.val)
          rw [if_pos rfl]
          generalize cd n i.val j.val = d at *
          unfold lvu; split_ifs <;> first | omega | contradiction
      · by_cases h2 : cd n i.val j.val = 2
        · refine ⟨Sum.inl (prv j), (myc_adj_vv _ _ _).mpr (cyc_adj_prv hn j), ?_⟩
          show lvu n (cd n i.val (prv j).val) + 1 = lvu n (cd n i.val j.val)
          rw [cd_prv hn _ i.isLt j]
          generalize cd n i.val j.val = d at *
          unfold lvu; split_ifs <;> first | omega | contradiction
        · by_cases h3 : cd n i.val j.val = n - 2
          · refine ⟨Sum.inl (nxt j), (myc_adj_vv _ _ _).mpr (cyc_adj_nxt hn j), ?_⟩
            show lvu n (cd n i.val (nxt j).val) + 1 = lvu n (cd n i.val j.val)
            rw [cd_nxt hn _ i.isLt j]
            generalize cd n i.val j.val = d at *
            unfold lvu; split_ifs <;> first | omega | contradiction
          · refine ⟨Sum.inr (Sum.inl (nxt j)), (myc_adj_uv _ _ _).mpr (cyc_adj_nxt hn j), ?_⟩
            show (if i.val = (nxt j).val then 0 else 2) + 1 = lvu n (cd n i.val j.val)
            have hne : i.val ≠ (nxt j).val := by
              intro e
              have hc := cd_nxt hn i.val i.isLt j
              rw [← e, cd_self] at hc
              split_ifs at hc <;> first | omega | contradiction
            rw [if_neg hne]
            generalize cd n i.val j.val = d at *
            unfold lvu; split_ifs <;> first | omega | contradiction
  · -- from a shadow vertex to a shadow vertex
    have h' : (if i.val = j.val then 0 else 2) ≠ 0 := h
    refine ⟨Sum.inr (Sum.inr ()), myc_adj_wu _ _, ?_⟩
    show 1 + 1 = (if i.val = j.val then 0 else 2)
    split_ifs at h' ⊢ <;> first | omega | contradiction
  · -- from a shadow vertex to the apex
    refine ⟨Sum.inr (Sum.inl i), myc_adj_uw _ _, ?_⟩
    show (if i.val = i.val then 0 else 2) + 1 = 1
    simp
  · -- from the apex to a cycle vertex
    exact ⟨Sum.inr (Sum.inl (nxt j)), (myc_adj_uv _ _ _).mpr (cyc_adj_nxt hn j), rfl⟩
  · -- from the apex to a shadow vertex
    exact ⟨Sum.inr (Sum.inr ()), myc_adj_wu _ _, rfl⟩
  · exact absurd rfl h

/-- The distances in the Mycielskian of the cycle `C(n)`, `n ≥ 7`. -/
lemma dist_myc (hn : 7 ≤ n) (s b : Fin n ⊕ Fin n ⊕ Unit) :
    (mycielskian (cycleGraph n)).dist s b = lev n s b :=
  dist_eq_of_level _ s (lev n s) (lev_self s) (lev_zero hn s) (lev_lip hn s) (lev_pred hn s) b

open Polynomial

lemma cd_inj (i : Fin n) :
    Function.Injective (fun j : Fin n => (⟨cd n i.val j.val, cd_lt i.isLt j.isLt⟩ : Fin n)) := by
  intro j k h
  have h' : cd n i.val j.val = cd n i.val k.val := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  apply Fin.ext
  unfold cd at h'
  split_ifs at h' <;> first | omega | contradiction

lemma sum_cd (i : Fin n) (G : ℕ → ℚ[X]) :
    ∑ j : Fin n, G (cd n i.val j.val) = ∑ d ∈ Finset.range n, G d := by
  have hb := Finite.injective_iff_bijective.mp (cd_inj i)
  rw [← Fin.sum_univ_eq_sum_range]
  exact hb.sum_comp (fun d : Fin n => G d.val)

lemma sum_lvv (hn : 7 ≤ n) :
    ∑ d ∈ Finset.range n, (X : ℚ[X]) ^ lvv n d
      = 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + ((n : ℚ[X]) - 7) * X ^ 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have h : ∑ d ∈ Finset.range (m + 7), (X : ℚ[X]) ^ lvv (m + 7) d
      = ∑ x ∈ Finset.range 4, X ^ lvv (m + 7) x
        + ∑ x ∈ Finset.range (m + 3), X ^ lvv (m + 7) (4 + x) := by
    have := Finset.sum_range_add (fun d => (X : ℚ[X]) ^ lvv (m + 7) d) 4 (m + 3)
    rw [show 4 + (m + 3) = m + 7 by omega] at this
    exact this
  have hmid : ∀ x ∈ Finset.range m, (X : ℚ[X]) ^ lvv (m + 7) (4 + x) = X ^ 4 := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have : lvv (m + 7) (4 + x) = 4 := by
      unfold lvv; split_ifs <;> first | omega | contradiction
    rw [this]
  have v0 : lvv (m + 7) 0 = 0 := by
    unfold lvv; split_ifs <;> first | omega | contradiction
  have v1 : lvv (m + 7) 1 = 1 := by
    unfold lvv; split_ifs <;> first | omega | contradiction
  have v2 : lvv (m + 7) 2 = 2 := by
    unfold lvv; split_ifs <;> first | omega | contradiction
  have v3 : lvv (m + 7) 3 = 3 := by
    unfold lvv; split_ifs <;> first | omega | contradiction
  have w0 : lvv (m + 7) (4 + m) = 3 := by
    unfold lvv; split_ifs <;> first | omega | contradiction
  have w1 : lvv (m + 7) (4 + (m + 1)) = 2 := by
    unfold lvv; split_ifs <;> first | omega | contradiction
  have w2 : lvv (m + 7) (4 + (m + 2)) = 1 := by
    unfold lvv; split_ifs <;> first | omega | contradiction
  have hA : ∑ x ∈ Finset.range 4, (X : ℚ[X]) ^ lvv (m + 7) x = 1 + X + X ^ 2 + X ^ 3 := by
    simp [Finset.sum_range_succ, v0, v1, v2, v3]
  have hB : ∑ x ∈ Finset.range (m + 3), (X : ℚ[X]) ^ lvv (m + 7) (4 + x)
      = (m : ℚ[X]) * X ^ 4 + X ^ 3 + X ^ 2 + X := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_congr rfl hmid, Finset.sum_const, Finset.card_range, w0, w1, w2, nsmul_eq_mul]
    ring
  rw [h, hA, hB]
  push_cast
  ring

lemma sum_lvu (hn : 7 ≤ n) :
    ∑ d ∈ Finset.range n, (X : ℚ[X]) ^ lvu n d
      = 2 * X + 3 * X ^ 2 + ((n : ℚ[X]) - 5) * X ^ 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have h : ∑ d ∈ Finset.range (m + 7), (X : ℚ[X]) ^ lvu (m + 7) d
      = ∑ x ∈ Finset.range 4, X ^ lvu (m + 7) x
        + ∑ x ∈ Finset.range (m + 3), X ^ lvu (m + 7) (4 + x) := by
    have := Finset.sum_range_add (fun d => (X : ℚ[X]) ^ lvu (m + 7) d) 4 (m + 3)
    rw [show 4 + (m + 3) = m + 7 by omega] at this
    exact this
  have hmid : ∀ x ∈ Finset.range m, (X : ℚ[X]) ^ lvu (m + 7) (4 + x) = X ^ 3 := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have : lvu (m + 7) (4 + x) = 3 := by
      unfold lvu; split_ifs <;> first | omega | contradiction
    rw [this]
  have v0 : lvu (m + 7) 0 = 2 := by
    unfold lvu; split_ifs <;> first | omega | contradiction
  have v1 : lvu (m + 7) 1 = 1 := by
    unfold lvu; split_ifs <;> first | omega | contradiction
  have v2 : lvu (m + 7) 2 = 2 := by
    unfold lvu; split_ifs <;> first | omega | contradiction
  have v3 : lvu (m + 7) 3 = 3 := by
    unfold lvu; split_ifs <;> first | omega | contradiction
  have w0 : lvu (m + 7) (4 + m) = 3 := by
    unfold lvu; split_ifs <;> first | omega | contradiction
  have w1 : lvu (m + 7) (4 + (m + 1)) = 2 := by
    unfold lvu; split_ifs <;> first | omega | contradiction
  have w2 : lvu (m + 7) (4 + (m + 2)) = 1 := by
    unfold lvu; split_ifs <;> first | omega | contradiction
  have hA : ∑ x ∈ Finset.range 4, (X : ℚ[X]) ^ lvu (m + 7) x = X ^ 2 + X + X ^ 2 + X ^ 3 := by
    simp [Finset.sum_range_succ, v0, v1, v2, v3]
  have hB : ∑ x ∈ Finset.range (m + 3), (X : ℚ[X]) ^ lvu (m + 7) (4 + x)
      = (m : ℚ[X]) * X ^ 3 + X ^ 3 + X ^ 2 + X := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_congr rfl hmid, Finset.sum_const, Finset.card_range, w0, w1, w2, nsmul_eq_mul]
    ring
  rw [h, hA, hB]
  push_cast
  ring

lemma row_v (hn : 7 ≤ n) (i : Fin n) :
    ∑ y : Fin n ⊕ Fin n ⊕ Unit, (X : ℚ[X]) ^ lev n (Sum.inl i) y
      = (1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + ((n : ℚ[X]) - 7) * X ^ 4)
        + ((2 * X + 3 * X ^ 2 + ((n : ℚ[X]) - 5) * X ^ 3) + X ^ 2) := by
  have h1 : ∑ j : Fin n, (X : ℚ[X]) ^ lev n (Sum.inl i) (Sum.inl j)
      = ∑ d ∈ Finset.range n, X ^ lvv n d := sum_cd i (fun d => X ^ lvv n d)
  have h2 : ∑ j : Fin n, (X : ℚ[X]) ^ lev n (Sum.inl i) (Sum.inr (Sum.inl j))
      = ∑ d ∈ Finset.range n, X ^ lvu n d := sum_cd i (fun d => X ^ lvu n d)
  have h3 : ∑ u : Unit, (X : ℚ[X]) ^ lev n (Sum.inl i) (Sum.inr (Sum.inr u)) = X ^ 2 := by
    rw [Fintype.sum_unique]; rfl
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, h1, h2, h3, sum_lvv hn, sum_lvu hn]

lemma row_u (hn : 7 ≤ n) (i : Fin n) :
    ∑ y : Fin n ⊕ Fin n ⊕ Unit, (X : ℚ[X]) ^ lev n (Sum.inr (Sum.inl i)) y
      = (2 * X + 3 * X ^ 2 + ((n : ℚ[X]) - 5) * X ^ 3)
        + ((1 + ((n : ℚ[X]) - 1) * X ^ 2) + X) := by
  have h1 : ∑ j : Fin n, (X : ℚ[X]) ^ lev n (Sum.inr (Sum.inl i)) (Sum.inl j)
      = ∑ d ∈ Finset.range n, X ^ lvu n d := sum_cd i (fun d => X ^ lvu n d)
  have hpt : ∀ j : Fin n, (X : ℚ[X]) ^ lev n (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j))
      = X ^ 2 + (if j = i then 1 - X ^ 2 else 0) := by
    intro j
    show (X : ℚ[X]) ^ (if i.val = j.val then 0 else 2) = X ^ 2 + (if j = i then 1 - X ^ 2 else 0)
    by_cases hji : j = i
    · subst hji; simp
    · have hne : i.val ≠ j.val := fun e => hji (Fin.ext e.symm)
      simp [hne, hji]
  have h2 : ∑ j : Fin n, (X : ℚ[X]) ^ lev n (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j))
      = 1 + ((n : ℚ[X]) - 1) * X ^ 2 := by
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, nsmul_eq_mul]
    ring
  have h3 : ∑ u : Unit, (X : ℚ[X]) ^ lev n (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr u)) = X := by
    rw [Fintype.sum_unique]
    show (X : ℚ[X]) ^ 1 = X
    rw [pow_one]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, h1, h2, h3, sum_lvu hn]

lemma row_w (u : Unit) :
    ∑ y : Fin n ⊕ Fin n ⊕ Unit, (X : ℚ[X]) ^ lev n (Sum.inr (Sum.inr u)) y
      = (n : ℚ[X]) * X ^ 2 + ((n : ℚ[X]) * X + 1) := by
  have h1 : ∑ j : Fin n, (X : ℚ[X]) ^ lev n (Sum.inr (Sum.inr u)) (Sum.inl j)
      = ∑ _j : Fin n, X ^ 2 := rfl
  have h2 : ∑ j : Fin n, (X : ℚ[X]) ^ lev n (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inl j))
      = ∑ _j : Fin n, X ^ 1 := rfl
  have h3 : ∑ v : Unit, (X : ℚ[X]) ^ lev n (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inr v)) = 1 := by
    rw [Fintype.sum_unique]
    show (X : ℚ[X]) ^ 0 = 1
    rw [pow_zero]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, h1, h2, h3, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, pow_one]

end OMA.S_oeis_a228320

open OMA.S_oeis_a228320 Polynomial SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_oeis_a228320.main := by
  intro n hn
  have hrow : ∀ x : Fin n ⊕ Fin n ⊕ Unit,
      ∑ y ∈ Finset.univ.erase x, (X : ℚ[X]) ^ (mycielskian (cycleGraph n)).dist x y
        = ∑ y, (X : ℚ[X]) ^ lev n x y - 1 := by
    intro x
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ x)]
    simp only [dist_myc hn, lev_self, pow_zero]
  have hc : (C (2⁻¹ : ℚ) : ℚ[X]) * 2 = 1 := by
    rw [← map_ofNat C 2, ← C_mul]
    norm_num
  unfold hosoyaWiener
  rw [Finset.sum_congr rfl (fun x _ => hrow x), Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [row_v hn, row_u hn, row_w, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_unit, one_smul, nsmul_eq_mul, div_eq_mul_inv, one_mul, map_mul, map_add, map_sub,
    map_natCast, map_ofNat]
  linear_combination (4 * (n : ℚ[X]) * X + (n : ℚ[X]) * ((n : ℚ[X]) - 4) * X ^ 3) * hc
