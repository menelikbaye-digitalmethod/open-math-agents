import OMAStatements.S_oeis_a346401

/-!
# The (3,2) pebbling game on complete graphs

Both least-total conjectures in OEIS A346401 are due to Barker, DeStefano,
Fiorini, Gohn, Miller, Roeder and Wong. Fiorini, Lind, Woldar and Wong
used predecessor analysis for the ordinary (2,1) game.
Here a nine-pattern classification of every odd-total previous-player win
is checked by two rounds of moves. Deleting pairs of surplus low piles
preserves the test. A two-step predecessor of a listed shape has one of 99
high-pile patterns. Each finite local check is reduced in the Lean kernel.

Source: https://oeis.org/A346401
-/

namespace Pebble
open OMA.S_oeis_a346401

def piles {n : ℕ} (c : Fin n → ℕ) : Multiset ℕ :=
  (Finset.univ : Finset (Fin n)).val.map c

@[simp] theorem piles_sum {n : ℕ} (c : Fin n → ℕ) : (piles c).sum = ∑ i, c i :=
  (Finset.sum_eq_multiset_sum _ _).symm

@[simp] theorem piles_card {n : ℕ} (c : Fin n → ℕ) : (piles c).card = n := by
  simp [piles]

def PileMove (s t : Multiset ℕ) : Prop :=
  ∃ a b r, 3 ≤ a ∧ s = a ::ₘ b ::ₘ r ∧ t = (a-3) ::ₘ (b+2) ::ₘ r

theorem PileMove.weight {s t} (h : PileMove s t) : t.sum + 1 = s.sum := by
  obtain ⟨a,b,r,ha,rfl,rfl⟩ := h
  simp only [Multiset.sum_cons]
  omega

abbrev moveOut {n : ℕ} (c : Fin n → ℕ) (i j : Fin n) : Fin n → ℕ :=
  Function.update (Function.update c i (c i-3)) j (c j+2)

private theorem decompose {n : ℕ} (c : Fin n → ℕ) {i j : Fin n} (h : i ≠ j) :
    let u := (Finset.univ : Finset (Fin n)).val
    let r := ((u.erase i).erase j).map c
    piles c = c i ::ₘ c j ::ₘ r ∧
    piles (moveOut c i j) = (c i - 3) ::ₘ (c j + 2) ::ₘ r := by
  let u := (Finset.univ : Finset (Fin n)).val
  have hi : i ∈ u := by simp [u]
  have hj : j ∈ u.erase i := (Multiset.mem_erase_of_ne h.symm).mpr (by simp [u])
  have hu : u = i ::ₘ j ::ₘ (u.erase i).erase j := by
    rw [Multiset.cons_erase hj, Multiset.cons_erase hi]
  have hm : ((u.erase i).erase j).map (moveOut c i j) = ((u.erase i).erase j).map c := by
    apply Multiset.map_congr rfl
    intro k hk
    have hki : k ≠ i := by
      rintro rfl
      exact (Finset.univ.nodup.notMem_erase) (Multiset.mem_of_mem_erase hk)
    have hkj : k ≠ j := by
      rintro rfl
      exact (Finset.univ.nodup.erase i).notMem_erase hk
    simp [moveOut, Function.update_of_ne, hki, hkj]
  change u.map c = _ ∧ u.map (moveOut c i j) = _
  constructor
  · conv_lhs => rw [hu]
    simp [u]
  · conv_lhs => rw [hu]
    simp [moveOut, h, hm, u]

theorem source_move {n : ℕ} {c d : Fin n → ℕ} (h : Move ⊤ c d) :
    PileMove (piles c) (piles d) := by
  obtain ⟨i,j,hij,hi,rfl⟩ := h
  exact ⟨c i,c j,_,hi,(decompose c ((SimpleGraph.top_adj ..).mp hij)).1,
    (decompose c ((SimpleGraph.top_adj ..).mp hij)).2⟩

theorem realize_move {n : ℕ} (c : Fin n → ℕ) {t : Multiset ℕ} (h : PileMove (piles c) t) :
    ∃ d, Move ⊤ c d ∧ piles d = t := by
  obtain ⟨a,b,r,ha,hs,rfl⟩ := h
  let u := (Finset.univ : Finset (Fin n)).val
  change u.map c = _ at hs
  have ha' : a ∈ u.map c := by rw [hs]; simp
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ha'
  have htail : (u.erase i).map c = b ::ₘ r := by
    apply (Multiset.cons_inj_right (c i)).mp
    rw [← Multiset.map_cons, Multiset.cons_erase hi, hs]
  have hb : b ∈ (u.erase i).map c := by rw [htail]; simp
  obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hb
  have hij : i ≠ j := by
    rintro rfl
    exact Finset.univ.nodup.notMem_erase hj
  obtain ⟨hs',ht'⟩ := decompose c hij
  have hr := (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp (hs'.symm.trans hs))
  exact ⟨moveOut c i j,⟨i,j,(SimpleGraph.top_adj ..).mpr hij,ha,rfl⟩,ht'.trans (by rw [hr])⟩


theorem move_weight {n : ℕ} {c d : Fin n → ℕ} (h : Move ⊤ c d) :
    (piles d).sum + 1 = (piles c).sum := (source_move h).weight

theorem source_prev_iff {n : ℕ} (c : Fin n → ℕ) :
    Wins ⊤ false c ↔ ¬ NextWins ⊤ c := by
  constructor
  · intro hp hn
    cases hp with
    | prev _ alln =>
      cases hn with
      | next _ d hm hd =>
        exact (source_prev_iff d).mp hd (alln d hm)
  · intro hn
    apply Wins.prev
    intro d hm
    by_contra hd
    exact hn (Wins.next _ _ hm ((source_prev_iff d).mpr hd))
termination_by (piles c).sum
decreasing_by all_goals subst_vars; exact Nat.lt_of_succ_le (move_weight (by assumption)).le

theorem source_next_iff {n : ℕ} (c : Fin n → ℕ) :
    NextWins ⊤ c ↔ ∃ d, Move ⊤ c d ∧ ¬NextWins ⊤ d := by
  constructor
  · rintro ⟨_,d,hm,hd⟩
    exact ⟨d,hm,(source_prev_iff _).mp hd⟩
  · rintro ⟨d,hm,hd⟩
    exact Wins.next _ _ hm ((source_prev_iff _).mpr hd)

def TwoPlyFixed (Q : Multiset ℕ → Prop) : Prop :=
  ∀ s, 6 ≤ s.card → Odd s.sum →
    (Q s ↔ ∀ p, PileMove s p → ∃ t, PileMove p t ∧ Q t)

theorem odd_classification {Q : Multiset ℕ → Prop} (hQ : TwoPlyFixed Q)
    {n : ℕ} (hn : 6 ≤ n) (c : Fin n → ℕ) (ho : Odd (piles c).sum) :
    Q (piles c) ↔ ¬NextWins ⊤ c := by
  rw [hQ _ (by simpa using hn) ho]
  constructor
  · intro hf hw
    obtain ⟨d,hd,hnw⟩ := (source_next_iff _).mp hw
    obtain ⟨t,ht,hQt⟩ := hf _ (source_move hd)
    obtain ⟨e,he,rfl⟩ := realize_move d ht
    have we := move_weight he
    have wd := move_weight hd
    have hoe : Odd (piles e).sum := by rw [Nat.odd_iff] at ho ⊢; omega
    exact hnw ((source_next_iff _).mpr ⟨e,he,(odd_classification hQ hn e hoe).mp hQt⟩)
  · intro h p hp
    obtain ⟨d,hd,rfl⟩ := realize_move c hp
    have hw : NextWins ⊤ d := by
      by_contra hnd
      exact h ((source_next_iff _).mpr ⟨d,hd,hnd⟩)
    obtain ⟨e,he,hne⟩ := (source_next_iff _).mp hw
    have we := move_weight he
    have wd := move_weight hd
    have hoe : Odd (piles e).sum := by rw [Nat.odd_iff] at ho ⊢; omega
    exact ⟨_,source_move he,(odd_classification hQ hn e hoe).mpr hne⟩
termination_by (piles c).sum
decreasing_by all_goals omega

end Pebble

namespace Pebble
open OMA.S_oeis_a346401

theorem realize_piles {n : ℕ} (s : Multiset ℕ) (hc : s.card = n) :
    ∃ c : Fin n → ℕ, piles c = s := by
  have hh : s.toList.length = n := (Multiset.length_toList _).trans hc
  clear hc
  subst n
  refine ⟨s.toList.get,?_⟩
  unfold piles
  rw [← List.toFinset_finRange, List.toFinset_val, List.dedup_eq_self.mpr (List.nodup_finRange _),
    Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get, Multiset.coe_toList]

theorem low_total {n t : ℕ} (ht : t ≤ 2*n) : t ∉ allNextWins n := by
  let s := Multiset.replicate (t/2) 2 + Multiset.replicate (t%2) 1 +
    Multiset.replicate (n-(t/2+t%2)) 0
  have hc : s.card = n := by simp [s]; omega
  have hw : s.sum = t := by simp [s]; omega
  obtain ⟨c,hc'⟩ := realize_piles s hc
  intro hall
  obtain ⟨d,hd,-⟩ := (source_next_iff _).mp (hall c (by rw [← piles_sum, hc', hw]))
  obtain ⟨i,j,_,hi,_⟩ := hd
  have hm : c i ∈ s := by rw [← hc']; exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
  simp only [s, Multiset.mem_add, Multiset.mem_replicate] at hm
  omega

private theorem above_moves {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℕ)
    (hc : 2*n < (piles c).sum) : ∃ d, Move ⊤ c d := by
  have h : ∃ i, 3 ≤ c i := by
    by_contra! hh
    have hi := Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin n => 2) (fun i _ => Nat.le_of_lt_succ (hh i))
    simp at hi
    rw [piles_sum] at hc
    omega
  obtain ⟨i,hi⟩ := h
  let := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j,hj⟩ := exists_ne i
  exact ⟨_,i,j,(SimpleGraph.top_adj ..).mpr hj.symm,hi,rfl⟩

private theorem next_layer_loses {n t : ℕ} (ht : t ∈ allNextWins n)
    (c : Fin n → ℕ) (hc : (piles c).sum = t+1) : ¬NextWins ⊤ c := by
  intro h
  obtain ⟨d,hd,hnd⟩ := (source_next_iff _).mp h
  have := move_weight hd
  exact hnd (ht d (by rw [← piles_sum]; omega))

private theorem propagate {n t : ℕ} (hn : 2 ≤ n) (hw : 2*n < t)
    (ht : t ∈ allNextWins n) (k : ℕ) : t+2*k ∈ allNextWins n := by
  induction k with
  | zero => simpa using ht
  | succ k ih =>
    intro c hc
    rw [← piles_sum] at hc
    obtain ⟨d,hd⟩ := above_moves hn c (by omega)
    have wd := move_weight hd
    exact (source_next_iff _).mpr ⟨d,hd,next_layer_loses ih d (by omega)⟩

theorem threshold {Q : Multiset ℕ → Prop} (hQ : TwoPlyFixed Q)
    {n B : ℕ} (hn : 6 ≤ n) (hB : Odd B) (_hBn : 2*n+2 < B)
    (hub : ∀ s : Multiset ℕ, s.card = n → Odd s.sum → Q s → s.sum ≤ B-2)
    (hwit : ∃ s : Multiset ℕ, s.card = n ∧ s.sum = B-2 ∧ Q s) :
    IsLeast (allNextWins n) B := by
  have hBmod := Nat.odd_iff.mp hB
  have hall : B ∈ allNextWins n := by
    intro c hc
    rw [← piles_sum] at hc
    by_contra hl
    have hQ' := (odd_classification hQ hn c (hc ▸ hB)).mpr hl
    have := hub _ (piles_card c) (hc ▸ hB) hQ'
    omega
  refine ⟨hall,?_⟩
  intro t ht
  by_contra! hle
  have hwt : 2*n < t := by by_contra! hh; exact low_total hh ht
  by_cases hodd : Odd t
  · have := Nat.odd_iff.mp hodd
    have hd : B-2 = t+2*((B-2-t)/2) := by omega
    have ha : B-2 ∈ allNextWins n := hd ▸ propagate (by omega) hwt ht _
    obtain ⟨s,hc,hs,hQs⟩ := hwit
    obtain ⟨c,rfl⟩ := realize_piles s hc
    have hnw := (odd_classification hQ hn c (Nat.odd_iff.mpr (by omega))).mp hQs
    exact hnw (ha c (by rwa [← piles_sum]))
  · rw [Nat.odd_iff] at hodd
    have hd : B+1 = t+2*((B+1-t)/2) := by omega
    have ha : B+1 ∈ allNextWins n := hd ▸ propagate (by omega) hwt ht _
    let s := (B+1) ::ₘ Multiset.replicate (n-1) 0
    have hc : s.card = n := by simp [s]; omega
    have hs : s.sum = B+1 := by simp [s]
    obtain ⟨c,hp⟩ := realize_piles s hc
    rw [← hp] at hs
    exact next_layer_loses hall c hs (ha c (by rwa [← piles_sum]))

end Pebble

namespace Pebble

def high (s : Multiset ℕ) := s.filter (3 ≤ ·)

def Table (evenOrder : Bool) (a b c : ℕ) (H : Multiset ℕ) : Prop :=
  H = 0 ∨ (H = {3} ∧ a = 0) ∨
    if evenOrder then
      (H = {3,4} ∧ a = 0 ∧ b = 0) ∨
      (H = {4,4} ∧ a = 1) ∨
      (H = {4,5} ∧ a = 1 ∧ 2 ≤ b ∧ 1 ≤ c) ∨
      (H = {5,5} ∧ (a = 1 ∨ (a = 0 ∧ b = 1))) ∨
      (H = {7} ∧ ((b = 0 ∧ c = 0) ∨ (a = 1 ∧ 2 ≤ b))) ∨
      (H = {8} ∧ ((c = 0 ∧ b = 1) ∨ (a = 0 ∧ c = 0) ∨
        (a = 1 ∧ 1 ≤ b ∧ 1 ≤ c) ∨ (a = 0 ∧ b = 1))) ∨
      (H = {9} ∧ ((a = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 0)))
    else
      (H = {7} ∧ b = 0 ∧ c = 0) ∨
      (H = {8} ∧ c = 0 ∧ (a = 1 ∨ b = 1)) ∨
      (H = {9} ∧ a = 0 ∧ c = 0)

def Q (s : Multiset ℕ) := Table (decide (s.card % 2 = 0)) (s.count 0) (s.count 1)
  (s.count 2) (high s)

def pack (a b c : ℕ) (H : Multiset ℕ) :=
  Multiset.replicate a 0 + Multiset.replicate b 1 + Multiset.replicate c 2 + H

theorem pack_self (s : Multiset ℕ) : pack (s.count 0) (s.count 1) (s.count 2) (high s) = s := by
  ext k
  by_cases h0 : k = 0
  · subst k; simp [pack,high,Multiset.mem_replicate]
  by_cases h1 : k = 1
  · subst k; simp [pack,high,Multiset.mem_replicate]
  by_cases h2 : k = 2
  · subst k; simp [pack,high,Multiset.mem_replicate]
  have hh : 3 ≤ k := by omega
  simp [pack,high, Multiset.count_replicate, Ne.symm h0, Ne.symm h1, Ne.symm h2,hh]

@[simp] theorem pack_card (a b c : ℕ) (H : Multiset ℕ) : (pack a b c H).card = a+b+c+H.card := by
  simp [pack]

@[simp] theorem pack_sum (a b c : ℕ) (H : Multiset ℕ) : (pack a b c H).sum = b+c*2+H.sum := by
  simp [pack]

private theorem table_upper {s : Multiset ℕ} (hs : Q s) (hn : 6 ≤ s.card) :
    s.sum ≤ if s.card % 2 = 0 then 2*s.card+7 else 2*s.card+1 := by
  let a := s.count 0
  let b := s.count 1
  let c := s.count 2
  let H := high s
  have hc : a+b+c+H.card = s.card := (pack_card ..).symm.trans (congrArg _ (pack_self s))
  have hw : b+c*2+H.sum = s.sum := (pack_sum ..).symm.trans (congrArg _ (pack_self s))
  change Table _ a b c H at hs
  by_cases he : s.card % 2 = 0
  · simp [Table,he] at hs ⊢
    rcases hs with h | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;>
      rw [h] at hc hw <;> simp at hc hw <;> omega
  · simp [Table,he] at hs ⊢
    rcases hs with h | ⟨h,_⟩ | ⟨h,hb,hh⟩ | ⟨h,hh,ha | hb⟩ | ⟨h,ha,hh⟩ <;>
      rw [h] at hc hw <;> simp at hc hw <;> omega

private theorem max_wit (n : ℕ) (hn : 6 ≤ n) :
    let k := if n%2 = 0 then 9 else 3
    ∃ s, s.card = n ∧ s.sum = 2*n+k-2 ∧ Q s := by
  have hf : Multiset.filter (3 ≤ ·) (Multiset.replicate (n-1) 2) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro x hx
    obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp hx
    decide
  dsimp only
  by_cases he : n%2 = 0
  · simp only [he, if_true]
    refine ⟨9 ::ₘ Multiset.replicate (n-1) 2,by simp; omega,by simp; omega,?_⟩
    have hc : n-1+1=n := by omega
    simp [Q,Table,high,he,hc,hf,Multiset.mem_replicate]
  · simp only [he, if_false]
    refine ⟨3 ::ₘ Multiset.replicate (n-1) 2,by simp; omega,by simp; omega,?_⟩
    simp [Q,Table,high,hf,Multiset.mem_replicate]

theorem result (fixed : TwoPlyFixed Q) :
    (∀ n : ℕ, 7 ≤ n → Odd n → IsLeast (OMA.S_oeis_a346401.allNextWins n) (2*n+3)) ∧
    (∀ n : ℕ, 6 ≤ n → Even n → IsLeast (OMA.S_oeis_a346401.allNextWins n) (2*n+9)) := by
  constructor
  · intro n hn ho
    have he := Nat.odd_iff.mp ho
    have hne : ¬n%2=0 := by omega
    apply threshold fixed (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
    · intro s hc _ hQ
      have h := table_upper hQ (by omega)
      simpa [hc,hne] using h
    · simpa [hne] using max_wit n (by omega)
  · intro n hn he
    have hmod := Nat.even_iff.mp he
    apply threshold fixed hn (Nat.odd_iff.mpr (by omega)) (by omega)
    · intro s hc _ hQ
      have h := table_upper hQ (by omega)
      simpa [hc,hmod] using h
    · simpa [hmod] using max_wit n hn

end Pebble

namespace Pebble

private def pair (k : ℕ) : Multiset ℕ := Multiset.replicate 2 k

private theorem count_drop {s t : Multiset ℕ} (h : PileMove s t) (k : ℕ) :
    s.count k ≤ t.count k + 2 := by
  obtain ⟨a,b,r,ha,rfl,rfl⟩ := h
  simp only [Multiset.count_cons]
  split_ifs <;> omega

private theorem move_add {s t : Multiset ℕ} (h : PileMove s t) (u : Multiset ℕ) :
    PileMove (s+u) (t+u) := by
  obtain ⟨a,b,r,ha,rfl,rfl⟩ := h
  exact ⟨a,b,r+u,ha,by simp,by simp⟩

private theorem move_down {s t : Multiset ℕ} {k : ℕ} (hk : 2 ≤ s.count k)
    (h : PileMove (s+pair k) t) : ∃ u, PileMove s u ∧ t = u + pair k := by
  obtain ⟨a,b,r,ha,hs,rfl⟩ := h
  have hr : pair k ≤ r := by
    apply Multiset.le_count_iff_replicate_le.mp
    have hc := congrArg (Multiset.count k) hs
    simp only [pair,Multiset.count_add,Multiset.count_replicate_self,Multiset.count_cons] at hc
    split_ifs at hc <;> omega
  obtain ⟨r',hr'⟩ := exists_add_of_le hr
  have hr'' : r = r'+pair k := hr'.trans (add_comm _ _)
  rw [hr''] at hs ⊢
  refine ⟨(a-3) ::ₘ (b+2) ::ₘ r', ⟨a,b,r',ha,?_,rfl⟩,by simp only [Multiset.cons_add]⟩
  apply add_right_cancel (b := pair k)
  simpa only [Multiset.cons_add] using hs

private theorem table_pad {s : Multiset ℕ} {k : ℕ} (hk : k ≤ 2) (hm : 2 ≤ s.count k) :
    Q (s+pair k) ↔ Q s := by
  have hf : high (s+pair k) = high s := by
    have hh : Multiset.filter (3 ≤ ·) (pair k) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro x hx
      obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp hx
      omega
    simp only [high, Multiset.filter_add,hh,add_zero]
  unfold Q
  rw [hf]
  simp only [pair,Multiset.card_add,Multiset.card_replicate,Nat.add_mod_right,
    Multiset.count_add,Multiset.count_replicate]
  have base (x : ℕ) (hx : 2 ≤ x) : (x+2=0 ↔ x=0) ∧ (x+2=1 ↔ x=1) ∧
      (1 ≤ x+2 ↔ 1 ≤ x) ∧ (2 ≤ x+2 ↔ 2 ≤ x) := by omega
  rcases base _ hm with ⟨e0,e1,l1,l2⟩
  interval_cases k <;> simp_all [Table]

private def response (s : Multiset ℕ) :=
  ∀ p, PileMove s p → ∃ t, PileMove p t ∧ Q t

private theorem response_pad {s : Multiset ℕ} {k : ℕ} (hk : k ≤ 2) (hm : 6 ≤ s.count k) :
    response (s+pair k) ↔ response s := by
  constructor
  · intro h p hp
    obtain ⟨v,hv,hQ⟩ := h _ (move_add hp _)
    have hm' := count_drop hp k
    obtain ⟨u,hu,rfl⟩ := move_down (by omega) hv
    have hm'' := count_drop hu k
    exact ⟨u,hu,(table_pad hk (by omega)).mp hQ⟩
  · intro h p hp
    obtain ⟨u,hu,rfl⟩ := move_down (by omega) hp
    obtain ⟨v,hv,hQ⟩ := h _ hu
    have hm' := count_drop hu k
    have hm'' := count_drop hv k
    exact ⟨_,move_add hv _,(table_pad hk (by omega)).mpr hQ⟩

def ClippedFixed : Prop :=
  ∀ s : Multiset ℕ, 6 ≤ s.card → Odd s.sum →
    s.count 0 ≤ 8 → s.count 1 ≤ 8 → s.count 2 ≤ 8 →
    (Q s ↔ ∀ p, PileMove s p → ∃ t, PileMove p t ∧ Q t)

theorem fixed_of_clipped (h : ClippedFixed) : TwoPlyFixed Q := by
  intro s hn ho
  induction hh : s.card using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases h0 : s.count 0 ≤ 8
    · by_cases h1 : s.count 1 ≤ 8
      · by_cases h2 : s.count 2 ≤ 8
        · exact h _ hn ho h0 h1 h2
        · exact peel 2 (by omega) (by omega) ih hh ho
      · exact peel 1 (by omega) (by omega) ih hh ho
    · exact peel 0 (by omega) (by omega) ih hh ho
where
  peel {s : Multiset ℕ} {m : ℕ} (k : ℕ) (hk : k ≤ 2) (hs : 9 ≤ s.count k)
      (ih : ∀ u < m, ∀ t : Multiset ℕ, 6 ≤ t.card → Odd t.sum → t.card = u →
          (Q t ↔ ∀ p, PileMove t p → ∃ z, PileMove p z ∧ Q z))
      (hh : s.card=m) (ho : Odd s.sum) :
      (Q s ↔ ∀ p, PileMove s p → ∃ z, PileMove p z ∧ Q z) := by
    have hle : pair k ≤ s := Multiset.le_count_iff_replicate_le.mp (by omega)
    obtain ⟨t,ht⟩ := exists_add_of_le hle
    rw [add_comm] at ht
    subst s
    have ht' : 7 ≤ t.count k := by simpa [pair] using hs
    have hcard : 6 ≤ t.card := by have := Multiset.count_le_card k t; omega
    have hs' : Odd t.sum := by
      rw [Nat.odd_iff] at ho ⊢
      simp [pair] at ho
      omega
    have hsmall : t.card < m := by simp [pair] at hh; omega
    change Q (t + pair k) ↔ response (t+pair k)
    rw [table_pad hk (by omega), response_pad hk (by omega)]
    exact ih _ hsmall _ hcard hs' rfl
end Pebble

namespace Pebble

def Bounded (s : Multiset ℕ) : Prop :=
  (high s).card ≤ 4 ∧ ∀ x ∈ s, x ≤ 15

private theorem table_small {s : Multiset ℕ} (h : Q s) :
    (high s).card ≤ 2 ∧ ∀ x ∈ s, x ≤ 9 := by
  have hh : high s = 0 ∨ high s = {3} ∨ high s = {3,4} ∨ high s = {4,4} ∨ high s = {4,5} ∨
      high s = {5,5} ∨ high s = {7} ∨ high s = {8} ∨ high s = {9} := by
    unfold Q Table at h
    split_ifs at h <;> tauto
  constructor
  · rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh <;> rw [hh] <;> decide
  · intro x hx
    by_contra! hm
    have hmem : x ∈ high s := Multiset.mem_filter.mpr ⟨hx,by omega⟩
    rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh <;> simp [hh] at hmem <;> omega

private theorem high_step {s t : Multiset ℕ} (h : PileMove s t) :
    (high s).card ≤ (high t).card + 1 := by
  obtain ⟨a,b,r,ha,rfl,rfl⟩ := h
  simp only [high,Multiset.filter_cons]
  split_ifs <;> simp_all

private theorem max_step {s t : Multiset ℕ} (h : PileMove s t) {v : ℕ}
    (hmax : ∀ x ∈ t, x ≤ v) : ∀ x ∈ s, x ≤ v+3 := by
  obtain ⟨a,b,r,ha,rfl,rfl⟩ := h
  intro x hx
  simp only [Multiset.mem_cons] at hx
  rcases hx with rfl|rfl|hr
  · have := hmax (x-3) (by simp)
    omega
  · have := hmax (x+2) (by simp)
    omega
  · have := hmax x (by simp [hr])
    omega

theorem bounded_self {s : Multiset ℕ} (h : Q s) : Bounded s := by
  obtain ⟨hc,hm⟩ := table_small h
  exact ⟨by omega, fun x hx => (hm x hx).trans (by decide)⟩

theorem bounded_two {s p t : Multiset ℕ} (h1 : PileMove s p) (h2 : PileMove p t) (ht : Q t) :
    Bounded s := by
  obtain ⟨hc,hm⟩ := table_small ht
  have ha := high_step h1
  have hb := high_step h2
  exact ⟨by omega,max_step h1 (max_step h2 hm)⟩

theorem move_of_unlisted {s : Multiset ℕ} (hn : 6 ≤ s.card) (hq : ¬Q s) :
    ∃ p, PileMove s p := by
  have hh : high s ≠ 0 := fun e => hq (Or.inl e)
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hh
  obtain ⟨has,ha⟩ := Multiset.mem_filter.mp ha
  have es := Multiset.cons_erase has
  have ne : s.erase a ≠ 0 := by
    intro he
    rw [he] at es
    rw [← es] at hn
    simp at hn
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero ne
  let r := (s.erase a).erase b
  have hr : b ::ₘ r = s.erase a := Multiset.cons_erase hb
  exact ⟨_,a,b,r,ha,by rw [hr,es],rfl⟩

theorem clipped_of_bounded (hit : ∀ s : Multiset ℕ, 6 ≤ s.card → Odd s.sum →
    s.count 0 ≤ 8 → s.count 1 ≤ 8 → s.count 2 ≤ 8 → Bounded s → Q s →
      ∀ p, PileMove s p → ∃ t, PileMove p t ∧ Q t)
    (miss : ∀ s : Multiset ℕ, 6 ≤ s.card → Odd s.sum →
    s.count 0 ≤ 8 → s.count 1 ≤ 8 → s.count 2 ≤ 8 → Bounded s → ¬Q s →
      ∃ p, PileMove s p ∧ ∀ t, PileMove p t → ¬ Q t) : ClippedFixed := by
  intro s hn ho h0 h1 h2
  constructor
  · intro hQ
    exact hit s hn ho h0 h1 h2 (bounded_self hQ) hQ
  · intro h
    by_contra hQ
    obtain ⟨p,hp⟩ := move_of_unlisted hn hQ
    obtain ⟨t,ht,hh⟩ := h p hp
    obtain ⟨p',hp',bad⟩ := miss s hn ho h0 h1 h2 (bounded_two hp ht hh) hQ
    obtain ⟨t',ht',hh'⟩ := h p' hp'
    exact bad _ ht' hh'
end Pebble

namespace Pebble
def catalogue : List (List ℕ) := [
  [],
  [3],
  [3, 3],
  [3, 3, 3],
  [3, 3, 3, 3],
  [3, 3, 3, 4],
  [3, 3, 3, 5],
  [3, 3, 4],
  [3, 3, 4, 4],
  [3, 3, 4, 5],
  [3, 3, 5],
  [3, 3, 5, 5],
  [3, 3, 6],
  [3, 3, 7],
  [3, 3, 8],
  [3, 3, 9],
  [3, 4],
  [3, 4, 4],
  [3, 4, 4, 4],
  [3, 4, 4, 5],
  [3, 4, 5],
  [3, 4, 5, 5],
  [3, 4, 6],
  [3, 4, 7],
  [3, 4, 8],
  [3, 4, 9],
  [3, 5],
  [3, 5, 5],
  [3, 5, 5, 5],
  [3, 5, 6],
  [3, 5, 7],
  [3, 5, 8],
  [3, 5, 9],
  [3, 6],
  [3, 7],
  [3, 8],
  [3, 9],
  [3, 10],
  [3, 11],
  [3, 12],
  [4],
  [4, 4],
  [4, 4, 4],
  [4, 4, 4, 4],
  [4, 4, 4, 5],
  [4, 4, 5],
  [4, 4, 5, 5],
  [4, 4, 6],
  [4, 4, 7],
  [4, 4, 8],
  [4, 4, 9],
  [4, 5],
  [4, 5, 5],
  [4, 5, 5, 5],
  [4, 5, 6],
  [4, 5, 7],
  [4, 5, 8],
  [4, 5, 9],
  [4, 6],
  [4, 7],
  [4, 8],
  [4, 9],
  [4, 10],
  [4, 11],
  [4, 12],
  [5],
  [5, 5],
  [5, 5, 5],
  [5, 5, 5, 5],
  [5, 5, 6],
  [5, 5, 7],
  [5, 5, 8],
  [5, 5, 9],
  [5, 6],
  [5, 7],
  [5, 8],
  [5, 9],
  [5, 10],
  [5, 11],
  [5, 12],
  [6],
  [6, 6],
  [6, 7],
  [6, 8],
  [6, 9],
  [7],
  [7, 7],
  [7, 8],
  [7, 9],
  [8],
  [8, 8],
  [8, 9],
  [9],
  [10],
  [11],
  [12],
  [13],
  [14],
  [15]]

def midShapes : List (List ℕ) := [
  [3],
  [3, 3],
  [3, 3, 4],
  [3, 3, 5],
  [3, 4],
  [3, 4, 4],
  [3, 4, 5],
  [3, 5],
  [3, 5, 5],
  [3, 6],
  [3, 7],
  [3, 8],
  [3, 9],
  [4],
  [4, 4],
  [4, 4, 4],
  [4, 4, 5],
  [4, 5],
  [4, 5, 5],
  [4, 6],
  [4, 7],
  [4, 8],
  [4, 9],
  [5],
  [5, 5],
  [5, 5, 5],
  [5, 6],
  [5, 7],
  [5, 8],
  [5, 9],
  [6],
  [7],
  [8],
  [10],
  [11],
  [12]]

def endShapes : List (List ℕ) := [
  [],
  [3],
  [3, 4],
  [4, 4],
  [4, 5],
  [5, 5],
  [7],
  [8],
  [9]]

end Pebble

namespace Pebble

private def buffer : List ℕ := [0,0,1,1,2,2]

private theorem high_add (s t : Multiset ℕ) : high (s+t) = high s + high t := Multiset.filter_add ..
private theorem high_high (s : Multiset ℕ) : high (high s) = high s := by
  ext i
  by_cases h : 3 ≤ i <;> simp [high,h]

private theorem small_buffer (x : ℕ) (hx : x ≤ 2) :
    2 ≤ (buffer : Multiset ℕ).count x := by
  interval_cases x <;> decide

private theorem buffer_move {s t : Multiset ℕ} (h : PileMove s t) :
    ∃ v, PileMove v ((buffer : Multiset ℕ) + high t) ∧ high v = high s := by
  obtain ⟨a,b,r,ha,rfl,rfl⟩ := h
  let A := a - 3
  let B := b + 2
  let u : Multiset ℕ := {A} + {B}
  have hcons (i j : ℕ) (m : Multiset ℕ) : i ::ₘ j ::ₘ m = ({i}+{j})+m := by simp
  change ∃ v, PileMove v ((buffer : Multiset ℕ)+high (A ::ₘ B ::ₘ r)) ∧ _
  rw [hcons A B r]
  change ∃ v, PileMove v ((buffer : Multiset ℕ)+high (u+r)) ∧ _
  have hu : u ≤ (buffer : Multiset ℕ)+high (u+r) := by
    apply Multiset.le_iff_count.mpr
    intro x
    rw [show ((buffer : Multiset ℕ)+high (u+r)).count x = (buffer : Multiset ℕ).count x + (high (u+r)).count x from Multiset.count_add ..]
    by_cases hx : 3 ≤ x
    · have he : (high (u+r)).count x = u.count x + r.count x := by simp [high,hx]
      omega
    · have hb := small_buffer x (by omega)
      have htwo : u.count x ≤ 2 := (Multiset.count_le_card x u).trans (by simp [u])
      omega
  obtain ⟨r',hr⟩ := exists_add_of_le hu
  have hh : high r' = high r := by
    have he := congrArg high hr
    simp only [high_add,high_high] at he
    have e0 : high (buffer : Multiset ℕ) = 0 := by decide
    rw [e0,zero_add] at he
    exact (add_left_cancel he).symm
  refine ⟨a ::ₘ b ::ₘ r',⟨a,b,r',ha,rfl,?_⟩,?_⟩
  · rw [hr]
    simp [u,A,B]
  · rw [hcons a b r',hcons a b r]
    simp only [high_add,hh]

private def inverse (l : List ℕ) : List (List ℕ) :=
  l.flatMap fun A => (l.erase A).filterMap fun B =>
    if 2 ≤ B then some ((A+3) :: (B-2) :: ((l.erase A).erase B)) else none

private theorem inverse_complete {l : List ℕ} {v : Multiset ℕ} (hv : PileMove v (l : Multiset ℕ)) :
    ∃ k ∈ inverse l, (k : Multiset ℕ) = v := by
  obtain ⟨a,b,r,ha,rfl,hl⟩ := hv
  let A := a-3
  let B := b+2
  change (l : Multiset ℕ) = A ::ₘ B ::ₘ r at hl
  have hA : A ∈ l := by change A ∈ (l : Multiset ℕ); rw [hl]; simp
  have he : ((l.erase A : List ℕ) : Multiset ℕ) = B ::ₘ r := by
    rw [← Multiset.coe_erase,hl,Multiset.erase_cons_head]
  have hB : B ∈ l.erase A := by change B ∈ ((l.erase A : List ℕ) : Multiset ℕ); rw [he]; simp
  have hB2 : 2 ≤ B := by dsimp [B]; omega
  refine ⟨(A+3)::(B-2)::((l.erase A).erase B),List.mem_flatMap.mpr ⟨A,hA,List.mem_filterMap.mpr ⟨B,hB,?_⟩⟩,?_⟩
  · simp only [hB2,if_true]
  · change (A+3) ::ₘ (B-2) ::ₘ (↑((l.erase A).erase B) : Multiset ℕ) = _
    rw [← Multiset.coe_erase,he,Multiset.erase_cons_head]
    have h1 : A+3=a := by dsimp [A]; omega
    have h2 : B-2=b := by dsimp [B]; omega
    rw [h1,h2]


private def covers (src dst : List (List ℕ)) : Bool :=
  src.all fun l => (inverse (buffer ++ l)).all fun v =>
    dst.any fun k => decide ((v.filter (3 ≤ ·)).Perm k)

private theorem lift_cover {src dst : List (List ℕ)} (h : covers src dst = true)
    {s t : Multiset ℕ} (hm : PileMove s t) (hh : ∃ l ∈ src, (l : Multiset ℕ) = high t) :
    ∃ k ∈ dst, (k : Multiset ℕ) = high s := by
  obtain ⟨l,hl,el⟩ := hh
  obtain ⟨v,hv,eh⟩ := buffer_move hm
  rw [← el] at hv
  change PileMove v (↑(buffer ++ l)) at hv
  obtain ⟨k,hk,ek⟩ := inverse_complete hv
  obtain ⟨z,hz,hperm⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h l hl) k hk)
  refine ⟨z,hz,?_⟩
  have e := (Multiset.coe_eq_coe.mpr (of_decide_eq_true hperm)).symm
  exact e.trans ((congrArg high ek).trans eh)

private theorem table_in {s : Multiset ℕ} (hs : Q s) : ∃ l ∈ endShapes, (l : Multiset ℕ) = high s := by
  have hh : high s = 0 ∨ high s = {3} ∨ high s = {3,4} ∨ high s = {4,4} ∨ high s = {4,5} ∨
      high s = {5,5} ∨ high s = {7} ∨ high s = {8} ∨ high s = {9} := by
    unfold Q Table at hs
    split_ifs at hs <;> tauto
  rcases hh with hh|hh|hh|hh|hh|hh|hh|hh|hh <;> rw [hh]
  all_goals first
    | exact ⟨[],by decide,rfl⟩
    | exact ⟨[3],by decide,rfl⟩
    | exact ⟨[3,4],by decide,rfl⟩
    | exact ⟨[4,4],by decide,rfl⟩
    | exact ⟨[4,5],by decide,rfl⟩
    | exact ⟨[5,5],by decide,rfl⟩
    | exact ⟨[7],by decide,rfl⟩
    | exact ⟨[8],by decide,rfl⟩
    | exact ⟨[9],by decide,rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem cover1 : covers endShapes midShapes = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cover2 : covers midShapes catalogue = true := by decide

theorem clipped_of_catalogue (H : ∀ l ∈ catalogue, ∀ a b c : ℕ, a≤8 → b≤8 → c≤8 →
    6≤(pack a b c (l:Multiset ℕ)).card → Odd (pack a b c (l:Multiset ℕ)).sum →
    (Q (pack a b c (l:Multiset ℕ)) ↔ ∀ p, PileMove (pack a b c (l:Multiset ℕ)) p →
      ∃ t, PileMove p t ∧ Q t)) : ClippedFixed := by
  intro s hn ho h0 h1 h2
  have classify (hk : ∃ l ∈ catalogue, (l:Multiset ℕ) = high s) :
      Q s ↔ ∀ p, PileMove s p → ∃ t, PileMove p t ∧ Q t := by
    obtain ⟨l,hl,he⟩ := hk
    have hs : pack (s.count 0) (s.count 1) (s.count 2) (l:Multiset ℕ) = s := he ▸ pack_self _
    specialize H l hl _ _ _ h0 h1 h2
    rw [hs] at H
    exact H hn ho
  by_cases hq : Q s
  · obtain ⟨l,hl,he⟩ := table_in hq
    have inc : endShapes.all (fun k => decide (k ∈ catalogue)) = true := by decide
    exact classify ⟨l,of_decide_eq_true (List.all_eq_true.mp inc l hl),he⟩
  · refine ⟨fun q => (hq q).elim,?_⟩
    intro hall
    obtain ⟨p,hp⟩ := move_of_unlisted hn hq
    obtain ⟨t,ht,hQt⟩ := hall p hp
    exact (classify (lift_cover cover2 hp (lift_cover cover1 ht (table_in hQt)))).mpr hall

theorem no_reply_of_high_not_mid {p : Multiset ℕ}
    (hn : ∀ l ∈ midShapes, (l:Multiset ℕ) ≠ high p) : ∀ t, PileMove p t → ¬Q t := by
  intro t ht hQ
  obtain ⟨l,hl,el⟩ := lift_cover cover1 ht (table_in hQ)
  exact hn l hl el

theorem no_q_of_high_not_end {s : Multiset ℕ}
    (hn : ∀ l ∈ endShapes, (l:Multiset ℕ) ≠ high s) : ¬ Q s := by
  intro hQ
  obtain ⟨l,hl,el⟩ := table_in hQ
  exact hn l hl el

end Pebble

namespace Pebble.Ground
structure State where
  a : ℕ
  b : ℕ
  c : ℕ
  h : List ℕ
  deriving DecidableEq

def State.sem (s : State) := pack s.a s.b s.c s.h
def State.valid (s : State) := ∀ x ∈ s.h, 3 ≤ x

private theorem cons_cast (x : ℕ) (l : List ℕ) : (↑(x::l) : Multiset ℕ) = x ::ₘ ↑l := rfl

def State.put (s : State) : ℕ → State
  | 0 => { s with a := s.a+1 }
  | 1 => { s with b := s.b+1 }
  | 2 => { s with c := s.c+1 }
  | x+3 => { s with h := (x+3) :: s.h }

def State.picks (s : State) : List (ℕ × State) :=
  (if s.a = 0 then [] else [(0,{s with a:=s.a-1})]) ++
  (if s.b = 0 then [] else [(1,{s with b:=s.b-1})]) ++
  (if s.c = 0 then [] else [(2,{s with c:=s.c-1})]) ++
  s.h.map (fun x => (x,{s with h:=s.h.erase x}))

theorem put_sem (s : State) (x : ℕ) : (s.put x).sem = x ::ₘ s.sem := by
  obtain _ | _ | _ | x := x
  all_goals simp [State.put, State.sem, pack, Multiset.replicate_succ, -Multiset.cons_coe, cons_cast]

private theorem picks_iff (s t : State) (x : ℕ) : (x,t) ∈ s.picks ↔
    (s.a ≠ 0 ∧ x=0 ∧ t={s with a:=s.a-1}) ∨
    (s.b ≠ 0 ∧ x=1 ∧ t={s with b:=s.b-1}) ∨
    (s.c ≠ 0 ∧ x=2 ∧ t={s with c:=s.c-1}) ∨
    (x ∈ s.h ∧ t={s with h:=s.h.erase x}) := by
  simp only [State.picks,List.mem_append,List.mem_map,Prod.mk.injEq]
  by_cases a : s.a=0 <;> by_cases b : s.b=0 <;> by_cases c : s.c=0 <;> simp_all <;> grind

theorem pick_sem (s t : State) (x : ℕ) (h : (x,t) ∈ s.picks) : s.sem = x ::ₘ t.sem := by
  rcases (picks_iff ..).mp h with ⟨hz,rfl,rfl⟩|⟨hz,rfl,rfl⟩|⟨hz,rfl,rfl⟩|⟨hx,rfl⟩
  · have e : s.a = (s.a-1)+1 := by omega
    unfold State.sem pack
    conv_lhs => rw [e]
    simp [Multiset.replicate_succ]
  · have e : s.b = (s.b-1)+1 := by omega
    unfold State.sem pack
    conv_lhs => rw [e]
    simp [Multiset.replicate_succ]
  · have e : s.c = (s.c-1)+1 := by omega
    unfold State.sem pack
    conv_lhs => rw [e]
    simp [Multiset.replicate_succ]
  · have e : x ::ₘ (↑(s.h.erase x) : Multiset ℕ) = ↑s.h := by
      rw [← Multiset.coe_erase]
      exact Multiset.cons_erase hx
    unfold State.sem pack
    conv_lhs => rw [←e]
    simp [-Multiset.cons_coe]

theorem exists_pick (s : State) (x : ℕ) (hx : x ∈ s.sem) : ∃ t, (x,t) ∈ s.picks := by
  simp only [State.sem,pack,Multiset.mem_add,Multiset.mem_replicate,Multiset.mem_coe] at hx
  rcases hx with ((⟨h,e⟩|⟨h,e⟩)|⟨h,e⟩)|h
  · exact ⟨_,(picks_iff ..).mpr (Or.inl ⟨h,e,rfl⟩)⟩
  · exact ⟨_,(picks_iff ..).mpr (Or.inr (Or.inl ⟨h,e,rfl⟩))⟩
  · exact ⟨_,(picks_iff ..).mpr (Or.inr (Or.inr (Or.inl ⟨h,e,rfl⟩)))⟩
  · exact ⟨_,(picks_iff ..).mpr (Or.inr (Or.inr (Or.inr ⟨h,rfl⟩)))⟩

theorem pick_valid {s t : State} (x : ℕ) (h : (x,t) ∈ s.picks) (v : s.valid) : t.valid := by
  rcases (picks_iff ..).mp h with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩
  any_goals exact v
  exact fun _ hm => v _ (List.mem_of_mem_erase hm)

theorem put_valid {s : State} (x : ℕ) (v : s.valid) : (s.put x).valid := by
  obtain _ | _ | _ | x := x
  any_goals exact v
  intro j h
  rcases List.mem_cons.mp h with rfl|h
  · omega
  · exact v _ h

def State.next (s : State) : List State :=
  s.picks.flatMap fun (x,t) =>
    if 3 ≤ x then t.picks.map (fun (y,u) => (u.put (y+2)).put (x-3)) else []

theorem next_iff (s w : State) : w ∈ s.next ↔
    ∃ x t y u, (x,t) ∈ s.picks ∧ 3 ≤ x ∧ (y,u) ∈ t.picks ∧ w=(u.put (y+2)).put (x-3) := by
  simp only [State.next,List.mem_flatMap,Prod.exists]
  constructor
  · rintro ⟨x,t,ht,hw⟩
    split at hw
    · obtain ⟨⟨y,u⟩,hu,rfl⟩ := List.mem_map.mp hw
      exact ⟨_,_,_,_,ht,by assumption,hu,rfl⟩
    · simp at hw
  · rintro ⟨x,t,y,u,ht,hx,hu,rfl⟩
    exact ⟨x,t,ht,by simpa [hx] using (List.mem_map.mpr ⟨(y,u),hu,rfl⟩ :
      (u.put (y+2)).put (x-3) ∈ t.picks.map (fun (y,u) => (u.put (y+2)).put (x-3)))⟩

theorem next_move {s w : State} (h : w ∈ s.next) : PileMove s.sem w.sem := by
  obtain ⟨x,t,y,u,ht,hx,hu,rfl⟩ := (next_iff ..).mp h
  exact ⟨x,y,u.sem,hx, (pick_sem _ _ _ ht).trans (congrArg _ (pick_sem _ _ _ hu)), by simp [put_sem]⟩

theorem move_next {s : State} {z : Multiset ℕ} (h : PileMove s.sem z) :
    ∃ w ∈ s.next, w.sem = z := by
  obtain ⟨x,y,r,hx,hs,rfl⟩ := h
  obtain ⟨t,ht⟩ := exists_pick s x (hs ▸ Multiset.mem_cons_self ..)
  have te := (Multiset.cons_inj_right x).mp ((pick_sem _ _ _ ht).symm.trans hs)
  obtain ⟨u,hu⟩ := exists_pick t y (te ▸ Multiset.mem_cons_self ..)
  have ue := (Multiset.cons_inj_right y).mp ((pick_sem _ _ _ hu).symm.trans te)
  exact ⟨_,(next_iff ..).mpr ⟨_,_,_,_,ht,hx,hu,rfl⟩,by simp [put_sem,ue]⟩

theorem next_valid {s w : State} (h : w∈s.next) (v : s.valid) : w.valid := by
  obtain ⟨x,t,y,u,ht,_,hu,rfl⟩ := (next_iff ..).mp h
  exact put_valid _ (put_valid _ (pick_valid _ hu (pick_valid _ ht v)))
end Pebble.Ground

namespace Pebble.Ground

instance (e : Bool) (a b c : ℕ) (h : Multiset ℕ) : Decidable (Table e a b c h) := by unfold Table; infer_instance

def State.mark (s : State) : Bool :=
  decide (Table (decide ((s.a+s.b+s.c+s.h.length) % 2=0)) s.a s.b s.c s.h)

theorem mark_iff {s : State} (v : s.valid) : s.mark = true ↔ Q s.sem := by
  have hv {i : ℕ} (hi : i<3) : i ∉ s.h := by
    intro h
    have := v i h
    omega
  have hf : Multiset.filter (3 ≤ ·) (↑s.h : Multiset ℕ) = ↑s.h :=
    Multiset.filter_eq_self.mpr v
  have filter_low (k n : ℕ) (hk : k<3) : (Multiset.replicate n k).filter (3 ≤ ·) = 0 :=
    Multiset.filter_eq_nil.mpr (fun j hj => by obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp hj; omega)
  simp [State.mark,Q,State.sem,high,pack,Multiset.count_replicate, List.count_eq_zero_of_not_mem (hv (i:=0) (by decide)),
    List.count_eq_zero_of_not_mem (hv (i:=1) (by decide)),List.count_eq_zero_of_not_mem (hv (i:=2) (by decide)),hf,
    filter_low 0 _ (by decide),filter_low 1 _ (by decide),filter_low 2 _ (by decide)]

def State.reply (s : State) : Bool := s.next.any State.mark

def State.fixed (s : State) : Bool := s.mark == s.next.all State.reply

theorem fixed_iff {s : State} (v : s.valid) : s.fixed = true ↔
    (Q s.sem ↔ ∀ p, PileMove s.sem p → ∃ t, PileMove p t ∧ Q t) := by
  have rh {w : State} (hw : w ∈ s.next) : w.reply = true ↔
      ∃ t, PileMove w.sem t ∧ Q t := by
    simp only [State.reply,List.any_eq_true]
    constructor
    · rintro ⟨t,ht,hm⟩
      exact ⟨_,next_move ht,(mark_iff (next_valid ht (next_valid hw v))).mp hm⟩
    · rintro ⟨t,ht,htq⟩
      obtain ⟨u,hu,rfl⟩ := move_next ht
      exact ⟨_,hu,(mark_iff (next_valid hu (next_valid hw v))).mpr htq⟩
  have allh : s.next.all State.reply = true ↔ ∀ p, PileMove s.sem p → ∃ t, PileMove p t ∧ Q t := by
    rw [List.all_eq_true]
    constructor
    · intro h p hp
      obtain ⟨w,hw,rfl⟩ := move_next hp
      exact (rh hw).mp (h _ hw)
    · intro h w hw
      exact (rh hw).mpr (h _ (next_move hw))
  rw [← allh,← mark_iff v]
  cases h1 : s.mark <;> cases h2 : s.next.all State.reply <;> simp [State.fixed,h1,h2]

def test (h : List ℕ) (a b c : ℕ) : Bool :=
  if a+b+c+h.length < 6 ∨ (b+h.sum)%2 = 0 then true else (State.mk a b c h).fixed

end Pebble.Ground

namespace Pebble.Ground
private theorem high_ground {s : State} (v : s.valid) : high s.sem = ↑s.h := by
  have hf : Multiset.filter (3 ≤ ·) (↑s.h : Multiset ℕ) = ↑s.h :=
    Multiset.filter_eq_self.mpr v
  have filter_low (k n : ℕ) (hk : k<3) : (Multiset.replicate n k).filter (3 ≤ ·) = 0 :=
    Multiset.filter_eq_nil.mpr (fun j hj => by obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp hj; omega)
  simp [State.sem,pack,high,hf,filter_low 0 _ (by decide),filter_low 1 _ (by decide),filter_low 2 _ (by decide)]

def State.base (s : State) : State := ⟨min s.a 1,min s.b 1,min s.c 1,s.h⟩

private def extra (s : State) : State := ⟨s.a-1,s.b-1,s.c-1,[]⟩

private theorem base_add (s : State) : s.sem = s.base.sem + (extra s).sem := by
  obtain ⟨a,b,c,h⟩ := s
  simp only [State.sem,State.base,extra,pack,Multiset.coe_nil, add_zero]
  have m (x : ℕ) : min x 1+(x-1)=x := by omega
  conv_lhs => rw [←m a,←m b,←m c]
  simp only [Multiset.replicate_add]
  ac_rfl

private def absent (shapes : List (List ℕ)) (h : List ℕ) :=
  shapes.all (fun l => !decide (l.Perm h))

private theorem absent_spec {shapes h} (hh : absent shapes h = true) : ∀ l ∈ shapes,
    (↑l : Multiset ℕ) ≠ ↑h := by
  intro l hl he
  have hw := List.all_eq_true.mp hh l hl
  simp [Multiset.coe_eq_coe.mp he] at hw

def shortCut (h : List ℕ) (a b c : ℕ) : Bool :=
  absent endShapes h && (State.mk a b c h).next.any (fun p => absent midShapes p.h)

theorem shortcut_sound (s : State) (v : s.valid)
    (hc : shortCut s.h s.base.a s.base.b s.base.c = true) : s.fixed = true := by
  have ⟨he,hp⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨p,hm,hp⟩ := List.any_eq_true.mp hp
  have hm' : p ∈ s.base.next := hm
  have pv := next_valid hm' (show s.base.valid from v)
  have hmSem := next_move hm'
  have E : (extra s).valid := by simp [State.valid,extra]
  have mh : high (p.sem + (extra s).sem) = ↑p.h := by
    change (p.sem + (extra s).sem).filter (3≤·) = _
    rw [Multiset.filter_add]
    change high p.sem + high (extra s).sem = _
    rw [high_ground pv,high_ground E]
    simp [extra]
  have fail : ∀ t, PileMove (p.sem + (extra s).sem) t → ¬Q t :=
    no_reply_of_high_not_mid (by rw [mh]; exact absent_spec hp)
  have fals : ¬Q s.sem := no_q_of_high_not_end (by rw [high_ground v]; exact absent_spec he)
  apply (fixed_iff v).mpr
  apply iff_of_false fals
  intro hall
  have mv : PileMove s.sem (p.sem + (extra s).sem) := by
    obtain ⟨x,y,r,hx,hs,ht⟩ := hmSem
    rw [base_add,hs,ht]
    exact ⟨x,y,r+(extra s).sem,hx,by simp,by simp⟩
  obtain ⟨t,ht,hq⟩ := hall _ mv
  exact fail _ ht hq

def index (a b c : ℕ) := min a 1*4+min b 1*2+min c 1

def maskCheck (h : List ℕ) (mask : ℕ) : Bool :=
  (List.range 2).all fun a => (List.range 2).all fun b => (List.range 2).all fun c =>
    !(mask.testBit (index a b c)) || shortCut h a b c

def pruneBox (h : List ℕ) (mask : ℕ) : Bool :=
  (List.range 9).all fun a => (List.range 9).all fun b => (List.range 9).all fun c =>
    mask.testBit (index a b c) || test h a b c

theorem certified_box (h : List ℕ) (valid : ∀ x∈h, 3 ≤ x) (mask : ℕ)
    (good : maskCheck h mask = true) (tested : pruneBox h mask = true) :
    ∀ a b c : ℕ, a≤8 → b≤8 → c≤8 → test h a b c = true := by
  intro a b c ha hb hc
  have at1 := List.all_eq_true.mp tested a (by simp; omega)
  have at2 := List.all_eq_true.mp at1 b (by simp; omega)
  have ground := List.all_eq_true.mp at2 c (by simp; omega)
  rcases Bool.or_eq_true_iff.mp ground with bit | success
  · have at1 := List.all_eq_true.mp good (min a 1) (by simp)
    have at2 := List.all_eq_true.mp at1 (min b 1) (by simp)
    have route := List.all_eq_true.mp at2 (min c 1) (by simp)
    have cut : shortCut h (min a 1) (min b 1) (min c 1) = true := by
      simp only [index] at bit
      simpa only [index,min_assoc,min_self,bit, Bool.not_true, Bool.false_or] using route
    have hf := shortcut_sound (State.mk a b c h) valid cut
    simp [test,hf]
  · exact success
end Pebble.Ground

namespace Pebble.Ground


def box (h : List ℕ) : Bool := (List.range 9).all fun a =>
  (List.range 9).all fun b => (List.range 9).all fun c => test h a b c


set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row_verified (h : List ℕ) (mask : ℕ)
    (vh : ∀ x ∈ h, 3 ≤ x) (v1 : maskCheck h mask = true) (v2 : pruneBox h mask = true) :
    box h = true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  apply List.all_eq_true.mpr
  intro c hc
  exact certified_box h vh mask v1 v2 a b c (by simp at ha; omega) (by simp at hb; omega) (by simp at hc; omega)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row00 : box [] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row01 : box [3] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row02 : box [3, 3] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row03 : box [3, 3, 3] = true := row_verified _ 204 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row04 : box [3, 3, 3, 3] = true := row_verified _ 254 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row05 : box [3, 3, 3, 4] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row06 : box [3, 3, 3, 5] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row07 : box [3, 3, 4] = true := row_verified _ 204 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row08 : box [3, 3, 4, 4] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row09 : box [3, 3, 4, 5] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row10 : box [3, 3, 5] = true := row_verified _ 204 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row11 : box [3, 3, 5, 5] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row12 : box [3, 3, 6] = true := row_verified _ 254 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row13 : box [3, 3, 7] = true := row_verified _ 238 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row14 : box [3, 3, 8] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row15 : box [3, 3, 9] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row16 : box [3, 4] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row17 : box [3, 4, 4] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row18 : box [3, 4, 4, 4] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row19 : box [3, 4, 4, 5] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row20 : box [3, 4, 5] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row21 : box [3, 4, 5, 5] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row22 : box [3, 4, 6] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row23 : box [3, 4, 7] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row24 : box [3, 4, 8] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row25 : box [3, 4, 9] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row26 : box [3, 5] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row27 : box [3, 5, 5] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row28 : box [3, 5, 5, 5] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row29 : box [3, 5, 6] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row30 : box [3, 5, 7] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row31 : box [3, 5, 8] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row32 : box [3, 5, 9] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row33 : box [3, 6] = true := row_verified _ 204 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row34 : box [3, 7] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row35 : box [3, 8] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row36 : box [3, 9] = true := row_verified _ 254 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row37 : box [3, 10] = true := row_verified _ 238 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row38 : box [3, 11] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row39 : box [3, 12] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row40 : box [4] = true := row_verified _ 240 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row41 : box [4, 4] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row42 : box [4, 4, 4] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row43 : box [4, 4, 4, 4] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row44 : box [4, 4, 4, 5] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row45 : box [4, 4, 5] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row46 : box [4, 4, 5, 5] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row47 : box [4, 4, 6] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row48 : box [4, 4, 7] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row49 : box [4, 4, 8] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row50 : box [4, 4, 9] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row51 : box [4, 5] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row52 : box [4, 5, 5] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row53 : box [4, 5, 5, 5] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row54 : box [4, 5, 6] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row55 : box [4, 5, 7] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row56 : box [4, 5, 8] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row57 : box [4, 5, 9] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row58 : box [4, 6] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row59 : box [4, 7] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row60 : box [4, 8] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row61 : box [4, 9] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row62 : box [4, 10] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row63 : box [4, 11] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row64 : box [4, 12] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row65 : box [5] = true := row_verified _ 240 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row66 : box [5, 5] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row67 : box [5, 5, 5] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row68 : box [5, 5, 5, 5] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row69 : box [5, 5, 6] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row70 : box [5, 5, 7] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row71 : box [5, 5, 8] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row72 : box [5, 5, 9] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row73 : box [5, 6] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row74 : box [5, 7] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row75 : box [5, 8] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row76 : box [5, 9] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row77 : box [5, 10] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row78 : box [5, 11] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row79 : box [5, 12] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row80 : box [6] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row81 : box [6, 6] = true := row_verified _ 238 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row82 : box [6, 7] = true := row_verified _ 238 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row83 : box [6, 8] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row84 : box [6, 9] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row85 : box [7] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row86 : box [7, 7] = true := row_verified _ 238 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row87 : box [7, 8] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row88 : box [7, 9] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row89 : box [8] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row90 : box [8, 8] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row91 : box [8, 9] = true := row_verified _ 255 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row92 : box [9] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row93 : box [10] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row94 : box [11] = true := row_verified _ 0 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row95 : box [12] = true := row_verified _ 240 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row96 : box [13] = true := row_verified _ 238 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row97 : box [14] = true := row_verified _ 238 (by simp) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem row98 : box [15] = true := row_verified _ 238 (by simp) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem all_boxes : catalogue.all box = true := by
  simp only [catalogue, List.all_cons, List.all_nil, Bool.true_and, row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63, row64, row65, row66, row67, row68, row69, row70, row71, row72, row73, row74, row75, row76, row77, row78, row79, row80, row81, row82, row83, row84, row85, row86, row87, row88, row89, row90, row91, row92, row93, row94, row95, row96, row97, row98]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem catalogue_fixed (h : List ℕ) (hm : h ∈ catalogue) (a b c : ℕ)
    (ha : a ≤ 8) (hb : b ≤ 8) (hc : c ≤ 8)
    (hs : 6 ≤ (pack a b c (↑h : Multiset ℕ)).card) (ho : Odd (pack a b c (↑h : Multiset ℕ)).sum) :
    (Q (pack a b c (↑h : Multiset ℕ)) ↔ ∀ p, PileMove (pack a b c (↑h : Multiset ℕ)) p →
      ∃ t, PileMove p t ∧ Q t) := by
  let s : State := ⟨a,b,c,h⟩
  have hh := List.all_eq_true.mp all_boxes h hm
  have h1 := List.all_eq_true.mp hh a (by simp; omega)
  have h2 := List.all_eq_true.mp h1 b (by simp; omega)
  have h3 := List.all_eq_true.mp h2 c (by simp; omega)
  have vh : catalogue.all (fun l => l.all (fun x => decide (3 ≤ x))) = true := by decide
  have vs : s.valid := fun x hx => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp vh h hm) x hx)
  apply (fixed_iff vs).mp
  have bh : 6 ≤ a+b+c+h.length := by simpa using hs
  have oh : Odd (b+c*2+h.sum) := by simpa using ho
  have op : (b+h.sum)%2 ≠ 0 := by rcases oh with ⟨z,hz⟩; omega
  simpa only [test,not_lt.mpr bh,op,or_self,if_false] using h3
end Pebble.Ground

theorem OMA.solution : type_of% @OMA.S_oeis_a346401.main :=
  Pebble.result (Pebble.fixed_of_clipped (Pebble.clipped_of_catalogue Pebble.Ground.catalogue_fixed))
