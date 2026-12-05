import OMAStatements.S_oeis_a268188
import Mathlib

/-!
Proof of the A268188 conjecture (George Beck): the sum of the Durfee square sizes of the
no-leg partitions of n equals the number of parts in the partitions of n into parts that
differ by at least 2.

A partition has no leg exactly when every part is at least the number c of parts, and then
its Durfee square has size c. Sorting the parts increasingly, a no-leg partition with c parts
t_0 ≤ ... ≤ t_(c-1) corresponds to the partition with parts t_j - c + 2j + 1, whose parts
differ by at least 2; the inverse subtracts 1, 3, 5, ... and adds c. Both have c parts and
the same sum, since 1 + 3 + ... + (2c-1) = c*c. This is the bijection behind the usual
combinatorial reading of the Rogers-Ramanujan identities.
-/

namespace A268188Proof

open OMA.S_oeis_a268188

/-- Add `k, k+2, k+4, ...` to the entries of a list. -/
def D : ℕ → List ℕ → List ℕ
  | _, [] => []
  | k, x :: xs => (x + k) :: D (k + 2) xs

/-- Subtract `k, k+2, k+4, ...` from the entries of a list. -/
def E : ℕ → List ℕ → List ℕ
  | _, [] => []
  | k, x :: xs => (x - k) :: E (k + 2) xs

theorem length_D : ∀ k (e : List ℕ), (D k e).length = e.length
  | _, [] => rfl
  | k, x :: xs => by simp [D, length_D (k + 2) xs]

theorem length_E : ∀ k (e : List ℕ), (E k e).length = e.length
  | _, [] => rfl
  | k, x :: xs => by simp [E, length_E (k + 2) xs]

theorem sum_D : ∀ k (e : List ℕ), (D k e).sum + e.length = e.sum + e.length * (k + e.length)
  | _, [] => by simp [D]
  | k, x :: xs => by
    have ih := sum_D (k + 2) xs
    simp only [D, List.sum_cons, List.length_cons]
    nlinarith

theorem E_D : ∀ k (e : List ℕ), E k (D k e) = e
  | _, [] => rfl
  | k, x :: xs => by simp [D, E, E_D (k + 2) xs]

theorem D_E : ∀ k (s : List ℕ), s.Pairwise (fun a b => a + 2 ≤ b) → (∀ x ∈ s, k ≤ x) →
    D k (E k s) = s
  | _, [], _, _ => rfl
  | k, x :: xs, h, hk => by
    rw [List.pairwise_cons] at h
    have hx := hk x (by simp)
    have ih := D_E (k + 2) xs h.2 (fun y hy => by have := h.1 y hy; omega)
    simp only [E, D, ih]
    congr 1
    omega

theorem mem_D : ∀ k (e : List ℕ), ∀ y ∈ D k e, ∃ z ∈ e, z + k ≤ y
  | _, [], y, hy => by simp [D] at hy
  | k, x :: xs, y, hy => by
    simp only [D, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨x, by simp, le_rfl⟩
    · obtain ⟨z, hz, hzy⟩ := mem_D (k + 2) xs y hy
      exact ⟨z, by simp [hz], by omega⟩

theorem pw_D : ∀ k (e : List ℕ), e.Pairwise (· ≤ ·) → (D k e).Pairwise (fun a b => a + 2 ≤ b)
  | _, [], _ => by simp [D]
  | k, x :: xs, h => by
    rw [List.pairwise_cons] at h
    simp only [D, List.pairwise_cons]
    refine ⟨fun y hy => ?_, pw_D (k + 2) xs h.2⟩
    obtain ⟨z, hz, hzy⟩ := mem_D (k + 2) xs y hy
    have := h.1 z hz
    omega

theorem ge_D : ∀ k (e : List ℕ), ∀ y ∈ D k e, k ≤ y := by
  intro k e y hy
  obtain ⟨z, _, hzy⟩ := mem_D k e y hy
  omega

theorem chain_E : ∀ k (s : List ℕ), List.IsChain (fun a b => a + 2 ≤ b) s →
    List.IsChain (· ≤ ·) (E k s)
  | _, [], _ => by simp [E]
  | _, [x], _ => by simp [E]
  | k, x :: y :: r, h => by
    rw [List.isChain_cons_cons] at h
    have ih := chain_E (k + 2) (y :: r) h.2
    simp only [E] at ih ⊢
    exact List.isChain_cons_cons.2 ⟨by omega, ih⟩

theorem sum_map_add (c : ℕ) : ∀ l : List ℕ, (l.map (· + c)).sum = l.sum + l.length * c
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_add c xs]
    ring

theorem map_sub_add (c : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, c ≤ x) → (l.map (· - c)).map (· + c) = l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons]
    rw [map_sub_add c xs (fun y hy => h y (by simp [hy]))]
    have := h x (by simp)
    congr 1
    omega

theorem pw_mem {R : ℕ → ℕ → Prop} : ∀ {l : List ℕ}, l.Pairwise R →
    ∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y ∨ R y x
  | [], _ => by simp
  | b :: l, h => by
    rw [List.pairwise_cons] at h
    intro x hx y hy hxy
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact Or.inl (h.1 _ hy)
    · exact Or.inr (h.1 _ hx)
    · exact pw_mem h.2 x hx y hy hxy

theorem sort_coe_of_pw {l : List ℕ} (h : l.Pairwise (· ≤ ·)) : (l : Multiset ℕ).sort = l := by
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self (fun a b : ℕ => a ≤ b) h

theorem card_le_sum (s : Multiset ℕ) (h : ∀ x ∈ s, 0 < x) : s.card ≤ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

/-- No-leg partitions are those whose parts are all at least the number of parts. -/
abbrev AllGe {n : ℕ} (p : n.Partition) : Prop := ∀ x ∈ p.parts, p.parts.card ≤ x

theorem durfee_eq {n : ℕ} (p : n.Partition) (h : AllGe p) : durfee p = p.parts.card := by
  have hfil : p.parts.filter (fun x => p.parts.card ≤ x) = p.parts := Multiset.filter_eq_self.2 h
  apply le_antisymm
  · apply Finset.sup_le
    intro d hd
    simp only [Finset.mem_filter] at hd
    exact hd.2.trans (Multiset.card_le_card (Multiset.filter_le _ _))
  · have hc : p.parts.card ≤ n := by
      have := card_le_sum _ (fun x hx => p.parts_pos hx)
      rwa [p.parts_sum] at this
    have : p.parts.card ∈ (Finset.range (n + 1)).filter
        (fun d => d ≤ (p.parts.filter (fun x => d ≤ x)).card) := by
      simp only [Finset.mem_filter, Finset.mem_range, hfil]
      omega
    exact Finset.le_sup (f := id) this

theorem noLeg_iff {n : ℕ} (p : n.Partition) : NoLeg p ↔ AllGe p := by
  constructor
  · intro h
    have hne : ((Finset.range (n + 1)).filter
        (fun d => d ≤ (p.parts.filter (fun x => d ≤ x)).card)).Nonempty :=
      ⟨0, by simp⟩
    obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup _ hne id
    have hdc : d = p.parts.card := by rw [NoLeg, durfee] at h; simp only [id] at hdeq; omega
    subst hdc
    simp only [Finset.mem_filter] at hd
    have heq := Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) hd.2
    intro x hx
    rw [← heq] at hx
    exact (Multiset.mem_filter.1 hx).2
  · intro h
    exact (durfee_eq p h).symm

section bij

variable {n : ℕ}

theorem sort_sum (p : n.Partition) : p.parts.sort.sum = n := by
  have := p.parts_sum
  rw [← Multiset.sort_eq p.parts (fun a b : ℕ => a ≤ b), Multiset.sum_coe] at this
  exact this

theorem sort_len (p : n.Partition) : p.parts.sort.length = p.parts.card :=
  Multiset.length_sort _

theorem sort_pw (p : n.Partition) : p.parts.sort.Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

theorem sort_mem {p : n.Partition} {x : ℕ} (hx : x ∈ p.parts.sort) : x ∈ p.parts :=
  (Multiset.mem_sort _).1 hx

def fwdL (p : n.Partition) : List ℕ := D 1 (p.parts.sort.map (· - p.parts.card))

def bwdL (p : n.Partition) : List ℕ := (E 1 p.parts.sort).map (· + p.parts.card)

theorem fwdL_pos (p : n.Partition) : ∀ x ∈ fwdL p, 0 < x := fun x hx => ge_D 1 _ x hx

theorem fwdL_sum (p : n.Partition) (h : AllGe p) : (fwdL p).sum = n := by
  unfold fwdL
  have ht := map_sub_add p.parts.card p.parts.sort (fun x hx => h x (sort_mem hx))
  have h1 := sum_map_add p.parts.card (p.parts.sort.map (· - p.parts.card))
  rw [ht, List.length_map, sort_len, sort_sum] at h1
  have h2 := sum_D 1 (p.parts.sort.map (· - p.parts.card))
  rw [List.length_map, sort_len] at h2
  nlinarith

theorem fwdL_pw (p : n.Partition) : (fwdL p).Pairwise (fun a b => a + 2 ≤ b) :=
  pw_D 1 _ ((sort_pw p).map _ (fun a b h => Nat.sub_le_sub_right h _))

theorem sort_pw2 (p : n.Partition) (h : DiffTwo p) :
    p.parts.sort.Pairwise (fun a b => a + 2 ≤ b) := by
  have hnd : p.parts.sort.Nodup := by
    rw [← Multiset.coe_nodup, Multiset.sort_eq]; exact h.1
  exact ((sort_pw p).and hnd).imp_of_mem (fun ha hb hab =>
    h.2 _ (sort_mem ha) _ (sort_mem hb) (lt_of_le_of_ne hab.1 hab.2))

theorem sort_ge1 (p : n.Partition) : ∀ x ∈ p.parts.sort, 1 ≤ x :=
  fun x hx => p.parts_pos (sort_mem hx)

theorem E_pw (p : n.Partition) (h : DiffTwo p) : (E 1 p.parts.sort).Pairwise (· ≤ ·) :=
  List.isChain_iff_pairwise.1 (chain_E 1 _ (sort_pw2 p h).isChain)

theorem D_E_sort (p : n.Partition) (h : DiffTwo p) : D 1 (E 1 p.parts.sort) = p.parts.sort :=
  D_E 1 _ (sort_pw2 p h) (sort_ge1 p)

theorem bwdL_sum (p : n.Partition) (h : DiffTwo p) : (bwdL p).sum = n := by
  set c := p.parts.card
  have h1 := sum_map_add c (E 1 p.parts.sort)
  have h2 := sum_D 1 (E 1 p.parts.sort)
  rw [D_E_sort p h, sort_sum, length_E, sort_len] at h2
  rw [length_E, sort_len] at h1
  unfold bwdL
  nlinarith

theorem bwdL_pos (p : n.Partition) : ∀ x ∈ bwdL p, 0 < x := by
  intro x hx
  have hlen : 0 < (bwdL p).length := List.length_pos_of_mem hx
  unfold bwdL at hlen hx
  rw [List.length_map, length_E, sort_len] at hlen
  obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
  omega

theorem bwdL_pw (p : n.Partition) (h : DiffTwo p) : (bwdL p).Pairwise (· ≤ ·) :=
  (E_pw p h).map _ (fun a b hab => by omega)

def fwd (p : n.Partition) : n.Partition :=
  if h : AllGe p then
    ⟨(fwdL p : Multiset ℕ), fun hx => fwdL_pos p _ hx, by rw [Multiset.sum_coe]; exact fwdL_sum p h⟩
  else p

def bwd (p : n.Partition) : n.Partition :=
  if h : DiffTwo p then
    ⟨(bwdL p : Multiset ℕ), fun hx => bwdL_pos p _ hx, by rw [Multiset.sum_coe]; exact bwdL_sum p h⟩
  else p

theorem fwd_parts (p : n.Partition) (h : AllGe p) : (fwd p).parts = (fwdL p : Multiset ℕ) := by
  rw [fwd, dif_pos h]

theorem bwd_parts (p : n.Partition) (h : DiffTwo p) : (bwd p).parts = (bwdL p : Multiset ℕ) := by
  rw [bwd, dif_pos h]

theorem fwdL_len (p : n.Partition) : (fwdL p).length = p.parts.card := by
  rw [fwdL, length_D, List.length_map, sort_len]

theorem bwdL_len (p : n.Partition) : (bwdL p).length = p.parts.card := by
  rw [bwdL, List.length_map, length_E, sort_len]

theorem fwd_diff (p : n.Partition) (h : AllGe p) : DiffTwo (fwd p) := by
  rw [DiffTwo, fwd_parts p h, Multiset.coe_nodup]
  refine ⟨(fwdL_pw p).imp (fun hab => by omega), fun x hx y hy hxy => ?_⟩
  rcases pw_mem (fwdL_pw p) x hx y hy (by omega) with h1 | h1
  · exact h1
  · omega

theorem bwd_allGe (p : n.Partition) (h : DiffTwo p) : AllGe (bwd p) := by
  intro x hx
  rw [bwd_parts p h] at hx ⊢
  rw [Multiset.coe_card, bwdL_len]
  unfold bwdL at hx
  obtain ⟨z, _, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx)
  omega

theorem bwd_fwd (p : n.Partition) (h : AllGe p) : bwd (fwd p) = p := by
  apply Nat.Partition.ext
  rw [bwd_parts _ (fwd_diff p h), bwdL, fwd_parts p h, Multiset.coe_card, fwdL_len,
    sort_coe_of_pw ((fwdL_pw p).imp (fun hab => by omega)), fwdL, E_D,
    map_sub_add _ _ (fun x hx => h x (sort_mem hx)), Multiset.sort_eq]

theorem fwd_bwd (p : n.Partition) (h : DiffTwo p) : fwd (bwd p) = p := by
  apply Nat.Partition.ext
  rw [fwd_parts _ (bwd_allGe p h), fwdL, bwd_parts p h, Multiset.coe_card, bwdL_len,
    sort_coe_of_pw (bwdL_pw p h), bwdL, List.map_map]
  have : ((fun x => x - p.parts.card) ∘ (fun x => x + p.parts.card)) = id := by
    funext x; simp
  rw [this, List.map_id, D_E_sort p h, Multiset.sort_eq]

theorem fwd_card (p : n.Partition) (h : AllGe p) : (fwd p).parts.card = p.parts.card := by
  rw [fwd_parts p h, Multiset.coe_card, fwdL_len]

end bij

theorem solution' : ∀ n : ℕ, 1 ≤ n → a n =
    ∑ p ∈ Finset.univ.filter (fun p : n.Partition => DiffTwo p), p.parts.card := by
  intro n _
  unfold a
  have h1 : ∑ p ∈ Finset.univ.filter (fun p : n.Partition => NoLeg p), durfee p =
      ∑ p ∈ Finset.univ.filter (fun p : n.Partition => AllGe p), p.parts.card := by
    rw [Finset.filter_congr (fun p _ => noLeg_iff p)]
    exact Finset.sum_congr rfl (fun p hp => durfee_eq p (Finset.mem_filter.1 hp).2)
  rw [h1]
  apply Finset.sum_nbij' fwd bwd
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact fwd_diff p hp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact bwd_allGe p hp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact bwd_fwd p hp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact fwd_bwd p hp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact (fwd_card p hp).symm

end A268188Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a268188.main := A268188Proof.solution'
