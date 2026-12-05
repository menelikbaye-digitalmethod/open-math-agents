import FormalConjectures.ErdosProblems.«883»
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

-- Reduction Erdos883.erdos_883.parts.i.R3 of Erdős Problem 883 — i
-- Credit: @MBimrose
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Notation: D n = multiples of 2 or 3 in [1,n] (the extremal set), m = |D n \ A| (the holes of A).
-- Settled inside this file, with no hypothesis:
--   * lengths 3 and 5 (short_cycles, from the merged reduction R1, credit @MrSeizy);
--   * every A containing the standard ring (core_cycle, R1), in particular m = 0, for every n;
--   * every A that is not blocked, by the swap induction of R1 (swap_cycle);
--   * m ≤ 1 for every n ≥ 32 (one_hole_all);
--   * every m with 2^(2m+6) ≤ n (few_holes): logarithmically many holes.
-- Left as hypotheses, only for blocked sets of the critical size without the standard ring,
-- and stated as plain arithmetic (an injective cyclic sequence of consecutively coprime
-- members of A), with no graph theory:
--   H1: the finite range n < 32;
--   H2: the stability range, 2 ≤ m ≤ n/12 with n < 2^(2m+6);
--   H3: the far range, m > n/12.

open Finset SimpleGraph Erdos883
namespace OMA.R_Erdos883_erdos_883_parts_i_R3

-- The cyclic-order to cycleGraph construction, as in the merged reduction R1 (credit @MrSeizy).
theorem order_cycle {l : ℕ} {A : Finset ℕ} (hl : 2 < l) (ho : Odd l)
    (f : Fin l → ℕ) (hf : ∀ i, f i ∈ A) (hinj : Function.Injective f)
    (hstep : ∀ i j : Fin l, (i.val+1)%l = j.val → (f i).Coprime (f j)) :
    l ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  let g : cycleGraph l →g coprimeGraph.induce (A : Set ℕ) :=
    { toFun := fun i => ⟨f i, hf i⟩
      map_rel' := by
        intro i j h
        change coprimeGraph.Adj (f i) (f j)
        rw [coprimeGraph, fromRel_adj]
        refine ⟨fun e => h.ne (hinj e), ?_⟩
        rcases cycleGraph_adj'.mp h with hh | hh
        · right
          apply hstep
          have hz : NeZero l := ⟨by omega⟩
          have h1 : (1 : Fin l).val = 1 := by change 1 % l = 1; exact Nat.mod_eq_of_lt (by omega)
          have eq1 : _ - _ = (1 : Fin l) := Fin.ext (hh.trans h1.symm)
          have eq2 := congrArg Fin.val (sub_eq_iff_eq_add.mp eq1)
          simpa [Fin.val_add, h1, Nat.add_comm] using eq2.symm
        · left
          apply hstep
          have hz : NeZero l := ⟨by omega⟩
          have h1 : (1 : Fin l).val = 1 := by change 1 % l = 1; exact Nat.mod_eq_of_lt (by omega)
          have eq1 : _ - _ = (1 : Fin l) := Fin.ext (hh.trans h1.symm)
          have eq2 := congrArg Fin.val (sub_eq_iff_eq_add.mp eq1)
          simpa [Fin.val_add, h1, Nat.add_comm] using eq2.symm }
  exact ⟨(cycleGraph_isContained_iff hl).mp ⟨⟨g, fun _ _ h => hinj (congrArg Subtype.val h)⟩⟩, ho⟩


set_option maxHeartbeats 5000000 in
/-- Every admissible length three or five occurs at the strict density threshold
(from the merged reduction R1, credit @MrSeizy). -/
theorem short_cycles {n l : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hd : n/2+n/3-n/6 < A.card) (hlen : l = 3 ∨ l = 5) (hupper : l ≤ n/3+1) :
    l ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  -- A period of zero denotes an unshifted numerical interval.
  let edge (p r i j : ℕ) : Bool :=
    decide ((max i j - min i j) ∣ p^4 ∧ (r+i).Coprime (r+j))

  have edge_sound {p r i j t : ℕ} (h : edge p r i j) :
      (r + p*t + i).Coprime (r + p*t + j) := by
    obtain ⟨hd, hc⟩ := of_decide_eq_true h
    by_contra hn
    obtain ⟨q, hq, hi, hj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hdif : q ∣ max i j - min i j := by
      rcases le_total i j with hij | hji
      · rw [max_eq_right hij, min_eq_left hij]
        simpa [Nat.add_sub_add_left] using Nat.dvd_sub hj hi
      · rw [max_eq_left hji, min_eq_right hji]
        simpa [Nat.add_sub_add_left] using Nat.dvd_sub hi hj
    have hqp : q ∣ p := hq.dvd_of_dvd_pow (hdif.trans hd)
    have ht := dvd_mul_of_dvd_left hqp t
    apply (Nat.Prime.not_coprime_iff_dvd.mpr ?_) hc
    exact ⟨q, hq, (Nat.dvd_add_iff_left ht).mpr (by simpa [Nat.add_right_comm] using hi),
      (Nat.dvd_add_iff_left ht).mpr (by simpa [Nat.add_right_comm] using hj)⟩

  -- Each list gives the offsets in cyclic order, with no repeated closing vertex.
  let valid (p r l : ℕ) (row : List ℕ) : Bool :=
    decide (row.length = l) && decide row.Nodup &&
    (List.range l).all fun i => edge p r row[i]! row[(i+1)%l]!

  let Has (A : Finset ℕ) (l : ℕ) : Prop :=
    l ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths

  have valid_sound {p r t l : ℕ} {row : List ℕ} {A : Finset ℕ}
      (hl : 2 < l) (ho : Odd l) (hc : valid p r l row)
      (hm : ∀ i ∈ row, r+p*t+i ∈ A) : Has A l := by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hc
    obtain ⟨⟨hlen,hnd⟩,he⟩ := hc
    let f (i : Fin l) := r+p*t+row[i.val]!
    have hv (i : Fin l) : i.val < row.length := hlen ▸ i.isLt
    have hfi (i : Fin l) : row[i.val]! = row[i.val]'(hv i) := by simp [List.getElem?_eq_getElem (hv i)]
    have hf (i : Fin l) : f i ∈ A := hm _ (hfi i ▸ List.getElem_mem (hv i))
    have hinj : Function.Injective f := by
      intro i j hij
      have hh : row[i.val]! = row[j.val]! := Nat.add_left_cancel hij
      rw [hfi i, hfi j] at hh
      exact Fin.ext (List.Nodup.getElem_inj_iff hnd |>.mp hh)
    have hstep (i j : Fin l) (h : (i.val+1)%l = j.val) : (f i).Coprime (f j) := by
      have h' := he i.val i.isLt
      rw [h] at h'
      exact edge_sound h'
    exact order_cycle hl ho f hf hinj hstep

  -- A hitting set must meet the first row. In each branch, remove one
  -- of its elements and continue with the rows disjoint from that element.
  let covers (w k : ℕ) : List (List ℕ) → Bool :=
    Nat.rec (motive := fun _ => List (List ℕ) → Bool) (fun rows => !rows.isEmpty)
      (fun _ prev rows => match rows with
        | [] => false
        | row :: rest => (row.filter (· < w)).all fun x => prev (rest.filter fun a => !a.contains x)) k

  have covers_sound {w k : ℕ} {rows : List (List ℕ)} (h : covers w k rows)
      {D : Finset ℕ} (hD : D.card ≤ k) :
      ∃ row ∈ rows, ∀ x ∈ row, x < w → x ∉ D := by
    induction k generalizing rows D with
    | zero =>
      have h0 : D = ∅ := card_eq_zero.mp (by omega)
      cases rows with
      | nil => contradiction
      | cons a as => exact ⟨a, by simp, by simp [h0]⟩
    | succ k ih =>
      cases rows with
      | nil => contradiction
      | cons a as =>
        by_cases ha : ∀ x ∈ a, x < w → x ∉ D
        · exact ⟨a, by simp, ha⟩
        push Not at ha
        obtain ⟨x,hx,hw,hd⟩ := ha
        have h' := List.all_eq_true.mp h x (List.mem_filter.mpr ⟨hx, by simpa⟩)
        have hk : (D.erase x).card ≤ k := by rw [card_erase_of_mem hd]; omega
        obtain ⟨b, hb, hfree⟩ := ih h' hk
        obtain ⟨hb, hnx⟩ := List.mem_filter.mp hb
        refine ⟨b, by simp [hb], ?_⟩
        intro y hy hyw hyd
        have hne : y ≠ x := by
          rintro rfl
          exact (show y ∉ b by simpa using hnx) hy
        exact hfree y hy hyw (mem_erase.mpr ⟨hne,hyd⟩)

  let block (s w : ℕ) := Ico s (s+w)

  have apply_cover {p r t w k l : ℕ} {A : Finset ℕ} {rows : List (List ℕ)}
      (ho : Odd l) (hl : 2 < l) (hc : covers w k rows)
      (hv : rows.all (valid p r l))
      (extra : ∀ row ∈ rows, ∀ x ∈ row, w ≤ x → r+p*t+x ∈ A)
      (hd : ((block (r+p*t) w) \ A).card ≤ k) : Has A l := by
    let D := (range w).filter fun i => r+p*t+i ∉ A
    have hD : D.card ≤ k := by
      refine le_trans (card_le_card_of_injOn (fun i => r+p*t+i) (t := block (r+p*t) w \ A) ?_ ?_) hd
      · intro i hi
        obtain ⟨hi,hm⟩ := mem_filter.mp hi
        exact mem_sdiff.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (mem_range.mp hi) _⟩, hm⟩
      · intro i _ j _ he
        exact Nat.add_left_cancel he
    obtain ⟨row, hr, hs⟩ := covers_sound hc hD
    apply valid_sound hl ho (List.all_eq_true.mp hv row hr) (t := t)
    intro x hx
    by_cases h : x < w
    · by_contra hn
      exact hs x hx h (mem_filter.mpr ⟨mem_range.mpr h, hn⟩)
    · exact extra row hr x hx (by omega)

  let pop (A : Finset ℕ) (s w : ℕ) := ((block s w) ∩ A).card

  have pop_add (A : Finset ℕ) (s w v : ℕ) :
      pop A s (w+v) = pop A s w + pop A (s+w) v := by
    unfold pop
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      by_cases h : x ∈ A
      · simp [block, h]; omega
      · simp [block, h]
    · rw [Finset.disjoint_left]
      intro x hx hy
      have h1 := (mem_Ico.mp (mem_inter.mp hx).1).2
      have h2 := (mem_Ico.mp (mem_inter.mp hy).1).1
      omega

  have pop_one (A : Finset ℕ) (s : ℕ) : pop A s 1 ≤ 1 := by
    exact (card_le_card inter_subset_left).trans (by simp [block])

  let cert (p r w k l e : ℕ) (rows : List (List ℕ)) : Bool :=
    covers w k rows && rows.all (valid p r l) &&
    rows.all fun row => row.all fun x => decide (x < w ∨ x = e)

  have cert_bound {p s w k l e : ℕ} {rows : List (List ℕ)} {A : Finset ℕ}
      (hc : cert p (s%p) w k l e rows) (hl : 2 < l) (ho : Odd l)
      (he : w ≤ e → s+e ∈ A) (hn : ¬ Has A l) :
      pop A s w ≤ w - (k+1) := by
    simp only [cert, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hh,hv⟩,hx⟩ := hc
    by_contra! h
    have hcard := card_sdiff_add_card_inter (block s w) A
    change (block s w \ A).card + pop A s w = _ at hcard
    rw [show (block s w).card = w by simp [block]] at hcard
    have hs := Nat.mod_add_div s p
    apply hn
    apply apply_cover (t := s/p) ho hl hh (List.all_eq_true.mpr hv)
    · intro row hr x hm hw
      rw [hs]
      have hh' := hx row hr x hm
      obtain rfl : x = e := by omega
      exact he hw
    · rw [hs]
      omega

  -- Cyclic witnesses for the twelve-point windows. The shift has period 30,
  -- except for the class 14 modulo 30, where prime 7 is also needed.
  let deck : ℕ → ℕ → List (List ℕ)
    | 30, 0 => [[1,4,3,2,5], [6,7,9,8,11], [1,2,7,10,9], [1,3,8,11,10], [4,5,11,10,7],
        [3,5,4,9,8], [1,6,5,2,11], [1,4,3,7,6], [2,3,7,6,5], [1,6,5,9,10],
        [2,3,4,9,11], [2,5,9,8,11], [1,4,7,2,5], [1,2,3,4,9], [1,6,11,2,7],
        [1,2,11,8,9], [2,5,4,3,11], [2,7,4,3,11], [2,3,4,9,7], [2,5,9,4,7]]
    | 30, 6 => [[0,1,3,2,5], [6,7,9,8,11], [1,4,3,7,10], [2,5,10,9,11], [1,4,5,11,6],
        [4,5,9,8,7], [1,3,8,9,10], [2,3,11,6,7], [0,1,10,7,5], [2,3,8,9,7],
        [3,4,5,6,11], [1,2,11,10,9], [2,5,4,3,7], [1,2,11,8,3], [0,1,9,8,5],
        [1,6,11,2,7], [1,2,7,8,9], [2,3,8,9,5], [2,3,8,9,11], [2,7,4,5,11]]
    | 30, 12 => [[0,1,3,2,5], [4,7,6,11,9], [1,7,8,5,10], [2,3,11,8,7], [1,3,4,9,10],
        [2,5,10,9,11], [0,1,11,6,5], [3,4,9,8,5], [1,3,2,11,6], [1,2,7,8,9],
        [5,6,7,10,9], [1,6,11,8,7], [3,4,7,6,5], [0,1,9,4,5], [1,4,3,2,7],
        [1,2,11,8,9], [2,5,4,3,11], [2,3,4,9,7], [2,3,4,9,11], [2,7,4,5,11]]
    | 30, 18 => [[0,1,3,2,5], [4,7,6,11,9], [1,3,8,7,10], [2,5,9,8,11], [1,9,4,5,10],
        [5,10,7,6,11], [1,3,8,11,6], [3,7,4,9,8], [1,2,11,10,7], [3,4,9,10,11],
        [0,1,7,6,5], [2,3,7,4,5], [1,2,3,4,9], [2,3,7,6,11], [2,3,8,9,5],
        [0,1,11,2,5], [1,2,11,8,9], [1,4,9,8,7], [2,5,4,3,11], [4,7,6,5,9]]
    | 30, 24 => [[0,1,3,2,5], [4,7,11,8,9], [1,7,6,5,10], [2,3,11,10,7], [1,3,4,9,10],
        [2,5,9,8,11], [3,4,7,6,5], [0,1,10,11,5], [1,2,7,9,4], [1,2,11,8,3],
        [3,7,10,9,8], [0,1,9,8,5], [1,2,11,8,7], [3,4,5,10,11], [1,4,3,7,10],
        [2,7,4,5,11], [1,2,11,8,9], [2,3,4,9,5], [2,3,4,9,11], [2,5,9,4,7]]
    | 30, 2 => [[0,3,2,1,5], [6,9,8,7,11], [3,4,9,10,5], [0,1,11,10,9], [1,5,8,7,6],
        [2,7,6,3,11], [2,3,9,8,7], [2,5,4,9,11], [3,4,5,8,11], [0,1,6,7,3],
        [2,3,9,6,11], [0,1,2,7,5], [0,1,11,2,3], [0,3,2,1,9], [0,5,2,1,9],
        [0,1,2,7,9], [0,1,11,2,5], [0,3,7,2,5], [0,5,2,7,9], [1,6,7,2,11],
        [2,7,6,5,11]]
    | 30, 8 => [[0,3,2,1,5], [6,9,8,7,11], [3,4,9,10,5], [0,1,11,10,9], [1,3,8,7,6],
        [2,5,7,6,11], [2,3,9,8,11], [0,1,9,4,5], [3,4,5,10,11], [0,3,7,6,9],
        [5,8,7,9,10], [0,1,11,2,3], [0,1,11,8,5], [1,2,3,4,9], [2,5,4,9,11],
        [0,1,6,7,5], [0,1,6,7,9], [0,3,7,6,5], [1,2,11,7,6], [2,3,7,6,11]]
    | 210, 14 => [[0,3,2,1,5], [4,9,6,7,11], [1,8,3,10,9], [2,7,8,5,11], [0,5,11,10,9],
        [3,4,5,7,6], [0,1,8,11,3], [0,1,2,7,9], [1,2,11,4,5], [2,9,6,3,11],
        [5,8,7,9,10], [2,7,3,4,11], [0,1,8,7,5], [0,5,2,1,9], [0,1,2,7,3],
        [0,1,2,11,9], [0,5,3,2,9], [0,3,7,2,9], [0,3,11,2,5], [1,2,11,7,8]]
    | 210, 44 => [[0,3,2,1,5], [4,9,6,7,11], [1,8,3,10,9], [0,5,11,8,7], [2,7,3,10,11],
        [3,6,5,4,9], [1,8,7,2,9], [0,1,9,10,5], [1,3,4,11,8], [0,5,10,3,7],
        [1,2,11,4,5], [0,3,11,2,9], [1,2,7,6,3], [0,5,1,2,7], [0,1,2,11,7],
        [0,1,2,11,9], [0,7,3,2,9], [0,3,11,2,5], [0,7,5,2,9], [0,5,11,2,9]]
    | 210, 74 => [[0,3,2,1,5], [4,9,6,7,11], [1,8,5,10,9], [0,3,11,8,7], [2,3,11,10,9],
        [3,4,5,7,6], [1,5,2,11,8], [0,7,2,1,9], [0,5,11,4,9], [0,1,9,6,3],
        [0,7,5,2,9], [1,2,7,6,3], [0,1,5,6,7], [0,1,8,11,3], [0,1,2,11,7],
        [0,1,2,11,9], [0,5,3,2,9], [0,7,3,2,9], [0,3,11,2,5], [0,5,11,2,7]]
    | 210, 104 => [[0,3,2,1,5], [4,9,6,7,11], [3,9,8,5,10], [0,1,9,8,7], [2,7,3,10,11],
        [1,2,11,4,5], [0,3,11,4,5], [2,7,6,5,9], [0,1,3,6,7], [0,1,2,11,9],
        [5,8,7,11,10], [1,2,9,4,3], [0,1,9,4,5], [0,3,11,4,9], [1,2,7,6,5],
        [0,1,2,11,3], [0,1,2,11,7], [0,5,3,2,7], [0,7,3,2,9], [0,5,11,2,9]]
    | 210, 134 => [[0,3,2,1,5], [4,9,6,7,11], [1,8,3,10,9], [0,5,11,8,7], [2,7,3,10,11],
        [3,6,5,4,9], [1,8,7,2,9], [0,1,9,10,5], [1,3,4,11,8], [0,5,10,3,7],
        [1,2,11,4,5], [0,3,11,2,9], [1,2,7,6,3], [0,5,1,2,7], [0,1,2,11,7],
        [0,1,2,11,9], [0,7,3,2,9], [0,3,11,2,5], [0,7,5,2,9], [0,5,11,2,9]]
    | 210, 164 => [[0,3,2,1,5], [6,7,11,8,9], [3,9,4,5,10], [1,2,11,10,9], [0,3,10,11,7],
        [1,5,6,7,8], [0,7,5,4,9], [1,2,9,4,3], [3,6,5,11,8], [1,3,2,7,8],
        [0,1,2,11,5], [0,7,6,3,9], [0,1,9,4,5], [0,1,8,11,3], [2,5,4,3,7],
        [0,7,2,1,9], [0,1,2,11,7], [0,3,11,2,9], [0,5,11,2,7], [0,5,11,2,9]]
    | 210, 194 => [[0,3,2,1,5], [4,9,6,7,11], [1,8,3,10,9], [0,5,11,8,7], [2,7,3,10,11],
        [3,6,5,4,9], [1,2,7,9,8], [0,1,9,10,5], [1,3,4,11,8], [0,5,10,3,7],
        [1,2,11,4,5], [0,3,2,11,9], [1,2,7,6,3], [0,5,1,2,7], [0,1,2,11,7],
        [0,1,2,11,9], [0,7,2,3,9], [0,3,11,2,5], [0,7,2,5,9], [0,5,2,11,9]]
    | 30, 20 => [[0,3,2,1,9], [5,8,7,6,11], [3,4,9,10,11], [1,5,4,3,6], [1,2,7,8,11],
        [2,5,4,9,7], [0,1,11,10,9], [0,3,8,7,9], [2,5,6,3,11], [1,6,5,8,9],
        [0,1,2,7,3], [0,1,11,8,3], [1,6,5,2,11], [1,2,7,9,6], [2,5,4,3,7],
        [0,3,2,5,9], [1,5,2,7,6], [2,7,6,3,11], [2,5,4,9,11], [2,7,9,6,11]]
    | 30, 26 => [[0,3,2,1,5], [6,9,8,7,11], [3,4,5,10,9], [0,1,11,10,9], [1,3,8,7,6],
        [2,7,5,10,11], [2,3,9,6,11], [0,1,2,7,9], [3,4,5,11,8], [0,1,6,7,5],
        [2,3,9,8,7], [1,2,5,9,6], [0,1,11,2,3], [0,3,2,1,9], [0,1,11,2,5],
        [0,3,7,2,5], [0,5,2,7,9], [0,5,2,11,9], [1,6,7,2,11], [2,7,6,3,11]]
    | _, _ => []

  have twelve {A : Finset ℕ} {s : ℕ} (hs : s%6 = 0 ∨ s%6 = 2)
      (hn : ¬ Has A 5) : pop A s 12 ≤ 8 := by
    by_cases hbad : s%30 = 14
    ·
      apply cert_bound (p := 210) (e := 0) (k := 3) (rows := deck 210 (s%210)) (l := 5) (by
        have h : s%210 = 14 ∨ s%210 = 44 ∨ s%210 = 74 ∨ s%210 = 104 ∨ s%210 = 134 ∨ s%210 = 164 ∨ s%210 = 194 := by omega
        rcases h with h | h | h | h | h | h | h
        all_goals rw [h]
        all_goals decide +kernel) (by decide) (by decide) (by omega) hn
    ·
      apply cert_bound (p := 30) (e := 0) (k := 3) (rows := deck 30 (s%30)) (l := 5) (by
        have h : s%30 = 0 ∨ s%30 = 2 ∨ s%30 = 6 ∨ s%30 = 8 ∨ s%30 = 12 ∨ s%30 = 18 ∨ s%30 = 20 ∨ s%30 = 24 ∨ s%30 = 26 := by omega
        rcases h with h | h | h | h | h | h | h | h | h
        all_goals rw [h]
        all_goals decide +kernel) (by decide) (by decide) (by omega) hn
  have triBase6 {A : Finset ℕ} (hn : ¬ Has A 3) :
      pop A 1 6 ≤ 4 :=
    cert_bound (p := 0) (e := 0) (k := 1)
      (rows := [[0,1,2], [0,3,4], [1,2,4]])
      (by decide +kernel) (by decide) (by decide) (by omega) hn

  have triBase7 {A : Finset ℕ} (hn : ¬ Has A 3) :
      pop A 1 7 ≤ 4 :=
    cert_bound (p := 0) (e := 0) (k := 2)
      (rows := [[0,1,2], [3,4,6], [0,4,5], [0,3,6], [1,2,4], [1,2,6]])
      (by decide +kernel) (by decide) (by decide) (by omega) hn

  have triBase11 {A : Finset ℕ} (hn : ¬ Has A 3) :
      pop A 1 11 ≤ 7 :=
    cert_bound (p := 0) (e := 0) (k := 3)
      (rows := [[0,1,2], [3,4,6], [7,8,10], [0,4,5], [2,6,9], [0,1,6], [1,2,4]])
      (by decide +kernel) (by decide) (by decide) (by omega) hn

  have pentBase12 {A : Finset ℕ} (hn : ¬ Has A 5) :
      pop A 1 12 ≤ 8 :=
    cert_bound (p := 0) (e := 0) (k := 3)
      (rows := [[0,3,2,1,4], [5,6,8,7,10], [0,9,2,6,11], [1,4,10,9,8], [0,8,3,10,11],
          [0,6,5,4,7], [2,6,3,8,9], [2,7,4,11,10], [1,2,6,5,4], [0,8,7,2,9],
          [0,3,10,1,6], [0,3,8,1,6], [0,3,2,1,10], [0,3,8,1,4], [0,3,10,1,4],
          [1,4,2,3,8], [1,6,3,2,10], [1,8,3,2,10], [1,6,4,3,8], [1,6,4,3,10]])
      (by decide +kernel) (by decide) (by decide) (by omega) hn

  have path13at1 {A : Finset ℕ} (hp : 13 ∈ A) (hn : ¬ Has A 5) :
      pop A 1 12 ≤ 7 :=
    cert_bound (p := 0) (e := 12) (k := 4)
      (rows := [[0,1,2,3,12], [4,5,6,7,12], [8,9,10,11,12], [0,1,4,8,12], [2,3,4,8,12],
          [0,5,6,9,12], [2,7,10,11,12], [1,6,3,10,12], [4,7,0,9,12], [2,7,8,9,12],
          [0,5,10,11,12], [1,2,6,5,12], [0,3,8,7,12], [3,4,2,9,12], [1,4,3,8,12],
          [1,4,10,9,12], [1,6,3,8,12]])
      (by decide +kernel) (by decide) (by decide) (fun _ => hp) hn

  have path17at1 {A : Finset ℕ} (hp : 17 ∈ A) (hn : ¬ Has A 5) :
      pop A 1 12 ≤ 7 :=
    cert_bound (p := 0) (e := 16) (k := 4)
      (rows := [[0,1,2,3,16], [4,5,6,7,16], [8,9,10,11,16], [0,1,4,8,16], [2,3,4,8,16],
          [0,5,6,9,16], [2,7,10,11,16], [1,6,3,10,16], [4,7,0,9,16], [2,7,8,9,16],
          [0,5,10,11,16], [1,2,6,5,16], [0,3,8,7,16], [3,4,2,9,16], [1,4,3,8,16],
          [1,4,10,9,16], [1,6,3,8,16]])
      (by decide +kernel) (by decide) (by decide) (fun _ => hp) hn

  have path17at13 {A : Finset ℕ} (hp : 17 ∈ A) (hn : ¬ Has A 5) :
      pop A 13 4 ≤ 3 :=
    cert_bound (p := 0) (e := 4) (k := 0)
      (rows := [[0,1,2,3,4]])
      (by decide +kernel) (by decide) (by decide) (fun _ => hp) hn

  have path19at1 {A : Finset ℕ} (hp : 19 ∈ A) (hn : ¬ Has A 5) :
      pop A 1 12 ≤ 7 :=
    cert_bound (p := 0) (e := 18) (k := 4)
      (rows := [[0,1,2,3,18], [4,5,6,7,18], [8,9,10,11,18], [0,1,4,8,18], [2,3,4,8,18],
          [0,5,6,9,18], [2,7,10,11,18], [1,6,3,10,18], [4,7,0,9,18], [2,7,8,9,18],
          [0,5,10,11,18], [1,2,6,5,18], [0,3,8,7,18], [3,4,2,9,18], [1,4,3,8,18],
          [1,4,10,9,18], [1,6,3,8,18]])
      (by decide +kernel) (by decide) (by decide) (fun _ => hp) hn

  have path19at13 {A : Finset ℕ} (hp : 19 ∈ A) (hn : ¬ Has A 5) :
      pop A 13 6 ≤ 4 :=
    cert_bound (p := 0) (e := 6) (k := 1)
      (rows := [[0,1,2,3,6], [0,1,4,5,6], [2,3,4,5,6]])
      (by decide +kernel) (by decide) (by decide) (fun _ => hp) hn

  have path23at1 {A : Finset ℕ} (hp : 23 ∈ A) (hn : ¬ Has A 5) :
      pop A 1 12 ≤ 7 :=
    cert_bound (p := 0) (e := 22) (k := 4)
      (rows := [[0,1,2,3,22], [4,5,6,7,22], [8,9,10,11,22], [0,1,4,8,22], [2,3,4,8,22],
          [0,5,6,9,22], [2,7,10,11,22], [1,6,3,10,22], [4,7,0,9,22], [2,7,8,9,22],
          [0,5,10,11,22], [1,2,6,5,22], [0,3,8,7,22], [3,4,2,9,22], [1,4,3,8,22],
          [1,4,10,9,22], [1,6,3,8,22]])
      (by decide +kernel) (by decide) (by decide) (fun _ => hp) hn

  have path23at13 {A : Finset ℕ} (hp : 23 ∈ A) (hn : ¬ Has A 5) :
      pop A 13 6 ≤ 4 :=
    cert_bound (p := 0) (e := 10) (k := 1)
      (rows := [[0,1,2,3,10], [0,1,4,5,10], [2,3,4,5,10]])
      (by decide +kernel) (by decide) (by decide) (fun _ => hp) hn

  have path23at19 {A : Finset ℕ} (hp : 23 ∈ A) (hn : ¬ Has A 5) :
      pop A 19 4 ≤ 3 :=
    cert_bound (p := 0) (e := 4) (k := 0)
      (rows := [[0,1,2,3,4]])
      (by decide +kernel) (by decide) (by decide) (fun _ => hp) hn

  have six {A : Finset ℕ} {s : ℕ} (hs : s%6 = 0 ∨ s%6 = 2)
      (hn : ¬ Has A 3) : pop A s 6 ≤ 4 := by
    rcases hs with h | h
    · exact cert_bound (p := 6) (k := 1) (e := 0) (rows := [[1,2,3], [1,4,5], [2,3,5]])
        (by rw [h]; decide +kernel) (by decide) (by decide) (by omega) hn
    · exact cert_bound (p := 6) (k := 1) (e := 0) (rows := [[0,1,3], [1,2,5], [2,3,5]])
        (by rw [h]; decide +kernel) (by decide) (by decide) (by omega) hn

  let threshold (n : ℕ) := n/2 + n/3 - n/6

  have one_absent {A : Finset ℕ} {s : ℕ} (h : s ∉ A) : pop A s 1 = 0 := by
    simp [pop, block, Nat.Ico_succ_singleton, singleton_inter_of_notMem h]

  have propagate {A : Finset ℕ} {b : ℕ} (hb : b = 6 ∨ b = 12)
      (hstart : pop A 1 b ≤ threshold b)
      (hsmall : ∀ n, b < n → n < 2*b → (n%6 = 1 ∨ n%6 = 5) →
        pop A 1 (n-1) ≤ threshold (n-1) → pop A 1 n ≤ threshold n)
      (hwin : ∀ s, s%6 = 0 ∨ s%6 = 2 → pop A s b ≤ b/3*2) :
      ∀ n, b ≤ n → pop A 1 n ≤ threshold n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hbn
      obtain rfl | hn := eq_or_lt_of_le hbn
      · exact hstart
      have hprev := ih (n-1) (by omega) (by omega)
      by_cases hr : n%6 = 1 ∨ n%6 = 5
      · by_cases hsmallN : n < 2*b
        · exact hsmall n hn hsmallN hr hprev
        have hleft := ih (n-b) (by rcases hb with rfl | rfl <;> omega) (by omega)
        have hright := hwin (1+(n-b)) (by rcases hb with rfl | rfl <;> omega)
        have hsplit := pop_add A 1 (n-b) b
        rw [Nat.sub_add_cancel hbn] at hsplit
        unfold threshold at *
        rcases hb with rfl | rfl <;> omega
      · have hsplit := pop_add A 1 (n-1) 1
        have hright := pop_one A (1+(n-1))
        rw [Nat.sub_add_cancel (by omega)] at hsplit
        unfold threshold at *
        have hr' : n%6 = 0 ∨ n%6 = 2 ∨ n%6 = 3 ∨ n%6 = 4 := by omega
        rcases hr' with h | h | h | h <;> omega

  have triangle_bound {A : Finset ℕ} (hn : ¬ Has A 3) :
      ∀ n, 6 ≤ n → pop A 1 n ≤ threshold n := by
    apply propagate (Or.inl rfl) (triBase6 hn) _ (fun _ h => six h hn)
    intro n h1 h2 hr _
    have hh : n=7 ∨ n=11 := by omega
    rcases hh with rfl | rfl
    · exact triBase7 hn
    · exact triBase11 hn

  have pentagon_bound {A : Finset ℕ} (hn : ¬ Has A 5) :
      ∀ n, 12 ≤ n → pop A 1 n ≤ threshold n := by
    apply propagate (Or.inr rfl) (pentBase12 hn) _ (fun _ h => twelve h hn)
    intro n h1 h2 hr hprev
    by_cases hp : n ∈ A
    · have hlast := pop_one A n
      have hh : n=13 ∨ n=17 ∨ n=19 ∨ n=23 := by omega
      rcases hh with rfl | rfl | rfl | rfl
      · rw [show 13 = 12+1 by rfl, pop_add]
        exact Nat.add_le_add (path13at1 hp hn) hlast
      · rw [show 17 = (12+4)+1 by rfl, pop_add, pop_add]
        exact Nat.add_le_add (Nat.add_le_add (path17at1 hp hn) (path17at13 hp hn)) hlast
      · rw [show 19 = (12+6)+1 by rfl, pop_add, pop_add]
        exact Nat.add_le_add (Nat.add_le_add (path19at1 hp hn) (path19at13 hp hn)) hlast
      · rw [show 23 = ((12+6)+4)+1 by rfl, pop_add, pop_add, pop_add]
        exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (path23at1 hp hn)
          (path23at13 hp hn)) (path23at19 hp hn)) hlast
    · have hsplit := pop_add A 1 (n-1) 1
      rw [show n-1+1=n by omega, show 1+(n-1)=n by omega, one_absent hp] at hsplit
      unfold threshold at *
      rcases hr with hr | hr <;> omega

  have pop_full {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) :
      pop A 1 n = A.card := by
    have hsub : A ⊆ block 1 n := by
      intro a ha
      have := mem_Icc.mp (hA ha)
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    simp [pop, inter_eq_right.mpr hsub]
  rcases hlen with rfl | rfl
  · by_contra hn
    have h := triangle_bound hn n (by omega)
    rw [pop_full hA] at h
    exact hd.not_ge h
  · by_contra hn
    have h := pentagon_bound hn n (by omega)
    rw [pop_full hA] at h
    exact hd.not_ge h

set_option maxHeartbeats 800000 in
/-- The odd multiples of three, the indicated even connectors, and 2 suffice at every length
(from the merged reduction R1, credit @MrSeizy). -/
theorem core_cycle {n k : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hd : n/2+n/3-n/6 < A.card) (hk : 0 < k)
    (h2 : 2 ∈ A) (h3 : ∀ i < k, 6*i+3 ∈ A)
    (hb : ∀ i, i+1 < k → (if (6*i+4)%5 = 0 then 6*i+8 else 6*i+4) ∈ A) :
    2*k+1 ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  let Has (A : Finset ℕ) (l : ℕ) : Prop :=
    l ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths

  -- An alternating path on the odd multiples of three. Of the two possible
  -- even connectors in each gap, one avoids the only possible obstruction, 5.
  let connector (i : ℕ) := if (6*i+4)%5 = 0 then 6*i+8 else 6*i+4

  have five_gap (a : ℕ) (ha : a%5 ≠ 0) : a.Coprime (a+5) := by
    apply (Nat.coprime_sub_self_right (Nat.le_add_right a 5)).mp
    rw [Nat.add_sub_cancel_left]
    exact (Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => ha (Nat.mod_eq_zero_of_dvd h))).symm

  have connector_edges (i : ℕ) :
      (6*i+3).Coprime (connector i) ∧ (connector i).Coprime (6*(i+1)+3) := by
    unfold connector
    split_ifs with h
    · exact ⟨five_gap _ (by omega), by
        rw [show 6*(i+1)+3 = (6*i+8)+1 by omega]
        exact Nat.coprime_self_add_right.mpr (by simp)⟩
    · exact ⟨by change (6*i+3).Coprime ((6*i+3)+1); simp,
        by convert five_gap (6*i+4) h using 1; omega⟩

  have connector_bounds (i : ℕ) :
      6*i+4 ≤ connector i ∧ connector i ≤ 6*i+8 ∧ connector i % 2 = 0 := by
    unfold connector
    split <;> omega

  let ringVertex (k x i : ℕ) :=
    if i = 0 then x else if i = 2*k then 2 else
    if i%2 = 1 then 6*(i/2)+3 else connector (i/2-1)

  have ring_inj {k x : ℕ} (hx : x%2=1) (hx3 : x%3 ≠ 0) :
      Function.Injective (fun i : Fin (2*k+1) => ringVertex k x i.val) := by
    intro i j h
    change ringVertex k x i.val = ringVertex k x j.val at h
    have h₁ := connector_bounds (i.val/2-1)
    have h₂ := connector_bounds (j.val/2-1)
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    unfold ringVertex at h
    split_ifs at h <;> omega

  have ring_step {k x : ℕ} (hk : 0 < k) (hx : x.Coprime 2) (hx3 : x.Coprime 3)
      (i : Fin (2*k+1)) :
      (ringVertex k x i.val).Coprime (ringVertex k x ((i.val+1)%(2*k+1))) := by
    have hi := i.isLt
    by_cases hlast : i.val=2*k
    · simp [ringVertex, hlast, show 2*k ≠ 0 by omega, Nat.coprime_two_right.mp hx]
    rw [Nat.mod_eq_of_lt (show i.val+1 < 2*k+1 by omega)]
    by_cases hzero : i.val=0
    · simpa [ringVertex, hzero, show 1 ≠ 2*k by omega] using hx3
    by_cases hpen : i.val+1=2*k
    · have hodd : i.val%2=1 := by omega
      simp only [ringVertex, if_neg hzero, if_neg hlast, if_pos hodd, hpen,
        if_neg (show 2*k ≠ 0 by omega), if_true]
      exact Nat.coprime_two_right.mpr (by exact ⟨3*(i.val/2)+1, by omega⟩)
    simp only [ringVertex, if_neg hzero, if_neg hlast, if_neg hpen,
      if_neg (Nat.succ_ne_zero _)]
    by_cases ho : i.val%2=1
    · simp only [if_pos ho, if_neg (show (i.val+1)%2 ≠ 1 by omega)]
      rw [show (i.val+1)/2-1=i.val/2 by omega]
      exact (connector_edges _).1
    · simp only [if_neg ho, if_pos (show (i.val+1)%2=1 by omega)]
      rw [show (i.val+1)/2=i.val/2-1+1 by omega]
      exact (connector_edges _).2

  let core (k : ℕ) (A : Finset ℕ) : Prop :=
    2 ∈ A ∧ (∀ i < k, 6*i+3 ∈ A) ∧ (∀ i, i+1 < k → connector i ∈ A)

  have ring_cycle {k x : ℕ} {A : Finset ℕ} (hk : 0 < k) (hc : core k A)
      (hxA : x ∈ A) (hx : x%2=1) (hx3 : x%3 ≠ 0) : Has A (2*k+1) := by
    have hx2c := Nat.prime_two.coprime_iff_not_dvd.mpr
      (show ¬ 2 ∣ x from fun h => by have := Nat.mod_eq_zero_of_dvd h; omega)
    have hx3c := Nat.prime_three.coprime_iff_not_dvd.mpr
      (show ¬ 3 ∣ x from fun h => hx3 (Nat.mod_eq_zero_of_dvd h))
    refine order_cycle (by omega) ⟨k,rfl⟩ (fun i => ringVertex k x i.val) ?_ (ring_inj hx hx3) ?_
    · intro i
      have hi := i.isLt
      unfold ringVertex
      split_ifs
      · exact hxA
      · exact hc.1
      · exact hc.2.1 _ (by omega)
      · exact hc.2.2 _ (by omega)
    · intro i j h
      rw [← h]
      exact ring_step hk hx2c.symm hx3c.symm i
  let threshold (n : ℕ) := n/2 + n/3 - n/6

  let multiples (n : ℕ) := (Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)

  have multiples_card (n : ℕ) : (multiples n).card = threshold n := by
    induction n with
    | zero => decide
    | succ n ih =>
      by_cases h : 2 ∣ n+1 ∨ 3 ∣ n+1
      · have he : multiples (n+1) = insert (n+1) (multiples n) := by
          ext x
          simp only [multiples, mem_filter, mem_Icc, mem_insert]
          by_cases hx : x = n+1
          · subst x; simp [h]
          · omega
        have hn : n+1 ∉ multiples n := by simp [multiples]
        rw [he, card_insert_of_notMem hn, ih]
        unfold threshold
        have hmod := Nat.mod_lt n (by decide : 0 < 6)
        interval_cases hv : n%6 <;> omega
      · have he : multiples (n+1) = multiples n := by
          ext x
          simp only [multiples, mem_filter, mem_Icc]
          by_cases hx : x = n+1
          · subst x; simp [h]
          · omega
        rw [he, ih]
        unfold threshold
        have hmod := Nat.mod_lt n (by decide : 0 < 6)
        interval_cases hv : n%6 <;> omega

  have outside {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
      (hc : threshold n < A.card) : ∃ x ∈ A, x%2=1 ∧ x%3 ≠ 0 := by
    by_contra! hn
    have hsub : A ⊆ multiples n := by
      intro x hx
      refine mem_filter.mpr ⟨hA hx, ?_⟩
      have := hn x hx
      omega
    have := card_le_card hsub
    rw [multiples_card] at this
    omega

  obtain ⟨x,hx,hx2,hx3⟩ := outside hA hd
  exact ring_cycle hk ⟨h2, h3, hb⟩ hx hx2 hx3

/-- Cycles transfer along an injective coprimality-preserving map (from R1, credit @MrSeizy). -/
theorem transfer_cycle {A B : Finset ℕ} {l : ℕ} (hl : 2 < l)
    (f : ℕ → ℕ) (hm : ∀ a ∈ B, f a ∈ A) (hi : Set.InjOn f (B : Set ℕ))
    (hc : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → a.Coprime b → (f a).Coprime (f b))
    (h : l ∈ (coprimeGraph.induce (B : Set ℕ)).oddCycleLengths) :
    l ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  let g : coprimeGraph.induce (B : Set ℕ) →g coprimeGraph.induce (A : Set ℕ) :=
    { toFun := fun x => ⟨f x, hm x x.property⟩
      map_rel' := by
        intro x y hxy
        change coprimeGraph.Adj x.val y.val at hxy
        change coprimeGraph.Adj (f x.val) (f y.val)
        rw [coprimeGraph, fromRel_adj] at hxy ⊢
        refine ⟨fun e => hxy.1 (hi x.property y.property e), Or.inl ?_⟩
        obtain hab | hab := hxy.2
        · exact hc _ x.property _ y.property hxy.1 hab
        · exact hc _ x.property _ y.property hxy.1 hab.symm }
  have hcopy : (coprimeGraph.induce (B : Set ℕ)).IsContained
      (coprimeGraph.induce (A : Set ℕ)) :=
    ⟨⟨g, fun a b e => Subtype.ext (hi a.property b.property (congrArg Subtype.val e))⟩⟩
  exact ⟨(cycleGraph_isContained_iff hl).mp (((cycleGraph_isContained_iff hl).mpr h.1).trans hcopy), h.2⟩

/-- Swapping a dominated hub `u` for a missing `v` keeps the cycle (from R1, credit @MrSeizy). -/
theorem swap_cycle {A : Finset ℕ} {l u v : ℕ} (hl : 2 < l) (hu : u ∈ A)
    (hd : ∀ z ∈ A, z ≠ u → v.Coprime z → u.Coprime z)
    (h : l ∈ (coprimeGraph.induce (↑(insert v (A.erase u)) : Set ℕ)).oddCycleLengths) :
    l ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  let f (a : ℕ) := if a = v then u else a
  have om {a : ℕ} (ha : a ∈ insert v (A.erase u)) (hne : a ≠ v) : a ≠ u ∧ a ∈ A :=
    mem_erase.mp ((mem_insert.mp ha).resolve_left hne)
  refine transfer_cycle hl f ?_ ?_ ?_ h
  · intro a ha
    by_cases hv : a = v
    · simpa [f,hv] using hu
    · simpa [f,hv] using (om ha hv).2
  · intro a ha b hb he
    change f a = f b at he
    by_cases hav : a = v <;> by_cases hbv : b = v
    · exact hav.trans hbv.symm
    · exact False.elim ((om hb hbv).1 (by simpa [f,hav,hbv] using he.symm))
    · exact False.elim ((om ha hav).1 (by simpa [f,hav,hbv] using he))
    · simpa [f,hav,hbv] using he
  · intro a ha b hb hab he
    by_cases hav : a = v
    · subst a
      have hbv := hab.symm
      simpa [f,hbv] using hd b (om hb hbv).2 (om hb hbv).1 he
    by_cases hbv : b = v
    · subst b
      simpa [f,hav] using (hd a (om ha hav).2 (om ha hav).1 he.symm).symm
    · simpa [f,hav,hbv] using he

/- ## At most one hole: `one_hole_all`

Two families of rings are used, for `l = 2k+1`:
* the plain ring `u, 3, c 0, 9, c 1, …, c (k-2), 6k-3, E` with a hub `u` coprime to 6; the
  connector `c t ∈ {6t+4, 6t+8}` is replaced by `32` if it is the hole, and `E = 8` is replaced
  by `32` if `8` is the hole;
* the detour ring: the hole is `6a+3` with `a < k`; then there are two hubs `u₁ ≠ u₂`, and the
  segment `c (a-1), 6a+3, c a` is replaced by the detour `2, u₂, 32`. -/

namespace OneHole

lemma adj_of {A : Finset ℕ} {x y : (A : Set ℕ)} (hne : (x : ℕ) ≠ y)
    (hc : Nat.Coprime (x : ℕ) y) : (coprimeGraph.induce (A : Set ℕ)).Adj x y := by
  rw [induce_adj, coprimeGraph, fromRel_adj]
  exact ⟨hne, Or.inl hc⟩

/-- A walk along `f i, f (i+1), …, f (i+d)`. -/
lemma walk_of_fun (A : Finset ℕ) (f : ℕ → ℕ) :
    ∀ (d i : ℕ) (x y : (A : Set ℕ)), (x : ℕ) = f i → (y : ℕ) = f (i + d) →
      (∀ j, i ≤ j → j < i + d → f j ≠ f (j + 1) ∧ Nat.Coprime (f j) (f (j + 1))) →
      (∀ j, i ≤ j → j ≤ i + d → f j ∈ A) →
      ∃ q : (coprimeGraph.induce (A : Set ℕ)).Walk x y,
        q.support.map Subtype.val = (List.range' i (d + 1)).map f := by
  intro d
  induction d with
  | zero =>
    intro i x y hx hy _ _
    have : x = y := Subtype.ext (by rw [hx, hy]; rfl)
    subst this
    exact ⟨Walk.nil, by simp [hx]⟩
  | succ d ih =>
    intro i x y hx hy hadj hA
    let z : (A : Set ℕ) := ⟨f (i + 1), hA (i + 1) (by omega) (by omega)⟩
    obtain ⟨q, hq⟩ := ih (i + 1) z y rfl (by rw [hy]; congr 1; omega)
      (fun j h1 h2 => hadj j (by omega) (by omega)) (fun j h1 h2 => hA j (by omega) (by omega))
    have hxz : (coprimeGraph.induce (A : Set ℕ)).Adj x z := by
      obtain ⟨h1, h2⟩ := hadj i le_rfl (by omega)
      exact adj_of (by rw [hx]; exact h1) (by rw [hx]; exact h2)
    refine ⟨Walk.cons hxz q, ?_⟩
    rw [Walk.support_cons, List.map_cons, hq, List.range'_succ (n := d + 1), List.map_cons, hx]

/-- An injective cyclic sequence of pairwise-consecutively-coprime members of `A` gives a cycle. -/
lemma cycle_of_fun (A : Finset ℕ) (f : ℕ → ℕ) (m : ℕ) (hm : 3 ≤ m)
    (hA : ∀ i < m, f i ∈ A) (hinj : ∀ i < m, ∀ j < m, f i = f j → i = j)
    (hadj : ∀ i, i + 1 < m → Nat.Coprime (f i) (f (i + 1)))
    (hcl : Nat.Coprime (f (m - 1)) (f 0)) :
    m ∈ (coprimeGraph.induce (A : Set ℕ)).cycleLengths := by
  let v0 : (A : Set ℕ) := ⟨f 0, hA 0 (by omega)⟩
  let v1 : (A : Set ℕ) := ⟨f 1, hA 1 (by omega)⟩
  let vl : (A : Set ℕ) := ⟨f (m - 1), hA (m - 1) (by omega)⟩
  obtain ⟨q, hq⟩ := walk_of_fun A f (m - 2) 1 v1 vl rfl (by show f (m - 1) = _; congr 1; omega)
    (fun j h1 h2 => ⟨fun h => by have := hinj j (by omega) (j + 1) (by omega) h; omega,
      hadj j (by omega)⟩)
    (fun j h1 h2 => hA j (by omega))
  have h01 : (coprimeGraph.induce (A : Set ℕ)).Adj v0 v1 :=
    adj_of (fun h => by have := hinj 0 (by omega) 1 (by omega) h; omega) (hadj 0 (by omega))
  have hl0 : (coprimeGraph.induce (A : Set ℕ)).Adj vl v0 :=
    adj_of (fun h => by have := hinj (m - 1) (by omega) 0 (by omega) h; omega) hcl
  let p : (coprimeGraph.induce (A : Set ℕ)).Walk v0 vl := Walk.cons h01 q
  have hpsup : p.support.map Subtype.val = (List.range' 0 m).map f := by
    have : m = (m - 2 + 1) + 1 := by omega
    rw [this, List.range'_succ, List.map_cons]
    simp only [p, Walk.support_cons, List.map_cons, hq]
    rfl
  have hnd : ((List.range' 0 m).map f).Nodup := by
    refine List.Nodup.map_on ?_ (List.nodup_range' _)
    intro x hx y hy hxy
    rw [List.mem_range'_1] at hx hy
    exact hinj x (by omega) y (by omega) hxy
  have hpath : p.IsPath := by
    rw [Walk.isPath_def]
    rw [← hpsup] at hnd
    exact List.Nodup.of_map _ hnd
  refine ⟨vl, Walk.cons hl0 p, ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨hpath, ?_⟩
    intro he
    simp only [p, Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := hinj (m - 1) (by omega) 0 (by omega) (congrArg Subtype.val h1); omega
      · have := hinj (m - 1) (by omega) 1 (by omega) (congrArg Subtype.val h1); omega
    · have hs := Walk.snd_mem_support_of_mem_edges q he
      have : f 0 ∈ (List.range' 1 (m - 2 + 1)).map f := by
        rw [← hq]; exact List.mem_map_of_mem hs
      obtain ⟨j, hj, hj'⟩ := List.mem_map.mp this
      rw [List.mem_range'_1] at hj
      have := hinj j (by omega) 0 (by omega) hj'
      omega
  · have hlen : q.support.length = m - 1 := by
      have := congrArg List.length hq
      simp only [List.length_map, List.length_range'] at this
      omega
    rw [Walk.length_support] at hlen
    simp only [p, Walk.length_cons]
    omega

/- ### Coprimality helpers -/

lemma cop_near (a b : ℕ) (h : b = a + 1 ∨ (b = a + 5 ∧ a % 5 ≠ 0)) : Nat.Coprime a b := by
  rcases h with rfl | ⟨rfl, h5⟩
  · simp [Nat.Coprime, Nat.gcd_self_add_right]
  · rw [Nat.Coprime, Nat.gcd_self_add_right]
    have : ¬ 5 ∣ a := by omega
    exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 this))

lemma cop_pow (a b : ℕ) (h : a % 2 = 1 ∧ (b = 2 ∨ b = 8 ∨ b = 32)) : Nat.Coprime a b := by
  obtain ⟨ha, hb⟩ := h
  have h2 : Nat.Coprime a 2 := by
    have : ¬ 2 ∣ a := by omega
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 this)
  rcases hb with rfl | rfl | rfl
  · exact h2
  · exact h2.pow_right 3
  · exact h2.pow_right 5

lemma cop_hub (u x : ℕ) (hu : u % 3 ≠ 0) (hx : x = 3 ∨ x = 9) : Nat.Coprime u x := by
  have h3 : Nat.Coprime u 3 := by
    have : ¬ 3 ∣ u := by omega
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 this)
  rcases hx with rfl | rfl
  · exact h3
  · exact h3.pow_right 2

/- ### The rings -/

/-- The connector between `6t+3` and `6t+9`. -/
lemma conn_spec (t c : ℕ) (hc : c = if (6 * t + 4) % 5 = 0 then 6 * t + 8 else 6 * t + 4) :
    (c = 6 * t + 4 ∧ (6 * t + 4) % 5 ≠ 0) ∨ (c = 6 * t + 8 ∧ (6 * t + 4) % 5 = 0) := by
  subst hc
  split_ifs with h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩

/-- The plain ring of length `2k+1`, with the hole `h` patched by `32`. -/
lemma caseP (n k u h : ℕ) (A : Finset ℕ) (hn : 32 ≤ n) (hk : 1 ≤ k) (h6k : 6 * k ≤ n)
    (hu : u ∈ A) (hu2 : u % 2 = 1) (hu3 : u % 3 ≠ 0) (hh : ¬ (h % 6 = 3 ∧ h < 6 * k))
    (memA : ∀ v, 1 ≤ v → v ≤ n → (2 ∣ v ∨ 3 ∣ v) → v ≠ h → v ∈ A) :
    2 * k + 1 ∈ (coprimeGraph.induce (A : Set ℕ)).cycleLengths := by
  obtain ⟨cn, hcn0⟩ : ∃ cn : ℕ → ℕ, ∀ t,
      cn t = if (6 * t + 4) % 5 = 0 then 6 * t + 8 else 6 * t + 4 := ⟨_, fun _ => rfl⟩
  have hcn := fun t => conn_spec t (cn t) (hcn0 t)
  obtain ⟨rp, hrp⟩ : ∃ rp : ℕ → ℕ, ∀ i, rp i =
      if i = 0 then u
      else if i = 2 * k then (if h = 8 then 32 else 8)
      else if i % 2 = 1 then 6 * (i / 2) + 3
      else if cn (i / 2 - 1) = h then 32
      else cn (i / 2 - 1) := ⟨_, fun _ => rfl⟩
  apply cycle_of_fun A rp (2 * k + 1) (by omega)
  · intro i hi
    have := hcn (i / 2 - 1)
    rw [hrp i]
    split_ifs <;> first | exact hu | (apply memA <;> omega)
  · intro i hi j hj hij
    have := hcn (i / 2 - 1)
    have := hcn (j / 2 - 1)
    rw [hrp i, hrp j] at hij
    split_ifs at hij <;> omega
  · intro i hi
    have := hcn (i / 2 - 1)
    have := hcn ((i + 1) / 2 - 1)
    rw [hrp i, hrp (i + 1)]
    split_ifs <;>
    (first
      | (exfalso; omega)
      | exact cop_near _ _ (by omega)
      | exact (cop_near _ _ (by omega)).symm
      | exact cop_pow _ _ ⟨by omega, by omega⟩
      | exact (cop_pow _ _ ⟨by omega, by omega⟩).symm
      | exact cop_hub _ _ (by omega) (by omega)
      | exact (cop_hub _ _ (by omega) (by omega)).symm)
  · rw [hrp (2 * k + 1 - 1), hrp 0]
    split_ifs <;>
    (first
      | (exfalso; omega)
      | exact cop_near _ _ (by omega)
      | exact (cop_near _ _ (by omega)).symm
      | exact cop_pow _ _ ⟨by omega, by omega⟩
      | exact (cop_pow _ _ ⟨by omega, by omega⟩).symm
      | exact cop_hub _ _ (by omega) (by omega)
      | exact (cop_hub _ _ (by omega) (by omega)).symm)

/-- Each value of the detour ring, with its position. -/
lemma ringQ_cases (k a p u₁ u₂ i : ℕ) (cn rq : ℕ → ℕ)
    (hrq : ∀ i, rq i =
      if i = 0 then u₁
      else if i = 2 * k then 8
      else if i = p then 2
      else if i = p + 1 then u₂
      else if i = 2 * a + 2 then 32
      else if i % 2 = 1 then 6 * (i / 2) + 3
      else cn (i / 2 - 1)) :
    (i = 0 ∧ rq i = u₁) ∨ (i = 2 * k ∧ rq i = 8) ∨
    (i = p ∧ rq i = 2) ∨ (i = p + 1 ∧ rq i = u₂) ∨
    (i = 2 * a + 2 ∧ rq i = 32) ∨
    (i % 2 = 1 ∧ rq i = 6 * (i / 2) + 3) ∨
    (i % 2 = 0 ∧ 1 ≤ i ∧ rq i = cn (i / 2 - 1)) := by
  rw [hrq i]
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨h2, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩)))))

/-- Each value of the detour ring, with its position and the positions it avoids. -/
lemma ringQ_cases' (k a p u₁ u₂ i : ℕ) (cn rq : ℕ → ℕ)
    (hrq : ∀ i, rq i =
      if i = 0 then u₁
      else if i = 2 * k then 8
      else if i = p then 2
      else if i = p + 1 then u₂
      else if i = 2 * a + 2 then 32
      else if i % 2 = 1 then 6 * (i / 2) + 3
      else cn (i / 2 - 1)) :
    (i = 0 ∧ rq i = u₁) ∨ ((i ≠ 0 ∧ i = 2 * k) ∧ rq i = 8) ∨
    ((i ≠ 0 ∧ i ≠ 2 * k ∧ i = p) ∧ rq i = 2) ∨
    ((i ≠ 0 ∧ i ≠ 2 * k ∧ i ≠ p ∧ i = p + 1) ∧ rq i = u₂) ∨
    ((i ≠ 0 ∧ i ≠ 2 * k ∧ i ≠ p ∧ i ≠ p + 1 ∧ i = 2 * a + 2) ∧ rq i = 32) ∨
    ((i ≠ 0 ∧ i ≠ 2 * k ∧ i ≠ p ∧ i ≠ p + 1 ∧ i ≠ 2 * a + 2 ∧ i % 2 = 1) ∧
      rq i = 6 * (i / 2) + 3) ∨
    ((i ≠ 0 ∧ i ≠ 2 * k ∧ i ≠ p ∧ i ≠ p + 1 ∧ i ≠ 2 * a + 2 ∧ i % 2 = 0) ∧
      rq i = cn (i / 2 - 1)) := by
  rw [hrq i]
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨⟨h1, h2⟩, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨h1, h2, h3⟩, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨h1, h2, h3, h4⟩, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨h1, h2, h3, h4, h5⟩, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨h1, h2, h3, h4, h5, by omega⟩, rfl⟩)))))

set_option maxHeartbeats 4000000 in
lemma ringQ_adj (k a p u₁ u₂ : ℕ) (cn rq : ℕ → ℕ)
    (hcn : ∀ t, (cn t = 6 * t + 4 ∧ (6 * t + 4) % 5 ≠ 0) ∨
      (cn t = 6 * t + 8 ∧ (6 * t + 4) % 5 = 0))
    (hrq : ∀ i, rq i =
      if i = 0 then u₁
      else if i = 2 * k then 8
      else if i = p then 2
      else if i = p + 1 then u₂
      else if i = 2 * a + 2 then 32
      else if i % 2 = 1 then 6 * (i / 2) + 3
      else cn (i / 2 - 1))
    (hk : 2 ≤ k) (ha : a < k)
    (hp : (a = 0 ∧ p = 1) ∨ (1 ≤ a ∧ p = 2 * a))
    (h12 : u₁ % 2 = 1) (h13 : u₁ % 3 ≠ 0) (h22 : u₂ % 2 = 1) (h23 : u₂ % 3 ≠ 0) :
    ∀ i, i + 1 < 2 * k + 1 → Nat.Coprime (rq i) (rq (i + 1)) := by
  intro i hi
  have ci := hcn (i / 2 - 1)
  have cj := hcn ((i + 1) / 2 - 1)
  rcases ringQ_cases' k a p u₁ u₂ i cn rq hrq with ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ |
    ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ <;>
  rcases ringQ_cases' k a p u₁ u₂ (i + 1) cn rq hrq with ⟨c', e'⟩ | ⟨c', e'⟩ | ⟨c', e'⟩ |
    ⟨c', e'⟩ | ⟨c', e'⟩ | ⟨c', e'⟩ | ⟨c', e'⟩ <;>
  rw [e, e'] <;>
  (first
    | (exfalso; omega)
    | exact cop_near _ _ (by omega)
    | exact (cop_near _ _ (by omega)).symm
    | exact cop_pow _ _ ⟨by omega, by omega⟩
    | exact (cop_pow _ _ ⟨by omega, by omega⟩).symm
    | exact cop_hub _ _ (by omega) (by omega)
    | exact (cop_hub _ _ (by omega) (by omega)).symm)

lemma ringQ_inj (k a p u₁ u₂ : ℕ) (cn rq : ℕ → ℕ)
    (hcn : ∀ t, (cn t = 6 * t + 4 ∧ (6 * t + 4) % 5 ≠ 0) ∨
      (cn t = 6 * t + 8 ∧ (6 * t + 4) % 5 = 0))
    (hrq : ∀ i, rq i =
      if i = 0 then u₁
      else if i = 2 * k then 8
      else if i = p then 2
      else if i = p + 1 then u₂
      else if i = 2 * a + 2 then 32
      else if i % 2 = 1 then 6 * (i / 2) + 3
      else cn (i / 2 - 1))
    (hne : u₁ ≠ u₂)
    (h12 : u₁ % 2 = 1) (h13 : u₁ % 3 ≠ 0) (h22 : u₂ % 2 = 1) (h23 : u₂ % 3 ≠ 0) :
    ∀ i < 2 * k + 1, ∀ j < 2 * k + 1, rq i = rq j → i = j := by
  intro i hi j hj hij
  have ci := hcn (i / 2 - 1)
  have cj := hcn (j / 2 - 1)
  rcases ringQ_cases k a p u₁ u₂ i cn rq hrq with h | h | h | h | h | h | h <;>
  rcases ringQ_cases k a p u₁ u₂ j cn rq hrq with h' | h' | h' | h' | h' | h' | h' <;>
  omega

/-- The detour ring; `p` is the position of the vertex `2` (`p = 1` if `a = 0`, else `p = 2a`). -/
lemma caseQ_aux (n k a p u₁ u₂ : ℕ) (A : Finset ℕ) (hn : 32 ≤ n) (hk : 2 ≤ k) (h6k : 6 * k ≤ n)
    (ha : a < k) (hp : (a = 0 ∧ p = 1) ∨ (1 ≤ a ∧ p = 2 * a))
    (hu₁ : u₁ ∈ A) (hu₂ : u₂ ∈ A) (hne : u₁ ≠ u₂)
    (h12 : u₁ % 2 = 1) (h13 : u₁ % 3 ≠ 0) (h22 : u₂ % 2 = 1) (h23 : u₂ % 3 ≠ 0)
    (memA : ∀ v, 1 ≤ v → v ≤ n → (2 ∣ v ∨ 3 ∣ v) → v ≠ 6 * a + 3 → v ∈ A) :
    2 * k + 1 ∈ (coprimeGraph.induce (A : Set ℕ)).cycleLengths := by
  obtain ⟨cn, hcn0⟩ : ∃ cn : ℕ → ℕ, ∀ t,
      cn t = if (6 * t + 4) % 5 = 0 then 6 * t + 8 else 6 * t + 4 := ⟨_, fun _ => rfl⟩
  have hcn := fun t => conn_spec t (cn t) (hcn0 t)
  obtain ⟨rq, hrq⟩ : ∃ rq : ℕ → ℕ, ∀ i, rq i =
      if i = 0 then u₁
      else if i = 2 * k then 8
      else if i = p then 2
      else if i = p + 1 then u₂
      else if i = 2 * a + 2 then 32
      else if i % 2 = 1 then 6 * (i / 2) + 3
      else cn (i / 2 - 1) := ⟨_, fun _ => rfl⟩
  apply cycle_of_fun A rq (2 * k + 1) (by omega)
  · intro i hi
    have := hcn (i / 2 - 1)
    rw [hrq i]
    rcases hp with ⟨rfl, rfl⟩ | ⟨ha1, rfl⟩ <;>
    split_ifs <;> first | exact hu₁ | exact hu₂ | (apply memA <;> omega)
  · exact ringQ_inj k a p u₁ u₂ cn rq hcn hrq hne h12 h13 h22 h23
  · exact ringQ_adj k a p u₁ u₂ cn rq hcn hrq hk ha hp h12 h13 h22 h23
  · rw [hrq (2 * k + 1 - 1), hrq 0]
    rcases hp with ⟨rfl, rfl⟩ | ⟨ha1, rfl⟩ <;>
    split_ifs <;>
    (first
      | (exfalso; omega)
      | exact cop_near _ _ (by omega)
      | exact (cop_near _ _ (by omega)).symm
      | exact cop_pow _ _ ⟨by omega, by omega⟩
      | exact (cop_pow _ _ ⟨by omega, by omega⟩).symm
      | exact cop_hub _ _ (by omega) (by omega)
      | exact (cop_hub _ _ (by omega) (by omega)).symm)

/-- The triangle `u, 9, 8`. -/
lemma triangle98 (u : ℕ) (A : Finset ℕ) (hu : u ∈ A) (hu2 : u % 2 = 1) (hu3 : u % 3 ≠ 0)
    (h9 : 9 ∈ A) (h8 : 8 ∈ A) : 3 ∈ (coprimeGraph.induce (A : Set ℕ)).cycleLengths := by
  apply cycle_of_fun A (fun i => if i = 0 then u else if i = 1 then 9 else 8) 3 le_rfl
  · intro i hi
    split_ifs <;> assumption
  · intro i hi j hj hij
    split_ifs at hij <;> omega
  · intro i hi
    split_ifs <;>
    (first
      | (exfalso; omega)
      | exact cop_near _ _ (by omega)
      | exact (cop_near _ _ (by omega)).symm
      | exact cop_pow _ _ ⟨by omega, by omega⟩
      | exact (cop_pow _ _ ⟨by omega, by omega⟩).symm
      | exact cop_hub _ _ (by omega) (by omega)
      | exact (cop_hub _ _ (by omega) (by omega)).symm)
  · simp only [show (3 - 1 = 0) = False by decide, if_false, if_true]
    split_ifs <;>
    (first
      | (exfalso; omega)
      | exact cop_near _ _ (by omega)
      | exact (cop_near _ _ (by omega)).symm
      | exact cop_pow _ _ ⟨by omega, by omega⟩
      | exact (cop_pow _ _ ⟨by omega, by omega⟩).symm
      | exact cop_hub _ _ (by omega) (by omega)
      | exact (cop_hub _ _ (by omega) (by omega)).symm)

/- ### Counting -/

lemma card_D (n : ℕ) :
    ((Finset.Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)).card = n / 2 + n / 3 - n / 6 := by
  have hI : Finset.Icc 1 n = Finset.Ioc 0 n := by ext x; simp; omega
  rw [hI, Finset.filter_or, Finset.card_union, ← Finset.filter_and]
  have h6 : (Finset.Ioc 0 n).filter (fun x => 2 ∣ x ∧ 3 ∣ x)
      = (Finset.Ioc 0 n).filter (fun x => 6 ∣ x) := by
    apply Finset.filter_congr; intro x _; omega
  rw [h6, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div]

end OneHole

open OneHole in
/-- **one_hole_all.** If `32 ≤ n`, `|A| > n/2+n/3-n/6` and at most one multiple of 2 or 3 in
`[1,n]` is missing from `A`, then the coprime graph on `A` has every odd cycle length
`3 ≤ l ≤ n/3+1`. -/
theorem one_hole_all : ∀ n (A : Finset ℕ), 32 ≤ n → A ⊆ Finset.Icc 1 n →
    n/2+n/3-n/6 < A.card →
    (((Finset.Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)) \ A).card ≤ 1 →
    ∀ l, Odd l → 3 ≤ l → l ≤ n/3+1 → l ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  intro n A hn hA hcard hhole l hl hl3 hln
  refine ⟨?_, hl⟩
  obtain ⟨k, rfl⟩ := hl
  have hk : 1 ≤ k := by omega
  have h6k : 6 * k ≤ n := by omega
  set D := (Finset.Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x) with hD
  have hDc := card_D n
  rw [← hD] at hDc
  have e1 := Finset.card_sdiff_add_card_inter A D
  have e2 := Finset.card_sdiff_add_card_inter D A
  rw [Finset.inter_comm] at e2
  have hkey : 1 + (D \ A).card ≤ (A \ D).card := by omega
  -- elements of `A \ D` are hubs: coprime to 6
  have hub : ∀ u ∈ A \ D, u ∈ A ∧ u % 2 = 1 ∧ u % 3 ≠ 0 := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    have hu1 := hA hu.1
    rw [Finset.mem_Icc] at hu1
    have : ¬ (2 ∣ u ∨ 3 ∣ u) := fun h =>
      hu.2 (by rw [hD, Finset.mem_filter, Finset.mem_Icc]; exact ⟨hu1, h⟩)
    exact ⟨hu.1, by omega, by omega⟩
  have memD : ∀ v, 1 ≤ v → v ≤ n → (2 ∣ v ∨ 3 ∣ v) → v ∈ D := by
    intro v h1 h2 h3
    rw [hD, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨h1, h2⟩, h3⟩
  rcases Finset.eq_empty_or_nonempty (D \ A) with hE | ⟨h, hh⟩
  · -- no hole
    obtain ⟨u, hu⟩ : (A \ D).Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨huA, hu2, hu3⟩ := hub u hu
    apply caseP n k u 0 A hn hk h6k huA hu2 hu3 (by omega)
    intro v h1 h2 h3 _
    by_contra hv
    have : v ∈ D \ A := Finset.mem_sdiff.mpr ⟨memD v h1 h2 h3, hv⟩
    rw [hE] at this
    simp at this
  · -- exactly one hole `h`
    have huniq : ∀ v ∈ D \ A, v = h := fun v hv => Finset.card_le_one.mp hhole v hv h hh
    have memA : ∀ v, 1 ≤ v → v ≤ n → (2 ∣ v ∨ 3 ∣ v) → v ≠ h → v ∈ A := by
      intro v h1 h2 h3 hvh
      by_contra hv
      exact hvh (huniq v (Finset.mem_sdiff.mpr ⟨memD v h1 h2 h3, hv⟩))
    have hpos : 0 < (D \ A).card := Finset.card_pos.mpr ⟨h, hh⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (A \ D).card)
    obtain ⟨hu₁A, h12, h13⟩ := hub u₁ hu₁
    obtain ⟨hu₂A, h22, h23⟩ := hub u₂ hu₂
    by_cases hq : h % 6 = 3 ∧ h < 6 * k
    · have hh' : h = 6 * (h / 6) + 3 := by omega
      by_cases hk2 : 2 ≤ k
      · rw [hh'] at memA
        exact caseQ_aux n k (h / 6) (if h / 6 = 0 then 1 else 2 * (h / 6)) u₁ u₂ A hn hk2 h6k
          (by omega) (by split_ifs <;> omega) hu₁A hu₂A hne h12 h13 h22 h23 memA
      · have hk1 : k = 1 := by omega
        subst hk1
        exact triangle98 u₁ A hu₁A h12 h13 (memA 9 (by omega) (by omega) (by omega) (by omega))
          (memA 8 (by omega) (by omega) (by omega) (by omega))
    · exact caseP n k u₁ h A hn hk h6k hu₁A h12 h13 hq memA

/- ## Few holes: `few_holes`

Cycle shape (`l = 2k+1`):
  hub path `u_m, f, u_{m-1}, …, f, u_0` (hubs = members of `A` coprime to 6, links `f = 6·2^j`),
  then an odd power of two `p0`,
  then the chain `e, c, …, c, z0` through odd multiples of three, ending at `z0 = 3^(b+1) ∈ A`;
  the cycle closes with the edge `z0 — u_m` (a hub is coprime to `3^(b+1)`).
Chain connectors are the standard ones in `{6i-2, 6i+2}`; when a standard connector is missing,
or an odd multiple of three is skipped, a fresh odd power of two `2^(2a+1)` is used. Odd powers
of two are never standard connectors (`std_not_OP`), so the two families never collide. -/

namespace FewHoles

/-- A duplicate-free list in `A`, consecutive entries coprime and the last coprime to the first,
of odd length at least three, is an odd cycle. -/
theorem list_cycle {A : Finset ℕ} (C : List ℕ) (a : ℕ) (ha : C.head? = some a)
    (hnd : C.Nodup) (hA : ∀ x ∈ C, x ∈ A) (hch : (C ++ [a]).IsChain Nat.Coprime)
    (hl : 2 < C.length) (ho : Odd C.length) :
    C.length ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  have hstep : ∀ i (h : i + 1 < (C ++ [a]).length),
      Nat.Coprime (C ++ [a])[i] (C ++ [a])[i+1] := by
    intro i h
    exact List.isChain_iff_getElem.mp hch i h
  refine order_cycle hl ho (fun i => C[i]) (fun i => hA _ (List.getElem_mem _)) ?_ ?_
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  · intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    by_cases hlast : i.val + 1 < C.length
    · have := hstep i.val (by simp only [List.length_append, List.length_singleton]; omega)
      rw [Nat.mod_eq_of_lt hlast] at hij
      simp only [List.getElem_append_left (by omega : i.val < C.length),
        List.getElem_append_left (by omega : i.val + 1 < C.length)] at this
      simpa [← hij] using this
    · have hi' : i.val + 1 = C.length := by omega
      rw [hi', Nat.mod_self] at hij
      have := hstep i.val (by simp only [List.length_append, List.length_singleton]; omega)
      simp only [List.getElem_append_left (by omega : i.val < C.length)] at this
      rw [List.getElem_append_right (by omega)] at this
      simp only [hi', Nat.sub_self, List.getElem_cons_zero] at this
      have h0 : C[0]'(by omega) = a := by
        rw [List.head?_eq_getElem?] at ha
        simpa [List.getElem?_eq_getElem (by omega : 0 < C.length)] using ha
      simpa [← hij, h0] using this

/- ### Arithmetic of connectors. The standard connector between `6i-3` and `6i+3` is
`if (6*i-2) % 5 = 0 then 6*i+2 else 6*i-2`; the odd powers of two are `2^1, 2^3, …`. -/

theorem cop_near (a b : ℕ) (_hab : a ≤ b)
    (hd : b - a = 1 ∨ (b - a = 5 ∧ ¬ 5 ∣ a)) : Nat.Coprime a b := by
  apply Nat.coprime_of_dvd
  intro p hp ha hb
  have hsub : p ∣ b - a := Nat.dvd_sub hb ha
  rcases hd with h1 | ⟨h5, hn5⟩
  · rw [h1] at hsub
    exact hp.one_lt.ne' (Nat.dvd_one.mp hsub)
  · rw [h5] at hsub
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp hsub
    subst this
    exact hn5 ha

theorem std_cop_left {i : ℕ} (hi : 1 ≤ i) (s : ℕ)
    (hs : s = if (6*i-2) % 5 = 0 then 6*i+2 else 6*i-2) : Nat.Coprime s (6*i-3) := by
  subst hs
  split_ifs with h
  · exact (cop_near _ _ (by omega) (Or.inr ⟨by omega, by omega⟩)).symm
  · exact (cop_near _ _ (by omega) (Or.inl (by omega))).symm

theorem std_cop_right {i : ℕ} (hi : 1 ≤ i) (s : ℕ)
    (hs : s = if (6*i-2) % 5 = 0 then 6*i+2 else 6*i-2) : Nat.Coprime s (6*i+3) := by
  subst hs
  split_ifs with h
  · exact cop_near _ _ (by omega) (Or.inl (by omega))
  · exact cop_near _ _ (by omega) (Or.inr ⟨by omega, by omega⟩)

theorem std_ge (i : ℕ) (hi : 1 ≤ i) (s : ℕ)
    (hs : s = if (6*i-2) % 5 = 0 then 6*i+2 else 6*i-2) : 6*i ≤ s + 2 ∧ s ≤ 6*i+2 := by
  subst hs; split_ifs <;> omega

theorem std_even (i : ℕ) (hi : 1 ≤ i) (s : ℕ)
    (hs : s = if (6*i-2) % 5 = 0 then 6*i+2 else 6*i-2) : Even s ∧ ¬ 3 ∣ s := by
  subst hs
  split_ifs
  · exact ⟨⟨3*i+1, by omega⟩, by omega⟩
  · exact ⟨⟨3*i-1, by omega⟩, by omega⟩

theorem oddpow_mod (a : ℕ) : 2^(2*a+1) % 30 = 2 ∨ 2^(2*a+1) % 30 = 8 := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    have : 2^(2*(a+1)+1) = 4 * 2^(2*a+1) := by ring
    rw [this]; omega

theorem mem_OP {T q : ℕ} :
    q ∈ ((range T).image (fun a => 2^(2*a+1))) ↔ ∃ a < T, 2^(2*a+1) = q := by
  simp

theorem OP_props {T q : ℕ} (hq : q ∈ ((range T).image (fun a => 2^(2*a+1)))) :
    Even q ∧ ¬ 3 ∣ q ∧ (∀ x, Odd x → Nat.Coprime q x) := by
  obtain ⟨a, -, rfl⟩ := mem_OP.mp hq
  have hm := oddpow_mod a
  refine ⟨⟨2^(2*a), by ring⟩, by omega, fun x hx => ?_⟩
  apply Nat.Coprime.pow_left
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
    rcases hx with ⟨r, rfl⟩; omega)

theorem std_not_OP {T i : ℕ} (hi : 1 ≤ i) (s : ℕ)
    (hs : s = if (6*i-2) % 5 = 0 then 6*i+2 else 6*i-2) :
    s ∉ ((range T).image (fun a => 2^(2*a+1))) := by
  intro h
  obtain ⟨a, -, ha⟩ := mem_OP.mp h
  have hm := oddpow_mod a
  rw [ha] at hm
  subst hs
  split_ifs at hm with h5 <;> omega

/- ### Bookkeeping for the chain. The credit after `R` blocks is
`cr R = 1 + [z0 + 3 ≤ 6R] + #(holes below 6R-3 that are not odd powers of two)`. -/

theorem cnt_succ (A : Finset ℕ) (z0 R : ℕ) :
    ((range (R+1)).filter (fun i => 6*i+3 ∈ A ∧ 6*i+3 ≠ z0)).card =
      ((range R).filter (fun i => 6*i+3 ∈ A ∧ 6*i+3 ≠ z0)).card +
        (if 6*R+3 ∈ A ∧ 6*R+3 ≠ z0 then 1 else 0) := by
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

theorem Hs_mono (A : Finset ℕ) (n T R : ℕ) :
    ((((Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)) \ A) \
        ((range T).image (fun a => 2^(2*a+1)))).filter (fun x => x + 3 ≤ 6*R) ⊆
    ((((Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)) \ A) \
        ((range T).image (fun a => 2^(2*a+1)))).filter (fun x => x + 3 ≤ 6*(R+1)) := by
  intro x hx
  simp only [mem_filter] at hx ⊢
  exact ⟨hx.1, by omega⟩

theorem cr_mono (A : Finset ℕ) (n T z0 R : ℕ) (cr : ℕ → ℕ)
    (hcrd : ∀ R, cr R = 1 + (if z0 + 3 ≤ 6*R then 1 else 0) +
      (((((Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)) \ A) \
        ((range T).image (fun a => 2^(2*a+1)))).filter (fun x => x + 3 ≤ 6*R)).card) :
    cr R ≤ cr (R+1) := by
  rw [hcrd R, hcrd (R+1)]
  have := card_le_card (Hs_mono A n T R)
  split_ifs <;> omega

theorem cr_step_hole (A : Finset ℕ) (n T z0 R y : ℕ) (cr : ℕ → ℕ)
    (hcrd : ∀ R, cr R = 1 + (if z0 + 3 ≤ 6*R then 1 else 0) +
      (((((Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)) \ A) \
        ((range T).image (fun a => 2^(2*a+1)))).filter (fun x => x + 3 ≤ 6*R)).card)
    (hy : y ∈ (((Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)) \ A) \
      ((range T).image (fun a => 2^(2*a+1))))
    (h1 : 6*R < y + 3) (h2 : y + 3 ≤ 6*(R+1)) : cr R + 1 ≤ cr (R+1) := by
  have hss : ((((Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)) \ A) \
        ((range T).image (fun a => 2^(2*a+1)))).filter (fun x => x + 3 ≤ 6*R) ⊂
      ((((Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)) \ A) \
        ((range T).image (fun a => 2^(2*a+1)))).filter (fun x => x + 3 ≤ 6*(R+1)) := by
    rw [Finset.ssubset_iff_of_subset (Hs_mono A n T R)]
    refine ⟨y, ?_, ?_⟩
    · simp only [mem_filter]; exact ⟨hy, h2⟩
    · simp only [mem_filter]; omega
  have := card_lt_card hss
  rw [hcrd R, hcrd (R+1)]
  split_ifs <;> omega

theorem cr_step_z0 (A : Finset ℕ) (n T z0 R : ℕ) (cr : ℕ → ℕ)
    (hcrd : ∀ R, cr R = 1 + (if z0 + 3 ≤ 6*R then 1 else 0) +
      (((((Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)) \ A) \
        ((range T).image (fun a => 2^(2*a+1)))).filter (fun x => x + 3 ≤ 6*R)).card)
    (hz : z0 = 6*R+3) :
    cr R + 1 ≤ cr (R+1) := by
  rw [hcrd R, hcrd (R+1)]
  have := card_le_card (Hs_mono A n T R)
  split_ifs <;> omega

theorem getLast?_cons2 (a b : ℕ) (M : List ℕ) (hM : M ≠ []) :
    (a :: b :: M).getLast? = M.getLast? := by
  obtain ⟨c, M', rfl⟩ := List.exists_cons_of_ne_nil hM
  simp [List.getLast?_cons_cons]

/- ### The chain through the odd multiples of three -/

/-- The chain: a path `e, …, z0` through the usable odd multiples of three `6i+3`, `i < R`
(at most `K` of them besides `z0`), using standard connectors where possible and fresh odd
powers of two from `Pool` elsewhere. -/
theorem chain_build (A : Finset ℕ) (n T K z0 : ℕ) (Pool : Finset ℕ) (cr : ℕ → ℕ)
    (hcrd : ∀ R, cr R = 1 + (if z0 + 3 ≤ 6*R then 1 else 0) +
      (((((Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)) \ A) \
        ((range T).image (fun a => 2^(2*a+1)))).filter (fun x => x + 3 ≤ 6*R)).card)
    (hz3 : 3 ∣ z0) (hzo : Odd z0) (hzA : z0 ∈ A)
    (hPA : Pool ⊆ A) (hPO : Pool ⊆ ((range T).image (fun a => 2^(2*a+1))))
    (hcap : ∀ R, 6*R ≤ n+3 → cr R ≤ Pool.card) :
    ∀ R, 6*R ≤ n+3 → ∃ (M : List ℕ) (e s : ℕ) (Pu : Finset ℕ),
      M.head? = some e ∧ M.getLast? = some z0 ∧ M.Nodup ∧ M.IsChain Nat.Coprime ∧
      (∀ x ∈ M, x ∈ A) ∧ M.length = 2*s+1 ∧
      s = min K (((range R).filter (fun i => 6*i+3 ∈ A ∧ 6*i+3 ≠ z0)).card) ∧
      Pu ⊆ Pool ∧ Odd e ∧
      (∀ z ∈ M, z = z0 ∨ (3 ∣ z ∧ Odd z ∧ z+3 ≤ 6*R) ∨
        (Even z ∧ ¬ 3 ∣ z ∧ z ∉ ((range T).image (fun a => 2^(2*a+1))) ∧ z+4 ≤ 6*R) ∨
        z ∈ Pu) ∧
      (s < K → Pu.card + (if 1 ≤ R ∧ e + 3 = 6*R then 0 else 1) ≤ cr R) := by
  intro R
  induction R with
  | zero =>
    intro _
    refine ⟨[z0], z0, 0, ∅, rfl, rfl, List.nodup_singleton _, List.IsChain.singleton _,
      by simpa using hzA, rfl, by simp, by simp, hzo, by simp, ?_⟩
    intro _
    rw [hcrd 0]
    simp
  | succ R ih =>
    intro hR
    obtain ⟨M, e, s, Pu, hhead, hlast, hnd, hch, hMA, hlen, hs, hPu, he, hmem, hcr⟩ :=
      ih (by omega)
    obtain ⟨sR, hsR⟩ : ∃ sR : ℕ, sR = (if (6*R-2) % 5 = 0 then 6*R+2 else 6*R-2) := ⟨_, rfl⟩
    have hMne : M ≠ [] := by rintro rfl; simp at hhead
    have hcs := cnt_succ A z0 R
    have hcrm := cr_mono A n T z0 R cr hcrd
    have hxD : 6*R+3 ∈ ((Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)) := by
      simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, Or.inr ⟨2*R+1, by ring⟩⟩
    have hxodd : Odd (6*R+3) := ⟨3*R+1, by ring⟩
    have hxOP : 6*R+3 ∉ ((range T).image (fun a => 2^(2*a+1))) := fun h => by
      obtain ⟨r, hr⟩ := (OP_props h).1; omega
    by_cases hB : (6*R+3 ∈ A ∧ 6*R+3 ≠ z0) ∧ s < K
    · obtain ⟨⟨hxA, hxz⟩, hsK⟩ := hB
      have hcnt : ((range (R+1)).filter (fun i => 6*i+3 ∈ A ∧ 6*i+3 ≠ z0)).card =
          ((range R).filter (fun i => 6*i+3 ∈ A ∧ 6*i+3 ≠ z0)).card + 1 := by
        rw [hcs, if_pos ⟨hxA, hxz⟩]
      -- the new odd vertex is not yet in the chain
      have hxM : 6*R+3 ∉ M := by
        intro hx
        rcases hmem _ hx with h | h | h | h
        · exact hxz h
        · omega
        · exact (Nat.not_even_iff_odd.mpr hxodd) h.1
        · obtain ⟨r, hr⟩ := (OP_props (hPO (hPu h))).1; obtain ⟨r', hr'⟩ := hxodd; omega
      have hsC : s = ((range R).filter (fun i => 6*i+3 ∈ A ∧ 6*i+3 ≠ z0)).card := by
        rw [hs]; omega
      by_cases hnat : 1 ≤ R ∧ e + 3 = 6*R ∧ sR ∈ A
      · obtain ⟨hR1, heR, hstdA⟩ := hnat
        obtain ⟨hev, hn3⟩ := std_even R hR1 sR hsR
        have hsb := std_ge R hR1 sR hsR
        have hstdM : sR ∉ M := by
          intro hx
          rcases hmem _ hx with h | h | h | h
          · subst h; exact (Nat.not_even_iff_odd.mpr hzo) hev
          · exact (Nat.not_even_iff_odd.mpr h.2.1) hev
          · omega
          · exact std_not_OP hR1 sR hsR (hPO (hPu h))
        refine ⟨(6*R+3) :: sR :: M, 6*R+3, s+1, Pu, rfl, ?_, ?_, ?_, ?_, ?_, ?_, hPu, hxodd,
          ?_, ?_⟩
        · rw [getLast?_cons2 _ _ _ hMne, hlast]
        · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hstdM, hnd⟩⟩
          simp only [List.mem_cons, not_or]
          refine ⟨fun h => (Nat.not_even_iff_odd.mpr hxodd) (h ▸ hev), hxM⟩
        · rw [List.isChain_cons, List.isChain_cons]
          refine ⟨?_, ?_, hch⟩
          · intro y hy; simp at hy; subst hy
            exact (std_cop_right hR1 _ hsR).symm
          · intro y hy; rw [hhead] at hy
            obtain rfl : e = y := by simpa using hy
            rw [show e = 6*R-3 by omega]; exact std_cop_left hR1 sR hsR
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact hxA
          · exact hstdA
          · exact hMA x hx
        · simp [hlen]; ring
        · rw [hcnt]; omega
        · intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | rfl | hz
          · exact Or.inr (Or.inl ⟨⟨2*R+1, by ring⟩, hxodd, by omega⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨hev, hn3, std_not_OP hR1 _ hsR, by omega⟩))
          · rcases hmem z hz with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨h.1, h.2.1, by omega⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, by omega⟩))
            · exact Or.inr (Or.inr (Or.inr h))
        · intro _
          have h1 := hcr hsK
          rw [if_pos ⟨by omega, by omega⟩]
          have h2 : (if 1 ≤ R ∧ e + 3 = 6 * R then 0 else 1) = 0 := if_pos ⟨hR1, heR⟩
          omega
      · -- a fresh odd power of two is needed
        have hneed : Pu.card + 1 ≤ cr (R+1) := by
          by_cases hpend : 1 ≤ R ∧ e + 3 = 6*R
          · have hstd : sR ∉ A := fun h => hnat ⟨hpend.1, hpend.2, h⟩
            have h1 := hcr hsK
            rw [if_pos hpend] at h1
            have hsb := std_ge R hpend.1 sR hsR
            have hstdD : sR ∈ (((Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)) \ A) \
                ((range T).image (fun a => 2^(2*a+1))) := by
              simp only [mem_sdiff, mem_filter, mem_Icc]
              refine ⟨⟨⟨⟨by omega, by omega⟩,
                Or.inl (std_even R hpend.1 sR hsR).1.two_dvd⟩, hstd⟩,
                std_not_OP hpend.1 sR hsR⟩
            have := cr_step_hole A n T z0 R _ cr hcrd hstdD (by omega) (by omega)
            omega
          · have h1 := hcr hsK
            rw [if_neg hpend] at h1
            omega
        have hlt : Pu.card < Pool.card := by have := hcap (R+1) hR; omega
        obtain ⟨q, hqP, hqPu⟩ : ∃ q ∈ Pool, q ∉ Pu := by
          by_contra hcon
          push_neg at hcon
          have := card_le_card (show Pool ⊆ Pu from hcon)
          omega
        obtain ⟨hqev, hq3, hqcop⟩ := OP_props (hPO hqP)
        have hqM : q ∉ M := by
          intro hx
          rcases hmem _ hx with h | h | h | h
          · subst h; exact (Nat.not_even_iff_odd.mpr hzo) hqev
          · exact (Nat.not_even_iff_odd.mpr h.2.1) hqev
          · exact h.2.2.1 (hPO hqP)
          · exact hqPu h
        refine ⟨(6*R+3) :: q :: M, 6*R+3, s+1, insert q Pu, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
          insert_subset hqP hPu, hxodd, ?_, ?_⟩
        · rw [getLast?_cons2 _ _ _ hMne, hlast]
        · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hqM, hnd⟩⟩
          simp only [List.mem_cons, not_or]
          refine ⟨fun h => (Nat.not_even_iff_odd.mpr hxodd) (h ▸ hqev), hxM⟩
        · rw [List.isChain_cons, List.isChain_cons]
          refine ⟨?_, ?_, hch⟩
          · intro y hy; simp at hy; subst hy
            exact (hqcop _ hxodd).symm
          · intro y hy; rw [hhead] at hy; simp at hy; subst hy
            exact hqcop _ he
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact hxA
          · exact hPA hqP
          · exact hMA x hx
        · simp [hlen]; ring
        · rw [hcnt]; omega
        · intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | rfl | hz
          · exact Or.inr (Or.inl ⟨⟨2*R+1, by ring⟩, hxodd, by omega⟩)
          · exact Or.inr (Or.inr (Or.inr (mem_insert_self _ _)))
          · rcases hmem z hz with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨h.1, h.2.1, by omega⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, by omega⟩))
            · exact Or.inr (Or.inr (Or.inr (mem_insert_of_mem h)))
        · intro _
          rw [if_pos ⟨by omega, by omega⟩, card_insert_of_notMem hqPu]
          omega
    · -- nothing appended
      refine ⟨M, e, s, Pu, hhead, hlast, hnd, hch, hMA, hlen, ?_, hPu, he, ?_, ?_⟩
      · rw [hcs]
        split_ifs with hc
        · have : K ≤ s := by
            by_contra hh; exact hB ⟨hc, by omega⟩
          omega
        · simpa using hs
      · intro z hz
        rcases hmem z hz with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h.1, h.2.1, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr h))
      · intro hsK
        have hnc : ¬ (6*R+3 ∈ A ∧ 6*R+3 ≠ z0) := fun h => hB ⟨h, hsK⟩
        have hinc : cr R + 1 ≤ cr (R+1) := by
          by_cases hxA : 6*R+3 ∈ A
          · have : z0 = 6*R+3 := by by_contra hh; exact hnc ⟨hxA, Ne.symm hh⟩
            exact cr_step_z0 A n T z0 R cr hcrd this
          · exact cr_step_hole A n T z0 R (6*R+3) cr hcrd
              (by simp only [mem_sdiff]; exact ⟨⟨hxD, hxA⟩, hxOP⟩) (by omega) (by omega)
        have h1 := hcr hsK
        split_ifs at h1 ⊢ <;> omega

/- ### The path through the hubs -/

/-- `m+1` hubs joined by `m` links, every link coprime to every hub. -/
theorem hub_path (Hb F : Finset ℕ) (hdisj : Disjoint Hb F)
    (hcop : ∀ u ∈ Hb, ∀ f ∈ F, Nat.Coprime u f) :
    ∀ m, m + 1 ≤ Hb.card → m ≤ F.card → ∃ (P : List ℕ) (u : ℕ) (Hu Fu : Finset ℕ),
      P.head? = some u ∧ u ∈ Hb ∧ (∀ v ∈ P.getLast?, v ∈ Hb) ∧ P.Nodup ∧
      P.IsChain Nat.Coprime ∧ P.length = 2*m+1 ∧ Hu ⊆ Hb ∧ Fu ⊆ F ∧ Hu.card = m+1 ∧
      Fu.card = m ∧ ∀ z ∈ P, z ∈ Hu ∨ z ∈ Fu := by
  intro m
  induction m with
  | zero =>
    intro h1 _
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < Hb.card)
    refine ⟨[u], u, {u}, ∅, rfl, hu, by simpa using hu, List.nodup_singleton _,
      List.IsChain.singleton _, rfl, by simpa using hu, empty_subset _, rfl, rfl, by simp⟩
  | succ m ih =>
    intro h1 h2
    obtain ⟨P, u, Hu, Fu, hhead, hu, hlast, hnd, hch, hlen, hHu, hFu, hcH, hcF, hmem⟩ :=
      ih (by omega) (by omega)
    obtain ⟨u', hu'H, hu'n⟩ : ∃ u' ∈ Hb, u' ∉ Hu := by
      by_contra hcon; push_neg at hcon
      have := card_le_card (show Hb ⊆ Hu from hcon); omega
    obtain ⟨f, hfF, hfn⟩ : ∃ f ∈ F, f ∉ Fu := by
      by_contra hcon; push_neg at hcon
      have := card_le_card (show F ⊆ Fu from hcon); omega
    have hPne : P ≠ [] := by rintro rfl; simp at hhead
    have hu'P : u' ∉ P := by
      intro h
      rcases hmem _ h with h | h
      · exact hu'n h
      · exact disjoint_left.mp hdisj hu'H (hFu h)
    have hfP : f ∉ P := by
      intro h
      rcases hmem _ h with h | h
      · exact disjoint_left.mp hdisj (hHu h) hfF
      · exact hfn h
    refine ⟨u' :: f :: P, u', insert u' Hu, insert f Fu, rfl, hu'H, ?_, ?_, ?_, ?_,
      insert_subset hu'H hHu, insert_subset hfF hFu, by rw [card_insert_of_notMem hu'n, hcH],
      by rw [card_insert_of_notMem hfn, hcF], ?_⟩
    · rw [getLast?_cons2 _ _ _ hPne]; exact hlast
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hfP, hnd⟩⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => disjoint_left.mp hdisj hu'H (h ▸ hfF), hu'P⟩
    · rw [List.isChain_cons, List.isChain_cons]
      refine ⟨?_, ?_, hch⟩
      · intro y hy; simp at hy; subst hy; exact hcop _ hu'H _ hfF
      · intro y hy; rw [hhead] at hy
        obtain rfl : u = y := by simpa using hy
        exact (hcop _ hu _ hfF).symm
    · simp [hlen]; ring
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact Or.inl (mem_insert_self _ _)
      · exact Or.inr (mem_insert_self _ _)
      · rcases hmem z hz with h | h
        · exact Or.inl (mem_insert_of_mem h)
        · exact Or.inr (mem_insert_of_mem h)

/-- Gluing: hub path `P`, then `p0`, then the chain `M`, closing from `z0` back to the hub. -/
theorem assemble {A : Finset ℕ} (M P : List ℕ) (e z0 u p0 : ℕ)
    (hMh : M.head? = some e) (hMl : M.getLast? = some z0) (hPh : P.head? = some u)
    (hPl : ∀ v ∈ P.getLast?, Nat.Coprime v p0)
    (hMnd : M.Nodup) (hPnd : P.Nodup) (hMc : M.IsChain Nat.Coprime)
    (hPc : P.IsChain Nat.Coprime) (hp0e : Nat.Coprime p0 e) (hz0u : Nat.Coprime z0 u)
    (hp0M : p0 ∉ M) (hp0P : p0 ∉ P) (hdisj : ∀ x ∈ P, x ∉ M)
    (hA : ∀ x ∈ M, x ∈ A) (hA' : ∀ x ∈ P, x ∈ A) (hp0A : p0 ∈ A)
    (hlen : 2 < P.length + M.length + 1) (hodd : Odd (P.length + M.length + 1)) :
    P.length + M.length + 1 ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  have hPne : P ≠ [] := by rintro rfl; simp at hPh
  have hMne : M ≠ [] := by rintro rfl; simp at hMh
  have hC : (P ++ p0 :: M).length = P.length + M.length + 1 := by simp; ring
  rw [← hC]
  apply list_cycle (P ++ p0 :: M) u
  · obtain ⟨a, P', rfl⟩ := List.exists_cons_of_ne_nil hPne
    simpa using hPh
  · rw [List.nodup_append]
    refine ⟨hPnd, List.nodup_cons.mpr ⟨hp0M, hMnd⟩, ?_⟩
    intro a ha b hb hab
    subst hab
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hp0P ha
    · exact hdisj a ha hb
  · intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact hA' x hx
    · exact hp0A
    · exact hA x hx
  · rw [List.append_assoc, List.cons_append, List.isChain_append]
    refine ⟨hPc, ?_, ?_⟩
    · rw [List.isChain_cons]
      refine ⟨?_, ?_⟩
      · intro y hy
        obtain ⟨a, M', rfl⟩ := List.exists_cons_of_ne_nil hMne
        simp at hMh hy; subst hMh; subst hy; exact hp0e
      · rw [List.isChain_append]
        refine ⟨hMc, List.IsChain.singleton _, ?_⟩
        intro x hx y hy
        rw [hMl] at hx; simp at hx hy; subst hx; subst hy; exact hz0u
    · intro x hx y hy
      simp at hy; subst hy
      exact hPl x hx
  · omega
  · rw [hC]; exact hodd

/- ### Counting -/

/-- The extremal set has exactly `n/2 + n/3 - n/6` elements. -/
theorem D_card (n : ℕ) :
    ((Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)).card = n/2 + n/3 - n/6 := by
  have hunion : ((Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)) =
      ((Ioc 0 n).filter fun x => 2 ∣ x) ∪ ((Ioc 0 n).filter fun x => 3 ∣ x) := by
    ext x
    simp only [mem_filter, mem_union, mem_Ioc, mem_Icc]
    omega
  have hinter : ((Ioc 0 n).filter fun x => 2 ∣ x) ∩ ((Ioc 0 n).filter fun x => 3 ∣ x)
      = (Ioc 0 n).filter fun x => 6 ∣ x := by
    ext x
    simp only [mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨h, h2⟩, ⟨-, h3⟩⟩
      refine ⟨h, ?_⟩
      have h23 : Nat.lcm 2 3 = 6 := by decide
      have hl : Nat.lcm 2 3 ∣ x := Nat.lcm_dvd h2 h3
      rwa [h23] at hl
    · rintro ⟨h, h6⟩
      exact ⟨⟨h, (by decide : 2 ∣ 6).trans h6⟩, ⟨h, (by decide : 3 ∣ 6).trans h6⟩⟩
  have hcu := Finset.card_union_add_card_inter ((Ioc 0 n).filter fun x => 2 ∣ x)
    ((Ioc 0 n).filter fun x => 3 ∣ x)
  rw [hinter, ← hunion, Nat.Ioc_filter_dvd_card_eq_div n 2, Nat.Ioc_filter_dvd_card_eq_div n 3,
    Nat.Ioc_filter_dvd_card_eq_div n 6] at hcu
  omega

theorem cop_prime_of_not_dvd {p u : ℕ} (hp : p.Prime) (h : ¬ p ∣ u) : Nat.Coprime u p :=
  Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)

theorem pow2_le {a n t : ℕ} (ha : a ≤ 2*t+6) (hn : 2^(2*t+6) ≤ n) : 2^a ≤ n :=
  le_trans (Nat.pow_le_pow_right (by norm_num) ha) hn

theorem bad_bound (A : Finset ℕ) (n z0 N : ℕ) (hN : 6*N ≤ n+3) :
    N ≤ ((range N).filter (fun i => 6*i+3 ∈ A ∧ 6*i+3 ≠ z0)).card +
      (((Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)) \ A).card + 1 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := range N)
    (p := fun i => 6*i+3 ∈ A ∧ 6*i+3 ≠ z0)
  have h2 : ((range N).filter (fun i => ¬ (6*i+3 ∈ A ∧ 6*i+3 ≠ z0))).card ≤
      (insert z0 (((Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)) \ A)).card := by
    apply card_le_card_of_injOn (fun i => 6*i+3)
    · intro i hi
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hi
      simp only [coe_insert, coe_sdiff, Set.mem_insert_iff, Set.mem_diff, mem_coe]
      by_cases hz : 6*i+3 = z0
      · exact Or.inl hz
      · right
        refine ⟨?_, fun h => hi.2 ⟨h, hz⟩⟩
        simp only [mem_filter, mem_Icc]
        exact ⟨⟨by omega, by omega⟩, Or.inr ⟨2*i+1, by ring⟩⟩
    · intro i _ j _ h
      simp only at h
      omega
  have h3 := card_insert_le z0 (((Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)) \ A)
  simp only [card_range] at h1
  omega

end FewHoles

open FewHoles in
/-- **few_holes.** If `|A| > n/2+n/3-n/6`, at most `t` elements of the extremal set
`{x ≤ n : 2 ∣ x ∨ 3 ∣ x}` are missing from `A`, and `n ≥ 2^(2t+6)`, then the coprime graph on `A`
contains every odd cycle length `3 ≤ l ≤ n/3+1`. -/
theorem few_holes : ∀ n t (A : Finset ℕ), 2^(2*t+6) ≤ n → A ⊆ Finset.Icc 1 n →
    n/2+n/3-n/6 < A.card →
    (((Finset.Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)) \ A).card ≤ t →
    ∀ l, Odd l → 3 ≤ l → l ≤ n/3+1 →
      l ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  intro n t A hn hA hcard ht l hl hl3 hln
  obtain ⟨k, rfl⟩ := hl
  have hk1 : 1 ≤ k := by omega
  have hkn : 6*k ≤ n := by omega
  have hDc := D_card n
  set Dn := (Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x) with hDn
  set H := Dn \ A with hH
  -- hubs
  set Hb := A \ Dn with hHb
  have hHbc : H.card + 1 ≤ Hb.card := by
    have e1 : (A ∩ Dn).card + Hb.card = A.card := card_inter_add_card_sdiff A Dn
    have e2 : (Dn ∩ A).card + H.card = Dn.card := card_inter_add_card_sdiff Dn A
    rw [inter_comm] at e2
    omega
  have hub : ∀ u ∈ Hb, u ∈ A ∧ ¬ 2 ∣ u ∧ ¬ 3 ∣ u := by
    intro u hu
    rw [hHb, mem_sdiff] at hu
    have hu1 := hA hu.1
    simp only [hDn, mem_filter, not_and, not_or] at hu
    exact ⟨hu.1, hu.2 hu1⟩
  -- the power of three
  obtain ⟨b, hb, hzA⟩ : ∃ b < t+1, 3^(b+1) ∈ A := by
    by_contra hcon
    push_neg at hcon
    have hsub : (range (t+1)).image (fun b => 3^(b+1)) ⊆ H := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      rw [mem_range] at hb
      rw [hH, mem_sdiff]
      refine ⟨?_, hcon b hb⟩
      simp only [hDn, mem_filter, mem_Icc]
      refine ⟨⟨Nat.one_le_pow _ _ (by norm_num), ?_⟩, Or.inr (dvd_pow_self 3 (by omega))⟩
      calc 3^(b+1) ≤ 4^(b+1) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2^(2*(b+1)) := by rw [pow_mul]; norm_num
        _ ≤ n := pow2_le (by omega) hn
    have := card_le_card hsub
    rw [card_image_of_injective _ (fun x y h => by
      simpa using Nat.pow_right_injective (le_refl 2) (Nat.pow_right_injective
        (by norm_num : 2 ≤ 3) h |> congrArg (2^·)))] at this
    simp at this
    omega
  set z0 := 3^(b+1) with hz0
  have hz3 : 3 ∣ z0 := dvd_pow_self 3 (by omega)
  have hzo : Odd z0 := Odd.pow (by decide)
  -- the odd powers of two
  set T := t+3 with hT
  have hOPD : ((range T).image (fun a => 2^(2*a+1))) ⊆ Dn := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := mem_OP.mp hq
    simp only [hDn, mem_filter, mem_Icc]
    exact ⟨⟨Nat.one_le_pow _ _ (by norm_num), pow2_le (by omega) hn⟩,
      Or.inl (dvd_pow_self 2 (by omega))⟩
  have hOPc : ((range T).image (fun a => 2^(2*a+1))).card = T := by
    rw [card_image_of_injective, card_range]
    intro x y h
    have := Nat.pow_right_injective (le_refl 2) h
    omega
  have hOPsplit := card_inter_add_card_sdiff ((range T).image (fun a => 2^(2*a+1))) A
  have hOPA : ((range T).image (fun a => 2^(2*a+1))) \ A ⊆ H := fun x hx => by
    rw [mem_sdiff] at hx; rw [hH, mem_sdiff]; exact ⟨hOPD hx.1, hx.2⟩
  have hHsplit : (H \ ((range T).image (fun a => 2^(2*a+1)))).card +
      (((range T).image (fun a => 2^(2*a+1))) \ A).card ≤ H.card := by
    have := card_sdiff_add_card_inter H ((range T).image (fun a => 2^(2*a+1)))
    have hsub : ((range T).image (fun a => 2^(2*a+1))) \ A ⊆
        H ∩ ((range T).image (fun a => 2^(2*a+1))) := fun x hx =>
      mem_inter.mpr ⟨hOPA hx, (mem_sdiff.mp hx).1⟩
    have := card_le_card hsub
    omega
  obtain ⟨p0, hp0⟩ : (((range T).image (fun a => 2^(2*a+1))) ∩ A).Nonempty := by
    rw [← card_pos]
    have := card_le_card hOPA
    omega
  set Pool := (((range T).image (fun a => 2^(2*a+1))) ∩ A).erase p0 with hPool
  have hPoolc : Pool.card + 1 = (((range T).image (fun a => 2^(2*a+1))) ∩ A).card :=
    card_erase_add_one hp0
  have hPA : Pool ⊆ A := fun x hx => (mem_inter.mp (mem_of_mem_erase hx)).2
  have hPO : Pool ⊆ ((range T).image (fun a => 2^(2*a+1))) :=
    fun x hx => (mem_inter.mp (mem_of_mem_erase hx)).1
  obtain ⟨cr, hcrd⟩ : ∃ cr : ℕ → ℕ, ∀ R, cr R = 1 + (if z0 + 3 ≤ 6*R then 1 else 0) +
      ((H \ ((range T).image (fun a => 2^(2*a+1)))).filter (fun x => x + 3 ≤ 6*R)).card :=
    ⟨_, fun _ => rfl⟩
  have hcap : ∀ R, 6*R ≤ n+3 → cr R ≤ Pool.card := by
    intro R _
    have : ((H \ ((range T).image (fun a => 2^(2*a+1)))).filter (fun x => x + 3 ≤ 6*R)).card ≤
        (H \ ((range T).image (fun a => 2^(2*a+1)))).card := card_le_card (filter_subset _ _)
    rw [hcrd R]
    split_ifs <;> omega
  -- the chain
  set N := (n+3)/6 with hNdef
  have hN : 6*N ≤ n+3 := by omega
  obtain ⟨M, e, s, Pu, hMh, hMl, hMnd, hMc, hMA, hMlen, hs, hPu, he, hmem, -⟩ :=
    chain_build A n T (k-1) z0 Pool cr hcrd hz3 hzo hzA hPA hPO hcap N hN
  have hbad : N ≤ ((range N).filter (fun i => 6*i+3 ∈ A ∧ 6*i+3 ≠ z0)).card + H.card + 1 :=
    bad_bound A n z0 N hN
  have hm' : k - 1 - s ≤ H.card := by
    rw [hs]
    have : k ≤ N := by omega
    omega
  -- the hub links
  set F := ((range (2*t+1)).image (fun j => 6 * 2^j)) ∩ A with hF
  have hFD : (range (2*t+1)).image (fun j => 6 * 2^j) ⊆ Dn := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hj
    simp only [hDn, mem_filter, mem_Icc]
    refine ⟨⟨Nat.succ_le_of_lt (by positivity), ?_⟩, Or.inl ⟨3 * 2^j, by ring⟩⟩
    calc 6 * 2^j ≤ 2^3 * 2^j := by norm_num
      _ = 2^(j+3) := by ring
      _ ≤ n := pow2_le (by omega) hn
  have hFc : H.card ≤ F.card := by
    have hc : ((range (2*t+1)).image (fun j => 6 * 2^j)).card = 2*t+1 := by
      rw [card_image_of_injective, card_range]
      intro x y h
      have h' : 2^x = 2^y := by simpa using h
      exact Nat.pow_right_injective (le_refl 2) h'
    have e1 := card_inter_add_card_sdiff ((range (2*t+1)).image (fun j => 6 * 2^j)) A
    have hsub : ((range (2*t+1)).image (fun j => 6 * 2^j)) \ A ⊆ H := fun x hx => by
      rw [mem_sdiff] at hx; rw [hH, mem_sdiff]; exact ⟨hFD hx.1, hx.2⟩
    have := card_le_card hsub
    rw [hF]
    omega
  have hFprop : ∀ f ∈ F, f ∈ A ∧ 2 ∣ f ∧ 3 ∣ f ∧ ∀ u, ¬ 2 ∣ u → ¬ 3 ∣ u → Nat.Coprime u f := by
    intro f hf
    rw [hF, mem_inter] at hf
    obtain ⟨j, -, rfl⟩ := mem_image.mp hf.1
    refine ⟨hf.2, ⟨3 * 2^j, by ring⟩, ⟨2 * 2^j, by ring⟩, fun u h2 h3 => ?_⟩
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.mul_right (cop_prime_of_not_dvd Nat.prime_two h2)
        (cop_prime_of_not_dvd Nat.prime_three h3)
    · exact Nat.Coprime.pow_right _ (cop_prime_of_not_dvd Nat.prime_two h2)
  have hdisjHF : Disjoint Hb F := by
    rw [Finset.disjoint_left]
    intro x hx hxF
    exact (hub x hx).2.1 (hFprop x hxF).2.1
  obtain ⟨P, u, Hu, Fu, hPh, hu, hPl, hPnd, hPc, hPlen, hHu, hFu, -, -, hPmem⟩ :=
    hub_path Hb F hdisjHF (fun u hu f hf => (hFprop f hf).2.2.2 u (hub u hu).2.1 (hub u hu).2.2)
      (k - 1 - s) (by omega) (by omega)
  -- facts about p0
  have hp0OP : p0 ∈ ((range T).image (fun a => 2^(2*a+1))) := (mem_inter.mp hp0).1
  obtain ⟨hp0ev, hp03, hp0cop⟩ := OP_props hp0OP
  have hoddHub : ∀ v ∈ Hb, Odd v := fun v hv => Nat.odd_iff.mpr (by
    have := (hub v hv).2.1; omega)
  have hlenEq : 2*k+1 = P.length + M.length + 1 := by omega
  rw [hlenEq]
  apply assemble M P e z0 u p0 hMh hMl hPh
  · intro v hv
    exact (hp0cop v (hoddHub v (hPl v hv))).symm
  · exact hMnd
  · exact hPnd
  · exact hMc
  · exact hPc
  · exact hp0cop e he
  · exact Nat.Coprime.pow_left _ (Nat.coprime_comm.mp
      (cop_prime_of_not_dvd Nat.prime_three (hub u hu).2.2))
  · intro hx
    rcases hmem _ hx with h | h | h | h
    · exact (Nat.not_even_iff_odd.mpr hzo) (h ▸ hp0ev)
    · exact (Nat.not_even_iff_odd.mpr h.2.1) hp0ev
    · exact h.2.2.1 hp0OP
    · exact (mem_erase.mp (hPu h)).1 rfl
  · intro hx
    rcases hPmem _ hx with h | h
    · have := hub _ (hHu h)
      exact this.2.1 (even_iff_two_dvd.mp hp0ev)
    · exact hp03 (hFprop _ (hFu h)).2.2.1
  · intro x hxP hxM
    rcases hPmem _ hxP with h | h
    · obtain ⟨-, h2, h3⟩ := hub _ (hHu h)
      rcases hmem _ hxM with h' | h' | h' | h'
      · exact h3 (h' ▸ hz3)
      · exact h3 h'.1
      · exact h2 (even_iff_two_dvd.mp h'.1)
      · exact h2 (even_iff_two_dvd.mp (OP_props (hPO (hPu h'))).1)
    · obtain ⟨-, h2, h3, -⟩ := hFprop _ (hFu h)
      rcases hmem _ hxM with h' | h' | h' | h'
      · exact (Nat.not_even_iff_odd.mpr hzo) (h' ▸ (even_iff_two_dvd.mpr h2))
      · exact (Nat.not_even_iff_odd.mpr h'.2.1) (even_iff_two_dvd.mpr h2)
      · exact h'.2.1 h3
      · exact (OP_props (hPO (hPu h'))).2.1 h3
  · exact hMA
  · intro x hx
    rcases hPmem _ hx with h | h
    · exact (hub _ (hHu h)).1
    · exact (hFprop _ (hFu h)).1
  · exact (mem_inter.mp hp0).2
  · omega
  · rw [← hlenEq]; exact ⟨k, rfl⟩

/- ## The reduction

In all three hypotheses `A` has the critical size `n/2+n/3-n/6+1`, the length is `2k+1 ≥ 7`,
`A` does not contain the standard ring (`2`, the odd multiples of three below `6k` and the
standard connectors), and `A` is blocked: no member `u` of `A` coprime to 6 can be swapped for a
missing multiple `v` of 2 or 3, because some `z ∈ A` is coprime to `v` but not to `u`.
The conclusion is the bare arithmetic form of a `(2k+1)`-cycle. -/

/-- Finite range: `n < 32` (so `18 ≤ n ≤ 31` and `2k+1 ∈ {7, 9, 11}`). -/
def H1 : Prop :=
  ∀ n : ℕ, n < 32 → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n →
    A.card = n/2+n/3-n/6+1 → ∀ k : ℕ, 3 ≤ k → 6*k ≤ n →
    ¬ (2 ∈ A ∧ (∀ i < k, 6*i+3 ∈ A) ∧
      (∀ i, i+1 < k → (if (6*i+4)%5=0 then 6*i+8 else 6*i+4) ∈ A)) →
    (∀ u ∈ A, ¬ (2 ∣ u ∨ 3 ∣ u) →
      ∀ v ∈ (Finset.Icc 1 n).filter (fun v => 2 ∣ v ∨ 3 ∣ v), v ∉ A →
      ∃ z ∈ A, z ≠ u ∧ v.Coprime z ∧ ¬ u.Coprime z) →
    ∃ f : Fin (2*k+1) → ℕ, Function.Injective f ∧ (∀ i, f i ∈ A) ∧
      ∀ i j : Fin (2*k+1), (i.val+1)%(2*k+1) = j.val → (f i).Coprime (f j)

/-- Stability range: `m` holes with `2 ≤ m ≤ n/12`, beyond the logarithmic range of
`few_holes` (`n < 2^(2m+6)`). -/
def H2 : Prop :=
  ∀ n m : ℕ, 32 ≤ n → 2 ≤ m → 12*m ≤ n → n < 2^(2*m+6) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → A.card = n/2+n/3-n/6+1 →
    (((Finset.Icc 1 n).filter (fun v => 2 ∣ v ∨ 3 ∣ v)) \ A).card = m →
    ∀ k : ℕ, 3 ≤ k → 6*k ≤ n →
    ¬ (2 ∈ A ∧ (∀ i < k, 6*i+3 ∈ A) ∧
      (∀ i, i+1 < k → (if (6*i+4)%5=0 then 6*i+8 else 6*i+4) ∈ A)) →
    (∀ u ∈ A, ¬ (2 ∣ u ∨ 3 ∣ u) →
      ∀ v ∈ (Finset.Icc 1 n).filter (fun v => 2 ∣ v ∨ 3 ∣ v), v ∉ A →
      ∃ z ∈ A, z ≠ u ∧ v.Coprime z ∧ ¬ u.Coprime z) →
    ∃ f : Fin (2*k+1) → ℕ, Function.Injective f ∧ (∀ i, f i ∈ A) ∧
      ∀ i j : Fin (2*k+1), (i.val+1)%(2*k+1) = j.val → (f i).Coprime (f j)

/-- Far range: more than `n/12` holes, so `A` also has more than `n/12` members coprime to 6. -/
def H3 : Prop :=
  ∀ n m : ℕ, 32 ≤ n → n < 12*m →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → A.card = n/2+n/3-n/6+1 →
    (((Finset.Icc 1 n).filter (fun v => 2 ∣ v ∨ 3 ∣ v)) \ A).card = m →
    ∀ k : ℕ, 3 ≤ k → 6*k ≤ n →
    ¬ (2 ∈ A ∧ (∀ i < k, 6*i+3 ∈ A) ∧
      (∀ i, i+1 < k → (if (6*i+4)%5=0 then 6*i+8 else 6*i+4) ∈ A)) →
    (∀ u ∈ A, ¬ (2 ∣ u ∨ 3 ∣ u) →
      ∀ v ∈ (Finset.Icc 1 n).filter (fun v => 2 ∣ v ∨ 3 ∣ v), v ∉ A →
      ∃ z ∈ A, z ≠ u ∧ v.Coprime z ∧ ¬ u.Coprime z) →
    ∃ f : Fin (2*k+1) → ℕ, Function.Injective f ∧ (∀ i, f i ∈ A) ∧
      ∀ i j : Fin (2*k+1), (i.val+1)%(2*k+1) = j.val → (f i).Coprime (f j)

theorem main : H1 → H2 → H3 → type_of% @Erdos883.erdos_883.parts.i := by
  intro h1 h2 h3 n A hA hd l ho hlo hhi
  by_cases hs : l = 3 ∨ l = 5
  · exact short_cycles hA hd hs hhi
  obtain ⟨k, rfl⟩ := ho
  have hk : 3 ≤ k := by omega
  have hn : 6*k ≤ n := by omega
  let D := (Icc 1 n).filter fun v => 2 ∣ v ∨ 3 ∣ v
  let goal (B : Finset ℕ) := 2*k+1 ∈ (coprimeGraph.induce (B : Set ℕ)).oddCycleLengths
  -- induction on the number of holes, as in R1 (credit @MrSeizy)
  have solve : ∀ m (B : Finset ℕ), (D \ B).card = m → B ⊆ Icc 1 n →
      B.card = (n/2+n/3-n/6)+1 → goal B := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro B hm hB hb
      by_cases hcore : 2 ∈ B ∧ (∀ i < k, 6*i+3 ∈ B) ∧
          (∀ i, i+1 < k → (if (6*i+4)%5=0 then 6*i+8 else 6*i+4) ∈ B)
      · exact core_cycle hB (by omega) (by omega) hcore.1 hcore.2.1 hcore.2.2
      by_cases hblock : ∀ u ∈ B, ¬ (2 ∣ u ∨ 3 ∣ u) → ∀ v ∈ D, v ∉ B →
          ∃ z ∈ B, z ≠ u ∧ v.Coprime z ∧ ¬ u.Coprime z
      · -- blocked sets: the proved stability lemmas, then the hypotheses
        by_cases hfew : 2^(2*m+6) ≤ n
        · exact few_holes n m B hfew hB (by omega) (le_of_eq hm) (2*k+1) ⟨k, rfl⟩
            (by omega) (by omega)
        by_cases hn32 : n < 32
        · obtain ⟨f, hinj, hf, hstep⟩ := h1 n hn32 B hB hb k hk hn hcore hblock
          exact order_cycle (by omega) ⟨k, rfl⟩ f hf hinj hstep
        by_cases hm1 : m ≤ 1
        · exact one_hole_all n B (by omega) hB (by omega) ((le_of_eq hm).trans hm1)
            (2*k+1) ⟨k, rfl⟩ (by omega) (by omega)
        by_cases hst : 12*m ≤ n
        · obtain ⟨f, hinj, hf, hstep⟩ := h2 n m (by omega) (by omega) hst
            (Nat.lt_of_not_le hfew) B hB hb hm k hk hn hcore hblock
          exact order_cycle (by omega) ⟨k, rfl⟩ f hf hinj hstep
        · obtain ⟨f, hinj, hf, hstep⟩ := h3 n m (by omega) (by omega)
            B hB hb hm k hk hn hcore hblock
          exact order_cycle (by omega) ⟨k, rfl⟩ f hf hinj hstep
      push Not at hblock
      obtain ⟨u, hu, hother, v, hv, hmiss, hdom⟩ := hblock
      have huD : u ∉ D := fun huD => ((mem_filter.mp huD).2).elim hother.1 hother.2
      let C := insert v (B.erase u)
      have hC : C ⊆ Icc 1 n := by
        intro x hx
        obtain h | h := mem_insert.mp hx
        · simpa [h] using (mem_filter.mp hv).1
        · exact hB (mem_erase.mp h).2
      have hCc : C.card = B.card := by
        have hnot : v ∉ B.erase u := fun h => hmiss (mem_erase.mp h).2
        rw [show C = insert v (B.erase u) by rfl, card_insert_of_notMem hnot,
          card_erase_of_mem hu, Nat.sub_add_cancel (card_pos.mpr ⟨u,hu⟩)]
      have he : D \ C = (D \ B).erase v := by
        ext x
        simp only [C, mem_sdiff, mem_insert, mem_erase]
        by_cases hx : x=u
        · subst x; simp [huD]
        · tauto
      have hvm : v ∈ D \ B := mem_sdiff.mpr ⟨hv,hmiss⟩
      have hlt : (D \ C).card < m := by
        rw [he, card_erase_of_mem hvm, hm]
        have hp := card_pos.mpr ⟨v,hvm⟩
        omega
      exact swap_cycle (by omega) hu hdom (ih _ hlt C rfl hC (hCc.trans hb))
  obtain ⟨B, hsub, hcard⟩ := exists_subset_card_eq (s := A)
    (show n/2+n/3-n/6+1 ≤ A.card by omega)
  exact transfer_cycle (by omega) id (fun _ h => hsub h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h) (solve _ B rfl (hsub.trans hA) hcard)

end OMA.R_Erdos883_erdos_883_parts_i_R3
