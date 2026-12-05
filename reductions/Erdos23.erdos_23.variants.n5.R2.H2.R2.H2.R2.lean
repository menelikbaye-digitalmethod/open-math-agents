import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R2
import Mathlib

/-! # Reduction R2 for the 23-vertex classification step of Erdős Problem 23

Reduces `OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2.H2` (classifying all
23-vertex triangle-free graphs with minimum cut loss 20 as the six archive
graphs) directly to two external theorems:
- `H1`: Jin's theorem at order 23 (minimum degree ≥ 8 implies a homomorphism
  to the Andrásfai graph A_9 on 26 vertices).
- `H2`: Low-degree extension bound (a vertex of degree ≤ 7 implies a cut of
  loss ≤ 19).

Inside `main`, we formally prove:
1. Folding A_9 → A_8 → … → A_2 = C_5, showing every full-support blow-up of
   A_3 … A_8 with minimum degree ≥ 8 admits a circular-interval cut losing ≤ 18.
2. Classifying every 23-vertex graph with a homomorphism to C_5 and minimum
   cut loss ≥ 20 as a matching deletion from the (4,5,4,5,5) blow-up, and
   identifying the six resulting graphs with the six archive records.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R2
open Finset SimpleGraph

/- ### Part 1: Folding Andrásfai graphs A_9 → … → A_2 = C_5 -/

private lemma mod_lt_or_sub (a n : ℕ) (ha : a < 2 * n) :
    a % n = if a < n then a else a - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma rotate_preserves_andrasfai :
    ∀ k : ℕ, 3 ≤ k → k ≤ 9 →
      let n := 3 * k - 1
      ∀ z i j : ℕ, z < n → i < n → j < n →
        (k ≤ max i j - min i j ∧ max i j - min i j ≤ 2 * k - 1) →
        let i' := (i + n - z) % n
        let j' := (j + n - z) % n
        k ≤ max i' j' - min i' j' ∧ max i' j' - min i' j' ≤ 2 * k - 1 := by
  intro k hk1 hk2 n z i j hz hi hj ⟨h1, h2⟩
  dsimp only
  have hiz : (i + n - z) % n = if i + n - z < n then i + n - z else i + n - z - n :=
    mod_lt_or_sub (i + n - z) n (by omega)
  have hjz : (j + n - z) % n = if j + n - z < n then j + n - z else j + n - z - n :=
    mod_lt_or_sub (j + n - z) n (by omega)
  rw [hiz, hjz]
  split_ifs <;> omega

private lemma fold_preserves_andrasfai_omega (k : ℕ) (hk1 : 3 ≤ k) (hk2 : k ≤ 9)
    (i j : ℕ) (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hi : i < 3 * k - 1) (hj : j < 3 * k - 1)
    (hadj : k ≤ max i j - min i j ∧ max i j - min i j ≤ 2 * k - 1) :
    let fold (x : ℕ) := x - 1 - (if k ≤ x then 1 else 0) - (if 2 * k ≤ x then 1 else 0)
    fold i < 3 * (k - 1) - 1 ∧
      k - 1 ≤ max (fold i) (fold j) - min (fold i) (fold j) ∧
      max (fold i) (fold j) - min (fold i) (fold j) ≤ 2 * (k - 1) - 1 := by
  dsimp only
  split_ifs <;> omega

private lemma fold_step (k : ℕ) (hk1 : 3 ≤ k) (hk2 : k ≤ 9)
    (K : SimpleGraph (Fin 23)) (f : Fin 23 → Fin (3 * k - 1))
    (hf : ∀ u v, K.Adj u v →
      let d := max (f u).val (f v).val - min (f u).val (f v).val
      k ≤ d ∧ d ≤ 2 * k - 1)
    (empty : ∃ z : Fin (3 * k - 1), ∀ v : Fin 23, f v ≠ z) :
    ∃ g : Fin 23 → Fin (3 * (k - 1) - 1), ∀ u v, K.Adj u v →
      let d := max (g u).val (g v).val - min (g u).val (g v).val
      k - 1 ≤ d ∧ d ≤ 2 * (k - 1) - 1 := by
  obtain ⟨z, hz⟩ := empty
  let n := 3 * k - 1
  let rot (v : Fin 23) : ℕ := ((f v).val + n - z.val) % n
  have hrot_lt : ∀ v, rot v < n := fun v => Nat.mod_lt _ (by omega)
  have hrot_ne : ∀ v, rot v ≠ 0 := by
    intro v hv
    apply hz v
    apply Fin.ext
    have h1 := (f v).isLt
    have h2 := z.isLt
    have hmod : ((f v).val + n - z.val) % n =
        if (f v).val + n - z.val < n then (f v).val + n - z.val else (f v).val + n - z.val - n :=
      mod_lt_or_sub ((f v).val + n - z.val) n (by omega)
    change ((f v).val + n - z.val) % n = 0 at hv
    rw [hmod] at hv
    split_ifs at hv <;> omega
  let fold (i : ℕ) := i - 1 - (if k ≤ i then 1 else 0) - (if 2 * k ≤ i then 1 else 0)
  have hfold_lt : ∀ v, fold (rot v) < 3 * (k - 1) - 1 := by
    intro v
    have h1 := hrot_lt v
    have h2 := hrot_ne v
    dsimp only [fold]
    split_ifs <;> omega
  refine ⟨fun v => ⟨fold (rot v), hfold_lt v⟩, fun u v huv => ?_⟩
  have hrot_adj := rotate_preserves_andrasfai k hk1 hk2 z.val (f u).val (f v).val
    z.isLt (f u).isLt (f v).isLt (hf u v huv)
  exact (fold_preserves_andrasfai_omega k hk1 hk2 (rot u) (rot v)
    (hrot_ne u) (hrot_ne v) (hrot_lt u) (hrot_lt v) hrot_adj).2

/- ### Part 2: Finite cut bounds for full-support blow-ups of A_3 … A_8 -/

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private lemma finite_andrasfai_cuts :
    let dist : ℕ → ℕ → List (List ℕ) :=
      Nat.rec (fun total => if total = 0 then [[]] else [])
        (fun _ ih total => (List.range (total + 1)).flatMap fun a =>
          (ih (total - a)).map (a :: ·))
    let check (t : Fin 6) : Bool :=
      let k := t.val + 3
      let n := 3 * k - 1
      let vs := List.range n
      let adj (i j : ℕ) :=
        let d := max i j - min i j
        decide (k ≤ d ∧ d ≤ 2 * k - 1)
      let inside (start i : ℕ) := (i + n - start) % n < n / 2
      let lostEdges (start : ℕ) :=
        vs.flatMap fun j => ((List.range j).filter fun i =>
          adj i j && (decide (inside start i) == decide (inside start j))).map (·, j)
      let cuts := vs.map lostEdges
      (dist n (8 - k)).all fun v =>
        let w := (vs.map fun i =>
          1 + v[i]?.getD 0 + v[(i + k) % n]?.getD 0 + v[(i + 2 * k) % n]?.getD 0).toArray
        cuts.any fun edges => (edges.map fun e => w[e.1]?.getD 0 * w[e.2]?.getD 0).sum ≤ 18
    ∀ t : Fin 6, check t = true := by
  intro dist check
  have h0 : check 0 = true := by decide +kernel
  have h1 : check 1 = true := by decide +kernel
  have h2 : check 2 = true := by decide +kernel
  have h3 : check 3 = true := by decide +kernel
  have h4 : check 4 = true := by decide +kernel
  have h5 : check 5 = true := by decide +kernel
  intro t
  fin_cases t
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma dist_mem (xs : List ℕ) :
    xs ∈ (Nat.rec (fun total => if total = 0 then [[]] else [])
      (fun _ ih total => (List.range (total + 1)).flatMap fun a =>
        (ih (total - a)).map (a :: ·)) xs.length xs.sum : List (List ℕ)) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons, List.sum_cons, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨a, by omega, xs, by simpa [Nat.add_sub_cancel_left] using ih, rfl⟩

private lemma andrasfai_cover : ∀ u : Fin 6, ((List.range (3 * (u.val + 3) - 1)).flatMap fun i =>
    (List.range (u.val + 3)).map fun j => (i + j) % (3 * (u.val + 3) - 1)).Perm
    ((List.range (u.val + 3)).flatMap fun _ => List.range (3 * (u.val + 3) - 1)) := by
  decide +kernel

private lemma andrasfai_triple : ∀ u : Fin 6, ∀ z : Fin (3 * (u.val + 3) - 1),
    let ku := u.val + 3
    let nu := 3 * ku - 1
    let win (i : ℕ) := (List.range ku).map fun j => (i + j) % nu
    (win z.val ++ win ((z.val + ku) % nu) ++ win ((z.val + 2 * ku) % nu)).Perm
      (z.val :: List.range nu) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private lemma template_cut_witnesses :
    let part (v : Fin 23) : Fin 5 :=
      if v.val < 4 then 0 else if v.val < 9 then 1 else if v.val < 13 then 2
      else if v.val < 18 then 3 else 4
    let fullCnt (c : Fin 23 → Bool) : ℕ :=
      ((List.finRange 23).map fun i => (List.finRange 23).countP fun j =>
        decide (i < j) && decide (part j = part i + 1 ∨ part i = part j + 1) && (c i == c j)).sum
    (∀ l : Fin 5, l ≠ 3 →
      fullCnt (fun x => decide (part x = l ∨ part x = l + 1 ∨ part x = l + 3)) = 20) ∧
    (∀ d : Fin 5,
      let u : Fin 23 := ⟨13 + d.val, by omega⟩
      fullCnt (fun x => if x = u then !decide (part x = 2 ∨ part x = 3 ∨ part x = 0)
        else decide (part x = 2 ∨ part x = 3 ∨ part x = 0)) = 21) ∧
    (∀ e : Fin 5,
      let v : Fin 23 := ⟨18 + e.val, by omega⟩
      fullCnt (fun x => if x = v then !decide (part x = 4 ∨ part x = 0 ∨ part x = 2)
        else decide (part x = 4 ∨ part x = 0 ∨ part x = 2)) = 21) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private lemma canonical_six_match_rows :
    let rows : Fin 6 → ℕ := ![
      0x10202010020f41e41e20f17c3ef87af8797c3c3ff007fe007fe003ff0000,
      0x20004140a02802f02f0179fa1ff43bf439fa1c7d780faf00faf007d78000,
      0x208000a0302304603981cdf8cff19bf199f8cc7dcc0fb980fb9807dcc000,
      0x20810000681601c04381e3f877f0ebf0e9f8747de20fbc40fbc407de2000,
      0x20810100801f03e03e01f1f83ff07bf079f83c7df00fbe00fbe007df0000,
      0x34803ad970f000000000000000107fe0ffa0ff907fc3e1f07c3e07c3e03e1f000]
    let bit (word : ℕ) (i j : Fin 23) :=
      let hi := max i.val j.val
      let pos := hi * (hi - 1) / 2 + min i.val j.val
      decide (i ≠ j) && word.testBit (257 - pos)
    let part (v : Fin 23) : Fin 5 :=
      if v.val < 4 then 0 else if v.val < 9 then 1 else if v.val < 13 then 2
      else if v.val < 18 then 3 else 4
    let canon (m : Fin 6) (u v : Fin 23) : Bool :=
      let pu := part u; let pv := part v
      let inRing := decide (pv = pu + 1 ∨ pu = pv + 1)
      let missing :=
        (decide (13 ≤ u.val ∧ u.val < 13 + m.val ∧ v.val = u.val + 5)) ||
        (decide (13 ≤ v.val ∧ v.val < 13 + m.val ∧ u.val = v.val + 5))
      inRing && !missing
    let rowOf : Fin 6 → Fin 6 := ![4, 0, 1, 2, 3, 5]
    let perms : Fin 6 → List ℕ := ![
      [15,16,17,18, 0,1,2,3,4, 19,20,21,22, 6,7,8,9,10, 5,11,12,13,14],
      [15,16,17,18, 2,3,4,5,6, 19,20,21,22, 1,7,8,9,10, 0,11,12,13,14],
      [15,16,17,18, 0,1,2,3,4, 19,20,21,22, 6,8,9,10,11, 7,5,12,13,14],
      [15,16,17,18, 0,1,2,3,4, 19,20,21,22, 6,7,8,11,12, 10,9,5,13,14],
      [15,16,17,18, 0,1,2,3,4, 19,20,21,22, 6,7,8,9,13, 12,11,10,5,14],
      [15,16,17,18, 10,11,12,13,14, 19,20,21,22, 1,2,3,4,5, 9,8,7,6,0]]
    ∀ m : Fin 6,
      (perms m).Nodup ∧ (perms m).length = 23 ∧ (∀ x ∈ perms m, x < 23) ∧
      ∀ u v : Fin 23,
        let pu : Fin 23 := ⟨(perms m)[u.val]?.getD 0, by
          have : ((perms m)[u.val]?.getD 0) < 23 := by revert m u; decide
          exact this⟩
        let pv : Fin 23 := ⟨(perms m)[v.val]?.getD 0, by
          have : ((perms m)[v.val]?.getD 0) < 23 := by revert m v; decide
          exact this⟩
        canon m u v = bit (rows (rowOf m)) pu pv := by
  decide +kernel

private lemma pentagon_sizes_forced (a b c d e : ℕ) (htot : a + b + c + d + e = 23)
    (h0 : 20 ≤ a * b) (h1 : 20 ≤ b * c) (h2 : 20 ≤ c * d) (h3 : 20 ≤ d * e) (h4 : 20 ≤ e * a) :
    (a = 4 ∧ b = 5 ∧ c = 4 ∧ d = 5 ∧ e = 5) ∨
    (b = 4 ∧ c = 5 ∧ d = 4 ∧ e = 5 ∧ a = 5) ∨
    (c = 4 ∧ d = 5 ∧ e = 4 ∧ a = 5 ∧ b = 5) ∨
    (d = 4 ∧ e = 5 ∧ a = 4 ∧ b = 5 ∧ c = 5) ∨
    (e = 4 ∧ a = 5 ∧ b = 4 ∧ c = 5 ∧ d = 5) := by
  have hge4 : ∀ x y z u v : ℕ, x + y + z + u + v = 23 →
      20 ≤ x * y → 20 ≤ z * u → 20 ≤ v * x → 4 ≤ x := by
    intro x y z u v hsum hxy hzu hvx
    by_contra hlt
    have hx : x ≤ 3 := by omega
    have hy : 7 ≤ y := by nlinarith
    have hv : 7 ≤ v := by nlinarith
    have hzu_sum : z + u ≤ 9 - x := by omega
    have hzu_le : z * u ≤ 16 := by nlinarith
    omega
  have ha4 : 4 ≤ a := hge4 a b c d e htot h0 h2 h4
  have hb4 : 4 ≤ b := hge4 b c d e a (by omega) h1 h3 h0
  have hc4 : 4 ≤ c := hge4 c d e a b (by omega) h2 h4 h1
  have hd4 : 4 ≤ d := hge4 d e a b c (by omega) h3 h0 h2
  have he4 : 4 ≤ e := hge4 e a b c d (by omega) h4 h1 h3
  have hfin : (List.finRange 4).all (fun x0 => (List.finRange 4).all (fun x1 =>
      (List.finRange 4).all (fun x2 => (List.finRange 4).all (fun x3 => (List.finRange 4).all (fun x4 =>
        let a := x0.val + 4; let b := x1.val + 4; let c := x2.val + 4; let d := x3.val + 4; let e := x4.val + 4
        !(decide (a + b + c + d + e = 23 ∧ 20 ≤ a * b ∧ 20 ≤ b * c ∧ 20 ≤ c * d ∧ 20 ≤ d * e ∧ 20 ≤ e * a)) ||
          decide ((a = 4 ∧ b = 5 ∧ c = 4 ∧ d = 5 ∧ e = 5) ∨
            (b = 4 ∧ c = 5 ∧ d = 4 ∧ e = 5 ∧ a = 5) ∨
            (c = 4 ∧ d = 5 ∧ e = 4 ∧ a = 5 ∧ b = 5) ∨
            (d = 4 ∧ e = 5 ∧ a = 4 ∧ b = 5 ∧ c = 5) ∨
            (e = 4 ∧ a = 5 ∧ b = 4 ∧ c = 5 ∧ d = 5))))))) = true := by
    decide +kernel
  have h0' := List.all_eq_true.mp hfin ⟨a - 4, by omega⟩ (List.mem_finRange _)
  have h1' := List.all_eq_true.mp h0' ⟨b - 4, by omega⟩ (List.mem_finRange _)
  have h2' := List.all_eq_true.mp h1' ⟨c - 4, by omega⟩ (List.mem_finRange _)
  have h3' := List.all_eq_true.mp h2' ⟨d - 4, by omega⟩ (List.mem_finRange _)
  have h4' := List.all_eq_true.mp h3' ⟨e - 4, by omega⟩ (List.mem_finRange _)
  simp only [Nat.sub_add_cancel ha4, Nat.sub_add_cancel hb4, Nat.sub_add_cancel hc4,
    Nat.sub_add_cancel hd4, Nat.sub_add_cancel he4, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h4'
  exact h4'.resolve_left (not_not.mpr ⟨htot, h0, h1, h2, h3, h4⟩)

private lemma a2_to_c5 : ∀ a b : Fin 5,
    (2 ≤ max a.val b.val - min a.val b.val ∧ max a.val b.val - min a.val b.val ≤ 3) →
    (⟨(2 * b.val) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
      ⟨(2 * a.val) % 5, Nat.mod_lt _ (by omega)⟩ + 1 ∨
    (⟨(2 * a.val) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
      ⟨(2 * b.val) % 5, Nat.mod_lt _ (by omega)⟩ + 1 := by
  decide

private lemma part_card_eq :
    let part (v : Fin 23) : Fin 5 :=
      if v.val < 4 then 0 else if v.val < 9 then 1 else if v.val < 13 then 2
      else if v.val < 18 then 3 else 4
    ∀ i : Fin 5, (Finset.univ.filter fun v : Fin 23 => part v = i).card =
      (![4, 5, 4, 5, 5] : Fin 5 → ℕ) i := by
  decide

private lemma seam_link_pair : ∀ x y z : Fin 5, (y = x + 1 ∨ x = y + 1) →
    (decide (x = z ∨ x = z + 1 ∨ x = z + 3) = decide (y = z ∨ y = z + 1 ∨ y = z + 3)) →
    (x = z ∧ y = z + 1) ∨ (x = z + 1 ∧ y = z) := by
  decide

private lemma short_edge_seam :
    let part (v : Fin 23) : Fin 5 :=
      if v.val < 4 then 0 else if v.val < 9 then 1 else if v.val < 13 then 2
      else if v.val < 18 then 3 else 4
    ∀ u v : Fin 23, u < v → (part v = part u + 1 ∨ part u = part v + 1) →
      ¬ (part u = 3 ∧ part v = 4) →
      let l : Fin 5 := if part u = 0 ∧ part v = 4 then 4 else part u
      l ≠ 3 ∧ decide (part u = l ∨ part u = l + 1 ∨ part u = l + 3) =
        decide (part v = l ∨ part v = l + 1 ∨ part v = l + 3) := by
  decide +kernel

open scoped Classical

private lemma full_support_andrasfai_cut (t : Fin 6) (K : SimpleGraph (Fin 23))
    (hdeg : ∀ v : Fin 23, 8 ≤ (Finset.univ.filter fun u => K.Adj v u).card)
    (f : Fin 23 → Fin (3 * (t.val + 3) - 1))
    (hf : ∀ u v, K.Adj u v →
      let d := max (f u).val (f v).val - min (f u).val (f v).val
      t.val + 3 ≤ d ∧ d ≤ 2 * (t.val + 3) - 1)
    (hsurj : Function.Surjective f) :
    ∃ c : Fin 23 → Bool,
      (∑ i : Fin 23, ∑ j : Fin 23,
        if i < j ∧ K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 18 := by
  let k := t.val + 3
  let n := 3 * k - 1
  let vs := List.range n
  let w (i : ℕ) : ℕ := (Finset.univ.filter fun v : Fin 23 => (f v).val = i).card
  have hsum_range : ∀ (m : ℕ) (g : ℕ → ℕ), ((List.range m).map g).sum = ∑ x ∈ Finset.range m, g x := by
    intro m g; induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
  have hw_total : (vs.map w).sum = 23 := by
    have hsum : ∑ i : Fin n, w i.val = 23 := by
      have hcard : (Finset.univ : Finset (Fin 23)).card = 23 := by simp
      rw [← hcard]
      have hfib := (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
        (t := Finset.univ) (fun a _ => Finset.mem_univ _)).symm
      rw [← hfib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [w]
      congr 1; ext v; simp [Fin.ext_iff]
    rw [hsum_range, ← Fin.sum_univ_eq_sum_range (fun i => w i) n]
    exact hsum
  let winSum (i : ℕ) : ℕ := (((List.range k).map fun j => (i + j) % n).map w).sum
  have hwin_ge : ∀ i < n, 8 ≤ winSum i := by
    intro i hi
    have hj_lt : (i + 2 * k - 1) % n < n := Nat.mod_lt _ (by omega)
    obtain ⟨v, hv⟩ := hsurj ⟨(i + 2 * k - 1) % n, hj_lt⟩
    have hv_deg := hdeg v
    have hsub : (Finset.univ.filter fun u => K.Adj v u) ⊆
        ((List.range k).map fun j => (i + j) % n).toFinset.biUnion
          (fun m => Finset.univ.filter fun u : Fin 23 => (f u).val = m) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hadj := hf v u hu
      simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, List.mem_range,
        Finset.mem_filter, Finset.mem_univ, true_and]
      have hfv : (f v).val = (i + 2 * k - 1) % n := congrArg Fin.val hv
      have hfu := (f u).isLt
      have hfv_eq : (i + 2 * k - 1) % n =
          if i + 2 * k - 1 < n then i + 2 * k - 1 else i + 2 * k - 1 - n :=
        mod_lt_or_sub (i + 2 * k - 1) n (by omega)
      let j := ((f u).val + n - i) % n
      have hj_eq : j = if (f u).val + n - i < n then (f u).val + n - i else (f u).val + n - i - n :=
        mod_lt_or_sub ((f u).val + n - i) n (by omega)
      have hj_range : j < k := by
        rw [hfv_eq] at hfv
        rw [hj_eq]
        split_ifs at hfv <;> split_ifs <;> omega
      refine ⟨(f u).val, ⟨j, hj_range, ?_⟩, rfl⟩
      dsimp only [j]
      have : (i + ((f u).val + n - i) % n) % n = (f u).val % n := by
        have h1 : (i + ((f u).val + n - i)) % n = (f u).val % n := by
          have : i + ((f u).val + n - i) = (f u).val + n := by omega
          rw [this, Nat.add_mod_right]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1]
      rw [this, Nat.mod_eq_of_lt hfu]
    have hcard_le := Finset.card_le_card hsub
    have hnodup_win : ((List.range k).map fun j => (i + j) % n).Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      have ha' := mod_lt_or_sub (i + a) n (by omega)
      have hb' := mod_lt_or_sub (i + b) n (by omega)
      rw [ha', hb'] at hab
      split_ifs at hab <;> omega
    have hbiUnion_le : (((List.range k).map fun j => (i + j) % n).toFinset.biUnion
        (fun m => Finset.univ.filter fun u : Fin 23 => (f u).val = m)).card ≤ winSum i := by
      calc _ ≤ ∑ m ∈ ((List.range k).map fun j => (i + j) % n).toFinset, w m :=
            Finset.card_biUnion_le
        _ = (((List.range k).map fun j => (i + j) % n).map w).sum :=
            List.sum_toFinset w hnodup_win
    omega
  -- Reconstruct w from window slacks and apply finite_andrasfai_cuts
  let s (i : ℕ) : ℕ := winSum i - 8
  have hflat : ∀ {α : Type} (xs : List ℕ) (g : ℕ → List α) (val : α → ℕ),
      ((xs.flatMap g).map val).sum = (xs.map fun i => ((g i).map val).sum).sum := by
    intro α xs g val
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have hwin_total : (vs.map winSum).sum = k * 23 := by
    have h := ((andrasfai_cover t).map w).sum_eq
    rw [hflat, hflat] at h
    change (vs.map winSum).sum = ((List.range k).map fun _ => (vs.map w).sum).sum at h
    simpa [hw_total, List.map_const', List.sum_replicate] using h
  have hslack_total : (vs.map s).sum = 8 - k := by
    have hsum : ∀ xs : List ℕ, (∀ i ∈ xs, 8 ≤ winSum i) →
        (xs.map winSum).sum = (xs.map s).sum + 8 * xs.length := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        have hx := hxs x (by simp)
        have htail := ih (fun y hy => hxs y (by simp [hy]))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hsx : s x = winSum x - 8 := rfl
        omega
    have h1 := hsum vs (fun i hi => hwin_ge i (List.mem_range.mp hi))
    rw [hwin_total, List.length_range] at h1
    have hkn : n = 3 * k - 1 := rfl
    have hk_le : k ≤ 8 := by omega
    omega
  have hrecover : ∀ i < n, 1 + s i + s ((i + k) % n) + s ((i + 2 * k) % n) = w i := by
    intro i hi
    have h := ((andrasfai_triple t ⟨i, hi⟩).map w).sum_eq
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at h
    change winSum i + winSum ((i + k) % n) + winSum ((i + 2 * k) % n) = w i + (vs.map w).sum at h
    have h1 := hwin_ge i hi
    have h2 := hwin_ge ((i + k) % n) (Nat.mod_lt _ (by omega))
    have h3 := hwin_ge ((i + 2 * k) % n) (Nat.mod_lt _ (by omega))
    dsimp only [s]
    omega
  let slackList := vs.map s
  have hmem := dist_mem slackList
  rw [List.length_map, List.length_range, hslack_total] at hmem
  have hcheck := List.all_eq_true.mp (finite_andrasfai_cuts t) slackList hmem
  obtain ⟨edges, hedges_mem, hedges_le⟩ := List.any_eq_true.mp hcheck
  obtain ⟨start, hstart_mem, rfl⟩ := List.mem_map.mp hedges_mem
  have hstart_lt : start < n := List.mem_range.mp hstart_mem
  let inside (i : ℕ) : Bool := decide ((i + n - start) % n < n / 2)
  refine ⟨fun v => inside (f v).val, ?_⟩
  have htable : ∀ i < n,
      ((vs.map fun j => 1 + slackList[j]?.getD 0 + slackList[(j + k) % n]?.getD 0 +
        slackList[(j + 2 * k) % n]?.getD 0).toArray[i]?.getD 0) = w i := by
    intro i hi
    have hget : ∀ j < n, slackList[j]?.getD 0 = s j := by
      intro j hj
      simp [slackList, vs, List.getElem?_range hj]
    simp only [List.getElem?_toArray, List.getElem?_map, vs, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    rw [hget i hi, hget ((i + k) % n) (Nat.mod_lt _ (by omega)),
      hget ((i + 2 * k) % n) (Nat.mod_lt _ (by omega))]
    exact hrecover i hi
  have hloss_eq : (((vs.flatMap fun j => ((List.range j).filter fun i =>
      (let d := max i j - min i j; decide (k ≤ d ∧ d ≤ 2 * k - 1)) &&
        (inside i == inside j)).map (·, j)).map fun e =>
      ((vs.map fun j => 1 + slackList[j]?.getD 0 + slackList[(j + k) % n]?.getD 0 +
        slackList[(j + 2 * k) % n]?.getD 0).toArray[e.1]?.getD 0) *
      ((vs.map fun j => 1 + slackList[j]?.getD 0 + slackList[(j + k) % n]?.getD 0 +
        slackList[(j + 2 * k) % n]?.getD 0).toArray[e.2]?.getD 0)).sum) =
      ∑ j : Fin n, ∑ i : Fin n,
        if i < j ∧ (k ≤ j.val - i.val ∧ j.val - i.val ≤ 2 * k - 1) ∧ inside i.val = inside j.val
        then w i.val * w j.val else 0 := by
    simp only [Fin.lt_def]
    rw [hflat, Fin.sum_univ_eq_sum_range (fun j => ∑ i : Fin n,
      if i.val < j ∧ (k ≤ j - i.val ∧ j - i.val ≤ 2 * k - 1) ∧ inside i.val = inside j
      then w i.val * w j else 0) n, hsum_range]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      if i < j ∧ (k ≤ j - i ∧ j - i ≤ 2 * k - 1) ∧ inside i = inside j then w i * w j else 0) n]
    have hinner : (((List.range j).filter fun i =>
        (let d := max i j - min i j; decide (k ≤ d ∧ d ≤ 2 * k - 1)) &&
          (inside i == inside j)).map fun i =>
        ((vs.map fun l => 1 + slackList[l]?.getD 0 + slackList[(l + k) % n]?.getD 0 +
          slackList[(l + 2 * k) % n]?.getD 0).toArray[i]?.getD 0) *
        ((vs.map fun l => 1 + slackList[l]?.getD 0 + slackList[(l + k) % n]?.getD 0 +
          slackList[(l + 2 * k) % n]?.getD 0).toArray[j]?.getD 0)).sum =
        ∑ i ∈ Finset.range n,
          if i < j ∧ (k ≤ j - i ∧ j - i ≤ 2 * k - 1) ∧ inside i = inside j then w i * w j else 0 := by
      have hfilter_sum : ∀ (xs : List ℕ) (p : ℕ → Bool) (val : ℕ → ℕ),
          ((xs.filter p).map val).sum = (xs.map fun x => if p x then val x else 0).sum := by
        intro xs p val; induction xs with
        | nil => simp
        | cons x xs ih => cases hpx : p x <;> simp [ih, hpx]
      rw [hfilter_sum, hsum_range]
      rw [← Finset.sum_subset (Finset.range_mono (Nat.le_of_lt hj_lt))]
      · apply Finset.sum_congr rfl
        intro i hi
        have hi_lt : i < j := Finset.mem_range.mp hi
        have hmax : max i j = j := Nat.max_eq_right (Nat.le_of_lt hi_lt)
        have hmin : min i j = i := Nat.min_eq_left (Nat.le_of_lt hi_lt)
        rw [htable i (by omega), htable j hj_lt]
        by_cases hc : k ≤ j - i ∧ j - i ≤ 2 * k - 1 ∧ inside i = inside j
        · rcases hc with ⟨h1, h2, h3⟩
          dsimp only
          rw [hmax, hmin]
          simp [h1, h2, h3, hi_lt]
        · dsimp only
          have hfalse : ((decide (k ≤ max i j - min i j ∧ max i j - min i j ≤ 2 * k - 1) &&
              (inside i == inside j)) = false) := by
            rw [hmax, hmin]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
            tauto
          rw [hfalse]
          have hneg : ¬ (i < j ∧ (k ≤ j - i ∧ j - i ≤ 2 * k - 1) ∧ inside i = inside j) := by tauto
          rw [if_neg hneg]
          rfl
      · intro i hi hni
        simp only [Finset.mem_range, not_lt] at hi hni
        have hneg : ¬ (i < j ∧ (k ≤ j - i ∧ j - i ≤ 2 * k - 1) ∧ inside i = inside j) := by omega
        rw [if_neg hneg]
    simpa [List.map_map, Function.comp_def] using hinner
  have hle18 : (∑ j : Fin n, ∑ i : Fin n,
      if i < j ∧ (k ≤ j.val - i.val ∧ j.val - i.val ≤ 2 * k - 1) ∧ inside i.val = inside j.val
      then w i.val * w j.val else 0) ≤ 18 := by
    rw [← hloss_eq]
    exact of_decide_eq_true hedges_le
  -- Bound graph cut loss by the blow-up loss
  have hcut_le : (∑ u : Fin 23, ∑ v : Fin 23,
      if u < v ∧ K.Adj u v ∧ inside (f u).val = inside (f v).val then (1 : ℕ) else 0) ≤
      ∑ j : Fin n, ∑ i : Fin n,
        if i < j ∧ (k ≤ j.val - i.val ∧ j.val - i.val ≤ 2 * k - 1) ∧ inside i.val = inside j.val
        then w i.val * w j.val else 0 := by
    have hmap : ∀ u v : Fin 23, u < v → K.Adj u v → inside (f u).val = inside (f v).val →
        (f u < f v ∧ (k ≤ (f v).val - (f u).val ∧ (f v).val - (f u).val ≤ 2 * k - 1) ∧
          inside (f u).val = inside (f v).val) ∨
        (f v < f u ∧ (k ≤ (f u).val - (f v).val ∧ (f u).val - (f v).val ≤ 2 * k - 1) ∧
          inside (f v).val = inside (f u).val) := by
      intro u v _ huv hcol
      have hadj := hf u v huv
      by_cases hlt : (f u).val < (f v).val
      · left; exact ⟨hlt, by omega, hcol⟩
      · right; exact ⟨by omega, by omega, hcol.symm⟩
    let S := (Finset.univ : Finset (Fin 23 × Fin 23)).filter
      fun p => p.1 < p.2 ∧ K.Adj p.1 p.2 ∧ inside (f p.1).val = inside (f p.2).val
    have hLHS : (∑ u : Fin 23, ∑ v : Fin 23,
        if u < v ∧ K.Adj u v ∧ inside (f u).val = inside (f v).val then (1 : ℕ) else 0) = S.card := by
      rw [← Finset.sum_product']
      dsimp only [S]
      rw [Finset.card_filter]
      rfl
    rw [hLHS]
    let T := (Finset.univ : Finset (Fin 23 × Fin 23)).filter
      fun p => f p.1 < f p.2 ∧ (k ≤ (f p.2).val - (f p.1).val ∧ (f p.2).val - (f p.1).val ≤ 2 * k - 1) ∧
        inside (f p.1).val = inside (f p.2).val
    have hcard_S_T : S.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun p => if f p.1 < f p.2 then p else (p.2, p.1)) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe] at hp
        dsimp only [S] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_coe]
        rcases hmap p.1 p.2 hp.1 hp.2.1 hp.2.2 with h1 | h2
        · simp only [h1.1, ↓reduceIte]
          dsimp only [T]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact h1
        · have hnot : ¬ (f p.1 < f p.2) := not_lt.mpr (le_of_lt h2.1)
          simp only [hnot, ↓reduceIte]
          dsimp only [T]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact h2
      · intro p hp q hq heq
        rw [Finset.mem_coe] at hp hq
        dsimp only [S] at hp hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        by_cases h1 : f p.1 < f p.2 <;> by_cases h2 : f q.1 < f q.2 <;>
          simp only [h1, h2, ↓reduceIte] at heq
        · exact heq
        · have e1 := congrArg (fun x : Fin 23 × Fin 23 => x.1.val) heq
          have e2 := congrArg (fun x : Fin 23 × Fin 23 => x.2.val) heq
          dsimp only at e1 e2
          have hp1 : p.1.val < p.2.val := hp.1
          have hq1 : q.1.val < q.2.val := hq.1
          omega
        · have e1 := congrArg (fun x : Fin 23 × Fin 23 => x.1.val) heq
          have e2 := congrArg (fun x : Fin 23 × Fin 23 => x.2.val) heq
          dsimp only at e1 e2
          have hp1 : p.1.val < p.2.val := hp.1
          have hq1 : q.1.val < q.2.val := hq.1
          omega
        · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    have hT_eq : T.card = ∑ j : Fin n, ∑ i : Fin n,
        if i < j ∧ (k ≤ j.val - i.val ∧ j.val - i.val ≤ 2 * k - 1) ∧ inside i.val = inside j.val
        then w i.val * w j.val else 0 := by
      have hfib : T.card = ∑ q : Fin n × Fin n,
          (T.filter fun p => (f p.1, f p.2) = q).card :=
        Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ _)
      rw [hfib, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro i _
      by_cases hc : i < j ∧ (k ≤ j.val - i.val ∧ j.val - i.val ≤ 2 * k - 1) ∧ inside i.val = inside j.val
      · simp only [hc, ↓reduceIte]
        have heq_set : T.filter (fun p => (f p.1, f p.2) = (i, j)) =
            (Finset.univ.filter fun u : Fin 23 => (f u).val = i.val) ×ˢ
            (Finset.univ.filter fun v : Fin 23 => (f v).val = j.val) := by
          ext ⟨u, v⟩
          dsimp only [T]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
            Prod.mk.injEq, Fin.ext_iff]
          constructor
          · rintro ⟨_, hfu, hfv⟩; exact ⟨hfu, hfv⟩
          · rintro ⟨hu, hv⟩
            have hfu : f u = i := Fin.ext hu
            have hfv : f v = j := Fin.ext hv
            rw [hfu, hfv]
            exact ⟨hc, rfl, rfl⟩
        rw [heq_set, Finset.card_product]
        rfl
      · simp only [hc, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp heq
        dsimp only [T] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Prod.mk.injEq] at heq
        rcases heq with ⟨h1, h2⟩
        rw [h1, h2] at hp
        exact hc hp
    omega
  exact hcut_le.trans hle18

private lemma high_degree_to_pentagon (K : SimpleGraph (Fin 23))
    (hdeg : ∀ v : Fin 23, 8 ≤ (Finset.univ.filter fun u => K.Adj v u).card)
    (hmin : ∀ c : Fin 23 → Bool,
      20 ≤ ∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ K.Adj i j ∧ c i = c j then (1 : ℕ) else 0)
    (f9 : Fin 23 → Fin 26)
    (hf9 : ∀ u v, K.Adj u v →
      let d := max (f9 u).val (f9 v).val - min (f9 u).val (f9 v).val
      9 ≤ d ∧ d ≤ 17) :
    ∃ g : Fin 23 → Fin 5, ∀ u v, K.Adj u v → g v = g u + 1 ∨ g u = g v + 1 := by
  have step_down : ∀ t : Fin 6,
      (∃ f : Fin 23 → Fin (3 * (t.val + 3) - 1), ∀ u v, K.Adj u v →
        let d := max (f u).val (f v).val - min (f u).val (f v).val
        t.val + 3 ≤ d ∧ d ≤ 2 * (t.val + 3) - 1) →
      ∃ g : Fin 23 → Fin (3 * (t.val + 2) - 1), ∀ u v, K.Adj u v →
        let d := max (g u).val (g v).val - min (g u).val (g v).val
        t.val + 2 ≤ d ∧ d ≤ 2 * (t.val + 2) - 1 := by
    intro t ⟨f, hf⟩
    by_cases hsurj : Function.Surjective f
    · obtain ⟨c, hc⟩ := full_support_andrasfai_cut t K hdeg f hf hsurj
      have := hmin c; omega
    · simp only [Function.Surjective, not_forall, not_exists] at hsurj
      exact fold_step (t.val + 3) (by omega) (by omega) K f hf hsurj
  have hnot9 : ∃ z : Fin 26, ∀ v : Fin 23, f9 v ≠ z := by
    by_contra h
    push_neg at h
    have hle := Fintype.card_le_of_surjective f9 h
    simp at hle
  have h8 := fold_step 9 (by omega) (by omega) K f9 hf9 hnot9
  have h7 := step_down 5 h8
  have h6 := step_down 4 h7
  have h5 := step_down 3 h6
  have h4 := step_down 2 h5
  have h3 := step_down 1 h4
  obtain ⟨f2, hf2⟩ := step_down 0 h3
  refine ⟨fun v => ⟨(2 * (f2 v).val) % 5, Nat.mod_lt _ (by omega)⟩, fun u v huv => ?_⟩
  have h := hf2 u v huv
  exact a2_to_c5 (f2 u) (f2 v) h

/- ### Part 3: Pentagon homomorphism → six archive graphs -/

private lemma fin_sum_eq_countP {m : ℕ} (p : Fin m → Fin m → Bool) :
    (∑ i : Fin m, ∑ j : Fin m, if p i j then (1 : ℕ) else 0) =
      ((List.finRange m).map fun i => (List.finRange m).countP fun j => p i j).sum := by
  have h1 : ∀ f : Fin m → ℕ, ∑ i : Fin m, f i = ((List.finRange m).map f).sum := by
    intro f
    have huniv : (Finset.univ : Finset (Fin m)) = (List.finRange m).toFinset := by
      ext x; simp [List.mem_finRange]
    rw [huniv, List.sum_toFinset f (List.nodup_finRange m)]
  rw [h1]
  congr 1; apply List.map_congr_left; intro i _
  rw [h1, List.countP_eq_length_filter]
  have hfilt : ∀ (xs : List (Fin m)) (q : Fin m → Bool),
      (xs.map fun j => if q j then (1 : ℕ) else 0).sum = (xs.filter q).length := by
    intro xs q; induction xs with
    | nil => simp
    | cons x xs ih => cases hq : q x <;> simp [ih, hq, Nat.add_comm]
  exact hfilt (List.finRange m) (p i)

private lemma pentagon_classified (K : SimpleGraph (Fin 23))
    (hmin : ∀ c : Fin 23 → Bool,
      20 ≤ ∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ K.Adj i j ∧ c i = c j then (1 : ℕ) else 0)
    (g : Fin 23 → Fin 5) (hg : ∀ u v, K.Adj u v → g v = g u + 1 ∨ g u = g v + 1) :
    let rows : Fin 6 → ℕ := ![
      0x10202010020f41e41e20f17c3ef87af8797c3c3ff007fe007fe003ff0000,
      0x20004140a02802f02f0179fa1ff43bf439fa1c7d780faf00faf007d78000,
      0x208000a0302304603981cdf8cff19bf199f8cc7dcc0fb980fb9807dcc000,
      0x20810000681601c04381e3f877f0ebf0e9f8747de20fbc40fbc407de2000,
      0x20810100801f03e03e01f1f83ff07bf079f83c7df00fbe00fbe007df0000,
      0x34803ad970f000000000000000107fe0ffa0ff907fc3e1f07c3e07c3e03e1f000]
    let bit (word : ℕ) (i j : Fin 23) :=
      let hi := max i.val j.val
      let pos := hi * (hi - 1) / 2 + min i.val j.val
      decide (i ≠ j) && word.testBit (257 - pos)
    ∃ (k : Fin 6) (e : Equiv.Perm (Fin 23)),
      ∀ i j, K.Adj (e i) (e j) ↔ bit (rows k) i j = true := by
  -- Step 1: Fiber sizes must be a cyclic rotation of (4, 5, 4, 5, 5)
  let sz (r : Fin 5) : ℕ := (Finset.univ.filter fun v : Fin 23 => g v = r).card
  have hsz_sum : sz 0 + sz 1 + sz 2 + sz 3 + sz 4 = 23 := by
    have hcard : (Finset.univ : Finset (Fin 23)).card = 23 := by simp
    have h := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := Finset.univ)
      (fun a _ => Finset.mem_univ _)
    rw [hcard, Fin.sum_univ_five] at h
    exact h.symm
  have hprod : ∀ r : Fin 5, 20 ≤ sz r * sz (r + 1) := by
    intro r
    let c : Fin 23 → Bool := fun v =>
      decide (g v = r ∨ g v = r + 1 ∨ g v = r + 3)
    have h20 := hmin c
    have hle : (∑ i : Fin 23, ∑ j : Fin 23,
        if i < j ∧ K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ sz r * sz (r + 1) := by
      let S := (Finset.univ : Finset (Fin 23 × Fin 23)).filter
        fun p => p.1 < p.2 ∧ K.Adj p.1 p.2 ∧ c p.1 = c p.2
      have hLHS : (∑ i : Fin 23, ∑ j : Fin 23,
          if i < j ∧ K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) = S.card := by
        rw [← Finset.sum_product']; dsimp only [S]; rw [Finset.card_filter]; rfl
      rw [hLHS]
      have hprod_card : sz r * sz (r + 1) =
          ((Finset.univ.filter fun v : Fin 23 => g v = r) ×ˢ
           (Finset.univ.filter fun v : Fin 23 => g v = r + 1)).card :=
        (Finset.card_product _ _).symm
      rw [hprod_card]
      refine Finset.card_le_card_of_injOn (fun p => if g p.1 = r then p else (p.2, p.1)) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe] at hp
        dsimp only [S] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_coe]
        have hadj := hg p.1 p.2 hp.2.1
        have hpair : (g p.1 = r ∧ g p.2 = r + 1) ∨ (g p.1 = r + 1 ∧ g p.2 = r) :=
          seam_link_pair (g p.1) (g p.2) r hadj hp.2.2
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · have hne : g p.1 ≠ r := by
            rw [h1]; intro h; have := congrArg (· - r) h; simp at this
          simp [hne, h1, h2]
      · intro p hp q hq heq
        rw [Finset.mem_coe] at hp hq
        dsimp only [S] at hp hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        by_cases h1 : g p.1 = r <;> by_cases h2 : g q.1 = r <;> simp only [h1, h2, ↓reduceIte] at heq
        · exact heq
        · have e1 := congrArg (fun x : Fin 23 × Fin 23 => x.1.val) heq
          have e2 := congrArg (fun x : Fin 23 × Fin 23 => x.2.val) heq
          dsimp only at e1 e2
          have hp1 : p.1.val < p.2.val := hp.1
          have hq1 : q.1.val < q.2.val := hq.1
          omega
        · have e1 := congrArg (fun x : Fin 23 × Fin 23 => x.1.val) heq
          have e2 := congrArg (fun x : Fin 23 × Fin 23 => x.2.val) heq
          dsimp only at e1 e2
          have hp1 : p.1.val < p.2.val := hp.1
          have hq1 : q.1.val < q.2.val := hq.1
          omega
        · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    omega
  have hrot : ∃ r : Fin 5,
      sz r = 4 ∧ sz (r + 1) = 5 ∧ sz (r + 2) = 4 ∧ sz (r + 3) = 5 ∧ sz (r + 4) = 5 := by
    rcases pentagon_sizes_forced (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) hsz_sum
      (hprod 0) (hprod 1) (hprod 2) (hprod 3) (hprod 4) with h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
  obtain ⟨r, hr0, hr1, hr2, hr3, hr4⟩ := hrot
  -- Step 2: Build a bijection φ : Fin 23 ≃ Fin 23 placing the rotated fibers into
  -- blocks {0..3}, {4..8}, {9..12}, {13..17}, {18..22}
  let g' (v : Fin 23) : Fin 5 := g v - r
  have hg' : ∀ u v, K.Adj u v → g' v = g' u + 1 ∨ g' u = g' v + 1 := by
    intro u v huv
    rcases hg u v huv with h | h
    · left; dsimp only [g']; rw [h]; abel
    · right; dsimp only [g']; rw [h]; abel
  have hsz' : ∀ i : Fin 5, (Finset.univ.filter fun v : Fin 23 => g' v = i).card =
      (![4, 5, 4, 5, 5] : Fin 5 → ℕ) i := by
    intro i
    have heq : (Finset.univ.filter fun v : Fin 23 => g' v = i) =
        (Finset.univ.filter fun v : Fin 23 => g v = r + i) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g']
      constructor <;> intro h <;> [rw [← h]; rw [h]] <;> abel
    rw [heq]
    fin_cases i
    · simpa using hr0
    · simpa using hr1
    · simpa using hr2
    · simpa using hr3
    · simpa using hr4
  let part (v : Fin 23) : Fin 5 :=
    if v.val < 4 then 0 else if v.val < 9 then 1 else if v.val < 13 then 2
    else if v.val < 18 then 3 else 4
  have hpart_card : ∀ i : Fin 5, (Finset.univ.filter fun v : Fin 23 => part v = i).card =
      (![4, 5, 4, 5, 5] : Fin 5 → ℕ) i := by
    intro i
    rw [← part_card_eq i]
  have hex_phi : ∃ φ : Equiv.Perm (Fin 23), ∀ v : Fin 23, g' (φ v) = part v := by
    have hfib : ∀ i : Fin 5,
        Nonempty ({v : Fin 23 // part v = i} ≃ {v : Fin 23 // g' v = i}) := by
      intro i
      apply Fintype.card_eq.mp
      simp only [Fintype.card_subtype]
      rw [hpart_card i, hsz' i]
    let total : Fin 23 ≃ Fin 23 :=
      (Equiv.sigmaFiberEquiv part).symm.trans
        ((Equiv.sigmaCongrRight fun i => Classical.choice (hfib i)).trans
          (Equiv.sigmaFiberEquiv g'))
    refine ⟨total, fun v => ?_⟩
    exact ((Classical.choice (hfib (part v))) ⟨v, rfl⟩).property
  obtain ⟨φ, hφ⟩ := hex_phi
  -- Step 3: Pull K back to G on Fin 23 supported on the (4,5,4,5,5) pentagon template
  let G : SimpleGraph (Fin 23) := K.comap φ
  have hG_ring : ∀ u v, G.Adj u v → part v = part u + 1 ∨ part u = part v + 1 := by
    intro u v huv
    rw [← hφ u, ← hφ v]
    exact hg' (φ u) (φ v) huv
  have hG_min : ∀ c : Fin 23 → Bool,
      20 ≤ ∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ G.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
    intro c
    have h20 := hmin (fun v => c (φ.symm v))
    have heq : (∑ i : Fin 23, ∑ j : Fin 23,
          if i < j ∧ G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
        ∑ i : Fin 23, ∑ j : Fin 23,
          if i < j ∧ K.Adj i j ∧ c (φ.symm i) = c (φ.symm j) then (1 : ℕ) else 0 := by
      let S1 := (Finset.univ : Finset (Fin 23 × Fin 23)).filter
        fun p => p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ c p.1 = c p.2
      let S2 := (Finset.univ : Finset (Fin 23 × Fin 23)).filter
        fun p => p.1 < p.2 ∧ K.Adj p.1 p.2 ∧ c (φ.symm p.1) = c (φ.symm p.2)
      have h1 : (∑ i : Fin 23, ∑ j : Fin 23,
          if i < j ∧ G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) = S1.card := by
        rw [← Finset.sum_product']; dsimp only [S1]; rw [Finset.card_filter]; rfl
      have h2 : (∑ i : Fin 23, ∑ j : Fin 23,
          if i < j ∧ K.Adj i j ∧ c (φ.symm i) = c (φ.symm j) then (1 : ℕ) else 0) = S2.card := by
        rw [← Finset.sum_product']; dsimp only [S2]; rw [Finset.card_filter]; rfl
      rw [h1, h2]
      refine Finset.card_bij (fun p _ => if φ p.1 < φ p.2 then (φ p.1, φ p.2) else (φ p.2, φ p.1))
        ?_ ?_ ?_
      · intro p hp
        dsimp only [S1] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hne : φ p.1 ≠ φ p.2 := fun h => ne_of_lt hp.1 (φ.injective h)
        by_cases hlt : φ p.1 < φ p.2
        · simp only [hlt, ↓reduceIte]
          dsimp only [S2]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          exact ⟨hlt, hp.2.1, hp.2.2⟩
        · have hgt : φ p.2 < φ p.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
          simp only [hlt, ↓reduceIte]
          dsimp only [S2]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          exact ⟨hgt, hp.2.1.symm, hp.2.2.symm⟩
      · intro p hp q hq heq
        dsimp only [S1] at hp hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        by_cases h1 : φ p.1 < φ p.2 <;> by_cases h2 : φ q.1 < φ q.2 <;>
          simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
        · exact Prod.ext (φ.injective heq.1) (φ.injective heq.2)
        · have e1 := congrArg Fin.val (φ.injective heq.1)
          have e2 := congrArg Fin.val (φ.injective heq.2)
          have hp1 : p.1.val < p.2.val := hp.1
          have hq1 : q.1.val < q.2.val := hq.1
          omega
        · have e1 := congrArg Fin.val (φ.injective heq.1)
          have e2 := congrArg Fin.val (φ.injective heq.2)
          have hp1 : p.1.val < p.2.val := hp.1
          have hq1 : q.1.val < q.2.val := hq.1
          omega
        · exact Prod.ext (φ.injective heq.2) (φ.injective heq.1)
      · intro q hq
        dsimp only [S2] at hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hne : φ.symm q.1 ≠ φ.symm q.2 := fun h => ne_of_lt hq.1 (φ.symm.injective h)
        by_cases hlt : φ.symm q.1 < φ.symm q.2
        · refine ⟨(φ.symm q.1, φ.symm q.2), ?_, ?_⟩
          · dsimp only [S1]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, G, SimpleGraph.comap_adj,
              Equiv.apply_symm_apply]
            exact ⟨hlt, hq.2.1, hq.2.2⟩
          · simp [Equiv.apply_symm_apply, hq.1]
        · have hgt : φ.symm q.2 < φ.symm q.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
          refine ⟨(φ.symm q.2, φ.symm q.1), ?_, ?_⟩
          · dsimp only [S1]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, G, SimpleGraph.comap_adj,
              Equiv.apply_symm_apply]
            exact ⟨hgt, hq.2.1.symm, hq.2.2.symm⟩
          · simp [Equiv.apply_symm_apply, not_lt.mpr (le_of_lt hq.1)]
    omega
  -- Step 4: Every edge in the four 4x5 blocks survives, and missing edges in the 5x5 bridge form a matching
  have hmono_one : ∀ (c : Fin 23 → Bool) (a : Fin 23 × Fin 23),
      a.1 < a.2 → (part a.2 = part a.1 + 1 ∨ part a.1 = part a.2 + 1) → c a.1 = c a.2 →
      ¬ G.Adj a.1 a.2 →
      ((List.finRange 23).map fun i => (List.finRange 23).countP fun j =>
        decide (i < j) && decide (part j = part i + 1 ∨ part i = part j + 1) && (c i == c j)).sum = 20 →
      False := by
    intro c a ha1 ha2 ha3 hno h20f
    have h20 := hG_min c
    rw [← fin_sum_eq_countP] at h20f
    let S := (Finset.univ : Finset (Fin 23 × Fin 23)).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ c p.1 = c p.2
    let T := (Finset.univ : Finset (Fin 23 × Fin 23)).filter fun p =>
      (decide (p.1 < p.2) && decide (part p.2 = part p.1 + 1 ∨ part p.1 = part p.2 + 1) && (c p.1 == c p.2)) = true
    have hSc : S.card = ∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ G.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
      rw [← Finset.sum_product']; dsimp only [S]; rw [Finset.card_filter]; rfl
    have hTc : T.card = 20 := by
      rw [← h20f, ← Finset.sum_product']; dsimp only [T]; rw [Finset.card_filter]; rfl
    have hsub : S ⊆ T.erase a := by
      intro p hp
      dsimp only [S] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_erase]
      refine ⟨fun eq => by subst eq; exact hno hp.2.1, ?_⟩
      dsimp only [T]
      simp [hp.1, hG_ring p.1 p.2 hp.2.1, hp.2.2]
    have haT : a ∈ T := by dsimp only [T]; simp [ha1, ha2, ha3]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem haT] at hle
    omega
  have hmono_two : ∀ (c : Fin 23 → Bool) (a b : Fin 23 × Fin 23), a ≠ b →
      a.1 < a.2 → (part a.2 = part a.1 + 1 ∨ part a.1 = part a.2 + 1) → c a.1 = c a.2 → ¬ G.Adj a.1 a.2 →
      b.1 < b.2 → (part b.2 = part b.1 + 1 ∨ part b.1 = part b.2 + 1) → c b.1 = c b.2 → ¬ G.Adj b.1 b.2 →
      ((List.finRange 23).map fun i => (List.finRange 23).countP fun j =>
        decide (i < j) && decide (part j = part i + 1 ∨ part i = part j + 1) && (c i == c j)).sum = 21 →
      False := by
    intro c a b hab ha1 ha2 ha3 hnoa hb1 hb2 hb3 hnob h21f
    have h20 := hG_min c
    rw [← fin_sum_eq_countP] at h21f
    let S := (Finset.univ : Finset (Fin 23 × Fin 23)).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ c p.1 = c p.2
    let T := (Finset.univ : Finset (Fin 23 × Fin 23)).filter fun p =>
      (decide (p.1 < p.2) && decide (part p.2 = part p.1 + 1 ∨ part p.1 = part p.2 + 1) && (c p.1 == c p.2)) = true
    have hSc : S.card = ∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ G.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
      rw [← Finset.sum_product']; dsimp only [S]; rw [Finset.card_filter]; rfl
    have hTc : T.card = 21 := by
      rw [← h21f, ← Finset.sum_product']; dsimp only [T]; rw [Finset.card_filter]; rfl
    have hsub : S ⊆ (T.erase a).erase b := by
      intro p hp
      dsimp only [S] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨fun eq => by subst eq; exact hnob hp.2.1, fun eq => by subst eq; exact hnoa hp.2.1, ?_⟩
      dsimp only [T]
      simp [hp.1, hG_ring p.1 p.2 hp.2.1, hp.2.2]
    have haT : a ∈ T := by dsimp only [T]; simp [ha1, ha2, ha3]
    have hbT : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hab.symm, by dsimp only [T]; simp [hb1, hb2, hb3]⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hbT, Finset.card_erase_of_mem haT] at hle
    omega
  obtain ⟨hwit_short, hwit_row, hwit_col⟩ := template_cut_witnesses
  have hshort_complete : ∀ u v : Fin 23, u < v →
      (part v = part u + 1 ∨ part u = part v + 1) →
      ¬ (part u = 3 ∧ part v = 4) → G.Adj u v := by
    intro u v huv hring hnotbridge
    by_contra hno
    let l : Fin 5 := if part u = 0 ∧ part v = 4 then 4 else part u
    obtain ⟨hl_ne3, hcol_eq⟩ := short_edge_seam u v huv hring hnotbridge
    exact hmono_one _ (u, v) huv hring hcol_eq hno (hwit_short l hl_ne3)
  have hrow_match : ∀ d : Fin 5, ∀ e1 e2 : Fin 5, e1 ≠ e2 →
      ¬ G.Adj ⟨13 + d.val, by omega⟩ ⟨18 + e1.val, by omega⟩ →
      ¬ G.Adj ⟨13 + d.val, by omega⟩ ⟨18 + e2.val, by omega⟩ → False := by
    intro d e1 e2 hne h1 h2
    let u : Fin 23 := ⟨13 + d.val, by omega⟩
    let v1 : Fin 23 := ⟨18 + e1.val, by omega⟩
    let v2 : Fin 23 := ⟨18 + e2.val, by omega⟩
    have hpu : part u = 3 := by dsimp [part, u]; split_ifs <;> omega
    have hpv1 : part v1 = 4 := by dsimp [part, v1]; split_ifs <;> omega
    have hpv2 : part v2 = 4 := by dsimp [part, v2]; split_ifs <;> omega
    have hne1 : v1 ≠ u := fun eq => by have := congrArg Fin.val eq; dsimp [u, v1] at this; omega
    have hne2 : v2 ≠ u := fun eq => by have := congrArg Fin.val eq; dsimp [u, v2] at this; omega
    have hne_pair : (u, v1) ≠ (u, v2) := fun eq =>
      hne (Fin.ext (by have := congrArg (fun p => p.2.val) eq; dsimp [v1, v2] at this; omega))
    exact hmono_two (fun x => if x = u then !decide (part x = 2 ∨ part x = 3 ∨ part x = 0)
        else decide (part x = 2 ∨ part x = 3 ∨ part x = 0)) (u, v1) (u, v2) hne_pair
      (by simp [Fin.lt_def, u, v1]; omega) (by left; rw [hpu, hpv1]; rfl)
      (by dsimp only; rw [if_pos rfl, if_neg hne1, hpu, hpv1]; rfl) h1
      (by simp [Fin.lt_def, u, v2]; omega) (by left; rw [hpu, hpv2]; rfl)
      (by dsimp only; rw [if_pos rfl, if_neg hne2, hpu, hpv2]; rfl) h2
      (hwit_row d)
  have hcol_match : ∀ e : Fin 5, ∀ d1 d2 : Fin 5, d1 ≠ d2 →
      ¬ G.Adj ⟨13 + d1.val, by omega⟩ ⟨18 + e.val, by omega⟩ →
      ¬ G.Adj ⟨13 + d2.val, by omega⟩ ⟨18 + e.val, by omega⟩ → False := by
    intro e d1 d2 hne h1 h2
    let u1 : Fin 23 := ⟨13 + d1.val, by omega⟩
    let u2 : Fin 23 := ⟨13 + d2.val, by omega⟩
    let v : Fin 23 := ⟨18 + e.val, by omega⟩
    have hpu1 : part u1 = 3 := by dsimp [part, u1]; split_ifs <;> omega
    have hpu2 : part u2 = 3 := by dsimp [part, u2]; split_ifs <;> omega
    have hpv : part v = 4 := by dsimp [part, v]; split_ifs <;> omega
    have hne1 : u1 ≠ v := fun eq => by have := congrArg Fin.val eq; dsimp [u1, v] at this; omega
    have hne2 : u2 ≠ v := fun eq => by have := congrArg Fin.val eq; dsimp [u2, v] at this; omega
    have hne_pair : (u1, v) ≠ (u2, v) := fun eq =>
      hne (Fin.ext (by have := congrArg (fun p => p.1.val) eq; dsimp [u1, u2] at this; omega))
    exact hmono_two (fun x => if x = v then !decide (part x = 4 ∨ part x = 0 ∨ part x = 2)
        else decide (part x = 4 ∨ part x = 0 ∨ part x = 2)) (u1, v) (u2, v) hne_pair
      (by simp [Fin.lt_def, u1, v]; omega) (by left; rw [hpu1, hpv]; rfl)
      (by dsimp only; rw [if_neg hne1, if_pos rfl, hpu1, hpv]; rfl) h1
      (by simp [Fin.lt_def, u2, v]; omega) (by left; rw [hpu2, hpv]; rfl)
      (by dsimp only; rw [if_neg hne2, if_pos rfl, hpu2, hpv]; rfl) h2
      (hwit_col e)
  -- Step 5: Permute the two 5-blocks so missing edges sit on the first m diagonal positions
  let M : Finset (Fin 5 × Fin 5) :=
    Finset.univ.filter fun p => ¬ G.Adj ⟨13 + p.1.val, by omega⟩ ⟨18 + p.2.val, by omega⟩
  have hM_card : M.card ≤ 5 := by
    have h1 : (M.image Prod.fst).card = M.card := by
      apply Finset.card_image_of_injOn
      intro p hp q hq heq
      rw [Finset.mem_coe] at hp hq
      dsimp only [M] at hp hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      apply Prod.ext
      · exact heq
      · by_contra hne
        have hp' : ¬ G.Adj ⟨13 + q.1.val, by omega⟩ ⟨18 + p.2.val, by omega⟩ := by
          have : p.1 = q.1 := heq; simpa [this] using hp
        exact hrow_match q.1 p.2 q.2 hne hp' hq
    rw [← h1]
    exact (Finset.card_le_univ _).trans (by simp)
  let m : Fin 6 := ⟨M.card, by omega⟩
  let Mlist := M.toList
  have hMlist_len : Mlist.length = m.val := Finset.length_toList M
  have hMlist_nd : Mlist.Nodup := Finset.nodup_toList M
  let ds0 := Mlist.map Prod.fst
  let es0 := Mlist.map Prod.snd
  have hds0_nd : ds0.Nodup := by
    rw [List.nodup_map_iff_inj_on hMlist_nd]
    intro p hp q hq heq
    rw [Finset.mem_toList] at hp hq
    dsimp only [M] at hp hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    apply Prod.ext
    · exact heq
    · by_contra hne
      have hp' : ¬ G.Adj ⟨13 + q.1.val, by omega⟩ ⟨18 + p.2.val, by omega⟩ := by
        have : p.1 = q.1 := heq; simpa [this] using hp
      exact hrow_match q.1 p.2 q.2 hne hp' hq
  have hes0_nd : es0.Nodup := by
    rw [List.nodup_map_iff_inj_on hMlist_nd]
    intro p hp q hq heq
    rw [Finset.mem_toList] at hp hq
    dsimp only [M] at hp hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    apply Prod.ext
    · by_contra hne
      have hp' : ¬ G.Adj ⟨13 + p.1.val, by omega⟩ ⟨18 + q.2.val, by omega⟩ := by
        have : p.2 = q.2 := heq; simpa [this] using hp
      exact hcol_match q.2 p.1 q.1 hne hp' hq
    · exact heq
  let ds := ds0 ++ (List.finRange 5).filter fun x => !ds0.contains x
  let es := es0 ++ (List.finRange 5).filter fun x => !es0.contains x
  have hds_perm : ds.Perm (List.finRange 5) := by
    have hnd : (List.finRange 5).Nodup := List.nodup_finRange 5
    rw [List.perm_ext_iff_of_nodup _ hnd]
    · intro x; simp [ds, List.mem_finRange, Classical.em]
    · rw [List.nodup_append]
      refine ⟨hds0_nd, hnd.sublist List.filter_sublist, fun a ha b hb eq => ?_⟩
      subst eq; simpa [ha] using (List.mem_filter.mp hb).2
  have hes_perm : es.Perm (List.finRange 5) := by
    have hnd : (List.finRange 5).Nodup := List.nodup_finRange 5
    rw [List.perm_ext_iff_of_nodup _ hnd]
    · intro x; simp [es, List.mem_finRange, Classical.em]
    · rw [List.nodup_append]
      refine ⟨hes0_nd, hnd.sublist List.filter_sublist, fun a ha b hb eq => ?_⟩
      subst eq; simpa [ha] using (List.mem_filter.mp hb).2
  have hds_len : ds.length = 5 := by simpa using hds_perm.length_eq
  have hes_len : es.length = 5 := by simpa using hes_perm.length_eq
  let permD : Equiv.Perm (Fin 5) := Equiv.ofBijective (fun i : Fin 5 => ds[i.val]'(by omega))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij => by
      have hnd := hds_perm.nodup_iff.mpr (List.nodup_finRange 5)
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), rfl⟩)
  let permE : Equiv.Perm (Fin 5) := Equiv.ofBijective (fun i : Fin 5 => es[i.val]'(by omega))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij => by
      have hnd := hes_perm.nodup_iff.mpr (List.nodup_finRange 5)
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), rfl⟩)
  let σfun (v : Fin 23) : Fin 23 :=
    if h1 : 13 ≤ v.val ∧ v.val < 18 then ⟨13 + (permD ⟨v.val - 13, by omega⟩).val, by omega⟩
    else if h2 : 18 ≤ v.val then ⟨18 + (permE ⟨v.val - 18, by omega⟩).val, by omega⟩
    else v
  have hσ_inj : Function.Injective σfun := by
    intro u v huv
    dsimp only [σfun] at huv
    split_ifs at huv with hu1 hv1 hv2 hu2 hv1' hv2'
    · have hval : permD ⟨u.val - 13, by omega⟩ = permD ⟨v.val - 13, by omega⟩ := by
        apply Fin.ext; have := congrArg Fin.val huv; dsimp only at this; omega
      have := permD.injective hval; apply Fin.ext; have := congrArg Fin.val this; dsimp only at this; omega
    · have := congrArg Fin.val huv; dsimp only at this; omega
    · have := congrArg Fin.val huv; dsimp only at this; omega
    · have := congrArg Fin.val huv; dsimp only at this; omega
    · have hval : permE ⟨u.val - 18, by omega⟩ = permE ⟨v.val - 18, by omega⟩ := by
        apply Fin.ext; have := congrArg Fin.val huv; dsimp only at this; omega
      have := permE.injective hval; apply Fin.ext; have := congrArg Fin.val this; dsimp only at this; omega
    · have := congrArg Fin.val huv; dsimp only at this; omega
    · have := congrArg Fin.val huv; dsimp only at this; omega
    · have := congrArg Fin.val huv; dsimp only at this; omega
    · exact huv
  let σ : Equiv.Perm (Fin 23) :=
    Equiv.ofBijective σfun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσ_inj, rfl⟩)
  -- Step 6: Compose with the archive permutation for m and finish via canonical_six_match_rows
  let rowOf : Fin 6 → Fin 6 := ![4, 0, 1, 2, 3, 5]
  let perms : Fin 6 → List ℕ := ![
    [15,16,17,18, 0,1,2,3,4, 19,20,21,22, 6,7,8,9,10, 5,11,12,13,14],
    [15,16,17,18, 2,3,4,5,6, 19,20,21,22, 1,7,8,9,10, 0,11,12,13,14],
    [15,16,17,18, 0,1,2,3,4, 19,20,21,22, 6,8,9,10,11, 7,5,12,13,14],
    [15,16,17,18, 0,1,2,3,4, 19,20,21,22, 6,7,8,11,12, 10,9,5,13,14],
    [15,16,17,18, 0,1,2,3,4, 19,20,21,22, 6,7,8,9,13, 12,11,10,5,14],
    [15,16,17,18, 10,11,12,13,14, 19,20,21,22, 1,2,3,4,5, 9,8,7,6,0]]
  obtain ⟨hpm_nd, hpm_len, hpm_lt, hpm_adj⟩ := canonical_six_match_rows m
  have hperms_len : (perms m).length = 23 := hpm_len
  let τfun (u : Fin 23) : Fin 23 := ⟨(perms m)[u.val]?.getD 0, by
    have : (perms m)[u.val]?.getD 0 < 23 := by
      have hget : (perms m)[u.val]? = some ((perms m)[u.val]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      rw [hget]; exact hpm_lt _ (List.getElem_mem _)
    exact this⟩
  have hτ_inj : Function.Injective τfun := by
    intro u v huv
    have hval := congrArg Fin.val huv
    dsimp only [τfun] at hval
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hval
    simp only [Option.getD_some] at hval
    exact Fin.ext ((List.Nodup.getElem_inj_iff hpm_nd).mp hval)
  let τ : Equiv.Perm (Fin 23) :=
    Equiv.ofBijective τfun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hτ_inj, rfl⟩)
  refine ⟨rowOf m, τ.symm.trans (σ.trans φ), fun i j => ?_⟩
  have hτ_eq : ∀ u v : Fin 23,
      G.Adj (σ u) (σ v) ↔
        ((decide (part v = part u + 1 ∨ part u = part v + 1)) &&
          !(decide (13 ≤ u.val ∧ u.val < 13 + m.val ∧ v.val = u.val + 5) ||
            decide (13 ≤ v.val ∧ v.val < 13 + m.val ∧ u.val = v.val + 5))) = true := by
    intro u v
    have hpart_σ : ∀ x : Fin 23, part (σ x) = part x := by
      intro x
      change part (σfun x) = part x
      dsimp only [σfun]
      by_cases h1 : 13 ≤ x.val ∧ x.val < 18
      · rw [dif_pos h1]
        have hlt := (permD ⟨x.val - 13, by omega⟩).isLt
        dsimp only [part]; split_ifs <;> omega
      · rw [dif_neg h1]
        by_cases h2 : 18 ≤ x.val
        · rw [dif_pos h2]
          have hlt := (permE ⟨x.val - 18, by omega⟩).isLt
          dsimp only [part]; split_ifs <;> omega
        · rw [dif_neg h2]
    have hmissing_iff : ∀ d e : Fin 5,
        ¬ G.Adj (σ ⟨13 + d.val, by omega⟩) (σ ⟨18 + e.val, by omega⟩) ↔
          (d.val < m.val ∧ d = e) := by
      intro d e
      have hσd : σ ⟨13 + d.val, by omega⟩ = ⟨13 + (permD d).val, by omega⟩ := by
        change σfun _ = _; dsimp only [σfun]; rw [dif_pos (by omega)]
        apply Fin.ext; dsimp only; congr 2; exact congrArg permD (Fin.ext (Nat.add_sub_cancel_left 13 d.val))
      have hσe : σ ⟨18 + e.val, by omega⟩ = ⟨18 + (permE e).val, by omega⟩ := by
        change σfun _ = _; dsimp only [σfun]; rw [dif_neg (by omega), dif_pos (by omega)]
        apply Fin.ext; dsimp only; congr 2; exact congrArg permE (Fin.ext (Nat.add_sub_cancel_left 18 e.val))
      rw [hσd, hσe]
      have hmemM : ¬ G.Adj ⟨13 + (permD d).val, by omega⟩ ⟨18 + (permE e).val, by omega⟩ ↔
          (permD d, permE e) ∈ M := by
        simp [M]
      rw [hmemM, ← Finset.mem_toList]
      constructor
      · intro hmem
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
        have hidx_m : idx < m.val := by rwa [← hMlist_len]
        have hd_eq : ds[d.val]'(by omega) = ds[idx]'(by omega) := by
          have h1 : ds[idx]'(by omega) = (Mlist[idx]'hidx).1 := by
            simp [ds, ds0, List.getElem_append_left (show idx < ds0.length by simp [ds0]; omega)]
          rw [h1, hget]; rfl
        have he_eq : es[e.val]'(by omega) = es[idx]'(by omega) := by
          have h1 : es[idx]'(by omega) = (Mlist[idx]'hidx).2 := by
            simp [es, es0, List.getElem_append_left (show idx < es0.length by simp [es0]; omega)]
          rw [h1, hget]; rfl
        have hd_idx : d.val = idx :=
          (List.Nodup.getElem_inj_iff (hds_perm.nodup_iff.mpr (List.nodup_finRange 5))).mp hd_eq
        have he_idx : e.val = idx :=
          (List.Nodup.getElem_inj_iff (hes_perm.nodup_iff.mpr (List.nodup_finRange 5))).mp he_eq
        exact ⟨by omega, Fin.ext (by omega)⟩
      · rintro ⟨hd_lt, rfl⟩
        have hidx : d.val < Mlist.length := by omega
        have h1 : permD d = (Mlist[d.val]'hidx).1 := by
          change ds[d.val]'(by omega) = _
          simp [ds, ds0, List.getElem_append_left (show d.val < ds0.length by simp [ds0]; omega)]
        have h2 : permE d = (Mlist[d.val]'hidx).2 := by
          change es[d.val]'(by omega) = _
          simp [es, es0, List.getElem_append_left (show d.val < es0.length by simp [es0]; omega)]
        rw [h1, h2]
        exact List.getElem_mem hidx
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_false_iff_not]
    have hpart3 : ∀ x : Fin 23, part x = 3 → 13 ≤ x.val ∧ x.val < 18 := by
      intro x hx; dsimp only [part] at hx; split_ifs at hx <;> [omega; omega; omega; omega; omega]
    have hpart4 : ∀ x : Fin 23, part x = 4 → 18 ≤ x.val := by
      intro x hx; dsimp only [part] at hx; split_ifs at hx <;> [omega; omega; omega; omega; omega]
    constructor
    · intro hadj
      have hring := hG_ring (σ u) (σ v) hadj
      rw [hpart_σ u, hpart_σ v] at hring
      refine ⟨hring, ?_, ?_⟩
      · rintro ⟨hu1, hu2, hv_eq⟩
        let d : Fin 5 := ⟨u.val - 13, by omega⟩
        have hu_eq : u = ⟨13 + d.val, by omega⟩ := Fin.ext (by dsimp [d]; omega)
        have hv_eq' : v = ⟨18 + d.val, by omega⟩ := Fin.ext (by dsimp [d]; omega)
        have hadj' : G.Adj (σ ⟨13 + d.val, by omega⟩) (σ ⟨18 + d.val, by omega⟩) := by
          rwa [← hu_eq, ← hv_eq']
        exact ((hmissing_iff d d).mpr ⟨by dsimp [d]; omega, rfl⟩) hadj'
      · rintro ⟨hv1, hv2, hu_eq⟩
        let d : Fin 5 := ⟨v.val - 13, by omega⟩
        have hv_eq : v = ⟨13 + d.val, by omega⟩ := Fin.ext (by dsimp [d]; omega)
        have hu_eq' : u = ⟨18 + d.val, by omega⟩ := Fin.ext (by dsimp [d]; omega)
        have hadj' : G.Adj (σ ⟨13 + d.val, by omega⟩) (σ ⟨18 + d.val, by omega⟩) := by
          rw [← hv_eq, ← hu_eq']; exact hadj.symm
        exact ((hmissing_iff d d).mpr ⟨by dsimp [d]; omega, rfl⟩) hadj'
    · rintro ⟨hring, hnm1, hnm2⟩
      by_cases hbridge1 : part u = 3 ∧ part v = 4
      · have hu1 := hpart3 u hbridge1.1
        have hv1 := hpart4 v hbridge1.2
        let d : Fin 5 := ⟨u.val - 13, by omega⟩
        let e : Fin 5 := ⟨v.val - 18, by omega⟩
        have hu_eq : u = ⟨13 + d.val, by omega⟩ := Fin.ext (by dsimp [d]; omega)
        have hv_eq : v = ⟨18 + e.val, by omega⟩ := Fin.ext (by dsimp [e]; omega)
        by_contra hno
        have hno' : ¬ G.Adj (σ ⟨13 + d.val, by omega⟩) (σ ⟨18 + e.val, by omega⟩) := by
          rw [← hu_eq, ← hv_eq]; exact hno
        obtain ⟨hd_lt, hde⟩ := (hmissing_iff d e).mp hno'
        exact hnm1 ⟨hu1.1, by dsimp [d] at hd_lt; omega, by have := congrArg Fin.val hde; dsimp [d, e] at this; omega⟩
      · by_cases hbridge2 : part v = 3 ∧ part u = 4
        · have hv1 := hpart3 v hbridge2.1
          have hu1 := hpart4 u hbridge2.2
          let d : Fin 5 := ⟨v.val - 13, by omega⟩
          let e : Fin 5 := ⟨u.val - 18, by omega⟩
          have hv_eq : v = ⟨13 + d.val, by omega⟩ := Fin.ext (by dsimp [d]; omega)
          have hu_eq : u = ⟨18 + e.val, by omega⟩ := Fin.ext (by dsimp [e]; omega)
          by_contra hno
          have hno' : ¬ G.Adj (σ ⟨13 + d.val, by omega⟩) (σ ⟨18 + e.val, by omega⟩) := by
            rw [← hv_eq, ← hu_eq]; exact fun h => hno h.symm
          obtain ⟨hd_lt, hde⟩ := (hmissing_iff d e).mp hno'
          exact hnm2 ⟨hv1.1, by dsimp [d] at hd_lt; omega, by have := congrArg Fin.val hde; dsimp [d, e] at this; omega⟩
        · have hne : σ u ≠ σ v := by
            intro eq; have := σ.injective eq; subst this
            have hne1 : ∀ x : Fin 5, x ≠ x + 1 := fun x hx => by
              have := congrArg (· - x) hx; simp at this
            rcases hring with h | h
            · exact hne1 _ h
            · exact hne1 _ h
          by_cases hlt : σ u < σ v
          · exact hshort_complete (σ u) (σ v) hlt (by rwa [hpart_σ, hpart_σ]) (by rwa [hpart_σ, hpart_σ])
          · have hgt : σ v < σ u := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
            exact (hshort_complete (σ v) (σ u) hgt (by rw [hpart_σ, hpart_σ]; exact hring.symm)
              (by rwa [hpart_σ, hpart_σ])).symm
  change G.Adj (σ (τ.symm i)) (σ (τ.symm j)) ↔ _
  rw [hτ_eq (τ.symm i) (τ.symm j)]
  have hrow := hpm_adj (τ.symm i) (τ.symm j)
  have hi_eq : (⟨(perms m)[(τ.symm i).val]?.getD 0, by
      have hget : (perms m)[(τ.symm i).val]? = some ((perms m)[(τ.symm i).val]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      rw [hget]; exact hpm_lt _ (List.getElem_mem _)⟩ : Fin 23) = i := by
    change τ (τ.symm i) = i; exact τ.apply_symm_apply i
  have hj_eq : (⟨(perms m)[(τ.symm j).val]?.getD 0, by
      have hget : (perms m)[(τ.symm j).val]? = some ((perms m)[(τ.symm j).val]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      rw [hget]; exact hpm_lt _ (List.getElem_mem _)⟩ : Fin 23) = j := by
    change τ (τ.symm j) = j; exact τ.apply_symm_apply j
  have hi_val : (perms m)[(τ.symm i).val]?.getD 0 = i.val := congrArg Fin.val hi_eq
  have hj_val : (perms m)[(τ.symm j).val]?.getD 0 = j.val := congrArg Fin.val hj_eq
  dsimp only at hrow
  have hbool : (decide (part (τ.symm j) = part (τ.symm i) + 1 ∨ part (τ.symm i) = part (τ.symm j) + 1) &&
      !(decide (13 ≤ (τ.symm i).val ∧ (τ.symm i).val < 13 + m.val ∧ (τ.symm j).val = (τ.symm i).val + 5) ||
        decide (13 ≤ (τ.symm j).val ∧ (τ.symm j).val < 13 + m.val ∧ (τ.symm i).val = (τ.symm j).val + 5))) =
      (decide (i ≠ j) &&
        ((![0x10202010020f41e41e20f17c3ef87af8797c3c3ff007fe007fe003ff0000,
            0x20004140a02802f02f0179fa1ff43bf439fa1c7d780faf00faf007d78000,
            0x208000a0302304603981cdf8cff19bf199f8cc7dcc0fb980fb9807dcc000,
            0x20810000681601c04381e3f877f0ebf0e9f8747de20fbc40fbc407de2000,
            0x20810100801f03e03e01f1f83ff07bf079f83c7df00fbe00fbe007df0000,
            0x34803ad970f000000000000000107fe0ffa0ff907fc3e1f07c3e07c3e03e1f000] : Fin 6 → ℕ) (rowOf m)).testBit
          (257 - (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val))) := by
    convert hrow using 1
    dsimp only [perms] at hi_eq hj_eq hi_val hj_val
    congr 1
    · simp only [decide_eq_decide]
      constructor <;> intro h eq <;> apply h
      · exact hi_eq.symm.trans (eq.trans hj_eq)
      · exact hi_eq.trans (eq.trans hj_eq.symm)
    · rw [hi_val, hj_val]
  rw [hbool]

/-- Jin's theorem at order 23: every triangle-free graph on 23 vertices of
minimum degree at least 8 admits a homomorphism to the Andrásfai graph A_9. -/
def H1 : Prop :=
  ∀ K : SimpleGraph (Fin 23), K.CliqueFree 3 →
    (∀ v : Fin 23, 8 ≤ (Finset.univ.filter fun u => K.Adj v u).card) →
    ∃ f : Fin 23 → Fin 26, ∀ u v : Fin 23, K.Adj u v →
      let d := max (f u).val (f v).val - min (f u).val (f v).val
      9 ≤ d ∧ d ≤ 17

/-- Low-degree branch: every triangle-free graph on 23 vertices with a vertex
of degree at most 7 admits a two-coloring losing at most 19 edges. -/
def H2 : Prop :=
  ∀ K : SimpleGraph (Fin 23), K.CliqueFree 3 →
    (∃ v : Fin 23, (Finset.univ.filter fun u => K.Adj v u).card ≤ 7) →
    ∃ c : Fin 23 → Bool,
      (∑ i : Fin 23, ∑ j : Fin 23,
        if i < j ∧ K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 19

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2.H2 := by
  intro h1 h2 K htri
  dsimp only
  intro hleast
  have hmin : ∀ c : Fin 23 → Bool,
      20 ≤ ∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ K.Adj i j ∧ c i = c j then (1 : ℕ) else 0 :=
    fun c => hleast.2 ⟨c, rfl⟩
  by_cases hlow : ∃ v : Fin 23, (Finset.univ.filter fun u => K.Adj v u).card ≤ 7
  · obtain ⟨c, hc⟩ := h2 K htri hlow
    have := hmin c
    omega
  · push Not at hlow
    have hdeg : ∀ v : Fin 23, 8 ≤ (Finset.univ.filter fun u => K.Adj v u).card :=
      fun v => hlow v
    obtain ⟨f9, hf9⟩ := h1 K htri hdeg
    obtain ⟨g, hg⟩ := high_degree_to_pentagon K hdeg hmin f9 hf9
    exact pentagon_classified K hmin g hg

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R2
