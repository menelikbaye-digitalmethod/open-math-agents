import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R2
import Mathlib

-- Reduction Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R2.H2.R1
-- Credit: @IUnknownClass

/-!
Threshold-thirteen structural reduction pushing beyond order 64 on the `R2.H2.R2.H2.R2.H2`
branch of Erdős Problem 151 (K_4-free).

Using elementary odd-cycle edge-transversal bounds (`tf_card_le_seven_del1_bip`,
`tf_le_nine_edges_del1_bip`, and `tf_card_eight_ge13_del1_bip`), four-anchor star deletion
with `R(3,9) ≤ 36`, a strengthened full-neighborhood pivot-cost inequality, and Seymour's
localized triangle-edge incidence rank bound, we prove unconditionally (relative to `H1`,
i.e. max-degree-8 K_4-free 2-edge-colorability and `9 ≤ Erdos151.H 36`):

1. All orders `n ≥ 65` at `H(n) = 13` are completely discharged.
2. For all `n ≥ 62` at `H(n) = 13`, no critical core can have all active vertices of
   ambient degree `≤ 11` (pushing the non-full core elimination two orders past `n = 64`).
3. For all `n ≥ 63` at `H(n) = 13`, no critical core can have all active vertices of
   ambient degree `12` (so every surviving core at `n ∈ {63, 64}` is strictly mixed).
4. Every degree-12 core vertex at `62 ≤ n ≤ 64` satisfies the strengthened pivot-cost
   bound with core-degree excess `∑_{u ∈ N_C(a)} (C.degree u - 8)`, forcing `C.degree a ≤ 9`
   for `n ≥ 63` and `C.degree a ≤ 10` for `n = 62`, and no 4-anchor deletion of cost
   `≤ n - 36` exists.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R2_H2_R1

/-- Every K_4-free graph of maximum degree at most 8 admits a triangle-avoiding
2-edge-coloring, and the Ramsey bound R(3,9) ≤ 36 (`9 ≤ Erdos151.H 36`) holds. -/
def H1 : Prop :=
  (∀ (m : ℕ) (Q : SimpleGraph (Fin m)), Q.CliqueFree 4 →
    (∀ v, Q.degree v ≤ 8) →
    ∃ c : Sym2 (Fin m) → Bool, ∀ t : Finset (Fin m), Q.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) ∧
  9 ≤ Erdos151.H 36

/-- Threshold-thirteen jumps at orders `n ≤ 61`. -/
def H2 : Prop :=
  ∀ n, n ≤ 61 → Erdos151.H n = 13 → Erdos151.H (n - 1) < Erdos151.H n →
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

/-- Residual threshold-thirteen jumps at orders `62 ≤ n ≤ 64`, equipped with a critical
core having degree-12 vertices (and strictly mixed for `n ≥ 63`), ≥ 10 core triangles per
vertex, the strengthened pointwise pivot-cost bound, and no 4-anchor deletion of cost
`≤ n - 36`. -/
def H3 : Prop :=
  ∀ n, 62 ≤ n → n < 65 → Erdos151.H n = 13 → Erdos151.H (n - 1) < Erdos151.H n →
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, G.degree v ≤ 12) →
    (∃ C : SimpleGraph (Fin n), C ≤ G ∧
      (∃ u v, C.Adj u v) ∧
      (∀ v, 0 < C.degree v → 8 ≤ C.degree v) ∧
      (∀ v, 0 < C.degree v →
        20 ≤ ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) ∧
      (∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) ∧
      3 * (∑ v : Fin n, C.degree v) ≤
        ∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card ∧
      (∃ v, 0 < C.degree v ∧ G.degree v = 12) ∧
      (63 ≤ n → ∃ u, 0 < C.degree u ∧ G.degree u ≤ 11) ∧
      (∀ a, 0 < C.degree a → G.degree a = 12 →
        (∑ u ∈ G.neighborFinset a, ((G.neighborFinset a).filter (G.Adj u)).card) +
          7 * C.degree a +
          2 * ((C.neighborFinset a).filter (fun u => G.degree u < 12)).card +
          (∑ u ∈ C.neighborFinset a, (C.degree u - 8)) ≤ 340 - 4 * n ∧
        C.degree a ≤ 10 ∧ (63 ≤ n → C.degree a ≤ 9)) ∧
      (¬ ∃ (Anch D : Finset (Fin n)) (I : Fin n → Finset (Fin n)),
        Anch.card = 4 ∧ D.card + 36 ≤ n ∧ Anch ⊆ D ∧
        (∀ w ∈ Anch, ∀ x, G.Adj w x → x ∉ I w → x ∈ D) ∧
        (∀ w ∈ Anch, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z) ∧
        (∀ w ∈ Anch, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y) ∧
        (∀ w ∈ Anch, ∀ x ∈ Anch, G.Adj w x → x ∈ I w))) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

/-- Higher-threshold jumps (`14 ≤ Erdos151.H n`). -/
def H4 : Prop :=
  ∀ n, 14 ≤ Erdos151.H n → Erdos151.H (n - 1) < Erdos151.H n →
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

section Proof

private lemma no_triangle_adj {V : Type*} {L : SimpleGraph V} (htf : L.CliqueFree 3)
    {a b c : V} (hab : L.Adj a b) (hac : L.Adj a c) (hbc : L.Adj b c) : False :=
  htf {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private lemma del1_of_subset_zero_one {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (A : Finset V)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y)
    (hB : ∃ a b : V, ∀ x ∉ A, ∀ y ∉ A, L.Adj x y → (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨a, b, hab⟩ := hB
  refine ⟨fun x => decide (x ∈ A), a, b, ?_⟩
  intro x y hxy hEq
  by_cases hx : x ∈ A
  · have hy : y ∈ A := by
      by_contra hny
      simp [hx, hny] at hEq
    exact (hA x hx y hy hxy).elim
  · have hy : y ∉ A := by
      intro hy
      simp [hx, hy] at hEq
    exact hab x hx y hy hxy

private lemma del1_of_subset_one_zero {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (A : Finset V)
    (hA : ∃ a b : V, ∀ x ∈ A, ∀ y ∈ A, L.Adj x y → (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (hB : ∀ x ∉ A, ∀ y ∉ A, ¬ L.Adj x y) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨a, b, hab⟩ := hA
  refine ⟨fun x => decide (x ∈ A), a, b, ?_⟩
  intro x y hxy hEq
  by_cases hx : x ∈ A
  · have hy : y ∈ A := by
      by_contra hny
      simp [hx, hny] at hEq
    exact hab x hx y hy hxy
  · have hy : y ∉ A := by
      intro hy
      simp [hx, hy] at hEq
    exact (hB x hx y hy hxy).elim

private lemma exists_adj_deg_le_one_erase {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (v : V) (hv : L.degree v ≤ 1)
    (hsub : ∃ (side : {x : V // x ≠ v} → Bool) (a b : {x : V // x ≠ v}),
      ∀ x y, L.Adj x.val y.val → side x = side y → (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨side₀, a, b, hab⟩ := hsub
  let side (x : V) : Bool :=
    if hx : x = v then
      if hu : ∃ u : {y : V // y ≠ v}, L.Adj v u.val then !side₀ hu.choose else false
    else side₀ ⟨x, hx⟩
  refine ⟨side, a.val, b.val, ?_⟩
  intro x y hxy hEq
  by_cases hxv : x = v
  · subst hxv
    have hyv : y ≠ x := hxy.ne.symm
    have hex : ∃ u : {z : V // z ≠ x}, L.Adj x u.val := ⟨⟨y, hyv⟩, hxy⟩
    have huniq : hex.choose = ⟨y, hyv⟩ := by
      have h1 : hex.choose.val ∈ L.neighborFinset x := (L.mem_neighborFinset x _).mpr hex.choose_spec
      have h2 : y ∈ L.neighborFinset x := (L.mem_neighborFinset x y).mpr hxy
      have hle : (L.neighborFinset x).card ≤ 1 := by rwa [L.card_neighborFinset_eq_degree]
      exact Subtype.ext (card_le_one_iff.mp hle h1 h2)
    have hEq' : (!side₀ hex.choose) = side₀ ⟨y, hyv⟩ := by
      simpa [side, hex, hyv] using hEq
    rw [huniq] at hEq'
    cases h : side₀ ⟨y, hyv⟩ <;> simp [h] at hEq'
  · by_cases hyv : y = v
    · subst hyv
      have hex : ∃ u : {z : V // z ≠ y}, L.Adj y u.val := ⟨⟨x, hxv⟩, hxy.symm⟩
      have huniq : hex.choose = ⟨x, hxv⟩ := by
        have h1 : hex.choose.val ∈ L.neighborFinset y := (L.mem_neighborFinset y _).mpr hex.choose_spec
        have h2 : x ∈ L.neighborFinset y := (L.mem_neighborFinset y x).mpr hxy.symm
        have hle : (L.neighborFinset y).card ≤ 1 := by rwa [L.card_neighborFinset_eq_degree]
        exact Subtype.ext (card_le_one_iff.mp hle h1 h2)
      have hEq' : side₀ ⟨x, hxv⟩ = !side₀ hex.choose := by
        simpa [side, hex, hxv] using hEq
      rw [huniq] at hEq'
      cases h : side₀ ⟨x, hxv⟩ <;> simp [h] at hEq'
    · have hEq' : side₀ ⟨x, hxv⟩ = side₀ ⟨y, hyv⟩ := by
        simpa [side, hxv, hyv] using hEq
      rcases hab ⟨x, hxv⟩ ⟨y, hyv⟩ hxy hEq' with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨congrArg Subtype.val hx, congrArg Subtype.val hy⟩
      · exact Or.inr ⟨congrArg Subtype.val hx, congrArg Subtype.val hy⟩

/-- A triangle-free 2-regular graph on at most 4 vertices is bipartite (in fact `C_4` or empty). -/
private lemma two_reg_le_four_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3)
    (h2 : ∀ v : V, L.degree v = 2) (hcard : Fintype.card V ≤ 4) :
    ∃ side : V → Bool, ∀ x y, L.Adj x y → side x ≠ side y := by
  by_cases hne : Nonempty V
  · obtain ⟨v0⟩ := hne
    let A := L.neighborFinset v0
    have hAcard : A.card = 2 := by rw [L.card_neighborFinset_eq_degree, h2 v0]
    have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y := fun x hx y hy hxy =>
      no_triangle_adj htf ((L.mem_neighborFinset v0 x).mp hx) ((L.mem_neighborFinset v0 y).mp hy) hxy
    have hBcard : (Aᶜ.erase v0).card ≤ 1 := by
      have hv0 : v0 ∈ Aᶜ := by simp [A]
      have h1 : Aᶜ.card = Fintype.card V - 2 := by rw [card_compl, hAcard]
      have h2' := card_erase_add_one hv0
      omega
    refine ⟨fun x => decide (x ∈ A), ?_⟩
    intro x y hxy hEq
    by_cases hx : x ∈ A
    · have hy : y ∈ A := by by_contra hny; simp [hx, hny] at hEq
      exact hAind x hx y hy hxy
    · have hy : y ∉ A := by intro hy; simp [hx, hy] at hEq
      have hxv : x ≠ v0 := by rintro rfl; exact hy ((L.mem_neighborFinset x y).mpr hxy)
      have hyv : y ≠ v0 := by rintro rfl; exact hx ((L.mem_neighborFinset y x).mpr hxy.symm)
      have hx' : x ∈ Aᶜ.erase v0 := mem_erase.mpr ⟨hxv, mem_compl.mpr hx⟩
      have hy' : y ∈ Aᶜ.erase v0 := mem_erase.mpr ⟨hyv, mem_compl.mpr hy⟩
      exact hxy.ne (card_le_one_iff.mp hBcard hx' hy')
  · exact ⟨fun _ => false, fun x => (hne ⟨x⟩).elim⟩

/-- In a 2-regular finite triangle-free graph, a cycle starting from any vertex has length ≥ 4
and is disconnected from the remaining vertices. -/
private lemma two_reg_cycle_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3)
    (h2 : ∀ v : V, L.degree v = 2) (v0 : V) :
    ∃ (m : ℕ) (f : Fin m → V),
      4 ≤ m ∧ Function.Injective f ∧
      (∀ i j : Fin m, L.Adj (f i) (f j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) ∧
      (∀ i : Fin m, ∀ y : V, L.Adj (f i) y → ∃ j : Fin m, f j = y) := by
  -- Follow the unique next neighbor from v0
  have hex0 : (L.neighborFinset v0).Nonempty := card_pos.mp (by rw [L.card_neighborFinset_eq_degree, h2 v0]; omega)
  let v1 := hex0.choose
  have hv01 : L.Adj v0 v1 := (L.mem_neighborFinset v0 v1).mp hex0.choose_spec
  have hnext : ∀ prev cur : V, L.Adj prev cur → ∃ nxt : V, L.Adj cur nxt ∧ nxt ≠ prev := by
    intro prev cur hpc
    have hcard : ((L.neighborFinset cur).erase prev).card = 1 := by
      have hmem : prev ∈ L.neighborFinset cur := (L.mem_neighborFinset cur prev).mpr hpc.symm
      have h1 := card_erase_add_one hmem
      rw [L.card_neighborFinset_eq_degree, h2 cur] at h1
      omega
    obtain ⟨nxt, hnxt⟩ := card_pos.mp (by omega : 0 < ((L.neighborFinset cur).erase prev).card)
    exact ⟨nxt, (L.mem_neighborFinset cur nxt).mp (mem_erase.mp hnxt).2, (mem_erase.mp hnxt).1⟩
  have huniq : ∀ prev cur x y : V, L.Adj prev cur → L.Adj cur x → x ≠ prev →
      L.Adj cur y → y ≠ prev → x = y := by
    intro prev cur x y hpc hcx hxp hcy hyp
    have hcard : ((L.neighborFinset cur).erase prev).card = 1 := by
      have hmem : prev ∈ L.neighborFinset cur := (L.mem_neighborFinset cur prev).mpr hpc.symm
      have h1 := card_erase_add_one hmem
      rw [L.card_neighborFinset_eq_degree, h2 cur] at h1
      omega
    exact card_le_one_iff.mp (by rw [hcard])
      (mem_erase.mpr ⟨hxp, (L.mem_neighborFinset cur x).mpr hcx⟩)
      (mem_erase.mpr ⟨hyp, (L.mem_neighborFinset cur y).mpr hcy⟩)
  -- Build infinite sequence of pairs (cur, prev) with L.Adj prev cur
  let step : {p : V × V // L.Adj p.2 p.1} → {p : V × V // L.Adj p.2 p.1} := fun p =>
    ⟨((hnext p.1.2 p.1.1 p.2).choose, p.1.1), (hnext p.1.2 p.1.1 p.2).choose_spec.1⟩
  let seq : ℕ → {p : V × V // L.Adj p.2 p.1} := fun k => step^[k] ⟨(v1, v0), hv01⟩
  let vert : ℕ → V := fun k => if k = 0 then v0 else (seq (k - 1)).1.1
  have hvert_adj : ∀ k : ℕ, L.Adj (vert k) (vert (k + 1)) := by
    intro k
    cases k with
    | zero => simpa [vert, seq] using hv01
    | succ k =>
      have hs : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k _
      simpa [vert, hs, step] using (hnext (seq k).1.2 (seq k).1.1 (seq k).2).choose_spec.1
  have hvert_ne2 : ∀ k : ℕ, vert (k + 2) ≠ vert k := by
    intro k
    cases k with
    | zero =>
      have hs : seq 1 = step (seq 0) := Function.iterate_succ_apply' step 0 _
      simpa [vert, hs, step, seq] using (hnext v0 v1 hv01).choose_spec.2
    | succ k =>
      have hs1 : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k _
      have hs2 : seq (k + 2) = step (seq (k + 1)) := Function.iterate_succ_apply' step (k + 1) _
      have hprev : (seq (k + 1)).1.2 = vert (k + 1) := by simp [vert, hs1, step]
      have hne := (hnext (seq (k + 1)).1.2 (seq (k + 1)).1.1 (seq (k + 1)).2).choose_spec.2
      simpa [vert, hs2, step, hprev] using hne
  -- Since V is finite, vert must repeat: find least m > 0 such that vert m = v0 (or first repeat)
  have hrep : ∃ a b : ℕ, a < b ∧ vert a = vert b := by
    obtain ⟨a, b, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite vert
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, heq⟩
    · exact ⟨b, a, h, heq.symm⟩
  -- Let b0 be minimal with ∃ a < b0, vert a = vert b0
  have hex_b : ∃ b : ℕ, ∃ a < b, vert a = vert b := ⟨hrep.choose_spec.choose, hrep.choose, hrep.choose_spec.choose_spec⟩
  let m := Nat.find hex_b
  have hm_spec : ∃ a < m, vert a = vert m := Nat.find_spec hex_b
  obtain ⟨a0, ha0m, heq0⟩ := hm_spec
  have hmin : ∀ i j : ℕ, i < j → j < m → vert i ≠ vert j := fun i j hij hjm h =>
    Nat.find_min hex_b hjm ⟨i, hij, h⟩
  -- Must have a0 = 0! Otherwise vert (a0 - 1), vert (a0 + 1), vert (m - 1) are 3 distinct neighbors of vert a0!
  have ha0_zero : a0 = 0 := by
    by_contra hnz
    have ha0_pos : 0 < a0 := Nat.pos_of_ne_zero hnz
    have hm_ge2 : 2 ≤ m := by omega
    have h1 : L.Adj (vert a0) (vert (a0 - 1)) := by
      have := hvert_adj (a0 - 1)
      rw [Nat.sub_add_cancel ha0_pos] at this
      exact this.symm
    have h2' : L.Adj (vert a0) (vert (a0 + 1)) := hvert_adj a0
    have h3 : L.Adj (vert a0) (vert (m - 1)) := by
      rw [heq0]
      have := hvert_adj (m - 1)
      rw [Nat.sub_add_cancel (by omega)] at this
      exact this.symm
    have hne12 : vert (a0 - 1) ≠ vert (a0 + 1) := by
      have := hvert_ne2 (a0 - 1)
      rw [show a0 - 1 + 2 = a0 + 1 by omega] at this
      exact this.symm
    have hne13 : vert (a0 - 1) ≠ vert (m - 1) := hmin (a0 - 1) (m - 1) (by omega) (by omega)
    have hne23 : vert (a0 + 1) ≠ vert (m - 1) := by
      by_cases hlt : a0 + 1 < m - 1
      · exact hmin (a0 + 1) (m - 1) hlt (by omega)
      · -- a0 + 1 >= m - 1 means m - a0 <= 2
        have hgap : m = a0 + 1 ∨ m = a0 + 2 := by omega
        rcases hgap with hm1 | hm2
        · rw [hm1] at heq0; exact (L.irrefl (heq0 ▸ hvert_adj a0)).elim
        · rw [hm2] at heq0; exact (hvert_ne2 a0 heq0.symm).elim
    have hsub : ({vert (a0 - 1), vert (a0 + 1), vert (m - 1)} : Finset V) ⊆ L.neighborFinset (vert a0) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact (L.mem_neighborFinset _ _).mpr ‹_›
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23,
      L.card_neighborFinset_eq_degree, h2] at hc
    omega
  subst ha0_zero
  have hm4 : 4 ≤ m := by
    by_contra hlt
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with hm1 | hm2 | hm3
    · rw [hm1] at heq0; exact L.irrefl (heq0 ▸ hvert_adj 0)
    · rw [hm2] at heq0; exact hvert_ne2 0 heq0.symm
    · rw [hm3] at heq0; exact no_triangle_adj htf (hvert_adj 0) (heq0 ▸ (hvert_adj 2).symm) (hvert_adj 1)
  let f : Fin m → V := fun i => vert i.val
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hmin i.val j.val h j.isLt hij
    · exact hmin j.val i.val h i.isLt hij.symm
  have hcyc : ∀ i : Fin m, L.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlast : i.val + 1 = m
    · have hmod : (i.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
      have h1 := hvert_adj i.val
      rw [hlast, ← heq0] at h1
      simpa [f, hmod] using h1
    · have hlt : i.val + 1 < m := by omega
      have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt hlt
      simpa [f, hmod] using hvert_adj i.val
  have hprev_cyc : ∀ i : Fin m,
      L.Adj (f i) (f ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    let j : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hj : (j.val + 1) % m = i.val := by
      dsimp [j]
      by_cases hi : i.val = 0
      · rw [hi]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega), Nat.sub_add_cancel (by omega : 1 ≤ m)]
      · have h1 : (i.val + m - 1) % m = i.val - 1 := by
          rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi), Nat.mod_eq_of_lt i.isLt]
    have := (hcyc j).symm
    simpa [Fin.ext_iff, hj] using this
  have hne_nb : ∀ i : Fin m,
      (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠
      ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro i heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    by_cases hi : i.val = 0
    · rw [hi] at hv
      have h1 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at hv
      omega
    · have h1 : (i.val + m - 1) % m = i.val - 1 := by
        rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1] at hv
      by_cases hlast : i.val + 1 = m
      · rw [hlast, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m)] at hv; omega
  have hall_nb : ∀ i : Fin m, ∀ y : V, L.Adj (f i) y →
      y = f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      y = f ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro i y hy
    let j1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    let j2 : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hsub : ({f j1, f j2} : Finset V) ⊆ L.neighborFinset (f i) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact (L.mem_neighborFinset _ _).mpr (hcyc i)
      · rw [mem_singleton.mp hz]; exact (L.mem_neighborFinset _ _).mpr (hprev_cyc i)
    have hEq := eq_of_subset_of_card_le hsub (by
      rw [card_pair (hinj.ne (hne_nb i)), L.card_neighborFinset_eq_degree, h2])
    have hyM : y ∈ ({f j1, f j2} : Finset V) := by
      rw [hEq]; exact (L.mem_neighborFinset _ _).mpr hy
    rcases mem_insert.mp hyM with rfl | hyM
    · exact Or.inl rfl
    · exact Or.inr (mem_singleton.mp hyM)
  refine ⟨m, f, hm4, hinj, ?_, ?_⟩
  · intro i j
    constructor
    · intro hij
      rcases hall_nb i (f j) hij with h1 | h2'
      · left; exact (congrArg Fin.val (hinj h1)).symm
      · right
        have hjeq := congrArg Fin.val (hinj h2')
        dsimp at hjeq
        rw [hjeq]
        by_cases hi : i.val = 0
        · rw [hi]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega), Nat.sub_add_cancel (by omega : 1 ≤ m)]
        · have h1 : (i.val + m - 1) % m = i.val - 1 := by
            rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [h1, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi), Nat.mod_eq_of_lt i.isLt]
    · rintro (h | h)
      · have hj : j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
        rw [hj]; exact hcyc i
      · have hi : i = ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
        rw [hi]; exact (hcyc j).symm
  · intro i y hy
    rcases hall_nb i y hy with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- Any triangle-free graph on at most 9 vertices with maximum degree at most 2 becomes
bipartite after deleting at most one edge. -/
private theorem tf_max_deg_two_le_nine {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3)
    (hcard : Fintype.card V ≤ 9) (hΔ : ∀ v : V, L.degree v ≤ 2) (hne : Nonempty V) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h k ih =>
    by_cases hlow : ∃ v : V, L.degree v ≤ 1
    · obtain ⟨v, hv⟩ := hlow
      by_cases h1 : k ≤ 1
      · refine ⟨fun _ => false, v, v, fun x y hxy _ => ?_⟩
        have hx : x = y := Fintype.card_le_one_iff.mp (by omega) x y
        exact (L.irrefl (hx ▸ hxy)).elim
      · let W := {x : V // x ≠ v}
        let Lw : SimpleGraph W := L.induce {x : V | x ≠ v}
        have hWcard : Fintype.card W = k - 1 := by
          have h := Fintype.card_subtype_compl (fun x : V => x = v)
          simp only [Fintype.card_unique, hn] at h
          exact h
        have hWne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
        have hWtf : Lw.CliqueFree 3 := by
          intro t ht
          obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
          exact no_triangle_adj htf hab hac hbc
        have hWΔ : ∀ w : W, Lw.degree w ≤ 2 := by
          intro w
          have hsub : (Lw.neighborFinset w).map (Function.Embedding.subtype _) ⊆ L.neighborFinset w.val := by
            intro z hz
            obtain ⟨u, hu, rfl⟩ := mem_map.mp hz
            exact (L.mem_neighborFinset _ _).mpr ((Lw.mem_neighborFinset _ _).mp hu)
          have hc := card_le_card hsub
          rw [card_map, Lw.card_neighborFinset_eq_degree, L.card_neighborFinset_eq_degree] at hc
          exact hc.trans (hΔ w.val)
        have hsub := ih (k - 1) (by omega) Lw hWtf (by omega) hWΔ hWne hWcard
        exact exists_adj_deg_le_one_erase L v hv hsub
    · push Not at hlow
      have h2 : ∀ v : V, L.degree v = 2 := fun v => le_antisymm (hΔ v) (by have := hlow v; omega)
      obtain ⟨v0⟩ := hne
      obtain ⟨m, f, hm4, hinj, hadj, hclosed⟩ := two_reg_cycle_decomp L htf h2 v0
      let C : Finset V := univ.image f
      have hCcard : C.card = m := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      have hnoCross : ∀ x ∈ C, ∀ y ∉ C, ¬ L.Adj x y := by
        intro x hx y hy hxy
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        obtain ⟨j, rfl⟩ := hclosed i y hxy
        exact hy (mem_image_of_mem f (mem_univ j))
      let R := {x : V // x ∉ C}
      let Lr : SimpleGraph R := L.induce {x : V | x ∉ C}
      have hRcard : Fintype.card R = k - m := by
        have h := Fintype.card_subtype_compl (fun x : V => x ∈ C)
        simp only [Fintype.card_coe, hCcard, hn] at h
        exact h
      have hRtf : Lr.CliqueFree 3 := by
        intro t ht
        obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
        exact no_triangle_adj htf hab hac hbc
      have hR2 : ∀ r : R, Lr.degree r = 2 := by
        intro r
        have hEq : (Lr.neighborFinset r).map (Function.Embedding.subtype _) = L.neighborFinset r.val := by
          ext z
          simp only [mem_map, Function.Embedding.coe_subtype, Lr.mem_neighborFinset, L.mem_neighborFinset]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro hz
            have hzC : z ∉ C := fun hzc => hnoCross z hzc r.val r.property hz.symm
            exact ⟨⟨z, hzC⟩, hz, rfl⟩
        have := congrArg Finset.card hEq
        rw [card_map, Lr.card_neighborFinset_eq_degree, L.card_neighborFinset_eq_degree] at this
        rw [this, h2]
      have hmk : m ≤ k := by
        have := card_le_univ C
        rw [hCcard, hn] at this
        exact this
      have hpar_step : ∀ (a b : Fin m), (a.val + 1) % m = b.val →
          decide (Even a.val) = decide (Even b.val) → a.val + 1 = m ∧ b.val = 0 ∧ ¬ Even m := by
        intro a b hab hEq
        by_cases hlast : a.val + 1 = m
        · rw [hlast, Nat.mod_self] at hab
          have hb0 : b.val = 0 := hab.symm
          have hbE : Even b.val := hb0 ▸ Even.zero
          have haE : Even a.val := by
            have : decide (Even a.val) = true := hEq.trans (decide_eq_true hbE)
            exact of_decide_eq_true this
          refine ⟨hlast, hb0, fun ⟨t, ht⟩ => ?_⟩
          obtain ⟨s, hs⟩ := haE
          omega
        · rw [Nat.mod_eq_of_lt (by omega : a.val + 1 < m)] at hab
          exfalso
          have hiff : Even b.val ↔ ¬ Even a.val := by rw [← hab, Nat.even_add_one]
          by_cases haE : Even a.val
          · have hbN : ¬ Even b.val := fun hb => (hiff.mp hb) haE
            rw [decide_eq_true haE, decide_eq_false hbN] at hEq
            cases hEq
          · have hbE : Even b.val := hiff.mpr haE
            rw [decide_eq_false haE, decide_eq_true hbE] at hEq
            cases hEq
      by_cases hmEven : Even m
      · by_cases hRne : Nonempty R
        · obtain ⟨sideR, aR, bR, hRok⟩ := ih (k - m) (by omega) Lr hRtf (by omega) (fun r => (hR2 r).le) hRne hRcard
          let side (x : V) : Bool :=
            if hx : x ∈ C then decide (Even (mem_image.mp hx).choose.val) else sideR ⟨x, hx⟩
          refine ⟨side, aR.val, bR.val, ?_⟩
          intro x y hxy hEq
          by_cases hx : x ∈ C
          · have hy : y ∈ C := by by_contra hny; exact hnoCross x hx y hny hxy
            let ix := (mem_image.mp hx).choose
            let iy := (mem_image.mp hy).choose
            have hix : f ix = x := (mem_image.mp hx).choose_spec.2
            have hiy : f iy = y := (mem_image.mp hy).choose_spec.2
            have hadj' : L.Adj (f ix) (f iy) := by rwa [hix, hiy]
            have hEq' : decide (Even ix.val) = decide (Even iy.val) := by
              simpa only [side, dif_pos hx, dif_pos hy, ix, iy] using hEq
            rcases (hadj ix iy).mp hadj' with h1 | h2'
            · exact ((hpar_step ix iy h1 hEq').2.2 hmEven).elim
            · exact ((hpar_step iy ix h2' hEq'.symm).2.2 hmEven).elim
          · have hy : y ∉ C := fun hyC => hnoCross y hyC x hx hxy.symm
            have hEq' : sideR ⟨x, hx⟩ = sideR ⟨y, hy⟩ := by
              simpa only [side, dif_neg hx, dif_neg hy] using hEq
            rcases hRok ⟨x, hx⟩ ⟨y, hy⟩ hxy hEq' with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩
            · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩
        · let side (x : V) : Bool :=
            if hx : x ∈ C then decide (Even (mem_image.mp hx).choose.val) else false
          refine ⟨side, v0, v0, ?_⟩
          intro x y hxy hEq
          have hx : x ∈ C := by by_contra hnx; exact hRne ⟨⟨x, hnx⟩⟩
          have hy : y ∈ C := by by_contra hny; exact hRne ⟨⟨y, hny⟩⟩
          let ix := (mem_image.mp hx).choose
          let iy := (mem_image.mp hy).choose
          have hix : f ix = x := (mem_image.mp hx).choose_spec.2
          have hiy : f iy = y := (mem_image.mp hy).choose_spec.2
          have hadj' : L.Adj (f ix) (f iy) := by rwa [hix, hiy]
          have hEq' : decide (Even ix.val) = decide (Even iy.val) := by
            simpa only [side, dif_pos hx, dif_pos hy, ix, iy] using hEq
          rcases (hadj ix iy).mp hadj' with h1 | h2'
          · exact ((hpar_step ix iy h1 hEq').2.2 hmEven).elim
          · exact ((hpar_step iy ix h2' hEq'.symm).2.2 hmEven).elim
      · have hm5 : 5 ≤ m := by
          by_contra hlt
          have hm4' : m = 4 := by omega
          exact hmEven (hm4' ▸ ⟨2, rfl⟩)
        obtain ⟨sideR, hRbi⟩ := two_reg_le_four_bipartite Lr hRtf hR2 (by omega)
        let side (x : V) : Bool :=
          if hx : x ∈ C then decide (Even (mem_image.mp hx).choose.val) else sideR ⟨x, hx⟩
        let last : Fin m := ⟨m - 1, by omega⟩
        let zero : Fin m := ⟨0, by omega⟩
        refine ⟨side, f last, f zero, ?_⟩
        intro x y hxy hEq
        by_cases hx : x ∈ C
        · have hy : y ∈ C := by by_contra hny; exact hnoCross x hx y hny hxy
          let ix := (mem_image.mp hx).choose
          let iy := (mem_image.mp hy).choose
          have hix : f ix = x := (mem_image.mp hx).choose_spec.2
          have hiy : f iy = y := (mem_image.mp hy).choose_spec.2
          have hadj' : L.Adj (f ix) (f iy) := by rwa [hix, hiy]
          have hEq' : decide (Even ix.val) = decide (Even iy.val) := by
            simpa only [side, dif_pos hx, dif_pos hy, ix, iy] using hEq
          rcases (hadj ix iy).mp hadj' with h1 | h2'
          · obtain ⟨hl, hz, _⟩ := hpar_step ix iy h1 hEq'
            have hixE : ix = last := Fin.ext (by dsimp [last]; omega)
            have hiyE : iy = zero := Fin.ext (by dsimp [zero]; omega)
            exact Or.inl ⟨hix.symm.trans (congrArg f hixE), hiy.symm.trans (congrArg f hiyE)⟩
          · obtain ⟨hl, hz, _⟩ := hpar_step iy ix h2' hEq'.symm
            have hiyE : iy = last := Fin.ext (by dsimp [last]; omega)
            have hixE : ix = zero := Fin.ext (by dsimp [zero]; omega)
            exact Or.inr ⟨hix.symm.trans (congrArg f hixE), hiy.symm.trans (congrArg f hiyE)⟩
        · have hy : y ∉ C := fun hyC => hnoCross y hyC x hx hxy.symm
          have hEq' : sideR ⟨x, hx⟩ = sideR ⟨y, hy⟩ := by
            simpa only [side, dif_neg hx, dif_neg hy] using hEq
          exact (hRbi ⟨x, hx⟩ ⟨y, hy⟩ hxy hEq').elim

/-- Any triangle-free graph on at most 7 vertices becomes bipartite after deleting at most 1 edge. -/
private theorem tf_card_le_seven_del1_bip {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3) (hcard : Fintype.card V ≤ 7) (hne : Nonempty V) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  by_cases h4 : ∃ v : V, 4 ≤ L.degree v
  · obtain ⟨v, hv⟩ := h4
    let A := L.neighborFinset v
    let R := (insert v A)ᶜ
    have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y := fun x hx y hy hxy =>
      no_triangle_adj htf ((L.mem_neighborFinset v x).mp hx) ((L.mem_neighborFinset v y).mp hy) hxy
    have hvA : v ∉ A := by simp [A]
    have hRcard : R.card ≤ 2 := by
      change (insert v A)ᶜ.card ≤ 2
      rw [card_compl, card_insert_of_notMem hvA, L.card_neighborFinset_eq_degree]
      omega
    have hR : ∀ x ∉ A, ∀ y ∉ A, L.Adj x y → x ∈ R ∧ y ∈ R := by
      intro x hx y hy hxy
      have hxv : x ≠ v := by rintro rfl; exact hy ((L.mem_neighborFinset x y).mpr hxy)
      have hyv : y ≠ v := by rintro rfl; exact hx ((L.mem_neighborFinset y x).mpr hxy.symm)
      exact ⟨mem_compl.mpr (by simp [hxv, hx]), mem_compl.mpr (by simp [hyv, hy])⟩
    apply del1_of_subset_zero_one L A hAind
    by_cases hE : ∃ a ∈ R, ∃ b ∈ R, L.Adj a b
    · obtain ⟨a, ha, b, hb, hab⟩ := hE
      refine ⟨a, b, fun x hx y hy hxy => ?_⟩
      obtain ⟨hxR, hyR⟩ := hR x hx y hy hxy
      have hpair : ({a, b} : Finset V) ⊆ R := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact ha
        · rw [mem_singleton.mp hz]; exact hb
      have hEq : ({a, b} : Finset V) = R := eq_of_subset_of_card_le hpair (by rw [card_pair hab.ne]; exact hRcard)
      rw [← hEq] at hxR hyR
      rcases mem_insert.mp hxR with hxEq | hxR <;> rcases mem_insert.mp hyR with hyEq | hyR
      · exact (L.irrefl (hxEq ▸ hyEq ▸ hxy)).elim
      · exact Or.inl ⟨hxEq, mem_singleton.mp hyR⟩
      · exact Or.inr ⟨mem_singleton.mp hxR, hyEq⟩
      · exact (L.irrefl (mem_singleton.mp hxR ▸ mem_singleton.mp hyR ▸ hxy)).elim
    · push Not at hE
      exact ⟨v, v, fun x hx y hy hxy => (hE x (hR x hx y hy hxy).1 y (hR x hx y hy hxy).2 hxy).elim⟩
  · push Not at h4
    by_cases h3 : ∃ v : V, L.degree v = 3
    · obtain ⟨v, hv⟩ := h3
      let A := L.neighborFinset v
      let C := (insert v A)ᶜ
      have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y := fun x hx y hy hxy =>
        no_triangle_adj htf ((L.mem_neighborFinset v x).mp hx) ((L.mem_neighborFinset v y).mp hy) hxy
      have hvA : v ∉ A := by simp [A]
      have hCcard : C.card ≤ 3 := by
        change (insert v A)ᶜ.card ≤ 3
        rw [card_compl, card_insert_of_notMem hvA, L.card_neighborFinset_eq_degree, hv]
        omega
      have hC : ∀ x ∉ A, ∀ y ∉ A, L.Adj x y → x ∈ C ∧ y ∈ C := by
        intro x hx y hy hxy
        have hxv : x ≠ v := by rintro rfl; exact hy ((L.mem_neighborFinset x y).mpr hxy)
        have hyv : y ≠ v := by rintro rfl; exact hx ((L.mem_neighborFinset y x).mpr hxy.symm)
        exact ⟨mem_compl.mpr (by simp [hxv, hx]), mem_compl.mpr (by simp [hyv, hy])⟩
      by_cases hmid : ∃ y ∈ C, ∃ x ∈ C, ∃ z ∈ C, x ≠ z ∧ L.Adj y x ∧ L.Adj y z
      · obtain ⟨y, hyC, x, hxC, z, hzC, hxz, hyx, hyz⟩ := hmid
        have htri : ({x, y, z} : Finset V) = C := by
          have hsub : ({x, y, z} : Finset V) ⊆ C := by
            intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          exact eq_of_subset_of_card_le hsub (by
            rw [card_insert_of_notMem (by simp [hyx.ne.symm, hxz]), card_pair hyz.ne]; exact hCcard)
        have hnxz : ¬ L.Adj x z := fun h => no_triangle_adj htf hyx hyz h
        -- Move y into A: y has at most 1 neighbor in A (since deg y <= 3 and x, z in C are neighbors of y)
        have hyA : (A.filter (L.Adj y)).card ≤ 1 := by
          have hsub : insert x (insert z (A.filter (L.Adj y))) ⊆ L.neighborFinset y := by
            intro w hw
            rcases mem_insert.mp hw with rfl | hw
            · exact (L.mem_neighborFinset _ _).mpr hyx
            · rcases mem_insert.mp hw with rfl | hw
              · exact (L.mem_neighborFinset _ _).mpr hyz
              · exact (L.mem_neighborFinset _ _).mpr (mem_filter.mp hw).2
          have hxA : x ∉ A.filter (L.Adj y) := fun h => (mem_compl.mp hxC) (mem_insert_of_mem (mem_filter.mp h).1)
          have hzA : z ∉ A.filter (L.Adj y) := fun h => (mem_compl.mp hzC) (mem_insert_of_mem (mem_filter.mp h).1)
          have hc := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hxz, hxA]), card_insert_of_notMem hzA,
            L.card_neighborFinset_eq_degree] at hc
          have := h4 y
          omega
        apply del1_of_subset_one_zero L (insert y A)
        · by_cases hnb : ∃ u ∈ A, L.Adj y u
          · obtain ⟨u, huA, hyu⟩ := hnb
            refine ⟨y, u, fun a ha b hb hab => ?_⟩
            rcases mem_insert.mp ha with haEq | ha' <;> rcases mem_insert.mp hb with hbEq | hb'
            · exact (L.irrefl (haEq ▸ hbEq ▸ hab)).elim
            · subst haEq
              exact Or.inl ⟨rfl, card_le_one_iff.mp hyA (mem_filter.mpr ⟨hb', hab⟩) (mem_filter.mpr ⟨huA, hyu⟩)⟩
            · subst hbEq
              exact Or.inr ⟨card_le_one_iff.mp hyA (mem_filter.mpr ⟨ha', hab.symm⟩) (mem_filter.mpr ⟨huA, hyu⟩), rfl⟩
            · exact (hAind a ha' b hb' hab).elim
          · push Not at hnb
            refine ⟨v, v, fun a ha b hb hab => ?_⟩
            rcases mem_insert.mp ha with haEq | ha' <;> rcases mem_insert.mp hb with hbEq | hb'
            · exact (L.irrefl (haEq ▸ hbEq ▸ hab)).elim
            · subst haEq; exact (hnb b hb' hab).elim
            · subst hbEq; exact (hnb a ha' hab.symm).elim
            · exact (hAind a ha' b hb' hab).elim
        · intro a ha b hb hab
          have haA : a ∉ A := fun h => ha (mem_insert_of_mem h)
          have hbA : b ∉ A := fun h => hb (mem_insert_of_mem h)
          have hay : a ≠ y := fun h => ha (h ▸ mem_insert_self y A)
          have hby : b ≠ y := fun h => hb (h ▸ mem_insert_self y A)
          obtain ⟨haC, hbC⟩ := hC a haA b hbA hab
          rw [← htri] at haC hbC
          simp only [mem_insert, mem_singleton, hay, hby, false_or] at haC hbC
          rcases haC with rfl | rfl <;> rcases hbC with rfl | rfl
          · exact L.irrefl hab
          · exact hnxz hab
          · exact hnxz hab.symm
          · exact L.irrefl hab
      · push Not at hmid
        -- No vertex in C has 2 neighbors in C; since |C| <= 3, at most 1 edge lies in C!
        apply del1_of_subset_zero_one L A hAind
        by_cases hE : ∃ a ∈ C, ∃ b ∈ C, L.Adj a b
        · obtain ⟨a, haC, b, hbC, hab⟩ := hE
          refine ⟨a, b, fun x hx y hy hxy => ?_⟩
          obtain ⟨hxC, hyC⟩ := hC x hx y hy hxy
          by_cases hxa : x = a
          · subst hxa
            by_cases hyb : y = b
            · exact Or.inl ⟨rfl, hyb⟩
            · exact (hmid x hxC b hbC y hyC (Ne.symm hyb) hab hxy).elim
          · by_cases hxb : x = b
            · subst hxb
              by_cases hya : y = a
              · exact Or.inr ⟨rfl, hya⟩
              · exact (hmid x hxC a haC y hyC (Ne.symm hya) hab.symm hxy).elim
            · by_cases hya : y = a
              · subst hya
                exact (hmid y hyC b hbC x hxC (Ne.symm hxb) hab hxy.symm).elim
              · by_cases hyb : y = b
                · subst hyb
                  exact (hmid y hyC a haC x hxC (Ne.symm hxa) hab.symm hxy.symm).elim
                · -- x, y, a, b would be 4 distinct elements in C, contradicting |C| <= 3
                  have hsub : ({a, b, x, y} : Finset V) ⊆ C := by
                    intro w hw
                    simp only [mem_insert, mem_singleton] at hw
                    rcases hw with rfl | rfl | rfl | rfl <;> assumption
                  have hc := card_le_card hsub
                  rw [card_insert_of_notMem (by simp [hab.ne, Ne.symm hxa, Ne.symm hya]),
                    card_insert_of_notMem (by simp [Ne.symm hxb, Ne.symm hyb]),
                    card_pair hxy.ne] at hc
                  omega
        · push Not at hE
          exact ⟨v, v, fun x hx y hy hxy => (hE x (hC x hx y hy hxy).1 y (hC x hx y hy hxy).2 hxy).elim⟩
    · push Not at h3
      exact tf_max_deg_two_le_nine L htf (by omega) (fun v => by have := h4 v; have := h3 v; omega) hne

/-- Any finite triangle-free graph with at most 9 edges (`∑ v, L.degree v ≤ 18`) becomes
bipartite after deleting at most one edge. -/
private theorem tf_le_nine_edges_del1_bip {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3)
    (hedges : ∑ v : V, L.degree v ≤ 18) (hne : Nonempty V) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h k ih =>
    by_cases h7 : k ≤ 7
    · exact tf_card_le_seven_del1_bip L htf (by omega) hne
    by_cases hlow : ∃ v : V, L.degree v ≤ 1
    · obtain ⟨v, hv⟩ := hlow
      let W := {x : V // x ≠ v}
      let Lw : SimpleGraph W := L.induce {x : V | x ≠ v}
      have hWcard : Fintype.card W = k - 1 := by
        have h := Fintype.card_subtype_compl (fun x : V => x = v)
        simp only [Fintype.card_unique, hn] at h
        exact h
      have hWne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      have hWtf : Lw.CliqueFree 3 := by
        intro t ht
        obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
        exact no_triangle_adj htf hab hac hbc
      have hWdeg : ∀ w : W, Lw.degree w ≤ L.degree w.val := by
        intro w
        have hsub : (Lw.neighborFinset w).map (Function.Embedding.subtype _) ⊆ L.neighborFinset w.val := by
          intro z hz
          obtain ⟨u, hu, rfl⟩ := mem_map.mp hz
          exact (L.mem_neighborFinset _ _).mpr ((Lw.mem_neighborFinset _ _).mp hu)
        have hc := card_le_card hsub
        rw [card_map, Lw.card_neighborFinset_eq_degree, L.card_neighborFinset_eq_degree] at hc
        exact hc
      have hWsum : ∑ w : W, Lw.degree w ≤ 18 := by
        calc
          ∑ w : W, Lw.degree w ≤ ∑ w : W, L.degree w.val := sum_le_sum fun w _ => hWdeg w
          _ = ∑ x ∈ (univ.erase v), L.degree x := by
            refine sum_bij (fun w _ => w.val) (fun w _ => mem_erase.mpr ⟨w.property, mem_univ _⟩)
              (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (mem_erase.mp hx).1⟩, mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          _ ≤ ∑ x : V, L.degree x := sum_le_sum_of_subset (erase_subset v univ)
          _ ≤ 18 := hedges
      exact exists_adj_deg_le_one_erase L v hv (ih (k - 1) (by omega) Lw hWtf hWsum hWne hWcard)
    push Not at hlow
    have hmin2 : ∀ v : V, 2 ≤ L.degree v := fun v => by have := hlow v; omega
    have hk9 : k ≤ 9 := by
      have hsum : 2 * k ≤ ∑ v : V, L.degree v := by
        calc
          2 * k = ∑ _v : V, 2 := by simp [hn, mul_comm]
          _ ≤ ∑ v : V, L.degree v := sum_le_sum fun v _ => hmin2 v
      omega
    by_cases hΔ2 : ∀ v : V, L.degree v ≤ 2
    · exact tf_max_deg_two_le_nine L htf (by omega) hΔ2 hne
    push Not at hΔ2
    obtain ⟨v0, hv0⟩ := hΔ2
    have hk8 : k = 8 := by
      have hsum : 2 * (k - 1) + 3 ≤ ∑ v : V, L.degree v := by
        have h1 : ∑ x ∈ univ.erase v0, 2 ≤ ∑ x ∈ univ.erase v0, L.degree x :=
          sum_le_sum fun x _ => hmin2 x
        rw [sum_const, card_erase_of_mem (mem_univ v0), card_univ, hn, smul_eq_mul] at h1
        have h2 := add_sum_erase univ (fun x => L.degree x) (mem_univ v0)
        omega
      omega
    -- Now k = 8, min degree >= 2, sum of degrees <= 18, and some vertex has degree >= 3!
    by_cases h4 : ∃ v : V, 4 ≤ L.degree v
    · obtain ⟨v, hv⟩ := h4
      have hv4 : L.degree v = 4 := by
        have h1 : ∑ x ∈ univ.erase v, 2 ≤ ∑ x ∈ univ.erase v, L.degree x :=
          sum_le_sum fun x _ => hmin2 x
        rw [sum_const, card_erase_of_mem (mem_univ v), card_univ, hn, hk8, smul_eq_mul] at h1
        have h2 := add_sum_erase univ (fun x => L.degree x) (mem_univ v)
        omega
      have hother2 : ∀ u : V, u ≠ v → L.degree u = 2 := by
        intro u huv
        by_contra hne2
        have hu3 : 3 ≤ L.degree u := by have := hmin2 u; omega
        have h1 : ∑ x ∈ (univ.erase v).erase u, 2 ≤ ∑ x ∈ (univ.erase v).erase u, L.degree x :=
          sum_le_sum fun x _ => hmin2 x
        have hu_mem : u ∈ univ.erase v := mem_erase.mpr ⟨huv, mem_univ u⟩
        rw [sum_const, card_erase_of_mem hu_mem, card_erase_of_mem (mem_univ v),
          card_univ, hn, hk8, smul_eq_mul] at h1
        have h2 := add_sum_erase univ (fun x => L.degree x) (mem_univ v)
        have h3 := add_sum_erase (univ.erase v) (fun x => L.degree x) hu_mem
        omega
      let A := L.neighborFinset v
      let C := (insert v A)ᶜ
      have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y := fun x hx y hy hxy =>
        no_triangle_adj htf ((L.mem_neighborFinset v x).mp hx) ((L.mem_neighborFinset v y).mp hy) hxy
      have hvA : v ∉ A := by simp [A]
      have hCcard : C.card = 3 := by
        change (insert v A)ᶜ.card = 3
        rw [card_compl, card_insert_of_notMem hvA, L.card_neighborFinset_eq_degree, hv4, hn, hk8]
      have hC : ∀ x ∉ A, ∀ y ∉ A, L.Adj x y → x ∈ C ∧ y ∈ C := by
        intro x hx y hy hxy
        have hxv : x ≠ v := by rintro rfl; exact hy ((L.mem_neighborFinset x y).mpr hxy)
        have hyv : y ≠ v := by rintro rfl; exact hx ((L.mem_neighborFinset y x).mpr hxy.symm)
        exact ⟨mem_compl.mpr (by simp [hxv, hx]), mem_compl.mpr (by simp [hyv, hy])⟩
      by_cases hmid : ∃ y ∈ C, ∃ x ∈ C, ∃ z ∈ C, x ≠ z ∧ L.Adj y x ∧ L.Adj y z
      · obtain ⟨y, hyC, x, hxC, z, hzC, hxz, hyx, hyz⟩ := hmid
        have htri : ({x, y, z} : Finset V) = C := by
          have hsub : ({x, y, z} : Finset V) ⊆ C := by
            intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          exact eq_of_subset_of_card_le hsub (by
            rw [card_insert_of_notMem (by simp [hyx.ne.symm, hxz]), card_pair hyz.ne]; omega)
        have hnxz : ¬ L.Adj x z := fun h => no_triangle_adj htf hyx hyz h
        have hyv : y ≠ v := fun h => (mem_compl.mp hyC) (h ▸ mem_insert_self v A)
        have hy2 : L.degree y = 2 := hother2 y hyv
        have hynoA : ∀ u ∈ A, ¬ L.Adj y u := by
          intro u huA hyu
          have hsub : ({x, z, u} : Finset V) ⊆ L.neighborFinset y := by
            intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> exact (L.mem_neighborFinset _ _).mpr ‹_›
          have hxu : x ≠ u := fun h => (mem_compl.mp hxC) (mem_insert_of_mem (h ▸ huA))
          have hzu : z ≠ u := fun h => (mem_compl.mp hzC) (mem_insert_of_mem (h ▸ huA))
          have hc := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hxz, hxu]), card_pair hzu,
            L.card_neighborFinset_eq_degree, hy2] at hc
          omega
        apply del1_of_subset_one_zero L (insert y A)
        · refine ⟨v, v, fun a ha b hb hab => ?_⟩
          rcases mem_insert.mp ha with haEq | ha' <;> rcases mem_insert.mp hb with hbEq | hb'
          · exact (L.irrefl (haEq ▸ hbEq ▸ hab)).elim
          · subst haEq; exact (hynoA b hb' hab).elim
          · subst hbEq; exact (hynoA a ha' hab.symm).elim
          · exact (hAind a ha' b hb' hab).elim
        · intro a ha b hb hab
          have haA : a ∉ A := fun h => ha (mem_insert_of_mem h)
          have hbA : b ∉ A := fun h => hb (mem_insert_of_mem h)
          have hay : a ≠ y := fun h => ha (h ▸ mem_insert_self y A)
          have hby : b ≠ y := fun h => hb (h ▸ mem_insert_self y A)
          obtain ⟨haC, hbC⟩ := hC a haA b hbA hab
          rw [← htri] at haC hbC
          simp only [mem_insert, mem_singleton, hay, hby, false_or] at haC hbC
          rcases haC with rfl | rfl <;> rcases hbC with rfl | rfl
          · exact L.irrefl hab
          · exact hnxz hab
          · exact hnxz hab.symm
          · exact L.irrefl hab
      · push Not at hmid
        apply del1_of_subset_zero_one L A hAind
        by_cases hE : ∃ a ∈ C, ∃ b ∈ C, L.Adj a b
        · obtain ⟨a, haC, b, hbC, hab⟩ := hE
          refine ⟨a, b, fun x hx y hy hxy => ?_⟩
          obtain ⟨hxC, hyC⟩ := hC x hx y hy hxy
          by_cases hxa : x = a
          · subst hxa
            by_cases hyb : y = b
            · exact Or.inl ⟨rfl, hyb⟩
            · exact (hmid x hxC b hbC y hyC (Ne.symm hyb) hab hxy).elim
          · by_cases hxb : x = b
            · subst hxb
              by_cases hya : y = a
              · exact Or.inr ⟨rfl, hya⟩
              · exact (hmid x hxC a haC y hyC (Ne.symm hya) hab.symm hxy).elim
            · by_cases hya : y = a
              · subst hya; exact (hmid y hyC b hbC x hxC (Ne.symm hxb) hab hxy.symm).elim
              · by_cases hyb : y = b
                · subst hyb; exact (hmid y hyC a haC x hxC (Ne.symm hxa) hab.symm hxy.symm).elim
                · have hsub : ({a, b, x, y} : Finset V) ⊆ C := by
                    intro w hw; simp only [mem_insert, mem_singleton] at hw
                    rcases hw with rfl | rfl | rfl | rfl <;> assumption
                  have hc := card_le_card hsub
                  rw [card_insert_of_notMem (by simp [hab.ne, Ne.symm hxa, Ne.symm hya]),
                    card_insert_of_notMem (by simp [Ne.symm hxb, Ne.symm hyb]), card_pair hxy.ne] at hc
                  omega
        · push Not at hE
          exact ⟨v, v, fun x hx y hy hxy => (hE x (hC x hx y hy hxy).1 y (hC x hx y hy hxy).2 hxy).elim⟩
    · -- Maximum degree is 3 (at most two vertices of degree 3, at least six of degree 2)
      push Not at h4
      have hv03 : L.degree v0 = 3 := by have := h4 v0; omega
      have hatMostOneOther3 : ∀ u w : V, u ≠ v0 → w ≠ v0 → u ≠ w → L.degree u = 3 → L.degree w = 3 → False := by
        intro u w huv hwv huw hu3 hw3
        have hsub : ({v0, u, w} : Finset V) ⊆ univ := subset_univ _
        let R := univ \ {v0, u, w}
        have hRcard : R.card = 5 := by
          rw [card_sdiff_of_subset hsub, card_univ, hn, hk8,
            card_insert_of_notMem (by simp [Ne.symm huv, Ne.symm hwv]), card_pair huw]
        have h1 : ∑ x ∈ R, 2 ≤ ∑ x ∈ R, L.degree x := sum_le_sum fun x _ => hmin2 x
        rw [sum_const, hRcard, smul_eq_mul] at h1
        have hsum : (∑ x ∈ R, L.degree x) + (∑ x ∈ ({v0, u, w} : Finset V), L.degree x) = ∑ x : V, L.degree x :=
          sum_sdiff hsub
        rw [sum_insert (by simp [Ne.symm huv, Ne.symm hwv]), sum_pair huw, hv03, hu3, hw3] at hsum
        omega
      let A := L.neighborFinset v0
      let C := (insert v0 A)ᶜ
      have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y := fun x hx y hy hxy =>
        no_triangle_adj htf ((L.mem_neighborFinset v0 x).mp hx) ((L.mem_neighborFinset v0 y).mp hy) hxy
      have hv0A : v0 ∉ A := by simp [A]
      have hAcard : A.card = 3 := by rw [L.card_neighborFinset_eq_degree, hv03]
      have hCcard : C.card = 4 := by
        change (insert v0 A)ᶜ.card = 4
        rw [card_compl, card_insert_of_notMem hv0A, hAcard, hn, hk8]
      have hC : ∀ x ∉ A, ∀ y ∉ A, L.Adj x y → x ∈ C ∧ y ∈ C := by
        intro x hx y hy hxy
        have hxv : x ≠ v0 := by rintro rfl; exact hy ((L.mem_neighborFinset x y).mpr hxy)
        have hyv : y ≠ v0 := by rintro rfl; exact hx ((L.mem_neighborFinset y x).mpr hxy.symm)
        exact ⟨mem_compl.mpr (by simp [hxv, hx]), mem_compl.mpr (by simp [hyv, hy])⟩
      have hACdisj : Disjoint A C := disjoint_left.mpr fun x hx hxc => (mem_compl.mp hxc) (mem_insert_of_mem hx)
      have hv0C : v0 ∉ C := by simp [C]
      have hpart : (insert v0 A) ∪ C = univ := by ext x; simp [C]; tauto
      -- Edge count inside C: ∑_{c ∈ C} d_C(c) <= 6 (at most 3 edges in C)
      have hdegA_cross : ∀ a ∈ A, (C.filter (L.Adj a)).card + 1 = L.degree a := by
        intro a ha
        have hEq : insert v0 (C.filter (L.Adj a)) = L.neighborFinset a := by
          ext z
          simp only [mem_insert, mem_filter, L.mem_neighborFinset]
          constructor
          · rintro (hzv | ⟨_, haz⟩)
            · rw [hzv]; exact ((L.mem_neighborFinset v0 a).mp ha).symm
            · exact haz
          · intro haz
            by_cases hzv : z = v0
            · exact Or.inl hzv
            · refine Or.inr ⟨mem_compl.mpr ?_, haz⟩
              intro hz
              rcases mem_insert.mp hz with rfl | hzA
              · exact hzv rfl
              · exact hAind a ha z hzA haz
        have := congrArg Finset.card hEq
        rw [card_insert_of_notMem (fun h => hv0C (mem_filter.mp h).1), L.card_neighborFinset_eq_degree] at this
        exact this
      have hdegC_split : ∀ c ∈ C, (A.filter (L.Adj c)).card + (C.filter (L.Adj c)).card = L.degree c := by
        intro c hc
        have hEq : (A.filter (L.Adj c)) ∪ (C.filter (L.Adj c)) = L.neighborFinset c := by
          ext z
          simp only [mem_union, mem_filter, L.mem_neighborFinset]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
          · intro hcz
            have hzv : z ≠ v0 := by
              intro hzv
              rw [hzv] at hcz
              exact (mem_compl.mp hc) (mem_insert_of_mem ((L.mem_neighborFinset v0 c).mpr hcz.symm))
            by_cases hzA : z ∈ A
            · exact Or.inl ⟨hzA, hcz⟩
            · exact Or.inr ⟨mem_compl.mpr (by simp [hzv, hzA]), hcz⟩
        have := congrArg Finset.card hEq
        rw [card_union_of_disjoint (hACdisj.mono (filter_subset _ _) (filter_subset _ _)),
          L.card_neighborFinset_eq_degree] at this
        exact this
      have hcross_eq : ∑ a ∈ A, (C.filter (L.Adj a)).card = ∑ c ∈ C, (A.filter (L.Adj c)).card := by
        simp_rw [card_filter]
        rw [sum_comm]
        exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => by simp [L.adj_comm]
      have hsum_all : L.degree v0 + (∑ a ∈ A, L.degree a) + (∑ c ∈ C, L.degree c) = ∑ x : V, L.degree x := by
        have h1 := sum_union (s₁ := insert v0 A) (s₂ := C) (f := fun x => L.degree x)
          (disjoint_compl_right)
        rw [hpart, sum_insert hv0A] at h1
        omega
      have hsumC_le6 : ∑ c ∈ C, (C.filter (L.Adj c)).card ≤ 6 := by
        have hA_ge : 3 ≤ ∑ a ∈ A, (C.filter (L.Adj a)).card := by
          have : ∑ a ∈ A, 1 ≤ ∑ a ∈ A, (C.filter (L.Adj a)).card := sum_le_sum fun a ha => by
            have := hdegA_cross a ha; have := hmin2 a; omega
          simpa [hAcard] using this
        have hAsum : ∑ a ∈ A, L.degree a = (∑ a ∈ A, (C.filter (L.Adj a)).card) + 3 := by
          have h1 : ∑ a ∈ A, ((C.filter (L.Adj a)).card + 1) = ∑ a ∈ A, L.degree a :=
            sum_congr rfl hdegA_cross
          rw [sum_add_distrib, sum_const, hAcard, smul_eq_mul, mul_one] at h1
          exact h1.symm
        have hCsum : ∑ c ∈ C, L.degree c =
            (∑ c ∈ C, (A.filter (L.Adj c)).card) + (∑ c ∈ C, (C.filter (L.Adj c)).card) := by
          rw [← sum_add_distrib]
          exact (sum_congr rfl hdegC_split).symm
        omega
      -- Helper: if some y ∈ C has d_C(y) >= 2 and moving y to A gives <= 1 bad edge total!
      -- Check if ∃ y ∈ C with d_C(y) >= 2:
      by_cases hdeg2 : ∃ y ∈ C, 2 ≤ (C.filter (L.Adj y)).card
      · -- Even better: check if there is a y ∈ C with d_C(y) >= 2 AND (d_A(y) = 0 OR e(C \ {y}) = 0)!
        have hgood_y : ∃ y ∈ C,
            ((A.filter (L.Adj y)).card = 0 ∧
              ∃ a b : V, ∀ u ∈ C.erase y, ∀ w ∈ C.erase y, L.Adj u w → (u = a ∧ w = b) ∨ (u = b ∧ w = a)) ∨
            ((A.filter (L.Adj y)).card ≤ 1 ∧
              ∀ u ∈ C.erase y, ∀ w ∈ C.erase y, ¬ L.Adj u w) := by
          -- Helper: sum of d_C over C.erase y is <= 2 iff at most 1 edge in C.erase y; = 0 iff 0 edges.
          have herase_sum : ∀ y ∈ C,
              (∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card) + 2 * (C.filter (L.Adj y)).card =
                ∑ c ∈ C, (C.filter (L.Adj c)).card := by
            intro y hy
            have h1 := add_sum_erase C (fun c => (C.filter (L.Adj c)).card) hy
            have h2 : ∀ u ∈ C.erase y,
                (C.filter (L.Adj u)).card = ((C.erase y).filter (L.Adj u)).card + if L.Adj u y then 1 else 0 := by
              intro u hu
              by_cases huy : L.Adj u y
              · have heq : C.filter (L.Adj u) = insert y ((C.erase y).filter (L.Adj u)) := by
                  ext w
                  simp only [mem_filter, mem_insert, mem_erase]
                  constructor
                  · rintro ⟨hwC, huw⟩
                    by_cases hwy : w = y
                    · exact Or.inl hwy
                    · exact Or.inr ⟨⟨hwy, hwC⟩, huw⟩
                  · rintro (rfl | ⟨⟨_, hwC⟩, huw⟩)
                    · exact ⟨hy, huy⟩
                    · exact ⟨hwC, huw⟩
                rw [heq, card_insert_of_notMem (by simp), if_pos huy]
              · have heq : C.filter (L.Adj u) = (C.erase y).filter (L.Adj u) := by
                  ext w
                  simp only [mem_filter, mem_erase]
                  constructor
                  · rintro ⟨hwC, huw⟩; exact ⟨⟨fun h => huy (h ▸ huw), hwC⟩, huw⟩
                  · rintro ⟨⟨_, hwC⟩, huw⟩; exact ⟨hwC, huw⟩
                rw [heq, if_neg huy, add_zero]
            have h3 : ∑ u ∈ C.erase y, (if L.Adj u y then 1 else 0) = (C.filter (L.Adj y)).card := by
              rw [← card_filter]
              congr 1
              ext u
              simp only [mem_filter, mem_erase]
              constructor
              · rintro ⟨⟨_, huC⟩, huy⟩; exact ⟨huC, huy.symm⟩
              · rintro ⟨huC, hyu⟩; exact ⟨⟨hyu.ne.symm, huC⟩, hyu.symm⟩
            have hsum_e : ∑ u ∈ C.erase y, (C.filter (L.Adj u)).card =
                (∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card) + (C.filter (L.Adj y)).card := by
              rw [← h3, ← sum_add_distrib]
              exact sum_congr rfl h2
            omega
          have hatmost1_of_sum_le2 : ∀ (S : Finset V), (∑ u ∈ S, (S.filter (L.Adj u)).card) ≤ 2 →
              ∃ a b : V, ∀ u ∈ S, ∀ w ∈ S, L.Adj u w → (u = a ∧ w = b) ∨ (u = b ∧ w = a) := by
            intro S hS
            by_cases hE : ∃ a ∈ S, ∃ b ∈ S, L.Adj a b
            · obtain ⟨a, ha, b, hb, hab⟩ := hE
              refine ⟨a, b, fun u hu w hw huw => ?_⟩
              by_contra hne
              have hdistinct : ¬ (({a, b} : Finset V) = {u, w}) := by
                intro heq
                have huin : u ∈ ({a, b} : Finset V) := heq ▸ mem_insert_self u {w}
                have hwin : w ∈ ({a, b} : Finset V) := heq ▸ mem_insert_of_mem (mem_singleton_self w)
                rcases mem_insert.mp huin with huEq | huin <;> rcases mem_insert.mp hwin with hwEq | hwin
                · exact L.irrefl (huEq ▸ hwEq ▸ huw)
                · exact hne (Or.inl ⟨huEq, mem_singleton.mp hwin⟩)
                · exact hne (Or.inr ⟨mem_singleton.mp huin, hwEq⟩)
                · exact L.irrefl (mem_singleton.mp huin ▸ mem_singleton.mp hwin ▸ huw)
              -- Sum of degrees over S is >= 4 since two distinct edges exist!
              -- Wait: count ordered adjacent pairs (x, y) in S × S:
              have hpairs : ∑ x ∈ S, (S.filter (L.Adj x)).card =
                  ((S ×ˢ S).filter (fun p => L.Adj p.1 p.2)).card := by
                rw [card_filter, sum_product]
                exact sum_congr rfl fun x _ => by rw [card_filter]
              have hsub4 : ({(a, b), (b, a), (u, w), (w, u)} : Finset (V × V)) ⊆
                  (S ×ˢ S).filter (fun p => L.Adj p.1 p.2) := by
                intro p hp
                simp only [mem_insert, mem_singleton] at hp
                rcases hp with rfl | rfl | rfl | rfl
                · exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩
                · exact mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, hab.symm⟩
                · exact mem_filter.mpr ⟨mem_product.mpr ⟨hu, hw⟩, huw⟩
                · exact mem_filter.mpr ⟨mem_product.mpr ⟨hw, hu⟩, huw.symm⟩
              have h1 : (a, b) ≠ (b, a) := fun h => hab.ne (congrArg Prod.fst h)
              have h2 : (u, w) ≠ (w, u) := fun h => huw.ne (congrArg Prod.fst h)
              have h3 : (a, b) ≠ (u, w) := fun h => hne (Or.inl ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩)
              have h4' : (a, b) ≠ (w, u) := fun h => hne (Or.inr ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩)
              have h5 : (b, a) ≠ (u, w) := fun h => hne (Or.inr ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩)
              have h6 : (b, a) ≠ (w, u) := fun h => hne (Or.inl ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩)
              have hc := card_le_card hsub4
              rw [card_insert_of_notMem (by simp [h1, h3, h4']),
                card_insert_of_notMem (by simp [h5, h6]), card_pair h2] at hc
              omega
            · push Not at hE
              exact ⟨v0, v0, fun u hu w hw huw => (hE u hu w hw huw).elim⟩
          have hzero_of_sum_eq0 : ∀ (S : Finset V), (∑ u ∈ S, (S.filter (L.Adj u)).card) = 0 →
              ∀ u ∈ S, ∀ w ∈ S, ¬ L.Adj u w := by
            intro S hS u hu w hw huw
            have h0 := (sum_eq_zero_iff.mp hS) u hu
            exact Finset.notMem_empty w (card_eq_zero.mp h0 ▸ mem_filter.mpr ⟨hw, huw⟩)
          obtain ⟨y, hyC, hy2⟩ := hdeg2
          have hy_rem := herase_sum y hyC
          by_cases hrem0 : ∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card = 0
          · refine ⟨y, hyC, Or.inr ⟨?_, hzero_of_sum_eq0 _ hrem0⟩⟩
            have := hdegC_split y hyC; have := h4 y; omega
          · -- Remainder sum is > 0 (so >= 2) and <= 2, hence d_C(y) = 2 and sum_C = 6!
            have hyd2 : (C.filter (L.Adj y)).card = 2 := by omega
            have hrem2 : ∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card ≤ 2 := by omega
            by_cases hyA0 : (A.filter (L.Adj y)).card = 0
            · exact ⟨y, hyC, Or.inl ⟨hyA0, hatmost1_of_sum_le2 _ hrem2⟩⟩
            · -- y has degree 3 (d_A(y) = 1, d_C(y) = 2), and ∑_{c ∈ C} d_C(c) = 6 on 4 vertices!
              -- Look at the 3 vertices of C.erase y: their sum of d_C is 6 - 2 = 4, so SOME z ∈ C.erase y has d_C(z) >= 2!
              have hy3 : L.degree y = 3 := by have := hdegC_split y hyC; have := h4 y; omega
              have hrem_even : Even (∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card) := by
                let Ly := L.induce ((C.erase y : Finset V) : Set V)
                have hEq : ∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card = ∑ u : C.erase y, Ly.degree u := by
                  refine sum_bij (fun u hu => ⟨u, hu⟩) (fun _ _ => mem_univ _)
                    (fun _ _ _ _ h => congrArg Subtype.val h) (fun x _ => ⟨x.val, x.property, rfl⟩) ?_
                  intro u hu
                  rw [← Ly.card_neighborFinset_eq_degree]
                  refine card_bij (fun z hz => ⟨z, (mem_filter.mp hz).1⟩)
                    (fun z hz => (Ly.mem_neighborFinset _ _).mpr (mem_filter.mp hz).2)
                    (fun _ _ _ _ h => congrArg Subtype.val h)
                    (fun z hz => ⟨z.val, mem_filter.mpr ⟨z.property, (Ly.mem_neighborFinset _ _).mp hz⟩, rfl⟩)
                rw [hEq]
                exact ⟨Ly.edgeFinset.card, by simpa [two_mul] using Ly.sum_degrees_eq_twice_card_edges⟩
              have hrem_eq2 : ∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card = 2 := by
                obtain ⟨q, hq⟩ := hrem_even; omega
              have hsum_er : ∑ u ∈ C.erase y, (C.filter (L.Adj u)).card = 4 := by
                have := add_sum_erase C (fun c => (C.filter (L.Adj c)).card) hyC
                omega
              have hex_z : ∃ z ∈ C.erase y, 2 ≤ (C.filter (L.Adj z)).card := by
                by_contra! hall1
                have hle : ∑ u ∈ C.erase y, (C.filter (L.Adj u)).card ≤ ∑ _u ∈ C.erase y, 1 :=
                  sum_le_sum fun u hu => by have := hall1 u hu; omega
                rw [sum_const, card_erase_of_mem hyC, hCcard, smul_eq_mul] at hle
                omega
              obtain ⟨z, hzE, hz2⟩ := hex_z
              have hzC : z ∈ C := mem_of_mem_erase hzE
              have hzy : z ≠ y := (mem_erase.mp hzE).1
              have hyv0 : y ≠ v0 := fun h => hv0C (h ▸ hyC)
              have hzv0 : z ≠ v0 := fun h => hv0C (h ▸ hzC)
              have hzdeg2 : L.degree z = 2 := by
                by_contra hne2
                have hz3 : L.degree z = 3 := by have := hmin2 z; have := h4 z; omega
                exact hatMostOneOther3 y z hyv0 hzv0 hzy.symm hy3 hz3
              have hzA0 : (A.filter (L.Adj z)).card = 0 := by have := hdegC_split z hzC; omega
              have hz_rem := herase_sum z hzC
              exact ⟨z, hzC, Or.inl ⟨hzA0, hatmost1_of_sum_le2 _ (by omega)⟩⟩
        obtain ⟨y, hyC, hcase⟩ := hgood_y
        rcases hcase with ⟨hyA0, a, b, hab⟩ | ⟨hyA1, hnoB⟩
        · -- Move y to A: A ∪ {y} is independent, rest has at most 1 edge!
          apply del1_of_subset_zero_one L (insert y A)
          · intro u hu w hw huw
            rcases mem_insert.mp hu with huEq | hu' <;> rcases mem_insert.mp hw with hwEq | hw'
            · exact L.irrefl (huEq ▸ hwEq ▸ huw)
            · subst huEq; exact Finset.notMem_empty w (card_eq_zero.mp hyA0 ▸ mem_filter.mpr ⟨hw', huw⟩)
            · subst hwEq; exact Finset.notMem_empty u (card_eq_zero.mp hyA0 ▸ mem_filter.mpr ⟨hu', huw.symm⟩)
            · exact hAind u hu' w hw' huw
          · refine ⟨a, b, fun u hu w hw huw => ?_⟩
            have huA : u ∉ A := fun h => hu (mem_insert_of_mem h)
            have hwA : w ∉ A := fun h => hw (mem_insert_of_mem h)
            have huy : u ≠ y := fun h => hu (h ▸ mem_insert_self y A)
            have hwy : w ≠ y := fun h => hw (h ▸ mem_insert_self y A)
            obtain ⟨huC, hwC⟩ := hC u huA w hwA huw
            exact hab u (mem_erase.mpr ⟨huy, huC⟩) w (mem_erase.mpr ⟨hwy, hwC⟩) huw
        · -- Move y to A: A ∪ {y} has <= 1 edge, rest has 0 edges!
          apply del1_of_subset_one_zero L (insert y A)
          · by_cases hnb : ∃ u ∈ A, L.Adj y u
            · obtain ⟨u, huA, hyu⟩ := hnb
              refine ⟨y, u, fun a ha b hb hab => ?_⟩
              rcases mem_insert.mp ha with haEq | ha' <;> rcases mem_insert.mp hb with hbEq | hb'
              · exact (L.irrefl (haEq ▸ hbEq ▸ hab)).elim
              · subst haEq; exact Or.inl ⟨rfl, card_le_one_iff.mp hyA1 (mem_filter.mpr ⟨hb', hab⟩) (mem_filter.mpr ⟨huA, hyu⟩)⟩
              · subst hbEq; exact Or.inr ⟨card_le_one_iff.mp hyA1 (mem_filter.mpr ⟨ha', hab.symm⟩) (mem_filter.mpr ⟨huA, hyu⟩), rfl⟩
              · exact (hAind a ha' b hb' hab).elim
            · push Not at hnb
              refine ⟨v0, v0, fun a ha b hb hab => ?_⟩
              rcases mem_insert.mp ha with haEq | ha' <;> rcases mem_insert.mp hb with hbEq | hb'
              · exact (L.irrefl (haEq ▸ hbEq ▸ hab)).elim
              · subst haEq; exact (hnb b hb' hab).elim
              · subst hbEq; exact (hnb a ha' hab.symm).elim
              · exact (hAind a ha' b hb' hab).elim
          · intro u hu w hw huw
            have huA : u ∉ A := fun h => hu (mem_insert_of_mem h)
            have hwA : w ∉ A := fun h => hw (mem_insert_of_mem h)
            have huy : u ≠ y := fun h => hu (h ▸ mem_insert_self y A)
            have hwy : w ≠ y := fun h => hw (h ▸ mem_insert_self y A)
            obtain ⟨huC, hwC⟩ := hC u huA w hwA huw
            exact hnoB u (mem_erase.mpr ⟨huy, huC⟩) w (mem_erase.mpr ⟨hwy, hwC⟩) huw
      · -- No vertex in C has d_C >= 2! So every c ∈ C has d_C(c) <= 1!
        push Not at hdeg2
        have hdC1 : ∀ c ∈ C, (C.filter (L.Adj c)).card ≤ 1 := fun c hc => by have := hdeg2 c hc; omega
        by_cases hsumC2 : ∑ c ∈ C, (C.filter (L.Adj c)).card ≤ 2
        · -- At most 1 edge in C! Just take A = N(v0)!
          apply del1_of_subset_zero_one L A hAind
          by_cases hE : ∃ a ∈ C, ∃ b ∈ C, L.Adj a b
          · obtain ⟨a, haC, b, hbC, hab⟩ := hE
            refine ⟨a, b, fun x hx y hy hxy => ?_⟩
            obtain ⟨hxC, hyC⟩ := hC x hx y hy hxy
            by_contra hne
            have hpairs : ∑ u ∈ C, (C.filter (L.Adj u)).card =
                ((C ×ˢ C).filter (fun p => L.Adj p.1 p.2)).card := by
              rw [card_filter, sum_product]
              exact sum_congr rfl fun u _ => by rw [card_filter]
            have hsub4 : ({(a, b), (b, a), (x, y), (y, x)} : Finset (V × V)) ⊆
                (C ×ˢ C).filter (fun p => L.Adj p.1 p.2) := by
              intro p hp
              simp only [mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl
              · exact mem_filter.mpr ⟨mem_product.mpr ⟨haC, hbC⟩, hab⟩
              · exact mem_filter.mpr ⟨mem_product.mpr ⟨hbC, haC⟩, hab.symm⟩
              · exact mem_filter.mpr ⟨mem_product.mpr ⟨hxC, hyC⟩, hxy⟩
              · exact mem_filter.mpr ⟨mem_product.mpr ⟨hyC, hxC⟩, hxy.symm⟩
            have h1 : (a, b) ≠ (b, a) := fun h => hab.ne (congrArg Prod.fst h)
            have h2 : (x, y) ≠ (y, x) := fun h => hxy.ne (congrArg Prod.fst h)
            have h3 : (a, b) ≠ (x, y) := fun h => hne (Or.inl ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩)
            have h4' : (a, b) ≠ (y, x) := fun h => hne (Or.inr ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩)
            have h5 : (b, a) ≠ (x, y) := fun h => hne (Or.inr ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩)
            have h6 : (b, a) ≠ (y, x) := fun h => hne (Or.inl ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩)
            have hc := card_le_card hsub4
            rw [card_insert_of_notMem (by simp [h1, h3, h4']),
              card_insert_of_notMem (by simp [h5, h6]), card_pair h2] at hc
            omega
          · push Not at hE
            exact ⟨v0, v0, fun x hx y hy hxy => (hE x (hC x hx y hy hxy).1 y (hC x hx y hy hxy).2 hxy).elim⟩
        · -- 2K2 in C: ∑_{c ∈ C} d_C(c) = 4, every c ∈ C has d_C(c) = 1 and d_A(c) = 1!
          have hsumC4 : ∑ c ∈ C, (C.filter (L.Adj c)).card = 4 := by
            have hle4 : ∑ c ∈ C, (C.filter (L.Adj c)).card ≤ 4 := by
              calc
                _ ≤ ∑ _c ∈ C, 1 := sum_le_sum hdC1
                _ = 4 := by simp [hCcard]
            -- Parity: sum of degrees in induced graph C is even!
            have heven : Even (∑ c ∈ C, (C.filter (L.Adj c)).card) := by
              let LC := L.induce (C : Set V)
              have hEq : ∑ c ∈ C, (C.filter (L.Adj c)).card = ∑ c : C, LC.degree c := by
                refine sum_bij (fun c hc => ⟨c, hc⟩) (fun _ _ => mem_univ _)
                  (fun _ _ _ _ h => congrArg Subtype.val h) (fun x _ => ⟨x.val, x.property, rfl⟩) ?_
                intro c hc
                rw [← LC.card_neighborFinset_eq_degree]
                refine card_bij (fun z hz => ⟨z, (mem_filter.mp hz).1⟩)
                  (fun z hz => (LC.mem_neighborFinset _ _).mpr (mem_filter.mp hz).2)
                  (fun _ _ _ _ h => congrArg Subtype.val h)
                  (fun z hz => ⟨z.val, mem_filter.mpr ⟨z.property, (LC.mem_neighborFinset _ _).mp hz⟩, rfl⟩)
              rw [hEq]
              exact ⟨LC.edgeFinset.card, by simpa [two_mul] using LC.sum_degrees_eq_twice_card_edges⟩
            obtain ⟨t, ht⟩ := heven
            omega
          have hcross4 : ∑ c ∈ C, (A.filter (L.Adj c)).card = 4 := by
            have hge4 : 4 ≤ ∑ c ∈ C, (A.filter (L.Adj c)).card := by
              have : ∑ c ∈ C, 1 ≤ ∑ c ∈ C, (A.filter (L.Adj c)).card := sum_le_sum fun c hc => by
                have := hdegC_split c hc; have := hmin2 c; have := hdC1 c hc; omega
              simpa [hCcard] using this
            have hAsum : ∑ a ∈ A, L.degree a = (∑ a ∈ A, (C.filter (L.Adj a)).card) + 3 := by
              have h1 : ∑ a ∈ A, ((C.filter (L.Adj a)).card + 1) = ∑ a ∈ A, L.degree a :=
                sum_congr rfl hdegA_cross
              rw [sum_add_distrib, sum_const, hAcard, smul_eq_mul, mul_one] at h1
              exact h1.symm
            have hCsum : ∑ c ∈ C, L.degree c =
                (∑ c ∈ C, (A.filter (L.Adj c)).card) + (∑ c ∈ C, (C.filter (L.Adj c)).card) := by
              rw [← sum_add_distrib]
              exact (sum_congr rfl hdegC_split).symm
            omega
          have hdA1 : ∀ c ∈ C, (A.filter (L.Adj c)).card = 1 := by
            intro c hc
            have hge : ∀ u ∈ C, 1 ≤ (A.filter (L.Adj u)).card := fun u hu => by
              have := hdegC_split u hu; have := hmin2 u; have := hdC1 u hu; omega
            by_contra hne1
            have hgt : 2 ≤ (A.filter (L.Adj c)).card := by have := hge c hc; omega
            have h1 := add_sum_erase C (fun u => (A.filter (L.Adj u)).card) hc
            have h2 : ∑ u ∈ C.erase c, 1 ≤ ∑ u ∈ C.erase c, (A.filter (L.Adj u)).card :=
              sum_le_sum fun u hu => hge u (mem_of_mem_erase hu)
            rw [sum_const, card_erase_of_mem hc, hCcard, smul_eq_mul] at h2
            omega
          -- By Pigeonhole on A (card 3) and ∑_{a ∈ A} |C.filter (L.Adj a)| = 4, some a ∈ A has >= 2 neighbors in C!
          have hex_a : ∃ a ∈ A, 2 ≤ (C.filter (L.Adj a)).card := by
            by_contra! hall
            have hle : ∑ a ∈ A, (C.filter (L.Adj a)).card ≤ ∑ _a ∈ A, 1 :=
              sum_le_sum fun a ha => by have := hall a ha; omega
            rw [sum_const, hAcard, smul_eq_mul] at hle
            omega
          obtain ⟨a, haA, ha2⟩ := hex_a
          -- Move a out of A and move C.filter (L.Adj a) into A!
          let S := (A.erase a) ∪ (C.filter (L.Adj a))
          apply del1_of_subset_zero_one L S
          · intro x hx y hy hxy
            rcases mem_union.mp hx with hxA | hxC <;> rcases mem_union.mp hy with hyA | hyC
            · exact hAind x (mem_of_mem_erase hxA) y (mem_of_mem_erase hyA) hxy
            · -- y ∈ C, L.Adj a y, and x ∈ A.erase a with L.Adj x y -> d_A(y) >= 2, contradiction!
              have h1 : a ∈ A.filter (L.Adj y) := mem_filter.mpr ⟨haA, (mem_filter.mp hyC).2.symm⟩
              have h2 : x ∈ A.filter (L.Adj y) := mem_filter.mpr ⟨mem_of_mem_erase hxA, hxy.symm⟩
              have hne : x ≠ a := (mem_erase.mp hxA).1
              have hc := card_le_one_iff.mp (by rw [hdA1 y (mem_filter.mp hyC).1]) h2 h1
              exact hne hc
            · have h1 : a ∈ A.filter (L.Adj x) := mem_filter.mpr ⟨haA, (mem_filter.mp hxC).2.symm⟩
              have h2 : y ∈ A.filter (L.Adj x) := mem_filter.mpr ⟨mem_of_mem_erase hyA, hxy⟩
              have hne : y ≠ a := (mem_erase.mp hyA).1
              have hc := card_le_one_iff.mp (by rw [hdA1 x (mem_filter.mp hxC).1]) h2 h1
              exact hne hc
            · -- x, y both adjacent to a -> triangle a-x-y!
              exact no_triangle_adj htf (mem_filter.mp hxC).2 (mem_filter.mp hyC).2 hxy
          · -- Show the ONLY possible edge outside S is {v0, a}!
            -- First show |C.filter (L.Adj a)| = 2 and the remaining 2 vertices of C are NOT adjacent!
            have ha_eq2 : (C.filter (L.Adj a)).card = 2 := by
              have := hdegA_cross a haA; have := h4 a; omega
            let C1 := C.filter (L.Adj a)
            let C2 := C \ C1
            have hC2card : C2.card = 2 := by
              rw [card_sdiff_of_subset (filter_subset _ _), hCcard, ha_eq2]
            -- Every vertex in C has d_C = 1 (since sum = 4 and all <= 1)
            have hdC_eq1 : ∀ c ∈ C, (C.filter (L.Adj c)).card = 1 := by
              intro c hc
              by_contra hne1
              have h0 : (C.filter (L.Adj c)).card = 0 := by have := hdC1 c hc; omega
              have h1 := add_sum_erase C (fun u => (C.filter (L.Adj u)).card) hc
              have h2 : ∑ u ∈ C.erase c, (C.filter (L.Adj u)).card ≤ ∑ _u ∈ C.erase c, 1 :=
                sum_le_sum fun u hu => hdC1 u (mem_of_mem_erase hu)
              rw [sum_const, card_erase_of_mem hc, hCcard, smul_eq_mul] at h2
              omega
            -- No two vertices in C1 are adjacent (triangle-free with a!), so each of the 2 vertices in C1
            -- has its unique C-neighbor in C2! Those 2 neighbors in C2 are distinct (since each vertex in C2 has d_C = 1).
            -- Hence NO two vertices in C2 are adjacent!
            have hC2ind : ∀ x ∈ C2, ∀ y ∈ C2, ¬ L.Adj x y := by
              intro x hx y hy hxy
              -- Every u ∈ C1 has its unique C-neighbor in C2, and since x,y ∈ C2 are adjacent to each other,
              -- neither x nor y can be adjacent to any u ∈ C1 (else d_C(x) >= 2)!
              obtain ⟨u, hu⟩ := card_pos.mp (by rw [ha_eq2]; omega : 0 < C1.card)
              have huC : u ∈ C := (mem_filter.mp hu).1
              obtain ⟨w, hw⟩ := card_pos.mp (by rw [hdC_eq1 u huC]; omega)
              have hwC : w ∈ C := (mem_filter.mp hw).1
              have huw : L.Adj u w := (mem_filter.mp hw).2
              have hwC2 : w ∈ C2 := by
                refine mem_sdiff.mpr ⟨hwC, fun hwC1 => ?_⟩
                exact no_triangle_adj htf (mem_filter.mp hu).2 (mem_filter.mp hwC1).2 huw
              have hpair : ({x, y} : Finset V) = C2 := eq_of_subset_of_card_le
                (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩)
                (by rw [card_pair hxy.ne, hC2card])
              rw [← hpair] at hwC2
              rcases mem_insert.mp hwC2 with hwx | hwC2
              · rw [hwx] at huw
                have : ({y, u} : Finset V) ⊆ C.filter (L.Adj x) := by
                  intro z hz; rcases mem_insert.mp hz with rfl | hz
                  · exact mem_filter.mpr ⟨(mem_sdiff.mp hy).1, hxy⟩
                  · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨huC, huw.symm⟩
                have hyu : y ≠ u := fun h => (mem_sdiff.mp hy).2 (h ▸ hu)
                have hc := card_le_card this
                rw [card_pair hyu, hdC_eq1 x (mem_sdiff.mp hx).1] at hc
                omega
              · rw [mem_singleton.mp hwC2] at huw
                have : ({x, u} : Finset V) ⊆ C.filter (L.Adj y) := by
                  intro z hz; rcases mem_insert.mp hz with rfl | hz
                  · exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hxy.symm⟩
                  · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨huC, huw.symm⟩
                have hxu : x ≠ u := fun h => (mem_sdiff.mp hx).2 (h ▸ hu)
                have hc := card_le_card this
                rw [card_pair hxu, hdC_eq1 y (mem_sdiff.mp hy).1] at hc
                omega
            refine ⟨v0, a, fun x hx y hy hxy => ?_⟩
            have hmemOut : ∀ z, z ∉ S → z = v0 ∨ z = a ∨ z ∈ C2 := by
              intro z hz
              by_cases hzv : z = v0
              · exact Or.inl hzv
              by_cases hza : z = a
              · exact Or.inr (Or.inl hza)
              right; right
              have hzA : z ∉ A := fun h => hz (mem_union_left _ (mem_erase.mpr ⟨hza, h⟩))
              have hzC : z ∈ C := mem_compl.mpr (by simp [hzv, hzA])
              exact mem_sdiff.mpr ⟨hzC, fun h => hz (mem_union_right _ h)⟩
            rcases hmemOut x hx with hxv | hxa | hx2 <;> rcases hmemOut y hy with hyv | hya | hy2
            · exact (L.irrefl (hxv ▸ hyv ▸ hxy)).elim
            · exact Or.inl ⟨hxv, hya⟩
            · rw [hxv] at hxy
              exact ((mem_compl.mp (mem_sdiff.mp hy2).1) (mem_insert_of_mem ((L.mem_neighborFinset v0 y).mpr hxy))).elim
            · exact Or.inr ⟨hxa, hyv⟩
            · exact (L.irrefl (hxa ▸ hya ▸ hxy)).elim
            · rw [hxa] at hxy
              exact ((mem_sdiff.mp hy2).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy2).1, hxy⟩)).elim
            · rw [hyv] at hxy
              exact ((mem_compl.mp (mem_sdiff.mp hx2).1) (mem_insert_of_mem ((L.mem_neighborFinset v0 x).mpr hxy.symm))).elim
            · rw [hya] at hxy
              exact ((mem_sdiff.mp hx2).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx2).1, hxy.symm⟩)).elim
            · exact (hC2ind x hx2 y hy2 hxy).elim



/- ### Elementary 8-vertex `del1_bip` theorems (zero `decide`) -/

private lemma tf_card_eight_max_deg_four {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3) (hcard : Fintype.card V = 8)
    (v : V) (hv : 5 ≤ L.degree v) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  classical
  let A := L.neighborFinset v
  have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y := by
    intro x hx y hy hxy
    exact no_triangle_adj htf ((L.mem_neighborFinset v x).mp hx)
      ((L.mem_neighborFinset v y).mp hy) hxy
  have hAcard : 5 ≤ A.card := by simpa [A, L.card_neighborFinset_eq_degree] using hv
  have hvA : v ∉ A := L.notMem_neighborFinset_self v
  let R := (univ \ A).erase v
  have hRcard : R.card ≤ 2 := by
    have h1 : (univ \ A).card = Fintype.card V - A.card := by
      rw [card_sdiff_of_subset (subset_univ A), card_univ]
    have hvU : v ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ _, hvA⟩
    rw [card_erase_of_mem hvU, h1]
    omega
  -- On R (card ≤ 2), there is at most one edge; and v has NO edges into R!
  by_cases hR2 : R.card = 2
  · obtain ⟨a, b, hab, hReq⟩ := card_eq_two.mp hR2
    refine del1_of_subset_zero_one L A hAind ⟨a, b, ?_⟩
    intro x hx y hy hxy
    have hxv : x ≠ v := by
      rintro rfl
      exact hy ((L.mem_neighborFinset x y).mpr hxy)
    have hyv : y ≠ v := by
      rintro rfl
      exact hx ((L.mem_neighborFinset y x).mpr hxy.symm)
    have hxR : x ∈ R := mem_erase.mpr ⟨hxv, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩
    have hyR : y ∈ R := mem_erase.mpr ⟨hyv, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩
    rw [hReq] at hxR hyR
    simp only [mem_insert, mem_singleton] at hxR hyR
    rcases hxR with rfl | rfl <;> rcases hyR with rfl | rfl
    · exact (L.irrefl hxy).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (L.irrefl hxy).elim
  · refine del1_of_subset_zero_one L A hAind ⟨v, v, ?_⟩
    intro x hx y hy hxy
    have hxv : x ≠ v := by
      rintro rfl
      exact hy ((L.mem_neighborFinset x y).mpr hxy)
    have hyv : y ≠ v := by
      rintro rfl
      exact hx ((L.mem_neighborFinset y x).mpr hxy.symm)
    have hxR : x ∈ R := mem_erase.mpr ⟨hxv, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩
    have hyR : y ∈ R := mem_erase.mpr ⟨hyv, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩
    have hle1 : R.card ≤ 1 := by omega
    exact (hxy.ne (card_le_one_iff.mp hle1 hxR hyR)).elim

private lemma tf_card_eight_not_adj_deg_four {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3) (hcard : Fintype.card V = 8)
    (x y : V) (hxy : L.Adj x y) (hx : 4 ≤ L.degree x) (hy : 4 ≤ L.degree y) :
    ∃ (side : V → Bool) (a b : V), ∀ u v, L.Adj u v → side u = side v →
      (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  classical
  let A := L.neighborFinset x
  let B := L.neighborFinset y
  have hdis : Disjoint A B := by
    refine disjoint_left.mpr fun z hzA hzB => ?_
    exact no_triangle_adj htf hxy ((L.mem_neighborFinset x z).mp hzA)
      ((L.mem_neighborFinset y z).mp hzB)
  have hAcard : 4 ≤ A.card := by simpa [A, L.card_neighborFinset_eq_degree] using hx
  have hBcard : 4 ≤ B.card := by simpa [B, L.card_neighborFinset_eq_degree] using hy
  have hunion : A ∪ B = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint hdis, card_univ, hcard]
    omega
  refine del1_of_subset_zero_one L A ?_ ⟨x, x, ?_⟩
  · intro u hu v hv huv
    exact no_triangle_adj htf ((L.mem_neighborFinset x u).mp hu)
      ((L.mem_neighborFinset x v).mp hv) huv
  · intro u hu v hv huv
    have huB : u ∈ B := by
      have hm : u ∈ A ∪ B := by rw [hunion]; exact mem_univ u
      exact (mem_union.mp hm).resolve_left hu
    have hvB : v ∈ B := by
      have hm : v ∈ A ∪ B := by rw [hunion]; exact mem_univ v
      exact (mem_union.mp hm).resolve_left hv
    exact (no_triangle_adj htf ((L.mem_neighborFinset y u).mp huB)
      ((L.mem_neighborFinset y v).mp hvB) huv).elim

private theorem tf_card_eight_ge13_del1_bip {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3) (hcard : Fintype.card V = 8)
    (hsum : 26 ≤ ∑ v : V, L.degree v) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  classical
  by_cases h5 : ∃ v : V, 5 ≤ L.degree v
  · obtain ⟨v, hv⟩ := h5
    exact tf_card_eight_max_deg_four L htf hcard v hv
  push Not at h5
  have hmax4 : ∀ v : V, L.degree v ≤ 4 := fun v => by have := h5 v; omega
  have hex4 : ∃ x : V, L.degree x = 4 := by
    by_contra! hne
    have hle3 : ∀ v : V, L.degree v ≤ 3 := fun v => by
      have := hmax4 v; have := hne v; omega
    have hs : (∑ v : V, L.degree v) ≤ ∑ _v : V, 3 :=
      sum_le_sum (fun v _ => hle3 v)
    simp [hcard] at hs
    omega
  obtain ⟨x, hx4⟩ := hex4
  have hex_y : ∃ y ∈ L.neighborFinset x, 3 ≤ L.degree y := by
    by_contra! hlow
    have hle2 : ∀ y ∈ L.neighborFinset x, L.degree y ≤ 2 := fun y hy => by
      have := hlow y hy; omega
    have hsplit : (∑ v : V, L.degree v) =
        (∑ v ∈ L.neighborFinset x, L.degree v) + (∑ v ∈ univ \ L.neighborFinset x, L.degree v) := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ _)]
    have hs1 : (∑ v ∈ L.neighborFinset x, L.degree v) ≤ 2 * (L.neighborFinset x).card := by
      calc _ ≤ ∑ _v ∈ L.neighborFinset x, 2 := sum_le_sum hle2
        _ = 2 * (L.neighborFinset x).card := by simp [mul_comm]
    have hs2 : (∑ v ∈ univ \ L.neighborFinset x, L.degree v) ≤ 4 * (univ \ L.neighborFinset x).card := by
      calc _ ≤ ∑ _v ∈ univ \ L.neighborFinset x, 4 := sum_le_sum (fun v _ => hmax4 v)
        _ = 4 * (univ \ L.neighborFinset x).card := by simp [mul_comm]
    have hcx : (L.neighborFinset x).card = 4 := by rwa [L.card_neighborFinset_eq_degree]
    have hcr : (univ \ L.neighborFinset x).card = 4 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard, hcx]
    omega
  obtain ⟨y, hyN, hy3⟩ := hex_y
  have hxy : L.Adj x y := (L.mem_neighborFinset x y).mp hyN
  by_cases hy4 : 4 ≤ L.degree y
  · exact tf_card_eight_not_adj_deg_four L htf hcard x y hxy (by omega) hy4
  have hy3eq : L.degree y = 3 := by omega
  let Nx := L.neighborFinset x
  let Ny := L.neighborFinset y
  have hdis : Disjoint Nx Ny := disjoint_left.mpr fun z hz1 hz2 =>
    no_triangle_adj htf hxy ((L.mem_neighborFinset x z).mp hz1) ((L.mem_neighborFinset y z).mp hz2)
  have hNxCard : Nx.card = 4 := by rwa [L.card_neighborFinset_eq_degree]
  have hNyCard : Ny.card = 3 := by rwa [L.card_neighborFinset_eq_degree]
  have hUcard : (Nx ∪ Ny).card = 7 := by rw [card_union_of_disjoint hdis, hNxCard, hNyCard]
  have hZcard : (univ \ (Nx ∪ Ny)).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard, hUcard]
  obtain ⟨z, hzEq⟩ := card_eq_one.mp hZcard
  have hzMem : z ∈ univ \ (Nx ∪ Ny) := by rw [hzEq]; exact mem_singleton_self z
  have hzNotU : z ∉ Nx ∪ Ny := (mem_sdiff.mp hzMem).2
  have hpart : ∀ v : V, v ∈ Nx ∨ v ∈ Ny ∨ v = z := by
    intro v
    by_cases hv : v ∈ Nx ∪ Ny
    · rcases mem_union.mp hv with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · have hvZ : v ∈ univ \ (Nx ∪ Ny) := mem_sdiff.mpr ⟨mem_univ v, hv⟩
      rw [hzEq, mem_singleton] at hvZ
      exact Or.inr (Or.inr hvZ)
  have hNxInd : ∀ u ∈ Nx, ∀ v ∈ Nx, ¬ L.Adj u v := fun u hu v hv huv =>
    no_triangle_adj htf ((L.mem_neighborFinset x u).mp hu) ((L.mem_neighborFinset x v).mp hv) huv
  have hNyInd : ∀ u ∈ Ny, ∀ v ∈ Ny, ¬ L.Adj u v := fun u hu v hv huv =>
    no_triangle_adj htf ((L.mem_neighborFinset y u).mp hu) ((L.mem_neighborFinset y v).mp hv) huv
  let A := Nx.filter (L.Adj z)
  let B := Ny.filter (L.Adj z)
  by_cases hA1 : A.card ≤ 1
  · -- Put insert z Nx on one side, Ny on the other
    have hzNx : z ∉ Nx := fun h => hzNotU (mem_union.mpr (Or.inl h))
    have hside_a : ∃ a b : V, ∀ u ∈ insert z Nx, ∀ v ∈ insert z Nx, L.Adj u v →
        (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
      by_cases hA0 : A.card = 0
      · refine ⟨z, z, fun u hu v hv huv => ?_⟩
        rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
        · exact (L.irrefl huv).elim
        · have : v ∈ A := mem_filter.mpr ⟨hv', huv⟩
          rw [card_eq_zero.mp hA0] at this; exact (notMem_empty _ this).elim
        · have : u ∈ A := mem_filter.mpr ⟨hu', huv.symm⟩
          rw [card_eq_zero.mp hA0] at this; exact (notMem_empty _ this).elim
        · exact (hNxInd u hu' v hv' huv).elim
      · obtain ⟨w, hwEq⟩ := card_eq_one.mp (by omega : A.card = 1)
        refine ⟨z, w, fun u hu v hv huv => ?_⟩
        rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
        · exact (L.irrefl huv).elim
        · have hvA : v ∈ A := mem_filter.mpr ⟨hv', huv⟩
          rw [hwEq, mem_singleton] at hvA
          exact Or.inl ⟨rfl, hvA⟩
        · have huA : u ∈ A := mem_filter.mpr ⟨hu', huv.symm⟩
          rw [hwEq, mem_singleton] at huA
          exact Or.inr ⟨huA, rfl⟩
        · exact (hNxInd u hu' v hv' huv).elim
    refine del1_of_subset_one_zero L (insert z Nx) hside_a ?_
    intro u hu v hv huv
    have huNy : u ∈ Ny := by
      rcases hpart u with h1 | h2 | rfl
      · exact (hu (mem_insert_of_mem h1)).elim
      · exact h2
      · exact (hu (mem_insert_self _ _)).elim
    have hvNy : v ∈ Ny := by
      rcases hpart v with h1 | h2 | rfl
      · exact (hv (mem_insert_of_mem h1)).elim
      · exact h2
      · exact (hv (mem_insert_self _ _)).elim
    exact hNyInd u huNy v hvNy huv
  · by_cases hB1 : B.card ≤ 1
    · have hside_b : ∃ a b : V, ∀ u ∉ Nx, ∀ v ∉ Nx, L.Adj u v →
          (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
        have hnotNx : ∀ u, u ∉ Nx → u ∈ Ny ∨ u = z := fun u hu => by
          rcases hpart u with h1 | h2 | h3
          · exact (hu h1).elim
          · exact Or.inl h2
          · exact Or.inr h3
        by_cases hB0 : B.card = 0
        · refine ⟨z, z, fun u hu v hv huv => ?_⟩
          rcases hnotNx u hu with hu' | rfl <;> rcases hnotNx v hv with hv' | rfl
          · exact (hNyInd u hu' v hv' huv).elim
          · have : u ∈ B := mem_filter.mpr ⟨hu', huv.symm⟩
            rw [card_eq_zero.mp hB0] at this; exact (notMem_empty _ this).elim
          · have : v ∈ B := mem_filter.mpr ⟨hv', huv⟩
            rw [card_eq_zero.mp hB0] at this; exact (notMem_empty _ this).elim
          · exact (L.irrefl huv).elim
        · obtain ⟨w, hwEq⟩ := card_eq_one.mp (by omega : B.card = 1)
          refine ⟨z, w, fun u hu v hv huv => ?_⟩
          rcases hnotNx u hu with hu' | rfl <;> rcases hnotNx v hv with hv' | rfl
          · exact (hNyInd u hu' v hv' huv).elim
          · have huB : u ∈ B := mem_filter.mpr ⟨hu', huv.symm⟩
            rw [hwEq, mem_singleton] at huB
            exact Or.inr ⟨huB, rfl⟩
          · have hvB : v ∈ B := mem_filter.mpr ⟨hv', huv⟩
            rw [hwEq, mem_singleton] at hvB
            exact Or.inl ⟨rfl, hvB⟩
          · exact (L.irrefl huv).elim
      exact del1_of_subset_zero_one L Nx hNxInd hside_b
    · -- Both A.card ≥ 2 and B.card ≥ 2; since deg(z) ≤ 4, A.card = 2 and B.card = 2!
      exfalso
      have hABdis : Disjoint A B := hdis.mono (filter_subset _ _) (filter_subset _ _)
      have hABsub : A ∪ B ⊆ L.neighborFinset z := by
        intro u hu
        rcases mem_union.mp hu with h1 | h2
        · exact (L.mem_neighborFinset z u).mpr (mem_filter.mp h1).2
        · exact (L.mem_neighborFinset z u).mpr (mem_filter.mp h2).2
      have hzdeg : A.card + B.card ≤ 4 := by
        have hc := card_le_card hABsub
        rw [card_union_of_disjoint hABdis, L.card_neighborFinset_eq_degree] at hc
        exact hc.trans (hmax4 z)
      have hA2 : A.card = 2 := by omega
      have hB2 : B.card = 2 := by omega
      -- Every u ∈ A has N(u) ⊆ insert z (Ny \ B), so deg(u) ≤ 2!
      have hdegA : ∀ u ∈ A, L.degree u ≤ 2 := by
        intro u hu
        have huNx : u ∈ Nx := (mem_filter.mp hu).1
        have hzu : L.Adj z u := (mem_filter.mp hu).2
        have hsub : L.neighborFinset u ⊆ insert z (Ny \ B) := by
          intro w hw
          have huw : L.Adj u w := (L.mem_neighborFinset u w).mp hw
          rcases hpart w with hwNx | hwNy | rfl
          · exact (hNxInd u huNx w hwNx huw).elim
          · refine mem_insert_of_mem (mem_sdiff.mpr ⟨hwNy, fun hwB => ?_⟩)
            exact no_triangle_adj htf hzu (mem_filter.mp hwB).2 huw
          · exact mem_insert_self _ _
        have hc := card_le_card hsub
        rw [L.card_neighborFinset_eq_degree] at hc
        have hc2 : (insert z (Ny \ B)).card ≤ (Ny \ B).card + 1 := card_insert_le _ _
        have hc3 : (Ny \ B).card = 1 := by
          rw [card_sdiff_of_subset (filter_subset _ _), hNyCard, hB2]
        omega
      -- Every u ∈ Nx \ A has N(u) ⊆ Ny, so deg(u) ≤ 3!
      have hdegNxA : ∀ u ∈ Nx \ A, L.degree u ≤ 3 := by
        intro u hu
        have huNx : u ∈ Nx := (mem_sdiff.mp hu).1
        have huNotA : u ∉ A := (mem_sdiff.mp hu).2
        have hsub : L.neighborFinset u ⊆ Ny := by
          intro w hw
          have huw : L.Adj u w := (L.mem_neighborFinset u w).mp hw
          rcases hpart w with hwNx | hwNy | rfl
          · exact (hNxInd u huNx w hwNx huw).elim
          · exact hwNy
          · exact (huNotA (mem_filter.mpr ⟨huNx, huw.symm⟩)).elim
        have hc := card_le_card hsub
        rw [L.card_neighborFinset_eq_degree, hNyCard] at hc
        exact hc
      -- Every u ∈ B has N(u) ⊆ insert z (Nx \ A), so deg(u) ≤ 3!
      have hdegB : ∀ u ∈ B, L.degree u ≤ 3 := by
        intro u hu
        have huNy : u ∈ Ny := (mem_filter.mp hu).1
        have hzu : L.Adj z u := (mem_filter.mp hu).2
        have hsub : L.neighborFinset u ⊆ insert z (Nx \ A) := by
          intro w hw
          have huw : L.Adj u w := (L.mem_neighborFinset u w).mp hw
          rcases hpart w with hwNx | hwNy | rfl
          · refine mem_insert_of_mem (mem_sdiff.mpr ⟨hwNx, fun hwA => ?_⟩)
            exact no_triangle_adj htf hzu (mem_filter.mp hwA).2 huw
          · exact (hNyInd u huNy w hwNy huw).elim
          · exact mem_insert_self _ _
        have hc := card_le_card hsub
        rw [L.card_neighborFinset_eq_degree] at hc
        have hc2 : (insert z (Nx \ A)).card ≤ (Nx \ A).card + 1 := card_insert_le _ _
        have hc3 : (Nx \ A).card = 2 := by
          rw [card_sdiff_of_subset (filter_subset _ _), hNxCard, hA2]
        omega
      -- Sum degrees over all 8 vertices: A (2*2=4) + (Nx\A) (2*3=6) + B (2*3=6) + (Ny\B) (1*4=4) + {z} (1*4=4) = 24 < 26!
      have hsumNx : (∑ u ∈ Nx, L.degree u) ≤ 10 := by
        have hpartNx : (∑ u ∈ Nx, L.degree u) = (∑ u ∈ A, L.degree u) + (∑ u ∈ Nx \ A, L.degree u) := by
          rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (filter_subset (L.Adj z) Nx)]
        have hs1 : (∑ u ∈ A, L.degree u) ≤ 2 * A.card := by
          calc _ ≤ ∑ _u ∈ A, 2 := sum_le_sum hdegA
            _ = 2 * A.card := by simp [mul_comm]
        have hs2 : (∑ u ∈ Nx \ A, L.degree u) ≤ 3 * (Nx \ A).card := by
          calc _ ≤ ∑ _u ∈ Nx \ A, 3 := sum_le_sum hdegNxA
            _ = 3 * (Nx \ A).card := by simp [mul_comm]
        have hc3 : (Nx \ A).card = 2 := by
          rw [card_sdiff_of_subset (filter_subset _ _), hNxCard, hA2]
        omega
      have hsumNy : (∑ u ∈ Ny, L.degree u) ≤ 10 := by
        have hpartNy : (∑ u ∈ Ny, L.degree u) = (∑ u ∈ B, L.degree u) + (∑ u ∈ Ny \ B, L.degree u) := by
          rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (filter_subset (L.Adj z) Ny)]
        have hs1 : (∑ u ∈ B, L.degree u) ≤ 3 * B.card := by
          calc _ ≤ ∑ _u ∈ B, 3 := sum_le_sum hdegB
            _ = 3 * B.card := by simp [mul_comm]
        have hs2 : (∑ u ∈ Ny \ B, L.degree u) ≤ 4 * (Ny \ B).card := by
          calc _ ≤ ∑ _u ∈ Ny \ B, 4 := sum_le_sum (fun u _ => hmax4 u)
            _ = 4 * (Ny \ B).card := by simp [mul_comm]
        have hc3 : (Ny \ B).card = 1 := by
          rw [card_sdiff_of_subset (filter_subset _ _), hNyCard, hB2]
        omega
      have hsumAll : (∑ v : V, L.degree v) =
          (∑ u ∈ Nx, L.degree u) + (∑ u ∈ Ny, L.degree u) + L.degree z := by
        have huEq : univ = (Nx ∪ Ny) ∪ {z} := by
          rw [← hzEq, union_sdiff_of_subset (subset_univ _)]
        have hdz : Disjoint (Nx ∪ Ny) {z} := disjoint_singleton_right.mpr hzNotU
        calc (∑ v : V, L.degree v)
            = ∑ v ∈ (Nx ∪ Ny) ∪ {z}, L.degree v := by rw [← huEq]
          _ = (∑ v ∈ Nx ∪ Ny, L.degree v) + L.degree z := by rw [sum_union hdz, sum_singleton]
          _ = (∑ u ∈ Nx, L.degree u) + (∑ u ∈ Ny, L.degree u) + L.degree z := by
                rw [sum_union hdis]
      have hz4 := hmax4 z
      omega


/- ### Triangle edge-coloring, minimal core properties, and Seymour rank -/

private def GoodColor {n : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
  ∀ t : Finset (Fin n), G.IsNClique 3 t →
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)

private def TriCol {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Sym2 (Fin n) → Bool, GoodColor G c

private lemma transversal_le_of_free {n k : ℕ} (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (hB : k ≤ B.card)
    (hfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ B)) :
    G.cliqueTransversalNumber ≤ n - k := by
  classical
  have hT : G.IsCliqueTransversal Bᶜ := by
    intro K hK
    by_contra h
    apply hfree K hK
    intro x hx
    by_contra hxB
    exact h ⟨x, hx, mem_compl.mpr hxB⟩
  have hs : G.cliqueTransversalNumber ≤ Bᶜ.card := csInf_le' ⟨Bᶜ, hT, rfl⟩
  rw [card_compl, Fintype.card_fin] at hs
  omega

private lemma free_of_good_color {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Sym2 (Fin n) → Bool) (hc : GoodColor G c) :
    ∃ B : Finset (Fin n), Erdos151.H n ≤ B.card ∧
      ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ B) := by
  classical
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∧ (c s(x, y) = true ∨ ¬ ∃ w, G.Adj x w ∧ G.Adj y w)
    symm := ⟨fun x y h => ⟨h.1.symm, h.2.elim (fun h1 => Or.inl (by rwa [Sym2.eq_swap]))
      (fun h2 => Or.inr (fun ⟨w, hw1, hw2⟩ => h2 ⟨w, hw2, hw1⟩))⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hF : F.CliqueFree 3 := by
    intro t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp ht
    have hG3 : G.IsNClique 3 ({x, y, z} : Finset (Fin n)) :=
      is3Clique_triple_iff.mpr ⟨hxy.1, hxz.1, hyz.1⟩
    have cxy : c s(x, y) = true := hxy.2.resolve_right (fun h => h ⟨z, hxz.1, hyz.1⟩)
    have cxz : c s(x, z) = true := hxz.2.resolve_right (fun h => h ⟨y, hxy.1, hyz.1.symm⟩)
    have cyz : c s(y, z) = true := hyz.2.resolve_right (fun h => h ⟨x, hxy.1.symm, hxz.1.symm⟩)
    obtain ⟨_, a, ha, b, hb, hab, hcab⟩ := hc {x, y, z} hG3
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact hab rfl
    · simp [cxy] at hcab
    · simp [cxz] at hcab
    · rw [Sym2.eq_swap] at hcab; simp [cxy] at hcab
    · exact hab rfl
    · simp [cyz] at hcab
    · rw [Sym2.eq_swap] at hcab; simp [cxz] at hcab
    · rw [Sym2.eq_swap] at hcab; simp [cyz] at hcab
    · exact hab rfl
  obtain ⟨B, hB⟩ := Erdos151ThresholdTwelve.ThresholdNine.independent_at_threshold n F hF
  refine ⟨B, hB.card_eq.ge, ?_⟩
  intro K hK hKB
  have hK2 : 2 ≤ K.card := hK.2
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < K.card)
  have hGxy : G.Adj x y := hK.1.1 hx hy hxy
  have hnotF : ¬ F.Adj x y := fun h => hB.isIndepSet (hKB hx) (hKB hy) hxy h
  by_cases htri : ∃ w, G.Adj x w ∧ G.Adj y w
  · -- If K has size 2, adding w contradicts maximality; so K has size ≥ 3!
    by_cases hK3 : 3 ≤ K.card
    · obtain ⟨z, hzK, hzx, hzy⟩ : ∃ z ∈ K, z ≠ x ∧ z ≠ y := by
        have hsub : ({x, y} : Finset (Fin n)) ⊆ K := by
          intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
        have hpos : 0 < (K \ {x, y}).card := by
          rw [card_sdiff_of_subset hsub, card_pair hxy]; omega
        obtain ⟨z, hz⟩ := card_pos.mp hpos
        obtain ⟨hzK, hzN⟩ := mem_sdiff.mp hz
        exact ⟨z, hzK, fun h => hzN (by simp [h]), fun h => hzN (by simp [h])⟩
      have hG3 : G.IsNClique 3 ({x, y, z} : Finset (Fin n)) :=
        is3Clique_triple_iff.mpr ⟨hGxy, hK.1.1 hx hzK hzx.symm, hK.1.1 hy hzK hzy.symm⟩
      obtain ⟨⟨a, ha, b, hb, hab, hct⟩, _⟩ := hc {x, y, z} hG3
      have haK : a ∈ K := by
        simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption
      have hbK : b ∈ K := by
        simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl | rfl <;> assumption
      have hFab : F.Adj a b := ⟨hK.1.1 haK hbK hab, Or.inl hct⟩
      exact hB.isIndepSet (hKB haK) (hKB hbK) hab hFab
    · obtain ⟨w, hwx, hwy⟩ := htri
      have hKeq : K = {x, y} := by
        apply (eq_of_subset_of_card_le _ _).symm
        · intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
        · rw [card_pair hxy]; omega
      have hcl : G.IsClique (↑(insert w K) : Set (Fin n)) := by
        rw [coe_insert]
        apply hK.1.1.insert
        intro u hu _
        have : u = x ∨ u = y := by simpa [hKeq] using hu
        exact this.elim (fun h => h ▸ hwx.symm) (fun h => h ▸ hwy.symm)
      have hwK : w ∈ K := hK.1.2 hcl (subset_insert _ _) (mem_insert_self _ _)
      have : w = x ∨ w = y := by simpa [hKeq] using hwK
      exact this.elim hwx.ne.symm hwy.ne.symm
  · exact hnotF ⟨hGxy, Or.inr htri⟩

private lemma bound_of_triCol {n : ℕ} (G : SimpleGraph (Fin n)) (h : TriCol G) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨B, hBcard, hBfree⟩ := free_of_good_color G c hc
  exact transversal_le_of_free G B hBcard hBfree

private lemma exists_minimal_uncol {n : ℕ} (G : SimpleGraph (Fin n)) (hbad : ¬ TriCol G) :
    ∃ C ≤ G, ¬ TriCol C ∧ ∀ D : SimpleGraph (Fin n), D < C → TriCol D := by
  classical
  obtain ⟨C, hCG, hmin⟩ := exists_minimal_le_of_wellFoundedLT (fun Q : SimpleGraph (Fin n) => ¬ TriCol Q) G hbad
  refine ⟨C, hCG, hmin.1, fun D hD => ?_⟩
  by_contra hDb
  exact hD.not_ge (hmin.2 hDb hD.le)

private lemma core_delete_edge_col {n : ℕ} {C : SimpleGraph (Fin n)}
    (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    {e : Sym2 (Fin n)} (he : e ∈ C.edgeSet) : TriCol (C.deleteEdges {e}) := by
  apply hmin
  refine lt_of_le_of_ne (C.deleteEdges_le _) ?_
  intro hEq
  have hab : e ∉ (C.deleteEdges {e}).edgeSet := by simp [SimpleGraph.edgeSet_deleteEdges]
  rw [hEq] at hab
  exact hab he

private lemma core_nonempty {n : ℕ} {C : SimpleGraph (Fin n)} (hbad : ¬ TriCol C) :
    ∃ u v, C.Adj u v := by
  by_contra! hno
  apply hbad
  refine ⟨fun _ => false, fun t ht => ?_⟩
  obtain ⟨a, b, _, hab, _, _, _⟩ := is3Clique_iff.mp ht
  exact (hno a b hab).elim

private lemma core_two_common {n : ℕ} {C : SimpleGraph (Fin n)}
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    (a b : Fin n) (hab : C.Adj a b) :
    ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b := by
  classical
  by_contra! hle1
  have he : s(a, b) ∈ C.edgeSet := hab
  obtain ⟨c, hc⟩ := core_delete_edge_col hmin he
  let S := univ.filter fun w => C.Adj w a ∧ C.Adj w b
  have hS1 : S.card ≤ 1 := by
    rw [card_le_one_iff]
    intro w z hw hz
    by_contra hne
    have hw' := (mem_filter.mp hw).2
    have hz' := (mem_filter.mp hz).2
    exact hle1 w z hne hw'.1 hw'.2 hz'.1 hz'.2
  let col : Bool :=
    if h : S.Nonempty then !c s(h.choose, a) else false
  let c' : Sym2 (Fin n) → Bool := fun e => if e = s(a, b) then col else c e
  apply hbad
  refine ⟨c', fun t ht => ?_⟩
  by_cases hab_in : a ∈ t ∧ b ∈ t
  · obtain ⟨ha, hb⟩ := hab_in
    obtain ⟨w, hw, hwa, hwb⟩ : ∃ w ∈ t, w ≠ a ∧ w ≠ b := by
      have hsub : ({a, b} : Finset (Fin n)) ⊆ t := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
      have hpos : 0 < (t \ {a, b}).card := by
        rw [card_sdiff_of_subset hsub, card_pair hab.ne, ht.card_eq]; omega
      obtain ⟨w, hw⟩ := card_pos.mp hpos
      obtain ⟨hwt, hwN⟩ := mem_sdiff.mp hw
      exact ⟨w, hwt, fun h => hwN (by simp [h]), fun h => hwN (by simp [h])⟩
    have hwaC : C.Adj w a := ht.1 hw ha hwa
    have hwbC : C.Adj w b := ht.1 hw hb hwb
    have hwS : w ∈ S := mem_filter.mpr ⟨mem_univ _, hwaC, hwbC⟩
    have hSne : S.Nonempty := ⟨w, hwS⟩
    have hwEq : hSne.choose = w := card_le_one_iff.mp hS1 hSne.choose_spec hwS
    have hne_wa : s(w, a) ≠ s(a, b) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hwa h1
      · exact hwb h1
    have hcab : c' s(a, b) = !c s(w, a) := by simp [c', col, hSne, hwEq]
    have hcwa : c' s(w, a) = c s(w, a) := by simp [c', hne_wa]
    cases hcw : c s(w, a)
    · exact ⟨⟨a, ha, b, hb, hab.ne, by simp [hcab, hcw]⟩,
             ⟨w, hw, a, ha, hwa, by simp [hcwa, hcw]⟩⟩
    · exact ⟨⟨w, hw, a, ha, hwa, by simp [hcwa, hcw]⟩,
             ⟨a, ha, b, hb, hab.ne, by simp [hcab, hcw]⟩⟩
  · have ht' : (C.deleteEdges {s(a, b)}).IsNClique 3 t := by
      refine ⟨?_, ht.card_eq⟩
      intro x hx y hy hxy
      refine SimpleGraph.deleteEdges_adj.mpr ⟨ht.1 hx hy hxy, ?_⟩
      intro hEq
      change s(x, y) = s(a, b) at hEq
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab_in ⟨hx, hy⟩
      · exact hab_in ⟨hy, hx⟩
    obtain ⟨⟨x, hx, y, hy, hxy, hct⟩, ⟨u, hu, v, hv, huv, hcf⟩⟩ := hc t ht'
    have hne1 : s(x, y) ≠ s(a, b) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab_in ⟨hx, hy⟩
      · exact hab_in ⟨hy, hx⟩
    have hne2 : s(u, v) ≠ s(a, b) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab_in ⟨hu, hv⟩
      · exact hab_in ⟨hv, hu⟩
    exact ⟨⟨x, hx, y, hy, hxy, by simp [c', hne1, hct]⟩,
           ⟨u, hu, v, hv, huv, by simp [c', hne2, hcf]⟩⟩

private lemma del1_to_vertex_coloring {V : Type*} (L : SimpleGraph V)
    (side : V → Bool) (a b : V)
    (hdel : ∀ x y, L.Adj x y → side x = side y → (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (c : V → V → Bool) (hcs : ∀ x y, c x y = c y x) :
    ∃ d : V → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y) := by
  by_cases hbad : side a = side b
  · refine ⟨fun x => if side x = side a then !c a b else c a b, ?_⟩
    intro x y hxy ⟨hdx, hdy⟩
    by_cases hs : side x = side y
    · rcases hdel x y hxy hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; simp at hdx
      · subst h1; subst h2; rw [hcs y x] at hdx; simp [hbad] at hdx
    · by_cases hxa : side x = side a
      · have hya : side y ≠ side a := by rwa [← hxa, ne_comm]
        simp only [hxa, ↓reduceIte, hya] at hdx hdy
        rw [← hdy] at hdx
        cases c a b <;> simp at hdx
      · have hya : side y = side a := by
          cases hx' : side x <;> cases hy' : side y <;> cases ha' : side a <;> simp_all
        simp only [hxa, ↓reduceIte, hya] at hdx hdy
        rw [← hdx] at hdy
        cases c a b <;> simp at hdy
  · refine ⟨side, ?_⟩
    intro x y hxy ⟨hdx, hdy⟩
    have hs : side x = side y := hdx.trans hdy.symm
    rcases hdel x y hxy hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hbad hs
    · exact hbad hs.symm

private lemma core_link_not_del1 {n : ℕ} {C : SimpleGraph (Fin n)}
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    (v : Fin n) (hv : 0 < C.degree v) :
    ¬ ∃ (side : C.neighborSet v → Bool) (a b : C.neighborSet v),
        ∀ x y, (C.induce (C.neighborSet v)).Adj x y → side x = side y →
          (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  classical
  rintro ⟨side, a, b, hdel⟩
  obtain ⟨u, hvu⟩ := (C.degree_pos_iff_exists_adj v).mp hv
  have hlt : C.deleteIncidenceSet v < C := by
    refine lt_of_le_of_ne (C.deleteIncidenceSet_le _) ?_
    intro hEq
    have himp : (C.deleteIncidenceSet v).Adj v u := by rwa [hEq]
    exact (SimpleGraph.deleteIncidenceSet_adj.mp himp).2.1 rfl
  obtain ⟨c, hc⟩ := hmin _ hlt
  obtain ⟨d, hd⟩ := del1_to_vertex_coloring (C.induce (C.neighborSet v)) side a b hdel
    (fun x y => c s(x.val, y.val)) (fun x y => by rw [Sym2.eq_swap])
  let c' : Sym2 (Fin n) → Bool := fun e =>
    if h : v ∈ e then
      if hu' : ∃ w : C.neighborSet v, e = s(v, w.val) then d hu'.choose else false
    else c e
  have hc'_star (w : C.neighborSet v) : c' s(v, w.val) = d w := by
    have hvmem : v ∈ s(v, w.val) := by simp
    have hex : ∃ z : C.neighborSet v, s(v, w.val) = s(v, z.val) := ⟨w, rfl⟩
    have huniq : hex.choose = w := by
      have heq := hex.choose_spec
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Subtype.ext h2.symm
      · have hw := w.property; rw [h2] at hw; exact (C.irrefl hw).elim
    simp only [c', hvmem, ↓reduceDIte, hex, huniq]
  have hc'_non (x y : Fin n) (hx : x ≠ v) (hy : y ≠ v) : c' s(x, y) = c s(x, y) := by
    have hnv : v ∉ s(x, y) := by simp [hx.symm, hy.symm]
    simp [c', hnv]
  apply hbad
  refine ⟨c', fun t ht => ?_⟩
  by_cases hvt : v ∈ t
  · obtain ⟨x, hx, y, hy, hxy, hxv, hyv⟩ : ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ x ≠ v ∧ y ≠ v := by
      have h2 : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, ht.card_eq]
      obtain ⟨x, y, hxy, hEq⟩ := card_eq_two.mp h2
      have hx' : x ∈ t.erase v := by rw [hEq]; simp
      have hy' : y ∈ t.erase v := by rw [hEq]; simp
      exact ⟨x, mem_of_mem_erase hx', y, mem_of_mem_erase hy', hxy, ne_of_mem_erase hx', ne_of_mem_erase hy'⟩
    have hvx : C.Adj v x := ht.1 hvt hx hxv.symm
    have hvy : C.Adj v y := ht.1 hvt hy hyv.symm
    have hxyC : C.Adj x y := ht.1 hx hy hxy
    let x' : C.neighborSet v := ⟨x, hvx⟩
    let y' : C.neighborSet v := ⟨y, hvy⟩
    have hnd : ¬ (d x' = c s(x, y) ∧ d y' = c s(x, y)) := hd x' y' hxyC
    have hcx : c' s(v, x) = d x' := hc'_star x'
    have hcy : c' s(v, y) = d y' := hc'_star y'
    have hcxy : c' s(x, y) = c s(x, y) := hc'_non x y hxv hyv
    cases h0 : c s(x, y)
    · have hor : d x' = true ∨ d y' = true := by
        cases hx0 : d x' <;> cases hy0 : d y' <;> simp_all
      refine ⟨?_, ⟨x, hx, y, hy, hxy, by simp [hcxy, h0]⟩⟩
      rcases hor with hdx | hdy
      · exact ⟨v, hvt, x, hx, hxv.symm, by simp [hcx, hdx]⟩
      · exact ⟨v, hvt, y, hy, hyv.symm, by simp [hcy, hdy]⟩
    · have hor : d x' = false ∨ d y' = false := by
        cases hx0 : d x' <;> cases hy0 : d y' <;> simp_all
      refine ⟨⟨x, hx, y, hy, hxy, by simp [hcxy, h0]⟩, ?_⟩
      rcases hor with hdx | hdy
      · exact ⟨v, hvt, x, hx, hxv.symm, by simp [hcx, hdx]⟩
      · exact ⟨v, hvt, y, hy, hyv.symm, by simp [hcy, hdy]⟩
  · have ht' : (C.deleteIncidenceSet v).IsNClique 3 t := by
      refine ⟨?_, ht.card_eq⟩
      intro x hx y hy hxy
      refine SimpleGraph.deleteIncidenceSet_adj.mpr ⟨ht.1 hx hy hxy, ?_, ?_⟩
      · intro h; exact hvt (h ▸ hx)
      · intro h; exact hvt (h ▸ hy)
    obtain ⟨⟨x, hx, y, hy, hxy, hct⟩, ⟨u, hu, w, hw, huw, hcf⟩⟩ := hc t ht'
    have hxv : x ≠ v := fun h => hvt (h ▸ hx)
    have hyv : y ≠ v := fun h => hvt (h ▸ hy)
    have huv : u ≠ v := fun h => hvt (h ▸ hu)
    have hwv : w ≠ v := fun h => hvt (h ▸ hw)
    exact ⟨⟨x, hx, y, hy, hxy, by rw [hc'_non x y hxv hyv]; exact hct⟩,
           ⟨u, hu, w, hw, huw, by rw [hc'_non u w huv hwv]; exact hcf⟩⟩

private lemma link_tf {n : ℕ} {C : SimpleGraph (Fin n)} (hC4 : C.CliqueFree 4) (v : Fin n) :
    (C.induce (C.neighborSet v)).CliqueFree 3 := by
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.mp ht
  have h4 : C.IsNClique 4 ({v, x.val, y.val, z.val} : Finset (Fin n)) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [mem_coe, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      all_goals first | exact (hab rfl).elim | exact x.property | exact x.property.symm | exact y.property | exact y.property.symm | exact z.property | exact z.property.symm | exact hxy | exact hxy.symm | exact hxz | exact hxz.symm | exact hyz | exact hyz.symm
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [Subtype.val_injective.ne hyz.ne]
      · simp [Subtype.val_injective.ne hxy.ne, Subtype.val_injective.ne hxz.ne]
      · simp [x.property.ne, y.property.ne, z.property.ne]
  exact hC4 _ h4

private lemma link_degree_eq {n : ℕ} (C : SimpleGraph (Fin n)) (v : Fin n) (u : C.neighborSet v) :
    (C.induce (C.neighborSet v)).degree u = ((C.neighborFinset v).filter (C.Adj u.val)).card := by
  classical
  let L := C.induce (C.neighborSet v)
  rw [← L.card_neighborFinset_eq_degree u]
  symm
  apply Finset.card_bij (fun x hx => (⟨x, (C.mem_neighborFinset v x).mp (mem_filter.mp hx).1⟩ : C.neighborSet v))
  · intro x hx
    exact (L.mem_neighborFinset u _).mpr (mem_filter.mp hx).2
  · intro _ _ _ _ h
    exact congrArg Subtype.val h
  · intro w hw
    exact ⟨w.val, mem_filter.mpr ⟨(C.mem_neighborFinset v w.val).mpr w.property,
      (L.mem_neighborFinset u w).mp hw⟩, Subtype.ext rfl⟩

private lemma link_degree_sum_eq {n : ℕ} (C : SimpleGraph (Fin n)) (v : Fin n) :
    (∑ u : C.neighborSet v, (C.induce (C.neighborSet v)).degree u) =
      ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
  classical
  calc (∑ u : C.neighborSet v, (C.induce (C.neighborSet v)).degree u)
      = ∑ u : C.neighborSet v, ((C.neighborFinset v).filter (C.Adj u.val)).card :=
          sum_congr rfl (fun u _ => link_degree_eq C v u)
    _ = ∑ u ∈ (C.neighborFinset v).attach, ((C.neighborFinset v).filter (C.Adj u.val)).card := by
          refine Finset.sum_equiv (Equiv.subtypeEquivRight (fun x => (C.mem_neighborFinset v x).symm)) ?_ ?_
          · intro _; simp
          · intro _ _; rfl
    _ = _ := sum_attach (C.neighborFinset v) (fun u => ((C.neighborFinset v).filter (C.Adj u)).card)

private lemma core_deg_ge_eight {n : ℕ} {C : SimpleGraph (Fin n)} (hC4 : C.CliqueFree 4)
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    (v : Fin n) (hv : 0 < C.degree v) : 8 ≤ C.degree v := by
  by_contra! hlt
  obtain ⟨u, hvu⟩ := (C.degree_pos_iff_exists_adj v).mp hv
  have hcard : Fintype.card (C.neighborSet v) ≤ 7 := by
    rw [C.card_neighborSet_eq_degree]; omega
  exact core_link_not_del1 hbad hmin v hv
    (tf_card_le_seven_del1_bip (C.induce (C.neighborSet v)) (link_tf hC4 v) hcard ⟨⟨u, hvu⟩⟩)

private lemma core_tri_ge_ten {n : ℕ} {C : SimpleGraph (Fin n)} (hC4 : C.CliqueFree 4)
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    (v : Fin n) (hv : 0 < C.degree v) :
    20 ≤ ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
  by_contra! hlt
  obtain ⟨u, hvu⟩ := (C.degree_pos_iff_exists_adj v).mp hv
  have heven : Even (∑ u : C.neighborSet v, (C.induce (C.neighborSet v)).degree u) := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  rw [link_degree_sum_eq C v] at heven
  obtain ⟨k, hk⟩ := heven
  have hle18 : ∑ u : C.neighborSet v, (C.induce (C.neighborSet v)).degree u ≤ 18 := by
    rw [link_degree_sum_eq C v]; omega
  exact core_link_not_del1 hbad hmin v hv
    (tf_le_nine_edges_del1_bip (C.induce (C.neighborSet v)) (link_tf hC4 v) hle18 ⟨⟨u, hvu⟩⟩)

private lemma core_deg8_le_twelve_tri {n : ℕ} {C : SimpleGraph (Fin n)} (hC4 : C.CliqueFree 4)
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    (v : Fin n) (hv : C.degree v = 8) :
    (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) ≤ 24 := by
  by_contra! hgt
  have heven : Even (∑ u : C.neighborSet v, (C.induce (C.neighborSet v)).degree u) := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  rw [link_degree_sum_eq C v] at heven
  obtain ⟨k, hk⟩ := heven
  have hge26 : 26 ≤ ∑ u : C.neighborSet v, (C.induce (C.neighborSet v)).degree u := by
    rw [link_degree_sum_eq C v]; omega
  exact core_link_not_del1 hbad hmin v (by omega)
    (tf_card_eight_ge13_del1_bip (C.induce (C.neighborSet v)) (link_tf hC4 v)
      ((C.card_neighborSet_eq_degree v).trans hv) hge26)

private lemma core_deg8_max_link_deg4 {n : ℕ} {C : SimpleGraph (Fin n)} (hC4 : C.CliqueFree 4)
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    (v : Fin n) (hv : C.degree v = 8) (u : Fin n) (hu : u ∈ C.neighborFinset v) :
    ((C.neighborFinset v).filter (C.Adj u)).card ≤ 4 := by
  by_contra! hgt
  let u' : C.neighborSet v := ⟨u, (C.mem_neighborFinset v u).mp hu⟩
  have h5 : 5 ≤ (C.induce (C.neighborSet v)).degree u' := by
    rw [link_degree_eq C v u']; dsimp [u']; omega
  exact core_link_not_del1 hbad hmin v (by omega)
    (tf_card_eight_max_deg_four (C.induce (C.neighborSet v)) (link_tf hC4 v)
      ((C.card_neighborSet_eq_degree v).trans hv) u' h5)

private lemma core_deg8_not_adj_deg4 {n : ℕ} {C : SimpleGraph (Fin n)} (hC4 : C.CliqueFree 4)
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    (v : Fin n) (hv : C.degree v = 8)
    (u w : Fin n) (hu : u ∈ C.neighborFinset v) (hw : w ∈ C.neighborFinset v) (huw : C.Adj u w) :
    ((C.neighborFinset v).filter (C.Adj u)).card +
      ((C.neighborFinset v).filter (C.Adj w)).card ≤ 7 := by
  have hu4 := core_deg8_max_link_deg4 hC4 hbad hmin v hv u hu
  have hw4 := core_deg8_max_link_deg4 hC4 hbad hmin v hv w hw
  by_contra! hgt
  let u' : C.neighborSet v := ⟨u, (C.mem_neighborFinset v u).mp hu⟩
  let w' : C.neighborSet v := ⟨w, (C.mem_neighborFinset v w).mp hw⟩
  have hdu : 4 ≤ (C.induce (C.neighborSet v)).degree u' := by rw [link_degree_eq C v u']; dsimp [u']; omega
  have hdw : 4 ≤ (C.induce (C.neighborSet v)).degree w' := by rw [link_degree_eq C v w']; dsimp [w']; omega
  exact core_link_not_del1 hbad hmin v (by omega)
    (tf_card_eight_not_adj_deg_four (C.induce (C.neighborSet v)) (link_tf hC4 v)
      ((C.card_neighborSet_eq_degree v).trans hv) u' w' huw hdu hdw)

/- ### Localized Seymour triangle-edge incidence rank bound -/

private lemma has_both_signs_rat {E : Type*} (s : Finset E) (z : E → ℚ)
    (htot : ∑ i ∈ s, z i = 0) (hnz : ∃ i ∈ s, z i ≠ 0) :
    (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
  obtain ⟨i, hi, hne⟩ := hnz
  constructor
  · by_contra! hle
    have hneg : ∑ j ∈ s, -z j = 0 := by simp [htot]
    have h0 := (sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (hle j hj))).mp hneg i hi
    exact hne (neg_eq_zero.mp h0)
  · by_contra! hge
    exact hne ((sum_eq_zero_iff_of_nonneg hge).mp htot i hi)

private theorem seymour_incident_rank {n : ℕ} (C : SimpleGraph (Fin n))
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    (A : Finset (Fin n)) :
    (C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)).card ≤
      ((C.cliqueFinset 3).filter (fun t => ¬ Disjoint t A)).card := by
  classical
  let Sel := C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)
  let Hit := (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t A)
  let E := {e : Sym2 (Fin n) // e ∈ Sel}
  let T := {t : Finset (Fin n) // t ∈ Hit}
  let pairs (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)
  let row (t : T) : Finset E := (pairs t.val).subtype (· ∈ Sel)
  let Lmap : (E → ℚ) →ₗ[ℚ] (T → ℚ) := {
    toFun := fun f t => ∑ i ∈ row t, f i
    map_add' := by intros; ext; simp [sum_add_distrib]
    map_smul' := by intros; ext; simp [mul_sum] }
  have hker : ∀ z : E → ℚ, Lmap z = 0 → z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨e0, he0⟩ : ∃ e0 : E, z e0 ≠ 0 := by
      by_contra! all; exact hne (funext all)
    have he0C : e0.val ∈ C.edgeSet := C.mem_edgeFinset.mp (mem_filter.mp e0.property).1
    obtain ⟨c, hc⟩ := core_delete_edge_col hmin he0C
    let zExt : Sym2 (Fin n) → ℚ := fun e => if h : e ∈ Sel then z ⟨e, h⟩ else 0
    let c' : Sym2 (Fin n) → Bool := fun e => if zExt e = 0 then c e else decide (0 < zExt e)
    apply hbad
    refine ⟨c', fun t ht => ?_⟩
    by_cases hall0 : ∀ e ∈ pairs t, zExt e = 0
    · have ht' : (C.deleteEdges {e0.val}).IsNClique 3 t := by
        refine ⟨?_, ht.card_eq⟩
        intro x hx y hy hxy
        refine SimpleGraph.deleteEdges_adj.mpr ⟨ht.1 hx hy hxy, ?_⟩
        intro hEq
        change s(x, y) = e0.val at hEq
        have hmem : e0.val ∈ pairs t := by
          rw [← hEq]; exact mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hx, hy⟩, by simp [hxy]⟩
        have hz0 := hall0 e0.val hmem
        simp [zExt, e0.property] at hz0
        exact he0 hz0
      obtain ⟨⟨x, hx, y, hy, hxy, hct⟩, ⟨u, hu, w, hw, huw, hcf⟩⟩ := hc t ht'
      have h1 : zExt s(x, y) = 0 :=
        hall0 s(x, y) (mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hx, hy⟩, by simp [hxy]⟩)
      have h2 : zExt s(u, w) = 0 :=
        hall0 s(u, w) (mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hu, hw⟩, by simp [huw]⟩)
      exact ⟨⟨x, hx, y, hy, hxy, by simp [c', h1, hct]⟩,
             ⟨u, hu, w, hw, huw, by simp [c', h2, hcf]⟩⟩
    · push Not at hall0
      obtain ⟨e1, he1p, he1nz⟩ := hall0
      have he1Sel : e1 ∈ Sel := by
        by_contra hns; simp [zExt, hns] at he1nz
      obtain ⟨a1, ha1A, ha1e1⟩ := (mem_filter.mp he1Sel).2
      have ha1t : a1 ∈ t := by
        induction e1 using Sym2.inductionOn with
        | _ x y =>
          have hp := (mem_filter.mp he1p).1
          obtain ⟨hx, hy⟩ := Finset.mk_mem_sym2_iff.mp hp
          rcases Sym2.mem_iff.mp ha1e1 with rfl | rfl <;> assumption
      have htHit : t ∈ Hit :=
        mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr ht, not_disjoint_iff.mpr ⟨a1, ha1t, ha1A⟩⟩
      have hsum0 : ∑ e ∈ pairs t, zExt e = 0 := by
        have hrow0 : ∑ i ∈ row ⟨t, htHit⟩, z i = 0 := congrFun hz ⟨t, htHit⟩
        have hsplit : ∑ e ∈ pairs t, zExt e = ∑ e ∈ (pairs t).filter (· ∈ Sel), zExt e := by
          symm
          apply sum_subset (filter_subset _ _)
          intro e _ hne
          have hns : e ∉ Sel := fun hs => hne (mem_filter.mpr ⟨‹_›, hs⟩)
          simp [zExt, hns]
        rw [hsplit]
        calc (∑ e ∈ (pairs t).filter (· ∈ Sel), zExt e)
            = ∑ i ∈ row ⟨t, htHit⟩, z i := by
                refine sum_bij (fun e he => ⟨e, (mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
                · intro e he; exact mem_subtype.mpr (mem_filter.mp he).1
                · intro _ _ _ _ h; exact congrArg Subtype.val h
                · intro i hi; exact ⟨i.val, mem_filter.mpr ⟨mem_subtype.mp hi, i.property⟩, Subtype.ext rfl⟩
                · intro e he; simp [zExt, (mem_filter.mp he).2]
          _ = 0 := hrow0
      obtain ⟨⟨ePos, hePos, hPos⟩, ⟨eNeg, heNeg, hNeg⟩⟩ :=
        has_both_signs_rat (pairs t) zExt hsum0 ⟨e1, he1p, he1nz⟩
      constructor
      · induction ePos using Sym2.inductionOn with
        | _ x y =>
          obtain ⟨hxyM, hnd⟩ := mem_filter.mp hePos
          obtain ⟨hx, hy⟩ := Finset.mk_mem_sym2_iff.mp hxyM
          have hxy : x ≠ y := by simpa using hnd
          exact ⟨x, hx, y, hy, hxy, by simp [c', hPos.ne', hPos]⟩
      · induction eNeg using Sym2.inductionOn with
        | _ x y =>
          obtain ⟨hxyM, hnd⟩ := mem_filter.mp heNeg
          obtain ⟨hx, hy⟩ := Finset.mk_mem_sym2_iff.mp hxyM
          have hxy : x ≠ y := by simpa using hnd
          exact ⟨x, hx, y, hy, hxy, by simp [c', hNeg.ne, hNeg.not_gt]⟩
  have hinj : Function.Injective Lmap := fun x y hxy =>
    sub_eq_zero.mp (hker (x - y) (by simp [map_sub, hxy]))
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_pi, E, T, Fintype.card_coe] using hfin

private lemma link_sum_eq_six_tri {n : ℕ} (C : SimpleGraph (Fin n)) :
    (∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
      6 * (C.cliqueFinset 3).card := by
  classical
  have h1 (v : Fin n) :
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
        2 * ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := by
    let T := (C.cliqueFinset 3).filter (fun t => v ∈ t)
    let P := (C.neighborFinset v).biUnion fun u =>
      ((C.neighborFinset v).filter (C.Adj u)).image (fun w => (u, w))
    have hPcard : P.card = ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
      rw [card_biUnion]
      · refine sum_congr rfl fun u _ => card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro u _ w _ huw
        refine disjoint_left.mpr fun p hp1 hp2 => ?_
        obtain ⟨_, _, rfl⟩ := mem_image.mp hp1
        obtain ⟨_, _, hEq⟩ := mem_image.mp hp2
        exact huw (Prod.mk.inj hEq).1.symm
    rw [← hPcard]
    have hfib : ∀ t ∈ T, (P.filter fun p => ({v, p.1, p.2} : Finset (Fin n)) = t).card = 2 := by
      intro t ht
      obtain ⟨htC, hvt⟩ := mem_filter.mp ht
      have hcl := C.mem_cliqueFinset_iff.mp htC
      have h2 : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, hcl.2]
      obtain ⟨x, y, hxy, hEq⟩ := card_eq_two.mp h2
      have hx' : x ∈ t.erase v := by rw [hEq]; simp
      have hy' : y ∈ t.erase v := by rw [hEq]; simp
      have hxt : x ∈ t := mem_of_mem_erase hx'
      have hyt : y ∈ t := mem_of_mem_erase hy'
      have hxv : x ≠ v := ne_of_mem_erase hx'
      have hyv : y ≠ v := ne_of_mem_erase hy'
      have hvx : C.Adj v x := hcl.1 hvt hxt hxv.symm
      have hvy : C.Adj v y := hcl.1 hvt hyt hyv.symm
      have hxyC : C.Adj x y := hcl.1 hxt hyt hxy
      have htEq : t = {v, x, y} := by rw [← insert_erase hvt, hEq]
      have hset : P.filter (fun p => ({v, p.1, p.2} : Finset (Fin n)) = t) = {(x, y), (y, x)} := by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hp, hte⟩
          obtain ⟨u, hu, hw⟩ := mem_biUnion.mp hp
          obtain ⟨w, hw', hEqp⟩ := mem_image.mp hw
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEqp
          have hav : u ≠ v := ((C.mem_neighborFinset v u).mp hu).ne.symm
          have hbv : w ≠ v := ((C.mem_neighborFinset v w).mp (mem_filter.mp hw').1).ne.symm
          have hab : u ≠ w := (mem_filter.mp hw').2.ne
          have hau : u ∈ t := by rw [← hte]; simp
          have hbw : w ∈ t := by rw [← hte]; simp
          have hu2 : u ∈ t.erase v := mem_erase.mpr ⟨hav, hau⟩
          have hw2 : w ∈ t.erase v := mem_erase.mpr ⟨hbv, hbw⟩
          rw [hEq] at hu2 hw2
          simp only [mem_insert, mem_singleton] at hu2 hw2
          rcases hu2 with rfl | rfl <;> rcases hw2 with rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hab rfl).elim
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rw [h1, h2]
            refine ⟨mem_biUnion.mpr ⟨x, (C.mem_neighborFinset v x).mpr hvx,
              mem_image.mpr ⟨y, mem_filter.mpr ⟨(C.mem_neighborFinset v y).mpr hvy, hxyC⟩, rfl⟩⟩, htEq.symm⟩
          · rw [h1, h2]
            refine ⟨mem_biUnion.mpr ⟨y, (C.mem_neighborFinset v y).mpr hvy,
              mem_image.mpr ⟨x, mem_filter.mpr ⟨(C.mem_neighborFinset v x).mpr hvx, hxyC.symm⟩, rfl⟩⟩, ?_⟩
            rw [htEq]; ext z; simp [or_comm]
      rw [hset, card_pair (fun h => hxy (Prod.mk.inj h).1)]
    have hmap : ∀ p ∈ P, ({v, p.1, p.2} : Finset (Fin n)) ∈ T := by
      intro p hp
      obtain ⟨u, hu, hw⟩ := mem_biUnion.mp hp
      obtain ⟨w, hw', rfl⟩ := mem_image.mp hw
      have hvu : C.Adj v u := (C.mem_neighborFinset v u).mp hu
      have hvw : C.Adj v w := (C.mem_neighborFinset v w).mp (mem_filter.mp hw').1
      have huw : C.Adj u w := (mem_filter.mp hw').2
      exact mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨hvu, hvw, huw⟩), by simp⟩
    have hcnt := Finset.card_eq_sum_card_fiberwise hmap
    rw [hcnt, sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
  have h2 : (∑ v : Fin n, ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card) = 3 * (C.cliqueFinset 3).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    calc (∑ t ∈ C.cliqueFinset 3, ∑ v : Fin n, if v ∈ t then (1 : ℕ) else 0)
        = ∑ t ∈ C.cliqueFinset 3, t.card := sum_congr rfl fun t _ => by rw [← sum_filter]; simp
      _ = ∑ t ∈ C.cliqueFinset 3, 3 := sum_congr rfl fun t ht => (C.mem_cliqueFinset_iff.mp ht).2
      _ = 3 * (C.cliqueFinset 3).card := by simp [mul_comm]
  calc (∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card)
      = ∑ v : Fin n, 2 * ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := sum_congr rfl fun v _ => h1 v
    _ = 2 * ∑ v : Fin n, ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := by rw [← mul_sum]
    _ = 6 * (C.cliqueFinset 3).card := by rw [h2]; ring

private lemma seymour_global_sum {n : ℕ} (C : SimpleGraph (Fin n))
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D) :
    3 * (∑ v : Fin n, C.degree v) ≤
      ∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
  classical
  have hrank := seymour_incident_rank C hbad hmin univ
  have hsel : C.edgeFinset.filter (fun e => ∃ a ∈ (univ : Finset (Fin n)), a ∈ e) = C.edgeFinset := by
    refine filter_true_of_mem fun e _ => ?_
    induction e using Sym2.inductionOn with
    | _ x y => exact ⟨x, mem_univ x, by simp⟩
  have hhit : (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t (univ : Finset (Fin n))) = C.cliqueFinset 3 := by
    refine filter_true_of_mem fun t ht => ?_
    have hpos : 0 < t.card := by have := (C.mem_cliqueFinset_iff.mp ht).2; omega
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    exact not_disjoint_iff.mpr ⟨x, hx, mem_univ x⟩
  rw [hsel, hhit] at hrank
  rw [C.sum_degrees_eq_twice_card_edges, link_sum_eq_six_tri]
  omega


/- ### Four-anchor star deletion, Ramsey R(3,4) = 9, and non-full core elimination for n ≥ 62 -/

private lemma extend_from_36 {n : ℕ} (hH1 : H1) (G : SimpleGraph (Fin n)) (hG4 : G.CliqueFree 4)
    (hH13 : Erdos151.H n = 13)
    (Anch D : Finset (Fin n)) (I : Fin n → Finset (Fin n))
    (hAcard : Anch.card = 4) (hDcard : D.card + 36 ≤ n) (hAD : Anch ⊆ D)
    (hcov : ∀ w ∈ Anch, ∀ x, G.Adj w x → x ∉ I w → x ∈ D)
    (htri : ∀ w ∈ Anch, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z)
    (hind : ∀ w ∈ Anch, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y)
    (hint : ∀ w ∈ Anch, ∀ x ∈ Anch, G.Adj w x → x ∈ I w) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  have hUcard : 36 ≤ (univ \ D).card := by
    rw [card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin]
    omega
  obtain ⟨R, hRsub, hRcard⟩ := exists_subset_card_eq hUcard
  have hRcard' : Fintype.card R = 36 := by simpa using hRcard
  let e : Fin 36 ≃ R := (Fintype.equivFinOfCardEq hRcard').symm
  let f : Fin 36 ↪ Fin n := ⟨fun i => (e i).val, fun i j h => e.injective (Subtype.ext h)⟩
  have hf_notD (i : Fin 36) : f i ∉ D := (mem_sdiff.mp (hRsub (e i).property)).2
  let Q : SimpleGraph (Fin 36) := {
    Adj := fun i j => G.Adj (f i) (f j)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => G.irrefl h⟩ }
  have hQ4 : Q.CliqueFree 4 := by
    intro t ht
    apply hG4 (t.map f)
    refine ⟨?_, by rw [card_map, ht.card_eq]⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact ht.1 hi hj (fun h => hxy (congrArg f h))
  -- Build a free 9-set B ⊆ univ \ D in G
  have hB_ex : ∃ B : Finset (Fin n), 9 ≤ B.card ∧ B ⊆ univ \ D ∧
      ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ B) := by
    by_cases hdeg9 : ∃ v : Fin 36, 9 ≤ Q.degree v
    · obtain ⟨v, hv⟩ := hdeg9
      refine ⟨(Q.neighborFinset v).map f, ?_, ?_, ?_⟩
      · rw [card_map, Q.card_neighborFinset_eq_degree]; exact hv
      · intro x hx
        obtain ⟨i, _, rfl⟩ := mem_map.mp hx
        exact mem_sdiff.mpr ⟨mem_univ _, hf_notD i⟩
      · intro K hK hKB
        have hcl : G.IsClique (↑(insert (f v) K) : Set (Fin n)) := by
          rw [coe_insert]
          apply hK.1.1.insert
          intro x hx _
          obtain ⟨i, hi, rfl⟩ := mem_map.mp (hKB hx)
          exact (Q.mem_neighborFinset v i).mp hi
        have hfv : f v ∈ K := hK.1.2 hcl (subset_insert _ _) (mem_insert_self _ _)
        obtain ⟨i, hi, hfi⟩ := mem_map.mp (hKB hfv)
        have hvi : i = v := f.injective hfi
        exact Q.irrefl (hvi ▸ (Q.mem_neighborFinset v i).mp hi)
    · push Not at hdeg9
      have hdeg8 : ∀ v : Fin 36, Q.degree v ≤ 8 := fun v => by have := hdeg9 v; omega
      obtain ⟨c, hc⟩ := hH1.1 36 Q hQ4 hdeg8
      let F : SimpleGraph (Fin 36) := {
        Adj := fun x y => Q.Adj x y ∧ (c s(x, y) = true ∨ ¬ ∃ w, Q.Adj x w ∧ Q.Adj y w)
        symm := ⟨fun x y h => ⟨h.1.symm, h.2.elim (fun h1 => Or.inl (by rwa [Sym2.eq_swap]))
          (fun h2 => Or.inr (fun ⟨w, hw1, hw2⟩ => h2 ⟨w, hw2, hw1⟩))⟩⟩
        loopless := ⟨fun _ h => Q.irrefl h.1⟩ }
      have hF : F.CliqueFree 3 := by
        intro t ht
        obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp ht
        have hQ3 : Q.IsNClique 3 ({x, y, z} : Finset (Fin 36)) :=
          is3Clique_triple_iff.mpr ⟨hxy.1, hxz.1, hyz.1⟩
        have cxy : c s(x, y) = true := hxy.2.resolve_right (fun h => h ⟨z, hxz.1, hyz.1⟩)
        have cxz : c s(x, z) = true := hxz.2.resolve_right (fun h => h ⟨y, hxy.1, hyz.1.symm⟩)
        have cyz : c s(y, z) = true := hyz.2.resolve_right (fun h => h ⟨x, hxy.1.symm, hxz.1.symm⟩)
        obtain ⟨_, a, ha, b, hb, hab, hcab⟩ := hc {x, y, z} hQ3
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact hab rfl
        · simp [cxy] at hcab
        · simp [cxz] at hcab
        · rw [Sym2.eq_swap] at hcab; simp [cxy] at hcab
        · exact hab rfl
        · simp [cyz] at hcab
        · rw [Sym2.eq_swap] at hcab; simp [cxz] at hcab
        · rw [Sym2.eq_swap] at hcab; simp [cyz] at hcab
        · exact hab rfl
      obtain ⟨T, hT⟩ := Erdos151ThresholdTwelve.ThresholdNine.independent_at_threshold 36 F hF
      refine ⟨T.map f, ?_, ?_, ?_⟩
      · rw [card_map, hT.card_eq]; exact hH1.2
      · intro x hx
        obtain ⟨i, _, rfl⟩ := mem_map.mp hx
        exact mem_sdiff.mpr ⟨mem_univ _, hf_notD i⟩
      · intro K hK hKB
        have hK2 : 2 ≤ K.card := hK.2
        obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < K.card)
        obtain ⟨i, hiT, rfl⟩ := mem_map.mp (hKB hx)
        obtain ⟨j, hjT, rfl⟩ := mem_map.mp (hKB hy)
        have hij : i ≠ j := fun h => hxy (congrArg f h)
        have hQij : Q.Adj i j := hK.1.1 hx hy hxy
        have hnotF : ¬ F.Adj i j := fun h => hT.isIndepSet hiT hjT hij h
        by_cases hK3 : 3 ≤ K.card
        · obtain ⟨z, hzK, hzx, hzy⟩ : ∃ z ∈ K, z ≠ f i ∧ z ≠ f j := by
            have hsub : ({f i, f j} : Finset (Fin n)) ⊆ K := by
              intro u hu; simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl <;> assumption
            have hpos : 0 < (K \ {f i, f j}).card := by
              rw [card_sdiff_of_subset hsub, card_pair hxy]; omega
            obtain ⟨z, hz⟩ := card_pos.mp hpos
            obtain ⟨hzK, hzN⟩ := mem_sdiff.mp hz
            exact ⟨z, hzK, fun h => hzN (by simp [h]), fun h => hzN (by simp [h])⟩
          obtain ⟨k, hkT, rfl⟩ := mem_map.mp (hKB hzK)
          have hQ3 : Q.IsNClique 3 ({i, j, k} : Finset (Fin 36)) :=
            is3Clique_triple_iff.mpr ⟨hQij, hK.1.1 hx hzK hzx.symm, hK.1.1 hy hzK hzy.symm⟩
          obtain ⟨⟨a, ha, b, hb, hab, hct⟩, _⟩ := hc {i, j, k} hQ3
          have haT : a ∈ T := by
            simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption
          have hbT : b ∈ T := by
            simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl | rfl <;> assumption
          have hQab : Q.Adj a b := hQ3.1 ha hb hab
          exact hT.isIndepSet haT hbT hab ⟨hQab, Or.inl hct⟩
        · have htriQ : ∃ w, Q.Adj i w ∧ Q.Adj j w := by
            by_contra hno
            exact hnotF ⟨hQij, Or.inr hno⟩
          obtain ⟨w, hwi, hwj⟩ := htriQ
          have hKeq : K = {f i, f j} := by
            apply (eq_of_subset_of_card_le _ _).symm
            · intro u hu; simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl <;> assumption
            · rw [card_pair hxy]; omega
          have hcl : G.IsClique (↑(insert (f w) K) : Set (Fin n)) := by
            rw [coe_insert]
            apply hK.1.1.insert
            intro u hu _
            have : u = f i ∨ u = f j := by simpa [hKeq] using hu
            exact this.elim (fun h => h ▸ hwi.symm) (fun h => h ▸ hwj.symm)
          have hfwK : f w ∈ K := hK.1.2 hcl (subset_insert _ _) (mem_insert_self _ _)
          have : f w = f i ∨ f w = f j := by simpa [hKeq] using hfwK
          exact this.elim (fun h => hwi.ne.symm (f.injective h)) (fun h => hwj.ne.symm (f.injective h))
  obtain ⟨B, hBcard, hBsub, hBfree⟩ := hB_ex
  have hdis : Disjoint Anch B := disjoint_left.mpr fun w hwA hwB => (mem_sdiff.mp (hBsub hwB)).2 (hAD hwA)
  refine transversal_le_of_free G (Anch ∪ B) ?_ ?_
  · rw [card_union_of_disjoint hdis, hAcard, hH13]; omega
  · intro K hK hKAB
    by_cases hmeet : ∃ w ∈ K, w ∈ Anch
    · obtain ⟨w, hwK, hwA⟩ := hmeet
      have hall_I : ∀ u ∈ K, u ≠ w → u ∈ I w := by
        intro u huK huw
        have hwu : G.Adj w u := hK.1.1 hwK huK huw.symm
        rcases mem_union.mp (hKAB huK) with huA | huB
        · exact hint w hwA u huA hwu
        · by_contra hnotI
          exact (mem_sdiff.mp (hBsub huB)).2 (hcov w hwA u hwu hnotI)
      have hK2 : 2 ≤ K.card := hK.2
      have hpos : 0 < (K.erase w).card := by rw [card_erase_of_mem hwK]; omega
      obtain ⟨u, huE⟩ := card_pos.mp hpos
      have huK : u ∈ K := mem_of_mem_erase huE
      have huw : u ≠ w := ne_of_mem_erase huE
      have huI : u ∈ I w := hall_I u huK huw
      by_cases hK3 : 3 ≤ K.card
      · have hpos2 : 0 < ((K.erase w).erase u).card := by
          rw [card_erase_of_mem huE, card_erase_of_mem hwK]; omega
        obtain ⟨v, hvE⟩ := card_pos.mp hpos2
        have hvK : v ∈ K := mem_of_mem_erase (mem_of_mem_erase hvE)
        have hvu : v ≠ u := ne_of_mem_erase hvE
        have hvw : v ≠ w := ne_of_mem_erase (mem_of_mem_erase hvE)
        have hvI : v ∈ I w := hall_I v hvK hvw
        exact hind w hwA u huI v hvI (hK.1.1 huK hvK hvu.symm)
      · have hKeq : K = {w, u} := by
          apply (eq_of_subset_of_card_le _ _).symm
          · intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · rw [card_pair huw.symm]; omega
        obtain ⟨_, z, hzw, hzu⟩ := htri w hwA u huI
        have hcl : G.IsClique (↑(insert z K) : Set (Fin n)) := by
          rw [coe_insert]
          apply hK.1.1.insert
          intro x hx _
          have : x = w ∨ x = u := by simpa [hKeq] using hx
          exact this.elim (fun h => h ▸ hzw.symm) (fun h => h ▸ hzu.symm)
        have hzK : z ∈ K := hK.1.2 hcl (subset_insert _ _) (mem_insert_self _ _)
        have : z = w ∨ z = u := by simpa [hKeq] using hzK
        exact this.elim hzw.ne.symm hzu.ne.symm
    · push Not at hmeet
      apply hBfree K hK
      intro x hxK
      exact (mem_union.mp (hKAB hxK)).resolve_left (hmeet x hxK)

private lemma indep_two_of_tf_three {V : Type*} [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3) (S : Finset V) (hS : 3 ≤ S.card) :
    ∃ K ⊆ S, K.card = 2 ∧ ∀ x ∈ K, ∀ y ∈ K, ¬ L.Adj x y := by
  classical
  obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < S.card)
  by_cases hnon : ∃ v ∈ S.erase u, ¬ L.Adj u v
  · obtain ⟨v, hv, huv⟩ := hnon
    have hvu : v ≠ u := ne_of_mem_erase hv
    refine ⟨{u, v}, ?_, card_pair hvu.symm, ?_⟩
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu
      · exact mem_of_mem_erase hv
    · intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact L.irrefl hxy
      · exact huv hxy
      · exact huv hxy.symm
      · exact L.irrefl hxy
  · push Not at hnon
    have he2 : 2 ≤ (S.erase u).card := by rw [card_erase_of_mem hu]; omega
    obtain ⟨K, hKsub, hKcard⟩ := exists_subset_card_eq he2
    refine ⟨K, hKsub.trans (erase_subset u S), hKcard, ?_⟩
    intro x hx y hy hxy
    exact no_triangle_adj htf (hnon x (hKsub hx)) (hnon y (hKsub hy)) hxy

private lemma indep_three_of_tf_six {V : Type*} [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3) (S : Finset V) (hS : 6 ≤ S.card) :
    ∃ K ⊆ S, K.card = 3 ∧ ∀ x ∈ K, ∀ y ∈ K, ¬ L.Adj x y := by
  classical
  obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < S.card)
  let N := S.filter (L.Adj u)
  by_cases hN3 : 3 ≤ N.card
  · obtain ⟨K, hKsub, hKcard⟩ := exists_subset_card_eq hN3
    refine ⟨K, hKsub.trans (filter_subset _ _), hKcard, ?_⟩
    intro x hx y hy hxy
    exact no_triangle_adj htf (mem_filter.mp (hKsub hx)).2 (mem_filter.mp (hKsub hy)).2 hxy
  · let R := (S.erase u) \ N
    have hRcard : 3 ≤ R.card := by
      have hNsub : N ⊆ S.erase u := fun x hx =>
        mem_erase.mpr ⟨(mem_filter.mp hx).2.ne.symm, (mem_filter.mp hx).1⟩
      rw [card_sdiff_of_subset hNsub, card_erase_of_mem hu]
      omega
    obtain ⟨K0, hK0sub, hK0card, hK0ind⟩ := indep_two_of_tf_three L htf R hRcard
    have huK0 : u ∉ K0 := fun h => (ne_of_mem_erase (mem_sdiff.mp (hK0sub h)).1) rfl
    refine ⟨insert u K0, ?_, by rw [card_insert_of_notMem huK0, hK0card], ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hu
      · exact mem_of_mem_erase (mem_sdiff.mp (hK0sub hx')).1
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact L.irrefl hxy
      · have hyR := hK0sub hy'
        exact (mem_sdiff.mp hyR).2 (mem_filter.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hyR).1, hxy⟩)
      · have hxR := hK0sub hx'
        exact (mem_sdiff.mp hxR).2 (mem_filter.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hxR).1, hxy.symm⟩)
      · exact hK0ind x hx' y hy' hxy

private lemma indep_four_of_tf_nine {V : Type*} [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3) (S : Finset V) (hS : 9 ≤ S.card) :
    ∃ K ⊆ S, K.card = 4 ∧ ∀ x ∈ K, ∀ y ∈ K, ¬ L.Adj x y := by
  classical
  let d (u : V) := (S.filter (L.Adj u)).card
  by_cases h4 : ∃ u ∈ S, 4 ≤ d u
  · obtain ⟨u, _, hu4⟩ := h4
    obtain ⟨K, hKsub, hKcard⟩ := exists_subset_card_eq hu4
    refine ⟨K, hKsub.trans (filter_subset _ _), hKcard, ?_⟩
    intro x hx y hy hxy
    exact no_triangle_adj htf (mem_filter.mp (hKsub hx)).2 (mem_filter.mp (hKsub hy)).2 hxy
  · push Not at h4
    by_cases hle2 : ∃ u ∈ S, d u ≤ 2
    · obtain ⟨u, huS, hu2⟩ := hle2
      let R := (S.erase u) \ (S.filter (L.Adj u))
      have hNsub : S.filter (L.Adj u) ⊆ S.erase u := fun x hx =>
        mem_erase.mpr ⟨(mem_filter.mp hx).2.ne.symm, (mem_filter.mp hx).1⟩
      have hRcard : 6 ≤ R.card := by
        have hdu : (S.filter (L.Adj u)).card ≤ 2 := hu2
        rw [card_sdiff_of_subset hNsub, card_erase_of_mem huS]; omega
      obtain ⟨K0, hK0sub, hK0card, hK0ind⟩ := indep_three_of_tf_six L htf R hRcard
      have huK0 : u ∉ K0 := fun h => (ne_of_mem_erase (mem_sdiff.mp (hK0sub h)).1) rfl
      refine ⟨insert u K0, ?_, by rw [card_insert_of_notMem huK0, hK0card], ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact huS
        · exact mem_of_mem_erase (mem_sdiff.mp (hK0sub hx')).1
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
        · exact L.irrefl hxy
        · have hyR := hK0sub hy'
          exact (mem_sdiff.mp hyR).2 (mem_filter.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hyR).1, hxy⟩)
        · have hxR := hK0sub hx'
          exact (mem_sdiff.mp hxR).2 (mem_filter.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hxR).1, hxy.symm⟩)
        · exact hK0ind x hx' y hy' hxy
    · push Not at hle2
      have h3 : ∀ u ∈ S, d u = 3 := fun u hu => by have := h4 u hu; have := hle2 u hu; omega
      by_cases h10 : 10 ≤ S.card
      · obtain ⟨u, huS⟩ := card_pos.mp (by omega : 0 < S.card)
        let R := (S.erase u) \ (S.filter (L.Adj u))
        have hNsub : S.filter (L.Adj u) ⊆ S.erase u := fun x hx =>
          mem_erase.mpr ⟨(mem_filter.mp hx).2.ne.symm, (mem_filter.mp hx).1⟩
        have hRcard : 6 ≤ R.card := by
          have hdu : (S.filter (L.Adj u)).card = 3 := h3 u huS
          rw [card_sdiff_of_subset hNsub, card_erase_of_mem huS, hdu]; omega
        obtain ⟨K0, hK0sub, hK0card, hK0ind⟩ := indep_three_of_tf_six L htf R hRcard
        have huK0 : u ∉ K0 := fun h => (ne_of_mem_erase (mem_sdiff.mp (hK0sub h)).1) rfl
        refine ⟨insert u K0, ?_, by rw [card_insert_of_notMem huK0, hK0card], ?_⟩
        · intro x hx
          rcases mem_insert.mp hx with rfl | hx'
          · exact huS
          · exact mem_of_mem_erase (mem_sdiff.mp (hK0sub hx')).1
        · intro x hx y hy hxy
          rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
          · exact L.irrefl hxy
          · have hyR := hK0sub hy'
            exact (mem_sdiff.mp hyR).2 (mem_filter.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hyR).1, hxy⟩)
          · have hxR := hK0sub hx'
            exact (mem_sdiff.mp hxR).2 (mem_filter.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hxR).1, hxy.symm⟩)
          · exact hK0ind x hx' y hy' hxy
      · exfalso
        have hS9 : S.card = 9 := by omega
        let LS := L.induce (S : Set V)
        have hdeg_eq (u : S) : LS.degree u = d u.val := by
          rw [← LS.card_neighborFinset_eq_degree u]
          apply Finset.card_bij (fun x _ => x.val)
          · intro x hx
            exact mem_filter.mpr ⟨x.property, (LS.mem_neighborFinset u x).mp hx⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro y hy
            exact ⟨⟨y, (mem_filter.mp hy).1⟩, (LS.mem_neighborFinset u _).mpr (mem_filter.mp hy).2, rfl⟩
        have heven : Even (∑ u : S, LS.degree u) := by
          rw [SimpleGraph.sum_degrees_eq_twice_card_edges]; exact even_two_mul _
        have hsum27 : ∑ u : S, LS.degree u = 27 := by
          calc (∑ u : S, LS.degree u)
              = ∑ u : S, d u.val := sum_congr rfl fun u _ => hdeg_eq u
            _ = ∑ u : S, 3 := sum_congr rfl fun u _ => h3 u.val u.property
            _ = 3 * Fintype.card S := by simp [mul_comm]
            _ = 27 := by simp [hS9]
        rw [hsum27] at heven
        obtain ⟨k, hk⟩ := heven
        omega

private lemma star_budget_certificate {n : ℕ} (G C : SimpleGraph (Fin n))
    (hG4 : G.CliqueFree 4) (hCG : C ≤ G)
    (hdeg8 : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
    (hcommon2 : ∀ a b, C.Adj a b → 2 ≤ (C.neighborFinset a ∩ C.neighborFinset b).card)
    (b : Fin n) (J L : Finset (Fin n))
    (hJ : J ⊆ C.neighborFinset b) (hL : L ⊆ J) (hLc : L.card = 3)
    (hJind : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y)
    (hbud : let d (x : Fin n) := (G.neighborFinset b ∩ G.neighborFinset x).card
      let r (x : Fin n) : ℕ := if d x ≤ 4 then 2 else if d x ≤ 6 then 1 else 0
      let q (x : Fin n) := G.degree x - 1 - d x - r x
      1 + ((G.neighborFinset b) \ (J \ L)).card + (∑ x ∈ L, q x) ≤ 26) :
    ∃ (Anch D : Finset (Fin n)) (I : Fin n → Finset (Fin n)),
      Anch.card = 4 ∧ D.card ≤ 26 ∧ Anch ⊆ D ∧
      (∀ w ∈ Anch, ∀ x, G.Adj w x → x ∉ I w → x ∈ D) ∧
      (∀ w ∈ Anch, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z) ∧
      (∀ w ∈ Anch, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y) ∧
      (∀ w ∈ Anch, ∀ x ∈ Anch, G.Adj w x → x ∈ I w) := by
  classical
  let d (x : Fin n) := (G.neighborFinset b ∩ G.neighborFinset x).card
  let r (x : Fin n) : ℕ := if d x ≤ 4 then 2 else if d x ≤ 6 then 1 else 0
  let q (x : Fin n) := G.degree x - 1 - d x - r x
  change 1 + ((G.neighborFinset b) \ (J \ L)).card + (∑ x ∈ L, q x) ≤ 26 at hbud
  have htriC : ∀ u v, C.Adj u v → G.Adj u v ∧ ∃ z, G.Adj u z ∧ G.Adj v z := by
    intro u v huv
    have hpos : 0 < (C.neighborFinset u ∩ C.neighborFinset v).card := by
      have := hcommon2 u v huv; omega
    obtain ⟨z, hz⟩ := card_pos.mp hpos
    obtain ⟨huz, hvz⟩ := mem_inter.mp hz
    exact ⟨hCG huv, z, hCG ((C.mem_neighborFinset u z).mp huz),
      hCG ((C.mem_neighborFinset v z).mp hvz)⟩
  have hJF : ∀ x ∈ J, C.Adj b x := fun x hx => (C.mem_neighborFinset b x).mp (hJ hx)
  have hLF : ∀ x ∈ L, C.Adj b x := fun x hx => hJF x (hL hx)
  have hbL : b ∉ L := fun h => C.irrefl (hLF b h)
  have hJN : J ⊆ G.neighborFinset b := fun x hx =>
    (G.mem_neighborFinset b x).mpr (hCG (hJF x hx))
  let T (x : Fin n) : Finset (Fin n) := insert b (G.neighborFinset b ∩ G.neighborFinset x)
  let X (x : Fin n) : Finset (Fin n) := C.neighborFinset x \ T x
  let Y (x : Fin n) : Finset (Fin n) := G.neighborFinset x \ T x
  have hTcard (x : Fin n) : (T x).card = d x + 1 := by
    have hbn : b ∉ G.neighborFinset b ∩ G.neighborFinset x := fun h =>
      G.notMem_neighborFinset_self b (mem_inter.mp h).1
    rw [card_insert_of_notMem hbn]
  have hTsub (x : Fin n) (hx : x ∈ L) : T x ⊆ G.neighborFinset x := by
    intro z hz
    rcases mem_insert.mp hz with hzb | hz'
    · rw [hzb]; exact (G.mem_neighborFinset x b).mpr (hCG (hLF x hx)).symm
    · exact (mem_inter.mp hz').2
  have hXY (x : Fin n) : X x ⊆ Y x := sdiff_subset_sdiff
    (fun z hz => (G.mem_neighborFinset x z).mpr (hCG ((C.mem_neighborFinset x z).mp hz))) Subset.rfl
  have hXcard (x : Fin n) (hx : x ∈ L) : 8 ≤ (X x).card + (d x + 1) := by
    have hsub : C.neighborFinset x ⊆ X x ∪ T x := fun z hz => by
      by_cases hzT : z ∈ T x
      · exact mem_union_right _ hzT
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hz, hzT⟩)
    have h8 : 8 ≤ (C.neighborFinset x).card := by
      rw [C.card_neighborFinset_eq_degree]
      exact hdeg8 x ((C.degree_pos_iff_exists_adj x).mpr ⟨b, (hLF x hx).symm⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le (X x) (T x)
    rw [hTcard x] at h2
    omega
  have hYcard (x : Fin n) (hx : x ∈ L) : (Y x).card = G.degree x - 1 - d x := by
    rw [card_sdiff_of_subset (hTsub x hx), G.card_neighborFinset_eq_degree, hTcard x]
    omega
  -- Choose an independent subset K x ⊆ X x of size r x for each x ∈ L
  have hK_ex (x : Fin n) (hx : x ∈ L) :
      ∃ K ⊆ X x, K.card = r x ∧ ∀ u ∈ K, ∀ v ∈ K, ¬ G.Adj u v := by
    have htfX : (G.induce (X x : Set (Fin n))).CliqueFree 3 := by
      intro t ht
      obtain ⟨u, v, w, huv, huw, hvw, _⟩ := is3Clique_iff.mp ht
      have hxu : G.Adj x u.val := hCG ((C.mem_neighborFinset x u.val).mp (mem_sdiff.mp u.property).1)
      have hxv : G.Adj x v.val := hCG ((C.mem_neighborFinset x v.val).mp (mem_sdiff.mp v.property).1)
      have hxw : G.Adj x w.val := hCG ((C.mem_neighborFinset x w.val).mp (mem_sdiff.mp w.property).1)
      apply hG4 ({x, u.val, v.val, w.val} : Finset (Fin n))
      refine ⟨?_, ?_⟩
      · intro a ha b' hb' hab
        simp only [mem_coe, mem_insert, mem_singleton] at ha hb'
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl
        all_goals first | exact (hab rfl).elim | exact hxu | exact hxu.symm | exact hxv | exact hxv.symm | exact hxw | exact hxw.symm | exact huv | exact huv.symm | exact huw | exact huw.symm | exact hvw | exact hvw.symm
      · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hvw.ne]
        · simp [huv.ne, huw.ne]
        · simp [hxu.ne, hxv.ne, hxw.ne]
    by_cases hd4 : d x ≤ 4
    · have h3 : 3 ≤ (X x).card := by have := hXcard x hx; omega
      have h3' : 3 ≤ (univ : Finset (X x)).card := by simpa using h3
      obtain ⟨K', _, hK'c, hK'i⟩ := indep_two_of_tf_three (G.induce (X x : Set (Fin n))) htfX univ h3'
      refine ⟨K'.image Subtype.val, ?_, ?_, ?_⟩
      · intro z hz; obtain ⟨u, _, rfl⟩ := mem_image.mp hz; exact u.property
      · rw [card_image_of_injective _ Subtype.val_injective, hK'c]; simp [r, hd4]
      · intro u hu v hv huv
        obtain ⟨u', hu', rfl⟩ := mem_image.mp hu
        obtain ⟨v', hv', rfl⟩ := mem_image.mp hv
        exact hK'i u' hu' v' hv' huv
    · by_cases hd6 : d x ≤ 6
      · have h1 : 1 ≤ (X x).card := by have := hXcard x hx; omega
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (X x).card)
        refine ⟨{u}, singleton_subset_iff.mpr hu, by simp [r, hd4, hd6], ?_⟩
        intro y hy z hz hyz
        rw [mem_singleton.mp hy, mem_singleton.mp hz] at hyz
        exact G.irrefl hyz
      · exact ⟨∅, empty_subset _, by simp [r, hd4, hd6], fun _ h => (notMem_empty _ h).elim⟩
  let K (x : Fin n) : Finset (Fin n) := if hx : x ∈ L then (hK_ex x hx).choose else ∅
  have hKsub (x : Fin n) (hx : x ∈ L) : K x ⊆ X x := by simp only [K, hx, ↓reduceDIte]; exact (hK_ex x hx).choose_spec.1
  have hKcard (x : Fin n) (hx : x ∈ L) : (K x).card = r x := by simp only [K, hx, ↓reduceDIte]; exact (hK_ex x hx).choose_spec.2.1
  have hKind (x : Fin n) (hx : x ∈ L) : ∀ u ∈ K x, ∀ v ∈ K x, ¬ G.Adj u v := by
    simp only [K, hx, ↓reduceDIte]; exact (hK_ex x hx).choose_spec.2.2
  let Anch : Finset (Fin n) := insert b L
  let I (w : Fin n) : Finset (Fin n) := if w = b then J else insert b (K w)
  let D : Finset (Fin n) := insert b ((G.neighborFinset b) \ (J \ L)) ∪ L.biUnion (fun x => Y x \ K x)
  refine ⟨Anch, D, I, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hbL, hLc]
  · calc D.card
        ≤ (insert b ((G.neighborFinset b) \ (J \ L))).card + (L.biUnion (fun x => Y x \ K x)).card :=
            card_union_le _ _
      _ ≤ (1 + ((G.neighborFinset b) \ (J \ L)).card) + ∑ x ∈ L, (Y x \ K x).card := by
            have hbnot : b ∉ (G.neighborFinset b) \ (J \ L) := fun h =>
              G.notMem_neighborFinset_self b (mem_sdiff.mp h).1
            rw [card_insert_of_notMem hbnot, add_comm 1]
            exact Nat.add_le_add_left (card_biUnion_le) _
      _ = 1 + ((G.neighborFinset b) \ (J \ L)).card + ∑ x ∈ L, q x := by
            congr 1
            refine sum_congr rfl fun x hx => ?_
            rw [card_sdiff_of_subset ((hKsub x hx).trans (hXY x)), hYcard x hx, hKcard x hx]
      _ ≤ 26 := hbud
  · intro w hw
    rcases mem_insert.mp hw with rfl | hwL
    · exact mem_union_left _ (mem_insert_self _ _)
    · refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hJN (hL hwL), ?_⟩))
      intro h; exact (mem_sdiff.mp h).2 hwL
  · intro w hw y hwy hyI
    rcases mem_insert.mp hw with rfl | hwL
    · simp only [I, ↓reduceIte] at hyI
      refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨(G.mem_neighborFinset w y).mpr hwy, ?_⟩))
      intro h; exact hyI (mem_sdiff.mp h).1
    · have hwb : w ≠ b := fun h => hbL (h ▸ hwL)
      simp only [I, hwb, ↓reduceIte, mem_insert, not_or] at hyI
      obtain ⟨hyb, hyK⟩ := hyI
      by_cases hyNb : y ∈ G.neighborFinset b
      · have hyNotJ : y ∉ J := fun hyJ => hJind w (hL hwL) y hyJ hwy
        refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hyNb, fun h => hyNotJ (mem_sdiff.mp h).1⟩))
      · refine mem_union_right _ (mem_biUnion.mpr ⟨w, hwL, mem_sdiff.mpr ⟨mem_sdiff.mpr
          ⟨(G.mem_neighborFinset w y).mpr hwy, ?_⟩, hyK⟩⟩)
        intro hyT
        rcases mem_insert.mp hyT with rfl | hyI'
        · exact hyb rfl
        · exact hyNb (mem_inter.mp hyI').1
  · intro w hw y hyI
    rcases mem_insert.mp hw with rfl | hwL
    · simp only [I, ↓reduceIte] at hyI
      exact htriC w y (hJF y hyI)
    · have hwb : w ≠ b := fun h => hbL (h ▸ hwL)
      simp only [I, hwb, ↓reduceIte, mem_insert] at hyI
      rcases hyI with rfl | hyK
      · exact htriC w y (hLF w hwL).symm
      · exact htriC w y ((C.mem_neighborFinset w y).mp (mem_sdiff.mp (hKsub w hwL hyK)).1)
  · intro w hw u hu v hv huv
    rcases mem_insert.mp hw with rfl | hwL
    · simp only [I, ↓reduceIte] at hu hv
      exact hJind u hu v hv huv
    · have hwb : w ≠ b := fun h => hbL (h ▸ hwL)
      simp only [I, hwb, ↓reduceIte, mem_insert] at hu hv
      rcases hu with rfl | huK <;> rcases hv with rfl | hvK
      · exact G.irrefl huv
      · have hvX := hKsub w hwL hvK
        exact (mem_sdiff.mp hvX).2 (mem_insert_of_mem (mem_inter.mpr
          ⟨(G.mem_neighborFinset u v).mpr huv, (G.mem_neighborFinset w v).mpr
            (hCG ((C.mem_neighborFinset w v).mp (mem_sdiff.mp hvX).1))⟩))
      · have huX := hKsub w hwL huK
        exact (mem_sdiff.mp huX).2 (mem_insert_of_mem (mem_inter.mpr
          ⟨(G.mem_neighborFinset v u).mpr huv.symm, (G.mem_neighborFinset w u).mpr
            (hCG ((C.mem_neighborFinset w u).mp (mem_sdiff.mp huX).1))⟩))
      · exact hKind w hwL u huK v hvK huv
  · intro w hw x hx hwx
    rcases mem_insert.mp hw with hwb | hwL <;> rcases mem_insert.mp hx with hxb | hxL
    · rw [hwb, hxb] at hwx; exact (G.irrefl hwx).elim
    · rw [hwb]; simp only [I, ↓reduceIte]; exact hL hxL
    · have hwnb : w ≠ b := fun h => hbL (h ▸ hwL)
      rw [hxb]; simp only [I, hwnb, ↓reduceIte]; exact mem_insert_self _ _
    · exact (hJind w (hL hwL) x (hL hxL) hwx).elim

private lemma no_star_weight_bound {n : ℕ} (G C : SimpleGraph (Fin n))
    (hCG : C ≤ G)
    (hd : ∀ v, 0 < C.degree v → G.degree v ≤ 11)
    (hdeg8 : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
    (hcommon2 : ∀ a b, C.Adj a b → 2 ≤ (C.neighborFinset a ∩ C.neighborFinset b).card)
    (hnostar : let d (b x : Fin n) := (G.neighborFinset b ∩ G.neighborFinset x).card
      let r (b x : Fin n) : ℕ := if d b x ≤ 4 then 2 else if d b x ≤ 6 then 1 else 0
      let q (b x : Fin n) := G.degree x - 1 - d b x - r b x
      ¬ ∃ (b : Fin n) (J L : Finset (Fin n)),
        J ⊆ C.neighborFinset b ∧ L ⊆ J ∧ L.card = 3 ∧
        (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) ∧
        1 + ((G.neighborFinset b) \ (J \ L)).card + (∑ x ∈ L, q b x) ≤ 26) :
    let d (b x : Fin n) := (G.neighborFinset b ∩ G.neighborFinset x).card
    let r (b x : Fin n) : ℕ := if d b x ≤ 4 then 2 else if d b x ≤ 6 then 1 else 0
    let w (b x : Fin n) := (11 - G.degree x) + (d b x + r b x - 4)
    ∀ (b : Fin n) (J L : Finset (Fin n)),
      J ⊆ C.neighborFinset b → L ⊆ J → L.card = 3 →
      (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) →
      J.card + (11 - G.degree b) + (∑ x ∈ L, w b x) ≤ 6 := by
  classical
  intro d r w b J L hJ hL hLc hJind
  let q (b x : Fin n) := G.degree x - 1 - d b x - r b x
  have hgt : 26 < 1 + ((G.neighborFinset b) \ (J \ L)).card + (∑ x ∈ L, q b x) := by
    by_contra! hle
    exact hnostar ⟨b, J, L, hJ, hL, hLc, hJind, hle⟩
  have hJN : J ⊆ G.neighborFinset b := fun x hx =>
    (G.mem_neighborFinset b x).mpr (hCG ((C.mem_neighborFinset b x).mp (hJ hx)))
  have hbpos : 0 < C.degree b := by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < L.card)
    exact (C.degree_pos_iff_exists_adj b).mpr ⟨x, (C.mem_neighborFinset b x).mp (hJ (hL hx))⟩
  have hb11 : G.degree b ≤ 11 := hd b hbpos
  have hJLsub : J \ L ⊆ G.neighborFinset b := sdiff_subset.trans hJN
  have hdiff : ((G.neighborFinset b) \ (J \ L)).card = G.degree b - (J.card - 3) := by
    rw [card_sdiff_of_subset hJLsub, G.card_neighborFinset_eq_degree, card_sdiff_of_subset hL, hLc]
  have hterm (x : Fin n) (hx : x ∈ L) : q b x + w b x = 6 := by
    have hbx : C.Adj b x := (C.mem_neighborFinset b x).mp (hJ (hL hx))
    have hxpos : 0 < C.degree x := (C.degree_pos_iff_exists_adj x).mpr ⟨b, hbx.symm⟩
    have hx11 : G.degree x ≤ 11 := hd x hxpos
    have hx8 : 8 ≤ G.degree x := by
      have hsub : C.neighborFinset x ⊆ G.neighborFinset x := fun z hz =>
        (G.mem_neighborFinset x z).mpr (hCG ((C.mem_neighborFinset x z).mp hz))
      have hc := card_le_card hsub
      rw [C.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
      exact (hdeg8 x hxpos).trans hc
    have hdbx : 2 ≤ d b x := by
      have hsub : C.neighborFinset b ∩ C.neighborFinset x ⊆ G.neighborFinset b ∩ G.neighborFinset x :=
        inter_subset_inter
          (fun z hz => (G.mem_neighborFinset b z).mpr (hCG ((C.mem_neighborFinset b z).mp hz)))
          (fun z hz => (G.mem_neighborFinset x z).mpr (hCG ((C.mem_neighborFinset x z).mp hz)))
      exact (hcommon2 b x hbx).trans (card_le_card hsub)
    have hdbx_ub : d b x + 1 ≤ G.degree x := by
      have hsub : insert b (G.neighborFinset b ∩ G.neighborFinset x) ⊆ G.neighborFinset x := by
        intro z hz
        rcases mem_insert.mp hz with hzb | hz'
        · rw [hzb]; exact (G.mem_neighborFinset x b).mpr (hCG hbx).symm
        · exact (mem_inter.mp hz').2
      have hbn : b ∉ G.neighborFinset b ∩ G.neighborFinset x := fun h =>
        G.notMem_neighborFinset_self b (mem_inter.mp h).1
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hbn, G.card_neighborFinset_eq_degree] at hc
      exact hc
    change (G.degree x - 1 - d b x - r b x) + ((11 - G.degree x) + (d b x + r b x - 4)) = 6
    by_cases hd4 : d b x ≤ 4
    · simp only [r, hd4, ↓reduceIte]; omega
    · by_cases hd6 : d b x ≤ 6
      · simp only [r, hd4, hd6, ↓reduceIte]; omega
      · simp only [r, hd4, hd6, ↓reduceIte]; omega
  have hsum : (∑ x ∈ L, q b x) + (∑ x ∈ L, w b x) = 18 := by
    rw [← sum_add_distrib]
    calc (∑ x ∈ L, (q b x + w b x)) = ∑ _x ∈ L, 6 := sum_congr rfl hterm
      _ = 18 := by simp [hLc]
  have hJ3 : 3 ≤ J.card := hLc ▸ card_le_card hL
  have hJleG : J.card ≤ G.degree b := by
    simpa [G.card_neighborFinset_eq_degree] using card_le_card hJN
  rw [hdiff] at hgt
  omega

private lemma link_discharge {n : ℕ} (C : SimpleGraph (Fin n))
    (hcommon2 : ∀ a b, C.Adj a b → 2 ≤ (C.neighborFinset a ∩ C.neighborFinset b).card)
    (hsey : 3 * (∑ v : Fin n, C.degree v) ≤
      ∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card)
    (hlocal : ∀ b, ∀ u ∈ C.neighborFinset b,
      4 ≤ (C.neighborFinset b ∩ C.neighborFinset u).card →
      2 * ((C.neighborFinset b ∩ C.neighborFinset u).card - 3) ≤
        ((C.neighborFinset b ∩ C.neighborFinset u).filter
          (fun z => (C.neighborFinset b ∩ C.neighborFinset z).card = 2)).card) :
    ∀ b, ∀ u ∈ C.neighborFinset b,
      ((C.neighborFinset b ∩ C.neighborFinset u).card = 2 →
        ∀ z ∈ C.neighborFinset b ∩ C.neighborFinset u,
          4 ≤ (C.neighborFinset b ∩ C.neighborFinset z).card) ∧
      (4 ≤ (C.neighborFinset b ∩ C.neighborFinset u).card →
        ((C.neighborFinset b ∩ C.neighborFinset u).filter
          (fun z => (C.neighborFinset b ∩ C.neighborFinset z).card = 2)).card =
          2 * ((C.neighborFinset b ∩ C.neighborFinset u).card - 3)) := by
  classical
  let cd (b u : Fin n) := (C.neighborFinset b ∩ C.neighborFinset u).card
  have hcd_eq (b u : Fin n) : ((C.neighborFinset b).filter (C.Adj u)).card = cd b u := by
    congr 1; ext z; simp [SimpleGraph.mem_neighborFinset]
  -- For each b, discharging gives ∑_{u ∈ N_C(b)} cd b u ≤ 3 * C.degree b
  have hper (b : Fin n) :
      let U := C.neighborFinset b
      let Low := U.filter (fun u => cd b u = 2)
      let High := U.filter (fun u => 4 ≤ cd b u)
      (∑ u ∈ High, 2 * (cd b u - 3)) ≤ (∑ u ∈ High, ((C.neighborFinset b ∩ C.neighborFinset u).filter (fun z => cd b z = 2)).card) ∧
      (∑ u ∈ High, ((C.neighborFinset b ∩ C.neighborFinset u).filter (fun z => cd b z = 2)).card) =
        (∑ z ∈ Low, ((C.neighborFinset b ∩ C.neighborFinset z).filter (fun u => 4 ≤ cd b u)).card) ∧
      (∑ z ∈ Low, ((C.neighborFinset b ∩ C.neighborFinset z).filter (fun u => 4 ≤ cd b u)).card) ≤ 2 * Low.card ∧
      (∑ u ∈ U, cd b u) + Low.card = 3 * C.degree b + ∑ u ∈ High, (cd b u - 3) := by
    intro U Low High
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact sum_le_sum fun u hu => hlocal b u (mem_filter.mp hu).1 (mem_filter.mp hu).2
    · have hL : (∑ u ∈ High, ((C.neighborFinset b ∩ C.neighborFinset u).filter (fun z => cd b z = 2)).card) =
          ∑ u ∈ High, ∑ z ∈ Low, if C.Adj u z then (1 : ℕ) else 0 := by
        refine sum_congr rfl fun u _ => ?_
        have hEq : (C.neighborFinset b ∩ C.neighborFinset u).filter (fun z => cd b z = 2) =
            Low.filter (C.Adj u) := by
          ext z; simp only [Low, U, mem_filter, mem_inter, SimpleGraph.mem_neighborFinset]; tauto
        rw [hEq, card_filter]
      have hR : (∑ z ∈ Low, ((C.neighborFinset b ∩ C.neighborFinset z).filter (fun u => 4 ≤ cd b u)).card) =
          ∑ z ∈ Low, ∑ u ∈ High, if C.Adj z u then (1 : ℕ) else 0 := by
        refine sum_congr rfl fun z _ => ?_
        have hEq : (C.neighborFinset b ∩ C.neighborFinset z).filter (fun u => 4 ≤ cd b u) =
            High.filter (C.Adj z) := by
          ext u; simp only [High, U, mem_filter, mem_inter, SimpleGraph.mem_neighborFinset]; tauto
        rw [hEq, card_filter]
      rw [hL, hR, sum_comm]
      refine sum_congr rfl fun z _ => sum_congr rfl fun u _ => by simp [C.adj_comm]
    · calc (∑ z ∈ Low, ((C.neighborFinset b ∩ C.neighborFinset z).filter (fun u => 4 ≤ cd b u)).card)
          ≤ ∑ z ∈ Low, cd b z := sum_le_sum fun z _ => card_le_card (filter_subset _ _)
        _ = ∑ _z ∈ Low, 2 := sum_congr rfl fun z hz => (mem_filter.mp hz).2
        _ = 2 * Low.card := by simp [mul_comm]
    · have hpt (u : Fin n) (hu : u ∈ U) :
          cd b u + (if cd b u = 2 then 1 else 0) = 3 + (if 4 ≤ cd b u then cd b u - 3 else 0) := by
        have h2 : 2 ≤ cd b u := hcommon2 b u ((C.mem_neighborFinset b u).mp hu)
        by_cases hlow : cd b u = 2
        · simp [hlow]
        · by_cases hhi : 4 ≤ cd b u
          · simp [hlow, hhi]; omega
          · simp [hlow, hhi]; omega
      have hsum := sum_congr rfl hpt
      rw [sum_add_distrib, sum_add_distrib] at hsum
      have h1 : (∑ u ∈ U, if cd b u = 2 then (1 : ℕ) else 0) = Low.card := by
        rw [← card_filter]
      have h2 : (∑ _u ∈ U, 3) = 3 * C.degree b := by
        simp [U, C.card_neighborFinset_eq_degree, mul_comm]
      have h3 : (∑ u ∈ U, if 4 ≤ cd b u then cd b u - 3 else 0) = ∑ u ∈ High, (cd b u - 3) := by
        rw [← sum_filter]
      rw [h1, h2, h3] at hsum
      exact hsum
  have hle_b (b : Fin n) : ∑ u ∈ C.neighborFinset b, cd b u ≤ 3 * C.degree b := by
    obtain ⟨h1, h2, h3, h4⟩ := hper b
    rw [← mul_sum] at h1
    omega
  have hsey' : ∑ v : Fin n, 3 * C.degree v ≤ ∑ v : Fin n, ∑ u ∈ C.neighborFinset v, cd v u := by
    rw [← mul_sum]
    calc 3 * ∑ v : Fin n, C.degree v
        ≤ ∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := hsey
      _ = ∑ v : Fin n, ∑ u ∈ C.neighborFinset v, cd v u :=
          sum_congr rfl fun v _ => sum_congr rfl fun u _ => hcd_eq v u
  have heq_b (b : Fin n) : ∑ u ∈ C.neighborFinset b, cd b u = 3 * C.degree b := by
    by_contra hne
    have hlt : ∑ u ∈ C.neighborFinset b, cd b u < 3 * C.degree b := lt_of_le_of_ne (hle_b b) hne
    have htot := sum_lt_sum (fun v _ => hle_b v) ⟨b, mem_univ b, hlt⟩
    omega
  intro b u hu
  obtain ⟨h1, h2, h3, h4⟩ := hper b
  have hmul : ∑ x ∈ (C.neighborFinset b).filter (fun x => 4 ≤ cd b x), 2 * (cd b x - 3) =
      2 * ∑ x ∈ (C.neighborFinset b).filter (fun x => 4 ≤ cd b x), (cd b x - 3) := by rw [← mul_sum]
  have hlow_eq : ∑ x ∈ (C.neighborFinset b).filter (fun x => 4 ≤ cd b x), (cd b x - 3) =
      ((C.neighborFinset b).filter (fun x => cd b x = 2)).card := by
    have := heq_b b; omega
  have heq1 : (∑ x ∈ (C.neighborFinset b).filter (fun x => 4 ≤ cd b x), 2 * (cd b x - 3)) =
      ∑ x ∈ (C.neighborFinset b).filter (fun x => 4 ≤ cd b x),
        ((C.neighborFinset b ∩ C.neighborFinset x).filter (fun z => cd b z = 2)).card := by
    omega
  have heq3 : (∑ z ∈ (C.neighborFinset b).filter (fun z => cd b z = 2),
        ((C.neighborFinset b ∩ C.neighborFinset z).filter (fun x => 4 ≤ cd b x)).card) =
      2 * ((C.neighborFinset b).filter (fun z => cd b z = 2)).card := by
    omega
  constructor
  · intro hu2 z hz
    have huL : u ∈ (C.neighborFinset b).filter (fun x => cd b x = 2) := mem_filter.mpr ⟨hu, hu2⟩
    have hcard_eq : ((C.neighborFinset b ∩ C.neighborFinset u).filter (fun x => 4 ≤ cd b x)).card = 2 := by
      by_contra hne
      have hle_u : ((C.neighborFinset b ∩ C.neighborFinset u).filter (fun x => 4 ≤ cd b x)).card ≤ 2 := by
        calc _ ≤ cd b u := card_le_card (filter_subset _ _)
          _ = 2 := hu2
      have hlt_u : ((C.neighborFinset b ∩ C.neighborFinset u).filter (fun x => 4 ≤ cd b x)).card < 2 :=
        lt_of_le_of_ne hle_u hne
      have hsum_lt := sum_lt_sum (s := (C.neighborFinset b).filter (fun z => cd b z = 2))
        (f := fun z => ((C.neighborFinset b ∩ C.neighborFinset z).filter (fun x => 4 ≤ cd b x)).card)
        (g := fun _ => 2)
        (fun w hw => (card_le_card (filter_subset _ _)).trans_eq (mem_filter.mp hw).2)
        ⟨u, huL, hlt_u⟩
      simp only [sum_const, smul_eq_mul, mul_comm _ 2] at hsum_lt
      omega
    have hEqS : (C.neighborFinset b ∩ C.neighborFinset u).filter (fun x => 4 ≤ cd b x) =
        C.neighborFinset b ∩ C.neighborFinset u :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [hcard_eq]; exact hu2.le)
    have hzF : z ∈ (C.neighborFinset b ∩ C.neighborFinset u).filter (fun x => 4 ≤ cd b x) := by
      rwa [hEqS]
    exact (mem_filter.mp hzF).2
  · intro hu4
    have huH : u ∈ (C.neighborFinset b).filter (fun x => 4 ≤ cd b x) := mem_filter.mpr ⟨hu, hu4⟩
    by_contra hne
    have hle_u := hlocal b u hu hu4
    have hlt_u : 2 * (cd b u - 3) <
        ((C.neighborFinset b ∩ C.neighborFinset u).filter (fun z => cd b z = 2)).card :=
      lt_of_le_of_ne hle_u (Ne.symm hne)
    have hsum_lt := sum_lt_sum (s := (C.neighborFinset b).filter (fun x => 4 ≤ cd b x))
      (f := fun x => 2 * (cd b x - 3))
      (g := fun x => ((C.neighborFinset b ∩ C.neighborFinset x).filter (fun z => cd b z = 2)).card)
      (fun x hx => hlocal b x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
      ⟨u, huH, hlt_u⟩
    omega

private lemma hnofull_ge62 {n : ℕ} (hH1 : H1) (hn : 62 ≤ n) (hH13 : Erdos151.H n = 13)
    (G C : SimpleGraph (Fin n)) (hG4 : G.CliqueFree 4) (hCG : C ≤ G)
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    (hnofull : ∀ v, 0 < C.degree v → G.degree v ≤ 11) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  have hC4 : C.CliqueFree 4 := hG4.anti hCG
  have hdeg8 : ∀ v, 0 < C.degree v → 8 ≤ C.degree v := fun v hv => core_deg_ge_eight hC4 hbad hmin v hv
  have hcommon2 : ∀ a b, C.Adj a b → 2 ≤ (C.neighborFinset a ∩ C.neighborFinset b).card := by
    intro a b hab
    obtain ⟨w, z, hwz, hwa, hwb, hza, hzb⟩ := core_two_common hbad hmin a b hab
    have hsub : ({w, z} : Finset (Fin n)) ⊆ C.neighborFinset a ∩ C.neighborFinset b := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hxw | hxz
      · rw [hxw]; exact mem_inter.mpr ⟨(C.mem_neighborFinset a w).mpr hwa.symm, (C.mem_neighborFinset b w).mpr hwb.symm⟩
      · rw [hxz]; exact mem_inter.mpr ⟨(C.mem_neighborFinset a z).mpr hza.symm, (C.mem_neighborFinset b z).mpr hzb.symm⟩
    simpa [card_pair hwz] using card_le_card hsub
  let d (b x : Fin n) := (G.neighborFinset b ∩ G.neighborFinset x).card
  let r (b x : Fin n) : ℕ := if d b x ≤ 4 then 2 else if d b x ≤ 6 then 1 else 0
  let q (b x : Fin n) := G.degree x - 1 - d b x - r b x
  by_cases hstar : ∃ (b : Fin n) (J L : Finset (Fin n)),
      J ⊆ C.neighborFinset b ∧ L ⊆ J ∧ L.card = 3 ∧
      (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) ∧
      1 + ((G.neighborFinset b) \ (J \ L)).card + (∑ x ∈ L, q b x) ≤ 26
  · obtain ⟨b, J, L, hJ, hL, hLc, hJind, hbud⟩ := hstar
    obtain ⟨Anch, D, I, hAc, hDc, hAD, hcov, htri, hind, hint⟩ :=
      star_budget_certificate G C hG4 hCG hdeg8 hcommon2 b J L hJ hL hLc hJind hbud
    exact extend_from_36 hH1 G hG4 hH13 Anch D I hAc (by omega) hAD hcov htri hind hint
  · exfalso
    have hwbound := no_star_weight_bound G C hCG hnofull hdeg8 hcommon2 hstar
    let w (b x : Fin n) := (11 - G.degree x) + (d b x + r b x - 4)
    have hwbound' : ∀ (b : Fin n) (J L : Finset (Fin n)),
        J ⊆ C.neighborFinset b → L ⊆ J → L.card = 3 →
        (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) →
        J.card + (11 - G.degree b) + (∑ x ∈ L, w b x) ≤ 6 := hwbound
    have hcle (b x : Fin n) : (C.neighborFinset b ∩ C.neighborFinset x).card ≤ d b x :=
      card_le_card (inter_subset_inter
        (fun z hz => (G.mem_neighborFinset b z).mpr (hCG ((C.mem_neighborFinset b z).mp hz)))
        (fun z hz => (G.mem_neighborFinset x z).mpr (hCG ((C.mem_neighborFinset x z).mp hz))))
    have hw_ge1 (b x : Fin n) (h3 : 3 ≤ d b x) : 1 ≤ w b x := by
      change 1 ≤ (11 - G.degree x) + (d b x + r b x - 4)
      by_cases h4 : d b x ≤ 4
      · simp only [r, h4, ↓reduceIte]; omega
      · by_cases h6 : d b x ≤ 6
        · simp only [r, h4, h6, ↓reduceIte]; omega
        · simp only [r, h4, h6, ↓reduceIte]; omega
    have hw_ge2 (b x : Fin n) (h4 : 4 ≤ d b x) : 2 ≤ w b x := by
      change 2 ≤ (11 - G.degree x) + (d b x + r b x - 4)
      by_cases hd4 : d b x ≤ 4
      · simp only [r, hd4, ↓reduceIte]; omega
      · by_cases hd6 : d b x ≤ 6
        · simp only [r, hd4, hd6, ↓reduceIte]; omega
        · simp only [r, hd4, hd6, ↓reduceIte]; omega
    have hind_common (b u : Fin n) (hbu : C.Adj b u) :
        ∀ x ∈ C.neighborFinset b ∩ C.neighborFinset u,
          ∀ y ∈ C.neighborFinset b ∩ C.neighborFinset u, ¬ G.Adj x y := by
      intro x hx y hy hxy
      have hbx := hCG ((C.mem_neighborFinset b x).mp (mem_inter.mp hx).1)
      have hux := hCG ((C.mem_neighborFinset u x).mp (mem_inter.mp hx).2)
      have hby := hCG ((C.mem_neighborFinset b y).mp (mem_inter.mp hy).1)
      have huy := hCG ((C.mem_neighborFinset u y).mp (mem_inter.mp hy).2)
      have hbuG := hCG hbu
      apply hG4 ({b, u, x, y} : Finset (Fin n))
      refine ⟨?_, ?_⟩
      · intro i hi j hj hij
        simp only [mem_coe, mem_insert, mem_singleton] at hi hj
        rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
        all_goals first | exact (hij rfl).elim | exact hbuG | exact hbuG.symm | exact hbx | exact hbx.symm | exact hby | exact hby.symm | exact hux | exact hux.symm | exact huy | exact huy.symm | exact hxy | exact hxy.symm
      · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hxy.ne]
        · simp [hux.ne, huy.ne]
        · simp [hbuG.ne, hbx.ne, hby.ne]
    -- Local discharging hypothesis from hwbound
    have hlocal : ∀ b, ∀ u ∈ C.neighborFinset b,
        4 ≤ (C.neighborFinset b ∩ C.neighborFinset u).card →
        2 * ((C.neighborFinset b ∩ C.neighborFinset u).card - 3) ≤
          ((C.neighborFinset b ∩ C.neighborFinset u).filter
            (fun z => (C.neighborFinset b ∩ C.neighborFinset z).card = 2)).card := by
      intro b u hu h4
      let J := C.neighborFinset b ∩ C.neighborFinset u
      have hJsub : J ⊆ C.neighborFinset b := inter_subset_left
      have hJind := hind_common b u ((C.mem_neighborFinset b u).mp hu)
      let P := J.filter (fun z => 3 ≤ (C.neighborFinset b ∩ C.neighborFinset z).card)
      have hsplit : J.card = (J.filter (fun z => (C.neighborFinset b ∩ C.neighborFinset z).card = 2)).card + P.card := by
        have hdis : Disjoint (J.filter (fun z => (C.neighborFinset b ∩ C.neighborFinset z).card = 2)) P :=
          disjoint_filter.mpr fun _ _ h1 h2 => by omega
        rw [← card_union_of_disjoint hdis]
        congr 1; ext z
        simp only [mem_union, mem_filter, P]
        constructor
        · intro hz
          have h2 := hcommon2 b z ((C.mem_neighborFinset b z).mp (hJsub hz))
          by_cases hEq2 : (C.neighborFinset b ∩ C.neighborFinset z).card = 2
          · exact Or.inl ⟨hz, hEq2⟩
          · exact Or.inr ⟨hz, by omega⟩
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      have hJge4 : 4 ≤ J.card := h4
      -- Bound P.card: J.card + min(3, P.card) ≤ 6!
      have hPbound : J.card + min 3 P.card ≤ 6 := by
        obtain ⟨P0, hP0sub, hP0card⟩ := exists_subset_card_eq (min_le_right 3 P.card)
        have hrem : 3 - min 3 P.card ≤ (J \ P0).card := by
          rw [card_sdiff_of_subset (hP0sub.trans (filter_subset _ _)), hP0card]; omega
        obtain ⟨Q0, hQ0sub, hQ0card⟩ := exists_subset_card_eq hrem
        let L := P0 ∪ Q0
        have hdis : Disjoint P0 Q0 := disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (hQ0sub hx2)).2 hx1
        have hLsub : L ⊆ J := union_subset (hP0sub.trans (filter_subset _ _)) (hQ0sub.trans sdiff_subset)
        have hLcard : L.card = 3 := by rw [card_union_of_disjoint hdis, hP0card, hQ0card]; omega
        have hbd := hwbound' b J L hJsub hLsub hLcard hJind
        have hsum_ge : min 3 P.card ≤ ∑ x ∈ L, w b x := by
          rw [sum_union hdis]
          have hsP : P0.card ≤ ∑ x ∈ P0, w b x := by
            calc P0.card = ∑ _x ∈ P0, 1 := by simp
              _ ≤ ∑ x ∈ P0, w b x := sum_le_sum fun x hx =>
                  hw_ge1 b x ((mem_filter.mp (hP0sub hx)).2.trans (hcle b x))
          omega
        omega
      have hJle6 : J.card ≤ 6 := by omega
      have hPle : P.card ≤ 6 - J.card := by omega
      change 2 * (J.card - 3) ≤ (J.filter (fun z => (C.neighborFinset b ∩ C.neighborFinset z).card = 2)).card
      omega
    have htight := link_discharge C hcommon2 (seymour_global_sum C hbad hmin) hlocal
    -- No edge can have ≥ 4 common neighbors in C
    have hno4 : ∀ b u, C.Adj b u → ¬ 4 ≤ (C.neighborFinset b ∩ C.neighborFinset u).card := by
      intro b u hbu h4
      have h4' : 4 ≤ (C.neighborFinset u ∩ C.neighborFinset b).card := by rwa [inter_comm]
      let S := (C.neighborFinset u ∩ C.neighborFinset b).filter
        (fun z => (C.neighborFinset u ∩ C.neighborFinset z).card = 2)
      have hSc : S.card = 2 * ((C.neighborFinset u ∩ C.neighborFinset b).card - 3) :=
        (htight u b ((C.mem_neighborFinset u b).mpr hbu.symm)).2 h4'
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < S.card)
      have hlarge (z : Fin n) (hz : z ∈ S) :
          z ∈ C.neighborFinset b ∩ C.neighborFinset u ∧ 2 ≤ w b z := by
        obtain ⟨hzC, hz2⟩ := mem_filter.mp hz
        obtain ⟨huz, hbz⟩ := mem_inter.mp hzC
        have hzb : b ∈ C.neighborFinset z ∩ C.neighborFinset u :=
          mem_inter.mpr ⟨(C.mem_neighborFinset z b).mpr ((C.mem_neighborFinset b z).mp hbz).symm,
            (C.mem_neighborFinset u b).mpr hbu.symm⟩
        have hz2' : (C.neighborFinset z ∩ C.neighborFinset u).card = 2 := by rwa [inter_comm]
        have h4zb := (htight z u ((C.mem_neighborFinset z u).mpr ((C.mem_neighborFinset u z).mp huz).symm)).1 hz2' b hzb
        have h4bz : 4 ≤ (C.neighborFinset b ∩ C.neighborFinset z).card := by rwa [inter_comm] at h4zb
        exact ⟨mem_inter.mpr ⟨hbz, huz⟩, hw_ge2 b z (h4bz.trans (hcle b z))⟩
      obtain ⟨hxJ, hxw⟩ := hlarge x hx
      obtain ⟨hyJ, hyw⟩ := hlarge y hy
      let J := C.neighborFinset b ∩ C.neighborFinset u
      have hJge4 : 4 ≤ J.card := h4
      have hsub2 : ({x, y} : Finset (Fin n)) ⊆ J := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (J \ {x, y}).card by
        rw [card_sdiff_of_subset hsub2, card_pair hxy]; omega)
      obtain ⟨htJ, htN⟩ := mem_sdiff.mp ht
      let L : Finset (Fin n) := insert t {x, y}
      have hLsub : L ⊆ J := insert_subset htJ hsub2
      have hLc : L.card = 3 := by rw [card_insert_of_notMem htN, card_pair hxy]
      have hbd := hwbound' b J L inter_subset_left hLsub hLc (hind_common b u hbu)
      have hsumL : ∑ z ∈ L, w b z = w b t + (w b x + w b y) := by
        rw [sum_insert htN, sum_pair hxy]
      rw [hsumL] at hbd
      omega
    -- Hence every edge of C has exactly 3 common neighbors in C
    have hcubic : ∀ b u, C.Adj b u → (C.neighborFinset b ∩ C.neighborFinset u).card = 3 := by
      intro b u hbu
      have h2 := hcommon2 b u hbu
      have hn4 := hno4 b u hbu
      by_contra hne
      have hEq2 : (C.neighborFinset b ∩ C.neighborFinset u).card = 2 := by omega
      obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (C.neighborFinset b ∩ C.neighborFinset u).card)
      have h4z := (htight b u ((C.mem_neighborFinset b u).mpr hbu)).1 hEq2 z hz
      exact hno4 b z ((C.mem_neighborFinset b z).mp (mem_inter.mp hz).1) h4z
    -- Therefore every vertex of C has degree ≤ 8 (else R(3,4) = 9 contradicts hwbound!)
    have hmax8 : ∀ b : Fin n, C.degree b ≤ 8 := by
      intro b
      by_contra! h9
      have htfNb : (G.induce (C.neighborSet b)).CliqueFree 3 := by
        intro t ht
        obtain ⟨u, v, z, huv, huz, hvz, _⟩ := is3Clique_iff.mp ht
        have hbu := hCG u.property
        have hbv := hCG v.property
        have hbz := hCG z.property
        apply hG4 ({b, u.val, v.val, z.val} : Finset (Fin n))
        refine ⟨?_, ?_⟩
        · intro i hi j hj hij
          simp only [mem_coe, mem_insert, mem_singleton] at hi hj
          rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
          all_goals first | exact (hij rfl).elim | exact hbu | exact hbu.symm | exact hbv | exact hbv.symm | exact hbz | exact hbz.symm | exact huv | exact huv.symm | exact huz | exact huz.symm | exact hvz | exact hvz.symm
        · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [Subtype.val_injective.ne hvz.ne]
          · simp [Subtype.val_injective.ne huv.ne, Subtype.val_injective.ne huz.ne]
          · simp [hbu.ne, hbv.ne, hbz.ne]
      have hcard9 : 9 ≤ (univ : Finset (C.neighborSet b)).card := by
        rw [card_univ, C.card_neighborSet_eq_degree]; omega
      obtain ⟨J', _, hJ'c, hJ'i⟩ := indep_four_of_tf_nine (G.induce (C.neighborSet b)) htfNb univ hcard9
      let J := J'.image Subtype.val
      have hJsub : J ⊆ C.neighborFinset b := by
        intro x hx; obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact (C.mem_neighborFinset b u.val).mpr u.property
      have hJc : J.card = 4 := by rw [card_image_of_injective _ Subtype.val_injective, hJ'c]
      have hJind : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := by
        intro x hx y hy hxy
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
        exact hJ'i u hu v hv hxy
      obtain ⟨L, hLsub, hLc⟩ := exists_subset_card_eq (by omega : 3 ≤ J.card)
      have hbd := hwbound' b J L hJsub hLsub hLc hJind
      have hsum3 : 3 ≤ ∑ x ∈ L, w b x := by
        calc 3 = ∑ _x ∈ L, 1 := by simp [hLc]
          _ ≤ ∑ x ∈ L, w b x := sum_le_sum fun x hx =>
              hw_ge1 b x ((hcubic b x ((C.mem_neighborFinset b x).mp (hJsub (hLsub hx)))).ge.trans (hcle b x))
      omega
    exact hbad (hH1.1 n C hC4 hmax8)


/- ### Strengthened pivot-cost bound, mixed-core forcing for n ≥ 63, and discharge of n ≥ 65 -/

private lemma neighborFinset_free {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n)
    (T : Finset (Fin n)) (hT : T ⊆ G.neighborFinset a) :
    ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ T) := by
  intro K hK hKT
  have hcl : G.IsClique (↑(insert a K) : Set (Fin n)) := by
    rw [coe_insert]
    apply hK.1.1.insert
    intro x hx _
    exact (G.mem_neighborFinset a x).mp (hT (hKT hx))
  have haK : a ∈ K := hK.1.2 hcl (subset_insert _ _) (mem_insert_self _ _)
  exact G.notMem_neighborFinset_self a (hT (hKT haK))

private lemma insert_free_of_indep_nonlone {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n)
    (T : Finset (Fin n)) (hT : T ⊆ G.neighborFinset a) (x : Fin n) (hxT : x ∉ T)
    (hind : ∀ u ∈ T.filter (G.Adj x), ∀ v ∈ T.filter (G.Adj x), ¬ G.Adj u v)
    (hnl : ∀ u ∈ T.filter (G.Adj x), ∃ z, G.Adj x z ∧ G.Adj u z) :
    ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ insert x T) := by
  intro K hK hKsub
  by_cases hxK : x ∈ K
  · have hpos : 0 < (K.erase x).card := by rw [card_erase_of_mem hxK]; have := hK.2; omega
    obtain ⟨u, huE⟩ := card_pos.mp hpos
    have huK : u ∈ K := mem_of_mem_erase huE
    have hux : u ≠ x := ne_of_mem_erase huE
    have huT : u ∈ T := (mem_insert.mp (hKsub huK)).resolve_left hux
    have hxu : G.Adj x u := hK.1.1 hxK huK hux.symm
    have huM : u ∈ T.filter (G.Adj x) := mem_filter.mpr ⟨huT, hxu⟩
    by_cases hK3 : 3 ≤ K.card
    · have hpos2 : 0 < ((K.erase x).erase u).card := by
        rw [card_erase_of_mem huE, card_erase_of_mem hxK]; omega
      obtain ⟨v, hvE⟩ := card_pos.mp hpos2
      have hvK : v ∈ K := mem_of_mem_erase (mem_of_mem_erase hvE)
      have hvu : v ≠ u := ne_of_mem_erase hvE
      have hvx : v ≠ x := ne_of_mem_erase (mem_of_mem_erase hvE)
      have hvT : v ∈ T := (mem_insert.mp (hKsub hvK)).resolve_left hvx
      have hvM : v ∈ T.filter (G.Adj x) := mem_filter.mpr ⟨hvT, hK.1.1 hxK hvK hvx.symm⟩
      exact hind u huM v hvM (hK.1.1 huK hvK hvu.symm)
    · have hKeq : K = {x, u} := by
        apply (eq_of_subset_of_card_le _ _).symm
        · intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        · rw [card_pair hux.symm]; omega
      obtain ⟨z, hxz, huz⟩ := hnl u huM
      have hcl : G.IsClique (↑(insert z K) : Set (Fin n)) := by
        rw [coe_insert]
        apply hK.1.1.insert
        intro y hy _
        have : y = x ∨ y = u := by simpa [hKeq] using hy
        exact this.elim (fun h => h ▸ hxz.symm) (fun h => h ▸ huz.symm)
      have hzK : z ∈ K := hK.1.2 hcl (subset_insert _ _) (mem_insert_self _ _)
      have : z = x ∨ z = u := by simpa [hKeq] using hzK
      exact this.elim hxz.ne.symm huz.ne.symm
  · apply neighborFinset_free G a T hT K hK
    intro y hy
    exact (mem_insert.mp (hKsub hy)).resolve_left (fun h => hxK (h ▸ hy))

private lemma pivot_cost_lower_12 {n : ℕ} (G : SimpleGraph (Fin n)) (hG4 : G.CliqueFree 4)
    (hnofree13 : ¬ ∃ B : Finset (Fin n), 13 ≤ B.card ∧
      ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ B))
    (a : Fin n) (ha12 : G.degree a = 12) :
    let S := G.neighborFinset a
    let X := (univ \ S).erase a
    let lone (u x : Fin n) : Prop := G.Adj u x ∧ ¬ ∃ z, G.Adj u z ∧ G.Adj x z
    let cost (x : Fin n) : ℕ := (S.filter (G.Adj x)).card + (S.filter (fun u => lone u x)).card
    4 * X.card ≤ 24 + ∑ x ∈ X, cost x := by
  classical
  intro S X lone cost
  have hScard : S.card = 12 := by simpa [S, G.card_neighborFinset_eq_degree] using ha12
  have haS : a ∉ S := G.notMem_neighborFinset_self a
  have hXnotS : ∀ x ∈ X, x ∉ S := fun x hx => (mem_sdiff.mp (mem_of_mem_erase hx)).2
  have hXnea : ∀ x ∈ X, x ≠ a := fun x hx => ne_of_mem_erase hx
  let FreeAt (u x : Fin n) : Prop :=
    ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ insert x (S.erase u))
  let F (u : Fin n) : Finset (Fin n) := X.filter (FreeAt u)
  -- Every x ∈ F u must be adjacent to u (else insert x S is free of size 13!)
  have hF_adj : ∀ u ∈ S, ∀ x ∈ F u, G.Adj u x := by
    intro u hu x hx
    obtain ⟨hxX, hxFree⟩ := mem_filter.mp hx
    by_contra hnot
    apply hnofree13
    refine ⟨insert x S, by rw [card_insert_of_notMem (hXnotS x hxX), hScard], ?_⟩
    intro K hK hKsub
    by_cases huK : u ∈ K
    · by_cases hxK : x ∈ K
      · exact hnot (hK.1.1 huK hxK (fun h => hXnotS x hxX (h ▸ hu)))
      · apply neighborFinset_free G a S Subset.rfl K hK
        intro y hy
        exact (mem_insert.mp (hKsub hy)).resolve_left (fun h => hxK (h ▸ hy))
    · apply hxFree K hK
      intro y hy
      rcases mem_insert.mp (hKsub hy) with rfl | hyS
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => huK (h ▸ hy), hyS⟩)
  -- Any two distinct vertices in F u must be adjacent (else insert x (insert y (S.erase u)) is free of size 13!)
  have hF_clique : ∀ u ∈ S, ∀ x ∈ F u, ∀ y ∈ F u, x ≠ y → G.Adj x y := by
    intro u hu x hx y hy hxy
    obtain ⟨hxX, hxFree⟩ := mem_filter.mp hx
    obtain ⟨hyX, hyFree⟩ := mem_filter.mp hy
    by_contra hnot
    apply hnofree13
    have hxE : x ∉ S.erase u := fun h => hXnotS x hxX (mem_of_mem_erase h)
    have hyE : y ∉ S.erase u := fun h => hXnotS y hyX (mem_of_mem_erase h)
    have hxins : x ∉ insert y (S.erase u) := by simp [hxy, hxE]
    have hcard13 : (insert x (insert y (S.erase u))).card = 13 := by
      rw [card_insert_of_notMem hxins, card_insert_of_notMem hyE, card_erase_of_mem hu, hScard]
    refine ⟨insert x (insert y (S.erase u)), by omega, ?_⟩
    intro K hK hKsub
    by_cases hxK : x ∈ K
    · have hyK : y ∉ K := fun hyK => hnot (hK.1.1 hxK hyK hxy)
      apply hxFree K hK
      intro z hz
      rcases mem_insert.mp (hKsub hz) with rfl | hz1
      · exact mem_insert_self _ _
      · rcases mem_insert.mp hz1 with rfl | hz2
        · exact (hyK hz).elim
        · exact mem_insert_of_mem hz2
    · apply hyFree K hK
      intro z hz
      exact (mem_insert.mp (hKsub hz)).resolve_left (fun h => hxK (h ▸ hz))
  -- Hence (F u).card ≤ 2
  have hF_le2 : ∀ u ∈ S, (F u).card ≤ 2 := by
    intro u hu
    by_contra! h3
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (by omega : 3 ≤ (F u).card)
    obtain ⟨x, y, z, hxy, hxz, hyz, hTeq⟩ := card_eq_three.mp hTcard
    have hxF : x ∈ F u := hTsub (by rw [hTeq]; simp)
    have hyF : y ∈ F u := hTsub (by rw [hTeq]; simp)
    have hzF : z ∈ F u := hTsub (by rw [hTeq]; simp)
    have hux := hF_adj u hu x hxF
    have huy := hF_adj u hu y hyF
    have huz := hF_adj u hu z hzF
    have hxyA := hF_clique u hu x hxF y hyF hxy
    have hxzA := hF_clique u hu x hxF z hzF hxz
    have hyzA := hF_clique u hu y hyF z hzF hyz
    apply hG4 ({u, x, y, z} : Finset (Fin n))
    refine ⟨?_, ?_⟩
    · intro i hi j hj hij
      simp only [mem_coe, mem_insert, mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
      all_goals first | exact (hij rfl).elim | exact hux | exact hux.symm | exact huy | exact huy.symm | exact huz | exact huz.symm | exact hxyA | exact hxyA.symm | exact hxzA | exact hxzA.symm | exact hyzA | exact hyzA.symm
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hyz]
      · simp [hxy, hxz]
      · simp [hux.ne, huy.ne, huz.ne]
  -- If x ∈ F u has lone u x, then F u = {x}
  have hF_lone_eq : ∀ u ∈ S, ∀ x ∈ F u, lone u x → F u = {x} := by
    intro u hu x hx hlx
    ext y
    simp only [mem_singleton]
    constructor
    · intro hy
      by_contra hyx
      have hxyA := hF_clique u hu x hx y hy (Ne.symm hyx)
      have huyA := hF_adj u hu y hy
      exact hlx.2 ⟨y, huyA, hxyA⟩
    · rintro rfl; exact hx
  -- Charge function ch(u, x)
  let ch (u x : Fin n) : ℕ := if x ∈ F u then (if lone u x then 2 else 1) else 0
  have hrow : ∀ u ∈ S, ∑ x ∈ X, ch u x ≤ 2 := by
    intro u hu
    by_cases hex : ∃ x ∈ F u, lone u x
    · obtain ⟨x, hxF, hlx⟩ := hex
      have hFeq := hF_lone_eq u hu x hxF hlx
      have hsub : ∑ y ∈ X, ch u y = ch u x := by
        refine sum_eq_single x ?_ ?_
        · intro y _ hyx
          have hynF : y ∉ F u := by rw [hFeq, mem_singleton]; exact hyx
          simp only [ch, hynF, ↓reduceIte]
        · intro hxX; exact (hxX (mem_filter.mp hxF).1).elim
      rw [hsub]; simp only [ch, hxF, hlx, ↓reduceIte]; omega
    · push Not at hex
      have hpt : ∀ y ∈ X, ch u y = if y ∈ F u then 1 else 0 := by
        intro y _
        by_cases hyF : y ∈ F u
        · simp only [ch, hyF, hex y hyF, ↓reduceIte]
        · simp only [ch, hyF, ↓reduceIte]
      calc (∑ y ∈ X, ch u y) = ∑ y ∈ X, (if y ∈ F u then (1 : ℕ) else 0) := sum_congr rfl hpt
        _ = (X.filter (· ∈ F u)).card := by rw [card_filter]
        _ = (F u).card := by congr 1; ext y; simp [F]
        _ ≤ 2 := hF_le2 u hu
  have hcol : ∀ x ∈ X, 4 - cost x ≤ ∑ u ∈ S, ch u x := by
    intro x hxX
    let M := S.filter (G.Adj x)
    let Lx := S.filter (fun u => lone u x)
    have hLxsub : Lx ⊆ M := fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).1, (mem_filter.mp hu).2.1.symm⟩
    by_cases hcost4 : 4 ≤ cost x
    · omega
    by_cases hLne : Lx.Nonempty
    · obtain ⟨u, huL⟩ := hLne
      have huS : u ∈ S := (mem_filter.mp huL).1
      have hlu : lone u x := (mem_filter.mp huL).2
      have hMle2 : M.card ≤ 2 := by
        have hLpos : 1 ≤ Lx.card := card_pos.mpr ⟨u, huL⟩
        change ¬ (4 ≤ M.card + Lx.card) at hcost4
        omega
      have hLxle1 : Lx.card = 1 := by
        have hLpos : 1 ≤ Lx.card := card_pos.mpr ⟨u, huL⟩
        have hMgeL : Lx.card ≤ M.card := card_le_card hLxsub
        change ¬ (4 ≤ M.card + Lx.card) at hcost4
        omega
      have hFmem : x ∈ F u := by
        refine mem_filter.mpr ⟨hxX, ?_⟩
        apply insert_free_of_indep_nonlone G a (S.erase u) (erase_subset u S) x
          (fun h => hXnotS x hxX (mem_of_mem_erase h))
        · intro v hv w hw hvw
          have hvM : v ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
          have hwM : w ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩
          have hvu : v ≠ u := ne_of_mem_erase (mem_filter.mp hv).1
          have hwu : w ≠ u := ne_of_mem_erase (mem_filter.mp hw).1
          have hsub3 : ({u, v, w} : Finset (Fin n)) ⊆ M := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hLxsub huL
            · exact hvM
            · exact hwM
          have hc3 : ({u, v, w} : Finset (Fin n)).card = 3 := by
            rw [card_insert_of_notMem, card_pair hvw.ne]
            simp [hvu.symm, hwu.symm]
          have := card_le_card hsub3
          omega
        · intro v hv
          have hvS : v ∈ S := mem_of_mem_erase (mem_filter.mp hv).1
          have hvu : v ≠ u := ne_of_mem_erase (mem_filter.mp hv).1
          have hxv : G.Adj x v := (mem_filter.mp hv).2
          by_contra hno
          have hvL : v ∈ Lx := mem_filter.mpr ⟨hvS, hxv.symm, fun ⟨z, h1, h2⟩ => hno ⟨z, h2, h1⟩⟩
          have hEq := card_le_one_iff.mp (by omega : Lx.card ≤ 1) hvL huL
          exact hvu hEq
      have hsingle : ch u x ≤ ∑ w ∈ S, ch w x :=
        single_le_sum (f := fun w => ch w x) (fun _ _ => Nat.zero_le _) huS
      have hch2 : ch u x = 2 := by simp only [ch, hFmem, hlu, ↓reduceIte]
      have hcost2 : 2 ≤ cost x := by
        have hLpos : 1 ≤ Lx.card := card_pos.mpr ⟨u, huL⟩
        have hMgeL : Lx.card ≤ M.card := card_le_card hLxsub
        change 2 ≤ M.card + Lx.card; omega
      exact (show 4 - cost x ≤ 2 by omega).trans (hch2 ▸ hsingle)
    · rw [not_nonempty_iff_eq_empty] at hLne
      have hnlM : ∀ u ∈ M, ∃ z, G.Adj x z ∧ G.Adj u z := by
        intro u huM
        by_contra hno
        have : u ∈ Lx := mem_filter.mpr ⟨(mem_filter.mp huM).1, (mem_filter.mp huM).2.symm,
          fun ⟨z, h1, h2⟩ => hno ⟨z, h2, h1⟩⟩
        rw [hLne] at this; exact notMem_empty _ this
      have hcost_eq : cost x = M.card := by change M.card + Lx.card = M.card; simp [hLne]
      -- M cannot be independent (else insert x S is a free 13-set!)
      have hex_edge : ∃ u ∈ M, ∃ v ∈ M, G.Adj u v := by
        by_contra! hind
        apply hnofree13
        refine ⟨insert x S, by rw [card_insert_of_notMem (hXnotS x hxX), hScard], ?_⟩
        exact insert_free_of_indep_nonlone G a S Subset.rfl x (hXnotS x hxX) hind hnlM
      obtain ⟨u, huM, v, hvM, huv⟩ := hex_edge
      have huS : u ∈ S := (mem_filter.mp huM).1
      have hvS : v ∈ S := (mem_filter.mp hvM).1
      have hMle3 : M.card ≤ 3 := by omega
      have hMge2 : 2 ≤ M.card := by
        have hsub2 : ({u, v} : Finset (Fin n)) ⊆ M := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        simpa [card_pair huv.ne] using card_le_card hsub2
      by_cases hM2 : M.card = 2
      · have hMeq : M = {u, v} := by
          apply (eq_of_subset_of_card_le _ _).symm
          · intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          · rw [card_pair huv.ne]; omega
        have hFu : x ∈ F u := by
          refine mem_filter.mpr ⟨hxX, ?_⟩
          apply insert_free_of_indep_nonlone G a (S.erase u) (erase_subset u S) x
            (fun h => hXnotS x hxX (mem_of_mem_erase h))
          · intro y hy z hz hyz
            have hyM : y ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
            have hzM : z ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
            have hyu : y ≠ u := ne_of_mem_erase (mem_filter.mp hy).1
            have hzu : z ≠ u := ne_of_mem_erase (mem_filter.mp hz).1
            rw [hMeq] at hyM hzM
            simp only [mem_insert, mem_singleton] at hyM hzM
            have hyv : y = v := hyM.resolve_left hyu
            have hzv : z = v := hzM.resolve_left hzu
            subst hyv; subst hzv; exact G.irrefl hyz
          · intro y hy
            exact hnlM y (mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩)
        have hFv : x ∈ F v := by
          refine mem_filter.mpr ⟨hxX, ?_⟩
          apply insert_free_of_indep_nonlone G a (S.erase v) (erase_subset v S) x
            (fun h => hXnotS x hxX (mem_of_mem_erase h))
          · intro y hy z hz hyz
            have hyM : y ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
            have hzM : z ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
            have hyv : y ≠ v := ne_of_mem_erase (mem_filter.mp hy).1
            have hzv : z ≠ v := ne_of_mem_erase (mem_filter.mp hz).1
            rw [hMeq] at hyM hzM
            simp only [mem_insert, mem_singleton] at hyM hzM
            have hyu : y = u := hyM.resolve_right hyv
            have hzu : z = u := hzM.resolve_right hzv
            subst hyu; subst hzu; exact G.irrefl hyz
          · intro y hy
            exact hnlM y (mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩)
        have hchu : 1 ≤ ch u x := by simp only [ch, hFu, ↓reduceIte]; split_ifs <;> omega
        have hchv : 1 ≤ ch v x := by simp only [ch, hFv, ↓reduceIte]; split_ifs <;> omega
        have hsub2 : ({u, v} : Finset (Fin n)) ⊆ S := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hle := sum_le_sum_of_subset_of_nonneg (f := fun z => ch z x) hsub2 (fun _ _ _ => Nat.zero_le _)
        rw [sum_pair huv.ne] at hle
        omega
      · have hM3 : M.card = 3 := by omega
        have hsub2 : ({u, v} : Finset (Fin n)) ⊆ M := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hc1 : (M \ {u, v}).card = 1 := by
          rw [card_sdiff_of_subset hsub2, card_pair huv.ne, hM3]
        obtain ⟨w, hwEq⟩ := card_eq_one.mp hc1
        have hwMem : w ∈ M \ {u, v} := by rw [hwEq]; exact mem_singleton_self w
        obtain ⟨hwM, hwN⟩ := mem_sdiff.mp hwMem
        have hwu : w ≠ u := fun h => hwN (by simp [h])
        have hwv : w ≠ v := fun h => hwN (by simp [h])
        have hMeq : M = {u, v, w} := by
          apply (eq_of_subset_of_card_le _ _).symm
          · intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          · rw [card_insert_of_notMem, card_pair hwv.symm]; · omega
            · simp [huv.ne, hwu.symm]
        -- Since M ⊆ N_G(x) is triangle-free, ¬ (G.Adj u w ∧ G.Adj v w)
        have hnot_both : ¬ G.Adj v w ∨ ¬ G.Adj u w := by
          by_contra! hboth
          have hxu := (mem_filter.mp huM).2
          have hxv := (mem_filter.mp hvM).2
          have hxw := (mem_filter.mp hwM).2
          apply hG4 ({x, u, v, w} : Finset (Fin n))
          refine ⟨?_, ?_⟩
          · intro i hi j hj hij
            simp only [mem_coe, mem_insert, mem_singleton] at hi hj
            rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
            all_goals first | exact (hij rfl).elim | exact hxu | exact hxu.symm | exact hxv | exact hxv.symm | exact hxw | exact hxw.symm | exact huv | exact huv.symm | exact hboth.1 | exact hboth.1.symm | exact hboth.2 | exact hboth.2.symm
          · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
            · simp [hwv.symm]
            · simp [huv.ne, hwu.symm]
            · simp [hxu.ne, hxv.ne, hxw.ne]
        rcases hnot_both with hnv | hnu
        · have hFu : x ∈ F u := by
            refine mem_filter.mpr ⟨hxX, ?_⟩
            apply insert_free_of_indep_nonlone G a (S.erase u) (erase_subset u S) x
              (fun h => hXnotS x hxX (mem_of_mem_erase h))
            · intro y hy z hz hyz
              have hyM : y ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
              have hzM : z ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
              have hyu : y ≠ u := ne_of_mem_erase (mem_filter.mp hy).1
              have hzu : z ≠ u := ne_of_mem_erase (mem_filter.mp hz).1
              rw [hMeq] at hyM hzM
              simp only [mem_insert, mem_singleton] at hyM hzM
              rcases hyM.resolve_left hyu with rfl | rfl <;> rcases hzM.resolve_left hzu with rfl | rfl
              · exact G.irrefl hyz
              · exact hnv hyz
              · exact hnv hyz.symm
              · exact G.irrefl hyz
            · intro y hy
              exact hnlM y (mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩)
          have hchu : 1 ≤ ch u x := by simp only [ch, hFu, ↓reduceIte]; split_ifs <;> omega
          have hle := single_le_sum (f := fun z => ch z x) (fun _ _ => Nat.zero_le _) huS
          omega
        · have hFv : x ∈ F v := by
            refine mem_filter.mpr ⟨hxX, ?_⟩
            apply insert_free_of_indep_nonlone G a (S.erase v) (erase_subset v S) x
              (fun h => hXnotS x hxX (mem_of_mem_erase h))
            · intro y hy z hz hyz
              have hyM : y ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
              have hzM : z ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
              have hyv : y ≠ v := ne_of_mem_erase (mem_filter.mp hy).1
              have hzv : z ≠ v := ne_of_mem_erase (mem_filter.mp hz).1
              rw [hMeq] at hyM hzM
              simp only [mem_insert, mem_singleton] at hyM hzM
              have hy' : y = u ∨ y = w := by rcases hyM with rfl | rfl | rfl; exact Or.inl rfl; exact (hyv rfl).elim; exact Or.inr rfl
              have hz' : z = u ∨ z = w := by rcases hzM with rfl | rfl | rfl; exact Or.inl rfl; exact (hzv rfl).elim; exact Or.inr rfl
              rcases hy' with rfl | rfl <;> rcases hz' with rfl | rfl
              · exact G.irrefl hyz
              · exact hnu hyz
              · exact hnu hyz.symm
              · exact G.irrefl hyz
            · intro y hy
              exact hnlM y (mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩)
          have hchv : 1 ≤ ch v x := by simp only [ch, hFv, ↓reduceIte]; split_ifs <;> omega
          have hle := single_le_sum (f := fun z => ch z x) (fun _ _ => Nat.zero_le _) hvS
          omega
  -- Double counting sum of ch
  have hdef : ∑ x ∈ X, (4 - cost x) ≤ 24 := by
    calc (∑ x ∈ X, (4 - cost x))
        ≤ ∑ x ∈ X, ∑ u ∈ S, ch u x := sum_le_sum hcol
      _ = ∑ u ∈ S, ∑ x ∈ X, ch u x := sum_comm
      _ ≤ ∑ _u ∈ S, 2 := sum_le_sum hrow
      _ = 24 := by simp [hScard]
  have h4X : 4 * X.card ≤ (∑ x ∈ X, cost x) + ∑ x ∈ X, (4 - cost x) := by
    rw [← sum_add_distrib]
    calc 4 * X.card = ∑ _x ∈ X, 4 := by simp [mul_comm]
      _ ≤ ∑ x ∈ X, (cost x + (4 - cost x)) := sum_le_sum fun x _ => by omega
  omega

private lemma cost_upper_loss13_strong {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
    (hdeg12 : ∀ v, G.degree v ≤ 12)
    (hdeg8 : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
    (hcommon2 : ∀ x y, C.Adj x y → 2 ≤ (C.neighborFinset x ∩ C.neighborFinset y).card)
    (a : Fin n) (ha12 : G.degree a = 12) :
    let S := G.neighborFinset a
    let X := (univ \ S).erase a
    let lone (u x : Fin n) : Prop := G.Adj u x ∧ ¬ ∃ z, G.Adj u z ∧ G.Adj x z
    let cost (x : Fin n) : ℕ := (S.filter (G.Adj x)).card + (S.filter (fun u => lone u x)).card
    (∑ x ∈ X, cost x) +
      (∑ u ∈ S, (S.filter (G.Adj u)).card) +
      7 * C.degree a +
      2 * ((C.neighborFinset a).filter (fun u => G.degree u < 12)).card +
      (∑ u ∈ C.neighborFinset a, (C.degree u - 8)) ≤ 264 := by
  classical
  intro S X lone cost
  have hScard : S.card = 12 := by simpa [S, G.card_neighborFinset_eq_degree] using ha12
  have hNCsub : C.neighborFinset a ⊆ S := fun u hu =>
    (G.mem_neighborFinset a u).mpr (hCG ((C.mem_neighborFinset a u).mp hu))
  -- Swap sum of cost(x) over X into sum over u ∈ S
  have hswap : (∑ x ∈ X, cost x) =
      ∑ u ∈ S, ((X.filter (G.Adj u)).card + (X.filter (lone u)).card) := by
    have h1 : (∑ x ∈ X, (S.filter (G.Adj x)).card) = ∑ u ∈ S, (X.filter (G.Adj u)).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by simp [G.adj_comm]
    have h2 : (∑ x ∈ X, (S.filter (fun u => lone u x)).card) = ∑ u ∈ S, (X.filter (lone u)).card := by
      simp_rw [card_filter]
      exact sum_comm
    calc (∑ x ∈ X, cost x)
        = (∑ x ∈ X, (S.filter (G.Adj x)).card) + (∑ x ∈ X, (S.filter (fun u => lone u x)).card) :=
            sum_add_distrib
      _ = (∑ u ∈ S, (X.filter (G.Adj u)).card) + (∑ u ∈ S, (X.filter (lone u)).card) := by rw [h1, h2]
      _ = _ := sum_add_distrib.symm
  -- Partition of G.neighborFinset u for any u ∈ S: {a}, S ∩ N_G(u), X ∩ N_G(u)
  have hpart_G (u : Fin n) (hu : u ∈ S) :
      1 + (S.filter (G.Adj u)).card + (X.filter (G.Adj u)).card = G.degree u := by
    have hua : G.Adj u a := ((G.mem_neighborFinset a u).mp hu).symm
    have haN : a ∈ G.neighborFinset u := (G.mem_neighborFinset u a).mpr hua
    have hEq : G.neighborFinset u = insert a (S.filter (G.Adj u) ∪ X.filter (G.Adj u)) := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_union, mem_filter, X]
      constructor
      · intro huz
        by_cases hza : z = a
        · exact Or.inl hza
        · by_cases hzS : z ∈ S
          · exact Or.inr (Or.inl ⟨hzS, huz⟩)
          · exact Or.inr (Or.inr ⟨mem_erase.mpr ⟨hza, mem_sdiff.mpr ⟨mem_univ _, hzS⟩⟩, huz⟩)
      · rintro (rfl | ⟨_, huz⟩ | ⟨_, huz⟩)
        · exact hua
        · exact huz
        · exact huz
    have hdisSX : Disjoint (S.filter (G.Adj u)) (X.filter (G.Adj u)) :=
      disjoint_left.mpr fun z hz1 hz2 =>
        (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp hz2).1)).2 (mem_filter.mp hz1).1
    have haNot : a ∉ S.filter (G.Adj u) ∪ X.filter (G.Adj u) := by
      simp [X, G.notMem_neighborFinset_self a, S]
    rw [← G.card_neighborFinset_eq_degree u, hEq, card_insert_of_notMem haNot,
        card_union_of_disjoint hdisSX]
    omega
  -- Pointwise upper bound for every u ∈ S
  let term (u : Fin n) : ℕ :=
    (X.filter (G.Adj u)).card + (X.filter (lone u)).card + (S.filter (G.Adj u)).card +
      if u ∈ C.neighborFinset a then (7 + (if G.degree u < 12 then 2 else 0) + (C.degree u - 8)) else 0
  have hpt : ∀ u ∈ S, term u ≤ 22 := by
    intro u hu
    have hG12 : G.degree u ≤ 12 := hdeg12 u
    have hGp := hpart_G u hu
    have hlone_le_ext : (X.filter (lone u)).card ≤ (X.filter (G.Adj u)).card :=
      card_le_card (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩)
    by_cases huC : u ∈ C.neighborFinset a
    · simp only [term, huC, ↓reduceIte]
      have hCu8 : 8 ≤ C.degree u :=
        hdeg8 u ((C.degree_pos_iff_exists_adj u).mpr ⟨a, ((C.mem_neighborFinset a u).mp huC).symm⟩)
      -- Core neighbors of u in X are NOT lone!
      have hpart_C : 1 + ((C.neighborFinset u).filter (· ∈ S)).card +
          ((C.neighborFinset u).filter (· ∈ X)).card = C.degree u := by
        have huaC : C.Adj u a := ((C.mem_neighborFinset a u).mp huC).symm
        have hEq : C.neighborFinset u =
            insert a ((C.neighborFinset u).filter (· ∈ S) ∪ (C.neighborFinset u).filter (· ∈ X)) := by
          ext z
          simp only [mem_insert, mem_union, mem_filter, X]
          constructor
          · intro hz
            by_cases hza : z = a
            · exact Or.inl hza
            · by_cases hzS : z ∈ S
              · exact Or.inr (Or.inl ⟨hz, hzS⟩)
              · exact Or.inr (Or.inr ⟨hz, mem_erase.mpr ⟨hza, mem_sdiff.mpr ⟨mem_univ _, hzS⟩⟩⟩)
          · rintro (hza | ⟨hz, _⟩ | ⟨hz, _⟩)
            · rw [hza]; exact (C.mem_neighborFinset u a).mpr huaC
            · exact hz
            · exact hz
        have hdis : Disjoint ((C.neighborFinset u).filter (· ∈ S)) ((C.neighborFinset u).filter (· ∈ X)) :=
          disjoint_left.mpr fun z hz1 hz2 =>
            (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp hz2).2)).2 (mem_filter.mp hz1).2
        have haNot : a ∉ (C.neighborFinset u).filter (· ∈ S) ∪ (C.neighborFinset u).filter (· ∈ X) := by
          simp [X, S]
        have hdeg_eq : C.degree u = (insert a ((C.neighborFinset u).filter (· ∈ S) ∪ (C.neighborFinset u).filter (· ∈ X))).card := by
          rw [← C.card_neighborFinset_eq_degree u]
          exact congrArg Finset.card hEq
        rw [card_insert_of_notMem haNot, card_union_of_disjoint hdis] at hdeg_eq
        omega
      have hCS_le : ((C.neighborFinset u).filter (· ∈ S)).card ≤ (S.filter (G.Adj u)).card := by
        apply card_le_card
        intro z hz
        obtain ⟨hzC, hzS⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hzS, hCG ((C.mem_neighborFinset u z).mp hzC)⟩
      have hCX_dis : Disjoint (X.filter (lone u)) ((C.neighborFinset u).filter (· ∈ X)) := by
        refine disjoint_left.mpr fun z hz1 hz2 => ?_
        have hlu := (mem_filter.mp hz1).2
        have huzC := (C.mem_neighborFinset u z).mp (mem_filter.mp hz2).1
        have hpos : 0 < (C.neighborFinset u ∩ C.neighborFinset z).card := by
          have := hcommon2 u z huzC; omega
        obtain ⟨w, hw⟩ := card_pos.mp hpos
        obtain ⟨hwu, hwz⟩ := mem_inter.mp hw
        exact hlu.2 ⟨w, hCG ((C.mem_neighborFinset u w).mp hwu), hCG ((C.mem_neighborFinset z w).mp hwz)⟩
      have hCX_sub : X.filter (lone u) ∪ (C.neighborFinset u).filter (· ∈ X) ⊆ X.filter (G.Adj u) := by
        intro z hz
        rcases mem_union.mp hz with h1 | h2
        · exact mem_filter.mpr ⟨(mem_filter.mp h1).1, (mem_filter.mp h1).2.1⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp h2).2, hCG ((C.mem_neighborFinset u z).mp (mem_filter.mp h2).1)⟩
      have hlone_bound : (X.filter (lone u)).card + ((C.neighborFinset u).filter (· ∈ X)).card ≤
          (X.filter (G.Adj u)).card := by
        rw [← card_union_of_disjoint hCX_dis]
        exact card_le_card hCX_sub
      split_ifs <;> omega
    · simp only [term, huC, ↓reduceIte]
      omega
  -- Sum term(u) over S
  have hsum_le : ∑ u ∈ S, term u ≤ 264 := by
    calc (∑ u ∈ S, term u) ≤ ∑ _u ∈ S, 22 := sum_le_sum hpt
      _ = 264 := by simp [hScard]
  have hsum_eq : (∑ u ∈ S, term u) =
      (∑ x ∈ X, cost x) +
      (∑ u ∈ S, (S.filter (G.Adj u)).card) +
      7 * C.degree a +
      2 * ((C.neighborFinset a).filter (fun u => G.degree u < 12)).card +
      (∑ u ∈ C.neighborFinset a, (C.degree u - 8)) := by
    have hsplit : (∑ u ∈ S, term u) =
        (∑ u ∈ S, ((X.filter (G.Adj u)).card + (X.filter (lone u)).card)) +
        (∑ u ∈ S, (S.filter (G.Adj u)).card) +
        (∑ u ∈ S, if u ∈ C.neighborFinset a then
          (7 + (if G.degree u < 12 then 2 else 0) + (C.degree u - 8)) else 0) := by
      simp only [term, sum_add_distrib]
    rw [hsplit, ← hswap]
    have hlast : (∑ u ∈ S, if u ∈ C.neighborFinset a then
          (7 + (if G.degree u < 12 then 2 else 0) + (C.degree u - 8)) else 0) =
        7 * C.degree a +
        2 * ((C.neighborFinset a).filter (fun u => G.degree u < 12)).card +
        (∑ u ∈ C.neighborFinset a, (C.degree u - 8)) := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hNCsub]
      rw [sum_add_distrib, sum_add_distrib]
      have h1 : (∑ _u ∈ C.neighborFinset a, 7) = 7 * C.degree a := by
        simp [C.card_neighborFinset_eq_degree, mul_comm]
      have h2 : (∑ u ∈ C.neighborFinset a, if G.degree u < 12 then 2 else 0) =
          2 * ((C.neighborFinset a).filter (fun u => G.degree u < 12)).card := by
        rw [← sum_filter]; simp [mul_comm]
      rw [h1, h2]
    rw [hlast]
    omega
  omega

private lemma full_vertex_profile {n : ℕ} (G C : SimpleGraph (Fin n)) (hG4 : G.CliqueFree 4)
    (hCG : C ≤ G) (hdeg12 : ∀ v, G.degree v ≤ 12)
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    (hnofree13 : ¬ ∃ B : Finset (Fin n), 13 ≤ B.card ∧
      ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ B))
    (hn : 62 ≤ n) (a : Fin n) (haC : 0 < C.degree a) (ha12 : G.degree a = 12) :
    (∑ u ∈ G.neighborFinset a, ((G.neighborFinset a).filter (G.Adj u)).card) +
      7 * C.degree a +
      2 * ((C.neighborFinset a).filter (fun u => G.degree u < 12)).card +
      (∑ u ∈ C.neighborFinset a, (C.degree u - 8)) ≤ 340 - 4 * n ∧
    C.degree a ≤ 10 ∧ (63 ≤ n → C.degree a ≤ 9) ∧ (65 ≤ n → C.degree a = 8) := by
  classical
  have hC4 : C.CliqueFree 4 := hG4.anti hCG
  have hdeg8 : ∀ v, 0 < C.degree v → 8 ≤ C.degree v := fun v hv => core_deg_ge_eight hC4 hbad hmin v hv
  have hcommon2 : ∀ x y, C.Adj x y → 2 ≤ (C.neighborFinset x ∩ C.neighborFinset y).card := by
    intro x y hxy
    obtain ⟨w, z, hwz, hwx, hwy, hzx, hzy⟩ := core_two_common hbad hmin x y hxy
    have hsub : ({w, z} : Finset (Fin n)) ⊆ C.neighborFinset x ∩ C.neighborFinset y := by
      intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with htw | htz
      · rw [htw]; exact mem_inter.mpr ⟨(C.mem_neighborFinset x w).mpr hwx.symm, (C.mem_neighborFinset y w).mpr hwy.symm⟩
      · rw [htz]; exact mem_inter.mpr ⟨(C.mem_neighborFinset x z).mpr hzx.symm, (C.mem_neighborFinset y z).mpr hzy.symm⟩
    simpa [card_pair hwz] using card_le_card hsub
  have hlow := pivot_cost_lower_12 G hG4 hnofree13 a ha12
  have hup := cost_upper_loss13_strong G C hCG hdeg12 hdeg8 hcommon2 a ha12
  dsimp only at hlow hup
  have hXcard : ((univ \ G.neighborFinset a).erase a).card = n - 13 := by
    have haU : a ∈ univ \ G.neighborFinset a := mem_sdiff.mpr ⟨mem_univ _, G.notMem_neighborFinset_self a⟩
    rw [card_erase_of_mem haU, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        G.card_neighborFinset_eq_degree, ha12]
    omega
  rw [hXcard] at hlow
  have hmain : (∑ u ∈ G.neighborFinset a, ((G.neighborFinset a).filter (G.Adj u)).card) +
      7 * C.degree a +
      2 * ((C.neighborFinset a).filter (fun u => G.degree u < 12)).card +
      (∑ u ∈ C.neighborFinset a, (C.degree u - 8)) + 4 * n ≤ 340 := by
    omega
  have htri20 : 20 ≤ ∑ u ∈ G.neighborFinset a, ((G.neighborFinset a).filter (G.Adj u)).card := by
    have hsub : C.neighborFinset a ⊆ G.neighborFinset a := fun u hu =>
      (G.mem_neighborFinset a u).mpr (hCG ((C.mem_neighborFinset a u).mp hu))
    calc 20 ≤ ∑ u ∈ C.neighborFinset a, ((C.neighborFinset a).filter (C.Adj u)).card :=
            core_tri_ge_ten hC4 hbad hmin a haC
      _ ≤ ∑ u ∈ C.neighborFinset a, ((G.neighborFinset a).filter (G.Adj u)).card :=
            sum_le_sum fun u _ => card_le_card (fun z hz =>
              mem_filter.mpr ⟨hsub (mem_filter.mp hz).1, hCG (mem_filter.mp hz).2⟩)
      _ ≤ ∑ u ∈ G.neighborFinset a, ((G.neighborFinset a).filter (G.Adj u)).card :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have ha8 : 8 ≤ C.degree a := hdeg8 a haC
  refine ⟨by omega, by omega, fun h63 => by omega, fun h65 => by omega⟩

private lemma all_full_ge63_impossible {n : ℕ} (hH1 : H1) (hn63 : 63 ≤ n)
    (G C : SimpleGraph (Fin n)) (hG4 : G.CliqueFree 4) (hCG : C ≤ G)
    (hdeg12 : ∀ v, G.degree v ≤ 12)
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    (hnofree13 : ¬ ∃ B : Finset (Fin n), 13 ≤ B.card ∧
      ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ B))
    (hall : ∀ v, 0 < C.degree v → G.degree v = 12) : False := by
  classical
  have hC4 : C.CliqueFree 4 := hG4.anti hCG
  have htri_le : ∀ v : Fin n,
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) ≤ 3 * C.degree v := by
    intro v
    by_cases hv : 0 < C.degree v
    · have hv8 := core_deg_ge_eight hC4 hbad hmin v hv
      have hprof := full_vertex_profile G C hG4 hCG hdeg12 hbad hmin hnofree13 (by omega) v hv (hall v hv)
      have hv9 : C.degree v ≤ 9 := hprof.2.2.1 hn63
      by_cases hEq8 : C.degree v = 8
      · have h24 := core_deg8_le_twelve_tri hC4 hbad hmin v hEq8
        omega
      · have hEq9 : C.degree v = 9 := by omega
        have hsub : C.neighborFinset v ⊆ G.neighborFinset v := fun u hu =>
          (G.mem_neighborFinset v u).mpr (hCG ((C.mem_neighborFinset v u).mp hu))
        have hCleG : (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) ≤
            ∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter (G.Adj u)).card :=
          (sum_le_sum fun u _ => card_le_card (fun z hz =>
            mem_filter.mpr ⟨hsub (mem_filter.mp hz).1, hCG (mem_filter.mp hz).2⟩)).trans
            (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
        have hb := hprof.1
        omega
    · have hv0 : C.degree v = 0 := by omega
      have hne : C.neighborFinset v = ∅ := card_eq_zero.mp (by rw [C.card_neighborFinset_eq_degree, hv0])
      simp [hne, hv0]
  have hmax8 : ∀ v : Fin n, C.degree v ≤ 8 := by
    intro v
    by_contra! h9
    have hv : 0 < C.degree v := by omega
    have hprof := full_vertex_profile G C hG4 hCG hdeg12 hbad hmin hnofree13 (by omega) v hv (hall v hv)
    have hEq9 : C.degree v = 9 := by have := hprof.2.2.1 hn63; omega
    have hsub : C.neighborFinset v ⊆ G.neighborFinset v := fun u hu =>
      (G.mem_neighborFinset v u).mpr (hCG ((C.mem_neighborFinset v u).mp hu))
    have hCleG : (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) ≤
        ∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter (G.Adj u)).card :=
      (sum_le_sum fun u _ => card_le_card (fun z hz =>
        mem_filter.mpr ⟨hsub (mem_filter.mp hz).1, hCG (mem_filter.mp hz).2⟩)).trans
        (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
    have hlt_v : (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) < 3 * C.degree v := by
      have hb := hprof.1; omega
    have hsum_lt := sum_lt_sum (fun x _ => htri_le x) ⟨v, mem_univ v, hlt_v⟩
    have hsey := seymour_global_sum C hbad hmin
    rw [mul_sum] at hsey
    omega
  exact hbad (hH1.1 n C hC4 hmax8)

private lemma sel_card_identity {n : ℕ} (C : SimpleGraph (Fin n)) (B : Finset (Fin n)) :
    2 * (C.edgeFinset.filter (fun e => ∃ a ∈ B, a ∈ e)).card =
      (∑ a ∈ B, C.degree a) + ∑ a ∈ B, ((C.neighborFinset a).filter (· ∉ B)).card := by
  classical
  let Sel := C.edgeFinset.filter (fun e => ∃ a ∈ B, a ∈ e)
  let Ua (a : Fin n) : Finset (Fin n) := (C.neighborFinset a).filter (· ∉ B)
  let E_dir := B.biUnion fun a => (C.neighborFinset a).image (fun u => (a, u))
  let E_cross := B.biUnion fun a => (Ua a).image (fun u => (a, u))
  have hEcard : E_dir.card = ∑ a ∈ B, C.degree a := by
    rw [card_biUnion]
    · refine sum_congr rfl fun a _ => ?_
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), C.card_neighborFinset_eq_degree]
    · intro a _ b _ hab
      refine disjoint_left.mpr fun p hp1 hp2 => ?_
      obtain ⟨_, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨_, _, hEq⟩ := mem_image.mp hp2
      exact hab (Prod.mk.inj hEq).1.symm
  have hCcard : E_cross.card = ∑ a ∈ B, (Ua a).card := by
    rw [card_biUnion]
    · refine sum_congr rfl fun a _ => card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro a _ b _ hab
      refine disjoint_left.mpr fun p hp1 hp2 => ?_
      obtain ⟨_, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨_, _, hEq⟩ := mem_image.mp hp2
      exact hab (Prod.mk.inj hEq).1.symm
  have hmemE (u v : Fin n) : (u, v) ∈ E_dir ↔ u ∈ B ∧ C.Adj u v := by
    simp only [E_dir, mem_biUnion, mem_image, SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨a, ha, w, hw, rfl, rfl⟩; exact ⟨ha, hw⟩
    · rintro ⟨hu, huv⟩; exact ⟨u, hu, v, huv, rfl, rfl⟩
  have hmemC (u v : Fin n) : (u, v) ∈ E_cross ↔ u ∈ B ∧ v ∉ B ∧ C.Adj u v := by
    simp only [E_cross, Ua, mem_biUnion, mem_image, mem_filter, SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨a, ha, w, ⟨hw, hwn⟩, rfl, rfl⟩; exact ⟨ha, hwn, hw⟩
    · rintro ⟨hu, hvn, huv⟩; exact ⟨u, hu, v, ⟨huv, hvn⟩, rfl, rfl⟩
  have hmapE : ∀ p ∈ E_dir, s(p.1, p.2) ∈ Sel := fun p hp => by
    obtain ⟨h1, h2⟩ := (hmemE p.1 p.2).mp hp
    exact mem_filter.mpr ⟨C.mem_edgeFinset.mpr h2, ⟨p.1, h1, by simp⟩⟩
  have hmapC : ∀ p ∈ E_cross, s(p.1, p.2) ∈ Sel := fun p hp => by
    obtain ⟨h1, _, h2⟩ := (hmemC p.1 p.2).mp hp
    exact mem_filter.mpr ⟨C.mem_edgeFinset.mpr h2, ⟨p.1, h1, by simp⟩⟩
  have hfib : ∀ e ∈ Sel,
      (E_dir.filter (fun p => s(p.1, p.2) = e)).card +
      (E_cross.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
    intro e he
    obtain ⟨heC, a0, ha0B, ha0e⟩ := mem_filter.mp he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxyC : C.Adj x y := C.mem_edgeFinset.mp heC
      have hxy : x ≠ y := hxyC.ne
      by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B
      · have hE : E_dir.filter (fun p => s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
          ext ⟨u, v⟩
          simp only [mem_filter, hmemE, mem_insert, mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          constructor
          · rintro ⟨_, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩; exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨hxB, hxyC⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨hyB, hxyC.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        have hCr : E_cross.filter (fun p => s(p.1, p.2) = s(x, y)) = ∅ := by
          ext ⟨u, v⟩
          simp only [mem_filter, hmemC, notMem_empty, iff_false, not_and, Sym2.eq_iff]
          rintro ⟨_, hvn, _⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hvn hyB
          · exact hvn hxB
        rw [hE, hCr, card_pair (fun h => hxy (Prod.mk.inj h).1), card_empty]
      · have hE : E_dir.filter (fun p => s(p.1, p.2) = s(x, y)) = {(x, y)} := by
          ext ⟨u, v⟩
          simp only [mem_filter, hmemE, mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          constructor
          · rintro ⟨⟨huB, _⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩; exact ⟨rfl, rfl⟩; exact (hyB huB).elim
          · rintro ⟨rfl, rfl⟩; exact ⟨⟨hxB, hxyC⟩, Or.inl ⟨rfl, rfl⟩⟩
        have hCr : E_cross.filter (fun p => s(p.1, p.2) = s(x, y)) = {(x, y)} := by
          ext ⟨u, v⟩
          simp only [mem_filter, hmemC, mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          constructor
          · rintro ⟨⟨huB, _, _⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩; exact ⟨rfl, rfl⟩; exact (hyB huB).elim
          · rintro ⟨rfl, rfl⟩; exact ⟨⟨hxB, hyB, hxyC⟩, Or.inl ⟨rfl, rfl⟩⟩
        rw [hE, hCr, card_singleton]
      · have hE : E_dir.filter (fun p => s(p.1, p.2) = s(x, y)) = {(y, x)} := by
          ext ⟨u, v⟩
          simp only [mem_filter, hmemE, mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          constructor
          · rintro ⟨⟨huB, _⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩; exact (hxB huB).elim; exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨⟨hyB, hxyC.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        have hCr : E_cross.filter (fun p => s(p.1, p.2) = s(x, y)) = {(y, x)} := by
          ext ⟨u, v⟩
          simp only [mem_filter, hmemC, mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          constructor
          · rintro ⟨⟨huB, _, _⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩; exact (hxB huB).elim; exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨⟨hyB, hxB, hxyC.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hE, hCr, card_singleton]
      · exfalso
        rcases Sym2.mem_iff.mp ha0e with rfl | rfl
        · exact hxB ha0B
        · exact hyB ha0B
  calc 2 * Sel.card = ∑ _e ∈ Sel, 2 := by simp [mul_comm]
    _ = ∑ e ∈ Sel, ((E_dir.filter (fun p => s(p.1, p.2) = e)).card +
          (E_cross.filter (fun p => s(p.1, p.2) = e)).card) := (sum_congr rfl hfib).symm
    _ = E_dir.card + E_cross.card := by
          rw [sum_add_distrib, ← card_eq_sum_card_fiberwise hmapE, ← card_eq_sum_card_fiberwise hmapC]
    _ = (∑ a ∈ B, C.degree a) + ∑ a ∈ B, (Ua a).card := by rw [hEcard, hCcard]

private lemma hit_card_identity {n : ℕ} (C : SimpleGraph (Fin n)) (B : Finset (Fin n)) :
    let Ua (a : Fin n) := (C.neighborFinset a).filter (· ∉ B)
    6 * ((C.cliqueFinset 3).filter (fun t => ¬ Disjoint t B)).card =
      ∑ a ∈ B, ((∑ u ∈ C.neighborFinset a, ((C.neighborFinset a).filter (C.Adj u)).card) +
        (∑ u ∈ Ua a, ((C.neighborFinset a).filter (C.Adj u)).card) +
        (∑ u ∈ Ua a, ((Ua a).filter (C.Adj u)).card)) := by
  classical
  intro Ua
  let Hit := (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t B)
  let T1 := B.biUnion fun a => (C.neighborFinset a).biUnion fun u =>
    ((C.neighborFinset a).filter (C.Adj u)).image (fun w => (a, u, w))
  let T2 := B.biUnion fun a => (Ua a).biUnion fun u =>
    ((C.neighborFinset a).filter (C.Adj u)).image (fun w => (a, u, w))
  let T3 := B.biUnion fun a => (Ua a).biUnion fun u =>
    ((Ua a).filter (C.Adj u)).image (fun w => (a, u, w))
  have hcard_triple (P : Fin n → Finset (Fin n)) (Q : Fin n → Fin n → Finset (Fin n)) :
      (B.biUnion fun a => (P a).biUnion fun u => (Q a u).image (fun w => (a, u, w))).card =
      ∑ a ∈ B, ∑ u ∈ P a, (Q a u).card := by
    rw [card_biUnion]
    · refine sum_congr rfl fun a _ => ?_
      rw [card_biUnion]
      · refine sum_congr rfl fun u _ =>
          card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)
      · intro u _ v _ huv
        refine disjoint_left.mpr fun p hp1 hp2 => ?_
        obtain ⟨_, _, rfl⟩ := mem_image.mp hp1
        obtain ⟨_, _, hEq⟩ := mem_image.mp hp2
        exact huv (Prod.mk.inj (Prod.mk.inj hEq).2).1.symm
    · intro a _ b _ hab
      refine disjoint_left.mpr fun p hp1 hp2 => ?_
      obtain ⟨_, _, h1⟩ := mem_biUnion.mp hp1
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1
      obtain ⟨_, _, h2⟩ := mem_biUnion.mp hp2
      obtain ⟨_, _, hEq⟩ := mem_image.mp h2
      exact hab (Prod.mk.inj hEq).1.symm
  have hT1c : T1.card = ∑ a ∈ B, ∑ u ∈ C.neighborFinset a, ((C.neighborFinset a).filter (C.Adj u)).card :=
    hcard_triple _ _
  have hT2c : T2.card = ∑ a ∈ B, ∑ u ∈ Ua a, ((C.neighborFinset a).filter (C.Adj u)).card :=
    hcard_triple _ _
  have hT3c : T3.card = ∑ a ∈ B, ∑ u ∈ Ua a, ((Ua a).filter (C.Adj u)).card :=
    hcard_triple _ _
  let fTri (p : Fin n × Fin n × Fin n) : Finset (Fin n) := {p.1, p.2.1, p.2.2}
  have hmemT1 : ∀ p : Fin n × Fin n × Fin n, p ∈ T1 ↔
      p.1 ∈ B ∧ C.Adj p.1 p.2.1 ∧ C.Adj p.1 p.2.2 ∧ C.Adj p.2.1 p.2.2 := by
    rintro ⟨a, u, w⟩
    simp only [T1, mem_biUnion, mem_image, mem_filter, SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨a', ha', u', hu', w', ⟨hw', huw'⟩, rfl, rfl, rfl⟩; exact ⟨ha', hu', hw', huw'⟩
    · rintro ⟨ha, hu, hw, huw⟩; exact ⟨a, ha, u, hu, w, ⟨hw, huw⟩, rfl, rfl, rfl⟩
  have hmemT2 : ∀ p : Fin n × Fin n × Fin n, p ∈ T2 ↔
      p.1 ∈ B ∧ p.2.1 ∉ B ∧ C.Adj p.1 p.2.1 ∧ C.Adj p.1 p.2.2 ∧ C.Adj p.2.1 p.2.2 := by
    rintro ⟨a, u, w⟩
    simp only [T2, Ua, mem_biUnion, mem_image, mem_filter, SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨a', ha', u', ⟨hu', hun⟩, w', ⟨hw', huw'⟩, rfl, rfl, rfl⟩; exact ⟨ha', hun, hu', hw', huw'⟩
    · rintro ⟨ha, hun, hu, hw, huw⟩; exact ⟨a, ha, u, ⟨hu, hun⟩, w, ⟨hw, huw⟩, rfl, rfl, rfl⟩
  have hmemT3 : ∀ p : Fin n × Fin n × Fin n, p ∈ T3 ↔
      p.1 ∈ B ∧ p.2.1 ∉ B ∧ p.2.2 ∉ B ∧ C.Adj p.1 p.2.1 ∧ C.Adj p.1 p.2.2 ∧ C.Adj p.2.1 p.2.2 := by
    rintro ⟨a, u, w⟩
    simp only [T3, Ua, mem_biUnion, mem_image, mem_filter, SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨a', ha', u', ⟨hu', hun⟩, w', ⟨⟨hw', hwn⟩, huw'⟩, rfl, rfl, rfl⟩; exact ⟨ha', hun, hwn, hu', hw', huw'⟩
    · rintro ⟨ha, hun, hwn, hu, hw, huw⟩; exact ⟨a, ha, u, ⟨hu, hun⟩, w, ⟨⟨hw, hwn⟩, huw⟩, rfl, rfl, rfl⟩
  have hmap1 : ∀ p ∈ T1, fTri p ∈ Hit := fun p hp => by
    obtain ⟨ha, hu, hw, huw⟩ := (hmemT1 p).mp hp
    exact mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨hu, hw, huw⟩),
      not_disjoint_iff.mpr ⟨p.1, by simp [fTri], ha⟩⟩
  have hmap2 : ∀ p ∈ T2, fTri p ∈ Hit := fun p hp => by
    obtain ⟨ha, _, hu, hw, huw⟩ := (hmemT2 p).mp hp
    exact mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨hu, hw, huw⟩),
      not_disjoint_iff.mpr ⟨p.1, by simp [fTri], ha⟩⟩
  have hmap3 : ∀ p ∈ T3, fTri p ∈ Hit := fun p hp => by
    obtain ⟨ha, _, _, hu, hw, huw⟩ := (hmemT3 p).mp hp
    exact mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨hu, hw, huw⟩),
      not_disjoint_iff.mpr ⟨p.1, by simp [fTri], ha⟩⟩
  have hfib : ∀ t ∈ Hit,
      (T1.filter (fun p => fTri p = t)).card +
      (T2.filter (fun p => fTri p = t)).card +
      (T3.filter (fun p => fTri p = t)).card = 6 := by
    intro t ht
    obtain ⟨htC, hnotd⟩ := mem_filter.mp ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp (C.mem_cliqueFinset_iff.mp htC)
    let Perms : Finset (Fin n × Fin n × Fin n) :=
      {(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)}
    have hT1f : T1.filter (fun p => fTri p = {x, y, z}) = Perms.filter (fun p => p.1 ∈ B) := by
      ext ⟨a, u, w⟩
      simp only [mem_filter, hmemT1, Perms, fTri, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hau, haw, huw⟩, hEq⟩
        refine ⟨?_, ha⟩
        have haM : a ∈ ({x, y, z} : Finset (Fin n)) := by rw [← hEq]; simp
        have huM : u ∈ ({x, y, z} : Finset (Fin n)) := by rw [← hEq]; simp
        have hwM : w ∈ ({x, y, z} : Finset (Fin n)) := by rw [← hEq]; simp
        simp only [mem_insert, mem_singleton] at haM huM hwM
        have h1 : a ≠ u := hau.ne
        have h2 : a ≠ w := haw.ne
        have h3 : u ≠ w := huw.ne
        rcases haM with rfl | rfl | rfl <;> rcases huM with rfl | rfl | rfl <;> rcases hwM with rfl | rfl | rfl <;> first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact Or.inl ⟨rfl, rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩) | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
      · rintro ⟨hP, ha⟩
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨⟨ha, hxy, hxz, hyz⟩, rfl⟩
        · exact ⟨⟨ha, hxz, hxy, hyz.symm⟩, by ext q; simp [or_comm]⟩
        · exact ⟨⟨ha, hxy.symm, hyz, hxz⟩, by ext q; simp [or_left_comm]⟩
        · exact ⟨⟨ha, hyz, hxy.symm, hxz.symm⟩, by ext q; simp [or_comm, or_left_comm]⟩
        · exact ⟨⟨ha, hxz.symm, hyz.symm, hxy⟩, by ext q; simp [or_comm, or_left_comm]⟩
        · exact ⟨⟨ha, hyz.symm, hxz.symm, hxy.symm⟩, by ext q; simp [or_comm, or_left_comm]⟩
    have hT2f : T2.filter (fun p => fTri p = {x, y, z}) = Perms.filter (fun p => p.1 ∈ B ∧ p.2.1 ∉ B) := by
      ext ⟨a, u, w⟩
      have h := congrArg (fun S => (a, u, w) ∈ S) hT1f
      simp only [mem_filter, hmemT1, hmemT2] at h ⊢
      tauto
    have hT3f : T3.filter (fun p => fTri p = {x, y, z}) = Perms.filter (fun p => p.1 ∈ B ∧ p.2.1 ∉ B ∧ p.2.2 ∉ B) := by
      ext ⟨a, u, w⟩
      have h := congrArg (fun S => (a, u, w) ∈ S) hT1f
      simp only [mem_filter, hmemT1, hmemT3] at h ⊢
      tauto
    rw [hT1f, hT2f, hT3f]
    have hne1 : (x, y, z) ∉ ({(x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)} : Finset _) := by
      simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hyz.ne h.2.1, fun h => hxy.ne h.1, fun h => hxy.ne h.1, fun h => hxz.ne h.1, fun h => hxz.ne h.1⟩
    have hne2 : (x, z, y) ∉ ({(y, x, z), (y, z, x), (z, x, y), (z, y, x)} : Finset _) := by
      simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hxy.ne h.1, fun h => hxy.ne h.1, fun h => hxz.ne h.1, fun h => hxz.ne h.1⟩
    have hne3 : (y, x, z) ∉ ({(y, z, x), (z, x, y), (z, y, x)} : Finset _) := by
      simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hxz.ne h.2.1, fun h => hyz.ne h.1, fun h => hyz.ne h.1⟩
    have hne4 : (y, z, x) ∉ ({(z, x, y), (z, y, x)} : Finset _) := by
      simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hyz.ne h.1, fun h => hyz.ne h.1⟩
    have hne5 : (z, x, y) ≠ (z, y, x) := fun h => hxy.ne (Prod.mk.inj (Prod.mk.inj h).2).1
    have hsum_ind (P : Fin n × Fin n × Fin n → Prop) [DecidablePred P] :
        (Perms.filter P).card =
          (if P (x, y, z) then 1 else 0) + (if P (x, z, y) then 1 else 0) +
          (if P (y, x, z) then 1 else 0) + (if P (y, z, x) then 1 else 0) +
          (if P (z, x, y) then 1 else 0) + (if P (z, y, x) then 1 else 0) := by
      rw [card_filter]
      simp only [Perms, sum_insert hne1, sum_insert hne2, sum_insert hne3, sum_insert hne4, sum_pair hne5]
      omega
    rw [hsum_ind, hsum_ind, hsum_ind]
    by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B <;> by_cases hzB : z ∈ B
    · simp only [hxB, hyB, hzB, and_self, and_false, not_true_eq_false, ↓reduceIte]
    · simp only [hxB, hyB, hzB, and_self, and_true, and_false, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    · simp only [hxB, hyB, hzB, and_self, and_true, and_false, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    · simp only [hxB, hyB, hzB, and_self, and_true, and_false, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    · simp only [hxB, hyB, hzB, and_self, and_true, and_false, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    · simp only [hxB, hyB, hzB, and_self, and_true, and_false, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    · simp only [hxB, hyB, hzB, and_self, and_true, and_false, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    · exfalso
      obtain ⟨q, hqt, hqB⟩ := not_disjoint_iff.mp hnotd
      simp only [mem_insert, mem_singleton] at hqt
      rcases hqt with rfl | rfl | rfl <;> contradiction
  calc 6 * Hit.card = ∑ _t ∈ Hit, 6 := by simp [mul_comm]
    _ = ∑ t ∈ Hit, ((T1.filter (fun p => fTri p = t)).card +
          (T2.filter (fun p => fTri p = t)).card +
          (T3.filter (fun p => fTri p = t)).card) := (sum_congr rfl hfib).symm
    _ = T1.card + T2.card + T3.card := by
          rw [sum_add_distrib, sum_add_distrib,
              ← card_eq_sum_card_fiberwise hmap1,
              ← card_eq_sum_card_fiberwise hmap2,
              ← card_eq_sum_card_fiberwise hmap3]
    _ = _ := by rw [hT1c, hT2c, hT3c, ← sum_add_distrib, ← sum_add_distrib]

private lemma full_ge65_impossible {n : ℕ} (hH1 : H1) (hn65 : 65 ≤ n) (hH13 : Erdos151.H n = 13)
    (G C : SimpleGraph (Fin n)) (hG4 : G.CliqueFree 4) (hCG : C ≤ G)
    (hdeg12 : ∀ v, G.degree v ≤ 12)
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    (hnofree13 : ¬ ∃ B : Finset (Fin n), 13 ≤ B.card ∧
      ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ B)) : False := by
  classical
  have hC4 : C.CliqueFree 4 := hG4.anti hCG
  let B : Finset (Fin n) := univ.filter (fun v => 0 < C.degree v ∧ G.degree v = 12)
  have hBne : B.Nonempty := by
    by_contra hEmp
    rw [not_nonempty_iff_eq_empty] at hEmp
    have hnofull : ∀ v, 0 < C.degree v → G.degree v ≤ 11 := by
      intro v hv
      have hnv : v ∉ B := by rw [hEmp]; exact notMem_empty v
      have hne12 : G.degree v ≠ 12 := fun h12 => hnv (mem_filter.mpr ⟨mem_univ v, hv, h12⟩)
      have := hdeg12 v; omega
    have htr := hnofull_ge62 hH1 (by omega) hH13 G C hG4 hCG hbad hmin hnofull
    have hneS : {k : ℕ | ∃ T : Finset (Fin n), G.IsCliqueTransversal T ∧ T.card = k}.Nonempty :=
      ⟨n, univ, fun K hK => by
        obtain ⟨x, hx⟩ := card_pos.mp (by have := hK.2; omega : 0 < K.card)
        exact ⟨x, hx, mem_univ x⟩, by simp⟩
    obtain ⟨T, hT, hTcard⟩ := Nat.sInf_mem hneS
    change T.card = G.cliqueTransversalNumber at hTcard
    apply hnofree13
    refine ⟨Tᶜ, ?_, ?_⟩
    · rw [card_compl, Fintype.card_fin, hTcard, hH13] at *; omega
    · intro K hK hKT
      obtain ⟨x, hxK, hxT⟩ := hT K hK
      exact (mem_compl.mp (hKT hxK)) hxT
  have hBdeg8 : ∀ a ∈ B, C.degree a = 8 := fun a ha =>
    (full_vertex_profile G C hG4 hCG hdeg12 hbad hmin hnofree13 (by omega) a
      (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2).2.2.2 hn65
  let Ua (a : Fin n) : Finset (Fin n) := (C.neighborFinset a).filter (· ∉ B)
  have hUa_eq (a : Fin n) : Ua a = (C.neighborFinset a).filter (fun u => G.degree u < 12) := by
    ext u
    simp only [Ua, mem_filter, B, mem_univ, true_and, not_and]
    constructor
    · rintro ⟨hu, hnot⟩
      have hpos : 0 < C.degree u := (C.degree_pos_iff_exists_adj u).mpr ⟨a, ((C.mem_neighborFinset a u).mp hu).symm⟩
      have hne12 := hnot hpos
      have := hdeg12 u
      exact ⟨hu, by omega⟩
    · rintro ⟨hu, hlt⟩
      exact ⟨hu, fun _ h12 => by omega⟩
  have hBprof (a : Fin n) (ha : a ∈ B) :
      (∑ u ∈ C.neighborFinset a, ((C.neighborFinset a).filter (C.Adj u)).card) + 2 * (Ua a).card ≤ 24 := by
    have hprof := (full_vertex_profile G C hG4 hCG hdeg12 hbad hmin hnofree13 (by omega) a
      (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2).1
    have ha8 := hBdeg8 a ha
    have hsub : C.neighborFinset a ⊆ G.neighborFinset a := fun u hu =>
      (G.mem_neighborFinset a u).mpr (hCG ((C.mem_neighborFinset a u).mp hu))
    have hCleG : (∑ u ∈ C.neighborFinset a, ((C.neighborFinset a).filter (C.Adj u)).card) ≤
        ∑ u ∈ G.neighborFinset a, ((G.neighborFinset a).filter (G.Adj u)).card :=
      (sum_le_sum fun u _ => card_le_card (fun z hz =>
        mem_filter.mpr ⟨hsub (mem_filter.mp hz).1, hCG (mem_filter.mp hz).2⟩)).trans
        (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
    rw [hUa_eq a]
    omega
  let Sel := C.edgeFinset.filter (fun e => ∃ a ∈ B, a ∈ e)
  let Hit := (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t B)
  have hSel_id : 2 * Sel.card = ∑ a ∈ B, (8 + (Ua a).card) := by
    calc 2 * Sel.card = (∑ a ∈ B, C.degree a) + ∑ a ∈ B, (Ua a).card := sel_card_identity C B
      _ = ∑ a ∈ B, (8 + (Ua a).card) := by
            rw [← sum_add_distrib]; exact sum_congr rfl fun a ha => by rw [hBdeg8 a ha]
  have hHit_id : 6 * Hit.card =
      ∑ a ∈ B, ((∑ u ∈ C.neighborFinset a, ((C.neighborFinset a).filter (C.Adj u)).card) +
        (∑ u ∈ Ua a, ((C.neighborFinset a).filter (C.Adj u)).card) +
        (∑ u ∈ Ua a, ((Ua a).filter (C.Adj u)).card)) := hit_card_identity C B
  -- Local bound at every a ∈ B: RHS ≤ 24 + 3*(Ua a).card, and STRICTLY < if (Ua a).card > 0!
  let rhs (a : Fin n) : ℕ :=
    (∑ u ∈ C.neighborFinset a, ((C.neighborFinset a).filter (C.Adj u)).card) +
    (∑ u ∈ Ua a, ((C.neighborFinset a).filter (C.Adj u)).card) +
    (∑ u ∈ Ua a, ((Ua a).filter (C.Adj u)).card)
  have hloc_le : ∀ a ∈ B, rhs a ≤ 24 + 3 * (Ua a).card ∧ (0 < (Ua a).card → rhs a < 24 + 3 * (Ua a).card) := by
    intro a haB
    have ha8 := hBdeg8 a haB
    have htri20 := core_tri_ge_ten hC4 hbad hmin a (mem_filter.mp haB).2.1
    have hprof := hBprof a haB
    have hrle2 : (Ua a).card ≤ 2 := by omega
    by_cases hr0 : (Ua a).card = 0
    · have hUe : Ua a = ∅ := card_eq_zero.mp hr0
      refine ⟨by simp [rhs, hUe]; omega, fun h => by omega⟩
    · by_cases hr1 : (Ua a).card = 1
      · obtain ⟨u, huEq⟩ := card_eq_one.mp hr1
        have huN : u ∈ C.neighborFinset a := (mem_filter.mp (show u ∈ Ua a by rw [huEq]; exact mem_singleton_self u)).1
        have hdu4 := core_deg8_max_link_deg4 hC4 hbad hmin a ha8 u huN
        have hUu0 : ((Ua a).filter (C.Adj u)).card = 0 := by
          rw [huEq]; simp
        have hrhs : rhs a =
            (∑ w ∈ C.neighborFinset a, ((C.neighborFinset a).filter (C.Adj w)).card) +
            ((C.neighborFinset a).filter (C.Adj u)).card := by
          simp [rhs, huEq]
        refine ⟨by omega, fun _ => by omega⟩
      · have hr2 : (Ua a).card = 2 := by omega
        obtain ⟨u, v, huv, hUeq⟩ := card_eq_two.mp hr2
        have huN : u ∈ C.neighborFinset a := (mem_filter.mp (show u ∈ Ua a by rw [hUeq]; simp)).1
        have hvN : v ∈ C.neighborFinset a := (mem_filter.mp (show v ∈ Ua a by rw [hUeq]; simp)).1
        have hdu4 := core_deg8_max_link_deg4 hC4 hbad hmin a ha8 u huN
        have hdv4 := core_deg8_max_link_deg4 hC4 hbad hmin a ha8 v hvN
        have hs1 : ∑ w ∈ Ua a, ((C.neighborFinset a).filter (C.Adj w)).card =
            ((C.neighborFinset a).filter (C.Adj u)).card + ((C.neighborFinset a).filter (C.Adj v)).card := by
          rw [hUeq, sum_pair huv]
        have hs2 : ∑ w ∈ Ua a, ((Ua a).filter (C.Adj w)).card =
            ((Ua a).filter (C.Adj u)).card + ((Ua a).filter (C.Adj v)).card := by
          rw [hUeq, sum_pair huv]
        by_cases hadj : C.Adj u v
        · have h7 := core_deg8_not_adj_deg4 hC4 hbad hmin a ha8 u v huN hvN hadj
          have hc1 : ((Ua a).filter (C.Adj u)).card ≤ 1 := by
            have hsub : (Ua a).filter (C.Adj u) ⊆ {v} := by
              intro z hz; obtain ⟨hzU, huz⟩ := mem_filter.mp hz
              rw [hUeq] at hzU; simp only [mem_insert, mem_singleton] at hzU
              rcases hzU with hzu | hzv
              · rw [hzu] at huz; exact (C.irrefl huz).elim
              · rw [hzv]; exact mem_singleton_self v
            simpa using card_le_card hsub
          have hc2 : ((Ua a).filter (C.Adj v)).card ≤ 1 := by
            have hsub : (Ua a).filter (C.Adj v) ⊆ {u} := by
              intro z hz; obtain ⟨hzU, hvz⟩ := mem_filter.mp hz
              rw [hUeq] at hzU; simp only [mem_insert, mem_singleton] at hzU
              rcases hzU with hzu | hzv
              · rw [hzu]; exact mem_singleton_self u
              · rw [hzv] at hvz; exact (C.irrefl hvz).elim
            simpa using card_le_card hsub
          have hrhs : rhs a =
              (∑ w ∈ C.neighborFinset a, ((C.neighborFinset a).filter (C.Adj w)).card) +
              ((C.neighborFinset a).filter (C.Adj u)).card + ((C.neighborFinset a).filter (C.Adj v)).card +
              ((Ua a).filter (C.Adj u)).card + ((Ua a).filter (C.Adj v)).card := by
            change _ + (∑ w ∈ Ua a, _) + (∑ w ∈ Ua a, _) = _; rw [hs1, hs2]; omega
          refine ⟨by omega, fun _ => by omega⟩
        · have hc1 : ((Ua a).filter (C.Adj u)).card = 0 := by
            apply card_eq_zero.mpr; ext z; simp only [mem_filter, notMem_empty, iff_false, not_and]
            intro hzU huz; rw [hUeq] at hzU; simp only [mem_insert, mem_singleton] at hzU
            rcases hzU with rfl | rfl
            · exact C.irrefl huz
            · exact hadj huz
          have hc2 : ((Ua a).filter (C.Adj v)).card = 0 := by
            apply card_eq_zero.mpr; ext z; simp only [mem_filter, notMem_empty, iff_false, not_and]
            intro hzU hvz; rw [hUeq] at hzU; simp only [mem_insert, mem_singleton] at hzU
            rcases hzU with rfl | rfl
            · exact hadj hvz.symm
            · exact C.irrefl hvz
          have hrhs : rhs a =
              (∑ w ∈ C.neighborFinset a, ((C.neighborFinset a).filter (C.Adj w)).card) +
              ((C.neighborFinset a).filter (C.Adj u)).card + ((C.neighborFinset a).filter (C.Adj v)).card := by
            change _ + (∑ w ∈ Ua a, _) + (∑ w ∈ Ua a, _) = _; rw [hs1, hs2, hc1, hc2]; omega
          refine ⟨by omega, fun _ => by omega⟩
  -- Seymour localized rank forces Ua a = ∅ for every a ∈ B!
  have hrank : Sel.card ≤ Hit.card := seymour_incident_rank C hbad hmin B
  have hclosed : ∀ a ∈ B, ∀ u, C.Adj a u → u ∈ B := by
    intro a haB u hau
    by_contra huNotB
    have hpos : 0 < (Ua a).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨(C.mem_neighborFinset a u).mpr hau, huNotB⟩⟩
    have hlt := sum_lt_sum (fun x hx => (hloc_le x hx).1) ⟨a, haB, (hloc_le a haB).2 hpos⟩
    have h6Sel : 6 * Sel.card = ∑ x ∈ B, (24 + 3 * (Ua x).card) := by
      have : 6 * Sel.card = 3 * (2 * Sel.card) := by ring
      rw [this, hSel_id, mul_sum]
      exact sum_congr rfl fun x _ => by ring
    change 6 * Hit.card = ∑ x ∈ B, rhs x at hHit_id
    omega
  -- Split C into C_B (edges inside B) and C_out (edges outside B): both are TriCol, contradiction!
  let CB : SimpleGraph (Fin n) := {
    Adj := fun x y => C.Adj x y ∧ x ∈ B ∧ y ∈ B
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => C.irrefl h.1⟩ }
  let Cout : SimpleGraph (Fin n) := {
    Adj := fun x y => C.Adj x y ∧ x ∉ B ∧ y ∉ B
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => C.irrefl h.1⟩ }
  have hCB_le : CB ≤ C := fun _ _ h => h.1
  have hCout_lt : Cout < C := by
    refine lt_of_le_of_ne (fun _ _ h => h.1) ?_
    intro hEq
    obtain ⟨a, haB⟩ := hBne
    obtain ⟨u, hau⟩ := (C.degree_pos_iff_exists_adj a).mp (mem_filter.mp haB).2.1
    have : Cout.Adj a u := by rwa [hEq]
    exact this.2.1 haB
  have hCB_deg8 : ∀ v : Fin n, CB.degree v ≤ 8 := by
    intro v
    by_cases hvB : v ∈ B
    · have hle : CB.degree v ≤ C.degree v := SimpleGraph.degree_le_of_le hCB_le
      rw [hBdeg8 v hvB] at hle; exact hle
    · have h0 : CB.degree v = 0 := by
        rw [← CB.card_neighborFinset_eq_degree, card_eq_zero]
        ext u; simp only [SimpleGraph.mem_neighborFinset, notMem_empty, iff_false]
        intro h; exact hvB h.2.1
      omega
  obtain ⟨c1, hc1⟩ := hH1.1 n CB (hC4.anti hCB_le) (fun v => by convert hCB_deg8 v)
  obtain ⟨c2, hc2⟩ := hmin Cout hCout_lt
  let c : Sym2 (Fin n) → Bool := fun e => if (∀ x ∈ e, x ∈ B) then c1 e else c2 e
  apply hbad
  refine ⟨c, fun t ht => ?_⟩
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp ht
  by_cases hxB : x ∈ B
  · have hyB : y ∈ B := hclosed x hxB y hxy
    have hzB : z ∈ B := hclosed x hxB z hxz
    have htB : CB.IsNClique 3 ({x, y, z} : Finset (Fin n)) :=
      is3Clique_triple_iff.mpr ⟨⟨hxy, hxB, hyB⟩, ⟨hxz, hxB, hzB⟩, ⟨hyz, hyB, hzB⟩⟩
    obtain ⟨⟨a, ha, b, hb, hab, hct⟩, ⟨u, hu, w, hw, huw, hcf⟩⟩ := hc1 {x, y, z} htB
    have hallB (p q : Fin n) (hp : p ∈ ({x, y, z} : Finset (Fin n))) (hq : q ∈ ({x, y, z} : Finset (Fin n))) :
        c s(p, q) = c1 s(p, q) := by
      have hpB : p ∈ B := by simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption
      have hqB : q ∈ B := by simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl | rfl <;> assumption
      have hcond : ∀ v ∈ s(p, q), v ∈ B := fun v hv => (Sym2.mem_iff.mp hv).elim (· ▸ hpB) (· ▸ hqB)
      exact if_pos hcond
    exact ⟨⟨a, ha, b, hb, hab, by rw [hallB a b ha hb]; exact hct⟩,
           ⟨u, hu, w, hw, huw, by rw [hallB u w hu hw]; exact hcf⟩⟩
  · have hyB : y ∉ B := fun hyB => hxB (hclosed y hyB x hxy.symm)
    have hzB : z ∉ B := fun hzB => hxB (hclosed z hzB x hxz.symm)
    have htO : Cout.IsNClique 3 ({x, y, z} : Finset (Fin n)) :=
      is3Clique_triple_iff.mpr ⟨⟨hxy, hxB, hyB⟩, ⟨hxz, hxB, hzB⟩, ⟨hyz, hyB, hzB⟩⟩
    obtain ⟨⟨a, ha, b, hb, hab, hct⟩, ⟨u, hu, w, hw, huw, hcf⟩⟩ := hc2 {x, y, z} htO
    have hallO (p q : Fin n) (hp : p ∈ ({x, y, z} : Finset (Fin n))) :
        c s(p, q) = c2 s(p, q) := by
      have hpB : p ∉ B := by simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption
      have hcond : ¬ ∀ v ∈ s(p, q), v ∈ B := fun h => hpB (h p (by simp))
      exact if_neg hcond
    exact ⟨⟨a, ha, b, hb, hab, by rw [hallO a b ha]; exact hct⟩,
           ⟨u, hu, w, hw, huw, by rw [hallO u w hu]; exact hcf⟩⟩

end Proof

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R2.H2 := by
  classical
  intro hH1 hH2 hH3 hH4 n hH13ge hjump G hG4 hdeg hedge _harrow
  by_cases h14 : 14 ≤ Erdos151.H n
  · exact hH4 n h14 hjump G hG4 hdeg hedge
  have hH13 : Erdos151.H n = 13 := by omega
  by_cases hle61 : n ≤ 61
  · exact hH2 n hle61 hH13 hjump G hG4 hdeg hedge
  have hn62 : 62 ≤ n := by omega
  have hdeg12 : ∀ v : Fin n, G.degree v ≤ 12 := by
    intro v
    have heq : univ.filter (G.Adj v) = G.neighborFinset v := by ext; simp
    have h := hdeg v
    rw [heq, G.card_neighborFinset_eq_degree, hH13] at h
    omega
  by_cases hcol : TriCol G
  · exact bound_of_triCol G hcol
  obtain ⟨C, hCG, hbad, hmin⟩ := exists_minimal_uncol G hcol
  by_cases hfree13 : ∃ B : Finset (Fin n), 13 ≤ B.card ∧
      ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ B)
  · obtain ⟨B, hBc, hBf⟩ := hfree13
    exact transversal_le_of_free G B (by omega) hBf
  by_cases h65 : 65 ≤ n
  · exact (full_ge65_impossible hH1 h65 hH13 G C hG4 hCG hdeg12 hbad hmin hfree13).elim
  have hn65 : n < 65 := by omega
  by_cases h4anc : ∃ (Anch D : Finset (Fin n)) (I : Fin n → Finset (Fin n)),
      Anch.card = 4 ∧ D.card + 36 ≤ n ∧ Anch ⊆ D ∧
      (∀ w ∈ Anch, ∀ x, G.Adj w x → x ∉ I w → x ∈ D) ∧
      (∀ w ∈ Anch, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z) ∧
      (∀ w ∈ Anch, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y) ∧
      (∀ w ∈ Anch, ∀ x ∈ Anch, G.Adj w x → x ∈ I w)
  · obtain ⟨Anch, D, I, hAc, hDc, hAD, hcov, htri, hind, hint⟩ := h4anc
    exact extend_from_36 hH1 G hG4 hH13 Anch D I hAc hDc hAD hcov htri hind hint
  by_cases hex12 : ∃ v, 0 < C.degree v ∧ G.degree v = 12
  · apply hH3 n hn62 hn65 hH13 hjump G hG4 hdeg12
    have hC4 : C.CliqueFree 4 := hG4.anti hCG
    refine ⟨C, hCG, core_nonempty hbad,
      fun v hv => core_deg_ge_eight hC4 hbad hmin v hv,
      fun v hv => core_tri_ge_ten hC4 hbad hmin v hv,
      fun a b hab => core_two_common hbad hmin a b hab,
      seymour_global_sum C hbad hmin,
      hex12, ?_, ?_, h4anc⟩
    · intro h63
      by_contra! hall
      exact all_full_ge63_impossible hH1 h63 G C hG4 hCG hdeg12 hbad hmin hfree13
        (fun v hv => by have := hall v hv; have := hdeg12 v; omega)
    · intro a haC ha12
      have hprof := full_vertex_profile G C hG4 hCG hdeg12 hbad hmin hfree13 hn62 a haC ha12
      exact ⟨hprof.1, hprof.2.1, hprof.2.2.1⟩
  · push Not at hex12
    have hnofull : ∀ v, 0 < C.degree v → G.degree v ≤ 11 := fun v hv => by
      have := hex12 v hv; have := hdeg12 v; omega
    exact hnofull_ge62 hH1 hn62 hH13 G C hG4 hCG hbad hmin hnofull

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R2_H2_R1
