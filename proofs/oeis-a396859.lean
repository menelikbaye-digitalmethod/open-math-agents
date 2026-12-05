import OMAStatements.S_oeis_a396859
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Lattice.Nat

/-!
The proof. Sharing a side is first reduced to explicit neighbour lists: every corner has
coordinates (m + n sqrt 3)/4 with integers m and n, and sqrt 3 is irrational. A height
function shows that every finite nonempty set of cells has at least two corona cells.
Removing a suitable boundary cell of a minimal pocket of the hole and adding it to the shell
gives a(n-1) <= a(n) + 1. For the other bound, a cell is added to the hole next to a square of
the hole in its rightmost column, chosen extreme in its parity class; in each of the twelve
local cases one of two shell surgeries changes the shell by at most one cell. A three cell
hole with an explicit shell of twelve cells starts the induction.
-/

open OMA.S_oeis_a396859

namespace SnubShell

/-- `1` when `u + v` is even and `-1` when it is odd, as an integer -/
def sg (u v : ℤ) : ℤ := 1 - 2 * ((u + v) % 2)

/-- the neighbours of each cell -/
def nbrs : Cell → List Cell
  | .sq u v => [.triX u v, .triX (u - 1) v, .triY u v, .triY u (v - 1)]
  | .triX u v => [.sq u v, .sq (u + 1) v, .triX u (v + sg u v)]
  | .triY u v => [.sq u v, .sq u (v + 1), .triY (u - sg u v) v]

/-- reachability inside a finite set -/
abbrev Reach (A : Finset Cell) : Cell → Cell → Prop :=
  Relation.ReflTransGen (fun c c' => c ∈ A ∧ c' ∈ A ∧ Adj c c')

end SnubShell

namespace SnubShell
open OMA.S_oeis_a396859


/-- abstract corners: `H u v` stands for `hPt u v` and `W u v` for `vPt u v` -/
inductive Vx where
  | H (u v : ℤ)
  | W (u v : ℤ)
  deriving DecidableEq

/-- the real number `(a + b * sqrt 3) / 4` -/
noncomputable def E (a b : ℤ) : ℝ := ((a : ℝ) + (b : ℝ) * Real.sqrt 3) / 4

theorem sqrt3_irr : Irrational (Real.sqrt 3) := by
  have h := Nat.prime_three.irrational_sqrt
  simpa using h

theorem E_inj {a b a' b' : ℤ} (h : E a b = E a' b') : a = a' ∧ b = b' := by
  unfold E at h
  have h1 : (a : ℝ) + (b : ℝ) * Real.sqrt 3 = (a' : ℝ) + (b' : ℝ) * Real.sqrt 3 := by linarith
  have hb : b = b' := by
    by_contra hne
    have hne' : b - b' ≠ 0 := sub_ne_zero.mpr hne
    apply (sqrt3_irr.intCast_mul hne').ne_int (a' - a)
    push_cast
    rw [sub_mul]
    linarith
  subst hb
  refine ⟨?_, rfl⟩
  have h2 : (a : ℝ) = (a' : ℝ) := by linarith
  exact_mod_cast h2

theorem sgn_eq (u v : ℤ) : sgn u v = ((sg u v : ℤ) : ℝ) := by
  unfold sgn sg
  split_ifs with h
  · rw [h]; norm_num
  · have h1 : (u + v) % 2 = 1 := by omega
    rw [h1]; norm_num

theorem hPt_eq (u v : ℤ) :
    hPt u v = (E (2 * u + 1) (2 * u + 1), E (2 * v + sg u v) (2 * v - sg u v)) := by
  unfold hPt gap tilt E
  rw [sgn_eq]
  refine Prod.ext ?_ ?_
  · push_cast; ring
  · push_cast; ring

theorem vPt_eq (u v : ℤ) :
    vPt u v = (E (2 * u - sg u v) (2 * u + sg u v), E (2 * v + 1) (2 * v + 1)) := by
  unfold vPt gap tilt E
  rw [sgn_eq]
  refine Prod.ext ?_ ?_
  · push_cast; ring
  · push_cast; ring

/-- integer coordinates of an abstract corner -/
def Vx.key : Vx → ℤ × ℤ × ℤ × ℤ
  | .H u v => (2 * u + 1, 2 * u + 1, 2 * v + sg u v, 2 * v - sg u v)
  | .W u v => (2 * u - sg u v, 2 * u + sg u v, 2 * v + 1, 2 * v + 1)

/-- the real position of an abstract corner -/
noncomputable def pos : Vx → ℝ × ℝ
  | .H u v => hPt u v
  | .W u v => vPt u v

theorem pos_eq (x : Vx) : pos x = (E x.key.1 x.key.2.1, E x.key.2.2.1 x.key.2.2.2) := by
  cases x with
  | H u v => simp only [pos, Vx.key, hPt_eq]
  | W u v => simp only [pos, Vx.key, vPt_eq]

theorem key_inj : Function.Injective Vx.key := by
  intro x y h
  cases x with
  | H u v =>
    cases y with
    | H u' v' =>
      simp only [Vx.key, Prod.mk.injEq, sg] at h
      simp only [Vx.H.injEq]
      omega
    | W u' v' =>
      simp only [Vx.key, Prod.mk.injEq, sg] at h
      exfalso
      omega
  | W u v =>
    cases y with
    | H u' v' =>
      simp only [Vx.key, Prod.mk.injEq, sg] at h
      exfalso
      omega
    | W u' v' =>
      simp only [Vx.key, Prod.mk.injEq, sg] at h
      simp only [Vx.W.injEq]
      omega

theorem pos_inj : Function.Injective pos := by
  intro x y h
  rw [pos_eq, pos_eq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a1, a2⟩ := E_inj h1
  obtain ⟨a3, a4⟩ := E_inj h2
  exact key_inj (Prod.ext a1 (Prod.ext a2 (Prod.ext a3 a4)))

/-- the sides of a cell as pairs of abstract corners, mirroring `Cell.sides` -/
def asides : Cell → List (Vx × Vx)
  | .sq u v => [(Vx.H u v, Vx.W u v), (Vx.W u v, Vx.H (u - 1) v),
      (Vx.H (u - 1) v, Vx.W u (v - 1)), (Vx.W u (v - 1), Vx.H u v)]
  | .triX u v =>
      if (u + v) % 2 = 0 then
        [(Vx.H u v, Vx.W u v), (Vx.W u v, Vx.W (u + 1) v), (Vx.W (u + 1) v, Vx.H u v)]
      else
        [(Vx.H u v, Vx.W u (v - 1)), (Vx.W u (v - 1), Vx.W (u + 1) (v - 1)),
          (Vx.W (u + 1) (v - 1), Vx.H u v)]
  | .triY u v =>
      if (u + v) % 2 = 0 then
        [(Vx.W u v, Vx.H (u - 1) v), (Vx.H (u - 1) v, Vx.H (u - 1) (v + 1)),
          (Vx.H (u - 1) (v + 1), Vx.W u v)]
      else
        [(Vx.W u v, Vx.H u v), (Vx.H u v, Vx.H u (v + 1)), (Vx.H u (v + 1), Vx.W u v)]

theorem sides_eq (c : Cell) : c.sides = (asides c).map (Prod.map pos pos) := by
  cases c with
  | sq u v => rfl
  | triX u v =>
    simp only [Cell.sides, Cell.corners, asides]
    split_ifs <;> rfl
  | triY u v =>
    simp only [Cell.sides, Cell.corners, asides]
    split_ifs <;> rfl

theorem adj_iff_shares (c c' : Cell) :
    Adj c c' ↔ c ≠ c' ∧ ∃ e ∈ asides c, e ∈ asides c' ∨ e.swap ∈ asides c' := by
  unfold Adj
  rw [sides_eq, sides_eq]
  constructor
  · rintro ⟨hne, P, Q, hPQ, hPQ'⟩
    obtain ⟨⟨a, b⟩, he, hab⟩ := List.mem_map.mp hPQ
    simp only [Prod.map_apply, Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    refine ⟨hne, (a, b), he, ?_⟩
    rcases hPQ' with h1 | h1
    · obtain ⟨⟨a', b'⟩, he', hab'⟩ := List.mem_map.mp h1
      simp only [Prod.map_apply, Prod.mk.injEq] at hab'
      obtain ⟨h2, h3⟩ := hab'
      rw [pos_inj h2, pos_inj h3] at he'
      exact Or.inl he'
    · obtain ⟨⟨a', b'⟩, he', hab'⟩ := List.mem_map.mp h1
      simp only [Prod.map_apply, Prod.mk.injEq] at hab'
      obtain ⟨h2, h3⟩ := hab'
      rw [pos_inj h2, pos_inj h3] at he'
      exact Or.inr he'
  · rintro ⟨hne, ⟨a, b⟩, he, h1⟩
    refine ⟨hne, pos a, pos b, List.mem_map.mpr ⟨(a, b), he, rfl⟩, ?_⟩
    rcases h1 with h1 | h1
    · exact Or.inl (List.mem_map.mpr ⟨(a, b), h1, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨(b, a), h1, rfl⟩)

theorem fwd_sq (u v : ℤ) (c' : Cell) :
    (Cell.sq u v ≠ c' ∧ ∃ e ∈ asides (Cell.sq u v), e ∈ asides c' ∨ e.swap ∈ asides c') →
      c' ∈ nbrs (Cell.sq u v) := by
  cases c' <;> simp only [asides, nbrs, sg] <;> (try split_ifs) <;>
    simp only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or,
      exists_eq_left, Prod.swap_prod_mk, Prod.mk.injEq, Vx.H.injEq, Vx.W.injEq, Cell.sq.injEq,
      Cell.triX.injEq, Cell.triY.injEq, reduceCtorEq, false_and, and_false, false_or,
      exists_false, not_false_eq_true, true_and, and_true] <;>
    intro h <;> omega

theorem fwd_triX (u v : ℤ) (c' : Cell) :
    (Cell.triX u v ≠ c' ∧ ∃ e ∈ asides (Cell.triX u v), e ∈ asides c' ∨ e.swap ∈ asides c') →
      c' ∈ nbrs (Cell.triX u v) := by
  cases c' <;> simp only [asides, nbrs, sg] <;> (try split_ifs) <;>
    simp only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or,
      exists_eq_left, Prod.swap_prod_mk, Prod.mk.injEq, Vx.H.injEq, Vx.W.injEq, Cell.sq.injEq,
      Cell.triX.injEq, Cell.triY.injEq, reduceCtorEq, false_and, and_false, false_or,
      exists_false, not_false_eq_true, true_and, and_true] <;>
    intro h <;> omega

theorem fwd_triY (u v : ℤ) (c' : Cell) :
    (Cell.triY u v ≠ c' ∧ ∃ e ∈ asides (Cell.triY u v), e ∈ asides c' ∨ e.swap ∈ asides c') →
      c' ∈ nbrs (Cell.triY u v) := by
  cases c' <;> simp only [asides, nbrs, sg] <;> (try split_ifs) <;>
    simp only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or,
      exists_eq_left, Prod.swap_prod_mk, Prod.mk.injEq, Vx.H.injEq, Vx.W.injEq, Cell.sq.injEq,
      Cell.triX.injEq, Cell.triY.injEq, reduceCtorEq, false_and, and_false, false_or,
      exists_false, not_false_eq_true, true_and, and_true] <;>
    intro h <;> omega

theorem nbrs_ne (c c' : Cell) (h : c' ∈ nbrs c) : c ≠ c' := by
  cases c <;> cases c' <;>
    simp only [nbrs, sg, List.mem_cons, List.not_mem_nil, or_false, Cell.sq.injEq,
      Cell.triX.injEq, Cell.triY.injEq, reduceCtorEq, false_or, ne_eq, not_false_eq_true] at h ⊢ <;>
    omega

theorem bwd_sq (u v : ℤ) (c' : Cell) (h : c' ∈ nbrs (Cell.sq u v)) :
    ∃ e ∈ asides (Cell.sq u v), e ∈ asides c' ∨ e.swap ∈ asides c' := by
  simp only [nbrs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp only [asides, sg] <;> split_ifs <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or,
      exists_eq_left, Prod.swap_prod_mk, Prod.mk.injEq, Vx.H.injEq, Vx.W.injEq, reduceCtorEq,
      false_and, and_false, false_or, exists_false, true_and, and_true, or_assoc,
      eq_self_iff_true, true_or, or_true] <;>
    (repeat (first | (left; omega) | right)) <;> omega

theorem bwd_triX (u v : ℤ) (c' : Cell) (h : c' ∈ nbrs (Cell.triX u v)) :
    ∃ e ∈ asides (Cell.triX u v), e ∈ asides c' ∨ e.swap ∈ asides c' := by
  simp only [nbrs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases Int.emod_two_eq_zero_or_one (u + v) with hp | hp
  · have hs : v + sg u v = v + 1 := by simp only [sg]; omega
    have hq : ¬ (u + (v + 1)) % 2 = 0 := by omega
    rw [hs] at h
    rcases h with rfl | rfl | rfl
    · refine ⟨(Vx.H u v, Vx.W u v), ?_, Or.inl ?_⟩
      · simp only [asides, if_pos hp]; simp
      · simp [asides]
    · refine ⟨(Vx.W (u + 1) v, Vx.H u v), ?_, Or.inl ?_⟩
      · simp only [asides, if_pos hp]; simp
      · simp [asides]
    · refine ⟨(Vx.W u v, Vx.W (u + 1) v), ?_, Or.inl ?_⟩
      · simp only [asides, if_pos hp]; simp
      · simp only [asides, if_neg hq]; simp
  · have hp' : ¬ (u + v) % 2 = 0 := by omega
    have hs : v + sg u v = v - 1 := by simp only [sg]; omega
    have hq : (u + (v - 1)) % 2 = 0 := by omega
    rw [hs] at h
    rcases h with rfl | rfl | rfl
    · refine ⟨(Vx.H u v, Vx.W u (v - 1)), ?_, Or.inr ?_⟩
      · simp only [asides, if_neg hp']; simp
      · simp [asides]
    · refine ⟨(Vx.W (u + 1) (v - 1), Vx.H u v), ?_, Or.inr ?_⟩
      · simp only [asides, if_neg hp']; simp
      · simp [asides]
    · refine ⟨(Vx.W u (v - 1), Vx.W (u + 1) (v - 1)), ?_, Or.inl ?_⟩
      · simp only [asides, if_neg hp']; simp
      · simp only [asides, if_pos hq]; simp

theorem bwd_triY (u v : ℤ) (c' : Cell) (h : c' ∈ nbrs (Cell.triY u v)) :
    ∃ e ∈ asides (Cell.triY u v), e ∈ asides c' ∨ e.swap ∈ asides c' := by
  simp only [nbrs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases Int.emod_two_eq_zero_or_one (u + v) with hp | hp
  · have hs : u - sg u v = u - 1 := by simp only [sg]; omega
    have hq : ¬ (u - 1 + v) % 2 = 0 := by omega
    rw [hs] at h
    rcases h with rfl | rfl | rfl
    · refine ⟨(Vx.W u v, Vx.H (u - 1) v), ?_, Or.inl ?_⟩
      · simp only [asides, if_pos hp]; simp
      · simp [asides]
    · refine ⟨(Vx.H (u - 1) (v + 1), Vx.W u v), ?_, Or.inl ?_⟩
      · simp only [asides, if_pos hp]; simp
      · simp [asides]
    · refine ⟨(Vx.H (u - 1) v, Vx.H (u - 1) (v + 1)), ?_, Or.inl ?_⟩
      · simp only [asides, if_pos hp]; simp
      · simp only [asides, if_neg hq]; simp
  · have hp' : ¬ (u + v) % 2 = 0 := by omega
    have hs : u - sg u v = u + 1 := by simp only [sg]; omega
    have hq : (u + 1 + v) % 2 = 0 := by omega
    rw [hs] at h
    rcases h with rfl | rfl | rfl
    · refine ⟨(Vx.W u v, Vx.H u v), ?_, Or.inr ?_⟩
      · simp only [asides, if_neg hp']; simp
      · simp [asides]
    · refine ⟨(Vx.H u (v + 1), Vx.W u v), ?_, Or.inr ?_⟩
      · simp only [asides, if_neg hp']; simp
      · simp [asides]
    · refine ⟨(Vx.H u v, Vx.H u (v + 1)), ?_, Or.inl ?_⟩
      · simp only [asides, if_neg hp']; simp
      · simp only [asides, if_pos hq]; simp

theorem adj_iff (c c' : Cell) : Adj c c' ↔ c' ∈ nbrs c := by
  rw [adj_iff_shares]
  constructor
  · intro h
    cases c with
    | sq u v => exact fwd_sq u v c' h
    | triX u v => exact fwd_triX u v c' h
    | triY u v => exact fwd_triY u v c' h
  · intro h
    refine ⟨nbrs_ne c c' h, ?_⟩
    cases c with
    | sq u v => exact bwd_sq u v c' h
    | triX u v => exact bwd_triX u v c' h
    | triY u v => exact bwd_triY u v c' h


theorem adj_symm {c c' : Cell} (h : Adj c c') : Adj c' c := by
  obtain ⟨hne, P, Q, hPQ, h1 | h1⟩ := h
  · exact ⟨fun e => hne e.symm, P, Q, h1, Or.inl hPQ⟩
  · exact ⟨fun e => hne e.symm, Q, P, h1, Or.inr hPQ⟩

theorem adj_ne {c c' : Cell} (h : Adj c c') : c ≠ c' := h.1

theorem reach_symm {A : Finset Cell} {x y : Cell} (h : Reach A x y) : Reach A y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    obtain ⟨hb, hc, hbc'⟩ := hbc
    exact Relation.ReflTransGen.head ⟨hc, hb, adj_symm hbc'⟩ ih

theorem reach_mono {A B : Finset Cell} (hAB : A ⊆ B) {x y : Cell} (h : Reach A x y) : Reach B x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    obtain ⟨hb, hc, hbc'⟩ := hbc
    exact Relation.ReflTransGen.tail ih ⟨hAB hb, hAB hc, hbc'⟩

theorem reach_step {A : Finset Cell} {x y : Cell} (hx : x ∈ A) (hy : y ∈ A) (h : Adj x y) :
    Reach A x y :=
  Relation.ReflTransGen.single ⟨hx, hy, h⟩

theorem connected_of_reach {A : Finset Cell} {r : Cell} (hr : r ∈ A)
    (h : ∀ x ∈ A, Reach A x r) : EdgeConnected A :=
  ⟨⟨r, hr⟩, fun x hx y hy => Relation.ReflTransGen.trans (h x hx) (reach_symm (h y hy))⟩

theorem escape {A K E : Finset Cell}
    (hK : ∀ k ∈ K, ∀ z ∈ A, Adj k z → z ∈ K ∨ z ∈ E) {x g : Cell}
    (hr : Reach A x g) (hx : x ∉ K) (hg : g ∈ K) : ∃ e ∈ E, e ∈ A ∧ Reach (A \ K) x e := by
  have hr' : Reach A g x := reach_symm hr
  clear hr
  revert hx
  induction hr' with
  | refl => intro hx; exact absurd hg hx
  | @tail b c _ hbc ih =>
    intro hc
    obtain ⟨hbA, hcA, hbc'⟩ := hbc
    by_cases hb : b ∈ K
    · rcases hK b hb c hcA hbc' with h1 | h1
      · exact absurd h1 hc
      · exact ⟨c, h1, hcA, Relation.ReflTransGen.refl⟩
    · obtain ⟨e, he, heA, hbe⟩ := ih hb
      exact ⟨e, he, heA, Relation.ReflTransGen.head
        ⟨Finset.mem_sdiff.2 ⟨hcA, hc⟩, Finset.mem_sdiff.2 ⟨hbA, hb⟩, adj_symm hbc'⟩ hbe⟩

theorem exists_edge_out {A K : Finset Cell} (hA : EdgeConnected A) {k y : Cell}
    (hk : k ∈ K) (hkA : k ∈ A) (hy : y ∈ A) (hyK : y ∉ K) :
    ∃ k' ∈ K, k' ∈ A ∧ ∃ z ∈ A, z ∉ K ∧ Adj k' z := by
  have hw : Reach A k y := hA.2 k hkA y hy
  clear hy
  revert hyK
  induction hw with
  | refl => intro h; exact absurd hk h
  | @tail b c _ hbc ih =>
    intro hc
    obtain ⟨hbA, hcA, hbc'⟩ := hbc
    by_cases hb : b ∈ K
    · exact ⟨b, hb, hbA, c, hcA, hc, hbc'⟩
    · exact ih hb

theorem exists_adj_mem {A : Finset Cell} (hA : EdgeConnected A) (h2 : 2 ≤ A.card) {x : Cell}
    (hx : x ∈ A) : ∃ y ∈ A, Adj x y := by
  obtain ⟨b, hb, hbx⟩ := Finset.exists_mem_ne (show 1 < A.card by omega) x
  have hbK : b ∉ ({x} : Finset Cell) := by
    rw [Finset.mem_singleton]
    exact hbx
  obtain ⟨k', hk', -, z, hz, -, hadj⟩ :=
    exists_edge_out (K := {x}) hA (Finset.mem_singleton_self x) hx hb hbK
  have hk'x : k' = x := Finset.mem_singleton.1 hk'
  rw [hk'x] at hadj
  exact ⟨z, hz, hadj⟩

theorem connected_insert {A : Finset Cell} (hA : EdgeConnected A) {x s : Cell} (hs : s ∈ A)
    (hxs : Adj x s) : EdgeConnected (insert x A) := by
  refine connected_of_reach (Finset.mem_insert_of_mem hs) ?_
  intro c hc
  rcases Finset.mem_insert.1 hc with h | h
  · rw [h]
    exact reach_step (Finset.mem_insert_self x A) (Finset.mem_insert_of_mem hs) hxs
  · exact reach_mono (Finset.subset_insert x A) (hA.2 c h s hs)

theorem connected_erase_leaf {S : Finset Cell} (hS : EdgeConnected S) (h2 : 2 ≤ S.card)
    {x t : Cell} (hx : x ∈ S) (ht : ∀ c ∈ S, Adj x c → c = t) : EdgeConnected (S.erase x) := by
  obtain ⟨y, hy, hxy⟩ := exists_adj_mem hS h2 hx
  have hyt : y = t := ht y hy hxy
  have htS : t ∈ S := by
    rw [← hyt]
    exact hy
  have htx : t ≠ x := by
    intro e
    apply adj_ne hxy
    rw [hyt, e]
  have hsub : S \ {x} ⊆ S.erase x := by
    intro z hz
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hz
    exact Finset.mem_erase.2 ⟨hz.2, hz.1⟩
  have hK : ∀ k ∈ ({x} : Finset Cell), ∀ z ∈ S, Adj k z →
      z ∈ ({x} : Finset Cell) ∨ z ∈ ({t} : Finset Cell) := by
    intro k hk z hz hkz
    rw [Finset.mem_singleton] at hk
    rw [hk] at hkz
    right
    rw [Finset.mem_singleton]
    exact ht z hz hkz
  refine connected_of_reach (Finset.mem_erase.2 ⟨htx, htS⟩) ?_
  intro a ha
  obtain ⟨hax, haS⟩ := Finset.mem_erase.1 ha
  have hax' : a ∉ ({x} : Finset Cell) := by
    rw [Finset.mem_singleton]
    exact hax
  obtain ⟨e, he, -, hae⟩ := escape hK (hS.2 a haS x hx) hax' (Finset.mem_singleton_self x)
  rw [Finset.mem_singleton] at he
  rw [he] at hae
  exact reach_mono hsub hae

theorem mem_corona {H : Finset Cell} {c : Cell} :
    c ∈ corona H ↔ c ∉ H ∧ ∃ h ∈ H, Adj h c := Iff.rfl

/-- a height on the cells: every cell has a neighbour above and a neighbour below -/
def pot : Cell → ℤ
  | .sq u _ => 4 * u
  | .triX u _ => 4 * u + 2
  | .triY u v => if (u + v) % 2 = 1 then 4 * u + 1 else 4 * u - 1

theorem exists_up (c : Cell) : ∃ d ∈ nbrs c, pot c < pot d := by
  cases c with
  | sq u v => exact ⟨.triX u v, by simp [nbrs], by simp only [pot]; omega⟩
  | triX u v => exact ⟨.sq (u + 1) v, by simp [nbrs], by simp only [pot]; omega⟩
  | triY u v =>
    by_cases hp : (u + v) % 2 = 1
    · have e : u - sg u v = u + 1 := by simp only [sg]; omega
      refine ⟨.triY (u + 1) v, by simp [nbrs, e], ?_⟩
      simp only [pot]
      split_ifs <;> omega
    · refine ⟨.sq u v, by simp [nbrs], ?_⟩
      simp only [pot]
      split_ifs
      omega

theorem exists_dn (c : Cell) : ∃ d ∈ nbrs c, pot d < pot c := by
  cases c with
  | sq u v => exact ⟨.triX (u - 1) v, by simp [nbrs], by simp only [pot]; omega⟩
  | triX u v => exact ⟨.sq u v, by simp [nbrs], by simp only [pot]; omega⟩
  | triY u v =>
    by_cases hp : (u + v) % 2 = 1
    · refine ⟨.sq u v, by simp [nbrs], ?_⟩
      simp only [pot]
      split_ifs
      omega
    · have e : u - sg u v = u - 1 := by simp only [sg]; omega
      refine ⟨.triY (u - 1) v, by simp [nbrs, e], ?_⟩
      simp only [pot]
      split_ifs <;> omega

theorem two_le_corona {H : Finset Cell} (hH : H.Nonempty) :
    ∃ c₁ c₂, c₁ ∈ corona H ∧ c₂ ∈ corona H ∧ c₁ ≠ c₂ := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image H pot hH
  obtain ⟨n, hn, hmin⟩ := Finset.exists_min_image H pot hH
  obtain ⟨d₁, hd₁, hp₁⟩ := exists_up m
  obtain ⟨d₂, hd₂, hp₂⟩ := exists_dn n
  have h₁ : d₁ ∉ H := by
    intro h
    have := hmax d₁ h
    omega
  have h₂ : d₂ ∉ H := by
    intro h
    have := hmin d₂ h
    omega
  refine ⟨d₁, d₂, mem_corona.2 ⟨h₁, m, hm, (adj_iff m d₁).2 hd₁⟩,
    mem_corona.2 ⟨h₂, n, hn, (adj_iff n d₂).2 hd₂⟩, ?_⟩
  intro e
  rw [e] at hp₁
  have := hmin m hm
  omega

theorem two_le_card_shell {H S : Finset Cell} (hH : H.Nonempty) (hS : IsShell H S) :
    2 ≤ S.card := by
  obtain ⟨c₁, c₂, h₁, h₂, hne⟩ := two_le_corona hH
  have h1S : c₁ ∈ S := Finset.mem_coe.1 (hS.2.2 h₁)
  have h2S : c₂ ∈ S := Finset.mem_coe.1 (hS.2.2 h₂)
  have : 1 < S.card := Finset.one_lt_card.2 ⟨c₁, h1S, c₂, h2S, hne⟩
  omega

/-- the removable boundary cell claim, by induction on a bound for the size of K -/
theorem shrink_claim {H : Finset Cell} (hH : EdgeConnected H) (n : ℕ) :
    ∀ v ∈ H, ∀ K : Finset Cell, K.card ≤ n → K.Nonempty → K ⊆ H → v ∉ K →
      (∀ k ∈ K, ∀ z ∈ H, Adj k z → z ∈ K ∨ z = v) →
      ∃ b ∈ K, (∃ y, y ∉ H ∧ Adj b y) ∧ EdgeConnected (H.erase b) := by
  classical
  induction n with
  | zero =>
    intro v _ K hK hne _ _ _
    have := Finset.card_pos.2 hne
    exfalso
    omega
  | succ n ih =>
    intro v hv K hK hne hKH hvK hcl
    obtain ⟨c₁, c₂, h₁, h₂, h12⟩ := two_le_corona hne
    have key : ∃ y ∈ corona K, y ≠ v := by
      by_cases h : c₁ = v
      · exact ⟨c₂, h₂, fun e => h12 (h.trans e.symm)⟩
      · exact ⟨c₁, h₁, h⟩
    obtain ⟨y, hy, hyv⟩ := key
    obtain ⟨hyK, b, hb, hby⟩ := mem_corona.1 hy
    have hbH : b ∈ H := hKH hb
    have hyH : y ∉ H := by
      intro hyH
      rcases hcl b hb y hyH hby with h | h
      · exact hyK h
      · exact hyv h
    by_cases hconn : EdgeConnected (H.erase b)
    · exact ⟨b, hb, ⟨y, hyH, hby⟩, hconn⟩
    have hvb : v ≠ b := by
      intro e
      apply hvK
      rw [e]
      exact hb
    have hvE : v ∈ H.erase b := Finset.mem_erase.2 ⟨hvb, hv⟩
    obtain ⟨K', hK'⟩ : ∃ K' : Finset Cell,
        ∀ z, z ∈ K' ↔ z ∈ H.erase b ∧ ¬ Reach (H.erase b) v z :=
      ⟨(H.erase b).filter (fun z => ¬ Reach (H.erase b) v z), fun z => Finset.mem_filter⟩
    have hK'ne : K'.Nonempty := by
      by_contra hemp
      apply hconn
      refine connected_of_reach hvE ?_
      intro x hx
      apply reach_symm
      by_contra hnr
      exact hemp ⟨x, (hK' x).2 ⟨hx, hnr⟩⟩
    have hcl' : ∀ k ∈ K, ∀ z ∈ H, Adj k z → z ∈ K ∨ z ∈ ({v} : Finset Cell) := by
      intro k hk z hz hkz
      rcases hcl k hk z hz hkz with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.2 h)
    have hsub : H \ K ⊆ H.erase b := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      refine Finset.mem_erase.2 ⟨?_, hz.1⟩
      intro e
      apply hz.2
      rw [e]
      exact hb
    have hK'K : K' ⊆ K := by
      intro w hw
      obtain ⟨hwE, hnr⟩ := (hK' w).1 hw
      by_contra hwK
      apply hnr
      obtain ⟨e, he, -, hwe⟩ :=
        escape hcl' (hH.2 w (Finset.mem_of_mem_erase hwE) b hbH) hwK hb
      rw [Finset.mem_singleton] at he
      rw [he] at hwe
      exact reach_symm (reach_mono hsub hwe)
    have hbK' : b ∉ K' := by
      intro hb'
      exact Finset.notMem_erase b H ((hK' b).1 hb').1
    have hclK' : ∀ k ∈ K', ∀ z ∈ H, Adj k z → z ∈ K' ∨ z = b := by
      intro k hk z hz hkz
      by_cases hzb : z = b
      · exact Or.inr hzb
      · left
        obtain ⟨hkE, hnr⟩ := (hK' k).1 hk
        have hzE : z ∈ H.erase b := Finset.mem_erase.2 ⟨hzb, hz⟩
        refine (hK' z).2 ⟨hzE, ?_⟩
        intro hvz
        exact hnr (Relation.ReflTransGen.tail hvz ⟨hzE, hkE, adj_symm hkz⟩)
    have hlt : K'.card < K.card := by
      have hsub' : K' ⊆ K.erase b := by
        intro z hz
        refine Finset.mem_erase.2 ⟨?_, hK'K hz⟩
        intro e
        apply hbK'
        rw [← e]
        exact hz
      have h1 := Finset.card_le_card hsub'
      have h2 := Finset.card_erase_of_mem hb
      have h3 := Finset.card_pos.2 hne
      omega
    obtain ⟨b', hb', hout, hconn'⟩ :=
      ih b hbH K' (by omega) hK'ne (fun z hz => hKH (hK'K hz)) hbK' hclK'
    exact ⟨b', hK'K hb', hout, hconn'⟩

theorem shrink {H S : Finset Cell} (hH : EdgeConnected H) (h2 : 2 ≤ H.card) (hS : IsShell H S) :
    ∃ b ∈ H, EdgeConnected (H.erase b) ∧ IsShell (H.erase b) (insert b S) := by
  obtain ⟨v, hv⟩ := hH.1
  obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (show 1 < H.card by omega) v
  have hKne : (H.erase v).Nonempty := ⟨w, Finset.mem_erase.2 ⟨hwv, hw⟩⟩
  have hcl : ∀ k ∈ H.erase v, ∀ z ∈ H, Adj k z → z ∈ H.erase v ∨ z = v := by
    intro k _ z hz _
    by_cases hzv : z = v
    · exact Or.inr hzv
    · exact Or.inl (Finset.mem_erase.2 ⟨hzv, hz⟩)
  obtain ⟨b, hb, ⟨y, hyH, hby⟩, hconn⟩ :=
    shrink_claim hH (H.erase v).card v hv (H.erase v) le_rfl hKne (Finset.erase_subset v H)
      (Finset.notMem_erase v H) hcl
  have hbH : b ∈ H := Finset.mem_of_mem_erase hb
  have hyS : y ∈ S := Finset.mem_coe.1 (hS.2.2 (mem_corona.2 ⟨hyH, b, hbH, hby⟩))
  refine ⟨b, hbH, hconn, connected_insert hS.1 hyS hby, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha haE
    rcases Finset.mem_insert.1 ha with h | h
    · rw [h] at haE
      exact Finset.notMem_erase b H haE
    · exact Finset.disjoint_left.1 hS.2.1 h (Finset.mem_of_mem_erase haE)
  · intro c hc
    obtain ⟨hcE, h, hh, hhc⟩ := mem_corona.1 hc
    rw [Finset.mem_coe, Finset.mem_insert]
    by_cases hcb : c = b
    · exact Or.inl hcb
    · right
      have hcH : c ∉ H := fun hcH => hcE (Finset.mem_erase.2 ⟨hcb, hcH⟩)
      exact Finset.mem_coe.1 (hS.2.2 (mem_corona.2 ⟨hcH, h, Finset.mem_of_mem_erase hh, hhc⟩))


/- Small facts about shells and coronas. -/

theorem mem_corona_iff {H : Finset Cell} {c : Cell} :
    c ∈ corona H ↔ c ∉ H ∧ ∃ h ∈ H, Adj h c := Iff.rfl

theorem mem_of_corona {H S : Finset Cell} (hS : IsShell H S) {c : Cell} (hc : c ∈ corona H) :
    c ∈ S :=
  Finset.mem_coe.1 (hS.2.2 hc)

theorem not_mem_of_shell {H S : Finset Cell} (hS : IsShell H S) {c : Cell} (hc : c ∈ S) :
    c ∉ H :=
  Finset.disjoint_left.1 hS.2.1 hc

theorem mem_shell_of_adj {H S : Finset Cell} (hS : IsShell H S) {c h : Cell}
    (hc : c ∉ H) (hh : h ∈ H) (hhc : Adj h c) : c ∈ S :=
  mem_of_corona hS (mem_corona_iff.2 ⟨hc, h, hh, hhc⟩)

/-- a corona cell of `insert x H` is not `x`, not in `H`, and touches `x` or lies in the corona of `H` -/
theorem corona_insert_cases {H : Finset Cell} {x c : Cell} (hc : c ∈ corona (insert x H)) :
    c ≠ x ∧ c ∉ H ∧ (Adj x c ∨ c ∈ corona H) := by
  obtain ⟨hc1, k, hk, hkc⟩ := mem_corona_iff.1 hc
  have hcx : c ≠ x := fun e => hc1 (Finset.mem_insert.2 (Or.inl e))
  have hcH : c ∉ H := fun e => hc1 (Finset.mem_insert_of_mem e)
  refine ⟨hcx, hcH, ?_⟩
  rcases Finset.mem_insert.1 hk with hkx | hkH
  · rw [hkx] at hkc
    exact Or.inl hkc
  · exact Or.inr (mem_corona_iff.2 ⟨hcH, k, hkH, hkc⟩)

/-- the common frame of both surgeries: a connected set avoiding `insert x H` that keeps every cell
of `S` other than `x` and every outside neighbour of `x` is a shell of `insert x H` -/
theorem shell_insert_of {H S S' : Finset Cell} (hS : IsShell H S) {x : Cell}
    (hconn : EdgeConnected S') (hdis : ∀ a ∈ S', a ≠ x ∧ a ∉ H)
    (hold : ∀ c ∈ S, c ≠ x → c ∈ S') (hnew : ∀ c, Adj x c → c ∉ H → c ∈ S') :
    IsShell (insert x H) S' := by
  refine ⟨hconn, ?_, ?_⟩
  · refine Finset.disjoint_left.2 ?_
    intro a ha hmem
    rcases Finset.mem_insert.1 hmem with hax | haH
    · exact (hdis a ha).1 hax
    · exact (hdis a ha).2 haH
  · intro c hc
    obtain ⟨hcx, hcH, hcase⟩ := corona_insert_cases hc
    refine Finset.mem_coe.2 ?_
    rcases hcase with hxc | hcor
    · exact hnew c hxc hcH
    · exact hold c (mem_of_corona hS hcor) hcx

/- growA: x has at most one neighbour outside H, so it is a leaf of S. -/

theorem growA {H S : Finset Cell} (hS : IsShell H S) {x y h : Cell}
    (hx : x ∉ H) (hh : h ∈ H) (hxh : Adj x h) (hnb : ∀ c, Adj x c → c ∈ H ∨ c = y) :
    IsShell (insert x H) (S.erase x) := by
  have hxS : x ∈ S := mem_shell_of_adj hS hx hh (adj_symm hxh)
  have hne : H.Nonempty := ⟨h, hh⟩
  have h2 : 2 ≤ S.card := two_le_card_shell hne hS
  have hleaf : ∀ c ∈ S, Adj x c → c = y := by
    intro c hc hxc
    rcases hnb c hxc with hcH | hcy
    · exact absurd hcH (not_mem_of_shell hS hc)
    · exact hcy
  obtain ⟨w, hwS, hxw⟩ := exists_adj_mem hS.1 h2 hxS
  have hyS : y ∈ S := by
    have hwy : w = y := hleaf w hwS hxw
    rw [← hwy]
    exact hwS
  refine shell_insert_of hS (connected_erase_leaf hS.1 h2 hxS hleaf) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hax, haS⟩ := Finset.mem_erase.1 ha
    exact ⟨hax, not_mem_of_shell hS haS⟩
  · intro c hc hcx
    exact Finset.mem_erase.2 ⟨hcx, hc⟩
  · intro c hxc hcH
    rcases hnb c hxc with hc | hc
    · exact absurd hc hcH
    · have hne' : x ≠ c := adj_ne hxc
      rw [hc] at hne' ⊢
      exact Finset.mem_erase.2 ⟨Ne.symm hne', hyS⟩

/- growB, case y ∈ S and z ∈ S: replace x by the two far corner cells p and q. -/

theorem growB_both {H S : Finset Cell} (hS : IsShell H S)
    {x y z p q : Cell} (hxS : x ∈ S) (hp : p ∉ H) (hq : q ∉ H)
    (hnb : ∀ c, Adj x c → c ∈ H ∨ c = y ∨ c = z)
    (hxy : Adj x y) (hxz : Adj x z)
    (hyp : Adj y p) (hpq : Adj p q) (hqz : Adj q z)
    (hpx : p ≠ x) (hqx : q ≠ x) (hyS : y ∈ S) (hzS : z ∈ S) :
    ∃ S', IsShell (insert x H) S' ∧ S'.card ≤ S.card + 1 := by
  have hyx : y ≠ x := Ne.symm (adj_ne hxy)
  have hzx : z ≠ x := Ne.symm (adj_ne hxz)
  have hold : ∀ c ∈ S, c ≠ x → c ∈ insert p (insert q (S.erase x)) := fun c hc hcx =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hcx, hc⟩))
  have hpT : p ∈ insert p (insert q (S.erase x)) := Finset.mem_insert_self p _
  have hqT : q ∈ insert p (insert q (S.erase x)) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self q _)
  have hyT : y ∈ insert p (insert q (S.erase x)) := hold y hyS hyx
  have hzT : z ∈ insert p (insert q (S.erase x)) := hold z hzS hzx
  have rpy : Reach (insert p (insert q (S.erase x))) p y := reach_step hpT hyT (adj_symm hyp)
  have rqy : Reach (insert p (insert q (S.erase x))) q y :=
    Relation.ReflTransGen.trans (reach_step hqT hpT (adj_symm hpq)) rpy
  have rzy : Reach (insert p (insert q (S.erase x))) z y :=
    Relation.ReflTransGen.trans (reach_step hzT hqT (adj_symm hqz)) rqy
  have hK : ∀ k ∈ ({x} : Finset Cell), ∀ w ∈ S, Adj k w →
      w ∈ ({x} : Finset Cell) ∨ w ∈ ({y, z} : Finset Cell) := by
    intro k hk w hw hkw
    rw [Finset.mem_singleton] at hk
    rw [hk] at hkw
    right
    rcases hnb w hkw with hwH | hwy | hwz
    · exact absurd hwH (not_mem_of_shell hS hw)
    · rw [hwy]
      exact Finset.mem_insert_self y _
    · rw [hwz]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
  have hsub : S \ {x} ⊆ insert p (insert q (S.erase x)) := by
    intro c hc
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hc
    exact hold c hc.1 hc.2
  have hconn : EdgeConnected (insert p (insert q (S.erase x))) := by
    refine connected_of_reach hyT ?_
    intro a ha
    rcases Finset.mem_insert.1 ha with ha1 | ha1
    · rw [ha1]
      exact rpy
    rcases Finset.mem_insert.1 ha1 with ha2 | ha2
    · rw [ha2]
      exact rqy
    obtain ⟨hax, haS⟩ := Finset.mem_erase.1 ha2
    have hwalk : Reach S a x := hS.1.2 a haS x hxS
    have hax' : a ∉ ({x} : Finset Cell) := by
      rw [Finset.mem_singleton]
      exact hax
    obtain ⟨e, he, -, hre⟩ := escape (A := S) (K := {x}) (E := {y, z}) hK hwalk hax'
      (Finset.mem_singleton_self x)
    have hre' : Reach (insert p (insert q (S.erase x))) a e := reach_mono hsub hre
    rcases Finset.mem_insert.1 he with he1 | he1
    · rw [he1] at hre'
      exact hre'
    · rw [Finset.mem_singleton] at he1
      rw [he1] at hre'
      exact Relation.ReflTransGen.trans hre' rzy
  refine ⟨insert p (insert q (S.erase x)), shell_insert_of hS hconn ?_ hold ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.1 ha with ha1 | ha1
    · rw [ha1]
      exact ⟨hpx, hp⟩
    rcases Finset.mem_insert.1 ha1 with ha2 | ha2
    · rw [ha2]
      exact ⟨hqx, hq⟩
    obtain ⟨hax, haS⟩ := Finset.mem_erase.1 ha2
    exact ⟨hax, not_mem_of_shell hS haS⟩
  · intro c hxc hcH
    rcases hnb c hxc with h1 | h1 | h1
    · exact absurd h1 hcH
    · rw [h1]
      exact hyT
    · rw [h1]
      exact hzT
  · have c1 := Finset.card_insert_le p (insert q (S.erase x))
    have c2 := Finset.card_insert_le q (S.erase x)
    have c3 := Finset.card_erase_add_one hxS
    omega

/- growB, case z ∈ S and y ∉ S: x is a leaf of S; add y and p1 (the cell q1 or p1 itself
is already in S). The case y ∈ S, z ∉ S is the same lemma with the two sides swapped. -/

theorem growB_side {H S : Finset Cell} (hS : IsShell H S)
    {x y z p1 q1 h : Cell} (hxS : x ∈ S) (hy : y ∉ H) (hh : h ∈ H)
    (hnb : ∀ c, Adj x c → c ∈ H ∨ c = y ∨ c = z)
    (hxy : Adj x y) (hxz : Adj x z)
    (hyp1 : Adj y p1) (hpq1 : Adj p1 q1) (hqh1 : Adj q1 h)
    (hp1x : p1 ≠ x) (hq1x : q1 ≠ x) (hzS : z ∈ S) (hyS : y ∉ S) :
    ∃ S', IsShell (insert x H) S' ∧ S'.card ≤ S.card + 1 := by
  have hyx : y ≠ x := Ne.symm (adj_ne hxy)
  have hzx : z ≠ x := Ne.symm (adj_ne hxz)
  have hne : H.Nonempty := ⟨h, hh⟩
  have h2 : 2 ≤ S.card := two_le_card_shell hne hS
  have hleaf : ∀ c ∈ S, Adj x c → c = z := by
    intro c hc hxc
    rcases hnb c hxc with hcH | hcy | hcz
    · exact absurd hcH (not_mem_of_shell hS hc)
    · rw [hcy] at hc
      exact absurd hc hyS
    · exact hcz
  have hE : EdgeConnected (S.erase x) := connected_erase_leaf hS.1 h2 hxS hleaf
  have hp1H : p1 ∉ H := fun hp1 => hyS (mem_shell_of_adj hS hy hp1 (adj_symm hyp1))
  have hP : EdgeConnected (insert p1 (S.erase x)) := by
    by_cases hq1 : q1 ∈ H
    · have hp1S : p1 ∈ S := mem_shell_of_adj hS hp1H hq1 (adj_symm hpq1)
      rw [Finset.insert_eq_of_mem (Finset.mem_erase.2 ⟨hp1x, hp1S⟩)]
      exact hE
    · have hq1S : q1 ∈ S := mem_shell_of_adj hS hq1 hh (adj_symm hqh1)
      exact connected_insert hE (Finset.mem_erase.2 ⟨hq1x, hq1S⟩) hpq1
  have hC : EdgeConnected (insert y (insert p1 (S.erase x))) :=
    connected_insert hP (Finset.mem_insert_self p1 _) hyp1
  have hold : ∀ c ∈ S, c ≠ x → c ∈ insert y (insert p1 (S.erase x)) := fun c hc hcx =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hcx, hc⟩))
  refine ⟨insert y (insert p1 (S.erase x)), shell_insert_of hS hC ?_ hold ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.1 ha with ha1 | ha1
    · rw [ha1]
      exact ⟨hyx, hy⟩
    rcases Finset.mem_insert.1 ha1 with ha2 | ha2
    · rw [ha2]
      exact ⟨hp1x, hp1H⟩
    obtain ⟨hax, haS⟩ := Finset.mem_erase.1 ha2
    exact ⟨hax, not_mem_of_shell hS haS⟩
  · intro c hxc hcH
    rcases hnb c hxc with h1 | h1 | h1
    · exact absurd h1 hcH
    · rw [h1]
      exact Finset.mem_insert_self y _
    · rw [h1]
      exact hold z hzS hzx
  · have c1 := Finset.card_insert_le y (insert p1 (S.erase x))
    have c2 := Finset.card_insert_le p1 (S.erase x)
    have c3 := Finset.card_erase_add_one hxS
    omega

theorem growB {H S : Finset Cell} (hS : IsShell H S)
    {x y z p q h p1 q1 h2 p2 q2 : Cell}
    (hx : x ∉ H) (hy : y ∉ H) (hz : z ∉ H) (hp : p ∉ H) (hq : q ∉ H)
    (hh : h ∈ H) (hh2 : h2 ∈ H)
    (hnb : ∀ c, Adj x c → c ∈ H ∨ c = y ∨ c = z)
    (hxh : Adj x h) (hxy : Adj x y) (hxz : Adj x z)
    (hyp : Adj y p) (hpq : Adj p q) (hqz : Adj q z)
    (hyp1 : Adj y p1) (hpq1 : Adj p1 q1) (hqh1 : Adj q1 h)
    (hzp2 : Adj z p2) (hpq2 : Adj p2 q2) (hqh2 : Adj q2 h2)
    (hpx : p ≠ x) (hqx : q ≠ x) (hp1x : p1 ≠ x) (hq1x : q1 ≠ x) (hp2x : p2 ≠ x) (hq2x : q2 ≠ x) :
    ∃ S', IsShell (insert x H) S' ∧ S'.card ≤ S.card + 1 := by
  have hxS : x ∈ S := mem_shell_of_adj hS hx hh (adj_symm hxh)
  have hne : H.Nonempty := ⟨h, hh⟩
  have h2S : 2 ≤ S.card := two_le_card_shell hne hS
  obtain ⟨w, hwS, hxw⟩ := exists_adj_mem hS.1 h2S hxS
  have hyz : y ∈ S ∨ z ∈ S := by
    rcases hnb w hxw with hwH | hwy | hwz
    · exact absurd hwH (not_mem_of_shell hS hwS)
    · left
      rw [← hwy]
      exact hwS
    · right
      rw [← hwz]
      exact hwS
  by_cases hyS : y ∈ S
  · by_cases hzS : z ∈ S
    · exact growB_both hS hxS hp hq hnb hxy hxz hyp hpq hqz hpx hqx hyS hzS
    · have hnb' : ∀ c, Adj x c → c ∈ H ∨ c = z ∨ c = y := by
        intro c hc
        rcases hnb c hc with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h1)
      exact growB_side hS hxS hz hh2 hnb' hxz hxy hzp2 hpq2 hqh2 hp2x hq2x hyS hzS
  · have hzS : z ∈ S := hyz.resolve_left hyS
    exact growB_side hS hxS hy hh hnb hxy hxz hyp1 hpq1 hqh1 hp1x hq1x hzS hyS


theorem adj_of_mem {c c' : Cell} (h : c' ∈ nbrs c) : Adj c c' := (adj_iff c c').2 h

theorem adj_sq_X {u v a b : ℤ} (h : b = v ∧ (a = u ∨ a = u - 1)) :
    Adj (.sq u v) (.triX a b) := by
  obtain ⟨rfl, rfl | rfl⟩ := h <;> exact adj_of_mem (by simp [nbrs])

theorem adj_sq_Y {u v a b : ℤ} (h : a = u ∧ (b = v ∨ b = v - 1)) :
    Adj (.sq u v) (.triY a b) := by
  obtain ⟨rfl, rfl | rfl⟩ := h <;> exact adj_of_mem (by simp [nbrs])

theorem adj_X_sq {u v a b : ℤ} (h : b = v ∧ (a = u ∨ a = u + 1)) :
    Adj (.triX u v) (.sq a b) := by
  obtain ⟨rfl, rfl | rfl⟩ := h <;> exact adj_of_mem (by simp [nbrs])

theorem adj_X_X {u v a b : ℤ} (h : a = u ∧ b = v + (1 - 2 * ((u + v) % 2))) :
    Adj (.triX u v) (.triX a b) := by
  obtain ⟨rfl, rfl⟩ := h
  exact adj_of_mem (by simp [nbrs, sg])

theorem adj_Y_sq {u v a b : ℤ} (h : a = u ∧ (b = v ∨ b = v + 1)) :
    Adj (.triY u v) (.sq a b) := by
  obtain ⟨rfl, rfl | rfl⟩ := h <;> exact adj_of_mem (by simp [nbrs])

theorem adj_Y_Y {u v a b : ℤ} (h : b = v ∧ a = u - (1 - 2 * ((u + v) % 2))) :
    Adj (.triY u v) (.triY a b) := by
  obtain ⟨rfl, rfl⟩ := h
  exact adj_of_mem (by simp [nbrs, sg])

theorem mem_nbrs_sq {u v : ℤ} {c : Cell} (h : Adj (.sq u v) c) :
    c = .triX u v ∨ c = .triX (u - 1) v ∨ c = .triY u v ∨ c = .triY u (v - 1) := by
  have h' := (adj_iff _ _).1 h
  simp only [nbrs, List.mem_cons, List.not_mem_nil, or_false] at h'
  exact h'

theorem mem_nbrs_X {u v : ℤ} {c : Cell} (h : Adj (.triX u v) c) :
    c = .sq u v ∨ c = .sq (u + 1) v ∨ c = .triX u (v + (1 - 2 * ((u + v) % 2))) := by
  have h' := (adj_iff _ _).1 h
  simp only [nbrs, sg, List.mem_cons, List.not_mem_nil, or_false] at h'
  exact h'

theorem mem_nbrs_Y {u v : ℤ} {c : Cell} (h : Adj (.triY u v) c) :
    c = .sq u v ∨ c = .sq u (v + 1) ∨ c = .triY (u - (1 - 2 * ((u + v) % 2))) v := by
  have h' := (adj_iff _ _).1 h
  simp only [nbrs, sg, List.mem_cons, List.not_mem_nil, or_false] at h'
  exact h'

/-- squares versus triangles -/
def isSq : Cell → Bool
  | .sq _ _ => true
  | .triX _ _ => false
  | .triY _ _ => false

/-- the column of a cell: a square `sq u v` is in column `u`; a triangle is in the column of
the gap between the square columns `c` and `c + 1` that holds it -/
def tcol : Cell → ℤ
  | .sq u _ => u
  | .triX u _ => u
  | .triY u v => u - 1 + (u + v) % 2

/-- the other triangle of the same gap -/
def partner : Cell → Cell
  | .sq u v => .sq u v
  | .triX u v => .triX u (v + sg u v)
  | .triY u v => .triY (u - sg u v) v

theorem isSq_partner (t : Cell) : isSq (partner t) = isSq t := by
  cases t <;> rfl

theorem partner_partner (t : Cell) : partner (partner t) = t := by
  cases t with
  | sq u v => rfl
  | triX u v =>
    show Cell.triX u (v + sg u v + sg u (v + sg u v)) = Cell.triX u v
    have e : v + sg u v + sg u (v + sg u v) = v := by simp only [sg]; omega
    rw [e]
  | triY u v =>
    show Cell.triY (u - sg u v - sg (u - sg u v) v) v = Cell.triY u v
    have e : u - sg u v - sg (u - sg u v) v = u := by simp only [sg]; omega
    rw [e]

theorem tcol_partner (t : Cell) : tcol (partner t) = tcol t := by
  cases t with
  | sq u v => rfl
  | triX u v => rfl
  | triY u v =>
    simp only [partner, tcol, sg]
    omega

theorem tri_nbr {t c : Cell} (ht : isSq t = false) (h : Adj t c) :
    isSq c = true ∨ c = partner t := by
  cases t with
  | sq u v => simp [isSq] at ht
  | triX u v =>
    rcases mem_nbrs_X h with rfl | rfl | rfl
    · left; rfl
    · left; rfl
    · right; rfl
  | triY u v =>
    rcases mem_nbrs_Y h with rfl | rfl | rfl
    · left; rfl
    · left; rfl
    · right; rfl

theorem tcol_sq_nbr {t : Cell} (ht : isSq t = false) {a b : ℤ} (h : Adj t (.sq a b)) :
    tcol t ≤ a := by
  cases t with
  | sq u v => simp [isSq] at ht
  | triX u v =>
    rcases mem_nbrs_X h with h1 | h1 | h1
    · simp only [Cell.sq.injEq] at h1; simp only [tcol]; omega
    · simp only [Cell.sq.injEq] at h1; simp only [tcol]; omega
    · simp at h1
  | triY u v =>
    rcases mem_nbrs_Y h with h1 | h1 | h1
    · simp only [Cell.sq.injEq] at h1; simp only [tcol]; omega
    · simp only [Cell.sq.injEq] at h1; simp only [tcol]; omega
    · simp at h1

/-- in a connected hole of at least three cells, a triangle of the hole or the other triangle of
its gap touches a square of the hole -/
theorem support {H : Finset Cell} (hH : EdgeConnected H) (h3 : 3 ≤ H.card) {t : Cell}
    (ht : t ∈ H) (hts : isSq t = false) :
    ∃ k ∈ H, (k = t ∨ k = partner t) ∧ ∃ s ∈ H, isSq s = true ∧ Adj k s := by
  classical
  obtain ⟨y, hy, hyK⟩ : ∃ y ∈ H, y ∉ ({t, partner t} : Finset Cell) := by
    by_contra hc
    push_neg at hc
    have h1 := Finset.card_le_card (show H ⊆ {t, partner t} from fun y hy => hc y hy)
    have h2 : ({t, partner t} : Finset Cell).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨k, hkK, hkH, z, hzH, hzK, hkz⟩ :=
    exists_edge_out hH (K := {t, partner t}) (k := t) (by simp) ht hy hyK
  have hk : k = t ∨ k = partner t := by simpa using hkK
  have hks : isSq k = false := by
    rcases hk with rfl | rfl
    · exact hts
    · rw [isSq_partner]; exact hts
  refine ⟨k, hkH, hk, z, hzH, ?_, hkz⟩
  rcases tri_nbr hks hkz with h | h
  · exact h
  · exfalso
    apply hzK
    rcases hk with rfl | rfl
    · rw [h]; simp
    · rw [h, partner_partner]; simp

theorem tri_col_le {H : Finset Cell} (hH : EdgeConnected H) (h3 : 3 ≤ H.card) {U : ℤ}
    (hsq : ∀ u w, Cell.sq u w ∈ H → u ≤ U) {t : Cell} (ht : t ∈ H) (hts : isSq t = false) :
    tcol t ≤ U := by
  obtain ⟨k, -, hk, s, hsH, hss, hks⟩ := support hH h3 ht hts
  have hkt : tcol k = tcol t := by
    rcases hk with rfl | rfl
    · rfl
    · exact tcol_partner t
  have hks' : isSq k = false := by
    rcases hk with rfl | rfl
    · exact hts
    · rw [isSq_partner]; exact hts
  cases s with
  | sq a b =>
    have h1 := tcol_sq_nbr hks' hks
    have h2 := hsq a b hsH
    omega
  | triX _ _ => simp [isSq] at hss
  | triY _ _ => simp [isSq] at hss

theorem exists_top {H : Finset Cell} (hH : EdgeConnected H) (h3 : 3 ≤ H.card) :
    ∃ U : ℤ, (∃ w, Cell.sq U w ∈ H) ∧ ∀ u w, Cell.sq u w ∈ H → u ≤ U := by
  classical
  obtain ⟨t, ht⟩ := hH.1
  have hsq0 : ∃ u w, Cell.sq u w ∈ H := by
    cases ht' : isSq t
    · obtain ⟨k, -, -, s, hs, hss, -⟩ := support hH h3 ht ht'
      cases s with
      | sq u w => exact ⟨u, w, hs⟩
      | triX _ _ => simp [isSq] at hss
      | triY _ _ => simp [isSq] at hss
    · cases t with
      | sq u w => exact ⟨u, w, ht⟩
      | triX _ _ => simp [isSq] at ht'
      | triY _ _ => simp [isSq] at ht'
  obtain ⟨u0, w0, h0⟩ := hsq0
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image (H.filter (fun c => isSq c = true)) tcol
    ⟨_, Finset.mem_filter.2 ⟨h0, rfl⟩⟩
  rw [Finset.mem_filter] at hc
  cases c with
  | sq U w =>
    refine ⟨U, ⟨w, hc.1⟩, fun u w' h => ?_⟩
    exact hmax (Cell.sq u w') (Finset.mem_filter.2 ⟨h, rfl⟩)
  | triX _ _ => simp [isSq] at hc
  | triY _ _ => simp [isSq] at hc

/-- a cell that can join the hole, with a shell of the larger hole at most one cell larger -/
def GrowOK (H S : Finset Cell) : Prop :=
  ∃ x ∉ H, (∃ h ∈ H, Adj x h) ∧ ∃ S', IsShell (insert x H) S' ∧ S'.card ≤ S.card + 1

theorem growOK_of_A {H S : Finset Cell} (hS : IsShell H S) {x y h : Cell}
    (hx : x ∉ H) (hh : h ∈ H) (hxh : Adj x h) (hnb : ∀ c, Adj x c → c ∈ H ∨ c = y) :
    GrowOK H S :=
  ⟨x, hx, ⟨h, hh, hxh⟩, S.erase x, growA hS hx hh hxh hnb,
    (Finset.card_erase_le).trans (Nat.le_succ _)⟩

theorem growOK_of_B {H S : Finset Cell} (hS : IsShell H S)
    {x y z p q h p1 q1 h2 p2 q2 : Cell}
    (hx : x ∉ H) (hy : y ∉ H) (hz : z ∉ H) (hp : p ∉ H) (hq : q ∉ H)
    (hh : h ∈ H) (hh2 : h2 ∈ H)
    (hnb : ∀ c, Adj x c → c ∈ H ∨ c = y ∨ c = z)
    (hxh : Adj x h) (hxy : Adj x y) (hxz : Adj x z)
    (hyp : Adj y p) (hpq : Adj p q) (hqz : Adj q z)
    (hyp1 : Adj y p1) (hpq1 : Adj p1 q1) (hqh1 : Adj q1 h)
    (hzp2 : Adj z p2) (hpq2 : Adj p2 q2) (hqh2 : Adj q2 h2)
    (hpx : p ≠ x) (hqx : q ≠ x) (hp1x : p1 ≠ x) (hq1x : q1 ≠ x) (hp2x : p2 ≠ x)
    (hq2x : q2 ≠ x) : GrowOK H S :=
  ⟨x, hx, ⟨h, hh, hxh⟩, growB hS hx hy hz hp hq hh hh2 hnb hxh hxy hxz hyp hpq hqz hyp1 hpq1
    hqh1 hzp2 hpq2 hqh2 hpx hqx hp1x hq1x hp2x hq2x⟩


/-- the top column analysis when the chosen top square has even index sum -/
theorem local_plus {H S : Finset Cell} (hH : EdgeConnected H) (h3 : 3 ≤ H.card)
    (hS : IsShell H S) {U v : ℤ} (hp : (U + v) % 2 = 0)
    (hsq : ∀ u w, Cell.sq u w ∈ H → u ≤ U)
    (hQ : Cell.sq U v ∈ H) (hQ2 : Cell.sq U (v - 2) ∉ H) : GrowOK H S := by
  have nsq : ∀ u w, U < u → Cell.sq u w ∉ H := fun u w hu hm => by
    have := hsq u w hm; omega
  have ntri : ∀ t, isSq t = false → U < tcol t → t ∉ H := fun t ht hu hm => by
    have := tri_col_le hH h3 hsq hm ht; omega
  by_cases hX : Cell.triX U v ∈ H
  · by_cases hu : Cell.triY (U + 1) (v - 1) ∈ H
    · by_cases hb : Cell.triY U (v - 1) ∈ H
      · -- both triangles of the lower gap: the square east of the top square joins
        have hnb : ∀ c, Adj (Cell.sq (U + 1) v) c →
            c ∈ H ∨ c = Cell.triY (U + 1) v ∨ c = Cell.triX (U + 1) v := by
          intro c hc
          rcases mem_nbrs_sq hc with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · left; simpa using hX
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hu
        exact growOK_of_B hS (x := Cell.sq (U + 1) v) (y := Cell.triY (U + 1) v)
          (z := Cell.triX (U + 1) v) (p := Cell.triY (U + 2) v) (q := Cell.sq (U + 2) v)
          (h := Cell.triX U v) (p1 := Cell.sq (U + 1) (v + 1)) (q1 := Cell.triX U (v + 1))
          (h2 := Cell.triY (U + 1) (v - 1)) (p2 := Cell.triX (U + 1) (v - 1))
          (q2 := Cell.sq (U + 1) (v - 1))
          (nsq _ _ (by omega)) (ntri _ rfl (by simp only [tcol]; omega))
          (ntri _ rfl (by simp only [tcol]; omega)) (ntri _ rfl (by simp only [tcol]; omega))
          (nsq _ _ (by omega)) hX hu hnb
          (adj_sq_X (by omega)) (adj_sq_Y (by omega)) (adj_sq_X (by omega))
          (adj_Y_Y (by omega)) (adj_Y_sq (by omega)) (adj_sq_X (by omega))
          (adj_Y_sq (by omega)) (adj_sq_X (by omega)) (adj_X_X (by omega))
          (adj_X_X (by omega)) (adj_X_sq (by omega)) (adj_sq_Y (by omega))
          (by simp) (by intro e; injection e <;> omega) (by intro e; injection e <;> omega)
          (by simp) (by simp) (by intro e; injection e <;> omega)
      · -- the upper triangle alone would be cut off from the hole
        exfalso
        obtain ⟨c, hc, huc⟩ := exists_adj_mem hH (by omega) hu
        rcases mem_nbrs_Y huc with rfl | rfl | rfl
        · exact nsq _ _ (by omega) hc
        · exact nsq _ _ (by omega) hc
        · have e : U + 1 - (1 - 2 * ((U + 1 + (v - 1)) % 2)) = U := by omega
          rw [e] at hc
          exact hb hc
    · by_cases hb : Cell.triY U (v - 1) ∈ H
      · -- the upper triangle of the lower gap joins at its free corner
        have hnb : ∀ c, Adj (Cell.triY (U + 1) (v - 1)) c →
            c ∈ H ∨ c = Cell.sq (U + 1) v ∨ c = Cell.sq (U + 1) (v - 1) := by
          intro c hc
          rcases mem_nbrs_Y hc with rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · right; left; congr 1 <;> omega
          · left
            have e : U + 1 - (1 - 2 * ((U + 1 + (v - 1)) % 2)) = U := by omega
            rw [e]; exact hb
        exact growOK_of_B hS (x := Cell.triY (U + 1) (v - 1)) (y := Cell.sq (U + 1) v)
          (z := Cell.sq (U + 1) (v - 1)) (p := Cell.triX (U + 1) v)
          (q := Cell.triX (U + 1) (v - 1)) (h := Cell.triY U (v - 1)) (p1 := Cell.triX U v)
          (q1 := Cell.sq U v) (h2 := Cell.triY U (v - 1)) (p2 := Cell.triX U (v - 1))
          (q2 := Cell.sq U (v - 1))
          hu (nsq _ _ (by omega)) (nsq _ _ (by omega))
          (ntri _ rfl (by simp only [tcol]; omega)) (ntri _ rfl (by simp only [tcol]; omega))
          hb hb hnb
          (adj_Y_Y (by omega)) (adj_Y_sq (by omega)) (adj_Y_sq (by omega))
          (adj_sq_X (by omega)) (adj_X_X (by omega)) (adj_X_sq (by omega))
          (adj_sq_X (by omega)) (adj_X_sq (by omega)) (adj_sq_Y (by omega))
          (adj_sq_X (by omega)) (adj_X_sq (by omega)) (adj_sq_Y (by omega))
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      · by_cases hQm : Cell.sq U (v - 1) ∈ H
        · -- the lower triangle of the lower gap has two sides on the hole
          have hnb : ∀ c, Adj (Cell.triY U (v - 1)) c → c ∈ H ∨ c = Cell.triY (U + 1) (v - 1) := by
            intro c hc
            rcases mem_nbrs_Y hc with rfl | rfl | rfl
            · exact Or.inl hQm
            · left; simpa using hQ
            · right; congr 1 <;> omega
          exact growOK_of_A hS hb hQ (adj_Y_sq (by omega)) hnb
        · by_cases hXm : Cell.triX U (v - 1) ∈ H
          · -- the forced step: the square two places down would be in the hole
            exfalso
            obtain ⟨k, -, hk, s, hsH, hss, hks⟩ := support hH h3 hXm rfl
            have hpart : partner (Cell.triX U (v - 1)) = Cell.triX U (v - 2) := by
              simp only [partner, sg]
              congr 1
              omega
            rw [hpart] at hk
            cases s with
            | sq a b =>
              rcases hk with rfl | rfl
              · rcases mem_nbrs_X hks with e | e | e
                · simp only [Cell.sq.injEq] at e
                  obtain ⟨rfl, rfl⟩ := e
                  exact hQm hsH
                · simp only [Cell.sq.injEq] at e
                  obtain ⟨rfl, rfl⟩ := e
                  exact nsq _ _ (by omega) hsH
                · simp at e
              · rcases mem_nbrs_X hks with e | e | e
                · simp only [Cell.sq.injEq] at e
                  obtain ⟨rfl, rfl⟩ := e
                  exact hQ2 hsH
                · simp only [Cell.sq.injEq] at e
                  obtain ⟨rfl, rfl⟩ := e
                  exact nsq _ _ (by omega) hsH
                · simp at e
            | triX _ _ => simp [isSq] at hss
            | triY _ _ => simp [isSq] at hss
          · -- the lower triangle of the lower gap joins at its free corner
            have hnb : ∀ c, Adj (Cell.triY U (v - 1)) c →
                c ∈ H ∨ c = Cell.triY (U + 1) (v - 1) ∨ c = Cell.sq U (v - 1) := by
              intro c hc
              rcases mem_nbrs_Y hc with rfl | rfl | rfl
              · exact Or.inr (Or.inr rfl)
              · left; simpa using hQ
              · right; left; congr 1 <;> omega
            exact growOK_of_B hS (x := Cell.triY U (v - 1)) (y := Cell.triY (U + 1) (v - 1))
              (z := Cell.sq U (v - 1)) (p := Cell.sq (U + 1) (v - 1))
              (q := Cell.triX U (v - 1)) (h := Cell.sq U v) (p1 := Cell.sq (U + 1) v)
              (q1 := Cell.triX U v) (h2 := Cell.sq U v) (p2 := Cell.triX (U - 1) (v - 1))
              (q2 := Cell.triX (U - 1) v)
              hb hu hQm (nsq _ _ (by omega)) hXm hQ hQ hnb
              (adj_Y_sq (by omega)) (adj_Y_Y (by omega)) (adj_Y_sq (by omega))
              (adj_Y_sq (by omega)) (adj_sq_X (by omega)) (adj_X_sq (by omega))
              (adj_Y_sq (by omega)) (adj_sq_X (by omega)) (adj_X_sq (by omega))
              (adj_sq_X (by omega)) (adj_X_X (by omega)) (adj_X_sq (by omega))
              (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · by_cases hX1 : Cell.triX U (v + 1) ∈ H
    · -- the lower triangle of the upper gap has two sides on the hole
      have hnb : ∀ c, Adj (Cell.triX U v) c → c ∈ H ∨ c = Cell.sq (U + 1) v := by
        intro c hc
        rcases mem_nbrs_X hc with rfl | rfl | rfl
        · exact Or.inl hQ
        · exact Or.inr rfl
        · left
          have e : v + (1 - 2 * ((U + v) % 2)) = v + 1 := by omega
          rw [e]; exact hX1
      exact growOK_of_A hS hX hQ (adj_X_sq (by omega)) hnb
    · -- the lower triangle of the upper gap joins at its free corner
      have hnb : ∀ c, Adj (Cell.triX U v) c →
          c ∈ H ∨ c = Cell.triX U (v + 1) ∨ c = Cell.sq (U + 1) v := by
        intro c hc
        rcases mem_nbrs_X hc with rfl | rfl | rfl
        · exact Or.inl hQ
        · exact Or.inr (Or.inr rfl)
        · right; left; congr 1 <;> omega
      exact growOK_of_B hS (x := Cell.triX U v) (y := Cell.triX U (v + 1))
        (z := Cell.sq (U + 1) v) (p := Cell.sq (U + 1) (v + 1)) (q := Cell.triY (U + 1) v)
        (h := Cell.sq U v) (p1 := Cell.sq U (v + 1)) (q1 := Cell.triY U v)
        (h2 := Cell.sq U v) (p2 := Cell.triY (U + 1) (v - 1)) (q2 := Cell.triY U (v - 1))
        hX hX1 (nsq _ _ (by omega)) (nsq _ _ (by omega))
        (ntri _ rfl (by simp only [tcol]; omega)) hQ hQ hnb
        (adj_X_sq (by omega)) (adj_X_X (by omega)) (adj_X_sq (by omega))
        (adj_X_sq (by omega)) (adj_sq_Y (by omega)) (adj_Y_sq (by omega))
        (adj_X_sq (by omega)) (adj_sq_Y (by omega)) (adj_Y_sq (by omega))
        (adj_sq_Y (by omega)) (adj_Y_Y (by omega)) (adj_Y_sq (by omega))
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)


/-- the top column analysis when the chosen top square has odd index sum -/
theorem local_minus {H S : Finset Cell} (hH : EdgeConnected H) (h3 : 3 ≤ H.card)
    (hS : IsShell H S) {U v : ℤ} (hp : (U + v) % 2 = 1)
    (hsq : ∀ u w, Cell.sq u w ∈ H → u ≤ U)
    (hQ : Cell.sq U v ∈ H) (hQ2 : Cell.sq U (v + 2) ∉ H) : GrowOK H S := by
  have nsq : ∀ u w, U < u → Cell.sq u w ∉ H := fun u w hu hm => by
    have := hsq u w hm; omega
  have ntri : ∀ t, isSq t = false → U < tcol t → t ∉ H := fun t ht hu hm => by
    have := tri_col_le hH h3 hsq hm ht; omega
  by_cases hX : Cell.triX U v ∈ H
  · by_cases hu : Cell.triY (U + 1) v ∈ H
    · by_cases hb : Cell.triY U v ∈ H
      · -- both triangles of the upper gap: the square east of the top square joins
        have hnb : ∀ c, Adj (Cell.sq (U + 1) v) c →
            c ∈ H ∨ c = Cell.triX (U + 1) v ∨ c = Cell.triY (U + 1) (v - 1) := by
          intro c hc
          rcases mem_nbrs_sq hc with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · left; simpa using hX
          · exact Or.inl hu
          · exact Or.inr (Or.inr rfl)
        exact growOK_of_B hS (x := Cell.sq (U + 1) v) (y := Cell.triX (U + 1) v)
          (z := Cell.triY (U + 1) (v - 1)) (p := Cell.sq (U + 2) v)
          (q := Cell.triY (U + 2) (v - 1)) (h := Cell.triY (U + 1) v)
          (p1 := Cell.triX (U + 1) (v + 1)) (q1 := Cell.sq (U + 1) (v + 1))
          (h2 := Cell.triX U v) (p2 := Cell.sq (U + 1) (v - 1)) (q2 := Cell.triX U (v - 1))
          (nsq _ _ (by omega)) (ntri _ rfl (by simp only [tcol]; omega))
          (ntri _ rfl (by simp only [tcol]; omega)) (nsq _ _ (by omega))
          (ntri _ rfl (by simp only [tcol]; omega)) hu hX hnb
          (adj_sq_Y (by omega)) (adj_sq_X (by omega)) (adj_sq_Y (by omega))
          (adj_X_sq (by omega)) (adj_sq_Y (by omega)) (adj_Y_Y (by omega))
          (adj_X_X (by omega)) (adj_X_sq (by omega)) (adj_sq_Y (by omega))
          (adj_Y_sq (by omega)) (adj_sq_X (by omega)) (adj_X_X (by omega))
          (by intro e; injection e <;> omega) (by simp) (by simp)
          (by intro e; injection e <;> omega) (by intro e; injection e <;> omega) (by simp)
      · -- the upper triangle alone would be cut off from the hole
        exfalso
        obtain ⟨c, hc, huc⟩ := exists_adj_mem hH (by omega) hu
        rcases mem_nbrs_Y huc with rfl | rfl | rfl
        · exact nsq _ _ (by omega) hc
        · exact nsq _ _ (by omega) hc
        · have e : U + 1 - (1 - 2 * ((U + 1 + v) % 2)) = U := by omega
          rw [e] at hc
          exact hb hc
    · by_cases hb : Cell.triY U v ∈ H
      · -- the right triangle of the upper gap joins at its free corner
        have hnb : ∀ c, Adj (Cell.triY (U + 1) v) c →
            c ∈ H ∨ c = Cell.sq (U + 1) (v + 1) ∨ c = Cell.sq (U + 1) v := by
          intro c hc
          rcases mem_nbrs_Y hc with rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · left
            have e : U + 1 - (1 - 2 * ((U + 1 + v) % 2)) = U := by omega
            rw [e]; exact hb
        exact growOK_of_B hS (x := Cell.triY (U + 1) v) (y := Cell.sq (U + 1) (v + 1))
          (z := Cell.sq (U + 1) v) (p := Cell.triX (U + 1) (v + 1))
          (q := Cell.triX (U + 1) v) (h := Cell.triY U v) (p1 := Cell.triX U (v + 1))
          (q1 := Cell.sq U (v + 1)) (h2 := Cell.triY U v) (p2 := Cell.triX U v)
          (q2 := Cell.sq U v)
          hu (nsq _ _ (by omega)) (nsq _ _ (by omega))
          (ntri _ rfl (by simp only [tcol]; omega)) (ntri _ rfl (by simp only [tcol]; omega))
          hb hb hnb
          (adj_Y_Y (by omega)) (adj_Y_sq (by omega)) (adj_Y_sq (by omega))
          (adj_sq_X (by omega)) (adj_X_X (by omega)) (adj_X_sq (by omega))
          (adj_sq_X (by omega)) (adj_X_sq (by omega)) (adj_sq_Y (by omega))
          (adj_sq_X (by omega)) (adj_X_sq (by omega)) (adj_sq_Y (by omega))
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      · by_cases hQp : Cell.sq U (v + 1) ∈ H
        · -- the left triangle of the upper gap has two sides on the hole
          have hnb : ∀ c, Adj (Cell.triY U v) c → c ∈ H ∨ c = Cell.triY (U + 1) v := by
            intro c hc
            rcases mem_nbrs_Y hc with rfl | rfl | rfl
            · exact Or.inl hQ
            · exact Or.inl hQp
            · right; congr 1 <;> omega
          exact growOK_of_A hS hb hQ (adj_Y_sq (by omega)) hnb
        · by_cases hXp : Cell.triX U (v + 1) ∈ H
          · -- the forced step: the square two places up would be in the hole
            exfalso
            obtain ⟨k, -, hk, s, hsH, hss, hks⟩ := support hH h3 hXp rfl
            have hpart : partner (Cell.triX U (v + 1)) = Cell.triX U (v + 2) := by
              simp only [partner, sg]
              congr 1
              omega
            rw [hpart] at hk
            cases s with
            | sq a b =>
              rcases hk with rfl | rfl
              · rcases mem_nbrs_X hks with e | e | e
                · simp only [Cell.sq.injEq] at e
                  obtain ⟨rfl, rfl⟩ := e
                  exact hQp hsH
                · simp only [Cell.sq.injEq] at e
                  obtain ⟨rfl, rfl⟩ := e
                  exact nsq _ _ (by omega) hsH
                · simp at e
              · rcases mem_nbrs_X hks with e | e | e
                · simp only [Cell.sq.injEq] at e
                  obtain ⟨rfl, rfl⟩ := e
                  exact hQ2 hsH
                · simp only [Cell.sq.injEq] at e
                  obtain ⟨rfl, rfl⟩ := e
                  exact nsq _ _ (by omega) hsH
                · simp at e
            | triX _ _ => simp [isSq] at hss
            | triY _ _ => simp [isSq] at hss
          · -- the left triangle of the upper gap joins at its free corner
            have hnb : ∀ c, Adj (Cell.triY U v) c →
                c ∈ H ∨ c = Cell.triY (U + 1) v ∨ c = Cell.sq U (v + 1) := by
              intro c hc
              rcases mem_nbrs_Y hc with rfl | rfl | rfl
              · exact Or.inl hQ
              · exact Or.inr (Or.inr rfl)
              · right; left; congr 1 <;> omega
            exact growOK_of_B hS (x := Cell.triY U v) (y := Cell.triY (U + 1) v)
              (z := Cell.sq U (v + 1)) (p := Cell.sq (U + 1) (v + 1))
              (q := Cell.triX U (v + 1)) (h := Cell.sq U v) (p1 := Cell.sq (U + 1) v)
              (q1 := Cell.triX U v) (h2 := Cell.sq U v) (p2 := Cell.triX (U - 1) (v + 1))
              (q2 := Cell.triX (U - 1) v)
              hb hu hQp (nsq _ _ (by omega)) hXp hQ hQ hnb
              (adj_Y_sq (by omega)) (adj_Y_Y (by omega)) (adj_Y_sq (by omega))
              (adj_Y_sq (by omega)) (adj_sq_X (by omega)) (adj_X_sq (by omega))
              (adj_Y_sq (by omega)) (adj_sq_X (by omega)) (adj_X_sq (by omega))
              (adj_sq_X (by omega)) (adj_X_X (by omega)) (adj_X_sq (by omega))
              (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · by_cases hX1 : Cell.triX U (v - 1) ∈ H
    · -- the upper triangle of the lower gap has two sides on the hole
      have hnb : ∀ c, Adj (Cell.triX U v) c → c ∈ H ∨ c = Cell.sq (U + 1) v := by
        intro c hc
        rcases mem_nbrs_X hc with rfl | rfl | rfl
        · exact Or.inl hQ
        · exact Or.inr rfl
        · left
          have e : v + (1 - 2 * ((U + v) % 2)) = v - 1 := by omega
          rw [e]; exact hX1
      exact growOK_of_A hS hX hQ (adj_X_sq (by omega)) hnb
    · -- the upper triangle of the lower gap joins at its free corner
      have hnb : ∀ c, Adj (Cell.triX U v) c →
          c ∈ H ∨ c = Cell.triX U (v - 1) ∨ c = Cell.sq (U + 1) v := by
        intro c hc
        rcases mem_nbrs_X hc with rfl | rfl | rfl
        · exact Or.inl hQ
        · exact Or.inr (Or.inr rfl)
        · right; left; congr 1 <;> omega
      exact growOK_of_B hS (x := Cell.triX U v) (y := Cell.triX U (v - 1))
        (z := Cell.sq (U + 1) v) (p := Cell.sq (U + 1) (v - 1))
        (q := Cell.triY (U + 1) (v - 1)) (h := Cell.sq U v) (p1 := Cell.sq U (v - 1))
        (q1 := Cell.triY U (v - 1)) (h2 := Cell.sq U v) (p2 := Cell.triY (U + 1) v)
        (q2 := Cell.triY U v)
        hX hX1 (nsq _ _ (by omega)) (nsq _ _ (by omega))
        (ntri _ rfl (by simp only [tcol]; omega)) hQ hQ hnb
        (adj_X_sq (by omega)) (adj_X_X (by omega)) (adj_X_sq (by omega))
        (adj_X_sq (by omega)) (adj_sq_Y (by omega)) (adj_Y_sq (by omega))
        (adj_X_sq (by omega)) (adj_sq_Y (by omega)) (adj_Y_sq (by omega))
        (adj_sq_Y (by omega)) (adj_Y_Y (by omega)) (adj_Y_sq (by omega))
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- the growth theorem: a connected hole of at least three cells with a shell can take one
more cell, with a shell at most one cell larger -/
theorem grow_ok {H S : Finset Cell} (hH : EdgeConnected H) (h3 : 3 ≤ H.card) (hS : IsShell H S) :
    GrowOK H S := by
  classical
  obtain ⟨U, ⟨w0, hw0⟩, hsq⟩ := exists_top hH h3
  let row : Cell → ℤ := fun c => match c with
    | .sq _ w => w
    | .triX _ w => w
    | .triY _ w => w
  by_cases hE : ∃ w, Cell.sq U w ∈ H ∧ (U + w) % 2 = 0
  · obtain ⟨w1, hw1, hpw1⟩ := hE
    obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image
      (H.filter (fun c => ∃ w, c = Cell.sq U w ∧ (U + w) % 2 = 0)) row
      ⟨_, Finset.mem_filter.2 ⟨hw1, w1, rfl, hpw1⟩⟩
    obtain ⟨hcH, v, rfl, hp⟩ := Finset.mem_filter.1 hc
    refine local_plus hH h3 hS hp hsq hcH ?_
    intro hm
    have := hmin _ (Finset.mem_filter.2 ⟨hm, v - 2, rfl, by omega⟩)
    simp only [row] at this
    omega
  · push_neg at hE
    obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image
      (H.filter (fun c => ∃ w, c = Cell.sq U w)) row
      ⟨_, Finset.mem_filter.2 ⟨hw0, w0, rfl⟩⟩
    obtain ⟨hcH, v, rfl⟩ := Finset.mem_filter.1 hc
    have hp : (U + v) % 2 = 1 := by have := hE v hcH; omega
    refine local_minus hH h3 hS hp hsq hcH ?_
    intro hm
    have := hmax _ (Finset.mem_filter.2 ⟨hm, v + 2, rfl⟩)
    simp only [row] at this
    omega


/-- a list in which every cell shares a side with some later cell -/
def chainB : List Cell → Bool
  | [] => false
  | [_] => true
  | c :: d :: l => chainB (d :: l) && (d :: l).any (fun e => decide (e ∈ nbrs c))

theorem connected_of_chainB : ∀ l : List Cell, chainB l = true → EdgeConnected l.toFinset
  | [], h => by simp [chainB] at h
  | [c], _ => by
      refine connected_of_reach (r := c) (by simp) ?_
      intro x hx
      have hx' : x = c := by simpa using hx
      subst hx'
      exact Relation.ReflTransGen.refl
  | c :: d :: l, h => by
      simp only [chainB, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, e, he, hce⟩ := h
      have ih := connected_of_chainB (d :: l) h1
      rw [List.toFinset_cons]
      exact connected_insert ih (List.mem_toFinset.2 he) ((adj_iff c e).2 hce)

/-- the hole of the seed: a square and both triangles of the gap next to it -/
def seedHole : List Cell := [.sq 0 0, .triX 0 0, .triX 0 1]

/-- a shell of the seed hole, each cell sharing a side with a later one -/
def seedShell : List Cell :=
  [.triY 0 (-1), .triY 1 (-1), .sq 1 0, .triY 1 0, .sq 1 1, .triY 1 1, .triY 0 1, .sq 0 1,
    .triY 0 0, .triY (-1) 0, .triX (-1) 0, .sq (-1) 0]

theorem seed : ∃ H S : Finset Cell, H.card = 3 ∧ EdgeConnected H ∧ IsShell H S := by
  have hdis : ∀ c ∈ seedShell, c ∉ seedHole := by decide
  have hcor : ∀ h ∈ seedHole, ∀ c ∈ nbrs h, c ∉ seedHole → c ∈ seedShell := by decide
  refine ⟨seedHole.toFinset, seedShell.toFinset, by decide,
    connected_of_chainB _ (by decide), connected_of_chainB _ (by decide), ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro c h1 h2
    exact hdis c (List.mem_toFinset.1 h1) (List.mem_toFinset.1 h2)
  · intro c hc
    obtain ⟨hcH, h, hh, hhc⟩ := hc
    rw [adj_iff] at hhc
    exact Finset.mem_coe.2 (List.mem_toFinset.2 (hcor h (List.mem_toFinset.1 hh) c hhc
      (fun h' => hcH (List.mem_toFinset.2 h'))))

/-- the shell sizes of connected holes of `n` cells -/
def F (n : ℕ) : Set ℕ :=
  {k | ∃ H S : Finset Cell, H.card = n ∧ EdgeConnected H ∧ IsShell H S ∧ S.card = k}

theorem F_succ {n k : ℕ} (hn : 3 ≤ n) (hk : k ∈ F n) : ∃ k' ∈ F (n + 1), k' ≤ k + 1 := by
  obtain ⟨H, S, hHc, hH, hS, rfl⟩ := hk
  obtain ⟨x, hx, ⟨h, hh, hxh⟩, S', hS', hcard⟩ := grow_ok hH (by omega) hS
  refine ⟨S'.card, ⟨insert x H, S', ?_, connected_insert hH hh hxh, hS', rfl⟩, hcard⟩
  rw [Finset.card_insert_of_notMem hx, hHc]

theorem F_pred {n k : ℕ} (hn : 2 ≤ n) (hk : k ∈ F n) : ∃ k' ∈ F (n - 1), k' ≤ k + 1 := by
  obtain ⟨H, S, hHc, hH, hS, rfl⟩ := hk
  obtain ⟨b, hb, hHb, hSb⟩ := shrink hH (by omega) hS
  refine ⟨(insert b S).card, ⟨H.erase b, insert b S, ?_, hHb, hSb, rfl⟩,
    Finset.card_insert_le _ _⟩
  rw [Finset.card_erase_of_mem hb, hHc]

theorem F_nonempty (n : ℕ) (hn : 3 ≤ n) : (F n).Nonempty := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨H, S, h1, h2, h3⟩ := seed
    exact ⟨S.card, H, S, h1, h2, h3, rfl⟩
  | succ n hn ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk', -⟩ := F_succ hn hk
    exact ⟨k', hk'⟩

theorem main_proof : ∀ n : ℕ, 4 ≤ n → (a n : ℤ) - (a (n - 1) : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by
  intro n hn
  have m1 : a (n - 1) ∈ F (n - 1) := Nat.sInf_mem (F_nonempty (n - 1) (by omega))
  have m : a n ∈ F n := Nat.sInf_mem (F_nonempty n (by omega))
  obtain ⟨k1, hk1, hk1le⟩ := F_succ (n := n - 1) (by omega) m1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hk1
  have up : a n ≤ a (n - 1) + 1 := (Nat.sInf_le hk1).trans hk1le
  obtain ⟨k2, hk2, hk2le⟩ := F_pred (by omega : 2 ≤ n) m
  have down : a (n - 1) ≤ a n + 1 := (Nat.sInf_le hk2).trans hk2le
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

end SnubShell

theorem OMA.solution : type_of% @OMA.S_oeis_a396859.main := SnubShell.main_proof
