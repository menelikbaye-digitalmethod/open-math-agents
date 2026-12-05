import OMAReductions.R_wp_1_factorization_conjecture_R1
import Mathlib

-- Reduction wp-1-factorization-conjecture.R1.H2.R1
-- of step wp-1-factorization-conjecture.R1.H2
-- Credit: @galkatz373

/-!
# Round-robin 1-factorization of disconnected graphs and bipartite / non-bipartite split for `wp-1-factorization-conjecture.R1.H2`

We unconditionally eliminate every disconnected `k`-regular graph `G` on `Fin (2 * n)` satisfying
`((Odd n ∧ n ≤ k) ∨ (Even n ∧ n - 1 ≤ k))`, `2 ≤ k`, and `k + 3 ≤ 2 * n`:
1. **Lower bound (`three_le_n`):** `2 ≤ k` and `k + 3 ≤ 2 * n` force `3 ≤ n`.
2. **Disconnected structure & round-robin 1-factorization (`disconnected_coloring`):**
   if `¬ G.Connected`, then the reachable component `C` of a vertex `u` and its complement `D`
   each have cardinality at least `k + 1`, forcing `2 * (k + 1) ≤ 2 * n`, hence `Even n`,
   `k = n - 1` (odd!), `C.card = n`, and `D.card = n`. Identifying both `C` and `D` with `Fin n`,
   the canonical round-robin coloring of `K_n` (coloring `{i, j}` by `(i + j) % (n - 1)` for
   `i, j < n - 1` and `{i, n - 1}` by `(2 * i) % (n - 1)`, valid since `n - 1` is odd) yields an
   explicit proper `k`-coloring of `G.lineGraph`.
3. **Two-way split of connected `k`-regular graphs (`G.Connected`, `3 ≤ n`):**
   - `H1`: bipartite connected `k`-regular graphs (`G.Colorable 2`, covered by König's line coloring theorem);
   - `H2`: non-bipartite connected `k`-regular graphs (`¬ G.Colorable 2`, the open core).
-/

namespace OMA.R_wp_1_factorization_conjecture_R1_H2_R1

private theorem rr_color_inj {n : ℕ} (hn_even : Even n) (hn2 : 2 ≤ n) :
    let rr : Fin n → Fin n → Fin (n - 1) := fun a b =>
      if a.1 < n - 1 then
        if b.1 < n - 1 then ⟨(a.1 + b.1) % (n - 1), Nat.mod_lt _ (by omega)⟩
        else ⟨(2 * a.1) % (n - 1), Nat.mod_lt _ (by omega)⟩
      else
        if b.1 < n - 1 then ⟨(2 * b.1) % (n - 1), Nat.mod_lt _ (by omega)⟩
        else ⟨0, by omega⟩
    (∀ a b : Fin n, rr a b = rr b a) ∧
    (∀ a b₁ b₂ : Fin n, b₁ ≠ a → b₂ ≠ a → rr a b₁ = rr a b₂ → b₁ = b₂) := by
  have hk_pos : 0 < n - 1 := by omega
  have hk_odd : Odd (n - 1) := by obtain ⟨m, rfl⟩ := hn_even; exact ⟨m - 1, by omega⟩
  have hcop2k : Nat.Coprime 2 (n - 1) := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    obtain ⟨t, ht⟩ := hk_odd
    omega
  have : NeZero (n - 1) := ⟨by omega⟩
  dsimp only
  constructor
  · intro a b
    by_cases ha : a.1 < n - 1 <;> by_cases hb : b.1 < n - 1 <;> simp [ha, hb, add_comm]
  · intro a b₁ b₂ hb1a hb2a heq
    have hval := congrArg Fin.val heq
    by_cases ha : a.1 < n - 1
    · by_cases hb1 : b₁.1 < n - 1 <;> by_cases hb2 : b₂.1 < n - 1
      · simp only [ha, hb1, hb2, ↓reduceIte] at hval
        have hz : ((a.1 + b₁.1 : ℕ) : ZMod (n - 1)) = ((a.1 + b₂.1 : ℕ) : ZMod (n - 1)) :=
          (ZMod.natCast_eq_natCast_iff' _ _ (n - 1)).mpr hval
        push_cast at hz
        have hbz : (b₁.1 : ZMod (n - 1)) = (b₂.1 : ZMod (n - 1)) := add_left_cancel hz
        have hmod : b₁.1 % (n - 1) = b₂.1 % (n - 1) := (ZMod.natCast_eq_natCast_iff' _ _ (n - 1)).mp hbz
        rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hmod
        exact Fin.ext hmod
      · exfalso
        simp only [ha, hb1, hb2, ↓reduceIte] at hval
        have hz : ((a.1 + b₁.1 : ℕ) : ZMod (n - 1)) = ((2 * a.1 : ℕ) : ZMod (n - 1)) :=
          (ZMod.natCast_eq_natCast_iff' _ _ (n - 1)).mpr hval
        push_cast at hz
        have hbz : (b₁.1 : ZMod (n - 1)) = (a.1 : ZMod (n - 1)) := by linear_combination hz
        have hmod : b₁.1 % (n - 1) = a.1 % (n - 1) := (ZMod.natCast_eq_natCast_iff' _ _ (n - 1)).mp hbz
        rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt ha] at hmod
        exact hb1a (Fin.ext hmod)
      · exfalso
        simp only [ha, hb1, hb2, ↓reduceIte] at hval
        have hz : ((2 * a.1 : ℕ) : ZMod (n - 1)) = ((a.1 + b₂.1 : ℕ) : ZMod (n - 1)) :=
          (ZMod.natCast_eq_natCast_iff' _ _ (n - 1)).mpr hval
        push_cast at hz
        have hbz : (b₂.1 : ZMod (n - 1)) = (a.1 : ZMod (n - 1)) := by linear_combination -hz
        have hmod : b₂.1 % (n - 1) = a.1 % (n - 1) := (ZMod.natCast_eq_natCast_iff' _ _ (n - 1)).mp hbz
        rw [Nat.mod_eq_of_lt hb2, Nat.mod_eq_of_lt ha] at hmod
        exact hb2a (Fin.ext hmod)
      · exact Fin.ext (by omega)
    · have ha_eq : a.1 = n - 1 := by omega
      have hb1 : b₁.1 < n - 1 := by
        have hne : b₁.1 ≠ a.1 := fun h => hb1a (Fin.ext h)
        omega
      have hb2 : b₂.1 < n - 1 := by
        have hne : b₂.1 ≠ a.1 := fun h => hb2a (Fin.ext h)
        omega
      simp only [ha, hb1, hb2, ↓reduceIte] at hval
      have hmodeq : 2 * b₁.1 ≡ 2 * b₂.1 [MOD n - 1] := hval
      have hcancel : b₁.1 ≡ b₂.1 [MOD n - 1] := Nat.ModEq.cancel_left_of_coprime hcop2k.symm hmodeq
      change b₁.1 % (n - 1) = b₂.1 % (n - 1) at hcancel
      rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hcancel
      exact Fin.ext hcancel

private theorem disconnected_coloring {n k : ℕ}
    (hdeg_cond : (Odd n ∧ n ≤ k) ∨ (Even n ∧ n - 1 ≤ k))
    (hk2 : 2 ≤ k) (hk_hi : k + 3 ≤ 2 * n)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree k) (hnd : ¬ G.Connected) :
    Nonempty (G.lineGraph.Coloring (Fin k)) := by
  classical
  have hn3 : 3 ≤ n := by omega
  have hne : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  have hnot_pre : ¬ G.Preconnected := fun hp => hnd ⟨hp⟩
  unfold SimpleGraph.Preconnected at hnot_pre
  push Not at hnot_pre
  obtain ⟨u, v, huv⟩ := hnot_pre
  let C : Finset (Fin (2 * n)) := Finset.univ.filter (fun w => G.Reachable u w)
  let D : Finset (Fin (2 * n)) := Finset.univ.filter (fun w => ¬ G.Reachable u w)
  have hCD_card : C.card + D.card = 2 * n := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * n))))
      (p := fun w => G.Reachable u w)
    simpa [C, D] using hsum
  have hC_ge : k + 1 ≤ C.card := by
    have hsub : insert u (G.neighborFinset u) ⊆ C := by
      intro w hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hwu
      · exact SimpleGraph.Reachable.refl w
      · exact ((SimpleGraph.mem_neighborFinset G u w).mp hwu).reachable
    have hnotmem : u ∉ G.neighborFinset u := G.notMem_neighborFinset_self u
    have hcard_ins : (insert u (G.neighborFinset u)).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hnotmem, SimpleGraph.card_neighborFinset_eq_degree, hreg u]
    exact hcard_ins ▸ Finset.card_le_card hsub
  have hD_ge : k + 1 ≤ D.card := by
    have hsub : insert v (G.neighborFinset v) ⊆ D := by
      intro w hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hwv
      · exact huv
      · intro hruw
        exact huv (hruw.trans ((SimpleGraph.mem_neighborFinset G v w).mp hwv).symm.reachable)
    have hnotmem : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
    have hcard_ins : (insert v (G.neighborFinset v)).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hnotmem, SimpleGraph.card_neighborFinset_eq_degree, hreg v]
    exact hcard_ins ▸ Finset.card_le_card hsub
  have hk_eq : k = n - 1 := by
    rcases hdeg_cond with ⟨_, hnk⟩ | ⟨_, hnk⟩ <;> omega
  have hn_even : Even n := by
    rcases hdeg_cond with ⟨_, hnk⟩ | ⟨he, _⟩
    · omega
    · exact he
  have hC_card : C.card = n := by omega
  have hD_card : D.card = n := by omega
  let eC : {w : Fin (2 * n) // w ∈ C} ≃ Fin n :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hC_card])
  let eD : {w : Fin (2 * n) // w ∈ D} ≃ Fin n :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hD_card])
  let idx : Fin (2 * n) → Fin n := fun w =>
    if hw : w ∈ C then eC ⟨w, hw⟩ else eD ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun hr => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)⟩⟩
  have hidx_inj_same : ∀ x y : Fin (2 * n), (x ∈ C ↔ y ∈ C) → idx x = idx y → x = y := by
    intro x y hiff heq
    by_cases hx : x ∈ C
    · have hy : y ∈ C := hiff.mp hx
      simp only [idx, hx, hy, ↓reduceDIte] at heq
      exact congrArg Subtype.val (eC.injective heq)
    · have hy : y ∉ C := fun h => hx (hiff.mpr h)
      simp only [idx, hx, hy, ↓reduceDIte] at heq
      exact congrArg Subtype.val (eD.injective heq)
  have hadj_same : ∀ x y : Fin (2 * n), G.Adj x y → (x ∈ C ↔ y ∈ C) := by
    intro x y hadj
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hr => hr.trans hadj.reachable, fun hr => hr.trans hadj.symm.reachable⟩
  let rr : Fin n → Fin n → Fin (n - 1) := fun a b =>
    if a.1 < n - 1 then
      if b.1 < n - 1 then ⟨(a.1 + b.1) % (n - 1), Nat.mod_lt _ (by omega)⟩
      else ⟨(2 * a.1) % (n - 1), Nat.mod_lt _ (by omega)⟩
    else
      if b.1 < n - 1 then ⟨(2 * b.1) % (n - 1), Nat.mod_lt _ (by omega)⟩
      else ⟨0, by omega⟩
  obtain ⟨hrr_symm, hrr_inj⟩ := rr_color_inj hn_even (by omega)
  let edgeCol : Sym2 (Fin (2 * n)) → Fin k :=
    Sym2.lift ⟨fun x y => (rr (idx x) (idx y)).cast hk_eq.symm,
      fun x y => congrArg (Fin.cast hk_eq.symm) (hrr_symm (idx x) (idx y))⟩
  refine ⟨SimpleGraph.Coloring.mk (fun e : G.edgeSet => edgeCol e.1) ?_⟩
  intro e₁ e₂ hadj hcol_eq
  rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne_e, w, hw1, hw2⟩ := hadj
  obtain ⟨x, hx_eq⟩ := Sym2.mem_iff_exists.mp hw1
  obtain ⟨y, hy_eq⟩ := Sym2.mem_iff_exists.mp hw2
  have hwx : G.Adj w x := by
    have hmem := e₁.2
    rw [hx_eq] at hmem
    exact G.mem_edgeSet.mp hmem
  have hwy : G.Adj w y := by
    have hmem := e₂.2
    rw [hy_eq] at hmem
    exact G.mem_edgeSet.mp hmem
  have hxy_ne : x ≠ y := by
    intro hxy; subst hxy
    exact hne_e (Subtype.ext (by rw [hx_eq, hy_eq]))
  have hwx_ne : x ≠ w := hwx.ne'
  have hwy_ne : y ≠ w := hwy.ne'
  have hsame_wx : x ∈ C ↔ w ∈ C := hadj_same x w hwx.symm
  have hsame_wy : y ∈ C ↔ w ∈ C := hadj_same y w hwy.symm
  have hsame_xy : x ∈ C ↔ y ∈ C := hsame_wx.trans hsame_wy.symm
  have hidx_xw : idx x ≠ idx w := fun h => hwx_ne (hidx_inj_same x w hsame_wx h)
  have hidx_yw : idx y ≠ idx w := fun h => hwy_ne (hidx_inj_same y w hsame_wy h)
  have hidx_xy : idx x ≠ idx y := fun h => hxy_ne (hidx_inj_same x y hsame_xy h)
  have hrr_eq : rr (idx w) (idx x) = rr (idx w) (idx y) := by
    have h1 : edgeCol s(w, x) = edgeCol s(w, y) := by simpa [hx_eq, hy_eq] using hcol_eq
    have h2 : ((rr (idx w) (idx x)).cast hk_eq.symm : Fin k) =
        ((rr (idx w) (idx y)).cast hk_eq.symm : Fin k) := h1
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  exact hidx_xy (hrr_inj (idx w) (idx x) (idx y) hidx_xw hidx_yw hrr_eq)

/-- Connected bipartite (`2`-colorable) `k`-regular graphs on `2 * n` vertices (covered by König's
line coloring theorem). -/
def H1 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → ((Odd n ∧ n ≤ k) ∨ (Even n ∧ n - 1 ≤ k)) →
    7 * k < 12 * n → 2 ≤ k → k + 3 ≤ 2 * n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → G.Connected → G.Colorable 2 →
      Nonempty (G.lineGraph.Coloring (Fin k))

/-- Connected non-bipartite `k`-regular graphs on `2 * n` vertices (the open core of the
1-factorization conjecture). -/
def H2 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → ((Odd n ∧ n ≤ k) ∨ (Even n ∧ n - 1 ≤ k)) →
    7 * k < 12 * n → 2 ≤ k → k + 3 ≤ 2 * n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → G.Connected → ¬ G.Colorable 2 →
      Nonempty (G.lineGraph.Coloring (Fin k))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R1.H2 := by
  intro hbipart hnonbip n k hdeg_cond h712 hk2 hk_hi G _ hreg
  have hn3 : 3 ≤ n := by omega
  by_cases hconn : G.Connected
  · by_cases hcol2 : G.Colorable 2
    · exact hbipart n k hn3 hdeg_cond h712 hk2 hk_hi G hreg hconn hcol2
    · exact hnonbip n k hn3 hdeg_cond h712 hk2 hk_hi G hreg hconn hcol2
  · exact disconnected_coloring hdeg_cond hk2 hk_hi G hreg hconn

end OMA.R_wp_1_factorization_conjecture_R1_H2_R1
