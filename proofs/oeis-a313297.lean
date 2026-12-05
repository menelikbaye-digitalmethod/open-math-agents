import OMAStatements.S_oeis_a313297
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OeisA313297Proof

open Finset PowerSeries OMA.S_oeis_a313297

private abbrev Vertex := ℤ × ℤ × Fin 12

private def q0 : Fin 12 → ℤ × ℤ × ℤ
  | ⟨0, _⟩ => (0, 0, 0)
  | ⟨1, _⟩ => (11, 7, 6)
  | ⟨2, _⟩ => (10, 6, 5)
  | ⟨3, _⟩ => (1, 2, 0)
  | ⟨4, _⟩ => (9, 6, 4)
  | ⟨5, _⟩ => (2, 2, 1)
  | ⟨6, _⟩ => (8, 5, 4)
  | ⟨7, _⟩ => (3, 3, 1)
  | ⟨8, _⟩ => (7, 5, 3)
  | ⟨9, _⟩ => (4, 3, 2)
  | ⟨10, _⟩ => (6, 4, 3)
  | ⟨11, _⟩ => (5, 4, 2)

private def absI (z : ℤ) : ℤ := max z (-z)

private def q3 (v : Vertex) : ℤ :=
  let (x, y, s) := v
  let (c0, c1, c2) := q0 s
  max (absI (12 * y + c0)) (max (absI (x + 8 * y + c1)) (absI (-x + 7 * y + c2)))

private lemma fdist_nonneg (v : Vertex) : 0 ≤ q3 v := by
  rcases v with ⟨x, y, s⟩
  dsimp only [q3, absI]; omega

private lemma fdist_v0 : q3 v0 = 0 := by
  decide

private lemma fdist_zero_iff (v : Vertex) : q3 v ≤ 0 ↔ v = v0 := by
  constructor
  · rcases v with ⟨x, y, s⟩
    intro h
    fin_cases s <;> simp only [q3, absI, q0, max_le_iff] at h
    all_goals first
      | omega
      | (have hx : x = 0 := by omega
         have hy : y = 0 := by omega
         subst hx; subst hy; rfl)
  · rintro rfl
    simp [fdist_v0]

private lemma edge_lip :
    ∀ e ∈ OMA.S_oeis_a313297.E,
      let (c0, c1, c2) := q0 e.1
      let (d0, d1, d2) := q0 e.2.1
      let dx := e.2.2.1
      let dy := e.2.2.2;
      -1 ≤ 12 * dy + d0 - c0 ∧ 12 * dy + d0 - c0 ≤ 1 ∧
      -1 ≤ dx + 8 * dy + d1 - c1 ∧ dx + 8 * dy + d1 - c1 ≤ 1 ∧
      -1 ≤ -dx + 7 * dy + d2 - c2 ∧ -dx + 7 * dy + d2 - c2 ≤ 1 := by
  decide

private lemma q6 {a b : ℤ} (h1 : a - b ≤ 1) (h2 : b - a ≤ 1) :
    absI a ≤ absI b + 1 := by
  dsimp [absI]; omega

private lemma max3_le_add_one {a1 a2 a3 b1 b2 b3 : ℤ}
    (h1 : a1 ≤ b1 + 1) (h2 : a2 ≤ b2 + 1) (h3 : a3 ≤ b3 + 1) :
    max a1 (max a2 a3) ≤ max b1 (max b2 b3) + 1 := by
  omega

private lemma fdist_R_le {u v : Vertex} (h : R u v) :
    q3 v ≤ q3 u + 1 ∧ q3 u ≤ q3 v + 1 := by
  rcases u with ⟨ux, uy, us⟩
  rcases v with ⟨vx, vy, vs⟩
  rcases h with ⟨e, he, hus, hvs, hvx, hvy⟩
  have hlip := edge_lip e he
  dsimp only at hus hvs hvx hvy hlip
  subst hus; subst hvs; subst hvx; subst hvy
  dsimp only [q3]
  constructor
  · exact max3_le_add_one
      (q6 (by omega) (by omega))
      (q6 (by omega) (by omega))
      (q6 (by omega) (by omega))
  · exact max3_le_add_one
      (q6 (by omega) (by omega))
      (q6 (by omega) (by omega))
      (q6 (by omega) (by omega))

private lemma fdist_adj_le {u v : Vertex} (h : G.Adj u v) : q3 v ≤ q3 u + 1 := by
  rw [G, SimpleGraph.fromRel_adj] at h
  rcases h.2 with hr | hr
  · exact (fdist_R_le hr).1
  · exact (fdist_R_le hr).2

private lemma walk_fdist_le {u v : Vertex} (p : G.Walk u v) :
    q3 v ≤ q3 u + (p.length : ℤ) := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    have h1 := fdist_adj_le hadj
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private lemma fdist_ge_forms (x y : ℤ) (s : Fin 12) :
    let (c0, c1, c2) := q0 s
    let d := q3 (x, y, s)
    12 * y + c0 ≤ d ∧ -(12 * y + c0) ≤ d ∧
    x + 8 * y + c1 ≤ d ∧ -(x + 8 * y + c1) ≤ d ∧
    -x + 7 * y + c2 ≤ d ∧ -(-x + 7 * y + c2) ≤ d := by
  dsimp only [q3, absI]
  exact ⟨le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _),
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩

private lemma q5 {x y : ℤ} {s t : Fin 12} {dx dy : ℤ}
    (he : (s, t, dx, dy) ∈ OMA.S_oeis_a313297.E)
    (hne : (x, y, s) ≠ (x + dx, y + dy, t)) :
    G.Adj (x + dx, y + dy, t) (x, y, s) := by
  rw [G, SimpleGraph.fromRel_adj]
  exact ⟨hne.symm, Or.inr ⟨(s, t, dx, dy), he, rfl, rfl, rfl, rfl⟩⟩

private def upEdges : Fin 12 → (ℤ × ℤ × Fin 12) × (ℤ × ℤ × Fin 12)
  | ⟨0, _⟩ => ((0, -1, 1), (0, -1, 1))
  | ⟨1, _⟩ => ((0, 0, 2), (0, 0, 2))
  | ⟨2, _⟩ => ((-1, 0, 4), (0, 0, 4))
  | ⟨3, _⟩ => ((1, 0, 0), (1, 0, 0))
  | ⟨4, _⟩ => ((0, 0, 6), (1, 0, 6))
  | ⟨5, _⟩ => ((-1, 0, 3), (0, 0, 3))
  | ⟨6, _⟩ => ((-1, 0, 8), (0, 0, 8))
  | ⟨7, _⟩ => ((0, 0, 5), (1, 0, 5))
  | ⟨8, _⟩ => ((0, 0, 10), (1, 0, 10))
  | ⟨9, _⟩ => ((-1, 0, 7), (0, 0, 7))
  | ⟨10, _⟩ => ((-1, 0, 11), (0, 0, 11))
  | ⟨11, _⟩ => ((0, 0, 9), (1, 0, 9))

private def dnEdges : Fin 12 → (ℤ × ℤ × Fin 12) × (ℤ × ℤ × Fin 12)
  | ⟨0, _⟩ => ((-1, 0, 3), (-1, 0, 3))
  | ⟨1, _⟩ => ((0, 1, 0), (0, 1, 0))
  | ⟨2, _⟩ => ((0, 0, 1), (0, 0, 1))
  | ⟨3, _⟩ => ((0, 0, 5), (1, 0, 5))
  | ⟨4, _⟩ => ((0, 0, 2), (1, 0, 2))
  | ⟨5, _⟩ => ((-1, 0, 7), (0, 0, 7))
  | ⟨6, _⟩ => ((-1, 0, 4), (0, 0, 4))
  | ⟨7, _⟩ => ((0, 0, 9), (1, 0, 9))
  | ⟨8, _⟩ => ((0, 0, 6), (1, 0, 6))
  | ⟨9, _⟩ => ((-1, 0, 11), (0, 0, 11))
  | ⟨10, _⟩ => ((-1, 0, 8), (0, 0, 8))
  | ⟨11, _⟩ => ((0, 0, 10), (1, 0, 10))

private lemma lr_in_E : ∀ s : Fin 12,
    (s, s, -1, 0) ∈ OMA.S_oeis_a313297.E ∧ (s, s, 1, 0) ∈ OMA.S_oeis_a313297.E := by
  decide

private lemma up_in_E : ∀ s : Fin 12,
    let u := upEdges s
    (s, u.1.2.2, u.1.1, u.1.2.1) ∈ OMA.S_oeis_a313297.E ∧
    (s, u.2.2.2, u.2.1, u.2.2.1) ∈ OMA.S_oeis_a313297.E ∧
    (u.1.2.2 ≠ s ∨ u.1.1 ≠ 0 ∨ u.1.2.1 ≠ 0) ∧
    (u.2.2.2 ≠ s ∨ u.2.1 ≠ 0 ∨ u.2.2.1 ≠ 0) := by
  decide

private lemma dn_in_E : ∀ s : Fin 12,
    let d := dnEdges s
    (s, d.1.2.2, d.1.1, d.1.2.1) ∈ OMA.S_oeis_a313297.E ∧
    (s, d.2.2.2, d.2.1, d.2.2.1) ∈ OMA.S_oeis_a313297.E ∧
    (d.1.2.2 ≠ s ∨ d.1.1 ≠ 0 ∨ d.1.2.1 ≠ 0) ∧
    (d.2.2.2 ≠ s ∨ d.2.1 ≠ 0 ∨ d.2.2.1 ≠ 0) := by
  decide

private lemma site_cone_pos (x y : ℤ) (s : Fin 12)
    (h0 : 0 < 12 * y + (q0 s).1) :
    (x + 8 * y + (q0 s).2.1) + (-x + 7 * y + (q0 s).2.2) ≤ 2 * (12 * y + (q0 s).1) ∧
    0 < (x + 8 * y + (q0 s).2.1) + (-x + 7 * y + (q0 s).2.2) := by
  fin_cases s <;> dsimp only [q0] at h0 ⊢ <;> omega

private lemma site_cone_neg (x y : ℤ) (s : Fin 12)
    (h0 : 12 * y + (q0 s).1 < 0) :
    2 * (12 * y + (q0 s).1) ≤ (x + 8 * y + (q0 s).2.1) + (-x + 7 * y + (q0 s).2.2) ∧
    (x + 8 * y + (q0 s).2.1) + (-x + 7 * y + (q0 s).2.2) < 0 := by
  fin_cases s <;> dsimp only [q0] at h0 ⊢ <;> omega

private lemma up_step1_lt (x y : ℤ) (s : Fin 12)
    (h0 : 0 < 12 * y + (q0 s).1)
    (h1 : x + 8 * y + (q0 s).2.1 ≤ 12 * y + (q0 s).1)
    (h2 : -x + 7 * y + (q0 s).2.2 ≤ 12 * y + (q0 s).1)
    (h12 : -x + 7 * y + (q0 s).2.2 ≤ x + 8 * y + (q0 s).2.1) :
    let u := (upEdges s).1
    q3 (x + u.1, y + u.2.1, u.2.2) < q3 (x, y, s) := by
  have hgf := fdist_ge_forms x y s
  dsimp only [q3, absI] at hgf ⊢
  fin_cases s <;> simp only [upEdges, q0, max_lt_iff] at h0 h1 h2 h12 hgf ⊢ <;> omega

private lemma up_step2_lt (x y : ℤ) (s : Fin 12)
    (h0 : 0 < 12 * y + (q0 s).1)
    (h1 : x + 8 * y + (q0 s).2.1 ≤ 12 * y + (q0 s).1)
    (h2 : -x + 7 * y + (q0 s).2.2 ≤ 12 * y + (q0 s).1)
    (h12 : x + 8 * y + (q0 s).2.1 < -x + 7 * y + (q0 s).2.2) :
    let u := (upEdges s).2
    q3 (x + u.1, y + u.2.1, u.2.2) < q3 (x, y, s) := by
  have hgf := fdist_ge_forms x y s
  dsimp only [q3, absI] at hgf ⊢
  fin_cases s <;> simp only [upEdges, q0, max_lt_iff] at h0 h1 h2 h12 hgf ⊢ <;> omega

private lemma dn_step1_lt (x y : ℤ) (s : Fin 12)
    (h0 : 12 * y + (q0 s).1 < 0)
    (h1 : -(x + 8 * y + (q0 s).2.1) ≤ -(12 * y + (q0 s).1))
    (h2 : -(-x + 7 * y + (q0 s).2.2) ≤ -(12 * y + (q0 s).1))
    (h12 : -(x + 8 * y + (q0 s).2.1) ≤ -(-x + 7 * y + (q0 s).2.2)) :
    let u := (dnEdges s).1
    q3 (x + u.1, y + u.2.1, u.2.2) < q3 (x, y, s) := by
  have hgf := fdist_ge_forms x y s
  dsimp only [q3, absI] at hgf ⊢
  fin_cases s <;> simp only [dnEdges, q0, max_lt_iff] at h0 h1 h2 h12 hgf ⊢ <;> omega

private lemma dn_step2_lt (x y : ℤ) (s : Fin 12)
    (h0 : 12 * y + (q0 s).1 < 0)
    (h1 : -(x + 8 * y + (q0 s).2.1) ≤ -(12 * y + (q0 s).1))
    (h2 : -(-x + 7 * y + (q0 s).2.2) ≤ -(12 * y + (q0 s).1))
    (h12 : -(-x + 7 * y + (q0 s).2.2) < -(x + 8 * y + (q0 s).2.1)) :
    let u := (dnEdges s).2
    q3 (x + u.1, y + u.2.1, u.2.2) < q3 (x, y, s) := by
  have hgf := fdist_ge_forms x y s
  dsimp only [q3, absI] at hgf ⊢
  fin_cases s <;> simp only [dnEdges, q0, max_lt_iff] at h0 h1 h2 h12 hgf ⊢ <;> omega

private lemma exists_adj_lt (v : Vertex) (hv : 0 < q3 v) :
    ∃ w : Vertex, G.Adj w v ∧ q3 w < q3 v := by
  rcases v with ⟨x, y, s⟩
  have hgf := fdist_ge_forms x y s
  dsimp only at hgf
  have hneL : (x, y, s) ≠ (x + (-1), y + 0, s) := by
    intro h; simp only [Prod.mk.injEq] at h; omega
  have hneR : (x, y, s) ≠ (x + 1, y + 0, s) := by
    intro h; simp only [Prod.mk.injEq] at h; omega
  by_cases hf0p : 0 < 12 * y + (q0 s).1
  · have hcone := site_cone_pos x y s hf0p
    by_cases hL : 12 * y + (q0 s).1 < x + 8 * y + (q0 s).2.1
    · refine ⟨(x + (-1), y + 0, s), q5 (lr_in_E s).1 hneL, ?_⟩
      simp only [q3, absI, max_lt_iff]
      rcases hsp : q0 s with ⟨c0, c1, c2⟩
      simp only [hsp] at hf0p hcone hL hgf ⊢
      omega
    · by_cases hR : 12 * y + (q0 s).1 < -x + 7 * y + (q0 s).2.2
      · refine ⟨(x + 1, y + 0, s), q5 (lr_in_E s).2 hneR, ?_⟩
        simp only [q3, absI, max_lt_iff]
        rcases hsp : q0 s with ⟨c0, c1, c2⟩
        simp only [hsp] at hf0p hcone hL hR hgf ⊢
        omega
      · by_cases h12 : -x + 7 * y + (q0 s).2.2 ≤ x + 8 * y + (q0 s).2.1
        · have hu := up_in_E s
          have hne : (x, y, s) ≠ (x + (upEdges s).1.1, y + (upEdges s).1.2.1, (upEdges s).1.2.2) := by
            intro h; simp only [Prod.mk.injEq] at h
            rcases hu.2.2.1 with ht | hdx | hdy
            · exact ht h.2.2.symm
            · omega
            · omega
          exact ⟨_, q5 hu.1 hne, up_step1_lt x y s hf0p (by omega) (by omega) h12⟩
        · have hu := up_in_E s
          have hne : (x, y, s) ≠ (x + (upEdges s).2.1, y + (upEdges s).2.2.1, (upEdges s).2.2.2) := by
            intro h; simp only [Prod.mk.injEq] at h
            rcases hu.2.2.2 with ht | hdx | hdy
            · exact ht h.2.2.symm
            · omega
            · omega
          exact ⟨_, q5 hu.2.1 hne, up_step2_lt x y s hf0p (by omega) (by omega) (by omega)⟩
  · by_cases hf0n : 12 * y + (q0 s).1 < 0
    · have hcone := site_cone_neg x y s hf0n
      by_cases hR : -(12 * y + (q0 s).1) < -(x + 8 * y + (q0 s).2.1)
      · refine ⟨(x + 1, y + 0, s), q5 (lr_in_E s).2 hneR, ?_⟩
        simp only [q3, absI, max_lt_iff]
        rcases hsp : q0 s with ⟨c0, c1, c2⟩
        simp only [hsp] at hf0n hcone hR hgf ⊢
        omega
      · by_cases hL : -(12 * y + (q0 s).1) < -(-x + 7 * y + (q0 s).2.2)
        · refine ⟨(x + (-1), y + 0, s), q5 (lr_in_E s).1 hneL, ?_⟩
          simp only [q3, absI, max_lt_iff]
          rcases hsp : q0 s with ⟨c0, c1, c2⟩
          simp only [hsp] at hf0n hcone hR hL hgf ⊢
          omega
        · by_cases h12 : -(x + 8 * y + (q0 s).2.1) ≤ -(-x + 7 * y + (q0 s).2.2)
          · have hd := dn_in_E s
            have hne : (x, y, s) ≠ (x + (dnEdges s).1.1, y + (dnEdges s).1.2.1, (dnEdges s).1.2.2) := by
              intro h; simp only [Prod.mk.injEq] at h
              rcases hd.2.2.1 with ht | hdx | hdy
              · exact ht h.2.2.symm
              · omega
              · omega
            exact ⟨_, q5 hd.1 hne, dn_step1_lt x y s hf0n (by omega) (by omega) h12⟩
          · have hd := dn_in_E s
            have hne : (x, y, s) ≠ (x + (dnEdges s).2.1, y + (dnEdges s).2.2.1, (dnEdges s).2.2.2) := by
              intro h; simp only [Prod.mk.injEq] at h
              rcases hd.2.2.2 with ht | hdx | hdy
              · exact ht h.2.2.symm
              · omega
              · omega
            exact ⟨_, q5 hd.2.1 hne, dn_step2_lt x y s hf0n (by omega) (by omega) (by omega)⟩
    · have hc0_eq : 12 * y + (q0 s).1 = 0 := by omega
      have hs0 : s = 0 ∧ y = 0 := by
        fin_cases s <;> dsimp only [q0] at hc0_eq
        all_goals first | omega | exact ⟨rfl, by omega⟩
      rcases hs0 with ⟨rfl, rfl⟩
      have hxne : x ≠ 0 := by
        intro hx0; subst hx0
        have : q3 (0, 0, (0 : Fin 12)) = 0 := fdist_v0
        omega
      by_cases hxp : x > 0
      · refine ⟨(x + (-1), 0 + 0, 0), q5 (lr_in_E 0).1 hneL, ?_⟩
        simp only [q3, absI, q0, max_lt_iff] at hv ⊢
        dsimp only [q0] at hgf
        omega
      · refine ⟨(x + 1, 0 + 0, 0), q5 (lr_in_E 0).2 hneR, ?_⟩
        simp only [q3, absI, q0, max_lt_iff] at hv ⊢
        dsimp only [q0] at hgf
        omega

private lemma exists_walk_le_aux (k : ℕ) :
    ∀ v : Vertex, q3 v = (k : ℤ) → ∃ p : G.Walk v0 v, (p.length : ℤ) ≤ q3 v := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v hfk
    cases k with
    | zero =>
      have hv0 : v = v0 := (fdist_zero_iff v).mp (by omega)
      subst hv0
      exact ⟨SimpleGraph.Walk.nil, by simp [fdist_v0]⟩
    | succ m =>
      have hpos : 0 < q3 v := by omega
      obtain ⟨w, hadj, hlt⟩ := exists_adj_lt v hpos
      have hwnn := fdist_nonneg w
      have hwlt : (q3 w).toNat < m + 1 := by omega
      obtain ⟨p, hp⟩ := ih (q3 w).toNat hwlt w (Int.toNat_of_nonneg hwnn).symm
      refine ⟨p.concat hadj, ?_⟩
      simp only [SimpleGraph.Walk.length_concat, Nat.cast_add, Nat.cast_one]
      omega

private lemma exists_walk_le (v : Vertex) :
    ∃ p : G.Walk v0 v, (p.length : ℤ) ≤ q3 v :=
  exists_walk_le_aux (q3 v).toNat v (Int.toNat_of_nonneg (fdist_nonneg v)).symm

private lemma G_dist_eq (v : Vertex) : (G.dist v0 v : ℤ) = q3 v := by
  obtain ⟨p, hp⟩ := exists_walk_le v
  have hreach : G.Reachable v0 v := ⟨p⟩
  have hle : (G.dist v0 v : ℤ) ≤ q3 v := le_trans (Nat.cast_le.mpr (G.dist_le p)) hp
  obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
  have hge := walk_fdist_le q
  rw [fdist_v0, zero_add, hq] at hge
  omega

private def yLow (s : Fin 12) (n : ℕ) : ℤ := (-(n : ℤ) - (q0 s).1 + 11) / 12
private def yHigh (s : Fin 12) (n : ℕ) : ℤ := ((n : ℤ) - (q0 s).1) / 12

private def uBound (s : Fin 12) (n : ℕ) (y : ℤ) : ℤ :=
  let (_, c1, c2) := q0 s
  min ((n : ℤ) - c1 - 8 * y) ((n : ℤ) + c2 + 7 * y)

private def vBound (s : Fin 12) (n : ℕ) (y : ℤ) : ℤ :=
  let (_, c1, c2) := q0 s
  min ((n : ℤ) - c2 - 7 * y) ((n : ℤ) + c1 + 8 * y)

private lemma fdist_le_iff_bounds (s : Fin 12) (n : ℕ) (x y : ℤ) :
    q3 (x, y, s) ≤ (n : ℤ) ↔
      (yLow s n ≤ y ∧ y ≤ yHigh s n) ∧ (-vBound s n y ≤ x ∧ x ≤ uBound s n y) := by
  simp only [q3, absI, yLow, yHigh, uBound, vBound, max_le_iff, le_min_iff, neg_le]
  fin_cases s <;> dsimp only [q0] <;> omega

private noncomputable def siteSlice (s : Fin 12) (n : ℕ) : Finset Vertex :=
  ((Finset.Icc (yLow s n) (yHigh s n)).sigma (fun y =>
    Finset.Icc (-vBound s n y) (uBound s n y))).image (fun p => (p.2, p.1, s))

private lemma mem_siteSlice (s : Fin 12) (n : ℕ) (v : Vertex) :
    v ∈ siteSlice s n ↔ v.2.2 = s ∧ q3 v ≤ (n : ℤ) := by
  rcases v with ⟨x, y, s'⟩
  simp only [siteSlice, Finset.mem_image, Finset.mem_sigma, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨y', x'⟩, ⟨hy, hx⟩, rfl, rfl, rfl⟩
    exact ⟨rfl, (fdist_le_iff_bounds s n x' y').mpr ⟨hy, hx⟩⟩
  · rintro ⟨rfl, hd⟩
    exact ⟨⟨y, x⟩, (fdist_le_iff_bounds s' n x y).mp hd, rfl, rfl, rfl⟩

private lemma card_siteSlice (s : Fin 12) (n : ℕ) :
    (siteSlice s n).card =
      ∑ y ∈ Finset.Icc (yLow s n) (yHigh s n),
        (uBound s n y + vBound s n y + 1).toNat := by
  rw [siteSlice, Finset.card_image_of_injective]
  · rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Int.card_Icc]
    congr 1; omega
  · intro p1 p2 h
    simp only [Prod.mk.injEq] at h
    exact Sigma.ext h.2.1 (heq_of_eq h.1)

private def allSites : List (Fin 12) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

private noncomputable def ballFinset (n : ℕ) : Finset Vertex :=
  siteSlice 0 n ∪ (siteSlice 1 n ∪ (siteSlice 2 n ∪ (siteSlice 3 n ∪ (siteSlice 4 n ∪ (siteSlice 5 n ∪ (siteSlice 6 n ∪ (siteSlice 7 n ∪ (siteSlice 8 n ∪ (siteSlice 9 n ∪ (siteSlice 10 n ∪ (siteSlice 11 n)))))))))))

private lemma mem_ballFinset (n : ℕ) (v : Vertex) :
    v ∈ ballFinset n ↔ q3 v ≤ (n : ℤ) := by
  rcases v with ⟨x, y, s⟩
  simp only [ballFinset, Finset.mem_union, mem_siteSlice]
  fin_cases s <;> simp

private lemma ballFinset_card (n : ℕ) :
    (ballFinset n).card = (allSites.map (fun s => (siteSlice s n).card)).sum := by
  have hdisj : ∀ s1 s2 : Fin 12, s1 ≠ s2 → Disjoint (siteSlice s1 n) (siteSlice s2 n) := by
    intro s1 s2 hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [mem_siteSlice] at hv1 hv2
    exact hne (hv1.1.symm.trans hv2.1)
  simp only [ballFinset, allSites, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  repeat' rw [Finset.card_union_of_disjoint]
  all_goals
    try simp only [Finset.disjoint_union_right]
    repeat' constructor
    all_goals exact hdisj _ _ (by decide)

private def twiceArith (a b m k : ℤ) : ℤ :=
  (b - a + 1) * (2 * m + k * (a + b))

private lemma twice_sum_Icc_linear (a b m k : ℤ) (hab : a ≤ b + 1) :
    2 * ∑ y ∈ Finset.Icc a b, (m + k * y) = twiceArith a b m k := by
  by_cases hle : a ≤ b
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, b = a + d := ⟨(b - a).toNat, by omega⟩
    subst hd
    induction d with
    | zero =>
      simp [twiceArith]; ring
    | succ d ih =>
      have hsucc : a + ((d + 1 : ℕ) : ℤ) = (a + (d : ℤ)) + 1 := by push_cast; ring
      have hstep : Finset.Icc a (a + (d : ℤ) + 1) =
          insert (a + (d : ℤ) + 1) (Finset.Icc a (a + (d : ℤ))) := by
        ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsucc, hstep, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        mul_add, ih (by omega) (by omega)]
      dsimp [twiceArith]; ring
  · have heq : b + 1 = a := by omega
    rw [Finset.Icc_eq_empty hle, Finset.sum_empty, mul_zero, twiceArith]
    rw [← heq]; ring

private lemma sum_Icc_split (a m b : ℤ) (h1 : a ≤ m + 1) (h2 : m ≤ b) (f : ℤ → ℤ) :
    ∑ y ∈ Finset.Icc a b, f y =
      ∑ y ∈ Finset.Icc a m, f y + ∑ y ∈ Finset.Icc (m + 1) b, f y := by
  have hunion : Finset.Icc a b = Finset.Icc a m ∪ Finset.Icc (m + 1) b := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc a m) (Finset.Icc (m + 1) b) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_Icc] at hy1 hy2
    omega
  rw [hunion, Finset.sum_union hdisj]

private def yBreak (s : Fin 12) : ℤ :=
  let (_, c1, c2) := q0 s
  (-c1 - c2) / 15

private def twiceSiteClosed (s : Fin 12) (n : ℕ) : ℤ :=
  let (_, c1, c2) := q0 s
  let A := yLow s n
  let B := yHigh s n
  let yb := yBreak s
  twiceArith A yb (2 * (n : ℤ) + c1 + c2 + 1) 15 +
  twiceArith (yb + 1) B (2 * (n : ℤ) - c1 - c2 + 1) (-15)

private lemma twice_card_siteSlice_eq (s : Fin 12) (n : ℕ) :
    2 * ((siteSlice s n).card : ℤ) = twiceSiteClosed s n := by
  rw [card_siteSlice, Nat.cast_sum]
  have hnonneg : ∀ y ∈ Finset.Icc (yLow s n) (yHigh s n),
      0 ≤ uBound s n y + vBound s n y + 1 := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    dsimp [yLow, yHigh, uBound, vBound] at hy ⊢
    fin_cases s <;> dsimp [q0] at hy ⊢ <;> omega
  have h1 : ∀ y ∈ Finset.Icc (yLow s n) (yHigh s n),
      ((uBound s n y + vBound s n y + 1).toNat : ℤ) = uBound s n y + vBound s n y + 1 :=
    fun y hy => Int.toNat_of_nonneg (hnonneg y hy)
  rw [Finset.sum_congr rfl h1]
  have hord1 : yLow s n ≤ yBreak s + 1 := by
    fin_cases s <;> dsimp [yLow, yBreak, q0] <;> omega
  have hord2 : yBreak s ≤ yHigh s n := by
    fin_cases s <;> dsimp [yHigh, yBreak, q0] <;> omega
  rw [sum_Icc_split (yLow s n) (yBreak s) (yHigh s n) hord1 hord2, mul_add]
  have hp1 : ∑ y ∈ Finset.Icc (yLow s n) (yBreak s), (uBound s n y + vBound s n y + 1) =
      ∑ y ∈ Finset.Icc (yLow s n) (yBreak s),
        ((2 * (n : ℤ) + (q0 s).2.1 + (q0 s).2.2 + 1) + 15 * y) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_Icc] at hy
    fin_cases s <;> dsimp [uBound, vBound, yBreak, q0] at hy ⊢ <;> omega
  have hp2 : ∑ y ∈ Finset.Icc (yBreak s + 1) (yHigh s n), (uBound s n y + vBound s n y + 1) =
      ∑ y ∈ Finset.Icc (yBreak s + 1) (yHigh s n),
        ((2 * (n : ℤ) - (q0 s).2.1 - (q0 s).2.2 + 1) + (-15) * y) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_Icc] at hy
    fin_cases s <;> dsimp [uBound, vBound, yBreak, q0] at hy ⊢ <;> omega
  rw [hp1, hp2, twice_sum_Icc_linear _ _ _ _ hord1, twice_sum_Icc_linear _ _ _ _ (by omega)]
  rfl

private def ballB (r : ℕ) : ℤ :=
  match r with
  | 0 => 33 | 1 => 99 | 2 => 165 | 3 => 231 | 4 => 297 | 5 => 363 | 6 => 429 | 7 => 495 | 8 => 561 | 9 => 627 | 10 => 693 | 11 => 759
  | _ => 0

private def ballC (r : ℕ) : ℤ :=
  match r with
  | 0 => 1 | 1 => 5 | 2 => 14 | 3 => 29 | 4 => 50 | 5 => 77 | 6 => 110 | 7 => 149 | 8 => 194 | 9 => 245 | 10 => 302 | 11 => 364
  | _ => 0

private def ballFormula (n : ℕ) : ℤ :=
  let q : ℤ := (n / 12 : ℕ)
  let r : ℕ := n % 12
  396 * q * q + ballB r * q + ballC r

private def q2 (s : Fin 12) (q r : ℤ) : ℤ :=
  let (c0, c1, c2) := q0 s
  let A := -q + (-r - c0 + 11) / 12
  let B := q + (r - c0) / 12
  let yb := (-c1 - c2) / 15
  twiceArith A yb (2 * (12 * q + r) + c1 + c2 + 1) 15 +
  twiceArith (yb + 1) B (2 * (12 * q + r) - c1 - c2 + 1) (-15)

private lemma twiceSiteClosed_eq_shift (s : Fin 12) (q r : ℕ) :
    twiceSiteClosed s (12 * q + r) = q2 s (q : ℤ) (r : ℤ) := by
  have hA : yLow s (12 * q + r) = -(q : ℤ) + (-(r : ℤ) - (q0 s).1 + 11) / 12 := by
    dsimp [yLow]; omega
  have hB : yHigh s (12 * q + r) = (q : ℤ) + ((r : ℤ) - (q0 s).1) / 12 := by
    dsimp [yHigh]; omega
  dsimp only [twiceSiteClosed, q2, yBreak]
  rw [hA, hB]
  push_cast
  rfl

private lemma quad_eq_of_three_vals (f g : ℤ → ℤ)
    (hquad : ∀ q : ℤ,
      (f (q + 3) - g (q + 3)) - 3 * (f (q + 2) - g (q + 2)) +
      3 * (f (q + 1) - g (q + 1)) - (f q - g q) = 0)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) :
    ∀ q : ℕ, f (q : ℤ) = g (q : ℤ) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    match q with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | k + 3 =>
      have hk0 := ih k (by omega)
      have hk1 := ih (k + 1) (by omega)
      have hk2 := ih (k + 2) (by omega)
      have hq := hquad (k : ℤ)
      push_cast at hk0 hk1 hk2 ⊢
      linarith

private lemma q1 (s : Fin 12) (r q : ℤ) :
    q2 s (q + 3) r - 3 * q2 s (q + 2) r +
    3 * q2 s (q + 1) r - q2 s q r = 0 := by
  dsimp only [q2, twiceArith]
  ring

private lemma twiceSiteShift_sum_three :
    ∀ r : Fin 12, ∀ q : Fin 3,
      (allSites.map (fun s => q2 s (q.val : ℤ) (r.val : ℤ))).sum =
        2 * (396 * (q.val : ℤ) * (q.val : ℤ) + ballB r.val * (q.val : ℤ) + ballC r.val) := by
  decide

private lemma ballFinset_card_eq (n : ℕ) : ((ballFinset n).card : ℤ) = ballFormula n := by
  have h2 : 2 * ((ballFinset n).card : ℤ) = 2 * ballFormula n := by
    rw [ballFinset_card]
    have hmap : 2 * ((allSites.map (fun s => (siteSlice s n).card)).sum : ℤ) =
        (allSites.map (fun s => twiceSiteClosed s n)).sum := by
      simp only [allSites, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, Nat.cast_add, mul_add, twice_card_siteSlice_eq]
    rw [hmap]
    set q := n / 12
    set r := n % 12
    have hr : r < 12 := Nat.mod_lt n (by decide)
    have hnr : n = 12 * q + r := (Nat.div_add_mod n 12).symm
    have hsum : (allSites.map (fun s => twiceSiteClosed s (12 * q + r))).sum =
        2 * (396 * (q : ℤ) * (q : ℤ) + ballB r * (q : ℤ) + ballC r) := by
      simp_rw [twiceSiteClosed_eq_shift]
      refine quad_eq_of_three_vals
        (fun t => (allSites.map (fun s => q2 s t (r : ℤ))).sum)
        (fun t => 2 * (396 * t * t + ballB r * t + ballC r))
        ?_
        (twiceSiteShift_sum_three ⟨r, hr⟩ 0)
        (twiceSiteShift_sum_three ⟨r, hr⟩ 1)
        (twiceSiteShift_sum_three ⟨r, hr⟩ 2)
        q
      intro t
      have hlin :
          (allSites.map (fun s => q2 s (t + 3) (r : ℤ))).sum -
          3 * (allSites.map (fun s => q2 s (t + 2) (r : ℤ))).sum +
          3 * (allSites.map (fun s => q2 s (t + 1) (r : ℤ))).sum -
          (allSites.map (fun s => q2 s t (r : ℤ))).sum = 0 := by
        simp only [allSites, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have h0 := q1 0 (r : ℤ) t
        have h1 := q1 1 (r : ℤ) t
        have h2 := q1 2 (r : ℤ) t
        have h3 := q1 3 (r : ℤ) t
        have h4 := q1 4 (r : ℤ) t
        have h5 := q1 5 (r : ℤ) t
        have h6 := q1 6 (r : ℤ) t
        have h7 := q1 7 (r : ℤ) t
        have h8 := q1 8 (r : ℤ) t
        have h9 := q1 9 (r : ℤ) t
        have h10 := q1 10 (r : ℤ) t
        have h11 := q1 11 (r : ℤ) t
        linarith
      linarith
    rw [ballFormula]
    simpa only [← hnr] using hsum
  omega

private lemma a_eq_diff (n : ℕ) :
    (a n : ℤ) = if n = 0 then 1 else ballFormula n - ballFormula (n - 1) := by
  cases n with
  | zero =>
    have hset : {v : Vertex | G.dist v0 v = 0} = {v0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      rw [← fdist_zero_iff]
      have hge := fdist_nonneg v
      have hgd := G_dist_eq v
      omega
    rw [a, hset, Set.ncard_singleton]
    rfl
  | succ m =>
    have hsub : ballFinset m ⊆ ballFinset (m + 1) := by
      intro v hv
      rw [mem_ballFinset] at hv ⊢
      omega
    have hset : {v : Vertex | G.dist v0 v = m + 1} = ((ballFinset (m + 1) \ ballFinset m : Finset Vertex) : Set Vertex) := by
      ext v
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_sdiff, mem_ballFinset]
      have hgd := G_dist_eq v
      omega
    rw [a, hset, Set.ncard_coe_finset, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hle : (ballFinset m).card ≤ (ballFinset (m + 1)).card := Finset.card_le_card hsub
    rw [Nat.cast_sub hle, ballFinset_card_eq, ballFinset_card_eq]

private def q4 (k : ℕ) (q : ℤ) : ℤ :=
  let q' := q + (k / 12 : ℕ)
  396 * q' * q' + ballB (k % 12) * q' + ballC (k % 12)

private lemma ballFormula_shift (q k : ℕ) :
    ballFormula (12 * q + k) = q4 k (q : ℤ) := by
  dsimp only [ballFormula, q4]
  have h1 : (12 * q + k) / 12 = q + k / 12 := by omega
  have h2 : (12 * q + k) % 12 = k % 12 := by omega
  rw [h1, h2]
  push_cast
  rfl

private def recShift (r : ℕ) (q : ℤ) : ℤ :=
  (q4 (r + 11) q - q4 (r + 10) q)
   - 3 * (q4 (r + 10) q - q4 (r + 9) q)
   + 4 * (q4 (r + 9) q - q4 (r + 8) q)
   - 3 * (q4 (r + 8) q - q4 (r + 7) q)
   + (q4 (r + 7) q - q4 (r + 6) q)
   + (q4 (r + 5) q - q4 (r + 4) q)
   - 3 * (q4 (r + 4) q - q4 (r + 3) q)
   + 4 * (q4 (r + 3) q - q4 (r + 2) q)
   - 3 * (q4 (r + 2) q - q4 (r + 1) q)
   + (q4 (r + 1) q - q4 r q)

private lemma recShift_three : ∀ r : Fin 12, ∀ q : Fin 3, recShift r.val (q.val : ℤ) = 0 := by
  decide

private lemma recShift_zero (r : ℕ) (hr : r < 12) (q : ℕ) : recShift r (q : ℤ) = 0 := by
  refine quad_eq_of_three_vals (recShift r) (fun _ => 0) ?_
    (recShift_three ⟨r, hr⟩ 0) (recShift_three ⟨r, hr⟩ 1) (recShift_three ⟨r, hr⟩ 2) q
  intro t
  dsimp only [recShift, q4]
  ring

private lemma a_rec (n : ℕ) (hn : 10 < n) :
    (a n : ℤ) = 3 * a (n - 1) - 4 * a (n - 2) + 3 * a (n - 3) - a (n - 4) - a (n - 6) + 3 * a (n - 7) - 4 * a (n - 8) + 3 * a (n - 9) - a (n - 10) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
  simp only [a_eq_diff, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, Nat.one_ne_zero, and_false, ↓reduceIte,
    show m + 11 - 1 = m + 10 by omega,
    show m + 10 - 1 = m + 9 by omega,
    show m + 11 - 2 = m + 9 by omega,
    show m + 9 - 1 = m + 8 by omega,
    show m + 11 - 3 = m + 8 by omega,
    show m + 8 - 1 = m + 7 by omega,
    show m + 11 - 4 = m + 7 by omega,
    show m + 7 - 1 = m + 6 by omega,
    show m + 11 - 6 = m + 5 by omega,
    show m + 5 - 1 = m + 4 by omega,
    show m + 11 - 7 = m + 4 by omega,
    show m + 4 - 1 = m + 3 by omega,
    show m + 11 - 8 = m + 3 by omega,
    show m + 3 - 1 = m + 2 by omega,
    show m + 11 - 9 = m + 2 by omega,
    show m + 2 - 1 = m + 1 by omega,
    show m + 11 - 10 = m + 1 by omega,
    show m + 1 - 1 = m by omega]
  set q := m / 12
  set r := m % 12
  have hr : r < 12 := Nat.mod_lt m (by decide)
  have hm : m = 12 * q + r := (Nat.div_add_mod m 12).symm
  rw [hm]
  simp only [Nat.add_assoc, ballFormula_shift]
  have hz := recShift_zero r hr q
  dsimp only [recShift] at hz
  linarith

private lemma a_vals :
    (a 0 : ℤ) = 1 ∧ (a 1 : ℤ) = 4 ∧ (a 2 : ℤ) = 9 ∧ (a 3 : ℤ) = 15 ∧ (a 4 : ℤ) = 21 ∧ (a 5 : ℤ) = 27 ∧ (a 6 : ℤ) = 33 ∧ (a 7 : ℤ) = 39 ∧ (a 8 : ℤ) = 45 ∧ (a 9 : ℤ) = 51 ∧ (a 10 : ℤ) = 57 := by
  simp only [a_eq_diff, ballFormula, ballB, ballC]
  decide

private lemma gf_proof :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) =
      X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  set S : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
  have hC3 : PowerSeries.C (3 : ℚ) = (3 : PowerSeries ℚ) := map_ofNat _ 3
  have hC4 : PowerSeries.C (4 : ℚ) = (4 : PowerSeries ℚ) := map_ofNat _ 4
  have hlhs : S * ((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) =
      S - PowerSeries.C (3 : ℚ) * (X * S) + PowerSeries.C (4 : ℚ) * (X ^ 2 * S) - PowerSeries.C (3 : ℚ) * (X ^ 3 * S) + X ^ 4 * S + X ^ 6 * S - PowerSeries.C (3 : ℚ) * (X ^ 7 * S) + PowerSeries.C (4 : ℚ) * (X ^ 8 * S) - PowerSeries.C (3 : ℚ) * (X ^ 9 * S) + X ^ 10 * S := by
    simp only [hC3, hC4]; ring
  have hrhs : (X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : PowerSeries ℚ) =
      1 + X ^ 1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 := by
    ring
  rw [hlhs, hrhs]
  ext n
  have hS : ∀ k, coeff k S = (a k : ℚ) := fun k => by simp [S]
  have hpow : ∀ d k, coeff k (X ^ d * S) = if d ≤ k then (a (k - d) : ℚ) else 0 := fun d k => by
    rw [coeff_X_pow_mul']
    by_cases h : d ≤ k
    · rw [if_pos h, if_pos h, hS]
    · rw [if_neg h, if_neg h]
  have hX1 : ∀ k, coeff k (X * S) = if 1 ≤ k then (a (k - 1) : ℚ) else 0 := fun k => by
    simpa only [pow_one] using hpow 1 k
  simp only [map_add, map_sub, coeff_C_mul, coeff_one, coeff_X_pow, hS, hX1, hpow]
  rcases a_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have h0Q : (a 0 : ℚ) = 1 := by exact_mod_cast h0
  have h1Q : (a 1 : ℚ) = 4 := by exact_mod_cast h1
  have h2Q : (a 2 : ℚ) = 9 := by exact_mod_cast h2
  have h3Q : (a 3 : ℚ) = 15 := by exact_mod_cast h3
  have h4Q : (a 4 : ℚ) = 21 := by exact_mod_cast h4
  have h5Q : (a 5 : ℚ) = 27 := by exact_mod_cast h5
  have h6Q : (a 6 : ℚ) = 33 := by exact_mod_cast h6
  have h7Q : (a 7 : ℚ) = 39 := by exact_mod_cast h7
  have h8Q : (a 8 : ℚ) = 45 := by exact_mod_cast h8
  have h9Q : (a 9 : ℚ) = 51 := by exact_mod_cast h9
  have h10Q : (a 10 : ℚ) = 57 := by exact_mod_cast h10
  by_cases hn : n ≤ 10
  · interval_cases n <;> simp [h0Q, h1Q, h2Q, h3Q, h4Q, h5Q, h6Q, h7Q, h8Q, h9Q, h10Q] <;> norm_num
  · have hgt : 10 < n := by omega
    have hrecQ : (a n : ℚ) = 3 * (a (n - 1) : ℚ) - 4 * (a (n - 2) : ℚ) + 3 * (a (n - 3) : ℚ) - (a (n - 4) : ℚ) - (a (n - 6) : ℚ) + 3 * (a (n - 7) : ℚ) - 4 * (a (n - 8) : ℚ) + 3 * (a (n - 9) : ℚ) - (a (n - 10) : ℚ) := by
      exact_mod_cast a_rec n hgt
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    have hn2 : n ≠ 2 := by omega
    have hn3 : n ≠ 3 := by omega
    have hn4 : n ≠ 4 := by omega
    have hn5 : n ≠ 5 := by omega
    have hn6 : n ≠ 6 := by omega
    have hn7 : n ≠ 7 := by omega
    have hn8 : n ≠ 8 := by omega
    have hn9 : n ≠ 9 := by omega
    have hn10 : n ≠ 10 := by omega
    have hl1 : 1 ≤ n := by omega
    have hl2 : 2 ≤ n := by omega
    have hl3 : 3 ≤ n := by omega
    have hl4 : 4 ≤ n := by omega
    have hl6 : 6 ≤ n := by omega
    have hl7 : 7 ≤ n := by omega
    have hl8 : 8 ≤ n := by omega
    have hl9 : 9 ≤ n := by omega
    have hl10 : 10 ≤ n := by omega
    simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hl1, hl2, hl3, hl4, hl6, hl7, hl8, hl9, hl10, ↓reduceIte]
    linarith

theorem main_proof :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) =
      X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 ∧
    ∀ n : ℕ, 10 < n → (a n : ℤ) = 3 * a (n - 1) - 4 * a (n - 2) + 3 * a (n - 3) - a (n - 4) - a (n - 6) + 3 * a (n - 7) - 4 * a (n - 8) + 3 * a (n - 9) - a (n - 10) :=
  ⟨gf_proof, a_rec⟩

end OeisA313297Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a313297.main :=
  OeisA313297Proof.main_proof
