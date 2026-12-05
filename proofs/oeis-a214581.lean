import OMAStatements.S_oeis_a214581
import Mathlib

open OMA.S_oeis_a214581

namespace HexProof

/-- Shifted honeycomb cube points for `H(n)`. -/
def S1 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (2 * n) ×ˢ Finset.range (2 * n) ×ˢ Finset.range (2 * n)).filter
    (fun p => p.1 + p.2.1 + p.2.2 = 3 * n - 2)

/-- Second bipartite class of shifted honeycomb cube points for `H(n)`. -/
def S2 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (2 * n) ×ˢ Finset.range (2 * n) ×ˢ Finset.range (2 * n)).filter
    (fun p => p.1 + p.2.1 + p.2.2 = 3 * n - 1)

/-- Full shifted honeycomb vertex set. -/
def V (n : ℕ) : Finset (ℕ × ℕ × ℕ) := S1 n ∪ S2 n

/-- Projection from shifted cube coordinates to axial coordinates. -/
def toAxial (p : ℕ × ℕ × ℕ) : ℤ × ℤ :=
  ((p.1 : ℤ) - p.2.1, (p.2.1 : ℤ) - p.2.2)

/-- L1 distance in cube coordinates. -/
def l1 (p q : ℕ × ℕ × ℕ) : ℕ :=
  ((q.1 : ℤ) - p.1).natAbs + ((q.2.1 : ℤ) - p.2.1).natAbs + ((q.2.2 : ℤ) - p.2.2).natAbs

lemma mem_S1_iff {n : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ S1 n ↔ p.1 < 2 * n ∧ p.2.1 < 2 * n ∧ p.2.2 < 2 * n ∧ p.1 + p.2.1 + p.2.2 = 3 * n - 2 := by
  simp [S1, and_assoc]

lemma mem_S2_iff {n : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ S2 n ↔ p.1 < 2 * n ∧ p.2.1 < 2 * n ∧ p.2.2 < 2 * n ∧ p.1 + p.2.1 + p.2.2 = 3 * n - 1 := by
  simp [S2, and_assoc]

lemma mem_V_iff {n : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ V n ↔ p.1 < 2 * n ∧ p.2.1 < 2 * n ∧ p.2.2 < 2 * n ∧
      (p.1 + p.2.1 + p.2.2 = 3 * n - 2 ∨ p.1 + p.2.1 + p.2.2 = 3 * n - 1) := by
  simp only [V, Finset.mem_union, mem_S1_iff, mem_S2_iff]
  tauto

lemma disjoint_S1_S2 (n : ℕ) : Disjoint (S1 n) (S2 n) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [mem_S1_iff] at hp1
  rw [mem_S2_iff] at hp2
  omega

lemma toAxial_injOn (n : ℕ) : Set.InjOn toAxial (V n : Set (ℕ × ℕ × ℕ)) := by
  intro p hp q hq hEq
  rw [Finset.mem_coe, mem_V_iff] at hp hq
  simp only [toAxial, Prod.mk.injEq] at hEq
  ext <;> omega

lemma centre_mem_iff {n : ℕ} {c : ℤ × ℤ} :
    c ∈ centres n ↔ ∃ i j : ℤ,
      -((n : ℤ) - 1) ≤ i ∧ i ≤ (n : ℤ) - 1 ∧
      -((n : ℤ) - 1) ≤ j ∧ j ≤ (n : ℤ) - 1 ∧
      -((n : ℤ) - 1) ≤ i - j ∧ i - j ≤ (n : ℤ) - 1 ∧
      c = (i + j, i - 2 * j) := by
  simp only [centres, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    max_le_iff, abs_le]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, ⟨⟨h1, h2⟩, h3⟩⟩, rfl⟩
    dsimp only at hi hj h1 h2 h3
    refine ⟨i, j, by omega, by omega, by omega, by omega, by omega, by omega, rfl⟩
  · rintro ⟨i, j, h1, h2, h3, h4, h5, h6, rfl⟩
    refine ⟨(i, j), ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩⟩, rfl⟩

lemma toAxial_mem_verts {n : ℕ} (hn : 1 ≤ n) {p : ℕ × ℕ × ℕ} (hp : p ∈ V n) :
    toAxial p ∈ verts n := by
  rw [mem_V_iff] at hp
  rcases hp with ⟨hx, hy, hz, hsum | hsum⟩
  · have hmax : (p.1 ≥ p.2.1 ∧ p.1 ≥ p.2.2) ∨ (p.2.1 ≥ p.1 ∧ p.2.1 ≥ p.2.2) ∨
        (p.2.2 ≥ p.1 ∧ p.2.2 ≥ p.2.1) := by omega
    simp only [verts, Finset.mem_image, Finset.mem_product]
    rcases hmax with ⟨h12, h13⟩ | ⟨h21, h23⟩ | ⟨h31, h32⟩
    · refine ⟨(((p.1 : ℤ) - p.2.1 - 1, (p.2.1 : ℤ) - p.2.2), (1, 0)), ⟨?_, by simp [nbrs]⟩, ?_⟩
      · rw [centre_mem_iff]
        refine ⟨(p.1 : ℤ) - n, -(p.2.1 : ℤ) + (n - 1),
          by omega, by omega, by omega, by omega, by omega, by omega,
          Prod.ext (by ring) (by dsimp only; omega)⟩
      · exact Prod.ext (by simp [toAxial]) (by simp [toAxial])
    · refine ⟨(((p.1 : ℤ) - p.2.1 + 1, (p.2.1 : ℤ) - p.2.2 - 1), (-1, 1)), ⟨?_, by simp [nbrs]⟩, ?_⟩
      · rw [centre_mem_iff]
        refine ⟨(p.1 : ℤ) - (n - 1), -(p.2.1 : ℤ) + n,
          by omega, by omega, by omega, by omega, by omega, by omega,
          Prod.ext (by ring) (by dsimp only; omega)⟩
      · exact Prod.ext (by simp [toAxial]) (by simp [toAxial])
    · refine ⟨(((p.1 : ℤ) - p.2.1, (p.2.1 : ℤ) - p.2.2 + 1), (0, -1)), ⟨?_, by simp [nbrs]⟩, ?_⟩
      · rw [centre_mem_iff]
        refine ⟨(p.1 : ℤ) - (n - 1), -(p.2.1 : ℤ) + (n - 1),
          by omega, by omega, by omega, by omega, by omega, by omega,
          Prod.ext (by ring) (by dsimp only; omega)⟩
      · exact Prod.ext (by simp [toAxial]) (by simp [toAxial])
  · have hmin : (p.1 ≤ p.2.1 ∧ p.1 ≤ p.2.2) ∨ (p.2.1 ≤ p.1 ∧ p.2.1 ≤ p.2.2) ∨
        (p.2.2 ≤ p.1 ∧ p.2.2 ≤ p.2.1) := by omega
    simp only [verts, Finset.mem_image, Finset.mem_product]
    rcases hmin with ⟨h12, h13⟩ | ⟨h21, h23⟩ | ⟨h31, h32⟩
    · refine ⟨(((p.1 : ℤ) - p.2.1 + 1, (p.2.1 : ℤ) - p.2.2), (-1, 0)), ⟨?_, by simp [nbrs]⟩, ?_⟩
      · rw [centre_mem_iff]
        refine ⟨(p.1 : ℤ) - (n - 1), -(p.2.1 : ℤ) + n,
          by omega, by omega, by omega, by omega, by omega, by omega,
          Prod.ext (by ring) (by dsimp only; omega)⟩
      · exact Prod.ext (by simp [toAxial]) (by simp [toAxial])
    · refine ⟨(((p.1 : ℤ) - p.2.1 - 1, (p.2.1 : ℤ) - p.2.2 + 1), (1, -1)), ⟨?_, by simp [nbrs]⟩, ?_⟩
      · rw [centre_mem_iff]
        refine ⟨(p.1 : ℤ) - n, -(p.2.1 : ℤ) + (n - 1),
          by omega, by omega, by omega, by omega, by omega, by omega,
          Prod.ext (by ring) (by dsimp only; omega)⟩
      · exact Prod.ext (by simp [toAxial]) (by simp [toAxial])
    · refine ⟨(((p.1 : ℤ) - p.2.1, (p.2.1 : ℤ) - p.2.2 - 1), (0, 1)), ⟨?_, by simp [nbrs]⟩, ?_⟩
      · rw [centre_mem_iff]
        refine ⟨(p.1 : ℤ) - n, -(p.2.1 : ℤ) + n,
          by omega, by omega, by omega, by omega, by omega, by omega,
          Prod.ext (by ring) (by dsimp only; omega)⟩
      · exact Prod.ext (by simp [toAxial]) (by simp [toAxial])

lemma verts_mem_image {n : ℕ} (hn : 1 ≤ n) {q : ℤ × ℤ} (hq : q ∈ verts n) :
    ∃ p ∈ V n, toAxial p = q := by
  simp only [verts, Finset.mem_image, Finset.mem_product] at hq
  rcases hq with ⟨⟨c, d⟩, ⟨hc, hd⟩, rfl⟩
  rw [centre_mem_iff] at hc
  rcases hc with ⟨i, j, hi1, hi2, hj1, hj2, hij1, hij2, rfl⟩
  simp only [nbrs, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨((i + n).toNat, (-j + n - 1).toNat, (j - i + n - 1).toNat), ?_, ?_⟩
    · rw [mem_V_iff]
      refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        Or.inl (by dsimp only; omega)⟩
    · exact Prod.ext (by simp [toAxial]; omega) (by simp [toAxial]; omega)
  · refine ⟨((i + n).toNat, (-j + n).toNat, (j - i + n - 1).toNat), ?_, ?_⟩
    · rw [mem_V_iff]
      refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        Or.inr (by dsimp only; omega)⟩
    · exact Prod.ext (by simp [toAxial]; omega) (by simp [toAxial]; omega)
  · refine ⟨((i + n - 1).toNat, (-j + n).toNat, (j - i + n - 1).toNat), ?_, ?_⟩
    · rw [mem_V_iff]
      refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        Or.inl (by dsimp only; omega)⟩
    · exact Prod.ext (by simp [toAxial]; omega) (by simp [toAxial]; omega)
  · refine ⟨((i + n - 1).toNat, (-j + n).toNat, (j - i + n).toNat), ?_, ?_⟩
    · rw [mem_V_iff]
      refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        Or.inr (by dsimp only; omega)⟩
    · exact Prod.ext (by simp [toAxial]; omega) (by simp [toAxial]; omega)
  · refine ⟨((i + n - 1).toNat, (-j + n - 1).toNat, (j - i + n).toNat), ?_, ?_⟩
    · rw [mem_V_iff]
      refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        Or.inl (by dsimp only; omega)⟩
    · exact Prod.ext (by simp [toAxial]; omega) (by simp [toAxial]; omega)
  · refine ⟨((i + n).toNat, (-j + n - 1).toNat, (j - i + n).toNat), ?_, ?_⟩
    · rw [mem_V_iff]
      refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        Or.inr (by dsimp only; omega)⟩
    · exact Prod.ext (by simp [toAxial]; omega) (by simp [toAxial]; omega)

lemma verts_eq_image {n : ℕ} (hn : 1 ≤ n) : verts n = (V n).image toAxial := by
  ext q
  simp only [Finset.mem_image]
  constructor
  · exact verts_mem_image hn
  · rintro ⟨p, hp, rfl⟩
    exact toAxial_mem_verts hn hp

lemma nbrs_iff_l1_eq_one {n : ℕ} {p q : ℕ × ℕ × ℕ} (hp : p ∈ V n) (hq : q ∈ V n) :
    toAxial q - toAxial p ∈ nbrs ↔ l1 p q = 1 := by
  rw [mem_V_iff] at hp hq
  simp only [nbrs, Finset.mem_insert, Finset.mem_singleton, toAxial, l1, Prod.ext_iff,
    Prod.fst_sub, Prod.snd_sub]
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · intro hl1
    have hunit :
        (((q.1 : ℤ) - p.1).natAbs = 1 ∧ q.2.1 = p.2.1 ∧ q.2.2 = p.2.2) ∨
        (q.1 = p.1 ∧ ((q.2.1 : ℤ) - p.2.1).natAbs = 1 ∧ q.2.2 = p.2.2) ∨
        (q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ ((q.2.2 : ℤ) - p.2.2).natAbs = 1) := by omega
    rcases hunit with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have hs : (q.1 : ℤ) - p.1 = 1 ∨ (q.1 : ℤ) - p.1 = -1 := by omega
      rcases hs with hs | hs
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    · have hs : (q.2.1 : ℤ) - p.2.1 = 1 ∨ (q.2.1 : ℤ) - p.2.1 = -1 := by omega
      rcases hs with hs | hs
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
    · have hs : (q.2.2 : ℤ) - p.2.2 = 1 ∨ (q.2.2 : ℤ) - p.2.2 = -1 := by omega
      rcases hs with hs | hs
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

/-- Cube graph on `V n`. -/
def G (n : ℕ) : SimpleGraph {p // p ∈ V n} :=
  SimpleGraph.fromRel (fun p q => l1 p.1 q.1 = 1)

lemma l1_symm (p q : ℕ × ℕ × ℕ) : l1 p q = l1 q p := by
  simp only [l1]
  omega

lemma l1_self (p : ℕ × ℕ × ℕ) : l1 p p = 0 := by
  simp [l1]

lemma l1_eq_zero_iff (p q : ℕ × ℕ × ℕ) : l1 p q = 0 ↔ p = q := by
  simp only [l1, Prod.ext_iff]
  omega

lemma l1_triangle (p q r : ℕ × ℕ × ℕ) : l1 p r ≤ l1 p q + l1 q r := by
  simp only [l1]
  omega

lemma G_adj_iff {n : ℕ} (p q : {p // p ∈ V n}) :
    (G n).Adj p q ↔ l1 p.1 q.1 = 1 := by
  simp only [G, SimpleGraph.fromRel_adj, ne_eq]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rw [l1_symm]; exact h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    rw [heq, l1_self] at h
    omega

lemma l1_le_walk_length {n : ℕ} :
    ∀ {p q : {p // p ∈ V n}} (w : (G n).Walk p q), l1 p.1 q.1 ≤ w.length
  | _, _, .nil => by simp [l1_self]
  | p, _, .cons (v := m) hadj w => by
      have ih := l1_le_walk_length w
      have hadj' : l1 p.1 m.1 = 1 := (G_adj_iff p m).1 hadj
      calc l1 p.1 _ ≤ l1 p.1 m.1 + l1 m.1 _ := l1_triangle _ _ _
        _ ≤ 1 + w.length := Nat.add_le_add hadj'.le ih
        _ = (SimpleGraph.Walk.cons hadj w).length := by simp [Nat.add_comm]

lemma step_towards_of_ne {n : ℕ} {p q : {p // p ∈ V n}} (hne : p ≠ q) :
    ∃ m : {p // p ∈ V n}, (G n).Adj p m ∧ l1 m.1 q.1 + 1 = l1 p.1 q.1 := by
  have hpv := p.2
  have hqv := q.2
  rw [mem_V_iff] at hpv hqv
  have hne' : p.1 ≠ q.1 := fun h => hne (Subtype.ext h)
  rcases hpv with ⟨px, py, pz, hp1 | hp2⟩
  · have hlt : p.1.1 < q.1.1 ∨ p.1.2.1 < q.1.2.1 ∨ p.1.2.2 < q.1.2.2 := by
      rcases hqv with ⟨qx, qy, qz, hq1 | hq2⟩ <;> by_contra hle <;>
        [exact hne' (Prod.ext (by omega) (Prod.ext (by omega) (by omega))); omega]
    rcases hlt with hlt | hlt | hlt
    · have hm : (p.1.1 + 1, p.1.2.1, p.1.2.2) ∈ V n := by
        rw [mem_V_iff]; refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
          Or.inr (by dsimp only; omega)⟩
      refine ⟨⟨_, hm⟩, (G_adj_iff _ _).2 (by simp [l1]), by simp only [l1]; omega⟩
    · have hm : (p.1.1, p.1.2.1 + 1, p.1.2.2) ∈ V n := by
        rw [mem_V_iff]; refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
          Or.inr (by dsimp only; omega)⟩
      refine ⟨⟨_, hm⟩, (G_adj_iff _ _).2 (by simp [l1]), by simp only [l1]; omega⟩
    · have hm : (p.1.1, p.1.2.1, p.1.2.2 + 1) ∈ V n := by
        rw [mem_V_iff]; refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
          Or.inr (by dsimp only; omega)⟩
      refine ⟨⟨_, hm⟩, (G_adj_iff _ _).2 (by simp [l1]), by simp only [l1]; omega⟩
  · have hgt : q.1.1 < p.1.1 ∨ q.1.2.1 < p.1.2.1 ∨ q.1.2.2 < p.1.2.2 := by
      rcases hqv with ⟨qx, qy, qz, hq1 | hq2⟩ <;> by_contra hge <;>
        [omega; exact hne' (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))]
    rcases hgt with hgt | hgt | hgt
    · have hm : (p.1.1 - 1, p.1.2.1, p.1.2.2) ∈ V n := by
        rw [mem_V_iff]; refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
          Or.inl (by dsimp only; omega)⟩
      refine ⟨⟨_, hm⟩, (G_adj_iff _ _).2 (by simp [l1]; omega), by simp only [l1]; omega⟩
    · have hm : (p.1.1, p.1.2.1 - 1, p.1.2.2) ∈ V n := by
        rw [mem_V_iff]; refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
          Or.inl (by dsimp only; omega)⟩
      refine ⟨⟨_, hm⟩, (G_adj_iff _ _).2 (by simp [l1]; omega), by simp only [l1]; omega⟩
    · have hm : (p.1.1, p.1.2.1, p.1.2.2 - 1) ∈ V n := by
        rw [mem_V_iff]; refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
          Or.inl (by dsimp only; omega)⟩
      refine ⟨⟨_, hm⟩, (G_adj_iff _ _).2 (by simp [l1]; omega), by simp only [l1]; omega⟩

lemma exists_walk_l1_aux (n : ℕ) :
    ∀ (d : ℕ) (p q : {p // p ∈ V n}), l1 p.1 q.1 = d → ∃ w : (G n).Walk p q, w.length = d
  | 0, p, q, hd => by
      have heq : p = q := Subtype.ext ((l1_eq_zero_iff p.1 q.1).1 hd)
      subst heq
      exact ⟨.nil, rfl⟩
  | d + 1, p, q, hd => by
      have hne : p ≠ q := by
        intro heq; rw [heq, l1_self] at hd; omega
      obtain ⟨m, hadj, hm⟩ := step_towards_of_ne hne
      have hmd : l1 m.1 q.1 = d := by omega
      obtain ⟨w, hw⟩ := exists_walk_l1_aux n d m q hmd
      exact ⟨.cons hadj w, by simp [hw]⟩

lemma G_dist_eq_l1 (n : ℕ) (p q : {p // p ∈ V n}) : (G n).dist p q = l1 p.1 q.1 := by
  obtain ⟨w, hw⟩ := exists_walk_l1_aux n (l1 p.1 q.1) p q rfl
  have hle : (G n).dist p q ≤ l1 p.1 q.1 := hw ▸ SimpleGraph.dist_le w
  have hreach : (G n).Reachable p q := ⟨w⟩
  obtain ⟨w0, hw0⟩ := hreach.exists_walk_length_eq_dist
  have hge : l1 p.1 q.1 ≤ (G n).dist p q := hw0 ▸ l1_le_walk_length w0
  omega

/-- Graph isomorphism between `G n` and `H n`. -/
noncomputable def graphIso {n : ℕ} (hn : 1 ≤ n) : G n ≃g H n where
  toEquiv :=
    { toFun := fun p => ⟨toAxial p.1, toAxial_mem_verts hn p.2⟩
      invFun := fun q =>
        let r := Classical.choose (verts_mem_image hn q.2)
        ⟨r, (Classical.choose_spec (verts_mem_image hn q.2)).1⟩
      left_inv := fun p => by
        dsimp
        set r := Classical.choose (verts_mem_image hn (toAxial_mem_verts hn p.2))
        have hr := Classical.choose_spec (verts_mem_image hn (toAxial_mem_verts hn p.2))
        exact Subtype.ext (toAxial_injOn n hr.1 p.2 hr.2)
      right_inv := fun q => by
        dsimp
        have hr := Classical.choose_spec (verts_mem_image hn q.2)
        exact Subtype.ext hr.2 }
  map_rel_iff' := by
    intro p q
    simp only [Equiv.coe_fn_mk, H, SimpleGraph.fromRel_adj, ne_eq]
    constructor
    · rintro ⟨hne, h | h⟩
      · rw [G_adj_iff, ← nbrs_iff_l1_eq_one p.2 q.2]; exact h
      · rw [G_adj_iff, l1_symm, ← nbrs_iff_l1_eq_one q.2 p.2]; exact h
    · intro hadj
      rw [G_adj_iff] at hadj
      have hne : toAxial p.1 ≠ toAxial q.1 := by
        intro heq
        have hpq := toAxial_injOn n p.2 q.2 heq
        rw [hpq, l1_self] at hadj
        omega
      refine ⟨fun hc => hne (congrArg Subtype.val hc), Or.inl ?_⟩
      rw [nbrs_iff_l1_eq_one p.2 q.2]
      exact hadj

lemma card_pairs_H_eq_V {n k : ℕ} (hn : 1 ≤ n) :
    ((Finset.univ : Finset ({p : ℤ × ℤ // p ∈ verts n} × {p : ℤ × ℤ // p ∈ verts n})).filter
      (fun pq => (H n).dist pq.1 pq.2 = k)).card =
    ((V n ×ˢ V n).filter (fun pq => l1 pq.1 pq.2 = k)).card := by
  let φ := graphIso hn
  have hdist : ∀ p q : {p // p ∈ V n}, (H n).dist (φ p) (φ q) = l1 p.1 q.1 := by
    intro p q
    obtain ⟨w, hw⟩ := exists_walk_l1_aux n (l1 p.1 q.1) p q rfl
    have hle : (H n).dist (φ p) (φ q) ≤ l1 p.1 q.1 := by
      simpa [hw] using SimpleGraph.dist_le (w.map φ.toHom)
    have hreach : (H n).Reachable (φ p) (φ q) := ⟨w.map φ.toHom⟩
    obtain ⟨w0, hw0⟩ := hreach.exists_walk_length_eq_dist
    have hge : l1 p.1 q.1 ≤ (H n).dist (φ p) (φ q) := by
      simpa [hw0] using l1_le_walk_length
        ((w0.map φ.symm.toHom).copy (φ.symm_apply_apply p) (φ.symm_apply_apply q))
    omega
  refine Finset.card_bij (fun pq _ => ((φ.symm pq.1).1, (φ.symm pq.2).1)) ?_ ?_ ?_
  · intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨(φ.symm pq.1).2, (φ.symm pq.2).2⟩, ?_⟩
    rw [← hdist (φ.symm pq.1) (φ.symm pq.2), φ.apply_symm_apply, φ.apply_symm_apply]
    exact hpq
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (φ.symm.injective (Subtype.ext hab.1)) (φ.symm.injective (Subtype.ext hab.2))
  · intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_product] at hpq
    refine ⟨(φ ⟨pq.1, hpq.1.1⟩, φ ⟨pq.2, hpq.1.2⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hdist]
      exact hpq.2
    · exact Prod.ext (congrArg Subtype.val (φ.symm_apply_apply ⟨pq.1, hpq.1.1⟩))
        (congrArg Subtype.val (φ.symm_apply_apply ⟨pq.2, hpq.1.2⟩))

/-- Number of ordered pairs `(p, q) ∈ S1 n × S2 n` at L1 distance `k`. -/
def c12 (n k : ℕ) : ℕ := ((S1 n ×ˢ S2 n).filter (fun pq => l1 pq.1 pq.2 = k)).card

/-- Number of ordered pairs `(p, q) ∈ S1 n × S1 n` at L1 distance `k`. -/
def c11 (n k : ℕ) : ℕ := ((S1 n ×ˢ S1 n).filter (fun pq => l1 pq.1 pq.2 = k)).card

lemma l1_even_of_S1 {n : ℕ} {p q : ℕ × ℕ × ℕ} (hp : p ∈ S1 n) (hq : q ∈ S1 n) :
    l1 p q % 2 = 0 := by
  rw [mem_S1_iff] at hp hq
  simp only [l1]
  omega

lemma l1_even_of_S2 {n : ℕ} {p q : ℕ × ℕ × ℕ} (hp : p ∈ S2 n) (hq : q ∈ S2 n) :
    l1 p q % 2 = 0 := by
  rw [mem_S2_iff] at hp hq
  simp only [l1]
  omega

lemma l1_odd_of_S1_S2 {n : ℕ} {p q : ℕ × ℕ × ℕ} (hp : p ∈ S1 n) (hq : q ∈ S2 n) :
    l1 p q % 2 = 1 := by
  rw [mem_S1_iff] at hp
  rw [mem_S2_iff] at hq
  simp only [l1]
  omega

lemma T_odd_eq {n k : ℕ} (hn : 1 ≤ n) (hk : k % 2 = 1) : T n k = c12 n k := by
  unfold T
  rw [card_pairs_H_eq_V hn]
  have hpart : (V n ×ˢ V n).filter (fun pq => l1 pq.1 pq.2 = k) =
      (S1 n ×ˢ S2 n).filter (fun pq => l1 pq.1 pq.2 = k) ∪
      (S2 n ×ˢ S1 n).filter (fun pq => l1 pq.1 pq.2 = k) := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product, V]
    constructor
    · rintro ⟨⟨hp1 | hp2, hq1 | hq2⟩, hl⟩
      · have he := l1_even_of_S1 hp1 hq1; omega
      · exact Or.inl ⟨⟨hp1, hq2⟩, hl⟩
      · exact Or.inr ⟨⟨hp2, hq1⟩, hl⟩
      · have he := l1_even_of_S2 hp2 hq2; omega
    · rintro (⟨⟨hp1, hq2⟩, hl⟩ | ⟨⟨hp2, hq1⟩, hl⟩)
      · exact ⟨⟨Or.inl hp1, Or.inr hq2⟩, hl⟩
      · exact ⟨⟨Or.inr hp2, Or.inl hq1⟩, hl⟩
  have hdisj : Disjoint ((S1 n ×ˢ S2 n).filter (fun pq => l1 pq.1 pq.2 = k))
      ((S2 n ×ˢ S1 n).filter (fun pq => l1 pq.1 pq.2 = k)) := by
    rw [Finset.disjoint_left]
    intro ⟨p, q⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
    exact Finset.disjoint_left.1 (disjoint_S1_S2 n) h1.1.1 h2.1.1
  have hswap : ((S2 n ×ˢ S1 n).filter (fun pq => l1 pq.1 pq.2 = k)).card = c12 n k := by
    refine Finset.card_bij (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_
    · intro pq hpq
      simp only [Finset.mem_filter, Finset.mem_product] at hpq ⊢
      rw [l1_symm]
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2⟩
    · intro a _ b _ hab
      exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    · intro pq hpq
      simp only [Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(pq.2, pq.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      rw [l1_symm]
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2⟩
  rw [hpart, Finset.card_union_of_disjoint hdisj, hswap]
  change (c12 n k + c12 n k) / 2 = c12 n k
  omega

def flip (n : ℕ) (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (2 * n - 1 - p.1, 2 * n - 1 - p.2.1, 2 * n - 1 - p.2.2)

lemma flip_mem_S2 {n : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ S1 n) : flip n p ∈ S2 n := by
  rw [mem_S1_iff] at hp
  rw [mem_S2_iff]
  simp only [flip]
  omega

lemma flip_mem_S1 {n : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ S2 n) : flip n p ∈ S1 n := by
  rw [mem_S2_iff] at hp
  rw [mem_S1_iff]
  simp only [flip]
  omega

lemma flip_flip_of_S1 {n : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ S1 n) : flip n (flip n p) = p := by
  rw [mem_S1_iff] at hp
  ext <;> simp only [flip] <;> omega

lemma flip_flip_of_S2 {n : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ S2 n) : flip n (flip n p) = p := by
  rw [mem_S2_iff] at hp
  ext <;> simp only [flip] <;> omega

lemma l1_flip {n : ℕ} {p q : ℕ × ℕ × ℕ} (hp : p ∈ V n) (hq : q ∈ V n) :
    l1 (flip n p) (flip n q) = l1 p q := by
  rw [mem_V_iff] at hp hq
  simp only [l1, flip]
  omega

lemma T_even_eq {n k : ℕ} (hn : 1 ≤ n) (hk : k % 2 = 0) : T n k = c11 n k := by
  unfold T
  rw [card_pairs_H_eq_V hn]
  have hpart : (V n ×ˢ V n).filter (fun pq => l1 pq.1 pq.2 = k) =
      (S1 n ×ˢ S1 n).filter (fun pq => l1 pq.1 pq.2 = k) ∪
      (S2 n ×ˢ S2 n).filter (fun pq => l1 pq.1 pq.2 = k) := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product, V]
    constructor
    · rintro ⟨⟨hp1 | hp2, hq1 | hq2⟩, hl⟩
      · exact Or.inl ⟨⟨hp1, hq1⟩, hl⟩
      · have ho := l1_odd_of_S1_S2 hp1 hq2; omega
      · have ho := l1_odd_of_S1_S2 hq1 hp2; rw [l1_symm] at ho; omega
      · exact Or.inr ⟨⟨hp2, hq2⟩, hl⟩
    · rintro (⟨⟨hp1, hq1⟩, hl⟩ | ⟨⟨hp2, hq2⟩, hl⟩)
      · exact ⟨⟨Or.inl hp1, Or.inl hq1⟩, hl⟩
      · exact ⟨⟨Or.inr hp2, Or.inr hq2⟩, hl⟩
  have hdisj : Disjoint ((S1 n ×ˢ S1 n).filter (fun pq => l1 pq.1 pq.2 = k))
      ((S2 n ×ˢ S2 n).filter (fun pq => l1 pq.1 pq.2 = k)) := by
    rw [Finset.disjoint_left]
    intro ⟨p, q⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
    exact Finset.disjoint_left.1 (disjoint_S1_S2 n) h1.1.1 h2.1.1
  have hflip : ((S2 n ×ˢ S2 n).filter (fun pq => l1 pq.1 pq.2 = k)).card = c11 n k := by
    refine Finset.card_bij (fun pq _ => (flip n pq.1, flip n pq.2)) ?_ ?_ ?_
    · intro pq hpq
      simp only [Finset.mem_filter, Finset.mem_product] at hpq ⊢
      refine ⟨⟨flip_mem_S1 hpq.1.1, flip_mem_S1 hpq.1.2⟩, ?_⟩
      rw [l1_flip (Finset.mem_union_right _ hpq.1.1) (Finset.mem_union_right _ hpq.1.2)]
      exact hpq.2
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_product] at ha hb
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext
        (by rw [← flip_flip_of_S2 ha.1.1, ← flip_flip_of_S2 hb.1.1, hab.1])
        (by rw [← flip_flip_of_S2 ha.1.2, ← flip_flip_of_S2 hb.1.2, hab.2])
    · intro pq hpq
      simp only [Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(flip n pq.1, flip n pq.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨flip_mem_S2 hpq.1.1, flip_mem_S2 hpq.1.2⟩, ?_⟩
        rw [l1_flip (Finset.mem_union_left _ hpq.1.1) (Finset.mem_union_left _ hpq.1.2)]
        exact hpq.2
      · exact Prod.ext (flip_flip_of_S1 hpq.1.1) (flip_flip_of_S1 hpq.1.2)
  rw [hpart, Finset.card_union_of_disjoint hdisj, hflip]
  change (c11 n k + c11 n k) / 2 = c11 n k
  omega

/-! ### Symmetry maps on cube triples -/

/-- Cyclic coordinate rotation. -/
def cyc (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (p.2.1, p.2.2, p.1)

/-- Cyclic coordinate rotation (inverse of `cyc`). -/
def cyc' (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (p.2.2, p.1, p.2.1)

lemma cyc'_mem_S1 {n : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ S1 n) : cyc' p ∈ S1 n := by
  rw [mem_S1_iff] at hp ⊢; simp only [cyc']; omega

lemma cyc'_mem_S2 {n : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ S2 n) : cyc' p ∈ S2 n := by
  rw [mem_S2_iff] at hp ⊢; simp only [cyc']; omega

lemma cyc'_inj : Function.Injective cyc' := by
  intro a b h; simp only [cyc', Prod.mk.injEq] at h
  exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1)

lemma cyc'_cyc (p : ℕ × ℕ × ℕ) : cyc' (cyc p) = p := by
  ext <;> simp [cyc, cyc']

lemma cyc_cyc' (p : ℕ × ℕ × ℕ) : cyc (cyc' p) = p := by
  ext <;> simp [cyc, cyc']

/-- Swap first two coordinates. -/
def swap12 (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (p.2.1, p.1, p.2.2)

lemma cyc_mem_S1 {n : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ S1 n) : cyc p ∈ S1 n := by
  rw [mem_S1_iff] at hp ⊢; simp only [cyc]; omega

lemma cyc_mem_S2 {n : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ S2 n) : cyc p ∈ S2 n := by
  rw [mem_S2_iff] at hp ⊢; simp only [cyc]; omega

lemma swap12_mem_S1 {n : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ S1 n) : swap12 p ∈ S1 n := by
  rw [mem_S1_iff] at hp ⊢; simp only [swap12]; omega

lemma swap12_mem_S2 {n : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ S2 n) : swap12 p ∈ S2 n := by
  rw [mem_S2_iff] at hp ⊢; simp only [swap12]; omega

lemma cyc_inj : Function.Injective cyc := by
  intro a b h; simp only [cyc, Prod.mk.injEq] at h
  exact Prod.ext h.2.2 (Prod.ext h.1 h.2.1)

lemma swap12_inj : Function.Injective swap12 := by
  intro a b h; simp only [swap12, Prod.mk.injEq] at h
  exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)

lemma swap12_swap12 (p : ℕ × ℕ × ℕ) : swap12 (swap12 p) = p := by
  ext <;> simp [swap12]

/-! ### Elementary summation helpers -/

lemma two_mul_sum_range (m : ℕ) : 2 * ∑ i ∈ Finset.range m, i = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      cases m with
      | zero => simp
      | succ m => simp; ring

lemma six_mul_sum_range_sq (m : ℕ) :
    6 * ∑ i ∈ Finset.range (m + 1), i ^ 2 = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      ring

lemma two_mul_sum_sub_tail {k n : ℕ} (hk : k ≤ n) :
    2 * ∑ u ∈ Finset.range n, (k - 1 - u) + k = k ^ 2 := by
  have hsplit : n = k + (n - k) := (Nat.add_sub_of_le hk).symm
  rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ u ∈ Finset.range (n - k), (k - 1 - (k + u)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro u _
    omega
  rw [hzero, Nat.add_zero]
  have hrefl : ∑ u ∈ Finset.range k, (k - 1 - u) = ∑ u ∈ Finset.range k, u :=
    Finset.sum_range_reflect (fun u => u) k
  rw [hrefl, two_mul_sum_range]
  cases k with
  | zero => simp
  | succ k => simp; ring

lemma two_mul_sum_2n1_sub (n : ℕ) :
    2 * ∑ u ∈ Finset.range n, (2 * n - 1 - u) + n = 3 * n ^ 2 := by
  have hcongr : ∑ u ∈ Finset.range n, (2 * n - 1 - u) =
      ∑ u ∈ Finset.range n, (n + (n - 1 - u)) := by
    refine Finset.sum_congr rfl ?_
    intro u hu
    rw [Finset.mem_range] at hu
    omega
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Nat.mul_add, ← sq]
  have htail := two_mul_sum_sub_tail (le_refl n)
  omega

/-! ### Cardinality of `S1 n` -/

lemma card_S1 {n : ℕ} (hn : 1 ≤ n) : (S1 n).card = 3 * n ^ 2 := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S1 n)
    (t := Finset.range (2 * n)) (by
      intro p hp
      rw [Finset.mem_coe, mem_S1_iff] at hp
      exact Finset.mem_range.2 hp.1)
  rw [hfib]
  have hsplit : 2 * n = n + n := by omega
  rw [hsplit, Finset.sum_range_add]
  have hL : ∀ x ∈ Finset.range n,
      ((S1 n).filter (fun p => p.1 = x)).card = n + 1 + x := by
    intro x hx
    rw [Finset.mem_range] at hx
    have hbij : ((S1 n).filter (fun p => p.1 = x)).card =
        (Finset.Icc (n - 1 - x) (2 * n - 1)).card := by
      refine Finset.card_bij (fun p _ => p.2.1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, mem_S1_iff] at hp
        rw [Finset.mem_Icc]
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_filter, mem_S1_iff] at ha hb
        ext <;> omega
      · intro y hy
        rw [Finset.mem_Icc] at hy
        refine ⟨(x, y, 3 * n - 2 - x - y), ?_, rfl⟩
        simp only [Finset.mem_filter, mem_S1_iff]
        refine ⟨⟨by omega, by omega, by omega, by omega⟩, trivial⟩
    rw [hbij, Nat.card_Icc]
    omega
  have hR_sum : ∑ u ∈ Finset.range n, ((S1 n).filter (fun p => p.1 = n + u)).card =
      ∑ u ∈ Finset.range n, ((S1 n).filter (fun p => p.1 = 2 * n - 1 - u)).card := by
    rw [← Finset.sum_range_reflect (fun u => ((S1 n).filter (fun p => p.1 = n + u)).card) n]
    refine Finset.sum_congr rfl ?_
    intro u hu
    rw [Finset.mem_range] at hu
    have heq : (S1 n).filter (fun p => p.1 = n + (n - 1 - u)) =
        (S1 n).filter (fun p => p.1 = 2 * n - 1 - u) := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩
    rw [heq]
  have hR : ∀ u ∈ Finset.range n,
      ((S1 n).filter (fun p => p.1 = 2 * n - 1 - u)).card = n + u := by
    intro u hu
    rw [Finset.mem_range] at hu
    have hbij : ((S1 n).filter (fun p => p.1 = 2 * n - 1 - u)).card =
        (Finset.range (n + u)).card := by
      refine Finset.card_bij (fun p _ => p.2.1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, mem_S1_iff] at hp
        rw [Finset.mem_range]
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_filter, mem_S1_iff] at ha hb
        ext <;> omega
      · intro y hy
        rw [Finset.mem_range] at hy
        refine ⟨(2 * n - 1 - u, y, n - 1 + u - y), ?_, rfl⟩
        simp only [Finset.mem_filter, mem_S1_iff]
        refine ⟨⟨by omega, by omega, by omega, by omega⟩, trivial⟩
    rw [hbij, Finset.card_range]
  rw [Finset.sum_congr rfl hL, hR_sum, Finset.sum_congr rfl hR]
  have hcomb : ∑ x ∈ Finset.range n, (n + 1 + x) + ∑ u ∈ Finset.range n, (n + u) =
      2 * n * n + n + 2 * ∑ x ∈ Finset.range n, x := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  rw [hcomb, two_mul_sum_range]
  cases n with
  | zero => omega
  | succ m => rw [Nat.add_sub_cancel]; ring

/-! ### Case 1: `T n (4 * n - 1) = 3 * n ^ 2` -/

lemma c12_4m1 {n : ℕ} (hn : 1 ≤ n) : c12 n (4 * n - 1) = 3 * n ^ 2 := by
  let F0 := (S1 n ×ˢ S2 n).filter (fun pq => pq.1.1 = 2 * n - 1 ∧ pq.2.1 = 0)
  let F1 := (S1 n ×ˢ S2 n).filter (fun pq => pq.1.2.1 = 2 * n - 1 ∧ pq.2.2.1 = 0)
  let F2 := (S1 n ×ˢ S2 n).filter (fun pq => pq.1.2.2 = 2 * n - 1 ∧ pq.2.2.2 = 0)
  have hpart : (S1 n ×ˢ S2 n).filter (fun pq => l1 pq.1 pq.2 = 4 * n - 1) = F0 ∪ F1 ∪ F2 := by
    ext ⟨p, q⟩
    simp only [F0, F1, F2, Finset.mem_filter, Finset.mem_union, Finset.mem_product,
      mem_S1_iff, mem_S2_iff]
    dsimp only [l1]
    constructor
    · rintro ⟨⟨hp, hq⟩, hl⟩
      have hcases : (p.1 = 2 * n - 1 ∧ q.1 = 0) ∨ (p.2.1 = 2 * n - 1 ∧ q.2.1 = 0) ∨
          (p.2.2 = 2 * n - 1 ∧ q.2.2 = 0) := by omega
      rcases hcases with h | h | h
      · exact Or.inl (Or.inl ⟨⟨hp, hq⟩, h⟩)
      · exact Or.inl (Or.inr ⟨⟨hp, hq⟩, h⟩)
      · exact Or.inr ⟨⟨hp, hq⟩, h⟩
    · rintro ((⟨⟨hp, hq⟩, h1⟩ | ⟨⟨hp, hq⟩, h2⟩) | ⟨⟨hp, hq⟩, h3⟩) <;>
        exact ⟨⟨hp, hq⟩, by omega⟩
  have hd01 : Disjoint F0 F1 := by
    rw [Finset.disjoint_left]
    intro ⟨p, q⟩ h0 h1
    simp only [F0, F1, Finset.mem_filter, Finset.mem_product, mem_S1_iff] at h0 h1
    omega
  have hd02 : Disjoint (F0 ∪ F1) F2 := by
    rw [Finset.disjoint_left]
    intro ⟨p, q⟩ h01 h2
    simp only [F0, F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      mem_S1_iff] at h01 h2
    rcases h01 with h0 | h1 <;> omega
  have hF01 : F0.card = F1.card := by
    refine Finset.card_bij (fun pq _ => (cyc' pq.1, cyc' pq.2)) ?_ ?_ ?_
    · intro pq hpq
      simp only [F0, F1, Finset.mem_filter, Finset.mem_product, cyc'] at hpq ⊢
      exact ⟨⟨cyc'_mem_S1 hpq.1.1, cyc'_mem_S2 hpq.1.2⟩, hpq.2⟩
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (cyc'_inj hab.1) (cyc'_inj hab.2)
    · intro pq hpq
      simp only [F1, Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(cyc pq.1, cyc pq.2), ?_, Prod.ext (cyc'_cyc pq.1) (cyc'_cyc pq.2)⟩
      simp only [F0, Finset.mem_filter, Finset.mem_product, cyc]
      exact ⟨⟨cyc_mem_S1 hpq.1.1, cyc_mem_S2 hpq.1.2⟩, hpq.2⟩
  have hF12 : F1.card = F2.card := by
    refine Finset.card_bij (fun pq _ => (cyc' pq.1, cyc' pq.2)) ?_ ?_ ?_
    · intro pq hpq
      simp only [F1, F2, Finset.mem_filter, Finset.mem_product, cyc'] at hpq ⊢
      exact ⟨⟨cyc'_mem_S1 hpq.1.1, cyc'_mem_S2 hpq.1.2⟩, hpq.2⟩
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (cyc'_inj hab.1) (cyc'_inj hab.2)
    · intro pq hpq
      simp only [F2, Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(cyc pq.1, cyc pq.2), ?_, Prod.ext (cyc'_cyc pq.1) (cyc'_cyc pq.2)⟩
      simp only [F1, Finset.mem_filter, Finset.mem_product, cyc]
      exact ⟨⟨cyc_mem_S1 hpq.1.1, cyc_mem_S2 hpq.1.2⟩, hpq.2⟩
  have hF0_card : F0.card = n ^ 2 := by
    have hbij : F0.card = (Finset.range n ×ˢ Finset.range n).card := by
      refine Finset.card_bij (fun pq _ => (pq.1.2.1, pq.2.2.1 - n)) ?_ ?_ ?_
      · intro pq hpq
        simp only [F0, Finset.mem_filter, Finset.mem_product, mem_S1_iff, mem_S2_iff,
          Finset.mem_range] at hpq ⊢
        exact ⟨by omega, by omega⟩
      · intro a ha b hb hab
        simp only [F0, Finset.mem_filter, Finset.mem_product, mem_S1_iff, mem_S2_iff] at ha hb
        simp only [Prod.mk.injEq] at hab
        ext <;> omega
      · intro xy hxy
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hxy
        refine ⟨((2 * n - 1, xy.1, n - 1 - xy.1), (0, n + xy.2, 2 * n - 1 - xy.2)), ?_, ?_⟩
        · simp only [F0, Finset.mem_filter, Finset.mem_product, mem_S1_iff, mem_S2_iff]
          exact ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩⟩, by simp, by simp⟩
        · exact Prod.ext rfl (by dsimp only; omega)
    rw [hbij, Finset.card_product, Finset.card_range]
    ring
  unfold c12
  rw [hpart, Finset.card_union_of_disjoint hd02, Finset.card_union_of_disjoint hd01,
    ← hF01, ← hF12, ← hF01, hF0_card]
  ring

/-! ### Case 2: `T n (4 * n - 2) = 6 * (n ^ 2 + n - 1)` -/

lemma c11_4m2 {n : ℕ} (hn : 1 ≤ n) : c11 n (4 * n - 2) = 6 * (n ^ 2 + n - 1) := by
  let A0 := (S1 n ×ˢ S1 n).filter (fun pq => pq.1.1 = 0 ∧ pq.2.1 = 2 * n - 1)
  let A1 := (S1 n ×ˢ S1 n).filter (fun pq => pq.1.2.1 = 0 ∧ pq.2.2.1 = 2 * n - 1)
  let A2 := (S1 n ×ˢ S1 n).filter (fun pq => pq.1.2.2 = 0 ∧ pq.2.2.2 = 2 * n - 1)
  let B0 := (S1 n ×ˢ S1 n).filter (fun pq => pq.1.1 = 2 * n - 1 ∧ pq.2.1 = 0)
  let B1 := (S1 n ×ˢ S1 n).filter (fun pq => pq.1.2.1 = 2 * n - 1 ∧ pq.2.2.1 = 0)
  let B2 := (S1 n ×ˢ S1 n).filter (fun pq => pq.1.2.2 = 2 * n - 1 ∧ pq.2.2.2 = 0)
  let A := A0 ∪ A1 ∪ A2
  let B := B0 ∪ B1 ∪ B2
  have hpart : (S1 n ×ˢ S1 n).filter (fun pq => l1 pq.1 pq.2 = 4 * n - 2) = A ∪ B := by
    ext ⟨p, q⟩
    simp only [A, B, A0, A1, A2, B0, B1, B2, Finset.mem_filter, Finset.mem_union,
      Finset.mem_product, mem_S1_iff]
    dsimp only [l1]
    constructor
    · rintro ⟨⟨hp, hq⟩, hl⟩
      have hcases :
          (p.1 = 0 ∧ q.1 = 2 * n - 1) ∨ (p.2.1 = 0 ∧ q.2.1 = 2 * n - 1) ∨
          (p.2.2 = 0 ∧ q.2.2 = 2 * n - 1) ∨ (p.1 = 2 * n - 1 ∧ q.1 = 0) ∨
          (p.2.1 = 2 * n - 1 ∧ q.2.1 = 0) ∨ (p.2.2 = 2 * n - 1 ∧ q.2.2 = 0) := by
        have hs :
            ((q.1 : ℤ) - p.1 ≥ 0 ∧ (q.2.1 : ℤ) - p.2.1 ≤ 0 ∧ (q.2.2 : ℤ) - p.2.2 ≤ 0) ∨
            ((q.1 : ℤ) - p.1 ≤ 0 ∧ (q.2.1 : ℤ) - p.2.1 ≥ 0 ∧ (q.2.2 : ℤ) - p.2.2 ≤ 0) ∨
            ((q.1 : ℤ) - p.1 ≤ 0 ∧ (q.2.1 : ℤ) - p.2.1 ≤ 0 ∧ (q.2.2 : ℤ) - p.2.2 ≥ 0) ∨
            ((q.1 : ℤ) - p.1 ≤ 0 ∧ (q.2.1 : ℤ) - p.2.1 ≥ 0 ∧ (q.2.2 : ℤ) - p.2.2 ≥ 0) ∨
            ((q.1 : ℤ) - p.1 ≥ 0 ∧ (q.2.1 : ℤ) - p.2.1 ≤ 0 ∧ (q.2.2 : ℤ) - p.2.2 ≥ 0) ∨
            ((q.1 : ℤ) - p.1 ≥ 0 ∧ (q.2.1 : ℤ) - p.2.1 ≥ 0 ∧ (q.2.2 : ℤ) - p.2.2 ≤ 0) := by omega
        rcases hs with h | h | h | h | h | h
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
      rcases hcases with h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl ⟨⟨hp, hq⟩, h⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hp, hq⟩, h⟩))
      · exact Or.inl (Or.inr ⟨⟨hp, hq⟩, h⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨⟨hp, hq⟩, h⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨⟨hp, hq⟩, h⟩))
      · exact Or.inr (Or.inr ⟨⟨hp, hq⟩, h⟩)
    · rintro (((⟨⟨hp, hq⟩, h⟩ | ⟨⟨hp, hq⟩, h⟩) | ⟨⟨hp, hq⟩, h⟩) |
        ((⟨⟨hp, hq⟩, h⟩ | ⟨⟨hp, hq⟩, h⟩) | ⟨⟨hp, hq⟩, h⟩)) <;>
        exact ⟨⟨hp, hq⟩, by omega⟩
  have hAd01 : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]; intro ⟨p, q⟩ h0 h1
    simp only [A0, A1, Finset.mem_filter, Finset.mem_product, mem_S1_iff] at h0 h1; omega
  have hAd02 : Disjoint (A0 ∪ A1) A2 := by
    rw [Finset.disjoint_left]; intro ⟨p, q⟩ h01 h2
    simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      mem_S1_iff] at h01 h2
    rcases h01 with h0 | h1 <;> omega
  have hBd01 : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]; intro ⟨p, q⟩ h0 h1
    simp only [B0, B1, Finset.mem_filter, Finset.mem_product, mem_S1_iff] at h0 h1; omega
  have hBd02 : Disjoint (B0 ∪ B1) B2 := by
    rw [Finset.disjoint_left]; intro ⟨p, q⟩ h01 h2
    simp only [B0, B1, B2, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      mem_S1_iff] at h01 h2
    rcases h01 with h0 | h1 <;> omega
  have hA0_card : A0.card = n * (n + 1) := by
    have hbij : A0.card = (Finset.range (n + 1) ×ˢ Finset.range n).card := by
      refine Finset.card_bij (fun pq _ => (pq.1.2.1 - (n - 1), pq.2.2.1)) ?_ ?_ ?_
      · intro pq hpq
        simp only [A0, Finset.mem_filter, Finset.mem_product, mem_S1_iff, Finset.mem_range] at hpq ⊢
        exact ⟨by omega, by omega⟩
      · intro a ha b hb hab
        simp only [A0, Finset.mem_filter, Finset.mem_product, mem_S1_iff] at ha hb
        simp only [Prod.mk.injEq] at hab
        ext <;> omega
      · intro xy hxy
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hxy
        refine ⟨((0, n - 1 + xy.1, 2 * n - 1 - xy.1), (2 * n - 1, xy.2, n - 1 - xy.2)), ?_, ?_⟩
        · simp only [A0, Finset.mem_filter, Finset.mem_product, mem_S1_iff]
          exact ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩⟩, by simp, by simp⟩
        · exact Prod.ext (by dsimp only; omega) rfl
    rw [hbij, Finset.card_product, Finset.card_range, Finset.card_range, mul_comm]
  have hA01 : A0.card = A1.card := by
    refine Finset.card_bij (fun pq _ => (cyc' pq.1, cyc' pq.2)) ?_ ?_ ?_
    · intro pq hpq
      simp only [A0, A1, Finset.mem_filter, Finset.mem_product, cyc'] at hpq ⊢
      exact ⟨⟨cyc'_mem_S1 hpq.1.1, cyc'_mem_S1 hpq.1.2⟩, hpq.2⟩
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab; exact Prod.ext (cyc'_inj hab.1) (cyc'_inj hab.2)
    · intro pq hpq
      simp only [A1, Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(cyc pq.1, cyc pq.2), ?_, Prod.ext (cyc'_cyc pq.1) (cyc'_cyc pq.2)⟩
      simp only [A0, Finset.mem_filter, Finset.mem_product, cyc]
      exact ⟨⟨cyc_mem_S1 hpq.1.1, cyc_mem_S1 hpq.1.2⟩, hpq.2⟩
  have hA12 : A1.card = A2.card := by
    refine Finset.card_bij (fun pq _ => (cyc' pq.1, cyc' pq.2)) ?_ ?_ ?_
    · intro pq hpq
      simp only [A1, A2, Finset.mem_filter, Finset.mem_product, cyc'] at hpq ⊢
      exact ⟨⟨cyc'_mem_S1 hpq.1.1, cyc'_mem_S1 hpq.1.2⟩, hpq.2⟩
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab; exact Prod.ext (cyc'_inj hab.1) (cyc'_inj hab.2)
    · intro pq hpq
      simp only [A2, Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(cyc pq.1, cyc pq.2), ?_, Prod.ext (cyc'_cyc pq.1) (cyc'_cyc pq.2)⟩
      simp only [A1, Finset.mem_filter, Finset.mem_product, cyc]
      exact ⟨⟨cyc_mem_S1 hpq.1.1, cyc_mem_S1 hpq.1.2⟩, hpq.2⟩
  have hAB0 : A0.card = B0.card := by
    refine Finset.card_bij (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_
    · intro pq hpq; simp only [A0, B0, Finset.mem_filter, Finset.mem_product] at hpq ⊢
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2.2, hpq.2.1⟩
    · intro a _ b _ hab; exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    · intro pq hpq; simp only [B0, Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(pq.2, pq.1), ?_, rfl⟩
      simp only [A0, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2.2, hpq.2.1⟩
  have hAB1 : A1.card = B1.card := by
    refine Finset.card_bij (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_
    · intro pq hpq; simp only [A1, B1, Finset.mem_filter, Finset.mem_product] at hpq ⊢
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2.2, hpq.2.1⟩
    · intro a _ b _ hab; exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    · intro pq hpq; simp only [B1, Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(pq.2, pq.1), ?_, rfl⟩
      simp only [A1, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2.2, hpq.2.1⟩
  have hAB2 : A2.card = B2.card := by
    refine Finset.card_bij (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_
    · intro pq hpq; simp only [A2, B2, Finset.mem_filter, Finset.mem_product] at hpq ⊢
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2.2, hpq.2.1⟩
    · intro a _ b _ hab; exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    · intro pq hpq; simp only [B2, Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(pq.2, pq.1), ?_, rfl⟩
      simp only [A2, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2.2, hpq.2.1⟩
  let a := 2 * n - 1
  let b := n - 1
  let corners : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    { ((0, a, b), (a, 0, b)), ((0, b, a), (a, b, 0)),
      ((a, 0, b), (0, a, b)), ((b, 0, a), (b, a, 0)),
      ((a, b, 0), (0, b, a)), ((b, a, 0), (b, 0, a)) }
  have hinter : A ∩ B = corners := by
    ext ⟨p, q⟩
    simp only [A, B, A0, A1, A2, B0, B1, B2, corners, Finset.mem_inter, Finset.mem_union,
      Finset.mem_filter, Finset.mem_product, mem_S1_iff, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    dsimp only [a, b]
    constructor
    · rintro ⟨((⟨⟨hp, hq⟩, hA⟩ | ⟨⟨hp, hq⟩, hA⟩) | ⟨⟨hp, hq⟩, hA⟩),
        ((⟨_, hB⟩ | ⟨_, hB⟩) | ⟨_, hB⟩)⟩
      · exfalso; omega
      · exact Or.inl ⟨Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)),
          Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))⟩
      · exact Or.inr (Or.inl ⟨Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)),
          Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)),
          Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))⟩))
      · exfalso; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)),
          Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)),
           Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)),
           Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))⟩))))
      · exfalso; omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> dsimp only
      · exact ⟨Or.inl (Or.inl ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩⟩, by simp, by simp⟩),
          Or.inl (Or.inr ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩⟩, by simp, by simp⟩)⟩
      · exact ⟨Or.inl (Or.inl ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩⟩, by simp, by simp⟩),
          Or.inr ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩⟩, by simp, by simp⟩⟩
      · exact ⟨Or.inl (Or.inr ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩⟩, by simp, by simp⟩),
          Or.inl (Or.inl ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩⟩, by simp, by simp⟩)⟩
      · exact ⟨Or.inl (Or.inr ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩⟩, by simp, by simp⟩),
          Or.inr ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩⟩, by simp, by simp⟩⟩
      · exact ⟨Or.inr ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩⟩, by simp, by simp⟩,
          Or.inl (Or.inl ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩⟩, by simp, by simp⟩)⟩
      · exact ⟨Or.inr ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩⟩, by simp, by simp⟩,
          Or.inl (Or.inr ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩⟩, by simp, by simp⟩)⟩
  have hcorners : corners.card = 6 := by
    dsimp [corners, a, b]
    rw [Finset.card_insert_of_notMem (by simp [Prod.mk.injEq]; omega),
      Finset.card_insert_of_notMem (by simp [Prod.mk.injEq]; omega),
      Finset.card_insert_of_notMem (by simp [Prod.mk.injEq]; omega),
      Finset.card_insert_of_notMem (by simp [Prod.mk.injEq]; omega),
      Finset.card_insert_of_notMem (by simp [Prod.mk.injEq]; omega),
      Finset.card_singleton]
  have hsum := Finset.card_union_add_card_inter A B
  rw [← hpart] at hsum
  have hAcard : A.card = 3 * n * (n + 1) := by
    simp only [A]
    rw [Finset.card_union_of_disjoint hAd02, Finset.card_union_of_disjoint hAd01,
      ← hA12, ← hA01, hA0_card]
    ring
  have hBcard : B.card = 3 * n * (n + 1) := by
    simp only [B]
    rw [Finset.card_union_of_disjoint hBd02, Finset.card_union_of_disjoint hBd01,
      ← hAB2, ← hAB1, ← hAB0, ← hA12, ← hA01, hA0_card]
    ring
  rw [hinter, hcorners, hAcard, hBcard] at hsum
  change c11 n (4 * n - 2) + 6 = 3 * n * (n + 1) + 3 * n * (n + 1) at hsum
  have hlin : 3 * n * (n + 1) + 3 * n * (n + 1) = 6 * (n ^ 2 + n - 1) + 6 := by
    have hpos : 1 ≤ n ^ 2 + n := by nlinarith
    zify [hpos]
    ring
  omega

/-! ### Case 3: `T n 3 = 3 * (9 * n ^ 2 - 9 * n + 1)` -/

/-- Step-vector subset of `S1 n × S2 n`. -/
def stepSet (n : ℕ) (dx dy dz : ℤ) : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  (S1 n ×ˢ S2 n).filter (fun pq =>
    (pq.2.1 : ℤ) - pq.1.1 = dx ∧ (pq.2.2.1 : ℤ) - pq.1.2.1 = dy ∧
      (pq.2.2.2 : ℤ) - pq.1.2.2 = dz)

lemma stepSet_cyc (n : ℕ) (dx dy dz : ℤ) :
    (stepSet n dx dy dz).card = (stepSet n dy dz dx).card := by
  refine Finset.card_bij (fun pq _ => (cyc pq.1, cyc pq.2)) ?_ ?_ ?_
  · intro pq hpq
    simp only [stepSet, Finset.mem_filter, Finset.mem_product, cyc] at hpq ⊢
    exact ⟨⟨cyc_mem_S1 hpq.1.1, cyc_mem_S2 hpq.1.2⟩, hpq.2.2.1, hpq.2.2.2, hpq.2.1⟩
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (cyc_inj hab.1) (cyc_inj hab.2)
  · intro pq hpq
    simp only [stepSet, Finset.mem_filter, Finset.mem_product] at hpq
    refine ⟨(cyc' pq.1, cyc' pq.2), ?_, Prod.ext (cyc_cyc' pq.1) (cyc_cyc' pq.2)⟩
    simp only [stepSet, Finset.mem_filter, Finset.mem_product, cyc']
    exact ⟨⟨cyc'_mem_S1 hpq.1.1, cyc'_mem_S2 hpq.1.2⟩, hpq.2.2.2, hpq.2.1, hpq.2.2.1⟩

lemma stepSet_swap12 (n : ℕ) (dx dy dz : ℤ) :
    (stepSet n dx dy dz).card = (stepSet n dy dx dz).card := by
  refine Finset.card_bij (fun pq _ => (swap12 pq.1, swap12 pq.2)) ?_ ?_ ?_
  · intro pq hpq
    simp only [stepSet, Finset.mem_filter, Finset.mem_product, swap12] at hpq ⊢
    exact ⟨⟨swap12_mem_S1 hpq.1.1, swap12_mem_S2 hpq.1.2⟩, hpq.2.2.1, hpq.2.1, hpq.2.2.2⟩
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (swap12_inj hab.1) (swap12_inj hab.2)
  · intro pq hpq
    simp only [stepSet, Finset.mem_filter, Finset.mem_product] at hpq
    refine ⟨(swap12 pq.1, swap12 pq.2), ?_,
      Prod.ext (swap12_swap12 pq.1) (swap12_swap12 pq.2)⟩
    simp only [stepSet, Finset.mem_filter, Finset.mem_product, swap12]
    exact ⟨⟨swap12_mem_S1 hpq.1.1, swap12_mem_S2 hpq.1.2⟩, hpq.2.2.1, hpq.2.1, hpq.2.2.2⟩

lemma stepSet_20m1 {n : ℕ} (hn : 1 ≤ n) :
    (stepSet n 2 0 (-1)).card + 3 * n = 3 * n ^ 2 := by
  let keep := (S1 n).filter (fun p => p.1 + 2 < 2 * n ∧ 1 ≤ p.2.2)
  have hkeep : (stepSet n 2 0 (-1)).card = keep.card := by
    refine Finset.card_bij (fun pq _ => pq.1) ?_ ?_ ?_
    · intro pq hpq
      simp only [stepSet, keep, Finset.mem_filter, Finset.mem_product, mem_S1_iff,
        mem_S2_iff] at hpq ⊢
      exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩
    · intro a ha b hb hab
      simp only [stepSet, Finset.mem_filter, Finset.mem_product] at ha hb
      simp only [Prod.ext_iff] at hab
      ext <;> omega
    · intro p hp
      simp only [keep, Finset.mem_filter, mem_S1_iff] at hp
      refine ⟨(p, (p.1 + 2, p.2.1, p.2.2 - 1)), ?_, rfl⟩
      simp only [stepSet, Finset.mem_filter, Finset.mem_product, mem_S1_iff, mem_S2_iff]
      exact ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega⟩⟩, by omega, by omega, by omega⟩
  let comp := (S1 n).filter (fun p => ¬ (p.1 + 2 < 2 * n ∧ 1 ≤ p.2.2))
  let C1 := (S1 n).filter (fun p => p.2.2 = 0)
  let C2 := (S1 n).filter (fun p => 1 ≤ p.2.2 ∧ p.1 = 2 * n - 1)
  let C3 := (S1 n).filter (fun p => 1 ≤ p.2.2 ∧ p.1 = 2 * n - 2)
  have hsplit : keep.card + comp.card = (S1 n).card :=
    Finset.card_filter_add_card_filter_not (s := S1 n) (fun p => p.1 + 2 < 2 * n ∧ 1 ≤ p.2.2)
  have hcomp : comp = C1 ∪ C2 ∪ C3 := by
    ext p
    simp only [comp, C1, C2, C3, Finset.mem_filter, Finset.mem_union, mem_S1_iff]
    constructor
    · rintro ⟨hp, hnot⟩
      have hcases : p.2.2 = 0 ∨ (1 ≤ p.2.2 ∧ p.1 = 2 * n - 1) ∨
          (1 ≤ p.2.2 ∧ p.1 = 2 * n - 2) := by omega
      rcases hcases with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inl (Or.inr ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
    · rintro ((⟨hp, h⟩ | ⟨hp, h⟩) | ⟨hp, h⟩) <;> exact ⟨hp, by omega⟩
  have hc12 : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [C1, C2, Finset.mem_filter] at h1 h2; omega
  have hc123 : Disjoint (C1 ∪ C2) C3 := by
    rw [Finset.disjoint_left]; intro p h12 h3
    simp only [C1, C2, C3, Finset.mem_union, Finset.mem_filter] at h12 h3
    rcases h12 with h1 | h2 <;> omega
  have hC1 : C1.card = n + 1 := by
    have hbij : C1.card = (Finset.range (n + 1)).card := by
      refine Finset.card_bij (fun p _ => p.1 - (n - 1)) ?_ ?_ ?_
      · intro p hp
        simp only [C1, Finset.mem_filter, mem_S1_iff, Finset.mem_range] at hp ⊢; omega
      · intro a ha b hb hab
        simp only [C1, Finset.mem_filter, mem_S1_iff] at ha hb; ext <;> omega
      · intro i hi
        rw [Finset.mem_range] at hi
        refine ⟨(n - 1 + i, 2 * n - 1 - i, 0), ?_, by dsimp only; omega⟩
        simp only [C1, Finset.mem_filter, mem_S1_iff]
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, by simp⟩
    rw [hbij, Finset.card_range]
  have hC2 : C2.card = n - 1 := by
    have hbij : C2.card = (Finset.range (n - 1)).card := by
      refine Finset.card_bij (fun p _ => p.2.1) ?_ ?_ ?_
      · intro p hp
        simp only [C2, Finset.mem_filter, mem_S1_iff, Finset.mem_range] at hp ⊢; omega
      · intro a ha b hb hab
        simp only [C2, Finset.mem_filter, mem_S1_iff] at ha hb; ext <;> omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨(2 * n - 1, j, n - 1 - j), ?_, rfl⟩
        simp only [C2, Finset.mem_filter, mem_S1_iff]
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by simp⟩
    rw [hbij, Finset.card_range]
  have hC3 : C3.card = n := by
    have hbij : C3.card = (Finset.range n).card := by
      refine Finset.card_bij (fun p _ => p.2.1) ?_ ?_ ?_
      · intro p hp
        simp only [C3, Finset.mem_filter, mem_S1_iff, Finset.mem_range] at hp ⊢; omega
      · intro a ha b hb hab
        simp only [C3, Finset.mem_filter, mem_S1_iff] at ha hb; ext <;> omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨(2 * n - 2, j, n - j), ?_, rfl⟩
        simp only [C3, Finset.mem_filter, mem_S1_iff]
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by simp⟩
    rw [hbij, Finset.card_range]
  rw [hkeep, card_S1 hn] at *
  rw [hcomp, Finset.card_union_of_disjoint hc123, Finset.card_union_of_disjoint hc12,
    hC1, hC2, hC3] at hsplit
  omega

lemma stepSet_11m1 {n : ℕ} (hn : 1 ≤ n) :
    (stepSet n 1 1 (-1)).card + (3 * n - 1) = 3 * n ^ 2 := by
  let keep := (S1 n).filter (fun p => p.1 + 1 < 2 * n ∧ p.2.1 + 1 < 2 * n ∧ 1 ≤ p.2.2)
  have hkeep : (stepSet n 1 1 (-1)).card = keep.card := by
    refine Finset.card_bij (fun pq _ => pq.1) ?_ ?_ ?_
    · intro pq hpq
      simp only [stepSet, keep, Finset.mem_filter, Finset.mem_product, mem_S1_iff,
        mem_S2_iff] at hpq ⊢
      exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
    · intro a ha b hb hab
      simp only [stepSet, Finset.mem_filter, Finset.mem_product] at ha hb
      simp only [Prod.ext_iff] at hab
      ext <;> omega
    · intro p hp
      simp only [keep, Finset.mem_filter, mem_S1_iff] at hp
      refine ⟨(p, (p.1 + 1, p.2.1 + 1, p.2.2 - 1)), ?_, rfl⟩
      simp only [stepSet, Finset.mem_filter, Finset.mem_product, mem_S1_iff, mem_S2_iff]
      exact ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega⟩⟩, by omega, by omega, by omega⟩
  let comp := (S1 n).filter (fun p => ¬ (p.1 + 1 < 2 * n ∧ p.2.1 + 1 < 2 * n ∧ 1 ≤ p.2.2))
  let D1 := (S1 n).filter (fun p => p.2.2 = 0)
  let D2 := (S1 n).filter (fun p => 1 ≤ p.2.2 ∧ p.1 = 2 * n - 1)
  let D3 := (S1 n).filter (fun p => 1 ≤ p.2.2 ∧ p.1 < 2 * n - 1 ∧ p.2.1 = 2 * n - 1)
  have hsplit : keep.card + comp.card = (S1 n).card :=
    Finset.card_filter_add_card_filter_not (s := S1 n)
      (fun p => p.1 + 1 < 2 * n ∧ p.2.1 + 1 < 2 * n ∧ 1 ≤ p.2.2)
  have hcomp : comp = D1 ∪ D2 ∪ D3 := by
    ext p
    simp only [comp, D1, D2, D3, Finset.mem_filter, Finset.mem_union, mem_S1_iff]
    constructor
    · rintro ⟨hp, hnot⟩
      have hcases : p.2.2 = 0 ∨ (1 ≤ p.2.2 ∧ p.1 = 2 * n - 1) ∨
          (1 ≤ p.2.2 ∧ p.1 < 2 * n - 1 ∧ p.2.1 = 2 * n - 1) := by omega
      rcases hcases with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inl (Or.inr ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
    · rintro ((⟨hp, h⟩ | ⟨hp, h⟩) | ⟨hp, h⟩) <;> exact ⟨hp, by omega⟩
  have hd12 : Disjoint D1 D2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [D1, D2, Finset.mem_filter] at h1 h2; omega
  have hd123 : Disjoint (D1 ∪ D2) D3 := by
    rw [Finset.disjoint_left]; intro p h12 h3
    simp only [D1, D2, D3, Finset.mem_union, Finset.mem_filter] at h12 h3
    rcases h12 with h1 | h2 <;> omega
  have hD1 : D1.card = n + 1 := by
    have hbij : D1.card = (Finset.range (n + 1)).card := by
      refine Finset.card_bij (fun p _ => p.1 - (n - 1)) ?_ ?_ ?_
      · intro p hp
        simp only [D1, Finset.mem_filter, mem_S1_iff, Finset.mem_range] at hp ⊢; omega
      · intro a ha b hb hab
        simp only [D1, Finset.mem_filter, mem_S1_iff] at ha hb; ext <;> omega
      · intro i hi
        rw [Finset.mem_range] at hi
        refine ⟨(n - 1 + i, 2 * n - 1 - i, 0), ?_, by dsimp only; omega⟩
        simp only [D1, Finset.mem_filter, mem_S1_iff]
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, by simp⟩
    rw [hbij, Finset.card_range]
  have hD2 : D2.card = n - 1 := by
    have hbij : D2.card = (Finset.range (n - 1)).card := by
      refine Finset.card_bij (fun p _ => p.2.1) ?_ ?_ ?_
      · intro p hp
        simp only [D2, Finset.mem_filter, mem_S1_iff, Finset.mem_range] at hp ⊢; omega
      · intro a ha b hb hab
        simp only [D2, Finset.mem_filter, mem_S1_iff] at ha hb; ext <;> omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨(2 * n - 1, j, n - 1 - j), ?_, rfl⟩
        simp only [D2, Finset.mem_filter, mem_S1_iff]
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by simp⟩
    rw [hbij, Finset.card_range]
  have hD3 : D3.card = n - 1 := by
    have hbij : D3.card = (Finset.range (n - 1)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [D3, Finset.mem_filter, mem_S1_iff, Finset.mem_range] at hp ⊢; omega
      · intro a ha b hb hab
        simp only [D3, Finset.mem_filter, mem_S1_iff] at ha hb; ext <;> omega
      · intro i hi
        rw [Finset.mem_range] at hi
        refine ⟨(i, 2 * n - 1, n - 1 - i), ?_, rfl⟩
        simp only [D3, Finset.mem_filter, mem_S1_iff]
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, by simp⟩
    rw [hbij, Finset.card_range]
  rw [hkeep, card_S1 hn] at *
  rw [hcomp, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
    hD1, hD2, hD3] at hsplit
  omega

lemma c12_3 {n : ℕ} (hn : 1 ≤ n) : c12 n 3 = 3 * (9 * n ^ 2 - 9 * n + 1) := by
  let vecs : Finset (ℤ × ℤ × ℤ) :=
    {(2, 0, -1), (0, 2, -1), (1, 1, -1),
     (-1, 2, 0), (-1, 0, 2), (-1, 1, 1),
     (0, -1, 2), (2, -1, 0), (1, -1, 1)}
  have hpart : (S1 n ×ˢ S2 n).filter (fun pq => l1 pq.1 pq.2 = 3) =
      vecs.biUnion (fun v => stepSet n v.1 v.2.1 v.2.2) := by
    ext ⟨p, q⟩
    simp only [vecs, stepSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
      mem_S1_iff, mem_S2_iff, Finset.mem_insert, Finset.mem_singleton]
    dsimp only [l1]
    constructor
    · rintro ⟨⟨hp, hq⟩, hl⟩
      have hneg :
          ((0 ≤ (q.1 : ℤ) - p.1 ∧ 0 ≤ (q.2.1 : ℤ) - p.2.1 ∧ (q.2.2 : ℤ) - p.2.2 = -1) ∨
           (0 ≤ (q.1 : ℤ) - p.1 ∧ (q.2.1 : ℤ) - p.2.1 = -1 ∧ 0 ≤ (q.2.2 : ℤ) - p.2.2) ∨
           ((q.1 : ℤ) - p.1 = -1 ∧ 0 ≤ (q.2.1 : ℤ) - p.2.1 ∧ 0 ≤ (q.2.2 : ℤ) - p.2.2)) := by
        omega
      rcases hneg with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have hs : ((q.1 : ℤ) - p.1 = 2 ∧ (q.2.1 : ℤ) - p.2.1 = 0) ∨
            ((q.1 : ℤ) - p.1 = 0 ∧ (q.2.1 : ℤ) - p.2.1 = 2) ∨
            ((q.1 : ℤ) - p.1 = 1 ∧ (q.2.1 : ℤ) - p.2.1 = 1) := by omega
        rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨(2, 0, -1), Or.inl rfl, ⟨hp, hq⟩, ha, hb, h3⟩
        · exact ⟨(0, 2, -1), Or.inr (Or.inl rfl), ⟨hp, hq⟩, ha, hb, h3⟩
        · exact ⟨(1, 1, -1), Or.inr (Or.inr (Or.inl rfl)), ⟨hp, hq⟩, ha, hb, h3⟩
      · have hs : ((q.1 : ℤ) - p.1 = 0 ∧ (q.2.2 : ℤ) - p.2.2 = 2) ∨
            ((q.1 : ℤ) - p.1 = 2 ∧ (q.2.2 : ℤ) - p.2.2 = 0) ∨
            ((q.1 : ℤ) - p.1 = 1 ∧ (q.2.2 : ℤ) - p.2.2 = 1) := by omega
        rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨(0, -1, 2), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
            ⟨hp, hq⟩, ha, h2, hb⟩
        · exact ⟨(2, -1, 0),
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))),
            ⟨hp, hq⟩, ha, h2, hb⟩
        · exact ⟨(1, -1, 1),
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))),
            ⟨hp, hq⟩, ha, h2, hb⟩
      · have hs : ((q.2.1 : ℤ) - p.2.1 = 2 ∧ (q.2.2 : ℤ) - p.2.2 = 0) ∨
            ((q.2.1 : ℤ) - p.2.1 = 0 ∧ (q.2.2 : ℤ) - p.2.2 = 2) ∨
            ((q.2.1 : ℤ) - p.2.1 = 1 ∧ (q.2.2 : ℤ) - p.2.2 = 1) := by omega
        rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨(-1, 2, 0), Or.inr (Or.inr (Or.inr (Or.inl rfl))),
            ⟨hp, hq⟩, h1, ha, hb⟩
        · exact ⟨(-1, 0, 2), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
            ⟨hp, hq⟩, h1, ha, hb⟩
        · exact ⟨(-1, 1, 1), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
            ⟨hp, hq⟩, h1, ha, hb⟩
    · rintro ⟨v, hv, ⟨hp, hq⟩, h1, h2, h3⟩
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨⟨hp, hq⟩, by dsimp only at h1 h2 h3; omega⟩
  have hdisj : (vecs : Set (ℤ × ℤ × ℤ)).PairwiseDisjoint
      (fun v => stepSet n v.1 v.2.1 v.2.2) := by
    intro v1 _ v2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨p, q⟩ h1 h2
    simp only [stepSet, Finset.mem_filter] at h1 h2
    apply hne
    ext <;> omega
  unfold c12
  rw [hpart, Finset.card_biUnion hdisj]
  have hsum : ∑ v ∈ vecs, (stepSet n v.1 v.2.1 v.2.2).card =
      6 * (stepSet n 2 0 (-1)).card + 3 * (stepSet n 1 1 (-1)).card := by
    dsimp [vecs]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    have ha := stepSet_swap12 n 2 0 (-1)
    have hb1 := stepSet_cyc n 2 0 (-1)
    have hb2 := stepSet_cyc n 0 (-1) 2
    have hc1 := stepSet_cyc n 0 2 (-1)
    have hc2 := stepSet_cyc n 2 (-1) 0
    have hd1 := stepSet_cyc n 1 1 (-1)
    have hd2 := stepSet_cyc n 1 (-1) 1
    dsimp only
    omega
  rw [hsum]
  have h1 := stepSet_20m1 hn
  have h2 := stepSet_11m1 hn
  have hn2 : n ≤ n ^ 2 := by nlinarith
  omega

/-! ### Case 4: `T n (2 * n) = n * (7 * n ^ 2 - 1)` -/

lemma P0_fiber_card {n a : ℕ} (hn : 1 ≤ n) (ha : a ≤ n) :
    ((S1 n).filter (fun p => p.1 < n ∧ a ≤ p.2.1 ∧ n - a ≤ p.2.2)).card =
      n ^ 2 + a * (n - a) := by
  let S := (S1 n).filter (fun p => p.1 < n ∧ a ≤ p.2.1 ∧ n - a ≤ p.2.2)
  have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S)
    (t := Finset.range n) (by
      intro p hp
      simp only [Finset.mem_coe, S, Finset.mem_filter] at hp
      exact Finset.mem_range.2 hp.2.1)
  have hinner : ∀ u ∈ Finset.range n,
      (S.filter (fun p => p.1 = u)).card + (a - 1 - u) + (n - a - 1 - u) = 2 * n - 1 - u := by
    intro u hu
    rw [Finset.mem_range] at hu
    let b := n - a
    have hbij : (S.filter (fun p => p.1 = u)).card =
        (Finset.Icc (b - 1 - u) (min (n + b - 1) (2 * n - 2 - u))).card := by
      refine Finset.card_bij (fun p _ => p.2.1 - a) ?_ ?_ ?_
      · intro p hp
        simp only [S, Finset.mem_filter, mem_S1_iff] at hp
        rw [Finset.mem_Icc]
        dsimp only [b]
        omega
      · intro p hp q hq heq
        simp only [S, Finset.mem_filter, mem_S1_iff] at hp hq
        ext <;> omega
      · intro v hv
        rw [Finset.mem_Icc] at hv
        dsimp only [b] at hv
        refine ⟨(u, a + v, 3 * n - 2 - u - a - v), ?_, by dsimp only; omega⟩
        simp only [S, Finset.mem_filter, mem_S1_iff]
        exact ⟨⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩, by simp⟩
    rw [hbij, Nat.card_Icc]
    dsimp only [b]
    omega
  have hsum : S.card * 2 + 2 * ∑ u ∈ Finset.range n, (a - 1 - u) +
      2 * ∑ u ∈ Finset.range n, (n - a - 1 - u) =
      2 * ∑ u ∈ Finset.range n, (2 * n - 1 - u) := by
    have hs := Finset.sum_congr rfl hinner
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
    rw [← hfib] at hs
    change S.card + ∑ u ∈ Finset.range n, (a - 1 - u) +
        ∑ u ∈ Finset.range n, (n - a - 1 - u) =
        ∑ u ∈ Finset.range n, (2 * n - 1 - u) at hs
    omega
  have t1 := two_mul_sum_sub_tail ha
  have t2 := two_mul_sum_sub_tail (Nat.sub_le n a)
  have t3 := two_mul_sum_2n1_sub n
  have hsq : a ^ 2 + (n - a) ^ 2 + 2 * (a * (n - a)) = n ^ 2 := by
    zify [ha]; ring
  have han : a + (n - a) = n := by omega
  have htot : 2 * S.card + a ^ 2 + (n - a) ^ 2 = 3 * n ^ 2 := by linarith
  dsimp only [S] at htot
  linarith [htot, hsq]

lemma c11_2n {n : ℕ} (hn : 1 ≤ n) : c11 n (2 * n) = n * (7 * n ^ 2 - 1) := by
  let P0 := (S1 n ×ˢ S1 n).filter
    (fun pq => pq.2.1 = pq.1.1 + n ∧ pq.2.2.1 ≤ pq.1.2.1 ∧ pq.2.2.2 ≤ pq.1.2.2)
  let P1 := (S1 n ×ˢ S1 n).filter
    (fun pq => pq.2.2.1 = pq.1.2.1 + n ∧ pq.2.2.2 ≤ pq.1.2.2 ∧ pq.2.1 ≤ pq.1.1)
  let P2 := (S1 n ×ˢ S1 n).filter
    (fun pq => pq.2.2.2 = pq.1.2.2 + n ∧ pq.2.1 ≤ pq.1.1 ∧ pq.2.2.1 ≤ pq.1.2.1)
  let N0 := (S1 n ×ˢ S1 n).filter
    (fun pq => pq.1.1 = pq.2.1 + n ∧ pq.1.2.1 ≤ pq.2.2.1 ∧ pq.1.2.2 ≤ pq.2.2.2)
  let N1 := (S1 n ×ˢ S1 n).filter
    (fun pq => pq.1.2.1 = pq.2.2.1 + n ∧ pq.1.2.2 ≤ pq.2.2.2 ∧ pq.1.1 ≤ pq.2.1)
  let N2 := (S1 n ×ˢ S1 n).filter
    (fun pq => pq.1.2.2 = pq.2.2.2 + n ∧ pq.1.1 ≤ pq.2.1 ∧ pq.1.2.1 ≤ pq.2.2.1)
  let P := P0 ∪ P1 ∪ P2
  let N := N0 ∪ N1 ∪ N2
  have hpart : (S1 n ×ˢ S1 n).filter (fun pq => l1 pq.1 pq.2 = 2 * n) = P ∪ N := by
    ext ⟨p, q⟩
    simp only [P, N, P0, P1, P2, N0, N1, N2, Finset.mem_filter, Finset.mem_union,
      Finset.mem_product, mem_S1_iff]
    dsimp only [l1]
    constructor
    · rintro ⟨⟨hp, hq⟩, hl⟩
      have hcases :
          (q.1 = p.1 + n ∧ q.2.1 ≤ p.2.1 ∧ q.2.2 ≤ p.2.2) ∨
          (q.2.1 = p.2.1 + n ∧ q.2.2 ≤ p.2.2 ∧ q.1 ≤ p.1) ∨
          (q.2.2 = p.2.2 + n ∧ q.1 ≤ p.1 ∧ q.2.1 ≤ p.2.1) ∨
          (p.1 = q.1 + n ∧ p.2.1 ≤ q.2.1 ∧ p.2.2 ≤ q.2.2) ∨
          (p.2.1 = q.2.1 + n ∧ p.2.2 ≤ q.2.2 ∧ p.1 ≤ q.1) ∨
          (p.2.2 = q.2.2 + n ∧ p.1 ≤ q.1 ∧ p.2.1 ≤ q.2.1) := by
        have hs :
            ((q.1 : ℤ) - p.1 ≥ 0 ∧ (q.2.1 : ℤ) - p.2.1 ≤ 0 ∧ (q.2.2 : ℤ) - p.2.2 ≤ 0) ∨
            ((q.1 : ℤ) - p.1 ≤ 0 ∧ (q.2.1 : ℤ) - p.2.1 ≥ 0 ∧ (q.2.2 : ℤ) - p.2.2 ≤ 0) ∨
            ((q.1 : ℤ) - p.1 ≤ 0 ∧ (q.2.1 : ℤ) - p.2.1 ≤ 0 ∧ (q.2.2 : ℤ) - p.2.2 ≥ 0) ∨
            ((q.1 : ℤ) - p.1 ≤ 0 ∧ (q.2.1 : ℤ) - p.2.1 ≥ 0 ∧ (q.2.2 : ℤ) - p.2.2 ≥ 0) ∨
            ((q.1 : ℤ) - p.1 ≥ 0 ∧ (q.2.1 : ℤ) - p.2.1 ≤ 0 ∧ (q.2.2 : ℤ) - p.2.2 ≥ 0) ∨
            ((q.1 : ℤ) - p.1 ≥ 0 ∧ (q.2.1 : ℤ) - p.2.1 ≥ 0 ∧ (q.2.2 : ℤ) - p.2.2 ≤ 0) := by omega
        rcases hs with h | h | h | h | h | h
        · exact Or.inl ⟨by omega, by omega, by omega⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))
      rcases hcases with h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl ⟨⟨hp, hq⟩, h⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hp, hq⟩, h⟩))
      · exact Or.inl (Or.inr ⟨⟨hp, hq⟩, h⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨⟨hp, hq⟩, h⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨⟨hp, hq⟩, h⟩))
      · exact Or.inr (Or.inr ⟨⟨hp, hq⟩, h⟩)
    · rintro (((⟨⟨hp, hq⟩, h⟩ | ⟨⟨hp, hq⟩, h⟩) | ⟨⟨hp, hq⟩, h⟩) |
        ((⟨⟨hp, hq⟩, h⟩ | ⟨⟨hp, hq⟩, h⟩) | ⟨⟨hp, hq⟩, h⟩)) <;>
        exact ⟨⟨hp, hq⟩, by omega⟩
  have hPd01 : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]; intro ⟨p, q⟩ h0 h1
    simp only [P0, P1, Finset.mem_filter] at h0 h1; omega
  have hPd02 : Disjoint (P0 ∪ P1) P2 := by
    rw [Finset.disjoint_left]; intro ⟨p, q⟩ h01 h2
    simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter] at h01 h2
    rcases h01 with h0 | h1 <;> omega
  have hNd01 : Disjoint N0 N1 := by
    rw [Finset.disjoint_left]; intro ⟨p, q⟩ h0 h1
    simp only [N0, N1, Finset.mem_filter] at h0 h1; omega
  have hNd02 : Disjoint (N0 ∪ N1) N2 := by
    rw [Finset.disjoint_left]; intro ⟨p, q⟩ h01 h2
    simp only [N0, N1, N2, Finset.mem_union, Finset.mem_filter] at h01 h2
    rcases h01 with h0 | h1 <;> omega
  have hP01 : P0.card = P1.card := by
    refine Finset.card_bij (fun pq _ => (cyc' pq.1, cyc' pq.2)) ?_ ?_ ?_
    · intro pq hpq
      simp only [P0, P1, Finset.mem_filter, Finset.mem_product, cyc'] at hpq ⊢
      exact ⟨⟨cyc'_mem_S1 hpq.1.1, cyc'_mem_S1 hpq.1.2⟩, hpq.2⟩
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab; exact Prod.ext (cyc'_inj hab.1) (cyc'_inj hab.2)
    · intro pq hpq
      simp only [P1, Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(cyc pq.1, cyc pq.2), ?_, Prod.ext (cyc'_cyc pq.1) (cyc'_cyc pq.2)⟩
      simp only [P0, Finset.mem_filter, Finset.mem_product, cyc]
      exact ⟨⟨cyc_mem_S1 hpq.1.1, cyc_mem_S1 hpq.1.2⟩, hpq.2⟩
  have hP12 : P1.card = P2.card := by
    refine Finset.card_bij (fun pq _ => (cyc' pq.1, cyc' pq.2)) ?_ ?_ ?_
    · intro pq hpq
      simp only [P1, P2, Finset.mem_filter, Finset.mem_product, cyc'] at hpq ⊢
      exact ⟨⟨cyc'_mem_S1 hpq.1.1, cyc'_mem_S1 hpq.1.2⟩, hpq.2⟩
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab; exact Prod.ext (cyc'_inj hab.1) (cyc'_inj hab.2)
    · intro pq hpq
      simp only [P2, Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(cyc pq.1, cyc pq.2), ?_, Prod.ext (cyc'_cyc pq.1) (cyc'_cyc pq.2)⟩
      simp only [P1, Finset.mem_filter, Finset.mem_product, cyc]
      exact ⟨⟨cyc_mem_S1 hpq.1.1, cyc_mem_S1 hpq.1.2⟩, hpq.2⟩
  have hPN0 : P0.card = N0.card := by
    refine Finset.card_bij (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_
    · intro pq hpq; simp only [P0, N0, Finset.mem_filter, Finset.mem_product] at hpq ⊢
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2⟩
    · intro a _ b _ hab; exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    · intro pq hpq; simp only [N0, Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(pq.2, pq.1), ?_, rfl⟩
      simp only [P0, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2⟩
  have hPN1 : P1.card = N1.card := by
    refine Finset.card_bij (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_
    · intro pq hpq; simp only [P1, N1, Finset.mem_filter, Finset.mem_product] at hpq ⊢
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2⟩
    · intro a _ b _ hab; exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    · intro pq hpq; simp only [N1, Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(pq.2, pq.1), ?_, rfl⟩
      simp only [P1, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2⟩
  have hPN2 : P2.card = N2.card := by
    refine Finset.card_bij (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_
    · intro pq hpq; simp only [P2, N2, Finset.mem_filter, Finset.mem_product] at hpq ⊢
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2⟩
    · intro a _ b _ hab; exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    · intro pq hpq; simp only [N2, Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(pq.2, pq.1), ?_, rfl⟩
      simp only [P2, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2⟩
  have hP0_sum : P0.card = ∑ a ∈ Finset.range (n + 1), (n ^ 2 + a * (n - a)) := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun pq : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        pq.1.2.1 - pq.2.2.1) (s := P0) (t := Finset.range (n + 1)) (by
      intro pq hpq
      simp only [Finset.mem_coe, P0, Finset.mem_filter, Finset.mem_product, mem_S1_iff,
        Finset.mem_range] at hpq ⊢
      omega)
    rw [hfib]
    refine Finset.sum_congr rfl ?_
    intro a ha
    rw [Finset.mem_range] at ha
    have hbij : (P0.filter (fun pq => pq.1.2.1 - pq.2.2.1 = a)).card =
        ((S1 n).filter (fun p => p.1 < n ∧ a ≤ p.2.1 ∧ n - a ≤ p.2.2)).card := by
      refine Finset.card_bij (fun pq _ => pq.1) ?_ ?_ ?_
      · intro pq hpq
        simp only [P0, Finset.mem_filter, Finset.mem_product, mem_S1_iff] at hpq ⊢
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
      · intro x hx y hy hxy
        simp only [P0, Finset.mem_filter, Finset.mem_product, mem_S1_iff] at hx hy
        simp only [Prod.ext_iff] at hxy
        ext <;> omega
      · intro p hp
        simp only [Finset.mem_filter, mem_S1_iff] at hp
        refine ⟨(p, (p.1 + n, p.2.1 - a, p.2.2 - (n - a))), ?_, rfl⟩
        simp only [P0, Finset.mem_filter, Finset.mem_product, mem_S1_iff]
        exact ⟨⟨⟨⟨by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega⟩⟩, by simp, by omega, by omega⟩,
          by omega⟩
    rw [hbij]
    exact P0_fiber_card hn (by omega)
  have h6P0 : 6 * P0.card = n * (n + 1) * (7 * n - 1) := by
    have h1 : ∑ a ∈ Finset.range (n + 1), (n ^ 2 + a * (n - a)) +
        ∑ a ∈ Finset.range (n + 1), a ^ 2 =
        ∑ a ∈ Finset.range (n + 1), (n ^ 2 + n * a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro a ha
      rw [Finset.mem_range] at ha
      zify [Nat.le_of_lt_succ ha]
      ring
    have h2 : ∑ a ∈ Finset.range (n + 1), (n ^ 2 + n * a) =
        (n + 1) * n ^ 2 + n * ∑ a ∈ Finset.range (n + 1), a := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← Finset.mul_sum]
    have h12 : P0.card + ∑ a ∈ Finset.range (n + 1), a ^ 2 =
        (n + 1) * n ^ 2 + n * ∑ a ∈ Finset.range (n + 1), a := by
      rw [hP0_sum, h1, h2]
    have h3 := two_mul_sum_range (n + 1)
    have h4 := six_mul_sum_range_sq n
    have h6 : 6 * (n + 1) * n ^ 2 + 3 * n * ((n + 1) * n) =
        6 * P0.card + n * (n + 1) * (2 * n + 1) := by
      rw [Nat.add_sub_cancel] at h3
      have h3' := congrArg (3 * n * ·) h3
      have h12' := congrArg (6 * ·) h12
      linarith [h12', h3', h4]
    have hpoly : n * (n + 1) * (7 * n - 1) + n * (n + 1) * (2 * n + 1) =
        6 * (n + 1) * n ^ 2 + 3 * n * ((n + 1) * n) := by
      have h7 : 1 ≤ 7 * n := by omega
      zify [h7]; ring
    omega
  -- Now count `(P ∩ N)` via its 6 disjoint off-diagonal intersections
  let I01 := (S1 n ×ˢ S1 n).filter
    (fun pq => pq.2.1 = pq.1.1 + n ∧ pq.1.2.1 = pq.2.2.1 + n ∧ pq.2.2.2 = pq.1.2.2)
  let I02 := (S1 n ×ˢ S1 n).filter
    (fun pq => pq.2.1 = pq.1.1 + n ∧ pq.1.2.2 = pq.2.2.2 + n ∧ pq.2.2.1 = pq.1.2.1)
  let I10 := (S1 n ×ˢ S1 n).filter
    (fun pq => pq.2.2.1 = pq.1.2.1 + n ∧ pq.1.1 = pq.2.1 + n ∧ pq.2.2.2 = pq.1.2.2)
  let I12 := (S1 n ×ˢ S1 n).filter
    (fun pq => pq.2.2.1 = pq.1.2.1 + n ∧ pq.1.2.2 = pq.2.2.2 + n ∧ pq.2.1 = pq.1.1)
  let I20 := (S1 n ×ˢ S1 n).filter
    (fun pq => pq.2.2.2 = pq.1.2.2 + n ∧ pq.1.1 = pq.2.1 + n ∧ pq.2.2.1 = pq.1.2.1)
  let I21 := (S1 n ×ˢ S1 n).filter
    (fun pq => pq.2.2.2 = pq.1.2.2 + n ∧ pq.1.2.1 = pq.2.2.1 + n ∧ pq.2.1 = pq.1.1)
  have hinter : P ∩ N = I01 ∪ I02 ∪ I10 ∪ I12 ∪ I20 ∪ I21 := by
    ext ⟨p, q⟩
    simp only [P, N, P0, P1, P2, N0, N1, N2, I01, I02, I10, I12, I20, I21,
      Finset.mem_inter, Finset.mem_union, Finset.mem_filter, Finset.mem_product, mem_S1_iff]
    constructor
    · rintro ⟨((⟨⟨hp, hq⟩, hP⟩ | ⟨⟨hp, hq⟩, hP⟩) | ⟨⟨hp, hq⟩, hP⟩),
        ((⟨_, hN⟩ | ⟨_, hN⟩) | ⟨_, hN⟩)⟩
      · exfalso; omega
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨hp, hq⟩, hP.1, hN.1, by omega⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hp, hq⟩, hP.1, hN.1, by omega⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hp, hq⟩, hP.1, hN.1, by omega⟩)))
      · exfalso; omega
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hp, hq⟩, hP.1, hN.1, by omega⟩))
      · exact Or.inl (Or.inr ⟨⟨hp, hq⟩, hP.1, hN.1, by omega⟩)
      · exact Or.inr ⟨⟨hp, hq⟩, hP.1, hN.1, by omega⟩
      · exfalso; omega
    · rintro (((((⟨⟨hp, hq⟩, h⟩ | ⟨⟨hp, hq⟩, h⟩) | ⟨⟨hp, hq⟩, h⟩) | ⟨⟨hp, hq⟩, h⟩) |
        ⟨⟨hp, hq⟩, h⟩) | ⟨⟨hp, hq⟩, h⟩)
      · exact ⟨Or.inl (Or.inl ⟨⟨hp, hq⟩, by omega, by omega, by omega⟩),
          Or.inl (Or.inr ⟨⟨hp, hq⟩, by omega, by omega, by omega⟩)⟩
      · exact ⟨Or.inl (Or.inl ⟨⟨hp, hq⟩, by omega, by omega, by omega⟩),
          Or.inr ⟨⟨hp, hq⟩, by omega, by omega, by omega⟩⟩
      · exact ⟨Or.inl (Or.inr ⟨⟨hp, hq⟩, by omega, by omega, by omega⟩),
          Or.inl (Or.inl ⟨⟨hp, hq⟩, by omega, by omega, by omega⟩)⟩
      · exact ⟨Or.inl (Or.inr ⟨⟨hp, hq⟩, by omega, by omega, by omega⟩),
          Or.inr ⟨⟨hp, hq⟩, by omega, by omega, by omega⟩⟩
      · exact ⟨Or.inr ⟨⟨hp, hq⟩, by omega, by omega, by omega⟩,
          Or.inl (Or.inl ⟨⟨hp, hq⟩, by omega, by omega, by omega⟩)⟩
      · exact ⟨Or.inr ⟨⟨hp, hq⟩, by omega, by omega, by omega⟩,
          Or.inl (Or.inr ⟨⟨hp, hq⟩, by omega, by omega, by omega⟩)⟩
  have hd_I01_I02 : Disjoint I01 I02 := by
    rw [Finset.disjoint_left]; intro ⟨p, q⟩ h1 h2
    simp only [I01, I02, Finset.mem_filter] at h1 h2; omega
  have hd_12_10 : Disjoint (I01 ∪ I02) I10 := by
    rw [Finset.disjoint_left]; intro ⟨p, q⟩ h1 h2
    simp only [I01, I02, I10, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h | h <;> omega
  have hd_3_12 : Disjoint (I01 ∪ I02 ∪ I10) I12 := by
    rw [Finset.disjoint_left]; intro ⟨p, q⟩ h1 h2
    simp only [I01, I02, I10, I12, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with (h | h) | h <;> omega
  have hd_4_20 : Disjoint (I01 ∪ I02 ∪ I10 ∪ I12) I20 := by
    rw [Finset.disjoint_left]; intro ⟨p, q⟩ h1 h2
    simp only [I01, I02, I10, I12, I20, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ((h | h) | h) | h <;> omega
  have hd_5_21 : Disjoint (I01 ∪ I02 ∪ I10 ∪ I12 ∪ I20) I21 := by
    rw [Finset.disjoint_left]; intro ⟨p, q⟩ h1 h2
    simp only [I01, I02, I10, I12, I20, I21, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with (((h | h) | h) | h) | h <;> omega
  have hI01_card : I01.card = n ^ 2 := by
    have hbij : I01.card = (Finset.range n ×ˢ Finset.range n).card := by
      refine Finset.card_bij (fun pq _ => (pq.1.1, pq.2.2.1)) ?_ ?_ ?_
      · intro pq hpq
        simp only [I01, Finset.mem_filter, Finset.mem_product, mem_S1_iff, Finset.mem_range] at hpq ⊢
        exact ⟨by omega, by omega⟩
      · intro a ha b hb hab
        simp only [I01, Finset.mem_filter, Finset.mem_product, mem_S1_iff] at ha hb
        simp only [Prod.mk.injEq] at hab
        ext <;> omega
      · intro xy hxy
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hxy
        refine ⟨((xy.1, xy.2 + n, 2 * n - 2 - xy.1 - xy.2),
          (xy.1 + n, xy.2, 2 * n - 2 - xy.1 - xy.2)), ?_, rfl⟩
        simp only [I01, Finset.mem_filter, Finset.mem_product, mem_S1_iff]
        exact ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega⟩⟩, by simp, by simp, by simp⟩
    rw [hbij, Finset.card_product, Finset.card_range]; ring
  have hI01_I12 : I01.card = I12.card := by
    refine Finset.card_bij (fun pq _ => (cyc' pq.1, cyc' pq.2)) ?_ ?_ ?_
    · intro pq hpq; simp only [I01, I12, Finset.mem_filter, Finset.mem_product, cyc'] at hpq ⊢
      exact ⟨⟨cyc'_mem_S1 hpq.1.1, cyc'_mem_S1 hpq.1.2⟩, hpq.2⟩
    · intro a _ b _ hab; simp only [Prod.mk.injEq] at hab; exact Prod.ext (cyc'_inj hab.1) (cyc'_inj hab.2)
    · intro pq hpq
      simp only [I12, Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(cyc pq.1, cyc pq.2), ?_, Prod.ext (cyc'_cyc pq.1) (cyc'_cyc pq.2)⟩
      simp only [I01, Finset.mem_filter, Finset.mem_product, cyc]
      exact ⟨⟨cyc_mem_S1 hpq.1.1, cyc_mem_S1 hpq.1.2⟩, hpq.2⟩
  have hI12_I20 : I12.card = I20.card := by
    refine Finset.card_bij (fun pq _ => (cyc' pq.1, cyc' pq.2)) ?_ ?_ ?_
    · intro pq hpq; simp only [I12, I20, Finset.mem_filter, Finset.mem_product, cyc'] at hpq ⊢
      exact ⟨⟨cyc'_mem_S1 hpq.1.1, cyc'_mem_S1 hpq.1.2⟩, hpq.2⟩
    · intro a _ b _ hab; simp only [Prod.mk.injEq] at hab; exact Prod.ext (cyc'_inj hab.1) (cyc'_inj hab.2)
    · intro pq hpq
      simp only [I20, Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(cyc pq.1, cyc pq.2), ?_, Prod.ext (cyc'_cyc pq.1) (cyc'_cyc pq.2)⟩
      simp only [I12, Finset.mem_filter, Finset.mem_product, cyc]
      exact ⟨⟨cyc_mem_S1 hpq.1.1, cyc_mem_S1 hpq.1.2⟩, hpq.2⟩
  have hI01_I10 : I01.card = I10.card := by
    refine Finset.card_bij (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_
    · intro pq hpq; simp only [I01, I10, Finset.mem_filter, Finset.mem_product] at hpq ⊢
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2.2.1, hpq.2.1, hpq.2.2.2.symm⟩
    · intro a _ b _ hab; exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    · intro pq hpq; simp only [I10, Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(pq.2, pq.1), ?_, rfl⟩
      simp only [I01, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2.2.1, hpq.2.1, hpq.2.2.2.symm⟩
  have hI12_I21 : I12.card = I21.card := by
    refine Finset.card_bij (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_
    · intro pq hpq; simp only [I12, I21, Finset.mem_filter, Finset.mem_product] at hpq ⊢
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2.2.1, hpq.2.1, hpq.2.2.2.symm⟩
    · intro a _ b _ hab; exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    · intro pq hpq; simp only [I21, Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(pq.2, pq.1), ?_, rfl⟩
      simp only [I12, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2.2.1, hpq.2.1, hpq.2.2.2.symm⟩
  have hI20_I02 : I20.card = I02.card := by
    refine Finset.card_bij (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_
    · intro pq hpq; simp only [I20, I02, Finset.mem_filter, Finset.mem_product] at hpq ⊢
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2.2.1, hpq.2.1, hpq.2.2.2.symm⟩
    · intro a _ b _ hab; exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    · intro pq hpq; simp only [I02, Finset.mem_filter, Finset.mem_product] at hpq
      refine ⟨(pq.2, pq.1), ?_, rfl⟩
      simp only [I20, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hpq.1.2, hpq.1.1⟩, hpq.2.2.1, hpq.2.1, hpq.2.2.2.symm⟩
  have hPcard : P.card = 3 * P0.card := by
    simp only [P]
    rw [Finset.card_union_of_disjoint hPd02, Finset.card_union_of_disjoint hPd01,
      ← hP12, ← hP01]
    ring
  have hNcard : N.card = 3 * P0.card := by
    simp only [N]
    rw [Finset.card_union_of_disjoint hNd02, Finset.card_union_of_disjoint hNd01,
      ← hPN2, ← hPN1, ← hPN0, ← hP12, ← hP01]
    ring
  have hInterCard : (P ∩ N).card = 6 * n ^ 2 := by
    rw [hinter, Finset.card_union_of_disjoint hd_5_21, Finset.card_union_of_disjoint hd_4_20,
      Finset.card_union_of_disjoint hd_3_12, Finset.card_union_of_disjoint hd_12_10,
      Finset.card_union_of_disjoint hd_I01_I02,
      ← hI20_I02, ← hI12_I21, ← hI12_I20, ← hI01_I10, ← hI01_I12, hI01_card]
    ring
  have hsum := Finset.card_union_add_card_inter P N
  rw [← hpart, hPcard, hNcard, hInterCard] at hsum
  change c11 n (2 * n) + 6 * n ^ 2 = 3 * P0.card + 3 * P0.card at hsum
  have halg : n * (7 * n ^ 2 - 1) + 6 * n ^ 2 = n * (n + 1) * (7 * n - 1) := by
    have h7 : 1 ≤ 7 * n := by omega
    have h72 : 1 ≤ 7 * n ^ 2 := by nlinarith
    zify [hn, h7, h72]
    ring
  omega

end HexProof

theorem OMA.solution : type_of% @OMA.S_oeis_a214581.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [HexProof.T_odd_eq hn (by norm_num), HexProof.c12_3 hn]
  · rw [HexProof.T_even_eq hn (by simp), HexProof.c11_2n hn]
  · rw [HexProof.T_even_eq hn (by omega), HexProof.c11_4m2 hn]
  · rw [HexProof.T_odd_eq hn (by omega), HexProof.c12_4m1 hn]
