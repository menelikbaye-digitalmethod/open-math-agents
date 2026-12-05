import OMAReductions.R_arxiv_2010_10326_R1

-- Proof of arxiv-2010.10326.R1.H1 (Sedlar and Skrekovski, Discrete Appl. Math. 2022):
-- Every connected unicyclic graph G (|E(G)| = n) satisfies |dim(G) - edim(G)| <= 1.
-- Proof strategy:
--   1. Decompose G into its unique cycle C of length L >= 3 and attached trees rooted at c_i in C,
--      establishing the exact unicyclic distance formula via a single induction on walks.
--   2. Show any vertex-resolving or edge-resolving set S meets at least two distinct branches of C,
--      so inserting one cycle vertex v* produces a geodesic triple (d1, d2, d3 <= L / 2) on C.
--   3. Prove three pure-cycle triple lemmas (by linear arithmetic on cycle distances) and deduce
--      both ResolvesVertices G S -> ResolvesEdges G (insert (c v*) S) and
--      ResolvesEdges G S -> ResolvesVertices G (insert (c v*) S), yielding |dim - edim| <= 1.

namespace OMA.P_arxiv_2010_10326_R1_H1

open SimpleGraph
open OMA.S_arxiv_2010_10326
open OMA.R_arxiv_2010_10326_R1

/-! ### Section 1: Pure cycle metric and geodesic triple lemmas -/

private def cycDist (L a b : ℕ) : ℕ :=
  min (Nat.dist a b) (L - Nat.dist a b)

private def cycEdgeDist (L p a : ℕ) : ℕ :=
  min (cycDist L p a) (cycDist L p ((a + 1) % L))

private lemma cycDist_comm (L a b : ℕ) : cycDist L a b = cycDist L b a := by
  simp only [cycDist, Nat.dist_comm]

private lemma cycDist_self (L a : ℕ) : cycDist L a a = 0 := by
  simp [cycDist]

private lemma cycDist_eq_zero_iff {L a b : ℕ} (ha : a < L) (hb : b < L) :
    cycDist L a b = 0 ↔ a = b := by
  unfold cycDist
  by_cases h : a ≤ b
  · rw [Nat.dist_eq_sub_of_le h]; omega
  · rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega

private lemma cycDist_le_half {L a b : ℕ} : cycDist L a b ≤ L / 2 := by
  unfold cycDist
  omega

private lemma cycDist_triangle {L a b c : ℕ} (ha : a < L) (hb : b < L) (hc : c < L) :
    cycDist L a c ≤ cycDist L a b + cycDist L b c := by
  unfold cycDist
  have h1 : (a ≤ b ∧ Nat.dist a b = b - a) ∨ (b ≤ a ∧ Nat.dist a b = a - b) := by
    by_cases h : a ≤ b
    · left; exact ⟨h, Nat.dist_eq_sub_of_le h⟩
    · right; exact ⟨by omega, Nat.dist_eq_sub_of_le_right (by omega)⟩
  have h2 : (b ≤ c ∧ Nat.dist b c = c - b) ∨ (c ≤ b ∧ Nat.dist b c = b - c) := by
    by_cases h : b ≤ c
    · left; exact ⟨h, Nat.dist_eq_sub_of_le h⟩
    · right; exact ⟨by omega, Nat.dist_eq_sub_of_le_right (by omega)⟩
  have h3 : (a ≤ c ∧ Nat.dist a c = c - a) ∨ (c ≤ a ∧ Nat.dist a c = a - c) := by
    by_cases h : a ≤ c
    · left; exact ⟨h, Nat.dist_eq_sub_of_le h⟩
    · right; exact ⟨by omega, Nat.dist_eq_sub_of_le_right (by omega)⟩
  rcases h1 with ⟨_, e1⟩ | ⟨_, e1⟩ <;> rcases h2 with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
    rcases h3 with ⟨_, e3⟩ | ⟨_, e3⟩ <;> rw [e1, e2, e3] <;> omega

private lemma cycDist_succ {L a : ℕ} (hL : 3 ≤ L) (ha : a < L) :
    cycDist L a ((a + 1) % L) = 1 := by
  unfold cycDist
  by_cases hlast : a + 1 = L
  · rw [hlast, Nat.mod_self, Nat.dist_zero_right]
    omega
  · rw [Nat.mod_eq_of_lt (show a + 1 < L by omega)]
    have hd : Nat.dist a (a + 1) = 1 := by rw [Nat.dist_eq_sub_of_le (by omega)]; omega
    rw [hd]
    omega

private lemma cycDist_shift {L a b s : ℕ} (_hL : 0 < L) (ha : a < L) (hb : b < L) (hs : s < L) :
    cycDist L ((a + s) % L) ((b + s) % L) = cycDist L a b := by
  unfold cycDist
  have hmod : ∀ x, x < L → (x + s) % L = if x + s < L then x + s else x + s - L := by
    intro x hx
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have hxL : x + s = (x + s - L) + L := by omega
      conv_lhs => rw [hxL]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (show x + s - L < L by omega)]
  rw [hmod a ha, hmod b hb]
  split_ifs with h1 h2
  · have : Nat.dist (a + s) (b + s) = Nat.dist a b := by
      by_cases h : a ≤ b
      · rw [Nat.dist_eq_sub_of_le (by omega), Nat.dist_eq_sub_of_le h]; omega
      · rw [Nat.dist_eq_sub_of_le_right (by omega), Nat.dist_eq_sub_of_le_right (by omega)]; omega
    rw [this]
  · have : Nat.dist (a + s) (b + s - L) = L - Nat.dist a b := by
      have hba : a ≤ b := by omega
      rw [Nat.dist_eq_sub_of_le hba, Nat.dist_eq_sub_of_le_right (by omega)]; omega
    rw [this]
    have : Nat.dist a b ≤ L := by
      rw [Nat.dist_eq_sub_of_le (by omega)]; omega
    omega
  · have : Nat.dist (a + s - L) (b + s) = L - Nat.dist a b := by
      have hab : b ≤ a := by omega
      rw [Nat.dist_eq_sub_of_le_right hab, Nat.dist_eq_sub_of_le (by omega)]; omega
    rw [this]
    have : Nat.dist a b ≤ L := by
      rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega
    omega
  · have : Nat.dist (a + s - L) (b + s - L) = Nat.dist a b := by
      by_cases h : a ≤ b
      · rw [Nat.dist_eq_sub_of_le (by omega), Nat.dist_eq_sub_of_le h]; omega
      · rw [Nat.dist_eq_sub_of_le_right (by omega), Nat.dist_eq_sub_of_le_right (by omega)]; omega
    rw [this]

private lemma cycEdgeDist_shift {L p a s : ℕ} (hL : 0 < L) (hp : p < L) (ha : a < L) (hs : s < L) :
    cycEdgeDist L ((p + s) % L) ((a + s) % L) = cycEdgeDist L p a := by
  unfold cycEdgeDist
  have h1 : (((a + s) % L + 1) % L) = (((a + 1) % L) + s) % L := by
    rw [Nat.add_mod ((a + s) % L) 1 L, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_mod ((a + 1) % L) s L, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  rw [h1, cycDist_shift hL hp ha hs, cycDist_shift hL hp (Nat.mod_lt _ hL) hs]

private lemma cycEdgeDist_triangle {L p q a : ℕ} (hL : 0 < L) (hp : p < L) (hq : q < L) (ha : a < L) :
    cycEdgeDist L p a ≤ cycDist L p q + cycEdgeDist L q a := by
  unfold cycEdgeDist
  have h1 := cycDist_triangle hp hq ha
  have h2 := cycDist_triangle hp hq (Nat.mod_lt (a + 1) hL)
  omega

/-- A subset `P` of `Fin L` contains a geodesic triple dividing `C_L` into three arcs of lengths
at most `L / 2`. -/
private def HasCycleTriple (L : ℕ) (P : Finset (Fin L)) : Prop :=
  ∃ (p₀ p₁ p₂ : Fin L), p₀ ∈ P ∧ p₁ ∈ P ∧ p₂ ∈ P ∧
    ∃ (d₁ d₂ d₃ : ℕ), 1 ≤ d₁ ∧ d₁ ≤ L / 2 ∧ 1 ≤ d₂ ∧ d₂ ≤ L / 2 ∧ 1 ≤ d₃ ∧ d₃ ≤ L / 2 ∧
      d₁ + d₂ + d₃ = L ∧
      p₁.val = (p₀.val + d₁) % L ∧
      p₂.val = (p₀.val + d₁ + d₂) % L

private lemma exists_cycleTriple_insert {L : ℕ} (hL : 3 ≤ L) (P : Finset (Fin L))
    (hcard : 2 ≤ P.card) :
    ∃ v : Fin L, HasCycleTriple L (insert v P) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  have haL := a.isLt
  have hbL := b.isLt
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  let cw := (b.val + L - a.val) % L
  have hcw_pos : 1 ≤ cw := by
    dsimp only [cw]
    by_cases h : a.val < b.val
    · have : (b.val + L - a.val) % L = b.val - a.val := by
        have : b.val + L - a.val = (b.val - a.val) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have : (b.val + L - a.val) % L = b.val + L - a.val := Nat.mod_eq_of_lt (by omega)
      omega
  have hcw_lt : cw < L := Nat.mod_lt _ (by omega)
  by_cases hcw_half : cw ≤ L / 2
  · let d₁ := cw
    let d₂ := (L - d₁) / 2
    let d₃ := L - d₁ - d₂
    let v : Fin L := ⟨(a.val + d₁ + d₂) % L, Nat.mod_lt _ (by omega)⟩
    refine ⟨v, a, b, v, Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb,
      Finset.mem_insert_self v P, d₁, d₂, d₃, hcw_pos, hcw_half, by omega, by omega,
      by omega, by omega, by omega, ?_, rfl⟩
    dsimp only [d₁, cw]
    by_cases h : a.val < b.val
    · have h1 : (b.val + L - a.val) % L = b.val - a.val := by
        have : b.val + L - a.val = (b.val - a.val) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : a.val + (b.val - a.val) = b.val := by omega
      rw [this, Nat.mod_eq_of_lt hbL]
    · have h1 : (b.val + L - a.val) % L = b.val + L - a.val := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have : a.val + (b.val + L - a.val) = b.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hbL]
  · let d₁ := L - cw
    let d₂ := (L - d₁) / 2
    let d₃ := L - d₁ - d₂
    let v : Fin L := ⟨(b.val + d₁ + d₂) % L, Nat.mod_lt _ (by omega)⟩
    refine ⟨v, b, a, v, Finset.mem_insert_of_mem hb, Finset.mem_insert_of_mem ha,
      Finset.mem_insert_self v P, d₁, d₂, d₃, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, ?_, rfl⟩
    dsimp only [d₁, cw]
    by_cases h : a.val < b.val
    · have h1 : (b.val + L - a.val) % L = b.val - a.val := by
        have : b.val + L - a.val = (b.val - a.val) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : b.val + (L - (b.val - a.val)) = a.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt haL]
    · have h1 : (b.val + L - a.val) % L = b.val + L - a.val := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have : b.val + (L - (b.val + L - a.val)) = a.val := by omega
      rw [this, Nat.mod_eq_of_lt haL]

private lemma cycDist_of_le {L a b : ℕ} (h : a ≤ b) :
    cycDist L a b = min (b - a) (L - (b - a)) := by
  simp only [cycDist, Nat.dist_eq_sub_of_le h]

private lemma cycDist_of_ge {L a b : ℕ} (h : b ≤ a) :
    cycDist L a b = min (a - b) (L - (a - b)) := by
  simp only [cycDist, Nat.dist_eq_sub_of_le_right h]

private lemma cycDist_triple_eval {L d₁ d₂ d₃ z : ℕ} (hz : z < L)
    (hd₁' : d₁ ≤ L / 2) (hd₂' : d₂ ≤ L / 2) (hd₃' : d₃ ≤ L / 2) (hsum : d₁ + d₂ + d₃ = L) :
    (z ≤ d₁ ∧
      cycDist L 0 z = z ∧
      cycDist L d₁ z = d₁ - z ∧
      cycDist L (d₁ + d₂) z = min (d₁ + d₂ - z) (L - (d₁ + d₂ - z))) ∨
    (d₁ ≤ z ∧ z ≤ d₁ + d₂ ∧
      cycDist L 0 z = min z (L - z) ∧
      cycDist L d₁ z = z - d₁ ∧
      cycDist L (d₁ + d₂) z = d₁ + d₂ - z) ∨
    (d₁ + d₂ ≤ z ∧
      cycDist L 0 z = L - z ∧
      cycDist L d₁ z = min (z - d₁) (L - (z - d₁)) ∧
      cycDist L (d₁ + d₂) z = z - (d₁ + d₂)) := by
  by_cases h1 : z ≤ d₁
  · left
    refine ⟨h1, ?_, ?_, cycDist_of_ge (by omega)⟩
    · rw [cycDist_of_le (Nat.zero_le z), Nat.sub_zero]; omega
    · rw [cycDist_of_ge h1]; omega
  · by_cases h2 : z ≤ d₁ + d₂
    · right; left
      refine ⟨by omega, h2, ?_, ?_, ?_⟩
      · rw [cycDist_of_le (Nat.zero_le z), Nat.sub_zero]
      · rw [cycDist_of_le (by omega)]; omega
      · rw [cycDist_of_ge h2]; omega
    · right; right
      refine ⟨by omega, ?_, cycDist_of_le (by omega), ?_⟩
      · rw [cycDist_of_le (Nat.zero_le z), Nat.sub_zero]; omega
      · rw [cycDist_of_le (by omega)]; omega

private lemma cycEdgeDist_triple_eval {L d₁ d₂ d₃ a : ℕ} (ha : a < L) (hd₁ : 1 ≤ d₁)
    (hd₁' : d₁ ≤ L / 2) (hd₂ : 1 ≤ d₂) (hd₂' : d₂ ≤ L / 2)
    (hd₃ : 1 ≤ d₃) (hd₃' : d₃ ≤ L / 2) (hsum : d₁ + d₂ + d₃ = L) :
    (a + 1 ≤ d₁ ∧
      cycEdgeDist L 0 a = a ∧
      cycEdgeDist L d₁ a = d₁ - (a + 1) ∧
      cycEdgeDist L (d₁ + d₂) a = min (d₁ + d₂ - (a + 1)) (L - (d₁ + d₂ - a))) ∨
    (d₁ ≤ a ∧ a + 1 ≤ d₁ + d₂ ∧
      cycEdgeDist L 0 a = min a (L - (a + 1)) ∧
      cycEdgeDist L d₁ a = a - d₁ ∧
      cycEdgeDist L (d₁ + d₂) a = d₁ + d₂ - (a + 1)) ∨
    (d₁ + d₂ ≤ a ∧ a + 1 < L ∧
      cycEdgeDist L 0 a = L - (a + 1) ∧
      cycEdgeDist L d₁ a = min (a - d₁) (L - (a + 1 - d₁)) ∧
      cycEdgeDist L (d₁ + d₂) a = a - (d₁ + d₂)) ∨
    (a + 1 = L ∧
      cycEdgeDist L 0 a = 0 ∧
      cycEdgeDist L d₁ a = min (a - d₁) (min (L - (a - d₁)) d₁) ∧
      cycEdgeDist L (d₁ + d₂) a = min (a - (d₁ + d₂)) (L - (d₁ + d₂))) := by
  unfold cycEdgeDist
  by_cases h1 : a + 1 ≤ d₁
  · left
    have hm : (a + 1) % L = a + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    refine ⟨h1, ?_, ?_, ?_⟩
    · rw [cycDist_of_le (Nat.zero_le a), cycDist_of_le (Nat.zero_le (a + 1)), Nat.sub_zero, Nat.sub_zero]; omega
    · rw [cycDist_of_ge (by omega), cycDist_of_ge h1]; omega
    · rw [cycDist_of_ge (by omega), cycDist_of_ge (by omega)]; omega
  · by_cases h2 : a + 1 ≤ d₁ + d₂
    · right; left
      have hm : (a + 1) % L = a + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm]
      refine ⟨by omega, h2, ?_, ?_, ?_⟩
      · rw [cycDist_of_le (Nat.zero_le a), cycDist_of_le (Nat.zero_le (a + 1)), Nat.sub_zero, Nat.sub_zero]; omega
      · rw [cycDist_of_le (by omega), cycDist_of_le (by omega)]; omega
      · rw [cycDist_of_ge (by omega), cycDist_of_ge h2]; omega
    · by_cases h3 : a + 1 < L
      · right; right; left
        have hm : (a + 1) % L = a + 1 := Nat.mod_eq_of_lt h3
        rw [hm]
        refine ⟨by omega, h3, ?_, ?_, ?_⟩
        · rw [cycDist_of_le (Nat.zero_le a), cycDist_of_le (Nat.zero_le (a + 1)), Nat.sub_zero, Nat.sub_zero]; omega
        · rw [cycDist_of_le (by omega), cycDist_of_le (by omega)]; omega
        · rw [cycDist_of_le (by omega), cycDist_of_le (by omega)]; omega
      · right; right; right
        have hlast : a + 1 = L := by omega
        have hm : (a + 1) % L = 0 := by rw [hlast, Nat.mod_self]
        rw [hm]
        refine ⟨hlast, ?_, ?_, ?_⟩
        · rw [cycDist_of_le (Nat.zero_le a), cycDist_self]; omega
        · rw [cycDist_of_le (by omega), cycDist_of_ge (Nat.zero_le d₁), Nat.sub_zero]; omega
        · rw [cycDist_of_le (by omega), cycDist_of_ge (Nat.zero_le (d₁ + d₂)), Nat.sub_zero]; omega

private lemma cycleTriple_not_const_diff_norm {L d₁ d₂ d₃ x y h₁ h₂ : ℕ}
    (hL : 3 ≤ L) (hd₁ : 1 ≤ d₁) (hd₁' : d₁ ≤ L / 2)
    (hd₂ : 1 ≤ d₂) (hd₂' : d₂ ≤ L / 2)
    (hd₃ : 1 ≤ d₃) (hd₃' : d₃ ≤ L / 2)
    (hsum : d₁ + d₂ + d₃ = L)
    (hx : x < L) (hy : y < L) (hxy : x ≠ y)
    (heq0 : cycDist L 0 x + h₁ = cycDist L 0 y + h₂)
    (heq1 : cycDist L d₁ x + h₁ = cycDist L d₁ y + h₂)
    (heq2 : cycDist L (d₁ + d₂) x + h₁ = cycDist L (d₁ + d₂) y + h₂) : False := by
  have ex := cycDist_triple_eval hx hd₁' hd₂' hd₃' hsum
  have ey := cycDist_triple_eval hy hd₁' hd₂' hd₃' hsum
  rcases ex with ⟨_, h0x, h1x, h2x⟩ | ⟨_, _, h0x, h1x, h2x⟩ | ⟨_, h0x, h1x, h2x⟩ <;>
  rcases ey with ⟨_, h0y, h1y, h2y⟩ | ⟨_, _, h0y, h1y, h2y⟩ | ⟨_, h0y, h1y, h2y⟩ <;>
  omega

private lemma cycleTriple_not_const_diff {L : ℕ} (hL : 3 ≤ L) {P : Finset (Fin L)}
    (hT : HasCycleTriple L P) {x y : Fin L} (hxy : x ≠ y) {h₁ h₂ : ℕ}
    (heq : ∀ p ∈ P, cycDist L p.val x.val + h₁ = cycDist L p.val y.val + h₂) : False := by
  rcases hT with ⟨p₀, p₁, p₂, hp₀, hp₁, hp₂, d₁, d₂, d₃, hd₁, hd₁', hd₂, hd₂', hd₃, hd₃', hsum,
    hp₁v, hp₂v⟩
  let s := (L - p₀.val) % L
  have hsL : s < L := Nat.mod_lt _ (by omega)
  have hshift_p0 : (p₀.val + s) % L = 0 := by
    dsimp only [s]
    by_cases h0 : p₀.val = 0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (show L - p₀.val < L by omega)]
      have : p₀.val + (L - p₀.val) = L := by omega
      rw [this, Nat.mod_self]
  have hshift_p1 : (p₁.val + s) % L = d₁ := by
    rw [hp₁v, Nat.add_mod ((p₀.val + d₁) % L) s L, Nat.mod_mod, ← Nat.add_mod]
    have : (p₀.val + d₁ + s) % L = ((p₀.val + s) % L + d₁) % L := by
      rw [Nat.add_mod ((p₀.val + s) % L) d₁ L, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [this, hshift_p0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have hshift_p2 : (p₂.val + s) % L = d₁ + d₂ := by
    rw [hp₂v, Nat.add_mod ((p₀.val + d₁ + d₂) % L) s L, Nat.mod_mod, ← Nat.add_mod]
    have : (p₀.val + d₁ + d₂ + s) % L = ((p₀.val + s) % L + (d₁ + d₂)) % L := by
      rw [Nat.add_mod ((p₀.val + s) % L) (d₁ + d₂) L, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [this, hshift_p0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  let x' := (x.val + s) % L
  let y' := (y.val + s) % L
  have hx' : x' < L := Nat.mod_lt _ (by omega)
  have hy' : y' < L := Nat.mod_lt _ (by omega)
  have hxy' : x' ≠ y' := by
    intro h
    apply hxy
    ext
    have h1 := cycDist_shift (by omega : 0 < L) x.isLt y.isLt hsL
    change cycDist L x' y' = cycDist L x.val y.val at h1
    rw [h, cycDist_self] at h1
    exact (cycDist_eq_zero_iff x.isLt y.isLt).mp h1.symm
  have e0 := heq p₀ hp₀
  have e1 := heq p₁ hp₁
  have e2 := heq p₂ hp₂
  rw [← cycDist_shift (by omega : 0 < L) p₀.isLt x.isLt hsL,
      ← cycDist_shift (by omega : 0 < L) p₀.isLt y.isLt hsL, hshift_p0] at e0
  rw [← cycDist_shift (by omega : 0 < L) p₁.isLt x.isLt hsL,
      ← cycDist_shift (by omega : 0 < L) p₁.isLt y.isLt hsL, hshift_p1] at e1
  rw [← cycDist_shift (by omega : 0 < L) p₂.isLt x.isLt hsL,
      ← cycDist_shift (by omega : 0 < L) p₂.isLt y.isLt hsL, hshift_p2] at e2
  exact cycleTriple_not_const_diff_norm hL hd₁ hd₁' hd₂ hd₂' hd₃ hd₃' hsum hx' hy' hxy' e0 e1 e2

private lemma cycleTriple_resolves_edges_norm {L d₁ d₂ d₃ a b : ℕ}
    (hL : 3 ≤ L) (hd₁ : 1 ≤ d₁) (hd₁' : d₁ ≤ L / 2)
    (hd₂ : 1 ≤ d₂) (hd₂' : d₂ ≤ L / 2)
    (hd₃ : 1 ≤ d₃) (hd₃' : d₃ ≤ L / 2)
    (hsum : d₁ + d₂ + d₃ = L)
    (ha : a < L) (hb : b < L) (hab : a ≠ b)
    (heq0 : cycEdgeDist L 0 a = cycEdgeDist L 0 b)
    (heq1 : cycEdgeDist L d₁ a = cycEdgeDist L d₁ b)
    (heq2 : cycEdgeDist L (d₁ + d₂) a = cycEdgeDist L (d₁ + d₂) b) : False := by
  have ea := cycEdgeDist_triple_eval ha hd₁ hd₁' hd₂ hd₂' hd₃ hd₃' hsum
  have eb := cycEdgeDist_triple_eval hb hd₁ hd₁' hd₂ hd₂' hd₃ hd₃' hsum
  rcases ea with ⟨_, h0a, h1a, h2a⟩ | ⟨_, _, h0a, h1a, h2a⟩ | ⟨_, _, h0a, h1a, h2a⟩ | ⟨_, h0a, h1a, h2a⟩ <;>
  rcases eb with ⟨_, h0b, h1b, h2b⟩ | ⟨_, _, h0b, h1b, h2b⟩ | ⟨_, _, h0b, h1b, h2b⟩ | ⟨_, h0b, h1b, h2b⟩ <;>
  omega

private lemma cycleTriple_resolves_edges {L : ℕ} (hL : 3 ≤ L) {P : Finset (Fin L)}
    (hT : HasCycleTriple L P) {a b : Fin L} (hab : a ≠ b)
    (heq : ∀ p ∈ P, cycEdgeDist L p.val a.val = cycEdgeDist L p.val b.val) : False := by
  rcases hT with ⟨p₀, p₁, p₂, hp₀, hp₁, hp₂, d₁, d₂, d₃, hd₁, hd₁', hd₂, hd₂', hd₃, hd₃', hsum,
    hp₁v, hp₂v⟩
  let s := (L - p₀.val) % L
  have hsL : s < L := Nat.mod_lt _ (by omega)
  have hshift_p0 : (p₀.val + s) % L = 0 := by
    dsimp only [s]
    by_cases h0 : p₀.val = 0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (show L - p₀.val < L by omega)]
      have : p₀.val + (L - p₀.val) = L := by omega
      rw [this, Nat.mod_self]
  have hshift_p1 : (p₁.val + s) % L = d₁ := by
    rw [hp₁v, Nat.add_mod ((p₀.val + d₁) % L) s L, Nat.mod_mod, ← Nat.add_mod]
    have : (p₀.val + d₁ + s) % L = ((p₀.val + s) % L + d₁) % L := by
      rw [Nat.add_mod ((p₀.val + s) % L) d₁ L, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [this, hshift_p0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have hshift_p2 : (p₂.val + s) % L = d₁ + d₂ := by
    rw [hp₂v, Nat.add_mod ((p₀.val + d₁ + d₂) % L) s L, Nat.mod_mod, ← Nat.add_mod]
    have : (p₀.val + d₁ + d₂ + s) % L = ((p₀.val + s) % L + (d₁ + d₂)) % L := by
      rw [Nat.add_mod ((p₀.val + s) % L) (d₁ + d₂) L, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [this, hshift_p0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  let a' := (a.val + s) % L
  let b' := (b.val + s) % L
  have ha' : a' < L := Nat.mod_lt _ (by omega)
  have hb' : b' < L := Nat.mod_lt _ (by omega)
  have hab' : a' ≠ b' := by
    intro h
    apply hab
    ext
    have h1 := cycDist_shift (by omega : 0 < L) a.isLt b.isLt hsL
    change cycDist L a' b' = cycDist L a.val b.val at h1
    rw [h, cycDist_self] at h1
    exact (cycDist_eq_zero_iff a.isLt b.isLt).mp h1.symm
  have e0 := heq p₀ hp₀
  have e1 := heq p₁ hp₁
  have e2 := heq p₂ hp₂
  rw [← cycEdgeDist_shift (by omega : 0 < L) p₀.isLt a.isLt hsL,
      ← cycEdgeDist_shift (by omega : 0 < L) p₀.isLt b.isLt hsL, hshift_p0] at e0
  rw [← cycEdgeDist_shift (by omega : 0 < L) p₁.isLt a.isLt hsL,
      ← cycEdgeDist_shift (by omega : 0 < L) p₁.isLt b.isLt hsL, hshift_p1] at e1
  rw [← cycEdgeDist_shift (by omega : 0 < L) p₂.isLt a.isLt hsL,
      ← cycEdgeDist_shift (by omega : 0 < L) p₂.isLt b.isLt hsL, hshift_p2] at e2
  exact cycleTriple_resolves_edges_norm hL hd₁ hd₁' hd₂ hd₂' hd₃ hd₃' hsum ha' hb' hab' e0 e1 e2

private lemma cycleTriple_not_vert_eq_edge_norm {L d₁ d₂ d₃ x a h : ℕ}
    (hL : 3 ≤ L) (hd₁ : 1 ≤ d₁) (hd₁' : d₁ ≤ L / 2)
    (hd₂ : 1 ≤ d₂) (hd₂' : d₂ ≤ L / 2)
    (hd₃ : 1 ≤ d₃) (hd₃' : d₃ ≤ L / 2)
    (hsum : d₁ + d₂ + d₃ = L)
    (hx : x < L) (ha : a < L)
    (heq0 : cycDist L 0 x + h = cycEdgeDist L 0 a)
    (heq1 : cycDist L d₁ x + h = cycEdgeDist L d₁ a)
    (heq2 : cycDist L (d₁ + d₂) x + h = cycEdgeDist L (d₁ + d₂) a) : False := by
  have ex := cycDist_triple_eval hx hd₁' hd₂' hd₃' hsum
  have ea := cycEdgeDist_triple_eval ha hd₁ hd₁' hd₂ hd₂' hd₃ hd₃' hsum
  rcases ex with ⟨_, h0x, h1x, h2x⟩ | ⟨_, _, h0x, h1x, h2x⟩ | ⟨_, h0x, h1x, h2x⟩ <;>
  rcases ea with ⟨_, h0a, h1a, h2a⟩ | ⟨_, _, h0a, h1a, h2a⟩ | ⟨_, _, h0a, h1a, h2a⟩ | ⟨_, h0a, h1a, h2a⟩ <;>
  omega

private lemma cycleTriple_not_vert_eq_edge {L : ℕ} (hL : 3 ≤ L) {P : Finset (Fin L)}
    (hT : HasCycleTriple L P) (x a : Fin L) (h : ℕ)
    (heq : ∀ p ∈ P, cycDist L p.val x.val + h = cycEdgeDist L p.val a.val) : False := by
  rcases hT with ⟨p₀, p₁, p₂, hp₀, hp₁, hp₂, d₁, d₂, d₃, hd₁, hd₁', hd₂, hd₂', hd₃, hd₃', hsum,
    hp₁v, hp₂v⟩
  let s := (L - p₀.val) % L
  have hsL : s < L := Nat.mod_lt _ (by omega)
  have hshift_p0 : (p₀.val + s) % L = 0 := by
    dsimp only [s]
    by_cases h0 : p₀.val = 0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (show L - p₀.val < L by omega)]
      have : p₀.val + (L - p₀.val) = L := by omega
      rw [this, Nat.mod_self]
  have hshift_p1 : (p₁.val + s) % L = d₁ := by
    rw [hp₁v, Nat.add_mod ((p₀.val + d₁) % L) s L, Nat.mod_mod, ← Nat.add_mod]
    have : (p₀.val + d₁ + s) % L = ((p₀.val + s) % L + d₁) % L := by
      rw [Nat.add_mod ((p₀.val + s) % L) d₁ L, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [this, hshift_p0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have hshift_p2 : (p₂.val + s) % L = d₁ + d₂ := by
    rw [hp₂v, Nat.add_mod ((p₀.val + d₁ + d₂) % L) s L, Nat.mod_mod, ← Nat.add_mod]
    have : (p₀.val + d₁ + d₂ + s) % L = ((p₀.val + s) % L + (d₁ + d₂)) % L := by
      rw [Nat.add_mod ((p₀.val + s) % L) (d₁ + d₂) L, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [this, hshift_p0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  let x' := (x.val + s) % L
  let a' := (a.val + s) % L
  have hx' : x' < L := Nat.mod_lt _ (by omega)
  have ha' : a' < L := Nat.mod_lt _ (by omega)
  have e0 := heq p₀ hp₀
  have e1 := heq p₁ hp₁
  have e2 := heq p₂ hp₂
  rw [← cycDist_shift (by omega : 0 < L) p₀.isLt x.isLt hsL,
      ← cycEdgeDist_shift (by omega : 0 < L) p₀.isLt a.isLt hsL, hshift_p0] at e0
  rw [← cycDist_shift (by omega : 0 < L) p₁.isLt x.isLt hsL,
      ← cycEdgeDist_shift (by omega : 0 < L) p₁.isLt a.isLt hsL, hshift_p1] at e1
  rw [← cycDist_shift (by omega : 0 < L) p₂.isLt x.isLt hsL,
      ← cycEdgeDist_shift (by omega : 0 < L) p₂.isLt a.isLt hsL, hshift_p2] at e2
  exact cycleTriple_not_vert_eq_edge_norm hL hd₁ hd₁' hd₂ hd₂' hd₃ hd₃' hsum hx' ha' e0 e1 e2

/-! ### Section 2: Tree helpers and unicyclic structure -/

private lemma edgeDist_eq_min {n : ℕ} (G : SimpleGraph (Fin n)) (s u v : Fin n) :
    edgeDist G s s(u, v) = min (G.dist s u) (G.dist s v) := by
  have hset : {k : ℕ | ∃ x ∈ s(u, v), G.dist s x = k} = {G.dist s u, G.dist s v} := by
    ext k
    simp only [Set.mem_ofPred_eq, Sym2.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨u, Or.inl rfl, rfl⟩
      · exact ⟨v, Or.inr rfl, rfl⟩
  unfold edgeDist
  rw [hset]
  apply le_antisymm
  · rw [le_min_iff]
    exact ⟨Nat.sInf_le (by simp), Nat.sInf_le (by simp)⟩
  · apply le_csInf ⟨G.dist s u, by simp⟩
    intro k hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

private lemma isPath_of_length_eq_dist {n : ℕ} {G : SimpleGraph (Fin n)}
    {u v : Fin n} (p : G.Walk u v) (hlen : p.length = G.dist u v) : p.IsPath := by
  have hle : p.length ≤ p.bypass.length := by
    rw [hlen]
    exact SimpleGraph.dist_le p.bypass
  have heq : p.bypass = p := Walk.bypass_eq_self_of_length_le_length_bypass p hle
  rw [← heq]
  exact p.bypass_isPath

private lemma not_two_closer_neighbors {n : ℕ} {G : SimpleGraph (Fin n)} (hT : G.IsTree)
    (s v a b : Fin n) (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b)
    (ha : G.dist s a + 1 = G.dist s v) (hb : G.dist s b + 1 = G.dist s v) : False := by
  obtain ⟨qa, hqa_len⟩ := hT.connected.exists_walk_length_eq_dist s a
  obtain ⟨qb, hqb_len⟩ := hT.connected.exists_walk_length_eq_dist s b
  let pa : G.Walk s v := qa.concat hva.symm
  let pb : G.Walk s v := qb.concat hvb.symm
  have hpa_path : pa.IsPath := isPath_of_length_eq_dist pa (by simp [pa, hqa_len, ha])
  have hpb_path : pb.IsPath := isPath_of_length_eq_dist pb (by simp [pb, hqb_len, hb])
  have hpeq : pa = pb := (hT.existsUnique_path s v).unique hpa_path hpb_path
  have hrev : pa.reverse = pb.reverse := congrArg Walk.reverse hpeq
  have hra : pa.reverse = Walk.cons hva qa.reverse := by simp [pa]
  have hrb : pb.reverse = Walk.cons hvb qb.reverse := by simp [pb]
  rw [hra, hrb] at hrev
  have hget := congrArg (fun w => w.getVert 1) hrev
  simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at hget
  exact hab hget

private lemma v_shape_of_step_one_no_local_max (f : ℕ → ℕ) (k : ℕ)
    (hstep : ∀ i, i < k → f (i + 1) = f i + 1 ∨ f i = f (i + 1) + 1)
    (hnomax : ∀ i, 0 < i → i < k → ¬ (f i = f (i - 1) + 1 ∧ f i = f (i + 1) + 1)) :
    ∃ j ≤ k, ∀ i ≤ k, f i = f j + Nat.dist i j := by
  have hne : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨j, hjmem, hjmin⟩ := Finset.exists_min_image (Finset.range (k + 1)) f hne
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjmem)
  have hmin : ∀ i ≤ k, f j ≤ f i := fun i hi =>
    hjmin i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hup : ∀ t, j + t ≤ k → f (j + t) = f j + t := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      match t with
      | 0 => simp
      | 1 =>
        have hs := hstep j (by omega)
        have hle := hmin (j + 1) (by omega)
        omega
      | t + 2 =>
        have h1 := ih (t + 1) (by omega) (by omega)
        have h0 := ih t (by omega) (by omega)
        have hs := hstep (j + (t + 1)) (by omega)
        have hnm := hnomax (j + (t + 1)) (by omega) (by omega)
        have hsub : j + (t + 1) - 1 = j + t := by omega
        have hadd : j + (t + 1) + 1 = j + (t + 2) := by omega
        rw [hsub, hadd] at hnm
        rw [hadd] at hs
        omega
  have hdown : ∀ t, t ≤ j → f (j - t) = f j + t := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      match t with
      | 0 => simp
      | 1 =>
        have hs := hstep (j - 1) (by omega)
        have hadd : j - 1 + 1 = j := by omega
        rw [hadd] at hs
        have hle := hmin (j - 1) (by omega)
        omega
      | t + 2 =>
        have h1 := ih (t + 1) (by omega) (by omega)
        have h0 := ih t (by omega) (by omega)
        have hs := hstep (j - (t + 2)) (by omega)
        have hnm := hnomax (j - (t + 1)) (by omega) (by omega)
        have hsub : j - (t + 1) - 1 = j - (t + 2) := by omega
        have hadd1 : j - (t + 2) + 1 = j - (t + 1) := by omega
        have hadd2 : j - (t + 1) + 1 = j - t := by omega
        rw [hsub, hadd2] at hnm
        rw [hadd1] at hs
        omega
  refine ⟨j, hjk, fun i hi => ?_⟩
  by_cases hij : j ≤ i
  · have h := hup (i - j) (by omega)
    have hadd : j + (i - j) = i := by omega
    rw [hadd] at h
    rw [h, Nat.dist_eq_sub_of_le_right hij]
  · have h := hdown (j - i) (by omega)
    have hsub : j - (j - i) = i := by omega
    rw [hsub] at h
    rw [h, Nat.dist_eq_sub_of_le (by omega)]

private lemma tree_dist_along_path {n : ℕ} {G : SimpleGraph (Fin n)} (hT : G.IsTree)
    {u w : Fin n} (p : G.Walk u w) (hp : p.IsPath) (s : Fin n) :
    ∃ j ≤ p.length, ∀ i ≤ p.length,
      G.dist s (p.getVert i) = G.dist s (p.getVert j) + Nat.dist i j := by
  apply v_shape_of_step_one_no_local_max (fun i => G.dist s (p.getVert i)) p.length
  · intro i hi
    exact (hT.dist_eq_dist_add_one_of_adj s (p.adj_getVert_succ hi)).symm
  · intro i hi0 hik ⟨h1, h2⟩
    have hva : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
      have hadj := p.adj_getVert_succ (show i - 1 < p.length by omega)
      have hadd : i - 1 + 1 = i := by omega
      rw [hadd] at hadj
      exact hadj.symm
    have hvb : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hik
    have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
      intro heq
      have hnodup := hp.support_nodup
      have hlen : p.support.length = p.length + 1 := Walk.length_support p
      have h1' : p.support[i - 1]'(by omega) = p.getVert (i - 1) :=
        (Walk.getVert_eq_support_getElem p (by omega)).symm
      have h2' : p.support[i + 1]'(by omega) = p.getVert (i + 1) :=
        (Walk.getVert_eq_support_getElem p (by omega)).symm
      have hind := (List.Nodup.getElem_inj_iff hnodup).mp (h1'.trans (heq.trans h2'.symm))
      omega
    exact not_two_closer_neighbors hT s (p.getVert i) (p.getVert (i - 1)) (p.getVert (i + 1))
      hva hvb hne h1.symm h2.symm

/-- Structural decomposition of a connected unicyclic graph `G` into a spanning tree `T`,
a unique cycle `c : Fin L → Fin n` (`3 ≤ L`), branch projection `π : Fin n → Fin L`,
and tree height `h : Fin n → ℕ`. -/
private structure UnicyclicData {n : ℕ} (G : SimpleGraph (Fin n)) where
  T : SimpleGraph (Fin n)
  hTG : T ≤ G
  hT : T.IsTree
  L : ℕ
  hL : 3 ≤ L
  c : Fin L → Fin n
  hc_inj : Function.Injective c
  hc_adj : ∀ i : Fin L, G.Adj (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
  π : Fin n → Fin L
  h : Fin n → ℕ
  h_def : ∀ v : Fin n, h v = T.dist v (c (π v))
  π_c : ∀ i : Fin L, π (c i) = i
  h_c : ∀ i : Fin L, h (c i) = 0
  h_eq_zero : ∀ v : Fin n, h v = 0 ↔ v = c (π v)
  edge_dichotomy : ∀ u v : Fin n, G.Adj u v →
    (∃ i : Fin L, s(u, v) = s(c i, c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) ∨
    (T.Adj u v ∧ π u = π v ∧ (h u = h v + 1 ∨ h v = h u + 1))
  dist_eq : ∀ u v : Fin n, π u = π v → G.dist u v = T.dist u v
  dist_ne : ∀ u v : Fin n, π u ≠ π v → G.dist u v = h u + cycDist L (π u).val (π v).val + h v

private lemma build_unicyclicData {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : G.edgeFinset.card = n) :
    Nonempty (UnicyclicData G) := by
  classical
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  have hTcard : T.edgeFinset.card + 1 = n := by
    simpa [Fintype.card_fin] using hT.card_edgeFinset
  have hsub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hTG he
  have hsdiff_card : (G.edgeFinset \ T.edgeFinset).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have he₀_mem : e₀ ∈ G.edgeFinset \ T.edgeFinset := by rw [he₀_eq]; exact Finset.mem_singleton_self _
  rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he₀_mem
  induction e₀ using Sym2.ind with
  | _ a₀ b₀ =>
    have ha₀b₀_G : G.Adj a₀ b₀ := he₀_mem.1
    have ha₀b₀_notT : ¬ T.Adj a₀ b₀ := he₀_mem.2
    have hedge_iff : ∀ u v : Fin n, G.Adj u v ↔ T.Adj u v ∨ s(u, v) = s(a₀, b₀) := by
      intro u v
      constructor
      · intro huv
        by_cases hTuv : T.Adj u v
        · exact Or.inl hTuv
        · right
          have hmem : s(u, v) ∈ G.edgeFinset \ T.edgeFinset := by
            rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset]
            exact ⟨huv, hTuv⟩
          rw [he₀_eq, Finset.mem_singleton] at hmem
          exact hmem
      · rintro (hTuv | hse)
        · exact hTG hTuv
        · rw [Sym2.eq_iff] at hse
          rcases hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ha₀b₀_G
          · exact ha₀b₀_G.symm
    obtain ⟨p₀, hp₀_len⟩ := hT.connected.exists_walk_length_eq_dist a₀ b₀
    have hp₀_path : p₀.IsPath := isPath_of_length_eq_dist p₀ hp₀_len
    have hp₀_ge2 : 2 ≤ p₀.length := by
      have hne0 : p₀.length ≠ 0 := by
        intro h0
        have heq : a₀ = b₀ := Walk.eq_of_length_eq_zero h0
        exact G.ne_of_adj ha₀b₀_G heq
      have hne1 : p₀.length ≠ 1 := by
        intro h1
        have hadj : T.Adj a₀ b₀ := by
          rw [← SimpleGraph.dist_eq_one_iff_adj]
          omega
        exact ha₀b₀_notT hadj
      omega
    let L : ℕ := p₀.length + 1
    have hL : 3 ≤ L := by omega
    let c : Fin L → Fin n := fun i => p₀.getVert i.val
    have hc_inj : Function.Injective c := by
      intro i j hij
      have hnd := hp₀_path.support_nodup
      have hlen : p₀.support.length = L := Walk.length_support p₀
      have h1 : p₀.support[i.val]'(by omega) = c i :=
        (Walk.getVert_eq_support_getElem p₀ (by omega)).symm
      have h2 : p₀.support[j.val]'(by omega) = c j :=
        (Walk.getVert_eq_support_getElem p₀ (by omega)).symm
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (h1.trans (hij.trans h2.symm)))
    have hc_adj : ∀ i : Fin L, G.Adj (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      by_cases hlast : i.val + 1 = L
      · have hi : i.val = p₀.length := by omega
        have hc1 : c i = b₀ := by simp only [c, hi, Walk.getVert_length]
        have hc2 : c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = a₀ := by
          simp only [c, hlast, Nat.mod_self, Walk.getVert_zero]
        rw [hc1, hc2]
        exact ha₀b₀_G.symm
      · have hlt : i.val < p₀.length := by omega
        have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hTadj : T.Adj (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
          simp only [c, hmod]
          exact p₀.adj_getVert_succ hlt
        exact hTG hTadj
    have hproj_ex : ∀ v : Fin n, ∃ j : Fin L, ∀ i : Fin L,
        T.dist v (c i) = T.dist v (c j) + Nat.dist i.val j.val := by
      intro v
      obtain ⟨j, hjle, hdj⟩ := tree_dist_along_path hT p₀ hp₀_path v
      refine ⟨⟨j, by omega⟩, fun i => ?_⟩
      exact hdj i.val (by omega)
    let π : Fin n → Fin L := fun v => (hproj_ex v).choose
    have hπ_spec : ∀ v (i : Fin L),
        T.dist v (c i) = T.dist v (c (π v)) + Nat.dist i.val (π v).val :=
      fun v => (hproj_ex v).choose_spec
    let h : Fin n → ℕ := fun v => T.dist v (c (π v))
    have hπ_c : ∀ i : Fin L, π (c i) = i := by
      intro i
      have h0 := hπ_spec (c i) i
      rw [SimpleGraph.dist_self] at h0
      have hd0 : Nat.dist i.val (π (c i)).val = 0 := by omega
      exact Fin.ext (Nat.eq_of_dist_eq_zero hd0).symm
    have hh_c : ∀ i : Fin L, h (c i) = 0 := by
      intro i
      simp only [h, hπ_c, SimpleGraph.dist_self]
    have hh_zero : ∀ v : Fin n, h v = 0 ↔ v = c (π v) := by
      intro v
      exact hT.connected.dist_eq_zero_iff
    have hedge_dich : ∀ u v : Fin n, G.Adj u v →
        (∃ i : Fin L, s(u, v) = s(c i, c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) ∨
        (T.Adj u v ∧ π u = π v ∧ (h u = h v + 1 ∨ h v = h u + 1)) := by
      intro u v huv
      rcases (hedge_iff u v).mp huv with hTuv | hse
      · by_cases hπeq : π u = π v
        · right
          refine ⟨hTuv, hπeq, ?_⟩
          have hstep := hT.dist_eq_dist_add_one_of_adj (c (π u)) hTuv
          simp only [h, ← hπeq]
          rw [SimpleGraph.dist_comm (u := u), SimpleGraph.dist_comm (u := v)]
          exact hstep
        · left
          -- Since T.Adj u v and π u ≠ π v, deduce |π u - π v| = 1 and h u = h v = 0!
          have hu1 := hπ_spec u (π v)
          have hv1 := hπ_spec v (π u)
          have htri1 : T.dist u (c (π v)) ≤ T.dist u v + T.dist v (c (π v)) :=
            hT.connected.dist_triangle
          have htri2 : T.dist v (c (π u)) ≤ T.dist v u + T.dist u (c (π u)) :=
            hT.connected.dist_triangle
          have hduv : T.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hTuv
          have hdvu : T.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hTuv.symm
          have hdist_ne0 : Nat.dist (π u).val (π v).val ≠ 0 := fun h0 =>
            hπeq (Fin.ext (Nat.eq_of_dist_eq_zero h0))
          have hdist1 : Nat.dist (π u).val (π v).val = 1 := by
            rw [Nat.dist_comm] at hu1
            omega
          have hheq : h u = h v := by
            dsimp only [h]
            rw [Nat.dist_comm] at hu1
            omega
          have hhu0 : h u = 0 := by
            by_contra hpos
            -- Both u -> v -> c(π v) and u -> c(π u) -> c(π v) are T-paths of length h u + 1!
            have hTadj_c : T.Adj (c (π u)) (c (π v)) := by
              by_cases hlt : (π u).val < (π v).val
              · have hsucc : (π u).val + 1 = (π v).val := by
                  rw [Nat.dist_eq_sub_of_le (by omega)] at hdist1; omega
                have hltp : (π u).val < p₀.length := by have := (π v).isLt; omega
                have hadj := p₀.adj_getVert_succ hltp
                simpa [c, hsucc] using hadj
              · have hsucc : (π v).val + 1 = (π u).val := by
                  rw [Nat.dist_eq_sub_of_le_right (by omega)] at hdist1; omega
                have hltp : (π v).val < p₀.length := by have := (π u).isLt; omega
                have hadj := p₀.adj_getVert_succ hltp
                exact (by simpa [c, hsucc] using hadj : T.Adj (c (π v)) (c (π u))).symm
            obtain ⟨qu, hqu_len⟩ := hT.connected.exists_walk_length_eq_dist u (c (π u))
            obtain ⟨qv, hqv_len⟩ := hT.connected.exists_walk_length_eq_dist v (c (π v))
            let w1 : T.Walk u (c (π v)) := qu.concat hTadj_c
            let w2 : T.Walk u (c (π v)) := Walk.cons hTuv qv
            have hw1_len : w1.length = T.dist u (c (π v)) := by
              simp only [w1, Walk.length_concat, hqu_len]
              rw [hu1, Nat.dist_comm, hdist1]
            have hw2_len : w2.length = T.dist u (c (π v)) := by
              simp only [w2, Walk.length_cons, hqv_len]
              rw [hu1, Nat.dist_comm, hdist1]
              change h v + 1 = h u + 1
              omega
            have hw1_path : w1.IsPath := isPath_of_length_eq_dist w1 hw1_len
            have hw2_path : w2.IsPath := isPath_of_length_eq_dist w2 hw2_len
            have hweq : w1 = w2 := (hT.existsUnique_path u (c (π v))).unique hw1_path hw2_path
            -- Compare the vertex at index h u on w1 (= c (π u)) and on w2 (= qv.getVert (h u - 1)):
            have hget := congrArg (fun w => w.getVert (h u)) hweq
            have hget1 : w1.getVert (h u) = c (π u) := by
              dsimp only [w1]
              rw [Walk.concat_eq_append, Walk.getVert_append]
              have hqul : qu.length = h u := hqu_len
              have hnotlt : ¬ (h u < qu.length) := by omega
              rw [if_neg hnotlt, show h u - qu.length = 0 by omega, Walk.getVert_zero]
            have hget2 : w2.getVert (h u) = qv.getVert (h u - 1) := by
              dsimp only [w2]
              have hsucc : h u = (h u - 1) + 1 := by omega
              conv_lhs => rw [hsucc, Walk.getVert_cons_succ]
            rw [hget1, hget2] at hget
            -- So c (π u) lies on qv at index h u - 1, giving T.dist v (c (π u)) <= h u - 1!
            have hle_dist : T.dist v (c (π u)) ≤ h u - 1 := by
              have htk := SimpleGraph.dist_le (qv.takeUntil (c (π u)) (by
                rw [hget]; exact Walk.getVert_mem_support qv (h u - 1)))
              have hlen_qv : qv.length = h u := by rw [hqv_len]; exact hheq.symm
              -- Even simpler: take prefix of qv of length h u - 1 via dist_getVert_le!
              have hsub : T.dist v (qv.getVert (h u - 1)) ≤ h u - 1 := by
                have := SimpleGraph.dist_le (qv.takeUntil (qv.getVert (h u - 1))
                  (Walk.getVert_mem_support qv (h u - 1)))
                -- Bound directly via getVert_zero and dist_triangle? No, prove dist_getVert_le!
                have hgen : ∀ (k : ℕ) {x y : Fin n} (w : T.Walk x y), T.dist x (w.getVert k) ≤ k := by
                  intro k
                  induction k with
                  | zero => intro x y w; simp [Walk.getVert_zero]
                  | succ k ih =>
                    intro x y w
                    cases w with
                    | nil => simp
                    | @cons _ z _ hadj w' =>
                      simp only [Walk.getVert_cons_succ]
                      have htr : T.dist x (w'.getVert k) ≤ T.dist x z + T.dist z (w'.getVert k) :=
                        hT.connected.dist_triangle
                      have h1 : T.dist x z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
                      have h2 := ih w'
                      omega
                exact hgen (h u - 1) qv
              rwa [← hget] at hsub
            rw [hv1, hdist1] at hle_dist
            change h v + 1 ≤ h u - 1 at hle_dist
            omega
          have hhv0 : h v = 0 := by omega
          have hu_eq : u = c (π u) := (hh_zero u).mp hhu0
          have hv_eq : v = c (π v) := (hh_zero v).mp hhv0
          by_cases hlt : (π u).val < (π v).val
          · have hsucc : (π u).val + 1 = (π v).val := by
              rw [Nat.dist_eq_sub_of_le (by omega)] at hdist1; omega
            refine ⟨π u, ?_⟩
            have hfin : (⟨((π u).val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = π v :=
              Fin.ext (by dsimp only; rw [hsucc, Nat.mod_eq_of_lt (π v).isLt])
            rw [hfin, ← hu_eq, ← hv_eq]
          · have hsucc : (π v).val + 1 = (π u).val := by
              rw [Nat.dist_eq_sub_of_le_right (by omega)] at hdist1; omega
            refine ⟨π v, ?_⟩
            have hfin : (⟨((π v).val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = π u :=
              Fin.ext (by dsimp only; rw [hsucc, Nat.mod_eq_of_lt (π u).isLt])
            rw [hfin, ← hu_eq, ← hv_eq, Sym2.eq_swap]
      · left
        refine ⟨⟨L - 1, by omega⟩, ?_⟩
        have h1 : c ⟨L - 1, by omega⟩ = b₀ := by
          have : L - 1 = p₀.length := by omega
          simp only [c, this, Walk.getVert_length]
        have h2 : c ⟨(L - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ = a₀ := by
          have : (L - 1 + 1) % L = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          simp only [c, this, Walk.getVert_zero]
        rw [h1, h2, hse, Sym2.eq_swap]
    -- Simultaneous walk lower bound by one structural induction on w : G.Walk u v!
    have hwalk_lb : ∀ {u v : Fin n} (w : G.Walk u v),
        (π u = π v → T.dist u v ≤ w.length) ∧
        (π u ≠ π v → h u + cycDist L (π u).val (π v).val + h v ≤ w.length) := by
      intro u v w
      induction w with
      | nil =>
        refine ⟨fun _ => by simp, fun hne => absurd rfl hne⟩
      | @cons u z v hadj w ih =>
        simp only [Walk.length_cons]
        rcases hedge_dich u z hadj with ⟨i, hi⟩ | ⟨hTuz, hπuz, hhuz⟩
        · -- Cycle edge between u and z: h u = 0, h z = 0, cycDist (π u) (π z) = 1.
          have huz_info : h u = 0 ∧ h z = 0 ∧ cycDist L (π u).val (π z).val = 1 := by
            rw [Sym2.eq_iff] at hi
            rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨hh_c i, hh_c _, ?_⟩
              rw [hπ_c, hπ_c]
              exact cycDist_succ hL i.isLt
            · refine ⟨hh_c _, hh_c i, ?_⟩
              rw [hπ_c, hπ_c, cycDist_comm]
              exact cycDist_succ hL i.isLt
          rcases huz_info with ⟨hhu0, hhz0, hdc1⟩
          have hπ_ne : π u ≠ π z := by
            intro heq
            rw [heq, cycDist_self] at hdc1
            omega
          constructor
          · intro hπuv
            have hπzv : π z ≠ π v := fun h1 => hπ_ne (hπuv.trans h1.symm)
            have hih := ih.2 hπzv
            have hu_c : u = c (π v) := by rw [← hπuv]; exact (hh_zero u).mp hhu0
            have hTuv : T.dist u v = h v := by
              rw [hu_c, SimpleGraph.dist_comm]
            omega
          · intro hπuv
            by_cases hπzv : π z = π v
            · have hih := ih.1 hπzv
              have hz_c : z = c (π v) := by rw [← hπzv]; exact (hh_zero z).mp hhz0
              have hTzv : T.dist z v = h v := by
                rw [hz_c, SimpleGraph.dist_comm]
              rw [← hπzv, hhu0, hdc1]
              omega
            · have hih := ih.2 hπzv
              have htri := cycDist_triangle (π u).isLt (π z).isLt (π v).isLt
              omega
        · -- Tree edge between u and z: T.Adj u z, π u = π z, |h u - h z| = 1.
          constructor
          · intro hπuv
            have hih := ih.1 (hπuz.symm.trans hπuv)
            have htri : T.dist u v ≤ T.dist u z + T.dist z v := hT.connected.dist_triangle
            have hduz : T.dist u z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hTuz
            omega
          · intro hπuv
            have hih := ih.2 (hπuz ▸ hπuv)
            rw [hπuz]
            omega
    -- Cycle upper bound: G.dist (c i) (c j) ≤ cycDist L i.val j.val.
    have hcyc_ub : ∀ i j : Fin L, G.dist (c i) (c j) ≤ cycDist L i.val j.val := by
      have hcw : ∀ (d : ℕ) (i : Fin L),
          G.dist (c i) (c ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩) ≤ d := by
        intro d
        induction d with
        | zero =>
          intro i
          have hfin : (⟨(i.val + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
            ext; simp [Nat.mod_eq_of_lt i.isLt]
          rw [hfin, SimpleGraph.dist_self]
        | succ d ih =>
          intro i
          let mid : Fin L := ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩
          have hfin : (⟨(i.val + (d + 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(mid.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
            ext
            dsimp only [mid]
            rw [Nat.add_mod ((i.val + d) % L) 1 L, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          rw [hfin]
          have htri : G.dist (c i) (c ⟨(mid.val + 1) % L, Nat.mod_lt _ (by omega)⟩) ≤
              G.dist (c i) (c mid) + G.dist (c mid) (c ⟨(mid.val + 1) % L, Nat.mod_lt _ (by omega)⟩) :=
            hconn.dist_triangle
          have h1 : G.dist (c mid) (c ⟨(mid.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = 1 :=
            SimpleGraph.dist_eq_one_iff_adj.mpr (hc_adj mid)
          have h2 := ih i
          change G.dist (c i) (c mid) ≤ d at h2
          omega
      intro i j
      have h1 : G.dist (c i) (c j) ≤ (j.val + L - i.val) % L := by
        have hfin : (⟨(i.val + (j.val + L - i.val) % L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j := by
          ext; dsimp only
          rw [Nat.add_mod i.val _ L, Nat.mod_mod, ← Nat.add_mod]
          have : i.val + (j.val + L - i.val) = j.val + L := by have := i.isLt; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        have hc := hcw ((j.val + L - i.val) % L) i
        rwa [hfin] at hc
      have h2 : G.dist (c i) (c j) ≤ (i.val + L - j.val) % L := by
        rw [SimpleGraph.dist_comm]
        have hfin : (⟨(j.val + (i.val + L - j.val) % L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
          ext; dsimp only
          rw [Nat.add_mod j.val _ L, Nat.mod_mod, ← Nat.add_mod]
          have : j.val + (i.val + L - j.val) = i.val + L := by have := j.isLt; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        have hc := hcw ((i.val + L - j.val) % L) j
        rwa [hfin] at hc
      have hi := i.isLt
      have hj := j.isLt
      unfold cycDist
      by_cases hle : i.val ≤ j.val
      · rw [Nat.dist_eq_sub_of_le hle]
        have m1 : (j.val + L - i.val) % L = j.val - i.val := by
          have : j.val + L - i.val = (j.val - i.val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have m2 : (i.val + L - j.val) % L = if i.val = j.val then 0 else L - (j.val - i.val) := by
          split_ifs with heq
          · rw [heq]; simp
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [m1] at h1; rw [m2] at h2
        split_ifs at h2 <;> omega
      · rw [Nat.dist_eq_sub_of_le_right (by omega)]
        have m1 : (j.val + L - i.val) % L = L - (i.val - j.val) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have m2 : (i.val + L - j.val) % L = i.val - j.val := by
          have : i.val + L - j.val = (i.val - j.val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [m1] at h1; rw [m2] at h2
        omega
    have hdist_le_T : ∀ u v : Fin n, G.dist u v ≤ T.dist u v := by
      intro u v
      obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u v
      have hle := SimpleGraph.dist_le (q.mapLe hTG)
      simpa [hq] using hle
    have hdist_eq : ∀ u v : Fin n, π u = π v → G.dist u v = T.dist u v := by
      intro u v hπ
      apply le_antisymm (hdist_le_T u v)
      obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist u v
      rw [← hw]
      exact (hwalk_lb w).1 hπ
    have hdist_ne : ∀ u v : Fin n, π u ≠ π v →
        G.dist u v = h u + cycDist L (π u).val (π v).val + h v := by
      intro u v hπ
      apply le_antisymm
      · have h1 : G.dist u v ≤ G.dist u (c (π u)) + G.dist (c (π u)) v := hconn.dist_triangle
        have h2 : G.dist (c (π u)) v ≤ G.dist (c (π u)) (c (π v)) + G.dist (c (π v)) v :=
          hconn.dist_triangle
        have hu : G.dist u (c (π u)) ≤ h u := hdist_le_T u (c (π u))
        have hv : G.dist (c (π v)) v ≤ h v := by
          rw [SimpleGraph.dist_comm]; exact hdist_le_T v (c (π v))
        have hc := hcyc_ub (π u) (π v)
        omega
      · obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist u v
        rw [← hw]
        exact (hwalk_lb w).2 hπ
    exact ⟨⟨T, hTG, hT, L, hL, c, hc_inj, hc_adj, π, h, fun _ => rfl, hπ_c, hh_c, hh_zero,
      hedge_dich, hdist_eq, hdist_ne⟩⟩

/-! ### Section 3: Helper distance formulas for UnicyclicData -/

private lemma ud_dist_to_cycle {n : ℕ} {G : SimpleGraph (Fin n)} (D : UnicyclicData G)
    (s : Fin n) (i : Fin D.L) :
    G.dist s (D.c i) = D.h s + cycDist D.L (D.π s).val i.val := by
  by_cases hπ : D.π s = i
  · rw [D.dist_eq s (D.c i) (by rw [D.π_c, hπ]), hπ, cycDist_self, Nat.add_zero, D.h_def, hπ]
  · rw [D.dist_ne s (D.c i) (by rw [D.π_c]; exact hπ), D.π_c, D.h_c, Nat.add_zero]

private lemma ud_edgeDist_cycle {n : ℕ} {G : SimpleGraph (Fin n)} (D : UnicyclicData G)
    (s : Fin n) (a : Fin D.L) :
    edgeDist G s s(D.c a, D.c ⟨(a.val + 1) % D.L, Nat.mod_lt _ (by have := D.hL; omega)⟩) =
      D.h s + cycEdgeDist D.L (D.π s).val a.val := by
  rw [edgeDist_eq_min, ud_dist_to_cycle, ud_dist_to_cycle]
  unfold cycEdgeDist
  dsimp only
  omega

private lemma ud_same_tree_dist_le_sum_h {n : ℕ} {G : SimpleGraph (Fin n)} (D : UnicyclicData G)
    {s u : Fin n} (hπ : D.π s = D.π u) :
    D.T.dist s u ≤ D.h s + D.h u := by
  have htri : D.T.dist s u ≤ D.T.dist s (D.c (D.π s)) + D.T.dist (D.c (D.π s)) u :=
    D.hT.connected.dist_triangle
  rw [D.h_def s, D.h_def u, ← hπ]
  rw [SimpleGraph.dist_comm (u := D.c (D.π s)) (v := u)] at htri
  exact htri

private lemma ud_subtree_height {n : ℕ} {G : SimpleGraph (Fin n)} (D : UnicyclicData G)
    {s p u : Fin n} (hTpu : D.T.Adj p u) (hπpu : D.π p = D.π u)
    (hhu : D.h u = D.h p + 1) (hπs : D.π s = D.π p)
    (hcloser : D.T.dist s u + 1 = D.T.dist s p) :
    D.h s = D.T.dist s u + 1 + D.h p := by
  -- In tree T, both p -> u -> ... -> s and p -> ... -> c (π p) are T-paths.
  -- Since h u = h p + 1, the unique path from c (π p) to u passes through p (length h p + 1).
  -- Since T.dist s u + 1 = T.dist s p, u lies on the unique path from s to p.
  -- Hence the path s -> u -> p -> c (π p) is simple!
  obtain ⟨q1, hq1_len⟩ := D.hT.connected.exists_walk_length_eq_dist s u
  obtain ⟨q2, hq2_len⟩ := D.hT.connected.exists_walk_length_eq_dist p (D.c (D.π p))
  have hq1_p : q1.IsPath := isPath_of_length_eq_dist q1 hq1_len
  have hq2_p : q2.IsPath := isPath_of_length_eq_dist q2 hq2_len
  -- Concatenating q1 with u -> p gives a path of length T.dist s p (so p ∉ q1.support).
  have h1 : (q1.concat hTpu.symm).IsPath :=
    isPath_of_length_eq_dist _ (by simp [hq1_len, hcloser])
  -- Prepending u -> p to q2 gives a path of length h p + 1 = h u = T.dist u (c (π u)).
  have h2 : (Walk.cons hTpu.symm q2).IsPath := by
    apply isPath_of_length_eq_dist
    have hdu : D.T.dist u (D.c (D.π p)) = D.h p + 1 := by rw [hπpu, ← D.h_def u, hhu]
    simp only [Walk.length_cons, hq2_len, ← D.h_def p, hdu]
  -- Prove q1.support and q2.support are disjoint!
  have hdisj : ∀ z ∈ q1.support, z ∉ q2.support := by
    intro z hz1 hz2
    -- Take shortest paths in T: z -> u (subpath of q1) and z -> p (subpath of q2).
    --Wait: in tree T, T.dist s z + T.dist z u = T.dist s u AND T.dist p z + T.dist z c = h p!
    -- Even simpler: let r1 = q1.dropUntil z hz1 (z -> u), r2 = q2.takeUntil z hz2 (p -> z).
    -- Notice r1.reverse ++ r2.reverse is a walk u -> z -> p, which MUST equal u -> p (unique path),
    -- OR look at distances to p:
    -- Since z ∈ q1.support and (q1.concat (u->p)) is a shortest path s -> p:
    --   T.dist s z + T.dist z p = T.dist s p = T.dist s u + 1, and T.dist s z + T.dist z u = T.dist s u,
    --   so T.dist z p = T.dist z u + 1!
    -- Since z ∈ q2.support and (Walk.cons (u->p) q2) is a shortest path u -> c (π p):
    --   T.dist u z + T.dist z (c (π p)) = h p + 1, and T.dist p z + T.dist z (c (π p)) = h p,
    --   so T.dist u z = T.dist p z + 1!
    -- Contradiction with T.dist z p = T.dist z u + 1!!
    have hq1_split : D.T.dist s z + D.T.dist z u = D.T.dist s u := by
      have hle1 := SimpleGraph.dist_le (q1.takeUntil z hz1)
      have hle2 := SimpleGraph.dist_le (q1.dropUntil z hz1)
      have hsum : (q1.takeUntil z hz1).length + (q1.dropUntil z hz1).length = q1.length := by
        rw [← Walk.length_append, Walk.take_spec]
      have htri : D.T.dist s u ≤ D.T.dist s z + D.T.dist z u := D.hT.connected.dist_triangle
      omega
    have hq1c_split : D.T.dist s z + D.T.dist z p = D.T.dist s p := by
      have hz1' : z ∈ (q1.concat hTpu.symm).support := by
        rw [Walk.support_concat, List.mem_append]; exact Or.inl hz1
      have hle1 := SimpleGraph.dist_le ((q1.concat hTpu.symm).takeUntil z hz1')
      have hle2 := SimpleGraph.dist_le ((q1.concat hTpu.symm).dropUntil z hz1')
      have hsum : ((q1.concat hTpu.symm).takeUntil z hz1').length +
          ((q1.concat hTpu.symm).dropUntil z hz1').length = (q1.concat hTpu.symm).length := by
        rw [← Walk.length_append, Walk.take_spec]
      have htri : D.T.dist s p ≤ D.T.dist s z + D.T.dist z p := D.hT.connected.dist_triangle
      have hlen : (q1.concat hTpu.symm).length = D.T.dist s p := by simp [hq1_len, hcloser]
      omega
    have hq2_split : D.T.dist p z + D.T.dist z (D.c (D.π p)) = D.h p := by
      have hle1 := SimpleGraph.dist_le (q2.takeUntil z hz2)
      have hle2 := SimpleGraph.dist_le (q2.dropUntil z hz2)
      have hsum : (q2.takeUntil z hz2).length + (q2.dropUntil z hz2).length = q2.length := by
        rw [← Walk.length_append, Walk.take_spec]
      have htri : D.T.dist p (D.c (D.π p)) ≤ D.T.dist p z + D.T.dist z (D.c (D.π p)) :=
        D.hT.connected.dist_triangle
      rw [D.h_def p]
      omega
    have hq2c_split : D.T.dist u z + D.T.dist z (D.c (D.π p)) = D.h p + 1 := by
      have hz2' : z ∈ (Walk.cons hTpu.symm q2).support := by
        rw [Walk.support_cons, List.mem_cons]; exact Or.inr hz2
      have hle1 := SimpleGraph.dist_le ((Walk.cons hTpu.symm q2).takeUntil z hz2')
      have hle2 := SimpleGraph.dist_le ((Walk.cons hTpu.symm q2).dropUntil z hz2')
      have hsum : ((Walk.cons hTpu.symm q2).takeUntil z hz2').length +
          ((Walk.cons hTpu.symm q2).dropUntil z hz2').length = (Walk.cons hTpu.symm q2).length := by
        rw [← Walk.length_append, Walk.take_spec]
      have htri : D.T.dist u (D.c (D.π p)) ≤ D.T.dist u z + D.T.dist z (D.c (D.π p)) :=
        D.hT.connected.dist_triangle
      have hdu : D.T.dist u (D.c (D.π p)) = D.h p + 1 := by rw [hπpu, ← D.h_def u, hhu]
      have hlen : (Walk.cons hTpu.symm q2).length = D.h p + 1 := by
        simp [hq2_len, ← D.h_def p]
      omega
    rw [SimpleGraph.dist_comm (u := p) (v := z)] at hq2_split
    rw [SimpleGraph.dist_comm (u := u) (v := z)] at hq2c_split
    omega
  -- Therefore w := q1.append (Walk.cons hTpu.symm q2) is a path from s to c (π p)!
  let w : D.T.Walk s (D.c (D.π p)) := q1.append (Walk.cons hTpu.symm q2)
  have hw_path : w.IsPath := by
    rw [Walk.isPath_def]
    have hsup : w.support = q1.support ++ q2.support := by
      simp only [w, Walk.support_append, Walk.support_cons, List.tail_cons]
    rw [hsup, List.nodup_append]
    exact ⟨hq1_p.support_nodup, hq2_p.support_nodup, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  -- In a tree, any path has length equal to T.dist!
  obtain ⟨qs, hqs_len⟩ := D.hT.connected.exists_walk_length_eq_dist s (D.c (D.π p))
  have hqs_p : qs.IsPath := isPath_of_length_eq_dist qs hqs_len
  have hweq : qs = w := (D.hT.existsUnique_path s (D.c (D.π p))).unique hqs_p hw_path
  have hlen : w.length = D.T.dist s u + 1 + D.h p := by
    simp only [w, Walk.length_append, Walk.length_cons, hq1_len, hq2_len, ← D.h_def p]
    omega
  rw [D.h_def s, hπs, ← hqs_len, hweq, hlen]

/-! ### Section 4: Both +1 extension theorems for unicyclic graphs -/

private lemma unicyclic_resolvesVertices_two_branches {n : ℕ} {G : SimpleGraph (Fin n)}
    (D : UnicyclicData G) (S : Finset (Fin n)) (hV : ResolvesVertices G S) :
    2 ≤ (S.image D.π).card := by
  by_contra hlt
  have hle1 : (S.image D.π).card ≤ 1 := by omega
  -- Pick a single branch i₀ containing all of S.image D.π (or 0 if S is empty).
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin D.L, ∀ s ∈ S, D.π s = i₀ := by
    by_cases hemp : S = ∅
    · exact ⟨⟨0, by have := D.hL; omega⟩, fun s hs => absurd (hemp ▸ hs) (Finset.notMem_empty s)⟩
    · have hne : (S.image D.π).Nonempty := (Finset.nonempty_iff_ne_empty.mpr hemp).image D.π
      have hcard1 : (S.image D.π).card = 1 := by
        have := hne.card_pos; omega
      obtain ⟨i₀, hseq⟩ := Finset.card_eq_one.mp hcard1
      refine ⟨i₀, fun s hs => ?_⟩
      have hm : D.π s ∈ ({i₀} : Finset (Fin D.L)) := hseq ▸ Finset.mem_image_of_mem D.π hs
      exact Finset.mem_singleton.mp hm
  let i1 : Fin D.L := ⟨(i₀.val + 1) % D.L, Nat.mod_lt _ (by have := D.hL; omega)⟩
  let i2 : Fin D.L := ⟨(i₀.val + D.L - 1) % D.L, Nat.mod_lt _ (by have := D.hL; omega)⟩
  have hne : i1 ≠ i2 := by
    intro h
    have hv := congrArg Fin.val h
    have hL := D.hL
    have hi := i₀.isLt
    dsimp only [i1, i2] at hv
    by_cases h0 : i₀.val = 0
    · simp only [h0, Nat.zero_add] at hv
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · by_cases hlast : i₀.val + 1 = D.L
      · rw [hlast, Nat.mod_self] at hv
        have : (i₀.val + D.L - 1) % D.L = i₀.val - 1 := by
          have : i₀.val + D.L - 1 = (i₀.val - 1) + D.L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv
        have : (i₀.val + D.L - 1) % D.L = i₀.val - 1 := by
          have : i₀.val + D.L - 1 = (i₀.val - 1) + D.L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
  have hc_ne : D.c i1 ≠ D.c i2 := fun h => hne (D.hc_inj h)
  have hdist_eq : ∀ s ∈ S, G.dist s (D.c i1) = G.dist s (D.c i2) := by
    intro s hs
    rw [ud_dist_to_cycle, ud_dist_to_cycle, hi₀ s hs]
    have hd1 : cycDist D.L i₀.val i1.val = 1 := cycDist_succ D.hL i₀.isLt
    have hd2 : cycDist D.L i₀.val i2.val = 1 := by
      have hsucc : (i2.val + 1) % D.L = i₀.val := by
        dsimp only [i2]
        have hi := i₀.isLt
        by_cases h0 : i₀.val = 0
        · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (show D.L - 1 < D.L by have := D.hL; omega),
            Nat.sub_add_cancel (by have := D.hL; omega), Nat.mod_self]
        · have : (i₀.val + D.L - 1) % D.L = i₀.val - 1 := by
            have : i₀.val + D.L - 1 = (i₀.val - 1) + D.L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [this, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
      rw [cycDist_comm, ← hsucc]
      exact cycDist_succ D.hL i2.isLt
    rw [hd1, hd2]
  exact hc_ne (hV (D.c i1) (D.c i2) hdist_eq)

private lemma unicyclic_resolvesEdges_two_branches {n : ℕ} {G : SimpleGraph (Fin n)}
    (D : UnicyclicData G) (S : Finset (Fin n)) (hE : ResolvesEdges G S) :
    2 ≤ (S.image D.π).card := by
  by_contra hlt
  have hle1 : (S.image D.π).card ≤ 1 := by omega
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin D.L, ∀ s ∈ S, D.π s = i₀ := by
    by_cases hemp : S = ∅
    · exact ⟨⟨0, by have := D.hL; omega⟩, fun s hs => absurd (hemp ▸ hs) (Finset.notMem_empty s)⟩
    · have hne : (S.image D.π).Nonempty := (Finset.nonempty_iff_ne_empty.mpr hemp).image D.π
      have hcard1 : (S.image D.π).card = 1 := by have := hne.card_pos; omega
      obtain ⟨i₀, hseq⟩ := Finset.card_eq_one.mp hcard1
      refine ⟨i₀, fun s hs => ?_⟩
      exact Finset.mem_singleton.mp (hseq ▸ Finset.mem_image_of_mem D.π hs)
  let i1 : Fin D.L := ⟨(i₀.val + 1) % D.L, Nat.mod_lt _ (by have := D.hL; omega)⟩
  let i2 : Fin D.L := ⟨(i₀.val + D.L - 1) % D.L, Nat.mod_lt _ (by have := D.hL; omega)⟩
  have hsucc2 : (i2.val + 1) % D.L = i₀.val := by
    dsimp only [i2]
    have hi := i₀.isLt
    by_cases h0 : i₀.val = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (show D.L - 1 < D.L by have := D.hL; omega),
        Nat.sub_add_cancel (by have := D.hL; omega), Nat.mod_self]
    · have : (i₀.val + D.L - 1) % D.L = i₀.val - 1 := by
        have : i₀.val + D.L - 1 = (i₀.val - 1) + D.L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
  have he1 : G.Adj (D.c i₀) (D.c i1) := D.hc_adj i₀
  have he2 : G.Adj (D.c i2) (D.c i₀) := by
    have h := D.hc_adj i2
    have hfin : (⟨(i2.val + 1) % D.L, Nat.mod_lt _ (by have := D.hL; omega)⟩ : Fin D.L) = i₀ :=
      Fin.ext hsucc2
    rwa [hfin] at h
  have hdist_eq : ∀ s ∈ S, edgeDist G s s(D.c i₀, D.c i1) = edgeDist G s s(D.c i2, D.c i₀) := by
    intro s hs
    rw [edgeDist_eq_min, edgeDist_eq_min, ud_dist_to_cycle, ud_dist_to_cycle, ud_dist_to_cycle,
      hi₀ s hs, cycDist_self, Nat.add_zero]
    have hd1 : cycDist D.L i₀.val i1.val = 1 := cycDist_succ D.hL i₀.isLt
    have hd2 : cycDist D.L i₀.val i2.val = 1 := by
      rw [cycDist_comm, ← hsucc2]; exact cycDist_succ D.hL i2.isLt
    rw [hd1, hd2]
    omega
  have hseq := hE s(D.c i₀, D.c i1) he1 s(D.c i2, D.c i₀) he2 hdist_eq
  rw [Sym2.eq_iff] at hseq
  rcases hseq with ⟨h1, _⟩ | ⟨_, h2⟩
  · have h := D.hc_inj h1
    have hv := congrArg Fin.val h
    have hi := i₀.isLt
    dsimp only [i2] at hv
    by_cases h0 : i₀.val = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (show D.L - 1 < D.L by have := D.hL; omega)] at hv
      have := D.hL; omega
    · have : (i₀.val + D.L - 1) % D.L = i₀.val - 1 := by
        have : i₀.val + D.L - 1 = (i₀.val - 1) + D.L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  · have h := D.hc_inj h2
    have hv := congrArg Fin.val h
    have hL := D.hL
    have hi := i₀.isLt
    dsimp only [i1, i2] at hv
    by_cases h0 : i₀.val = 0
    · simp only [h0, Nat.zero_add] at hv
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · by_cases hlast : i₀.val + 1 = D.L
      · rw [hlast, Nat.mod_self] at hv
        have : (i₀.val + D.L - 1) % D.L = i₀.val - 1 := by
          have : i₀.val + D.L - 1 = (i₀.val - 1) + D.L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv
        have : (i₀.val + D.L - 1) % D.L = i₀.val - 1 := by
          have : i₀.val + D.L - 1 = (i₀.val - 1) + D.L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega

private lemma unicyclic_resolvesVertices_imp_resolvesEdges_plus_one
    {n : ℕ} {G : SimpleGraph (Fin n)} (D : UnicyclicData G)
    (S : Finset (Fin n)) (hV : ResolvesVertices G S) :
    ∃ vstar : Fin n, ResolvesEdges G (insert vstar S) := by
  have hcard2 := unicyclic_resolvesVertices_two_branches D S hV
  obtain ⟨v₀, hv₀_triple⟩ := exists_cycleTriple_insert D.hL (S.image D.π) hcard2
  let S' := insert (D.c v₀) S
  have hP' : S'.image D.π = insert v₀ (S.image D.π) := by
    simp only [S', Finset.image_insert, D.π_c]
  have htriple : HasCycleTriple D.L (S'.image D.π) := hP' ▸ hv₀_triple
  have hsub : S ⊆ S' := Finset.subset_insert _ _
  -- Helper: from HasCycleTriple, for any branch i there exists s_out ∈ S' with π s_out ≠ i.
  have hex_out : ∀ i : Fin D.L, ∃ s ∈ S', D.π s ≠ i := by
    intro i
    rcases htriple with ⟨p₀, p₁, _, hp₀, hp₁, _, d₁, _, _, hd₁, hd₁', _, _, _, _, _, hp₁v, _⟩
    have hne : p₀ ≠ p₁ := by
      intro heq
      have hv := congrArg Fin.val heq
      rw [hp₁v] at hv
      have hL := D.hL; have hp := p₀.isLt
      by_cases h : p₀.val + d₁ < D.L
      · rw [Nat.mod_eq_of_lt h] at hv; omega
      · have : (p₀.val + d₁) % D.L = p₀.val + d₁ - D.L := by
          have hsub : p₀.val + d₁ = (p₀.val + d₁ - D.L) + D.L := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (show p₀.val + d₁ - D.L < D.L by omega)]
        omega
    by_cases h0 : p₀ = i
    · obtain ⟨s, hs, hπs⟩ := Finset.mem_image.mp hp₁
      exact ⟨s, hs, hπs.symm ▸ fun h => hne (h0.trans h.symm)⟩
    · obtain ⟨s, hs, hπs⟩ := Finset.mem_image.mp hp₀
      exact ⟨s, hs, hπs.symm ▸ h0⟩
  -- Helper for tree edge (p, u) with h u = h p + 1: if s ∈ S' is NOT in u's subtree, edist = G.dist s p.
  have htree_edist_outside : ∀ {p u s : Fin n}, D.T.Adj p u → D.π p = D.π u →
      D.h u = D.h p + 1 →
      (D.π s ≠ D.π p ∨ D.T.dist s u = D.T.dist s p + 1) →
      edgeDist G s s(p, u) = G.dist s p ∧ G.dist s u = G.dist s p + 1 := by
    intro p u s _ hπpu hhu hcond
    rw [edgeDist_eq_min]
    rcases hcond with hne | hstep
    · rw [D.dist_ne s p hne, D.dist_ne s u (hπpu ▸ hne), ← hπpu, hhu]
      constructor <;> omega
    · by_cases hpeq : D.π s = D.π p
      · rw [D.dist_eq s p hpeq, D.dist_eq s u (hpeq.trans hπpu), hstep]
        constructor <;> omega
      · rw [D.dist_ne s p hpeq, D.dist_ne s u (hπpu ▸ hpeq), ← hπpu, hhu]
        constructor <;> omega
  refine ⟨D.c v₀, ?_⟩
  intro e he f hf hdist
  induction e using Sym2.ind with
  | _ u₁ v₁ =>
    induction f using Sym2.ind with
    | _ u₂ v₂ =>
      have he_adj : G.Adj u₁ v₁ := he
      have hf_adj : G.Adj u₂ v₂ := hf
      -- Helper for a tree edge (p, u) with h u = h p + 1 and a cycle edge a: contradiction!
      have htree_vs_cycle : ∀ (p u : Fin n) (a : Fin D.L),
          D.T.Adj p u → D.π p = D.π u → D.h u = D.h p + 1 →
          (∀ s ∈ S', edgeDist G s s(p, u) =
            edgeDist G s s(D.c a, D.c ⟨(a.val + 1) % D.L, Nat.mod_lt _ (by have := D.hL; omega)⟩)) →
          False := by
        intro p u a hTpu hπpu hhu hdeq
        -- First, no s ∈ S' has π s = π p and T.dist s u + 1 = T.dist s p.
        have hno_sub : ∀ s ∈ S', D.π s = D.π p → D.T.dist s u = D.T.dist s p + 1 := by
          intro s hs hπs
          rcases D.hT.dist_eq_dist_add_one_of_adj s hTpu with h1 | h1
          · exfalso
            have hhs := ud_subtree_height D hTpu hπpu hhu hπs h1.symm
            have hds := hdeq s hs
            rw [edgeDist_eq_min, D.dist_eq s p hπs, D.dist_eq s u (hπs.trans hπpu),
              ud_edgeDist_cycle] at hds
            omega
          · exact h1
        -- Therefore for every s ∈ S' with π s ≠ π p: cycDist (π s) (π p) + h p = cycEdgeDist (π s) a.
        have hout : ∀ s ∈ S', D.π s ≠ D.π p →
            cycDist D.L (D.π s).val (D.π p).val + D.h p = cycEdgeDist D.L (D.π s).val a.val := by
          intro s hs hne
          have hds := hdeq s hs
          have hte := (htree_edist_outside hTpu hπpu hhu (Or.inl hne)).1
          rw [hte, D.dist_ne s p hne, ud_edgeDist_cycle] at hds
          omega
        -- Hence for ALL q ∈ S'.image D.π: cycDist q (π p) + h p = cycEdgeDist q a!
        have hall : ∀ q ∈ S'.image D.π,
            cycDist D.L q.val (D.π p).val + D.h p = cycEdgeDist D.L q.val a.val := by
          intro q hq
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
          by_cases hπs : D.π s = D.π p
          · have hds := hdeq s hs
            have hte := (htree_edist_outside hTpu hπpu hhu (Or.inr (hno_sub s hs hπs))).1
            rw [hte, D.dist_eq s p hπs, ud_edgeDist_cycle, hπs] at hds
            have hle1 : D.T.dist s p ≤ D.h s + D.h p := ud_same_tree_dist_le_sum_h D hπs
            obtain ⟨s', hs', hπs'⟩ := hex_out (D.π p)
            have ho := hout s' hs' hπs'
            have htri := cycEdgeDist_triangle (by have := D.hL; omega) (D.π s').isLt (D.π p).isLt a.isLt
            rw [hπs, cycDist_self, Nat.zero_add]
            omega
          · exact hout s hs hπs
        exact cycleTriple_not_vert_eq_edge D.hL htriple (D.π p) a (D.h p) hall
      -- Helper for two tree edges (p₁, u₁) and (p₂, u₂) oriented away from the cycle:
      have htree_vs_tree : ∀ (p₁ u₁ p₂ u₂ : Fin n),
          D.T.Adj p₁ u₁ → D.π p₁ = D.π u₁ → D.h u₁ = D.h p₁ + 1 →
          D.T.Adj p₂ u₂ → D.π p₂ = D.π u₂ → D.h u₂ = D.h p₂ + 1 →
          (∀ s ∈ S', edgeDist G s s(p₁, u₁) = edgeDist G s s(p₂, u₂)) →
          s(p₁, u₁) = s(p₂, u₂) := by
        intro p₁ u₁ p₂ u₂ hT1 hπ1 hh1 hT2 hπ2 hh2 hdeq
        by_cases hbranch : D.π p₁ = D.π p₂
        · -- Same tree branch!
          obtain ⟨s_out, hs_out, hπ_out⟩ := hex_out (D.π p₁)
          have hheq : D.h p₁ = D.h p₂ := by
            have hds := hdeq s_out hs_out
            have ht1 := (htree_edist_outside hT1 hπ1 hh1 (Or.inl hπ_out)).1
            have ht2 := (htree_edist_outside hT2 hπ2 hh2 (Or.inl (hbranch ▸ hπ_out))).1
            rw [ht1, ht2, D.dist_ne s_out p₁ hπ_out, D.dist_ne s_out p₂ (hbranch ▸ hπ_out), hbranch] at hds
            omega
          by_cases hpeq : p₁ = p₂
          · subst hpeq
            by_contra hne_edge
            have hu_ne : u₁ ≠ u₂ := fun h => hne_edge (by rw [h])
            have hdist_u : ∀ s ∈ S, G.dist s u₁ = G.dist s u₂ := by
              intro s hs
              have hs' : s ∈ S' := hsub hs
              by_cases hπs : D.π s = D.π p₁
              · rcases D.hT.dist_eq_dist_add_one_of_adj s hT1 with h1 | h1
                · rcases D.hT.dist_eq_dist_add_one_of_adj s hT2 with h2 | h2
                  · exact absurd (not_two_closer_neighbors D.hT s p₁ u₁ u₂ hT1 hT2 hu_ne h1.symm h2.symm)
                      False.elim
                  · have hds := hdeq s hs'
                    rw [edgeDist_eq_min, edgeDist_eq_min, D.dist_eq s p₁ hπs,
                      D.dist_eq s u₁ (hπs.trans hπ1), D.dist_eq s u₂ (hπs.trans hπ2)] at hds
                    omega
                · rcases D.hT.dist_eq_dist_add_one_of_adj s hT2 with h2 | h2
                  · have hds := hdeq s hs'
                    rw [edgeDist_eq_min, edgeDist_eq_min, D.dist_eq s p₁ hπs,
                      D.dist_eq s u₁ (hπs.trans hπ1), D.dist_eq s u₂ (hπs.trans hπ2)] at hds
                    omega
                  · rw [D.dist_eq s u₁ (hπs.trans hπ1), D.dist_eq s u₂ (hπs.trans hπ2), h1, h2]
              · rw [D.dist_ne s u₁ (hπ1 ▸ hπs), D.dist_ne s u₂ (hπ2 ▸ hπs), ← hπ1, ← hπ2, hh1, hh2]
            exact hu_ne (hV u₁ u₂ hdist_u)
          · -- Same branch, p₁ ≠ p₂, h p₁ = h p₂: prove no s ∈ S lies in u₁-subtree or u₂-subtree.
            exfalso
            -- Helper: if p₁ ≠ p₂ with π p₁ = π p₂ and h p₁ = h p₂, and s in u₁-subtree, then T.dist s u₁ < T.dist s p₂ and < T.dist s u₂!
            have hnot_sub : ∀ {a₁ b₁ a₂ b₂ s : Fin n},
                D.T.Adj a₁ b₁ → D.π a₁ = D.π b₁ → D.h b₁ = D.h a₁ + 1 →
                D.T.Adj a₂ b₂ → D.π a₂ = D.π b₂ → D.h b₂ = D.h a₂ + 1 →
                D.π a₁ = D.π a₂ → D.h a₁ = D.h a₂ → a₁ ≠ a₂ →
                D.π s = D.π a₁ → D.T.dist s b₁ + 1 = D.T.dist s a₁ →
                min (D.T.dist s a₁) (D.T.dist s b₁) < min (D.T.dist s a₂) (D.T.dist s b₂) := by
              intro a₁ b₁ a₂ b₂ s hTa hπa hha hTb hπb hhb hbr hheq' hne hπs hcl
              -- In T, look at the unique path q from a₁ to a₂ (length >= 2 since h a₁ = h a₂ and a₁ ≠ a₂).
              -- By tree_dist_along_path from c (π a₁), q has midpoint m with h m < h a₁ = h a₂.
              -- Actually even simpler: compare T.dist b₁ a₂ vs T.dist a₁ a₂ using tree_dist_along_path!
              -- Better: T.dist (c i) b₁ = h a₁ + 1 > h a₁ = T.dist (c i) a₂, so on the path q : a₁ -> a₂,
              -- b₁ is NOT on q (since every vertex on q has height <= h a₁ by v-shape from c i)!
              -- And similarly b₂ is NOT on q!
              -- Wait: even simpler! Use hcl + ud_subtree_height:
              -- h s = T.dist s b₁ + 1 + h a₁!
              -- Meanwhile in T, apply tree_dist_along_path to the path q' from s to c (π a₁) (which passes through b₁ then a₁!):
              -- Actually, T.dist b₁ a₂ = T.dist a₁ a₂ + 1 (since a₁ is on path b₁ -> a₂) and T.dist s a₂ = T.dist s a₁ + T.dist a₁ a₂?
              -- Let's check directly: let q be shortest path in T from a₁ to a₂!
              obtain ⟨q, hq_len⟩ := D.hT.connected.exists_walk_length_eq_dist a₁ a₂
              have hq_path : q.IsPath := isPath_of_length_eq_dist q hq_len
              -- For every z on q, h z ≤ h a₁ (from tree_dist_along_path to c (π a₁)):
              have hq_h : ∀ i ≤ q.length, D.T.dist (D.c (D.π a₁)) (q.getVert i) ≤ D.h a₁ := by
                obtain ⟨j, hjle, hdj⟩ := tree_dist_along_path D.hT q hq_path (D.c (D.π a₁))
                have h0 := hdj 0 (by omega)
                have hk := hdj q.length (le_refl _)
                rw [Walk.getVert_zero] at h0; rw [Walk.getVert_length] at hk
                rw [SimpleGraph.dist_comm (u := D.c (D.π a₁)), ← D.h_def a₁] at h0
                have hka2 : D.T.dist (D.c (D.π a₁)) a₂ = D.h a₂ := by
                  rw [hbr, SimpleGraph.dist_comm, ← D.h_def a₂]
                rw [hka2] at hk
                rw [Nat.dist_zero_left] at h0
                rw [Nat.dist_eq_sub_of_le_right hjle] at hk
                intro i hi
                have hi' := hdj i hi
                by_cases hij : i ≤ j
                · rw [Nat.dist_eq_sub_of_le hij] at hi'; omega
                · rw [Nat.dist_eq_sub_of_le_right (by omega)] at hi'; omega
              -- Hence b₁ ∉ q.support (since T.dist (c (π a₁)) b₁ = h a₁ + 1 > h a₁)!
              have hb₁_not_q : b₁ ∉ q.support := by
                intro hmem
                obtain ⟨i, heq, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
                have hle := hq_h i hi
                rw [heq, SimpleGraph.dist_comm, hπa, ← D.h_def b₁, hha] at hle
                omega
              -- And b₂ ∉ q.support (since T.dist (c (π a₁)) b₂ = h a₂ + 1 > h a₁)!
              have hb₂_not_q : b₂ ∉ q.support := by
                intro hmem
                obtain ⟨i, heq, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
                have hle := hq_h i hi
                rw [heq, SimpleGraph.dist_comm, hbr, hπb, ← D.h_def b₂, hhb] at hle
                omega
              -- Also b₁ ≠ b₂ (since otherwise b₁ has two parents a₁ ≠ a₂ closer to c (π a₁), impossible by not_two_closer_neighbors!).
              have hb12 : b₁ ≠ b₂ := by
                intro heq; subst heq
                have hd1 : D.T.dist (D.c (D.π a₁)) a₁ + 1 = D.T.dist (D.c (D.π a₁)) b₁ := by
                  rw [SimpleGraph.dist_comm (u := D.c (D.π a₁)) (v := a₁), ← D.h_def a₁,
                    SimpleGraph.dist_comm (u := D.c (D.π a₁)) (v := b₁), hπa, ← D.h_def b₁, hha]
                have hd2 : D.T.dist (D.c (D.π a₁)) a₂ + 1 = D.T.dist (D.c (D.π a₁)) b₁ := by
                  rw [SimpleGraph.dist_comm (u := D.c (D.π a₁)) (v := a₂), hbr, ← D.h_def a₂,
                    ← hbr, SimpleGraph.dist_comm (u := D.c (D.π a₁)) (v := b₁), hπa, ← D.h_def b₁, hha, hheq']
                exact not_two_closer_neighbors D.hT (D.c (D.π a₁)) b₁ a₁ a₂ hTa.symm hTb.symm hne hd1 hd2
              -- Therefore p := Walk.cons hTa.symm (q.concat hTb) is a PATH from b₁ to b₂ of length q.length + 2!
              let p : D.T.Walk b₁ b₂ := Walk.cons hTa.symm (q.concat hTb)
              have hp_path : p.IsPath := by
                rw [Walk.isPath_def]
                simp only [p, Walk.support_cons, Walk.support_concat, List.nodup_cons,
                  List.mem_append, List.mem_singleton, List.nodup_append]
                refine ⟨by rintro (hm | rfl); exact hb₁_not_q hm; exact hb12 rfl,
                  hq_path.support_nodup, ⟨List.not_mem_nil, List.nodup_nil⟩, fun x hx y hy hxy => by
                    subst hy; subst hxy; exact hb₂_not_q hx⟩
              -- Apply tree_dist_along_path to p and s!
              obtain ⟨j, hjp, hdj⟩ := tree_dist_along_path D.hT p hp_path s
              have hplen : p.length = q.length + 2 := by simp [p]
              rw [hplen] at hjp hdj
              have h0 := hdj 0 (by omega)
              have h1 := hdj 1 (by omega)
              have h2 := hdj (q.length + 1) (by omega)
              have h3 := hdj (q.length + 2) (by omega)
              have hp0 : p.getVert 0 = b₁ := rfl
              have hp1 : p.getVert 1 = a₁ := by simp [p]
              have hp2 : p.getVert (q.length + 1) = a₂ := by
                simp only [p, Walk.getVert_cons_succ, Walk.concat_eq_append, Walk.getVert_append]
                simp
              have hp3 : p.getVert (q.length + 2) = b₂ := by rw [← hplen, Walk.getVert_length]
              rw [hp0] at h0; rw [hp1] at h1; rw [hp2] at h2; rw [hp3] at h3
              have hq_pos : 1 ≤ q.length := by
                have hne0 : D.T.dist a₁ a₂ ≠ 0 := fun h0' => hne (D.hT.connected.dist_eq_zero_iff.mp h0')
                omega
              -- Since T.dist s b₁ + 1 = T.dist s a₁, we must have j = 0!
              have hj0 : j = 0 := by
                by_contra hne0
                have d0 : Nat.dist 0 j = j := Nat.dist_zero_left j
                have d1 : Nat.dist 1 j = j - 1 := Nat.dist_eq_sub_of_le (by omega)
                rw [d0] at h0; rw [d1] at h1
                omega
              subst hj0
              simp only [Nat.dist_self, Nat.add_zero, Nat.dist_zero_right] at h0 h1 h2 h3
              omega
            have hdist_p : ∀ s ∈ S, G.dist s p₁ = G.dist s p₂ := by
              intro s hs
              have hs' : s ∈ S' := hsub hs
              have hds := hdeq s hs'
              by_cases hπs : D.π s = D.π p₁
              · have hs1 : D.T.dist s u₁ = D.T.dist s p₁ + 1 := by
                  rcases D.hT.dist_eq_dist_add_one_of_adj s hT1 with h1 | h1
                  · exfalso
                    have hlt := hnot_sub hT1 hπ1 hh1 hT2 hπ2 hh2 hbranch hheq hpeq hπs h1.symm
                    rw [edgeDist_eq_min, edgeDist_eq_min,
                      D.dist_eq s p₁ hπs, D.dist_eq s u₁ (hπs.trans hπ1),
                      D.dist_eq s p₂ (hπs.trans hbranch), D.dist_eq s u₂ ((hπs.trans hbranch).trans hπ2)] at hds
                    omega
                  · exact h1
                have hs2 : D.T.dist s u₂ = D.T.dist s p₂ + 1 := by
                  rcases D.hT.dist_eq_dist_add_one_of_adj s hT2 with h2 | h2
                  · exfalso
                    have hlt := hnot_sub hT2 hπ2 hh2 hT1 hπ1 hh1 hbranch.symm hheq.symm
                      (Ne.symm hpeq) (hπs.trans hbranch) h2.symm
                    rw [edgeDist_eq_min, edgeDist_eq_min,
                      D.dist_eq s p₁ hπs, D.dist_eq s u₁ (hπs.trans hπ1),
                      D.dist_eq s p₂ (hπs.trans hbranch), D.dist_eq s u₂ ((hπs.trans hbranch).trans hπ2)] at hds
                    omega
                  · exact h2
                rw [(htree_edist_outside hT1 hπ1 hh1 (Or.inr hs1)).1,
                    (htree_edist_outside hT2 hπ2 hh2 (Or.inr hs2)).1] at hds
                exact hds
              · rw [(htree_edist_outside hT1 hπ1 hh1 (Or.inl hπs)).1,
                    (htree_edist_outside hT2 hπ2 hh2 (Or.inl (hbranch ▸ hπs))).1] at hds
                exact hds
            exact hpeq (hV p₁ p₂ hdist_p)
        · -- Different tree branches (π p₁ ≠ π p₂): contradiction!
          exfalso
          have hdist_p : ∀ s ∈ S, G.dist s p₁ = G.dist s p₂ := by
            intro s hs
            have hs' : s ∈ S' := hsub hs
            have hds := hdeq s hs'
            have hs1 : D.π s ≠ D.π p₁ ∨ D.T.dist s u₁ = D.T.dist s p₁ + 1 := by
              by_cases hπs : D.π s = D.π p₁
              · right
                rcases D.hT.dist_eq_dist_add_one_of_adj s hT1 with h1 | h1
                · exfalso
                  have hhs := ud_subtree_height D hT1 hπ1 hh1 hπs h1.symm
                  have hne2 : D.π s ≠ D.π p₂ := hπs.symm ▸ hbranch
                  have ht2 := (htree_edist_outside hT2 hπ2 hh2 (Or.inl hne2)).1
                  rw [edgeDist_eq_min, D.dist_eq s p₁ hπs, D.dist_eq s u₁ (hπs.trans hπ1),
                    ht2, D.dist_ne s p₂ hne2] at hds
                  omega
                · exact h1
              · exact Or.inl hπs
            have hs2 : D.π s ≠ D.π p₂ ∨ D.T.dist s u₂ = D.T.dist s p₂ + 1 := by
              by_cases hπs : D.π s = D.π p₂
              · right
                rcases D.hT.dist_eq_dist_add_one_of_adj s hT2 with h2 | h2
                · exfalso
                  have hhs := ud_subtree_height D hT2 hπ2 hh2 hπs h2.symm
                  have hne1 : D.π s ≠ D.π p₁ := hπs.symm ▸ Ne.symm hbranch
                  have ht1 := (htree_edist_outside hT1 hπ1 hh1 (Or.inl hne1)).1
                  rw [ht1, D.dist_ne s p₁ hne1, edgeDist_eq_min,
                    D.dist_eq s p₂ hπs, D.dist_eq s u₂ (hπs.trans hπ2)] at hds
                  omega
                · exact h2
              · exact Or.inl hπs
            rw [(htree_edist_outside hT1 hπ1 hh1 hs1).1,
                (htree_edist_outside hT2 hπ2 hh2 hs2).1] at hds
            exact hds
          have hpeq := hV p₁ p₂ hdist_p
          exact hbranch (congrArg D.π hpeq)
      -- Now dispatch on edge_dichotomy for e and f!
      rcases D.edge_dichotomy u₁ v₁ he_adj with ⟨a, ha⟩ | ⟨hT1, hπ1, hh1⟩
      · rcases D.edge_dichotomy u₂ v₂ hf_adj with ⟨b, hb⟩ | ⟨hT2, hπ2, hh2⟩
        · -- Both cycle edges!
          by_cases hab : a = b
          · rw [ha, hb, hab]
          · exfalso
            apply cycleTriple_resolves_edges D.hL htriple hab
            intro q hq
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
            have hds := hdist s hs
            rw [ha, hb, ud_edgeDist_cycle, ud_edgeDist_cycle] at hds
            omega
        · -- e is cycle edge, f is tree edge
          exfalso
          rcases hh2 with h2 | h2
          · exact htree_vs_cycle v₂ u₂ a hT2.symm hπ2.symm h2 (fun s hs => by
              rw [Sym2.eq_swap, ← hdist s hs, ha])
          · exact htree_vs_cycle u₂ v₂ a hT2 hπ2 h2 (fun s hs => by
              rw [← hdist s hs, ha])
      · rcases D.edge_dichotomy u₂ v₂ hf_adj with ⟨b, hb⟩ | ⟨hT2, hπ2, hh2⟩
        · -- e is tree edge, f is cycle edge
          exfalso
          rcases hh1 with h1 | h1
          · exact htree_vs_cycle v₁ u₁ b hT1.symm hπ1.symm h1 (fun s hs => by
              rw [Sym2.eq_swap, hdist s hs, hb])
          · exact htree_vs_cycle u₁ v₁ b hT1 hπ1 h1 (fun s hs => by
              rw [hdist s hs, hb])
        · -- Both tree edges!
          rcases hh1 with h1 | h1 <;> rcases hh2 with h2 | h2
          · have := htree_vs_tree v₁ u₁ v₂ u₂ hT1.symm hπ1.symm h1 hT2.symm hπ2.symm h2
              (fun s hs => by rw [Sym2.eq_swap, Sym2.eq_swap (a := v₂), hdist s hs])
            simpa [Sym2.eq_swap] using this
          · have := htree_vs_tree v₁ u₁ u₂ v₂ hT1.symm hπ1.symm h1 hT2 hπ2 h2
              (fun s hs => by rw [Sym2.eq_swap, hdist s hs])
            rwa [Sym2.eq_swap] at this
          · have := htree_vs_tree u₁ v₁ v₂ u₂ hT1 hπ1 h1 hT2.symm hπ2.symm h2
              (fun s hs => by rw [hdist s hs, Sym2.eq_swap])
            rwa [Sym2.eq_swap (a := v₂)] at this
          · exact htree_vs_tree u₁ v₁ u₂ v₂ hT1 hπ1 h1 hT2 hπ2 h2 hdist

private lemma unicyclic_resolvesEdges_imp_resolvesVertices_plus_one
    {n : ℕ} {G : SimpleGraph (Fin n)} (D : UnicyclicData G)
    (S : Finset (Fin n)) (hE : ResolvesEdges G S) :
    ∃ vstar : Fin n, ResolvesVertices G (insert vstar S) := by
  have hcard2 := unicyclic_resolvesEdges_two_branches D S hE
  obtain ⟨v₀, hv₀_triple⟩ := exists_cycleTriple_insert D.hL (S.image D.π) hcard2
  let S' := insert (D.c v₀) S
  have hP' : S'.image D.π = insert v₀ (S.image D.π) := by
    simp only [S', Finset.image_insert, D.π_c]
  have htriple : HasCycleTriple D.L (S'.image D.π) := hP' ▸ hv₀_triple
  have hsub : S ⊆ S' := Finset.subset_insert _ _
  have hex_out : ∀ i : Fin D.L, ∃ s ∈ S', D.π s ≠ i := by
    intro i
    rcases htriple with ⟨p₀, p₁, _, hp₀, hp₁, _, d₁, _, _, hd₁, hd₁', _, _, _, _, _, hp₁v, _⟩
    have hne : p₀ ≠ p₁ := by
      intro heq
      have hv := congrArg Fin.val heq
      rw [hp₁v] at hv
      have hL := D.hL; have hp := p₀.isLt
      by_cases h : p₀.val + d₁ < D.L
      · rw [Nat.mod_eq_of_lt h] at hv; omega
      · have : (p₀.val + d₁) % D.L = p₀.val + d₁ - D.L := by
          have hsub : p₀.val + d₁ = (p₀.val + d₁ - D.L) + D.L := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (show p₀.val + d₁ - D.L < D.L by omega)]
        omega
    by_cases h0 : p₀ = i
    · obtain ⟨s, hs, hπs⟩ := Finset.mem_image.mp hp₁
      exact ⟨s, hs, hπs.symm ▸ fun h => hne (h0.trans h.symm)⟩
    · obtain ⟨s, hs, hπs⟩ := Finset.mem_image.mp hp₀
      exact ⟨s, hs, hπs.symm ▸ h0⟩
  have hex_out2 : ∀ i j : Fin D.L, ∃ s ∈ S', D.π s ≠ i ∧ D.π s ≠ j := by
    intro i j
    rcases htriple with ⟨p₀, p₁, p₂, hp₀, hp₁, hp₂, d₁, d₂, d₃, hd₁, hd₁', hd₂, hd₂', hd₃, hd₃',
      hsum, hp₁v, hp₂v⟩
    have h01 : p₀ ≠ p₁ := by
      intro heq; have hv := congrArg Fin.val heq; rw [hp₁v] at hv
      have hp := p₀.isLt
      by_cases h : p₀.val + d₁ < D.L
      · rw [Nat.mod_eq_of_lt h] at hv; omega
      · have : (p₀.val + d₁) % D.L = p₀.val + d₁ - D.L := by
          have hsub : p₀.val + d₁ = (p₀.val + d₁ - D.L) + D.L := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (show p₀.val + d₁ - D.L < D.L by omega)]
        omega
    have h02 : p₀ ≠ p₂ := by
      intro heq; have hv := congrArg Fin.val heq; rw [hp₂v] at hv
      have hp := p₀.isLt
      by_cases h : p₀.val + d₁ + d₂ < D.L
      · rw [Nat.mod_eq_of_lt h] at hv; omega
      · have : (p₀.val + d₁ + d₂) % D.L = p₀.val + d₁ + d₂ - D.L := by
          have hsub : p₀.val + d₁ + d₂ = (p₀.val + d₁ + d₂ - D.L) + D.L := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (show p₀.val + d₁ + d₂ - D.L < D.L by omega)]
        omega
    have h12 : p₁ ≠ p₂ := by
      intro heq; have hv := congrArg Fin.val heq; rw [hp₁v, hp₂v] at hv
      have hp := p₀.isLt
      have hL := D.hL
      have h1 := cycDist_shift (by omega : 0 < D.L) (show 0 < D.L by omega) (show d₂ < D.L by omega)
        (Nat.mod_lt (p₀.val + d₁) (by omega))
      have ha : (0 + (p₀.val + d₁) % D.L) % D.L = (p₀.val + d₁) % D.L := by
        rw [Nat.zero_add, Nat.mod_mod]
      have hb : (d₂ + (p₀.val + d₁) % D.L) % D.L = (p₀.val + d₁ + d₂) % D.L := by
        rw [Nat.add_mod d₂ _ D.L, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      rw [ha, hb, hv, cycDist_self] at h1
      have := (cycDist_eq_zero_iff (show 0 < D.L by omega) (show d₂ < D.L by omega)).mp h1.symm
      omega
    by_cases h0 : p₀ ≠ i ∧ p₀ ≠ j
    · obtain ⟨s, hs, hπs⟩ := Finset.mem_image.mp hp₀
      exact ⟨s, hs, hπs.symm ▸ h0.1, hπs.symm ▸ h0.2⟩
    · by_cases h1 : p₁ ≠ i ∧ p₁ ≠ j
      · obtain ⟨s, hs, hπs⟩ := Finset.mem_image.mp hp₁
        exact ⟨s, hs, hπs.symm ▸ h1.1, hπs.symm ▸ h1.2⟩
      · obtain ⟨s, hs, hπs⟩ := Finset.mem_image.mp hp₂
        refine ⟨s, hs, ?_, ?_⟩
        · intro heq
          have hp2i : p₂ = i := hπs.symm.trans heq
          have h0j : p₀ = j := by
            by_contra hnj; exact h0 ⟨fun h => h02 (h.trans hp2i.symm), hnj⟩
          have h1j : p₁ = j := by
            by_contra hnj; exact h1 ⟨fun h => h12 (h.trans hp2i.symm), hnj⟩
          exact h01 (h0j.trans h1j.symm)
        · intro heq
          have hp2j : p₂ = j := hπs.symm.trans heq
          have h0i : p₀ = i := by
            by_contra hni; exact h0 ⟨hni, fun h => h02 (h.trans hp2j.symm)⟩
          have h1i : p₁ = i := by
            by_contra hni; exact h1 ⟨hni, fun h => h12 (h.trans hp2j.symm)⟩
          exact h01 (h0i.trans h1i.symm)
  refine ⟨D.c v₀, ?_⟩
  intro u v hdist
  by_contra huv
  by_cases hπ : D.π u = D.π v
  · -- Same tree branch! First deduce h u = h v using s_out ∈ S' with π s_out ≠ π u.
    obtain ⟨s_out, hs_out, hπ_out⟩ := hex_out (D.π u)
    have hheq : D.h u = D.h v := by
      have hd := hdist s_out hs_out
      rw [D.dist_ne s_out u hπ_out, D.dist_ne s_out v (hπ ▸ hπ_out), hπ] at hd
      omega
    -- Take the unique T-path p from u to v; show all vertices of p lie in branch π u.
    obtain ⟨p, hp_len⟩ := D.hT.connected.exists_walk_length_eq_dist u v
    have hp_path : p.IsPath := isPath_of_length_eq_dist p hp_len
    have hp_pos : 1 ≤ p.length := by
      have hne0 : D.T.dist u v ≠ 0 := fun h0 => huv (D.hT.connected.dist_eq_zero_iff.mp h0)
      omega
    -- Every vertex of p has branch π u (because q_u : u -> c(π u) and q_v : v -> c(π u) stay in branch π u!).
    have hp_branch : ∀ z ∈ p.support, D.π z = D.π u := by
      -- For any vertex x, the shortest T-path qx from x to c(π x) stays in branch π x!
      have hto_root : ∀ (x : Fin n) (qx : D.T.Walk x (D.c (D.π x))),
          qx.length = D.h x → ∀ z ∈ qx.support, D.π z = D.π x := by
        intro x qx hqx_len
        have hstep_π : ∀ {a b : Fin n}, D.T.Adj a b → D.h a = D.h b + 1 → D.π a = D.π b := by
          intro a b hTab hhab
          rcases D.edge_dichotomy a b (D.hTG hTab) with ⟨i, hi⟩ | ⟨_, hπab, _⟩
          · rw [Sym2.eq_iff] at hi
            rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [D.h_c] at hhab <;> omega
          · exact hπab
        -- Induct on qx? Better: for every i < qx.length, T.dist (qx.getVert i) (c (π x)) strictly decreases!
        intro z hz
        obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hz
        induction k with
        | zero => simp [Walk.getVert_zero]
        | succ k ih =>
          have hπk : D.π (qx.getVert k) = D.π x := ih (by omega) (Walk.getVert_mem_support qx k)
          have hadj := qx.adj_getVert_succ (show k < qx.length by omega)
          -- Compute h (qx.getVert k) = h x - k > 0, so edge cannot be a cycle edge!
          have hdist_k : D.T.dist (qx.getVert k) (D.c (D.π x)) = qx.length - k := by
            have hle1 : D.T.dist x (qx.getVert k) ≤ k := by
              have hgen : ∀ (m : ℕ) {a b : Fin n} (w : D.T.Walk a b), D.T.dist a (w.getVert m) ≤ m := by
                intro m
                induction m with
                | zero => intro a b w; simp [Walk.getVert_zero]
                | succ m ihm =>
                  intro a b w
                  cases w with
                  | nil => simp
                  | @cons _ z _ h1 w' =>
                    simp only [Walk.getVert_cons_succ]
                    have htr : D.T.dist a (w'.getVert m) ≤ D.T.dist a z + D.T.dist z (w'.getVert m) :=
                      D.hT.connected.dist_triangle
                    have hd1 : D.T.dist a z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h1
                    have hd2 := ihm w'
                    omega
              exact hgen k qx
            have hle2 : D.T.dist (qx.getVert k) (D.c (D.π x)) ≤ qx.length - k := by
              have hgen : ∀ (m : ℕ) {a b : Fin n} (w : D.T.Walk a b),
                  m ≤ w.length → D.T.dist (w.getVert m) b ≤ w.length - m := by
                intro m
                induction m with
                | zero => intro a b w _; simpa [Walk.getVert_zero] using SimpleGraph.dist_le w
                | succ m ihm =>
                  intro a b w hm
                  cases w with
                  | nil => simp at hm
                  | cons h1 w' =>
                    simp only [Walk.getVert_cons_succ, Walk.length_cons] at hm ⊢
                    have := ihm w' (by omega); omega
              exact hgen k qx (by omega)
            have htri : D.T.dist x (D.c (D.π x)) ≤ D.T.dist x (qx.getVert k) +
                D.T.dist (qx.getVert k) (D.c (D.π x)) := D.hT.connected.dist_triangle
            rw [← D.h_def x, ← hqx_len] at htri
            omega
          have hhk_pos : 0 < D.h (qx.getVert k) := by
            rw [D.h_def, hπk, hdist_k]; omega
          rcases D.edge_dichotomy _ _ (D.hTG hadj) with ⟨i, hi⟩ | ⟨_, hπeq, _⟩
          · rw [Sym2.eq_iff] at hi
            rcases hi with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1, D.h_c] at hhk_pos <;> omega
          · exact hπeq.symm.trans hπk
      obtain ⟨qu, hqu_len⟩ := D.hT.connected.exists_walk_length_eq_dist u (D.c (D.π u))
      obtain ⟨qv, hqv_len⟩ := D.hT.connected.exists_walk_length_eq_dist v (D.c (D.π u))
      let w : D.T.Walk u v := qu.append qv.reverse
      have hw_by : w.bypass = p := (D.hT.existsUnique_path u v).unique w.bypass_isPath hp_path
      intro z hz
      rw [← hw_by] at hz
      have hzw : z ∈ w.support := w.support_bypass_subset_support hz
      have hmem : z ∈ qu.support ∨ z ∈ qv.support := by
        simp only [w, Walk.support_append, List.mem_append] at hzw
        rcases hzw with h1 | h2
        · exact Or.inl h1
        · right
          have h2' := List.mem_of_mem_tail h2
          rwa [Walk.support_reverse, List.mem_reverse] at h2'
      rcases hmem with h1 | h2
      · exact hto_root u qu (by rw [hqu_len, D.h_def]) z h1
      · have hqv_len' : qv.length = D.h v := by rw [hqv_len, hπ, D.h_def]
        let qv' : D.T.Walk v (D.c (D.π v)) := qv.copy rfl (by rw [hπ])
        have hz' : z ∈ qv'.support := by simpa [qv'] using h2
        have := hto_root v qv' (by simpa [qv'] using hqv_len') z hz'
        exact this.trans hπ.symm
    -- Apply tree_dist_along_path to (T, p, c (π u)) to get midpoint r (p.length = 2 * r)!
    obtain ⟨r, hrle, hdr⟩ := tree_dist_along_path D.hT p hp_path (D.c (D.π u))
    have h0_r := hdr 0 (by omega)
    have hk_r := hdr p.length (le_refl _)
    rw [Walk.getVert_zero] at h0_r; rw [Walk.getVert_length] at hk_r
    have hdu0 : D.T.dist (D.c (D.π u)) u = D.h u := by
      rw [SimpleGraph.dist_comm, ← D.h_def u]
    have hdv0 : D.T.dist (D.c (D.π u)) v = D.h v := by
      rw [hπ, SimpleGraph.dist_comm, ← D.h_def v]
    rw [hdu0] at h0_r
    rw [hdv0] at hk_r
    rw [Nat.dist_zero_left] at h0_r
    rw [Nat.dist_eq_sub_of_le_right hrle] at hk_r
    have hp_even : p.length = 2 * r := by omega
    have hr_pos : 1 ≤ r := by omega
    let m := p.getVert r
    let a := p.getVert (r - 1)
    let b := p.getVert (r + 1)
    have hma : D.T.Adj m a := by
      have hadj := p.adj_getVert_succ (show r - 1 < p.length by omega)
      have hadd : r - 1 + 1 = r := by omega
      rw [hadd] at hadj; exact hadj.symm
    have hmb : D.T.Adj m b := p.adj_getVert_succ (show r < p.length by omega)
    have hab : a ≠ b := by
      intro heq
      have hnd := hp_path.support_nodup
      have hlen : p.support.length = p.length + 1 := Walk.length_support p
      have h1' : p.support[r - 1]'(by omega) = a := (Walk.getVert_eq_support_getElem p (by omega)).symm
      have h2' : p.support[r + 1]'(by omega) = b := (Walk.getVert_eq_support_getElem p (by omega)).symm
      have hind := (List.Nodup.getElem_inj_iff hnd).mp (h1'.trans (heq.trans h2'.symm))
      omega
    have hπm : D.π m = D.π u := hp_branch m (Walk.getVert_mem_support p r)
    have hπa : D.π a = D.π u := hp_branch a (Walk.getVert_mem_support p (r - 1))
    have hπb : D.π b = D.π u := hp_branch b (Walk.getVert_mem_support p (r + 1))
    have hha : D.h a = D.h m + 1 := by
      have ha_d := hdr (r - 1) (by omega)
      change D.T.dist (D.c (D.π u)) a = D.T.dist (D.c (D.π u)) m + Nat.dist (r - 1) r at ha_d
      have hdm : D.T.dist (D.c (D.π u)) m = D.h m := by
        rw [← hπm, SimpleGraph.dist_comm, ← D.h_def m]
      have hda : D.T.dist (D.c (D.π u)) a = D.h a := by
        rw [← hπa, SimpleGraph.dist_comm, ← D.h_def a]
      have d1 : Nat.dist (r - 1) r = 1 := by rw [Nat.dist_eq_sub_of_le (by omega)]; omega
      rw [hda, hdm, d1] at ha_d
      exact ha_d
    have hhb : D.h b = D.h m + 1 := by
      have hb_d := hdr (r + 1) (by omega)
      change D.T.dist (D.c (D.π u)) b = D.T.dist (D.c (D.π u)) m + Nat.dist (r + 1) r at hb_d
      have hdm : D.T.dist (D.c (D.π u)) m = D.h m := by
        rw [← hπm, SimpleGraph.dist_comm, ← D.h_def m]
      have hdb : D.T.dist (D.c (D.π u)) b = D.h b := by
        rw [← hπb, SimpleGraph.dist_comm, ← D.h_def b]
      have d1 : Nat.dist (r + 1) r = 1 := by rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega
      rw [hdb, hdm, d1] at hb_d
      exact hb_d
    have hedge_eq : ∀ s ∈ S, edgeDist G s s(m, a) = edgeDist G s s(m, b) := by
      intro s hs
      have hs' : s ∈ S' := hsub hs
      rw [edgeDist_eq_min, edgeDist_eq_min]
      by_cases hπs : D.π s = D.π u
      · rw [D.dist_eq s m (hπs.trans hπm.symm), D.dist_eq s a (hπs.trans hπa.symm),
          D.dist_eq s b (hπs.trans hπb.symm)]
        obtain ⟨j, hjle, hdj⟩ := tree_dist_along_path D.hT p hp_path s
        have h0 := hdj 0 (by omega)
        have hk := hdj p.length (le_refl _)
        rw [Walk.getVert_zero] at h0; rw [Walk.getVert_length] at hk
        have heq := hdist s hs'
        rw [D.dist_eq s u hπs, D.dist_eq s v (hπs.trans hπ)] at heq
        rw [h0, hk, Nat.dist_zero_left, Nat.dist_eq_sub_of_le_right hjle] at heq
        have hj_eq : j = r := by omega
        subst hj_eq
        have hm_d := hdj j (by omega)
        have ha_d := hdj (j - 1) (by omega)
        have hb_d := hdj (j + 1) (by omega)
        change D.T.dist s m = _ at hm_d
        change D.T.dist s a = _ at ha_d
        change D.T.dist s b = _ at hb_d
        have d1 : Nat.dist (j - 1) j = 1 := by rw [Nat.dist_eq_sub_of_le (by omega)]; omega
        have d2 : Nat.dist (j + 1) j = 1 := by rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega
        rw [hm_d, ha_d, hb_d, Nat.dist_self, Nat.add_zero, d1, d2]
      · rw [D.dist_ne s m (hπm.symm ▸ hπs), D.dist_ne s a (hπa.symm ▸ hπs),
          D.dist_ne s b (hπb.symm ▸ hπs), hπm, hπa, hπb, hha, hhb]
    have hseq := hE s(m, a) (D.hTG hma) s(m, b) (D.hTG hmb) hedge_eq
    rw [Sym2.eq_iff] at hseq
    rcases hseq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hab h
    · exact G.ne_of_adj (D.hTG hmb) h
  · -- Different tree branches (π u ≠ π v): deduce cycDist q (π u) + h u = cycDist q (π v) + h v for all q ∈ S'.image D.π!
    have hout : ∀ s ∈ S', D.π s ≠ D.π u → D.π s ≠ D.π v →
        cycDist D.L (D.π s).val (D.π u).val + D.h u =
          cycDist D.L (D.π s).val (D.π v).val + D.h v := by
      intro s hs hnu hnv
      have hd := hdist s hs
      rw [D.dist_ne s u hnu, D.dist_ne s v hnv] at hd
      omega
    obtain ⟨s₂, hs₂, hs₂u, hs₂v⟩ := hex_out2 (D.π u) (D.π v)
    have hq₂ := hout s₂ hs₂ hs₂u hs₂v
    have hall : ∀ q ∈ S'.image D.π,
        cycDist D.L q.val (D.π u).val + D.h u = cycDist D.L q.val (D.π v).val + D.h v := by
      intro q hq
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
      by_cases hsu : D.π s = D.π u
      · have hd := hdist s hs
        rw [D.dist_eq s u hsu, D.dist_ne s v (hsu.symm ▸ hπ)] at hd
        have hle1 : D.T.dist s u ≤ D.h s + D.h u := ud_same_tree_dist_le_sum_h D hsu
        have htri := cycDist_triangle (D.π s₂).isLt (D.π u).isLt (D.π v).isLt
        rw [hsu] at hd ⊢
        rw [cycDist_self, Nat.zero_add]
        omega
      · by_cases hsv : D.π s = D.π v
        · have hd := hdist s hs
          rw [D.dist_ne s u hsu, D.dist_eq s v hsv] at hd
          have hle1 : D.T.dist s v ≤ D.h s + D.h v := ud_same_tree_dist_le_sum_h D hsv
          have htri := cycDist_triangle (D.π s₂).isLt (D.π v).isLt (D.π u).isLt
          rw [cycDist_comm D.L (D.π v).val (D.π u).val] at htri
          rw [hsv] at hd ⊢
          rw [cycDist_self, Nat.zero_add]
          rw [cycDist_comm D.L (D.π v).val (D.π u).val] at hd ⊢
          omega
        · exact hout s hs hsu hsv
    exact cycleTriple_not_const_diff D.hL htriple hπ hall

private lemma metricDim_le_of_resolvesVertices {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hV : ResolvesVertices G S) :
    metricDim G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hV⟩

private lemma edgeMetricDim_le_of_resolvesEdges {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hE : ResolvesEdges G S) :
    edgeMetricDim G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hE⟩

private lemma exists_min_resolvesVertices {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) :
    ∃ S : Finset (Fin n), S.card = metricDim G ∧ ResolvesVertices G S := by
  have hne : {k : ℕ | ∃ S : Finset (Fin n), S.card = k ∧ ResolvesVertices G S}.Nonempty := by
    refine ⟨n, Finset.univ, Finset.card_fin n, ?_⟩
    intro u v h
    have hu := h u (Finset.mem_univ u)
    rw [SimpleGraph.dist_self] at hu
    exact hconn.dist_eq_zero_iff.mp hu.symm
  exact Nat.sInf_mem hne

private lemma exists_min_resolvesEdges {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) :
    ∃ S : Finset (Fin n), S.card = edgeMetricDim G ∧ ResolvesEdges G S := by
  have hne : {k : ℕ | ∃ S : Finset (Fin n), S.card = k ∧ ResolvesEdges G S}.Nonempty := by
    refine ⟨n, Finset.univ, Finset.card_fin n, ?_⟩
    intro e he f hf h
    induction e using Sym2.ind with
    | _ u v =>
      induction f using Sym2.ind with
      | _ x y =>
        have hu := h u (Finset.mem_univ u)
        have hv := h v (Finset.mem_univ v)
        rw [edgeDist_eq_min, edgeDist_eq_min, SimpleGraph.dist_self, Nat.zero_min] at hu
        rw [edgeDist_eq_min, edgeDist_eq_min, SimpleGraph.dist_self, Nat.min_zero] at hv
        have hu0 : u = x ∨ u = y := by
          have : G.dist u x = 0 ∨ G.dist u y = 0 := by omega
          rcases this with h1 | h1
          · exact Or.inl (hconn.dist_eq_zero_iff.mp h1)
          · exact Or.inr (hconn.dist_eq_zero_iff.mp h1)
        have hv0 : v = x ∨ v = y := by
          have : G.dist v x = 0 ∨ G.dist v y = 0 := by omega
          rcases this with h1 | h1
          · exact Or.inl (hconn.dist_eq_zero_iff.mp h1)
          · exact Or.inr (hconn.dist_eq_zero_iff.mp h1)
        have huv : u ≠ v := G.ne_of_adj he
        rcases hu0 with rfl | rfl <;> rcases hv0 with rfl | rfl
        · exact absurd rfl huv
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl huv
  exact Nat.sInf_mem hne

end OMA.P_arxiv_2010_10326_R1_H1

theorem OMA.solution : OMA.R_arxiv_2010_10326_R1.H1 := by
  intro n G _ hconn hcard
  obtain ⟨D⟩ := OMA.P_arxiv_2010_10326_R1_H1.build_unicyclicData G hconn hcard
  obtain ⟨Sv, hSv_card, hSv_res⟩ :=
    OMA.P_arxiv_2010_10326_R1_H1.exists_min_resolvesVertices G hconn
  obtain ⟨v1, hv1_res⟩ :=
    OMA.P_arxiv_2010_10326_R1_H1.unicyclic_resolvesVertices_imp_resolvesEdges_plus_one D Sv hSv_res
  have hed_le : OMA.S_arxiv_2010_10326.edgeMetricDim G ≤
      OMA.S_arxiv_2010_10326.metricDim G + 1 := by
    calc OMA.S_arxiv_2010_10326.edgeMetricDim G
        ≤ (insert v1 Sv).card :=
          OMA.P_arxiv_2010_10326_R1_H1.edgeMetricDim_le_of_resolvesEdges G _ hv1_res
      _ ≤ Sv.card + 1 := Finset.card_insert_le v1 Sv
      _ = OMA.S_arxiv_2010_10326.metricDim G + 1 := by rw [hSv_card]
  obtain ⟨Se, hSe_card, hSe_res⟩ :=
    OMA.P_arxiv_2010_10326_R1_H1.exists_min_resolvesEdges G hconn
  obtain ⟨v2, hv2_res⟩ :=
    OMA.P_arxiv_2010_10326_R1_H1.unicyclic_resolvesEdges_imp_resolvesVertices_plus_one D Se hSe_res
  have hd_le : OMA.S_arxiv_2010_10326.metricDim G ≤
      OMA.S_arxiv_2010_10326.edgeMetricDim G + 1 := by
    calc OMA.S_arxiv_2010_10326.metricDim G
        ≤ (insert v2 Se).card :=
          OMA.P_arxiv_2010_10326_R1_H1.metricDim_le_of_resolvesVertices G _ hv2_res
      _ ≤ Se.card + 1 := Finset.card_insert_le v2 Se
      _ = OMA.S_arxiv_2010_10326.edgeMetricDim G + 1 := by rw [hSe_card]
  rw [abs_le]
  constructor <;> omega
