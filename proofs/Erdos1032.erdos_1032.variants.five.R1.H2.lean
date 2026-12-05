import OMAReductions.R_Erdos1032_erdos_1032_variants_five_R1

-- Derived from the merged proof of Erdos1032.erdos_1032.variants.five (copied below, its
-- solution theorem renamed to parent_main).

/-! Explicit linear-minimum-degree family of 5-critical graphs on 12t + 6 vertices (t ≥ 3). -/

namespace OMA.Five1032

open Filter SimpleGraph
open scoped SimpleGraph

/- ### Section A: Vertex set, block/index maps, and graph definition -/

abbrev V (t : ℕ) : Type :=
  Fin 4 ⊕ Fin (4 * t + 1) ⊕ Fin (4 * t + 1) ⊕ (Fin 4 × Fin t)

abbrev root {t : ℕ} (a : Fin 4) : V t := Sum.inl a
abbrev left {t : ℕ} (x : Fin (4 * t + 1)) : V t := Sum.inr (Sum.inl x)
abbrev right {t : ℕ} (y : Fin (4 * t + 1)) : V t := Sum.inr (Sum.inr (Sum.inl y))
abbrev mid {t : ℕ} (c : Fin 4) (r : Fin t) : V t := Sum.inr (Sum.inr (Sum.inr (c, r)))

def blk (t : ℕ) (k : Fin (4 * t + 1)) : Fin 4 :=
  if k.val ≤ 2 * t then
    if k.val % 2 = 0 then 0 else 2
  else
    if k.val % 2 = 1 then 1 else 3

def idx (t : ℕ) (ht : 0 < t) (k : Fin (4 * t + 1)) : Fin t :=
  if k.val ≤ 2 * t then
    ⟨(k.val / 2) % t, Nat.mod_lt _ ht⟩
  else
    ⟨((k.val - (2 * t + 1)) / 2) % t, Nat.mod_lt _ ht⟩

def emb (t : ℕ) (b : Fin 4) (r : Fin t) : Fin (4 * t + 1) :=
  if b = 0 then ⟨2 * r.val, by omega⟩
  else if b = 1 then ⟨2 * t + 1 + 2 * r.val, by omega⟩
  else if b = 2 then ⟨2 * r.val + 1, by omega⟩
  else ⟨2 * t + 2 + 2 * r.val, by omega⟩

lemma blk_eq_0_iff (t : ℕ) (k : Fin (4 * t + 1)) :
    blk t k = 0 ↔ k.val ≤ 2 * t ∧ k.val % 2 = 0 := by
  unfold blk
  split_ifs <;> simp_all

lemma blk_eq_2_iff (t : ℕ) (k : Fin (4 * t + 1)) :
    blk t k = 2 ↔ k.val ≤ 2 * t ∧ k.val % 2 = 1 := by
  unfold blk
  split_ifs <;> simp_all

lemma blk_eq_1_iff (t : ℕ) (k : Fin (4 * t + 1)) :
    blk t k = 1 ↔ 2 * t < k.val ∧ k.val % 2 = 1 := by
  unfold blk
  split_ifs <;> simp_all

lemma blk_eq_3_iff (t : ℕ) (k : Fin (4 * t + 1)) :
    blk t k = 3 ↔ 2 * t < k.val ∧ k.val % 2 = 0 := by
  unfold blk
  split_ifs <;> simp_all

lemma blk_emb (t : ℕ) (b : Fin 4) (r : Fin t) : blk t (emb t b r) = b := by
  have hr := r.isLt
  fin_cases b <;> dsimp
  · have he : (emb t 0 r).val = 2 * r.val := rfl
    rw [blk_eq_0_iff, he]; omega
  · have he : (emb t 1 r).val = 2 * t + 1 + 2 * r.val := rfl
    rw [blk_eq_1_iff, he]; omega
  · have he : (emb t 2 r).val = 2 * r.val + 1 := rfl
    rw [blk_eq_2_iff, he]; omega
  · have he : (emb t 3 r).val = 2 * t + 2 + 2 * r.val := rfl
    rw [blk_eq_3_iff, he]; omega

lemma idx_emb (t : ℕ) (ht : 0 < t) (b : Fin 4) (r : Fin t) :
    idx t ht (emb t b r) = r := by
  have hr := r.isLt
  fin_cases b <;> dsimp <;> ext
  · have he : (emb t 0 r).val = 2 * r.val := rfl
    have h1 : 2 * r.val ≤ 2 * t := by omega
    simp only [idx, he, h1, ↓reduceIte]
    have h2 : 2 * r.val / 2 = r.val := by omega
    rw [h2, Nat.mod_eq_of_lt hr]
  · have he : (emb t 1 r).val = 2 * t + 1 + 2 * r.val := rfl
    have h1 : ¬ (2 * t + 1 + 2 * r.val ≤ 2 * t) := by omega
    simp only [idx, he, h1, ↓reduceIte]
    have h2 : (2 * t + 1 + 2 * r.val - (2 * t + 1)) / 2 = r.val := by omega
    rw [h2, Nat.mod_eq_of_lt hr]
  · have he : (emb t 2 r).val = 2 * r.val + 1 := rfl
    have h1 : 2 * r.val + 1 ≤ 2 * t := by omega
    simp only [idx, he, h1, ↓reduceIte]
    have h2 : (2 * r.val + 1) / 2 = r.val := by omega
    rw [h2, Nat.mod_eq_of_lt hr]
  · have he : (emb t 3 r).val = 2 * t + 2 + 2 * r.val := rfl
    have h1 : ¬ (2 * t + 2 + 2 * r.val ≤ 2 * t) := by omega
    simp only [idx, he, h1, ↓reduceIte]
    have h2 : (2 * t + 2 + 2 * r.val - (2 * t + 1)) / 2 = r.val := by omega
    rw [h2, Nat.mod_eq_of_lt hr]

lemma blk_0_idx_eq {t : ℕ} {ht : 0 < t} {k : Fin (4 * t + 1)} {r : Fin t}
    (hb : blk t k = 0) (hi : idx t ht k = r) :
    k.val = 2 * r.val ∨ (r.val = 0 ∧ k.val = 2 * t) := by
  rw [blk_eq_0_iff] at hb
  have hr := r.isLt
  have hval : (k.val / 2) % t = r.val := by
    have := congrArg Fin.val hi
    simpa [idx, hb.1] using this
  by_cases hlt : k.val / 2 < t
  · rw [Nat.mod_eq_of_lt hlt] at hval
    left; omega
  · have heq : k.val / 2 = t := by omega
    rw [heq, Nat.mod_self] at hval
    right; omega

lemma blk_2_idx_eq {t : ℕ} {ht : 0 < t} {k : Fin (4 * t + 1)} {r : Fin t}
    (hb : blk t k = 2) (hi : idx t ht k = r) :
    k.val = 2 * r.val + 1 := by
  rw [blk_eq_2_iff] at hb
  have hval : (k.val / 2) % t = r.val := by
    have := congrArg Fin.val hi
    simpa [idx, hb.1] using this
  have hlt : k.val / 2 < t := by omega
  rw [Nat.mod_eq_of_lt hlt] at hval
  omega

lemma blk_1_idx_eq {t : ℕ} {ht : 0 < t} {k : Fin (4 * t + 1)} {r : Fin t}
    (hb : blk t k = 1) (hi : idx t ht k = r) :
    k.val = 2 * t + 1 + 2 * r.val := by
  rw [blk_eq_1_iff] at hb
  have hk := k.isLt
  have hle : ¬ (k.val ≤ 2 * t) := by omega
  have hval : ((k.val - (2 * t + 1)) / 2) % t = r.val := by
    have := congrArg Fin.val hi
    simpa [idx, hle] using this
  have hlt : (k.val - (2 * t + 1)) / 2 < t := by omega
  rw [Nat.mod_eq_of_lt hlt] at hval
  omega

lemma blk_3_idx_eq {t : ℕ} {ht : 0 < t} {k : Fin (4 * t + 1)} {r : Fin t}
    (hb : blk t k = 3) (hi : idx t ht k = r) :
    k.val = 2 * t + 2 + 2 * r.val := by
  rw [blk_eq_3_iff] at hb
  have hk := k.isLt
  have hle : ¬ (k.val ≤ 2 * t) := by omega
  have hval : ((k.val - (2 * t + 1)) / 2) % t = r.val := by
    have := congrArg Fin.val hi
    simpa [idx, hle] using this
  have hlt : (k.val - (2 * t + 1)) / 2 < t := by omega
  rw [Nat.mod_eq_of_lt hlt] at hval
  omega

def rShift (t : ℕ) (ht : 0 < t) (r : Fin t) : Fin t :=
  ⟨(r.val + 1) % t, Nat.mod_lt _ ht⟩

def connL (t : ℕ) (ht : 0 < t) (x : Fin (4 * t + 1)) (c : Fin 4) (r : Fin t) : Prop :=
  blk t x = c + 2 ∨
  (blk t x = c ∧ idx t ht x = r) ∨
  (blk t x = c + 3 ∧ idx t ht x = rShift t ht r)

def connR (t : ℕ) (ht : 0 < t) (y : Fin (4 * t + 1)) (c : Fin 4) (r : Fin t) : Prop :=
  blk t y = c ∨
  (blk t y = c + 1 ∧ idx t ht y = r)

lemma cycAdj_step_iff_aux {m : ℕ} [NeZero m] (hm : 3 ≤ m) {u v : Fin m} :
    (cycleGraph m).Adj u v ↔ u + 1 = v ∨ v + 1 = u := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  simpa [sub_eq_iff_eq_add, add_comm, eq_comm, or_comm] using
    (cycleGraph_adj (n := k) (u := u) (v := v))

lemma cycAdj_step_iff {t : ℕ} (ht : 1 ≤ t) {u v : Fin (4 * t + 1)} :
    (cycleGraph (4 * t + 1)).Adj u v ↔ u + 1 = v ∨ v + 1 = u :=
  cycAdj_step_iff_aux (by omega)

lemma cycAdj_iff {t : ℕ} (ht : 1 ≤ t) {u v : Fin (4 * t + 1)} :
    (cycleGraph (4 * t + 1)).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 4 * t ∧ v.val = 0) ∨ (u.val = 0 ∧ v.val = 4 * t) := by
  rw [cycAdj_step_iff ht]
  have hone : (1 : Fin (4 * t + 1)).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have hstep (a b : Fin (4 * t + 1)) :
      a + 1 = b ↔ a.val + 1 = b.val ∨ (a.val = 4 * t ∧ b.val = 0) := by
    have ha := a.isLt
    have hb := b.isLt
    constructor
    · intro h
      have hval : (a.val + 1) % (4 * t + 1) = b.val := by
        have := congrArg Fin.val h
        simpa [Fin.val_add, hone] using this
      by_cases hlt : a.val + 1 < 4 * t + 1
      · left; rw [Nat.mod_eq_of_lt hlt] at hval; exact hval
      · right
        have heq : a.val + 1 = 4 * t + 1 := by omega
        rw [heq, Nat.mod_self] at hval
        omega
    · rintro (h | ⟨ha', hb'⟩)
      · ext; rw [Fin.val_add, hone, Nat.mod_eq_of_lt (by omega)]; exact h
      · ext; rw [Fin.val_add, hone, ha', hb', Nat.mod_self]
  rw [hstep u v, hstep v u]
  tauto

def rootAdj (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)

def G'Adj (t : ℕ) (ht : 0 < t) : V t → V t → Prop
  | .inl a, .inl b => rootAdj a b
  | .inl a, .inr (.inl _) => a = 3
  | .inl a, .inr (.inr (.inl _)) => a = 2
  | .inl a, .inr (.inr (.inr _)) => a = 0 ∨ a = 1
  | .inr (.inl _), .inl a => a = 3
  | .inr (.inl u), .inr (.inl v) => (cycleGraph (4 * t + 1)).Adj u v
  | .inr (.inl _), .inr (.inr (.inl _)) => False
  | .inr (.inl x), .inr (.inr (.inr (c, r))) => connL t ht x c r
  | .inr (.inr (.inl _)), .inl a => a = 2
  | .inr (.inr (.inl _)), .inr (.inl _) => False
  | .inr (.inr (.inl u)), .inr (.inr (.inl v)) => (cycleGraph (4 * t + 1)).Adj u v
  | .inr (.inr (.inl y)), .inr (.inr (.inr (c, r))) => connR t ht y c r
  | .inr (.inr (.inr _)), .inl a => a = 0 ∨ a = 1
  | .inr (.inr (.inr (c, r))), .inr (.inl x) => connL t ht x c r
  | .inr (.inr (.inr (c, r))), .inr (.inr (.inl y)) => connR t ht y c r
  | .inr (.inr (.inr _)), .inr (.inr (.inr _)) => False

def G' (t : ℕ) (ht : 0 < t) : SimpleGraph (V t) where
  Adj := G'Adj t ht
  symm := ⟨by
    intro u v h
    rcases u with a | x | y | ⟨c, r⟩ <;> rcases v with b | x' | y' | ⟨c', r'⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [G'Adj, rootAdj]
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h.symm
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h.symm
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    intro u h
    rcases u with a | x | y | ⟨c, r⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact absurd (h1.symm.trans h2) (by decide)
    · exact (cycleGraph (4 * t + 1)).irrefl h
    · exact (cycleGraph (4 * t + 1)).irrefl h
    · exact h⟩

/- ### Section B: G' is not 4-colorable -/

lemma odd_cycle_hits_other_three {t : ℕ} (ht : 1 ≤ t)
    (f : Fin (4 * t + 1) → Fin 4)
    (hf : ∀ u v, (cycleGraph (4 * t + 1)).Adj u v → f u ≠ f v)
    (cBad : Fin 4) (hBad : ∀ u, f u ≠ cBad)
    (c : Fin 4) (hc : c ≠ cBad) :
    ∃ u : Fin (4 * t + 1), f u = c := by
  classical
  let S : Finset (Fin 4) := Finset.univ.image f
  have hsub : S ⊆ Finset.univ.erase cBad := by
    intro a ha
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_erase.mpr ⟨hBad u, Finset.mem_univ _⟩
  let D : (cycleGraph (4 * t + 1)).Coloring S := Coloring.mk
    (fun u => ⟨f u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩)
    (fun {u v} hadj h => hf u v hadj (congrArg Subtype.val h))
  have hle : (cycleGraph (4 * t + 1)).chromaticNumber ≤ S.card := by
    simpa [Fintype.card_coe] using D.colorable.chromaticNumber_le
  rw [chromaticNumber_cycleGraph_of_odd (4 * t + 1) (by omega) ⟨2 * t, by ring⟩] at hle
  have hcard3 : 3 ≤ S.card := by exact_mod_cast hle
  have herase : (Finset.univ.erase cBad).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ cBad), Finset.card_univ, Fintype.card_fin]
  have hEq : S = Finset.univ.erase cBad :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : c ∈ S := by
    rw [hEq]
    exact Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
  exact ⟨u, hu⟩

lemma four_color_split : ∀ c0 c1 c2 c3 : Fin 4, c0 ≠ c1 → c2 ≠ c3 →
    ∃ β δ : Fin 4, β ≠ δ ∧ β ≠ c0 ∧ β ≠ c1 ∧ β ≠ c3 ∧ δ ≠ c0 ∧ δ ≠ c1 ∧ δ ≠ c2 := by
  decide

lemma hit_witness {t : ℕ} (ht : 0 < t) (x y : Fin (4 * t + 1)) :
    ∃ c : Fin 4, ∃ r : Fin t, connL t ht x c r ∧ connR t ht y c r := by
  obtain ⟨bx, hbx⟩ : ∃ b, blk t x = b := ⟨_, rfl⟩
  obtain ⟨by_, hby⟩ : ∃ b, blk t y = b := ⟨_, rfl⟩
  obtain ⟨d, hd_eq⟩ : ∃ d, by_ - bx = d := ⟨_, rfl⟩
  have hd : by_ = bx + d := by rw [← hd_eq]; abel
  fin_cases d <;> dsimp at hd
  · refine ⟨bx, idx t ht x, ?_, ?_⟩
    · exact Or.inr (Or.inl ⟨hbx, rfl⟩)
    · exact Or.inl (by rw [hby, hd]; simp)
  · let r : Fin t := ⟨((idx t ht x).val + t - 1) % t, Nat.mod_lt _ ht⟩
    refine ⟨by_, r, ?_, Or.inl hby⟩
    refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · rw [hbx, hd]
      have : ∀ b : Fin 4, b = b + 1 + 3 := by decide
      exact this bx
    · ext
      have hx := (idx t ht x).isLt
      simp only [rShift, r]
      have h1 : (((idx t ht x).val + t - 1) % t + 1) % t =
          (((idx t ht x).val + t - 1) + 1) % t := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : (idx t ht x).val + t - 1 + 1 = (idx t ht x).val + t := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · refine ⟨by_, ⟨0, ht⟩, Or.inl ?_, Or.inl hby⟩
    rw [hbx, hd]
    have : ∀ b : Fin 4, b = b + 2 + 2 := by decide
    exact this bx
  · refine ⟨bx + 2, idx t ht y, Or.inl ?_, Or.inr ⟨?_, rfl⟩⟩
    · rw [hbx]
      have : ∀ b : Fin 4, b = b + 2 + 2 := by decide
      exact this bx
    · rw [hby, hd]
      have : ∀ b : Fin 4, b + 3 = b + 2 + 1 := by decide
      exact this bx

lemma not_colorable_G' {t : ℕ} (ht : 1 ≤ t) :
    ¬ (G' t (by omega)).Colorable 4 := by
  have ht0 : 0 < t := by omega
  rintro ⟨Φ⟩
  have h01 : Φ (root 0) ≠ Φ (root 1) :=
    Φ.valid (show (G' t ht0).Adj (root 0) (root 1) by simp [G', G'Adj, rootAdj])
  have h23 : Φ (root 2) ≠ Φ (root 3) :=
    Φ.valid (show (G' t ht0).Adj (root 2) (root 3) by simp [G', G'Adj, rootAdj])
  obtain ⟨β, δ, hβδ, hβ0, hβ1, hβ3, hδ0, hδ1, hδ2⟩ :=
    four_color_split (Φ (root 0)) (Φ (root 1)) (Φ (root 2)) (Φ (root 3)) h01 h23
  obtain ⟨x, hx⟩ := odd_cycle_hits_other_three ht
    (fun u => Φ (left u))
    (fun u v hadj => Φ.valid hadj)
    (Φ (root 3))
    (fun u => (Φ.valid (show (G' t ht0).Adj (root 3) (left u) by simp [G', G'Adj])).symm)
    β hβ3
  obtain ⟨y, hy⟩ := odd_cycle_hits_other_three ht
    (fun v => Φ (right v))
    (fun u v hadj => Φ.valid hadj)
    (Φ (root 2))
    (fun v => (Φ.valid (show (G' t ht0).Adj (root 2) (right v) by simp [G', G'Adj])).symm)
    δ hδ2
  obtain ⟨c, r, hL, hR⟩ := hit_witness ht0 x y
  have hw0 : Φ (mid c r) ≠ Φ (root 0) :=
    (Φ.valid (show (G' t ht0).Adj (root 0) (mid c r) by simp [G', G'Adj])).symm
  have hw1 : Φ (mid c r) ≠ Φ (root 1) :=
    (Φ.valid (show (G' t ht0).Adj (root 1) (mid c r) by simp [G', G'Adj])).symm
  have hwL : Φ (mid c r) ≠ β := by
    rw [← hx]
    exact (Φ.valid (show (G' t ht0).Adj (left x) (mid c r) from hL)).symm
  have hwR : Φ (mid c r) ≠ δ := by
    rw [← hy]
    exact (Φ.valid (show (G' t ht0).Adj (right y) (mid c r) from hR)).symm
  have ha0 := (Φ (root 0)).isLt
  have ha1 := (Φ (root 1)).isLt
  have hbl := β.isLt
  have hdl := δ.isLt
  have hwl := (Φ (mid c r)).isLt
  have h01' := Fin.val_ne_of_ne h01
  have hβδ' := Fin.val_ne_of_ne hβδ
  have hβ0' := Fin.val_ne_of_ne hβ0
  have hβ1' := Fin.val_ne_of_ne hβ1
  have hδ0' := Fin.val_ne_of_ne hδ0
  have hδ1' := Fin.val_ne_of_ne hδ1
  have hw0' := Fin.val_ne_of_ne hw0
  have hw1' := Fin.val_ne_of_ne hw1
  have hwL' := Fin.val_ne_of_ne hwL
  have hwR' := Fin.val_ne_of_ne hwR
  omega

/- ### Section C: Cycle coloring primitives and edge-deletion 4-colorings -/

def spikeA {t : ℕ} (s : Fin 4) (z k : Fin (4 * t + 1)) : Fin 4 :=
  if k = z then s
  else if k < z then (if k.val % 2 = 0 then 1 else 0)
  else (if k.val % 2 = 1 then 1 else 0)

def spikeB {t : ℕ} (s : Fin 4) (z k : Fin (4 * t + 1)) : Fin 4 :=
  if k = z then s
  else if k < z then (if k.val % 2 = 1 then 1 else 0)
  else (if k.val % 2 = 0 then 1 else 0)

def cutCycle {t : ℕ} (z k : Fin (4 * t + 1)) : Fin 4 :=
  if k ≤ z then (if k.val % 2 = 0 then 1 else 0)
  else (if k.val % 2 = 1 then 1 else 0)

lemma spikeA_mem {t : ℕ} (s : Fin 4) (z k : Fin (4 * t + 1)) :
    spikeA s z k = 0 ∨ spikeA s z k = 1 ∨ spikeA s z k = s := by
  unfold spikeA; split_ifs <;> simp

lemma spikeB_mem {t : ℕ} (s : Fin 4) (z k : Fin (4 * t + 1)) :
    spikeB s z k = 0 ∨ spikeB s z k = 1 ∨ spikeB s z k = s := by
  unfold spikeB; split_ifs <;> simp

lemma spikeA_eq_s_iff {t : ℕ} {s : Fin 4} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (z k : Fin (4 * t + 1)) :
    spikeA s z k = s ↔ k = z := by
  unfold spikeA
  split_ifs with h1 h2 h3 h4
  · simp [h1]
  · simp [h1, hs1.symm]
  · simp [h1, hs0.symm]
  · simp [h1, hs1.symm]
  · simp [h1, hs0.symm]

lemma spikeB_eq_s_iff {t : ℕ} {s : Fin 4} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (z k : Fin (4 * t + 1)) :
    spikeB s z k = s ↔ k = z := by
  unfold spikeB
  split_ifs with h1 h2 h3 h4
  · simp [h1]
  · simp [h1, hs1.symm]
  · simp [h1, hs0.symm]
  · simp [h1, hs1.symm]
  · simp [h1, hs0.symm]

lemma spikeA_proper {t : ℕ} (ht : 1 ≤ t) {s : Fin 4} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (z : Fin (4 * t + 1)) {u v : Fin (4 * t + 1)}
    (hadj : (cycleGraph (4 * t + 1)).Adj u v) :
    spikeA s z u ≠ spikeA s z v := by
  have hne : u ≠ v := hadj.ne
  rw [cycAdj_iff ht] at hadj
  have hu := u.isLt; have hv := v.isLt; have hz := z.isLt
  unfold spikeA
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 <;>
    first
    | exact absurd (h1.trans h2.symm) hne
    | exact hs0
    | exact hs1
    | exact hs0.symm
    | exact hs1.symm
    | (intro hc; exact absurd hc (by decide))
    | (exfalso
       have hlt : ∀ a b : Fin (4 * t + 1), a < b ↔ a.val < b.val := fun _ _ => Iff.rfl
       simp only [Fin.ext_iff, hlt] at *
       omega)

lemma spikeB_proper {t : ℕ} (ht : 1 ≤ t) {s : Fin 4} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (z : Fin (4 * t + 1)) {u v : Fin (4 * t + 1)}
    (hadj : (cycleGraph (4 * t + 1)).Adj u v) :
    spikeB s z u ≠ spikeB s z v := by
  have hne : u ≠ v := hadj.ne
  rw [cycAdj_iff ht] at hadj
  have hu := u.isLt; have hv := v.isLt; have hz := z.isLt
  unfold spikeB
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 <;>
    first
    | exact absurd (h1.trans h2.symm) hne
    | exact hs0
    | exact hs1
    | exact hs0.symm
    | exact hs1.symm
    | (intro hc; exact absurd hc (by decide))
    | (exfalso
       have hlt : ∀ a b : Fin (4 * t + 1), a < b ↔ a.val < b.val := fun _ _ => Iff.rfl
       simp only [Fin.ext_iff, hlt] at *
       omega)

lemma cutCycle_mem {t : ℕ} (z k : Fin (4 * t + 1)) :
    cutCycle z k = 0 ∨ cutCycle z k = 1 := by
  unfold cutCycle; split_ifs <;> simp

lemma cutCycle_proper {t : ℕ} (ht : 1 ≤ t) (z : Fin (4 * t + 1))
    {u v : Fin (4 * t + 1)}
    (hadj : (cycleGraph (4 * t + 1)).Adj u v)
    (hne : s(u, v) ≠ s(z, z + 1)) :
    cutCycle z u ≠ cutCycle z v := by
  have hu := u.isLt; have hv := v.isLt; have hz := z.isLt
  have hone : (1 : Fin (4 * t + 1)).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have hz1 : (z + 1).val = if z.val = 4 * t then 0 else z.val + 1 := by
    rw [Fin.val_add, hone]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hne' : ¬ (u.val = z.val ∧ v.val = (z + 1).val) ∧
      ¬ (u.val = (z + 1).val ∧ v.val = z.val) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact hne (Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩))
    · rintro ⟨h1, h2⟩
      exact hne (Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩))
  rw [cycAdj_iff ht] at hadj
  unfold cutCycle
  split_ifs <;>
    first
    | (intro hc; exact absurd hc (by decide))
    | (exfalso
       have hle : ∀ a b : Fin (4 * t + 1), a ≤ b ↔ a.val ≤ b.val := fun _ _ => Iff.rfl
       simp only [hle] at *
       split_ifs at hz1 <;> omega)

lemma recolorZero_proper {t : ℕ} {s : Fin 4}
    {z : Fin (4 * t + 1)} {f0 : Fin (4 * t + 1) → Fin 4}
    {P : Fin (4 * t + 1) → Prop} [DecidablePred P]
    (hf0_adj : ∀ u v, (cycleGraph (4 * t + 1)).Adj u v → f0 u ≠ f0 v)
    (hf0_mem : ∀ k, f0 k = 0 ∨ f0 k = 1 ∨ f0 k = s)
    (hf0_eq : ∀ k, f0 k = s ↔ k = z)
    (hP0 : ∀ k, P k → k ≠ z → f0 k = 0)
    (hPadj : ∀ k, P k → k ≠ z → ¬ (cycleGraph (4 * t + 1)).Adj k z) :
    let f : Fin (4 * t + 1) → Fin 4 := fun k => if P k then s else f0 k
    (∀ u v, (cycleGraph (4 * t + 1)).Adj u v → f u ≠ f v) ∧
    (∀ k, f k = 0 ∨ f k = 1 ∨ f k = s) ∧
    (∀ k, f k = s ↔ P k ∨ k = z) := by
  intro f
  have hmem : ∀ k, f k = 0 ∨ f k = 1 ∨ f k = s := by
    intro k
    dsimp [f]
    split_ifs
    · exact Or.inr (Or.inr rfl)
    · exact hf0_mem k
  have heq : ∀ k, f k = s ↔ P k ∨ k = z := by
    intro k
    dsimp [f]
    by_cases hPk : P k
    · simp [hPk]
    · simp [hPk, hf0_eq k]
  refine ⟨?_, hmem, heq⟩
  intro u v hadj
  by_cases hu : P u ∨ u = z
  · by_cases hv : P v ∨ v = z
    · exfalso
      rcases hu with hPu | rfl
      · rcases hv with hPv | rfl
        · by_cases huz : u = z
          · rcases huz with rfl
            exact hPadj v hPv hadj.ne.symm hadj.symm
          · by_cases hvz : v = z
            · rcases hvz with rfl
              exact hPadj u hPu huz hadj
            · exact hf0_adj u v hadj ((hP0 u hPu huz).trans (hP0 v hPv hvz).symm)
        · exact hPadj u hPu hadj.ne hadj
      · rcases hv with hPv | hvz
        · exact hPadj v hPv hadj.ne.symm hadj.symm
        · exact hadj.ne hvz.symm
    · rw [(heq u).mpr hu]
      exact fun h => hv ((heq v).mp h.symm)
  · by_cases hv : P v ∨ v = z
    · rw [(heq v).mpr hv]
      exact fun h => hu ((heq u).mp h)
    · have hPu : ¬ P u := fun h => hu (Or.inl h)
      have hPv : ¬ P v := fun h => hv (Or.inl h)
      simpa [f, hPu, hPv] using hf0_adj u v hadj

/- ### Helper to verify G' - {e} colorability on directed edge classes -/

lemma colorable_deleteEdges_of_classes {t : ℕ} {ht : 0 < t} {e : Sym2 (V t)}
    (f : V t → Fin 4)
    (hR : ∀ a b, rootAdj a b → s(root a, root b) ≠ e → f (root a) ≠ f (root b))
    (hCL : ∀ u v, (cycleGraph (4 * t + 1)).Adj u v →
      s(left u, left v) ≠ e → f (left u) ≠ f (left v))
    (hCR : ∀ u v, (cycleGraph (4 * t + 1)).Adj u v →
      s(right u, right v) ≠ e → f (right u) ≠ f (right v))
    (hCapL : ∀ x, s(root 3, left x) ≠ e → f (root 3) ≠ f (left x))
    (hCapR : ∀ y, s(root 2, right y) ≠ e → f (root 2) ≠ f (right y))
    (hCapW0 : ∀ c r, s(root 0, mid c r) ≠ e → f (root 0) ≠ f (mid c r))
    (hCapW1 : ∀ c r, s(root 1, mid c r) ≠ e → f (root 1) ≠ f (mid c r))
    (hConnL : ∀ x c r, connL t ht x c r → s(left x, mid c r) ≠ e →
      f (left x) ≠ f (mid c r))
    (hConnR : ∀ y c r, connR t ht y c r → s(right y, mid c r) ≠ e →
      f (right y) ≠ f (mid c r)) :
    ((G' t ht).deleteEdges {e}).Colorable 4 := by
  refine ⟨Coloring.mk f (fun {u v} h => ?_)⟩
  obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp h
  have hne' : s(u, v) ≠ e := by simpa using hne
  rcases u with a | x | y | ⟨c, r⟩ <;> rcases v with b | x' | y' | ⟨c', r'⟩
  · exact hR a b hadj hne'
  · rcases (show a = 3 from hadj) with rfl
    exact hCapL x' hne'
  · rcases (show a = 2 from hadj) with rfl
    exact hCapR y' hne'
  · rcases (show a = 0 ∨ a = 1 from hadj) with rfl | rfl
    · exact hCapW0 c' r' hne'
    · exact hCapW1 c' r' hne'
  · rcases (show b = 3 from hadj) with rfl
    exact (hCapL x (by rwa [Sym2.eq_swap])).symm
  · exact hCL x x' hadj hne'
  · exact False.elim hadj
  · exact hConnL x c' r' hadj hne'
  · rcases (show b = 2 from hadj) with rfl
    exact (hCapR y (by rwa [Sym2.eq_swap])).symm
  · exact False.elim hadj
  · exact hCR y y' hadj hne'
  · exact hConnR y c' r' hadj hne'
  · rcases (show b = 0 ∨ b = 1 from hadj) with rfl | rfl
    · exact (hCapW0 c r (by rwa [Sym2.eq_swap])).symm
    · exact (hCapW1 c r (by rwa [Sym2.eq_swap])).symm
  · exact (hConnL x' c r hadj (by rwa [Sym2.eq_swap])).symm
  · exact (hConnR y' c r hadj (by rwa [Sym2.eq_swap])).symm
  · exact False.elim hadj

/- ### Section C.2: Five immediate edge classes -/

lemma color_del_root23 {t : ℕ} (ht : 1 ≤ t) :
    ((G' t (by omega)).deleteEdges {s(root 2, root 3)}).Colorable 4 := by
  let z0 : Fin (4 * t + 1) := ⟨0, by omega⟩
  let f : V t → Fin 4
    | .inl 0 => 0
    | .inl 1 => 1
    | .inl 2 => 3
    | .inl 3 => 3
    | .inr (.inl k) => spikeA 2 z0 k
    | .inr (.inr (.inl k)) => spikeA 2 z0 k
    | .inr (.inr (.inr _)) => 3
  apply colorable_deleteEdges_of_classes f
  · intro a b hab hne
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp [f]; decide
    · dsimp [f]; decide
    · exact absurd rfl hne
    · exact absurd Sym2.eq_swap hne
  · intro u v hadj _
    exact spikeA_proper ht (by decide) (by decide) z0 hadj
  · intro u v hadj _
    exact spikeA_proper ht (by decide) (by decide) z0 hadj
  · intro x _
    rcases spikeA_mem 2 z0 x with h | h | h <;> simp [f, h]
  · intro y _
    rcases spikeA_mem 2 z0 y with h | h | h <;> simp [f, h]
  · intro c r _; dsimp [f]; decide
  · intro c r _; dsimp [f]; decide
  · intro x c r _ _
    rcases spikeA_mem 2 z0 x with h | h | h <;> simp [f, h]
  · intro y c r _ _
    rcases spikeA_mem 2 z0 y with h | h | h <;> simp [f, h]

lemma color_del_capL {t : ℕ} (ht : 1 ≤ t) (xStar : Fin (4 * t + 1)) :
    ((G' t (by omega)).deleteEdges {s(root 3, left xStar)}).Colorable 4 := by
  let z0 : Fin (4 * t + 1) := ⟨0, by omega⟩
  let f : V t → Fin 4
    | .inl a => a
    | .inr (.inl k) => spikeA 3 xStar k
    | .inr (.inr (.inl k)) => spikeA 3 z0 k
    | .inr (.inr (.inr _)) => 2
  apply colorable_deleteEdges_of_classes f
  · intro a b hab _
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp [f]; decide)
  · intro u v hadj _
    exact spikeA_proper ht (by decide) (by decide) xStar hadj
  · intro u v hadj _
    exact spikeA_proper ht (by decide) (by decide) z0 hadj
  · intro x hne heq
    have hx : x = xStar := (spikeA_eq_s_iff (by decide) (by decide) xStar x).mp heq.symm
    exact hne (by subst hx; rfl)
  · intro y _
    rcases spikeA_mem 3 z0 y with h | h | h <;> simp [f, h]
  · intro c r _; dsimp [f]; decide
  · intro c r _; dsimp [f]; decide
  · intro x c r _ _
    rcases spikeA_mem 3 xStar x with h | h | h <;> simp [f, h]
  · intro y c r _ _
    rcases spikeA_mem 3 z0 y with h | h | h <;> simp [f, h]

lemma color_del_capR {t : ℕ} (ht : 1 ≤ t) (yStar : Fin (4 * t + 1)) :
    ((G' t (by omega)).deleteEdges {s(root 2, right yStar)}).Colorable 4 := by
  let z0 : Fin (4 * t + 1) := ⟨0, by omega⟩
  let f : V t → Fin 4
    | .inl a => a
    | .inr (.inl k) => spikeA 2 z0 k
    | .inr (.inr (.inl k)) => spikeA 2 yStar k
    | .inr (.inr (.inr _)) => 3
  apply colorable_deleteEdges_of_classes f
  · intro a b hab _
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp [f]; decide)
  · intro u v hadj _
    exact spikeA_proper ht (by decide) (by decide) z0 hadj
  · intro u v hadj _
    exact spikeA_proper ht (by decide) (by decide) yStar hadj
  · intro x _
    rcases spikeA_mem 2 z0 x with h | h | h <;> simp [f, h]
  · intro y hne heq
    have hy : y = yStar := (spikeA_eq_s_iff (by decide) (by decide) yStar y).mp heq.symm
    exact hne (by subst hy; rfl)
  · intro c r _; dsimp [f]; decide
  · intro c r _; dsimp [f]; decide
  · intro x c r _ _
    rcases spikeA_mem 2 z0 x with h | h | h <;> simp [f, h]
  · intro y c r _ _
    rcases spikeA_mem 2 yStar y with h | h | h <;> simp [f, h]

lemma color_del_cycleL {t : ℕ} (ht : 1 ≤ t) {u v : Fin (4 * t + 1)}
    (hadj : (cycleGraph (4 * t + 1)).Adj u v) :
    ((G' t (by omega)).deleteEdges {s(left u, left v)}).Colorable 4 := by
  have hstep : ∃ z : Fin (4 * t + 1), s(u, v) = s(z, z + 1) := by
    rcases (cycAdj_step_iff ht).mp hadj with rfl | rfl
    · exact ⟨u, rfl⟩
    · exact ⟨v, Sym2.eq_swap⟩
  obtain ⟨z, hz⟩ := hstep
  have hE : s(left (t := t) u, left v) = s(left z, left (z + 1)) := by
    simpa [Sym2.map_mk] using congrArg (Sym2.map left) hz
  rw [hE]
  let z0 : Fin (4 * t + 1) := ⟨0, by omega⟩
  let f : V t → Fin 4
    | .inl a => a
    | .inr (.inl k) => cutCycle z k
    | .inr (.inr (.inl k)) => spikeA 3 z0 k
    | .inr (.inr (.inr _)) => 2
  apply colorable_deleteEdges_of_classes f
  · intro a b hab _
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp [f]; decide)
  · intro a b hab hne
    apply cutCycle_proper ht z hab
    intro he
    exact hne (by simpa [Sym2.map_mk] using congrArg (Sym2.map left) he)
  · intro a b hab _
    exact spikeA_proper ht (by decide) (by decide) z0 hab
  · intro x _
    rcases cutCycle_mem z x with h | h <;> simp [f, h]
  · intro y _
    rcases spikeA_mem 3 z0 y with h | h | h <;> simp [f, h]
  · intro c r _; dsimp [f]; decide
  · intro c r _; dsimp [f]; decide
  · intro x c r _ _
    rcases cutCycle_mem z x with h | h <;> simp [f, h]
  · intro y c r _ _
    rcases spikeA_mem 3 z0 y with h | h | h <;> simp [f, h]

lemma color_del_cycleR {t : ℕ} (ht : 1 ≤ t) {u v : Fin (4 * t + 1)}
    (hadj : (cycleGraph (4 * t + 1)).Adj u v) :
    ((G' t (by omega)).deleteEdges {s(right u, right v)}).Colorable 4 := by
  have hstep : ∃ z : Fin (4 * t + 1), s(u, v) = s(z, z + 1) := by
    rcases (cycAdj_step_iff ht).mp hadj with rfl | rfl
    · exact ⟨u, rfl⟩
    · exact ⟨v, Sym2.eq_swap⟩
  obtain ⟨z, hz⟩ := hstep
  have hE : s(right (t := t) u, right v) = s(right z, right (z + 1)) := by
    simpa [Sym2.map_mk] using congrArg (Sym2.map right) hz
  rw [hE]
  let z0 : Fin (4 * t + 1) := ⟨0, by omega⟩
  let f : V t → Fin 4
    | .inl a => a
    | .inr (.inl k) => spikeA 2 z0 k
    | .inr (.inr (.inl k)) => cutCycle z k
    | .inr (.inr (.inr _)) => 3
  apply colorable_deleteEdges_of_classes f
  · intro a b hab _
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp [f]; decide)
  · intro a b hab _
    exact spikeA_proper ht (by decide) (by decide) z0 hab
  · intro a b hab hne
    apply cutCycle_proper ht z hab
    intro he
    exact hne (by simpa [Sym2.map_mk] using congrArg (Sym2.map right) he)
  · intro x _
    rcases spikeA_mem 2 z0 x with h | h | h <;> simp [f, h]
  · intro y _
    rcases cutCycle_mem z y with h | h <;> simp [f, h]
  · intro c r _; dsimp [f]; decide
  · intro c r _; dsimp [f]; decide
  · intro x c r _ _
    rcases spikeA_mem 2 z0 x with h | h | h <;> simp [f, h]
  · intro y c r _ _
    rcases cutCycle_mem z y with h | h <;> simp [f, h]

/- ### Section C.3: Master lemma and dispatch for connL and connR -/

lemma spike_pair_coloring_L {t : ℕ} (ht : 1 ≤ t)
    (xStar yStar : Fin (4 * t + 1)) (cStar : Fin 4) (rStar : Fin t)
    (huniq : ∀ c r, connL t (by omega) xStar c r → connR t (by omega) yStar c r →
      c = cStar ∧ r = rStar) :
    ((G' t (by omega)).deleteEdges {s(left xStar, mid cStar rStar)}).Colorable 4 := by
  classical
  have ht0 : 0 < t := by omega
  let f : V t → Fin 4
    | .inl a => a
    | .inr (.inl k) => spikeA 2 xStar k
    | .inr (.inr (.inl k)) => spikeA 3 yStar k
    | .inr (.inr (.inr (c, r))) =>
        if connL t ht0 xStar c r ∧ (c, r) ≠ (cStar, rStar) then 3 else 2
  apply colorable_deleteEdges_of_classes f
  · intro a b hab _
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp [f]; decide)
  · intro u v hadj _
    exact spikeA_proper ht (by decide) (by decide) xStar hadj
  · intro u v hadj _
    exact spikeA_proper ht (by decide) (by decide) yStar hadj
  · intro x _
    rcases spikeA_mem 2 xStar x with h | h | h <;> simp [f, h]
  · intro y _
    rcases spikeA_mem 3 yStar y with h | h | h <;> simp [f, h]
  · intro c r _
    dsimp [f]; split_ifs <;> decide
  · intro c r _
    dsimp [f]; split_ifs <;> decide
  · intro x c r hconn hne heq
    dsimp [f] at heq
    split_ifs at heq with hcond
    · rcases spikeA_mem 2 xStar x with h | h | h <;> simp [h] at heq
    · have hx : x = xStar := (spikeA_eq_s_iff (by decide) (by decide) xStar x).mp heq
      subst hx
      have hcr : (c, r) = (cStar, rStar) := by
        by_contra hne_cr
        exact hcond ⟨hconn, hne_cr⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcr
      exact hne rfl
  · intro y c r hconn _ heq
    dsimp [f] at heq
    split_ifs at heq with hcond
    · have hy : y = yStar := (spikeA_eq_s_iff (by decide) (by decide) yStar y).mp heq
      subst hy
      obtain ⟨hc, hr⟩ := huniq c r hcond.1 hconn
      exact hcond.2 (Prod.ext hc hr)
    · rcases spikeA_mem 3 yStar y with h | h | h <;> simp [h] at heq

lemma spike_pair_coloring_R {t : ℕ} (ht : 1 ≤ t)
    (xStar yStar : Fin (4 * t + 1)) (cStar : Fin 4) (rStar : Fin t)
    (huniq : ∀ c r, connL t (by omega) xStar c r → connR t (by omega) yStar c r →
      c = cStar ∧ r = rStar) :
    ((G' t (by omega)).deleteEdges {s(right yStar, mid cStar rStar)}).Colorable 4 := by
  classical
  have ht0 : 0 < t := by omega
  let f : V t → Fin 4
    | .inl a => a
    | .inr (.inl k) => spikeA 2 xStar k
    | .inr (.inr (.inl k)) => spikeA 3 yStar k
    | .inr (.inr (.inr (c, r))) =>
        if connR t ht0 yStar c r ∧ (c, r) ≠ (cStar, rStar) then 2 else 3
  apply colorable_deleteEdges_of_classes f
  · intro a b hab _
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp [f]; decide)
  · intro u v hadj _
    exact spikeA_proper ht (by decide) (by decide) xStar hadj
  · intro u v hadj _
    exact spikeA_proper ht (by decide) (by decide) yStar hadj
  · intro x _
    rcases spikeA_mem 2 xStar x with h | h | h <;> simp [f, h]
  · intro y _
    rcases spikeA_mem 3 yStar y with h | h | h <;> simp [f, h]
  · intro c r _
    dsimp [f]; split_ifs <;> decide
  · intro c r _
    dsimp [f]; split_ifs <;> decide
  · intro x c r hconn _ heq
    dsimp [f] at heq
    split_ifs at heq with hcond
    · have hx : x = xStar := (spikeA_eq_s_iff (by decide) (by decide) xStar x).mp heq
      subst hx
      obtain ⟨hc, hr⟩ := huniq c r hconn hcond.1
      exact hcond.2 (Prod.ext hc hr)
    · rcases spikeA_mem 2 xStar x with h | h | h <;> simp [h] at heq
  · intro y c r hconn hne heq
    dsimp [f] at heq
    split_ifs at heq with hcond
    · rcases spikeA_mem 3 yStar y with h | h | h <;> simp [h] at heq
    · have hy : y = yStar := (spikeA_eq_s_iff (by decide) (by decide) yStar y).mp heq
      subst hy
      have hcr : (c, r) = (cStar, rStar) := by
        by_contra hne_cr
        exact hcond ⟨hconn, hne_cr⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcr
      exact hne rfl

lemma uniq_case_a {t : ℕ} (ht : 0 < t)
    {xStar yStar : Fin (4 * t + 1)} {cStar : Fin 4} {rStar : Fin t}
    (hx : blk t xStar = cStar + 2)
    (hyb : blk t yStar = cStar + 1) (hyi : idx t ht yStar = rStar)
    {c : Fin 4} {r : Fin t}
    (hL : connL t ht xStar c r) (hR : connR t ht yStar c r) :
    c = cStar ∧ r = rStar := by
  unfold connL at hL
  unfold connR at hR
  rw [hx] at hL
  rw [hyb, hyi] at hR
  have hL' : cStar + 2 = c + 2 ∨ cStar + 2 = c ∨ cStar + 2 = c + 3 := by
    rcases hL with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases hR with hc | ⟨hc, hr⟩
  · exfalso
    exact (show ∀ a b : Fin 4,
      (a + 2 = b + 2 ∨ a + 2 = b ∨ a + 2 = b + 3) → a + 1 = b → False by decide) cStar c hL' hc
  · have hc' : c = cStar :=
      (show ∀ a b : Fin 4, a + 1 = b + 1 → b = a by decide) cStar c hc
    exact ⟨hc', hr.symm⟩

lemma uniq_case_b {t : ℕ} (ht : 0 < t)
    {xStar yStar : Fin (4 * t + 1)} {cStar : Fin 4} {rStar : Fin t}
    (hxb : blk t xStar = cStar) (hxi : idx t ht xStar = rStar)
    (hyb : blk t yStar = cStar)
    {c : Fin 4} {r : Fin t}
    (hL : connL t ht xStar c r) (hR : connR t ht yStar c r) :
    c = cStar ∧ r = rStar := by
  unfold connL at hL
  unfold connR at hR
  rw [hxb, hxi] at hL
  rw [hyb] at hR
  have hL' : cStar = c + 2 ∨ cStar = c ∨ cStar = c + 3 := by
    rcases hL with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hR' : cStar = c ∨ cStar = c + 1 := by
    rcases hR with h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hc : c = cStar :=
    (show ∀ a b : Fin 4,
      (a = b + 2 ∨ a = b ∨ a = b + 3) → (a = b ∨ a = b + 1) → b = a by decide) cStar c hL' hR'
  subst hc
  refine ⟨rfl, ?_⟩
  rcases hL with h | ⟨_, hr⟩ | ⟨h, _⟩
  · exact absurd h ((show ∀ a : Fin 4, a ≠ a + 2 by decide) c)
  · exact hr.symm
  · exact absurd h ((show ∀ a : Fin 4, a ≠ a + 3 by decide) c)

lemma uniq_case_c {t : ℕ} (ht : 3 ≤ t)
    {xStar yStar : Fin (4 * t + 1)} {cStar : Fin 4} {rStar : Fin t}
    (hxb : blk t xStar = cStar + 3)
    (hxi : idx t (by omega) xStar = rShift t (by omega) rStar)
    (hyb : blk t yStar = cStar)
    (hyi : idx t (by omega) yStar = ⟨(rStar.val + 2) % t, Nat.mod_lt _ (by omega)⟩)
    {c : Fin 4} {r : Fin t}
    (hL : connL t (by omega) xStar c r) (hR : connR t (by omega) yStar c r) :
    c = cStar ∧ r = rStar := by
  unfold connL at hL
  unfold connR at hR
  rw [hxb, hxi] at hL
  rw [hyb, hyi] at hR
  rcases hR with hc | ⟨hc, hr⟩
  · have hc' : c = cStar := hc.symm
    subst hc'
    refine ⟨rfl, ?_⟩
    rcases hL with h | ⟨h, _⟩ | ⟨_, hshift⟩
    · exact absurd h ((show ∀ a : Fin 4, a + 3 ≠ a + 2 by decide) c)
    · exact absurd h ((show ∀ a : Fin 4, a + 3 ≠ a by decide) c)
    · have hval : (rStar.val + 1) % t = (r.val + 1) % t := congrArg Fin.val hshift
      have hr1 := r.isLt; have hr2 := rStar.isLt
      ext
      by_cases h1 : rStar.val + 1 < t <;> by_cases h2 : r.val + 1 < t
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
      · have : r.val + 1 = t := by omega
        rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hval; omega
      · have : rStar.val + 1 = t := by omega
        rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hval; omega
      · omega
  · exfalso
    have hc' : c = cStar + 3 :=
      (show ∀ a b : Fin 4, a = b + 1 → b = a + 3 by decide) cStar c hc
    subst hc'
    rcases hL with h | ⟨_, hshift⟩ | ⟨h, _⟩
    · exact absurd h ((show ∀ a : Fin 4, a + 3 ≠ a + 3 + 2 by decide) cStar)
    · have hval : (rStar.val + 1) % t = (rStar.val + 2) % t := by
        have h1 := congrArg Fin.val hshift
        have h2 := congrArg Fin.val hr
        simp only [rShift] at h1
        exact h1.trans h2.symm
      have hr2 := rStar.isLt
      by_cases h1 : rStar.val + 2 < t
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h1] at hval; omega
      · by_cases h2 : rStar.val + 1 < t
        · have : rStar.val + 2 = t := by omega
          rw [Nat.mod_eq_of_lt h2, this, Nat.mod_self] at hval; omega
        · have h3 : rStar.val + 1 = t := by omega
          have h4 : (rStar.val + 2) % t = 1 := by
            have : rStar.val + 2 = t + 1 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [h3, Nat.mod_self, h4] at hval; omega
    · exact absurd h ((show ∀ a : Fin 4, a + 3 ≠ a + 3 + 3 by decide) cStar)

lemma color_del_connL {t : ℕ} (ht : 3 ≤ t)
    (xStar : Fin (4 * t + 1)) (cStar : Fin 4) (rStar : Fin t)
    (hconn : connL t (by omega) xStar cStar rStar) :
    ((G' t (by omega)).deleteEdges {s(left xStar, mid cStar rStar)}).Colorable 4 := by
  have ht0 : 0 < t := by omega
  rcases hconn with hx | ⟨hxb, hxi⟩ | ⟨hxb, hxi⟩
  · exact spike_pair_coloring_L (by omega) xStar (emb t (cStar + 1) rStar) cStar rStar
      (fun c r hL hR => uniq_case_a ht0 hx (blk_emb t _ _) (idx_emb t ht0 _ _) hL hR)
  · exact spike_pair_coloring_L (by omega) xStar (emb t cStar ⟨0, ht0⟩) cStar rStar
      (fun c r hL hR => uniq_case_b ht0 hxb hxi (blk_emb t _ _) hL hR)
  · let r2 : Fin t := ⟨(rStar.val + 2) % t, Nat.mod_lt _ ht0⟩
    exact spike_pair_coloring_L (by omega) xStar (emb t cStar r2) cStar rStar
      (fun c r hL hR => uniq_case_c ht hxb hxi (blk_emb t _ _) (idx_emb t ht0 _ _) hL hR)

lemma color_del_connR {t : ℕ} (ht : 3 ≤ t)
    (yStar : Fin (4 * t + 1)) (cStar : Fin 4) (rStar : Fin t)
    (hconn : connR t (by omega) yStar cStar rStar) :
    ((G' t (by omega)).deleteEdges {s(right yStar, mid cStar rStar)}).Colorable 4 := by
  have ht0 : 0 < t := by omega
  rcases hconn with hyb | ⟨hyb, hyi⟩
  · exact spike_pair_coloring_R (by omega) (emb t cStar rStar) yStar cStar rStar
      (fun c r hL hR => uniq_case_b ht0 (blk_emb t _ _) (idx_emb t ht0 _ _) hyb hL hR)
  · exact spike_pair_coloring_R (by omega) (emb t (cStar + 2) ⟨0, ht0⟩) yStar cStar rStar
      (fun c r hL hR => uniq_case_a ht0 (blk_emb t _ _) hyb hyi hL hR)

/- ### Section C.4: Class capW0 -/

lemma capW0_coloring {t : ℕ} (ht : 1 ≤ t)
    (cStar : Fin 4) (rStar : Fin t) (yStar : Fin (4 * t + 1))
    (ΦI ΦJ : Fin (4 * t + 1) → Fin 4)
    (hI_adj : ∀ u v, (cycleGraph (4 * t + 1)).Adj u v → ΦI u ≠ ΦI v)
    (hI_mem : ∀ k, ΦI k = 0 ∨ ΦI k = 1 ∨ ΦI k = 2)
    (hJ_adj : ∀ u v, (cycleGraph (4 * t + 1)).Adj u v → ΦJ u ≠ ΦJ v)
    (hJ_mem : ∀ k, ΦJ k = 0 ∨ ΦJ k = 1 ∨ ΦJ k = 3)
    (hJ_eq : ∀ k, ΦJ k = 3 ↔ k = yStar)
    (hI_zero : ∀ x, connL t (by omega) x cStar rStar → ΦI x ≠ 0)
    (hJ_zero : ∀ y, connR t (by omega) y cStar rStar → ΦJ y ≠ 0)
    (hdisj : ∀ x c r, ΦI x = 2 → connL t (by omega) x c r →
      connR t (by omega) yStar c r → c = cStar ∧ r = rStar) :
    ((G' t (by omega)).deleteEdges {s(root 0, mid cStar rStar)}).Colorable 4 := by
  classical
  have ht0 : 0 < t := by omega
  let f : V t → Fin 4
    | .inl a => a
    | .inr (.inl k) => ΦI k
    | .inr (.inr (.inl k)) => ΦJ k
    | .inr (.inr (.inr (c, r))) =>
        if (c, r) = (cStar, rStar) then 0
        else if connR t ht0 yStar c r then 2
        else 3
  apply colorable_deleteEdges_of_classes f
  · intro a b hab _
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp [f]; decide)
  · intro u v hadj _; exact hI_adj u v hadj
  · intro u v hadj _; exact hJ_adj u v hadj
  · intro x _
    rcases hI_mem x with h | h | h <;> simp [f, h]
  · intro y _
    rcases hJ_mem y with h | h | h <;> simp [f, h]
  · intro c r hne
    dsimp [f]
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact absurd rfl hne
    · decide
    · decide
  · intro c r _
    dsimp [f]; split_ifs <;> decide
  · intro x c r hconn _ heq
    dsimp [f] at heq
    split_ifs at heq with h1 h2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact hI_zero x hconn heq
    · obtain ⟨hc, hr⟩ := hdisj x c r heq hconn h2
      exact h1 (Prod.ext hc hr)
    · rcases hI_mem x with h | h | h <;> simp [h] at heq
  · intro y c r hconn _ heq
    dsimp [f] at heq
    split_ifs at heq with h1 h2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact hJ_zero y hconn heq
    · rcases hJ_mem y with h | h | h <;> simp [h] at heq
    · have hy : y = yStar := (hJ_eq y).mp heq
      subst hy
      exact h2 hconn

lemma color_del_capW0 {t : ℕ} (ht : 3 ≤ t) (cStar : Fin 4) (rStar : Fin t) :
    ((G' t (by omega)).deleteEdges {s(root 0, mid cStar rStar)}).Colorable 4 := by
  have ht0 : 0 < t := by omega
  have ht1 : 1 ≤ t := by omega
  have hrLt := rStar.isLt
  fin_cases cStar
  · -- cStar = 0
    by_cases hr : rStar.val < t - 1
    · -- Branch 1: cStar = 0, rStar < t - 1
      let yStar : Fin (4 * t + 1) := ⟨2 * t, by omega⟩
      let zI : Fin (4 * t + 1) := ⟨2 * t + 4 + 2 * rStar.val, by omega⟩
      let P : Fin (4 * t + 1) → Prop := fun k => blk t k = 0 ∧ idx t ht0 k = rStar
      let ΦI : Fin (4 * t + 1) → Fin 4 := fun k => if P k then 2 else spikeB 2 zI k
      let ΦJ : Fin (4 * t + 1) → Fin 4 := spikeA 3 yStar
      have hI := recolorZero_proper (s := 2) (z := zI) (f0 := spikeB 2 zI) (P := P)
        (fun u v hadj => spikeB_proper ht1 (by decide) (by decide) zI hadj)
        (spikeB_mem 2 zI)
        (spikeB_eq_s_iff (by decide) (by decide) zI)
        (fun k ⟨hb, _⟩ _ => by
          rw [blk_eq_0_iff] at hb
          have hne : k ≠ zI := by intro h; have := congrArg Fin.val h; dsimp [zI] at this; omega
          have hlt : k < zI := by show k.val < zI.val; dsimp [zI]; omega
          have hodd : ¬ (k.val % 2 = 1) := by omega
          simp [spikeB, hne, hlt, hodd])
        (fun k ⟨hb, hi⟩ _ hadj => by
          rw [cycAdj_iff ht1] at hadj
          have h0 := blk_0_idx_eq hb hi
          dsimp [zI] at hadj
          omega)
      refine capW0_coloring ht1 0 rStar yStar ΦI ΦJ hI.1 hI.2.1
        (fun u v hadj => spikeA_proper ht1 (by decide) (by decide) yStar hadj)
        (spikeA_mem 3 yStar)
        (spikeA_eq_s_iff (by decide) (by decide) yStar)
        ?_ ?_ ?_
      · intro x hconn
        rcases hconn with hb | ⟨hb, hi⟩ | ⟨hb, hi⟩
        · change blk t x = 2 at hb
          rw [blk_eq_2_iff] at hb
          have hP : ¬ P x := fun h => by have := (blk_eq_0_iff t x).mp h.1; omega
          have hne : x ≠ zI := by intro h; have := congrArg Fin.val h; dsimp [zI] at this; omega
          have hlt : x < zI := by show x.val < zI.val; dsimp [zI]; omega
          simp [ΦI, hP, spikeB, hne, hlt, hb.2]
        · have hP : P x := ⟨hb, hi⟩
          simp [ΦI, hP]
        · change blk t x = 3 at hb
          have hxval := blk_3_idx_eq hb hi
          have hmod : (rStar.val + 1) % t = rStar.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hxz : x = zI := by
            ext; dsimp [zI, rShift] at *; omega
          have h2 : ΦI x = 2 := (hI.2.2 x).mpr (Or.inr hxz)
          rw [h2]; decide
      · intro y hconn
        rcases hconn with hb | ⟨hb, _⟩
        · rw [blk_eq_0_iff] at hb
          by_cases hy : y = yStar
          · simp [ΦJ, spikeA, hy]
          · have hlt : y < yStar := by
              show y.val < yStar.val
              have : y.val ≠ 2 * t := fun h => hy (Fin.ext h)
              dsimp [yStar]; omega
            simp [ΦJ, spikeA, hy, hlt, hb.2]
        · change blk t y = 1 at hb
          rw [blk_eq_1_iff] at hb
          have hne : y ≠ yStar := by intro h; have := congrArg Fin.val h; dsimp [yStar] at this; omega
          have hlt : ¬ (y < yStar) := by show ¬ (y.val < yStar.val); dsimp [yStar]; omega
          simp [ΦJ, spikeA, hne, hlt, hb.2]
      · intro x c r h2 hL hR
        have hby : blk t yStar = 0 := (blk_eq_0_iff t yStar).mpr ⟨by dsimp [yStar]; omega, by dsimp [yStar]; omega⟩
        have hiy : idx t ht0 yStar = ⟨0, ht0⟩ := by
          ext; simp [idx, yStar]
        have hPx : P x ∨ x = zI := (hI.2.2 x).mp h2
        have hR' : c = 0 ∨ (c = 3 ∧ r = ⟨0, ht0⟩) := by
          unfold connR at hR
          rw [hby, hiy] at hR
          fin_cases c <;> simp_all
        rcases hPx with ⟨hbx, hix⟩ | rfl
        · unfold connL at hL
          rw [hbx, hix] at hL
          rcases hR' with rfl | ⟨rfl, rfl⟩
          · refine ⟨rfl, ?_⟩
            rcases hL with h | ⟨_, h⟩ | ⟨h, _⟩
            · exact absurd h (by decide)
            · exact h.symm
            · exact absurd h (by decide)
          · exfalso
            rcases hL with h | ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · exact absurd h (by decide)
        · have hbz : blk t zI = 3 := (blk_eq_3_iff t zI).mpr ⟨by dsimp [zI]; omega, by dsimp [zI]; omega⟩
          have hiz : (idx t ht0 zI).val = rStar.val + 1 := by
            have hle : ¬ (zI.val ≤ 2 * t) := by dsimp [zI]; omega
            simp only [idx, hle, ↓reduceIte, zI]
            have hdiv : (2 * t + 4 + 2 * rStar.val - (2 * t + 1)) / 2 = rStar.val + 1 := by omega
            rw [hdiv, Nat.mod_eq_of_lt (by omega)]
          unfold connL at hL
          rw [hbz] at hL
          rcases hR' with rfl | ⟨rfl, rfl⟩
          · refine ⟨rfl, ?_⟩
            rcases hL with h | ⟨h, _⟩ | ⟨_, hshift⟩
            · simp at h
            · simp at h
            · have hval := congrArg Fin.val hshift
              rw [hiz] at hval
              simp only [rShift] at hval
              have hrl := r.isLt
              ext
              by_cases h1 : r.val + 1 < t
              · rw [Nat.mod_eq_of_lt h1] at hval; omega
              · have : r.val + 1 = t := by omega
                rw [this, Nat.mod_self] at hval; omega
          · exfalso
            rcases hL with h | ⟨_, hi⟩ | ⟨h, _⟩
            · simp at h
            · have hval := congrArg Fin.val hi
              rw [hiz] at hval; simp at hval
            · simp at h
    · -- Branch 2: cStar = 0, rStar = t - 1
      have hrEq : rStar.val = t - 1 := by omega
      let yStar : Fin (4 * t + 1) := ⟨4 * t - 1, by omega⟩
      let zI : Fin (4 * t + 1) := ⟨2 * t - 3, by omega⟩
      let P : Fin (4 * t + 1) → Prop := fun k => k.val = 2 * t - 1
      let ΦI : Fin (4 * t + 1) → Fin 4 := fun k => if P k then 2 else spikeB 2 zI k
      let ΦJ : Fin (4 * t + 1) → Fin 4 := spikeA 3 yStar
      have hI := recolorZero_proper (s := 2) (z := zI) (f0 := spikeB 2 zI) (P := P)
        (fun u v hadj => spikeB_proper ht1 (by decide) (by decide) zI hadj)
        (spikeB_mem 2 zI)
        (spikeB_eq_s_iff (by decide) (by decide) zI)
        (fun k hPk _ => by
          dsimp [P] at hPk
          have hne : k ≠ zI := by intro h; have := congrArg Fin.val h; dsimp [zI] at this; omega
          have hlt : ¬ (k < zI) := by show ¬ (k.val < zI.val); dsimp [zI]; omega
          have hev : ¬ (k.val % 2 = 0) := by omega
          simp [spikeB, hne, hlt, hev])
        (fun k hPk _ hadj => by
          rw [cycAdj_iff ht1] at hadj
          dsimp [P, zI] at hPk hadj
          omega)
      refine capW0_coloring ht1 0 rStar yStar ΦI ΦJ hI.1 hI.2.1
        (fun u v hadj => spikeA_proper ht1 (by decide) (by decide) yStar hadj)
        (spikeA_mem 3 yStar)
        (spikeA_eq_s_iff (by decide) (by decide) yStar)
        ?_ ?_ ?_
      · intro x hconn
        rcases hconn with hb | ⟨hb, hi⟩ | ⟨hb, hi⟩
        · change blk t x = 2 at hb
          rw [blk_eq_2_iff] at hb
          by_cases hx1 : x.val = 2 * t - 1
          · simp [ΦI, P, hx1]
          · by_cases hx2 : x = zI
            · simp [ΦI, P, spikeB, hx2]
            · have hlt : x < zI := by
                show x.val < zI.val
                have : x.val ≠ 2 * t - 3 := fun h => hx2 (Fin.ext h)
                dsimp [zI]; omega
              simp [ΦI, P, hx1, spikeB, hx2, hlt, hb.2]
        · have hx0 := blk_0_idx_eq hb hi
          have hxval : x.val = 2 * t - 2 := by omega
          have hP : ¬ P x := by dsimp [P]; omega
          have hne : x ≠ zI := by intro h; have := congrArg Fin.val h; dsimp [zI] at this; omega
          have hlt : ¬ (x < zI) := by show ¬ (x.val < zI.val); dsimp [zI]; omega
          have hev : x.val % 2 = 0 := by omega
          simp [ΦI, hP, spikeB, hne, hlt, hev]
        · change blk t x = 3 at hb
          have hxval := blk_3_idx_eq hb hi
          have hmod : (rStar.val + 1) % t = 0 := by
            have : rStar.val + 1 = t := by omega
            rw [this, Nat.mod_self]
          have hxv : x.val = 2 * t + 2 := by dsimp [rShift] at hxval; omega
          have hP : ¬ P x := by dsimp [P]; omega
          have hne : x ≠ zI := by intro h; have := congrArg Fin.val h; dsimp [zI] at this; omega
          have hlt : ¬ (x < zI) := by show ¬ (x.val < zI.val); dsimp [zI]; omega
          have hev : x.val % 2 = 0 := by omega
          simp [ΦI, hP, spikeB, hne, hlt, hev]
      · intro y hconn
        rcases hconn with hb | ⟨hb, hi⟩
        · rw [blk_eq_0_iff] at hb
          have hne : y ≠ yStar := by intro h; have := congrArg Fin.val h; dsimp [yStar] at this; omega
          have hlt : y < yStar := by show y.val < yStar.val; dsimp [yStar]; omega
          simp [ΦJ, spikeA, hne, hlt, hb.2]
        · change blk t y = 1 at hb
          have hyval := blk_1_idx_eq hb hi
          have hy : y = yStar := by ext; dsimp [yStar]; omega
          simp [ΦJ, spikeA, hy]
      · intro x c r h2 hL hR
        have hby : blk t yStar = 1 := (blk_eq_1_iff t yStar).mpr ⟨by dsimp [yStar]; omega, by dsimp [yStar]; omega⟩
        have hiy : idx t ht0 yStar = rStar := by
          ext
          have hle : ¬ (yStar.val ≤ 2 * t) := by dsimp [yStar]; omega
          simp only [idx, hle, ↓reduceIte, yStar]
          have hdiv : (4 * t - 1 - (2 * t + 1)) / 2 = t - 1 := by omega
          rw [hdiv, Nat.mod_eq_of_lt (by omega)]; omega
        have hbx : blk t x = 2 := by
          rcases (hI.2.2 x).mp h2 with hPx | rfl
          · exact (blk_eq_2_iff t x).mpr ⟨by dsimp [P] at hPx; omega, by dsimp [P] at hPx; omega⟩
          · exact (blk_eq_2_iff t zI).mpr ⟨by dsimp [zI]; omega, by dsimp [zI]; omega⟩
        exact uniq_case_a ht0 hbx hby hiy hL hR
  · -- cStar = 1
    by_cases hr : rStar.val = 0
    · -- Branch 3: cStar = 1, rStar = 0
      let yStar : Fin (4 * t + 1) := ⟨4 * t - 1, by omega⟩
      let zI : Fin (4 * t + 1) := ⟨2 * t + 1, by omega⟩
      let P : Fin (4 * t + 1) → Prop := fun k => k.val = 2
      let ΦI : Fin (4 * t + 1) → Fin 4 := fun k => if P k then 2 else spikeB 2 zI k
      let ΦJ : Fin (4 * t + 1) → Fin 4 := spikeB 3 yStar
      have hI := recolorZero_proper (s := 2) (z := zI) (f0 := spikeB 2 zI) (P := P)
        (fun u v hadj => spikeB_proper ht1 (by decide) (by decide) zI hadj)
        (spikeB_mem 2 zI)
        (spikeB_eq_s_iff (by decide) (by decide) zI)
        (fun k hPk _ => by
          dsimp [P] at hPk
          have hne : k ≠ zI := by intro h; have := congrArg Fin.val h; dsimp [zI] at this; omega
          have hlt : k < zI := by show k.val < zI.val; dsimp [zI]; omega
          have hodd : ¬ (k.val % 2 = 1) := by omega
          simp [spikeB, hne, hlt, hodd])
        (fun k hPk _ hadj => by
          rw [cycAdj_iff ht1] at hadj
          dsimp [P, zI] at hPk hadj
          omega)
      refine capW0_coloring ht1 1 rStar yStar ΦI ΦJ hI.1 hI.2.1
        (fun u v hadj => spikeB_proper ht1 (by decide) (by decide) yStar hadj)
        (spikeB_mem 3 yStar)
        (spikeB_eq_s_iff (by decide) (by decide) yStar)
        ?_ ?_ ?_
      · intro x hconn
        rcases hconn with hb | ⟨hb, hi⟩ | ⟨hb, hi⟩
        · change blk t x = 3 at hb
          rw [blk_eq_3_iff] at hb
          have hP : ¬ P x := by dsimp [P]; omega
          have hne : x ≠ zI := by intro h; have := congrArg Fin.val h; dsimp [zI] at this; omega
          have hlt : ¬ (x < zI) := by show ¬ (x.val < zI.val); dsimp [zI]; omega
          simp [ΦI, hP, spikeB, hne, hlt, hb.2]
        · have hxval := blk_1_idx_eq hb hi
          have hxz : x = zI := by ext; dsimp [zI]; omega
          have h2 : ΦI x = 2 := (hI.2.2 x).mpr (Or.inr hxz)
          rw [h2]; decide
        · change blk t x = 0 at hb
          have h0 := blk_0_idx_eq hb hi
          have hmod : (rStar.val + 1) % t = 1 := by
            rw [hr]; exact Nat.mod_eq_of_lt (by omega)
          have hxP : P x := by dsimp [P, rShift] at *; omega
          simp [ΦI, hxP]
      · intro y hconn
        rcases hconn with hb | ⟨hb, hi⟩
        · rw [blk_eq_1_iff] at hb
          by_cases hy : y = yStar
          · simp [ΦJ, spikeB, hy]
          · have hlt : y < yStar := by
              show y.val < yStar.val
              have hyLt := y.isLt
              have : y.val ≠ 4 * t - 1 := fun h => hy (Fin.ext h)
              dsimp [yStar]; omega
            simp [ΦJ, spikeB, hy, hlt, hb.2]
        · change blk t y = 2 at hb
          have hyval := blk_2_idx_eq hb hi
          have hne : y ≠ yStar := by intro h; have := congrArg Fin.val h; dsimp [yStar] at this; omega
          have hlt : y < yStar := by show y.val < yStar.val; dsimp [yStar]; omega
          have hodd : y.val % 2 = 1 := by omega
          simp [ΦJ, spikeB, hne, hlt, hodd]
      · intro x c r h2 hL hR
        have hby : blk t yStar = 1 := (blk_eq_1_iff t yStar).mpr ⟨by dsimp [yStar]; omega, by dsimp [yStar]; omega⟩
        have hiy : (idx t ht0 yStar).val = t - 1 := by
          have hle : ¬ (yStar.val ≤ 2 * t) := by dsimp [yStar]; omega
          simp only [idx, hle, ↓reduceIte, yStar]
          have hdiv : (4 * t - 1 - (2 * t + 1)) / 2 = t - 1 := by omega
          rw [hdiv, Nat.mod_eq_of_lt (by omega)]
        have hR' : c = 1 ∨ (c = 0 ∧ r.val = t - 1) := by
          unfold connR at hR
          rw [hby] at hR
          rcases hR with hc | ⟨hc, hi⟩
          · exact Or.inl hc.symm
          · right
            have hc0 : c = 0 := (show ∀ a : Fin 4, 1 = a + 1 → a = 0 by decide) c hc
            have hrv : r.val = t - 1 := by
              have := congrArg Fin.val hi
              omega
            exact ⟨hc0, hrv⟩
        rcases (hI.2.2 x).mp h2 with hPx | rfl
        · dsimp [P] at hPx
          have hbx : blk t x = 0 := (blk_eq_0_iff t x).mpr ⟨by omega, by omega⟩
          have hix : (idx t ht0 x).val = 1 := by
            have hle : 2 ≤ 2 * t := by omega
            simp only [idx, hPx, hle, ↓reduceIte]
            exact Nat.mod_eq_of_lt (by omega)
          unfold connL at hL
          rw [hbx] at hL
          rcases hR' with rfl | ⟨rfl, hrv⟩
          · refine ⟨rfl, ?_⟩
            rcases hL with h | ⟨h, _⟩ | ⟨_, hshift⟩
            · simp at h
            · simp at h
            · have hval := congrArg Fin.val hshift
              rw [hix] at hval
              simp only [rShift] at hval
              have hrl := r.isLt
              ext
              by_cases h1 : r.val + 1 < t
              · rw [Nat.mod_eq_of_lt h1] at hval; omega
              · have : r.val + 1 = t := by omega
                rw [this, Nat.mod_self] at hval; omega
          · exfalso
            rcases hL with h | ⟨_, hi⟩ | ⟨h, _⟩
            · simp at h
            · have hval := congrArg Fin.val hi; omega
            · simp at h
        · have hbz : blk t zI = 1 := (blk_eq_1_iff t zI).mpr ⟨by dsimp [zI]; omega, by dsimp [zI]; omega⟩
          have hiz : idx t ht0 zI = rStar := by
            ext
            have hle : ¬ (zI.val ≤ 2 * t) := by dsimp [zI]; omega
            simp only [idx, hle, ↓reduceIte, zI]
            simp [hr]
          unfold connL at hL
          rw [hbz, hiz] at hL
          rcases hR' with rfl | ⟨rfl, _⟩
          · refine ⟨rfl, ?_⟩
            rcases hL with h | ⟨_, hi⟩ | ⟨h, _⟩
            · exact absurd h (by decide)
            · exact hi.symm
            · exact absurd h (by decide)
          · exfalso
            rcases hL with h | ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · exact absurd h (by decide)
    · -- Branch 4: cStar = 1, rStar > 0
      have hrPos : 0 < rStar.val := by omega
      let yStar : Fin (4 * t + 1) := ⟨2 * rStar.val + 1, by omega⟩
      let zI : Fin (4 * t + 1) := ⟨2 * t + 2, by omega⟩
      let P : Fin (4 * t + 1) → Prop := fun k => blk t k = 3
      let ΦI : Fin (4 * t + 1) → Fin 4 := fun k => if P k then 2 else spikeA 2 zI k
      let ΦJ : Fin (4 * t + 1) → Fin 4 := spikeA 3 yStar
      have hI := recolorZero_proper (s := 2) (z := zI) (f0 := spikeA 2 zI) (P := P)
        (fun u v hadj => spikeA_proper ht1 (by decide) (by decide) zI hadj)
        (spikeA_mem 2 zI)
        (spikeA_eq_s_iff (by decide) (by decide) zI)
        (fun k hPk hne => by
          dsimp [P] at hPk
          rw [blk_eq_3_iff] at hPk
          have hkv : k.val ≠ 2 * t + 2 := fun h => hne (Fin.ext h)
          have hlt : ¬ (k < zI) := by show ¬ (k.val < zI.val); dsimp [zI]; omega
          have hodd : ¬ (k.val % 2 = 1) := by omega
          simp [spikeA, hne, hlt, hodd])
        (fun k hPk hne hadj => by
          dsimp [P] at hPk
          rw [blk_eq_3_iff] at hPk
          have hkv : k.val ≠ 2 * t + 2 := fun h => hne (Fin.ext h)
          rw [cycAdj_iff ht1] at hadj
          dsimp [zI] at hadj
          omega)
      refine capW0_coloring ht1 1 rStar yStar ΦI ΦJ hI.1 hI.2.1
        (fun u v hadj => spikeA_proper ht1 (by decide) (by decide) yStar hadj)
        (spikeA_mem 3 yStar)
        (spikeA_eq_s_iff (by decide) (by decide) yStar)
        ?_ ?_ ?_
      · intro x hconn
        rcases hconn with hb | ⟨hb, hi⟩ | ⟨hb, _⟩
        · change blk t x = 3 at hb
          simp [ΦI, P, hb]
        · have hxval := blk_1_idx_eq hb hi
          have hP : ¬ P x := by dsimp [P]; rw [hb]; decide
          have hne : x ≠ zI := by intro h; have := congrArg Fin.val h; dsimp [zI] at this; omega
          have hlt : ¬ (x < zI) := by show ¬ (x.val < zI.val); dsimp [zI]; omega
          have hodd : x.val % 2 = 1 := by omega
          simp [ΦI, hP, spikeA, hne, hlt, hodd]
        · change blk t x = 0 at hb
          rw [blk_eq_0_iff] at hb
          have hP : ¬ P x := by dsimp [P]; rw [blk_eq_3_iff]; omega
          have hne : x ≠ zI := by intro h; have := congrArg Fin.val h; dsimp [zI] at this; omega
          have hlt : x < zI := by show x.val < zI.val; dsimp [zI]; omega
          simp [ΦI, hP, spikeA, hne, hlt, hb.2]
      · intro y hconn
        rcases hconn with hb | ⟨hb, hi⟩
        · rw [blk_eq_1_iff] at hb
          have hne : y ≠ yStar := by intro h; have := congrArg Fin.val h; dsimp [yStar] at this; omega
          have hlt : ¬ (y < yStar) := by show ¬ (y.val < yStar.val); dsimp [yStar]; omega
          simp [ΦJ, spikeA, hne, hlt, hb.2]
        · change blk t y = 2 at hb
          have hyval := blk_2_idx_eq hb hi
          have hy : y = yStar := by ext; dsimp [yStar]; omega
          simp [ΦJ, spikeA, hy]
      · intro x c r h2 hL hR
        have hby : blk t yStar = 2 := (blk_eq_2_iff t yStar).mpr ⟨by dsimp [yStar]; omega, by dsimp [yStar]; omega⟩
        have hiy : idx t ht0 yStar = rStar := by
          ext
          have hle : yStar.val ≤ 2 * t := by dsimp [yStar]; omega
          simp only [idx, hle, ↓reduceIte, yStar]
          have hdiv : (2 * rStar.val + 1) / 2 = rStar.val := by omega
          rw [hdiv, Nat.mod_eq_of_lt hrLt]
        have hbx : blk t x = 3 := by
          rcases (hI.2.2 x).mp h2 with hPx | rfl
          · exact hPx
          · exact (blk_eq_3_iff t zI).mpr ⟨by dsimp [zI]; omega, by dsimp [zI]; omega⟩
        exact uniq_case_a ht0 hbx hby hiy hL hR
  · -- Branch 5: cStar = 2 (all rStar)
    let yStar : Fin (4 * t + 1) := ⟨2 * t + 2 + 2 * rStar.val, by omega⟩
    let zI : Fin (4 * t + 1) := ⟨2 * rStar.val, by omega⟩
    let P : Fin (4 * t + 1) → Prop := fun k => 2 * rStar.val ≤ k.val ∧ blk t k = 0
    let ΦI : Fin (4 * t + 1) → Fin 4 := fun k => if P k then 2 else spikeA 2 zI k
    let ΦJ : Fin (4 * t + 1) → Fin 4 := spikeB 3 yStar
    have hI := recolorZero_proper (s := 2) (z := zI) (f0 := spikeA 2 zI) (P := P)
      (fun u v hadj => spikeA_proper ht1 (by decide) (by decide) zI hadj)
      (spikeA_mem 2 zI)
      (spikeA_eq_s_iff (by decide) (by decide) zI)
      (fun k ⟨hge, hb⟩ hne => by
        rw [blk_eq_0_iff] at hb
        have hkv : k.val ≠ 2 * rStar.val := fun h => hne (Fin.ext h)
        have hlt : ¬ (k < zI) := by show ¬ (k.val < zI.val); dsimp [zI]; omega
        have hodd : ¬ (k.val % 2 = 1) := by omega
        simp [spikeA, hne, hlt, hodd])
      (fun k ⟨hge, hb⟩ hne hadj => by
        rw [blk_eq_0_iff] at hb
        have hkv : k.val ≠ 2 * rStar.val := fun h => hne (Fin.ext h)
        rw [cycAdj_iff ht1] at hadj
        dsimp [zI] at hadj
        omega)
    refine capW0_coloring ht1 2 rStar yStar ΦI ΦJ hI.1 hI.2.1
      (fun u v hadj => spikeB_proper ht1 (by decide) (by decide) yStar hadj)
      (spikeB_mem 3 yStar)
      (spikeB_eq_s_iff (by decide) (by decide) yStar)
      ?_ ?_ ?_
    · intro x hconn
      rcases hconn with hb | ⟨hb, hi⟩ | ⟨hb, _⟩
      · change blk t x = 0 at hb
        by_cases hge : 2 * rStar.val ≤ x.val
        · have hP : P x := ⟨hge, hb⟩
          simp [ΦI, hP]
        · rw [blk_eq_0_iff] at hb
          have hP : ¬ P x := fun h => hge h.1
          have hne : x ≠ zI := by intro h; have := congrArg Fin.val h; dsimp [zI] at this; omega
          have hlt : x < zI := by show x.val < zI.val; dsimp [zI]; omega
          simp [ΦI, hP, spikeA, hne, hlt, hb.2]
      · have hxval := blk_2_idx_eq hb hi
        have hP : ¬ P x := fun h => absurd (hb.symm.trans h.2) (by decide)
        have hne : x ≠ zI := by intro h; have := congrArg Fin.val h; dsimp [zI] at this; omega
        have hlt : ¬ (x < zI) := by show ¬ (x.val < zI.val); dsimp [zI]; omega
        have hodd : x.val % 2 = 1 := by omega
        simp [ΦI, hP, spikeA, hne, hlt, hodd]
      · change blk t x = 1 at hb
        rw [blk_eq_1_iff] at hb
        have hP : ¬ P x := fun h => by have := (blk_eq_0_iff t x).mp h.2; omega
        have hne : x ≠ zI := by intro h; have := congrArg Fin.val h; dsimp [zI] at this; omega
        have hlt : ¬ (x < zI) := by show ¬ (x.val < zI.val); dsimp [zI]; omega
        simp [ΦI, hP, spikeA, hne, hlt, hb.2]
    · intro y hconn
      rcases hconn with hb | ⟨hb, hi⟩
      · rw [blk_eq_2_iff] at hb
        have hne : y ≠ yStar := by intro h; have := congrArg Fin.val h; dsimp [yStar] at this; omega
        have hlt : y < yStar := by show y.val < yStar.val; dsimp [yStar]; omega
        simp [ΦJ, spikeB, hne, hlt, hb.2]
      · change blk t y = 3 at hb
        have hyval := blk_3_idx_eq hb hi
        have hy : y = yStar := by ext; dsimp [yStar]; omega
        simp [ΦJ, spikeB, hy]
    · intro x c r h2 hL hR
      have hby : blk t yStar = 3 := (blk_eq_3_iff t yStar).mpr ⟨by dsimp [yStar]; omega, by dsimp [yStar]; omega⟩
      have hiy : idx t ht0 yStar = rStar := by
        ext
        have hle : ¬ (yStar.val ≤ 2 * t) := by dsimp [yStar]; omega
        simp only [idx, hle, ↓reduceIte, yStar]
        have hdiv : (2 * t + 2 + 2 * rStar.val - (2 * t + 1)) / 2 = rStar.val := by omega
        rw [hdiv, Nat.mod_eq_of_lt hrLt]
      have hbx : blk t x = 0 := by
        rcases (hI.2.2 x).mp h2 with ⟨_, hbx⟩ | rfl
        · exact hbx
        · exact (blk_eq_0_iff t zI).mpr ⟨by dsimp [zI]; omega, by dsimp [zI]; omega⟩
      exact uniq_case_a ht0 hbx hby hiy hL hR
  · -- cStar = 3
    by_cases hr : rStar.val < t - 1
    · -- Branch 6: cStar = 3, rStar < t - 1
      let yStar : Fin (4 * t + 1) := ⟨2 * rStar.val, by omega⟩
      let zI : Fin (4 * t + 1) := ⟨2 * t + 1 + 2 * rStar.val, by omega⟩
      let P : Fin (4 * t + 1) → Prop := fun k => 2 * t + 1 + 2 * rStar.val ≤ k.val ∧ blk t k = 1
      let ΦI : Fin (4 * t + 1) → Fin 4 := fun k => if P k then 2 else spikeB 2 zI k
      let ΦJ : Fin (4 * t + 1) → Fin 4 := spikeB 3 yStar
      have hI := recolorZero_proper (s := 2) (z := zI) (f0 := spikeB 2 zI) (P := P)
        (fun u v hadj => spikeB_proper ht1 (by decide) (by decide) zI hadj)
        (spikeB_mem 2 zI)
        (spikeB_eq_s_iff (by decide) (by decide) zI)
        (fun k ⟨hge, hb⟩ hne => by
          rw [blk_eq_1_iff] at hb
          have hkv : k.val ≠ 2 * t + 1 + 2 * rStar.val := fun h => hne (Fin.ext h)
          have hlt : ¬ (k < zI) := by show ¬ (k.val < zI.val); dsimp [zI]; omega
          have hev : ¬ (k.val % 2 = 0) := by omega
          simp [spikeB, hne, hlt, hev])
        (fun k ⟨hge, hb⟩ hne hadj => by
          rw [blk_eq_1_iff] at hb
          have hkLt := k.isLt
          have hkv : k.val ≠ 2 * t + 1 + 2 * rStar.val := fun h => hne (Fin.ext h)
          rw [cycAdj_iff ht1] at hadj
          dsimp [zI] at hadj
          omega)
      refine capW0_coloring ht1 3 rStar yStar ΦI ΦJ hI.1 hI.2.1
        (fun u v hadj => spikeB_proper ht1 (by decide) (by decide) yStar hadj)
        (spikeB_mem 3 yStar)
        (spikeB_eq_s_iff (by decide) (by decide) yStar)
        ?_ ?_ ?_
      · intro x hconn
        rcases hconn with hb | ⟨hb, hi⟩ | ⟨hb, hi⟩
        · change blk t x = 1 at hb
          by_cases hge : 2 * t + 1 + 2 * rStar.val ≤ x.val
          · have hP : P x := ⟨hge, hb⟩
            simp [ΦI, hP]
          · rw [blk_eq_1_iff] at hb
            have hP : ¬ P x := fun h => hge h.1
            have hne : x ≠ zI := by intro h; have := congrArg Fin.val h; dsimp [zI] at this; omega
            have hlt : x < zI := by show x.val < zI.val; dsimp [zI]; omega
            simp [ΦI, hP, spikeB, hne, hlt, hb.2]
        · have hxval := blk_3_idx_eq hb hi
          have hP : ¬ P x := fun h => absurd (hb.symm.trans h.2) (by decide)
          have hne : x ≠ zI := by intro h; have := congrArg Fin.val h; dsimp [zI] at this; omega
          have hlt : ¬ (x < zI) := by show ¬ (x.val < zI.val); dsimp [zI]; omega
          have hev : x.val % 2 = 0 := by omega
          simp [ΦI, hP, spikeB, hne, hlt, hev]
        · change blk t x = 2 at hb
          have hxval := blk_2_idx_eq hb hi
          have hmod : (rStar.val + 1) % t = rStar.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hP : ¬ P x := fun h => absurd (hb.symm.trans h.2) (by decide)
          have hne : x ≠ zI := by intro h; have := congrArg Fin.val h; dsimp [zI, rShift] at *; omega
          have hlt : x < zI := by show x.val < zI.val; dsimp [zI, rShift] at *; omega
          have hodd : x.val % 2 = 1 := by omega
          simp [ΦI, hP, spikeB, hne, hlt, hodd]
      · intro y hconn
        rcases hconn with hb | ⟨hb, hi⟩
        · rw [blk_eq_3_iff] at hb
          have hne : y ≠ yStar := by intro h; have := congrArg Fin.val h; dsimp [yStar] at this; omega
          have hlt : ¬ (y < yStar) := by show ¬ (y.val < yStar.val); dsimp [yStar]; omega
          simp [ΦJ, spikeB, hne, hlt, hb.2]
        · change blk t y = 0 at hb
          rcases blk_0_idx_eq hb hi with hyval | ⟨hr0, hyval⟩
          · have hy : y = yStar := by ext; dsimp [yStar]; omega
            simp [ΦJ, spikeB, hy]
          · have hne : y ≠ yStar := by intro h; have := congrArg Fin.val h; dsimp [yStar] at this; omega
            have hlt : ¬ (y < yStar) := by show ¬ (y.val < yStar.val); dsimp [yStar]; omega
            have hev : y.val % 2 = 0 := by omega
            simp [ΦJ, spikeB, hne, hlt, hev]
      · intro x c r h2 hL hR
        have hby : blk t yStar = 0 := (blk_eq_0_iff t yStar).mpr ⟨by dsimp [yStar]; omega, by dsimp [yStar]; omega⟩
        have hiy : idx t ht0 yStar = rStar := by
          ext
          have hle : yStar.val ≤ 2 * t := by dsimp [yStar]; omega
          simp only [idx, hle, ↓reduceIte, yStar]
          have hdiv : 2 * rStar.val / 2 = rStar.val := by omega
          rw [hdiv, Nat.mod_eq_of_lt hrLt]
        have hbx : blk t x = 1 := by
          rcases (hI.2.2 x).mp h2 with ⟨_, hbx⟩ | rfl
          · exact hbx
          · exact (blk_eq_1_iff t zI).mpr ⟨by dsimp [zI]; omega, by dsimp [zI]; omega⟩
        exact uniq_case_a ht0 hbx hby hiy hL hR
    · -- Branch 7: cStar = 3, rStar = t - 1
      have hrEq : rStar.val = t - 1 := by omega
      let yStar : Fin (4 * t + 1) := ⟨4 * t, by omega⟩
      let ΦI : Fin (4 * t + 1) → Fin 4 := spikeB 2 yStar
      let ΦJ : Fin (4 * t + 1) → Fin 4 := spikeA 3 yStar
      refine capW0_coloring ht1 3 rStar yStar ΦI ΦJ
        (fun u v hadj => spikeB_proper ht1 (by decide) (by decide) yStar hadj)
        (spikeB_mem 2 yStar)
        (fun u v hadj => spikeA_proper ht1 (by decide) (by decide) yStar hadj)
        (spikeA_mem 3 yStar)
        (spikeA_eq_s_iff (by decide) (by decide) yStar)
        ?_ ?_ ?_
      · intro x hconn
        rcases hconn with hb | ⟨hb, hi⟩ | ⟨hb, hi⟩
        · change blk t x = 1 at hb
          rw [blk_eq_1_iff] at hb
          have hxLt := x.isLt
          have hne : x ≠ yStar := by intro h; have := congrArg Fin.val h; dsimp [yStar] at this; omega
          have hlt : x < yStar := by show x.val < yStar.val; dsimp [yStar]; omega
          simp [ΦI, spikeB, hne, hlt, hb.2]
        · have hxval := blk_3_idx_eq hb hi
          have hx : x = yStar := by ext; dsimp [yStar]; omega
          simp [ΦI, spikeB, hx]
        · change blk t x = 2 at hb
          have hxval := blk_2_idx_eq hb hi
          have hmod : (rStar.val + 1) % t = 0 := by
            have : rStar.val + 1 = t := by omega
            rw [this, Nat.mod_self]
          have hx1 : x.val = 1 := by dsimp [rShift] at hxval; omega
          have hne : x ≠ yStar := by intro h; have := congrArg Fin.val h; dsimp [yStar] at this; omega
          have hlt : x < yStar := by show x.val < yStar.val; dsimp [yStar]; omega
          have hodd : x.val % 2 = 1 := by omega
          simp [ΦI, spikeB, hne, hlt, hodd]
      · intro y hconn
        rcases hconn with hb | ⟨hb, hi⟩
        · rw [blk_eq_3_iff] at hb
          by_cases hy : y = yStar
          · simp [ΦJ, spikeA, hy]
          · have hyLt := y.isLt
            have hlt : y < yStar := by
              show y.val < yStar.val
              have : y.val ≠ 4 * t := fun h => hy (Fin.ext h)
              dsimp [yStar]; omega
            simp [ΦJ, spikeA, hy, hlt, hb.2]
        · change blk t y = 0 at hb
          have hy0 := blk_0_idx_eq hb hi
          have hyval : y.val = 2 * t - 2 := by omega
          have hne : y ≠ yStar := by intro h; have := congrArg Fin.val h; dsimp [yStar] at this; omega
          have hlt : y < yStar := by show y.val < yStar.val; dsimp [yStar]; omega
          have hev : y.val % 2 = 0 := by omega
          simp [ΦJ, spikeA, hne, hlt, hev]
      · intro x c r h2 hL hR
        have hx : x = yStar := (spikeB_eq_s_iff (by decide) (by decide) yStar x).mp h2
        subst hx
        have hby : blk t yStar = 3 := (blk_eq_3_iff t yStar).mpr ⟨by dsimp [yStar]; omega, by dsimp [yStar]; omega⟩
        have hiy : idx t ht0 yStar = rStar := by
          ext
          have hle : ¬ (yStar.val ≤ 2 * t) := by dsimp [yStar]; omega
          simp only [idx, hle, ↓reduceIte, yStar]
          have hdiv : (4 * t - (2 * t + 1)) / 2 = t - 1 := by omega
          rw [hdiv, Nat.mod_eq_of_lt (by omega)]; omega
        exact uniq_case_b ht0 hby hiy hby hL hR

/- ### Section C.5: Classes capW1 and root01, and full edge-criticality -/

def swapRoot01 {t : ℕ} : V t → V t
  | .inl 0 => .inl 1
  | .inl 1 => .inl 0
  | v => v

lemma swapRoot01_invol {t : ℕ} (v : V t) : swapRoot01 (swapRoot01 v) = v := by
  rcases v with a | x | y | ⟨c, r⟩
  · fin_cases a <;> rfl
  · rfl
  · rfl
  · rfl

lemma swapRoot01_adj {t : ℕ} {ht : 0 < t} {u v : V t}
    (h : (G' t ht).Adj u v) : (G' t ht).Adj (swapRoot01 u) (swapRoot01 v) := by
  rcases u with a | x | y | ⟨c, r⟩ <;> rcases v with b | x' | y' | ⟨c', r'⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [swapRoot01, G', G'Adj, rootAdj]
  · rcases (show a = 3 from h) with rfl; exact rfl
  · rcases (show a = 2 from h) with rfl; exact rfl
  · rcases (show a = 0 ∨ a = 1 from h) with rfl | rfl <;> simp [swapRoot01, G', G'Adj]
  · rcases (show b = 3 from h) with rfl; exact rfl
  · exact h
  · exact h
  · exact h
  · rcases (show b = 2 from h) with rfl; exact rfl
  · exact h
  · exact h
  · exact h
  · rcases (show b = 0 ∨ b = 1 from h) with rfl | rfl <;> simp [swapRoot01, G', G'Adj]
  · exact h
  · exact h
  · exact h

lemma color_del_capW1 {t : ℕ} (ht : 3 ≤ t) (cStar : Fin 4) (rStar : Fin t) :
    ((G' t (by omega)).deleteEdges {s(root 1, mid cStar rStar)}).Colorable 4 := by
  obtain ⟨Φ⟩ := color_del_capW0 ht cStar rStar
  refine ⟨Coloring.mk (fun v => Φ (swapRoot01 v)) (fun {u v} h => ?_)⟩
  obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp h
  apply Φ.valid
  refine deleteEdges_adj.mpr ⟨swapRoot01_adj hadj, ?_⟩
  intro heq
  apply hne
  have h1 : s(swapRoot01 u, swapRoot01 v) = s(root 0, mid cStar rStar) := by simpa using heq
  have h2 := congrArg (Sym2.map swapRoot01) h1
  rw [Sym2.map_mk, Sym2.map_mk, swapRoot01_invol, swapRoot01_invol] at h2
  change s(u, v) = s(root 1, mid cStar rStar) at h2
  exact Set.mem_singleton_iff.mpr h2

lemma color_del_root01 {t : ℕ} (ht : 3 ≤ t) :
    ((G' t (by omega)).deleteEdges {s(root 0, root 1)}).Colorable 4 := by
  classical
  have ht0 : 0 < t := by omega
  let r0 : Fin t := ⟨0, ht0⟩
  obtain ⟨Φ⟩ := color_del_capW0 ht 2 r0
  let f : V t → Fin 4 := fun v => if v = root 0 then Φ (root 1) else Φ v
  refine ⟨Coloring.mk f (fun {u v} h => ?_)⟩
  obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp h
  have hne' : s(u, v) ≠ s(root 0, root 1) := by simpa using hne
  by_cases hu : u = root 0
  · subst hu
    have hv0 : v ≠ root 0 := hadj.ne.symm
    have hv1 : v ≠ root 1 := fun h1 => hne' (by subst h1; rfl)
    rcases v with b | x | y | ⟨c, r⟩
    · rcases hadj with ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact absurd rfl hv1
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
    · exact absurd hadj (by simp [G', G'Adj])
    · exact absurd hadj (by simp [G', G'Adj])
    · simp only [f, ↓reduceIte, hv0]
      apply Φ.valid
      refine deleteEdges_adj.mpr ⟨show (G' t ht0).Adj (root 1) (mid c r) by simp [G', G'Adj], ?_⟩
      intro heq
      have h1 : s(root (t := t) 1, mid c r) = s(root 0, mid 2 r0) := Set.mem_singleton_iff.mp heq
      rcases Sym2.eq_iff.mp h1 with ⟨h10, _⟩ | ⟨h1m, _⟩
      · exact absurd (Sum.inl.inj h10) (by decide)
      · cases h1m
  · by_cases hv : v = root 0
    · subst hv
      have hu1 : u ≠ root 1 := fun h1 => hne' (by subst h1; exact Sym2.eq_swap)
      rcases u with a | x | y | ⟨c, r⟩
      · rcases hadj with ⟨_, h0⟩ | ⟨rfl, _⟩ | ⟨_, h0⟩ | ⟨_, h0⟩
        · exact absurd h0 (by decide)
        · exact absurd rfl hu1
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
      · exact absurd hadj (by simp [G', G'Adj])
      · exact absurd hadj (by simp [G', G'Adj])
      · simp only [f, hu, ↓reduceIte]
        apply (Φ.valid _).symm
        refine deleteEdges_adj.mpr ⟨show (G' t ht0).Adj (root 1) (mid c r) by simp [G', G'Adj], ?_⟩
        intro heq
        have h1 : s(root (t := t) 1, mid c r) = s(root 0, mid 2 r0) := Set.mem_singleton_iff.mp heq
        rcases Sym2.eq_iff.mp h1 with ⟨h10, _⟩ | ⟨h1m, _⟩
        · exact absurd (Sum.inl.inj h10) (by decide)
        · cases h1m
    · simp only [f, hu, hv, ↓reduceIte]
      apply Φ.valid
      refine deleteEdges_adj.mpr ⟨hadj, ?_⟩
      intro heq
      have h1 : s(u, v) = s(root 0, mid 2 r0) := by simpa using heq
      rcases Sym2.eq_iff.mp h1 with ⟨h1', _⟩ | ⟨_, h2'⟩
      · exact hu h1'
      · exact hv h2'

lemma all_edges_critical {t : ℕ} (ht : 3 ≤ t) :
    ∀ e ∈ (G' t (by omega)).edgeSet, ((G' t (by omega)).deleteEdges {e}).Colorable 4 := by
  have ht1 : 1 ≤ t := by omega
  refine Sym2.ind fun u v huv => ?_
  change (G' t (by omega)).Adj u v at huv
  rcases u with a | x | y | ⟨c, r⟩ <;> rcases v with b | x' | y' | ⟨c', r'⟩
  · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact color_del_root01 ht
    · rw [Sym2.eq_swap]; exact color_del_root01 ht
    · exact color_del_root23 ht1
    · rw [Sym2.eq_swap]; exact color_del_root23 ht1
  · rcases (show a = 3 from huv) with rfl
    exact color_del_capL ht1 x'
  · rcases (show a = 2 from huv) with rfl
    exact color_del_capR ht1 y'
  · rcases (show a = 0 ∨ a = 1 from huv) with rfl | rfl
    · exact color_del_capW0 ht c' r'
    · exact color_del_capW1 ht c' r'
  · rcases (show b = 3 from huv) with rfl
    rw [Sym2.eq_swap]; exact color_del_capL ht1 x
  · exact color_del_cycleL ht1 huv
  · exact False.elim huv
  · exact color_del_connL ht x c' r' huv
  · rcases (show b = 2 from huv) with rfl
    rw [Sym2.eq_swap]; exact color_del_capR ht1 y
  · exact False.elim huv
  · exact color_del_cycleR ht1 huv
  · exact color_del_connR ht y c' r' huv
  · rcases (show b = 0 ∨ b = 1 from huv) with rfl | rfl
    · rw [Sym2.eq_swap]; exact color_del_capW0 ht c r
    · rw [Sym2.eq_swap]; exact color_del_capW1 ht c r
  · rw [Sym2.eq_swap]; exact color_del_connL ht x' c r huv
  · rw [Sym2.eq_swap]; exact color_del_connR ht y' c r huv
  · exact False.elim huv

/- ### Section E: Degree lower bound, 5-criticality, and the main theorem -/

open scoped Classical in
lemma degree_ge {t : ℕ} (ht : 3 ≤ t) (v : V t) :
    t + 3 ≤ (G' t (by omega)).degree v := by
  have ht0 : 0 < t := by omega
  have ht1 : 1 ≤ t := by omega
  have hcard : ∀ (w : V t) {ι : Type} [Fintype ι] (f : ι → V t),
      Function.Injective f → (∀ i, (G' t ht0).Adj w (f i)) →
      Fintype.card ι ≤ (G' t ht0).degree w := by
    intro w ι _ f hinj hadj
    let e : ι ↪ (G' t ht0).neighborSet w :=
      ⟨fun i => ⟨f i, hadj i⟩, fun _ _ h => hinj (congrArg Subtype.val h)⟩
    have h := Fintype.card_le_of_embedding e
    rwa [card_neighborSet_eq_degree] at h
  have hstep_ne : ∀ u : Fin (4 * t + 1), u + 1 ≠ u - 1 := by
    intro u h
    have h1 : (1 : Fin (4 * t + 1)) + 1 = 0 := by
      have := congrArg (fun z => z - (u - 1)) h
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    have hone : (1 : Fin (4 * t + 1)).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    have hval := congrArg Fin.val h1
    rw [Fin.val_add, hone, Nat.mod_eq_of_lt (by omega)] at hval
    simp at hval
  rcases v with a | x | y | ⟨c, r⟩
  · fin_cases a <;> dsimp
    · have := hcard (root 0) (fun cr : Fin 4 × Fin t => mid cr.1 cr.2)
        (fun ⟨c1, r1⟩ ⟨c2, r2⟩ h => by
          simp only [mid, Sum.inr.injEq, Prod.mk.injEq] at h
          exact Prod.ext h.1 h.2)
        (fun _ => by simp [G', G'Adj])
      simp only [Fintype.card_prod, Fintype.card_fin] at this
      exact le_trans (by omega) this
    · have := hcard (root 1) (fun cr : Fin 4 × Fin t => mid cr.1 cr.2)
        (fun ⟨c1, r1⟩ ⟨c2, r2⟩ h => by
          simp only [mid, Sum.inr.injEq, Prod.mk.injEq] at h
          exact Prod.ext h.1 h.2)
        (fun _ => by simp [G', G'Adj])
      simp only [Fintype.card_prod, Fintype.card_fin] at this
      exact le_trans (by omega) this
    · have := hcard (root 2) (fun y : Fin (4 * t + 1) => right y)
        (fun p q h => by cases h; rfl)
        (fun _ => by simp [G', G'Adj])
      simp only [Fintype.card_fin] at this
      exact le_trans (by omega) this
    · have := hcard (root 3) (fun x : Fin (4 * t + 1) => left x)
        (fun p q h => by cases h; rfl)
        (fun _ => by simp [G', G'Adj])
      simp only [Fintype.card_fin] at this
      exact le_trans (by omega) this
  · let f : Fin 3 ⊕ Fin t → V t
      | .inl 0 => root 3
      | .inl 1 => left (x + 1)
      | .inl 2 => left (x - 1)
      | .inr r => mid (blk t x + 2) r
    have hne12 : x + 1 ≠ x - 1 := hstep_ne x
    have := hcard (left x) f
      (fun p q h => by
        rcases p with a | p <;> rcases q with b | q
        · fin_cases a <;> fin_cases b <;> dsimp [f] at h
          · rfl
          · cases h
          · cases h
          · cases h
          · rfl
          · exact absurd (Sum.inl.inj (Sum.inr.inj h)) hne12
          · cases h
          · exact absurd (Sum.inl.inj (Sum.inr.inj h)) hne12.symm
          · rfl
        · fin_cases a <;> cases h
        · fin_cases b <;> cases h
        · simp only [f] at h; cases h; rfl)
      (fun p => by
        rcases p with a | r
        · fin_cases a
          · simp [f, G', G'Adj]
          · exact (cycAdj_step_iff ht1).mpr (Or.inl rfl)
          · exact (cycAdj_step_iff ht1).mpr (Or.inr (sub_add_cancel x 1))
        · exact Or.inl ((show ∀ b : Fin 4, b = b + 2 + 2 by decide) (blk t x)))
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    exact le_trans (by omega) this
  · let f : Fin 3 ⊕ Fin t → V t
      | .inl 0 => root 2
      | .inl 1 => right (y + 1)
      | .inl 2 => right (y - 1)
      | .inr r => mid (blk t y) r
    have hne12 : y + 1 ≠ y - 1 := hstep_ne y
    have := hcard (right y) f
      (fun p q h => by
        rcases p with a | p <;> rcases q with b | q
        · fin_cases a <;> fin_cases b <;> dsimp [f] at h
          · rfl
          · cases h
          · cases h
          · cases h
          · rfl
          · exact absurd (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))) hne12
          · cases h
          · exact absurd (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))) hne12.symm
          · rfl
        · fin_cases a <;> cases h
        · fin_cases b <;> cases h
        · simp only [f] at h; cases h; rfl)
      (fun p => by
        rcases p with a | r
        · fin_cases a
          · simp [f, G', G'Adj]
          · exact (cycAdj_step_iff ht1).mpr (Or.inl rfl)
          · exact (cycAdj_step_iff ht1).mpr (Or.inr (sub_add_cancel y 1))
        · exact Or.inl rfl)
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    exact le_trans (by omega) this
  · let f : Fin 2 ⊕ Fin t ⊕ Fin t → V t
      | .inl 0 => root 0
      | .inl 1 => root 1
      | .inr (.inl p) => left (emb t (c + 2) p)
      | .inr (.inr q) => right (emb t c q)
    have := hcard (mid c r) f
      (fun p q h => by
        rcases p with a | p | p <;> rcases q with b | q | q
        · fin_cases a <;> fin_cases b <;> dsimp [f] at h
          · rfl
          · exact absurd (Sum.inl.inj h) (by decide)
          · exact absurd (Sum.inl.inj h) (by decide)
          · rfl
        · fin_cases a <;> cases h
        · fin_cases a <;> cases h
        · fin_cases b <;> cases h
        · simp only [f] at h
          have he : emb t (c + 2) p = emb t (c + 2) q := Sum.inl.inj (Sum.inr.inj h)
          have := congrArg (idx t ht0) he
          rw [idx_emb, idx_emb] at this
          rw [this]
        · cases h
        · fin_cases b <;> cases h
        · cases h
        · simp only [f] at h
          have he : emb t c p = emb t c q := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
          have := congrArg (idx t ht0) he
          rw [idx_emb, idx_emb] at this
          rw [this])
      (fun p => by
        rcases p with a | p | q
        · fin_cases a <;> simp [f, G', G'Adj]
        · exact Or.inl (blk_emb t (c + 2) p)
        · exact Or.inl (blk_emb t c q))
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    exact le_trans (by omega) this

open scoped Classical in
lemma isKCritical5_of_edge_critical {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) (m : ℕ) (hm : 0 < m)
    (hdeg : ∀ v, m ≤ H.degree v)
    (hn : ¬ H.Colorable 4)
    (hdel : ∀ e ∈ H.edgeSet, (H.deleteEdges {e}).Colorable 4) :
    Erdos1032.IsKCritical H 5 ∧ m ≤ H.minDegree := by
  have neighbor (v : W) : ∃ w, H.Adj v w :=
    (H.degree_pos_iff_exists_adj v).mp (lt_of_lt_of_le hm (hdeg v))
  have chrom : H.chromaticNumber = 5 := by
    apply (chromaticNumber_eq_iff_colorable_not_colorable (n := 4)).mpr
    refine ⟨?_, hn⟩
    let v : W := Classical.arbitrary W
    obtain ⟨w, hvw⟩ := neighbor v
    obtain ⟨c⟩ := hdel s(v, w) hvw
    refine ⟨Coloring.mk (fun x => if x = v then Fin.last 4 else (c x).castSucc) ?_⟩
    intro x y hxy
    by_cases hx : x = v
    · have hy : y ≠ v := fun hy => hxy.ne (hx.trans hy.symm)
      simpa only [if_pos hx, if_neg hy] using (Fin.castSucc_ne_last (c y)).symm
    by_cases hy : y = v
    · simpa only [if_neg hx, if_pos hy] using Fin.castSucc_ne_last (c x)
    have hh : (H.deleteEdges {s(v, w)}).Adj x y :=
      deleteEdges_adj.mpr ⟨hxy, by simp [hx, hy]⟩
    simpa [hx, hy] using c.valid hh
  refine ⟨⟨⟨chrom, ?_⟩, ?_⟩, H.le_minDegree_of_forall_le_degree m hdeg⟩
  · intro v
    obtain ⟨w, hvw⟩ := neighbor v
    obtain ⟨c⟩ := hdel s(v, w) hvw
    let K := (⊤ : H.Subgraph).deleteVerts {v}
    have hc : K.coe.Colorable 4 := by
      refine ⟨Coloring.mk (fun x => c x.val) ?_⟩
      intro x y hxy
      have hx : (x : W) ≠ v := x.property.2
      have hy : (y : W) ≠ v := y.property.2
      apply c.valid
      exact deleteEdges_adj.mpr ⟨K.adj_sub hxy, by simp [hx, hy]⟩
    change K.coe.chromaticNumber < (⊤ : H.Subgraph).coe.chromaticNumber
    have horig : H.chromaticNumber ≤ (⊤ : H.Subgraph).coe.chromaticNumber :=
      chromaticNumber_mono_of_hom (Subgraph.topIso (G := H)).symm.toHom
    exact lt_of_le_of_lt hc.chromaticNumber_le (lt_of_lt_of_le (by rw [chrom]; decide) horig)
  · intro e he
    change (H.deleteEdges {e}).chromaticNumber < H.chromaticNumber
    exact lt_of_le_of_lt (hdel e he).chromaticNumber_le (by rw [chrom]; decide)

open scoped Classical in
theorem build (t : ℕ) (ht : 3 ≤ t) :
    ∃ G : SimpleGraph (Fin (12 * t + 6)),
      Erdos1032.IsKCritical G 5 ∧ t + 3 ≤ G.minDegree := by
  have ht0 : 0 < t := by omega
  let n := 12 * t + 6
  have card : Fintype.card (V t) = n := by
    simp only [V, n, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  let e : Fin n ≃ V t := (Fintype.equivFinOfCardEq card).symm
  let G : SimpleGraph (Fin n) := (G' t ht0).comap e
  let iso : G ≃g G' t ht0 := SimpleGraph.Iso.comap e _
  have : Nonempty (Fin n) := ⟨e.symm (root 0)⟩
  refine ⟨G, isKCritical5_of_edge_critical G (t + 3) (by omega) ?_ ?_ ?_⟩
  · intro v
    calc
      t + 3 ≤ (G' t ht0).degree (e v) := degree_ge ht (e v)
      _ = G.degree v := iso.degree_eq v
  · intro hc
    exact not_colorable_G' (by omega) (hc.of_hom iso.symm.toHom)
  · refine Sym2.ind fun u v huv => ?_
    obtain ⟨c⟩ := all_edges_critical ht s(e u, e v) huv
    refine ⟨Coloring.mk (fun x => c (e x)) (fun {a b} hab =>
      c.valid (deleteEdges_adj.mpr ⟨hab.1, ?_⟩))⟩
    intro he
    apply (deleteEdges_adj.mp hab).2
    change s(e a, e b) = s(e u, e v) at he
    rcases Sym2.eq_iff.mp he with h | h
    · exact Sym2.eq_iff.mpr (.inl ⟨e.injective h.1, e.injective h.2⟩)
    · exact Sym2.eq_iff.mpr (.inr ⟨e.injective h.1, e.injective h.2⟩)

end OMA.Five1032

theorem parent_main : type_of% @Erdos1032.erdos_1032.variants.five := by
  classical
  refine ⟨1 / 12, by norm_num, Filter.frequently_atTop.mpr ?_⟩
  intro N
  let t := N + 3
  let n := 12 * t + 6
  obtain ⟨G, hG, hdeg⟩ := OMA.Five1032.build t (by omega)
  refine ⟨n, by dsimp [n, t]; omega, G, hG, ?_⟩
  have hR : ((t + 3 : ℕ) : ℝ) ≤ (G.minDegree : ℝ) := by exact_mod_cast hdeg
  dsimp [n]
  push_cast at hR ⊢
  linarith

namespace OMA.Five1032Step

open SimpleGraph
open scoped Classical

theorem explicit_of_critical {n : ℕ} (G : SimpleGraph (Fin n)) (hG : Erdos1032.IsKCritical G 5) :
    (¬ ∃ f : Fin n → Fin 4, ∀ u v, G.Adj u v → f u ≠ f v) ∧
    (∃ f : Fin n → Fin 5, ∀ u v, G.Adj u v → f u ≠ f v) ∧
    (∀ u v : Fin n, G.Adj u v →
      ∃ f : Fin n → Fin 4, ∀ x y : Fin n, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y) := by
  obtain ⟨⟨hchi, -⟩, hedge⟩ := hG
  have e54 : ((5:ℕ):ℕ∞) = ((4:ℕ):ℕ∞) + 1 := Nat.cast_succ 4
  have h4 : ¬ G.Colorable 4 := by
    intro hc
    have h := hc.chromaticNumber_le
    rw [hchi, e54] at h
    exact absurd h (not_le.mpr (ENat.lt_add_one_iff (ENat.natCast_ne_top 4) |>.mpr le_rfl))
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    exact h4 ⟨Coloring.mk f (fun h => hf _ _ h)⟩
  · have hc : G.Colorable 5 := chromaticNumber_le_iff_colorable.mp (le_of_eq hchi)
    obtain ⟨C⟩ := hc
    exact ⟨C, fun u v h => C.valid h⟩
  · intro u v huv
    have hlt : (G.deleteEdges {s(u, v)}).chromaticNumber < G.chromaticNumber :=
      hedge _ (G.mem_edgeSet.mpr huv)
    rw [hchi, e54] at hlt
    have hle : (G.deleteEdges {s(u, v)}).chromaticNumber ≤ ((4:ℕ):ℕ∞) :=
      (ENat.lt_add_one_iff (ENat.natCast_ne_top 4)).mp hlt
    obtain ⟨C⟩ := chromaticNumber_le_iff_colorable.mp hle
    refine ⟨C, fun x y hxy hne => C.valid ?_⟩
    exact deleteEdges_adj.mpr ⟨hxy, fun h => hne (Set.mem_singleton_iff.mp h)⟩

theorem degree_bound (t : ℕ) (G : SimpleGraph (Fin (12 * t + 6))) (h : t + 3 ≤ G.minDegree)
    (v : Fin (12 * t + 6)) :
    12 * t + 6 ≤ 12 * (Finset.univ.filter fun w : Fin (12 * t + 6) => G.Adj v w).card := by
  have h1 : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
  have h2 : G.degree v = (Finset.univ.filter fun w : Fin (12 * t + 6) => G.Adj v w).card := by
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  calc 12 * t + 6 ≤ 12 * (t + 3) := by omega
    _ ≤ 12 * G.minDegree := Nat.mul_le_mul_left 12 h
    _ ≤ 12 * G.degree v := Nat.mul_le_mul_left 12 h1
    _ = _ := by rw [h2]

end OMA.Five1032Step

theorem OMA.solution : OMA.R_Erdos1032_erdos_1032_variants_five_R1.H2 := by
  refine ⟨12, by norm_num, fun N => ?_⟩
  obtain ⟨G, hG, hdeg⟩ := OMA.Five1032.build (N + 3) (by omega)
  refine ⟨12 * (N + 3) + 6, by omega, G, ?_, OMA.Five1032Step.explicit_of_critical G hG⟩
  intro v
  exact OMA.Five1032Step.degree_bound (N + 3) G hdeg v
