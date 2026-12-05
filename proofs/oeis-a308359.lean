import OMAStatements.S_oeis_a308359

namespace OMA.P_oeis_a308359

open OMA.S_oeis_a308359
open Finset

/-- Reachability inside a finset of cells using 4-adjacent steps. -/
private def Reach (S : Finset (ℤ × ℤ)) (p q : ℤ × ℤ) : Prop :=
  Relation.ReflTransGen (fun a b => b ∈ S ∧ Adj a b) p q

/-- Column y-coordinates of S at column c. -/
private def cl (S : Finset (ℤ × ℤ)) (c : ℕ) : Finset ℤ :=
  (S.filter (fun p => p.1 = (c : ℤ))).image Prod.snd

/-- Build a cell finset from column y-sets on 0 .. w-1. -/
private def mkP (w : ℕ) (col : ℕ → Finset ℤ) : Finset (ℤ × ℤ) :=
  (range w).biUnion fun c => (col c).image fun y => ((c : ℤ), y)

private lemma mem_cl {S : Finset (ℤ × ℤ)} {c : ℕ} {y : ℤ} :
    y ∈ cl S c ↔ ((c : ℤ), y) ∈ S := by
  simp only [cl, mem_image, mem_filter, Prod.exists]
  constructor
  · rintro ⟨x, y', ⟨hmem, rfl⟩, rfl⟩
    exact hmem
  · intro h
    exact ⟨(c : ℤ), y, ⟨h, rfl⟩, rfl⟩

private lemma mem_mkP {w : ℕ} {col : ℕ → Finset ℤ} {p : ℤ × ℤ} :
    p ∈ mkP w col ↔ ∃ c < w, p.1 = (c : ℤ) ∧ p.2 ∈ col c := by
  simp only [mkP, mem_biUnion, mem_range, mem_image]
  constructor
  · rintro ⟨c, hc, y, hy, rfl⟩
    exact ⟨c, hc, rfl, hy⟩
  · rintro ⟨c, hc, h1, h2⟩
    refine ⟨c, hc, p.2, h2, ?_⟩
    exact Prod.ext h1.symm rfl

private lemma pair_mem_mkPoly {w : ℕ} {col : ℕ → Finset ℤ} {c : ℕ} (hc : c < w) {y : ℤ} :
    ((c : ℤ), y) ∈ mkP w col ↔ y ∈ col c := by
  rw [mem_mkP]
  constructor
  · rintro ⟨c', _, h1, h2⟩
    have : c = c' := Int.ofNat.inj h1
    subst this
    exact h2
  · intro hy
    exact ⟨c, hc, rfl, hy⟩

private lemma cl_mkP {w : ℕ} {col : ℕ → Finset ℤ} {c : ℕ} (hc : c < w) :
    cl (mkP w col) c = col c := by
  ext y
  rw [mem_cl, pair_mem_mkPoly hc]

private lemma mkP_cl {w : ℕ} {S : Finset (ℤ × ℤ)}
    (hx : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < (w : ℤ)) :
    mkP w (cl S) = S := by
  ext p
  rw [mem_mkP]
  constructor
  · rintro ⟨c, _, h1, h2⟩
    rw [mem_cl] at h2
    have hp : p = ((c : ℤ), p.2) := Prod.ext h1 rfl
    rw [hp]
    exact h2
  · intro hp
    have ⟨h0, hlt⟩ := hx p hp
    refine ⟨p.1.toNat, by omega, by omega, ?_⟩
    rw [mem_cl]
    have hp' : ((p.1.toNat : ℤ), p.2) = p := Prod.ext (by omega) rfl
    rw [hp']
    exact hp

private lemma card_mkP (w : ℕ) (col : ℕ → Finset ℤ) :
    (mkP w col).card = ∑ c ∈ range w, (col c).card := by
  unfold mkP
  rw [card_biUnion]
  · refine sum_congr rfl fun c _ => ?_
    exact card_image_of_injective _ fun y₁ y₂ h => (Prod.mk.inj h).2
  · intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro p hp₁ hp₂
    simp only [mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨y₁, _, rfl⟩
    rcases hp₂ with ⟨y₂, _, h⟩
    exact hne (Int.ofNat.inj (Prod.mk.inj h).1).symm

/-! ## Basic properties of `Adj` and `Reach` -/

private lemma adj_symm {a b : ℤ × ℤ} (h : Adj a b) : Adj b a := by
  unfold Adj at h ⊢
  rw [abs_sub_comm b.1 a.1, abs_sub_comm b.2 a.2]
  exact h

private lemma adj_horiz (x y : ℤ) : Adj (x, y) (x + 1, y) := by
  unfold Adj
  simp

private lemma adj_vert (x y : ℤ) : Adj (x, y) (x, y + 1) := by
  unfold Adj
  simp

private lemma reach_symm {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (hp : p ∈ S) (h : Reach S p q) :
    Reach S q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hpb hbc ih =>
    have hb : b ∈ S := by
      cases hpb with
      | refl => exact hp
      | tail _ hstep => exact hstep.1
    exact Relation.ReflTransGen.head ⟨hb, adj_symm hbc.2⟩ ih

private lemma reach_step_horiz {S : Finset (ℤ × ℤ)} {x y : ℤ}
    (h1 : (x, y) ∈ S) (h2 : (x + 1, y) ∈ S) :
    Reach S (x, y) (x + 1, y) ∧ Reach S (x + 1, y) (x, y) := by
  have hfwd : Reach S (x, y) (x + 1, y) :=
    Relation.ReflTransGen.single ⟨h2, adj_horiz x y⟩
  exact ⟨hfwd, reach_symm h1 hfwd⟩

private lemma reach_step_vert {S : Finset (ℤ × ℤ)} {x y : ℤ}
    (h1 : (x, y) ∈ S) (h2 : (x, y + 1) ∈ S) :
    Reach S (x, y) (x, y + 1) ∧ Reach S (x, y + 1) (x, y) := by
  have hfwd : Reach S (x, y) (x, y + 1) :=
    Relation.ReflTransGen.single ⟨h2, adj_vert x y⟩
  exact ⟨hfwd, reach_symm h1 hfwd⟩

/-- Discrete IVT on x-coordinates along a 4-connected path. -/
private lemma path_hits_col {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (hp : p ∈ S) (h : Reach S p q)
    (x : ℤ) (hx1 : p.1 ≤ x) (hx2 : x ≤ q.1) : ∃ r ∈ S, r.1 = x := by
  induction h with
  | refl =>
    exact ⟨p, hp, by omega⟩
  | @tail b c _ hbc ih =>
    by_cases hbx : x ≤ b.1
    · exact ih hbx
    · have hadj : |b.1 - c.1| + |b.2 - c.2| = 1 := hbc.2
      have hdiff : c.1 ≤ b.1 + 1 := by
        have := abs_nonneg (b.2 - c.2)
        have h1 : |b.1 - c.1| ≤ 1 := by linarith
        rw [abs_le] at h1
        omega
      exact ⟨c, hbc.1, by omega⟩

/-- Adjacent columns along a path share a common y-coordinate. -/
private lemma adj_col_inter_of_reach {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (hp : p ∈ S)
    (h : Reach S p q) {c : ℤ} (h1 : p.1 ≤ c) (h2 : c + 1 ≤ q.1) :
    ∃ y : ℤ, (c, y) ∈ S ∧ (c + 1, y) ∈ S := by
  induction h with
  | refl => omega
  | @tail b d hpb hbd ih =>
    by_cases hbc : c + 1 ≤ b.1
    · exact ih hbc
    · have hb : b ∈ S := by
        cases hpb with
        | refl => exact hp
        | tail _ hstep => exact hstep.1
      have hadj : |b.1 - d.1| + |b.2 - d.2| = 1 := hbd.2
      have h1' : |b.1 - d.1| ≤ 1 := by linarith [abs_nonneg (b.2 - d.2)]
      rw [abs_le] at h1'
      have hb1 : b.1 = c := by omega
      have hd1 : d.1 = c + 1 := by omega
      have hy : b.2 = d.2 := by
        have habs : |b.1 - d.1| = 1 := by rw [hb1, hd1]; norm_num
        have hy0 : |b.2 - d.2| = 0 := by linarith
        exact sub_eq_zero.mp (abs_eq_zero.mp hy0)
      refine ⟨b.2, ?_, ?_⟩
      · convert hb using 1; exact Prod.ext hb1.symm rfl
      · convert hbd.1 using 1; exact Prod.ext hd1.symm hy

/-- Vertical bridge: a path crossing from y <= z to y > z uses a vertical edge (k, z)-(k, z+1). -/
private lemma exists_vertical_bridge {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (hp : p ∈ S)
    (h : Reach S p q) {z : ℤ} (h1 : p.2 ≤ z) (h2 : z < q.2) :
    ∃ k : ℤ, (k, z) ∈ S ∧ (k, z + 1) ∈ S := by
  induction h with
  | refl => omega
  | @tail b d hpb hbd ih =>
    by_cases hbz : z < b.2
    · exact ih hbz
    · have hb : b ∈ S := by
        cases hpb with
        | refl => exact hp
        | tail _ hstep => exact hstep.1
      have hadj : |b.1 - d.1| + |b.2 - d.2| = 1 := hbd.2
      have h2' : |b.2 - d.2| ≤ 1 := by linarith [abs_nonneg (b.1 - d.1)]
      rw [abs_le] at h2'
      have hb2 : b.2 = z := by omega
      have hd2 : d.2 = z + 1 := by omega
      have hx : b.1 = d.1 := by
        have habs : |b.2 - d.2| = 1 := by rw [hb2, hd2]; norm_num
        have hx0 : |b.1 - d.1| = 0 := by linarith
        exact sub_eq_zero.mp (abs_eq_zero.mp hx0)
      refine ⟨b.1, ?_, ?_⟩
      · convert hb using 1; exact Prod.ext rfl hb2.symm
      · convert hbd.1 using 1; exact Prod.ext hx hd2.symm

/-- General connectivity criterion for mkP. -/
private lemma connected_mkPoly {w : ℕ} {col : ℕ → Finset ℤ}
    (hvert : ∀ c < w, ∀ y₁ ∈ col c, ∀ y₂ ∈ col c, Reach (mkP w col) (c, y₁) (c, y₂))
    (hstep : ∀ c, c + 1 < w → ∃ y, y ∈ col c ∧ y ∈ col (c + 1)) :
    ∀ p ∈ mkP w col, ∀ q ∈ mkP w col, Reach (mkP w col) p q := by
  have hle : ∀ d : ℕ, ∀ c₁ c₂ : ℕ, c₁ ≤ c₂ → c₂ < w → c₂ - c₁ = d →
      ∀ y₁ ∈ col c₁, ∀ y₂ ∈ col c₂, Reach (mkP w col) (c₁, y₁) (c₂, y₂) := by
    intro d
    induction d with
    | zero =>
      intro c₁ c₂ hle hc2 hd y₁ hy₁ y₂ hy₂
      have heq : c₁ = c₂ := by omega
      subst heq
      exact hvert c₁ hc2 y₁ hy₁ y₂ hy₂
    | succ d ih =>
      intro c₁ c₂ hle hc2 hd y₁ hy₁ y₂ hy₂
      have hc1_lt : c₁ + 1 < w := by omega
      rcases hstep c₁ hc1_lt with ⟨ym, hym1, hym2⟩
      have h1 : Reach (mkP w col) (c₁, y₁) (c₁, ym) :=
        hvert c₁ (by omega) y₁ hy₁ ym hym1
      have h2 : Reach (mkP w col) (c₁, ym) (((c₁ + 1 : ℕ) : ℤ), ym) := by
        have hm1 : ((c₁ : ℤ), ym) ∈ mkP w col := (pair_mem_mkPoly (by omega)).mpr hym1
        have hm2 : (((c₁ + 1 : ℕ) : ℤ), ym) ∈ mkP w col := (pair_mem_mkPoly hc1_lt).mpr hym2
        rw [Nat.cast_add, Nat.cast_one] at hm2 ⊢
        exact (reach_step_horiz hm1 hm2).1
      have h3 : Reach (mkP w col) (((c₁ + 1 : ℕ) : ℤ), ym) (c₂, y₂) :=
        ih (c₁ + 1) c₂ (by omega) hc2 (by omega) ym hym2 y₂ hy₂
      exact (h1.trans h2).trans h3
  intro p hp q hq
  rw [mem_mkP] at hp hq
  rcases hp with ⟨c₁, hc₁, hp1, hp2⟩
  rcases hq with ⟨c₂, hc₂, hq1, hq2⟩
  have hp_eq : p = ((c₁ : ℤ), p.2) := Prod.ext hp1 rfl
  have hq_eq : q = ((c₂ : ℤ), q.2) := Prod.ext hq1 rfl
  rw [hp_eq, hq_eq]
  rcases le_total c₁ c₂ with h | h
  · exact hle (c₂ - c₁) c₁ c₂ h hc₂ rfl p.2 hp2 q.2 hq2
  · have hr := hle (c₁ - c₂) c₂ c₁ h hc₁ rfl q.2 hq2 p.2 hp2
    exact reach_symm ((pair_mem_mkPoly hc₂).mpr hq2) hr

/-! ## Explicit parametrization of the three polyomino families -/

private lemma vert_singleton {w : ℕ} {col : ℕ → Finset ℤ} {c : ℕ} (y : ℤ)
    (h : col c = {y}) :
    ∀ y₁ ∈ col c, ∀ y₂ ∈ col c, Reach (mkP w col) (c, y₁) (c, y₂) := by
  intro y₁ hy₁ y₂ hy₂
  rw [h, mem_singleton] at hy₁ hy₂
  subst hy₁; subst hy₂
  exact Relation.ReflTransGen.refl

private lemma vert_pair {w : ℕ} {col : ℕ → Finset ℤ} {c : ℕ} (hc : c < w) (a : ℤ)
    (h : col c = {a, a + 1}) :
    ∀ y₁ ∈ col c, ∀ y₂ ∈ col c, Reach (mkP w col) (c, y₁) (c, y₂) := by
  have ha0 : ((c : ℤ), a) ∈ mkP w col :=
    (pair_mem_mkPoly hc).mpr (by rw [h]; simp)
  have ha1 : ((c : ℤ), a + 1) ∈ mkP w col :=
    (pair_mem_mkPoly hc).mpr (by rw [h]; simp)
  have hstep := reach_step_vert ha0 ha1
  intro y₁ hy₁ y₂ hy₂
  rw [h] at hy₁ hy₂
  simp only [mem_insert, mem_singleton] at hy₁ hy₂
  rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact hstep.1
  · exact hstep.2
  · exact Relation.ReflTransGen.refl

private lemma vert_triple {w : ℕ} {col : ℕ → Finset ℤ} {c : ℕ} (hc : c < w)
    (h : col c = {0, 1, 2}) :
    ∀ y₁ ∈ col c, ∀ y₂ ∈ col c, Reach (mkP w col) (c, y₁) (c, y₂) := by
  have h0 : ((c : ℤ), (0 : ℤ)) ∈ mkP w col :=
    (pair_mem_mkPoly hc).mpr (by rw [h]; simp)
  have h1 : ((c : ℤ), (1 : ℤ)) ∈ mkP w col :=
    (pair_mem_mkPoly hc).mpr (by rw [h]; simp)
  have h2 : ((c : ℤ), (2 : ℤ)) ∈ mkP w col :=
    (pair_mem_mkPoly hc).mpr (by rw [h]; simp)
  have h01 := reach_step_vert h0 (by simpa using h1)
  have h12 := reach_step_vert h1 (by simpa using h2)
  intro y₁ hy₁ y₂ hy₂
  rw [h] at hy₁ hy₂
  simp only [mem_insert, mem_singleton] at hy₁ hy₂
  rcases hy₁ with rfl | rfl | rfl <;> rcases hy₂ with rfl | rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact h01.1
  · exact h01.1.trans h12.1
  · exact h01.2
  · exact Relation.ReflTransGen.refl
  · exact h12.1
  · exact h12.2.trans h01.2
  · exact h12.2
  · exact Relation.ReflTransGen.refl

/-! ### Family A: one column of size 3 -/

private def colA (c : ℕ) (yL yR : ℤ) (k : ℕ) : Finset ℤ :=
  if k = c then {0, 1, 2} else if k < c then {yL} else {yR}

private def domA (w : ℕ) : Finset (ℕ × ℤ × ℤ) :=
  (range w).biUnion fun c =>
    ((if c = 0 then ({0} : Finset ℤ) else {0, 1, 2}) ×ˢ
      (if c + 1 = w then ({0} : Finset ℤ) else {0, 1, 2})).image fun p => (c, p.1, p.2)

private def polysA (w : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (domA w).image fun t => mkP w (colA t.1 t.2.1 t.2.2)

private lemma mem_domA {w c : ℕ} {yL yR : ℤ} :
    (c, yL, yR) ∈ domA w ↔
      c < w ∧
      (if c = 0 then yL = 0 else yL ∈ ({0, 1, 2} : Finset ℤ)) ∧
      (if c + 1 = w then yR = 0 else yR ∈ ({0, 1, 2} : Finset ℤ)) := by
  simp only [domA, mem_biUnion, mem_range, mem_image, mem_product,
    Prod.exists]
  constructor
  · rintro ⟨c', hc', yL', yR', ⟨hL, hR⟩, hEq⟩
    have hcEq : c' = c := (Prod.mk.inj hEq).1
    have hLEq : yL' = yL := (Prod.mk.inj (Prod.mk.inj hEq).2).1
    have hREq : yR' = yR := (Prod.mk.inj (Prod.mk.inj hEq).2).2
    subst hcEq; subst hLEq; subst hREq
    refine ⟨hc', ?_, ?_⟩
    · split_ifs at hL ⊢
      · exact mem_singleton.mp hL
      · exact hL
    · split_ifs at hR ⊢
      · exact mem_singleton.mp hR
      · exact hR
  · rintro ⟨hc, hL, hR⟩
    refine ⟨c, hc, yL, yR, ⟨?_, ?_⟩, rfl⟩
    · split_ifs at hL ⊢
      · exact mem_singleton.mpr hL
      · exact hL
    · split_ifs at hR ⊢
      · exact mem_singleton.mpr hR
      · exact hR

private lemma polysA_subset (w : ℕ) (hw : 3 ≤ w) :
    ∀ S ∈ polysA w, S ∈ polySet (w + 2) w := by
  intro S hS
  rw [polysA, mem_image] at hS
  rcases hS with ⟨⟨c, yL, yR⟩, ht, rfl⟩
  dsimp only
  rw [mem_domA] at ht
  rcases ht with ⟨hc, hL, hR⟩
  have hyL_mem : yL ∈ ({0, 1, 2} : Finset ℤ) := by
    by_cases h0 : c = 0
    · rw [if_pos h0] at hL; rw [hL]; simp
    · rw [if_neg h0] at hL; exact hL
  have hyR_mem : yR ∈ ({0, 1, 2} : Finset ℤ) := by
    by_cases hw' : c + 1 = w
    · rw [if_pos hw'] at hR; rw [hR]; simp
    · rw [if_neg hw'] at hR; exact hR
  have hcol_card : ∀ k < w, (colA c yL yR k).card = if k = c then 3 else 1 := by
    intro k _
    unfold colA
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_mkP]
    calc ∑ k ∈ range w, (colA c yL yR k).card
        = ∑ k ∈ range w, (if k = c then 3 else 1) :=
          sum_congr rfl fun k hk => hcol_card k (mem_range.mp hk)
      _ = ∑ k ∈ range w, (1 + if k = c then 2 else 0) :=
          sum_congr rfl fun k _ => by split_ifs <;> omega
      _ = (∑ _ ∈ range w, 1) + ∑ k ∈ range w, (if k = c then 2 else 0) :=
          sum_add_distrib
      _ = w + 2 := by simp [mem_range.mpr hc]
  · intro p hp
    rw [mem_mkP] at hp
    rcases hp with ⟨k, _, hp1, hp2⟩
    refine ⟨by omega, ?_⟩
    unfold colA at hp2
    split_ifs at hp2
    · simp only [mem_insert, mem_singleton] at hp2; omega
    · rw [mem_singleton] at hp2; rw [hp2]
      simp only [mem_insert, mem_singleton] at hyL_mem; omega
    · rw [mem_singleton] at hp2; rw [hp2]
      simp only [mem_insert, mem_singleton] at hyR_mem; omega
  · have h0_ne : (colA c yL yR 0).Nonempty := by
      unfold colA; split_ifs <;> simp
    rcases h0_ne with ⟨y, hy⟩
    exact ⟨((0 : ℕ), y), (pair_mem_mkPoly (by omega)).mpr hy, rfl⟩
  · exact ⟨((c : ℤ), 0), (pair_mem_mkPoly hc).mpr (by simp [colA]), rfl⟩
  · apply connected_mkPoly
    · intro k hk
      by_cases hkc : k = c
      · exact vert_triple hk (by unfold colA; rw [if_pos hkc])
      · by_cases hlt : k < c
        · exact vert_singleton yL (by unfold colA; rw [if_neg hkc, if_pos hlt])
        · exact vert_singleton yR (by unfold colA; rw [if_neg hkc, if_neg hlt])
    · intro k hk
      by_cases hlt : k + 1 < c
      · exact ⟨yL, by unfold colA; rw [if_neg (by omega), if_pos (by omega)]; simp,
          by unfold colA; rw [if_neg (by omega), if_pos hlt]; simp⟩
      · by_cases heq : k + 1 = c
        · exact ⟨yL, by unfold colA; rw [if_neg (by omega), if_pos (by omega)]; simp,
            by unfold colA; rw [if_pos heq]; exact hyL_mem⟩
        · by_cases hkc : k = c
          · exact ⟨yR, by unfold colA; rw [if_pos hkc]; exact hyR_mem,
              by unfold colA; rw [if_neg (by omega), if_neg (by omega)]; simp⟩
          · exact ⟨yR, by unfold colA; rw [if_neg hkc, if_neg (by omega)]; simp,
              by unfold colA; rw [if_neg (by omega), if_neg (by omega)]; simp⟩
  · intro p hp
    rw [mem_mkP] at hp
    rcases hp with ⟨k, hk, hp1, _⟩
    omega
  · have hne : (colA c yL yR (w - 1)).Nonempty := by
      unfold colA; split_ifs <;> simp
    rcases hne with ⟨y, hy⟩
    exact ⟨(((w - 1 : ℕ) : ℤ), y), (pair_mem_mkPoly (by omega)).mpr hy, by omega⟩

private lemma card_polysA (k : ℕ) : (polysA (k + 3)).card = 9 * k + 15 := by
  have hinj : Set.InjOn (fun t : ℕ × ℤ × ℤ => mkP (k + 3) (colA t.1 t.2.1 t.2.2)) (domA (k + 3)) := by
    rintro ⟨c₁, yL₁, yR₁⟩ ht₁ ⟨c₂, yL₂, yR₂⟩ ht₂ hEq
    dsimp only at hEq
    rw [mem_coe, mem_domA] at ht₁ ht₂
    have hcol : ∀ m < k + 3, colA c₁ yL₁ yR₁ m = colA c₂ yL₂ yR₂ m := fun m hm => by
      calc colA c₁ yL₁ yR₁ m
          = cl (mkP (k + 3) (colA c₁ yL₁ yR₁)) m := (cl_mkP hm).symm
        _ = cl (mkP (k + 3) (colA c₂ yL₂ yR₂)) m := by rw [hEq]
        _ = colA c₂ yL₂ yR₂ m := cl_mkP hm
    have hc : c₁ = c₂ := by
      by_contra hne
      have h1 := hcol c₁ ht₁.1
      have h3 : (colA c₁ yL₁ yR₁ c₁).card = 3 := by simp [colA]
      have h2 : (colA c₂ yL₂ yR₂ c₁).card = 1 := by
        unfold colA; rw [if_neg hne]; split_ifs <;> simp
      rw [h1] at h3
      omega
    subst hc
    have hyL : yL₁ = yL₂ := by
      by_cases h0 : c₁ = 0
      · have a1 := ht₁.2.1; have a2 := ht₂.2.1
        rw [if_pos h0] at a1 a2; exact a1.trans a2.symm
      · have h1 := hcol 0 (by omega)
        unfold colA at h1
        rw [if_neg (Ne.symm h0), if_pos (by omega), if_neg (Ne.symm h0), if_pos (by omega)] at h1
        exact singleton_injective h1
    have hyR : yR₁ = yR₂ := by
      by_cases hw : c₁ + 1 = k + 3
      · have a1 := ht₁.2.2; have a2 := ht₂.2.2
        rw [if_pos hw] at a1 a2; exact a1.trans a2.symm
      · have h1 := hcol (k + 2) (by omega)
        unfold colA at h1
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h1
        exact singleton_injective h1
    rw [hyL, hyR]
  rw [polysA, card_image_of_injOn hinj]
  unfold domA
  rw [card_biUnion]
  · have hterm : ∀ c ∈ range (k + 3),
        (((if c = 0 then ({0} : Finset ℤ) else {0, 1, 2}) ×ˢ
          (if c + 1 = k + 3 then ({0} : Finset ℤ) else {0, 1, 2})).image
          fun p => (c, p.1, p.2)).card =
        (if c = 0 then 1 else 3) * (if c + 1 = k + 3 then 1 else 3) := by
      intro c _
      rw [card_image_of_injective _ (fun p q h =>
        Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj (Prod.mk.inj h).2).2)]
      rw [card_product]
      split_ifs <;> decide
    rw [sum_congr rfl hterm]
    rw [sum_range_succ', sum_range_succ]
    have h0 : (if (0 : ℕ) = 0 then 1 else 3) * (if 0 + 1 = k + 3 then 1 else 3) = 3 := by
      rw [if_pos rfl, if_neg (by omega)]
    have hlast : (if k + 1 + 1 = 0 then 1 else 3) * (if k + 1 + 1 + 1 = k + 3 then 1 else 3) = 3 := by
      rw [if_neg (by omega), if_pos (by omega)]
    have hmid : ∑ c ∈ range (k + 1),
        (if c + 1 = 0 then 1 else 3) * (if c + 1 + 1 = k + 3 then 1 else 3) = 9 * (k + 1) := by
      calc ∑ c ∈ range (k + 1),
            (if c + 1 = 0 then 1 else 3) * (if c + 1 + 1 = k + 3 then 1 else 3)
          = ∑ _ ∈ range (k + 1), 9 := by
            refine sum_congr rfl fun c hc => ?_
            rw [mem_range] at hc
            rw [if_neg (by omega), if_neg (by omega)]
        _ = 9 * (k + 1) := by simp [mul_comm]
    rw [h0, hlast, hmid]
    omega
  · intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro t ht₁ ht₂
    simp only [mem_image] at ht₁ ht₂
    rcases ht₁ with ⟨_, _, rfl⟩
    rcases ht₂ with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

/-! ### Family B2: two adjacent columns of size 2 -/

private def shape2a : Fin 3 → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 1

private def shape2b : Fin 3 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 0

private def colB2 (i : ℕ) (s : Fin 3) (yL yR : ℤ) (k : ℕ) : Finset ℤ :=
  if k = i then {shape2a s, shape2a s + 1}
  else if k = i + 1 then {shape2b s, shape2b s + 1}
  else if k < i then {yL}
  else {yR}

private def domB2 (w : ℕ) : Finset (ℕ × Fin 3 × ℤ × ℤ) :=
  (range (w - 1)).biUnion fun i =>
    (univ : Finset (Fin 3)).biUnion fun s =>
      ((if i = 0 then ({0} : Finset ℤ) else {shape2a s, shape2a s + 1}) ×ˢ
        (if i + 2 = w then ({0} : Finset ℤ) else {shape2b s, shape2b s + 1})).image
        fun p => (i, s, p.1, p.2)

private def polysB2 (w : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (domB2 w).image fun t => mkP w (colB2 t.1 t.2.1 t.2.2.1 t.2.2.2)

private lemma mem_domB2 {w i : ℕ} {s : Fin 3} {yL yR : ℤ} :
    (i, s, yL, yR) ∈ domB2 w ↔
      i < w - 1 ∧
      (if i = 0 then yL = 0 else yL ∈ ({shape2a s, shape2a s + 1} : Finset ℤ)) ∧
      (if i + 2 = w then yR = 0 else yR ∈ ({shape2b s, shape2b s + 1} : Finset ℤ)) := by
  simp only [domB2, mem_biUnion, mem_range, mem_univ, true_and,
    mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨i', hi', s', yL', yR', ⟨hL, hR⟩, hEq⟩
    have hiEq : i' = i := (Prod.mk.inj hEq).1
    have hsEq : s' = s := (Prod.mk.inj (Prod.mk.inj hEq).2).1
    have hLEq : yL' = yL := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2).1
    have hREq : yR' = yR := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2).2
    subst hiEq; subst hsEq; subst hLEq; subst hREq
    refine ⟨hi', ?_, ?_⟩
    · split_ifs at hL ⊢
      · exact mem_singleton.mp hL
      · exact hL
    · split_ifs at hR ⊢
      · exact mem_singleton.mp hR
      · exact hR
  · rintro ⟨hi, hL, hR⟩
    refine ⟨i, hi, s, yL, yR, ⟨?_, ?_⟩, rfl⟩
    · split_ifs at hL ⊢
      · exact mem_singleton.mpr hL
      · exact hL
    · split_ifs at hR ⊢
      · exact mem_singleton.mpr hR
      · exact hR

private lemma polysB2_subset (w : ℕ) (hw : 3 ≤ w) :
    ∀ S ∈ polysB2 w, S ∈ polySet (w + 2) w := by
  intro S hS
  rw [polysB2, mem_image] at hS
  rcases hS with ⟨⟨i, s, yL, yR⟩, ht, rfl⟩
  dsimp only
  rw [mem_domB2] at ht
  rcases ht with ⟨hi, hL, hR⟩
  have ha_nonneg : 0 ≤ shape2a s := by fin_cases s <;> decide
  have hb_nonneg : 0 ≤ shape2b s := by fin_cases s <;> decide
  have hcol_card : ∀ k < w, (colB2 i s yL yR k).card =
      if k = i then 2 else if k = i + 1 then 2 else 1 := by
    intro k _
    unfold colB2
    split_ifs
    · fin_cases s <;> decide
    · fin_cases s <;> decide
    · simp
    · simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_mkP]
    calc ∑ k ∈ range w, (colB2 i s yL yR k).card
        = ∑ k ∈ range w, (if k = i then 2 else if k = i + 1 then 2 else 1) :=
          sum_congr rfl fun k hk => hcol_card k (mem_range.mp hk)
      _ = ∑ k ∈ range w, (1 + (if k = i then 1 else 0) + (if k = i + 1 then 1 else 0)) :=
          sum_congr rfl fun k _ => by split_ifs <;> omega
      _ = ((∑ _ ∈ range w, 1) + ∑ k ∈ range w, (if k = i then 1 else 0)) +
            ∑ k ∈ range w, (if k = i + 1 then 1 else 0) := by
          rw [sum_add_distrib, sum_add_distrib]
      _ = w + 2 := by
          simp [mem_range.mpr (show i < w by omega),
            mem_range.mpr (show i + 1 < w by omega)]
  · intro p hp
    rw [mem_mkP] at hp
    rcases hp with ⟨k, _, hp1, hp2⟩
    refine ⟨by omega, ?_⟩
    unfold colB2 at hp2
    split_ifs at hp2
    · simp only [mem_insert, mem_singleton] at hp2; omega
    · simp only [mem_insert, mem_singleton] at hp2; omega
    · rw [mem_singleton] at hp2; rw [hp2]
      by_cases h0 : i = 0
      · omega
      · rw [if_neg h0] at hL; simp only [mem_insert, mem_singleton] at hL; omega
    · rw [mem_singleton] at hp2; rw [hp2]
      by_cases hw' : i + 2 = w
      · omega
      · rw [if_neg hw'] at hR; simp only [mem_insert, mem_singleton] at hR; omega
  · have hne : (colB2 i s yL yR 0).Nonempty := by
      unfold colB2; split_ifs <;> simp
    rcases hne with ⟨y, hy⟩
    exact ⟨((0 : ℕ), y), (pair_mem_mkPoly (by omega)).mpr hy, rfl⟩
  · fin_cases s
    · exact ⟨((i : ℤ), 0), (pair_mem_mkPoly (by omega)).mpr (by simp [colB2, shape2a]), rfl⟩
    · exact ⟨((i : ℤ), 0), (pair_mem_mkPoly (by omega)).mpr (by simp [colB2, shape2a]), rfl⟩
    · exact ⟨(((i + 1 : ℕ) : ℤ), 0), (pair_mem_mkPoly (by omega)).mpr
        (by unfold colB2; rw [if_neg (by omega), if_pos rfl]; simp [shape2b]), rfl⟩
  · apply connected_mkPoly
    · intro k hk
      by_cases hki : k = i
      · exact vert_pair hk (shape2a s) (by unfold colB2; rw [if_pos hki])
      · by_cases hki1 : k = i + 1
        · exact vert_pair hk (shape2b s) (by unfold colB2; rw [if_neg hki, if_pos hki1])
        · by_cases hlt : k < i
          · exact vert_singleton yL (by unfold colB2; rw [if_neg hki, if_neg hki1, if_pos hlt])
          · exact vert_singleton yR (by unfold colB2; rw [if_neg hki, if_neg hki1, if_neg hlt])
    · intro k hk
      by_cases h1 : k + 1 < i
      · exact ⟨yL,
          by unfold colB2; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp,
          by unfold colB2; rw [if_neg (by omega), if_neg (by omega), if_pos h1]; simp⟩
      · by_cases h2 : k + 1 = i
        · have hyL : yL ∈ ({shape2a s, shape2a s + 1} : Finset ℤ) := by
            rw [if_neg (by omega : i ≠ 0)] at hL; exact hL
          exact ⟨yL,
            by unfold colB2; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp,
            by unfold colB2; rw [if_pos h2]; exact hyL⟩
        · by_cases h3 : k = i
          · refine ⟨max (shape2a s) (shape2b s), ?_, ?_⟩
            · unfold colB2; rw [if_pos h3]; fin_cases s <;> decide
            · unfold colB2; rw [if_neg (by omega), if_pos (by omega)]; fin_cases s <;> decide
          · by_cases h4 : k = i + 1
            · have hyR : yR ∈ ({shape2b s, shape2b s + 1} : Finset ℤ) := by
                rw [if_neg (by omega : i + 2 ≠ w)] at hR; exact hR
              exact ⟨yR,
                by unfold colB2; rw [if_neg h3, if_pos h4]; exact hyR,
                by unfold colB2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp⟩
            · exact ⟨yR,
                by unfold colB2; rw [if_neg h3, if_neg h4, if_neg (by omega)]; simp,
                by unfold colB2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp⟩
  · intro p hp
    rw [mem_mkP] at hp
    rcases hp with ⟨k, hk, hp1, _⟩
    omega
  · have hne : (colB2 i s yL yR (w - 1)).Nonempty := by
      unfold colB2; split_ifs <;> simp
    rcases hne with ⟨y, hy⟩
    exact ⟨(((w - 1 : ℕ) : ℤ), y), (pair_mem_mkPoly (by omega)).mpr hy, by omega⟩

private lemma card_polysB2 (k : ℕ) : (polysB2 (k + 3)).card = 12 * k + 12 := by
  have hinj : Set.InjOn (fun t : ℕ × Fin 3 × ℤ × ℤ => mkP (k + 3) (colB2 t.1 t.2.1 t.2.2.1 t.2.2.2))
      (domB2 (k + 3)) := by
    rintro ⟨i₁, s₁, yL₁, yR₁⟩ ht₁ ⟨i₂, s₂, yL₂, yR₂⟩ ht₂ hEq
    dsimp only at hEq
    rw [mem_coe, mem_domB2] at ht₁ ht₂
    have hcol : ∀ m < k + 3, colB2 i₁ s₁ yL₁ yR₁ m = colB2 i₂ s₂ yL₂ yR₂ m := fun m hm => by
      calc colB2 i₁ s₁ yL₁ yR₁ m
          = cl (mkP (k + 3) (colB2 i₁ s₁ yL₁ yR₁)) m := (cl_mkP hm).symm
        _ = cl (mkP (k + 3) (colB2 i₂ s₂ yL₂ yR₂)) m := by rw [hEq]
        _ = colB2 i₂ s₂ yL₂ yR₂ m := cl_mkP hm
    have hcard_i : ∀ i s yL yR m, (colB2 i s yL yR m).card = 2 ↔ m = i ∨ m = i + 1 := by
      intro i s yL yR m
      unfold colB2
      split_ifs with h1 h2 h3
      · constructor
        · intro _; left; exact h1
        · intro _; fin_cases s <;> decide
      · constructor
        · intro _; right; exact h2
        · intro _; fin_cases s <;> decide
      · constructor
        · intro hc; simp at hc
        · intro h; omega
      · constructor
        · intro hc; simp at hc
        · intro h; omega
    have hi : i₁ = i₂ := by
      have h1 : i₁ = i₂ ∨ i₁ = i₂ + 1 := by
        rw [← hcard_i i₂ s₂ yL₂ yR₂ i₁, ← hcol i₁ (by omega), hcard_i]; left; rfl
      have h2 : i₂ = i₁ ∨ i₂ = i₁ + 1 := by
        rw [← hcard_i i₁ s₁ yL₁ yR₁ i₂, hcol i₂ (by omega), hcard_i]; left; rfl
      omega
    subst hi
    have hs : s₁ = s₂ := by
      have ha := hcol i₁ (by omega)
      have hb := hcol (i₁ + 1) (by omega)
      unfold colB2 at ha hb
      rw [if_pos rfl, if_pos rfl] at ha
      rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl] at hb
      fin_cases s₁ <;> fin_cases s₂ <;>
        first | rfl | (simp only [shape2a, shape2b] at ha hb; exfalso; revert ha hb; decide)
    subst hs
    have hyL : yL₁ = yL₂ := by
      by_cases h0 : i₁ = 0
      · have a1 := ht₁.2.1; have a2 := ht₂.2.1
        rw [if_pos h0] at a1 a2; exact a1.trans a2.symm
      · have h1 := hcol 0 (by omega)
        unfold colB2 at h1
        rw [if_neg (Ne.symm h0), if_neg (by omega), if_pos (by omega),
          if_neg (Ne.symm h0), if_neg (by omega), if_pos (by omega)] at h1
        exact singleton_injective h1
    have hyR : yR₁ = yR₂ := by
      by_cases hw : i₁ + 2 = k + 3
      · have a1 := ht₁.2.2; have a2 := ht₂.2.2
        rw [if_pos hw] at a1 a2; exact a1.trans a2.symm
      · have h1 := hcol (k + 2) (by omega)
        unfold colB2 at h1
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h1
        exact singleton_injective h1
    rw [hyL, hyR]
  rw [polysB2, card_image_of_injOn hinj]
  unfold domB2
  rw [card_biUnion]
  · have hterm : ∀ i ∈ range (k + 2),
        ((univ : Finset (Fin 3)).biUnion fun s =>
          ((if i = 0 then ({0} : Finset ℤ) else {shape2a s, shape2a s + 1}) ×ˢ
            (if i + 2 = k + 3 then ({0} : Finset ℤ) else {shape2b s, shape2b s + 1})).image
            fun p => (i, s, p.1, p.2)).card =
        3 * (if i = 0 then 1 else 2) * (if i + 2 = k + 3 then 1 else 2) := by
      intro i _
      rw [card_biUnion]
      · have hs : ∀ s ∈ (univ : Finset (Fin 3)),
            (((if i = 0 then ({0} : Finset ℤ) else {shape2a s, shape2a s + 1}) ×ˢ
              (if i + 2 = k + 3 then ({0} : Finset ℤ) else {shape2b s, shape2b s + 1})).image
              fun p => (i, s, p.1, p.2)).card =
            (if i = 0 then 1 else 2) * (if i + 2 = k + 3 then 1 else 2) := by
          intro s _
          rw [card_image_of_injective _ (fun p q h =>
            Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
              (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2)]
          rw [card_product]
          split_ifs <;> fin_cases s <;> decide
        rw [sum_congr rfl hs]
        simp
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro t ht₁ ht₂
        simp only [mem_image] at ht₁ ht₂
        rcases ht₁ with ⟨_, _, rfl⟩
        rcases ht₂ with ⟨_, _, h⟩
        exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
    have hsub : k + 3 - 1 = k + 2 := by omega
    rw [hsub, sum_congr rfl hterm, sum_range_succ', sum_range_succ]
    have h0 : 3 * (if (0 : ℕ) = 0 then 1 else 2) * (if 0 + 2 = k + 3 then 1 else 2) = 6 := by
      rw [if_pos rfl, if_neg (by omega)]
    have hlast : 3 * (if k + 1 = 0 then 1 else 2) * (if k + 1 + 2 = k + 3 then 1 else 2) = 6 := by
      rw [if_neg (by omega), if_pos (by omega)]
    have hmid : ∑ i ∈ range k,
        3 * (if i + 1 = 0 then 1 else 2) * (if i + 1 + 2 = k + 3 then 1 else 2) = 12 * k := by
      calc ∑ i ∈ range k,
            3 * (if i + 1 = 0 then 1 else 2) * (if i + 1 + 2 = k + 3 then 1 else 2)
          = ∑ _ ∈ range k, 12 := by
            refine sum_congr rfl fun i hi => ?_
            rw [mem_range] at hi
            rw [if_neg (by omega), if_neg (by omega)]
        _ = 12 * k := by simp [mul_comm]
    rw [h0, hlast, hmid]
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro t ht₁ ht₂
    simp only [mem_biUnion, mem_image] at ht₁ ht₂
    rcases ht₁ with ⟨_, _, _, _, rfl⟩
    rcases ht₂ with ⟨_, _, _, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

/-! ### Family B1: two non-adjacent columns of size 2 -/

private def shape1a : Fin 4 → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1

private def shape1b : Fin 4 → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 0

private def shape1m : Fin 4 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1

private def colB1 (i j : ℕ) (s : Fin 4) (yL yR : ℤ) (k : ℕ) : Finset ℤ :=
  if k = i then {shape1a s, shape1a s + 1}
  else if k = j then {shape1b s, shape1b s + 1}
  else if k < i then {yL}
  else if k < j then {shape1m s}
  else {yR}

private def domB1 (w : ℕ) : Finset (ℕ × ℕ × Fin 4 × ℤ × ℤ) :=
  (range w).biUnion fun i =>
    (Ico (i + 2) w).biUnion fun j =>
      (univ : Finset (Fin 4)).biUnion fun s =>
        ((if i = 0 then ({0} : Finset ℤ) else {shape1a s, shape1a s + 1}) ×ˢ
          (if j + 1 = w then ({0} : Finset ℤ) else {shape1b s, shape1b s + 1})).image
          fun p => (i, j, s, p.1, p.2)

private def polysB1 (w : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (domB1 w).image fun t => mkP w (colB1 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)

private lemma mem_domB1 {w i j : ℕ} {s : Fin 4} {yL yR : ℤ} :
    (i, j, s, yL, yR) ∈ domB1 w ↔
      i + 2 ≤ j ∧ j < w ∧
      (if i = 0 then yL = 0 else yL ∈ ({shape1a s, shape1a s + 1} : Finset ℤ)) ∧
      (if j + 1 = w then yR = 0 else yR ∈ ({shape1b s, shape1b s + 1} : Finset ℤ)) := by
  simp only [domB1, mem_biUnion, mem_range, mem_Ico, mem_univ,
    true_and, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨i', _, j', ⟨hij', hj'⟩, s', yL', yR', ⟨hL, hR⟩, hEq⟩
    have hiEq : i' = i := (Prod.mk.inj hEq).1
    have hjEq : j' = j := (Prod.mk.inj (Prod.mk.inj hEq).2).1
    have hsEq : s' = s := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2).1
    have hLEq : yL' = yL := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2).2).1
    have hREq : yR' = yR := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2).2).2
    subst hiEq; subst hjEq; subst hsEq; subst hLEq; subst hREq
    refine ⟨hij', hj', ?_, ?_⟩
    · split_ifs at hL ⊢
      · exact mem_singleton.mp hL
      · exact hL
    · split_ifs at hR ⊢
      · exact mem_singleton.mp hR
      · exact hR
  · rintro ⟨hij, hj, hL, hR⟩
    refine ⟨i, by omega, j, ⟨hij, hj⟩, s, yL, yR, ⟨?_, ?_⟩, rfl⟩
    · split_ifs at hL ⊢
      · exact mem_singleton.mpr hL
      · exact hL
    · split_ifs at hR ⊢
      · exact mem_singleton.mpr hR
      · exact hR

private lemma polysB1_subset (w : ℕ) (hw : 3 ≤ w) :
    ∀ S ∈ polysB1 w, S ∈ polySet (w + 2) w := by
  intro S hS
  rw [polysB1, mem_image] at hS
  rcases hS with ⟨⟨i, j, s, yL, yR⟩, ht, rfl⟩
  dsimp only
  rw [mem_domB1] at ht
  rcases ht with ⟨hij, hj, hL, hR⟩
  have ha_nonneg : 0 ≤ shape1a s := by fin_cases s <;> decide
  have hb_nonneg : 0 ≤ shape1b s := by fin_cases s <;> decide
  have hm_nonneg : 0 ≤ shape1m s := by fin_cases s <;> decide
  have hm_a : shape1m s ∈ ({shape1a s, shape1a s + 1} : Finset ℤ) := by fin_cases s <;> decide
  have hm_b : shape1m s ∈ ({shape1b s, shape1b s + 1} : Finset ℤ) := by fin_cases s <;> decide
  have hcol_card : ∀ k < w, (colB1 i j s yL yR k).card =
      if k = i then 2 else if k = j then 2 else 1 := by
    intro k _
    unfold colB1
    split_ifs
    · fin_cases s <;> decide
    · fin_cases s <;> decide
    · simp
    · simp
    · simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_mkP]
    calc ∑ k ∈ range w, (colB1 i j s yL yR k).card
        = ∑ k ∈ range w, (if k = i then 2 else if k = j then 2 else 1) :=
          sum_congr rfl fun k hk => hcol_card k (mem_range.mp hk)
      _ = ∑ k ∈ range w, (1 + (if k = i then 1 else 0) + (if k = j then 1 else 0)) :=
          sum_congr rfl fun k _ => by split_ifs <;> omega
      _ = ((∑ _ ∈ range w, 1) + ∑ k ∈ range w, (if k = i then 1 else 0)) +
            ∑ k ∈ range w, (if k = j then 1 else 0) := by
          rw [sum_add_distrib, sum_add_distrib]
      _ = w + 2 := by
          simp [mem_range.mpr (show i < w by omega), mem_range.mpr hj]
  · intro p hp
    rw [mem_mkP] at hp
    rcases hp with ⟨k, _, hp1, hp2⟩
    refine ⟨by omega, ?_⟩
    unfold colB1 at hp2
    split_ifs at hp2
    · simp only [mem_insert, mem_singleton] at hp2; omega
    · simp only [mem_insert, mem_singleton] at hp2; omega
    · rw [mem_singleton] at hp2; rw [hp2]
      by_cases h0 : i = 0
      · omega
      · rw [if_neg h0] at hL; simp only [mem_insert, mem_singleton] at hL; omega
    · rw [mem_singleton] at hp2; omega
    · rw [mem_singleton] at hp2; rw [hp2]
      by_cases hw' : j + 1 = w
      · omega
      · rw [if_neg hw'] at hR; simp only [mem_insert, mem_singleton] at hR; omega
  · have hne : (colB1 i j s yL yR 0).Nonempty := by
      unfold colB1; split_ifs <;> simp
    rcases hne with ⟨y, hy⟩
    exact ⟨((0 : ℕ), y), (pair_mem_mkPoly (by omega)).mpr hy, rfl⟩
  · fin_cases s
    · exact ⟨((i : ℤ), 0), (pair_mem_mkPoly (by omega)).mpr (by simp [colB1, shape1a]), rfl⟩
    · exact ⟨((i : ℤ), 0), (pair_mem_mkPoly (by omega)).mpr (by simp [colB1, shape1a]), rfl⟩
    · exact ⟨((i : ℤ), 0), (pair_mem_mkPoly (by omega)).mpr (by simp [colB1, shape1a]), rfl⟩
    · exact ⟨((j : ℤ), 0), (pair_mem_mkPoly hj).mpr
        (by unfold colB1; rw [if_neg (by omega), if_pos rfl]; simp [shape1b]), rfl⟩
  · apply connected_mkPoly
    · intro k hk
      by_cases hki : k = i
      · exact vert_pair hk (shape1a s) (by unfold colB1; rw [if_pos hki])
      · by_cases hkj : k = j
        · exact vert_pair hk (shape1b s) (by unfold colB1; rw [if_neg hki, if_pos hkj])
        · by_cases hlt1 : k < i
          · exact vert_singleton yL (by unfold colB1; rw [if_neg hki, if_neg hkj, if_pos hlt1])
          · by_cases hlt2 : k < j
            · exact vert_singleton (shape1m s)
                (by unfold colB1; rw [if_neg hki, if_neg hkj, if_neg hlt1, if_pos hlt2])
            · exact vert_singleton yR
                (by unfold colB1; rw [if_neg hki, if_neg hkj, if_neg hlt1, if_neg hlt2])
    · intro k hk
      by_cases h1 : k + 1 < i
      · exact ⟨yL,
          by unfold colB1; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp,
          by unfold colB1; rw [if_neg (by omega), if_neg (by omega), if_pos h1]; simp⟩
      · by_cases h2 : k + 1 = i
        · have hyL : yL ∈ ({shape1a s, shape1a s + 1} : Finset ℤ) := by
            rw [if_neg (by omega : i ≠ 0)] at hL; exact hL
          exact ⟨yL,
            by unfold colB1; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp,
            by unfold colB1; rw [if_pos h2]; exact hyL⟩
        · by_cases h3 : k = i
          · exact ⟨shape1m s,
              by unfold colB1; rw [if_pos h3]; exact hm_a,
              by unfold colB1; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_pos (by omega)]; simp⟩
          · by_cases h4 : k + 1 < j
            · exact ⟨shape1m s,
                by unfold colB1; rw [if_neg h3, if_neg (by omega), if_neg (by omega),
                  if_pos (by omega)]; simp,
                by unfold colB1; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_pos h4]; simp⟩
            · by_cases h5 : k + 1 = j
              · exact ⟨shape1m s,
                  by unfold colB1; rw [if_neg h3, if_neg (by omega), if_neg (by omega),
                    if_pos (by omega)]; simp,
                  by unfold colB1; rw [if_neg (by omega), if_pos h5]; exact hm_b⟩
              · by_cases h6 : k = j
                · have hyR : yR ∈ ({shape1b s, shape1b s + 1} : Finset ℤ) := by
                    rw [if_neg (by omega : j + 1 ≠ w)] at hR; exact hR
                  exact ⟨yR,
                    by unfold colB1; rw [if_neg h3, if_pos h6]; exact hyR,
                    by unfold colB1; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg (by omega)]; simp⟩
                · exact ⟨yR,
                    by unfold colB1; rw [if_neg h3, if_neg h6, if_neg (by omega),
                      if_neg (by omega)]; simp,
                    by unfold colB1; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg (by omega)]; simp⟩
  · intro p hp
    rw [mem_mkP] at hp
    rcases hp with ⟨k, hk, hp1, _⟩
    omega
  · have hne : (colB1 i j s yL yR (w - 1)).Nonempty := by
      unfold colB1; split_ifs <;> simp
    rcases hne with ⟨y, hy⟩
    exact ⟨(((w - 1 : ℕ) : ℤ), y), (pair_mem_mkPoly (by omega)).mpr hy, by omega⟩

private lemma sum_b1_tail (k : ℕ) :
    ∑ m ∈ range k, (8 + 16 * (k - 1 - m)) = 8 * k * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ']
    have hshift : ∀ m ∈ range k, 8 + 16 * (k + 1 - 1 - (m + 1)) = 8 + 16 * (k - 1 - m) := by
      intro m _; congr 2; omega
    rw [sum_congr rfl hshift, ih]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    ring

private lemma card_polysB1 (k : ℕ) : (polysB1 (k + 3)).card = 8 * k * k + 8 * k + 4 := by
  have hinj : Set.InjOn
      (fun t : ℕ × ℕ × Fin 4 × ℤ × ℤ => mkP (k + 3) (colB1 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2))
      (domB1 (k + 3)) := by
    rintro ⟨i₁, j₁, s₁, yL₁, yR₁⟩ ht₁ ⟨i₂, j₂, s₂, yL₂, yR₂⟩ ht₂ hEq
    dsimp only at hEq
    rw [mem_coe, mem_domB1] at ht₁ ht₂
    have hcol : ∀ m < k + 3, colB1 i₁ j₁ s₁ yL₁ yR₁ m = colB1 i₂ j₂ s₂ yL₂ yR₂ m := fun m hm => by
      calc colB1 i₁ j₁ s₁ yL₁ yR₁ m
          = cl (mkP (k + 3) (colB1 i₁ j₁ s₁ yL₁ yR₁)) m := (cl_mkP hm).symm
        _ = cl (mkP (k + 3) (colB1 i₂ j₂ s₂ yL₂ yR₂)) m := by rw [hEq]
        _ = colB1 i₂ j₂ s₂ yL₂ yR₂ m := cl_mkP hm
    have hcard2 : ∀ i j s yL yR m, i + 2 ≤ j →
        ((colB1 i j s yL yR m).card = 2 ↔ m = i ∨ m = j) := by
      intro i j s yL yR m hij
      unfold colB1
      split_ifs with h1 h2 h3 h4
      · constructor
        · intro _; left; exact h1
        · intro _; fin_cases s <;> decide
      · constructor
        · intro _; right; exact h2
        · intro _; fin_cases s <;> decide
      · constructor
        · intro hc; simp at hc
        · intro h; omega
      · constructor
        · intro hc; simp at hc
        · intro h; omega
      · constructor
        · intro hc; simp at hc
        · intro h; omega
    have hij_eq : i₁ = i₂ ∧ j₁ = j₂ := by
      have hi1 : i₁ = i₂ ∨ i₁ = j₂ := by
        rw [← hcard2 i₂ j₂ s₂ yL₂ yR₂ i₁ ht₂.1, ← hcol i₁ (by omega), hcard2 _ _ _ _ _ _ ht₁.1]
        left; rfl
      have hj1 : j₁ = i₂ ∨ j₁ = j₂ := by
        rw [← hcard2 i₂ j₂ s₂ yL₂ yR₂ j₁ ht₂.1, ← hcol j₁ (by omega), hcard2 _ _ _ _ _ _ ht₁.1]
        right; rfl
      omega
    rcases hij_eq with ⟨rfl, rfl⟩
    have hs : s₁ = s₂ := by
      have ha := hcol i₁ (by omega)
      have hb := hcol j₁ (by omega)
      have hm := hcol (i₁ + 1) (by omega)
      unfold colB1 at ha hb hm
      rw [if_pos rfl, if_pos rfl] at ha
      rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl] at hb
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hm
      fin_cases s₁ <;> fin_cases s₂ <;>
        first | rfl | (simp only [shape1a, shape1b, shape1m] at ha hb hm; exfalso; revert ha hb hm; decide)
    subst hs
    have hyL : yL₁ = yL₂ := by
      by_cases h0 : i₁ = 0
      · have a1 := ht₁.2.2.1; have a2 := ht₂.2.2.1
        rw [if_pos h0] at a1 a2; exact a1.trans a2.symm
      · have h1 := hcol 0 (by omega)
        unfold colB1 at h1
        rw [if_neg (Ne.symm h0), if_neg (by omega), if_pos (by omega),
          if_neg (Ne.symm h0), if_neg (by omega), if_pos (by omega)] at h1
        exact singleton_injective h1
    have hyR : yR₁ = yR₂ := by
      by_cases hw : j₁ + 1 = k + 3
      · have a1 := ht₁.2.2.2; have a2 := ht₂.2.2.2
        rw [if_pos hw] at a1 a2; exact a1.trans a2.symm
      · have h1 := hcol (k + 2) (by omega)
        unfold colB1 at h1
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h1
        exact singleton_injective h1
    rw [hyL, hyR]
  rw [polysB1, card_image_of_injOn hinj]
  unfold domB1
  rw [card_biUnion]
  · have hinner : ∀ i ∈ range (k + 3),
        ((Ico (i + 2) (k + 3)).biUnion fun j =>
          (univ : Finset (Fin 4)).biUnion fun s =>
            ((if i = 0 then ({0} : Finset ℤ) else {shape1a s, shape1a s + 1}) ×ˢ
              (if j + 1 = k + 3 then ({0} : Finset ℤ) else {shape1b s, shape1b s + 1})).image
              fun p => (i, j, s, p.1, p.2)).card =
        ∑ j ∈ Ico (i + 2) (k + 3),
          4 * (if i = 0 then 1 else 2) * (if j + 1 = k + 3 then 1 else 2) := by
      intro i _
      rw [card_biUnion]
      · refine sum_congr rfl fun j _ => ?_
        rw [card_biUnion]
        · have hs : ∀ s ∈ (univ : Finset (Fin 4)),
              (((if i = 0 then ({0} : Finset ℤ) else {shape1a s, shape1a s + 1}) ×ˢ
                (if j + 1 = k + 3 then ({0} : Finset ℤ) else {shape1b s, shape1b s + 1})).image
                fun p => (i, j, s, p.1, p.2)).card =
              (if i = 0 then 1 else 2) * (if j + 1 = k + 3 then 1 else 2) := by
            intro s _
            rw [card_image_of_injective _ (fun p q h =>
              Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).1
                (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).2)]
            rw [card_product]
            split_ifs <;> fin_cases s <;> decide
          rw [sum_congr rfl hs]
          simp [mul_assoc]
        · intro s₁ _ s₂ _ hne
          dsimp only [Function.onFun]
          rw [disjoint_left]
          intro t ht₁ ht₂
          simp only [mem_image] at ht₁ ht₂
          rcases ht₁ with ⟨_, _, rfl⟩
          rcases ht₂ with ⟨_, _, h⟩
          exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro t ht₁ ht₂
        simp only [mem_biUnion, mem_image] at ht₁ ht₂
        rcases ht₁ with ⟨_, _, _, _, rfl⟩
        rcases ht₂ with ⟨_, _, _, _, h⟩
        exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
    rw [sum_congr rfl hinner, sum_range_succ']
    -- i = 0 term
    have hi0 : ∑ j ∈ Ico 2 (k + 3),
        4 * (if (0 : ℕ) = 0 then 1 else 2) * (if j + 1 = k + 3 then 1 else 2) = 8 * k + 4 := by
      have hsplit : Ico 2 (k + 3) = insert (k + 2) (Ico 2 (k + 2)) := by
        ext j; simp only [mem_Ico, mem_insert]; omega
      rw [hsplit, sum_insert (by simp)]
      have hrest : ∑ j ∈ Ico 2 (k + 2),
          4 * (if (0 : ℕ) = 0 then 1 else 2) * (if j + 1 = k + 3 then 1 else 2) = 8 * k := by
        calc ∑ j ∈ Ico 2 (k + 2),
              4 * (if (0 : ℕ) = 0 then 1 else 2) * (if j + 1 = k + 3 then 1 else 2)
            = ∑ _ ∈ Ico 2 (k + 2), 8 := by
              refine sum_congr rfl fun j hj => ?_
              rw [mem_Ico] at hj
              rw [if_pos rfl, if_neg (by omega)]
          _ = 8 * k := by
              rw [sum_const, Nat.card_Ico, smul_eq_mul]
              have : k + 2 - 2 = k := by omega
              rw [this]; ring
      rw [hrest, if_pos rfl, if_pos (by omega)]
      omega
    -- i = m + 1 terms (m in range (k + 2)): last two (m = k, m = k + 1) are empty
    have htail : ∑ m ∈ range (k + 2),
        ∑ j ∈ Ico (m + 1 + 2) (k + 3),
          4 * (if m + 1 = 0 then 1 else 2) * (if j + 1 = k + 3 then 1 else 2) = 8 * k * k := by
      rw [sum_range_succ, sum_range_succ]
      have hemp1 : Ico (k + 1 + 2) (k + 3) = ∅ := by
        ext j; simp only [mem_Ico, notMem_empty, iff_false]; omega
      have hemp2 : Ico (k + 1 + 1 + 2) (k + 3) = ∅ := by
        ext j; simp only [mem_Ico, notMem_empty, iff_false]; omega
      rw [hemp1, hemp2, sum_empty, sum_empty, add_zero, add_zero]
      have hterm : ∀ m ∈ range k,
          ∑ j ∈ Ico (m + 1 + 2) (k + 3),
            4 * (if m + 1 = 0 then 1 else 2) * (if j + 1 = k + 3 then 1 else 2) =
          8 + 16 * (k - 1 - m) := by
        intro m hm
        rw [mem_range] at hm
        have hsplit : Ico (m + 1 + 2) (k + 3) =
            insert (k + 2) (Ico (m + 3) (k + 2)) := by
          ext j; simp only [mem_Ico, mem_insert]; omega
        rw [hsplit, sum_insert (by simp)]
        have hrest : ∑ j ∈ Ico (m + 3) (k + 2),
            4 * (if m + 1 = 0 then 1 else 2) * (if j + 1 = k + 3 then 1 else 2) =
            16 * (k - 1 - m) := by
          calc ∑ j ∈ Ico (m + 3) (k + 2),
                4 * (if m + 1 = 0 then 1 else 2) * (if j + 1 = k + 3 then 1 else 2)
              = ∑ _ ∈ Ico (m + 3) (k + 2), 16 := by
                refine sum_congr rfl fun j hj => ?_
                rw [mem_Ico] at hj
                rw [if_neg (by omega), if_neg (by omega)]
            _ = 16 * (k - 1 - m) := by
                rw [sum_const, Nat.card_Ico, smul_eq_mul]
                have : k + 2 - (m + 3) = k - 1 - m := by omega
                rw [this]; ring
        rw [hrest, if_neg (by omega), if_pos (by omega)]
      rw [sum_congr rfl hterm, sum_b1_tail]
    rw [zero_add, hi0, htail]
    omega
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro t ht₁ ht₂
    simp only [mem_biUnion, mem_image] at ht₁ ht₂
    rcases ht₁ with ⟨_, _, _, _, _, _, rfl⟩
    rcases ht₂ with ⟨_, _, _, _, _, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

/-! ## Disjointness of the three families -/

private lemma disjoint_A_B2 (w : ℕ) : Disjoint (polysA w) (polysB2 w) := by
  rw [disjoint_left]
  intro S hA hB2
  rw [polysA, mem_image] at hA
  rw [polysB2, mem_image] at hB2
  rcases hA with ⟨⟨c, yL, yR⟩, htA, rfl⟩
  rcases hB2 with ⟨⟨i, s, yL', yR'⟩, _, hEq⟩
  dsimp only at hEq
  rw [mem_domA] at htA
  have hc3 : (cl (mkP w (colA c yL yR)) c).card = 3 := by
    rw [cl_mkP htA.1]; simp [colA]
  have hc2 : (cl (mkP w (colB2 i s yL' yR')) c).card ≤ 2 := by
    rw [cl_mkP htA.1]
    unfold colB2
    split_ifs
    · fin_cases s <;> decide
    · fin_cases s <;> decide
    · simp
    · simp
  rw [← hEq] at hc3
  omega

private lemma disjoint_A_B1 (w : ℕ) : Disjoint (polysA w) (polysB1 w) := by
  rw [disjoint_left]
  intro S hA hB1
  rw [polysA, mem_image] at hA
  rw [polysB1, mem_image] at hB1
  rcases hA with ⟨⟨c, yL, yR⟩, htA, rfl⟩
  rcases hB1 with ⟨⟨i, j, s, yL', yR'⟩, _, hEq⟩
  dsimp only at hEq
  rw [mem_domA] at htA
  have hc3 : (cl (mkP w (colA c yL yR)) c).card = 3 := by
    rw [cl_mkP htA.1]; simp [colA]
  have hc2 : (cl (mkP w (colB1 i j s yL' yR')) c).card ≤ 2 := by
    rw [cl_mkP htA.1]
    unfold colB1
    split_ifs
    · fin_cases s <;> decide
    · fin_cases s <;> decide
    · simp
    · simp
    · simp
  rw [← hEq] at hc3
  omega

private lemma disjoint_B2_B1 (w : ℕ) : Disjoint (polysB2 w) (polysB1 w) := by
  rw [disjoint_left]
  intro S hB2 hB1
  rw [polysB2, mem_image] at hB2
  rw [polysB1, mem_image] at hB1
  rcases hB2 with ⟨⟨i, s, yL, yR⟩, ht2, rfl⟩
  rcases hB1 with ⟨⟨i', j', s', yL', yR'⟩, ht1, hEq⟩
  dsimp only at hEq
  rw [mem_domB2] at ht2
  rw [mem_domB1] at ht1
  have hcol : ∀ m < w, colB2 i s yL yR m = colB1 i' j' s' yL' yR' m := fun m hm => by
    calc colB2 i s yL yR m
        = cl (mkP w (colB2 i s yL yR)) m := (cl_mkP hm).symm
      _ = cl (mkP w (colB1 i' j' s' yL' yR')) m := by rw [← hEq]
      _ = colB1 i' j' s' yL' yR' m := cl_mkP hm
  have hc_i : (colB1 i' j' s' yL' yR' i).card = 2 := by
    rw [← hcol i (by omega)]; unfold colB2; rw [if_pos rfl]; fin_cases s <;> decide
  have hc_i1 : (colB1 i' j' s' yL' yR' (i + 1)).card = 2 := by
    rw [← hcol (i + 1) (by omega)]; unfold colB2; rw [if_neg (by omega), if_pos rfl]
    fin_cases s <;> decide
  have hmem : ∀ m, (colB1 i' j' s' yL' yR' m).card = 2 → m = i' ∨ m = j' := by
    intro m hm
    unfold colB1 at hm
    split_ifs at hm with h1 h2
    · exact Or.inl h1
    · exact Or.inr h2
    · simp at hm
    · simp at hm
    · simp at hm
  have h1 := hmem i hc_i
  have h2 := hmem (i + 1) hc_i1
  omega

/-! ## Completeness: every S in polySet (w + 2) w belongs to polysA ∪ polysB2 ∪ polysB1 -/

private lemma singleton_run_left {S : Finset (ℤ × ℤ)} {w i : ℕ}
    (hconn : ∀ p ∈ S, ∀ q ∈ S, Reach S p q)
    (hne : ∀ c < w, (cl S c).Nonempty)
    (h1 : ∀ c < i, (cl S c).card = 1)
    (hi : 0 < i) (hiw : i < w) :
    ∃ yL ∈ cl S i, ∀ c < i, cl S c = {yL} := by
  have hstep : ∀ c, c + 1 < w → ∃ y, y ∈ cl S c ∧ y ∈ cl S (c + 1) := by
    intro c hc
    rcases hne c (by omega) with ⟨y₁, hy₁⟩
    rcases hne (c + 1) hc with ⟨y₂, hy₂⟩
    have hr := hconn ((c : ℤ), y₁) (mem_cl.mp hy₁) (((c + 1 : ℕ) : ℤ), y₂) (mem_cl.mp hy₂)
    rcases adj_col_inter_of_reach (mem_cl.mp hy₁) hr le_rfl (by omega) with ⟨y, hya, hyb⟩
    exact ⟨y, mem_cl.mpr hya, mem_cl.mpr (by simpa [Nat.cast_add] using hyb)⟩
  rcases card_eq_one.mp (h1 (i - 1) (by omega)) with ⟨yL, hyL⟩
  have hyL_i : yL ∈ cl S i := by
    rcases hstep (i - 1) (by omega) with ⟨y, hy1, hy2⟩
    rw [hyL, mem_singleton] at hy1
    rw [show i - 1 + 1 = i by omega] at hy2
    rwa [← hy1]
  refine ⟨yL, hyL_i, ?_⟩
  have hdown : ∀ d : ℕ, ∀ c < i, i - 1 - c = d → cl S c = {yL} := by
    intro d
    induction d with
    | zero =>
      intro c hc hd
      have heq : c = i - 1 := by omega
      subst heq; exact hyL
    | succ d ih =>
      intro c hc hd
      have hnext : cl S (c + 1) = {yL} := ih (c + 1) (by omega) (by omega)
      rcases card_eq_one.mp (h1 c hc) with ⟨yc, hyc⟩
      rcases hstep c (by omega) with ⟨y, hy1, hy2⟩
      rw [hyc, mem_singleton] at hy1
      rw [hnext, mem_singleton] at hy2
      rw [hyc, ← hy1, hy2]
  intro c hc
  exact hdown (i - 1 - c) c hc rfl

private lemma singleton_run_right {S : Finset (ℤ × ℤ)} {w : ℕ} (j : ℕ)
    (hconn : ∀ p ∈ S, ∀ q ∈ S, Reach S p q)
    (hne : ∀ c < w, (cl S c).Nonempty)
    (h1 : ∀ c, j < c → c < w → (cl S c).card = 1)
    (hj : j + 1 < w) :
    ∃ yR ∈ cl S j, ∀ c, j < c → c < w → cl S c = {yR} := by
  have hstep : ∀ c, c + 1 < w → ∃ y, y ∈ cl S c ∧ y ∈ cl S (c + 1) := by
    intro c hc
    rcases hne c (by omega) with ⟨y₁, hy₁⟩
    rcases hne (c + 1) hc with ⟨y₂, hy₂⟩
    have hr := hconn ((c : ℤ), y₁) (mem_cl.mp hy₁) (((c + 1 : ℕ) : ℤ), y₂) (mem_cl.mp hy₂)
    rcases adj_col_inter_of_reach (mem_cl.mp hy₁) hr le_rfl (by omega) with ⟨y, hya, hyb⟩
    exact ⟨y, mem_cl.mpr hya, mem_cl.mpr (by simpa [Nat.cast_add] using hyb)⟩
  rcases card_eq_one.mp (h1 (j + 1) (by omega) hj) with ⟨yR, hyR⟩
  have hyR_j : yR ∈ cl S j := by
    rcases hstep j hj with ⟨y, hy1, hy2⟩
    rw [hyR, mem_singleton] at hy2
    rwa [← hy2]
  refine ⟨yR, hyR_j, ?_⟩
  have hup : ∀ d : ℕ, ∀ c, j < c → c < w → c - (j + 1) = d → cl S c = {yR} := by
    intro d
    induction d with
    | zero =>
      intro c hc _ hd
      have heq : c = j + 1 := by omega
      subst heq; exact hyR
    | succ d ih =>
      intro c hc hcw hd
      have hprev : cl S (c - 1) = {yR} := ih (c - 1) (by omega) (by omega) (by omega)
      rcases card_eq_one.mp (h1 c hc hcw) with ⟨yc, hyc⟩
      rcases hstep (c - 1) (by omega) with ⟨y, hy1, hy2⟩
      rw [hprev, mem_singleton] at hy1
      rw [show c - 1 + 1 = c by omega, hyc, mem_singleton] at hy2
      rw [hyc, ← hy2, hy1]
  intro c hc hcw
  exact hup (c - (j + 1)) c hc hcw rfl

private lemma singleton_run_mid {S : Finset (ℤ × ℤ)} {w i j : ℕ}
    (hconn : ∀ p ∈ S, ∀ q ∈ S, Reach S p q)
    (hne : ∀ c < w, (cl S c).Nonempty)
    (h1 : ∀ c, i < c → c < j → (cl S c).card = 1)
    (hij : i + 2 ≤ j) (hj : j < w) :
    ∃ yM, yM ∈ cl S i ∧ yM ∈ cl S j ∧ ∀ c, i < c → c < j → cl S c = {yM} := by
  have hstep : ∀ c, c + 1 < w → ∃ y, y ∈ cl S c ∧ y ∈ cl S (c + 1) := by
    intro c hc
    rcases hne c (by omega) with ⟨y₁, hy₁⟩
    rcases hne (c + 1) hc with ⟨y₂, hy₂⟩
    have hr := hconn ((c : ℤ), y₁) (mem_cl.mp hy₁) (((c + 1 : ℕ) : ℤ), y₂) (mem_cl.mp hy₂)
    rcases adj_col_inter_of_reach (mem_cl.mp hy₁) hr le_rfl (by omega) with ⟨y, hya, hyb⟩
    exact ⟨y, mem_cl.mpr hya, mem_cl.mpr (by simpa [Nat.cast_add] using hyb)⟩
  rcases card_eq_one.mp (h1 (i + 1) (by omega) (by omega)) with ⟨yM, hyM⟩
  have hyM_i : yM ∈ cl S i := by
    rcases hstep i (by omega) with ⟨y, hy1, hy2⟩
    rw [hyM, mem_singleton] at hy2
    rwa [← hy2]
  have hup : ∀ d : ℕ, ∀ c, i < c → c < j → c - (i + 1) = d → cl S c = {yM} := by
    intro d
    induction d with
    | zero =>
      intro c hc _ hd
      have heq : c = i + 1 := by omega
      subst heq; exact hyM
    | succ d ih =>
      intro c hc hcj hd
      have hprev : cl S (c - 1) = {yM} := ih (c - 1) (by omega) (by omega) (by omega)
      rcases card_eq_one.mp (h1 c hc hcj) with ⟨yc, hyc⟩
      rcases hstep (c - 1) (by omega) with ⟨y, hy1, hy2⟩
      rw [hprev, mem_singleton] at hy1
      rw [show c - 1 + 1 = c by omega, hyc, mem_singleton] at hy2
      rw [hyc, ← hy2, hy1]
  have hall : ∀ c, i < c → c < j → cl S c = {yM} := fun c hc hcj =>
    hup (c - (i + 1)) c hc hcj rfl
  have hyM_j : yM ∈ cl S j := by
    rcases hstep (j - 1) (by omega) with ⟨y, hy1, hy2⟩
    rw [hall (j - 1) (by omega) (by omega), mem_singleton] at hy1
    rw [show j - 1 + 1 = j by omega] at hy2
    rwa [← hy1]
  exact ⟨yM, hyM_i, hyM_j, hall⟩

private lemma polySet_subset_union (w : ℕ) (hw : 3 ≤ w) :
    ∀ S ∈ polySet (w + 2) w, S ∈ polysA w ∪ polysB2 w ∪ polysB1 w := by
  intro S hS
  rcases hS with ⟨hcard, hnonneg, ⟨p0, hp0, hp0x⟩, ⟨py0, hpy0, hpy0y⟩, hconn, hxlt, ⟨pw, hpw, hpwx⟩⟩
  have hx : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < (w : ℤ) := fun p hp => ⟨(hnonneg p hp).1, hxlt p hp⟩
  have hmk : mkP w (cl S) = S := mkP_cl hx
  have hsum : ∑ c ∈ range w, (cl S c).card = w + 2 := by
    rw [← card_mkP, hmk, hcard]
  have hcol_ne : ∀ c < w, (cl S c).Nonempty := by
    intro c hc
    have hr := hconn p0 hp0 pw hpw
    rcases path_hits_col hp0 hr (c : ℤ) (by omega) (by omega) with ⟨r, hrS, hrx⟩
    refine ⟨r.2, mem_cl.mpr ?_⟩
    convert hrS using 1
    exact Prod.ext hrx.symm rfl
  have hcol_pos : ∀ c < w, 1 ≤ (cl S c).card := fun c hc =>
    card_pos.mpr (hcol_ne c hc)
  -- Classify columns of size >= 2
  let big : Finset ℕ := (range w).filter (fun c => 2 ≤ (cl S c).card)
  have hsum_excess : ∑ c ∈ big, ((cl S c).card - 1) = 2 := by
    have h1 : ∑ c ∈ range w, ((cl S c).card - 1) = 2 := by
      have hadd : (∑ c ∈ range w, ((cl S c).card - 1)) + w = w + 2 := by
        calc (∑ c ∈ range w, ((cl S c).card - 1)) + w
            = ∑ c ∈ range w, (((cl S c).card - 1) + 1) := by
              rw [sum_add_distrib]; simp
          _ = ∑ c ∈ range w, (cl S c).card :=
              sum_congr rfl fun c hc => by
                have := hcol_pos c (mem_range.mp hc); omega
          _ = w + 2 := hsum
      omega
    rw [← h1]
    apply sum_subset (filter_subset _ _)
    intro c hc hnot
    simp only [mem_filter, hc, true_and, not_le] at hnot
    have := hcol_pos c (mem_range.mp hc)
    omega
  have hbig_le : big.card ≤ 2 := by
    calc big.card = ∑ _ ∈ big, 1 := by simp
      _ ≤ ∑ c ∈ big, ((cl S c).card - 1) := by
          refine sum_le_sum fun c hc => ?_
          simp only [big, mem_filter] at hc
          omega
      _ = 2 := hsum_excess
  have hbig_pos : 1 ≤ big.card := by
    by_contra h0
    have hemp : big = ∅ := card_eq_zero.mp (by omega)
    rw [hemp, sum_empty] at hsum_excess
    omega
  -- Vertical bridge helper in column language
  have hbridge : ∀ z : ℤ, (∃ p ∈ S, p.2 ≤ z) → (∃ q ∈ S, z < q.2) →
      ∃ k ∈ big, z ∈ cl S k ∧ z + 1 ∈ cl S k := by
    rintro z ⟨p, hp, hpz⟩ ⟨q, hq, hqz⟩
    rcases exists_vertical_bridge hp (hconn p hp q hq) hpz hqz with ⟨x, hx0, hx1⟩
    have ⟨h0, hlt⟩ := hx (x, z) hx0
    refine ⟨x.toNat, ?_, ?_, ?_⟩
    · have hz0 : z ∈ cl S x.toNat := mem_cl.mpr (by convert hx0 using 1; exact Prod.ext (by omega) rfl)
      have hz1 : z + 1 ∈ cl S x.toNat := mem_cl.mpr (by convert hx1 using 1; exact Prod.ext (by omega) rfl)
      have hcard2 : 2 ≤ (cl S x.toNat).card := by
        have hsub : ({z, z + 1} : Finset ℤ) ⊆ cl S x.toNat := by
          intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        have h2 : ({z, z + 1} : Finset ℤ).card = 2 := card_pair (by omega)
        exact h2 ▸ card_le_card hsub
      simp only [big, mem_filter, mem_range]
      exact ⟨by omega, hcard2⟩
    · exact mem_cl.mpr (by convert hx0 using 1; exact Prod.ext (by omega) rfl)
    · exact mem_cl.mpr (by convert hx1 using 1; exact Prod.ext (by omega) rfl)
  -- Case split on big.card = 1 vs big.card = 2
  have hcases : big.card = 1 ∨ big.card = 2 := by omega
  rcases hcases with hcard1 | hcard2
  · -- Profile A: big = {c}
    rcases card_eq_one.mp hcard1 with ⟨c, hbig⟩
    have hc_mem : c ∈ big := by rw [hbig]; simp
    have hc_lt : c < w := (mem_range.mp (mem_filter.mp hc_mem).1)
    have hc_card : (cl S c).card = 3 := by
      rw [hbig, sum_singleton] at hsum_excess
      have := (mem_filter.mp hc_mem).2
      omega
    have hother : ∀ k < w, k ≠ c → (cl S k).card = 1 := by
      intro k hk hne
      have hnot : k ∉ big := by rw [hbig]; simp [hne]
      simp only [big, mem_filter, mem_range, hk, true_and, not_le] at hnot
      have := hcol_pos k hk
      omega
    -- Left and right singleton runs
    have hLrun : ∃ yL : ℤ, (if c = 0 then yL = 0 else yL ∈ cl S c) ∧
        ∀ k < c, cl S k = {yL} := by
      by_cases h0 : c = 0
      · exact ⟨0, by simp [h0], fun k hk => by omega⟩
      · rcases singleton_run_left hconn hcol_ne (fun k hk => hother k (by omega) (by omega))
          (by omega) hc_lt with ⟨yL, hyLc, hyLall⟩
        exact ⟨yL, by simp [h0, hyLc], hyLall⟩
    have hRrun : ∃ yR : ℤ, (if c + 1 = w then yR = 0 else yR ∈ cl S c) ∧
        ∀ k, c < k → k < w → cl S k = {yR} := by
      by_cases hw' : c + 1 = w
      · exact ⟨0, by simp [hw'], fun k hk1 hk2 => by omega⟩
      · rcases singleton_run_right c hconn hcol_ne (fun k hk1 hk2 => hother k hk2 (by omega))
          (by omega) with ⟨yR, hyRc, hyRall⟩
        exact ⟨yR, by simp [hw', hyRc], hyRall⟩
    rcases hLrun with ⟨yL, hyL_cond, hyL_all⟩
    rcases hRrun with ⟨yR, hyR_cond, hyR_all⟩
    -- Prove cl S c = {0, 1, 2} via vertical bridges
    have hc_ne : (cl S c).Nonempty := hcol_ne c hc_lt
    let a := (cl S c).min' hc_ne
    let b := (cl S c).max' hc_ne
    have ha_mem : a ∈ cl S c := min'_mem _ _
    have hb_mem : b ∈ cl S c := max'_mem _ _
    have hsub_icc : cl S c ⊆ Icc a b := fun y hy =>
      mem_Icc.mpr ⟨min'_le _ _ hy, le_max' _ _ hy⟩
    have hab_ge : a + 2 ≤ b := by
      have hle := card_le_card hsub_icc
      rw [hc_card, Int.card_Icc] at hle
      omega
    have hicc_sub : Icc a b ⊆ cl S c := by
      intro z hz
      rw [mem_Icc] at hz
      by_cases hzb : z = b
      · rw [hzb]; exact hb_mem
      · rcases hbridge z ⟨((c : ℤ), a), mem_cl.mp ha_mem, by omega⟩
          ⟨((c : ℤ), b), mem_cl.mp hb_mem, by omega⟩ with ⟨k, hkbig, hzk, _⟩
        rw [hbig, mem_singleton] at hkbig
        subst hkbig
        exact hzk
    have hab_eq : b = a + 2 := by
      have hle := card_le_card hicc_sub
      rw [hc_card, Int.card_Icc] at hle
      omega
    have hcol_c_eq : cl S c = {a, a + 1, a + 2} := by
      have heq := Subset.antisymm hsub_icc hicc_sub
      rw [heq, hab_eq]
      ext z
      simp only [mem_Icc, mem_insert, mem_singleton]
      omega
    have ha_zero : a = 0 := by
      have ha_ge : 0 ≤ a := (hnonneg ((c : ℤ), a) (mem_cl.mp ha_mem)).2
      have ha_le : a ≤ 0 := by
        have hpy_mem : py0.2 ∈ cl S py0.1.toNat := by
          have ⟨h0, _⟩ := hx py0 hpy0
          rw [mem_cl]
          convert hpy0 using 1
          exact Prod.ext (by omega) rfl
        have hklt : py0.1.toNat < w := by have := hx py0 hpy0; omega
        have hpy_in_c : py0.2 ∈ cl S c := by
          by_cases h1 : py0.1.toNat = c
          · rwa [← h1]
          · by_cases h2 : py0.1.toNat < c
            · rw [hyL_all _ h2, mem_singleton] at hpy_mem
              rw [hpy_mem]
              have hc0 : c ≠ 0 := by omega
              simpa [hc0] using hyL_cond
            · rw [hyR_all _ (by omega) hklt, mem_singleton] at hpy_mem
              rw [hpy_mem]
              have hcw : c + 1 ≠ w := by omega
              simpa [hcw] using hyR_cond
        rw [hpy0y] at hpy_in_c
        exact min'_le _ _ hpy_in_c
      omega
    have hcol_c : cl S c = {0, 1, 2} := by rw [hcol_c_eq, ha_zero]; norm_num
    have hS_eq' : S = mkP w (colA c yL yR) := by
      rw [← hmk]
      ext p
      simp only [mem_mkP]
      refine exists_congr fun k => and_congr_right fun hk => and_congr_right fun _ => ?_
      unfold colA
      split_ifs with h1 h2
      · subst h1; rw [hcol_c]
      · rw [hyL_all k h2]
      · rw [hyR_all k (by omega) hk]
    apply mem_union_left
    apply mem_union_left
    rw [polysA, mem_image]
    refine ⟨(c, yL, yR), ?_, hS_eq'.symm⟩
    rw [mem_domA]
    refine ⟨hc_lt, ?_, ?_⟩
    · rwa [hcol_c] at hyL_cond
    · rwa [hcol_c] at hyR_cond
  · -- Profile B: big = {i, j} with i < j
    rcases card_eq_two.mp hcard2 with ⟨u, v, huv, hbig_uv⟩
    let i := min u v
    let j := max u v
    have hij_lt : i < j := by omega
    have hbig : big = {i, j} := by
      rw [hbig_uv]; ext x; simp only [i, j, mem_insert, mem_singleton]; omega
    have hi_mem : i ∈ big := by rw [hbig]; simp
    have hj_mem : j ∈ big := by rw [hbig]; simp
    have hi_lt : i < w := mem_range.mp (mem_filter.mp hi_mem).1
    have hj_lt : j < w := mem_range.mp (mem_filter.mp hj_mem).1
    have hcard_ij : (cl S i).card = 2 ∧ (cl S j).card = 2 := by
      rw [hbig, sum_pair (by omega)] at hsum_excess
      have h1 := (mem_filter.mp hi_mem).2
      have h2 := (mem_filter.mp hj_mem).2
      omega
    have hother : ∀ k < w, k ≠ i → k ≠ j → (cl S k).card = 1 := by
      intro k hk hki hkj
      have hnot : k ∉ big := by rw [hbig]; simp [hki, hkj]
      simp only [big, mem_filter, mem_range, hk, true_and, not_le] at hnot
      have := hcol_pos k hk
      omega
    -- Write cl S i = {a1, a2} (a1 < a2) and cl S j = {b1, b2} (b1 < b2)
    rcases card_eq_two.mp hcard_ij.1 with ⟨a1', a2', ha_ne, ha_eq⟩
    let a1 := min a1' a2'; let a2 := max a1' a2'
    have ha_lt : a1 < a2 := by omega
    have hcol_i : cl S i = {a1, a2} := by
      rw [ha_eq]; ext y; simp only [a1, a2, mem_insert, mem_singleton]; omega
    rcases card_eq_two.mp hcard_ij.2 with ⟨b1', b2', hb_ne, hb_eq⟩
    let b1 := min b1' b2'; let b2 := max b1' b2'
    have hb_lt : b1 < b2 := by omega
    have hcol_j : cl S j = {b1, b2} := by
      rw [hb_eq]; ext y; simp only [b1, b2, mem_insert, mem_singleton]; omega
    -- Bridge helper: any z between two y-values of S gives {z, z+1} = col i or col j
    have hbridge2 : ∀ z : ℤ, (∃ p ∈ S, p.2 ≤ z) → (∃ q ∈ S, z < q.2) →
        (a1 = z ∧ a2 = z + 1) ∨ (b1 = z ∧ b2 = z + 1) := by
      intro z hp hq
      rcases hbridge z hp hq with ⟨k, hkbig, hz0, hz1⟩
      rw [hbig, mem_insert, mem_singleton] at hkbig
      rcases hkbig with rfl | rfl
      · left
        rw [hcol_i, mem_insert, mem_singleton] at hz0 hz1
        omega
      · right
        rw [hcol_j, mem_insert, mem_singleton] at hz0 hz1
        omega
    -- Both columns are contiguous pairs and |a1 - b1| <= 1
    have ha_cont : a2 = a1 + 1 := by
      by_contra hne
      have hge : a1 + 2 ≤ a2 := by omega
      have hpa1 : ((i : ℤ), a1) ∈ S := mem_cl.mp (by rw [hcol_i]; simp)
      have hpa2 : ((i : ℤ), a2) ∈ S := mem_cl.mp (by rw [hcol_i]; simp)
      have h1 := hbridge2 a1 ⟨_, hpa1, le_rfl⟩ ⟨_, hpa2, by omega⟩
      have h2 := hbridge2 (a1 + 1) ⟨_, hpa1, by omega⟩ ⟨_, hpa2, by omega⟩
      omega
    have hb_cont : b2 = b1 + 1 := by
      by_contra hne
      have hge : b1 + 2 ≤ b2 := by omega
      have hpb1 : ((j : ℤ), b1) ∈ S := mem_cl.mp (by rw [hcol_j]; simp)
      have hpb2 : ((j : ℤ), b2) ∈ S := mem_cl.mp (by rw [hcol_j]; simp)
      have h1 := hbridge2 b1 ⟨_, hpb1, le_rfl⟩ ⟨_, hpb2, by omega⟩
      have h2 := hbridge2 (b1 + 1) ⟨_, hpb1, by omega⟩ ⟨_, hpb2, by omega⟩
      omega
    have hab_close : a1 ≤ b1 + 1 ∧ b1 ≤ a1 + 1 := by
      constructor
      · by_contra hgt
        have hpa1 : ((i : ℤ), a1) ∈ S := mem_cl.mp (by rw [hcol_i]; simp)
        have hpb1 : ((j : ℤ), b1) ∈ S := mem_cl.mp (by rw [hcol_j]; simp)
        have h := hbridge2 (b1 + 1) ⟨_, hpb1, by omega⟩ ⟨_, hpa1, by omega⟩
        omega
      · by_contra hgt
        have hpa1 : ((i : ℤ), a1) ∈ S := mem_cl.mp (by rw [hcol_i]; simp)
        have hpb1 : ((j : ℤ), b1) ∈ S := mem_cl.mp (by rw [hcol_j]; simp)
        have h := hbridge2 (a1 + 1) ⟨_, hpa1, by omega⟩ ⟨_, hpb1, by omega⟩
        omega
    -- Left and right singleton runs
    have hLrun : ∃ yL : ℤ, (if i = 0 then yL = 0 else yL ∈ cl S i) ∧
        ∀ k < i, cl S k = {yL} := by
      by_cases h0 : i = 0
      · exact ⟨0, by simp [h0], fun k hk => by omega⟩
      · rcases singleton_run_left hconn hcol_ne (fun k hk => hother k (by omega) (by omega) (by omega))
          (by omega) hi_lt with ⟨yL, hyLi, hyLall⟩
        exact ⟨yL, by simp [h0, hyLi], hyLall⟩
    have hRrun : ∃ yR : ℤ, (if j + 1 = w then yR = 0 else yR ∈ cl S j) ∧
        ∀ k, j < k → k < w → cl S k = {yR} := by
      by_cases hw' : j + 1 = w
      · exact ⟨0, by simp [hw'], fun k hk1 hk2 => by omega⟩
      · rcases singleton_run_right j hconn hcol_ne (fun k hk1 hk2 => hother k hk2 (by omega) (by omega))
          (by omega) with ⟨yR, hyRj, hyRall⟩
        exact ⟨yR, by simp [hw', hyRj], hyRall⟩
    rcases hLrun with ⟨yL, hyL_cond, hyL_all⟩
    rcases hRrun with ⟨yR, hyR_cond, hyR_all⟩
    -- Subcase j = i + 1 (Profile B2) vs i + 2 <= j (Profile B1)
    by_cases hadj_ij : j = i + 1
    · -- Profile B2
      have hmin_zero : min a1 b1 = 0 := by
        have ha0 : 0 ≤ a1 := (hnonneg ((i : ℤ), a1) (mem_cl.mp (by rw [hcol_i]; simp))).2
        have hb0 : 0 ≤ b1 := (hnonneg ((j : ℤ), b1) (mem_cl.mp (by rw [hcol_j]; simp))).2
        have hle0 : min a1 b1 ≤ 0 := by
          have hpy_mem : py0.2 ∈ cl S py0.1.toNat := by
            have ⟨h0, _⟩ := hx py0 hpy0
            rw [mem_cl]; convert hpy0 using 1; exact Prod.ext (by omega) rfl
          have hklt : py0.1.toNat < w := by have := hx py0 hpy0; omega
          have hpy_in : py0.2 ∈ cl S i ∨ py0.2 ∈ cl S j := by
            by_cases h1 : py0.1.toNat = i
            · left; rwa [← h1]
            · by_cases h2 : py0.1.toNat = j
              · right; rwa [← h2]
              · by_cases h3 : py0.1.toNat < i
                · left
                  rw [hyL_all _ h3, mem_singleton] at hpy_mem
                  rw [hpy_mem]; simpa [show i ≠ 0 by omega] using hyL_cond
                · right
                  rw [hyR_all _ (by omega) hklt, mem_singleton] at hpy_mem
                  rw [hpy_mem]; simpa [show j + 1 ≠ w by omega] using hyR_cond
          rw [hpy0y, hcol_i, hcol_j] at hpy_in
          simp only [mem_insert, mem_singleton] at hpy_in
          omega
        omega
      have hshape : ∃ s : Fin 3, shape2a s = a1 ∧ shape2b s = b1 := by
        have hcases_ab : (a1 = 0 ∧ b1 = 0) ∨ (a1 = 0 ∧ b1 = 1) ∨ (a1 = 1 ∧ b1 = 0) := by omega
        rcases hcases_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨0, by simp [shape2a, h1], by simp [shape2b, h2]⟩
        · exact ⟨1, by simp [shape2a, h1], by simp [shape2b, h2]⟩
        · exact ⟨2, by simp [shape2a, h1], by simp [shape2b, h2]⟩
      rcases hshape with ⟨s, hsa, hsb⟩
      have hS_eq : S = mkP w (colB2 i s yL yR) := by
        rw [← hmk]
        ext p
        simp only [mem_mkP]
        refine exists_congr fun k => and_congr_right fun hk => and_congr_right fun _ => ?_
        unfold colB2
        split_ifs with h1 h2 h3
        · subst h1; rw [hcol_i, ha_cont, hsa]
        · rw [h2, ← hadj_ij, hcol_j, hb_cont, hsb]
        · rw [hyL_all k h3]
        · rw [hyR_all k (by omega) hk]
      apply mem_union_left
      apply mem_union_right
      rw [polysB2, mem_image]
      refine ⟨(i, s, yL, yR), ?_, hS_eq.symm⟩
      rw [mem_domB2]
      refine ⟨by omega, ?_, ?_⟩
      · rwa [hcol_i, ha_cont, ← hsa] at hyL_cond
      · rw [hcol_j, hb_cont, ← hsb, hadj_ij] at hyR_cond
        simpa [add_assoc] using hyR_cond
    · -- Profile B1: i + 2 <= j
      have hij2 : i + 2 ≤ j := by omega
      rcases singleton_run_mid hconn hcol_ne
        (fun k hk1 hk2 => hother k (by omega) (by omega) (by omega)) hij2 hj_lt with
        ⟨yM, hyMi, hyMj, hyMall⟩
      have hmin_zero : min a1 b1 = 0 := by
        have ha0 : 0 ≤ a1 := (hnonneg ((i : ℤ), a1) (mem_cl.mp (by rw [hcol_i]; simp))).2
        have hb0 : 0 ≤ b1 := (hnonneg ((j : ℤ), b1) (mem_cl.mp (by rw [hcol_j]; simp))).2
        have hle0 : min a1 b1 ≤ 0 := by
          have hpy_mem : py0.2 ∈ cl S py0.1.toNat := by
            have ⟨h0, _⟩ := hx py0 hpy0
            rw [mem_cl]; convert hpy0 using 1; exact Prod.ext (by omega) rfl
          have hklt : py0.1.toNat < w := by have := hx py0 hpy0; omega
          have hpy_in : py0.2 ∈ cl S i ∨ py0.2 ∈ cl S j := by
            by_cases h1 : py0.1.toNat = i
            · left; rwa [← h1]
            · by_cases h2 : py0.1.toNat = j
              · right; rwa [← h2]
              · by_cases h3 : py0.1.toNat < i
                · left
                  rw [hyL_all _ h3, mem_singleton] at hpy_mem
                  rw [hpy_mem]; simpa [show i ≠ 0 by omega] using hyL_cond
                · by_cases h4 : py0.1.toNat < j
                  · left
                    rw [hyMall _ (by omega) h4, mem_singleton] at hpy_mem
                    rwa [hpy_mem]
                  · right
                    rw [hyR_all _ (by omega) hklt, mem_singleton] at hpy_mem
                    rw [hpy_mem]; simpa [show j + 1 ≠ w by omega] using hyR_cond
          rw [hpy0y, hcol_i, hcol_j] at hpy_in
          simp only [mem_insert, mem_singleton] at hpy_in
          omega
        omega
      have hshape : ∃ s : Fin 4, shape1a s = a1 ∧ shape1b s = b1 ∧ shape1m s = yM := by
        rw [hcol_i, ha_cont, mem_insert, mem_singleton] at hyMi
        rw [hcol_j, hb_cont, mem_insert, mem_singleton] at hyMj
        have hcases_abm :
            (a1 = 0 ∧ b1 = 0 ∧ yM = 0) ∨ (a1 = 0 ∧ b1 = 0 ∧ yM = 1) ∨
            (a1 = 0 ∧ b1 = 1 ∧ yM = 1) ∨ (a1 = 1 ∧ b1 = 0 ∧ yM = 1) := by omega
        rcases hcases_abm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact ⟨0, by simp [shape1a, h1], by simp [shape1b, h2], by simp [shape1m, h3]⟩
        · exact ⟨1, by simp [shape1a, h1], by simp [shape1b, h2], by simp [shape1m, h3]⟩
        · exact ⟨2, by simp [shape1a, h1], by simp [shape1b, h2], by simp [shape1m, h3]⟩
        · exact ⟨3, by simp [shape1a, h1], by simp [shape1b, h2], by simp [shape1m, h3]⟩
      rcases hshape with ⟨s, hsa, hsb, hsm⟩
      have hS_eq : S = mkP w (colB1 i j s yL yR) := by
        rw [← hmk]
        ext p
        simp only [mem_mkP]
        refine exists_congr fun k => and_congr_right fun hk => and_congr_right fun _ => ?_
        unfold colB1
        split_ifs with h1 h2 h3 h4
        · subst h1; rw [hcol_i, ha_cont, hsa]
        · subst h2; rw [hcol_j, hb_cont, hsb]
        · rw [hyL_all k h3]
        · rw [hyMall k (by omega) h4, hsm]
        · rw [hyR_all k (by omega) hk]
      apply mem_union_right
      rw [polysB1, mem_image]
      refine ⟨(i, j, s, yL, yR), ?_, hS_eq.symm⟩
      rw [mem_domB1]
      refine ⟨hij2, hj_lt, ?_, ?_⟩
      · rwa [hcol_i, ha_cont, ← hsa] at hyL_cond
      · rwa [hcol_j, hb_cont, ← hsb] at hyR_cond

/-! ## Final count -/

private lemma polySet_eq_finset (k : ℕ) :
    polySet (k + 5) (k + 3) = ((polysA (k + 3) ∪ polysB2 (k + 3) ∪ polysB1 (k + 3) :
      Finset (Finset (ℤ × ℤ))) : Set (Finset (ℤ × ℤ))) := by
  ext S
  simp only [mem_coe]
  constructor
  · exact polySet_subset_union (k + 3) (by omega) S
  · intro h
    simp only [mem_union] at h
    rcases h with (hA | hB2) | hB1
    · exact polysA_subset (k + 3) (by omega) S hA
    · exact polysB2_subset (k + 3) (by omega) S hB2
    · exact polysB1_subset (k + 3) (by omega) S hB1

private lemma T_formula (n : ℕ) (hn : 5 ≤ n) :
    (T n (n - 2) : ℤ) = 8 * (n : ℤ) ^ 2 - 51 * n + 86 := by
  set k := n - 5
  have hn_eq : n = k + 5 := by omega
  rw [hn_eq, show k + 5 - 2 = k + 3 by omega]
  unfold T
  rw [polySet_eq_finset k, Set.ncard_coe_finset]
  have hdisj1 : Disjoint (polysA (k + 3)) (polysB2 (k + 3)) := disjoint_A_B2 (k + 3)
  have hdisj2 : Disjoint (polysA (k + 3) ∪ polysB2 (k + 3)) (polysB1 (k + 3)) :=
    disjoint_union_left.mpr ⟨disjoint_A_B1 (k + 3), disjoint_B2_B1 (k + 3)⟩
  rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1,
    card_polysA, card_polysB2, card_polysB1]
  push_cast
  ring

end OMA.P_oeis_a308359

theorem OMA.solution : type_of% @OMA.S_oeis_a308359.main :=
  fun n hn => OMA.P_oeis_a308359.T_formula n hn
