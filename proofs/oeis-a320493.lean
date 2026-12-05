import OMAStatements.S_oeis_a320493
import Mathlib

open OMA.S_oeis_a320493

namespace OEISA320493

private def cell7 (p : Point) : Fin 7 :=
  ⟨((p.1 + 3 * p.2) % 7).toNat, by omega⟩

private def rep : Fin 7 → Point
  | 0 => (0, 0)
  | 1 => (-2, 1)
  | 2 => (-1, 1)
  | 3 => (0, 1)
  | 4 => (-2, 2)
  | 5 => (-1, 2)
  | 6 => (-1, 0)

private def dir : Fin 6 → Point
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | 2 => (0, 1)
  | 3 => (0, -1)
  | 4 => (-1, 1)
  | 5 => (1, -1)

private def dirNeg : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4

private def forb7 (c : Fin 7) (d : Fin 6) : Bool :=
  (c == 0 && d == 0) || (c == 0 && d == 2) || (c == 1 && d == 4)

private def addPt (p q : Point) : Point := (p.1 + q.1, p.2 + q.2)

private def stepAllowed (c : Fin 7) (d : Fin 6) : Bool :=
  !forb7 c d && !forb7 (cell7 (addPt (rep c) (dir d))) (dirNeg d)

private def toPoint (c : Fin 7) (u v : ℤ) : Point :=
  ((rep c).1 + u + 3 * v, (rep c).2 + 2 * u - v)

private def fromPoint (p : Point) : Fin 7 × ℤ × ℤ :=
  let c := cell7 p
  let r := rep c
  let dx := p.1 - r.1
  let dy := p.2 - r.2
  (c, (dx + 3 * dy) / 7, (2 * dx - dy) / 7)

private lemma cell7_rep (c : Fin 7) : cell7 (rep c) = c := by
  fin_cases c <;> decide

private lemma cell7_toPoint (c : Fin 7) (u v : ℤ) : cell7 (toPoint c u v) = c := by
  apply Fin.ext
  fin_cases c <;> simp only [cell7, toPoint, rep] <;> omega

private lemma fromPoint_toPoint (c : Fin 7) (u v : ℤ) :
    fromPoint (toPoint c u v) = (c, u, v) := by
  have hc := cell7_toPoint c u v
  simp only [fromPoint, hc]
  ext
  · rfl
  · simp only [toPoint]
    omega
  · simp only [toPoint]
    omega

private lemma toPoint_fromPoint (p : Point) :
    let x := fromPoint p
    toPoint x.1 x.2.1 x.2.2 = p := by
  rcases p with ⟨px, py⟩
  simp only [fromPoint, toPoint]
  have hmod : ((px + 3 * py) % 7).toNat < 7 := by omega
  generalize hkg : (⟨((px + 3 * py) % 7).toNat, hmod⟩ : Fin 7) = c
  have hcell : cell7 (px, py) = c := hkg
  have hcval : (c.1 : ℤ) = (px + 3 * py) % 7 := by
    have : c.1 = ((px + 3 * py) % 7).toNat := by rw [← hkg]
    omega
  rw [hcell]
  fin_cases c <;> simp only [rep] at hcval ⊢ <;> ext <;> omega

private def pointEquiv : (Fin 7 × ℤ × ℤ) ≃ Point where
  toFun x := toPoint x.1 x.2.1 x.2.2
  invFun := fromPoint
  left_inv := by rintro ⟨c, u, v⟩; exact fromPoint_toPoint c u v
  right_inv := toPoint_fromPoint

private def stepCell (c : Fin 7) (d : Fin 6) : Fin 7 :=
  (fromPoint (addPt (rep c) (dir d))).1

private def stepDu (c : Fin 7) (d : Fin 6) : ℤ :=
  (fromPoint (addPt (rep c) (dir d))).2.1

private def stepDv (c : Fin 7) (d : Fin 6) : ℤ :=
  (fromPoint (addPt (rep c) (dir d))).2.2

private lemma addPt_toPoint (c : Fin 7) (u v : ℤ) (d : Fin 6) :
    addPt (toPoint c u v) (dir d) = toPoint (stepCell c d) (u + stepDu c d) (v + stepDv c d) := by
  have hbase : addPt (rep c) (dir d) = toPoint (stepCell c d) (stepDu c d) (stepDv c d) :=
    (toPoint_fromPoint (addPt (rep c) (dir d))).symm
  have h1 := congrArg Prod.fst hbase
  have h2 := congrArg Prod.snd hbase
  simp only [addPt, toPoint] at h1 h2 ⊢
  ext <;> omega

private lemma cell7_addPt (p : Point) (d : Fin 6) :
    cell7 (addPt p (dir d)) = stepCell (cell7 p) d := by
  obtain ⟨⟨c, u, v⟩, rfl⟩ := pointEquiv.surjective p
  change cell7 (addPt (toPoint c u v) (dir d)) = stepCell (cell7 (toPoint c u v)) d
  rw [addPt_toPoint, cell7_toPoint, cell7_toPoint]

private lemma forbidden_iff_forb7 (p : Point) (d : Fin 6) :
    forbidden p (dir d) ↔ forb7 (cell7 p) d = true := by
  rcases p with ⟨px, py⟩
  have h2 : py % 2 = 0 ∨ py % 2 = 1 := by omega
  rcases h2 with h2 | h2 <;>
    fin_cases d <;> simp [forbidden, cell, dir, forb7, cell7, h2] <;> omega

private lemma dir_neg_eq (d : Fin 6) : -dir d = dir (dirNeg d) := by
  fin_cases d <;> decide

private lemma stepAllowed_symm (c : Fin 7) (d : Fin 6) :
    stepAllowed (stepCell c d) (dirNeg d) = stepAllowed c d := by
  fin_cases c <;> fin_cases d <;> decide

private lemma adj_iff (p q : Point) :
    packingGraph.Adj p q ↔ ∃ d : Fin 6, q = addPt p (dir d) ∧ stepAllowed (cell7 p) d = true := by
  rw [packingGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, hr | hr⟩
    · rcases hr with ⟨hd, hfp, hfq⟩
      have hex : ∃ d : Fin 6, q - p = dir d := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h | h | h | h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
        · exact ⟨4, h⟩
        · exact ⟨5, h⟩
      obtain ⟨d, hdq⟩ := hex
      have hqeq : q = addPt p (dir d) := by
        have h1 := congrArg Prod.fst hdq
        have h2 := congrArg Prod.snd hdq
        simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
        ext <;> simp only [addPt] <;> omega
      have hnd : -(q - p) = dir (dirNeg d) := by rw [hdq, dir_neg_eq]
      rw [hdq, forbidden_iff_forb7] at hfp
      rw [hnd, forbidden_iff_forb7, hqeq, cell7_addPt] at hfq
      refine ⟨d, hqeq, ?_⟩
      have hsc : stepCell (cell7 p) d = cell7 (addPt (rep (cell7 p)) (dir d)) := by
        simp [stepCell, fromPoint]
      rw [hsc] at hfq
      simp only [stepAllowed, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨Bool.eq_false_iff.mpr hfp, Bool.eq_false_iff.mpr hfq⟩
    · rcases hr with ⟨hd, hfq, hfp⟩
      have hex : ∃ d : Fin 6, p - q = dir d := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h | h | h | h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
        · exact ⟨4, h⟩
        · exact ⟨5, h⟩
      obtain ⟨d, hdp⟩ := hex
      have hpeq : p = addPt q (dir d) := by
        have h1 := congrArg Prod.fst hdp
        have h2 := congrArg Prod.snd hdp
        simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
        ext <;> simp only [addPt] <;> omega
      have hqeq : q = addPt p (dir (dirNeg d)) := by
        have hneg : dir (dirNeg d) = -dir d := (dir_neg_eq d).symm
        have h1 := congrArg Prod.fst hpeq
        have h2 := congrArg Prod.snd hpeq
        simp only [addPt] at h1 h2
        ext <;> simp only [addPt, hneg, Prod.fst_neg, Prod.snd_neg] <;> omega
      have hnd : -(p - q) = dir (dirNeg d) := by rw [hdp, dir_neg_eq]
      rw [hdp, forbidden_iff_forb7] at hfq
      rw [hnd, forbidden_iff_forb7, hpeq, cell7_addPt] at hfp
      have haq : stepAllowed (cell7 q) d = true := by
        have hsc : stepCell (cell7 q) d = cell7 (addPt (rep (cell7 q)) (dir d)) := by
          simp [stepCell, fromPoint]
        rw [hsc] at hfp
        simp only [stepAllowed, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨Bool.eq_false_iff.mpr hfq, Bool.eq_false_iff.mpr hfp⟩
      refine ⟨dirNeg d, hqeq, ?_⟩
      rw [hpeq, cell7_addPt, stepAllowed_symm]
      exact haq
  · rintro ⟨d, rfl, hall⟩
    have hne : p ≠ addPt p (dir d) := by
      intro heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      fin_cases d <;> simp only [addPt, dir] at h1 h2 <;> omega
    refine ⟨hne, Or.inl ?_⟩
    have hsub : addPt p (dir d) - p = dir d := by
      ext <;> simp [addPt]
    have hneg : -(addPt p (dir d) - p) = dir (dirNeg d) := by
      rw [hsub, dir_neg_eq]
    have hmem : dir d ∈ ([(1, 0), (-1, 0), (0, 1), (0, -1), (-1, 1), (1, -1)] : List Point) := by
      fin_cases d <;> decide
    simp only [stepAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hall
    refine ⟨by rw [hsub]; exact hmem, ?_, ?_⟩
    · rw [hsub, forbidden_iff_forb7, hall.1]; decide
    · rw [hneg, forbidden_iff_forb7, cell7_addPt]
      have hsc : stepCell (cell7 p) d = cell7 (addPt (rep (cell7 p)) (dir d)) := by
        simp [stepCell, fromPoint]
      rw [hsc, hall.2]; decide

private def vert : Fin 12 → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (1, 1)
  | 2 => (0, 1)
  | 3 => (-1, 2)
  | 4 => (-1, 1)
  | 5 => (-2, 1)
  | 6 => (-1, 0)
  | 7 => (-1, -1)
  | 8 => (0, -1)
  | 9 => (1, -2)
  | 10 => (1, -1)
  | 11 => (2, -1)

private def dval (k : Fin 12) : ℤ :=
  if k.1 % 2 = 0 then 3 else 5

private def form : Fin 12 → ℤ × ℤ
  | 0 => (3, 2)
  | 1 => (2, 3)
  | 2 => (1, 3)
  | 3 => (-1, 2)
  | 4 => (-2, 1)
  | 5 => (-3, -1)
  | 6 => (-3, -2)
  | 7 => (-2, -3)
  | 8 => (-1, -3)
  | 9 => (1, -2)
  | 10 => (2, -1)
  | 11 => (3, 1)

private def evalForm (k : Fin 12) (u v : ℤ) : ℤ :=
  (form k).1 * u + (form k).2 * v

private def offTable : Fin 7 → Fin 12 → ℤ
  | 0, k =>
    match k with
    | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1
    | 6 => 1 | 7 => 0 | 8 => -1 | 9 => -1 | 10 => -1 | 11 => -1
  | 1, k =>
    match k with
    | 0 => -1 | 1 => -1 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 1
    | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 0 | 10 => 0 | 11 => -1
  | 2, _ => 0
  | 3, k =>
    match k with
    | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 0 | 5 => -1
    | 6 => -1 | 7 => -1 | 8 => -1 | 9 => 0 | 10 => 1 | 11 => 1
  | 4, k =>
    match k with
    | 0 => 0 | 1 => -1 | 2 => -1 | 3 => -1 | 4 => -1 | 5 => 0
    | 6 => 0 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => 0
  | 5, k =>
    match k with
    | 0 => 1 | 1 => 0 | 2 => 0 | 3 => -1 | 4 => -1 | 5 => -1
    | 6 => -1 | 7 => 0 | 8 => 0 | 9 => 1 | 10 => 1 | 11 => 1
  | 6, k =>
    match k with
    | 0 => -1 | 1 => -1 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 1
    | 6 => 1 | 7 => 1 | 8 => 0 | 9 => -1 | 10 => -1 | 11 => -1

private def fTerm (c : Fin 7) (u v : ℤ) (k : Fin 12) : ℤ :=
  evalForm k u v + offTable c k

private def distVal (c : Fin 7) (u v : ℤ) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty (fTerm c u v)

private def distPt (p : Point) : ℤ :=
  let x := fromPoint p
  distVal x.1 x.2.1 x.2.2

private def delta (c : Fin 7) (d : Fin 6) (k : Fin 12) : ℤ :=
  evalForm k (stepDu c d) (stepDv c d) + offTable (stepCell c d) k - offTable c k

private lemma fTerm_step (c : Fin 7) (u v : ℤ) (d : Fin 6) (k : Fin 12) :
    fTerm (stepCell c d) (u + stepDu c d) (v + stepDv c d) k =
      fTerm c u v k + delta c d k := by
  simp only [fTerm, evalForm, delta]
  ring

private lemma delta_le_one :
    ∀ (c : Fin 7) (d : Fin 6) (k : Fin 12), stepAllowed c d = true → delta c d k ≤ 1 := by
  decide

private lemma distVal_nonneg (c : Fin 7) (u v : ℤ) : 0 ≤ distVal c u v := by
  have h0 : fTerm c u v 0 ≤ distVal c u v := Finset.le_sup' (fTerm c u v) (Finset.mem_univ 0)
  have h6 : fTerm c u v 6 ≤ distVal c u v := Finset.le_sup' (fTerm c u v) (Finset.mem_univ 6)
  have hsum : 0 ≤ offTable c 0 + offTable c 6 := by fin_cases c <;> decide
  have hev : evalForm 0 u v + evalForm 6 u v = 0 := by
    simp only [evalForm, form]; ring
  simp only [fTerm] at h0 h6
  linarith

private lemma distPt_start : distPt (-1, 1) = 0 := by
  decide

private lemma distPt_adj_le {p q : Point} (h : packingGraph.Adj p q) :
    distPt q ≤ distPt p + 1 := by
  obtain ⟨d, rfl, hall⟩ := (adj_iff p q).mp h
  obtain ⟨⟨c, u, v⟩, rfl⟩ := pointEquiv.surjective p
  change distPt (addPt (toPoint c u v) (dir d)) ≤ distPt (toPoint c u v) + 1
  rw [addPt_toPoint]
  simp only [distPt, fromPoint_toPoint]
  have hc : cell7 (toPoint c u v) = c := cell7_toPoint c u v
  change stepAllowed (cell7 (toPoint c u v)) d = true at hall
  rw [hc] at hall
  refine Finset.sup'_le _ _ fun k _ => ?_
  rw [fTerm_step]
  have h1 : fTerm c u v k ≤ distVal c u v := Finset.le_sup' (fTerm c u v) (Finset.mem_univ k)
  have h2 : delta c d k ≤ 1 := delta_le_one c d k hall
  linarith

private lemma distPt_le_walk_length {p q : Point} (w : packingGraph.Walk p q) :
    distPt q ≤ distPt p + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab w ih =>
    have hstep := distPt_adj_le hab
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma distPt_le_edist (p : Point) :
    ((distPt p).toNat : ℕ∞) ≤ packingGraph.edist (-1, 1) p := by
  rw [SimpleGraph.edist]
  refine le_iInf fun w => ?_
  have h := distPt_le_walk_length w
  rw [distPt_start, zero_add] at h
  have hnat : (distPt p).toNat ≤ w.length := by omega
  exact_mod_cast hnat

private inductive Sector : Type
  | origin
  | ray (k : Fin 12) (s : ℕ)
  | cone (k : Fin 12) (s t : ℕ)
  deriving DecidableEq

private def cr (k : Fin 12) (u v : ℤ) : ℤ :=
  (vert k).1 * v - (vert k).2 * u

private def sectorToUV : Sector → ℤ × ℤ
  | .origin => (0, 0)
  | .ray k s => ((s + 1 : ℤ) * (vert k).1, (s + 1 : ℤ) * (vert k).2)
  | .cone k s t =>
      ((s + 1 : ℤ) * (vert k).1 + (t + 1 : ℤ) * (vert (k + 1)).1,
       (s + 1 : ℤ) * (vert k).2 + (t + 1 : ℤ) * (vert (k + 1)).2)

private lemma cr_decomp (k : Fin 12) (u v : ℤ) :
    ((-cr (k + 1) u v) * (vert k).1 + (cr k u v) * (vert (k + 1)).1 = u) ∧
    ((-cr (k + 1) u v) * (vert k).2 + (cr k u v) * (vert (k + 1)).2 = v) := by
  fin_cases k <;> constructor <;> simp [cr, vert] <;> ring

private lemma cr_sector_ray (k : Fin 12) (s : ℕ) :
    cr k ((s + 1 : ℤ) * (vert k).1) ((s + 1 : ℤ) * (vert k).2) = 0 ∧
    cr (k + 1) ((s + 1 : ℤ) * (vert k).1) ((s + 1 : ℤ) * (vert k).2) = -(s + 1 : ℤ) := by
  fin_cases k <;> constructor <;> simp [cr, vert] <;> ring

private lemma cr_sector_cone (k : Fin 12) (s t : ℕ) :
    cr k ((s + 1 : ℤ) * (vert k).1 + (t + 1 : ℤ) * (vert (k + 1)).1)
         ((s + 1 : ℤ) * (vert k).2 + (t + 1 : ℤ) * (vert (k + 1)).2) = (t + 1 : ℤ) ∧
    cr (k + 1) ((s + 1 : ℤ) * (vert k).1 + (t + 1 : ℤ) * (vert (k + 1)).1)
               ((s + 1 : ℤ) * (vert k).2 + (t + 1 : ℤ) * (vert (k + 1)).2) = -(s + 1 : ℤ) := by
  fin_cases k <;> constructor <;> simp [cr, vert] <;> ring

private lemma sector_cond_unique {j k : Fin 12} {u v : ℤ}
    (hj : 0 ≤ cr j u v ∧ cr (j + 1) u v < 0)
    (hk : 0 ≤ cr k u v ∧ cr (k + 1) u v < 0) : j = k := by
  fin_cases j <;> fin_cases k <;> simp [cr, vert] at hj hk <;> first | rfl | omega

private lemma sector_cond_exists {u v : ℤ} (h : u ≠ 0 ∨ v ≠ 0) :
    ∃ k : Fin 12, 0 ≤ cr k u v ∧ cr (k + 1) u v < 0 := by
  by_cases h0 : 0 ≤ v ∧ v - u < 0
  · exact ⟨0, by simpa [cr, vert] using h0⟩
  by_cases h1 : 0 ≤ v - u ∧ -u < 0
  · exact ⟨1, by simpa [cr, vert] using h1⟩
  by_cases h2 : 0 ≤ -u ∧ -v - 2 * u < 0
  · exact ⟨2, by simpa [cr, vert] using h2⟩
  by_cases h3 : 0 ≤ -v - 2 * u ∧ -v - u < 0
  · exact ⟨3, by simpa [cr, vert] using h3⟩
  by_cases h4 : 0 ≤ -v - u ∧ -2 * v - u < 0
  · exact ⟨4, by simpa [cr, vert] using h4⟩
  by_cases h5 : 0 ≤ -2 * v - u ∧ -v < 0
  · exact ⟨5, by simpa [cr, vert] using h5⟩
  by_cases h6 : 0 ≤ -v ∧ -v + u < 0
  · exact ⟨6, by simpa [cr, vert] using h6⟩
  by_cases h7 : 0 ≤ -v + u ∧ u < 0
  · exact ⟨7, by simpa [cr, vert] using h7⟩
  by_cases h8 : 0 ≤ u ∧ v + 2 * u < 0
  · exact ⟨8, by simpa [cr, vert] using h8⟩
  by_cases h9 : 0 ≤ v + 2 * u ∧ v + u < 0
  · exact ⟨9, by simpa [cr, vert] using h9⟩
  by_cases h10 : 0 ≤ v + u ∧ 2 * v + u < 0
  · exact ⟨10, by simpa [cr, vert] using h10⟩
  exact ⟨11, by simp [cr, vert]; omega⟩

private lemma sectorToUV_bijective : Function.Bijective sectorToUV := by
  constructor
  · intro x y hxy
    cases x with
    | origin =>
      cases y with
      | origin => rfl
      | ray k s =>
        have hcr := cr_sector_ray k s
        have h1 := congrArg Prod.fst hxy
        have h2 := congrArg Prod.snd hxy
        simp only [sectorToUV] at h1 h2
        rw [← h1, ← h2] at hcr
        simp only [cr, mul_zero, sub_zero] at hcr
        omega
      | cone k s t =>
        have hcr := cr_sector_cone k s t
        have h1 := congrArg Prod.fst hxy
        have h2 := congrArg Prod.snd hxy
        simp only [sectorToUV] at h1 h2
        rw [← h1, ← h2] at hcr
        simp only [cr, mul_zero, sub_zero] at hcr
        omega
    | ray j s =>
      cases y with
      | origin =>
        have hcr := cr_sector_ray j s
        have h1 := congrArg Prod.fst hxy
        have h2 := congrArg Prod.snd hxy
        simp only [sectorToUV] at h1 h2
        rw [h1, h2] at hcr
        simp only [cr, mul_zero, sub_zero] at hcr
        omega
      | ray k s' =>
        have hcj := cr_sector_ray j s
        have hck := cr_sector_ray k s'
        have h1 := congrArg Prod.fst hxy
        have h2 := congrArg Prod.snd hxy
        simp only [sectorToUV] at h1 h2
        rw [h1, h2] at hcj
        have hjk : j = k := sector_cond_unique
          (u := (s' + 1 : ℤ) * (vert k).1) (v := (s' + 1 : ℤ) * (vert k).2)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        subst hjk
        congr 1
        omega
      | cone k s' t' =>
        have hcj := cr_sector_ray j s
        have hck := cr_sector_cone k s' t'
        have h1 := congrArg Prod.fst hxy
        have h2 := congrArg Prod.snd hxy
        simp only [sectorToUV] at h1 h2
        rw [h1, h2] at hcj
        have hjk : j = k := sector_cond_unique
          (u := (s' + 1 : ℤ) * (vert k).1 + (t' + 1 : ℤ) * (vert (k + 1)).1)
          (v := (s' + 1 : ℤ) * (vert k).2 + (t' + 1 : ℤ) * (vert (k + 1)).2)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        subst hjk
        omega
    | cone j s t =>
      cases y with
      | origin =>
        have hcr := cr_sector_cone j s t
        have h1 := congrArg Prod.fst hxy
        have h2 := congrArg Prod.snd hxy
        simp only [sectorToUV] at h1 h2
        rw [h1, h2] at hcr
        simp only [cr, mul_zero, sub_zero] at hcr
        omega
      | ray k s' =>
        have hcj := cr_sector_cone j s t
        have hck := cr_sector_ray k s'
        have h1 := congrArg Prod.fst hxy
        have h2 := congrArg Prod.snd hxy
        simp only [sectorToUV] at h1 h2
        rw [h1, h2] at hcj
        have hjk : j = k := sector_cond_unique
          (u := (s' + 1 : ℤ) * (vert k).1) (v := (s' + 1 : ℤ) * (vert k).2)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        subst hjk
        omega
      | cone k s' t' =>
        have hcj := cr_sector_cone j s t
        have hck := cr_sector_cone k s' t'
        have h1 := congrArg Prod.fst hxy
        have h2 := congrArg Prod.snd hxy
        simp only [sectorToUV] at h1 h2
        rw [h1, h2] at hcj
        have hjk : j = k := sector_cond_unique
          (u := (s' + 1 : ℤ) * (vert k).1 + (t' + 1 : ℤ) * (vert (k + 1)).1)
          (v := (s' + 1 : ℤ) * (vert k).2 + (t' + 1 : ℤ) * (vert (k + 1)).2)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        subst hjk
        have hs : s = s' := by omega
        have ht : t = t' := by omega
        rw [hs, ht]
  · rintro ⟨u, v⟩
    by_cases h0 : u = 0 ∧ v = 0
    · exact ⟨.origin, by simp [sectorToUV, h0.1, h0.2]⟩
    · have hne : u ≠ 0 ∨ v ≠ 0 := by tauto
      obtain ⟨k, hck, hck1⟩ := sector_cond_exists hne
      have hd := cr_decomp k u v
      by_cases hz : cr k u v = 0
      · refine ⟨.ray k ((-cr (k + 1) u v - 1).toNat), ?_⟩
        have hs : ((-cr (k + 1) u v - 1).toNat : ℤ) + 1 = -cr (k + 1) u v := by omega
        simp only [sectorToUV, hs]
        rw [hz, zero_mul, add_zero, zero_mul, add_zero] at hd
        exact Prod.ext hd.1 hd.2
      · refine ⟨.cone k ((-cr (k + 1) u v - 1).toNat) ((cr k u v - 1).toNat), ?_⟩
        have hs : ((-cr (k + 1) u v - 1).toNat : ℤ) + 1 = -cr (k + 1) u v := by omega
        have ht : ((cr k u v - 1).toNat : ℤ) + 1 = cr k u v := by omega
        simp only [sectorToUV, hs, ht]
        exact Prod.ext hd.1 hd.2

private noncomputable def sectorEquiv : Sector ≃ ℤ × ℤ :=
  Equiv.ofBijective sectorToUV sectorToUV_bijective

private noncomputable def totalEquiv : (Fin 7 × Sector) ≃ Point :=
  (Equiv.prodCongr (Equiv.refl (Fin 7)) sectorEquiv).trans pointEquiv

private def roff (c : Fin 7) (k : Fin 12) : ℤ :=
  max (offTable c (k - 1)) (offTable c k)

private def oNat (c : Fin 7) : ℕ :=
  if c = 2 then 0 else 1

private def rStart (c : Fin 7) (k : Fin 12) : ℕ :=
  (dval k + roff c k).toNat

private def cStart (c : Fin 7) (k : Fin 12) : ℕ :=
  (8 + offTable c k).toNat

private def sectorDist (c : Fin 7) : Sector → ℕ
  | .origin => oNat c
  | .ray k s => (if k.1 % 2 = 0 then 3 else 5) * s + rStart c k
  | .cone k s t => (if k.1 % 2 = 0 then 3 * s + 5 * t else 5 * s + 3 * t) + cStart c k

private lemma evalForm_vert_le :
    ∀ (j k : Fin 12), evalForm j (vert k).1 (vert k).2 ≤ dval k := by
  decide

private lemma evalForm_vert_self :
    ∀ (k : Fin 12), evalForm k (vert k).1 (vert k).2 = dval k := by
  decide

private lemma evalForm_vert_prev :
    ∀ (k : Fin 12), evalForm (k - 1) (vert k).1 (vert k).2 = dval k := by
  decide

private lemma evalForm_vert_next :
    ∀ (k : Fin 12), evalForm k (vert (k + 1)).1 (vert (k + 1)).2 = dval (k + 1) := by
  decide

private lemma ray_gap :
    ∀ (c : Fin 7) (k j : Fin 12),
      offTable c j - roff c k ≤ dval k - evalForm j (vert k).1 (vert k).2 := by
  decide

private lemma cone_gap :
    ∀ (c : Fin 7) (k j : Fin 12),
      offTable c j - offTable c k ≤
        (dval k - evalForm j (vert k).1 (vert k).2) +
        (dval (k + 1) - evalForm j (vert (k + 1)).1 (vert (k + 1)).2) := by
  decide

private lemma distVal_origin : ∀ (c : Fin 7), distVal c 0 0 = (oNat c : ℤ) := by
  decide

private lemma dval_add_roff_nonneg : ∀ (c : Fin 7) (k : Fin 12), 0 ≤ dval k + roff c k := by
  decide

private lemma eight_add_off_nonneg : ∀ (c : Fin 7) (k : Fin 12), 0 ≤ 8 + offTable c k := by
  decide

private lemma dval_pair_sum : ∀ (k : Fin 12), dval k + dval (k + 1) = 8 := by
  decide

private lemma distVal_ray (c : Fin 7) (k : Fin 12) (s : ℕ) :
    distVal c ((s + 1 : ℤ) * (vert k).1) ((s + 1 : ℤ) * (vert k).2) =
      dval k * (s + 1 : ℤ) + roff c k := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ => ?_
    have h1 := evalForm_vert_le j k
    have h2 := ray_gap c k j
    have hs : (0 : ℤ) ≤ s := Nat.cast_nonneg s
    have hlin : fTerm c ((s + 1 : ℤ) * (vert k).1) ((s + 1 : ℤ) * (vert k).2) j =
        (s + 1 : ℤ) * evalForm j (vert k).1 (vert k).2 + offTable c j := by
      simp only [fTerm, evalForm]; ring
    rw [hlin]
    nlinarith
  · have hmax : roff c k = offTable c (k - 1) ∨ roff c k = offTable c k := max_choice _ _
    rcases hmax with h | h
    · have hle : fTerm c ((s + 1 : ℤ) * (vert k).1) ((s + 1 : ℤ) * (vert k).2) (k - 1) ≤
          distVal c ((s + 1 : ℤ) * (vert k).1) ((s + 1 : ℤ) * (vert k).2) :=
        Finset.le_sup' (fTerm c ((s + 1 : ℤ) * (vert k).1) ((s + 1 : ℤ) * (vert k).2))
          (Finset.mem_univ (k - 1))
      have hlin : fTerm c ((s + 1 : ℤ) * (vert k).1) ((s + 1 : ℤ) * (vert k).2) (k - 1) =
          dval k * (s + 1 : ℤ) + roff c k := by
        have hev := evalForm_vert_prev k
        calc
          fTerm c ((s + 1 : ℤ) * (vert k).1) ((s + 1 : ℤ) * (vert k).2) (k - 1)
              = evalForm (k - 1) (vert k).1 (vert k).2 * (s + 1 : ℤ) + offTable c (k - 1) := by
            simp only [fTerm, evalForm]; ring
          _ = dval k * (s + 1 : ℤ) + roff c k := by rw [hev, h]
      linarith
    · have hle : fTerm c ((s + 1 : ℤ) * (vert k).1) ((s + 1 : ℤ) * (vert k).2) k ≤
          distVal c ((s + 1 : ℤ) * (vert k).1) ((s + 1 : ℤ) * (vert k).2) :=
        Finset.le_sup' (fTerm c ((s + 1 : ℤ) * (vert k).1) ((s + 1 : ℤ) * (vert k).2))
          (Finset.mem_univ k)
      have hlin : fTerm c ((s + 1 : ℤ) * (vert k).1) ((s + 1 : ℤ) * (vert k).2) k =
          dval k * (s + 1 : ℤ) + roff c k := by
        have hev := evalForm_vert_self k
        calc
          fTerm c ((s + 1 : ℤ) * (vert k).1) ((s + 1 : ℤ) * (vert k).2) k
              = evalForm k (vert k).1 (vert k).2 * (s + 1 : ℤ) + offTable c k := by
            simp only [fTerm, evalForm]; ring
          _ = dval k * (s + 1 : ℤ) + roff c k := by rw [hev, h]
      linarith

private lemma distVal_cone (c : Fin 7) (k : Fin 12) (s t : ℕ) :
    distVal c ((s + 1 : ℤ) * (vert k).1 + (t + 1 : ℤ) * (vert (k + 1)).1)
              ((s + 1 : ℤ) * (vert k).2 + (t + 1 : ℤ) * (vert (k + 1)).2) =
      dval k * (s + 1 : ℤ) + dval (k + 1) * (t + 1 : ℤ) + offTable c k := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ => ?_
    have h1 := evalForm_vert_le j k
    have h2 := evalForm_vert_le j (k + 1)
    have h3 := cone_gap c k j
    have hs : (0 : ℤ) ≤ s := Nat.cast_nonneg s
    have ht : (0 : ℤ) ≤ t := Nat.cast_nonneg t
    have hlin : fTerm c ((s + 1 : ℤ) * (vert k).1 + (t + 1 : ℤ) * (vert (k + 1)).1)
                        ((s + 1 : ℤ) * (vert k).2 + (t + 1 : ℤ) * (vert (k + 1)).2) j =
        (s + 1 : ℤ) * evalForm j (vert k).1 (vert k).2 +
        (t + 1 : ℤ) * evalForm j (vert (k + 1)).1 (vert (k + 1)).2 + offTable c j := by
      simp only [fTerm, evalForm]; ring
    rw [hlin]
    nlinarith
  · have hle : fTerm c ((s + 1 : ℤ) * (vert k).1 + (t + 1 : ℤ) * (vert (k + 1)).1)
                       ((s + 1 : ℤ) * (vert k).2 + (t + 1 : ℤ) * (vert (k + 1)).2) k ≤
        distVal c ((s + 1 : ℤ) * (vert k).1 + (t + 1 : ℤ) * (vert (k + 1)).1)
                  ((s + 1 : ℤ) * (vert k).2 + (t + 1 : ℤ) * (vert (k + 1)).2) :=
      Finset.le_sup'
        (fTerm c ((s + 1 : ℤ) * (vert k).1 + (t + 1 : ℤ) * (vert (k + 1)).1)
                 ((s + 1 : ℤ) * (vert k).2 + (t + 1 : ℤ) * (vert (k + 1)).2))
        (Finset.mem_univ k)
    have hlin : fTerm c ((s + 1 : ℤ) * (vert k).1 + (t + 1 : ℤ) * (vert (k + 1)).1)
                        ((s + 1 : ℤ) * (vert k).2 + (t + 1 : ℤ) * (vert (k + 1)).2) k =
        dval k * (s + 1 : ℤ) + dval (k + 1) * (t + 1 : ℤ) + offTable c k := by
      have hev1 := evalForm_vert_self k
      have hev2 := evalForm_vert_next k
      calc
        fTerm c ((s + 1 : ℤ) * (vert k).1 + (t + 1 : ℤ) * (vert (k + 1)).1)
                ((s + 1 : ℤ) * (vert k).2 + (t + 1 : ℤ) * (vert (k + 1)).2) k
            = evalForm k (vert k).1 (vert k).2 * (s + 1 : ℤ) +
              evalForm k (vert (k + 1)).1 (vert (k + 1)).2 * (t + 1 : ℤ) + offTable c k := by
          simp only [fTerm, evalForm]; ring
        _ = dval k * (s + 1 : ℤ) + dval (k + 1) * (t + 1 : ℤ) + offTable c k := by
          rw [hev1, hev2]
    linarith

private lemma distVal_sector (c : Fin 7) (sec : Sector) :
    distVal c (sectorToUV sec).1 (sectorToUV sec).2 = (sectorDist c sec : ℤ) := by
  cases sec with
  | origin =>
    exact distVal_origin c
  | ray k s =>
    simp only [sectorToUV, sectorDist, rStart]
    rw [distVal_ray]
    have hnn := dval_add_roff_nonneg c k
    have hto : ((dval k + roff c k).toNat : ℤ) = dval k + roff c k := Int.toNat_of_nonneg hnn
    have hd : (dval k) = if k.1 % 2 = 0 then 3 else 5 := rfl
    push_cast
    rw [hto]
    split_ifs with h
    · rw [hd, if_pos h]; ring
    · rw [hd, if_neg h]; ring
  | cone k s t =>
    simp only [sectorToUV, sectorDist, cStart]
    rw [distVal_cone]
    have hnn := eight_add_off_nonneg c k
    have hto : ((8 + offTable c k).toNat : ℤ) = 8 + offTable c k := Int.toNat_of_nonneg hnn
    have hsum := dval_pair_sum k
    have hd : dval k = if k.1 % 2 = 0 then 3 else 5 := rfl
    push_cast
    rw [hto]
    split_ifs with h
    · have hk1 : dval k = 3 := by rw [hd, if_pos h]
      have hk2 : dval (k + 1) = 5 := by linarith
      rw [hk1, hk2]; ring
    · have hk1 : dval k = 5 := by rw [hd, if_neg h]
      have hk2 : dval (k + 1) = 3 := by linarith
      rw [hk1, hk2]; ring

private def origDesc : Fin 7 → Fin 6
  | 0 => 4 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 5 | 5 => 3 | 6 => 2

private def rayDesc : Fin 7 → Fin 12 → Fin 6
  | 0, k => match k with
    | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 4 | 4 => 4 | 5 => 4
    | 6 => 4 | 7 => 4 | 8 => 5 | 9 => 5 | 10 => 3 | 11 => 3
  | 1, k => match k with
    | 0 => 3 | 1 => 3 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 0
    | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 5 | 11 => 3
  | 2, k => match k with
    | 0 => 1 | 1 => 1 | 2 => 4 | 3 => 4 | 4 => 2 | 5 => 2
    | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 5 | 10 => 3 | 11 => 3
  | 3, k => match k with
    | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 4 | 5 => 2
    | 6 => 2 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 1
  | 4, k => match k with
    | 0 => 3 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 0
    | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 5 | 10 => 3 | 11 => 3
  | 5, k => match k with
    | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 4 | 5 => 2
    | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 3 | 11 => 3
  | 6, k => match k with
    | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2
    | 6 => 2 | 7 => 2 | 8 => 0 | 9 => 0 | 10 => 5 | 11 => 5

private def coneDesc : Fin 7 → Fin 12 → Fin 6
  | 0, k => match k with
    | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 4 | 4 => 4 | 5 => 4
    | 6 => 4 | 7 => 5 | 8 => 5 | 9 => 3 | 10 => 3 | 11 => 3
  | 1, k => match k with
    | 0 => 3 | 1 => 3 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 0
    | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 5 | 10 => 3 | 11 => 3
  | 2, k => match k with
    | 0 => 1 | 1 => 1 | 2 => 4 | 3 => 2 | 4 => 2 | 5 => 0
    | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 3 | 10 => 3 | 11 => 1
  | 3, k => match k with
    | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 4 | 4 => 2 | 5 => 2
    | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 1
  | 4, k => match k with
    | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 0
    | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 3 | 10 => 3 | 11 => 3
  | 5, k => match k with
    | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 4 | 4 => 2 | 5 => 0
    | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 3 | 11 => 1
  | 6, k => match k with
    | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2
    | 6 => 2 | 7 => 0 | 8 => 0 | 9 => 5 | 10 => 5 | 11 => 1

private lemma origDesc_ok :
    ∀ (c : Fin 7), c ≠ 2 →
      stepAllowed c (origDesc c) = true ∧ addPt (rep c) (dir (origDesc c)) = (-1, 1) := by
  decide

private lemma rayDesc_allowed :
    ∀ (c : Fin 7) (k : Fin 12), stepAllowed c (rayDesc c k) = true := by
  decide

private lemma rayDesc_gap :
    ∀ (c : Fin 7) (k j : Fin 12),
      (offTable c j + delta c (rayDesc c k) j) - (roff c k - 1) ≤
        dval k - evalForm j (vert k).1 (vert k).2 := by
  decide

private lemma coneDesc_allowed :
    ∀ (c : Fin 7) (k : Fin 12), stepAllowed c (coneDesc c k) = true := by
  decide

private lemma coneDesc_gap :
    ∀ (c : Fin 7) (k j : Fin 12),
      (offTable c j + delta c (coneDesc c k) j) - (offTable c k - 1) ≤
        (dval k - evalForm j (vert k).1 (vert k).2) +
        (dval (k + 1) - evalForm j (vert (k + 1)).1 (vert (k + 1)).2) := by
  decide

private lemma exists_adj_distPt_lt {p : Point} (hp : p ≠ (-1, 1)) :
    ∃ q : Point, packingGraph.Adj p q ∧ distPt q ≤ distPt p - 1 := by
  obtain ⟨⟨c, sec⟩, rfl⟩ := totalEquiv.surjective p
  have hpt : totalEquiv (c, sec) = toPoint c (sectorToUV sec).1 (sectorToUV sec).2 := rfl
  rw [hpt] at hp ⊢
  cases sec with
  | origin =>
    simp only [sectorToUV] at hp ⊢
    have hc2 : c ≠ 2 := by
      intro h
      subst h
      exact hp (by decide)
    have hok := origDesc_ok c hc2
    refine ⟨addPt (toPoint c 0 0) (dir (origDesc c)), ?_, ?_⟩
    · rw [adj_iff]
      refine ⟨origDesc c, rfl, ?_⟩
      rw [cell7_toPoint]
      exact hok.1
    · have hto0 : toPoint c 0 0 = rep c := by
        simp [toPoint]
      rw [hto0, hok.2, distPt_start]
      have hd0 : distPt (rep c) = 1 := by
        rw [← hto0]
        simp only [distPt, fromPoint_toPoint, distVal_origin, oNat, if_neg hc2]
        rfl
      rw [hd0]
      norm_num
  | ray k s =>
    simp only [sectorToUV] at hp ⊢
    let d := rayDesc c k
    let u := (s + 1 : ℤ) * (vert k).1
    let v := (s + 1 : ℤ) * (vert k).2
    refine ⟨addPt (toPoint c u v) (dir d), ?_, ?_⟩
    · rw [adj_iff]
      refine ⟨d, rfl, ?_⟩
      rw [cell7_toPoint]
      exact rayDesc_allowed c k
    · rw [addPt_toPoint]
      simp only [distPt, fromPoint_toPoint]
      rw [distVal_ray]
      refine Finset.sup'_le _ _ fun j _ => ?_
      rw [fTerm_step]
      have h1 := evalForm_vert_le j k
      have h2 := rayDesc_gap c k j
      have hs : (0 : ℤ) ≤ s := Nat.cast_nonneg s
      have hlin : fTerm c u v j = (s + 1 : ℤ) * evalForm j (vert k).1 (vert k).2 + offTable c j := by
        simp only [fTerm, evalForm, u, v]; ring
      rw [hlin]
      nlinarith
  | cone k s t =>
    simp only [sectorToUV] at hp ⊢
    let d := coneDesc c k
    let u := (s + 1 : ℤ) * (vert k).1 + (t + 1 : ℤ) * (vert (k + 1)).1
    let v := (s + 1 : ℤ) * (vert k).2 + (t + 1 : ℤ) * (vert (k + 1)).2
    refine ⟨addPt (toPoint c u v) (dir d), ?_, ?_⟩
    · rw [adj_iff]
      refine ⟨d, rfl, ?_⟩
      rw [cell7_toPoint]
      exact coneDesc_allowed c k
    · rw [addPt_toPoint]
      simp only [distPt, fromPoint_toPoint]
      rw [distVal_cone]
      refine Finset.sup'_le _ _ fun j _ => ?_
      rw [fTerm_step]
      have h1 := evalForm_vert_le j k
      have h2 := evalForm_vert_le j (k + 1)
      have h3 := coneDesc_gap c k j
      have hs : (0 : ℤ) ≤ s := Nat.cast_nonneg s
      have ht : (0 : ℤ) ≤ t := Nat.cast_nonneg t
      have hlin : fTerm c u v j =
          (s + 1 : ℤ) * evalForm j (vert k).1 (vert k).2 +
          (t + 1 : ℤ) * evalForm j (vert (k + 1)).1 (vert (k + 1)).2 + offTable c j := by
        simp only [fTerm, evalForm, u, v]; ring
      rw [hlin]
      nlinarith

private lemma distPt_eq_zero_iff (p : Point) : distPt p = 0 ↔ p = (-1, 1) := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨q, _, hq⟩ := exists_adj_distPt_lt hne
    have hnn : 0 ≤ distPt q := distVal_nonneg _ _ _
    omega
  · rintro rfl; exact distPt_start

private lemma edist_le_distPt_aux :
    ∀ n : ℕ, ∀ p : Point, (distPt p).toNat ≤ n → packingGraph.edist (-1, 1) p ≤ n := by
  intro n
  induction n with
  | zero =>
    intro p hp
    have hnn : 0 ≤ distPt p := distVal_nonneg _ _ _
    have hz : distPt p = 0 := by omega
    rw [(distPt_eq_zero_iff p).mp hz]
    simp
  | succ n ih =>
    intro p hp
    by_cases hp0 : p = (-1, 1)
    · rw [hp0]; simp
    · obtain ⟨q, hadj, hq⟩ := exists_adj_distPt_lt hp0
      have hqnn : 0 ≤ distPt q := distVal_nonneg _ _ _
      have hpnn : 0 ≤ distPt p := distVal_nonneg _ _ _
      have hqn : (distPt q).toNat ≤ n := by omega
      have h1 : packingGraph.edist (-1, 1) q ≤ n := ih q hqn
      have h2 : packingGraph.edist q p ≤ 1 := by
        simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj.symm .nil)
      calc
        packingGraph.edist (-1, 1) p
            ≤ packingGraph.edist (-1, 1) q + packingGraph.edist q p := SimpleGraph.edist_triangle
        _ ≤ (n : ℕ∞) + 1 := add_le_add h1 h2
        _ = ((n + 1 : ℕ) : ℕ∞) := by norm_cast

private lemma edist_eq_distPt (p : Point) :
    packingGraph.edist (-1, 1) p = ((distPt p).toNat : ℕ∞) :=
  le_antisymm (edist_le_distPt_aux _ p le_rfl) (distPt_le_edist p)

private lemma edist_totalEquiv (c : Fin 7) (sec : Sector) :
    packingGraph.edist (-1, 1) (totalEquiv (c, sec)) = (sectorDist c sec : ℕ∞) := by
  rw [edist_eq_distPt]
  have h : distPt (totalEquiv (c, sec)) = (sectorDist c sec : ℤ) := by
    change distPt (toPoint c (sectorToUV sec).1 (sectorToUV sec).2) = _
    simp only [distPt, fromPoint_toPoint]
    exact distVal_sector c sec
  rw [h, Int.toNat_natCast]

private def cnt1 (m n : ℕ) : ℤ := if n = m then 1 else 0
private def cnt3 (m n : ℕ) : ℤ := if m ≤ n ∧ 3 ∣ (n - m) then 1 else 0
private def cnt5 (m n : ℕ) : ℤ := if m ≤ n ∧ 5 ∣ (n - m) then 1 else 0
private def cnt35 (m n : ℕ) : ℤ :=
  if m ≤ n then ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n - m), cnt3 0 p.1 * cnt5 0 p.2 else 0

private def finOrigin (c : Fin 7) (n : ℕ) : Finset Sector :=
  if oNat c = n then {.origin} else ∅

private def finRay (c : Fin 7) (k : Fin 12) (n : ℕ) : Finset Sector :=
  ((Finset.range (n + 1)).filter fun s =>
    (if k.1 % 2 = 0 then 3 else 5) * s + rStart c k = n).image (.ray k)

private def finCone (c : Fin 7) (k : Fin 12) (n : ℕ) : Finset Sector :=
  (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun st =>
    (if k.1 % 2 = 0 then 3 * st.1 + 5 * st.2 else 5 * st.1 + 3 * st.2) + cStart c k = n)).image
      fun st => .cone k st.1 st.2

private def finCell (c : Fin 7) (n : ℕ) : Finset Sector :=
  finOrigin c n ∪ Finset.univ.biUnion (fun k => finRay c k n) ∪
    Finset.univ.biUnion (fun k => finCone c k n)

private def pairEmb (c : Fin 7) : Sector ↪ Fin 7 × Sector :=
  ⟨fun s => (c, s), fun _ _ h => (Prod.mk.inj h).2⟩

private def finTotal (n : ℕ) : Finset (Fin 7 × Sector) :=
  Finset.univ.biUnion fun c => (finCell c n).map (pairEmb c)

private lemma card_finOrigin (c : Fin 7) (n : ℕ) :
    ((finOrigin c n).card : ℤ) = cnt1 (oNat c) n := by
  simp only [finOrigin, cnt1]
  by_cases h : n = oNat c
  · rw [if_pos h.symm, if_pos h]; simp
  · rw [if_neg (Ne.symm h), if_neg h]; simp

private lemma card_finRay (c : Fin 7) (k : Fin 12) (n : ℕ) :
    ((finRay c k n).card : ℤ) =
      if k.1 % 2 = 0 then cnt3 (rStart c k) n else cnt5 (rStart c k) n := by
  simp only [finRay]
  rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
  split_ifs with hk
  · simp only [cnt3]
    by_cases h : rStart c k ≤ n ∧ 3 ∣ (n - rStart c k)
    · rw [if_pos h]
      have hfilt : (Finset.range (n + 1)).filter (fun s => 3 * s + rStart c k = n) =
          {(n - rStart c k) / 3} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        omega
      rw [hfilt]; simp
    · rw [if_neg h]
      have hfilt : (Finset.range (n + 1)).filter (fun s => 3 * s + rStart c k = n) = ∅ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
        intro _ heq
        exact h ⟨by omega, ⟨s, by omega⟩⟩
      rw [hfilt]; simp
  · simp only [cnt5]
    by_cases h : rStart c k ≤ n ∧ 5 ∣ (n - rStart c k)
    · rw [if_pos h]
      have hfilt : (Finset.range (n + 1)).filter (fun s => 5 * s + rStart c k = n) =
          {(n - rStart c k) / 5} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        omega
      rw [hfilt]; simp
    · rw [if_neg h]
      have hfilt : (Finset.range (n + 1)).filter (fun s => 5 * s + rStart c k = n) = ∅ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
        intro _ heq
        exact h ⟨by omega, ⟨s, by omega⟩⟩
      rw [hfilt]; simp

private lemma card_finCone (c : Fin 7) (k : Fin 12) (n : ℕ) :
    ((finCone c k n).card : ℤ) = cnt35 (cStart c k) n := by
  simp only [finCone, cnt35]
  rw [Finset.card_image_of_injective _ (fun a b h => by
    cases a; cases b; cases h; rfl)]
  by_cases hm : cStart c k ≤ n
  · rw [if_pos hm]
    have hsum : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n - cStart c k), cnt3 0 p.1 * cnt5 0 p.2) =
        (((Finset.HasAntidiagonal.antidiagonal (n - cStart c k)).filter
          fun p => 3 ∣ p.1 ∧ 5 ∣ p.2).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [cnt3, cnt5, Nat.zero_le, true_and, Nat.sub_zero]
      split_ifs <;> simp_all
    rw [hsum]
    norm_cast
    split_ifs with hk
    · refine Finset.card_bij (fun st _ => (3 * st.1, 5 * st.2)) ?_ ?_ ?_
      · intro st hst
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.HasAntidiagonal.mem_antidiagonal] at hst ⊢
        exact ⟨by omega, ⟨st.1, rfl⟩, ⟨st.2, rfl⟩⟩
      · intro a _ b _ hab
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
        simp only [Prod.mk.injEq] at hab ⊢
        omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rcases hp with ⟨hadd, ⟨s, hs⟩, ⟨t, ht⟩⟩
        refine ⟨(s, t), ?_, by ext <;> simp [hs, ht]⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
    · refine Finset.card_bij (fun st _ => (3 * st.2, 5 * st.1)) ?_ ?_ ?_
      · intro st hst
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.HasAntidiagonal.mem_antidiagonal] at hst ⊢
        exact ⟨by omega, ⟨st.2, rfl⟩, ⟨st.1, rfl⟩⟩
      · intro a _ b _ hab
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
        simp only [Prod.mk.injEq] at hab ⊢
        omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rcases hp with ⟨hadd, ⟨t, ht⟩, ⟨s, hs⟩⟩
        refine ⟨(s, t), ?_, by ext <;> simp [hs, ht]⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
  · rw [if_neg hm]
    have hempty : ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun st =>
        (if k.1 % 2 = 0 then 3 * st.1 + 5 * st.2 else 5 * st.1 + 3 * st.2) + cStart c k = n) = ∅ := by
      ext st
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.notMem_empty,
        iff_false, not_and]
      intro _ heq
      omega
    rw [hempty]; simp

private lemma coe_finTotal (n : ℕ) :
    (finTotal n : Set (Fin 7 × Sector)) = {x : Fin 7 × Sector | sectorDist x.1 x.2 = n} := by
  ext ⟨c, sec⟩
  simp only [Finset.mem_coe, finTotal, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_map, pairEmb, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c', s', hs', hpeq⟩
    rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩
    simp only [finCell, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hs'
    rcases hs' with (ho | ⟨k, hr⟩) | ⟨k, hc⟩
    · simp only [finOrigin] at ho
      split_ifs at ho with h
      · rw [Finset.mem_singleton.mp ho]; exact h
      · exact False.elim ((Finset.notMem_empty _) ho)
    · simp only [finRay, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hr
      rcases hr with ⟨s, ⟨_, heq⟩, rfl⟩
      exact heq
    · simp only [finCone, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hc
      rcases hc with ⟨⟨s, t⟩, ⟨_, heq⟩, rfl⟩
      exact heq
  · intro hdist
    refine ⟨c, sec, ?_, rfl⟩
    simp only [finCell, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    cases sec with
    | origin =>
      left; left
      simp only [finOrigin, sectorDist] at hdist ⊢
      rw [if_pos hdist]; exact Finset.mem_singleton_self _
    | ray k s =>
      left; right
      refine ⟨k, ?_⟩
      simp only [finRay, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      simp only [sectorDist] at hdist
      refine ⟨s, ⟨?_, hdist⟩, rfl⟩
      split_ifs at hdist <;> omega
    | cone k s t =>
      right
      refine ⟨k, ?_⟩
      simp only [finCone, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      simp only [sectorDist] at hdist
      refine ⟨(s, t), ⟨⟨?_, ?_⟩, hdist⟩, rfl⟩ <;> split_ifs at hdist <;> omega

private lemma a_eq_sum (n : ℕ) :
    a n = ∑ c : Fin 7,
      (cnt1 (oNat c) n +
        (∑ k : Fin 12, if k.1 % 2 = 0 then cnt3 (rStart c k) n else cnt5 (rStart c k) n) +
        ∑ k : Fin 12, cnt35 (cStart c k) n) := by
  have hset : {p : Point | packingGraph.edist (-1, 1) p = n} =
      totalEquiv '' {x : Fin 7 × Sector | sectorDist x.1 x.2 = n} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hp
      refine ⟨totalEquiv.symm p, ?_, totalEquiv.apply_symm_apply p⟩
      have he := edist_totalEquiv (totalEquiv.symm p).1 (totalEquiv.symm p).2
      rw [Prod.mk.eta, totalEquiv.apply_symm_apply, hp] at he
      exact_mod_cast he.symm
    · rintro ⟨⟨c, sec⟩, hsec, rfl⟩
      rw [edist_totalEquiv, hsec]
  rw [a, hset, Set.ncard_image_of_injective _ totalEquiv.injective, ← coe_finTotal,
    Set.ncard_coe_finset]
  have hcard : (finTotal n).card = ∑ c : Fin 7,
      ((finOrigin c n).card + (∑ k : Fin 12, (finRay c k n).card) +
        ∑ k : Fin 12, (finCone c k n).card) := by
    rw [finTotal, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.card_map, finCell]
      have hd1 : Disjoint (finOrigin c n) (Finset.univ.biUnion fun k => finRay c k n) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [finOrigin] at hs1
        split_ifs at hs1 with h
        · rw [Finset.mem_singleton.mp hs1] at hs2
          simp only [Finset.mem_biUnion, finRay, Finset.mem_image] at hs2
          rcases hs2 with ⟨_, _, _, _, hcon⟩
          cases hcon
        · exact (Finset.notMem_empty _) hs1
      have hd2 : Disjoint (finOrigin c n ∪ Finset.univ.biUnion fun k => finRay c k n)
          (Finset.univ.biUnion fun k => finCone c k n) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [Finset.mem_biUnion, finCone, Finset.mem_image] at hs2
        rcases hs2 with ⟨k, _, st, _, rfl⟩
        simp only [Finset.mem_union, finOrigin, Finset.mem_biUnion, finRay, Finset.mem_image] at hs1
        rcases hs1 with ho | ⟨_, _, _, _, hcon⟩
        · split_ifs at ho
          · exact Sector.noConfusion (Finset.mem_singleton.mp ho)
          · exact (Finset.notMem_empty _) ho
        · cases hcon
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_biUnion, Finset.card_biUnion]
      · intro k1 _ k2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [finCone, Finset.mem_image] at hs1 hs2
        rcases hs1 with ⟨⟨s1, t1⟩, _, rfl⟩
        rcases hs2 with ⟨⟨s2, t2⟩, _, hcon⟩
        cases hcon
        exact hne rfl
      · intro k1 _ k2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [finRay, Finset.mem_image] at hs1 hs2
        rcases hs1 with ⟨s1, _, rfl⟩
        rcases hs2 with ⟨s2, _, hcon⟩
        cases hcon
        exact hne rfl
    · intro c1 _ c2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map, pairEmb] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, hcon⟩
      exact hne (Prod.mk.inj hcon).1.symm
  rw [hcard]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [card_finOrigin]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun k _ => card_finRay c k n
  · exact Finset.sum_congr rfl fun k _ => card_finCone c k n

private def S3 : PowerSeries ℤ := PowerSeries.mk (cnt3 0)
private def S5 : PowerSeries ℤ := PowerSeries.mk (cnt5 0)

private lemma coeff_X_pow_mul (m n : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff n (PowerSeries.X ^ m * f) = if m ≤ n then PowerSeries.coeff (n - m) f else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases hm : m ≤ n
  · rw [if_pos hm]
    rw [Finset.sum_eq_single (m, n - m)]
    · simp
    · intro p hp hne
      simp only [PowerSeries.coeff_X_pow]
      have h1 : p.1 ≠ m := by
        intro h
        apply hne
        have hpadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        ext <;> omega
      simp [h1]
    · intro hnot
      exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)))
  · rw [if_neg hm]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h1 : p.1 ≠ m := by omega
    simp [PowerSeries.coeff_X_pow, h1]

private lemma one_sub_X3_mul_S3 :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ 3) * S3 = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul, PowerSeries.coeff_one]
  simp only [S3, PowerSeries.coeff_mk, cnt3, Nat.zero_le, true_and, Nat.sub_zero]
  by_cases hn3 : 3 ≤ n
  · rw [if_pos hn3]
    have hiff : 3 ∣ n ↔ 3 ∣ (n - 3) := by
      constructor
      · rintro ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
      · rintro ⟨q, hq⟩; exact ⟨q + 1, by omega⟩
    have hn0 : n ≠ 0 := by omega
    rw [if_neg hn0]
    by_cases h3 : 3 ∣ n
    · rw [if_pos h3, if_pos (hiff.mp h3)]; ring
    · rw [if_neg h3, if_neg (mt hiff.mpr h3)]; ring
  · rw [if_neg hn3, sub_zero]
    have hiff : 3 ∣ n ↔ n = 0 := by
      constructor
      · rintro ⟨q, hq⟩; omega
      · rintro rfl; exact dvd_zero 3
    by_cases h0 : n = 0
    · rw [if_pos (hiff.mpr h0), if_pos h0]
    · rw [if_neg (mt hiff.mp h0), if_neg h0]

private lemma one_sub_X5_mul_S5 :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ 5) * S5 = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul, PowerSeries.coeff_one]
  simp only [S5, PowerSeries.coeff_mk, cnt5, Nat.zero_le, true_and, Nat.sub_zero]
  by_cases hn5 : 5 ≤ n
  · rw [if_pos hn5]
    have hiff : 5 ∣ n ↔ 5 ∣ (n - 5) := by
      constructor
      · rintro ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
      · rintro ⟨q, hq⟩; exact ⟨q + 1, by omega⟩
    have hn0 : n ≠ 0 := by omega
    rw [if_neg hn0]
    by_cases h5 : 5 ∣ n
    · rw [if_pos h5, if_pos (hiff.mp h5)]; ring
    · rw [if_neg h5, if_neg (mt hiff.mpr h5)]; ring
  · rw [if_neg hn5, sub_zero]
    have hiff : 5 ∣ n ↔ n = 0 := by
      constructor
      · rintro ⟨q, hq⟩; omega
      · rintro rfl; exact dvd_zero 5
    by_cases h0 : n = 0
    · rw [if_pos (hiff.mpr h0), if_pos h0]
    · rw [if_neg (mt hiff.mp h0), if_neg h0]

private lemma mk_cnt1 (m : ℕ) : PowerSeries.mk (cnt1 m) = (PowerSeries.X : PowerSeries ℤ) ^ m := by
  ext n; simp [cnt1]

private lemma mk_cnt3 (m : ℕ) : PowerSeries.mk (cnt3 m) = (PowerSeries.X : PowerSeries ℤ) ^ m * S3 := by
  ext n
  rw [PowerSeries.coeff_mk, coeff_X_pow_mul]
  simp only [S3, PowerSeries.coeff_mk, cnt3, Nat.zero_le, true_and, Nat.sub_zero]
  by_cases h : m ≤ n <;> simp [h]

private lemma mk_cnt5 (m : ℕ) : PowerSeries.mk (cnt5 m) = (PowerSeries.X : PowerSeries ℤ) ^ m * S5 := by
  ext n
  rw [PowerSeries.coeff_mk, coeff_X_pow_mul]
  simp only [S5, PowerSeries.coeff_mk, cnt5, Nat.zero_le, true_and, Nat.sub_zero]
  by_cases h : m ≤ n <;> simp [h]

private lemma mk_cnt35 (m : ℕ) :
    PowerSeries.mk (cnt35 m) = (PowerSeries.X : PowerSeries ℤ) ^ m * (S3 * S5) := by
  ext n
  rw [PowerSeries.coeff_mk, coeff_X_pow_mul]
  simp only [cnt35]
  by_cases h : m ≤ n
  · rw [if_pos h, if_pos h, PowerSeries.coeff_mul]
    simp only [S3, S5, PowerSeries.coeff_mk]
  · rw [if_neg h, if_neg h]

private def numCoeff (n : ℕ) : ℤ :=
  ∑ c : Fin 7,
    ((cnt1 (oNat c) n - cnt1 (oNat c + 3) n - cnt1 (oNat c + 5) n + cnt1 (oNat c + 8) n) +
      (∑ k : Fin 12,
        if k.1 % 2 = 0 then cnt1 (rStart c k) n - cnt1 (rStart c k + 5) n
        else cnt1 (rStart c k) n - cnt1 (rStart c k + 3) n) +
      ∑ k : Fin 12, cnt1 (cStart c k) n)

private lemma numCoeff_small :
    numCoeff 0 = 1 ∧ numCoeff 1 = 6 ∧ numCoeff 2 = 10 ∧ numCoeff 3 = 16 ∧
    numCoeff 4 = 17 ∧ numCoeff 5 = 15 ∧ numCoeff 6 = 12 ∧ numCoeff 7 = 6 ∧
    numCoeff 8 = 1 := by
  decide

private lemma numCoeff_large (n : ℕ) (hn : 8 < n) : numCoeff n = 0 := by
  by_cases h9 : n = 9
  · subst h9; decide
  · have h10 : 10 ≤ n := by omega
    have hbounds : ∀ (c : Fin 7) (k : Fin 12),
        oNat c + 8 ≤ 9 ∧
        (if k.1 % 2 = 0 then rStart c k + 5 ≤ 9 else rStart c k + 3 ≤ 9) ∧
        cStart c k ≤ 9 := by
      decide
    refine Finset.sum_eq_zero fun c _ => ?_
    have hb0 := (hbounds c 0).1
    have h1 : cnt1 (oNat c) n = 0 := by simp only [cnt1]; rw [if_neg (by omega)]
    have h2 : cnt1 (oNat c + 3) n = 0 := by simp only [cnt1]; rw [if_neg (by omega)]
    have h3 : cnt1 (oNat c + 5) n = 0 := by simp only [cnt1]; rw [if_neg (by omega)]
    have h4 : cnt1 (oNat c + 8) n = 0 := by simp only [cnt1]; rw [if_neg (by omega)]
    have hray : (∑ k : Fin 12,
        if k.1 % 2 = 0 then cnt1 (rStart c k) n - cnt1 (rStart c k + 5) n
        else cnt1 (rStart c k) n - cnt1 (rStart c k + 3) n) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hbk := (hbounds c k).2.1
      split_ifs at hbk ⊢ <;> simp only [cnt1] <;> rw [if_neg (by omega), if_neg (by omega)] <;> ring
    have hcone : (∑ k : Fin 12, cnt1 (cStart c k) n) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hbk := (hbounds c k).2.2
      simp only [cnt1]; rw [if_neg (by omega)]
    rw [h1, h2, h3, h4, hray, hcone]
    ring

private lemma coeff_target_poly (n : ℕ) :
    PowerSeries.coeff n
      ((1 : PowerSeries ℤ) + 6 * PowerSeries.X + 10 * PowerSeries.X ^ 2 +
        16 * PowerSeries.X ^ 3 + 17 * PowerSeries.X ^ 4 + 15 * PowerSeries.X ^ 5 +
        12 * PowerSeries.X ^ 6 + 6 * PowerSeries.X ^ 7 + PowerSeries.X ^ 8) =
    (if n = 0 then 1 else 0) + 6 * (if n = 1 then 1 else 0) + 10 * (if n = 2 then 1 else 0) +
      16 * (if n = 3 then 1 else 0) + 17 * (if n = 4 then 1 else 0) +
      15 * (if n = 5 then 1 else 0) + 12 * (if n = 6 then 1 else 0) +
      6 * (if n = 7 then 1 else 0) + (if n = 8 then 1 else 0) := by
  have heq :
      ((1 : PowerSeries ℤ) + 6 * PowerSeries.X + 10 * PowerSeries.X ^ 2 +
        16 * PowerSeries.X ^ 3 + 17 * PowerSeries.X ^ 4 + 15 * PowerSeries.X ^ 5 +
        12 * PowerSeries.X ^ 6 + 6 * PowerSeries.X ^ 7 + PowerSeries.X ^ 8) =
      1 + PowerSeries.X * PowerSeries.C 6 + PowerSeries.X ^ 2 * PowerSeries.C 10 +
        PowerSeries.X ^ 3 * PowerSeries.C 16 + PowerSeries.X ^ 4 * PowerSeries.C 17 +
        PowerSeries.X ^ 5 * PowerSeries.C 15 + PowerSeries.X ^ 6 * PowerSeries.C 12 +
        PowerSeries.X ^ 7 * PowerSeries.C 6 + PowerSeries.X ^ 8 := by
    simp only [map_ofNat]; ring
  rw [heq]
  simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_mul_C, PowerSeries.coeff_X,
    PowerSeries.coeff_X_pow]
  ring

private lemma gf_identity :
    let x : PowerSeries ℤ := PowerSeries.X
    (1 - x ^ 3) * (1 - x ^ 5) * PowerSeries.mk a =
      1 + 6 * x + 10 * x ^ 2 + 16 * x ^ 3 + 17 * x ^ 4 + 15 * x ^ 5 + 12 * x ^ 6 + 6 * x ^ 7 +
        x ^ 8 := by
  intro x
  have hmk : PowerSeries.mk a =
      ∑ c : Fin 7,
        (x ^ oNat c +
          (∑ k : Fin 12, if k.1 % 2 = 0 then x ^ rStart c k * S3 else x ^ rStart c k * S5) +
          ∑ k : Fin 12, x ^ cStart c k * (S3 * S5)) := by
    ext n
    rw [PowerSeries.coeff_mk, a_eq_sum]
    simp only [map_sum, map_add]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    · congr 1
      · rw [← mk_cnt1, PowerSeries.coeff_mk]
      · refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs
        · rw [← mk_cnt3, PowerSeries.coeff_mk]
        · rw [← mk_cnt5, PowerSeries.coeff_mk]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mk_cnt35, PowerSeries.coeff_mk]
  have hmul : (1 - x ^ 3) * (1 - x ^ 5) * PowerSeries.mk a =
      ∑ c : Fin 7,
        ((x ^ oNat c - x ^ (oNat c + 3) - x ^ (oNat c + 5) + x ^ (oNat c + 8)) +
          (∑ k : Fin 12,
            if k.1 % 2 = 0 then x ^ rStart c k - x ^ (rStart c k + 5)
            else x ^ rStart c k - x ^ (rStart c k + 3)) +
          ∑ k : Fin 12, x ^ cStart c k) := by
    rw [hmk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      · simp only [pow_add]; ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs
        · calc
            (1 - x ^ 3) * (1 - x ^ 5) * (x ^ rStart c k * S3)
                = ((1 - x ^ 3) * S3) * ((1 - x ^ 5) * x ^ rStart c k) := by ring
            _ = 1 * ((1 - x ^ 5) * x ^ rStart c k) := by rw [one_sub_X3_mul_S3]
            _ = x ^ rStart c k - x ^ (rStart c k + 5) := by simp only [pow_add]; ring
        · calc
            (1 - x ^ 3) * (1 - x ^ 5) * (x ^ rStart c k * S5)
                = ((1 - x ^ 5) * S5) * ((1 - x ^ 3) * x ^ rStart c k) := by ring
            _ = 1 * ((1 - x ^ 3) * x ^ rStart c k) := by rw [one_sub_X5_mul_S5]
            _ = x ^ rStart c k - x ^ (rStart c k + 3) := by simp only [pow_add]; ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      calc
        (1 - x ^ 3) * (1 - x ^ 5) * (x ^ cStart c k * (S3 * S5))
            = ((1 - x ^ 3) * S3) * ((1 - x ^ 5) * S5) * x ^ cStart c k := by ring
        _ = 1 * 1 * x ^ cStart c k := by rw [one_sub_X3_mul_S3, one_sub_X5_mul_S5]
        _ = x ^ cStart c k := by ring
  rw [hmul]
  ext n
  have hlhs : PowerSeries.coeff n
      (∑ c : Fin 7,
        ((x ^ oNat c - x ^ (oNat c + 3) - x ^ (oNat c + 5) + x ^ (oNat c + 8)) +
          (∑ k : Fin 12,
            if k.1 % 2 = 0 then x ^ rStart c k - x ^ (rStart c k + 5)
            else x ^ rStart c k - x ^ (rStart c k + 3)) +
          ∑ k : Fin 12, x ^ cStart c k)) = numCoeff n := by
    simp only [map_sum, map_add, map_sub, numCoeff, x]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    · congr 1
      · simp only [PowerSeries.coeff_X_pow, cnt1]
      · refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp only [map_sub, PowerSeries.coeff_X_pow, cnt1]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [PowerSeries.coeff_X_pow, cnt1]
  rw [hlhs]
  change numCoeff n = PowerSeries.coeff n
      ((1 : PowerSeries ℤ) + 6 * PowerSeries.X + 10 * PowerSeries.X ^ 2 + 16 * PowerSeries.X ^ 3 +
        17 * PowerSeries.X ^ 4 + 15 * PowerSeries.X ^ 5 + 12 * PowerSeries.X ^ 6 +
        6 * PowerSeries.X ^ 7 + PowerSeries.X ^ 8)
  rw [coeff_target_poly]
  have hs := numCoeff_small
  by_cases hn : 8 < n
  · rw [numCoeff_large n hn]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    have h5 : n ≠ 5 := by omega
    have h6 : n ≠ 6 := by omega
    have h7 : n ≠ 7 := by omega
    have h8 : n ≠ 8 := by omega
    simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
      if_neg h7, if_neg h8]
    ring
  · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hs]

private lemma rec_identity (n : ℕ) (hn : 8 < n) :
    a n = a (n - 3) + a (n - 5) - a (n - 8) := by
  have h := congrArg (PowerSeries.coeff n) gf_identity
  have hlhs : PowerSeries.coeff n
      ((1 - (PowerSeries.X : PowerSeries ℤ) ^ 3) * (1 - PowerSeries.X ^ 5) * PowerSeries.mk a) =
      a n - a (n - 3) - a (n - 5) + a (n - 8) := by
    have hexp :
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ 3) * (1 - PowerSeries.X ^ 5) * PowerSeries.mk a =
        PowerSeries.mk a - PowerSeries.X ^ 3 * PowerSeries.mk a -
          PowerSeries.X ^ 5 * PowerSeries.mk a + PowerSeries.X ^ 8 * PowerSeries.mk a := by
      ring
    rw [hexp, map_add, map_sub, map_sub, coeff_X_pow_mul, coeff_X_pow_mul, coeff_X_pow_mul]
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    simp only [PowerSeries.coeff_mk]
  have hrhs : PowerSeries.coeff n
      ((1 : PowerSeries ℤ) + 6 * PowerSeries.X + 10 * PowerSeries.X ^ 2 + 16 * PowerSeries.X ^ 3 +
        17 * PowerSeries.X ^ 4 + 15 * PowerSeries.X ^ 5 + 12 * PowerSeries.X ^ 6 +
        6 * PowerSeries.X ^ 7 + PowerSeries.X ^ 8) = 0 := by
    rw [coeff_target_poly]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    have h5 : n ≠ 5 := by omega
    have h6 : n ≠ 6 := by omega
    have h7 : n ≠ 7 := by omega
    have h8 : n ≠ 8 := by omega
    simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
      if_neg h7, if_neg h8]
    ring
  rw [hlhs, hrhs] at h
  linarith

end OEISA320493

theorem OMA.solution : type_of% @OMA.S_oeis_a320493.main :=
  ⟨OEISA320493.gf_identity, OEISA320493.rec_identity⟩
