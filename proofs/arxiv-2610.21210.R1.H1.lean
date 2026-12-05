import OMAReductions.R_arxiv_2610_21210_R1
-- Step arxiv-2610.21210.R1.H1: Tsai 34-vertex planar hypohamiltonian graph G7
-- Credit: @PhantasticUniverse

namespace Arxiv261021210H1

open OMA.S_arxiv_2610_21210 SimpleGraph

/-! ### 1. Graph definition (Tsai G7: 34 vertices, 55 edges, 23 faces) -/

private def eU (e : Fin 55) : Fin 34 :=
  match e.1 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 3
  | 10 => 3
  | 11 => 3
  | 12 => 4
  | 13 => 4
  | 14 => 4
  | 15 => 4
  | 16 => 5
  | 17 => 5
  | 18 => 5
  | 19 => 6
  | 20 => 6
  | 21 => 6
  | 22 => 7
  | 23 => 7
  | 24 => 8
  | 25 => 8
  | 26 => 8
  | 27 => 9
  | 28 => 9
  | 29 => 9
  | 30 => 10
  | 31 => 10
  | 32 => 10
  | 33 => 11
  | 34 => 14
  | 35 => 14
  | 36 => 15
  | 37 => 16
  | 38 => 16
  | 39 => 17
  | 40 => 18
  | 41 => 18
  | 42 => 19
  | 43 => 20
  | 44 => 20
  | 45 => 21
  | 46 => 22
  | 47 => 22
  | 48 => 23
  | 49 => 24
  | 50 => 25
  | 51 => 25
  | 52 => 30
  | 53 => 31
  | 54 => 32
  | _ => 0

private def eV (e : Fin 55) : Fin 34 :=
  match e.1 with
  | 0 => 22
  | 1 => 23
  | 2 => 30
  | 3 => 28
  | 4 => 29
  | 5 => 31
  | 6 => 24
  | 7 => 25
  | 8 => 31
  | 9 => 26
  | 10 => 27
  | 11 => 30
  | 12 => 5
  | 13 => 11
  | 14 => 16
  | 15 => 21
  | 16 => 6
  | 17 => 12
  | 18 => 13
  | 19 => 7
  | 20 => 17
  | 21 => 19
  | 22 => 8
  | 23 => 12
  | 24 => 9
  | 25 => 15
  | 26 => 18
  | 27 => 10
  | 28 => 12
  | 29 => 13
  | 30 => 11
  | 31 => 14
  | 32 => 20
  | 33 => 13
  | 34 => 15
  | 35 => 22
  | 36 => 23
  | 37 => 17
  | 38 => 24
  | 39 => 25
  | 40 => 19
  | 41 => 26
  | 42 => 27
  | 43 => 21
  | 44 => 28
  | 45 => 29
  | 46 => 28
  | 47 => 33
  | 48 => 26
  | 49 => 29
  | 50 => 27
  | 51 => 32
  | 52 => 32
  | 53 => 33
  | 54 => 33
  | _ => 0

private def f1 (e : Fin 55) : Fin 23 :=
  match e.1 with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 4
  | 4 => 3
  | 5 => 3
  | 6 => 3
  | 7 => 6
  | 8 => 3
  | 9 => 1
  | 10 => 8
  | 11 => 1
  | 12 => 10
  | 13 => 12
  | 14 => 10
  | 15 => 11
  | 16 => 10
  | 17 => 14
  | 18 => 13
  | 19 => 15
  | 20 => 10
  | 21 => 16
  | 22 => 16
  | 23 => 15
  | 24 => 18
  | 25 => 19
  | 26 => 16
  | 27 => 19
  | 28 => 14
  | 29 => 14
  | 30 => 12
  | 31 => 19
  | 32 => 12
  | 33 => 13
  | 34 => 2
  | 35 => 2
  | 36 => 2
  | 37 => 7
  | 38 => 7
  | 39 => 7
  | 40 => 9
  | 41 => 9
  | 42 => 9
  | 43 => 5
  | 44 => 5
  | 45 => 5
  | 46 => 4
  | 47 => 0
  | 48 => 1
  | 49 => 3
  | 50 => 8
  | 51 => 6
  | 52 => 0
  | 53 => 4
  | 54 => 0
  | _ => 0

private def f2 (e : Fin 55) : Fin 23 :=
  match e.1 with
  | 0 => 2
  | 1 => 2
  | 2 => 1
  | 3 => 5
  | 4 => 5
  | 5 => 4
  | 6 => 7
  | 7 => 7
  | 8 => 6
  | 9 => 9
  | 10 => 9
  | 11 => 8
  | 12 => 13
  | 13 => 13
  | 14 => 11
  | 15 => 12
  | 16 => 15
  | 17 => 15
  | 18 => 14
  | 19 => 16
  | 20 => 17
  | 21 => 17
  | 22 => 18
  | 23 => 18
  | 24 => 19
  | 25 => 20
  | 26 => 20
  | 27 => 21
  | 28 => 18
  | 29 => 21
  | 30 => 21
  | 31 => 22
  | 32 => 22
  | 33 => 21
  | 34 => 19
  | 35 => 22
  | 36 => 20
  | 37 => 10
  | 38 => 11
  | 39 => 17
  | 40 => 16
  | 41 => 20
  | 42 => 17
  | 43 => 12
  | 44 => 22
  | 45 => 11
  | 46 => 22
  | 47 => 4
  | 48 => 20
  | 49 => 11
  | 50 => 17
  | 51 => 8
  | 52 => 8
  | 53 => 6
  | 54 => 6
  | _ => 0

private def faceLen (F : Fin 23) : ℕ :=
  match F.1 with
  | 0 => 5
  | 1 => 5
  | 2 => 5
  | 3 => 5
  | 4 => 5
  | 5 => 5
  | 6 => 5
  | 7 => 5
  | 8 => 5
  | 9 => 5
  | 10 => 5
  | 11 => 5
  | 12 => 5
  | 13 => 4
  | 14 => 4
  | 15 => 4
  | 16 => 5
  | 17 => 5
  | 18 => 4
  | 19 => 5
  | 20 => 5
  | 21 => 4
  | 22 => 5
  | _ => 0

private def adjBool (u v : Fin 34) : Bool :=
  match u.1 with
  | 0 => v.1 == 22 || v.1 == 23 || v.1 == 30
  | 1 => v.1 == 28 || v.1 == 29 || v.1 == 31
  | 2 => v.1 == 24 || v.1 == 25 || v.1 == 31
  | 3 => v.1 == 26 || v.1 == 27 || v.1 == 30
  | 4 => v.1 == 5 || v.1 == 11 || v.1 == 16 || v.1 == 21
  | 5 => v.1 == 4 || v.1 == 6 || v.1 == 12 || v.1 == 13
  | 6 => v.1 == 5 || v.1 == 7 || v.1 == 17 || v.1 == 19
  | 7 => v.1 == 6 || v.1 == 8 || v.1 == 12
  | 8 => v.1 == 7 || v.1 == 9 || v.1 == 15 || v.1 == 18
  | 9 => v.1 == 8 || v.1 == 10 || v.1 == 12 || v.1 == 13
  | 10 => v.1 == 9 || v.1 == 11 || v.1 == 14 || v.1 == 20
  | 11 => v.1 == 4 || v.1 == 10 || v.1 == 13
  | 12 => v.1 == 5 || v.1 == 7 || v.1 == 9
  | 13 => v.1 == 5 || v.1 == 9 || v.1 == 11
  | 14 => v.1 == 10 || v.1 == 15 || v.1 == 22
  | 15 => v.1 == 8 || v.1 == 14 || v.1 == 23
  | 16 => v.1 == 4 || v.1 == 17 || v.1 == 24
  | 17 => v.1 == 6 || v.1 == 16 || v.1 == 25
  | 18 => v.1 == 8 || v.1 == 19 || v.1 == 26
  | 19 => v.1 == 6 || v.1 == 18 || v.1 == 27
  | 20 => v.1 == 10 || v.1 == 21 || v.1 == 28
  | 21 => v.1 == 4 || v.1 == 20 || v.1 == 29
  | 22 => v.1 == 0 || v.1 == 14 || v.1 == 28 || v.1 == 33
  | 23 => v.1 == 0 || v.1 == 15 || v.1 == 26
  | 24 => v.1 == 2 || v.1 == 16 || v.1 == 29
  | 25 => v.1 == 2 || v.1 == 17 || v.1 == 27 || v.1 == 32
  | 26 => v.1 == 3 || v.1 == 18 || v.1 == 23
  | 27 => v.1 == 3 || v.1 == 19 || v.1 == 25
  | 28 => v.1 == 1 || v.1 == 20 || v.1 == 22
  | 29 => v.1 == 1 || v.1 == 21 || v.1 == 24
  | 30 => v.1 == 0 || v.1 == 3 || v.1 == 32
  | 31 => v.1 == 1 || v.1 == 2 || v.1 == 33
  | 32 => v.1 == 25 || v.1 == 30 || v.1 == 33
  | 33 => v.1 == 22 || v.1 == 31 || v.1 == 32
  | _ => false

private lemma adjBool_symm : ∀ u v : Fin 34, adjBool u v = adjBool v u := by decide
private lemma adjBool_loopless : ∀ u : Fin 34, adjBool u u = false := by decide

private def G7 : SimpleGraph (Fin 34) where
  Adj u v := adjBool u v = true
  symm := ⟨fun u v h => by rwa [adjBool_symm]⟩
  loopless := ⟨fun u h => by rw [adjBool_loopless] at h; exact Bool.false_ne_true h⟩

private instance : DecidableRel G7.Adj := fun u v => inferInstanceAs (Decidable (adjBool u v = true))

private def edgeLookup (u v : Fin 34) : Fin 55 :=
  match u.1 with
  | 0 => if v.1 == 22 then 0 else if v.1 == 23 then 1 else if v.1 == 30 then 2 else 0
  | 1 => if v.1 == 28 then 3 else if v.1 == 29 then 4 else if v.1 == 31 then 5 else 0
  | 2 => if v.1 == 24 then 6 else if v.1 == 25 then 7 else if v.1 == 31 then 8 else 0
  | 3 => if v.1 == 26 then 9 else if v.1 == 27 then 10 else if v.1 == 30 then 11 else 0
  | 4 => if v.1 == 5 then 12 else if v.1 == 11 then 13 else if v.1 == 16 then 14 else if v.1 == 21 then 15 else 0
  | 5 => if v.1 == 4 then 12 else if v.1 == 6 then 16 else if v.1 == 12 then 17 else if v.1 == 13 then 18 else 0
  | 6 => if v.1 == 5 then 16 else if v.1 == 7 then 19 else if v.1 == 17 then 20 else if v.1 == 19 then 21 else 0
  | 7 => if v.1 == 6 then 19 else if v.1 == 8 then 22 else if v.1 == 12 then 23 else 0
  | 8 => if v.1 == 7 then 22 else if v.1 == 9 then 24 else if v.1 == 15 then 25 else if v.1 == 18 then 26 else 0
  | 9 => if v.1 == 8 then 24 else if v.1 == 10 then 27 else if v.1 == 12 then 28 else if v.1 == 13 then 29 else 0
  | 10 => if v.1 == 9 then 27 else if v.1 == 11 then 30 else if v.1 == 14 then 31 else if v.1 == 20 then 32 else 0
  | 11 => if v.1 == 4 then 13 else if v.1 == 10 then 30 else if v.1 == 13 then 33 else 0
  | 12 => if v.1 == 5 then 17 else if v.1 == 7 then 23 else if v.1 == 9 then 28 else 0
  | 13 => if v.1 == 5 then 18 else if v.1 == 9 then 29 else if v.1 == 11 then 33 else 0
  | 14 => if v.1 == 10 then 31 else if v.1 == 15 then 34 else if v.1 == 22 then 35 else 0
  | 15 => if v.1 == 8 then 25 else if v.1 == 14 then 34 else if v.1 == 23 then 36 else 0
  | 16 => if v.1 == 4 then 14 else if v.1 == 17 then 37 else if v.1 == 24 then 38 else 0
  | 17 => if v.1 == 6 then 20 else if v.1 == 16 then 37 else if v.1 == 25 then 39 else 0
  | 18 => if v.1 == 8 then 26 else if v.1 == 19 then 40 else if v.1 == 26 then 41 else 0
  | 19 => if v.1 == 6 then 21 else if v.1 == 18 then 40 else if v.1 == 27 then 42 else 0
  | 20 => if v.1 == 10 then 32 else if v.1 == 21 then 43 else if v.1 == 28 then 44 else 0
  | 21 => if v.1 == 4 then 15 else if v.1 == 20 then 43 else if v.1 == 29 then 45 else 0
  | 22 => if v.1 == 0 then 0 else if v.1 == 14 then 35 else if v.1 == 28 then 46 else if v.1 == 33 then 47 else 0
  | 23 => if v.1 == 0 then 1 else if v.1 == 15 then 36 else if v.1 == 26 then 48 else 0
  | 24 => if v.1 == 2 then 6 else if v.1 == 16 then 38 else if v.1 == 29 then 49 else 0
  | 25 => if v.1 == 2 then 7 else if v.1 == 17 then 39 else if v.1 == 27 then 50 else if v.1 == 32 then 51 else 0
  | 26 => if v.1 == 3 then 9 else if v.1 == 18 then 41 else if v.1 == 23 then 48 else 0
  | 27 => if v.1 == 3 then 10 else if v.1 == 19 then 42 else if v.1 == 25 then 50 else 0
  | 28 => if v.1 == 1 then 3 else if v.1 == 20 then 44 else if v.1 == 22 then 46 else 0
  | 29 => if v.1 == 1 then 4 else if v.1 == 21 then 45 else if v.1 == 24 then 49 else 0
  | 30 => if v.1 == 0 then 2 else if v.1 == 3 then 11 else if v.1 == 32 then 52 else 0
  | 31 => if v.1 == 1 then 5 else if v.1 == 2 then 8 else if v.1 == 33 then 53 else 0
  | 32 => if v.1 == 25 then 51 else if v.1 == 30 then 52 else if v.1 == 33 then 54 else 0
  | 33 => if v.1 == 22 then 47 else if v.1 == 31 then 53 else if v.1 == 32 then 54 else 0
  | _ => 0

private lemma edgeLookup_spec : ∀ u v : Fin 34, adjBool u v = true →
    (eU (edgeLookup u v) = u ∧ eV (edgeLookup u v) = v) ∨
    (eU (edgeLookup u v) = v ∧ eV (edgeLookup u v) = u) := by decide

private lemma edge_exists_of_adj (u v : Fin 34) (h : adjBool u v = true) :
    ∃ e : Fin 55, (eU e = u ∧ eV e = v) ∨ (eU e = v ∧ eV e = u) :=
  ⟨edgeLookup u v, edgeLookup_spec u v h⟩

private lemma edges_distinct_sym2 : ∀ i j : Fin 55,
    s(eU i, eV i) = s(eU j, eV j) → i = j := by decide

private lemma edge_ne_endpoints : ∀ e : Fin 55, eU e ≠ eV e := by decide
private lemma edge_ne_faces : ∀ e : Fin 55, f1 e ≠ f2 e := by decide

/-! ### 2. Planarity via Tutte straight-line integer embedding -/

private def coords (v : Fin 34) : ℤ × ℤ :=
  match v.1 with
  | 0 => (10000, 0)
  | 1 => (-1611, 4449)
  | 2 => (-3095, 1491)
  | 3 => (1975, -4370)
  | 4 => (-115, 2353)
  | 5 => (354, 1766)
  | 6 => (90, 677)
  | 7 => (866, 1287)
  | 8 => (1739, 1409)
  | 9 => (1087, 2268)
  | 10 => (1169, 3627)
  | 11 => (575, 2747)
  | 12 => (770, 1773)
  | 13 => (672, 2260)
  | 14 => (2493, 5138)
  | 15 => (3220, 2277)
  | 16 => (-1113, 1563)
  | 17 => (-1410, 218)
  | 18 => (1783, -193)
  | 19 => (548, -563)
  | 20 => (520, 4357)
  | 21 => (-276, 3337)
  | 22 => (3090, 9511)
  | 23 => (5427, 283)
  | 24 => (-1814, 2118)
  | 25 => (-3205, -1585)
  | 26 => (3062, -1427)
  | 27 => (-227, -2173)
  | 28 => (666, 6105)
  | 29 => (-1234, 3301)
  | 30 => (3090, -9511)
  | 31 => (-4265, 3939)
  | 32 => (-8090, -5878)
  | 33 => (-8090, 5878)
  | _ => (0, 0)

private def pEmbed (v : Fin 34) : ℝ × ℝ := ((coords v).1, (coords v).2)

private def crossZ (o a b : ℤ × ℤ) : ℤ :=
  (a.1 - o.1) * (b.2 - o.2) - (a.2 - o.2) * (b.1 - o.1)

private def sepLineBool (a b c d : Fin 34) : Bool :=
  let pa := coords a; let pb := coords b; let pc := coords c; let pd := coords d
  let c1 := crossZ pa pb pc; let c2 := crossZ pa pb pd
  (0 ≤ c1 && 0 ≤ c2 && (0 < c1 || 0 < c2)) ||
  (c1 ≤ 0 && c2 ≤ 0 && (c1 < 0 || c2 < 0))

private lemma coords_injective : ∀ u v : Fin 34, coords u = coords v → u = v := by decide
private lemma edges_noncollin : ∀ e : Fin 55, ∀ v : Fin 34,
    v ≠ eU e → v ≠ eV e → crossZ (coords (eU e)) (coords (eV e)) (coords v) ≠ 0 := by decide
private lemma edges_sep : ∀ i j : Fin 55, i ≠ j →
    sepLineBool (eU i) (eV i) (eU j) (eV j) = true ∨
    sepLineBool (eU j) (eV j) (eU i) (eV i) = true := by decide

private lemma not_mem_segment_of_crossZ_ne {a b v : Fin 34}
    (h : crossZ (coords a) (coords b) (coords v) ≠ 0) :
    pEmbed v ∉ segment ℝ (pEmbed a) (pEmbed b) := by
  intro hmem
  rw [segment_eq_image] at hmem
  obtain ⟨t, _, hpt⟩ := hmem
  have hx : ((coords v).1 : ℝ) = (1 - t) * (coords a).1 + t * (coords b).1 := by
    have := congrArg Prod.fst hpt
    simpa [pEmbed, Prod.smul_mk, Prod.mk_add_mk] using this.symm
  have hy : ((coords v).2 : ℝ) = (1 - t) * (coords a).2 + t * (coords b).2 := by
    have := congrArg Prod.snd hpt
    simpa [pEmbed, Prod.smul_mk, Prod.mk_add_mk] using this.symm
  have hcrossR : (crossZ (coords a) (coords b) (coords v) : ℝ) = 0 := by
    unfold crossZ; push_cast; rw [hx, hy]; ring
  exact h (by exact_mod_cast hcrossR)

private lemma sepLine_contradiction {a b c d : Fin 34} (hsep : sepLineBool a b c d = true)
    {x : ℝ × ℝ} (hx1 : x ∈ openSegment ℝ (pEmbed a) (pEmbed b))
    (hx2 : x ∈ openSegment ℝ (pEmbed c) (pEmbed d)) : False := by
  rw [openSegment_eq_image] at hx1 hx2
  obtain ⟨s, _, hxs⟩ := hx1
  obtain ⟨t, ⟨ht0, ht1⟩, hxt⟩ := hx2
  have hx_ab : x.1 = (1 - s) * (coords a).1 + s * (coords b).1 := by
    have := congrArg Prod.fst hxs; simpa [pEmbed, Prod.smul_mk, Prod.mk_add_mk] using this.symm
  have hy_ab : x.2 = (1 - s) * (coords a).2 + s * (coords b).2 := by
    have := congrArg Prod.snd hxs; simpa [pEmbed, Prod.smul_mk, Prod.mk_add_mk] using this.symm
  have hx_cd : x.1 = (1 - t) * (coords c).1 + t * (coords d).1 := by
    have := congrArg Prod.fst hxt; simpa [pEmbed, Prod.smul_mk, Prod.mk_add_mk] using this.symm
  have hy_cd : x.2 = (1 - t) * (coords c).2 + t * (coords d).2 := by
    have := congrArg Prod.snd hxt; simpa [pEmbed, Prod.smul_mk, Prod.mk_add_mk] using this.symm
  have hval0 : ((coords b).1 - (coords a).1 : ℝ) * (x.2 - (coords a).2) -
      ((coords b).2 - (coords a).2 : ℝ) * (x.1 - (coords a).1) = 0 := by
    rw [hx_ab, hy_ab]; ring
  have hval_lin : ((coords b).1 - (coords a).1 : ℝ) * (x.2 - (coords a).2) -
      ((coords b).2 - (coords a).2 : ℝ) * (x.1 - (coords a).1) =
      (1 - t) * (crossZ (coords a) (coords b) (coords c) : ℝ) +
      t * (crossZ (coords a) (coords b) (coords d) : ℝ) := by
    unfold crossZ; push_cast; rw [hx_cd, hy_cd]; ring
  have hzero : (1 - t) * (crossZ (coords a) (coords b) (coords c) : ℝ) +
      t * (crossZ (coords a) (coords b) (coords d) : ℝ) = 0 := by linarith
  unfold sepLineBool at hsep
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsep
  rcases hsep with ⟨⟨hc1, hc2⟩, hpos⟩ | ⟨⟨hc1, hc2⟩, hneg⟩
  · have hc1R : (0 : ℝ) ≤ crossZ (coords a) (coords b) (coords c) := by exact_mod_cast hc1
    have hc2R : (0 : ℝ) ≤ crossZ (coords a) (coords b) (coords d) := by exact_mod_cast hc2
    rcases hpos with h1 | h2
    · have h1R : (0 : ℝ) < crossZ (coords a) (coords b) (coords c) := by exact_mod_cast h1
      nlinarith
    · have h2R : (0 : ℝ) < crossZ (coords a) (coords b) (coords d) := by exact_mod_cast h2
      nlinarith
  · have hc1R : (crossZ (coords a) (coords b) (coords c) : ℝ) ≤ 0 := by exact_mod_cast hc1
    have hc2R : (crossZ (coords a) (coords b) (coords d) : ℝ) ≤ 0 := by exact_mod_cast hc2
    rcases hneg with h1 | h2
    · have h1R : (crossZ (coords a) (coords b) (coords c) : ℝ) < 0 := by exact_mod_cast h1
      nlinarith
    · have h2R : (crossZ (coords a) (coords b) (coords d) : ℝ) < 0 := by exact_mod_cast h2
      nlinarith

private lemma isPlanar_G7 : IsPlanar G7 := by
  refine ⟨pEmbed, ?_, ?_, ?_⟩
  · intro u v h
    apply coords_injective
    have h1 : ((coords u).1 : ℝ) = (coords v).1 := congrArg Prod.fst h
    have h2 : ((coords u).2 : ℝ) = (coords v).2 := congrArg Prod.snd h
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  · intro a b v hab hva hvb
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := edge_exists_of_adj a b hab
    · exact not_mem_segment_of_crossZ_ne (edges_noncollin e v hva hvb)
    · rw [segment_symm]
      exact not_mem_segment_of_crossZ_ne (edges_noncollin e v hvb hva)
  · intro a b c d hab hcd hne
    obtain ⟨i, hi⟩ := edge_exists_of_adj a b hab
    obtain ⟨j, hj⟩ := edge_exists_of_adj c d hcd
    have hij : i ≠ j := by
      rintro rfl
      apply hne
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
      · rw [h1, h2, Sym2.eq_swap]
      · rw [h1, h2]
    have hseg_i : openSegment ℝ (pEmbed a) (pEmbed b) = openSegment ℝ (pEmbed (eU i)) (pEmbed (eV i)) := by
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact openSegment_symm ℝ _ _
    have hseg_j : openSegment ℝ (pEmbed c) (pEmbed d) = openSegment ℝ (pEmbed (eU j)) (pEmbed (eV j)) := by
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact openSegment_symm ℝ _ _
    rw [hseg_i, hseg_j, Set.disjoint_left]
    intro x hx1 hx2
    rcases edges_sep i j hij with hsep | hsep
    · exact sepLine_contradiction hsep hx1 hx2
    · exact sepLine_contradiction hsep hx2 hx1

/-! ### 3. Hamiltonian cycles in G7 - v for all 34 vertices v -/

private def hamCycleList (v : Fin 34) : List (Fin 34) :=
  match v.1 with
  | 0 => [1, 28, 20, 21, 29, 24, 2, 25, 32, 30, 3, 27, 19, 18, 26, 23, 15, 8, 7, 6, 17, 16, 4, 5, 12, 9, 13, 11, 10, 14, 22, 33, 31]
  | 1 => [0, 23, 15, 14, 22, 28, 20, 10, 11, 13, 9, 8, 7, 12, 5, 4, 21, 29, 24, 16, 17, 6, 19, 18, 26, 3, 27, 25, 2, 31, 33, 32, 30]
  | 2 => [0, 23, 15, 14, 22, 28, 1, 31, 33, 32, 25, 27, 19, 6, 17, 16, 24, 29, 21, 20, 10, 11, 4, 5, 13, 9, 12, 7, 8, 18, 26, 3, 30]
  | 3 => [0, 30, 32, 33, 22, 14, 15, 8, 7, 12, 9, 13, 5, 6, 17, 16, 24, 29, 21, 4, 11, 10, 20, 28, 1, 31, 2, 25, 27, 19, 18, 26, 23]
  | 4 => [0, 23, 15, 14, 22, 28, 1, 29, 21, 20, 10, 11, 13, 5, 12, 9, 8, 7, 6, 17, 16, 24, 2, 31, 33, 32, 25, 27, 19, 18, 26, 3, 30]
  | 5 => [0, 23, 15, 14, 22, 28, 1, 29, 24, 2, 31, 33, 32, 25, 27, 19, 6, 17, 16, 4, 21, 20, 10, 11, 13, 9, 12, 7, 8, 18, 26, 3, 30]
  | 6 => [0, 23, 26, 18, 19, 27, 3, 30, 32, 33, 31, 1, 28, 20, 21, 29, 24, 2, 25, 17, 16, 4, 5, 13, 11, 10, 9, 12, 7, 8, 15, 14, 22]
  | 7 => [0, 23, 15, 8, 18, 26, 3, 30, 32, 33, 31, 1, 28, 20, 21, 29, 24, 2, 25, 27, 19, 6, 17, 16, 4, 5, 12, 9, 13, 11, 10, 14, 22]
  | 8 => [0, 23, 15, 14, 22, 28, 1, 29, 21, 20, 10, 9, 13, 11, 4, 5, 12, 7, 6, 17, 16, 24, 2, 31, 33, 32, 25, 27, 19, 18, 26, 3, 30]
  | 9 => [0, 23, 15, 8, 7, 12, 5, 13, 11, 4, 16, 17, 6, 19, 18, 26, 3, 27, 25, 2, 24, 29, 21, 20, 10, 14, 22, 28, 1, 31, 33, 32, 30]
  | 10 => [0, 23, 26, 18, 19, 27, 3, 30, 32, 33, 31, 1, 28, 20, 21, 29, 24, 2, 25, 17, 16, 4, 11, 13, 5, 6, 7, 12, 9, 8, 15, 14, 22]
  | 11 => [0, 23, 15, 14, 10, 20, 21, 4, 16, 17, 25, 27, 19, 6, 5, 13, 9, 12, 7, 8, 18, 26, 3, 30, 32, 33, 31, 2, 24, 29, 1, 28, 22]
  | 12 => [0, 23, 15, 14, 22, 28, 1, 29, 21, 20, 10, 11, 4, 5, 13, 9, 8, 7, 6, 17, 16, 24, 2, 31, 33, 32, 25, 27, 19, 18, 26, 3, 30]
  | 13 => [0, 23, 15, 14, 22, 28, 1, 29, 21, 20, 10, 11, 4, 5, 12, 9, 8, 7, 6, 17, 16, 24, 2, 31, 33, 32, 25, 27, 19, 18, 26, 3, 30]
  | 14 => [0, 22, 28, 1, 29, 21, 20, 10, 11, 4, 16, 24, 2, 31, 33, 32, 30, 3, 26, 18, 19, 27, 25, 17, 6, 5, 13, 9, 12, 7, 8, 15, 23]
  | 15 => [0, 23, 26, 3, 30, 32, 33, 31, 1, 28, 20, 21, 29, 24, 2, 25, 27, 19, 18, 8, 7, 6, 17, 16, 4, 5, 12, 9, 13, 11, 10, 14, 22]
  | 16 => [0, 23, 15, 14, 22, 28, 20, 21, 4, 11, 10, 9, 13, 5, 12, 7, 8, 18, 26, 3, 27, 19, 6, 17, 25, 2, 24, 29, 1, 31, 33, 32, 30]
  | 17 => [0, 23, 15, 14, 22, 28, 1, 29, 21, 20, 10, 11, 4, 16, 24, 2, 31, 33, 32, 25, 27, 19, 6, 5, 13, 9, 12, 7, 8, 18, 26, 3, 30]
  | 18 => [0, 23, 26, 3, 30, 32, 33, 31, 1, 28, 20, 21, 29, 24, 2, 25, 27, 19, 6, 17, 16, 4, 5, 13, 11, 10, 9, 12, 7, 8, 15, 14, 22]
  | 19 => [0, 23, 15, 14, 22, 28, 1, 29, 21, 20, 10, 11, 13, 9, 8, 18, 26, 3, 27, 25, 17, 6, 7, 12, 5, 4, 16, 24, 2, 31, 33, 32, 30]
  | 20 => [0, 23, 15, 14, 10, 11, 13, 9, 8, 7, 12, 5, 4, 21, 29, 1, 28, 22, 33, 31, 2, 24, 16, 17, 6, 19, 18, 26, 3, 27, 25, 32, 30]
  | 21 => [0, 23, 15, 14, 22, 28, 20, 10, 11, 13, 9, 8, 7, 12, 5, 4, 16, 17, 6, 19, 18, 26, 3, 27, 25, 2, 24, 29, 1, 31, 33, 32, 30]
  | 22 => [0, 23, 15, 14, 10, 11, 13, 9, 8, 7, 12, 5, 4, 16, 17, 6, 19, 18, 26, 3, 27, 25, 2, 24, 29, 21, 20, 28, 1, 31, 33, 32, 30]
  | 23 => [0, 30, 3, 26, 18, 19, 27, 25, 32, 33, 31, 2, 24, 16, 17, 6, 7, 12, 5, 4, 11, 13, 9, 8, 15, 14, 10, 20, 21, 29, 1, 28, 22]
  | 24 => [0, 23, 15, 14, 22, 28, 1, 29, 21, 20, 10, 11, 13, 9, 8, 7, 12, 5, 4, 16, 17, 6, 19, 18, 26, 3, 27, 25, 2, 31, 33, 32, 30]
  | 25 => [0, 23, 15, 14, 22, 28, 1, 29, 21, 20, 10, 11, 4, 5, 13, 9, 12, 7, 8, 18, 26, 3, 27, 19, 6, 17, 16, 24, 2, 31, 33, 32, 30]
  | 26 => [0, 23, 15, 14, 22, 28, 1, 29, 21, 20, 10, 11, 4, 16, 24, 2, 31, 33, 32, 25, 17, 6, 5, 13, 9, 12, 7, 8, 18, 19, 27, 3, 30]
  | 27 => [0, 23, 15, 14, 22, 28, 1, 29, 21, 20, 10, 11, 13, 9, 8, 7, 12, 5, 4, 16, 24, 2, 31, 33, 32, 25, 17, 6, 19, 18, 26, 3, 30]
  | 28 => [0, 22, 14, 15, 23, 26, 3, 27, 19, 18, 8, 7, 6, 17, 25, 2, 24, 16, 4, 5, 12, 9, 13, 11, 10, 20, 21, 29, 1, 31, 33, 32, 30]
  | 29 => [0, 23, 15, 14, 22, 33, 31, 1, 28, 20, 21, 4, 11, 10, 9, 13, 5, 12, 7, 8, 18, 26, 3, 27, 19, 6, 17, 16, 24, 2, 25, 32, 30]
  | 30 => [0, 23, 15, 14, 10, 11, 4, 5, 13, 9, 12, 7, 8, 18, 26, 3, 27, 19, 6, 17, 16, 24, 2, 25, 32, 33, 31, 1, 29, 21, 20, 28, 22]
  | 31 => [0, 23, 15, 14, 10, 11, 13, 9, 8, 7, 12, 5, 6, 17, 16, 4, 21, 20, 28, 1, 29, 24, 2, 25, 27, 19, 18, 26, 3, 30, 32, 33, 22]
  | 32 => [0, 30, 3, 26, 23, 15, 14, 10, 11, 13, 9, 12, 5, 4, 16, 17, 6, 7, 8, 18, 19, 27, 25, 2, 24, 29, 21, 20, 28, 1, 31, 33, 22]
  | 33 => [0, 22, 14, 15, 23, 26, 3, 27, 19, 18, 8, 7, 6, 17, 16, 24, 29, 21, 4, 5, 12, 9, 13, 11, 10, 20, 28, 1, 31, 2, 25, 32, 30]
  | _ => []

private def cycVert (v : Fin 34) (i : Fin 33) : Fin 34 :=
  (hamCycleList v).getD i.1 0

private lemma cycVert_ne : ∀ v : Fin 34, ∀ i : Fin 33, cycVert v i ≠ v := by decide
private lemma cycVert_inj : ∀ v : Fin 34, ∀ i j : Fin 33, cycVert v i = cycVert v j → i = j := by decide
private lemma cycVert_adj : ∀ v : Fin 34, ∀ i : Fin 33,
    adjBool (cycVert v i) (cycVert v ⟨(i.1 + 1) % 33, Nat.mod_lt _ (by omega)⟩) = true := by decide

private def buildCycleWalk {α : Type*} {H : SimpleGraph α} (f : Fin 33 → α)
    (hadj : ∀ i : Fin 33, H.Adj (f i) (f ⟨(i.1 + 1) % 33, Nat.mod_lt _ (by omega)⟩)) :
    (m : ℕ) → (hm : m ≤ 33) → H.Walk (f ⟨(33 - m) % 33, Nat.mod_lt _ (by omega)⟩) (f 0)
  | 0, _ => Walk.nil
  | m + 1, hm =>
    have hstep : ((33 - (m + 1)) % 33 + 1) % 33 = (33 - m) % 33 := by omega
    Walk.cons
      (by
        have h := hadj ⟨(33 - (m + 1)) % 33, Nat.mod_lt _ (by omega)⟩
        have hidx : (⟨((33 - (m + 1)) % 33 + 1) % 33, Nat.mod_lt _ (by omega)⟩ : Fin 33) =
            ⟨(33 - m) % 33, Nat.mod_lt _ (by omega)⟩ := Fin.ext hstep
        rwa [hidx] at h)
      (buildCycleWalk f hadj m (by omega))

private lemma buildCycleWalk_support {α : Type*} {H : SimpleGraph α} (f : Fin 33 → α)
    (hadj : ∀ i : Fin 33, H.Adj (f i) (f ⟨(i.1 + 1) % 33, Nat.mod_lt _ (by omega)⟩))
    (m : ℕ) (hm : m ≤ 33) :
    (buildCycleWalk f hadj m hm).support =
      (List.range (m + 1)).map (fun k => f ⟨(33 - m + k) % 33, Nat.mod_lt _ (by omega)⟩) := by
  induction m with
  | zero =>
    simp [buildCycleWalk]
  | succ m ih =>
    rw [buildCycleWalk, Walk.support_cons, ih (by omega)]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    simp only [Function.comp_apply]
    exact congrArg f (Fin.ext (by dsimp only; congr 1; omega))

private lemma buildCycleWalk_edges {α : Type*} {H : SimpleGraph α} (f : Fin 33 → α)
    (hadj : ∀ i : Fin 33, H.Adj (f i) (f ⟨(i.1 + 1) % 33, Nat.mod_lt _ (by omega)⟩))
    (m : ℕ) (hm : m ≤ 33) :
    (buildCycleWalk f hadj m hm).edges =
      (List.range m).map (fun k =>
        s(f ⟨(33 - m + k) % 33, Nat.mod_lt _ (by omega)⟩,
          f ⟨(33 - m + k + 1) % 33, Nat.mod_lt _ (by omega)⟩)) := by
  induction m with
  | zero =>
    simp [buildCycleWalk]
  | succ m ih =>
    simp only [buildCycleWalk, Walk.edges_cons, ih, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    congr 1
    · congr 1
      exact congrArg f (Fin.ext (by dsimp only; congr 1; omega))
    · apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      simp only [Function.comp_apply]
      congr 1
      · exact congrArg f (Fin.ext (by simp; congr 1; omega))
      · exact congrArg f (Fin.ext (by simp; congr 1; omega))

private lemma del_isHamiltonian (v : Fin 34) : (G7.induce {w | w ≠ v}).IsHamiltonian := by
  intro _
  let f : Fin 33 → ↥{w : Fin 34 | w ≠ v} := fun i => ⟨cycVert v i, cycVert_ne v i⟩
  have hf_inj : Function.Injective f := fun i j h => cycVert_inj v i j (congrArg Subtype.val h)
  have hadj : ∀ i : Fin 33, (G7.induce {w | w ≠ v}).Adj (f i)
      (f ⟨(i.1 + 1) % 33, Nat.mod_lt _ (by omega)⟩) := fun i => cycVert_adj v i
  let c := buildCycleWalk f hadj 33 le_rfl
  refine ⟨f 0, c, ?_⟩
  have hsup : c.support = (List.range 34).map (fun k => f ⟨k % 33, Nat.mod_lt _ (by omega)⟩) := by
    simpa [c] using buildCycleWalk_support f hadj 33 le_rfl
  have htail : c.support.tail =
      (List.range 33).map (fun k => f ⟨(k + 1) % 33, Nat.mod_lt _ (by omega)⟩) := by
    rw [hsup, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    rfl
  have htail_nodup : c.support.tail.Nodup := by
    rw [htail, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    have hfin := hf_inj hab
    simp only [Fin.ext_iff] at hfin
    omega
  have hedges : c.edges =
      (List.range 33).map (fun k =>
        s(f ⟨k % 33, Nat.mod_lt _ (by omega)⟩,
          f ⟨(k + 1) % 33, Nat.mod_lt _ (by omega)⟩)) := by
    simpa [c] using buildCycleWalk_edges f hadj 33 le_rfl
  have hedges_nodup : c.edges.Nodup := by
    rw [hedges, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hf_inj h1; simp only [Fin.ext_iff] at this; omega
    · have e1 := hf_inj h1; have e2 := hf_inj h2
      simp only [Fin.ext_iff] at e1 e2; omega
  have hne_nil : c ≠ Walk.nil := by
    intro hnil
    have := congrArg Walk.support hnil
    rw [hsup, Walk.support_nil] at this
    have := congrArg List.length this
    simp at this
  have hcyc : c.IsCycle := ⟨⟨⟨hedges_nodup⟩, hne_nil⟩, htail_nodup⟩
  refine ⟨hcyc, ?_⟩
  intro x
  have hcard : Fintype.card ↥{w : Fin 34 | w ≠ v} = 33 := by
    rw [Fintype.card_subtype]
    have he : Finset.univ.filter (fun w : Fin 34 => w ∈ ({x : Fin 34 | x ≠ v} : Set (Fin 34))) =
        Finset.univ.erase v := by
      ext w; simp
    rw [he, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hcard]⟩
  obtain ⟨i, rfl⟩ := hf_bij.2 x
  have hmem : f i ∈ c.support.tail := by
    rw [htail, List.mem_map]
    refine ⟨(i.1 + 32) % 33, List.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    exact congrArg f (Fin.ext (by simp; omega))
  have htail_eq : c.tail.support = c.support.tail := rfl
  rw [htail_eq]
  convert List.count_eq_one_of_mem htail_nodup hmem

/-! ### 4. Non-Hamiltonicity via Algebraic Grinberg Theorem (zero topology) -/

private def mFace (F : Fin 23) (e : Fin 55) : Bool :=
  match F.1 with
  | 0 => e.1 == 46 || e.1 == 53 || e.1 == 54
  | 1 => e.1 == 41 || e.1 == 42 || e.1 == 46 || e.1 == 48 || e.1 == 50 || e.1 == 52 || e.1 == 53 || e.1 == 54
  | 2 => e.1 == 36 || e.1 == 41 || e.1 == 42 || e.1 == 46 || e.1 == 50 || e.1 == 52 || e.1 == 53 || e.1 == 54
  | 3 => e.1 == 44 || e.1 == 45 || e.1 == 49
  | 4 => e.1 == 46
  | 5 => e.1 == 44
  | 6 => e.1 == 46 || e.1 == 53
  | 7 => e.1 == 39 || e.1 == 46 || e.1 == 50 || e.1 == 52 || e.1 == 53 || e.1 == 54
  | 8 => e.1 == 46 || e.1 == 52 || e.1 == 53 || e.1 == 54
  | 9 => e.1 == 42 || e.1 == 46 || e.1 == 50 || e.1 == 52 || e.1 == 53 || e.1 == 54
  | 10 => e.1 == 37 || e.1 == 39 || e.1 == 46 || e.1 == 50 || e.1 == 52 || e.1 == 53 || e.1 == 54
  | 11 => e.1 == 44 || e.1 == 45
  | 12 => e.1 == 43 || e.1 == 44
  | 13 => e.1 == 30 || e.1 == 33 || e.1 == 43 || e.1 == 44
  | 14 => e.1 == 29 || e.1 == 30 || e.1 == 43 || e.1 == 44
  | 15 => e.1 == 23 || e.1 == 28 || e.1 == 29 || e.1 == 30 || e.1 == 43 || e.1 == 44
  | 16 => e.1 == 40 || e.1 == 42 || e.1 == 46 || e.1 == 50 || e.1 == 52 || e.1 == 53 || e.1 == 54
  | 17 => e.1 == 46 || e.1 == 50 || e.1 == 52 || e.1 == 53 || e.1 == 54
  | 18 => e.1 == 28 || e.1 == 29 || e.1 == 30 || e.1 == 43 || e.1 == 44
  | 19 => e.1 == 34 || e.1 == 36 || e.1 == 41 || e.1 == 42 || e.1 == 46 || e.1 == 50 || e.1 == 52 || e.1 == 53 || e.1 == 54
  | 20 => e.1 == 41 || e.1 == 42 || e.1 == 46 || e.1 == 50 || e.1 == 52 || e.1 == 53 || e.1 == 54
  | 21 => e.1 == 30 || e.1 == 43 || e.1 == 44
  | 22 => false
  | _ => false

private def kCycle (e : Fin 55) (v : Fin 34) : Bool :=
  match e.1 with
  | 0 => v.1 == 0 || v.1 == 3 || v.1 == 23 || v.1 == 26 || v.1 == 27 || v.1 == 30
  | 1 => v.1 == 23
  | 2 => v.1 == 3 || v.1 == 26 || v.1 == 27 || v.1 == 30
  | 3 => v.1 == 28
  | 4 => v.1 == 29
  | 5 => v.1 == 1 || v.1 == 28 || v.1 == 29
  | 6 => v.1 == 1 || v.1 == 2 || v.1 == 25 || v.1 == 28 || v.1 == 29 || v.1 == 31 || v.1 == 32
  | 7 => v.1 == 25 || v.1 == 32
  | 8 => v.1 == 1 || v.1 == 28 || v.1 == 29 || v.1 == 31
  | 9 => v.1 == 26
  | 10 => v.1 == 27
  | 11 => v.1 == 3 || v.1 == 26 || v.1 == 27
  | 12 => v.1 == 1 || v.1 == 2 || v.1 == 4 || v.1 == 11 || v.1 == 16 || v.1 == 21 || v.1 == 24 || v.1 == 25 || v.1 == 28 || v.1 == 29 || v.1 == 31 || v.1 == 32
  | 13 => v.1 == 11
  | 14 => v.1 == 1 || v.1 == 2 || v.1 == 16 || v.1 == 24 || v.1 == 25 || v.1 == 28 || v.1 == 29 || v.1 == 31 || v.1 == 32
  | 15 => v.1 == 21
  | 16 => v.1 == 1 || v.1 == 2 || v.1 == 4 || v.1 == 5 || v.1 == 11 || v.1 == 12 || v.1 == 13 || v.1 == 16 || v.1 == 21 || v.1 == 24 || v.1 == 25 || v.1 == 28 || v.1 == 29 || v.1 == 31 || v.1 == 32
  | 17 => v.1 == 12
  | 18 => v.1 == 13
  | 19 => v.1 == 1 || v.1 == 2 || v.1 == 4 || v.1 == 5 || v.1 == 6 || v.1 == 11 || v.1 == 12 || v.1 == 13 || v.1 == 16 || v.1 == 17 || v.1 == 19 || v.1 == 21 || v.1 == 24 || v.1 == 25 || v.1 == 28 || v.1 == 29 || v.1 == 31 || v.1 == 32
  | 20 => v.1 == 17
  | 21 => v.1 == 19
  | 22 => v.1 == 1 || v.1 == 2 || v.1 == 4 || v.1 == 5 || v.1 == 6 || v.1 == 7 || v.1 == 11 || v.1 == 12 || v.1 == 13 || v.1 == 16 || v.1 == 17 || v.1 == 19 || v.1 == 21 || v.1 == 24 || v.1 == 25 || v.1 == 28 || v.1 == 29 || v.1 == 31 || v.1 == 32
  | 23 => false
  | 24 => v.1 == 1 || v.1 == 2 || v.1 == 4 || v.1 == 5 || v.1 == 6 || v.1 == 7 || v.1 == 8 || v.1 == 11 || v.1 == 12 || v.1 == 13 || v.1 == 15 || v.1 == 16 || v.1 == 17 || v.1 == 18 || v.1 == 19 || v.1 == 21 || v.1 == 24 || v.1 == 25 || v.1 == 28 || v.1 == 29 || v.1 == 31 || v.1 == 32
  | 25 => v.1 == 15
  | 26 => v.1 == 18
  | 27 => v.1 == 1 || v.1 == 2 || v.1 == 4 || v.1 == 5 || v.1 == 6 || v.1 == 7 || v.1 == 8 || v.1 == 9 || v.1 == 11 || v.1 == 12 || v.1 == 13 || v.1 == 15 || v.1 == 16 || v.1 == 17 || v.1 == 18 || v.1 == 19 || v.1 == 21 || v.1 == 24 || v.1 == 25 || v.1 == 28 || v.1 == 29 || v.1 == 31 || v.1 == 32
  | 28 => false
  | 29 => false
  | 30 => false
  | 31 => v.1 == 1 || v.1 == 2 || v.1 == 4 || v.1 == 5 || v.1 == 6 || v.1 == 7 || v.1 == 8 || v.1 == 9 || v.1 == 10 || v.1 == 11 || v.1 == 12 || v.1 == 13 || v.1 == 15 || v.1 == 16 || v.1 == 17 || v.1 == 18 || v.1 == 19 || v.1 == 20 || v.1 == 21 || v.1 == 24 || v.1 == 25 || v.1 == 28 || v.1 == 29 || v.1 == 31 || v.1 == 32
  | 32 => v.1 == 20
  | 33 => false
  | 34 => false
  | 35 => v.1 == 1 || v.1 == 2 || v.1 == 4 || v.1 == 5 || v.1 == 6 || v.1 == 7 || v.1 == 8 || v.1 == 9 || v.1 == 10 || v.1 == 11 || v.1 == 12 || v.1 == 13 || v.1 == 14 || v.1 == 15 || v.1 == 16 || v.1 == 17 || v.1 == 18 || v.1 == 19 || v.1 == 20 || v.1 == 21 || v.1 == 24 || v.1 == 25 || v.1 == 28 || v.1 == 29 || v.1 == 31 || v.1 == 32
  | 36 => false
  | 37 => false
  | 38 => v.1 == 1 || v.1 == 2 || v.1 == 24 || v.1 == 25 || v.1 == 28 || v.1 == 29 || v.1 == 31 || v.1 == 32
  | 39 => false
  | 40 => false
  | 41 => false
  | 42 => false
  | 43 => false
  | 44 => false
  | 45 => false
  | 46 => false
  | 47 => v.1 == 0 || v.1 == 1 || v.1 == 2 || v.1 == 3 || v.1 == 4 || v.1 == 5 || v.1 == 6 || v.1 == 7 || v.1 == 8 || v.1 == 9 || v.1 == 10 || v.1 == 11 || v.1 == 12 || v.1 == 13 || v.1 == 14 || v.1 == 15 || v.1 == 16 || v.1 == 17 || v.1 == 18 || v.1 == 19 || v.1 == 20 || v.1 == 21 || v.1 == 22 || v.1 == 23 || v.1 == 24 || v.1 == 25 || v.1 == 26 || v.1 == 27 || v.1 == 28 || v.1 == 29 || v.1 == 30 || v.1 == 31 || v.1 == 32
  | 48 => false
  | 49 => false
  | 50 => false
  | 51 => v.1 == 32
  | 52 => false
  | 53 => false
  | 54 => false
  | _ => false

private def mCut (v : Fin 34) (e : Fin 55) : Bool :=
  match v.1 with
  | 0 => e.1 == 2 || e.1 == 52 || e.1 == 54
  | 1 => e.1 == 5 || e.1 == 53
  | 2 => e.1 == 8 || e.1 == 53
  | 3 => e.1 == 11 || e.1 == 52 || e.1 == 54
  | 4 => e.1 == 15 || e.1 == 43 || e.1 == 44 || e.1 == 46 || e.1 == 47
  | 5 => e.1 == 18 || e.1 == 30 || e.1 == 32 || e.1 == 33 || e.1 == 44 || e.1 == 46 || e.1 == 47
  | 6 => e.1 == 21 || e.1 == 42 || e.1 == 50 || e.1 == 51 || e.1 == 54
  | 7 => e.1 == 23 || e.1 == 28 || e.1 == 29 || e.1 == 30 || e.1 == 32 || e.1 == 33 || e.1 == 44 || e.1 == 46 || e.1 == 47
  | 8 => e.1 == 26 || e.1 == 40 || e.1 == 42 || e.1 == 50 || e.1 == 51 || e.1 == 54
  | 9 => e.1 == 29 || e.1 == 30 || e.1 == 32 || e.1 == 33 || e.1 == 44 || e.1 == 46 || e.1 == 47
  | 10 => e.1 == 32 || e.1 == 44 || e.1 == 46 || e.1 == 47
  | 11 => e.1 == 30 || e.1 == 32 || e.1 == 44 || e.1 == 46 || e.1 == 47
  | 12 => e.1 == 28 || e.1 == 29 || e.1 == 30 || e.1 == 32 || e.1 == 33 || e.1 == 44 || e.1 == 46 || e.1 == 47
  | 13 => e.1 == 30 || e.1 == 32 || e.1 == 33 || e.1 == 44 || e.1 == 46 || e.1 == 47
  | 14 => e.1 == 35 || e.1 == 47
  | 15 => e.1 == 36 || e.1 == 40 || e.1 == 41 || e.1 == 42 || e.1 == 48 || e.1 == 50 || e.1 == 51 || e.1 == 54
  | 16 => e.1 == 38 || e.1 == 43 || e.1 == 44 || e.1 == 45 || e.1 == 46 || e.1 == 47 || e.1 == 49
  | 17 => e.1 == 39 || e.1 == 51 || e.1 == 54
  | 18 => e.1 == 40 || e.1 == 42 || e.1 == 50 || e.1 == 51 || e.1 == 54
  | 19 => e.1 == 42 || e.1 == 50 || e.1 == 51 || e.1 == 54
  | 20 => e.1 == 44 || e.1 == 46 || e.1 == 47
  | 21 => e.1 == 43 || e.1 == 44 || e.1 == 46 || e.1 == 47
  | 22 => e.1 == 47
  | 23 => e.1 == 40 || e.1 == 41 || e.1 == 42 || e.1 == 48 || e.1 == 50 || e.1 == 51 || e.1 == 54
  | 24 => e.1 == 43 || e.1 == 44 || e.1 == 45 || e.1 == 46 || e.1 == 47 || e.1 == 49
  | 25 => e.1 == 51 || e.1 == 54
  | 26 => e.1 == 40 || e.1 == 41 || e.1 == 42 || e.1 == 50 || e.1 == 51 || e.1 == 54
  | 27 => e.1 == 50 || e.1 == 51 || e.1 == 54
  | 28 => e.1 == 46 || e.1 == 47
  | 29 => e.1 == 43 || e.1 == 44 || e.1 == 45 || e.1 == 46 || e.1 == 47
  | 30 => e.1 == 52 || e.1 == 54
  | 31 => e.1 == 53
  | 32 => e.1 == 54
  | 33 => false
  | _ => false

private def kDual (e : Fin 55) (F : Fin 23) : Bool :=
  match e.1 with
  | 0 => F.1 == 0
  | 1 => F.1 == 1 || F.1 == 8 || F.1 == 9
  | 2 => false
  | 3 => F.1 == 4
  | 4 => F.1 == 4 || F.1 == 5
  | 5 => false
  | 6 => F.1 == 3 || F.1 == 4 || F.1 == 5
  | 7 => F.1 == 6
  | 8 => false
  | 9 => F.1 == 8 || F.1 == 9
  | 10 => F.1 == 8
  | 11 => false
  | 12 => F.1 == 12 || F.1 == 13
  | 13 => F.1 == 12
  | 14 => F.1 == 11
  | 15 => false
  | 16 => F.1 == 3 || F.1 == 4 || F.1 == 5 || F.1 == 6 || F.1 == 7 || F.1 == 10 || F.1 == 11 || F.1 == 12 || F.1 == 13 || F.1 == 17
  | 17 => F.1 == 14
  | 18 => false
  | 19 => F.1 == 3 || F.1 == 4 || F.1 == 5 || F.1 == 6 || F.1 == 7 || F.1 == 10 || F.1 == 11 || F.1 == 12 || F.1 == 13 || F.1 == 14 || F.1 == 15 || F.1 == 17
  | 20 => F.1 == 17
  | 21 => false
  | 22 => F.1 == 3 || F.1 == 4 || F.1 == 5 || F.1 == 6 || F.1 == 7 || F.1 == 10 || F.1 == 11 || F.1 == 12 || F.1 == 13 || F.1 == 14 || F.1 == 15 || F.1 == 16 || F.1 == 17
  | 23 => false
  | 24 => F.1 == 3 || F.1 == 4 || F.1 == 5 || F.1 == 6 || F.1 == 7 || F.1 == 10 || F.1 == 11 || F.1 == 12 || F.1 == 13 || F.1 == 14 || F.1 == 15 || F.1 == 16 || F.1 == 17 || F.1 == 18
  | 25 => F.1 == 20
  | 26 => false
  | 27 => F.1 == 21
  | 28 => false
  | 29 => false
  | 30 => false
  | 31 => F.1 == 0 || F.1 == 1 || F.1 == 2 || F.1 == 3 || F.1 == 4 || F.1 == 5 || F.1 == 6 || F.1 == 7 || F.1 == 8 || F.1 == 9 || F.1 == 10 || F.1 == 11 || F.1 == 12 || F.1 == 13 || F.1 == 14 || F.1 == 15 || F.1 == 16 || F.1 == 17 || F.1 == 18 || F.1 == 19 || F.1 == 20 || F.1 == 21
  | 32 => false
  | 33 => false
  | 34 => F.1 == 0 || F.1 == 1 || F.1 == 2 || F.1 == 8 || F.1 == 9
  | 35 => false
  | 36 => false
  | 37 => F.1 == 3 || F.1 == 4 || F.1 == 5 || F.1 == 6 || F.1 == 7
  | 38 => false
  | 39 => false
  | 40 => false
  | 41 => false
  | 42 => false
  | 43 => false
  | 44 => false
  | 45 => false
  | 46 => false
  | 47 => false
  | 48 => false
  | 49 => false
  | 50 => false
  | 51 => false
  | 52 => false
  | 53 => false
  | 54 => false
  | _ => false

private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

private lemma id1_bool : ∀ e e' : Fin 55,
    xor (xor (mFace (f1 e) e') (mFace (f2 e) e')) (xor (kCycle e (eU e')) (kCycle e (eV e'))) =
      (e == e') := by decide

private lemma id2_bool : ∀ e e' : Fin 55,
    xor (xor (mCut (eU e) e') (mCut (eV e) e')) (xor (kDual e (f1 e')) (kDual e (f2 e'))) =
      (e == e') := by decide

private lemma faceLen_eq_card : ∀ F : Fin 23,
    faceLen F = (Finset.univ.filter (fun e : Fin 55 => f1 e = F ∨ f2 e = F)).card := by decide

private lemma faceLen_cases : ∀ F : Fin 23,
    faceLen F = 4 ↔ F ∈ ({13, 14, 15, 18, 21} : Finset (Fin 23)) := by decide

private lemma faceLen_four_or_five : ∀ F : Fin 23, faceLen F = 4 ∨ faceLen F = 5 := by decide

private lemma deg12_edges : ∀ e : Fin 55,
    (eU e = 12 ∨ eV e = 12) ↔ e = 17 ∨ e = 23 ∨ e = 28 := by decide

private lemma deg13_edges : ∀ e : Fin 55,
    (eU e = 13 ∨ eV e = 13) ↔ e = 18 ∨ e = 29 ∨ e = 33 := by decide

private lemma face14_edges : f1 17 = 14 ∧ f2 17 = 15 ∧ f1 18 = 13 ∧ f2 18 = 14 ∧
    f1 28 = 14 ∧ f2 28 = 18 ∧ f1 29 = 14 ∧ f2 29 = 21 ∧
    eU 17 = 5 ∧ eV 17 = 12 ∧ eU 18 = 5 ∧ eV 18 = 13 ∧
    eU 28 = 9 ∧ eV 28 = 12 ∧ eU 29 = 9 ∧ eV 29 = 13 := by decide

private lemma zmod2_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

private lemma id1_apply (x : Fin 55 → ZMod 2)
    (heuler : ∀ v : Fin 34, ∑ e : Fin 55, (if eU e = v ∨ eV e = v then x e else 0) = 0) :
    let c : Fin 23 → ZMod 2 := fun F => ∑ e : Fin 55, b2z (mFace F e) * x e
    ∀ e : Fin 55, c (f1 e) + c (f2 e) = x e := by
  intro c e
  have hid : ∀ e' : Fin 55,
      b2z (mFace (f1 e) e') + b2z (mFace (f2 e) e') +
      b2z (kCycle e (eU e')) + b2z (kCycle e (eV e')) = (if e = e' then 1 else 0) := by
    intro e'
    have h := congrArg b2z (id1_bool e e')
    simp only [b2z_xor] at h
    have hrhs : b2z (e == e') = (if e = e' then 1 else 0) := by
      by_cases he : e = e' <;> simp [b2z, he]
    rw [hrhs] at h
    linear_combination h
  have hsum : ∑ e' : Fin 55,
      (b2z (mFace (f1 e) e') + b2z (mFace (f2 e) e') +
       b2z (kCycle e (eU e')) + b2z (kCycle e (eV e'))) * x e' = x e := by
    trans ∑ e' : Fin 55, (if e = e' then 1 else 0) * x e'
    · exact Finset.sum_congr rfl fun e' _ => by rw [hid e']
    · simp
  have hkc : ∑ e' : Fin 55, (b2z (kCycle e (eU e')) + b2z (kCycle e (eV e'))) * x e' = 0 := by
    have h1 : ∀ e' : Fin 55, (b2z (kCycle e (eU e')) + b2z (kCycle e (eV e'))) * x e' =
        ∑ v : Fin 34, b2z (kCycle e v) * (if eU e' = v ∨ eV e' = v then x e' else 0) := by
      intro e'
      have hne := edge_ne_endpoints e'
      have hfilt : (Finset.univ.filter (fun v : Fin 34 => eU e' = v ∨ eV e' = v)) = {eU e', eV e'} := by
        ext v; simp [eq_comm]
      have hrewrite : ∑ v : Fin 34, b2z (kCycle e v) * (if eU e' = v ∨ eV e' = v then x e' else 0) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin 34 => eU e' = v ∨ eV e' = v), b2z (kCycle e v) * x e' := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
      rw [hrewrite, hfilt, Finset.sum_pair hne]
      ring
    trans ∑ e' : Fin 55, ∑ v : Fin 34, b2z (kCycle e v) * (if eU e' = v ∨ eV e' = v then x e' else 0)
    · exact Finset.sum_congr rfl fun e' _ => h1 e'
    · rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro v _
      rw [← Finset.mul_sum, heuler v, mul_zero]
  have hsplit : ∑ e' : Fin 55,
      (b2z (mFace (f1 e) e') + b2z (mFace (f2 e) e') +
       b2z (kCycle e (eU e')) + b2z (kCycle e (eV e'))) * x e' =
      (c (f1 e) + c (f2 e)) +
      ∑ e' : Fin 55, (b2z (kCycle e (eU e')) + b2z (kCycle e (eV e'))) * x e' := by
    simp only [c, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e' _ => by ring
  rw [hsplit, hkc, add_zero] at hsum
  exact hsum

private lemma id2_apply (y : Fin 55 → ZMod 2)
    (hdual : ∀ F : Fin 23, ∑ e : Fin 55, (if f1 e = F ∨ f2 e = F then y e else 0) = 0) :
    let U : Fin 34 → ZMod 2 := fun v => ∑ e : Fin 55, b2z (mCut v e) * y e
    ∀ e : Fin 55, U (eU e) + U (eV e) = y e := by
  intro U e
  have hid : ∀ e' : Fin 55,
      b2z (mCut (eU e) e') + b2z (mCut (eV e) e') +
      b2z (kDual e (f1 e')) + b2z (kDual e (f2 e')) = (if e = e' then 1 else 0) := by
    intro e'
    have h := congrArg b2z (id2_bool e e')
    simp only [b2z_xor] at h
    have hrhs : b2z (e == e') = (if e = e' then 1 else 0) := by
      by_cases he : e = e' <;> simp [b2z, he]
    rw [hrhs] at h
    linear_combination h
  have hsum : ∑ e' : Fin 55,
      (b2z (mCut (eU e) e') + b2z (mCut (eV e) e') +
       b2z (kDual e (f1 e')) + b2z (kDual e (f2 e'))) * y e' = y e := by
    trans ∑ e' : Fin 55, (if e = e' then 1 else 0) * y e'
    · exact Finset.sum_congr rfl fun e' _ => by rw [hid e']
    · simp
  have hkd : ∑ e' : Fin 55, (b2z (kDual e (f1 e')) + b2z (kDual e (f2 e'))) * y e' = 0 := by
    have h1 : ∀ e' : Fin 55, (b2z (kDual e (f1 e')) + b2z (kDual e (f2 e'))) * y e' =
        ∑ F : Fin 23, b2z (kDual e F) * (if f1 e' = F ∨ f2 e' = F then y e' else 0) := by
      intro e'
      have hne := edge_ne_faces e'
      have hfilt : (Finset.univ.filter (fun F : Fin 23 => f1 e' = F ∨ f2 e' = F)) = {f1 e', f2 e'} := by
        ext F; simp [eq_comm]
      have hrewrite : ∑ F : Fin 23, b2z (kDual e F) * (if f1 e' = F ∨ f2 e' = F then y e' else 0) =
          ∑ F ∈ Finset.univ.filter (fun F : Fin 23 => f1 e' = F ∨ f2 e' = F), b2z (kDual e F) * y e' := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun F _ => by split_ifs <;> simp
      rw [hrewrite, hfilt, Finset.sum_pair hne]
      ring
    trans ∑ e' : Fin 55, ∑ F : Fin 23, b2z (kDual e F) * (if f1 e' = F ∨ f2 e' = F then y e' else 0)
    · exact Finset.sum_congr rfl fun e' _ => h1 e'
    · rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro F _
      rw [← Finset.mul_sum, hdual F, mul_zero]
  have hsplit : ∑ e' : Fin 55,
      (b2z (mCut (eU e) e') + b2z (mCut (eV e) e') +
       b2z (kDual e (f1 e')) + b2z (kDual e (f2 e'))) * y e' =
      (U (eU e) + U (eV e)) +
      ∑ e' : Fin 55, (b2z (kDual e (f1 e')) + b2z (kDual e (f2 e'))) * y e' := by
    simp only [U, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e' _ => by ring
  rw [hsplit, hkd, add_zero] at hsum
  exact hsum

private lemma exists_dual_cycle_of_min_deg_two (Eset : Finset (Fin 55)) (T : Finset (Fin 23))
    (hTne : T.Nonempty)
    (hEsub : ∀ e ∈ Eset, f1 e ∈ T ∧ f2 e ∈ T)
    (hdeg : ∀ F ∈ T, 2 ≤ (Eset.filter (fun e => f1 e = F ∨ f2 e = F)).card) :
    ∃ y : Fin 55 → ZMod 2, (∃ e, y e ≠ 0) ∧ (∀ e, y e ≠ 0 → e ∈ Eset) ∧
      (∀ F : Fin 23, ∑ e : Fin 55, (if f1 e = F ∨ f2 e = F then y e else 0) = 0) := by
  classical
  let otherEnd (F : Fin 23) (e : Fin 55) : Fin 23 := if f1 e = F then f2 e else f1 e
  have hother : ∀ F ∈ T, ∀ e ∈ Eset, (f1 e = F ∨ f2 e = F) →
      otherEnd F e ∈ T ∧ otherEnd F e ≠ F ∧ (f1 e = otherEnd F e ∨ f2 e = otherEnd F e) := by
    intro F _ e he hinc
    have hne := edge_ne_faces e
    have hmem := hEsub e he
    unfold otherEnd
    split_ifs with h1
    · exact ⟨hmem.2, by omega, Or.inr rfl⟩
    · have h2 : f2 e = F := hinc.resolve_left h1
      exact ⟨hmem.1, by omega, Or.inl rfl⟩
  have hnext : ∀ (F : Fin 23) (hF : F ∈ T) (prev : Option (Fin 55)),
      ∃ e ∈ Eset, (f1 e = F ∨ f2 e = F) ∧ some e ≠ prev := by
    intro F hF prev
    have hc := hdeg F hF
    cases prev with
    | none =>
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (Eset.filter (fun e => f1 e = F ∨ f2 e = F)).card)
      rw [Finset.mem_filter] at he
      exact ⟨e, he.1, he.2, by simp⟩
    | some ep =>
      have hcard' : 1 ≤ ((Eset.filter (fun e => f1 e = F ∨ f2 e = F)).erase ep).card := by
        by_cases hmem : ep ∈ Eset.filter (fun e => f1 e = F ∨ f2 e = F)
        · rw [Finset.card_erase_of_mem hmem]; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < ((Eset.filter (fun e => f1 e = F ∨ f2 e = F)).erase ep).card)
      rw [Finset.mem_erase, Finset.mem_filter] at he
      exact ⟨e, he.2.1, he.2.2, fun h => he.1 (Option.some.inj h)⟩
  let step : (p : {F : Fin 23 // F ∈ T} × Option (Fin 55)) →
      {q : {F : Fin 23 // F ∈ T} × Fin 55 //
        q.2 ∈ Eset ∧ (f1 q.2 = p.1.1 ∨ f2 q.2 = p.1.1) ∧ some q.2 ≠ p.2 ∧
        q.1.1 = otherEnd p.1.1 q.2} := fun p =>
    let hex := hnext p.1.1 p.1.2 p.2
    let e := hex.choose
    have he := hex.choose_spec
    ⟨(⟨otherEnd p.1.1 e, (hother p.1.1 p.1.2 e he.1 he.2.1).1⟩, e),
      he.1, he.2.1, he.2.2, rfl⟩
  let F0 : {F : Fin 23 // F ∈ T} := ⟨hTne.choose, hTne.choose_spec⟩
  let seq : ℕ → {F : Fin 23 // F ∈ T} × Option (Fin 55) :=
    Nat.rec (F0, none) (fun _ p => let q := step p; (q.1.1, some q.1.2))
  let vSeq (k : ℕ) : Fin 23 := (seq k).1.1
  let eSeq (k : ℕ) : Fin 55 := (step (seq k)).1.2
  have heSeq_mem : ∀ k, eSeq k ∈ Eset := fun k => (step (seq k)).2.1
  have heSeq_ends : ∀ k, {f1 (eSeq k), f2 (eSeq k)} = ({vSeq k, vSeq (k + 1)} : Finset (Fin 23)) := by
    intro k
    have h1 := (step (seq k)).2.2.1
    have h2 : vSeq (k + 1) = otherEnd (vSeq k) (eSeq k) := (step (seq k)).2.2.2.2
    rw [h2]
    unfold otherEnd
    split_ifs with hf1
    · rw [hf1]
    · have hf2 : f2 (eSeq k) = vSeq k := h1.resolve_left hf1
      rw [hf2, Finset.pair_comm]
  have heSeq_ne_prev : ∀ k, eSeq (k + 1) ≠ eSeq k := by
    intro k
    have h := (step (seq (k + 1))).2.2.2.1
    exact fun heq => h (congrArg some heq)
  have heSeq_ne_v : ∀ k, vSeq k ≠ vSeq (k + 1) := by
    intro k
    have hne := (hother (vSeq k) (seq k).1.2 (eSeq k) (heSeq_mem k) (step (seq k)).2.2.1).2.1
    have hv1 : vSeq (k + 1) = otherEnd (vSeq k) (eSeq k) := (step (seq k)).2.2.2.2
    rw [hv1]; exact hne.symm
  have hex_seq : ∃ (vS : ℕ → Fin 23) (eS : ℕ → Fin 55),
      (∀ k, eS k ∈ Eset) ∧
      (∀ k, {f1 (eS k), f2 (eS k)} = ({vS k, vS (k + 1)} : Finset (Fin 23))) ∧
      (∀ k, eS (k + 1) ≠ eS k) ∧
      (∀ k, vS k ≠ vS (k + 1)) :=
    ⟨vSeq, eSeq, heSeq_mem, heSeq_ends, heSeq_ne_prev, heSeq_ne_v⟩
  clear heSeq_mem heSeq_ends heSeq_ne_prev heSeq_ne_v vSeq eSeq seq F0 step hnext hother otherEnd
  obtain ⟨vSeq, eSeq, heSeq_mem, heSeq_ends, heSeq_ne_prev, heSeq_ne_v⟩ := hex_seq
  have hrep : ∃ d : ℕ, 0 < d ∧ ∃ i : ℕ, vSeq i = vSeq (i + d) := by
    have hnotinj : ¬ Function.Injective (fun k : Fin 24 => vSeq k.1) := by
      intro hinj
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    rw [Function.not_injective_iff] at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    by_cases hlt : a.1 < b.1
    · exact ⟨b.1 - a.1, by omega, a.1, by rw [show a.1 + (b.1 - a.1) = b.1 by omega]; exact hab⟩
    · exact ⟨a.1 - b.1, by omega, b.1, by rw [show b.1 + (a.1 - b.1) = a.1 by omega]; exact hab.symm⟩
  let d := Nat.find hrep
  have hd_spec := Nat.find_spec hrep
  have hd_pos : 0 < d := hd_spec.1
  obtain ⟨i0, hi0⟩ := hd_spec.2
  have hi0' : vSeq i0 = vSeq (i0 + d) := hi0
  have hd_min : ∀ a b, i0 ≤ a → a < b → b < i0 + d → vSeq a ≠ vSeq b := by
    intro a b _ hab hbd heq
    have hlt : b - a < d := by omega
    have hpos : 0 < b - a := by omega
    exact Nat.find_min hrep hlt ⟨hpos, a, by rwa [show a + (b - a) = b by omega]⟩
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    rw [hd1] at hi0'
    exact heSeq_ne_v i0 hi0'
  have he_inj : ∀ a b, a < d → b < d → eSeq (i0 + a) = eSeq (i0 + b) → a = b := by
    intro a b ha hb heq
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha heq.symm (Ne.symm hne) (by omega)
    have hp := heSeq_ends (i0 + a)
    have hq := heSeq_ends (i0 + b)
    rw [heq] at hp
    have hpair : ({vSeq (i0 + a), vSeq (i0 + a + 1)} : Finset (Fin 23)) =
        {vSeq (i0 + b), vSeq (i0 + b + 1)} := hp.symm.trans hq
    have hmem : vSeq (i0 + a) ∈ ({vSeq (i0 + b), vSeq (i0 + b + 1)} : Finset (Fin 23)) := by
      rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact hd_min (i0 + a) (i0 + b) (by omega) (by omega) (by omega) h1
    · by_cases hb1 : b + 1 < d
      · exact hd_min (i0 + a) (i0 + b + 1) (by omega) (by omega) (by omega) h2
      · have hbd : b + 1 = d := by omega
        have hvb : vSeq (i0 + b + 1) = vSeq i0 := by
          rw [show i0 + b + 1 = i0 + d by omega]; exact hi0.symm
        rw [hvb] at h2
        have ha0 : a = 0 := by
          by_contra ha_ne
          exact hd_min i0 (i0 + a) le_rfl (by omega) (by omega) h2.symm
        subst ha0
        have hmem2 : vSeq (i0 + 1) ∈ ({vSeq (i0 + b), vSeq (i0 + b + 1)} : Finset (Fin 23)) := by
          rw [← hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton, hvb] at hmem2
        rcases hmem2 with h3 | h4
        · by_cases hb1' : b = 1
          · subst hb1'
            exact heSeq_ne_prev i0 heq.symm
          · exact hd_min (i0 + 1) (i0 + b) (by omega) (by omega) (by omega) h3
        · exact hd_min i0 (i0 + 1) le_rfl (by omega) (by omega) h4.symm
  let cycEdges : Finset (Fin 55) := (Finset.range d).image (fun k => eSeq (i0 + k))
  let y : Fin 55 → ZMod 2 := fun e => if e ∈ cycEdges then 1 else 0
  refine ⟨y, ?_, ?_, ?_⟩
  · refine ⟨eSeq i0, ?_⟩
    have hmem : eSeq i0 ∈ cycEdges := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hd_pos, by simp⟩
    simp [y, hmem]
  · intro e he
    by_cases hmem : e ∈ cycEdges
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
      exact heSeq_mem (i0 + k)
    · simp [y, hmem] at he
  · intro F
    have hsum1 : ∑ e : Fin 55, (if f1 e = F ∨ f2 e = F then y e else 0) =
        ∑ e ∈ cycEdges, (if f1 e = F ∨ f2 e = F then (1 : ZMod 2) else 0) := by
      trans ∑ e : Fin 55, (if e ∈ cycEdges then (if f1 e = F ∨ f2 e = F then (1 : ZMod 2) else 0) else 0)
      · exact Finset.sum_congr rfl fun e _ => by simp only [y]; split_ifs <;> rfl
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum1, Finset.sum_image (fun a ha b hb h =>
      he_inj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h)]
    have hterm : ∀ k ∈ Finset.range d,
        (if f1 (eSeq (i0 + k)) = F ∨ f2 (eSeq (i0 + k)) = F then (1 : ZMod 2) else 0) =
        (if vSeq (i0 + k) = F then (1 : ZMod 2) else 0) +
        (if vSeq (i0 + k + 1) = F then (1 : ZMod 2) else 0) := by
      intro k _
      have hp := heSeq_ends (i0 + k)
      have hne_v : vSeq (i0 + k) ≠ vSeq (i0 + k + 1) := heSeq_ne_v (i0 + k)
      have hiff : (f1 (eSeq (i0 + k)) = F ∨ f2 (eSeq (i0 + k)) = F) ↔
          (vSeq (i0 + k) = F ∨ vSeq (i0 + k + 1) = F) := by
        have := Finset.ext_iff.mp hp F
        simpa [Finset.mem_insert, Finset.mem_singleton, eq_comm] using this
      by_cases h1 : vSeq (i0 + k) = F
      · have h2 : vSeq (i0 + k + 1) ≠ F := fun h => hne_v (h1.trans h.symm)
        simp [hiff, h1, h2]
      · by_cases h2 : vSeq (i0 + k + 1) = F
        · simp [hiff, h1, h2]
        · simp [hiff, h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hshift : ∑ k ∈ Finset.range d, (if vSeq (i0 + k + 1) = F then (1 : ZMod 2) else 0) =
        ∑ k ∈ Finset.range d, (if vSeq (i0 + k) = F then (1 : ZMod 2) else 0) := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd1, Finset.sum_range_succ]
      conv_rhs => rw [hd1, Finset.sum_range_succ']
      rw [show i0 + (d - 1) + 1 = i0 + d by omega, ← hi0', add_zero]
      exact congrArg (· + if vSeq i0 = F then (1 : ZMod 2) else 0)
        (Finset.sum_congr rfl fun k _ => by simp only [add_assoc])
    rw [hshift]
    exact CharTwo.add_self_eq_zero _

private lemma forest_card_le (S : Finset (Fin 23)) (Eset : Finset (Fin 55))
    (hSne : S.Nonempty)
    (hEsub : ∀ e ∈ Eset, f1 e ∈ S ∧ f2 e ∈ S)
    (hno_cyc : ∀ y : Fin 55 → ZMod 2, (∃ e, y e ≠ 0) → (∀ e, y e ≠ 0 → e ∈ Eset) →
      ¬ ∀ F : Fin 23, ∑ e : Fin 55, (if f1 e = F ∨ f2 e = F then y e else 0) = 0) :
    Eset.card + 1 ≤ S.card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S Eset with
  | h n ih =>
    by_cases h1 : n ≤ 1
    · have hE0 : Eset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have hmem := hEsub e he
        have hne := edge_ne_faces e
        have h2 : 2 ≤ S.card := by
          have hsub : ({f1 e, f2 e} : Finset (Fin 23)) ⊆ S := by
            intro F hF; simp at hF; rcases hF with rfl | rfl <;> [exact hmem.1; exact hmem.2]
          calc 2 = ({f1 e, f2 e} : Finset (Fin 23)).card := (Finset.card_pair hne).symm
            _ ≤ S.card := Finset.card_le_card hsub
        omega
      rw [hE0, Finset.card_empty]
      have := hSne.card_pos; omega
    · have hleaf : ∃ F ∈ S, (Eset.filter (fun e => f1 e = F ∨ f2 e = F)).card ≤ 1 := by
        by_contra hall
        push Not at hall
        obtain ⟨y, hy1, hy2, hy3⟩ := exists_dual_cycle_of_min_deg_two Eset S hSne hEsub hall
        exact hno_cyc y hy1 hy2 hy3
      obtain ⟨F, hFS, hFdeg⟩ := hleaf
      let S' := S.erase F
      let E' := Eset.filter (fun e => f1 e ≠ F ∧ f2 e ≠ F)
      have hS'card : S'.card = n - 1 := by rw [Finset.card_erase_of_mem hFS, hcard]
      have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
      have hE'sub : ∀ e ∈ E', f1 e ∈ S' ∧ f2 e ∈ S' := by
        intro e he
        rw [Finset.mem_filter] at he
        have hm := hEsub e he.1
        exact ⟨Finset.mem_erase.mpr ⟨he.2.1, hm.1⟩, Finset.mem_erase.mpr ⟨he.2.2, hm.2⟩⟩
      have hE'no : ∀ y : Fin 55 → ZMod 2, (∃ e, y e ≠ 0) → (∀ e, y e ≠ 0 → e ∈ E') →
          ¬ ∀ F' : Fin 23, ∑ e : Fin 55, (if f1 e = F' ∨ f2 e = F' then y e else 0) = 0 :=
        fun y h1 h2 => hno_cyc y h1 (fun e he => (Finset.mem_filter.mp (h2 e he)).1)
      have hih := ih (n - 1) (by omega) S' E' hS'ne hE'sub hE'no hS'card
      have hpart : Eset.card = E'.card + (Eset.filter (fun e => f1 e = F ∨ f2 e = F)).card := by
        have := Finset.card_filter_add_card_filter_not (s := Eset)
          (p := fun e => f1 e = F ∨ f2 e = F)
        have heq : Eset.filter (fun e => ¬ (f1 e = F ∨ f2 e = F)) = E' := by
          ext e; simp [E', not_or]
        rw [heq] at this; omega
      omega

private lemma not_isHamiltonian_G7 : ¬ G7.IsHamiltonian := by
  classical
  intro hham
  obtain ⟨v₀, c, hc⟩ := hham (by simp)
  have hsup_len : c.support.tail.length = 34 := by
    have hnodup := hc.isCycle.support_nodup
    have hmem : ∀ v : Fin 34, v ∈ c.support.tail := fun v => by
      have htail_eq : c.tail.support = c.support.tail := by
        cases c with
        | nil => exact absurd Walk.Nil.nil hc.isCycle.not_nil
        | cons _ _ => simp [Walk.tail, Walk.drop, Walk.support_cons, Walk.support_copy]
      have h1 : c.support.tail.count v = 1 := by
        rw [← htail_eq]
        exact hc.2 v
      exact List.count_pos_iff.mp (by omega)
    have htoF : c.support.tail.toFinset = Finset.univ := by
      ext v; simp [hmem v]
    have hc1 := List.toFinset_card_of_nodup hnodup
    rw [htoF, Finset.card_univ, Fintype.card_fin] at hc1
    exact hc1.symm
  have hclen : c.length = 34 := by
    have h1 := c.length_support
    have h2 : c.support.tail.length + 1 = c.support.length := by
      cases h : c.support with
      | nil => exact absurd h c.support_ne_nil
      | cons _ _ => simp
    omega
  let f : Fin 34 → Fin 34 := fun i => c.getVert i.1
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h := hc.isCycle.getVert_injOn' (show i.1 ≤ c.length - 1 by omega)
      (show j.1 ≤ c.length - 1 by omega) hij
    exact Fin.ext h
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  have hf_adj : ∀ i : Fin 34, G7.Adj (f i) (f ⟨(i.1 + 1) % 34, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hi : i.1 < 33
    · have hmod : (i.1 + 1) % 34 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simpa [f, hmod] using c.adj_getVert_succ (by omega : i.1 < c.length)
    · have hi33 : i.1 = 33 := by omega
      have hmod : (i.1 + 1) % 34 = 0 := by omega
      have hadj := c.adj_getVert_succ (show 33 < c.length by omega)
      have h34 : c.getVert 34 = c.getVert 0 := by
        calc c.getVert 34 = c.getVert c.length := congrArg c.getVert hclen.symm
          _ = v₀ := Walk.getVert_length c
          _ = c.getVert 0 := (Walk.getVert_zero c).symm
      simpa [f, hi33, hmod, h34] using hadj
  let cEdge (i : Fin 34) : Sym2 (Fin 34) := s(f i, f ⟨(i.1 + 1) % 34, Nat.mod_lt _ (by omega)⟩)
  have hcEdge_inj : Function.Injective cEdge := by
    intro i j hij
    simp only [cEdge, Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hf_inj h1
    · have e1 := hf_inj h1; have e2 := hf_inj h2
      simp only [Fin.ext_iff] at e1 e2; omega
  let x : Fin 55 → ZMod 2 := fun e => if ∃ i : Fin 34, cEdge i = s(eU e, eV e) then 1 else 0
  have hx_val : ∀ e : Fin 55, x e = 0 ∨ x e = 1 := fun e => zmod2_eq_zero_or_one (x e)
  have hcEdge_in_E : ∀ i : Fin 34, ∃ e : Fin 55, cEdge i = s(eU e, eV e) := by
    intro i
    obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := edge_exists_of_adj _ _ (hf_adj i)
    · exact ⟨e, by simp [cEdge, h1, h2]⟩
    · exact ⟨e, by simp [cEdge, h1, h2, Sym2.eq_swap]⟩
  let eOf (i : Fin 34) : Fin 55 := (hcEdge_in_E i).choose
  have heOf_spec : ∀ i : Fin 34, cEdge i = s(eU (eOf i), eV (eOf i)) :=
    fun i => (hcEdge_in_E i).choose_spec
  have heOf_inj : Function.Injective eOf := by
    intro i j h
    apply hcEdge_inj
    rw [heOf_spec i, heOf_spec j, h]
  have hx_eq_one_iff : ∀ e : Fin 55, x e = 1 ↔ ∃ i : Fin 34, eOf i = e := by
    intro e
    simp only [x]
    split_ifs with hex
    · simp only [true_iff]
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, edges_distinct_sym2 (eOf i) e ((heOf_spec i).symm.trans hi)⟩
    · simp only [zero_ne_one, false_iff, not_exists]
      intro i hi
      exact hex ⟨i, by rw [← hi]; exact heOf_spec i⟩
  have hx_card : (Finset.univ.filter (fun e : Fin 55 => x e = 1)).card = 34 := by
    have hset : Finset.univ.filter (fun e : Fin 55 => x e = 1) = Finset.univ.image eOf := by
      ext e; simp [hx_eq_one_iff]
    rw [hset, Finset.card_image_of_injective _ heOf_inj, Finset.card_univ, Fintype.card_fin]
  have hx_deg2 : ∀ v : Fin 34,
      (Finset.univ.filter (fun e : Fin 55 => (eU e = v ∨ eV e = v) ∧ x e = 1)).card = 2 := by
    intro v
    obtain ⟨k, rfl⟩ := hf_bij.2 v
    let kprev : Fin 34 := ⟨(k.1 + 33) % 34, Nat.mod_lt _ (by omega)⟩
    have hk_ne : k ≠ kprev := by simp [kprev, Fin.ext_iff]; omega
    have hset : Finset.univ.filter (fun e : Fin 55 => (eU e = f k ∨ eV e = f k) ∧ x e = 1) =
        {eOf k, eOf kprev} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hx_eq_one_iff]
      constructor
      · rintro ⟨hv, i, rfl⟩
        have hmem : f k ∈ s(eU (eOf i), eV (eOf i)) := by
          rw [Sym2.mem_iff]; exact hv.imp Eq.symm Eq.symm
        rw [← heOf_spec i] at hmem
        simp only [cEdge, Sym2.mem_iff] at hmem
        rcases hmem with h1 | h2
        · left; congr 1; exact (hf_inj h1).symm
        · right; congr 1; have := hf_inj h2; simp only [kprev, Fin.ext_iff] at this ⊢; omega
      · rintro (rfl | rfl)
        · refine ⟨?_, k, rfl⟩
          have hmem : f k ∈ s(eU (eOf k), eV (eOf k)) := by rw [← heOf_spec k]; simp [cEdge]
          rw [Sym2.mem_iff] at hmem; exact hmem.imp Eq.symm Eq.symm
        · refine ⟨?_, kprev, rfl⟩
          have hmem : f k ∈ s(eU (eOf kprev), eV (eOf kprev)) := by
            rw [← heOf_spec kprev]; simp only [cEdge, Sym2.mem_iff]
            right; exact congrArg f (Fin.ext (by simp [kprev]; omega))
          rw [Sym2.mem_iff] at hmem; exact hmem.imp Eq.symm Eq.symm
    rw [hset, Finset.card_pair (fun h => hk_ne (heOf_inj h))]
  have hx_euler : ∀ v : Fin 34,
      ∑ e : Fin 55, (if eU e = v ∨ eV e = v then x e else 0) = 0 := by
    intro v
    have h1 : ∑ e : Fin 55, (if eU e = v ∨ eV e = v then x e else 0) =
        ∑ e ∈ Finset.univ.filter (fun e : Fin 55 => (eU e = v ∨ eV e = v) ∧ x e = 1), (1 : ZMod 2) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun e _ => by
        rcases hx_val e with h0 | h1 <;> split_ifs <;> simp_all
    rw [h1, Finset.sum_const, hx_deg2 v]; decide
  have hx_conn : ∀ U : Fin 34 → ZMod 2,
      (∀ e : Fin 55, x e = 1 → U (eU e) = U (eV e)) → ∀ u v : Fin 34, U u = U v := by
    intro U hU
    have hstep : ∀ i : Fin 34, U (f i) = U (f ⟨(i.1 + 1) % 34, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      have h1 : x (eOf i) = 1 := (hx_eq_one_iff (eOf i)).mpr ⟨i, rfl⟩
      have hEq := hU (eOf i) h1
      have hpair := heOf_spec i
      simp only [cEdge, Sym2.eq_iff] at hpair
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb, hEq]
      · rw [ha, hb, hEq.symm]
    have hall0 : ∀ n : ℕ, (hn : n < 34) → U (f ⟨n, hn⟩) = U (f 0) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have h := hstep ⟨n, by omega⟩
        have hmod : (n + 1) % 34 = n + 1 := Nat.mod_eq_of_lt hn
        simp only [hmod] at h
        rw [← h, ih (by omega)]
    intro u v
    obtain ⟨iu, rfl⟩ := hf_bij.2 u
    obtain ⟨iv, rfl⟩ := hf_bij.2 v
    rw [hall0 iu.1 iu.2, hall0 iv.1 iv.2]
  let cFace : Fin 23 → ZMod 2 := fun F => ∑ e : Fin 55, b2z (mFace F e) * x e
  have hcFace : ∀ e : Fin 55, cFace (f1 e) + cFace (f2 e) = x e := id1_apply x hx_euler
  have hno_dual_cyc : ∀ y : Fin 55 → ZMod 2, (∃ e, y e ≠ 0) → (∀ e, y e ≠ 0 → x e = 0) →
      ¬ ∀ F : Fin 23, ∑ e : Fin 55, (if f1 e = F ∨ f2 e = F then y e else 0) = 0 := by
    intro y ⟨e0, he0⟩ hsupp hdual
    let U : Fin 34 → ZMod 2 := fun v => ∑ e : Fin 55, b2z (mCut v e) * y e
    have hU : ∀ e : Fin 55, U (eU e) + U (eV e) = y e := id2_apply y hdual
    have hconst : ∀ u v : Fin 34, U u = U v := by
      apply hx_conn U
      intro e he1
      have hy0 : y e = 0 := by
        by_contra hne
        have := hsupp e hne
        rw [he1] at this; exact one_ne_zero this
      have := hU e
      rw [hy0] at this
      exact CharTwo.add_eq_zero.mp this
    have := hU e0
    rw [hconst (eU e0) (eV e0), CharTwo.add_self_eq_zero] at this
    exact he0 this.symm
  let A : Finset (Fin 23) := Finset.univ.filter (fun F => cFace F = 0)
  let B : Finset (Fin 23) := Finset.univ.filter (fun F => cFace F = 1)
  have hc_val : ∀ F : Fin 23, cFace F = 0 ∨ cFace F = 1 := fun F => zmod2_eq_zero_or_one (cFace F)
  have hAB_card : A.card + B.card = 23 := by
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun F _ h0 h1 => by
      rw [h0] at h1; exact zero_ne_one h1
    have hunion : A ∪ B = Finset.univ := by
      ext F; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => hc_val F⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hAne : A.Nonempty := by
    have h1 : x (eOf 0) = 1 := (hx_eq_one_iff (eOf 0)).mpr ⟨0, rfl⟩
    have hsum := hcFace (eOf 0)
    rw [h1] at hsum
    rcases hc_val (f1 (eOf 0)) with h0 | h1'
    · exact ⟨f1 (eOf 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
    · rcases hc_val (f2 (eOf 0)) with h0' | h2'
      · exact ⟨f2 (eOf 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0'⟩⟩
      · rw [h1', h2'] at hsum; exact absurd hsum (by decide)
  have hBne : B.Nonempty := by
    have h1 : x (eOf 0) = 1 := (hx_eq_one_iff (eOf 0)).mpr ⟨0, rfl⟩
    have hsum := hcFace (eOf 0)
    rw [h1] at hsum
    rcases hc_val (f1 (eOf 0)) with h0 | h1'
    · rcases hc_val (f2 (eOf 0)) with h0' | h2'
      · rw [h0, h0'] at hsum; exact absurd hsum (by decide)
      · exact ⟨f2 (eOf 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'⟩⟩
    · exact ⟨f1 (eOf 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩⟩
  let EA : Finset (Fin 55) := Finset.univ.filter (fun e => x e = 0 ∧ f1 e ∈ A ∧ f2 e ∈ A)
  let EB : Finset (Fin 55) := Finset.univ.filter (fun e => x e = 0 ∧ f1 e ∈ B ∧ f2 e ∈ B)
  have hEA_le : EA.card + 1 ≤ A.card := forest_card_le A EA hAne
    (fun e he => (Finset.mem_filter.mp he).2.2)
    (fun y h1 h2 => hno_dual_cyc y h1 (fun e he => (Finset.mem_filter.mp (h2 e he)).2.1))
  have hEB_le : EB.card + 1 ≤ B.card := forest_card_le B EB hBne
    (fun e he => (Finset.mem_filter.mp he).2.2)
    (fun y h1 h2 => hno_dual_cyc y h1 (fun e he => (Finset.mem_filter.mp (h2 e he)).2.1))
  have hEAB_card : EA.card + EB.card = 21 := by
    have hdisj : Disjoint EA EB := Finset.disjoint_filter.mpr fun e _ hA hB => by
      have h1 := (Finset.mem_filter.mp hA.2.1).2
      have h2 := (Finset.mem_filter.mp hB.2.1).2
      rw [h1] at h2; exact zero_ne_one h2
    have hunion : EA ∪ EB = Finset.univ.filter (fun e : Fin 55 => x e = 0) := by
      ext e
      simp only [EA, EB, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h0, _⟩ | ⟨h0, _⟩) <;> exact h0
      · intro h0
        have hEq := CharTwo.add_eq_zero.mp (hcFace e |>.trans h0)
        rcases hc_val (f1 e) with h1 | h1
        · left; exact ⟨h0, h1, hEq.symm.trans h1⟩
        · right; exact ⟨h0, h1, hEq.symm.trans h1⟩
    have hx0_card : (Finset.univ.filter (fun e : Fin 55 => x e = 0)).card = 21 := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 55)))
        (p := fun e => x e = 1)
      have hneg : Finset.univ.filter (fun e : Fin 55 => ¬ x e = 1) =
          Finset.univ.filter (fun e : Fin 55 => x e = 0) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx_val e with h | h <;> simp [h]
      rw [hneg, hx_card, Finset.card_univ, Fintype.card_fin] at hpart
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hx0_card]
  have hEA_eq : EA.card + 1 = A.card := by omega
  have hdouble : ∑ F ∈ A, faceLen F = 2 * EA.card + 34 := by
    have h1 : ∑ F ∈ A, faceLen F =
        ∑ e : Fin 55, ((if f1 e ∈ A then 1 else 0) + (if f2 e ∈ A then 1 else 0)) := by
      have hlen : ∑ F ∈ A, faceLen F =
          ∑ F ∈ A, ∑ e : Fin 55, (if f1 e = F ∨ f2 e = F then 1 else 0) := by
        refine Finset.sum_congr rfl fun F _ => ?_
        rw [faceLen_eq_card F, Finset.card_filter]
      rw [hlen, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hne := edge_ne_faces e
      have hsplit : ∀ F : Fin 23, (if f1 e = F ∨ f2 e = F then (1 : ℕ) else 0) =
          (if f1 e = F then 1 else 0) + (if f2 e = F then 1 else 0) := by
        intro F
        by_cases h1 : f1 e = F
        · have h2 : f2 e ≠ F := fun h => hne (h1.trans h.symm)
          simp [h1, h2]
        · by_cases h2 : f2 e = F <;> simp [h1, h2]
      rw [Finset.sum_congr rfl (fun F _ => hsplit F), Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq]
    rw [h1]
    have h2 : ∀ e : Fin 55,
        ((if f1 e ∈ A then 1 else 0) + (if f2 e ∈ A then 1 else 0)) =
        (if e ∈ EA then 2 else 0) + (if x e = 1 then 1 else 0) := by
      intro e
      rcases hx_val e with hx0 | hx1
      · have hEq := CharTwo.add_eq_zero.mp (hcFace e |>.trans hx0)
        rcases hc_val (f1 e) with h1 | h1
        · have h2 : cFace (f2 e) = 0 := hEq.symm.trans h1
          have hmem : e ∈ EA := by simp [EA, A, hx0, h1, h2]
          simp [A, h1, h2, hmem, hx0]
        · have h2 : cFace (f2 e) = 1 := hEq.symm.trans h1
          have hnot : e ∉ EA := by simp [EA, A, h1]
          simp [A, h1, h2, hnot, hx0]
      · have hnot : e ∉ EA := by simp [EA, hx1]
        have hsum := hcFace e; rw [hx1] at hsum
        rcases hc_val (f1 e) with h1 | h1
        · have h2 : cFace (f2 e) = 1 := by rw [h1, zero_add] at hsum; exact hsum
          simp [A, h1, h2, hnot, hx1]
        · have h2 : cFace (f2 e) = 0 := by
            rcases hc_val (f2 e) with h0 | h2'
            · exact h0
            · rw [h1, h2'] at hsum; exact absurd hsum (by decide)
          simp [A, h1, h2, hnot, hx1]
    rw [Finset.sum_congr rfl (fun e _ => h2 e), Finset.sum_add_distrib]
    have hsumEA : ∑ e : Fin 55, (if e ∈ EA then 2 else 0) = 2 * EA.card := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        smul_eq_mul, mul_comm]
    have hsumX : ∑ e : Fin 55, (if x e = 1 then 1 else 0) = 34 := by
      rw [← Finset.card_filter, hx_card]
    rw [hsumEA, hsumX]
  let F4 : Finset (Fin 23) := {13, 14, 15, 18, 21}
  have hgrinberg : ∑ F ∈ A, (faceLen F - 2) = 32 := by
    have hge2 : ∀ F ∈ A, 2 ≤ faceLen F := fun F _ => by
      rcases faceLen_four_or_five F with h | h <;> omega
    have hsum : ∑ F ∈ A, (faceLen F - 2) + 2 * A.card = ∑ F ∈ A, faceLen F := by
      have : 2 * A.card = ∑ _F ∈ A, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [this, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun F hF => Nat.sub_add_cancel (hge2 F hF)
    omega
  have hmod3 : (2 * (A ∩ F4).card) % 3 = 2 := by
    have hsplit : ∑ F ∈ A, (faceLen F - 2) =
        2 * (A ∩ F4).card + 3 * (A.filter (fun F => F ∉ F4)).card := by
      have h1 : ∀ F ∈ A, faceLen F - 2 =
          (if F ∈ F4 then 2 else 0) + (if F ∉ F4 then 3 else 0) := by
        intro F _
        by_cases h4 : F ∈ F4
        · have hl := (faceLen_cases F).mpr h4; simp [h4, hl]
        · have hl4 : faceLen F ≠ 4 := fun h => h4 ((faceLen_cases F).mp h)
          have hl5 : faceLen F = 5 := (faceLen_four_or_five F).resolve_left hl4
          simp [h4, hl5]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      have ha : ∑ F ∈ A, (if F ∈ F4 then 2 else 0) = 2 * (A ∩ F4).card := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, smul_eq_mul, mul_comm]
      have hb : ∑ F ∈ A, (if F ∉ F4 then 3 else 0) = 3 * (A.filter (fun F => F ∉ F4)).card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [ha, hb]
    rw [hsplit] at hgrinberg
    omega
  have hF4_le : (A ∩ F4).card ≤ 5 := by
    calc (A ∩ F4).card ≤ F4.card := Finset.card_le_card Finset.inter_subset_right
      _ = 5 := by decide
  have hF4_cases : (A ∩ F4).card = 1 ∨ (A ∩ F4).card = 4 := by omega
  have hkill12 : cFace 14 = cFace 15 → cFace 14 = cFace 18 → False := by
    intro h15 h18
    have hx17 : x 17 = 0 := by
      rw [← hcFace 17, face14_edges.1, face14_edges.2.1, h15]; exact CharTwo.add_self_eq_zero _
    have hx28 : x 28 = 0 := by
      rw [← hcFace 28, face14_edges.2.2.2.2.1, face14_edges.2.2.2.2.2.1, h18]
      exact CharTwo.add_self_eq_zero _
    have hsub : Finset.univ.filter (fun e : Fin 55 => (eU e = 12 ∨ eV e = 12) ∧ x e = 1) ⊆ {23} := by
      intro e he
      rw [Finset.mem_filter] at he
      rcases (deg12_edges e).mp he.2.1 with rfl | rfl | rfl
      · rw [hx17] at he; exact absurd he.2.2 zero_ne_one
      · exact Finset.mem_singleton_self 23
      · rw [hx28] at he; exact absurd he.2.2 zero_ne_one
    have hle := Finset.card_le_card hsub
    rw [hx_deg2 12, Finset.card_singleton] at hle; omega
  have hkill13 : cFace 14 = cFace 13 → cFace 14 = cFace 21 → False := by
    intro h13 h21
    have hx18 : x 18 = 0 := by
      rw [← hcFace 18, face14_edges.2.2.1, face14_edges.2.2.2.1, h13]; exact CharTwo.add_self_eq_zero _
    have hx29 : x 29 = 0 := by
      rw [← hcFace 29, face14_edges.2.2.2.2.2.2.1, face14_edges.2.2.2.2.2.2.2.1, h21]
      exact CharTwo.add_self_eq_zero _
    have hsub : Finset.univ.filter (fun e : Fin 55 => (eU e = 13 ∨ eV e = 13) ∧ x e = 1) ⊆ {33} := by
      intro e he
      rw [Finset.mem_filter] at he
      rcases (deg13_edges e).mp he.2.1 with rfl | rfl | rfl
      · rw [hx18] at he; exact absurd he.2.2 zero_ne_one
      · rw [hx29] at he; exact absurd he.2.2 zero_ne_one
      · exact Finset.mem_singleton_self 33
    have hle := Finset.card_le_card hsub
    rw [hx_deg2 13, Finset.card_singleton] at hle; omega
  have hkill14 : cFace 14 ≠ cFace 13 → cFace 14 ≠ cFace 15 → cFace 14 ≠ cFace 18 → cFace 14 ≠ cFace 21 → False := by
    intro h13 h15 h18 h21
    have hneq_one : ∀ a b : ZMod 2, a ≠ b → a + b = 1 := by decide
    have hx17 : x 17 = 1 := by
      rw [← hcFace 17, face14_edges.1, face14_edges.2.1]; exact hneq_one _ _ h15
    have hx18 : x 18 = 1 := by
      rw [← hcFace 18, face14_edges.2.2.1, face14_edges.2.2.2.1]; exact hneq_one _ _ h13.symm
    have hx28 : x 28 = 1 := by
      rw [← hcFace 28, face14_edges.2.2.2.2.1, face14_edges.2.2.2.2.2.1]; exact hneq_one _ _ h18
    have hx29 : x 29 = 1 := by
      rw [← hcFace 29, face14_edges.2.2.2.2.2.2.1, face14_edges.2.2.2.2.2.2.2.1]; exact hneq_one _ _ h21
    let Q : Finset (Fin 34) := {5, 9, 12, 13}
    have hclosed : ∀ e : Fin 55, x e = 1 → (eU e ∈ Q ↔ eV e ∈ Q) := by
      have hincQ : ∀ v ∈ Q, ∀ e : Fin 55, (eU e = v ∨ eV e = v) → x e = 1 → e ∈ ({17, 18, 28, 29} : Finset (Fin 55)) := by
        intro v hv e hinc hx1
        have hcheck : ∀ (a b : Fin 55), a ≠ b → x a = 1 → x b = 1 →
            (eU a = v ∨ eV a = v) → (eU b = v ∨ eV b = v) → e = a ∨ e = b := by
          intro a b hab hxa hxb ha hb
          let S2 : Finset (Fin 55) := Finset.univ.filter (fun e' => (eU e' = v ∨ eV e' = v) ∧ x e' = 1)
          have hsub : ({a, b} : Finset (Fin 55)) ⊆ S2 := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> simp [S2, ha, hb, hxa, hxb]
          have heq : ({a, b} : Finset (Fin 55)) = S2 :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hx_deg2 v, Finset.card_pair hab])
          have hmem : e ∈ ({a, b} : Finset (Fin 55)) := by rw [heq]; simp [S2, hinc, hx1]
          simpa using hmem
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · rcases hcheck 17 18 (by decide) hx17 hx18 (Or.inl face14_edges.2.2.2.2.2.2.2.2.1)
            (Or.inl face14_edges.2.2.2.2.2.2.2.2.2.2.1) with rfl | rfl <;> decide
        · rcases hcheck 28 29 (by decide) hx28 hx29 (Or.inl face14_edges.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (Or.inl face14_edges.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) with rfl | rfl <;> decide
        · rcases hcheck 17 28 (by decide) hx17 hx28 (Or.inr face14_edges.2.2.2.2.2.2.2.2.2.1)
            (Or.inr face14_edges.2.2.2.2.2.2.2.2.2.2.2.2.2.1) with rfl | rfl <;> decide
        · rcases hcheck 18 29 (by decide) hx18 hx29 (Or.inr face14_edges.2.2.2.2.2.2.2.2.2.2.2.1)
            (Or.inr face14_edges.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) with rfl | rfl <;> decide
      intro e hx1
      constructor
      · intro hu
        have hm := hincQ (eU e) hu e (Or.inl rfl) hx1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> decide
      · intro hv
        have hm := hincQ (eV e) hv e (Or.inr rfl) hx1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> decide
    let U : Fin 34 → ZMod 2 := fun v => if v ∈ Q then 1 else 0
    have hUconst := hx_conn U (fun e hx1 => by simp only [U, hclosed e hx1]) 5 0
    have h5 : U 5 = 1 := by decide
    have h0 : U 0 = 0 := by decide
    rw [h5, h0] at hUconst
    exact one_ne_zero hUconst
  have hcount : (A ∩ F4).card =
      (if cFace 13 = 0 then 1 else 0) + (if cFace 14 = 0 then 1 else 0) +
      (if cFace 15 = 0 then 1 else 0) + (if cFace 18 = 0 then 1 else 0) +
      (if cFace 21 = 0 then 1 else 0) := by
    have : A ∩ F4 = F4.filter (fun F => cFace F = 0) := by
      ext F; simp [A, Finset.mem_inter, Finset.mem_filter, and_comm]
    rw [this]
    simp only [F4, Finset.filter_insert, Finset.filter_singleton]
    have h13 : (13 : Fin 23) ∉ ({14, 15, 18, 21} : Finset (Fin 23)) := by decide
    have h14 : (14 : Fin 23) ∉ ({15, 18, 21} : Finset (Fin 23)) := by decide
    have h15 : (15 : Fin 23) ∉ ({18, 21} : Finset (Fin 23)) := by decide
    have h18 : (18 : Fin 23) ∉ ({21} : Finset (Fin 23)) := by decide
    rcases hc_val 13 with c13 | c13 <;> rcases hc_val 14 with c14 | c14 <;>
      rcases hc_val 15 with c15 | c15 <;> rcases hc_val 18 with c18 | c18 <;>
      rcases hc_val 21 with c21 | c21 <;>
      simp [c13, c14, c15, c18, c21, h13, h14, h15, h18]
  rcases hc_val 13 with c13 | c13 <;> rcases hc_val 14 with c14 | c14 <;>
    rcases hc_val 15 with c15 | c15 <;> rcases hc_val 18 with c18 | c18 <;>
    rcases hc_val 21 with c21 | c21
  all_goals
    simp only [c13, c14, c15, c18, c21, ↓reduceIte, one_ne_zero] at hcount
    try omega
  all_goals
    first
    | (refine hkill12 ?_ ?_ <;> (simp [c14, c15, c18]; done))
    | (refine hkill13 ?_ ?_ <;> (simp [c13, c14, c21]; done))
    | (refine hkill14 ?_ ?_ ?_ ?_ <;> (simp [c13, c14, c15, c18, c21]; done))

private theorem exists_planar_hypohamiltonian : OMA.R_arxiv_2610_21210_R1.H1 :=
  ⟨G7, isPlanar_G7, by omega, not_isHamiltonian_G7, del_isHamiltonian⟩

end Arxiv261021210H1

theorem OMA.solution : OMA.R_arxiv_2610_21210_R1.H1 :=
  Arxiv261021210H1.exists_planar_hypohamiltonian

