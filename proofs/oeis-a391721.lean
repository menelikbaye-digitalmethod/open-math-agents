import OMAStatements.S_oeis_a391721

/-!
The 33-edge witness is built from two independently searched spanning-path gadgets sharing
their endpoints 0 and 1. Separate certificates verify the spanning paths before gluing.
The two-port decomposition was motivated by an earlier witness shared by @Elenion88.
-/

open OMA.S_oeis_a391721

namespace CycleCertificate

private abbrev V := Fin 18
private abbrev Edge := V × V

private def conflict (e f : Edge) : Bool :=
  (e.1 == f.1 && e.2 != f.2) ||
  (e.1 == f.2 && e.2 != f.1) ||
  (e.2 == f.1 && e.1 != f.2) ||
  (e.2 == f.2 && e.1 != f.1)

private theorem conflict_imp (R : SimpleGraph V)
    {e f : Edge} (h : conflict e f) (he : R.Adj e.1 e.2) (hf : R.Adj f.1 f.2) :
    HasP3 R := by
  rcases e with ⟨a, b⟩
  rcases f with ⟨c, d⟩
  simp only [conflict, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with ((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩
  · exact ⟨_, _, _, h, he, hf⟩
  · exact ⟨_, _, _, h, he, hf.symm⟩
  · exact ⟨_, _, _, h, he.symm, hf⟩
  · exact ⟨_, _, _, h, he.symm, hf.symm⟩

private def isBlue (red blue : List Edge) (e : Edge) : Bool :=
  blue.contains e || blue.contains e.swap || red.any (conflict e)

private theorem isBlue_sound (R : SimpleGraph V)
    {red blue : List Edge} {e : Edge} (hr : ¬ HasP3 R)
    (hred : ∀ f ∈ red, R.Adj f.1 f.2)
    (hblue : ∀ f ∈ blue, ¬ R.Adj f.1 f.2) (h : isBlue red blue e) :
    ¬ R.Adj e.1 e.2 := by
  simp only [isBlue, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at h
  rcases h with (h | h) | ⟨f, hf, hc⟩
  · exact hblue _ h
  · exact fun he => hblue _ h (he.symm)
  · exact fun he => hr (conflict_imp R hc he (hred _ hf))

private theorem cycle_sound {n : ℕ} {G : SimpleGraph V}
    (c : Fin (n + 1) → Fin 18) (hinj : Function.Injective c)
    (he : ∀ i, G.Adj (c i) (c (i + 1))) : HasCycle (n + 1) G := by
  let f (i : ℕ) : Fin (n + 1) := ⟨i % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  refine ⟨c ∘ f, ?_, ?_⟩
  · intro i hi j hj hij
    have hf : f i = f j := hinj hij
    change i < n + 1 at hi
    change j < n + 1 at hj
    simpa [f, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg Fin.val hf
  · intro i hi
    have hsucc : f ((i + 1) % (n + 1)) = f i + 1 := by
      apply Fin.ext
      simp [f, Fin.add_def, Nat.mod_eq_of_lt hi, Nat.add_mod]
    simpa [Function.comp_def, hsucc] using he (f i)

private def vertexAt {k : ℕ} (c : List V) (i : Fin (k + 1)) : V :=
  (getElem? c i.val).getD 0

private theorem vertexAt_inj {k : ℕ} (c : List V) (hlen : c.length = k + 1)
    (hd : c.Nodup) : Function.Injective (vertexAt (k := k) c) := by
  intro i j h
  have hi : i.val < c.length := hlen.symm ▸ i.isLt
  have hj : j.val < c.length := hlen.symm ▸ j.isLt
  simp only [vertexAt, getElem?_pos c i.val hi, getElem?_pos c j.val hj, Option.getD_some] at h
  exact Fin.ext (hd.getElem_inj_iff.mp h)

private def inside (side : Bool) (v : V) : Prop :=
  if side then v.val < 2 ∨ 12 ≤ v.val else v.val < 12

private instance (side : Bool) (v : V) : Decidable (inside side v) := by
  unfold inside
  infer_instance

/-- Cyclic ordering with its initial edge (0,1) omitted. -/
private structure PathData (k : ℕ) (side : Bool) (G : SimpleGraph V) where
  atIndex : Fin (k + 1) → V
  inj : Function.Injective atIndex
  zero : atIndex 0 = 0
  one : atIndex 1 = 1
  support : ∀ i, inside side (atIndex i)
  adj : ∀ i, i ≠ 0 → G.Adj (atIndex i) (atIndex (i + 1))

private inductive Cert (k : ℕ) (side : Bool) (G : SimpleGraph V) where
  | split (e : Edge) (blue red : Cert k side G)
  | done (path : PathData k side G)

private def check {k : ℕ} {side : Bool} {G : SimpleGraph V}
    (red blue : List Edge) : Cert k side G → Bool
  | .split e b r => check red (e :: blue) b && check (e :: red) blue r
  | .done path => (List.finRange (k + 1)).all fun i =>
      i == 0 || isBlue red blue (path.atIndex i, path.atIndex (i + 1))

private theorem check_sound {k : ℕ} {side : Bool} {G R : SimpleGraph V}
    (hr : ¬ HasP3 R) (cert : Cert k side G) {red blue : List Edge}
    (hred : ∀ e ∈ red, R.Adj e.1 e.2) (hblue : ∀ e ∈ blue, ¬ R.Adj e.1 e.2)
    (h : check red blue cert) : Nonempty (PathData k side (G \ R)) := by
  induction cert generalizing red blue with
  | split e b r ihb ihr =>
    rw [check, Bool.and_eq_true] at h
    by_cases he : R.Adj e.1 e.2
    · exact ihr (by simpa using And.intro he hred) hblue h.2
    · exact ihb hred (by simpa using And.intro he hblue) h.1
  | done path =>
    rw [check, List.all_eq_true] at h
    refine ⟨⟨path.atIndex, path.inj, path.zero, path.one, path.support, ?_⟩⟩
    intro i hi
    have hb := h i (List.mem_finRange i)
    exact ⟨path.adj i hi, isBlue_sound R hr hred hblue (by simpa [hi] using hb)⟩

private def hostEdges : Finset (Sym2 V) :=
  {s(8, 9), s(2, 3), s(6, 9), s(2, 7), s(5, 6), s(6, 7), s(7, 8), s(5, 8), s(7, 10), s(5, 11), s(0, 11), s(9, 11), s(0, 8), s(3, 10), s(4, 10), s(2, 4), s(1, 3), s(1, 4), s(3, 6), s(4, 11), s(1, 12), s(13, 17), s(0, 14), s(14, 15), s(15, 16), s(16, 17), s(14, 17), s(1, 17), s(12, 16), s(13, 15), s(12, 13), s(0, 13), s(12, 14)}
private def host : SimpleGraph V := SimpleGraph.fromEdgeSet ↑hostEdges

private instance hostDecidable : DecidableRel host.Adj := by
  letI : DecidablePred (fun e : Sym2 V => e ∈ (hostEdges : Set (Sym2 V))) :=
    fun e => inferInstanceAs (Decidable (e ∈ hostEdges))
  unfold host
  infer_instance

private theorem host_size : host.edgeSet.ncard < 2 * 18 - 2 := by
  have h : host.edgeSet.ncard ≤ hostEdges.card := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard (ht := Set.toFinite _)
    rw [host, SimpleGraph.edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  exact lt_of_le_of_lt h (by decide)

private def adjacencyMasks : Array ℕ := #[26880, 135192, 152, 1094, 3078, 2368, 680, 1348, 673, 2368, 152, 561, 90114, 167937, 167937, 90112, 167936, 90114]
private def hostAdj (a b : V) : Bool := (adjacencyMasks[a.val]!).testBit b.val

private theorem hostAdj_sound : ∀ a b, hostAdj a b = true → host.Adj a b := by
  decide +kernel

private def makePath {k : ℕ} (side : Bool) (c : List V) (hlen : c.length = k + 1)
    (hd : c.Nodup) (h0 : vertexAt (k := k) c 0 = 0) (h1 : vertexAt (k := k) c 1 = 1)
    (hs : (List.finRange (k + 1)).all fun i => decide (inside side (vertexAt c i)))
    (he : (List.finRange (k + 1)).all fun i =>
      i == 0 || hostAdj (vertexAt c i) (vertexAt c (i + 1))) : PathData k side host := by
  refine ⟨vertexAt c, vertexAt_inj c hlen hd, h0, h1, ?_, ?_⟩
  · intro i
    exact of_decide_eq_true (List.all_eq_true.mp hs i (List.mem_finRange i))
  · intro i hi
    have h := List.all_eq_true.mp he i (List.mem_finRange i)
    exact hostAdj_sound _ _ (by simpa [hi] using h)

private def leftRoute0 : Cert 11 false host :=
  .done (makePath false [0, 1, 3, 2, 4, 10, 7, 6, 5, 8, 9, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute1 : Cert 11 false host :=
  .done (makePath false [0, 1, 3, 2, 4, 10, 7, 6, 9, 11, 5, 8]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute2 : Cert 11 false host :=
  .done (makePath false [0, 1, 3, 10, 4, 2, 7, 6, 9, 11, 5, 8]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute3 : Cert 11 false host :=
  .done (makePath false [0, 1, 3, 10, 4, 2, 7, 8, 5, 6, 9, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute4 : Cert 11 false host :=
  .done (makePath false [0, 1, 3, 10, 7, 2, 4, 11, 9, 6, 5, 8]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute5 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 2, 7, 10, 3, 6, 9, 11, 5, 8]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute6 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 10, 3, 2, 7, 6, 9, 11, 5, 8]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute7 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 10, 3, 2, 7, 8, 5, 6, 9, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute8 : Cert 11 false host :=
  .done (makePath false [0, 1, 3, 2, 4, 10, 7, 8, 5, 6, 9, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute9 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 2, 3, 10, 7, 8, 5, 6, 9, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute10 : Cert 11 false host :=
  .done (makePath false [0, 1, 3, 2, 7, 10, 4, 11, 9, 6, 5, 8]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute11 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 2, 3, 10, 7, 6, 9, 11, 5, 8]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute12 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 10, 7, 2, 3, 6, 9, 11, 5, 8]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute13 : Cert 11 false host :=
  .done (makePath false [0, 1, 3, 10, 4, 2, 7, 6, 5, 8, 9, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute14 : Cert 11 false host :=
  .done (makePath false [0, 1, 3, 10, 4, 2, 7, 6, 9, 8, 5, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute15 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 2, 7, 10, 3, 6, 9, 8, 5, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute16 : Cert 11 false host :=
  .done (makePath false [0, 1, 3, 10, 4, 2, 7, 6, 5, 11, 9, 8]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute17 : Cert 11 false host :=
  .done (makePath false [0, 1, 3, 10, 4, 2, 7, 8, 9, 6, 5, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute18 : Cert 11 false host :=
  .done (makePath false [0, 1, 3, 10, 7, 2, 4, 11, 5, 6, 9, 8]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute19 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 2, 7, 10, 3, 6, 5, 11, 9, 8]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute20 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 2, 7, 10, 3, 6, 5, 8, 9, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute21 : Cert 11 false host :=
  .done (makePath false [0, 1, 3, 2, 4, 10, 7, 6, 9, 8, 5, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute22 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 10, 3, 2, 7, 6, 9, 8, 5, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute23 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 2, 3, 10, 7, 6, 9, 8, 5, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute24 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 10, 7, 2, 3, 6, 9, 8, 5, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute25 : Cert 11 false host :=
  .done (makePath false [0, 1, 3, 2, 4, 10, 7, 6, 5, 11, 9, 8]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute26 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 10, 3, 2, 7, 6, 5, 11, 9, 8]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute27 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 10, 3, 2, 7, 8, 9, 6, 5, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute28 : Cert 11 false host :=
  .done (makePath false [0, 1, 3, 2, 4, 10, 7, 8, 9, 6, 5, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute29 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 2, 3, 10, 7, 8, 9, 6, 5, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute30 : Cert 11 false host :=
  .done (makePath false [0, 1, 3, 2, 7, 10, 4, 11, 5, 6, 9, 8]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute31 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 2, 3, 10, 7, 6, 5, 11, 9, 8]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute32 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 10, 7, 2, 3, 6, 5, 11, 9, 8]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute33 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 10, 3, 2, 7, 6, 5, 8, 9, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute34 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 2, 3, 10, 7, 6, 5, 8, 9, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftRoute35 : Cert 11 false host :=
  .done (makePath false [0, 1, 4, 10, 7, 2, 3, 6, 5, 8, 9, 11]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def leftBranch0 : Cert 11 false host := .split (4, 10) leftRoute3 leftRoute4
private def leftBranch1 : Cert 11 false host := .split (0, 11) leftRoute3 leftRoute4
private def leftBranch2 : Cert 11 false host := .split (6, 7) leftRoute2 leftBranch1
private def leftBranch3 : Cert 11 false host := .split (4, 10) leftBranch2 leftRoute5
private def leftBranch4 : Cert 11 false host := .split (5, 11) leftBranch3 leftBranch0
private def leftBranch5 : Cert 11 false host := .split (1, 4) leftRoute7 leftRoute3
private def leftBranch6 : Cert 11 false host := .split (1, 4) leftRoute6 leftRoute2
private def leftBranch7 : Cert 11 false host := .split (5, 11) leftBranch6 leftBranch5
private def leftBranch8 : Cert 11 false host := .split (1, 3) leftRoute10 leftRoute7
private def leftBranch9 : Cert 11 false host := .split (1, 3) leftRoute8 leftRoute9
private def leftBranch10 : Cert 11 false host := .split (2, 4) leftBranch9 leftBranch8
private def leftBranch11 : Cert 11 false host := .split (4, 10) leftBranch10 leftRoute9
private def leftBranch12 : Cert 11 false host := .split (6, 7) leftRoute11 leftRoute5
private def leftBranch13 : Cert 11 false host := .split (3, 6) leftRoute12 leftRoute10
private def leftBranch14 : Cert 11 false host := .split (1, 4) leftRoute12 leftRoute10
private def leftBranch15 : Cert 11 false host := .split (1, 3) leftRoute1 leftRoute11
private def leftBranch16 : Cert 11 false host := .split (6, 7) leftBranch15 leftBranch14
private def leftBranch17 : Cert 11 false host := .split (2, 4) leftBranch16 leftBranch13
private def leftBranch18 : Cert 11 false host := .split (4, 10) leftBranch17 leftBranch12
private def leftBranch19 : Cert 11 false host := .split (5, 11) leftBranch18 leftBranch11
private def leftBranch20 : Cert 11 false host := .split (7, 10) leftBranch19 leftBranch7
private def leftBranch21 : Cert 11 false host := .split (2, 3) leftBranch20 leftBranch4
private def leftBranch22 : Cert 11 false host := .split (0, 11) leftRoute15 leftRoute5
private def leftBranch23 : Cert 11 false host := .split (0, 11) leftRoute14 leftRoute2
private def leftBranch24 : Cert 11 false host := .split (4, 10) leftBranch23 leftBranch22
private def leftBranch25 : Cert 11 false host := .split (4, 10) leftRoute17 leftRoute18
private def leftBranch26 : Cert 11 false host := .split (0, 11) leftRoute17 leftRoute18
private def leftBranch27 : Cert 11 false host := .split (6, 7) leftRoute16 leftBranch26
private def leftBranch28 : Cert 11 false host := .split (4, 10) leftBranch27 leftRoute19
private def leftBranch29 : Cert 11 false host := .split (9, 11) leftBranch28 leftBranch25
private def leftBranch30 : Cert 11 false host := .split (6, 7) leftRoute14 leftRoute17
private def leftBranch31 : Cert 11 false host := .split (4, 10) leftBranch30 leftRoute15
private def leftBranch32 : Cert 11 false host := .split (0, 11) leftRoute20 leftRoute19
private def leftBranch33 : Cert 11 false host := .split (6, 7) leftRoute16 leftRoute18
private def leftBranch34 : Cert 11 false host := .split (6, 7) leftRoute13 leftRoute3
private def leftBranch35 : Cert 11 false host := .split (0, 11) leftBranch34 leftBranch33
private def leftBranch36 : Cert 11 false host := .split (4, 10) leftBranch35 leftBranch32
private def leftBranch37 : Cert 11 false host := .split (9, 11) leftBranch36 leftBranch31
private def leftBranch38 : Cert 11 false host := .split (5, 8) leftBranch37 leftBranch29
private def leftBranch39 : Cert 11 false host := .split (5, 6) leftBranch38 leftBranch24
private def leftBranch40 : Cert 11 false host := .split (1, 4) leftRoute22 leftRoute14
private def leftBranch41 : Cert 11 false host := .split (0, 11) leftBranch40 leftBranch6
private def leftBranch42 : Cert 11 false host := .split (0, 11) leftRoute23 leftRoute11
private def leftBranch43 : Cert 11 false host := .split (0, 11) leftRoute24 leftRoute12
private def leftBranch44 : Cert 11 false host := .split (1, 3) leftRoute21 leftRoute23
private def leftBranch45 : Cert 11 false host := .split (0, 11) leftBranch44 leftBranch15
private def leftBranch46 : Cert 11 false host := .split (2, 4) leftBranch45 leftBranch43
private def leftBranch47 : Cert 11 false host := .split (4, 10) leftBranch46 leftBranch42
private def leftBranch48 : Cert 11 false host := .split (7, 10) leftBranch47 leftBranch41
private def leftBranch49 : Cert 11 false host := .split (1, 4) leftRoute27 leftRoute17
private def leftBranch50 : Cert 11 false host := .split (1, 4) leftRoute26 leftRoute16
private def leftBranch51 : Cert 11 false host := .split (9, 11) leftBranch50 leftBranch49
private def leftBranch52 : Cert 11 false host := .split (1, 3) leftRoute30 leftRoute27
private def leftBranch53 : Cert 11 false host := .split (1, 3) leftRoute28 leftRoute29
private def leftBranch54 : Cert 11 false host := .split (2, 4) leftBranch53 leftBranch52
private def leftBranch55 : Cert 11 false host := .split (4, 10) leftBranch54 leftRoute29
private def leftBranch56 : Cert 11 false host := .split (6, 7) leftRoute31 leftRoute19
private def leftBranch57 : Cert 11 false host := .split (3, 6) leftRoute32 leftRoute30
private def leftBranch58 : Cert 11 false host := .split (1, 4) leftRoute32 leftRoute30
private def leftBranch59 : Cert 11 false host := .split (1, 3) leftRoute25 leftRoute31
private def leftBranch60 : Cert 11 false host := .split (6, 7) leftBranch59 leftBranch58
private def leftBranch61 : Cert 11 false host := .split (2, 4) leftBranch60 leftBranch57
private def leftBranch62 : Cert 11 false host := .split (4, 10) leftBranch61 leftBranch56
private def leftBranch63 : Cert 11 false host := .split (9, 11) leftBranch62 leftBranch55
private def leftBranch64 : Cert 11 false host := .split (7, 10) leftBranch63 leftBranch51
private def leftBranch65 : Cert 11 false host := .split (1, 4) leftRoute33 leftRoute13
private def leftBranch66 : Cert 11 false host := .split (0, 11) leftBranch65 leftBranch50
private def leftBranch67 : Cert 11 false host := .split (9, 11) leftBranch66 leftBranch40
private def leftBranch68 : Cert 11 false host := .split (6, 7) leftRoute23 leftRoute29
private def leftBranch69 : Cert 11 false host := .split (3, 6) leftRoute24 leftRoute22
private def leftBranch70 : Cert 11 false host := .split (6, 7) leftBranch44 leftBranch53
private def leftBranch71 : Cert 11 false host := .split (2, 4) leftBranch70 leftBranch69
private def leftBranch72 : Cert 11 false host := .split (4, 10) leftBranch71 leftBranch68
private def leftBranch73 : Cert 11 false host := .split (6, 7) leftRoute34 leftRoute9
private def leftBranch74 : Cert 11 false host := .split (0, 11) leftBranch73 leftBranch56
private def leftBranch75 : Cert 11 false host := .split (3, 6) leftRoute35 leftRoute33
private def leftBranch76 : Cert 11 false host := .split (0, 11) leftBranch75 leftBranch57
private def leftBranch77 : Cert 11 false host := .split (1, 3) leftRoute30 leftRoute19
private def leftBranch78 : Cert 11 false host := .split (6, 7) leftBranch59 leftBranch77
private def leftBranch79 : Cert 11 false host := .split (1, 3) leftRoute0 leftRoute34
private def leftBranch80 : Cert 11 false host := .split (6, 7) leftBranch79 leftBranch9
private def leftBranch81 : Cert 11 false host := .split (0, 11) leftBranch80 leftBranch78
private def leftBranch82 : Cert 11 false host := .split (2, 4) leftBranch81 leftBranch76
private def leftBranch83 : Cert 11 false host := .split (4, 10) leftBranch82 leftBranch74
private def leftBranch84 : Cert 11 false host := .split (9, 11) leftBranch83 leftBranch72
private def leftBranch85 : Cert 11 false host := .split (7, 10) leftBranch84 leftBranch67
private def leftBranch86 : Cert 11 false host := .split (5, 8) leftBranch85 leftBranch64
private def leftBranch87 : Cert 11 false host := .split (5, 6) leftBranch86 leftBranch48
private def leftBranch88 : Cert 11 false host := .split (2, 3) leftBranch87 leftBranch39
private def leftBranch89 : Cert 11 false host := .split (8, 9) leftBranch88 leftBranch21
private theorem leftChecked : check [] [] leftBranch89 := by decide +kernel
private theorem leftPath {R : SimpleGraph V} (h : ¬ HasP3 R) :
    Nonempty (PathData 11 false (host \ R)) :=
  check_sound h leftBranch89 (by simp) (by simp) leftChecked
private def rightRoute0 : Cert 7 true host :=
  .done (makePath true [0, 1, 12, 13, 15, 16, 17, 14]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def rightRoute1 : Cert 7 true host :=
  .done (makePath true [0, 1, 12, 16, 17, 13, 15, 14]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def rightRoute2 : Cert 7 true host :=
  .done (makePath true [0, 1, 17, 16, 12, 13, 15, 14]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def rightRoute3 : Cert 7 true host :=
  .done (makePath true [0, 1, 17, 16, 12, 14, 15, 13]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def rightRoute4 : Cert 7 true host :=
  .done (makePath true [0, 1, 12, 16, 17, 14, 15, 13]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def rightRoute5 : Cert 7 true host :=
  .done (makePath true [0, 1, 12, 16, 15, 13, 17, 14]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def rightRoute6 : Cert 7 true host :=
  .done (makePath true [0, 1, 17, 14, 15, 16, 12, 13]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def rightRoute7 : Cert 7 true host :=
  .done (makePath true [0, 1, 17, 13, 15, 16, 12, 14]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def rightRoute8 : Cert 7 true host :=
  .done (makePath true [0, 1, 17, 14, 12, 16, 15, 13]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def rightRoute9 : Cert 7 true host :=
  .done (makePath true [0, 1, 12, 16, 15, 14, 17, 13]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def rightRoute10 : Cert 7 true host :=
  .done (makePath true [0, 1, 12, 13, 17, 16, 15, 14]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def rightRoute11 : Cert 7 true host :=
  .done (makePath true [0, 1, 17, 16, 15, 14, 12, 13]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def rightRoute12 : Cert 7 true host :=
  .done (makePath true [0, 1, 12, 14, 15, 16, 17, 13]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def rightRoute13 : Cert 7 true host :=
  .done (makePath true [0, 1, 17, 16, 15, 13, 12, 14]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def rightRoute14 : Cert 7 true host :=
  .done (makePath true [0, 1, 12, 14, 17, 16, 15, 13]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
private def rightBranch0 : Cert 7 true host := .split (0, 14) rightRoute2 rightRoute3
private def rightBranch1 : Cert 7 true host := .split (13, 17) rightRoute1 rightRoute4
private def rightBranch2 : Cert 7 true host := .split (0, 14) rightBranch1 rightRoute4
private def rightBranch3 : Cert 7 true host := .split (1, 12) rightBranch2 rightBranch0
private def rightBranch4 : Cert 7 true host := .split (0, 14) rightRoute7 rightRoute8
private def rightBranch5 : Cert 7 true host := .split (0, 14) rightRoute5 rightRoute9
private def rightBranch6 : Cert 7 true host := .split (1, 12) rightBranch5 rightBranch4
private def rightBranch7 : Cert 7 true host := .split (13, 15) rightBranch6 rightRoute6
private def rightBranch8 : Cert 7 true host := .split (0, 14) rightRoute10 rightRoute12
private def rightBranch9 : Cert 7 true host := .split (1, 12) rightBranch8 rightRoute11
private def rightBranch10 : Cert 7 true host := .split (0, 14) rightRoute13 rightRoute8
private def rightBranch11 : Cert 7 true host := .split (12, 13) rightRoute10 rightRoute12
private def rightBranch12 : Cert 7 true host := .split (12, 13) rightRoute0 rightRoute14
private def rightBranch13 : Cert 7 true host := .split (14, 17) rightBranch12 rightBranch11
private def rightBranch14 : Cert 7 true host := .split (0, 14) rightBranch13 rightRoute14
private def rightBranch15 : Cert 7 true host := .split (1, 12) rightBranch14 rightBranch10
private def rightBranch16 : Cert 7 true host := .split (13, 15) rightBranch15 rightBranch9
private def rightBranch17 : Cert 7 true host := .split (16, 17) rightBranch16 rightBranch7
private def rightBranch18 : Cert 7 true host := .split (15, 16) rightBranch17 rightBranch3
private theorem rightChecked : check [] [] rightBranch18 := by decide +kernel
private theorem rightPath {R : SimpleGraph V} (h : ¬ HasP3 R) :
    Nonempty (PathData 7 true (host \ R)) :=
  check_sound h rightBranch18 (by simp) (by simp) rightChecked

private def leftIndex (i : Fin 18) : Fin 12 :=
  ⟨(12 - i.val) % 12, Nat.mod_lt _ (by decide)⟩

private def rightIndex (i : Fin 18) : Fin 8 :=
  ⟨(i.val - 10) % 8, Nat.mod_lt _ (by decide)⟩

private theorem left_index_inj : ∀ (i j : Fin 18), i.val < 12 → j.val < 12 →
    leftIndex i = leftIndex j → i = j := by decide +kernel

private theorem right_index_inj : ∀ (i j : Fin 18), 12 ≤ i.val → 12 ≤ j.val →
    rightIndex i = rightIndex j → i = j := by decide +kernel

private theorem right_internal : ∀ i : Fin 18, 12 ≤ i.val →
    rightIndex i ≠ 0 ∧ rightIndex i ≠ 1 := by decide +kernel

private theorem left_step : ∀ i : Fin 18, i.val < 11 →
    (i + 1).val < 12 ∧ leftIndex (i + 1) ≠ 0 ∧ leftIndex (i + 1) + 1 = leftIndex i := by
  decide +kernel

private theorem right_step : ∀ i : Fin 18, 12 ≤ i.val → i.val < 17 →
    12 ≤ (i + 1).val ∧ rightIndex i + 1 = rightIndex (i + 1) := by
  decide +kernel

private def glue {G : SimpleGraph V} (a : PathData 11 false G) (b : PathData 7 true G)
    (i : Fin 18) : V :=
  if i.val < 12 then a.atIndex (leftIndex i) else b.atIndex (rightIndex i)

private theorem opposite_disjoint {G : SimpleGraph V} (a : PathData 11 false G)
    (b : PathData 7 true G) {i j : Fin 18} (hj : 12 ≤ j.val) :
    a.atIndex (leftIndex i) ≠ b.atIndex (rightIndex j) := by
  intro h
  have ha : (a.atIndex (leftIndex i)).val < 12 := a.support _
  have hb : (b.atIndex (rightIndex j)).val < 2 ∨ 12 ≤ (b.atIndex (rightIndex j)).val :=
    b.support _
  have hab : (b.atIndex (rightIndex j)).val < 2 := by
    rw [h] at ha
    omega
  have hb01 : b.atIndex (rightIndex j) = 0 ∨ b.atIndex (rightIndex j) = 1 := by
    have hv : (b.atIndex (rightIndex j)).val = 0 ∨ (b.atIndex (rightIndex j)).val = 1 := by
      omega
    exact hv.imp Fin.ext Fin.ext
  have hj0 := right_internal j hj
  exact hb01.elim (fun q => hj0.1 (b.inj (q.trans b.zero.symm)))
    (fun q => hj0.2 (b.inj (q.trans b.one.symm)))

private theorem glue_inj {G : SimpleGraph V} (a : PathData 11 false G) (b : PathData 7 true G) :
    Function.Injective (glue a b) := by
  intro i j h
  by_cases hi : i.val < 12 <;> by_cases hj : j.val < 12
  · exact left_index_inj i j hi hj (a.inj (by simpa [glue, hi, hj] using h))
  · exact False.elim (opposite_disjoint a b (i := i) (j := j) (by omega) (by simpa [glue, hi, hj] using h))
  · exact False.elim (opposite_disjoint a b (i := j) (j := i) (by omega) (by simpa [glue, hi, hj] using h.symm))
  · exact right_index_inj i j (by omega) (by omega) (b.inj (by simpa [glue, hi, hj] using h))

private theorem glue_adj {G : SimpleGraph V} (a : PathData 11 false G) (b : PathData 7 true G)
    (i : Fin 18) : G.Adj (glue a b i) (glue a b (i + 1)) := by
  by_cases hi : i.val < 11
  · obtain ⟨hs, hn, he⟩ := left_step i hi
    have hi' : i.val < 12 := by omega
    simpa [glue, hi', hs, he] using (a.adj _ hn).symm
  by_cases h11 : i = 11
  · subst i
    change G.Adj (a.atIndex 1) (b.atIndex 2)
    rw [a.one, ← b.one]
    exact b.adj 1 (by decide)
  by_cases h17 : i = 17
  · subst i
    change G.Adj (b.atIndex 7) (a.atIndex 0)
    rw [a.zero, ← b.zero]
    exact b.adj 7 (by decide)
  have h11' : i.val ≠ 11 := fun h => h11 (Fin.ext h)
  have h17' : i.val ≠ 17 := fun h => h17 (Fin.ext h)
  have h12 : 12 ≤ i.val := by omega
  have h17lt : i.val < 17 := by omega
  obtain ⟨hs, he⟩ := right_step i h12 h17lt
  have hnot : ¬ i.val < 12 := by omega
  have hsnot : ¬ (i + 1).val < 12 := by omega
  simpa [glue, hnot, hsnot, he] using b.adj _ (right_internal i h12).1

private theorem host_arrows : Arrows host 18 := by
  intro R _
  by_cases hr : HasP3 R
  · exact Or.inl hr
  · obtain ⟨a⟩ := leftPath hr
    obtain ⟨b⟩ := rightPath hr
    exact Or.inr (cycle_sound (glue a b) (glue_inj a b) (glue_adj a b))

private theorem ramsey_eq_of_arrows {n : ℕ} {G : SimpleGraph (Fin n)} (h : Arrows G n) :
    ramsey n = n := by
  have htop : n ∈ {N : ℕ | Arrows (⊤ : SimpleGraph (Fin N)) n} := by
    intro R _
    rcases h (R ⊓ G) inf_le_right with hred | hcycle
    · obtain ⟨v, a, b, hab, hva, hvb⟩ := hred
      exact Or.inl ⟨v, a, b, hab, hva.1, hvb.1⟩
    · refine Or.inr ?_
      obtain ⟨f, hf, hcycle⟩ := hcycle
      refine ⟨f, hf, fun i hi => ?_⟩
      have he := hcycle i hi
      exact ⟨he.1.ne, fun hr => he.2 ⟨hr, he.1⟩⟩
  apply le_antisymm (Nat.sInf_le htop)
  apply le_csInf ⟨n, htop⟩
  intro m hm
  have hc : HasCycle n ((⊤ : SimpleGraph (Fin m)) \ ⊥) := by
    rcases hm (⊥ : SimpleGraph (Fin m)) bot_le with hred | hc
    · obtain ⟨_, _, _, _, h, _⟩ := hred
      exact False.elim (SimpleGraph.bot_adj _ _ |>.mp h)
    · exact hc
  obtain ⟨f, hf, _⟩ := hc
  simpa using Fintype.card_le_of_injective (fun i : Fin n => f i.val)
    (fun i j hij => Fin.ext (hf i.isLt j.isLt hij))

private theorem ramsey_size_le {n : ℕ} {G : SimpleGraph (Fin n)} (h : Arrows G n) :
    a n ≤ G.edgeSet.ncard := by
  unfold a
  rw [ramsey_eq_of_arrows h]
  exact Nat.sInf_le ⟨G, rfl, h⟩

end CycleCertificate

open CycleCertificate in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a391721.main) := by
  intro h
  exact (not_lt_of_ge (h 18 (by decide) ▸ ramsey_size_le host_arrows)) host_size
