import OMAStatements.S_arxiv_2309_12248

namespace OMA.P_arxiv_2309_12248

open OMA.S_arxiv_2309_12248

/-! ### Bitmask helpers for fast kernel-decided subset verification on `Fin 9` -/

private def bitAt (m k : Nat) : Bool :=
  (m / 2 ^ k) % 2 == 1

private def maskFrom : ∀ {n : Nat}, (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * maskFrom (fun i => f i.succ)

private def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => m % 2 + popcount n (m / 2)

private lemma maskFrom_lt : ∀ {n : Nat} (f : Fin n → Bool), maskFrom f < 2 ^ n
  | 0, _ => by simp [maskFrom]
  | n + 1, f => by
    have ih := maskFrom_lt (fun i : Fin n => f i.succ)
    unfold maskFrom
    rw [pow_succ']
    cases f 0 <;> simp <;> omega

private lemma bitAt_maskFrom : ∀ {n : Nat} (f : Fin n → Bool) (i : Fin n),
    bitAt (maskFrom f) i.val = f i
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    refine Fin.cases ?_ ?_ i
    · unfold bitAt maskFrom
      cases f 0 <;> simp
    · intro j
      have ih := bitAt_maskFrom (fun k : Fin n => f k.succ) j
      unfold bitAt maskFrom
      rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : ((if f 0 then 1 else 0) + 2 * maskFrom fun k : Fin n => f k.succ) / 2 =
          maskFrom fun k : Fin n => f k.succ := by
        cases f 0 <;> simp <;> omega
      rw [hdiv]
      exact ih

private lemma maskFrom_inj {n : Nat} {f g : Fin n → Bool} (h : maskFrom f = maskFrom g) :
    f = g := by
  funext i
  rw [← bitAt_maskFrom f i, ← bitAt_maskFrom g i, h]

private lemma popcount_maskFrom : ∀ {n : Nat} (f : Fin n → Bool),
    popcount n (maskFrom f) = (Finset.univ.filter fun i : Fin n => f i = true).card
  | 0, _ => by simp [popcount]
  | n + 1, f => by
    have ih := popcount_maskFrom (fun i : Fin n => f i.succ)
    unfold popcount maskFrom
    have hmod : ((if f 0 then 1 else 0) + 2 * maskFrom fun i : Fin n => f i.succ) % 2 =
        if f 0 then 1 else 0 := by
      cases f 0 <;> simp <;> omega
    have hdiv : ((if f 0 then 1 else 0) + 2 * maskFrom fun i : Fin n => f i.succ) / 2 =
        maskFrom fun i : Fin n => f i.succ := by
      cases f 0 <;> simp <;> omega
    rw [hmod, hdiv, ih]
    conv_rhs => rw [Finset.card_filter, Fin.sum_univ_succ]
    rw [Finset.card_filter]

private def subMask (m vMask : Nat) : Bool :=
  (List.finRange 9).all fun i => !bitAt m i.val || bitAt vMask i.val

private def edgeCount (edges : List (Edge 9)) (m : Nat) : Nat :=
  (edges.filter fun e => bitAt m e.1.val && bitAt m e.2.val).length

private def all512 (P : Nat → Bool) : Bool :=
  (List.finRange 16).all fun a =>
    (List.finRange 32).all fun b =>
      P (32 * a.val + b.val)

private lemma all512_spec {P : Nat → Bool} (h : all512 P = true) {m : Nat} (hm : m < 512) :
    P m = true := by
  have ha : m / 32 < 16 := by omega
  have hb : m % 32 < 32 := Nat.mod_lt m (by decide)
  have h1 := List.all_eq_true.mp h ⟨m / 32, ha⟩ (List.mem_finRange _)
  have h2 := List.all_eq_true.mp h1 ⟨m % 32, hb⟩ (List.mem_finRange _)
  have heq : 32 * (m / 32) + m % 32 = m := Nat.div_add_mod m 32
  simpa [heq] using h2

private def checkCircuit (vMask : Nat) (edges : List (Edge 9)) : Bool :=
  all512 fun m =>
    !subMask m vMask || popcount 9 m < 2 || m == vMask ||
      edgeCount edges m ≤ 2 * popcount 9 m - 3

private def checkEdgesValid (vMask : Nat) (edges : List (Edge 9)) : Bool :=
  edges.all fun e => e.1.val < e.2.val && bitAt vMask e.1.val && bitAt vMask e.2.val

private lemma circuit_of_checks (verts : Finset (Fin 9)) (edges : List (Edge 9))
    (hnodup : edges.Nodup)
    (hge4 : 4 ≤ verts.card)
    (hlen : edges.length = 2 * verts.card - 2)
    (hvalid : checkEdgesValid (maskFrom fun i => decide (i ∈ verts)) edges = true)
    (hsub : checkCircuit (maskFrom fun i => decide (i ∈ verts)) edges = true) :
    Circuit (⟨verts, edges.toFinset⟩ : Graph 9) := by
  let vMask := maskFrom fun i : Fin 9 => decide (i ∈ verts)
  refine ⟨hge4, ?_, ?_, ?_⟩
  · intro e he
    have he' : e ∈ edges := List.mem_toFinset.mp he
    have h1 := List.all_eq_true.mp hvalid e he'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    have hlt : e.1 < e.2 := h1.1.1
    have h1v : e.1 ∈ verts := by
      have := h1.1.2
      rw [bitAt_maskFrom] at this
      exact of_decide_eq_true this
    have h2v : e.2 ∈ verts := by
      have := h1.2
      rw [bitAt_maskFrom] at this
      exact of_decide_eq_true this
    refine ⟨hlt, ?_⟩
    intro x hx
    simp only [endpoints, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [List.toFinset_card_of_nodup hnodup]
    exact hlen
  · intro S hSpow hS2 hSne
    have hSsub : S ⊆ verts := Finset.mem_powerset.mp hSpow
    let f : Fin 9 → Bool := fun i => decide (i ∈ S)
    let m : Nat := maskFrom f
    have hm_lt : m < 512 := by simpa using maskFrom_lt f
    have hchk := all512_spec hsub hm_lt
    have hsubm : subMask m vMask = true := by
      rw [subMask, List.all_eq_true]
      intro i _
      simp only [Bool.or_eq_true, Bool.not_eq_true', m, vMask, bitAt_maskFrom]
      by_cases hi : i ∈ S
      · right; exact decide_eq_true (hSsub hi)
      · left; exact decide_eq_false hi
    have hpop : popcount 9 m = S.card := by
      rw [popcount_maskFrom]
      have : (Finset.univ.filter fun i : Fin 9 => f i = true) = S := by
        ext i; simp [f]
      rw [this]
    have hne_mask : (m == vMask) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      apply hSne
      have hf := maskFrom_inj heq
      ext i
      have hi := congrFun hf i
      simpa [f] using hi
    have hnotlt : decide (popcount 9 m < 2) = false := by
      rw [hpop, decide_eq_false_iff_not]; omega
    dsimp only [vMask] at hsubm hne_mask
    simp only [hsubm, Bool.not_true, Bool.false_or, hnotlt, hne_mask, decide_eq_true_eq] at hchk
    rw [hpop] at hchk
    have hind : (inducedEdges (⟨verts, edges.toFinset⟩ : Graph 9) S).card = edgeCount edges m := by
      unfold inducedEdges edgeCount
      have hfilt : (edges.toFinset.filter fun e => endpoints e ⊆ S) =
          (edges.filter fun e => bitAt m e.1.val && bitAt m e.2.val).toFinset := by
        ext e
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, Bool.and_eq_true,
          m, bitAt_maskFrom, f, decide_eq_true_eq]
        constructor
        · rintro ⟨he, hsub_e⟩
          refine ⟨he, hsub_e (by simp [endpoints]), hsub_e (by simp [endpoints])⟩
        · rintro ⟨he, h1, h2⟩
          refine ⟨he, fun x hx => ?_⟩
          simp only [endpoints, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
      rw [hfilt, List.toFinset_card_of_nodup (hnodup.filter _)]
    rw [hind]
    exact hchk

/-! ### Explicit 9-vertex counterexample `G` and its decompositions -/

private def vK4_0123 : Finset (Fin 9) := {0, 1, 2, 3}
private def eK4_0123 : List (Edge 9) := [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]
private def gK4_0123 : Graph 9 := ⟨vK4_0123, eK4_0123.toFinset⟩

private def vK4_2345 : Finset (Fin 9) := {2, 3, 4, 5}
private def eK4_2345 : List (Edge 9) := [(2,3), (2,4), (2,5), (3,4), (3,5), (4,5)]
private def gK4_2345 : Graph 9 := ⟨vK4_2345, eK4_2345.toFinset⟩

private def vK4_0126 : Finset (Fin 9) := {0, 1, 2, 6}
private def eK4_0126 : List (Edge 9) := [(0,1), (0,2), (0,6), (1,2), (1,6), (2,6)]
private def gK4_0126 : Graph 9 := ⟨vK4_0126, eK4_0126.toFinset⟩

private def vK4_2678 : Finset (Fin 9) := {2, 6, 7, 8}
private def eK4_2678 : List (Edge 9) := [(2,6), (2,7), (2,8), (6,7), (6,8), (7,8)]
private def gK4_2678 : Graph 9 := ⟨vK4_2678, eK4_2678.toFinset⟩

private def vA : Finset (Fin 9) := {0, 1, 2, 3, 4, 5}
private def eA : List (Edge 9) :=
  [(0,1), (0,2), (0,3), (1,2), (1,3), (2,4), (2,5), (3,4), (3,5), (4,5)]
private def gA : Graph 9 := ⟨vA, eA.toFinset⟩

private def vB : Finset (Fin 9) := {0, 1, 2, 6, 7, 8}
private def eB : List (Edge 9) :=
  [(0,1), (0,2), (0,6), (1,2), (1,6), (2,7), (2,8), (6,7), (6,8), (7,8)]
private def gB : Graph 9 := ⟨vB, eB.toFinset⟩

private def vR1 : Finset (Fin 9) := {0, 1, 2, 3, 6, 7, 8}
private def eR1 : List (Edge 9) :=
  [(0,2), (0,3), (0,6), (1,2), (1,3), (1,6), (2,3), (2,7), (2,8), (6,7), (6,8), (7,8)]
private def gR1 : Graph 9 := ⟨vR1, eR1.toFinset⟩

private def vG : Finset (Fin 9) := Finset.univ
private def eG : List (Edge 9) :=
  [(0,2), (0,3), (0,6), (1,2), (1,3), (1,6), (2,4), (2,5), (2,7), (2,8),
   (3,4), (3,5), (4,5), (6,7), (6,8), (7,8)]
private def gG : Graph 9 := ⟨vG, eG.toFinset⟩

private lemma cK4_0123 : Circuit gK4_0123 :=
  circuit_of_checks vK4_0123 eK4_0123 (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma cK4_2345 : Circuit gK4_2345 :=
  circuit_of_checks vK4_2345 eK4_2345 (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma cK4_0126 : Circuit gK4_0126 :=
  circuit_of_checks vK4_0126 eK4_0126 (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma cK4_2678 : Circuit gK4_2678 :=
  circuit_of_checks vK4_2678 eK4_2678 (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma cA : Circuit gA :=
  circuit_of_checks vA eA (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma cB : Circuit gB :=
  circuit_of_checks vB eB (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma cR1 : Circuit gR1 :=
  circuit_of_checks vR1 eR1 (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma cG : Circuit gG :=
  circuit_of_checks vG eG (by decide) (by decide) (by decide) (by decide) (by decide)

private def decompA : Decomposition gA where
  left := gK4_0123
  right := gK4_2345
  eliminated := (2, 3)
  left_circuit := cK4_0123
  right_circuit := cK4_2345
  left_smaller := by decide
  right_smaller := by decide
  shared := by decide
  union_vertices := by decide
  resultant := by decide

private def decompB : Decomposition gB where
  left := gK4_0126
  right := gK4_2678
  eliminated := (2, 6)
  left_circuit := cK4_0126
  right_circuit := cK4_2678
  left_smaller := by decide
  right_smaller := by decide
  shared := by decide
  union_vertices := by decide
  resultant := by decide

private def decompR1 : Decomposition gR1 where
  left := gK4_0123
  right := gB
  eliminated := (0, 1)
  left_circuit := cK4_0123
  right_circuit := cB
  left_smaller := by decide
  right_smaller := by decide
  shared := by decide
  union_vertices := by decide
  resultant := by decide

private def decompG_twoSplit : Decomposition gG where
  left := gK4_2345
  right := gR1
  eliminated := (2, 3)
  left_circuit := cK4_2345
  right_circuit := cR1
  left_smaller := by decide
  right_smaller := by decide
  shared := by decide
  union_vertices := by decide
  resultant := by decide

private def decompG_threeSplit : Decomposition gG where
  left := gA
  right := gB
  eliminated := (0, 1)
  left_circuit := cA
  right_circuit := cB
  left_smaller := by decide
  right_smaller := by decide
  shared := by decide
  union_vertices := by decide
  resultant := by decide

private lemma treeA : HasCRTree gA :=
  HasCRTree.split cA decompA
    (HasCRTree.leaf cK4_0123 (by decide))
    (HasCRTree.leaf cK4_2345 (by decide))

private lemma treeB : HasCRTree gB :=
  HasCRTree.split cB decompB
    (HasCRTree.leaf cK4_0126 (by decide))
    (HasCRTree.leaf cK4_2678 (by decide))

private lemma treeR1 : HasCRTree gR1 :=
  HasCRTree.split cR1 decompR1
    (HasCRTree.leaf cK4_0123 (by decide))
    treeB

private lemma twoSplit_valid : IsTwoSplit decompG_twoSplit ∧ Completes decompG_twoSplit :=
  ⟨by unfold IsTwoSplit; decide, ⟨HasCRTree.leaf cK4_2345 (by decide), treeR1⟩⟩

private lemma threeSplit_completes : Completes decompG_threeSplit :=
  ⟨treeA, treeB⟩

private lemma threeSplit_peak : PeakVariables decompG_threeSplit = 10 := by
  decide

/-! ### Every 2-split of `gG` has peak at least 12 -/

private def checkNoBalancedCut : Bool :=
  all512 fun m =>
    popcount 9 m != 5 ||
    (List.finRange 9).all fun u =>
      (List.finRange 9).all fun v =>
        !(bitAt m u.val && bitAt m v.val && u.val < v.val) ||
        eG.any fun e =>
          (bitAt m e.1.val && !bitAt m e.2.val && e.1 != u && e.1 != v) ||
          (bitAt m e.2.val && !bitAt m e.1.val && e.2 != u && e.2 != v)

private lemma noBalancedCut_ok : checkNoBalancedCut = true := by
  decide

private lemma no_balanced_side (VL VR : Finset (Fin 9)) (u v : Fin 9)
    (huv : u < v)
    (hcard5 : VL.card = 5)
    (_hun : VL ∪ VR = vG)
    (hint : VL ∩ VR = {u, v})
    (hsep : ∀ e ∈ eG, (e.1 ∈ VL ∧ e.2 ∈ VL) ∨ (e.1 ∈ VR ∧ e.2 ∈ VR)) :
    False := by
  let f : Fin 9 → Bool := fun i => decide (i ∈ VL)
  let m : Nat := maskFrom f
  have hm_lt : m < 512 := by simpa using maskFrom_lt f
  have hpop : popcount 9 m = 5 := by
    rw [popcount_maskFrom]
    have : (Finset.univ.filter fun i : Fin 9 => f i = true) = VL := by
      ext i; simp [f]
    rw [this, hcard5]
  have huL : u ∈ VL := by
    have : u ∈ VL ∩ VR := by rw [hint]; simp
    exact (Finset.mem_inter.mp this).1
  have hvL : v ∈ VL := by
    have : v ∈ VL ∩ VR := by rw [hint]; simp
    exact (Finset.mem_inter.mp this).1
  have h1 := all512_spec noBalancedCut_ok hm_lt
  simp only [hpop, bne_self_eq_false, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 u (List.mem_finRange u)
  have h3 := List.all_eq_true.mp h2 v (List.mem_finRange v)
  have hguard : (bitAt m u.val && bitAt m v.val && decide (u.val < v.val)) = true := by
    simp only [Bool.and_eq_true, m, bitAt_maskFrom, f, decide_eq_true_eq]
    exact ⟨⟨huL, hvL⟩, huv⟩
  simp only [hguard, Bool.not_true, Bool.false_or, List.any_eq_true] at h3
  obtain ⟨e, heG, hcross⟩ := h3
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne,
    m, bitAt_maskFrom, f, decide_eq_true_eq, decide_eq_false_iff_not] at hcross
  rcases hsep e heG with ⟨h1L, h2L⟩ | ⟨h1R, h2R⟩
  · rcases hcross with ⟨⟨⟨_, h2nL⟩, _⟩, _⟩ | ⟨⟨⟨_, h1nL⟩, _⟩, _⟩
    · exact h2nL h2L
    · exact h1nL h1L
  · rcases hcross with ⟨⟨⟨h1L, _⟩, h1nu⟩, h1nv⟩ | ⟨⟨⟨h2L, _⟩, h2nu⟩, h2nv⟩
    · have hmem : e.1 ∈ VL ∩ VR := Finset.mem_inter.mpr ⟨h1L, h1R⟩
      rw [hint, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact h1nu h
      · exact h1nv h
    · have hmem : e.2 ∈ VL ∩ VR := Finset.mem_inter.mpr ⟨h2L, h2R⟩
      rw [hint, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact h2nu h
      · exact h2nv h

private lemma twoSplit_peak_ge_12 (D : Decomposition gG) (htwo : IsTwoSplit D) :
    12 ≤ PeakVariables D := by
  have hL_c := D.left_circuit
  have hR_c := D.right_circuit
  have he_mem : D.eliminated ∈ D.left.edges := (Finset.mem_inter.mp D.shared).1
  have huv : D.eliminated.1 < D.eliminated.2 := (hL_c.2.1 D.eliminated he_mem).1
  have hne_uv : D.eliminated.1 ≠ D.eliminated.2 := ne_of_lt huv
  have hinter_card : (D.left.vertices ∩ D.right.vertices).card = 2 := by
    rw [htwo, endpoints, Finset.card_pair hne_uv]
  have hunion_card : (D.left.vertices ∪ D.right.vertices).card = 9 := by
    rw [D.union_vertices]; decide
  have hsum_card : D.left.vertices.card + D.right.vertices.card = 11 := by
    have := Finset.card_union_add_card_inter D.left.vertices D.right.vertices
    omega
  have hL4 : 4 ≤ D.left.vertices.card := hL_c.1
  have hR4 : 4 ≤ D.right.vertices.card := hR_c.1
  have hsep : ∀ e ∈ eG,
      (e.1 ∈ D.left.vertices ∧ e.2 ∈ D.left.vertices) ∨
      (e.1 ∈ D.right.vertices ∧ e.2 ∈ D.right.vertices) := by
    intro e he
    have heG' : e ∈ gG.edges := List.mem_toFinset.mpr he
    rw [← D.resultant] at heG'
    have hun := Finset.mem_union.mp (Finset.mem_of_mem_erase heG')
    rcases hun with hL | hR
    · left
      have hsub := (hL_c.2.1 e hL).2
      exact ⟨hsub (by simp [endpoints]), hsub (by simp [endpoints])⟩
    · right
      have hsub := (hR_c.2.1 e hR).2
      exact ⟨hsub (by simp [endpoints]), hsub (by simp [endpoints])⟩
  have hne5_L : D.left.vertices.card ≠ 5 := by
    intro h5
    exact no_balanced_side D.left.vertices D.right.vertices D.eliminated.1 D.eliminated.2
      huv h5 D.union_vertices htwo hsep
  have hne5_R : D.right.vertices.card ≠ 5 := by
    intro h5
    exact no_balanced_side D.right.vertices D.left.vertices D.eliminated.1 D.eliminated.2
      huv h5 (by rw [Finset.union_comm]; exact D.union_vertices)
      (by rw [Finset.inter_comm]; exact htwo)
      (fun e he => (hsep e he).symm)
  have hmax7 : 7 ≤ max D.left.vertices.card D.right.vertices.card := by omega
  have hLe : D.left.edges.card = 2 * D.left.vertices.card - 2 := hL_c.2.2.1
  have hRe : D.right.edges.card = 2 * D.right.vertices.card - 2 := hR_c.2.2.1
  unfold PeakVariables
  omega

private lemma disproof_main : ¬ TwoSplitsMinimizePeak := by
  intro h
  obtain ⟨D, htwo, _, hmin⟩ := h 9 gG cG ⟨decompG_twoSplit, twoSplit_valid⟩
  have hle := hmin decompG_threeSplit threeSplit_completes
  have hge := twoSplit_peak_ge_12 D htwo
  rw [threeSplit_peak] at hle
  omega

end OMA.P_arxiv_2309_12248

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_12248.main) :=
  OMA.P_arxiv_2309_12248.disproof_main
