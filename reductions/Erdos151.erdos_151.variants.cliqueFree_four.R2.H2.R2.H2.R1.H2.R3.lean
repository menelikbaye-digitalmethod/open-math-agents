import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1

/-!
Credit: @shawnveltman. This reduction uses the checked order-65 rank argument,
with the corrected outside-edge contribution, and isolates the independent
maximum-degree-eight coloring theorem and the 60-vertex Ramsey witness.
It leaves the four orders 61 through 64 at H(n)=13 and the H(n)>=14 branch open.
The H1 and H2 statements have complete separately checked proofs prepared;
this reduction itself assumes them explicitly.
Structural link lemmas adapt the star extension of @SanskarX10 and the
near-bipartite orientation argument of @FelixDou. The inherited rank and
neighborhood machinery retains the credits in the included proof below.
-/


/-! Local-helper packaging of the checked threshold-thirteen large-order proof.
Adapted from @Exten298 PR46596; Bikov certificate due to SanskarX10 with compact
witness verification from PR62717. Core and outsider estimates retain credits
to divmxnd0x, tameraktasTU, and the cited parent contributors. -/

open Finset SimpleGraph
open scoped BigOperators Classical

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem Erdos151.cover_relabel_inverse_closed :
  let h_FullNeighborhood_Threshold13Support_onCycle (i : Fin 5) : (Fin 7) :=
    Fin.castLE (show 5 ≤ 7 by decide) i

  let h_FullNeighborhood_Threshold13Support_coverRelabel (r : Fin 5) (b : Bool) (x : (Fin 7)) : (Fin 7) :=
    if h : x.val < 5 then
      let m : Fin 5 := ⟨x.val, h⟩
      h_FullNeighborhood_Threshold13Support_onCycle (if b then r - m else r + m)
    else x

  let h_FullNeighborhood_Threshold13Support_coverInverse (r : Fin 5) (b : Bool) : Fin 5 :=
    if b then r else 0 - r

  (∀ (r : Fin 5) (b : Bool) (x : (Fin 7)),
         h_FullNeighborhood_Threshold13Support_coverRelabel (h_FullNeighborhood_Threshold13Support_coverInverse r b) b (h_FullNeighborhood_Threshold13Support_coverRelabel r b x) = x) ∧
      (∀ (r : Fin 5) (b : Bool) (x : (Fin 7)),
         h_FullNeighborhood_Threshold13Support_coverRelabel r b (h_FullNeighborhood_Threshold13Support_coverRelabel (h_FullNeighborhood_Threshold13Support_coverInverse r b) b x) = x) := by
  decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem Erdos151.cover_cycle_facts_closed :
  let h_FullNeighborhood_Threshold13Support_onCycle (i : Fin 5) : (Fin 7) :=
    Fin.castLE (show 5 ≤ 7 by decide) i

  let h_FullNeighborhood_Threshold13Support_cycleEdges : List ((Fin 7) × (Fin 7)) :=
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

  let h_FullNeighborhood_Threshold13Support_CoverStep (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1

  (∀ m : Fin 5, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) ∧
      (∀ m : Fin 5, (h_FullNeighborhood_Threshold13Support_onCycle m, h_FullNeighborhood_Threshold13Support_onCycle (m + 1)) ∈ h_FullNeighborhood_Threshold13Support_cycleEdges) ∧
      (∀ m n : Fin 5, m ≠ n → ¬ h_FullNeighborhood_Threshold13Support_CoverStep m n →
         ∃ z : Fin 5, h_FullNeighborhood_Threshold13Support_CoverStep m z ∧ h_FullNeighborhood_Threshold13Support_CoverStep n z) := by
  decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem Erdos151.cover_pattern_certificate_closed :
  let h_FullNeighborhood_Threshold13Support_onCycle (i : Fin 5) : (Fin 7) :=
    Fin.castLE (show 5 ≤ 7 by decide) i

  let h_FullNeighborhood_Threshold13Support_cycleEdges : List ((Fin 7) × (Fin 7)) :=
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

  let h_FullNeighborhood_Threshold13Support_templateEdges (t : Fin 3) : List ((Fin 7) × (Fin 7)) :=
    h_FullNeighborhood_Threshold13Support_cycleEdges ++
      (match t.val with
        | 0 => [(5, 0), (5, 2), (6, 0), (6, 2)]
        | 1 => [(5, 0), (5, 2), (6, 1), (6, 3), (5, 6)]
        | _ => [(5, 0), (5, 2), (6, 2), (6, 4)])

  let h_FullNeighborhood_Threshold13Support_TemplateAdj (t : Fin 3) (x y : (Fin 7)) : Prop :=
    (x, y) ∈ h_FullNeighborhood_Threshold13Support_templateEdges t ∨ (y, x) ∈ h_FullNeighborhood_Threshold13Support_templateEdges t

  let h_FullNeighborhood_Threshold13Support_CoverStep (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1

  let h_FullNeighborhood_Threshold13Support_CoverDisjoint (i j k l : Fin 5) : Prop :=
    i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l

  let h_FullNeighborhood_Threshold13Support_coverPattern (i j k l : Fin 5) : List ((Fin 7) × (Fin 7)) :=
    h_FullNeighborhood_Threshold13Support_cycleEdges ++
      ([(5, h_FullNeighborhood_Threshold13Support_onCycle i), (5, h_FullNeighborhood_Threshold13Support_onCycle j), (6, h_FullNeighborhood_Threshold13Support_onCycle k), (6, h_FullNeighborhood_Threshold13Support_onCycle l)] ++
        (if h_FullNeighborhood_Threshold13Support_CoverDisjoint i j k l then [(5, 6)] else []))

  let h_FullNeighborhood_Threshold13Support_coverRelabel (r : Fin 5) (b : Bool) (x : (Fin 7)) : (Fin 7) :=
    if h : x.val < 5 then
      let m : Fin 5 := ⟨x.val, h⟩
      h_FullNeighborhood_Threshold13Support_onCycle (if b then r - m else r + m)
    else x

  letI (t : Fin 3) (x y : (Fin 7)) : Decidable (h_FullNeighborhood_Threshold13Support_TemplateAdj t x y) := by
    unfold h_FullNeighborhood_Threshold13Support_TemplateAdj
    infer_instance

  ∀ i j k l : Fin 5, i ≠ j → k ≠ l → ¬ h_FullNeighborhood_Threshold13Support_CoverStep i j → ¬ h_FullNeighborhood_Threshold13Support_CoverStep k l →
        ∃ (r : Fin 5) (b : Bool) (t : Fin 3),
          (h_FullNeighborhood_Threshold13Support_coverPattern i j k l).all (fun e =>
            decide (h_FullNeighborhood_Threshold13Support_TemplateAdj t (h_FullNeighborhood_Threshold13Support_coverRelabel r b e.1) (h_FullNeighborhood_Threshold13Support_coverRelabel r b e.2))) = true := by
  decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem Erdos151.template_certificate_closed :
  let h_FullNeighborhood_Threshold13Support_cycleEdges : List ((Fin 7) × (Fin 7)) :=
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

  let h_FullNeighborhood_Threshold13Support_templateEdges (t : Fin 3) : List ((Fin 7) × (Fin 7)) :=
    h_FullNeighborhood_Threshold13Support_cycleEdges ++
      (match t.val with
        | 0 => [(5, 0), (5, 2), (6, 0), (6, 2)]
        | 1 => [(5, 0), (5, 2), (6, 1), (6, 3), (5, 6)]
        | _ => [(5, 0), (5, 2), (6, 2), (6, 4)])

  let h_FullNeighborhood_Threshold13Support_ColoredEdge := ((Fin 7) × (Fin 7)) × Bool

  let h_FullNeighborhood_Threshold13Support_edgeAssignments (es : List ((Fin 7) × (Fin 7))) : List (List h_FullNeighborhood_Threshold13Support_ColoredEdge) :=
    es.foldr (fun e cs => cs.map (fun c => (e, false) :: c) ++ cs.map (fun c => (e, true) :: c)) [[]]

  let h_FullNeighborhood_Threshold13Support_vertexBit (ds : List Bool) (x : (Fin 7)) : Bool :=
    (ds[x.val]?).getD false

  let h_FullNeighborhood_Threshold13Support_edgeOK (ds : List Bool) (p : h_FullNeighborhood_Threshold13Support_ColoredEdge) : Bool :=
    !((h_FullNeighborhood_Threshold13Support_vertexBit ds p.1.1 == p.2) && (h_FullNeighborhood_Threshold13Support_vertexBit ds p.1.2 == p.2))

  let h_FullNeighborhood_Threshold13Support_checkedWitness (n : Nat) : List Bool :=
    List.ofFn (fun i : Fin 7 => n.testBit i.val)

  let h_FullNeighborhood_Threshold13Support_verifyWitnesses (cs : List (List h_FullNeighborhood_Threshold13Support_ColoredEdge)) : List Nat → Bool :=
    cs.foldr (fun c rec ws => match ws with
      | [] => false
      | n :: ns => c.all (h_FullNeighborhood_Threshold13Support_edgeOK (h_FullNeighborhood_Threshold13Support_checkedWitness n)) && rec ns) (fun ws => ws.isEmpty)

  let h_FullNeighborhood_Threshold13Support_templateWitnesses (t : Fin 3) : List Nat :=
    match t.val with
    | 0 => [13, 13, 13, 13, 13, 11, 13, 11, 13, 13, 13, 13, 13, 11, 13, 11, 13, 13, 13, 13, 13, 11, 13, 11,
        13, 13, 13, 13, 13, 11, 13, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 21, 21, 21, 21, 21, 11, 21, 11, 21, 21, 21, 21, 21, 11, 21,
        11, 106, 43, 54, 42, 75, 11, 106, 11, 86, 106, 22, 22, 74, 11, 22, 10, 5, 5, 5, 5, 5, 3, 5, 3,
        5, 5, 5, 5, 5, 3, 5, 3, 5, 5, 5, 5, 5, 3, 5, 3, 5, 5, 5, 5, 5, 3, 5, 2, 13, 13, 13, 13, 13, 9,
        13, 9, 13, 13, 13, 13, 13, 9, 13, 9, 13, 13, 13, 13, 13, 9, 13, 9, 13, 13, 13, 13, 13, 9, 13,
        9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
        5, 21, 21, 21, 21, 21, 9, 21, 9, 21, 21, 21, 21, 21, 9, 21, 9, 105, 41, 106, 41, 73, 9, 106, 9,
        106, 106, 106, 42, 73, 9, 74, 9, 5, 5, 5, 5, 5, 1, 5, 1, 5, 5, 5, 5, 5, 1, 5, 1, 5, 5, 5, 5, 5,
        1, 5, 1, 5, 5, 5, 5, 5, 1, 5, 1, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
        13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 12, 13, 13, 12, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 5, 5, 4, 4, 21, 21, 21, 21, 21, 21,
        21, 21, 21, 21, 20, 20, 21, 21, 20, 18, 106, 106, 52, 42, 106, 106, 106, 42, 84, 106, 20, 20,
        74, 74, 20, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
        4, 4, 5, 5, 4, 2, 13, 13, 13, 13, 13, 9, 13, 9, 13, 13, 13, 13, 13, 9, 13, 9, 13, 13, 13, 13,
        13, 9, 13, 9, 13, 13, 12, 12, 13, 9, 12, 8, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
        5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 5, 5, 4, 4, 21, 21, 21, 21, 21, 9, 21, 9, 21, 21, 20, 20, 21,
        9, 20, 9, 104, 41, 52, 40, 73, 9, 104, 9, 84, 104, 20, 20, 72, 9, 20, 8, 5, 5, 5, 5, 5, 1, 5,
        1, 5, 5, 5, 5, 5, 1, 5, 1, 5, 5, 5, 5, 5, 1, 5, 1, 5, 5, 4, 4, 5, 1, 4, 0]
    | 1 => [43, 15, 43, 15, 43, 13, 43, 13, 43, 11, 43, 11, 43, 11, 43, 11, 58, 15, 54, 15, 58, 13, 54, 13,
        58, 11, 58, 11, 58, 11, 58, 11, 42, 15, 42, 15, 42, 13, 42, 13, 42, 11, 42, 11, 42, 11, 42, 11,
        42, 14, 42, 14, 42, 13, 42, 13, 42, 10, 42, 10, 42, 10, 42, 10, 43, 15, 39, 7, 43, 13, 37, 5,
        43, 11, 43, 7, 43, 11, 43, 5, 69, 15, 54, 7, 69, 13, 54, 5, 69, 11, 69, 7, 69, 11, 69, 5, 42,
        15, 38, 7, 42, 13, 37, 5, 42, 11, 42, 7, 42, 11, 42, 5, 42, 14, 38, 6, 42, 13, 38, 5, 42, 10,
        42, 6, 42, 10, 42, 5, 43, 43, 43, 23, 43, 43, 43, 21, 43, 11, 43, 11, 43, 11, 43, 11, 58, 58,
        50, 22, 58, 58, 50, 21, 58, 11, 50, 11, 58, 11, 50, 11, 42, 42, 42, 42, 42, 42, 42, 42, 42, 11,
        42, 11, 42, 11, 42, 11, 42, 42, 42, 22, 42, 42, 42, 22, 42, 10, 42, 10, 42, 10, 42, 10, 43, 43,
        35, 7, 43, 43, 35, 5, 43, 11, 35, 3, 43, 11, 35, 3, 69, 69, 50, 7, 69, 69, 50, 5, 67, 11, 50,
        3, 69, 11, 50, 3, 42, 42, 34, 7, 42, 42, 34, 5, 42, 11, 34, 3, 42, 11, 34, 3, 42, 42, 34, 6,
        42, 42, 34, 5, 42, 10, 34, 2, 42, 10, 34, 2, 43, 43, 43, 43, 41, 13, 41, 13, 43, 11, 43, 11,
        41, 9, 41, 9, 58, 58, 58, 58, 58, 13, 58, 13, 58, 11, 58, 11, 58, 9, 58, 9, 42, 42, 42, 42, 41,
        13, 41, 13, 42, 11, 42, 11, 41, 9, 41, 9, 42, 42, 42, 42, 42, 13, 42, 13, 42, 10, 42, 10, 42,
        9, 42, 9, 43, 43, 43, 43, 41, 13, 37, 5, 43, 11, 43, 11, 41, 9, 41, 5, 69, 69, 69, 69, 69, 13,
        69, 5, 69, 11, 69, 11, 69, 9, 69, 5, 42, 42, 42, 42, 41, 13, 37, 5, 42, 11, 42, 11, 41, 9, 41,
        5, 42, 42, 42, 42, 42, 13, 42, 5, 42, 10, 42, 10, 42, 9, 42, 5, 43, 43, 43, 43, 41, 41, 41, 21,
        43, 11, 43, 11, 41, 9, 41, 9, 58, 58, 50, 50, 58, 58, 50, 21, 58, 11, 50, 11, 58, 9, 50, 9, 42,
        42, 42, 42, 41, 41, 41, 41, 42, 11, 42, 11, 41, 9, 41, 9, 42, 42, 42, 42, 42, 42, 42, 42, 42,
        10, 42, 10, 42, 9, 42, 9, 43, 43, 35, 35, 41, 41, 33, 5, 43, 11, 35, 3, 41, 9, 33, 1, 69, 69,
        50, 50, 69, 69, 50, 5, 65, 11, 50, 3, 65, 9, 50, 1, 42, 42, 34, 34, 41, 41, 33, 5, 42, 11, 34,
        3, 41, 9, 33, 1, 42, 42, 34, 34, 42, 42, 34, 5, 42, 10, 34, 2, 42, 9, 34, 1, 58, 58, 54, 54,
        45, 13, 45, 13, 58, 58, 58, 58, 58, 13, 58, 13, 58, 30, 54, 22, 58, 13, 52, 13, 58, 26, 58, 22,
        58, 13, 58, 13, 42, 42, 42, 42, 42, 13, 42, 13, 42, 42, 42, 42, 42, 13, 42, 13, 42, 14, 42, 14,
        42, 12, 42, 12, 42, 10, 42, 10, 42, 10, 42, 10, 69, 69, 54, 54, 45, 13, 37, 5, 69, 69, 69, 69,
        69, 13, 69, 5, 69, 69, 54, 22, 69, 13, 52, 5, 69, 69, 69, 22, 69, 13, 69, 5, 42, 42, 38, 38,
        42, 13, 36, 5, 42, 42, 42, 42, 42, 13, 42, 5, 42, 14, 38, 6, 42, 12, 36, 4, 42, 10, 42, 6, 42,
        10, 42, 4, 58, 58, 50, 50, 58, 58, 50, 21, 58, 58, 50, 50, 58, 58, 50, 21, 58, 58, 50, 22, 58,
        58, 50, 20, 58, 26, 50, 18, 58, 26, 50, 18, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42,
        42, 42, 42, 42, 42, 42, 22, 42, 42, 42, 20, 42, 10, 42, 10, 42, 10, 42, 10, 69, 69, 50, 50, 69,
        69, 37, 5, 69, 69, 50, 50, 69, 69, 50, 5, 69, 69, 50, 22, 69, 69, 50, 5, 69, 69, 50, 18, 69,
        69, 50, 5, 42, 42, 34, 34, 42, 42, 34, 5, 42, 42, 34, 34, 42, 42, 34, 5, 42, 42, 34, 6, 42, 42,
        34, 4, 42, 10, 34, 2, 42, 10, 34, 2, 58, 58, 58, 58, 41, 13, 41, 13, 58, 58, 58, 58, 41, 9, 41,
        9, 58, 58, 58, 58, 56, 13, 52, 13, 58, 26, 58, 26, 56, 9, 56, 9, 42, 42, 42, 42, 40, 13, 40,
        13, 42, 42, 42, 42, 40, 9, 40, 9, 42, 42, 42, 42, 40, 12, 40, 12, 42, 10, 42, 10, 40, 8, 40, 8,
        69, 69, 69, 69, 41, 13, 37, 5, 69, 69, 69, 69, 41, 9, 41, 5, 69, 69, 69, 69, 69, 13, 52, 5, 69,
        69, 69, 69, 69, 9, 69, 5, 42, 42, 42, 42, 40, 13, 36, 5, 42, 42, 42, 42, 40, 9, 40, 5, 42, 42,
        42, 42, 40, 12, 36, 4, 42, 10, 42, 10, 40, 8, 40, 4, 58, 58, 50, 50, 41, 41, 41, 21, 58, 58,
        50, 50, 41, 9, 41, 9, 58, 58, 50, 50, 56, 56, 48, 20, 58, 26, 50, 18, 56, 9, 48, 9, 42, 42, 42,
        42, 40, 40, 40, 40, 42, 42, 42, 42, 40, 9, 40, 9, 42, 42, 42, 42, 40, 40, 40, 20, 42, 10, 42,
        10, 40, 8, 40, 8, 69, 69, 50, 50, 41, 41, 33, 5, 65, 65, 50, 50, 41, 9, 33, 1, 69, 69, 50, 50,
        69, 69, 48, 5, 65, 65, 50, 18, 65, 9, 48, 1, 42, 42, 34, 34, 40, 40, 32, 5, 42, 42, 34, 34, 40,
        9, 32, 1, 42, 42, 34, 34, 40, 40, 32, 4, 42, 10, 34, 2, 40, 8, 32, 0]
    | _ => [21, 13, 21, 13, 21, 13, 21, 11, 21, 13, 21, 13, 21, 13, 21, 11, 54, 13, 54, 13, 75, 13, 58, 11,
        22, 13, 22, 13, 22, 13, 22, 10, 21, 5, 21, 5, 21, 5, 21, 5, 21, 5, 21, 5, 21, 5, 21, 5, 54, 5,
        54, 5, 69, 5, 75, 5, 22, 5, 22, 5, 22, 5, 22, 5, 21, 21, 21, 21, 21, 21, 19, 11, 21, 21, 21,
        21, 21, 21, 18, 11, 54, 54, 50, 42, 75, 75, 50, 11, 22, 22, 22, 22, 22, 22, 18, 10, 21, 5, 21,
        5, 21, 5, 19, 3, 21, 5, 21, 5, 21, 5, 18, 3, 54, 5, 50, 5, 67, 5, 50, 3, 22, 5, 22, 5, 22, 5,
        18, 2, 21, 13, 21, 13, 21, 13, 21, 9, 21, 13, 21, 13, 21, 13, 21, 9, 77, 13, 58, 13, 73, 13,
        58, 9, 77, 13, 58, 13, 73, 13, 26, 9, 21, 5, 21, 5, 21, 5, 21, 5, 21, 5, 21, 5, 21, 5, 21, 5,
        69, 5, 105, 5, 69, 5, 73, 5, 69, 5, 106, 5, 69, 5, 73, 5, 21, 21, 21, 21, 21, 21, 17, 9, 21,
        21, 21, 21, 21, 21, 17, 9, 105, 105, 50, 41, 73, 73, 50, 9, 106, 106, 50, 42, 73, 73, 18, 9,
        21, 5, 21, 5, 21, 5, 17, 1, 21, 5, 21, 5, 21, 5, 17, 1, 69, 5, 50, 5, 65, 5, 50, 1, 69, 5, 50,
        5, 65, 5, 18, 1, 21, 13, 21, 13, 21, 13, 21, 13, 20, 13, 20, 13, 20, 13, 20, 13, 52, 13, 52,
        13, 77, 13, 58, 13, 20, 12, 20, 12, 20, 12, 20, 10, 21, 5, 21, 5, 21, 5, 21, 5, 20, 5, 20, 5,
        20, 5, 20, 5, 52, 5, 52, 5, 69, 5, 106, 5, 20, 4, 20, 4, 20, 4, 20, 4, 21, 21, 21, 21, 21, 21,
        21, 21, 20, 20, 20, 20, 20, 20, 18, 18, 52, 52, 50, 42, 106, 106, 50, 42, 20, 20, 20, 20, 20,
        20, 18, 10, 21, 5, 21, 5, 21, 5, 21, 5, 20, 5, 20, 5, 20, 5, 18, 5, 52, 5, 50, 5, 69, 5, 50, 5,
        20, 4, 20, 4, 20, 4, 18, 2, 21, 13, 21, 13, 21, 13, 21, 9, 20, 13, 20, 13, 20, 13, 20, 9, 52,
        13, 52, 13, 73, 13, 56, 9, 20, 12, 20, 12, 20, 12, 20, 8, 21, 5, 21, 5, 21, 5, 21, 5, 20, 5,
        20, 5, 20, 5, 20, 5, 52, 5, 52, 5, 69, 5, 73, 5, 20, 4, 20, 4, 20, 4, 20, 4, 21, 21, 21, 21,
        21, 21, 17, 9, 20, 20, 20, 20, 20, 20, 16, 9, 52, 52, 48, 40, 73, 73, 48, 9, 20, 20, 20, 20,
        20, 20, 16, 8, 21, 5, 21, 5, 21, 5, 17, 1, 20, 5, 20, 5, 20, 5, 16, 1, 52, 5, 48, 5, 65, 5, 48,
        1, 20, 4, 20, 4, 20, 4, 16, 0]

  ∀ t : Fin 3,
      h_FullNeighborhood_Threshold13Support_verifyWitnesses (h_FullNeighborhood_Threshold13Support_edgeAssignments (h_FullNeighborhood_Threshold13Support_templateEdges t)) (h_FullNeighborhood_Threshold13Support_templateWitnesses t) = true := by
  decide +kernel


set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_double_common :
  let h_FullNeighborhood_Good {n : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
    ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false

  ∀ {n : ℕ} (C : SimpleGraph (Fin n))
      (bad : ¬ ∃ c, h_FullNeighborhood_Good C c)
      (del : ∀ e ∈ C.edgeSet, ∃ c, h_FullNeighborhood_Good (C.deleteEdges {e}) c)
      (a b : Fin n) (hab : C.Adj a b),
  ∃ w z : Fin n, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b := by
  let h_FullNeighborhood_Good {n : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
    ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false

  have helper {n : ℕ} (C : SimpleGraph (Fin n))
      (bad : ¬ ∃ c, h_FullNeighborhood_Good C c)
      (del : ∀ e ∈ C.edgeSet, ∃ c, h_FullNeighborhood_Good (C.deleteEdges {e}) c)
      (a b : Fin n) (hab : C.Adj a b) :
      ∃ w z : Fin n, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b := by
    classical
    obtain ⟨c,hc⟩ := del s(a,b) hab
    by_contra hno
    let d (e : Sym2 (Fin n)) := if e = s(a,b) then
      if hw : ∃ w, C.Adj w a ∧ C.Adj w b then !(c s(a, Classical.choose hw)) else false else c e
    apply bad
    refine ⟨d, fun t ht => ?_⟩
    by_cases h : a ∈ t ∧ b ∈ t
    · have hne : ¬ t ⊆ {a,b} := by
        intro hs
        have hle := card_le_card hs
        rw [ht.2,card_pair hab.ne] at hle
        omega
      obtain ⟨w,hw,hw'⟩ := not_subset.mp hne
      have hwa : w ≠ a := fun h => hw' (by simp [h])
      have hwb : w ≠ b := fun h => hw' (by simp [h])
      have hcw : C.Adj w a ∧ C.Adj w b := ⟨ht.1 hw h.1 hwa, ht.1 hw h.2 hwb⟩
      have hex : ∃ w, C.Adj w a ∧ C.Adj w b := ⟨w,hcw⟩
      have heq : Classical.choose hex = w := by
        by_contra hn
        exact hno ⟨_,_,hn,(Classical.choose_spec hex).1,(Classical.choose_spec hex).2,hcw⟩
      have haw : s(a,w) ≠ s(a,b) := by
        intro hh
        rcases Sym2.eq_iff.mp hh with hh | hh
        · exact hwb hh.2
        · exact hab.ne hh.1
      have h1 : d s(a,w) = c s(a,w) := by simp [d,haw]
      have h2 : d s(a,b) = !(c s(a,w)) := by simp [d,hex,heq]
      cases hcol : c s(a,w) with
      | false => exact ⟨⟨a,h.1,b,h.2,hab.ne,by simp [h2,hcol]⟩,⟨a,h.1,w,hw,hwa.symm,by simp [h1,hcol]⟩⟩
      | true => exact ⟨⟨a,h.1,w,hw,hwa.symm,by simp [h1,hcol]⟩,⟨a,h.1,b,h.2,hab.ne,by simp [h2,hcol]⟩⟩
    · have hdif {x y : Fin n} (hx : x ∈ t) (hy : y ∈ t) : s(x,y) ≠ s(a,b) := by
        intro hh
        rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact h ⟨hx,hy⟩
        · exact h ⟨hy,hx⟩
      have hs : (C.deleteEdges {s(a,b)}).IsNClique 3 t := by
        refine ⟨fun x hx y hy hxy => SimpleGraph.deleteEdges_adj.mpr ⟨ht.1 hx hy hxy,?_⟩,ht.2⟩
        exact hdif hx hy
      obtain ⟨⟨i,hi,j,hj,hij,hij'⟩,⟨k,hk,l,hl,hkl,hkl'⟩⟩ := hc t hs
      exact ⟨⟨i,hi,j,hj,hij,by simpa [d,hdif hi hj] using hij'⟩,
        ⟨k,hk,l,hl,hkl,by simpa [d,hdif hk hl] using hkl'⟩⟩

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Pivot_free_of_neighbor_subset :
  ∀ {V : Type} {G : SimpleGraph V} {v : V} {S : Finset V}
      (hS : ∀ u ∈ S, G.Adj v u),
  ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S := by
  have helper {V : Type} {G : SimpleGraph V} {v : V} {S : Finset V}
      (hS : ∀ u ∈ S, G.Adj v u) :
      ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S := by
    classical
    intro K hK hKS
    have hcl : G.IsClique (↑(insert v K) : Set V) := by
      rw [coe_insert]
      exact hK.1.1.insert (fun u hu _ => hS u (hKS hu))
    have hv : v ∈ K := hK.1.2 hcl (subset_insert v K) (mem_insert_self v K)
    exact G.irrefl (hS v (hKS hv))

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Pivot_not_four_clique :
  ∀ {V : Type} {G : SimpleGraph V} (hG : G.CliqueFree 4)
      {v a b c : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
      (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c),
  False := by
  have helper {V : Type} {G : SimpleGraph V} (hG : G.CliqueFree 4)
      {v a b c : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
      (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
    classical
    apply hG {v, a, b, c}
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hva
      · exact hvb
      · exact hvc
      · exact hva.symm
      · exact (hxy rfl).elim
      · exact hab
      · exact hac
      · exact hvb.symm
      · exact hab.symm
      · exact (hxy rfl).elim
      · exact hbc
      · exact hvc.symm
      · exact hac.symm
      · exact hbc.symm
      · exact (hxy rfl).elim
    · have hv1 : v ∉ ({a, b, c} : Finset V) := by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨hva.ne, hvb.ne, hvc.ne⟩
      have ha1 : a ∉ ({b, c} : Finset V) := by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab.ne, hac.ne⟩
      rw [card_insert_of_notMem hv1, card_insert_of_notMem ha1, card_pair hbc.ne]

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Pivot_free_iff_no_tri_no_lone :
  ∀ {V : Type} {G : SimpleGraph V}
      (hG : G.CliqueFree 4) (S : Finset V),
  (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S) ↔
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
    (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) := by
  have helper {V : Type} {G : SimpleGraph V}
      (hG : G.CliqueFree 4) (S : Finset V) :
      (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S) ↔
        (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
        (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) := by
    classical
    constructor
    · intro hfree
      refine ⟨?_, ?_⟩
      · intro a ha b hb c hc ⟨hab, hac, hbc⟩
        have h3 : G.IsNClique 3 {a, b, c} :=
          is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
        have hmax : Maximal (fun t : Finset V => G.IsClique (t : Set V)) {a, b, c} := by
          refine ⟨h3.1, ?_⟩
          intro t ht hsub x hx
          by_contra hx3
          have ha' : a ∈ t := hsub (by simp)
          have hb' : b ∈ t := hsub (by simp)
          have hc' : c ∈ t := hsub (by simp)
          have hxa : x ≠ a := fun h => hx3 (by simp [h])
          have hxb : x ≠ b := fun h => hx3 (by simp [h])
          have hxc : x ≠ c := fun h => hx3 (by simp [h])
          exact Erdos151.Pack_Clique151Pivot_not_four_clique hG (ht hx ha' hxa) (ht hx hb' hxb) (ht hx hc' hxc) hab hac hbc
        apply hfree {a, b, c} ⟨hmax, by rw [h3.2]; omega⟩
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · intro a ha b hb hab
        by_contra! hlone
        have h2 : G.IsClique (({a, b} : Finset V) : Set V) := by
          intro x hx y hy hxy
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · exact hab
          · exact hab.symm
          · exact (hxy rfl).elim
        have hmax : Maximal (fun t : Finset V => G.IsClique (t : Set V)) {a, b} := by
          refine ⟨h2, ?_⟩
          intro t ht hsub x hx
          by_contra hx2
          have hxa : x ≠ a := fun h => hx2 (by simp [h])
          have hxb : x ≠ b := fun h => hx2 (by simp [h])
          have ha' : a ∈ t := hsub (by simp)
          have hb' : b ∈ t := hsub (by simp)
          exact hlone x (ht hx ha' hxa) (ht hx hb' hxb)
        apply hfree {a, b} ⟨hmax, by rw [card_pair hab.ne]⟩
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
    · rintro ⟨htri, hlone⟩ K hK hKS
      by_cases h3 : 3 ≤ K.card
      · obtain ⟨t, htK, ht3⟩ := exists_subset_card_eq h3
        have hcl : G.IsNClique 3 t :=
          ⟨fun x hx y hy hxy => hK.1.1 (htK hx) (htK hy) hxy, ht3⟩
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hcl
        exact htri a (hKS (htK (by simp))) b (hKS (htK (by simp))) c (hKS (htK (by simp)))
          ⟨hab, hac, hbc⟩
      · have h2 : K.card = 2 := by have := hK.2; omega
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
        have hadj : G.Adj a b := hK.1.1 (by simp) (by simp) hab
        obtain ⟨z, hza, hzb⟩ := hlone a (hKS (by simp)) b (hKS (by simp)) hadj
        have hcl : G.IsClique (↑(insert z ({a, b} : Finset V)) : Set V) := by
          rw [coe_insert]
          apply hK.1.1.insert
          intro u hu _
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
          rcases hu with rfl | rfl
          · exact hza
          · exact hzb
        have hz : z ∈ ({a, b} : Finset V) :=
          hK.1.2 hcl (subset_insert z ({a, b} : Finset V)) (mem_insert_self z ({a, b} : Finset V))
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact G.irrefl hza
        · exact G.irrefl hzb

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Pivot_good_iff_free :
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  ∀ {V : Type} {G : SimpleGraph V} (hg : G.CliqueFree 4) (U : Finset V),
  h_Clique151Pivot_Good G U ↔ ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ U := by
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  have helper {V : Type} {G : SimpleGraph V} (hg : G.CliqueFree 4) (U : Finset V) :
      h_Clique151Pivot_Good G U ↔ ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ U := by
    classical
    rw [Erdos151.Pack_Clique151Pivot_free_iff_no_tri_no_lone hg]
    simp only [h_Clique151Pivot_Good, h_Clique151Pivot_Bare, not_and, not_not]

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Pivot_good_neighborhood :
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4)
      (v : Fin n),
  h_Clique151Pivot_Good G (G.neighborFinset v) := by
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  have helper {n : ℕ} (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4)
      (v : Fin n) : h_Clique151Pivot_Good G (G.neighborFinset v) :=
    (Erdos151.Pack_Clique151Pivot_good_iff_free hg _).mpr (Erdos151.Pack_Clique151Pivot_free_of_neighbor_subset (fun w ha => (G.mem_neighborFinset v w).mp ha))

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Pivot_bare_symm :
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  ∀ {V : Type} {G : SimpleGraph V} {a b : V}
      (h : h_Clique151Pivot_Bare G a b),
  h_Clique151Pivot_Bare G b a := by
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  have helper {V : Type} {G : SimpleGraph V} {a b : V}
      (h : h_Clique151Pivot_Bare G a b) : h_Clique151Pivot_Bare G b a :=
    ⟨h.1.symm, fun ⟨z, hz1, hz2⟩ => h.2 ⟨z, hz2, hz1⟩⟩

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Pivot_good_insert_iff :
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (x : V),
  h_Clique151Pivot_Good G (insert x R) ↔ h_Clique151Pivot_Good G R ∧ (∀ a ∈ R, ¬ h_Clique151Pivot_Bare G x a) ∧
    (∀ a ∈ R, ∀ b ∈ R, G.Adj x a → G.Adj x b → ¬ G.Adj a b) := by
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  have helper {V : Type} [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (x : V) :
      h_Clique151Pivot_Good G (insert x R) ↔ h_Clique151Pivot_Good G R ∧ (∀ a ∈ R, ¬ h_Clique151Pivot_Bare G x a) ∧
        (∀ a ∈ R, ∀ b ∈ R, G.Adj x a → G.Adj x b → ¬ G.Adj a b) := by
    constructor
    · rintro ⟨ht,hb⟩
      have hs := subset_insert x R
      exact ⟨⟨fun a ha b hB c hc => ht a (hs ha) b (hs hB) c (hs hc),
        fun a ha b hB => hb a (hs ha) b (hs hB)⟩,
        fun a ha => hb x (mem_insert_self ..) a (hs ha),
        fun a ha b hB hxa hxb hab => ht x (mem_insert_self ..) a (hs ha) b (hs hB) ⟨hxa,hxb,hab⟩⟩
    · rintro ⟨⟨ht,hb⟩,hn,hi⟩
      constructor
      · intro a ha b hB c hc ⟨hab,hac,hbc⟩
        rcases mem_insert.mp ha with rfl|hAin <;> rcases mem_insert.mp hB with rfl|hBin <;>
          rcases mem_insert.mp hc with rfl|hCin
        all_goals first
          | exact hab.ne rfl
          | exact hac.ne rfl
          | exact hbc.ne rfl
          | exact hi _ hBin _ hCin hab hac hbc
          | exact hi _ hAin _ hCin hab.symm hbc hac
          | exact hi _ hAin _ hBin hac.symm hbc.symm hab
          | exact ht _ hAin _ hBin _ hCin ⟨hab,hac,hbc⟩
      · intro a ha b hB h
        rcases mem_insert.mp ha with rfl|hAin <;> rcases mem_insert.mp hB with rfl|hBin
        · exact h.1.ne rfl
        · exact hn _ hBin h
        · exact hn _ hAin (Erdos151.Pack_Clique151Pivot_bare_symm h)
        · exact hb _ hAin _ hBin h

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Pivot_good_pair :
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (x y : V)
      (hx : h_Clique151Pivot_Good G (insert x R)) (hy : h_Clique151Pivot_Good G (insert y R))
      (hb : ¬h_Clique151Pivot_Bare G x y) (ht : ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z),
  h_Clique151Pivot_Good G (insert x (insert y R)) := by
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  have helper {V : Type} [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (x y : V)
      (hx : h_Clique151Pivot_Good G (insert x R)) (hy : h_Clique151Pivot_Good G (insert y R))
      (hb : ¬h_Clique151Pivot_Bare G x y) (ht : ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z) :
      h_Clique151Pivot_Good G (insert x (insert y R)) := by
    obtain ⟨_, hn, hi⟩ := (Erdos151.Pack_Clique151Pivot_good_insert_iff ..).mp hx
    refine (Erdos151.Pack_Clique151Pivot_good_insert_iff ..).mpr ⟨hy,?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|hAin
      · exact hb
      · exact hn _ hAin
    · intro a ha b hb' hxa hxb hab
      rcases mem_insert.mp ha with rfl|hAin <;> rcases mem_insert.mp hb' with rfl|hb'
      · exact hab.ne rfl
      · exact ht _ hb' hxa hxb hab
      · exact ht _ hAin hxb hxa hab.symm
      · exact hi _ hAin _ hb' hxa hxb hab

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Pivot_not_pair :
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) {S X : Finset V}
      (hd : Disjoint S X) (hm : ∀ U, h_Clique151Pivot_Good G U → U.card ≤ S.card)
      {x y s : V} (hx : x∈X) (hy : y∈X) (hne : x≠y) (hs : s∈S),
  ¬h_Clique151Pivot_Good G (insert x (insert y (S.erase s))) := by
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  have helper {V : Type} [DecidableEq V] (G : SimpleGraph V) {S X : Finset V}
      (hd : Disjoint S X) (hm : ∀ U, h_Clique151Pivot_Good G U → U.card ≤ S.card)
      {x y s : V} (hx : x∈X) (hy : y∈X) (hne : x≠y) (hs : s∈S) :
      ¬h_Clique151Pivot_Good G (insert x (insert y (S.erase s))) := by
    intro hg
    have h1 : x ∉ S.erase s := fun h => disjoint_left.mp hd (mem_of_mem_erase h) hx
    have h2 : y ∉ S.erase s := fun h => disjoint_left.mp hd (mem_of_mem_erase h) hy
    have h := hm _ hg
    rw [card_insert_of_notMem (by simpa [hne] using h1),card_insert_of_notMem h2,card_erase_of_mem hs] at h
    omega

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Pivot_co_pivot_adj :
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  let h_Clique151Pivot_pivot {V : Type} (G : SimpleGraph V) (S : Finset V) (x s : V) : Prop := by
    classical exact G.Adj x s ∧ h_Clique151Pivot_Good G (insert x (S.erase s))

  ∀ {V : Type} (G : SimpleGraph V) {S X : Finset V}
      (hd : Disjoint S X) (hm : ∀ U, h_Clique151Pivot_Good G U → U.card ≤ S.card)
      {x y s : V} (hx : x∈X) (hy : y∈X) (hne : x≠y) (hs : s∈S)
      (px : h_Clique151Pivot_pivot G S x s) (py : h_Clique151Pivot_pivot G S y s),
  G.Adj x y := by
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  let h_Clique151Pivot_pivot {V : Type} (G : SimpleGraph V) (S : Finset V) (x s : V) : Prop := by
    classical exact G.Adj x s ∧ h_Clique151Pivot_Good G (insert x (S.erase s))

  have helper {V : Type} (G : SimpleGraph V) {S X : Finset V}
      (hd : Disjoint S X) (hm : ∀ U, h_Clique151Pivot_Good G U → U.card ≤ S.card)
      {x y s : V} (hx : x∈X) (hy : y∈X) (hne : x≠y) (hs : s∈S)
      (px : h_Clique151Pivot_pivot G S x s) (py : h_Clique151Pivot_pivot G S y s) : G.Adj x y := by
    classical
    by_contra h
    exact Erdos151.Pack_Clique151Pivot_not_pair G hd hm hx hy hne hs
      (Erdos151.Pack_Clique151Pivot_good_pair G _ x y px.2 py.2 (fun hb => h hb.1) (fun _ _ ha => (h ha).elim))

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Pivot_co_pivot_link :
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  let h_Clique151Pivot_pivot {V : Type} (G : SimpleGraph V) (S : Finset V) (x s : V) : Prop := by
    classical exact G.Adj x s ∧ h_Clique151Pivot_Good G (insert x (S.erase s))

  ∀ {V : Type} (G : SimpleGraph V) {S X : Finset V}
      (hd : Disjoint S X) (hm : ∀ U, h_Clique151Pivot_Good G U → U.card ≤ S.card)
      {x y s : V} (hx : x∈X) (hy : y∈X) (hne : x≠y) (hs : s∈S)
      (px : h_Clique151Pivot_pivot G S x s) (py : h_Clique151Pivot_pivot G S y s),
  ∃ z ∈ S.erase s, G.Adj x z ∧ G.Adj y z := by
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  let h_Clique151Pivot_pivot {V : Type} (G : SimpleGraph V) (S : Finset V) (x s : V) : Prop := by
    classical exact G.Adj x s ∧ h_Clique151Pivot_Good G (insert x (S.erase s))

  have helper {V : Type} (G : SimpleGraph V) {S X : Finset V}
      (hd : Disjoint S X) (hm : ∀ U, h_Clique151Pivot_Good G U → U.card ≤ S.card)
      {x y s : V} (hx : x∈X) (hy : y∈X) (hne : x≠y) (hs : s∈S)
      (px : h_Clique151Pivot_pivot G S x s) (py : h_Clique151Pivot_pivot G S y s) :
      ∃ z ∈ S.erase s, G.Adj x z ∧ G.Adj y z := by
    classical
    by_contra! h
    exact Erdos151.Pack_Clique151Pivot_not_pair G hd hm hx hy hne hs (Erdos151.Pack_Clique151Pivot_good_pair G _ x y px.2 py.2
      (fun hb => hb.2 ⟨s, px.1.symm, py.1.symm⟩) (fun z hz _ => h z hz))

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Pivot_fiber_cap :
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  let h_Clique151Pivot_pivot {V : Type} (G : SimpleGraph V) (S : Finset V) (x s : V) : Prop := by
    classical exact G.Adj x s ∧ h_Clique151Pivot_Good G (insert x (S.erase s))

  ∀ {V : Type} (G : SimpleGraph V) (hg : G.CliqueFree 4) {S X : Finset V}
      (hd : Disjoint S X) (hm : ∀ U, h_Clique151Pivot_Good G U → U.card ≤ S.card)
      {s : V} (hs : s∈S),
  (X.filter (h_Clique151Pivot_pivot G S · s)).card ≤ 2 := by
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  let h_Clique151Pivot_pivot {V : Type} (G : SimpleGraph V) (S : Finset V) (x s : V) : Prop := by
    classical exact G.Adj x s ∧ h_Clique151Pivot_Good G (insert x (S.erase s))

  have helper {V : Type} (G : SimpleGraph V) (hg : G.CliqueFree 4) {S X : Finset V}
      (hd : Disjoint S X) (hm : ∀ U, h_Clique151Pivot_Good G U → U.card ≤ S.card)
      {s : V} (hs : s∈S) : (X.filter (h_Clique151Pivot_pivot G S · s)).card ≤ 2 := by
    classical
    by_contra! h
    obtain ⟨T,hsub,hT⟩ := exists_subset_card_eq (show 3 ≤ _ from h)
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hT
    have ha := mem_filter.mp (hsub (show a ∈ ({a,b,c} : Finset V) by simp))
    have hb := mem_filter.mp (hsub (show b ∈ ({a,b,c} : Finset V) by simp))
    have hc := mem_filter.mp (hsub (show c ∈ ({a,b,c} : Finset V) by simp))
    exact Erdos151.Pack_Clique151Pivot_not_four_clique hg ha.2.1.symm hb.2.1.symm hc.2.1.symm
      (Erdos151.Pack_Clique151Pivot_co_pivot_adj G hd hm ha.1 hb.1 hab hs ha.2 hb.2)
      (Erdos151.Pack_Clique151Pivot_co_pivot_adj G hd hm ha.1 hc.1 hac hs ha.2 hc.2)
      (Erdos151.Pack_Clique151Pivot_co_pivot_adj G hd hm hb.1 hc.1 hbc hs hb.2 hc.2)

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Pivot_fiber_exclusive :
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  let h_Clique151Pivot_pivot {V : Type} (G : SimpleGraph V) (S : Finset V) (x s : V) : Prop := by
    classical exact G.Adj x s ∧ h_Clique151Pivot_Good G (insert x (S.erase s))

  let h_Clique151Pivot_cost {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ := by
    classical exact (S.filter (G.Adj x)).card + (S.filter (h_Clique151Pivot_Bare G x)).card

  ∀ {V : Type} (G : SimpleGraph V) (hg : G.CliqueFree 4) {S X : Finset V}
      (hS : h_Clique151Pivot_Good G S) (hd : Disjoint S X) (hm : ∀ U, h_Clique151Pivot_Good G U → U.card ≤ S.card)
      {x s : V} (hx : x∈X) (hc : h_Clique151Pivot_cost G S x = 2) (hs : s∈S)
      (px : h_Clique151Pivot_pivot G S x s),
  (X.filter (h_Clique151Pivot_pivot G S · s)).card ≤ 1 := by
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  let h_Clique151Pivot_pivot {V : Type} (G : SimpleGraph V) (S : Finset V) (x s : V) : Prop := by
    classical exact G.Adj x s ∧ h_Clique151Pivot_Good G (insert x (S.erase s))

  let h_Clique151Pivot_cost {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ := by
    classical exact (S.filter (G.Adj x)).card + (S.filter (h_Clique151Pivot_Bare G x)).card

  have helper {V : Type} (G : SimpleGraph V) (hg : G.CliqueFree 4) {S X : Finset V}
      (hS : h_Clique151Pivot_Good G S) (hd : Disjoint S X) (hm : ∀ U, h_Clique151Pivot_Good G U → U.card ≤ S.card)
      {x s : V} (hx : x∈X) (hc : h_Clique151Pivot_cost G S x = 2) (hs : s∈S)
      (px : h_Clique151Pivot_pivot G S x s) : (X.filter (h_Clique151Pivot_pivot G S · s)).card ≤ 1 := by
    classical
    apply Finset.card_le_one.mpr
    suffices h : ∀ y ∈ X.filter (h_Clique151Pivot_pivot G S · s), y = x by
      exact fun a ha b hb => (h a ha).trans (h b hb).symm
    intro y hy
    by_contra hne
    obtain ⟨hy,py⟩ := mem_filter.mp hy
    have hxy := Erdos151.Pack_Clique151Pivot_co_pivot_adj G hd hm hx hy (Ne.symm hne) hs px py
    obtain ⟨z,hz,hxz,hyz⟩ := Erdos151.Pack_Clique151Pivot_co_pivot_link G hd hm hx hy (Ne.symm hne) hs px py
    have hzs := ne_of_mem_erase hz
    have hzn := mem_of_mem_erase hz
    have hno : ¬ G.Adj s z := fun hsz => Erdos151.Pack_Clique151Pivot_not_four_clique hg hxy px.1 hxz py.1 hyz hsz
    let T := S.filter (G.Adj x)
    have hsub : ({s,z} : Finset V) ⊆ T := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact mem_filter.mpr ⟨hs,px.1⟩
      · exact mem_filter.mpr ⟨hzn,hxz⟩
    have h2 := card_le_card hsub
    rw [card_pair (Ne.symm hzs)] at h2
    change T.card + (S.filter (h_Clique151Pivot_Bare G x)).card = 2 at hc
    have hcT : T = {s,z} := (eq_of_subset_of_card_le hsub (by rw [card_pair (Ne.symm hzs)]; omega)).symm
    have hb0 : S.filter (h_Clique151Pivot_Bare G x) = ∅ := card_eq_zero.mp (by omega)
    have hgood : h_Clique151Pivot_Good G (insert x S) := by
      apply (Erdos151.Pack_Clique151Pivot_good_insert_iff ..).mpr
      refine ⟨hS,?_,?_⟩
      · intro a ha hba
        have hmem : a ∈ S.filter (h_Clique151Pivot_Bare G x) := mem_filter.mpr ⟨ha,hba⟩
        simpa [hb0] using hmem
      · intro a ha b hb hxa hxb hab
        have haT : a ∈ T := mem_filter.mpr ⟨ha,hxa⟩
        have hbT : b ∈ T := mem_filter.mpr ⟨hb,hxb⟩
        rw [hcT] at haT hbT
        simp only [mem_insert,mem_singleton] at haT hbT
        rcases haT with rfl|rfl <;> rcases hbT with rfl|rfl
        all_goals first | exact hab.ne rfl | exact hno hab | exact hno hab.symm
    have h := hm _ hgood
    rw [card_insert_of_notMem (fun hxS => disjoint_left.mp hd hxS hx)] at h
    omega

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Pivot_low_bare_symm :
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  ∀ {V : Type} {G : SimpleGraph V} {a b : V} (h : h_Clique151Pivot_Bare G a b),
  h_Clique151Pivot_Bare G b a := by
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  have helper {V : Type} {G : SimpleGraph V} {a b : V} (h : h_Clique151Pivot_Bare G a b) : h_Clique151Pivot_Bare G b a :=
    ⟨h.1.symm, fun ⟨z, hzb, hza⟩ => h.2 ⟨z,hza,hzb⟩⟩

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Pivot_low_good_insert :
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  ∀ {V : Type} {G : SimpleGraph V} {S : Finset V} {x : V} (hS : h_Clique151Pivot_Good G S)
      (hB : ∀ a ∈ S, ¬ h_Clique151Pivot_Bare G x a)
      (hT : ∀ a ∈ S, ∀ b ∈ S, G.Adj x a → G.Adj x b → ¬ G.Adj a b),
  h_Clique151Pivot_Good G (insert x S) := by
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  have helper {V : Type} {G : SimpleGraph V} {S : Finset V} {x : V} (hS : h_Clique151Pivot_Good G S)
      (hB : ∀ a ∈ S, ¬ h_Clique151Pivot_Bare G x a)
      (hT : ∀ a ∈ S, ∀ b ∈ S, G.Adj x a → G.Adj x b → ¬ G.Adj a b) :
      h_Clique151Pivot_Good G (insert x S) := by
    classical
    constructor
    · intro a ha b hb c hc ⟨hab,hac,hbc⟩
      rcases mem_insert.mp ha with rfl|haS
      · rcases mem_insert.mp hb with rfl|hbS
        · exact G.irrefl hab
        rcases mem_insert.mp hc with rfl|hcS
        · exact G.irrefl hac
        exact hT _ hbS _ hcS hab hac hbc
      rcases mem_insert.mp hb with rfl|hbS
      · rcases mem_insert.mp hc with rfl|hcS
        · exact G.irrefl hbc
        exact hT _ haS _ hcS hab.symm hbc hac
      rcases mem_insert.mp hc with rfl|hcS
      · exact hT _ haS _ hbS hac.symm hbc.symm hab
      exact hS.1 _ haS _ hbS _ hcS ⟨hab,hac,hbc⟩
    · intro a ha b hb h
      rcases mem_insert.mp ha with rfl|haS
      · rcases mem_insert.mp hb with rfl|hbS
        · exact G.irrefl h.1
        exact hB _ hbS h
      rcases mem_insert.mp hb with rfl|hbS
      · exact hB _ haS (Erdos151.Pack_Clique151Pivot_low_bare_symm h)
      exact hS.2 _ haS _ hbS h

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Pivot_low_pivot :
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  let h_Clique151Pivot_pivot {V : Type} (G : SimpleGraph V) (S : Finset V) (x s : V) : Prop := by
    classical exact G.Adj x s ∧ h_Clique151Pivot_Good G (insert x (S.erase s))

  ∀ {V : Type} {G : SimpleGraph V} {S : Finset V} {x : V} (hS : h_Clique151Pivot_Good G S) {s : V} (hadj : G.Adj x s)
      (hB : ∀ a ∈ S, h_Clique151Pivot_Bare G x a → a = s)
      (hT : ∀ a ∈ S, ∀ b ∈ S, G.Adj x a → G.Adj x b → G.Adj a b → a = s ∨ b = s),
  h_Clique151Pivot_pivot G S x s := by
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  let h_Clique151Pivot_pivot {V : Type} (G : SimpleGraph V) (S : Finset V) (x s : V) : Prop := by
    classical exact G.Adj x s ∧ h_Clique151Pivot_Good G (insert x (S.erase s))

  have helper {V : Type} {G : SimpleGraph V} {S : Finset V} {x : V} (hS : h_Clique151Pivot_Good G S) {s : V} (hadj : G.Adj x s)
      (hB : ∀ a ∈ S, h_Clique151Pivot_Bare G x a → a = s)
      (hT : ∀ a ∈ S, ∀ b ∈ S, G.Adj x a → G.Adj x b → G.Adj a b → a = s ∨ b = s) :
      h_Clique151Pivot_pivot G S x s := by
    classical
    refine ⟨hadj, Erdos151.Pack_Clique151Pivot_low_good_insert ?_ ?_ ?_⟩
    · exact ⟨fun _ ha _ hb _ hc => hS.1 _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb) _ (mem_of_mem_erase hc),
        fun _ ha _ hb => hS.2 _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb)⟩
    · exact fun a ha hh => (mem_erase.mp ha).1 (hB _ (mem_of_mem_erase ha) hh)
    · intro a ha b hb hxa hxb hab
      exact (hT _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb) hxa hxb hab).elim (mem_erase.mp ha).1 (mem_erase.mp hb).1

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Pivot_low_and_cover :
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  let h_Clique151Pivot_pivot {V : Type} (G : SimpleGraph V) (S : Finset V) (x s : V) : Prop := by
    classical exact G.Adj x s ∧ h_Clique151Pivot_Good G (insert x (S.erase s))

  let h_Clique151Pivot_cost {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ := by
    classical exact (S.filter (G.Adj x)).card + (S.filter (h_Clique151Pivot_Bare G x)).card

  ∀ {V : Type} {G : SimpleGraph V} {S : Finset V} {x : V} (hS : h_Clique151Pivot_Good G S) (hfail : ¬ h_Clique151Pivot_Good G (insert x S)),
  2 ≤ h_Clique151Pivot_cost G S x ∧ (h_Clique151Pivot_cost G S x ≤ 3 → ∃ s ∈ S, h_Clique151Pivot_pivot G S x s) := by
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  let h_Clique151Pivot_pivot {V : Type} (G : SimpleGraph V) (S : Finset V) (x s : V) : Prop := by
    classical exact G.Adj x s ∧ h_Clique151Pivot_Good G (insert x (S.erase s))

  let h_Clique151Pivot_cost {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ := by
    classical exact (S.filter (G.Adj x)).card + (S.filter (h_Clique151Pivot_Bare G x)).card

  have helper {V : Type} {G : SimpleGraph V} {S : Finset V} {x : V} (hS : h_Clique151Pivot_Good G S) (hfail : ¬ h_Clique151Pivot_Good G (insert x S)) :
      2 ≤ h_Clique151Pivot_cost G S x ∧ (h_Clique151Pivot_cost G S x ≤ 3 → ∃ s ∈ S, h_Clique151Pivot_pivot G S x s) := by
    classical
    let N := S.filter (G.Adj x)
    let B := S.filter (h_Clique151Pivot_Bare G x)
    have nmem {a} : a ∈ N ↔ a ∈ S ∧ G.Adj x a := mem_filter
    have bmem {a} : a ∈ B ↔ a ∈ S ∧ h_Clique151Pivot_Bare G x a := mem_filter
    have sub : B ⊆ N := fun a ha => nmem.mpr ⟨(bmem.mp ha).1,(bmem.mp ha).2.1⟩
    have subcard := card_le_card sub
    change 2 ≤ N.card+B.card ∧ (_ → _)
    change 2 ≤ N.card+B.card ∧ (N.card+B.card ≤ 3 → _)
    by_cases hB : B.Nonempty
    · obtain ⟨s,hs⟩ := hB
      have hpos := card_pos.mpr (show B.Nonempty from ⟨s,hs⟩)
      refine ⟨by omega, fun hh => ?_⟩
      have buniq := card_le_one.mp (show B.card ≤ 1 by omega)
      refine ⟨s,(bmem.mp hs).1, Erdos151.Pack_Clique151Pivot_low_pivot hS (bmem.mp hs).2.1 (fun a ha hb => buniq _ (bmem.mpr ⟨ha,hb⟩) _ hs) ?_⟩
      have hsz := card_erase_of_mem (sub hs)
      have uniq := card_le_one.mp (show (N.erase s).card ≤ 1 by omega)
      intro a ha b hb hxa hxb hab
      by_contra! hn
      exact hab.ne (uniq _ (mem_erase.mpr ⟨hn.1,nmem.mpr ⟨ha,hxa⟩⟩) _
        (mem_erase.mpr ⟨hn.2,nmem.mpr ⟨hb,hxb⟩⟩))
    · have nb : ∀ a ∈ S, ¬ h_Clique151Pivot_Bare G x a := fun a ha hb => hB ⟨a,bmem.mpr ⟨ha,hb⟩⟩
      have ex : ∃ a ∈ N, ∃ b ∈ N, G.Adj a b := by
        by_contra! h
        exact hfail (Erdos151.Pack_Clique151Pivot_low_good_insert hS nb fun a ha b hb hxa hxb => h a (nmem.mpr ⟨ha,hxa⟩) b (nmem.mpr ⟨hb,hxb⟩))
      obtain ⟨a,ha,b,hb,hab⟩ := ex
      have hcard : 1 < N.card := one_lt_card.mpr ⟨a,ha,b,hb,hab.ne⟩
      refine ⟨by omega, fun hh => ?_⟩
      have aS := (nmem.mp ha).1
      have bS := (nmem.mp hb).1
      have mk {s : V} (hs : s ∈ N)
          (h : ∀ i ∈ N, ∀ j ∈ N, G.Adj i j → i = s ∨ j = s) : ∃ z ∈ S, h_Clique151Pivot_pivot G S x z :=
        ⟨s,(nmem.mp hs).1, Erdos151.Pack_Clique151Pivot_low_pivot hS (nmem.mp hs).2 (fun i hi hh => (nb i hi hh).elim)
           (fun i hi j hj hxi hxj hij => h i (nmem.mpr ⟨hi,hxi⟩) j (nmem.mpr ⟨hj,hxj⟩) hij)⟩
      by_cases good : ∀ i ∈ N, ∀ j ∈ N, G.Adj i j → i = a ∨ j = a
      · exact mk ha good
      push Not at good
      obtain ⟨i,hi,j,hj,hij,hia,hja⟩ := good
      by_cases hit : ∀ u ∈ N, ∀ w ∈ N, G.Adj u w → u=b ∨ w=b
      · exact mk hb hit
      push Not at hit
      obtain ⟨u,hu,w,hw,huw,hub,hwb⟩ := hit
      have iz : ∃ c ∈ N, c ≠ a ∧ c ≠ b ∧ G.Adj b c := by
        have ac := card_erase_of_mem ha
        have bc := card_erase_of_mem (mem_erase.mpr ⟨hab.ne.symm,hb⟩ : b ∈ N.erase a)
        have unq := card_le_one.mp (show ((N.erase a).erase b).card ≤ 1 by omega)
        by_cases h : i=b
        · subst i; exact ⟨j,hj,hja,hij.ne.symm,hij⟩
        · have h' : j=b := by
            by_contra hn
            exact hij.ne (unq _ (mem_erase.mpr ⟨h,mem_erase.mpr ⟨hia,hi⟩⟩) _
              (mem_erase.mpr ⟨hn,mem_erase.mpr ⟨hja,hj⟩⟩))
          subst j; exact ⟨i,hi,hia,h,hij.symm⟩
      obtain ⟨c,hc,hca,hcb,hbc⟩ := iz
      have eq3 : N = {a,b,c} := by
        refine (eq_of_subset_of_card_le (s := {a,b,c}) (t := N) ?_ ?_).symm
        · intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl|rfl|rfl
          · exact ha
          · exact hb
          · exact hc
        · simpa [hab.ne,hca.symm,hcb.symm] using (show N.card ≤ 3 by omega)
      have hu' : u=a ∨ u=c := by simpa [eq3,hub] using hu
      have hw' : w=a ∨ w=c := by simpa [eq3,hwb] using hw
      have hac : G.Adj a c := by
        rcases hu' with rfl|rfl <;> rcases hw' with rfl|rfl
        · exact (G.irrefl huw).elim
        · exact huw
        · exact huw.symm
        · exact (G.irrefl huw).elim
      exact (hS.1 a aS b bS c (nmem.mp hc).1 ⟨hab,hac,hbc⟩).elim

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Erdos151Pivot_pivot_count :
  ∀ {V : Type} [DecidableEq V] (S X : Finset V) (cost : V → ℕ)
      (can : V → V → Prop) [DecidableRel can]
      (low : ∀ x ∈ X, 2 ≤ cost x)
      (cover : ∀ x ∈ X, cost x ≤ 3 → ∃ s ∈ S, can x s)
      (capacity : ∀ s ∈ S, (X.filter fun x => can x s).card ≤ 2)
      (exclusive : ∀ x ∈ X, cost x = 2 → ∀ s ∈ S, can x s →
        (X.filter fun y => can y s).card ≤ 1),
  4 * X.card ≤ 2 * S.card + ∑ x ∈ X, cost x := by
  have helper {V : Type} [DecidableEq V] (S X : Finset V) (cost : V → ℕ)
      (can : V → V → Prop) [DecidableRel can]
      (low : ∀ x ∈ X, 2 ≤ cost x)
      (cover : ∀ x ∈ X, cost x ≤ 3 → ∃ s ∈ S, can x s)
      (capacity : ∀ s ∈ S, (X.filter fun x => can x s).card ≤ 2)
      (exclusive : ∀ x ∈ X, cost x = 2 → ∀ s ∈ S, can x s →
        (X.filter fun y => can y s).card ≤ 1) :
      4 * X.card ≤ 2 * S.card + ∑ x ∈ X, cost x := by
    classical
    let w (x : V) := 4 - cost x
    have row (x) (hx : x ∈ X) : w x ≤ ∑ s ∈ S, if can x s then w x else 0 := by
      by_cases h : cost x ≤ 3
      · obtain ⟨s, hs, hu⟩ := cover x hx h
        have z := Finset.single_le_sum (f := fun s => if can x s then w x else 0)
          (fun a (_ : a ∈ S) => Nat.zero_le _) hs
        simpa [hu] using z
      · dsimp [w]; omega
    have col (s) (hs : s ∈ S) : (∑ x ∈ X, if can x s then w x else 0) ≤ 2 := by
      rw [← Finset.sum_filter]
      let F := X.filter fun x => can x s
      by_cases h : ∃ x ∈ F, cost x = 2
      · obtain ⟨x,hx,hc⟩ := h
        have xmem := Finset.mem_filter.mp hx
        have cap := exclusive x xmem.1 hc s hs xmem.2
        have eq : F = {x} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx)
          (by simpa [F] using cap)).symm
        change (∑ y ∈ F, w y) ≤ _
        simp [eq,w,hc]
      · push Not at h
        have lim : ∀ x ∈ F, w x ≤ 1 := by
          intro x hx
          have l := low x (Finset.mem_filter.mp hx).1
          have k := h x hx
          dsimp [w]; omega
        change (∑ x ∈ F, w x) ≤ _
        calc
          _ ≤ ∑ _x ∈ F, 1 := Finset.sum_le_sum lim
          _ ≤ 2 := by simpa [F] using capacity s hs
    have hw : (∑ x ∈ X, w x) ≤ 2 * S.card := by
      calc
        _ ≤ ∑ x ∈ X, ∑ s ∈ S, if can x s then w x else 0 := Finset.sum_le_sum row
        _ = ∑ s ∈ S, ∑ x ∈ X, if can x s then w x else 0 := Finset.sum_comm
        _ ≤ ∑ _s ∈ S, 2 := Finset.sum_le_sum col
        _ = _ := by simp [Nat.mul_comm]
    have total : (∑ _x ∈ X, 4) ≤ ∑ x ∈ X, (w x + cost x) := by
      apply Finset.sum_le_sum; intro x _; dsimp [w]; omega
    simp only [Finset.sum_add_distrib,Finset.sum_const, Nat.nsmul_eq_mul] at total
    omega

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Pivot_neighborhood_cost_lower_general :
  ∀ {n d : ℕ} (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4)
      (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ d)
      (v : Fin n) (hv : G.degree v = d),
  let S := G.neighborFinset v
  let X := (insert v S)ᶜ
  4 * X.card ≤ 2 * d + ∑ x ∈ X, ((S.filter (G.Adj x)).card +
    (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card) := by
  let h_Clique151Pivot_Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
    G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

  let h_Clique151Pivot_Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
     ∀ a ∈ U, ∀ b ∈ U, ¬ h_Clique151Pivot_Bare G a b

  let h_Clique151Pivot_pivot {V : Type} (G : SimpleGraph V) (S : Finset V) (x s : V) : Prop := by
    classical exact G.Adj x s ∧ h_Clique151Pivot_Good G (insert x (S.erase s))

  let h_Clique151Pivot_cost {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ := by
    classical exact (S.filter (G.Adj x)).card + (S.filter (h_Clique151Pivot_Bare G x)).card

  have helper {n d : ℕ} (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4)
      (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ d)
      (v : Fin n) (hv : G.degree v = d) :
      let S := G.neighborFinset v
      let X := (insert v S)ᶜ
      4 * X.card ≤ 2 * d + ∑ x ∈ X, ((S.filter (G.Adj x)).card +
        (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card) := by
    classical
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    have hc : S.card = d := by simpa [S] using hv
    have hs_neighborhood := Erdos151.Pack_Clique151Pivot_good_neighborhood G hg v
    have hd : Disjoint S X := by
      apply Finset.disjoint_left.mpr
      intro a ha hX
      exact mem_compl.mp hX (mem_insert_of_mem ha)
    have hm : ∀ U, h_Clique151Pivot_Good G U → U.card ≤ S.card := by
      intro U hU
      rw [hc]
      exact hno U ((Erdos151.Pack_Clique151Pivot_good_iff_free hg U).mp hU)
    have hlow (x : Fin n) (h : x ∈ X) :
        2 ≤ h_Clique151Pivot_cost G S x ∧ (h_Clique151Pivot_cost G S x ≤ 3 → ∃ s ∈ S, h_Clique151Pivot_pivot G S x s) := by
      apply Erdos151.Pack_Clique151Pivot_low_and_cover hs_neighborhood
      intro hh
      have hu := hm _ hh
      have hn : x ∉ S := fun hs => Finset.disjoint_left.mp hd hs h
      have large (U : Finset (Fin n)) (hU : ∀ a, a ∈ U ↔ a = x ∨ a ∈ S) : S.card < U.card := by
        have eqU : U = insert x S := by ext a; exact (hU a).trans mem_insert.symm
        rw [eqU,card_insert_of_notMem hn]
        omega
      exact (not_lt_of_ge hu) (large _ (fun a => @Finset.mem_insert (Fin n) (fun u w => Classical.propDecidable (u = w)) S a x))
    have h := Erdos151.Pack_Erdos151Pivot_pivot_count S X (h_Clique151Pivot_cost G S) (h_Clique151Pivot_pivot G S)
      (fun x h => (hlow x h).1)
      (fun x h => (hlow x h).2)
      (fun s hs => by simpa only [h_Clique151Pivot_pivot, h_Clique151Pivot_Good] using Erdos151.Pack_Clique151Pivot_fiber_cap G hg hd hm hs)
      (fun x hx h s hs p => by simpa only [h_Clique151Pivot_pivot, h_Clique151Pivot_Good] using Erdos151.Pack_Clique151Pivot_fiber_exclusive G hg hs_neighborhood hd hm hx h hs p)
    have hcost (x : Fin n) : h_Clique151Pivot_cost G S x =
        (S.filter (G.Adj x)).card + (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card := by
      unfold h_Clique151Pivot_cost
      apply congrArg₂ (· + ·) <;> apply congrArg Finset.card <;> ext s <;> simp only [Finset.mem_filter,h_Clique151Pivot_Bare]
    rw [hc] at h
    simpa only [hcost] using h

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_localRank_both_signs :
  ∀ {E : Type} (s : Finset E) (z : E → ℚ)
      (htot : ∑ i ∈ s, z i = 0) (hnz : ∃ i ∈ s, z i ≠ 0),
  (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
  have helper {E : Type} (s : Finset E) (z : E → ℚ)
      (htot : ∑ i ∈ s, z i = 0) (hnz : ∃ i ∈ s, z i ≠ 0) :
      (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
    obtain ⟨i, hi, hne⟩ := hnz
    constructor
    · by_contra! hle
      have hneg : ∑ j ∈ s, -z j = 0 := by simp [htot]
      have h0 := (sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (hle j hj))).mp hneg i hi
      exact hne (neg_eq_zero.mp h0)
    · by_contra! hge
      exact hne ((sum_eq_zero_iff_of_nonneg hge).mp htot i hi)

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_OMA_restricted_row_density :
  ∀ {E T : Type} [Fintype E] [Fintype T] (row : T → Finset E)
      (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
      (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
        (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
      (S : Finset E),
  S.card ≤ (univ.filter (fun t => ¬ Disjoint (row t) S)).card := by
  have helper {E T : Type} [Fintype E] [Fintype T] (row : T → Finset E)
      (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
      (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
        (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
      (S : Finset E) : S.card ≤ (univ.filter (fun t => ¬ Disjoint (row t) S)).card := by
    classical
    let U := univ.filter (fun t => ¬ Disjoint (row t) S)
    let weight (f : S → ℚ) (i : E) := if h : i ∈ S then f ⟨i,h⟩ else 0
    let A : (S → ℚ) →ₗ[ℚ] (U → ℚ) :=
      { toFun := fun f t => ∑ i ∈ row t, weight f i
        map_add' := by
          intro f g
          ext t
          change (∑ i ∈ row t, weight (f + g) i) = (∑ i ∈ row t, weight f i) + ∑ i ∈ row t, weight g i
          rw [← Finset.sum_add_distrib]
          apply sum_congr rfl
          intro i hi
          by_cases h : i ∈ S <;> simp [weight,h]
        map_smul' := by
          intro r f
          ext t
          change (∑ i ∈ row t, weight (r • f) i) = r * ∑ i ∈ row t, weight f i
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro i hi
          by_cases h : i ∈ S <;> simp [weight,h] }
    have htriv : ∀ z, A z = 0 → z = 0 := by
      intro z hz
      by_contra hne
      obtain ⟨e, he⟩ : ∃ e, z e ≠ 0 := by
        by_contra! hall
        exact hne (funext hall)
      have he' : weight z e ≠ 0 := by simpa [weight,e.property] using he
      obtain ⟨c, hc⟩ := hmin e
      let c' (i : E) : Bool := if weight z i = 0 then c i else decide (0 < weight z i)
      apply hram
      refine ⟨c', fun t => ?_⟩
      by_cases h0 : ∀ i ∈ row t, weight z i = 0
      · obtain ⟨⟨i, hi, hci⟩, ⟨j, hj, hcj⟩⟩ := hc t (fun h => he' (h0 e h))
        exact ⟨⟨i, hi, by simp [c', h0 i hi, hci]⟩, ⟨j, hj, by simp [c', h0 j hj, hcj]⟩⟩
      · push Not at h0
        obtain ⟨i,hi,hzi⟩ := h0
        have his : i ∈ S := by by_contra hn; simp [weight,hn] at hzi
        have ht : t ∈ U := mem_filter.mpr ⟨mem_univ _, fun h => disjoint_left.mp h hi his⟩
        have hsum : ∑ x ∈ row t, weight z x = 0 := congrFun hz ⟨t,ht⟩
        obtain ⟨⟨i, hi, hpos⟩, ⟨j, hj, hneg⟩⟩ := Erdos151.Pack_localRank_both_signs (row t) (weight z) hsum ⟨i,hi,hzi⟩
        exact ⟨⟨i, hi, by simp [c', hpos.ne', hpos]⟩, ⟨j, hj, by simp [c', hneg.ne, hneg.not_gt]⟩⟩
    have hinj : Function.Injective A := fun x y hxy =>
      sub_eq_zero.mp (htriv (x - y) (by simp [map_sub, hxy]))
    simpa only [Module.finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hinj

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_hmem_pairs :
  let h_Clique151Rank_pairs {n : ℕ} (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)

  ∀ {n : ℕ} {t : Finset (Fin n)} {a b : Fin n},
  s(a, b) ∈ h_Clique151Rank_pairs t ↔ a ∈ t ∧ b ∈ t ∧ a ≠ b := by
  let h_Clique151Rank_pairs {n : ℕ} (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)

  have helper {n : ℕ} {t : Finset (Fin n)} {a b : Fin n} :
      s(a, b) ∈ h_Clique151Rank_pairs t ↔ a ∈ t ∧ b ∈ t ∧ a ≠ b := by simp [h_Clique151Rank_pairs, and_assoc]

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_hpairs_edge :
  let h_Clique151Rank_CT {n : ℕ} (C : SimpleGraph (Fin n)) := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}

  let h_Clique151Rank_pairs {n : ℕ} (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)

  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (t : h_Clique151Rank_CT C) {e : Sym2 (Fin n)} (he : e ∈ h_Clique151Rank_pairs t.val),
  e ∈ C.edgeFinset := by
  let h_Clique151Rank_CT {n : ℕ} (C : SimpleGraph (Fin n)) := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}

  let h_Clique151Rank_pairs {n : ℕ} (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)

  have helper {n : ℕ} (C : SimpleGraph (Fin n)) (t : h_Clique151Rank_CT C) {e : Sym2 (Fin n)} (he : e ∈ h_Clique151Rank_pairs t.val) : e ∈ C.edgeFinset := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨ha, hb, hab⟩ := Erdos151.Pack_Clique151Rank_hmem_pairs.mp he
      have ht3 : C.IsNClique 3 t.val := (C.mem_cliqueFinset_iff).mp t.property
      exact C.mem_edgeFinset.mpr (ht3.1 ha hb hab)

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_harrow :
  let h_OMA_TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

  let h_Clique151Rank_CE {n : ℕ} (C : SimpleGraph (Fin n)) := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}

  let h_Clique151Rank_CT {n : ℕ} (C : SimpleGraph (Fin n)) := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}

  let h_Clique151Rank_pairs {n : ℕ} (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)

  let h_Clique151Rank_row {n : ℕ} (C : SimpleGraph (Fin n)) (t : h_Clique151Rank_CT C) : Finset (h_Clique151Rank_CE C) := (h_Clique151Rank_pairs t.val).subtype (· ∈ C.edgeFinset)

  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (h : ¬ h_OMA_TriangleEdgeColorable C),
  ¬ ∃ c : h_Clique151Rank_CE C → Bool, ∀ t : h_Clique151Rank_CT C,
     (∃ i ∈ h_Clique151Rank_row C t, c i = true) ∧ ∃ j ∈ h_Clique151Rank_row C t, c j = false := by
  let h_OMA_TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

  let h_Clique151Rank_CE {n : ℕ} (C : SimpleGraph (Fin n)) := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}

  let h_Clique151Rank_CT {n : ℕ} (C : SimpleGraph (Fin n)) := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}

  let h_Clique151Rank_pairs {n : ℕ} (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)

  let h_Clique151Rank_row {n : ℕ} (C : SimpleGraph (Fin n)) (t : h_Clique151Rank_CT C) : Finset (h_Clique151Rank_CE C) := (h_Clique151Rank_pairs t.val).subtype (· ∈ C.edgeFinset)

  have helper {n : ℕ} (C : SimpleGraph (Fin n)) (h : ¬ h_OMA_TriangleEdgeColorable C) :
      ¬ ∃ c : h_Clique151Rank_CE C → Bool, ∀ t : h_Clique151Rank_CT C,
         (∃ i ∈ h_Clique151Rank_row C t, c i = true) ∧ ∃ j ∈ h_Clique151Rank_row C t, c j = false := by
    classical
    rintro ⟨c, hc⟩
    apply h
    refine ⟨fun e => if h : e ∈ C.edgeFinset then c ⟨e, h⟩ else false, fun t ht => ?_⟩
    let t' : h_Clique151Rank_CT C := ⟨t, C.mem_cliqueFinset_iff.mpr ht⟩
    obtain ⟨⟨⟨e, he⟩, her, hce⟩, ⟨⟨f, hf⟩, hfr, hcf⟩⟩ := hc t'
    have hep : e ∈ h_Clique151Rank_pairs t := Finset.mem_subtype.mp her
    have hfp : f ∈ h_Clique151Rank_pairs t := Finset.mem_subtype.mp hfr
    constructor
    · induction e using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨ha, hb, hab⟩ := Erdos151.Pack_Clique151Rank_hmem_pairs.mp hep
        exact ⟨a, ha, b, hb, hab, by simpa [he] using hce⟩
    · induction f using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨ha, hb, hab⟩ := Erdos151.Pack_Clique151Rank_hmem_pairs.mp hfp
        exact ⟨a, ha, b, hb, hab, by simpa [hf] using hcf⟩

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_deletion :
  let h_OMA_TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

  let h_Clique151Rank_CE {n : ℕ} (C : SimpleGraph (Fin n)) := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}

  let h_Clique151Rank_CT {n : ℕ} (C : SimpleGraph (Fin n)) := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}

  let h_Clique151Rank_pairs {n : ℕ} (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)

  let h_Clique151Rank_row {n : ℕ} (C : SimpleGraph (Fin n)) (t : h_Clique151Rank_CT C) : Finset (h_Clique151Rank_CE C) := (h_Clique151Rank_pairs t.val).subtype (· ∈ C.edgeFinset)

  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (hdelE : ∀ e ∈ C.edgeSet, h_OMA_TriangleEdgeColorable (C.deleteEdges {e})),
  ∀ e : h_Clique151Rank_CE C, ∃ c : h_Clique151Rank_CE C → Bool, ∀ t : h_Clique151Rank_CT C, e ∉ h_Clique151Rank_row C t →
    (∃ i ∈ h_Clique151Rank_row C t, c i = true) ∧ ∃ j ∈ h_Clique151Rank_row C t, c j = false := by
  let h_OMA_TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

  let h_Clique151Rank_CE {n : ℕ} (C : SimpleGraph (Fin n)) := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}

  let h_Clique151Rank_CT {n : ℕ} (C : SimpleGraph (Fin n)) := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}

  let h_Clique151Rank_pairs {n : ℕ} (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)

  let h_Clique151Rank_row {n : ℕ} (C : SimpleGraph (Fin n)) (t : h_Clique151Rank_CT C) : Finset (h_Clique151Rank_CE C) := (h_Clique151Rank_pairs t.val).subtype (· ∈ C.edgeFinset)

  have helper {n : ℕ} (C : SimpleGraph (Fin n)) (hdelE : ∀ e ∈ C.edgeSet, h_OMA_TriangleEdgeColorable (C.deleteEdges {e})) :
      ∀ e : h_Clique151Rank_CE C, ∃ c : h_Clique151Rank_CE C → Bool, ∀ t : h_Clique151Rank_CT C, e ∉ h_Clique151Rank_row C t →
        (∃ i ∈ h_Clique151Rank_row C t, c i = true) ∧ ∃ j ∈ h_Clique151Rank_row C t, c j = false := by
    classical
    intro e
    obtain ⟨c, hc⟩ := hdelE e.val (C.mem_edgeFinset.mp e.property)
    refine ⟨fun x => c x.val, fun t hnot => ?_⟩
    have ht3 : C.IsNClique 3 t.val := C.mem_cliqueFinset_iff.mp t.property
    have hsurv : (C.deleteEdges {e.val}).IsNClique 3 t.val := by
      refine ⟨?_, ht3.2⟩
      intro a ha b hb hab
      refine SimpleGraph.deleteEdges_adj.mpr ⟨ht3.1 ha hb hab, ?_⟩
      intro heq
      change s(a, b) = e.val at heq
      apply hnot
      refine Finset.mem_subtype.mpr ?_
      rw [← heq]
      exact Erdos151.Pack_Clique151Rank_hmem_pairs.mpr ⟨ha, hb, hab⟩
    obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨a', ha', b', hb', hab', hfalse⟩⟩ := hc t.val hsurv
    have hp1 : s(a, b) ∈ h_Clique151Rank_pairs t.val := Erdos151.Pack_Clique151Rank_hmem_pairs.mpr ⟨ha, hb, hab⟩
    have hp2 : s(a', b') ∈ h_Clique151Rank_pairs t.val := Erdos151.Pack_Clique151Rank_hmem_pairs.mpr ⟨ha', hb', hab'⟩
    exact ⟨⟨⟨s(a, b), Erdos151.Pack_Clique151Rank_hpairs_edge C t hp1⟩, Finset.mem_subtype.mpr hp1, htrue⟩,
           ⟨⟨s(a', b'), Erdos151.Pack_Clique151Rank_hpairs_edge C t hp2⟩, Finset.mem_subtype.mpr hp2, hfalse⟩⟩

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_selCard :
  let h_Clique151Rank_CE {n : ℕ} (C : SimpleGraph (Fin n)) := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}

  let h_Clique151Rank_selected {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)

  let h_Clique151Rank_selSub {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (h_Clique151Rank_CE C) := (h_Clique151Rank_selected C A).subtype (· ∈ C.edgeFinset)

  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)),
  (h_Clique151Rank_selSub C A).card = (h_Clique151Rank_selected C A).card := by
  let h_Clique151Rank_CE {n : ℕ} (C : SimpleGraph (Fin n)) := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}

  let h_Clique151Rank_selected {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)

  let h_Clique151Rank_selSub {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (h_Clique151Rank_CE C) := (h_Clique151Rank_selected C A).subtype (· ∈ C.edgeFinset)

  have helper {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : (h_Clique151Rank_selSub C A).card = (h_Clique151Rank_selected C A).card := by
    classical
    have hs : ∀ e ∈ h_Clique151Rank_selected C A, e ∈ C.edgeFinset := fun _ he => (mem_filter.mp he).1
    calc
      (h_Clique151Rank_selSub C A).card = ((h_Clique151Rank_selected C A).filter (· ∈ C.edgeFinset)).card := card_subtype _ _
      _ = _ := congrArg Finset.card (filter_eq_self.mpr hs)

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_mapHitFrom :
  let h_Clique151Rank_CE {n : ℕ} (C : SimpleGraph (Fin n)) := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}

  let h_Clique151Rank_CT {n : ℕ} (C : SimpleGraph (Fin n)) := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}

  let h_Clique151Rank_pairs {n : ℕ} (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)

  let h_Clique151Rank_row {n : ℕ} (C : SimpleGraph (Fin n)) (t : h_Clique151Rank_CT C) : Finset (h_Clique151Rank_CE C) := (h_Clique151Rank_pairs t.val).subtype (· ∈ C.edgeFinset)

  let h_Clique151Rank_selected {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)

  let h_Clique151Rank_selSub {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (h_Clique151Rank_CE C) := (h_Clique151Rank_selected C A).subtype (· ∈ C.edgeFinset)

  let h_Clique151Rank_trHit {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) := (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t A)

  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u : h_Clique151Rank_CT C) (hn : ¬ Disjoint (h_Clique151Rank_row C u) (h_Clique151Rank_selSub C A)),
  u.val ∈ h_Clique151Rank_trHit C A := by
  let h_Clique151Rank_CE {n : ℕ} (C : SimpleGraph (Fin n)) := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}

  let h_Clique151Rank_CT {n : ℕ} (C : SimpleGraph (Fin n)) := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}

  let h_Clique151Rank_pairs {n : ℕ} (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)

  let h_Clique151Rank_row {n : ℕ} (C : SimpleGraph (Fin n)) (t : h_Clique151Rank_CT C) : Finset (h_Clique151Rank_CE C) := (h_Clique151Rank_pairs t.val).subtype (· ∈ C.edgeFinset)

  let h_Clique151Rank_selected {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)

  let h_Clique151Rank_selSub {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (h_Clique151Rank_CE C) := (h_Clique151Rank_selected C A).subtype (· ∈ C.edgeFinset)

  let h_Clique151Rank_trHit {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) := (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t A)

  have helper {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u : h_Clique151Rank_CT C) (hn : ¬ Disjoint (h_Clique151Rank_row C u) (h_Clique151Rank_selSub C A)) : u.val ∈ h_Clique151Rank_trHit C A := by
    classical
    obtain ⟨e,her,hes⟩ := Finset.not_disjoint_iff.mp hn
    have he0 : e.val ∈ h_Clique151Rank_selected C A := mem_subtype.mp hes
    have hx : ∃ a ∈ A, a ∈ e.val := (mem_filter.mp he0).2
    obtain ⟨a,haA,hae⟩ := hx
    have hep : e.val ∈ h_Clique151Rank_pairs u.val := mem_subtype.mp her
    have hep' : e.val ∈ u.val.sym2 := (mem_filter.mp hep).1
    have hat : a ∈ u.val := Finset.mem_sym2_iff.mp hep' a hae
    exact Finset.mem_filter.mpr ⟨u.property, fun hd => disjoint_left.mp hd hat haA⟩

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_OMA_restricted_row_density_mapped :
  ∀ {E T Z : Type} [Fintype E] [Fintype T]
      (row : T → Finset E)
      (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
      (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
         (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
      (S : Finset E) (V : Finset Z) (f : T → Z) (hf : Function.Injective f)
      (hm : ∀ t, ¬ Disjoint (row t) S → f t ∈ V),
  S.card ≤ V.card := by
  have helper {E T Z : Type} [Fintype E] [Fintype T]
      (row : T → Finset E)
      (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
      (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
         (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
      (S : Finset E) (V : Finset Z) (f : T → Z) (hf : Function.Injective f)
      (hm : ∀ t, ¬ Disjoint (row t) S → f t ∈ V) : S.card ≤ V.card := by
    classical
    apply (Erdos151.Pack_OMA_restricted_row_density row hram hmin S).trans
    apply Finset.card_le_card_of_injOn f
    · intro t ht
      exact hm t (Finset.mem_filter.mp ht).2
    · exact hf.injOn

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_OMA_ramsey_core_incident_triangle_count :
  let h_OMA_TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

  let h_Clique151Rank_selected {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)

  let h_Clique151Rank_trHit {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) := (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t A)

  ∀ {n : ℕ} (C : SimpleGraph (Fin n))
      (hramC : ¬ h_OMA_TriangleEdgeColorable C)
      (hdelE : ∀ e ∈ C.edgeSet, h_OMA_TriangleEdgeColorable (C.deleteEdges {e}))
      (A : Finset (Fin n)),
  (h_Clique151Rank_selected C A).card ≤ (h_Clique151Rank_trHit C A).card := by
  let h_OMA_TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

  let h_Clique151Rank_CE {n : ℕ} (C : SimpleGraph (Fin n)) := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}

  let h_Clique151Rank_CT {n : ℕ} (C : SimpleGraph (Fin n)) := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}

  let h_Clique151Rank_pairs {n : ℕ} (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)

  let h_Clique151Rank_row {n : ℕ} (C : SimpleGraph (Fin n)) (t : h_Clique151Rank_CT C) : Finset (h_Clique151Rank_CE C) := (h_Clique151Rank_pairs t.val).subtype (· ∈ C.edgeFinset)

  let h_Clique151Rank_selected {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)

  let h_Clique151Rank_selSub {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (h_Clique151Rank_CE C) := (h_Clique151Rank_selected C A).subtype (· ∈ C.edgeFinset)

  let h_Clique151Rank_trHit {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) := (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t A)

  have helper {n : ℕ} (C : SimpleGraph (Fin n))
      (hramC : ¬ h_OMA_TriangleEdgeColorable C)
      (hdelE : ∀ e ∈ C.edgeSet, h_OMA_TriangleEdgeColorable (C.deleteEdges {e}))
      (A : Finset (Fin n)) :
      (h_Clique151Rank_selected C A).card ≤ (h_Clique151Rank_trHit C A).card := by
    classical
    apply (Erdos151.Pack_Clique151Rank_selCard C A).symm.le.trans
    exact @Erdos151.Pack_OMA_restricted_row_density_mapped (h_Clique151Rank_CE C) (h_Clique151Rank_CT C) (Finset (Fin n))
      (Finset.Subtype.fintype C.edgeFinset) (Finset.Subtype.fintype (C.cliqueFinset 3))
      (h_Clique151Rank_row C) (Erdos151.Pack_Clique151Rank_harrow C hramC) (Erdos151.Pack_Clique151Rank_deletion C hdelE) (h_Clique151Rank_selSub C A) (h_Clique151Rank_trHit C A)
      Subtype.val Subtype.val_injective (Erdos151.Pack_Clique151Rank_mapHitFrom C A)

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_card_plus_deficit :
  ∀ {T : Type} (D : Finset T) (f : T → ℕ) (k : ℕ)
      (h : ∀ t ∈ D, f t = k ∨ f t = k+1),
  (∑ t ∈ D, f t) + (D.filter (fun t => f t = k)).card = (k+1)*D.card := by
  have helper {T : Type} (D : Finset T) (f : T → ℕ) (k : ℕ)
      (h : ∀ t ∈ D, f t = k ∨ f t = k+1) :
      (∑ t ∈ D, f t) + (D.filter (fun t => f t = k)).card = (k+1)*D.card := by
    classical
    induction D using Finset.induction_on with
    | empty => simp
    | @insert i D hi ih =>
      have hm := h i (mem_insert_self _ _)
      have hh : ∀ t ∈ D, f t = k ∨ f t = k+1 := fun t ht => h t (mem_insert_of_mem ht)
      have hsum := ih hh
      have hni : i ∉ D.filter (fun t => f t = k) := fun ht => hi (mem_filter.mp ht).1
      rcases hm with hm|hm <;> simp [Finset.filter_insert, hi,hm,hni,Nat.mul_add] <;> omega

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_sum_incidence :
  ∀ {V T : Type} (A : Finset V) (D : Finset T)
      (r : V → T → Prop) [∀ v t, Decidable (r v t)],
  (∑ a ∈ A, (D.filter (r a)).card) = ∑ t ∈ D, (A.filter (fun a => r a t)).card := by
  have helper {V T : Type} (A : Finset V) (D : Finset T)
      (r : V → T → Prop) [∀ v t, Decidable (r v t)] :
      (∑ a ∈ A, (D.filter (r a)).card) = ∑ t ∈ D, (A.filter (fun a => r a t)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_selected_edge_identity :
  let h_Clique151Rank_selected {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)

  let h_Clique151Rank_endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
    A.filter (fun a => a ∈ e)

  let h_Clique151Rank_crossEdges {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
    (h_Clique151Rank_selected C A).filter (fun e => (h_Clique151Rank_endsIn A e).card = 1)

  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)),
  (∑ a ∈ A, C.degree a) + (h_Clique151Rank_crossEdges C A).card = 2*(h_Clique151Rank_selected C A).card := by
  let h_Clique151Rank_selected {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)

  let h_Clique151Rank_endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
    A.filter (fun a => a ∈ e)

  let h_Clique151Rank_crossEdges {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
    (h_Clique151Rank_selected C A).filter (fun e => (h_Clique151Rank_endsIn A e).card = 1)

  have helper {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
      (∑ a ∈ A, C.degree a) + (h_Clique151Rank_crossEdges C A).card = 2*(h_Clique151Rank_selected C A).card := by
    classical
    have hv (a : Fin n) (ha : a ∈ A) :
        C.degree a = ((h_Clique151Rank_selected C A).filter (fun e => a ∈ e)).card := by
      rw [← C.card_incidenceFinset_eq_degree, C.incidenceFinset_eq_filter]
      apply congrArg Finset.card
      ext e
      simp only [h_Clique151Rank_selected,mem_filter]
      constructor
      · intro ⟨he, hae⟩
        exact ⟨⟨he, a, ha, hae⟩, hae⟩
      · exact fun h => ⟨h.1.1,h.2⟩
    rw [sum_congr rfl hv, Erdos151.Pack_Clique151Rank_sum_incidence A (h_Clique151Rank_selected C A) (fun a e => a ∈ e)]
    apply Erdos151.Pack_Clique151Rank_card_plus_deficit (h_Clique151Rank_selected C A) (fun e => (h_Clique151Rank_endsIn A e).card) 1
    intro e he
    obtain ⟨he',⟨a,ha,hae⟩⟩ := mem_filter.mp he
    have pos : 0 < (h_Clique151Rank_endsIn A e).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hae⟩⟩
    have sub : h_Clique151Rank_endsIn A e ⊆ e.toFinset := fun _ h => Sym2.mem_toFinset.mpr (mem_filter.mp h).2
    have hb := card_le_card sub
    rw [Sym2.card_toFinset_of_not_isDiag e (C.not_isDiag_of_mem_edgeFinset he')] at hb
    omega

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_ends_of_edge :
  let h_Clique151Rank_endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
    A.filter (fun a => a ∈ e)

  ∀ {n : ℕ} (A : Finset (Fin n)) {a b : Fin n} (ha : a ∈ A) (hab : a ≠ b),
  (h_Clique151Rank_endsIn A s(a,b)).card = if b ∈ A then 2 else 1 := by
  let h_Clique151Rank_endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
    A.filter (fun a => a ∈ e)

  have helper {n : ℕ} (A : Finset (Fin n)) {a b : Fin n} (ha : a ∈ A) (hab : a ≠ b) :
      (h_Clique151Rank_endsIn A s(a,b)).card = if b ∈ A then 2 else 1 := by
    classical
    by_cases hb : b ∈ A
    · have heq : h_Clique151Rank_endsIn A s(a,b) = {a,b} := by
        ext v
        simp only [h_Clique151Rank_endsIn,mem_filter,Sym2.mem_iff,mem_insert,mem_singleton]
        exact ⟨And.right,fun h => ⟨h.elim (fun h => h ▸ ha) (fun h => h ▸ hb),h⟩⟩
      simp [heq,hb,hab]
    · have heq : h_Clique151Rank_endsIn A s(a,b) = {a} := by
        ext v
        simp only [h_Clique151Rank_endsIn,mem_filter,Sym2.mem_iff,mem_singleton]
        exact ⟨fun h => h.2.resolve_right (fun eq => hb (eq ▸ h.1)),
          fun eq => ⟨eq ▸ ha,Or.inl eq⟩⟩
      simp [heq,hb]

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_vertex_cross_card :
  let h_Clique151Rank_selected {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)

  let h_Clique151Rank_endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
    A.filter (fun a => a ∈ e)

  let h_Clique151Rank_crossEdges {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
    (h_Clique151Rank_selected C A).filter (fun e => (h_Clique151Rank_endsIn A e).card = 1)

  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) (a : Fin n) (ha : a ∈ A),
  ((C.neighborFinset a).filter (· ∉ A)).card =
    ((h_Clique151Rank_crossEdges C A).filter (fun e => a ∈ e)).card := by
  let h_Clique151Rank_selected {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)

  let h_Clique151Rank_endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
    A.filter (fun a => a ∈ e)

  let h_Clique151Rank_crossEdges {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
    (h_Clique151Rank_selected C A).filter (fun e => (h_Clique151Rank_endsIn A e).card = 1)

  have helper {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) (a : Fin n) (ha : a ∈ A) :
      ((C.neighborFinset a).filter (· ∉ A)).card =
        ((h_Clique151Rank_crossEdges C A).filter (fun e => a ∈ e)).card := by
    classical
    let embed : Fin n ↪ Sym2 (Fin n) := ⟨fun b => s(a,b),fun _ _ h => Sym2.congr_right.mp h⟩
    have eqs : ((C.neighborFinset a).filter (· ∉ A)).map embed =
        (h_Clique151Rank_crossEdges C A).filter (fun e => a ∈ e) := by
      ext e
      constructor
      · intro hm
        obtain ⟨b,hb,rfl⟩ := mem_map.mp hm
        obtain ⟨hnb,hba⟩ := mem_filter.mp hb
        have hab := (C.mem_neighborFinset a b).mp hnb
        have ham : a ∈ s(a,b) := Sym2.mem_iff.mpr (Or.inl rfl)
        have hs : s(a,b) ∈ h_Clique151Rank_selected C A := mem_filter.mpr ⟨C.mem_edgeFinset.mpr hab,a,ha,ham⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,by change (h_Clique151Rank_endsIn A s(a,b)).card = 1; rw [Erdos151.Pack_Clique151Rank_ends_of_edge A ha hab.ne, if_neg hba]⟩,ham⟩
      · intro h
        obtain ⟨hcross,hae⟩ := mem_filter.mp h
        obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp hae
        obtain ⟨hsel,hcard⟩ := mem_filter.mp hcross
        have hab : C.Adj a b := C.mem_edgeFinset.mp (mem_filter.mp hsel).1
        have hb : b ∉ A := by intro hbin; change (h_Clique151Rank_endsIn A s(a,b)).card = 1 at hcard; rw [Erdos151.Pack_Clique151Rank_ends_of_edge A ha hab.ne, if_pos hbin] at hcard; omega
        exact mem_map.mpr ⟨b,mem_filter.mpr ⟨(C.mem_neighborFinset a b).mpr hab,hb⟩,rfl⟩
    exact (card_map _).symm.trans (congrArg Finset.card eqs)

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_crossing_sum_identity :
  let h_Clique151Rank_selected {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)

  let h_Clique151Rank_endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
    A.filter (fun a => a ∈ e)

  let h_Clique151Rank_crossEdges {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
    (h_Clique151Rank_selected C A).filter (fun e => (h_Clique151Rank_endsIn A e).card = 1)

  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)),
  (∑ a ∈ A, ((C.neighborFinset a).filter (· ∉ A)).card) = (h_Clique151Rank_crossEdges C A).card := by
  let h_Clique151Rank_selected {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)

  let h_Clique151Rank_endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
    A.filter (fun a => a ∈ e)

  let h_Clique151Rank_crossEdges {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
    (h_Clique151Rank_selected C A).filter (fun e => (h_Clique151Rank_endsIn A e).card = 1)

  have helper {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
      (∑ a ∈ A, ((C.neighborFinset a).filter (· ∉ A)).card) = (h_Clique151Rank_crossEdges C A).card := by
    classical
    calc
      _ = ∑ a ∈ A, ((h_Clique151Rank_crossEdges C A).filter (fun e => a ∈ e)).card :=
        sum_congr rfl (Erdos151.Pack_Clique151Rank_vertex_cross_card C A)
      _ = ∑ e ∈ h_Clique151Rank_crossEdges C A, (h_Clique151Rank_endsIn A e).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (a : Fin n) (e : Sym2 (Fin n)) => a ∈ e)
      _ = ∑ _e ∈ h_Clique151Rank_crossEdges C A, 1 := sum_congr rfl (fun _ he => (mem_filter.mp he).2)
      _ = _ := by simp

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_local_low_pairs :
  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
      (a : Fin n) (ha : a ∈ A),
  (((C.cliqueFinset 3).filter (fun t => a ∈ t)).filter
    (fun t => (t.filter (· ∉ A)).card = 2)).card ≤
  ((C.neighborFinset a).filter (· ∉ A)).card.choose 2 := by
  have helper {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
      (a : Fin n) (ha : a ∈ A) :
      (((C.cliqueFinset 3).filter (fun t => a ∈ t)).filter
        (fun t => (t.filter (· ∉ A)).card = 2)).card ≤
      ((C.neighborFinset a).filter (· ∉ A)).card.choose 2 := by
    classical
    rw [← Finset.card_powersetCard]
    apply Finset.card_le_card_of_injOn (fun t => t.erase a)
    · intro t h
      obtain ⟨ht,hcount⟩ := Finset.mem_filter.mp h
      obtain ⟨htri,hat⟩ := Finset.mem_filter.mp ht
      obtain ⟨hcl,hcard⟩ := C.mem_cliqueFinset_iff.mp htri
      have htwo : (t.erase a).card = 2 := by
        rw [Finset.card_erase_of_mem hat,hcard]
      have hsub : t.filter (· ∉ A) ⊆ t.erase a := by
        intro x hx
        obtain ⟨hxt,hxA⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_erase.mpr ⟨fun he => hxA (he ▸ ha),hxt⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      refine Finset.mem_powersetCard.mpr ⟨?_,htwo⟩
      intro x hx
      obtain ⟨hxa,hxt⟩ := Finset.mem_erase.mp hx
      have hxf : x ∈ t.filter (· ∉ A) := by rw [heq]; exact hx
      have hxA := (Finset.mem_filter.mp hxf).2
      exact Finset.mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr (hcl hat hxt hxa.symm),hxA⟩
    · intro t ht u hu htu
      apply Finset.erase_injOn' a _ _ htu
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_high_spokes_bound :
  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
      (a : Fin n) (ha : a ∈ A) (hc : C.degree a = 8)
      (htri : ∀ u, C.Adj a u → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w u ∧ C.Adj z a ∧ C.Adj z u),
  let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
  let r := ((C.neighborFinset a).filter (fun u => u ∉ A)).card
  (∑ t ∈ T, (t.filter (fun u => u ∉ A)).card) + 2*(8-r) ≤ 2*T.card := by
  have helper {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
      (a : Fin n) (ha : a ∈ A) (hc : C.degree a = 8)
      (htri : ∀ u, C.Adj a u → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w u ∧ C.Adj z a ∧ C.Adj z u) :
      let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
      let r := ((C.neighborFinset a).filter (fun u => u ∉ A)).card
      (∑ t ∈ T, (t.filter (fun u => u ∉ A)).card) + 2*(8-r) ≤ 2*T.card := by
    classical
    let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
    let H := (C.neighborFinset a).filter (fun u => u ∈ A)
    let r := ((C.neighborFinset a).filter (fun u => u ∉ A)).card
    have hcH : H.card + r = 8 := by
      simpa [H, r, hc] using
        (card_filter_add_card_filter_not (s := C.neighborFinset a) (fun u => u ∈ A))
    have hs (u : Fin n) (hu : u ∈ H) : 2 ≤ (T.filter (fun t => u ∈ t)).card := by
      have h : C.Adj a u := (C.mem_neighborFinset _ _).mp (mem_filter.mp hu).1
      obtain ⟨w,z,hwz,hw1,hw2,hz1,hz2⟩ := htri u h
      have he (x : Fin n) (hx1 : C.Adj x a) (hx2 : C.Adj x u) :
          ({a,u,x} : Finset (Fin n)) ∈ T.filter (fun t => u ∈ t) := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr ?_,by simp⟩,by simp⟩
        exact C.is3Clique_triple_iff.mpr ⟨h,hx1.symm,hx2.symm⟩
      refine one_lt_card.mpr ⟨_,he w hw1 hw2,_,he z hz1 hz2,?_⟩
      intro heq
      have hh : w ∈ ({a,u,z} : Finset (Fin n)) := heq ▸ (by simp : w ∈ ({a,u,w} : Finset (Fin n)))
      simpa [hw1.ne,hw2.ne,hwz] using hh
    have heach (t : Finset (Fin n)) (ht : t ∈ T) :
        (t.filter (fun u => u ∉ A)).card + (H.filter (fun u => u ∈ t)).card = 2 := by
      have hat := (mem_filter.mp ht).2
      have hct := C.mem_cliqueFinset_iff.mp (mem_filter.mp ht).1
      have hlow : t.filter (fun u => u ∉ A) = (t.erase a).filter (fun u => u ∉ A) := by
        ext u
        simp only [mem_filter,mem_erase]
        constructor
        · rintro ⟨hut,huA⟩
          exact ⟨⟨fun he => huA (he ▸ ha),hut⟩,huA⟩
        · exact fun h => ⟨h.1.2,h.2⟩
      have hhigh : H.filter (fun u => u ∈ t) = (t.erase a).filter (fun u => u ∈ A) := by
        ext u
        simp only [H,mem_filter,mem_erase,C.mem_neighborFinset]
        constructor
        · exact fun ⟨⟨hau,huA⟩,hut⟩ => ⟨⟨hau.ne.symm,hut⟩,huA⟩
        · exact fun ⟨⟨hua,hut⟩,huA⟩ => ⟨⟨hct.1 hat hut hua.symm,huA⟩,hut⟩
      rw [hlow,hhigh,Nat.add_comm,card_filter_add_card_filter_not,card_erase_of_mem hat,hct.2]
    have hdouble : (∑ u ∈ H, (T.filter (fun t => u ∈ t)).card) =
        ∑ t ∈ T, (H.filter (fun u => u ∈ t)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (u : Fin n) (t : Finset (Fin n)) => u ∈ t)
    have hsum := sum_le_sum hs
    rw [hdouble] at hsum
    simp only [sum_const,smul_eq_mul] at hsum
    have heq := sum_congr rfl heach
    rw [sum_add_distrib] at heq
    simp only [sum_const, smul_eq_mul] at heq
    change (∑ t ∈ T, (t.filter (fun u => u ∉ A)).card) + 2*(8-r) ≤ 2*T.card
    omega

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_local_weight_sum :
  let h_Clique151Rank_triangleWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
    2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)

  ∀ {n : ℕ} (A : Finset (Fin n)) (T : Finset (Finset (Fin n))),
  (∑ t ∈ T, h_Clique151Rank_triangleWeight A t) =
    2*T.card + (∑ t ∈ T, (t.filter (· ∉ A)).card) +
    2*(T.filter (fun t => (t.filter (· ∉ A)).card = 2)).card := by
  let h_Clique151Rank_triangleWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
    2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)

  have helper {n : ℕ} (A : Finset (Fin n)) (T : Finset (Finset (Fin n))) :
      (∑ t ∈ T, h_Clique151Rank_triangleWeight A t) =
        2*T.card + (∑ t ∈ T, (t.filter (· ∉ A)).card) +
        2*(T.filter (fun t => (t.filter (· ∉ A)).card = 2)).card := by
    classical
    simp only [h_Clique151Rank_triangleWeight,sum_add_distrib]
    rw [←sum_filter]
    simp [Nat.mul_comm]

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_global_weight_sum :
  let h_Clique151Rank_trHit {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) := (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t A)

  let h_Clique151Rank_triangleWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
    2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)

  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)),
  (∑ a ∈ A, ∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), h_Clique151Rank_triangleWeight A t) =
    6*(h_Clique151Rank_trHit C A).card := by
  let h_Clique151Rank_trHit {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) := (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t A)

  let h_Clique151Rank_triangleWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
    2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)

  have helper {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
      (∑ a ∈ A, ∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), h_Clique151Rank_triangleWeight A t) =
        6*(h_Clique151Rank_trHit C A).card := by
    classical
    have heq (a : Fin n) (ha : a ∈ A) : (C.cliqueFinset 3).filter (fun t => a ∈ t) =
        (h_Clique151Rank_trHit C A).filter (fun t => a ∈ t) := by
      ext t
      simp only [h_Clique151Rank_trHit,mem_filter]
      exact ⟨fun h => ⟨⟨h.1, fun hd => disjoint_left.mp hd h.2 ha⟩,h.2⟩,
        fun h => ⟨h.1.1,h.2⟩⟩
    have dbl : (∑ a ∈ A, ∑ t ∈ (h_Clique151Rank_trHit C A).filter (fun t => a ∈ t), h_Clique151Rank_triangleWeight A t) =
         ∑ t ∈ h_Clique151Rank_trHit C A, ∑ a ∈ (A.filter (fun a => a ∈ t)), h_Clique151Rank_triangleWeight A t :=
      sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow (fun (a : Fin n) (t : Finset (Fin n)) => a ∈ t)
        (fun _ t => h_Clique151Rank_triangleWeight A t)
    calc
      _ = _ := sum_congr rfl (fun a ha => by rw [heq a ha])
      _ = _ := dbl
      _ = ∑ _t ∈ h_Clique151Rank_trHit C A, 6 := by
        apply sum_congr rfl
        intro t ht
        have hc := (C.mem_cliqueFinset_iff.mp (mem_filter.mp ht).1).2
        obtain ⟨a,hat,haa⟩ := not_disjoint_iff.mp (mem_filter.mp ht).2
        have haPos : 0 < (A.filter (fun x => x ∈ t)).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨haa,hat⟩⟩
        have ksum := card_filter_add_card_filter_not (s:=t) (fun b => b ∈ A)
        have commute : t.filter (· ∈ A) = A.filter (· ∈ t) := by ext; simp [and_comm]
        rw [commute,hc] at ksum
        have kcases : (t.filter (· ∉ A)).card = 0 ∨ (t.filter (· ∉ A)).card = 1 ∨ (t.filter (· ∉ A)).card = 2 := by omega
        rcases kcases with hk|hk|hk
        · have hi : (A.filter (· ∈ t)).card = 3 := by omega
          simp [h_Clique151Rank_triangleWeight,hk,hi]
        · have hi : (A.filter (· ∈ t)).card = 2 := by omega
          simp [h_Clique151Rank_triangleWeight,hk,hi]
        · have hi : (A.filter (· ∈ t)).card = 1 := by omega
          simp [h_Clique151Rank_triangleWeight,hk,hi]
      _ = _ := by simp [Nat.mul_comm]

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_exists_maximal_tf :
  let h_FullNeighborhood_Threshold13Support_TF (G : SimpleGraph (Fin 7)) : Prop :=
    ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → False

  let h_FullNeighborhood_Threshold13Support_Saturated (G : SimpleGraph (Fin 7)) : Prop :=
    ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z

  ∀ (k : ℕ) (L : SimpleGraph (Fin k))
      (hk : k ≤ 7) (ht : L.CliqueFree 3),
  ∃ (f : Fin k ↪ (Fin 7)) (M : SimpleGraph (Fin 7)),
    h_FullNeighborhood_Threshold13Support_TF M ∧ h_FullNeighborhood_Threshold13Support_Saturated M ∧ ∀ x y, L.Adj x y → M.Adj (f x) (f y) := by
  let h_FullNeighborhood_Threshold13Support_TF (G : SimpleGraph (Fin 7)) : Prop :=
    ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → False

  let h_FullNeighborhood_Threshold13Support_Saturated (G : SimpleGraph (Fin 7)) : Prop :=
    ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z

  have helper (k : ℕ) (L : SimpleGraph (Fin k))
      (hk : k ≤ 7) (ht : L.CliqueFree 3) :
      ∃ (f : Fin k ↪ (Fin 7)) (M : SimpleGraph (Fin 7)),
        h_FullNeighborhood_Threshold13Support_TF M ∧ h_FullNeighborhood_Threshold13Support_Saturated M ∧ ∀ x y, L.Adj x y → M.Adj (f x) (f y) := by
    classical
      let f : Fin k ↪ (Fin 7) :=
        ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
      let B : (Fin 7) → (Fin 7) → Prop :=
        fun x y => ∃ i j, f i = x ∧ f j = y ∧ L.Adj i j
      have hBsym : ∀ x y, B x y → B y x := by
        intro x y h
        rcases h with ⟨i, j, hix, hjy, hij⟩
        exact ⟨j, i, hjy, hix, L.symm.symm i j hij⟩
      have hBloopy : ∀ x, ¬ B x x := by
        intro x h
        rcases h with ⟨i, j, hix, hjx, hij⟩
        have heq : i = j := f.injective (hix.trans hjx.symm)
        subst j
        exact L.loopless.irrefl i hij
      have hBtf : ∀ x y z, B x y → B y z → B z x → False := by
        intro x y z hxy hyz hzx
        rcases hxy with ⟨i, j, hix, hjy, hij⟩
        rcases hyz with ⟨j', l, hj'y, hlz, hjl⟩
        rcases hzx with ⟨l', i', hl'z, hix', hli⟩
        have hj : j = j' := f.injective (hjy.trans hj'y.symm)
        have hl : l = l' := f.injective (hlz.trans hl'z.symm)
        have hi : i' = i := f.injective (hix'.trans hix.symm)
        subst j'
        subst l'
        subst i'
        have hneij : i ≠ j := by
          intro heq
          subst j
          exact L.loopless.irrefl i hij
        have hnejl : j ≠ l := by
          intro heq
          subst l
          exact L.loopless.irrefl j hjl
        have hneil : i ≠ l := by
          intro heq
          subst l
          exact L.loopless.irrefl i hli
        have hji : L.Adj j i := L.symm.symm i j hij
        have hlj : L.Adj l j := L.symm.symm j l hjl
        have hil : L.Adj i l := L.symm.symm l i hli
        have hClique : L.IsClique (↑({i, j, l} : Finset (Fin k))) := by
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;>
            rcases hb with rfl | rfl | rfl <;>
            first
            | exact False.elim (hab rfl)
            | exact hij
            | exact hji
            | exact hjl
            | exact hlj
            | exact hli
            | exact hil
        have hcard : ({i, j, l} : Finset (Fin k)).card = 3 := by
          simp [hneij, hnejl, hneil, ne_comm]
        have hNC : L.IsNClique 3 ({i, j, l} : Finset (Fin k)) :=
          ⟨hClique, hcard⟩
        exact (ht {i, j, l}) hNC
      let S₀ : Finset ((Fin 7) × (Fin 7)) := Finset.univ.filter fun p => B p.1 p.2
      have hS₀sym : ∀ x y, (x, y) ∈ S₀ → (y, x) ∈ S₀ := by
        intro x y h
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, hBsym x y (Finset.mem_filter.mp h).2⟩
      have hS₀loop : ∀ x, (x, x) ∉ S₀ := by
        intro x h
        exact hBloopy x (Finset.mem_filter.mp h).2
      have hS₀tf : ∀ x y z, (x, y) ∈ S₀ → (y, z) ∈ S₀ → (z, x) ∈ S₀ → False := by
        intro x y z hxy hyz hzx
        exact hBtf x y z
          (Finset.mem_filter.mp hxy).2
          (Finset.mem_filter.mp hyz).2
          (Finset.mem_filter.mp hzx).2
      have hS₀base : ∀ i j, L.Adj i j → (f i, f j) ∈ S₀ := by
        intro i j hij
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, ⟨i, j, rfl, rfl, hij⟩⟩
      let Good (s : Finset ((Fin 7) × (Fin 7))) : Prop :=
        (∀ x y, (x, y) ∈ s → (y, x) ∈ s) ∧
        (∀ x, (x, x) ∉ s) ∧
        (∀ x y z, (x, y) ∈ s → (y, z) ∈ s → (z, x) ∈ s → False) ∧
        (∀ i j, L.Adj i j → (f i, f j) ∈ s)
      let C : Finset (Finset ((Fin 7) × (Fin 7))) := Finset.univ.powerset.filter Good
      have hC : C.Nonempty := by
        refine ⟨S₀, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_powerset.mpr (by intro p hp; exact Finset.mem_univ p)
        · exact ⟨hS₀sym, hS₀loop, hS₀tf, hS₀base⟩
      have hnset : (C.image Finset.card).Nonempty := by
        rcases hC with ⟨s, hs⟩
        exact ⟨s.card, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩
      let n : ℕ := (C.image Finset.card).max' hnset
      have hnmem : n ∈ C.image Finset.card := Finset.max'_mem _ _
      obtain ⟨S, hSC, hSn⟩ := Finset.mem_image.mp hnmem
      have hSgood : Good S := (Finset.mem_filter.mp hSC).2
      have hSmax (T : Finset ((Fin 7) × (Fin 7))) (hT : Good T) : T.card ≤ S.card := by
        have hTm : T ∈ C := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (by intro p hp; exact Finset.mem_univ p), hT⟩
        have hcard : T.card ∈ C.image Finset.card :=
          Finset.mem_image.mpr ⟨T, hTm, rfl⟩
        calc
          T.card ≤ n := Finset.le_max' _ _ hcard
          _ = S.card := hSn.symm
      let M : SimpleGraph (Fin 7) :=
        { Adj := fun x y => (x, y) ∈ S
          symm := ⟨by
            intro x y h
            exact hSgood.1 x y h⟩
          loopless := ⟨by
            intro x h
            exact hSgood.2.1 x h⟩ }
      refine ⟨f, M, ?_, ?_, ?_⟩
      · intro x y z hxy hyz hzx
        exact hSgood.2.2.1 x y z hxy hyz hzx
      · intro x y hxy hnot
        by_contra hsat
        have hNoCommon : ∀ z, ¬ ((x, z) ∈ S ∧ (y, z) ∈ S) := by
          intro z hz
          apply hsat
          exact ⟨z, by simpa [M] using hz.1, by simpa [M] using hz.2⟩
        let T : Finset ((Fin 7) × (Fin 7)) := S ∪ {(x, y), (y, x)}
        let Extra (a b : (Fin 7)) : Prop :=
          (a = x ∧ b = y) ∨ (a = y ∧ b = x)
        have memT (a b : (Fin 7)) :
            (a, b) ∈ T ↔ (a, b) ∈ S ∨ Extra a b := by
          simp [T, Extra, Prod.mk.injEq] <;> tauto
        have hextra (a b : (Fin 7)) : Extra a b → Extra b a := by
          intro h
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inr ⟨hb, ha⟩
          · exact Or.inl ⟨hb, ha⟩
        have hTloop : ∀ a, (a, a) ∉ T := by
          intro a ha
          rcases (memT a a).mp ha with hs | he
          · exact hSgood.2.1 a hs
          · rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact hxy (ha.symm.trans hb)
            · exact hxy.symm (ha.symm.trans hb)
        have htwoNew : ∀ a b c, Extra a b → Extra b c → c = a := by
          intro a b c hab hbc
          rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · subst a
            subst b
            rcases hbc with ⟨hbx, hcy⟩ | ⟨hby, hcx⟩
            · exact False.elim (hxy.symm hbx)
            · exact hcx
          · subst a
            subst b
            rcases hbc with ⟨hbx, hcy⟩ | ⟨hby, hcx⟩
            · exact hcy
            · exact False.elim (hxy hby)
        have hsingleNew : ∀ a b c, Extra a b →
            (b, c) ∈ S → (c, a) ∈ S → False := by
          intro a b c hab hbc hca
          rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · subst a
            subst b
            exact hNoCommon c ⟨hSgood.1 c x hca, hbc⟩
          · subst a
            subst b
            exact hNoCommon c ⟨hbc, hSgood.1 c y hca⟩
        have hExtraLoop : ∀ a, ¬ Extra a a := by
          intro a he
          rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hxy (ha.symm.trans hb)
          · exact hxy.symm (ha.symm.trans hb)
        have hTgood : Good T := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro a b hab
            rcases (memT a b).mp hab with hs | he
            · exact (memT b a).mpr (Or.inl (hSgood.1 a b hs))
            · exact (memT b a).mpr (Or.inr (hextra a b he))
          · exact hTloop
          · intro a b c hab hbc hca
            rcases (memT a b).mp hab with habS | habE
            · rcases (memT b c).mp hbc with hbcS | hbcE
              · rcases (memT c a).mp hca with hcaS | hcaE
                · exact hSgood.2.2.1 a b c habS hbcS hcaS
                · exact hsingleNew c a b hcaE habS hbcS
              · rcases (memT c a).mp hca with hcaS | hcaE
                · exact hsingleNew b c a hbcE hcaS habS
                · have heq : a = b := htwoNew b c a hbcE hcaE
                  subst a
                  exact hSgood.2.1 b habS
            · rcases (memT b c).mp hbc with hbcS | hbcE
              · rcases (memT c a).mp hca with hcaS | hcaE
                · exact hsingleNew a b c habE hbcS hcaS
                · have heq : b = c := htwoNew c a b hcaE habE
                  subst c
                  exact hSgood.2.1 b hbcS
              · rcases (memT c a).mp hca with hcaS | hcaE
                · have heq : c = a := htwoNew a b c habE hbcE
                  subst c
                  exact hSgood.2.1 a hcaS
                · have heq : c = a := htwoNew a b c habE hbcE
                  subst c
                  exact hExtraLoop a hcaE
          · intro i j hij
            exact (memT (f i) (f j)).mpr
              (Or.inl (hSgood.2.2.2 i j hij))
        have hnew : (x, y) ∉ S := by
          simpa [M] using hnot
        have hstrict : S ⊂ T := by
          refine ⟨Finset.subset_union_left, ?_⟩
          intro hTS
          have hxyT : (x, y) ∈ T :=
            (memT x y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          exact hnew (hTS hxyT)
        have hcard : S.card < T.card := Finset.card_lt_card hstrict
        exact (not_le_of_gt hcard) (hSmax T hTgood)
      · intro i j hij
        exact hSgood.2.2.2 i j hij

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_exists_c5_of_not_bipartite :
  let h_FullNeighborhood_Threshold13Support_TF (G : SimpleGraph (Fin 7)) : Prop :=
    ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → False

  let h_FullNeighborhood_Threshold13Support_Saturated (G : SimpleGraph (Fin 7)) : Prop :=
    ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z

  let h_FullNeighborhood_Threshold13Support_Bip (G : SimpleGraph (Fin 7)) : Prop :=
    ∃ d : (Fin 7) → Bool, ∀ x y, G.Adj x y → d x ≠ d y

  let h_FullNeighborhood_Threshold13Support_HasC5 (G : SimpleGraph (Fin 7)) (a : Equiv.Perm (Fin 7)) : Prop :=
    G.Adj (a 0) (a 1) ∧ G.Adj (a 1) (a 2) ∧ G.Adj (a 2) (a 3) ∧
      G.Adj (a 3) (a 4) ∧ G.Adj (a 4) (a 0)

  ∀ (M : SimpleGraph (Fin 7))
      (ht : h_FullNeighborhood_Threshold13Support_TF M) (hs : h_FullNeighborhood_Threshold13Support_Saturated M) (hb : ¬ h_FullNeighborhood_Threshold13Support_Bip M),
  ∃ a : Equiv.Perm (Fin 7), h_FullNeighborhood_Threshold13Support_HasC5 M a := by
  let h_FullNeighborhood_Threshold13Support_TF (G : SimpleGraph (Fin 7)) : Prop :=
    ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → False

  let h_FullNeighborhood_Threshold13Support_Saturated (G : SimpleGraph (Fin 7)) : Prop :=
    ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z

  let h_FullNeighborhood_Threshold13Support_Bip (G : SimpleGraph (Fin 7)) : Prop :=
    ∃ d : (Fin 7) → Bool, ∀ x y, G.Adj x y → d x ≠ d y

  let h_FullNeighborhood_Threshold13Support_HasC5 (G : SimpleGraph (Fin 7)) (a : Equiv.Perm (Fin 7)) : Prop :=
    G.Adj (a 0) (a 1) ∧ G.Adj (a 1) (a 2) ∧ G.Adj (a 2) (a 3) ∧
      G.Adj (a 3) (a 4) ∧ G.Adj (a 4) (a 0)

  have helper (M : SimpleGraph (Fin 7))
      (ht : h_FullNeighborhood_Threshold13Support_TF M) (hs : h_FullNeighborhood_Threshold13Support_Saturated M) (hb : ¬ h_FullNeighborhood_Threshold13Support_Bip M) :
      ∃ a : Equiv.Perm (Fin 7), h_FullNeighborhood_Threshold13Support_HasC5 M a := by
    classical
      by_contra hno
      have swapAt (p : Equiv.Perm (Fin 7)) (i b : (Fin 7)) :
          (Equiv.swap (p i) b * p) i = b := by
        simp
      have swapKeep (p : Equiv.Perm (Fin 7)) (i j b : (Fin 7)) (hij : i ≠ j)
          (hb : b ≠ p j) :
          (Equiv.swap (p i) b * p) j = p j := by
        have hp : p j ≠ p i := by
          intro h
          exact hij (p.injective h).symm
        change Equiv.swap (p i) b (p j) = p j
        simp [Equiv.swap_apply_def, hp, hp.symm, hb, hb.symm]
      let d : (Fin 7) → Bool := fun x => if M.Adj 0 x then true else false
      have hB : h_FullNeighborhood_Threshold13Support_Bip M := by
        refine ⟨d, ?_⟩
        intro x y hxy
        by_cases hx : M.Adj 0 x
        · by_cases hy : M.Adj 0 y
          · have htri : False := ht 0 x y hx hxy (M.symm.symm 0 y hy)
            exact False.elim htri
          · simp [d, hx, hy]
        · by_cases hy : M.Adj 0 y
          · simp [d, hx, hy]
          · have hx0 : x ≠ 0 := by
              intro h
              subst x
              exact hy hxy
            have hy0 : y ≠ 0 := by
              intro h
              subst y
              exact hx (M.symm.symm x 0 hxy)
            have hxy' : x ≠ y := by
              intro h
              subst y
              exact M.loopless.irrefl x hxy
            obtain ⟨z, h0z, hxz⟩ := hs 0 x hx0.symm hx
            obtain ⟨w, h0w, hyw⟩ := hs 0 y hy0.symm hy
            have hz0 : z ≠ 0 := by
              intro h
              subst z
              exact M.loopless.irrefl 0 h0z
            have hzx : z ≠ x := by
              intro h
              subst z
              exact M.loopless.irrefl x hxz
            have hzy : z ≠ y := by
              intro h
              subst z
              exact hy h0z
            have hw0 : w ≠ 0 := by
              intro h
              subst w
              exact M.loopless.irrefl 0 h0w
            have hwx : w ≠ x := by
              intro h
              subst w
              exact hx h0w
            have hwy : w ≠ y := by
              intro h
              subst w
              exact M.loopless.irrefl y hyw
            have hzw : z ≠ w := by
              intro h
              subst w
              exact ht x y z hxy hyw (M.symm.symm x z hxz)
            let p0 : Equiv.Perm (Fin 7) := 1
            have hp00 : p0 0 = 0 := by simp [p0]
            let p1 : Equiv.Perm (Fin 7) := Equiv.swap (p0 1) z * p0
            have hp10 : p1 0 = 0 := by
              change (Equiv.swap (p0 1) z * p0) 0 = 0
              rw [swapKeep p0 1 0 z (by decide) (by simpa [hp00] using hz0)]
              exact hp00
            have hp11 : p1 1 = z := by
              change (Equiv.swap (p0 1) z * p0) 1 = z
              exact swapAt p0 1 z
            let p2 : Equiv.Perm (Fin 7) := Equiv.swap (p1 2) x * p1
            have hp20 : p2 0 = 0 := by
              change (Equiv.swap (p1 2) x * p1) 0 = 0
              rw [swapKeep p1 2 0 x (by decide) (by simpa [hp10] using hx0)]
              exact hp10
            have hp21 : p2 1 = z := by
              change (Equiv.swap (p1 2) x * p1) 1 = z
              rw [swapKeep p1 2 1 x (by decide) (by simpa [hp11] using hzx.symm)]
              exact hp11
            have hp22 : p2 2 = x := by
              change (Equiv.swap (p1 2) x * p1) 2 = x
              exact swapAt p1 2 x
            let p3 : Equiv.Perm (Fin 7) := Equiv.swap (p2 3) y * p2
            have hp30 : p3 0 = 0 := by
              change (Equiv.swap (p2 3) y * p2) 0 = 0
              rw [swapKeep p2 3 0 y (by decide) (by simpa [hp20] using hy0)]
              exact hp20
            have hp31 : p3 1 = z := by
              change (Equiv.swap (p2 3) y * p2) 1 = z
              rw [swapKeep p2 3 1 y (by decide) (by simpa [hp21] using hzy.symm)]
              exact hp21
            have hp32 : p3 2 = x := by
              change (Equiv.swap (p2 3) y * p2) 2 = x
              rw [swapKeep p2 3 2 y (by decide) (by simpa [hp22] using hxy'.symm)]
              exact hp22
            have hp33 : p3 3 = y := by
              change (Equiv.swap (p2 3) y * p2) 3 = y
              exact swapAt p2 3 y
            let p4 : Equiv.Perm (Fin 7) := Equiv.swap (p3 4) w * p3
            have hp40 : p4 0 = 0 := by
              change (Equiv.swap (p3 4) w * p3) 0 = 0
              rw [swapKeep p3 4 0 w (by decide) (by simpa [hp30] using hw0)]
              exact hp30
            have hp41 : p4 1 = z := by
              change (Equiv.swap (p3 4) w * p3) 1 = z
              rw [swapKeep p3 4 1 w (by decide) (by simpa [hp31] using hzw.symm)]
              exact hp31
            have hp42 : p4 2 = x := by
              change (Equiv.swap (p3 4) w * p3) 2 = x
              rw [swapKeep p3 4 2 w (by decide) (by simpa [hp32] using hwx)]
              exact hp32
            have hp43 : p4 3 = y := by
              change (Equiv.swap (p3 4) w * p3) 3 = y
              rw [swapKeep p3 4 3 w (by decide) (by simpa [hp33] using hwy)]
              exact hp33
            have hp44 : p4 4 = w := by
              change (Equiv.swap (p3 4) w * p3) 4 = w
              exact swapAt p3 4 w
            have hcycle : h_FullNeighborhood_Threshold13Support_HasC5 M p4 := by
              change M.Adj (p4 0) (p4 1) ∧ M.Adj (p4 1) (p4 2) ∧
                M.Adj (p4 2) (p4 3) ∧ M.Adj (p4 3) (p4 4) ∧
                M.Adj (p4 4) (p4 0)
              rw [hp40, hp41, hp42, hp43, hp44]
              exact ⟨h0z, M.symm.symm x z hxz, hxy, hyw,
                M.symm.symm 0 w h0w⟩
            exact False.elim (hno ⟨p4, hcycle⟩)
      exact hb hB

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_outside_deg_two_in_c5 :
  let h_FullNeighborhood_Threshold13Support_TF (G : SimpleGraph (Fin 7)) : Prop :=
    ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → False

  let h_FullNeighborhood_Threshold13Support_Saturated (G : SimpleGraph (Fin 7)) : Prop :=
    ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z

  let h_FullNeighborhood_Threshold13Support_HasC5 (G : SimpleGraph (Fin 7)) (a : Equiv.Perm (Fin 7)) : Prop :=
    G.Adj (a 0) (a 1) ∧ G.Adj (a 1) (a 2) ∧ G.Adj (a 2) (a 3) ∧
      G.Adj (a 3) (a 4) ∧ G.Adj (a 4) (a 0)

  let h_FullNeighborhood_Threshold13Support_onCycle (i : Fin 5) : (Fin 7) :=
    Fin.castLE (show 5 ≤ 7 by decide) i

  let h_FullNeighborhood_Threshold13Support_OutsideTwo (G : SimpleGraph (Fin 7)) (a : Equiv.Perm (Fin 7)) : Prop :=
    ∀ u : (Fin 7), (u = a 5 ∨ u = a 6) →
      ∃ i j : Fin 5, i ≠ j ∧
        ∀ l : Fin 5, G.Adj u (a (h_FullNeighborhood_Threshold13Support_onCycle l)) ↔ l = i ∨ l = j

  ∀ (M : SimpleGraph (Fin 7))
      (ht : h_FullNeighborhood_Threshold13Support_TF M) (hs : h_FullNeighborhood_Threshold13Support_Saturated M) (a : Equiv.Perm (Fin 7)) (ha : h_FullNeighborhood_Threshold13Support_HasC5 M a),
  h_FullNeighborhood_Threshold13Support_OutsideTwo M a := by
  let h_FullNeighborhood_Threshold13Support_TF (G : SimpleGraph (Fin 7)) : Prop :=
    ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → False

  let h_FullNeighborhood_Threshold13Support_Saturated (G : SimpleGraph (Fin 7)) : Prop :=
    ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z

  let h_FullNeighborhood_Threshold13Support_HasC5 (G : SimpleGraph (Fin 7)) (a : Equiv.Perm (Fin 7)) : Prop :=
    G.Adj (a 0) (a 1) ∧ G.Adj (a 1) (a 2) ∧ G.Adj (a 2) (a 3) ∧
      G.Adj (a 3) (a 4) ∧ G.Adj (a 4) (a 0)

  let h_FullNeighborhood_Threshold13Support_onCycle (i : Fin 5) : (Fin 7) :=
    Fin.castLE (show 5 ≤ 7 by decide) i

  let h_FullNeighborhood_Threshold13Support_OutsideTwo (G : SimpleGraph (Fin 7)) (a : Equiv.Perm (Fin 7)) : Prop :=
    ∀ u : (Fin 7), (u = a 5 ∨ u = a 6) →
      ∃ i j : Fin 5, i ≠ j ∧
        ∀ l : Fin 5, G.Adj u (a (h_FullNeighborhood_Threshold13Support_onCycle l)) ↔ l = i ∨ l = j

  have helper (M : SimpleGraph (Fin 7))
      (ht : h_FullNeighborhood_Threshold13Support_TF M) (hs : h_FullNeighborhood_Threshold13Support_Saturated M) (a : Equiv.Perm (Fin 7)) (ha : h_FullNeighborhood_Threshold13Support_HasC5 M a) :
      h_FullNeighborhood_Threshold13Support_OutsideTwo M a := by
    intro u hu
    let x : Fin 5 → (Fin 7) := fun i => a (h_FullNeighborhood_Threshold13Support_onCycle i)
    let P : Fin 5 → Prop := fun i => M.Adj u (x i)
    have five (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      have hi : i.val < 5 := i.isLt
      have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
      rcases hv with h | h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
    have idx (r : Fin 5) :
        (r + 1) + 1 = r + 2 ∧ (r + 2) + 1 = r + 3 ∧
        (r + 3) + 2 = r ∧ (r + 4) + 1 = r ∧
        r + 2 ≠ r ∧ r + 3 ≠ r := by
      rcases five r with rfl | rfl | rfl | rfl | rfl <;> decide
    have offsets (r l : Fin 5) :
        l = r ∨ l = r + 1 ∨ l = r + 2 ∨ l = r + 3 ∨ l = r + 4 := by
      rcases five r with rfl | rfl | rfl | rfl | rfl <;>
        rcases five l with rfl | rfl | rfl | rfl | rfl <;> decide
    have rev {b c : (Fin 7)} (h : M.Adj b c) : M.Adj c b := M.symm.symm b c h
    obtain ⟨h01, h12, h23, h34, h40⟩ := ha
    have edge (r : Fin 5) : M.Adj (x r) (x (r + 1)) := by
      rcases five r with rfl | rfl | rfl | rfl | rfl
      · exact h01
      · exact h12
      · exact h23
      · exact h34
      · exact h40
    have edge23 (r : Fin 5) : M.Adj (x (r + 2)) (x (r + 3)) := by
      rw [← (idx r).2.1]
      exact edge (r + 2)
    have edge40 (r : Fin 5) : M.Adj (x (r + 4)) (x r) := by
      have h := edge (r + 4)
      rw [(idx r).2.2.2.1] at h
      exact h
    have chord (r : Fin 5) : ¬ M.Adj (x r) (x (r + 2)) := by
      intro h
      have hnext := edge (r + 1)
      rw [(idx r).1] at hnext
      exact ht (x r) (x (r + 1)) (x (r + 2)) (edge r) hnext (rev h)
    have ind (i j : Fin 5) (e : M.Adj (x i) (x j)) (hi : P i) (hj : P j) : False :=
      ht u (x i) (x j) hi e (rev (show M.Adj u (x j) from hj))
    have cover (z : (Fin 7)) : (∃ i : Fin 5, z = x i) ∨ z = a 5 ∨ z = a 6 := by
      let w : (Fin 7) := a.symm z
      have hw : a w = z := a.apply_symm_apply z
      have hwlt : w.val < 7 := w.isLt
      by_cases h : w.val < 5
      · let i : Fin 5 := ⟨w.val, h⟩
        have he : w = h_FullNeighborhood_Threshold13Support_onCycle i := Fin.ext rfl
        exact Or.inl ⟨i, hw.symm.trans (congrArg (fun b : (Fin 7) => a b) he)⟩
      · have hv : w.val = 5 ∨ w.val = 6 := by omega
        rcases hv with h5 | h6
        · have he : w = 5 := Fin.ext h5
          exact Or.inr (Or.inl (hw.symm.trans (congrArg (fun b : (Fin 7) => a b) he)))
        · have he : w = 6 := Fin.ext h6
          exact Or.inr (Or.inr (hw.symm.trans (congrArg (fun b : (Fin 7) => a b) he)))
    have une (i : Fin 5) : u ≠ x i := by
      intro he
      have hi : i.val < 5 := i.isLt
      rcases hu with h | h
      · have hv := congrArg (fun b : (Fin 7) => b.val) (a.injective (h.symm.trans he))
        change 5 = i.val at hv
        omega
      · have hv := congrArg (fun b : (Fin 7) => b.val) (a.injective (h.symm.trans he))
        change 6 = i.val at hv
        omega
    obtain ⟨v, hv⟩ : ∃ v : (Fin 7), ∀ z : (Fin 7),
        (z = a 5 ∨ z = a 6) → z ≠ u → z = v := by
      rcases hu with h | h
      · refine ⟨a 6, ?_⟩
        intro z hz hn
        exact hz.elim (fun hz5 => False.elim (hn (hz5.trans h.symm))) id
      · refine ⟨a 5, ?_⟩
        intro z hz hn
        exact hz.elim id (fun hz6 => False.elim (hn (hz6.trans h.symm)))
    have force (i : Fin 5) (hi : ¬ P i)
        (hn : ∀ j : Fin 5, P j → ¬ M.Adj (x i) (x j)) : M.Adj v (x i) := by
      obtain ⟨z, huz, hiz⟩ := hs u (x i) (une i) hi
      rcases cover z with ⟨j, hj⟩ | hz
      · rw [hj] at huz hiz
        exact False.elim (hn j huz hiz)
      · have hzu : z ≠ u := by
          intro he
          rw [he] at huz
          exact M.loopless.irrefl u huz
        rw [hv z hz hzu] at hiz
        exact rev hiz
    have pair : ∃ i j : Fin 5, i ≠ j ∧ P i ∧ P j := by
      classical
      apply Classical.byContradiction
      intro hn
      by_cases hex : ∃ r : Fin 5, P r
      · obtain ⟨r, hr⟩ := hex
        have unique (j : Fin 5) (hj : P j) : j = r := by
          apply Classical.byContradiction
          intro hne
          exact hn ⟨j, r, hne, hj, hr⟩
        have nv2 : ¬ P (r + 2) := fun h => (idx r).2.2.2.2.1 (unique _ h)
        have nv3 : ¬ P (r + 3) := fun h => (idx r).2.2.2.2.2 (unique _ h)
        have e2 := force (r + 2) nv2 (by
          intro j hj he
          rw [unique j hj] at he
          exact chord r (rev he))
        have e3 := force (r + 3) nv3 (by
          intro j hj he
          rw [unique j hj] at he
          apply chord (r + 3)
          rw [(idx r).2.2.1]
          exact he)
        exact ht v (x (r + 2)) (x (r + 3)) e2 (edge23 r) (rev e3)
      · have empty (i : Fin 5) : ¬ P i := fun hi => hex ⟨i, hi⟩
        have e0 := force 0 (empty 0) (fun j hj => False.elim (empty j hj))
        have e1 := force 1 (empty 1) (fun j hj => False.elim (empty j hj))
        exact ht v (x 0) (x 1) e0 h01 (rev e1)
    have pack (r : Fin 5) (hr : P r) (hr2 : P (r + 2)) :
        ∃ i j : Fin 5, i ≠ j ∧ ∀ l : Fin 5, P l ↔ l = i ∨ l = j := by
      refine ⟨r, r + 2, (idx r).2.2.2.2.1.symm, ?_⟩
      intro l
      constructor
      · intro hl
        rcases offsets r l with h | h | h | h | h
        · exact Or.inl h
        · rw [h] at hl
          exact False.elim (ind r (r + 1) (edge r) hr hl)
        · exact Or.inr h
        · rw [h] at hl
          exact False.elim (ind (r + 2) (r + 3) (edge23 r) hr2 hl)
        · rw [h] at hl
          exact False.elim (ind (r + 4) r (edge40 r) hl hr)
      · intro hl
        exact hl.elim (fun h => h.symm ▸ hr) (fun h => h.symm ▸ hr2)
    obtain ⟨i, j, hij, hi, hj⟩ := pair
    rcases offsets i j with h | h | h | h | h
    · exact False.elim (hij h.symm)
    · rw [h] at hj
      exact False.elim (ind i (i + 1) (edge i) hi hj)
    · rw [h] at hj
      exact pack i hi hj
    · apply pack j hj
      rw [h, (idx i).2.2.1]
      exact hi
    · rw [h] at hj
      exact False.elim (ind (i + 4) i (edge40 i) hj hi)

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_three_templates_cover :
  let h_FullNeighborhood_Threshold13Support_TF (G : SimpleGraph (Fin 7)) : Prop :=
    ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → False

  let h_FullNeighborhood_Threshold13Support_Saturated (G : SimpleGraph (Fin 7)) : Prop :=
    ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z

  let h_FullNeighborhood_Threshold13Support_HasC5 (G : SimpleGraph (Fin 7)) (a : Equiv.Perm (Fin 7)) : Prop :=
    G.Adj (a 0) (a 1) ∧ G.Adj (a 1) (a 2) ∧ G.Adj (a 2) (a 3) ∧
      G.Adj (a 3) (a 4) ∧ G.Adj (a 4) (a 0)

  let h_FullNeighborhood_Threshold13Support_onCycle (i : Fin 5) : (Fin 7) :=
    Fin.castLE (show 5 ≤ 7 by decide) i

  let h_FullNeighborhood_Threshold13Support_OutsideTwo (G : SimpleGraph (Fin 7)) (a : Equiv.Perm (Fin 7)) : Prop :=
    ∀ u : (Fin 7), (u = a 5 ∨ u = a 6) →
      ∃ i j : Fin 5, i ≠ j ∧
        ∀ l : Fin 5, G.Adj u (a (h_FullNeighborhood_Threshold13Support_onCycle l)) ↔ l = i ∨ l = j

  let h_FullNeighborhood_Threshold13Support_cycleEdges : List ((Fin 7) × (Fin 7)) :=
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

  let h_FullNeighborhood_Threshold13Support_templateEdges (t : Fin 3) : List ((Fin 7) × (Fin 7)) :=
    h_FullNeighborhood_Threshold13Support_cycleEdges ++
      (match t.val with
        | 0 => [(5, 0), (5, 2), (6, 0), (6, 2)]
        | 1 => [(5, 0), (5, 2), (6, 1), (6, 3), (5, 6)]
        | _ => [(5, 0), (5, 2), (6, 2), (6, 4)])

  let h_FullNeighborhood_Threshold13Support_TemplateAdj (t : Fin 3) (x y : (Fin 7)) : Prop :=
    (x, y) ∈ h_FullNeighborhood_Threshold13Support_templateEdges t ∨ (y, x) ∈ h_FullNeighborhood_Threshold13Support_templateEdges t

  letI (t : Fin 3) (x y : (Fin 7)) : Decidable (h_FullNeighborhood_Threshold13Support_TemplateAdj t x y) := by
    unfold h_FullNeighborhood_Threshold13Support_TemplateAdj
    infer_instance

  ∀ (M : SimpleGraph (Fin 7))
      (ht : h_FullNeighborhood_Threshold13Support_TF M) (hs : h_FullNeighborhood_Threshold13Support_Saturated M) (a : Equiv.Perm (Fin 7))
      (ha : h_FullNeighborhood_Threshold13Support_HasC5 M a) (ho : h_FullNeighborhood_Threshold13Support_OutsideTwo M a),
  ∃ (t : Fin 3) (e : Equiv.Perm (Fin 7)),
    ∀ x y, M.Adj x y → h_FullNeighborhood_Threshold13Support_TemplateAdj t (e x) (e y) := by
  let h_FullNeighborhood_Threshold13Support_TF (G : SimpleGraph (Fin 7)) : Prop :=
    ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → False

  let h_FullNeighborhood_Threshold13Support_Saturated (G : SimpleGraph (Fin 7)) : Prop :=
    ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z

  let h_FullNeighborhood_Threshold13Support_HasC5 (G : SimpleGraph (Fin 7)) (a : Equiv.Perm (Fin 7)) : Prop :=
    G.Adj (a 0) (a 1) ∧ G.Adj (a 1) (a 2) ∧ G.Adj (a 2) (a 3) ∧
      G.Adj (a 3) (a 4) ∧ G.Adj (a 4) (a 0)

  let h_FullNeighborhood_Threshold13Support_onCycle (i : Fin 5) : (Fin 7) :=
    Fin.castLE (show 5 ≤ 7 by decide) i

  let h_FullNeighborhood_Threshold13Support_OutsideTwo (G : SimpleGraph (Fin 7)) (a : Equiv.Perm (Fin 7)) : Prop :=
    ∀ u : (Fin 7), (u = a 5 ∨ u = a 6) →
      ∃ i j : Fin 5, i ≠ j ∧
        ∀ l : Fin 5, G.Adj u (a (h_FullNeighborhood_Threshold13Support_onCycle l)) ↔ l = i ∨ l = j

  let h_FullNeighborhood_Threshold13Support_cycleEdges : List ((Fin 7) × (Fin 7)) :=
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

  let h_FullNeighborhood_Threshold13Support_templateEdges (t : Fin 3) : List ((Fin 7) × (Fin 7)) :=
    h_FullNeighborhood_Threshold13Support_cycleEdges ++
      (match t.val with
        | 0 => [(5, 0), (5, 2), (6, 0), (6, 2)]
        | 1 => [(5, 0), (5, 2), (6, 1), (6, 3), (5, 6)]
        | _ => [(5, 0), (5, 2), (6, 2), (6, 4)])

  let h_FullNeighborhood_Threshold13Support_TemplateAdj (t : Fin 3) (x y : (Fin 7)) : Prop :=
    (x, y) ∈ h_FullNeighborhood_Threshold13Support_templateEdges t ∨ (y, x) ∈ h_FullNeighborhood_Threshold13Support_templateEdges t

  let h_FullNeighborhood_Threshold13Support_CoverStep (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1

  let h_FullNeighborhood_Threshold13Support_CoverDisjoint (i j k l : Fin 5) : Prop :=
    i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l

  let h_FullNeighborhood_Threshold13Support_coverPattern (i j k l : Fin 5) : List ((Fin 7) × (Fin 7)) :=
    h_FullNeighborhood_Threshold13Support_cycleEdges ++
      ([(5, h_FullNeighborhood_Threshold13Support_onCycle i), (5, h_FullNeighborhood_Threshold13Support_onCycle j), (6, h_FullNeighborhood_Threshold13Support_onCycle k), (6, h_FullNeighborhood_Threshold13Support_onCycle l)] ++
        (if h_FullNeighborhood_Threshold13Support_CoverDisjoint i j k l then [(5, 6)] else []))

  let h_FullNeighborhood_Threshold13Support_coverRelabel (r : Fin 5) (b : Bool) (x : (Fin 7)) : (Fin 7) :=
    if h : x.val < 5 then
      let m : Fin 5 := ⟨x.val, h⟩
      h_FullNeighborhood_Threshold13Support_onCycle (if b then r - m else r + m)
    else x

  let h_FullNeighborhood_Threshold13Support_coverInverse (r : Fin 5) (b : Bool) : Fin 5 :=
    if b then r else 0 - r

  letI (t : Fin 3) (x y : (Fin 7)) : Decidable (h_FullNeighborhood_Threshold13Support_TemplateAdj t x y) := by
    unfold h_FullNeighborhood_Threshold13Support_TemplateAdj
    infer_instance

  have helper (M : SimpleGraph (Fin 7))
      (ht : h_FullNeighborhood_Threshold13Support_TF M) (hs : h_FullNeighborhood_Threshold13Support_Saturated M) (a : Equiv.Perm (Fin 7))
      (ha : h_FullNeighborhood_Threshold13Support_HasC5 M a) (ho : h_FullNeighborhood_Threshold13Support_OutsideTwo M a) :
      ∃ (t : Fin 3) (e : Equiv.Perm (Fin 7)),
        ∀ x y, M.Adj x y → h_FullNeighborhood_Threshold13Support_TemplateAdj t (e x) (e y) := by
    obtain ⟨i, j, hij, h5⟩ := ho (a 5) (Or.inl rfl)
    obtain ⟨k, l, hkl, h6⟩ := ho (a 6) (Or.inr rfl)
    have rev {u v : (Fin 7)} (h : M.Adj u v) : M.Adj v u := M.symm.symm u v h
    have edge (m : Fin 5) : M.Adj (a (h_FullNeighborhood_Threshold13Support_onCycle m)) (a (h_FullNeighborhood_Threshold13Support_onCycle (m + 1))) := by
      rcases Erdos151.cover_cycle_facts_closed.1 m with rfl | rfl | rfl | rfl | rfl
      · exact ha.1
      · exact ha.2.1
      · exact ha.2.2.1
      · exact ha.2.2.2.1
      · exact ha.2.2.2.2
    have stepEdge {m n : Fin 5} (h : h_FullNeighborhood_Threshold13Support_CoverStep m n) :
        M.Adj (a (h_FullNeighborhood_Threshold13Support_onCycle m)) (a (h_FullNeighborhood_Threshold13Support_onCycle n)) := by
      rcases h with h | h
      · rw [h]
        exact edge m
      · rw [h]
        exact rev (edge n)
    have notStep (u : (Fin 7)) {m n : Fin 5}
        (hm : M.Adj u (a (h_FullNeighborhood_Threshold13Support_onCycle m))) (hn : M.Adj u (a (h_FullNeighborhood_Threshold13Support_onCycle n))) :
        ¬ h_FullNeighborhood_Threshold13Support_CoverStep m n := by
      intro h
      exact ht u (a (h_FullNeighborhood_Threshold13Support_onCycle m)) (a (h_FullNeighborhood_Threshold13Support_onCycle n)) hm (stepEdge h) (rev hn)
    have n5 : ¬ h_FullNeighborhood_Threshold13Support_CoverStep i j :=
      notStep (a 5) ((h5 i).2 (Or.inl rfl)) ((h5 j).2 (Or.inr rfl))
    have n6 : ¬ h_FullNeighborhood_Threshold13Support_CoverStep k l :=
      notStep (a 6) ((h6 k).2 (Or.inl rfl)) ((h6 l).2 (Or.inr rfl))
    obtain ⟨r, b, t, hcert⟩ := Erdos151.cover_pattern_certificate_closed i j k l hij hkl n5 n6
    let P := h_FullNeighborhood_Threshold13Support_coverPattern i j k l
    have base (p : (Fin 7) × (Fin 7)) (h : p ∈ h_FullNeighborhood_Threshold13Support_cycleEdges) : p ∈ P :=
      List.mem_append.mpr (Or.inl h)
    have leg (p : (Fin 7) × (Fin 7))
        (h : p ∈ ([(5, h_FullNeighborhood_Threshold13Support_onCycle i), (5, h_FullNeighborhood_Threshold13Support_onCycle j),
                     (6, h_FullNeighborhood_Threshold13Support_onCycle k), (6, h_FullNeighborhood_Threshold13Support_onCycle l)] : List ((Fin 7) × (Fin 7)))) : p ∈ P :=
      List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl h)))
    have cross (h : M.Adj (a 5) (a 6)) : ((5, 6) : (Fin 7) × (Fin 7)) ∈ P := by
      have noCommon (m : Fin 5) (hm : m = i ∨ m = j) (hn : m = k ∨ m = l) : False :=
        ht (a 5) (a 6) (a (h_FullNeighborhood_Threshold13Support_onCycle m)) h ((h6 m).2 hn) (rev ((h5 m).2 hm))
      have hd : h_FullNeighborhood_Threshold13Support_CoverDisjoint i j k l :=
        ⟨fun e => noCommon i (Or.inl rfl) (Or.inl e),
         fun e => noCommon i (Or.inl rfl) (Or.inr e),
         fun e => noCommon j (Or.inr rfl) (Or.inl e),
         fun e => noCommon j (Or.inr rfl) (Or.inr e)⟩
      change ((5, 6) : (Fin 7) × (Fin 7)) ∈ h_FullNeighborhood_Threshold13Support_coverPattern i j k l
      unfold h_FullNeighborhood_Threshold13Support_coverPattern
      rw [if_pos hd]
      exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (by simp))))
    have attach5 (m : Fin 5) (h : M.Adj (a 5) (a (h_FullNeighborhood_Threshold13Support_onCycle m))) : (5, h_FullNeighborhood_Threshold13Support_onCycle m) ∈ P := by
      apply leg
      rcases (h5 m).1 h with rfl | rfl <;> simp
    have attach6 (m : Fin 5) (h : M.Adj (a 6) (a (h_FullNeighborhood_Threshold13Support_onCycle m))) : (6, h_FullNeighborhood_Threshold13Support_onCycle m) ∈ P := by
      apply leg
      rcases (h6 m).1 h with rfl | rfl <;> simp
    have cycleSupport (m n : Fin 5) (h : M.Adj (a (h_FullNeighborhood_Threshold13Support_onCycle m)) (a (h_FullNeighborhood_Threshold13Support_onCycle n))) :
        (h_FullNeighborhood_Threshold13Support_onCycle m, h_FullNeighborhood_Threshold13Support_onCycle n) ∈ P ∨ (h_FullNeighborhood_Threshold13Support_onCycle n, h_FullNeighborhood_Threshold13Support_onCycle m) ∈ P := by
      by_cases hs' : h_FullNeighborhood_Threshold13Support_CoverStep m n
      · rcases hs' with hmn | hnm
        · exact Or.inl (base _ (hmn.symm ▸ Erdos151.cover_cycle_facts_closed.2.1 m))
        · exact Or.inr (base _ (hnm.symm ▸ Erdos151.cover_cycle_facts_closed.2.1 n))
      · have hne : m ≠ n := by
          intro he
          subst n
          exact M.loopless.irrefl _ h
        obtain ⟨z, hmz, hnz⟩ := Erdos151.cover_cycle_facts_closed.2.2 m n hne hs'
        exact False.elim (ht _ _ _ h (stepEdge hnz) (rev (stepEdge hmz)))
    have classify (p : (Fin 7)) : (∃ m : Fin 5, p = h_FullNeighborhood_Threshold13Support_onCycle m) ∨ p = 5 ∨ p = 6 := by
      by_cases hp : p.val < 5
      · exact Or.inl ⟨⟨p.val, hp⟩, Fin.ext rfl⟩
      · have hv : p.val = 5 ∨ p.val = 6 := by
          have hb := p.isLt
          omega
        exact Or.inr (hv.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h)))
    have support (p q : (Fin 7)) (h : M.Adj (a p) (a q)) : (p, q) ∈ P ∨ (q, p) ∈ P := by
      rcases classify p with ⟨m, rfl⟩ | rfl | rfl <;>
        rcases classify q with ⟨n, rfl⟩ | rfl | rfl
      · exact cycleSupport m n h
      · exact Or.inr (attach5 m (rev h))
      · exact Or.inr (attach6 m (rev h))
      · exact Or.inl (attach5 n h)
      · exact False.elim (M.loopless.irrefl _ h)
      · exact Or.inl (cross h)
      · exact Or.inl (attach6 n h)
      · exact Or.inr (cross (rev h))
      · exact False.elim (M.loopless.irrefl _ h)
    have covered (p q : (Fin 7)) (h : (p, q) ∈ P) :
        h_FullNeighborhood_Threshold13Support_TemplateAdj t (h_FullNeighborhood_Threshold13Support_coverRelabel r b p) (h_FullNeighborhood_Threshold13Support_coverRelabel r b q) := by
      exact of_decide_eq_true (List.all_eq_true.mp hcert (p, q) h)
    let p : Equiv.Perm (Fin 7) :=
      { toFun := h_FullNeighborhood_Threshold13Support_coverRelabel r b
        invFun := h_FullNeighborhood_Threshold13Support_coverRelabel (h_FullNeighborhood_Threshold13Support_coverInverse r b) b
        left_inv := Erdos151.cover_relabel_inverse_closed.1 r b
        right_inv := Erdos151.cover_relabel_inverse_closed.2 r b }
    refine ⟨t, a.symm.trans p, ?_⟩
    intro x y hxy
    have h' : M.Adj (a (a.symm x)) (a (a.symm y)) := by
      simpa only [Equiv.apply_symm_apply] using hxy
    change h_FullNeighborhood_Threshold13Support_TemplateAdj t (h_FullNeighborhood_Threshold13Support_coverRelabel r b (a.symm x)) (h_FullNeighborhood_Threshold13Support_coverRelabel r b (a.symm y))
    rcases support (a.symm x) (a.symm y) h' with h | h
    · exact covered _ _ h
    · exact (covered _ _ h).elim Or.inr Or.inl

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_edgeAssignments_mem :
  let h_FullNeighborhood_Threshold13Support_ColoredEdge := ((Fin 7) × (Fin 7)) × Bool

  let h_FullNeighborhood_Threshold13Support_edgeAssignments (es : List ((Fin 7) × (Fin 7))) : List (List h_FullNeighborhood_Threshold13Support_ColoredEdge) :=
    es.foldr (fun e cs => cs.map (fun c => (e, false) :: c) ++ cs.map (fun c => (e, true) :: c)) [[]]

  ∀ (es : List ((Fin 7) × (Fin 7))) (c : (Fin 7) → (Fin 7) → Bool),
  es.map (fun e => (e, c e.1 e.2)) ∈ h_FullNeighborhood_Threshold13Support_edgeAssignments es := by
  let h_FullNeighborhood_Threshold13Support_ColoredEdge := ((Fin 7) × (Fin 7)) × Bool

  let h_FullNeighborhood_Threshold13Support_edgeAssignments (es : List ((Fin 7) × (Fin 7))) : List (List h_FullNeighborhood_Threshold13Support_ColoredEdge) :=
    es.foldr (fun e cs => cs.map (fun c => (e, false) :: c) ++ cs.map (fun c => (e, true) :: c)) [[]]

  have helper (es : List ((Fin 7) × (Fin 7))) (c : (Fin 7) → (Fin 7) → Bool) :
      es.map (fun e => (e, c e.1 e.2)) ∈ h_FullNeighborhood_Threshold13Support_edgeAssignments es := by
    induction es with
    | nil => simp [h_FullNeighborhood_Threshold13Support_edgeAssignments]
    | cons e es ih =>
      change (e, c e.1 e.2) :: es.map (fun p => (p, c p.1 p.2)) ∈
        (h_FullNeighborhood_Threshold13Support_edgeAssignments es).map (fun cs => (e, false) :: cs) ++
        (h_FullNeighborhood_Threshold13Support_edgeAssignments es).map (fun cs => (e, true) :: cs)
      rw [List.mem_append]
      cases c e.1 e.2 with
      | false =>
        exact Or.inl (List.mem_map.mpr ⟨_, ih, rfl⟩)
      | true =>
        exact Or.inr (List.mem_map.mpr ⟨_, ih, rfl⟩)

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_verifyWitnesses_complete :
  let h_FullNeighborhood_Threshold13Support_ColoredEdge := ((Fin 7) × (Fin 7)) × Bool

  let h_FullNeighborhood_Threshold13Support_vertexBit (ds : List Bool) (x : (Fin 7)) : Bool :=
    (ds[x.val]?).getD false

  let h_FullNeighborhood_Threshold13Support_edgeOK (ds : List Bool) (p : h_FullNeighborhood_Threshold13Support_ColoredEdge) : Bool :=
    !((h_FullNeighborhood_Threshold13Support_vertexBit ds p.1.1 == p.2) && (h_FullNeighborhood_Threshold13Support_vertexBit ds p.1.2 == p.2))

  let h_FullNeighborhood_Threshold13Support_checkedWitness (n : Nat) : List Bool :=
    List.ofFn (fun i : Fin 7 => n.testBit i.val)

  let h_FullNeighborhood_Threshold13Support_verifyWitnesses (cs : List (List h_FullNeighborhood_Threshold13Support_ColoredEdge)) : List Nat → Bool :=
    cs.foldr (fun c rec ws => match ws with
      | [] => false
      | n :: ns => c.all (h_FullNeighborhood_Threshold13Support_edgeOK (h_FullNeighborhood_Threshold13Support_checkedWitness n)) && rec ns) (fun ws => ws.isEmpty)

  ∀ {allColors : List (List h_FullNeighborhood_Threshold13Support_ColoredEdge)}
      {witnesses : List Nat} {cs : List h_FullNeighborhood_Threshold13Support_ColoredEdge}
      (verified : h_FullNeighborhood_Threshold13Support_verifyWitnesses allColors witnesses = true) (mem : cs ∈ allColors),
  ∃ ds : List Bool, cs.all (h_FullNeighborhood_Threshold13Support_edgeOK ds) = true := by
  let h_FullNeighborhood_Threshold13Support_ColoredEdge := ((Fin 7) × (Fin 7)) × Bool

  let h_FullNeighborhood_Threshold13Support_vertexBit (ds : List Bool) (x : (Fin 7)) : Bool :=
    (ds[x.val]?).getD false

  let h_FullNeighborhood_Threshold13Support_edgeOK (ds : List Bool) (p : h_FullNeighborhood_Threshold13Support_ColoredEdge) : Bool :=
    !((h_FullNeighborhood_Threshold13Support_vertexBit ds p.1.1 == p.2) && (h_FullNeighborhood_Threshold13Support_vertexBit ds p.1.2 == p.2))

  let h_FullNeighborhood_Threshold13Support_checkedWitness (n : Nat) : List Bool :=
    List.ofFn (fun i : Fin 7 => n.testBit i.val)

  let h_FullNeighborhood_Threshold13Support_verifyWitnesses (cs : List (List h_FullNeighborhood_Threshold13Support_ColoredEdge)) : List Nat → Bool :=
    cs.foldr (fun c rec ws => match ws with
      | [] => false
      | n :: ns => c.all (h_FullNeighborhood_Threshold13Support_edgeOK (h_FullNeighborhood_Threshold13Support_checkedWitness n)) && rec ns) (fun ws => ws.isEmpty)

  have helper {allColors : List (List h_FullNeighborhood_Threshold13Support_ColoredEdge)}
      {witnesses : List Nat} {cs : List h_FullNeighborhood_Threshold13Support_ColoredEdge}
      (verified : h_FullNeighborhood_Threshold13Support_verifyWitnesses allColors witnesses = true) (mem : cs ∈ allColors) :
      ∃ ds : List Bool, cs.all (h_FullNeighborhood_Threshold13Support_edgeOK ds) = true := by
    induction allColors generalizing witnesses with
    | nil => simp at mem
    | cons color rest ih =>
      cases witnesses with
      | nil => simp [h_FullNeighborhood_Threshold13Support_verifyWitnesses] at verified
      | cons n ns =>
        have both := Bool.and_eq_true_iff.mp verified
        rcases List.mem_cons.mp mem with same | inRest
        · subst cs
          exact ⟨h_FullNeighborhood_Threshold13Support_checkedWitness n, both.1⟩
        · exact ih both.2 inRest

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_templates_colorable :
  let h_FullNeighborhood_Threshold13Support_cycleEdges : List ((Fin 7) × (Fin 7)) :=
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

  let h_FullNeighborhood_Threshold13Support_templateEdges (t : Fin 3) : List ((Fin 7) × (Fin 7)) :=
    h_FullNeighborhood_Threshold13Support_cycleEdges ++
      (match t.val with
        | 0 => [(5, 0), (5, 2), (6, 0), (6, 2)]
        | 1 => [(5, 0), (5, 2), (6, 1), (6, 3), (5, 6)]
        | _ => [(5, 0), (5, 2), (6, 2), (6, 4)])

  let h_FullNeighborhood_Threshold13Support_TemplateAdj (t : Fin 3) (x y : (Fin 7)) : Prop :=
    (x, y) ∈ h_FullNeighborhood_Threshold13Support_templateEdges t ∨ (y, x) ∈ h_FullNeighborhood_Threshold13Support_templateEdges t

  letI (t : Fin 3) (x y : (Fin 7)) : Decidable (h_FullNeighborhood_Threshold13Support_TemplateAdj t x y) := by
    unfold h_FullNeighborhood_Threshold13Support_TemplateAdj
    infer_instance

  ∀ (t : Fin 3) (c : (Fin 7) → (Fin 7) → Bool)
      (hc : ∀ x y, c x y = c y x),
  ∃ d : (Fin 7) → Bool, ∀ x y, h_FullNeighborhood_Threshold13Support_TemplateAdj t x y →
    ¬ (d x = c x y ∧ d y = c x y) := by
  let h_FullNeighborhood_Threshold13Support_cycleEdges : List ((Fin 7) × (Fin 7)) :=
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

  let h_FullNeighborhood_Threshold13Support_templateEdges (t : Fin 3) : List ((Fin 7) × (Fin 7)) :=
    h_FullNeighborhood_Threshold13Support_cycleEdges ++
      (match t.val with
        | 0 => [(5, 0), (5, 2), (6, 0), (6, 2)]
        | 1 => [(5, 0), (5, 2), (6, 1), (6, 3), (5, 6)]
        | _ => [(5, 0), (5, 2), (6, 2), (6, 4)])

  let h_FullNeighborhood_Threshold13Support_TemplateAdj (t : Fin 3) (x y : (Fin 7)) : Prop :=
    (x, y) ∈ h_FullNeighborhood_Threshold13Support_templateEdges t ∨ (y, x) ∈ h_FullNeighborhood_Threshold13Support_templateEdges t

  let h_FullNeighborhood_Threshold13Support_ColoredEdge := ((Fin 7) × (Fin 7)) × Bool

  let h_FullNeighborhood_Threshold13Support_edgeAssignments (es : List ((Fin 7) × (Fin 7))) : List (List h_FullNeighborhood_Threshold13Support_ColoredEdge) :=
    es.foldr (fun e cs => cs.map (fun c => (e, false) :: c) ++ cs.map (fun c => (e, true) :: c)) [[]]

  let h_FullNeighborhood_Threshold13Support_vertexBit (ds : List Bool) (x : (Fin 7)) : Bool :=
    (ds[x.val]?).getD false

  let h_FullNeighborhood_Threshold13Support_edgeOK (ds : List Bool) (p : h_FullNeighborhood_Threshold13Support_ColoredEdge) : Bool :=
    !((h_FullNeighborhood_Threshold13Support_vertexBit ds p.1.1 == p.2) && (h_FullNeighborhood_Threshold13Support_vertexBit ds p.1.2 == p.2))

  letI (t : Fin 3) (x y : (Fin 7)) : Decidable (h_FullNeighborhood_Threshold13Support_TemplateAdj t x y) := by
    unfold h_FullNeighborhood_Threshold13Support_TemplateAdj
    infer_instance

  have helper (t : Fin 3) (c : (Fin 7) → (Fin 7) → Bool)
      (hc : ∀ x y, c x y = c y x) :
      ∃ d : (Fin 7) → Bool, ∀ x y, h_FullNeighborhood_Threshold13Support_TemplateAdj t x y →
        ¬ (d x = c x y ∧ d y = c x y) := by
    let cs := (h_FullNeighborhood_Threshold13Support_templateEdges t).map (fun e => (e, c e.1 e.2))
    have hm : cs ∈ h_FullNeighborhood_Threshold13Support_edgeAssignments (h_FullNeighborhood_Threshold13Support_templateEdges t) :=
      Erdos151.Pack_FullNeighborhood_Threshold13Support_edgeAssignments_mem (h_FullNeighborhood_Threshold13Support_templateEdges t) c
    obtain ⟨ds, hd⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_verifyWitnesses_complete (Erdos151.template_certificate_closed t) hm
    have oriented (x y : (Fin 7)) (hxy : (x, y) ∈ h_FullNeighborhood_Threshold13Support_templateEdges t) :
        ¬ (h_FullNeighborhood_Threshold13Support_vertexBit ds x = c x y ∧ h_FullNeighborhood_Threshold13Support_vertexBit ds y = c x y) := by
      have hp : ((x, y), c x y) ∈ cs := List.mem_map.mpr ⟨(x, y), hxy, rfl⟩
      have hok : h_FullNeighborhood_Threshold13Support_edgeOK ds ((x, y), c x y) = true :=
        List.all_eq_true.mp hd _ hp
      intro hbad
      simp [h_FullNeighborhood_Threshold13Support_edgeOK, hbad.1, hbad.2] at hok
    refine ⟨h_FullNeighborhood_Threshold13Support_vertexBit ds, ?_⟩
    intro x y hxy
    rcases hxy with hxy | hyx
    · exact oriented x y hxy
    · intro hbad
      exact oriented y x hyx ⟨hbad.2.trans (hc x y), hbad.1.trans (hc x y)⟩

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_certified_link7 :
  let h_FullNeighborhood_Threshold13Support_H1 : Prop :=
    ∀ (k : ℕ) (L : SimpleGraph (Fin k)), k ≤ 7 → L.CliqueFree 3 →
      ∀ c : Fin k → Fin k → Bool, (∀ x y, c x y = c y x) →
        ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y)

  h_FullNeighborhood_Threshold13Support_H1 := by
  let h_FullNeighborhood_Threshold13Support_H1 : Prop :=
    ∀ (k : ℕ) (L : SimpleGraph (Fin k)), k ≤ 7 → L.CliqueFree 3 →
      ∀ c : Fin k → Fin k → Bool, (∀ x y, c x y = c y x) →
        ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y)

  let h_FullNeighborhood_Threshold13Support_Bip (G : SimpleGraph (Fin 7)) : Prop :=
    ∃ d : (Fin 7) → Bool, ∀ x y, G.Adj x y → d x ≠ d y

  let h_FullNeighborhood_Threshold13Support_cycleEdges : List ((Fin 7) × (Fin 7)) :=
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

  let h_FullNeighborhood_Threshold13Support_templateEdges (t : Fin 3) : List ((Fin 7) × (Fin 7)) :=
    h_FullNeighborhood_Threshold13Support_cycleEdges ++
      (match t.val with
        | 0 => [(5, 0), (5, 2), (6, 0), (6, 2)]
        | 1 => [(5, 0), (5, 2), (6, 1), (6, 3), (5, 6)]
        | _ => [(5, 0), (5, 2), (6, 2), (6, 4)])

  let h_FullNeighborhood_Threshold13Support_TemplateAdj (t : Fin 3) (x y : (Fin 7)) : Prop :=
    (x, y) ∈ h_FullNeighborhood_Threshold13Support_templateEdges t ∨ (y, x) ∈ h_FullNeighborhood_Threshold13Support_templateEdges t

  letI (t : Fin 3) (x y : (Fin 7)) : Decidable (h_FullNeighborhood_Threshold13Support_TemplateAdj t x y) := by
    unfold h_FullNeighborhood_Threshold13Support_TemplateAdj
    infer_instance

  have helper : h_FullNeighborhood_Threshold13Support_H1 := by
    classical
    intro k L hk ht c hc
    obtain ⟨f, M, htM, hsM, hmap⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_exists_maximal_tf k L hk ht
    by_cases hb : h_FullNeighborhood_Threshold13Support_Bip M
    · obtain ⟨d, hd⟩ := hb
      refine ⟨fun i => d (f i), ?_⟩
      intro i j hij hbad
      exact hd (f i) (f j) (hmap i j hij) (hbad.1.trans hbad.2.symm)
    · obtain ⟨a, ha⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_exists_c5_of_not_bipartite M htM hsM hb
      have ho := Erdos151.Pack_FullNeighborhood_Threshold13Support_outside_deg_two_in_c5 M htM hsM a ha
      obtain ⟨t, e, he⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_three_templates_cover M htM hsM a ha ho
      let g : Fin k → (Fin 7) := fun i => e (f i)
      have hg : Function.Injective g := fun _ _ h => f.injective (e.injective h)
      let C (x y : (Fin 7)) : Bool :=
        if h : ∃ i j : Fin k, g i = x ∧ g j = y then
          c (Classical.choose h) (Classical.choose (Classical.choose_spec h))
        else false
      have C_eq (i j : Fin k) : C (g i) (g j) = c i j := by
        have h : ∃ u v : Fin k, g u = g i ∧ g v = g j := ⟨i, j, rfl, rfl⟩
        have hs := Classical.choose_spec (Classical.choose_spec h)
        have hi : Classical.choose h = i := hg hs.1
        have hj : Classical.choose (Classical.choose_spec h) = j := hg hs.2
        simp only [C, dif_pos h]
        exact (congrArg (fun u => c u (Classical.choose (Classical.choose_spec h))) hi).trans
          (congrArg (c i) hj)
      have C_sym (x y : (Fin 7)) : C x y = C y x := by
        by_cases h : ∃ i j : Fin k, g i = x ∧ g j = y
        · obtain ⟨i, j, rfl, rfl⟩ := h
          simpa only [C_eq] using hc i j
        · have h' : ¬ ∃ i j : Fin k, g i = y ∧ g j = x := by
            rintro ⟨j, i, hj, hi⟩
            exact h ⟨i, j, hi, hj⟩
          simp only [C, dif_neg h, dif_neg h']
      obtain ⟨d, hd⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_templates_colorable t C C_sym
      refine ⟨fun i => d (g i), ?_⟩
      intro i j hij
      have hEdge : h_FullNeighborhood_Threshold13Support_TemplateAdj t (g i) (g j) := he (f i) (f j) (hmap i j hij)
      simpa only [C_eq] using hd (g i) (g j) hEdge

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_transversal_le_of_free :
  ∀ {n k : ℕ} (G : SimpleGraph (Fin n))
      (S : Finset (Fin n)) (hk : k ≤ S.card)
      (hfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S),
  G.cliqueTransversalNumber ≤ n - k := by
  have helper {n k : ℕ} (G : SimpleGraph (Fin n))
      (S : Finset (Fin n)) (hk : k ≤ S.card)
      (hfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S) :
      G.cliqueTransversalNumber ≤ n - k := by
    classical
    have hT : G.IsCliqueTransversal Sᶜ := by
      intro K hK
      by_contra! h
      apply hfree K hK
      intro x hx
      exact not_not.mp (by simpa only [mem_compl] using h x hx)
    have hle : G.cliqueTransversalNumber ≤ Sᶜ.card := csInf_le' ⟨Sᶜ, hT, rfl⟩
    rw [card_compl, Fintype.card_fin] at hle
    exact hle.trans (Nat.sub_le_sub_left hk n)

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_indep :
  ∀ {param_h_FullNeighborhood_Threshold13Support_V : Type} {G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V} {I : Finset param_h_FullNeighborhood_Threshold13Support_V}
      (hI : G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V)),
  ∀ K : Finset param_h_FullNeighborhood_Threshold13Support_V, G.IsBigMaximalClique K → ¬ K ⊆ I := by
  have helper {param_h_FullNeighborhood_Threshold13Support_V : Type} {G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V} {I : Finset param_h_FullNeighborhood_Threshold13Support_V}
      (hI : G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V)) :
      ∀ K : Finset param_h_FullNeighborhood_Threshold13Support_V, G.IsBigMaximalClique K → ¬ K ⊆ I := by
    intro K hK hKI
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hK.2
    exact hI (hKI ha) (hKI hb) hab (hK.1.1 ha hb hab)

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_neighbor_subset :
  ∀ {param_h_FullNeighborhood_Threshold13Support_V : Type} {G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V} {v : param_h_FullNeighborhood_Threshold13Support_V} {S : Finset param_h_FullNeighborhood_Threshold13Support_V}
      (hS : ∀ u ∈ S, G.Adj v u),
  ∀ K : Finset param_h_FullNeighborhood_Threshold13Support_V, G.IsBigMaximalClique K → ¬ K ⊆ S := by
  have helper {param_h_FullNeighborhood_Threshold13Support_V : Type} {G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V} {v : param_h_FullNeighborhood_Threshold13Support_V} {S : Finset param_h_FullNeighborhood_Threshold13Support_V}
      (hS : ∀ u ∈ S, G.Adj v u) :
      ∀ K : Finset param_h_FullNeighborhood_Threshold13Support_V, G.IsBigMaximalClique K → ¬ K ⊆ S := by
    classical
    intro K hK hKS
    have hcl : G.IsClique (↑(insert v K) : Set param_h_FullNeighborhood_Threshold13Support_V) := by
      rw [coe_insert]
      exact hK.1.1.insert (fun u hu _ => hS u (hKS hu))
    have hv : v ∈ K := hK.1.2 hcl (subset_insert v K) (mem_insert_self v K)
    exact G.irrefl (hS v (hKS hv))

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_not_four_clique :
  ∀ {param_h_FullNeighborhood_Threshold13Support_V : Type} {G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V} (hG : G.CliqueFree 4)
      {v a b c : param_h_FullNeighborhood_Threshold13Support_V} (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
      (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c),
  False := by
  have helper {param_h_FullNeighborhood_Threshold13Support_V : Type} {G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V} (hG : G.CliqueFree 4)
      {v a b c : param_h_FullNeighborhood_Threshold13Support_V} (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
      (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
    classical
    apply hG {v, a, b, c}
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hva
      · exact hvb
      · exact hvc
      · exact hva.symm
      · exact (hxy rfl).elim
      · exact hab
      · exact hac
      · exact hvb.symm
      · exact hab.symm
      · exact (hxy rfl).elim
      · exact hbc
      · exact hvc.symm
      · exact hac.symm
      · exact hbc.symm
      · exact (hxy rfl).elim
    · have hv1 : v ∉ ({a, b, c} : Finset param_h_FullNeighborhood_Threshold13Support_V) := by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨hva.ne, hvb.ne, hvc.ne⟩
      have ha1 : a ∉ ({b, c} : Finset param_h_FullNeighborhood_Threshold13Support_V) := by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab.ne, hac.ne⟩
      rw [card_insert_of_notMem hv1, card_insert_of_notMem ha1, card_pair hbc.ne]

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone :
  ∀ {param_h_FullNeighborhood_Threshold13Support_V : Type} {G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V}
      (hG : G.CliqueFree 4) (S : Finset param_h_FullNeighborhood_Threshold13Support_V),
  (∀ K : Finset param_h_FullNeighborhood_Threshold13Support_V, G.IsBigMaximalClique K → ¬ K ⊆ S) ↔
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
    (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) := by
  have helper {param_h_FullNeighborhood_Threshold13Support_V : Type} {G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V}
      (hG : G.CliqueFree 4) (S : Finset param_h_FullNeighborhood_Threshold13Support_V) :
      (∀ K : Finset param_h_FullNeighborhood_Threshold13Support_V, G.IsBigMaximalClique K → ¬ K ⊆ S) ↔
        (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
        (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) := by
    classical
    constructor
    · intro hfree
      refine ⟨?_, ?_⟩
      · intro a ha b hb c hc ⟨hab, hac, hbc⟩
        have h3 : G.IsNClique 3 {a, b, c} :=
          is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
        have hmax : Maximal (fun t : Finset param_h_FullNeighborhood_Threshold13Support_V => G.IsClique (t : Set param_h_FullNeighborhood_Threshold13Support_V)) {a, b, c} := by
          refine ⟨h3.1, ?_⟩
          intro t ht hsub x hx
          by_contra hx3
          have ha' : a ∈ t := hsub (by simp)
          have hb' : b ∈ t := hsub (by simp)
          have hc' : c ∈ t := hsub (by simp)
          have hxa : x ≠ a := fun h => hx3 (by simp [h])
          have hxb : x ≠ b := fun h => hx3 (by simp [h])
          have hxc : x ≠ c := fun h => hx3 (by simp [h])
          exact Erdos151.Pack_FullNeighborhood_Threshold13Support_not_four_clique hG (ht hx ha' hxa) (ht hx hb' hxb) (ht hx hc' hxc) hab hac hbc
        apply hfree {a, b, c} ⟨hmax, by rw [h3.2]; omega⟩
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · intro a ha b hb hab
        by_contra! hlone
        have h2 : G.IsClique (({a, b} : Finset param_h_FullNeighborhood_Threshold13Support_V) : Set param_h_FullNeighborhood_Threshold13Support_V) := by
          intro x hx y hy hxy
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · exact hab
          · exact hab.symm
          · exact (hxy rfl).elim
        have hmax : Maximal (fun t : Finset param_h_FullNeighborhood_Threshold13Support_V => G.IsClique (t : Set param_h_FullNeighborhood_Threshold13Support_V)) {a, b} := by
          refine ⟨h2, ?_⟩
          intro t ht hsub x hx
          by_contra hx2
          have hxa : x ≠ a := fun h => hx2 (by simp [h])
          have hxb : x ≠ b := fun h => hx2 (by simp [h])
          have ha' : a ∈ t := hsub (by simp)
          have hb' : b ∈ t := hsub (by simp)
          exact hlone x (ht hx ha' hxa) (ht hx hb' hxb)
        apply hfree {a, b} ⟨hmax, by rw [card_pair hab.ne]⟩
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
    · rintro ⟨htri, hlone⟩ K hK hKS
      by_cases h3 : 3 ≤ K.card
      · obtain ⟨t, htK, ht3⟩ := exists_subset_card_eq h3
        have hcl : G.IsNClique 3 t :=
          ⟨fun x hx y hy hxy => hK.1.1 (htK hx) (htK hy) hxy, ht3⟩
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hcl
        exact htri a (hKS (htK (by simp))) b (hKS (htK (by simp))) c (hKS (htK (by simp)))
          ⟨hab, hac, hbc⟩
      · have h2 : K.card = 2 := by have := hK.2; omega
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
        have hadj : G.Adj a b := hK.1.1 (by simp) (by simp) hab
        obtain ⟨z, hza, hzb⟩ := hlone a (hKS (by simp)) b (hKS (by simp)) hadj
        have hcl : G.IsClique (↑(insert z ({a, b} : Finset param_h_FullNeighborhood_Threshold13Support_V)) : Set param_h_FullNeighborhood_Threshold13Support_V) := by
          rw [coe_insert]
          apply hK.1.1.insert
          intro u hu _
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
          rcases hu with rfl | rfl
          · exact hza
          · exact hzb
        have hz : z ∈ ({a, b} : Finset param_h_FullNeighborhood_Threshold13Support_V) :=
          hK.1.2 hcl (subset_insert z ({a, b} : Finset param_h_FullNeighborhood_Threshold13Support_V)) (mem_insert_self z ({a, b} : Finset param_h_FullNeighborhood_Threshold13Support_V))
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact G.irrefl hza
        · exact G.irrefl hzb

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_H_attained :
  ∀ {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3),
  ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  have helper {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
      ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
    let sizes : Set ℕ :=
      {k | ∀ Q : SimpleGraph (Fin n), Q.CliqueFree 3 → ∃ s, Q.IsNIndepSet k s}
    have hne : sizes.Nonempty := ⟨0, fun _ _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
    have hfin : sizes.Finite := (Set.finite_Iic n).subset fun k hk => by
      obtain ⟨s, hs⟩ := hk F hF
      simpa [hs.card_eq] using card_le_univ s
    exact hne.csSup_mem hfin F hF

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_bound_of_good_coloring :
  ∀ {n : ℕ} (G : SimpleGraph (Fin n))
      (c : Sym2 (Fin n) → Bool)
      (hc : ∀ t : Finset (Fin n), G.IsNClique 3 t →
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)),
  G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  have helper {n : ℕ} (G : SimpleGraph (Fin n))
      (c : Sym2 (Fin n) → Bool)
      (hc : ∀ t : Finset (Fin n), G.IsNClique 3 t →
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) :
      G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
    classical
    let F : SimpleGraph (Fin n) := {
      Adj := fun x y => G.Adj x y ∧ (c s(x, y) = true ∨ ¬ ∃ z, G.Adj z x ∧ G.Adj z y)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim
        (fun ht => Or.inl (by rwa [Sym2.eq_swap]))
        (fun hl => Or.inr (fun ⟨z, hzy, hzx⟩ => hl ⟨z, hzx, hzy⟩))⟩⟩
      loopless := ⟨fun _ h => G.irrefl h.1⟩ }
    have hF : F.CliqueFree 3 := by
      intro t ht
      have htG : G.IsNClique 3 t := ⟨fun x hx y hy hxy => (ht.1 hx hy hxy).1, ht.2⟩
      obtain ⟨a, ha, b, hb, hab, hfalse⟩ := (hc t htG).2
      have hFab := ht.1 ha hb hab
      have htri : ∃ z, G.Adj z a ∧ G.Adj z b := by
        have hne : ¬ t ⊆ {a, b} := by
          intro hsub
          have := card_le_card hsub
          rw [ht.2, card_pair hab] at this
          omega
        obtain ⟨z, hz, hz2⟩ := not_subset.mp hne
        have hza : z ≠ a := fun h => hz2 (by simp [h])
        have hzb : z ≠ b := fun h => hz2 (by simp [h])
        exact ⟨z, (ht.1 hz ha hza).1, (ht.1 hz hb hzb).1⟩
      have htrue : c s(a, b) = true := hFab.2.resolve_right (fun h => h htri)
      rw [hfalse] at htrue
      exact Bool.false_ne_true htrue
    obtain ⟨I, hI⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_H_attained F hF
    apply Erdos151.Pack_FullNeighborhood_Threshold13Support_transversal_le_of_free G I hI.card_eq.ge
    intro K hK hKI
    by_cases h3 : 3 ≤ K.card
    · obtain ⟨t, htK, ht3⟩ := exists_subset_card_eq h3
      have htG : G.IsNClique 3 t := ⟨fun x hx y hy hxy => hK.1.1 (htK hx) (htK hy) hxy, ht3⟩
      obtain ⟨a, ha, b, hb, hab, htrue⟩ := (hc t htG).1
      exact hI.isIndepSet (hKI (htK ha)) (hKI (htK hb)) hab ⟨htG.1 ha hb hab, Or.inl htrue⟩
    · have h2 : K.card = 2 := by have := hK.2; omega
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
      have hadj : G.Adj a b := hK.1.1 (by simp) (by simp) hab
      have hlone : ¬ ∃ z, G.Adj z a ∧ G.Adj z b := by
        rintro ⟨z, hza, hzb⟩
        have hcl : G.IsClique (↑(insert z ({a, b} : Finset (Fin n))) : Set (Fin n)) := by
          rw [coe_insert]
          apply hK.1.1.insert
          intro u hu _
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
          rcases hu with rfl | rfl
          · exact hza
          · exact hzb
        have hz : z ∈ ({a, b} : Finset (Fin n)) :=
          hK.1.2 hcl (subset_insert z ({a, b} : Finset (Fin n))) (mem_insert_self z ({a, b} : Finset (Fin n)))
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact G.irrefl hza
        · exact G.irrefl hzb
      exact hI.isIndepSet (hKI (by simp)) (hKI (by simp)) hab ⟨hadj, Or.inr hlone⟩

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_has_both_signs :
  ∀ {E : Type} (s : Finset E) (z : E → ℚ)
      (htot : ∑ i ∈ s, z i = 0) (hnz : ∃ i ∈ s, z i ≠ 0),
  (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
  have helper {E : Type} (s : Finset E) (z : E → ℚ)
      (htot : ∑ i ∈ s, z i = 0) (hnz : ∃ i ∈ s, z i ≠ 0) :
      (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
    obtain ⟨i, hi, hne⟩ := hnz
    constructor
    · by_contra! hle
      have hneg : ∑ j ∈ s, -z j = 0 := by simp [htot]
      have h0 := (sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (hle j hj))).mp hneg i hi
      exact hne (neg_eq_zero.mp h0)
    · by_contra! hge
      exact hne ((sum_eq_zero_iff_of_nonneg hge).mp htot i hi)

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_hypergraph_density :
  ∀ {E T : Type} [Fintype E] [Fintype T] (param_h_Clique151Rank_row : T → Finset E)
      (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ param_h_Clique151Rank_row t, c i = true) ∧ ∃ j ∈ param_h_Clique151Rank_row t, c j = false)
      (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ param_h_Clique151Rank_row t →
        (∃ i ∈ param_h_Clique151Rank_row t, c i = true) ∧ ∃ j ∈ param_h_Clique151Rank_row t, c j = false),
  Fintype.card E ≤ Fintype.card T := by
  have helper {E T : Type} [Fintype E] [Fintype T] (param_h_Clique151Rank_row : T → Finset E)
      (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ param_h_Clique151Rank_row t, c i = true) ∧ ∃ j ∈ param_h_Clique151Rank_row t, c j = false)
      (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ param_h_Clique151Rank_row t →
        (∃ i ∈ param_h_Clique151Rank_row t, c i = true) ∧ ∃ j ∈ param_h_Clique151Rank_row t, c j = false) :
      Fintype.card E ≤ Fintype.card T := by
    classical
    let A : (E → ℚ) →ₗ[ℚ] (T → ℚ) :=
      { toFun := fun f t => ∑ i ∈ param_h_Clique151Rank_row t, f i
        map_add' := by intros; ext; simp [Finset.sum_add_distrib]
        map_smul' := by intros; ext; simp [Finset.mul_sum] }
    have htriv : ∀ z, A z = 0 → z = 0 := by
      intro z hz
      by_contra hne
      obtain ⟨e, he⟩ : ∃ e, z e ≠ 0 := by
        by_contra! hall
        exact hne (funext hall)
      obtain ⟨c, hc⟩ := hmin e
      let c' (i : E) : Bool := if z i = 0 then c i else decide (0 < z i)
      apply hram
      refine ⟨c', fun t => ?_⟩
      by_cases h0 : ∀ i ∈ param_h_Clique151Rank_row t, z i = 0
      · obtain ⟨⟨i, hi, hci⟩, ⟨j, hj, hcj⟩⟩ := hc t (fun h => he (h0 e h))
        exact ⟨⟨i, hi, by simp [c', h0 i hi, hci]⟩, ⟨j, hj, by simp [c', h0 j hj, hcj]⟩⟩
      · push Not at h0
        obtain ⟨⟨i, hi, hpos⟩, ⟨j, hj, hneg⟩⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_has_both_signs (param_h_Clique151Rank_row t) z (congrFun hz t) h0
        exact ⟨⟨i, hi, by simp [c', hpos.ne', hpos]⟩, ⟨j, hj, by simp [c', hneg.ne, hneg.not_gt]⟩⟩
    have hinj : Function.Injective A := fun x y hxy =>
      sub_eq_zero.mp (htriv (x - y) (by simp [map_sub, hxy]))
    simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_core_with_two_triangles :
  let h_OMA_TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

  let h_FullNeighborhood_Threshold13Support_H1 : Prop :=
    ∀ (k : ℕ) (L : SimpleGraph (Fin k)), k ≤ 7 → L.CliqueFree 3 →
      ∀ c : Fin k → Fin k → Bool, (∀ x y, c x y = c y x) →
        ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y)

  ∀ {n : ℕ} (hlink : h_FullNeighborhood_Threshold13Support_H1) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
      (param_h_Clique151Rank_harrow : ¬ ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)),
  ∃ C : SimpleGraph (Fin n), C ≤ G ∧
    (∃ u v, C.Adj u v) ∧
    (∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) ∧
    (∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) ∧
    (C.edgeFinset.card ≤ (C.cliqueFinset 3).card) ∧
    (∀ v, 0 < C.degree v → 8 ≤ C.degree v) ∧
    (¬ h_OMA_TriangleEdgeColorable C) ∧
    (∀ e ∈ C.edgeSet, h_OMA_TriangleEdgeColorable (C.deleteEdges {e})) := by
  let h_OMA_TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

  let h_FullNeighborhood_Threshold13Support_H1 : Prop :=
    ∀ (k : ℕ) (L : SimpleGraph (Fin k)), k ≤ 7 → L.CliqueFree 3 →
      ∀ c : Fin k → Fin k → Bool, (∀ x y, c x y = c y x) →
        ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y)

  have helper {n : ℕ} (hlink : h_FullNeighborhood_Threshold13Support_H1) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
      (param_h_Clique151Rank_harrow : ¬ ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) :
      ∃ C : SimpleGraph (Fin n), C ≤ G ∧
        (∃ u v, C.Adj u v) ∧
        (∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) ∧
        (∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) ∧
        (C.edgeFinset.card ≤ (C.cliqueFinset 3).card) ∧
        (∀ v, 0 < C.degree v → 8 ≤ C.degree v) ∧
        (¬ h_OMA_TriangleEdgeColorable C) ∧
        (∀ e ∈ C.edgeSet, h_OMA_TriangleEdgeColorable (C.deleteEdges {e})) := by
    classical
    let Good (D : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
      ∀ t : Finset (Fin n), D.IsNClique 3 t →
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)
    let Arr (D : SimpleGraph (Fin n)) : Prop := ¬ ∃ c, Good D c
    obtain ⟨C, hCG, hmin⟩ := exists_minimal_le_of_wellFoundedLT Arr G param_h_Clique151Rank_harrow
    have hC4 : C.CliqueFree 4 := hG.anti hCG
    have hbelow : ∀ D < C, ∃ c, Good D c := by
      intro D hlt
      by_contra hnc
      exact hlt.not_ge (hmin.2 hnc hlt.le)
    have hedge : ∃ u v, C.Adj u v := by
      by_contra! hno
      apply hmin.1
      refine ⟨fun _ => false, fun t ht => ?_⟩
      obtain ⟨a, b, _, hab, _⟩ := is3Clique_iff.mp ht
      exact (hno a b hab).elim
    have hdelE : ∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c := by
      intro e he
      apply hbelow (C.deleteEdges {e})
      refine lt_of_le_of_ne (C.deleteEdges_le _) ?_
      intro heq
      have hnot : e ∉ (C.deleteEdges {e}).edgeSet := by simp [SimpleGraph.edgeSet_deleteEdges]
      rw [heq] at hnot
      exact hnot he
    have htri : ∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b := by
      intro a b hab
      obtain ⟨c, hc⟩ := hdelE s(a, b) hab
      by_contra! hno
      apply hmin.1
      refine ⟨c, fun t ht => hc t ⟨?_, ht.2⟩⟩
      intro x hx y hy hxy
      refine SimpleGraph.deleteEdges_adj.mpr ⟨ht.1 hx hy hxy, ?_⟩
      intro heq
      change s(x, y) = s(a, b) at heq
      have hne : ¬ t ⊆ {a, b} := by
        intro hsub
        have := card_le_card hsub
        rw [ht.2, card_pair hab.ne] at this
        omega
      obtain ⟨z, hz, hz2⟩ := not_subset.mp hne
      have hza : z ≠ a := fun h => hz2 (by simp [h])
      have hzb : z ≠ b := fun h => hz2 (by simp [h])
      have hmem : a ∈ t ∧ b ∈ t := by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hx, hy⟩
        · exact ⟨hy, hx⟩
      exact hno z (ht.1 hz hmem.1 hza) (ht.1 hz hmem.2 hzb)
    have hdens : C.edgeFinset.card ≤ (C.cliqueFinset 3).card := by
      let E := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}
      let T := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}
      let param_h_Clique151Rank_pairs (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)
      let param_h_Clique151Rank_row (t : T) : Finset E := (param_h_Clique151Rank_pairs t.val).subtype (· ∈ C.edgeFinset)
      have param_h_Clique151Rank_hmem_pairs : ∀ {t : Finset (Fin n)} {a b : Fin n},
          s(a, b) ∈ param_h_Clique151Rank_pairs t ↔ a ∈ t ∧ b ∈ t ∧ a ≠ b := by
        intro t a b; simp [param_h_Clique151Rank_pairs, and_assoc]
      have param_h_Clique151Rank_hpairs_edge : ∀ (t : T) {e : Sym2 (Fin n)}, e ∈ param_h_Clique151Rank_pairs t.val → e ∈ C.edgeFinset := by
        intro t e he
        induction e using Sym2.inductionOn with
        | _ a b =>
          obtain ⟨ha, hb, hab⟩ := param_h_Clique151Rank_hmem_pairs.mp he
          have ht3 : C.IsNClique 3 t.val := (C.mem_cliqueFinset_iff).mp t.property
          exact C.mem_edgeFinset.mpr (ht3.1 ha hb hab)
      have hram : ¬ ∃ c : E → Bool, ∀ t : T,
          (∃ i ∈ param_h_Clique151Rank_row t, c i = true) ∧ ∃ j ∈ param_h_Clique151Rank_row t, c j = false := by
        rintro ⟨c, hc⟩
        apply hmin.1
        refine ⟨fun e => if h : e ∈ C.edgeFinset then c ⟨e, h⟩ else false, fun t ht => ?_⟩
        let t' : T := ⟨t, C.mem_cliqueFinset_iff.mpr ht⟩
        obtain ⟨⟨⟨e, he⟩, her, hce⟩, ⟨⟨f, hf⟩, hfr, hcf⟩⟩ := hc t'
        have hep : e ∈ param_h_Clique151Rank_pairs t := Finset.mem_subtype.mp her
        have hfp : f ∈ param_h_Clique151Rank_pairs t := Finset.mem_subtype.mp hfr
        constructor
        · induction e using Sym2.inductionOn with
          | _ a b =>
            obtain ⟨ha, hb, hab⟩ := param_h_Clique151Rank_hmem_pairs.mp hep
            exact ⟨a, ha, b, hb, hab, by simpa [he] using hce⟩
        · induction f using Sym2.inductionOn with
          | _ a b =>
            obtain ⟨ha, hb, hab⟩ := param_h_Clique151Rank_hmem_pairs.mp hfp
            exact ⟨a, ha, b, hb, hab, by simpa [hf] using hcf⟩
      have hmine : ∀ e : E, ∃ c : E → Bool, ∀ t : T, e ∉ param_h_Clique151Rank_row t →
          (∃ i ∈ param_h_Clique151Rank_row t, c i = true) ∧ ∃ j ∈ param_h_Clique151Rank_row t, c j = false := by
        intro e
        obtain ⟨c, hc⟩ := hdelE e.val (C.mem_edgeFinset.mp e.property)
        refine ⟨fun x => c x.val, fun t hnot => ?_⟩
        have ht3 : C.IsNClique 3 t.val := C.mem_cliqueFinset_iff.mp t.property
        have hsurv : (C.deleteEdges {e.val}).IsNClique 3 t.val := by
          refine ⟨?_, ht3.2⟩
          intro a ha b hb hab
          refine SimpleGraph.deleteEdges_adj.mpr ⟨ht3.1 ha hb hab, ?_⟩
          intro heq
          change s(a, b) = e.val at heq
          apply hnot
          refine Finset.mem_subtype.mpr ?_
          rw [← heq]
          exact param_h_Clique151Rank_hmem_pairs.mpr ⟨ha, hb, hab⟩
        obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨a', ha', b', hb', hab', hfalse⟩⟩ := hc t.val hsurv
        have hp1 : s(a, b) ∈ param_h_Clique151Rank_pairs t.val := param_h_Clique151Rank_hmem_pairs.mpr ⟨ha, hb, hab⟩
        have hp2 : s(a', b') ∈ param_h_Clique151Rank_pairs t.val := param_h_Clique151Rank_hmem_pairs.mpr ⟨ha', hb', hab'⟩
        exact ⟨⟨⟨s(a, b), param_h_Clique151Rank_hpairs_edge t hp1⟩, Finset.mem_subtype.mpr hp1, htrue⟩,
               ⟨⟨s(a', b'), param_h_Clique151Rank_hpairs_edge t hp2⟩, Finset.mem_subtype.mpr hp2, hfalse⟩⟩
      have hcard := Erdos151.Pack_FullNeighborhood_Threshold13Support_hypergraph_density param_h_Clique151Rank_row hram hmine
      have hEcard : Fintype.card E = C.edgeFinset.card := Fintype.card_coe C.edgeFinset
      have hTcard : Fintype.card T = (C.cliqueFinset 3).card := Fintype.card_coe (C.cliqueFinset 3)
      omega
    have hdeg : ∀ v, 0 < C.degree v → 8 ≤ C.degree v := by
      intro v hv
      by_contra! hlt
      obtain ⟨u0, hu0⟩ := (C.degree_pos_iff_exists_adj v).mp hv
      obtain ⟨c, hc⟩ := hbelow (C.deleteIncidenceSet v) (by
        refine lt_of_le_of_ne (C.deleteIncidenceSet_le _) ?_
        intro heq
        have hbad : (C.deleteIncidenceSet v).Adj v u0 := by rwa [heq]
        exact (SimpleGraph.deleteIncidenceSet_adj.mp hbad).2.1 rfl)
      let N := C.neighborFinset v
      let k := N.card
      have hk : k ≤ 7 := by
        have : k = C.degree v := C.card_neighborFinset_eq_degree v
        omega
      let eqv : Fin k ≃ N := (Fintype.equivFinOfCardEq (Fintype.card_coe N)).symm
      let L : SimpleGraph (Fin k) := {
        Adj := fun i j => C.Adj (eqv i).val (eqv j).val
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => C.irrefl h⟩ }
      have hL3 : L.CliqueFree 3 := by
        intro t ht
        obtain ⟨i, j, l, hij, hil, hjl, rfl⟩ := is3Clique_iff.mp ht
        exact Erdos151.Pack_FullNeighborhood_Threshold13Support_not_four_clique hC4
          ((C.mem_neighborFinset v _).mp (eqv i).property)
          ((C.mem_neighborFinset v _).mp (eqv j).property)
          ((C.mem_neighborFinset v _).mp (eqv l).property)
          hij hil hjl
      let colEdge (i j : Fin k) : Bool := c s((eqv i).val, (eqv j).val)
      have hsym : ∀ i j, colEdge i j = colEdge j i := fun i j => by simp [colEdge, Sym2.eq_swap]
      obtain ⟨d, hd⟩ := hlink k L hk hL3 colEdge hsym
      let colOf (x : Fin n) : Bool := if hx : x ∈ N then d (eqv.symm ⟨x, hx⟩) else false
      let c' : Sym2 (Fin n) → Bool := Sym2.lift ⟨fun x y =>
        if x = v then colOf y else if y = v then colOf x else c s(x, y), by
        intro x y
        by_cases hx : x = v <;> by_cases hy : y = v
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy, Sym2.eq_swap]⟩
      apply hmin.1
      refine ⟨c', fun t ht => ?_⟩
      by_cases hvt : v ∈ t
      · have hcard : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, ht.2]
        obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hcard
        have hav_ne : a ≠ v := (mem_erase.mp (by rw [heq]; simp)).1
        have hbv_ne : b ≠ v := (mem_erase.mp (by rw [heq]; simp)).1
        have htab : t = {v, a, b} := by rw [← insert_erase hvt, heq]
        subst htab
        have hva : C.Adj v a := ht.1 (by simp) (by simp) hav_ne.symm
        have hvb : C.Adj v b := ht.1 (by simp) (by simp) hbv_ne.symm
        have hab' : C.Adj a b := ht.1 (by simp) (by simp) hab
        have haN : a ∈ N := (C.mem_neighborFinset v a).mpr hva
        have hbN : b ∈ N := (C.mem_neighborFinset v b).mpr hvb
        let i := eqv.symm ⟨a, haN⟩
        let j := eqv.symm ⟨b, hbN⟩
        have heqvi : (eqv i).val = a := by simp [i]
        have heqvj : (eqv j).val = b := by simp [j]
        have hLij : L.Adj i j := by change C.Adj (eqv i).val (eqv j).val; rw [heqvi, heqvj]; exact hab'
        have hnot := hd i j hLij
        have hcva : c' s(v, a) = d i := by simp [c', colOf, haN, i]
        have hcvb : c' s(v, b) = d j := by simp [c', colOf, hbN, j]
        have hcab : c' s(a, b) = colEdge i j := by
          simp [c', hav_ne, hbv_ne, colEdge, heqvi, heqvj]
        cases h1 : d i <;> cases h2 : d j <;> cases h3 : colEdge i j
        · exact (hnot ⟨by rw [h1, h3], by rw [h2, h3]⟩).elim
        · exact ⟨⟨a, by simp, b, by simp, hab, by rw [hcab, h3]⟩,
                 ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
        · exact ⟨⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩,
                 ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
        · exact ⟨⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩,
                 ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
        · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
                 ⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩⟩
        · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
                 ⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩⟩
        · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
                 ⟨a, by simp, b, by simp, hab, by rw [hcab, h3]⟩⟩
        · exact (hnot ⟨by rw [h1, h3], by rw [h2, h3]⟩).elim
      · have hsurv : (C.deleteIncidenceSet v).IsNClique 3 t := by
          refine ⟨?_, ht.2⟩
          intro a ha b hb hab
          exact SimpleGraph.deleteIncidenceSet_adj.mpr
            ⟨ht.1 ha hb hab, fun h => hvt (h ▸ ha), fun h => hvt (h ▸ hb)⟩
        obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨a', ha', b', hb', hab', hfalse⟩⟩ := hc t hsurv
        have hav : a ≠ v := fun h => hvt (h ▸ ha)
        have hbv : b ≠ v := fun h => hvt (h ▸ hb)
        have hav' : a' ≠ v := fun h => hvt (h ▸ ha')
        have hbv' : b' ≠ v := fun h => hvt (h ▸ hb')
        exact ⟨⟨a, ha, b, hb, hab, by simp [c', hav, hbv, htrue]⟩,
               ⟨a', ha', b', hb', hab', by simp [c', hav', hbv', hfalse]⟩⟩
    exact ⟨C, hCG, hedge, htri, Erdos151.Pack_FullNeighborhood_double_common C hmin.1 hdelE, hdens, hdeg, hmin.1, hdelE⟩

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_link_eq_twice_tri :
  ∀ {n : ℕ} (C : SimpleGraph (Fin n)),
  ∀ v : Fin n,
       (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
         2 * ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := by
  have helper {n : ℕ} (C : SimpleGraph (Fin n)) : ∀ v : Fin n,
        (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
          2 * ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := by
      classical
      intro v
      let P := (C.neighborFinset v ×ˢ C.neighborFinset v).filter (fun p => C.Adj p.1 p.2)
      have hP : P.card = ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.card_filter]
      rw [← hP]
      let f : Fin n × Fin n → Finset (Fin n) := fun p => {v, p.1, p.2}
      have hmaps : ∀ p ∈ P, f p ∈ (C.cliqueFinset 3).filter (fun t => v ∈ t) := by
        intro ⟨a, b⟩ hp
        simp only [P, mem_filter, mem_product, C.mem_neighborFinset] at hp
        refine mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr ?_, by simp [f]⟩
        exact is3Clique_triple_iff.mpr ⟨hp.1.1, hp.1.2, hp.2⟩
      have hfib : ∀ t ∈ (C.cliqueFinset 3).filter (fun t => v ∈ t),
          (P.filter (fun p => f p = t)).card = 2 := by
        intro t ht
        obtain ⟨ht3, hvt⟩ := mem_filter.mp ht
        have hcl := C.mem_cliqueFinset_iff.mp ht3
        have hcard : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, hcl.2]
        obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hcard
        have ht_eq : t = {v, a, b} := by rw [← insert_erase hvt, heq]
        have hva : C.Adj v a := hcl.1 hvt (by rw [ht_eq]; simp) (by
          intro h; have : a ∈ t.erase v := by rw [heq]; simp
          exact (mem_erase.mp this).1 h.symm)
        have hvb : C.Adj v b := hcl.1 hvt (by rw [ht_eq]; simp) (by
          intro h; have : b ∈ t.erase v := by rw [heq]; simp
          exact (mem_erase.mp this).1 h.symm)
        have hab' : C.Adj a b := hcl.1 (by rw [ht_eq]; simp) (by rw [ht_eq]; simp) hab
        have hset : P.filter (fun p => f p = t) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [P, f, mem_filter, mem_product, C.mem_neighborFinset, mem_insert, mem_singleton,
            Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨hvx, hvy⟩, hxy⟩, hfeq⟩
            have hx : x ∈ ({a, b} : Finset (Fin n)) := by
              have hx1 : x ∈ t := by rw [← hfeq]; simp
              have hx2 : x ∈ t.erase v := mem_erase.mpr ⟨hvx.ne.symm, hx1⟩
              rwa [heq] at hx2
            have hy : y ∈ ({a, b} : Finset (Fin n)) := by
              have hy1 : y ∈ t := by rw [← hfeq]; simp
              have hy2 : y ∈ t.erase v := mem_erase.mpr ⟨hvy.ne.symm, hy1⟩
              rwa [heq] at hy2
            simp only [mem_insert, mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact (C.irrefl hxy).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact (C.irrefl hxy).elim
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨hva, hvb⟩, hab'⟩, ht_eq.symm⟩
            · refine ⟨⟨⟨hvb, hva⟩, hab'.symm⟩, ?_⟩
              rw [ht_eq]; ext z; simp [or_comm]
        rw [hset, card_pair]
        intro h
        exact hab (Prod.mk.inj h).1
      have hcnt := Finset.card_eq_sum_card_fiberwise hmaps
      rw [hcnt, Finset.sum_congr rfl hfib]
      simp [mul_comm]

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_sum_link_eq_six_tri :
  ∀ {n : ℕ} (C : SimpleGraph (Fin n)),
  (∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
    6 * (C.cliqueFinset 3).card := by
  have helper {n : ℕ} (C : SimpleGraph (Fin n)) :
      (∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
        6 * (C.cliqueFinset 3).card := by
    classical
    have hstep := Erdos151.Pack_FullNeighborhood_Threshold13Support_link_eq_twice_tri C
    simp_rw [hstep, ← Finset.mul_sum]
    have hsum3 : (∑ v : Fin n, ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card) =
        3 * (C.cliqueFinset 3).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have h3 : ∀ t ∈ C.cliqueFinset 3, (∑ v : Fin n, if v ∈ t then 1 else 0) = 3 := by
        intro t ht
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact (C.mem_cliqueFinset_iff.mp ht).2
      rw [Finset.sum_congr rfl h3]
      simp [mul_comm]
    rw [hsum3]
    omega

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_two_of_K4_free :
  ∀ {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (hG : G.CliqueFree 4)
      (A : Finset param_h_FullNeighborhood_Threshold13Support_V) (hA : 4 ≤ A.card),
  ∃ I ⊆ A, G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V) ∧ I.card = 2 := by
  have helper {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (hG : G.CliqueFree 4)
      (A : Finset param_h_FullNeighborhood_Threshold13Support_V) (hA : 4 ≤ A.card) :
      ∃ I ⊆ A, G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V) ∧ I.card = 2 := by
    classical
    by_contra! hno
    obtain ⟨S, hSA, hS4⟩ := exists_subset_card_eq hA
    apply hG S
    refine ⟨?_, hS4⟩
    intro x hx y hy hxy
    by_contra hna
    apply hno {x, y}
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact hSA ‹_›
    · intro u hu v hv huv hadj
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact huv rfl
      · exact hna hadj
      · exact hna hadj.symm
      · exact huv rfl
    · exact card_pair hxy

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_two_of_K3_free_on :
  ∀ {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (A : Finset param_h_FullNeighborhood_Threshold13Support_V)
      (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
      (hA : 3 ≤ A.card),
  ∃ I ⊆ A, G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V) ∧ I.card = 2 := by
  have helper {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (A : Finset param_h_FullNeighborhood_Threshold13Support_V)
      (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
      (hA : 3 ≤ A.card) :
      ∃ I ⊆ A, G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V) ∧ I.card = 2 := by
    classical
    obtain ⟨S, hSA, hS3⟩ := exists_subset_card_eq hA
    obtain ⟨a, S', haS', heqS, hS'2⟩ := Finset.card_eq_succ.mp hS3
    obtain ⟨b, c, hbc, rfl⟩ := card_eq_two.mp hS'2
    have haS : a ∈ A := hSA (by rw [← heqS]; simp)
    have hbS : b ∈ A := hSA (by rw [← heqS]; simp)
    have hcS : c ∈ A := hSA (by rw [← heqS]; simp)
    have hab_ne : a ≠ b := fun h => haS' (by simp [h])
    have hac_ne : a ≠ c := fun h => haS' (by simp [h])
    by_cases hab : G.Adj a b
    · by_cases hac : G.Adj a c
      · by_cases hbc' : G.Adj b c
        · exact (h3 a haS b hbS c hcS ⟨hab, hac, hbc'⟩).elim
        · refine ⟨{b, c}, fun x hx => ?_, fun u hu v hv huv hadj => ?_, card_pair hbc⟩
          · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact huv rfl
            · exact hbc' hadj
            · exact hbc' hadj.symm
            · exact huv rfl
      · refine ⟨{a, c}, fun x hx => ?_, fun u hu v hv huv hadj => ?_, card_pair hac_ne⟩
        · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact huv rfl
          · exact hac hadj
          · exact hac hadj.symm
          · exact huv rfl
    · refine ⟨{a, b}, fun x hx => ?_, fun u hu v hv huv hadj => ?_, card_pair hab_ne⟩
      · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact huv rfl
        · exact hab hadj
        · exact hab hadj.symm
        · exact huv rfl

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_three_of_K3_free_on :
  ∀ {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (A : Finset param_h_FullNeighborhood_Threshold13Support_V)
      (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
      (hA : 6 ≤ A.card),
  ∃ I ⊆ A, G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V) ∧ I.card = 3 := by
  have helper {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (A : Finset param_h_FullNeighborhood_Threshold13Support_V)
      (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
      (hA : 6 ≤ A.card) :
      ∃ I ⊆ A, G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V) ∧ I.card = 3 := by
    classical
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < A.card)
    let N := A.filter (G.Adj v)
    let M := (A.erase v).filter (fun u => ¬ G.Adj v u)
    have hpart : N.card + M.card = A.card - 1 := by
      have hdis : Disjoint N M := disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hunion : N ∪ M = A.erase v := by
        ext x
        simp only [N, M, mem_union, mem_filter, mem_erase]
        constructor
        · rintro (⟨hx, hxv⟩ | ⟨⟨hxv, hx⟩, _⟩)
          · exact ⟨hxv.ne.symm, hx⟩
          · exact ⟨hxv, hx⟩
        · rintro ⟨hne, hx⟩
          by_cases h : G.Adj v x
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨⟨hne, hx⟩, h⟩
      rw [← card_union_of_disjoint hdis, hunion, card_erase_of_mem hv]
    by_cases hN : 3 ≤ N.card
    · obtain ⟨I, hIN, hI3⟩ := exists_subset_card_eq hN
      refine ⟨I, hIN.trans (filter_subset _ _), ?_, hI3⟩
      intro x hx y hy hxy hadj
      have hx' := mem_filter.mp (hIN hx)
      have hy' := mem_filter.mp (hIN hy)
      exact h3 v hv x hx'.1 y hy'.1 ⟨hx'.2, hy'.2, hadj⟩
    · have hM : 3 ≤ M.card := by omega
      have hM3 : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :=
        fun a ha b hb c hc => h3 a (erase_subset v A (filter_subset _ _ ha))
          b (erase_subset v A (filter_subset _ _ hb)) c (erase_subset v A (filter_subset _ _ hc))
      obtain ⟨J, hJM, hJi, hJ2⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_two_of_K3_free_on G M hM3 hM
      have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
      refine ⟨insert v J, insert_subset_iff.mpr ⟨hv, hJM.trans ((filter_subset _ _).trans (erase_subset _ _))⟩,
        ?_, by rw [card_insert_of_notMem hvJ, hJ2]⟩
      intro x hx y hy hxy hadj
      simp only [coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hxy rfl
      · exact (mem_filter.mp (hJM hy)).2 hadj
      · exact (mem_filter.mp (hJM hx)).2 hadj.symm
      · exact hJi hx hy hxy hadj

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_four_of_K3_free_on :
  ∀ {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (A : Finset param_h_FullNeighborhood_Threshold13Support_V)
      (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
      (hA : 9 ≤ A.card),
  ∃ I ⊆ A, G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V) ∧ I.card = 4 := by
  have helper {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (A : Finset param_h_FullNeighborhood_Threshold13Support_V)
      (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
      (hA : 9 ≤ A.card) :
      ∃ I ⊆ A, G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V) ∧ I.card = 4 := by
    classical
    obtain ⟨S, hSA, hS9⟩ := exists_subset_card_eq hA
    have hS3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :=
      fun a ha b hb c hc => h3 a (hSA ha) b (hSA hb) c (hSA hc)
    by_cases h4 : ∃ v ∈ S, 4 ≤ (S.filter (G.Adj v)).card
    · obtain ⟨v, hv, hdv⟩ := h4
      obtain ⟨I, hIN, hI4⟩ := exists_subset_card_eq hdv
      refine ⟨I, hIN.trans ((filter_subset _ _).trans hSA), ?_, hI4⟩
      intro x hx y hy hxy hadj
      have hx' := mem_filter.mp (hIN hx)
      have hy' := mem_filter.mp (hIN hy)
      exact hS3 v hv x hx'.1 y hy'.1 ⟨hx'.2, hy'.2, hadj⟩
    · push Not at h4
      have hex : ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 2 := by
        by_contra! hge3
        have hall3 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 3 := fun v hv => by
          have := h4 v hv; have := hge3 v hv; omega
        have hsum : (∑ v ∈ S, (S.filter (G.Adj v)).card) = 27 := by
          rw [sum_congr rfl hall3]; simp [hS9]
        let E := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
        have hEcard : E.card = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
          rw [card_filter, sum_product]
          exact sum_congr rfl fun v _ => by rw [card_filter]
        have heven : Even E.card := by
          let H := G.induce (S : Set param_h_FullNeighborhood_Threshold13Support_V)
          have hEq : E.card = ∑ v : S, H.degree v := by
            rw [hEcard]
            rw [← Finset.sum_attach S (fun v => (S.filter (G.Adj v)).card)]
            apply sum_congr rfl
            intro v _
            rw [← H.card_neighborFinset_eq_degree v]
            refine Finset.card_bij (fun x hx => ⟨x, (mem_filter.mp hx).1⟩) ?_ ?_ ?_
            · intro x hx; exact (H.mem_neighborFinset v ⟨x, (mem_filter.mp hx).1⟩).mpr (mem_filter.mp hx).2
            · intro x1 _ x2 _ h; exact congrArg Subtype.val h
            · intro y hy
              exact ⟨y.val, mem_filter.mpr ⟨y.property, (H.mem_neighborFinset v y).mp hy⟩, rfl⟩
          have hdegSum : ∑ v : S, H.degree v = 2 * H.edgeFinset.card :=
            SimpleGraph.sum_degrees_eq_twice_card_edges H
          rw [hEq, hdegSum]
          exact ⟨H.edgeFinset.card, by ring⟩
        rw [hEcard, hsum] at heven
        obtain ⟨r, hr⟩ := heven
        omega
      obtain ⟨v, hv, hdv⟩ := hex
      let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
      have hMcard : 6 ≤ M.card := by
        have hdis : Disjoint (S.filter (G.Adj v)) M :=
          disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
        have hunion : (S.filter (G.Adj v)) ∪ M = S.erase v := by
          ext x
          simp only [M, mem_union, mem_filter, mem_erase]
          constructor
          · rintro (⟨hx, hxv⟩ | ⟨⟨hne, hx⟩, _⟩)
            · exact ⟨hxv.ne.symm, hx⟩
            · exact ⟨hne, hx⟩
          · rintro ⟨hne, hx⟩
            by_cases h : G.Adj v x
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr ⟨⟨hne, hx⟩, h⟩
        have htot := card_union_of_disjoint hdis
        rw [hunion, card_erase_of_mem hv, hS9] at htot
        omega
      have hM3 : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :=
        fun a ha b hb c hc => hS3 a (erase_subset v S (filter_subset _ _ ha))
          b (erase_subset v S (filter_subset _ _ hb)) c (erase_subset v S (filter_subset _ _ hc))
      obtain ⟨J, hJM, hJi, hJ3⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_three_of_K3_free_on G M hM3 hMcard
      have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
      refine ⟨insert v J, insert_subset_iff.mpr ⟨hSA hv, hJM.trans ((filter_subset _ _).trans ((erase_subset _ _).trans hSA))⟩,
        ?_, by rw [card_insert_of_notMem hvJ, hJ3]⟩
      intro x hx y hy hxy hadj
      simp only [coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hxy rfl
      · exact (mem_filter.mp (hJM hy)).2 hadj
      · exact (mem_filter.mp (hJM hx)).2 hadj.symm
      · exact hJi hx hy hxy hadj

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_three_of_K4_free :
  ∀ {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (hG : G.CliqueFree 4)
      (A : Finset param_h_FullNeighborhood_Threshold13Support_V) (hA : 9 ≤ A.card),
  ∃ I ⊆ A, G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V) ∧ I.card = 3 := by
  have helper {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (hG : G.CliqueFree 4)
      (A : Finset param_h_FullNeighborhood_Threshold13Support_V) (hA : 9 ≤ A.card) :
      ∃ I ⊆ A, G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V) ∧ I.card = 3 := by
    classical
    obtain ⟨S, hSA, hS9⟩ := exists_subset_card_eq hA
    by_cases h6 : ∃ v ∈ S, 6 ≤ (S.filter (G.Adj v)).card
    · obtain ⟨v, hv, hdv⟩ := h6
      let N := S.filter (G.Adj v)
      have hN3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
        Erdos151.Pack_FullNeighborhood_Threshold13Support_not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc
      obtain ⟨I, hIN, hIi, hI3⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_three_of_K3_free_on G N hN3 hdv
      exact ⟨I, hIN.trans ((filter_subset _ _).trans hSA), hIi, hI3⟩
    · push Not at h6
      have hex : ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 4 := by
        by_contra! hge5
        have hall5 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 5 := fun v hv => by
          have := h6 v hv; have := hge5 v hv; omega
        have hsum : (∑ v ∈ S, (S.filter (G.Adj v)).card) = 45 := by
          rw [sum_congr rfl hall5]; simp [hS9]
        let H := G.induce (S : Set param_h_FullNeighborhood_Threshold13Support_V)
        have hEq : (∑ v ∈ S, (S.filter (G.Adj v)).card) = ∑ v : S, H.degree v := by
          rw [← Finset.sum_attach S (fun v => (S.filter (G.Adj v)).card)]
          apply sum_congr rfl
          intro v _
          rw [← H.card_neighborFinset_eq_degree v]
          refine Finset.card_bij (fun x hx => ⟨x, (mem_filter.mp hx).1⟩) ?_ ?_ ?_
          · intro x hx; exact (H.mem_neighborFinset v ⟨x, (mem_filter.mp hx).1⟩).mpr (mem_filter.mp hx).2
          · intro x1 _ x2 _ h; exact congrArg Subtype.val h
          · intro y hy
            exact ⟨y.val, mem_filter.mpr ⟨y.property, (H.mem_neighborFinset v y).mp hy⟩, rfl⟩
        have hdegSum : ∑ v : S, H.degree v = 2 * H.edgeFinset.card :=
          SimpleGraph.sum_degrees_eq_twice_card_edges H
        rw [hEq, hdegSum] at hsum
        omega
      obtain ⟨v, hv, hdv⟩ := hex
      let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
      have hMcard : 4 ≤ M.card := by
        have hdis : Disjoint (S.filter (G.Adj v)) M :=
          disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
        have hunion : (S.filter (G.Adj v)) ∪ M = S.erase v := by
          ext x
          simp only [M, mem_union, mem_filter, mem_erase]
          constructor
          · rintro (⟨hx, hxv⟩ | ⟨⟨hne, hx⟩, _⟩)
            · exact ⟨hxv.ne.symm, hx⟩
            · exact ⟨hne, hx⟩
          · rintro ⟨hne, hx⟩
            by_cases h : G.Adj v x
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr ⟨⟨hne, hx⟩, h⟩
        have htot := card_union_of_disjoint hdis
        rw [hunion, card_erase_of_mem hv, hS9] at htot
        omega
      obtain ⟨J, hJM, hJi, hJ2⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_two_of_K4_free G hG M hMcard
      have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
      refine ⟨insert v J, insert_subset_iff.mpr ⟨hSA hv, hJM.trans ((filter_subset _ _).trans ((erase_subset _ _).trans hSA))⟩,
        ?_, by rw [card_insert_of_notMem hvJ, hJ2]⟩
      intro x hx y hy hxy hadj
      simp only [coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hxy rfl
      · exact (mem_filter.mp (hJM hy)).2 hadj
      · exact (mem_filter.mp (hJM hx)).2 hadj.symm
      · exact hJi hx hy hxy hadj

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_four_of_K4_free :
  ∀ {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (hG : G.CliqueFree 4)
      (A : Finset param_h_FullNeighborhood_Threshold13Support_V) (hA : 18 ≤ A.card),
  ∃ I ⊆ A, G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V) ∧ I.card = 4 := by
  have helper {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (hG : G.CliqueFree 4)
      (A : Finset param_h_FullNeighborhood_Threshold13Support_V) (hA : 18 ≤ A.card) :
      ∃ I ⊆ A, G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V) ∧ I.card = 4 := by
    classical
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < A.card)
    let N := A.filter (G.Adj v)
    let M := (A.erase v).filter (fun u => ¬ G.Adj v u)
    have hpart : N.card + M.card = A.card - 1 := by
      have hdis : Disjoint N M := disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hunion : N ∪ M = A.erase v := by
        ext x
        simp only [N, M, mem_union, mem_filter, mem_erase]
        constructor
        · rintro (⟨hx, hxv⟩ | ⟨⟨hne, hx⟩, _⟩)
          · exact ⟨hxv.ne.symm, hx⟩
          · exact ⟨hne, hx⟩
        · rintro ⟨hne, hx⟩
          by_cases h : G.Adj v x
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨⟨hne, hx⟩, h⟩
      rw [← card_union_of_disjoint hdis, hunion, card_erase_of_mem hv]
    by_cases hN : 9 ≤ N.card
    · have hN3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
        Erdos151.Pack_FullNeighborhood_Threshold13Support_not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc
      obtain ⟨I, hIN, hIi, hI4⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_four_of_K3_free_on G N hN3 hN
      exact ⟨I, hIN.trans (filter_subset _ _), hIi, hI4⟩
    · have hM : 9 ≤ M.card := by omega
      obtain ⟨J, hJM, hJi, hJ3⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_three_of_K4_free G hG M hM
      have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
      refine ⟨insert v J, insert_subset_iff.mpr ⟨hv, hJM.trans ((filter_subset _ _).trans (erase_subset _ _))⟩,
        ?_, by rw [card_insert_of_notMem hvJ, hJ3]⟩
      intro x hx y hy hxy hadj
      simp only [coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hxy rfl
      · exact (mem_filter.mp (hJM hy)).2 hadj
      · exact (mem_filter.mp (hJM hx)).2 hadj.symm
      · exact hJi hx hy hxy hadj

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_free_three_of_six :
  ∀ {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (hG : G.CliqueFree 4)
      (W : Finset param_h_FullNeighborhood_Threshold13Support_V) (hW : 6 ≤ W.card),
  ∃ T ⊆ W, (∀ K : Finset param_h_FullNeighborhood_Threshold13Support_V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 3 := by
  have helper {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (hG : G.CliqueFree 4)
      (W : Finset param_h_FullNeighborhood_Threshold13Support_V) (hW : 6 ≤ W.card) :
      ∃ T ⊆ W, (∀ K : Finset param_h_FullNeighborhood_Threshold13Support_V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 3 := by
    classical
    by_cases htri : ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := htri
      have h3card : ({a, b, c} : Finset param_h_FullNeighborhood_Threshold13Support_V).card = 3 := by
        have ha' : a ∉ ({b, c} : Finset param_h_FullNeighborhood_Threshold13Support_V) := by
          simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab.ne, hac.ne⟩
        rw [card_insert_of_notMem ha', card_pair hbc.ne]
      have hrem : 0 < (W \ {a, b, c}).card := by
        have hsub : {a, b, c} ⊆ W := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        rw [card_sdiff_of_subset hsub, h3card]; omega
      obtain ⟨d, hd⟩ := card_pos.mp hrem
      obtain ⟨hdW, hd3⟩ := mem_sdiff.mp hd
      simp only [mem_insert, mem_singleton, not_or] at hd3
      obtain ⟨hda, hdb, hdc⟩ := hd3
      have hnotall : ¬ (G.Adj d a ∧ G.Adj d b ∧ G.Adj d c) := fun ⟨h1, h2, h3⟩ =>
        Erdos151.Pack_FullNeighborhood_Threshold13Support_not_four_clique hG h1 h2 h3 hab hac hbc
      have hnotri3 : ∀ p q r : param_h_FullNeighborhood_Threshold13Support_V, ¬ G.Adj p r →
          ∀ u ∈ ({p, q, r} : Finset param_h_FullNeighborhood_Threshold13Support_V), ∀ v ∈ ({p, q, r} : Finset param_h_FullNeighborhood_Threshold13Support_V), ∀ w ∈ ({p, q, r} : Finset param_h_FullNeighborhood_Threshold13Support_V),
            ¬ (G.Adj u v ∧ G.Adj u w ∧ G.Adj v w) := by
        intro p q r hnpr u hu v hv w hw ⟨huv, huw, hvw⟩
        simp only [mem_insert, mem_singleton] at hu hv hw
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> first | exact G.irrefl huv | exact G.irrefl huw | exact G.irrefl hvw | exact hnpr huv | exact hnpr huv.symm | exact hnpr huw | exact hnpr huw.symm | exact hnpr hvw | exact hnpr hvw.symm
      have hmake : ∀ x y z : param_h_FullNeighborhood_Threshold13Support_V, x ∈ W → y ∈ W → z ∈ W →
          G.Adj x y → G.Adj x z → G.Adj y z →
          d ≠ x → d ≠ y → d ≠ z → ¬ G.Adj d x →
          ∃ T ⊆ W, (∀ K : Finset param_h_FullNeighborhood_Threshold13Support_V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 3 := by
        intro x y z hx hy hz hxy hxz hyz hdx hdy hdz hndx
        by_cases hdy_adj : G.Adj d y
        · by_cases hdz_adj : G.Adj d z
          · refine ⟨{d, y, x}, ?_, (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hG _).mpr ⟨hnotri3 d y x hndx, ?_⟩, ?_⟩
            · intro u hu; simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl | rfl <;> assumption
            · intro u hu v hv huv
              simp only [mem_insert, mem_singleton] at hu hv
              rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
              · exact (G.irrefl huv).elim
              · exact ⟨z, hdz_adj.symm, hyz.symm⟩
              · exact (hndx huv).elim
              · exact ⟨z, hyz.symm, hdz_adj.symm⟩
              · exact (G.irrefl huv).elim
              · exact ⟨z, hyz.symm, hxz.symm⟩
              · exact (hndx huv.symm).elim
              · exact ⟨z, hxz.symm, hyz.symm⟩
              · exact (G.irrefl huv).elim
            · have hd' : d ∉ ({y, x} : Finset param_h_FullNeighborhood_Threshold13Support_V) := by
                simp only [mem_insert, mem_singleton, not_or]; exact ⟨hdy, hdx⟩
              rw [card_insert_of_notMem hd', card_pair hxy.ne.symm]
          · refine ⟨{d, z, x}, ?_, (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hG _).mpr ⟨hnotri3 d z x hndx, ?_⟩, ?_⟩
            · intro u hu; simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl | rfl <;> assumption
            · intro u hu v hv huv
              simp only [mem_insert, mem_singleton] at hu hv
              rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
              · exact (G.irrefl huv).elim
              · exact (hdz_adj huv).elim
              · exact (hndx huv).elim
              · exact (hdz_adj huv.symm).elim
              · exact (G.irrefl huv).elim
              · exact ⟨y, hyz, hxy.symm⟩
              · exact (hndx huv.symm).elim
              · exact ⟨y, hxy.symm, hyz⟩
              · exact (G.irrefl huv).elim
            · have hd' : d ∉ ({z, x} : Finset param_h_FullNeighborhood_Threshold13Support_V) := by
                simp only [mem_insert, mem_singleton, not_or]; exact ⟨hdz, hdx⟩
              rw [card_insert_of_notMem hd', card_pair hxz.ne.symm]
        · refine ⟨{d, y, x}, ?_, (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hG _).mpr ⟨hnotri3 d y x hndx, ?_⟩, ?_⟩
          · intro u hu; simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          · intro u hu v hv huv
            simp only [mem_insert, mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact (G.irrefl huv).elim
            · exact (hdy_adj huv).elim
            · exact (hndx huv).elim
            · exact (hdy_adj huv.symm).elim
            · exact (G.irrefl huv).elim
            · exact ⟨z, hyz.symm, hxz.symm⟩
            · exact (hndx huv.symm).elim
            · exact ⟨z, hxz.symm, hyz.symm⟩
            · exact (G.irrefl huv).elim
          · have hd' : d ∉ ({y, x} : Finset param_h_FullNeighborhood_Threshold13Support_V) := by
              simp only [mem_insert, mem_singleton, not_or]; exact ⟨hdy, hdx⟩
            rw [card_insert_of_notMem hd', card_pair hxy.ne.symm]
      by_cases h1 : G.Adj d a
      · by_cases h2 : G.Adj d b
        · exact hmake c a b hc ha hb hac.symm hbc.symm hab hdc hda hdb (fun h3 => hnotall ⟨h1, h2, h3⟩)
        · exact hmake b a c hb ha hc hab.symm hbc hac hdb hda hdc h2
      · exact hmake a b c ha hb hc hab hac hbc hda hdb hdc h1
    · push Not at htri
      obtain ⟨I, hIW, hIi, hI3⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_three_of_K3_free_on G W (fun a ha b hb c hc ⟨h1, h2, h3⟩ => htri a ha b hb c hc h1 h2 h3) hW
      exact ⟨I, hIW, Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_indep hIi, hI3⟩

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_free_four_of_nine :
  ∀ {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (hG : G.CliqueFree 4)
      (W : Finset param_h_FullNeighborhood_Threshold13Support_V) (hW : 9 ≤ W.card),
  ∃ T ⊆ W, (∀ K : Finset param_h_FullNeighborhood_Threshold13Support_V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 4 := by
  have helper {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (hG : G.CliqueFree 4)
      (W : Finset param_h_FullNeighborhood_Threshold13Support_V) (hW : 9 ≤ W.card) :
      ∃ T ⊆ W, (∀ K : Finset param_h_FullNeighborhood_Threshold13Support_V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 4 := by
    classical
    by_cases hdeg4 : ∃ v ∈ W, 4 ≤ (W.filter (G.Adj v)).card
    · obtain ⟨v, _, hdv⟩ := hdeg4
      obtain ⟨T, hTN, hT4⟩ := exists_subset_card_eq hdv
      exact ⟨T, hTN.trans (filter_subset _ _),
        Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_neighbor_subset (fun u hu => (mem_filter.mp (hTN hu)).2), hT4⟩
    · push Not at hdeg4
      by_cases htri : ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
      · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := htri
        let Na := W.filter (G.Adj a)
        let D := Na.erase c
        have hcNa : c ∈ Na := mem_filter.mpr ⟨hc, hac⟩
        have hNa_le : Na.card ≤ 3 := by dsimp only [Na]; have := hdeg4 a ha; omega
        have hD_le : D.card ≤ 2 := by dsimp only [D]; rw [card_erase_of_mem hcNa]; omega
        let W' := W \ insert a D
        have hW'card : 6 ≤ W'.card := by
          dsimp only [W']
          have h1 : (insert a D).card ≤ 3 := (card_insert_le a D).trans (by omega)
          have h2 := card_sdiff_add_card_inter W (insert a D)
          have h3 : (W ∩ insert a D).card ≤ (insert a D).card := card_le_card inter_subset_right
          omega
        obtain ⟨T', hT'W', hT'free, hT'3⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_free_three_of_six G hG W' hW'card
        have haT' : a ∉ T' := fun h => (mem_sdiff.mp (hT'W' h)).2 (mem_insert_self a D)
        have hT'props := (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hG T').mp hT'free
        have hT'_adj_a : ∀ x ∈ T', G.Adj a x → x = c := by
          intro x hx hax
          have hxW' := mem_sdiff.mp (hT'W' hx)
          have hxNa : x ∈ Na := mem_filter.mpr ⟨hxW'.1, hax⟩
          by_contra hne
          exact hxW'.2 (mem_insert_of_mem (mem_erase.mpr ⟨hne, hxNa⟩))
        refine ⟨insert a T', insert_subset_iff.mpr ⟨ha, hT'W'.trans sdiff_subset⟩,
          (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hG _).mpr ⟨?_, ?_⟩, by rw [card_insert_of_notMem haT', hT'3]⟩
        · intro x hx y hy z hz ⟨hxy, hxz, hyz⟩
          rcases mem_insert.mp hx with hxa | hx <;>
          rcases mem_insert.mp hy with hya | hy <;>
          rcases mem_insert.mp hz with hza | hz
          · rw [hxa, hya] at hxy; exact G.irrefl hxy
          · rw [hxa, hya] at hxy; exact G.irrefl hxy
          · rw [hxa, hza] at hxz; exact G.irrefl hxz
          · rw [hxa] at hxy hxz
            have h1 := hT'_adj_a y hy hxy
            have h2 := hT'_adj_a z hz hxz
            rw [h1, h2] at hyz; exact G.irrefl hyz
          · rw [hya, hza] at hyz; exact G.irrefl hyz
          · rw [hya] at hxy hyz
            have h1 := hT'_adj_a x hx hxy.symm
            have h2 := hT'_adj_a z hz hyz
            rw [h1, h2] at hxz; exact G.irrefl hxz
          · rw [hza] at hxz hyz
            have h1 := hT'_adj_a x hx hxz.symm
            have h2 := hT'_adj_a y hy hyz.symm
            rw [h1, h2] at hxy; exact G.irrefl hxy
          · exact hT'props.1 x hx y hy z hz ⟨hxy, hxz, hyz⟩
        · intro x hx y hy hxy
          rcases mem_insert.mp hx with hxa | hx <;> rcases mem_insert.mp hy with hya | hy
          · rw [hxa, hya] at hxy; exact (G.irrefl hxy).elim
          · rw [hxa] at hxy ⊢
            have hyc := hT'_adj_a y hy hxy; rw [hyc]; exact ⟨b, hab.symm, hbc⟩
          · rw [hya] at hxy ⊢
            have hxc := hT'_adj_a x hx hxy.symm; rw [hxc]; exact ⟨b, hbc, hab.symm⟩
          · exact hT'props.2 x hx y hy hxy
      · push Not at htri
        obtain ⟨I, hIW, hIi, hI4⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_four_of_K3_free_on G W
          (fun a ha b hb c hc ⟨h1, h2, h3⟩ => htri a ha b hb c hc h1 h2 h3) hW
        exact ⟨I, hIW, Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_indep hIi, hI4⟩

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_compatible_union_free :
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
      (v : Fin n) (S T : Finset (Fin n))
      (hSv : ∀ u ∈ S, G.Adj v u)
      (hTfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ T)
      (hsafe : ∀ x ∈ T, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
        ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
      (hcompat : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u),
  ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S ∪ T := by
  have helper {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
      (v : Fin n) (S T : Finset (Fin n))
      (hSv : ∀ u ∈ S, G.Adj v u)
      (hTfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ T)
      (hsafe : ∀ x ∈ T, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
        ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
      (hcompat : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u) :
      ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S ∪ T := by
    classical
    have hSprops := (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hG S).mp (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_neighbor_subset hSv)
    have hTprops := (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hG T).mp hTfree
    refine (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hG (S ∪ T)).mpr ⟨?_, ?_⟩
    · intro a ha b hb c hc ⟨hab, hac, hbc⟩
      rcases mem_union.mp ha with ha | ha <;>
      rcases mem_union.mp hb with hb | hb <;>
      rcases mem_union.mp hc with hc | hc
      · exact hSprops.1 a ha b hb c hc ⟨hab, hac, hbc⟩
      · exact (hsafe c hc).1 ⟨ha, hac.symm⟩ ⟨hb, hbc.symm⟩ hab.ne hab
      · exact (hsafe b hb).1 ⟨ha, hab.symm⟩ ⟨hc, hbc⟩ hac.ne hac
      · exact hcompat b hb c hc hbc a ha hab.symm hac.symm
      · exact (hsafe a ha).1 ⟨hb, hab⟩ ⟨hc, hac⟩ hbc.ne hbc
      · exact hcompat a ha c hc hac b hb hab hbc.symm
      · exact hcompat a ha b hb hab c hc hac hbc
      · exact hTprops.1 a ha b hb c hc ⟨hab, hac, hbc⟩
    · intro a ha b hb hab
      rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · exact hSprops.2 a ha b hb hab
      · obtain ⟨z, hz1, hz2⟩ := (hsafe b hb).2 a ha hab.symm
        exact ⟨z, hz2, hz1⟩
      · exact (hsafe a ha).2 b hb hab
      · exact hTprops.2 a ha b hb hab

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_extend_two_of_gt_four :
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
      (v : Fin n) (S A : Finset (Fin n))
      (hSv : ∀ u ∈ S, G.Adj v u)
      (hdis : Disjoint S A)
      (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
        ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
      (hgt : 2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 4),
  ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 2 ≤ U.card := by
  have helper {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
      (v : Fin n) (S A : Finset (Fin n))
      (hSv : ∀ u ∈ S, G.Adj v u)
      (hdis : Disjoint S A)
      (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
        ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
      (hgt : 2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 4) :
      ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 2 ≤ U.card := by
    classical
    by_cases hA4 : 4 ≤ A.card
    · obtain ⟨I, hIA, hIi, hI2⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_two_of_K4_free G hG A hA4
      refine ⟨S ∪ I, Erdos151.Pack_FullNeighborhood_Threshold13Support_compatible_union_free G hG v S I hSv (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_indep hIi)
        (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right hIA), hI2]
    · have hA3 : A.card = 3 := by omega
      have hE_le1 : (∑ u ∈ S, (A.filter (G.Adj u)).card) ≤ 1 := by omega
      obtain ⟨a, S', haS', heqA, hS'2⟩ := Finset.card_eq_succ.mp hA3
      obtain ⟨b, c, hbc, rfl⟩ := card_eq_two.mp hS'2
      have hAeq : A = {a, b, c} := heqA.symm
      have hab_ne : a ≠ b := fun h => haS' (by simp [h])
      have hac_ne : a ≠ c := fun h => haS' (by simp [h])
      have haA : a ∈ A := by rw [hAeq]; simp
      have hbA : b ∈ A := by rw [hAeq]; simp
      have hcA : c ∈ A := by rw [hAeq]; simp
      
      by_cases h1 : G.Adj a b
      · by_cases h2 : G.Adj a c
        · by_cases h3 : G.Adj b c
          · 
            have hno2 : ∀ u ∈ S, ¬ (G.Adj a u ∧ G.Adj b u) := by
              intro u hu ⟨hau, hbu⟩
              have h2u : 2 ≤ (A.filter (G.Adj u)).card := by
                have hsub : ({a, b} : Finset (Fin n)) ⊆ A.filter (G.Adj u) := by
                  intro x hx; simp only [mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact mem_filter.mpr ⟨haA, hau.symm⟩
                  · exact mem_filter.mpr ⟨hbA, hbu.symm⟩
                have := card_le_card hsub; rwa [card_pair hab_ne] at this
              have hle := single_le_sum (f := fun u => (A.filter (G.Adj u)).card) (fun _ _ => Nat.zero_le _) hu
              omega
            have hTfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ ({a, b} : Finset (Fin n)) := by
              refine (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hG {a, b}).mpr ⟨?_, ?_⟩
              · intro x hx y hy z hz ⟨hxy, hxz, hyz⟩
                simp only [mem_insert, mem_singleton] at hx hy hz
                rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
                all_goals first | exact G.irrefl hxy | exact G.irrefl hxz | exact G.irrefl hyz
              · intro x hx y hy hxy
                simp only [mem_insert, mem_singleton] at hx hy
                rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                · exact (G.irrefl hxy).elim
                · exact ⟨c, h2.symm, h3.symm⟩
                · exact ⟨c, h3.symm, h2.symm⟩
                · exact (G.irrefl hxy).elim
            have hTsub : ({a, b} : Finset (Fin n)) ⊆ A := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
            refine ⟨S ∪ {a, b}, Erdos151.Pack_FullNeighborhood_Threshold13Support_compatible_union_free G hG v S {a, b} hSv hTfree
              (fun x hx => hsafe x (hTsub hx)) ?_, ?_⟩
            · intro x hx y hy hxy u hu hxu hyu
              simp only [mem_insert, mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact G.irrefl hxy
              · exact hno2 u hu ⟨hxu, hyu⟩
              · exact hno2 u hu ⟨hyu, hxu⟩
              · exact G.irrefl hxy
            · rw [card_union_of_disjoint (hdis.mono_right hTsub), card_pair hab_ne]
          · have hIi : G.IsIndepSet (({b, c} : Finset (Fin n)) : Set (Fin n)) := by
              intro x hx y hy hxy hadj
              simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact hxy rfl
              · exact h3 hadj
              · exact h3 hadj.symm
              · exact hxy rfl
            have hIsub : ({b, c} : Finset (Fin n)) ⊆ A := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
            refine ⟨S ∪ {b, c}, Erdos151.Pack_FullNeighborhood_Threshold13Support_compatible_union_free G hG v S {b, c} hSv (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_indep hIi)
              (fun x hx => hsafe x (hIsub hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
            rw [card_union_of_disjoint (hdis.mono_right hIsub), card_pair hbc]
        · have hIi : G.IsIndepSet (({a, c} : Finset (Fin n)) : Set (Fin n)) := by
            intro x hx y hy hxy hadj
            simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact hxy rfl
            · exact h2 hadj
            · exact h2 hadj.symm
            · exact hxy rfl
          have hIsub : ({a, c} : Finset (Fin n)) ⊆ A := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          refine ⟨S ∪ {a, c}, Erdos151.Pack_FullNeighborhood_Threshold13Support_compatible_union_free G hG v S {a, c} hSv (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_indep hIi)
            (fun x hx => hsafe x (hIsub hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
          rw [card_union_of_disjoint (hdis.mono_right hIsub), card_pair hac_ne]
      · have hIi : G.IsIndepSet (({a, b} : Finset (Fin n)) : Set (Fin n)) := by
          intro x hx y hy hxy hadj
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact hxy rfl
          · exact h1 hadj
          · exact h1 hadj.symm
          · exact hxy rfl
        have hIsub : ({a, b} : Finset (Fin n)) ⊆ A := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        refine ⟨S ∪ {a, b}, Erdos151.Pack_FullNeighborhood_Threshold13Support_compatible_union_free G hG v S {a, b} hSv (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_indep hIi)
          (fun x hx => hsafe x (hIsub hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
        rw [card_union_of_disjoint (hdis.mono_right hIsub), card_pair hab_ne]

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_core_averaged_outsider_with_slack :
  ∀ {n : ℕ} (G C : SimpleGraph (Fin n))
      (hCG : C ≤ G) (hdens : C.edgeFinset.card ≤ (C.cliqueFinset 3).card)
      (Vc : Finset (Fin n)) (hVc : Vc = univ.filter (fun v : Fin n => 0 < C.degree v))
      (loneDeg : Fin n → ℕ)
      (hloneDeg : ∀ u, loneDeg u = (univ.filter fun w => G.Adj u w ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z w).card)
      (A : Fin n → Finset (Fin n))
      (hA : ∀ v, A v = (insert v (C.neighborFinset v))ᶜ.filter (fun x =>
        G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
        ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)),
  (∑ v ∈ Vc, (2 * n + 2 * C.degree v +
    ∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card)) +
  (∑ v ∈ Vc, ∑ x ∈ (insert v (C.neighborFinset v))ᶜ \ A v,
    (((C.neighborFinset v).filter (G.Adj x)).card +
      ((C.neighborFinset v).filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) +
  (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v,
    (loneDeg u - ((insert v (C.neighborFinset v))ᶜ.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card)) ≤
    ∑ v ∈ Vc, (2 * (A v).card + 2 + C.degree v * (G.degree v + loneDeg v)) := by
  have helper {n : ℕ} (G C : SimpleGraph (Fin n))
      (hCG : C ≤ G) (hdens : C.edgeFinset.card ≤ (C.cliqueFinset 3).card)
      (Vc : Finset (Fin n)) (hVc : Vc = univ.filter (fun v : Fin n => 0 < C.degree v))
      (loneDeg : Fin n → ℕ)
      (hloneDeg : ∀ u, loneDeg u = (univ.filter fun w => G.Adj u w ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z w).card)
      (A : Fin n → Finset (Fin n))
      (hA : ∀ v, A v = (insert v (C.neighborFinset v))ᶜ.filter (fun x =>
        G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
        ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)) :
      (∑ v ∈ Vc, (2 * n + 2 * C.degree v +
        ∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card)) +
      (∑ v ∈ Vc, ∑ x ∈ (insert v (C.neighborFinset v))ᶜ \ A v,
        (((C.neighborFinset v).filter (G.Adj x)).card +
          ((C.neighborFinset v).filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) +
      (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v,
        (loneDeg u - ((insert v (C.neighborFinset v))ᶜ.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card)) ≤
        ∑ v ∈ Vc, (2 * (A v).card + 2 + C.degree v * (G.degree v + loneDeg v)) := by
    classical
    have hper : ∀ v : Fin n,
        2 * n + (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) +
          (∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) +
          (∑ x ∈ (insert v (C.neighborFinset v))ᶜ \ A v,
            (((C.neighborFinset v).filter (G.Adj x)).card +
              ((C.neighborFinset v).filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) +
          (∑ u ∈ C.neighborFinset v,
            (loneDeg u - ((insert v (C.neighborFinset v))ᶜ.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card)) ≤
        2 * (A v).card + C.degree v + 2 +
          ∑ u ∈ C.neighborFinset v, (G.degree u + loneDeg u) := by
      intro v
      let S := C.neighborFinset v
      let X := (insert v S)ᶜ
      let B := X \ A v
      have hAX : A v ⊆ X := by rw [hA v]; exact filter_subset _ _
      have hBX : B ⊆ X := sdiff_subset
      have hunsafe : ∀ x ∈ B,
          2 ≤ (S.filter (G.Adj x)).card +
            (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card := by
        intro x hx
        have hxX : x ∈ X := (mem_sdiff.mp hx).1
        have hbad : ¬ (G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
            ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) := by
          intro hok
          apply (mem_sdiff.mp hx).2
          rw [hA v]
          exact mem_filter.mpr ⟨hxX, hok⟩
        by_cases hl : ∃ a ∈ S, G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a
        · obtain ⟨a, ha, hadj, hlone⟩ := hl
          have h1 : 0 < (S.filter (G.Adj x)).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hadj⟩⟩
          have h2 : 0 < (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card :=
            card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hadj, hlone⟩⟩
          omega
        · by_contra! hlt
          apply hbad
          refine ⟨?_, ?_⟩
          · intro a ha b hb hab _
            have hle1 : (S.filter (G.Adj x)).card ≤ 1 := by omega
            exact hab (card_le_one_iff.mp hle1 (mem_filter.mpr ha) (mem_filter.mpr hb))
          · intro a ha hadj
            by_contra hnone
            exact hl ⟨a, ha, hadj, hnone⟩
      have hBbound : 2 * B.card +
          (∑ x ∈ B, ((S.filter (G.Adj x)).card +
            (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) ≤
          (∑ u ∈ S, (B.filter (G.Adj u)).card) +
          (∑ u ∈ S, (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card) := by
        have hpt : ∀ x ∈ B, 2 + ((S.filter (G.Adj x)).card +
            (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2) =
            (S.filter (G.Adj x)).card +
            (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card := fun x hx => by
          have := hunsafe x hx; omega
        calc
          2 * B.card + (∑ x ∈ B, ((S.filter (G.Adj x)).card +
              (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2))
            = ∑ x ∈ B, (2 + ((S.filter (G.Adj x)).card +
                (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) := by
              rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
          _ = ∑ x ∈ B, ((S.filter (G.Adj x)).card +
                (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card) :=
              sum_congr rfl hpt
          _ = (∑ x ∈ B, (S.filter (G.Adj x)).card) +
              (∑ x ∈ B, (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card) :=
              sum_add_distrib
          _ ≤ (∑ x ∈ B, (S.filter (G.Adj x)).card) +
              (∑ x ∈ X, (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card) :=
              Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg hBX (fun _ _ _ => Nat.zero_le _)) _
          _ = (∑ u ∈ S, (B.filter (G.Adj u)).card) +
              (∑ u ∈ S, (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card) := by
              congr 1
              · simp_rw [card_filter]; rw [sum_comm]
                exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by simp [G.adj_comm]
              · simp_rw [card_filter]; rw [sum_comm]
                refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
                have hiff : (G.Adj x u ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z u) ↔
                    (G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x) := by
                  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, fun ⟨z, hz1, hz2⟩ => h2 ⟨z, hz2, hz1⟩⟩
                exact if_congr hiff rfl rfl
      have hpart : (∑ u ∈ S, (B.filter (G.Adj u)).card) + (∑ u ∈ S, ((A v).filter (G.Adj u)).card) =
          ∑ u ∈ S, (X.filter (G.Adj u)).card := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro u _
        have hdis : Disjoint (B.filter (G.Adj u)) ((A v).filter (G.Adj u)) :=
          Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
        rw [← card_union_of_disjoint hdis, ← filter_union, sdiff_union_of_subset hAX]
      have hcap : ∀ u ∈ S,
          (X.filter (G.Adj u)).card + (S.filter (C.Adj u)).card + 1 ≤ G.degree u ∧
          (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card ≤ loneDeg u := by
        intro u hu
        have huv : G.Adj u v := hCG ((C.mem_neighborFinset v u).mp hu).symm
        constructor
        · have hdis1 : Disjoint (X.filter (G.Adj u)) (S.filter (C.Adj u)) := by
            apply Finset.disjoint_left.mpr
            intro x hx1 hx2
            exact (mem_compl.mp (mem_filter.mp hx1).1) (mem_insert_of_mem (mem_filter.mp hx2).1)
          have hnv : v ∉ (X.filter (G.Adj u)) ∪ (S.filter (C.Adj u)) := by
            intro hv
            rcases mem_union.mp hv with h1 | h2
            · exact (mem_compl.mp (mem_filter.mp h1).1) (mem_insert_self _ _)
            · exact C.notMem_neighborFinset_self v (mem_filter.mp h2).1
          have hsub : insert v ((X.filter (G.Adj u)) ∪ (S.filter (C.Adj u))) ⊆ G.neighborFinset u := by
            intro x hx
            apply (G.mem_neighborFinset u x).mpr
            rcases mem_insert.mp hx with rfl | hx
            · exact huv
            · rcases mem_union.mp hx with h1 | h2
              · exact (mem_filter.mp h1).2
              · exact hCG (mem_filter.mp h2).2
          have hle := card_le_card hsub
          rw [card_insert_of_notMem hnv, card_union_of_disjoint hdis1, G.card_neighborFinset_eq_degree] at hle
          omega
        · rw [hloneDeg u]
          exact card_le_card (filter_subset_filter _ (subset_univ X))
      have hsumcap : (∑ u ∈ S, (X.filter (G.Adj u)).card) +
          (∑ u ∈ S, (S.filter (C.Adj u)).card) + S.card +
          (∑ u ∈ S, (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card) +
          (∑ u ∈ S, (loneDeg u - (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card)) ≤
          ∑ u ∈ S, (G.degree u + loneDeg u) := by
        have h1 : (∑ u ∈ S, ((X.filter (G.Adj u)).card + (S.filter (C.Adj u)).card + 1 +
            (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card +
            (loneDeg u - (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card))) ≤
            ∑ u ∈ S, (G.degree u + loneDeg u) :=
          sum_le_sum fun u hu => by have := hcap u hu; omega
        simpa only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] using h1
      have hXcard : X.card + (S.card + 1) = n := by
        have hvS : v ∉ S := C.notMem_neighborFinset_self v
        change (insert v S)ᶜ.card + (S.card + 1) = n
        rw [← card_insert_of_notMem hvS, card_compl_add_card, Fintype.card_fin]
      have hAB : B.card + (A v).card = X.card := card_sdiff_add_card_eq_card hAX
      have hScard : S.card = C.degree v := C.card_neighborFinset_eq_degree v
      dsimp only [S, X, B] at hBbound hpart hsumcap hXcard hScard hAB
      omega
    have hsum_per := sum_le_sum (s := Vc) fun v _ => hper v
    simp only [sum_add_distrib] at hsum_per
    have hlink_Vc : (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
        ∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
      apply sum_subset (subset_univ Vc)
      intro v _ hv
      have h0 : C.degree v = 0 := by
        rw [hVc] at hv
        simp only [mem_filter, mem_univ, true_and, not_lt] at hv
        omega
      have he : C.neighborFinset v = ∅ := card_eq_zero.mp (by rw [C.card_neighborFinset_eq_degree]; exact h0)
      simp [he]
    have hdeg_Vc : (∑ v ∈ Vc, C.degree v) = ∑ v : Fin n, C.degree v := by
      apply sum_subset (subset_univ Vc)
      intro v _ hv
      rw [hVc] at hv
      simp only [mem_filter, mem_univ, true_and, not_lt] at hv
      omega
    have hlink_ge : 3 * ∑ v ∈ Vc, C.degree v ≤
        ∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
      rw [hlink_Vc, Erdos151.Pack_FullNeighborhood_Threshold13Support_sum_link_eq_six_tri, hdeg_Vc, C.sum_degrees_eq_twice_card_edges]
      omega
    have hswap : ∀ f : Fin n → ℕ,
        (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v, f u) = ∑ v ∈ Vc, C.degree v * f v := by
      intro f
      have hfull : (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v, f u) =
          ∑ v : Fin n, ∑ u ∈ C.neighborFinset v, f u := by
        apply sum_subset (subset_univ Vc)
        intro v _ hv
        have h0 : C.degree v = 0 := by
          rw [hVc] at hv
          simp only [mem_filter, mem_univ, true_and, not_lt] at hv; omega
        have he : C.neighborFinset v = ∅ := card_eq_zero.mp (by rw [C.card_neighborFinset_eq_degree]; exact h0)
        simp [he]
      rw [hfull]
      have h1 : (∑ v : Fin n, ∑ u ∈ C.neighborFinset v, f u) = ∑ u : Fin n, C.degree u * f u := by
        have hN : ∀ v : Fin n, C.neighborFinset v = univ.filter (C.Adj v) := fun v => by ext; simp
        simp_rw [hN, sum_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro u _
        have h2 : (∑ v : Fin n, if C.Adj v u then f u else 0) =
            ∑ _v ∈ C.neighborFinset u, f u := by
          rw [hN, sum_filter]
          exact sum_congr rfl fun v _ => by simp [C.adj_comm]
        rw [h2, sum_const, smul_eq_mul, C.card_neighborFinset_eq_degree]
      rw [h1]
      symm
      apply sum_subset (subset_univ Vc)
      intro v _ hv
      have h0 : C.degree v = 0 := by
        rw [hVc] at hv
        simp only [mem_filter, mem_univ, true_and, not_lt] at hv; omega
      simp [h0]
    rw [hswap (fun u => G.degree u), hswap loneDeg] at hsum_per
    simp only [mul_add, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hsum_per ⊢
    omega

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_cost_upper_loss13 :
  ∀ {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
      (hdeg : ∀ u, G.degree u ≤ 12)
      (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
      (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
      (v : Fin n) (hd : G.degree v = 12),
  let S := G.neighborFinset v
  let X := (insert v S)ᶜ
  (∑ x ∈ X, ((S.filter (G.Adj x)).card +
    (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)) +
    (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card ≤ 264 := by
  have helper {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
      (hdeg : ∀ u, G.degree u ≤ 12)
      (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
      (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
      (v : Fin n) (hd : G.degree v = 12) :
      let S := G.neighborFinset v
      let X := (insert v S)ᶜ
      (∑ x ∈ X, ((S.filter (G.Adj x)).card +
        (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)) +
        (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card ≤ 264 := by
    classical
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    let T := C.neighborFinset v
    let B (a b : Fin n) := G.Adj a b ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z b
    change (∑ x ∈ X, ((S.filter (G.Adj x)).card + (S.filter (B x)).card)) +
      (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card ≤ 264
    have hbcomm (a b : Fin n) : B a b ↔ B b a := by
      constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨h.symm,fun ⟨z,h₁,h₂⟩ => h' ⟨z,h₂,h₁⟩⟩
    have htranspose (f : Fin n → Fin n → Prop) [DecidableRel f] (hs : ∀ x y, f x y ↔ f y x) :
        (∑ x ∈ X, (S.filter (f x)).card) = ∑ s ∈ S, (X.filter (f s)).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by simp [hs x s]
    rw [sum_add_distrib,htranspose G.Adj (G.adj_comm),htranspose B hbcomm,←sum_add_distrib,←sum_add_distrib]
    let f (u : Fin n) := (X.filter (G.Adj u)).card + (X.filter (B u)).card + (S.filter (G.Adj u)).card
    change (∑ u ∈ S, f u) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card ≤ 264
    have hs : S.card = 12 := (G.card_neighborFinset_eq_degree v).trans hd
    have ht : T.card = C.degree v := C.card_neighborFinset_eq_degree v
    have hTS : T ⊆ S := fun _ hu => (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp hu))
    have hvX : v ∉ X := fun h => (mem_compl.mp h) (mem_insert_self _ _)
    have hnX (w : Fin n) (hw : w ∈ S) : w ∉ X := fun h => (mem_compl.mp h) (mem_insert_of_mem hw)
    have hmax (u : Fin n) (hu : u ∈ S) :
        (X.filter (G.Adj u)).card + (S.filter (G.Adj u)).card + 1 ≤ G.degree u := by
      let U := (X.filter (G.Adj u)) ∪ (S.filter (G.Adj u))
      have hsub : insert v U ⊆ G.neighborFinset u := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hu).symm
        · rcases mem_union.mp hx with hx | hx <;>
            exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2
      have hvS : v ∉ S := by simp [S]
      have hvU : v ∉ U := by
        intro h
        rcases mem_union.mp h with h | h
        · exact hvX (mem_filter.mp h).1
        · exact hvS (mem_filter.mp h).1
      have hdj : Disjoint (X.filter (G.Adj u)) (S.filter (G.Adj u)) := by
        apply Finset.disjoint_left.mpr
        intro a ha hb
        exact hnX a (mem_filter.mp hb).1 (mem_filter.mp ha).1
      have h := card_le_card hsub
      rw [card_insert_of_notMem hvU,show U.card = _ from card_union_of_disjoint hdj,
          G.card_neighborFinset_eq_degree] at h
      have := hdeg u
      omega
    have h20 (u : Fin n) (hu : u ∈ S) : f u ≤ 22 := by
      have hsub : X.filter (B u) ⊆ X.filter (G.Adj u) :=
        fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
      have := card_le_card hsub
      have := hmax u hu
      have := hdeg u
      dsimp [f]
      omega
    have h13 (u : Fin n) (hu : u ∈ T) : f u + (if G.degree u < 12 then 2 else 0) ≤ 15 := by
      have hvu := (C.mem_neighborFinset _ _).mp hu
      have hdis : Disjoint (C.neighborFinset u) (X.filter (B u)) := by
        apply Finset.disjoint_left.mpr
        intro x hxu hx
        obtain ⟨z,_,_,hz₁,hz₂,_,_⟩ := htri u x ((C.mem_neighborFinset _ _).mp hxu)
        exact (mem_filter.mp hx).2.2 ⟨z,hCG hz₁,hCG hz₂⟩
      have hsub' : C.neighborFinset u ∪ X.filter (B u) ⊆ G.neighborFinset u := by
        intro x hx
        rcases mem_union.mp hx with h | h
        · exact (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp h))
        · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.1
      have hcount' := card_le_card hsub'
      rw [card_union_of_disjoint hdis,C.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at hcount'
      have hpos : 0 < C.degree u := (C.degree_pos_iff_exists_adj u).mpr ⟨v,hvu.symm⟩
      have := hcore u hpos
      have := hdeg u
      have := hmax u (hTS hu)
      dsimp [f]
      split_ifs <;> omega
    rw [←sum_sdiff hTS]
    have h1 := sum_le_sum (fun u (hu : u ∈ T) => h13 u hu)
    have h2 := sum_le_sum (fun u (hu : u ∈ S \ T) => h20 u (mem_sdiff.mp hu).1)
    have twocount : (∑ u ∈ T, if G.degree u < 12 then 2 else 0) =
        2 * (T.filter fun u => G.degree u < 12).card := by
      rw [←Finset.sum_filter]
      simp [Nat.mul_comm]
    rw [sum_add_distrib,twocount] at h1
    have htc := card_le_card hTS
    simp [hs,ht,card_sdiff_of_subset hTS] at h1 h2 htc
    change _ + _ + _ + 2 * (T.filter fun u => G.degree u < 12).card ≤ 264
    omega

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_five_of_K3_free_on :
  ∀ {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (A : Finset param_h_FullNeighborhood_Threshold13Support_V)
      (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
      (hA : 14 ≤ A.card),
  ∃ I ⊆ A, G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V) ∧ I.card = 5 := by
  have helper {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (A : Finset param_h_FullNeighborhood_Threshold13Support_V)
      (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
      (hA : 14 ≤ A.card) :
      ∃ I ⊆ A, G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V) ∧ I.card = 5 := by
    classical
    by_cases h5 : ∃ v ∈ A, 5 ≤ (A.filter (G.Adj v)).card
    · obtain ⟨v, hv, hdv⟩ := h5
      obtain ⟨I, hIN, hI5⟩ := exists_subset_card_eq hdv
      refine ⟨I, hIN.trans (filter_subset _ _), ?_, hI5⟩
      intro x hx y hy hxy hadj
      have hx' := mem_filter.mp (hIN hx)
      have hy' := mem_filter.mp (hIN hy)
      exact h3 v hv x hx'.1 y hy'.1 ⟨hx'.2, hy'.2, hadj⟩
    · push Not at h5
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < A.card)
      let M := (A.erase v).filter (fun u => ¬ G.Adj v u)
      have hMcard : 9 ≤ M.card := by
        have hdis : Disjoint (A.filter (G.Adj v)) M :=
          disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
        have hunion : (A.filter (G.Adj v)) ∪ M = A.erase v := by
          ext x
          simp only [M, mem_union, mem_filter, mem_erase]
          constructor
          · rintro (⟨hx, hxv⟩ | ⟨⟨hne, hx⟩, _⟩)
            · exact ⟨hxv.ne.symm, hx⟩
            · exact ⟨hne, hx⟩
          · rintro ⟨hne, hx⟩
            by_cases h : G.Adj v x
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr ⟨⟨hne, hx⟩, h⟩
        have htot := card_union_of_disjoint hdis
        rw [hunion, card_erase_of_mem hv] at htot
        have := h5 v hv
        omega
      have hMA : M ⊆ A := (filter_subset _ _).trans (erase_subset _ _)
      obtain ⟨J, hJM, hJi, hJ4⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_four_of_K3_free_on G M
        (fun a ha b hb c hc => h3 a (hMA ha) b (hMA hb) c (hMA hc)) hMcard
      have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
      refine ⟨insert v J, insert_subset_iff.mpr ⟨hv, hJM.trans hMA⟩,
        ?_, by rw [card_insert_of_notMem hvJ, hJ4]⟩
      intro x hx y hy hxy hadj
      simp only [coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hxy rfl
      · exact (mem_filter.mp (hJM hy)).2 hadj
      · exact (mem_filter.mp (hJM hx)).2 hadj.symm
      · exact hJi hx hy hxy hadj

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_free_five_of_fourteen :
  ∀ {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (hG : G.CliqueFree 4)
      (W : Finset param_h_FullNeighborhood_Threshold13Support_V) (hW : 14 ≤ W.card),
  ∃ T ⊆ W, (∀ K : Finset param_h_FullNeighborhood_Threshold13Support_V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 5 := by
  have helper {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (hG : G.CliqueFree 4)
      (W : Finset param_h_FullNeighborhood_Threshold13Support_V) (hW : 14 ≤ W.card) :
      ∃ T ⊆ W, (∀ K : Finset param_h_FullNeighborhood_Threshold13Support_V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 5 := by
    classical
    by_cases h5 : ∃ v ∈ W, 5 ≤ (W.filter (G.Adj v)).card
    · obtain ⟨v, hv, hdv⟩ := h5
      obtain ⟨T, hTN, hTc⟩ := exists_subset_card_eq hdv
      exact ⟨T, hTN.trans (filter_subset _ _),
        Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_neighbor_subset (fun x hx => (mem_filter.mp (hTN hx)).2), hTc⟩
    push Not at h5
    by_cases htri : ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := htri
      let M := W \ ((W.filter (G.Adj a)) ∪ (W.filter (G.Adj b)))
      have hsub : (W.filter (G.Adj a)) ∪ (W.filter (G.Adj b)) ⊆ W :=
        union_subset (filter_subset _ _) (filter_subset _ _)
      have hMc : 6 ≤ M.card := by
        have hU := card_union_le (W.filter (G.Adj a)) (W.filter (G.Adj b))
        have ha4 := h5 a ha
        have hb4 := h5 b hb
        dsimp [M]
        rw [card_sdiff_of_subset hsub]
        omega
      obtain ⟨T, hTM, hTf, hTc⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_free_three_of_six G hG M hMc
      have haT : a ∉ T := fun h => (mem_sdiff.mp (hTM h)).2
        (mem_union_right _ (mem_filter.mpr ⟨ha, hab.symm⟩))
      have hbT : b ∉ T := fun h => (mem_sdiff.mp (hTM h)).2
        (mem_union_left _ (mem_filter.mpr ⟨hb, hab⟩))
      have hnoa : ∀ x ∈ T, ¬ G.Adj a x := fun x hx hadj =>
        (mem_sdiff.mp (hTM hx)).2 (mem_union_left _
          (mem_filter.mpr ⟨(mem_sdiff.mp (hTM hx)).1, hadj⟩))
      have hnob : ∀ x ∈ T, ¬ G.Adj b x := fun x hx hadj =>
        (mem_sdiff.mp (hTM hx)).2 (mem_union_right _
          (mem_filter.mpr ⟨(mem_sdiff.mp (hTM hx)).1, hadj⟩))
      have hTprops := (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hG T).mp hTf
      refine ⟨insert a (insert b T), ?_,
        (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hG _).mpr ⟨?_, ?_⟩, ?_⟩
      · exact insert_subset_iff.mpr ⟨ha, insert_subset_iff.mpr ⟨hb,
          hTM.trans sdiff_subset⟩⟩
      · intro x hx y hy z hz ⟨hxy, hxz, hyz⟩
        simp only [mem_insert] at hx hy hz
        rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy <;>
          rcases hz with rfl | rfl | hz <;> first
          | exact G.irrefl hxy | exact G.irrefl hxz | exact G.irrefl hyz
          | exact hnoa _ hx hxy.symm | exact hnoa _ hy hxy
          | exact hnoa _ hx hxz.symm | exact hnoa _ hy hyz.symm
          | exact hnoa _ hz hxz | exact hnoa _ hz hyz
          | exact hnob _ hx hxy.symm | exact hnob _ hy hxy
          | exact hnob _ hx hxz.symm | exact hnob _ hy hyz.symm
          | exact hnob _ hz hxz | exact hnob _ hz hyz
          | exact hTprops.1 _ hx _ hy _ hz ⟨hxy, hxz, hyz⟩
      · intro x hx y hy hxy
        simp only [mem_insert] at hx hy
        rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
        · exact (G.irrefl hxy).elim
        · exact ⟨c, hac.symm, hbc.symm⟩
        · exact (hnoa _ hy hxy).elim
        · exact ⟨c, hbc.symm, hac.symm⟩
        · exact (G.irrefl hxy).elim
        · exact (hnob _ hy hxy).elim
        · exact (hnoa _ hx hxy.symm).elim
        · exact (hnob _ hx hxy.symm).elim
        · exact hTprops.2 _ hx _ hy hxy
      · rw [card_insert_of_notMem (by simp [hab.ne, haT]), card_insert_of_notMem hbT, hTc]
    · push Not at htri
      obtain ⟨I, hIW, hIi, hIc⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_five_of_K3_free_on G W
        (fun a ha b hb c hc ⟨h1, h2, h3⟩ => htri a ha b hb c hc h1 h2 h3) hW
      exact ⟨I, hIW, Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_indep hIi, hIc⟩

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_partition_compatible_U34_cap10 :
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
      (v : Fin n) (S A : Finset (Fin n))
      (hSv : ∀ u ∈ S, G.Adj v u)
      (hdis : Disjoint S A)
      (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
        ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
      (hpartCap : ∀ u ∈ S, (A.filter (G.Adj u)).card ≤ 10),
  (2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 11 →
    ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 3 ≤ U.card) ∧
  (2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 19 →
    ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 4 ≤ U.card) := by
  have helper {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
      (v : Fin n) (S A : Finset (Fin n))
      (hSv : ∀ u ∈ S, G.Adj v u)
      (hdis : Disjoint S A)
      (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
        ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
      (hpartCap : ∀ u ∈ S, (A.filter (G.Adj u)).card ≤ 10) :
      (2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 11 →
        ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 3 ≤ U.card) ∧
      (2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 19 →
        ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 4 ≤ U.card) := by
    classical
    let Z := A.filter (fun x => (S.filter (G.Adj x)).card = 0)
    let P1 := A.filter (fun x => (S.filter (G.Adj x)).card = 1)
    have hsumE : (∑ u ∈ S, (A.filter (G.Adj u)).card) = ∑ x ∈ A, (S.filter (G.Adj x)).card := by
      simp_rw [card_filter]; rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by simp [G.adj_comm]
    have h2ZP1 : 2 * A.card ≤ (∑ u ∈ S, (A.filter (G.Adj u)).card) + 2 * Z.card + P1.card := by
      rw [hsumE]
      have hpt : ∀ x ∈ A, 2 ≤ (S.filter (G.Adj x)).card +
          (if (S.filter (G.Adj x)).card = 0 then 2 else 0) +
          (if (S.filter (G.Adj x)).card = 1 then 1 else 0) := by
        intro x _; split_ifs <;> omega
      have htot := sum_le_sum hpt
      simp only [sum_add_distrib, sum_const, smul_eq_mul] at htot
      have hZ : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 0 then 2 else 0) = 2 * Z.card := by
        rw [← Finset.sum_filter]; simp [Z, mul_comm]
      have hP1 : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 1 then 1 else 0) = P1.card := by
        rw [← Finset.sum_filter]; simp [P1]
      rw [hZ, hP1] at htot
      omega
    have hdisZP1 : Disjoint Z P1 :=
      disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hZP1_le_A : Z.card + P1.card ≤ A.card := by
      rw [← card_union_of_disjoint hdisZP1]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    
    let Pu (u : Fin n) := P1.filter (G.Adj u)
    have hPu_dis : (S : Set (Fin n)).PairwiseDisjoint Pu := by
      intro u hu w hw huw
      refine Finset.disjoint_left.mpr fun x hxu hxw => huw ?_
      have h1 := (mem_filter.mp hxu).2
      have h2 := (mem_filter.mp hxw).2
      have hx1 := (mem_filter.mp (mem_filter.mp hxu).1).2
      exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hu, h1.symm⟩) (mem_filter.mpr ⟨hw, h2.symm⟩)
    have hP1_biUnion : S.biUnion Pu = P1 := by
      ext x
      simp only [Pu, mem_biUnion, mem_filter]
      constructor
      · rintro ⟨u, _, hxP1, _⟩; exact hxP1
      · intro hxP1
        have hcard1 := (mem_filter.mp hxP1).2
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (S.filter (G.Adj x)).card)
        obtain ⟨huS, hxu⟩ := mem_filter.mp hu
        exact ⟨u, huS, hxP1, hxu.symm⟩
    have hP1_sum : P1.card = ∑ u ∈ S, (Pu u).card := by
      rw [← hP1_biUnion, card_biUnion hPu_dis]
    
    have hexE : ∀ u ∈ S, ∃ E ⊆ Pu u, G.IsIndepSet (E : Set (Fin n)) ∧ 3 * (Pu u).card ≤ 8 * E.card := by
      intro u hu
      have hle9 : (Pu u).card ≤ 10 :=
        (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hpartCap u hu)
      have h3 : ∀ a ∈ Pu u, ∀ b ∈ Pu u, ∀ c ∈ Pu u, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
        Erdos151.Pack_FullNeighborhood_Threshold13Support_not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc
      by_cases h9 : 9 ≤ (Pu u).card
      · obtain ⟨E, hE, hEi, hEc⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_four_of_K3_free_on G (Pu u) h3 h9
        exact ⟨E, hE, hEi, by omega⟩
      · by_cases h6 : 6 ≤ (Pu u).card
        · obtain ⟨E, hE, hEi, hEc⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_three_of_K3_free_on G (Pu u) h3 h6
          exact ⟨E, hE, hEi, by omega⟩
        · by_cases h3c : 3 ≤ (Pu u).card
          · obtain ⟨E, hE, hEi, hEc⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_two_of_K3_free_on G (Pu u) h3 h3c
            exact ⟨E, hE, hEi, by omega⟩
          · by_cases h1 : 1 ≤ (Pu u).card
            · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Pu u).card)
              refine ⟨{x}, singleton_subset_iff.mpr hx, ?_, by simp; omega⟩
              rw [← SimpleGraph.isClique_compl, coe_singleton]
              exact SimpleGraph.isClique_singleton x
            · exact ⟨∅, empty_subset _, by simp, by simp only [card_empty, mul_zero]; omega⟩
    choose E hEPu hEi hEcard using hexE
    let Eall := S.biUnion fun u => if hu : u ∈ S then E u hu else ∅
    have hEdis : (S : Set (Fin n)).PairwiseDisjoint (fun u => if hu : u ∈ S then E u hu else ∅) := by
      intro u hu w hw huw
      have hu' : u ∈ S := hu
      have hw' : w ∈ S := hw
      change Disjoint (if hu : u ∈ S then E u hu else ∅) (if hw : w ∈ S then E w hw else ∅)
      rw [dif_pos hu', dif_pos hw']
      exact (hPu_dis hu hw huw).mono (hEPu u hu') (hEPu w hw')
    have hEall_sub_P1 : Eall ⊆ P1 := by
      intro x hx
      obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
      simp only [hu, ↓reduceDIte] at hxu
      exact (filter_subset _ _) (hEPu u hu hxu)
    have hEall_card : 3 * P1.card ≤ 8 * Eall.card := by
      rw [hP1_sum, card_biUnion hEdis, mul_sum, mul_sum]
      refine sum_le_sum fun u hu => ?_
      simp only [hu, ↓reduceDIte]
      exact hEcard u hu
    let W := Z ∪ Eall
    have hW_sub_A : W ⊆ A := union_subset (filter_subset _ _) (hEall_sub_P1.trans (filter_subset _ _))
    have hW_card : W.card = Z.card + Eall.card :=
      card_union_of_disjoint (hdisZP1.mono_right hEall_sub_P1)
    have hW_compat : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u := by
      intro x hx y hy hxy u hu hxu hyu
      have hxZ : x ∉ Z := fun hxZ => by
        have h0 := (mem_filter.mp hxZ).2
        have hpos : 0 < (S.filter (G.Adj x)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hxu⟩⟩
        omega
      have hyZ : y ∉ Z := fun hyZ => by
        have h0 := (mem_filter.mp hyZ).2
        have hpos : 0 < (S.filter (G.Adj y)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hyu⟩⟩
        omega
      have hxE : x ∈ Eall := (mem_union.mp hx).resolve_left hxZ
      have hyE : y ∈ Eall := (mem_union.mp hy).resolve_left hyZ
      obtain ⟨ux, hux, hxux⟩ := mem_biUnion.mp hxE
      obtain ⟨uy, huy, hyuy⟩ := mem_biUnion.mp hyE
      simp only [hux, ↓reduceDIte] at hxux
      simp only [huy, ↓reduceDIte] at hyuy
      have hux_eq : ux = u := by
        have h1 := (mem_filter.mp (hEPu ux hux hxux)).2
        have hx1 := (mem_filter.mp (mem_filter.mp (hEPu ux hux hxux)).1).2
        exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hux, h1.symm⟩) (mem_filter.mpr ⟨hu, hxu⟩)
      have huy_eq : uy = u := by
        have h1 := (mem_filter.mp (hEPu uy huy hyuy)).2
        have hy1 := (mem_filter.mp (mem_filter.mp (hEPu uy huy hyuy)).1).2
        exact card_le_one_iff.mp hy1.le (mem_filter.mpr ⟨huy, h1.symm⟩) (mem_filter.mpr ⟨hu, hyu⟩)
      have huxy : ux = uy := hux_eq.trans huy_eq.symm
      subst huxy
      exact hEi ux hux hxux hyuy hxy.ne hxy
    constructor
    · intro hgt
      by_cases hA9 : 9 ≤ A.card
      · obtain ⟨I, hIA, hIi, hI3⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_three_of_K4_free G hG A hA9
        refine ⟨S ∪ I, Erdos151.Pack_FullNeighborhood_Threshold13Support_compatible_union_free G hG v S I hSv (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_indep hIi)
          (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
        rw [card_union_of_disjoint (hdis.mono_right hIA), hI3]
      · have hW6 : 6 ≤ W.card := by omega
        obtain ⟨T, hTW, hTfree, hT3⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_free_three_of_six G hG W hW6
        refine ⟨S ∪ T, Erdos151.Pack_FullNeighborhood_Threshold13Support_compatible_union_free G hG v S T hSv hTfree
          (fun x hx => hsafe x (hW_sub_A (hTW hx)))
          (fun x hx y hy => hW_compat x (hTW hx) y (hTW hy)), ?_⟩
        rw [card_union_of_disjoint (hdis.mono_right (hTW.trans hW_sub_A)), hT3]
    · intro hgt
      by_cases hA18 : 18 ≤ A.card
      · obtain ⟨I, hIA, hIi, hI4⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_four_of_K4_free G hG A hA18
        refine ⟨S ∪ I, Erdos151.Pack_FullNeighborhood_Threshold13Support_compatible_union_free G hG v S I hSv (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_indep hIi)
          (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
        rw [card_union_of_disjoint (hdis.mono_right hIA), hI4]
      · have hW9 : 9 ≤ W.card := by omega
        obtain ⟨T, hTW, hTfree, hT4⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_free_four_of_nine G hG W hW9
        refine ⟨S ∪ T, Erdos151.Pack_FullNeighborhood_Threshold13Support_compatible_union_free G hG v S T hSv hTfree
          (fun x hx => hsafe x (hW_sub_A (hTW hx)))
          (fun x hx y hy => hW_compat x (hTW hx) y (hTW hy)), ?_⟩
        rw [card_union_of_disjoint (hdis.mono_right (hTW.trans hW_sub_A)), hT4]

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_weak_core_profile65 :
  ∀ {n : ℕ} (hn : 65 ≤ n)
      (G C : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) (hCG : C ≤ G)
      (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
      (hdeg : ∀ u, G.degree u ≤ 12)
      (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
      (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
      (v : Fin n) (hd : G.degree v = 12) (hv : 0 < C.degree v),
  let r := ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card
  C.degree v = 8 ∧
    (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) + 2*r ≤ 24 ∧ r ≤ 4 := by
  have helper {n : ℕ} (hn : 65 ≤ n)
      (G C : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) (hCG : C ≤ G)
      (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
      (hdeg : ∀ u, G.degree u ≤ 12)
      (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
      (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
      (v : Fin n) (hd : G.degree v = 12) (hv : 0 < C.degree v) :
      let r := ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card
      C.degree v = 8 ∧
        (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) + 2*r ≤ 24 ∧ r ≤ 4 := by
    classical
    let S := G.neighborFinset v
    let T := C.neighborFinset v
    let X := (insert v S)ᶜ
    have hST : T ⊆ S := fun _ ha =>
      (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp ha))
    have hint : (∑ u ∈ T, (T.filter (C.Adj u)).card) ≤ ∑ u ∈ S, (S.filter (G.Adj u)).card := by
      calc
        _ ≤ ∑ u ∈ T, (S.filter (G.Adj u)).card :=
          sum_le_sum fun u _ => card_le_card (fun _ h =>
            mem_filter.mpr ⟨hST (mem_filter.mp h).1, hCG (mem_filter.mp h).2⟩)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => Nat.zero_le _)
    have hmin (u : Fin n) (hu : u ∈ T) : 2 ≤ (T.filter (C.Adj u)).card := by
      obtain ⟨w,z,hwz,hwv,hwu,hzv,hzu⟩ := htri v u ((C.mem_neighborFinset _ _).mp hu)
      have hw : w ∈ T.filter (C.Adj u) :=
        mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr hwv.symm,hwu.symm⟩
      have hz : z ∈ T.filter (C.Adj u) :=
        mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr hzv.symm,hzu.symm⟩
      exact (Finset.one_lt_card.mpr ⟨w,hw,z,hz,hwz⟩)
    have hmin' : 2 * C.degree v ≤ ∑ u ∈ T, (T.filter (C.Adj u)).card := by
      calc
        2 * C.degree v = ∑ _ ∈ T, 2 := by simp [T,Nat.mul_comm]
        _ ≤ _ := sum_le_sum hmin
    have hcard : X.card = n-13 := by
      simp [X,card_compl,S,hd]
      omega
    have hl := Erdos151.Pack_Clique151Pivot_neighborhood_cost_lower_general G hg hno v hd
    have hh := Erdos151.Pack_FullNeighborhood_cost_upper_loss13 G C hCG hdeg hcore htri v hd
    let total := ∑ x ∈ X, ((S.filter (G.Adj x)).card +
        (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)
    let r := (T.filter (fun u => G.degree u < 12)).card
    change 4*X.card ≤ 24+total at hl
    rw [hcard] at hl
    change total + (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7*C.degree v + 2*r ≤ 264 at hh
    have hc := hcore v hv
    have h8 : C.degree v = 8 := by omega
    change C.degree v = 8 ∧ (∑ u ∈ T, (T.filter (C.Adj u)).card) + 2*r ≤ 24 ∧ r ≤ 4
    exact ⟨h8, by omega, by omega⟩

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_five_order31 :
  ∀ {param_h_FullNeighborhood_Threshold13Support_V : Type} [Fintype param_h_FullNeighborhood_Threshold13Support_V]
      (hV : Fintype.card param_h_FullNeighborhood_Threshold13Support_V = 31) (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (hG : G.CliqueFree 4),
  ∃ I : Finset param_h_FullNeighborhood_Threshold13Support_V, G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V) ∧ I.card = 5 := by
  have helper {param_h_FullNeighborhood_Threshold13Support_V : Type} [Fintype param_h_FullNeighborhood_Threshold13Support_V]
      (hV : Fintype.card param_h_FullNeighborhood_Threshold13Support_V = 31) (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (hG : G.CliqueFree 4) :
      ∃ I : Finset param_h_FullNeighborhood_Threshold13Support_V, G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V) ∧ I.card = 5 := by
    classical
    by_contra! hno
    have hdeg (v : param_h_FullNeighborhood_Threshold13Support_V) : G.degree v = 13 := by
      let N := univ.filter (G.Adj v)
      let M := (univ.erase v).filter (fun u => ¬ G.Adj v u)
      have hN3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N,
          ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
        intro a ha b hb c hc ⟨hab, hac, hbc⟩
        exact Erdos151.Pack_FullNeighborhood_Threshold13Support_not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2
          (mem_filter.mp hc).2 hab hac hbc
      have hNlt : N.card < 14 := by
        by_contra! h
        obtain ⟨I, _, hI, hc⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_five_of_K3_free_on G N hN3 h
        exact hno I hI hc
      have hMlt : M.card < 18 := by
        by_contra! h
        obtain ⟨J, hJM, hJi, hJ4⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_four_of_K4_free G hG M h
        have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
        have hI : G.IsIndepSet ((insert v J : Finset param_h_FullNeighborhood_Threshold13Support_V) : Set param_h_FullNeighborhood_Threshold13Support_V) := by
          intro x hx y hy hxy hadj
          simp only [coe_insert, Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact hxy rfl
          · exact (mem_filter.mp (hJM hy)).2 hadj
          · exact (mem_filter.mp (hJM hx)).2 hadj.symm
          · exact hJi hx hy hxy hadj
        exact hno (insert v J) hI (by rw [card_insert_of_notMem hvJ, hJ4])
      have hdis : Disjoint N M := disjoint_left.mpr fun x h1 h2 =>
        (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hunion : N ∪ M = univ.erase v := by
        ext x
        simp only [N, M, mem_union, mem_filter, mem_erase, mem_univ, and_true, true_and]
        constructor
        · rintro (h | ⟨hne, _⟩)
          · exact h.ne.symm
          · exact hne
        · intro hne
          by_cases h : G.Adj v x
          · exact Or.inl h
          · exact Or.inr ⟨hne, h⟩
      have htot := card_union_of_disjoint hdis
      rw [hunion, card_erase_of_mem (mem_univ v), card_univ, hV] at htot
      have hNc : N.card = G.degree v := by
        dsimp only [N]
        rw [← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
      omega
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hdeg, sum_const, card_univ, hV, smul_eq_mul] at hsum
    omega

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_five_of_K4_free_31 :
  ∀ {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (hG : G.CliqueFree 4)
      (A : Finset param_h_FullNeighborhood_Threshold13Support_V) (hA : 31 ≤ A.card),
  ∃ I ⊆ A, G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V) ∧ I.card = 5 := by
  have helper {param_h_FullNeighborhood_Threshold13Support_V : Type} (G : SimpleGraph param_h_FullNeighborhood_Threshold13Support_V) (hG : G.CliqueFree 4)
      (A : Finset param_h_FullNeighborhood_Threshold13Support_V) (hA : 31 ≤ A.card) :
      ∃ I ⊆ A, G.IsIndepSet (I : Set param_h_FullNeighborhood_Threshold13Support_V) ∧ I.card = 5 := by
    classical
    obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq hA
    let e : (↥B) ↪ param_h_FullNeighborhood_Threshold13Support_V := Function.Embedding.subtype (· ∈ B)
    let Q := G.comap e
    have hQ : Q.CliqueFree 4 :=
      CliqueFree.comap (SimpleGraph.Embedding.comap e G).isContained hG
    have hcard : Fintype.card (↥B) = 31 := by simpa using hB
    obtain ⟨J, hJi, hJc⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_five_order31 hcard Q hQ
    refine ⟨J.map e, ?_, ?_, by simpa using hJc⟩
    · intro x hx
      obtain ⟨y, _, rfl⟩ := mem_map.mp hx
      exact hBA y.property
    · intro x hx y hy hxy hadj
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
      exact hJi ha hb (fun h => hxy (congrArg e h)) hadj

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_partition_compatible_U5_32 :
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
      (v : Fin n) (S A : Finset (Fin n))
      (hSv : ∀ u ∈ S, G.Adj v u)
      (hdis : Disjoint S A)
      (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
        ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
      (hpartCap : ∀ u ∈ S, (A.filter (G.Adj u)).card ≤ 10)
      (hgt : 2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 32),
  ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 5 ≤ U.card := by
  have helper {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
      (v : Fin n) (S A : Finset (Fin n))
      (hSv : ∀ u ∈ S, G.Adj v u)
      (hdis : Disjoint S A)
      (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
        ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
      (hpartCap : ∀ u ∈ S, (A.filter (G.Adj u)).card ≤ 10)
      (hgt : 2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 32) :
      ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 5 ≤ U.card := by
    classical
    let Z := A.filter (fun x => (S.filter (G.Adj x)).card = 0)
    let P1 := A.filter (fun x => (S.filter (G.Adj x)).card = 1)
    have hsumE : (∑ u ∈ S, (A.filter (G.Adj u)).card) = ∑ x ∈ A, (S.filter (G.Adj x)).card := by
      simp_rw [card_filter]; rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by simp [G.adj_comm]
    have h2ZP1 : 2 * A.card ≤ (∑ u ∈ S, (A.filter (G.Adj u)).card) + 2 * Z.card + P1.card := by
      rw [hsumE]
      have hpt : ∀ x ∈ A, 2 ≤ (S.filter (G.Adj x)).card +
          (if (S.filter (G.Adj x)).card = 0 then 2 else 0) +
          (if (S.filter (G.Adj x)).card = 1 then 1 else 0) := by
        intro x _; split_ifs <;> omega
      have htot := sum_le_sum hpt
      simp only [sum_add_distrib, sum_const, smul_eq_mul] at htot
      have hZ : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 0 then 2 else 0) = 2 * Z.card := by
        rw [← Finset.sum_filter]; simp [Z, mul_comm]
      have hP1 : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 1 then 1 else 0) = P1.card := by
        rw [← Finset.sum_filter]; simp [P1]
      rw [hZ, hP1] at htot
      omega
    have hdisZP1 : Disjoint Z P1 :=
      disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hZP1_le_A : Z.card + P1.card ≤ A.card := by
      rw [← card_union_of_disjoint hdisZP1]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    
    let Pu (u : Fin n) := P1.filter (G.Adj u)
    have hPu_dis : (S : Set (Fin n)).PairwiseDisjoint Pu := by
      intro u hu w hw huw
      refine Finset.disjoint_left.mpr fun x hxu hxw => huw ?_
      have h1 := (mem_filter.mp hxu).2
      have h2 := (mem_filter.mp hxw).2
      have hx1 := (mem_filter.mp (mem_filter.mp hxu).1).2
      exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hu, h1.symm⟩) (mem_filter.mpr ⟨hw, h2.symm⟩)
    have hP1_biUnion : S.biUnion Pu = P1 := by
      ext x
      simp only [Pu, mem_biUnion, mem_filter]
      constructor
      · rintro ⟨u, _, hxP1, _⟩; exact hxP1
      · intro hxP1
        have hcard1 := (mem_filter.mp hxP1).2
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (S.filter (G.Adj x)).card)
        obtain ⟨huS, hxu⟩ := mem_filter.mp hu
        exact ⟨u, huS, hxP1, hxu.symm⟩
    have hP1_sum : P1.card = ∑ u ∈ S, (Pu u).card := by
      rw [← hP1_biUnion, card_biUnion hPu_dis]
    
    have hexE : ∀ u ∈ S, ∃ E ⊆ Pu u, G.IsIndepSet (E : Set (Fin n)) ∧ 3 * (Pu u).card ≤ 8 * E.card := by
      intro u hu
      have hle9 : (Pu u).card ≤ 10 :=
        (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hpartCap u hu)
      have h3 : ∀ a ∈ Pu u, ∀ b ∈ Pu u, ∀ c ∈ Pu u, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
        Erdos151.Pack_FullNeighborhood_Threshold13Support_not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc
      by_cases h9 : 9 ≤ (Pu u).card
      · obtain ⟨E, hE, hEi, hEc⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_four_of_K3_free_on G (Pu u) h3 h9
        exact ⟨E, hE, hEi, by omega⟩
      · by_cases h6 : 6 ≤ (Pu u).card
        · obtain ⟨E, hE, hEi, hEc⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_three_of_K3_free_on G (Pu u) h3 h6
          exact ⟨E, hE, hEi, by omega⟩
        · by_cases h3c : 3 ≤ (Pu u).card
          · obtain ⟨E, hE, hEi, hEc⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_two_of_K3_free_on G (Pu u) h3 h3c
            exact ⟨E, hE, hEi, by omega⟩
          · by_cases h1 : 1 ≤ (Pu u).card
            · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Pu u).card)
              refine ⟨{x}, singleton_subset_iff.mpr hx, ?_, by simp; omega⟩
              rw [← SimpleGraph.isClique_compl, coe_singleton]
              exact SimpleGraph.isClique_singleton x
            · exact ⟨∅, empty_subset _, by simp, by simp only [card_empty, mul_zero]; omega⟩
    choose E hEPu hEi hEcard using hexE
    let Eall := S.biUnion fun u => if hu : u ∈ S then E u hu else ∅
    have hEdis : (S : Set (Fin n)).PairwiseDisjoint (fun u => if hu : u ∈ S then E u hu else ∅) := by
      intro u hu w hw huw
      have hu' : u ∈ S := hu
      have hw' : w ∈ S := hw
      change Disjoint (if hu : u ∈ S then E u hu else ∅) (if hw : w ∈ S then E w hw else ∅)
      rw [dif_pos hu', dif_pos hw']
      exact (hPu_dis hu hw huw).mono (hEPu u hu') (hEPu w hw')
    have hEall_sub_P1 : Eall ⊆ P1 := by
      intro x hx
      obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
      simp only [hu, ↓reduceDIte] at hxu
      exact (filter_subset _ _) (hEPu u hu hxu)
    have hEall_card : 3 * P1.card ≤ 8 * Eall.card := by
      rw [hP1_sum, card_biUnion hEdis, mul_sum, mul_sum]
      refine sum_le_sum fun u hu => ?_
      simp only [hu, ↓reduceDIte]
      exact hEcard u hu
    let W := Z ∪ Eall
    have hW_sub_A : W ⊆ A := union_subset (filter_subset _ _) (hEall_sub_P1.trans (filter_subset _ _))
    have hW_card : W.card = Z.card + Eall.card :=
      card_union_of_disjoint (hdisZP1.mono_right hEall_sub_P1)
    have hW_compat : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u := by
      intro x hx y hy hxy u hu hxu hyu
      have hxZ : x ∉ Z := fun hxZ => by
        have h0 := (mem_filter.mp hxZ).2
        have hpos : 0 < (S.filter (G.Adj x)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hxu⟩⟩
        omega
      have hyZ : y ∉ Z := fun hyZ => by
        have h0 := (mem_filter.mp hyZ).2
        have hpos : 0 < (S.filter (G.Adj y)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hyu⟩⟩
        omega
      have hxE : x ∈ Eall := (mem_union.mp hx).resolve_left hxZ
      have hyE : y ∈ Eall := (mem_union.mp hy).resolve_left hyZ
      obtain ⟨ux, hux, hxux⟩ := mem_biUnion.mp hxE
      obtain ⟨uy, huy, hyuy⟩ := mem_biUnion.mp hyE
      simp only [hux, ↓reduceDIte] at hxux
      simp only [huy, ↓reduceDIte] at hyuy
      have hux_eq : ux = u := by
        have h1 := (mem_filter.mp (hEPu ux hux hxux)).2
        have hx1 := (mem_filter.mp (mem_filter.mp (hEPu ux hux hxux)).1).2
        exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hux, h1.symm⟩) (mem_filter.mpr ⟨hu, hxu⟩)
      have huy_eq : uy = u := by
        have h1 := (mem_filter.mp (hEPu uy huy hyuy)).2
        have hy1 := (mem_filter.mp (mem_filter.mp (hEPu uy huy hyuy)).1).2
        exact card_le_one_iff.mp hy1.le (mem_filter.mpr ⟨huy, h1.symm⟩) (mem_filter.mpr ⟨hu, hyu⟩)
      have huxy : ux = uy := hux_eq.trans huy_eq.symm
      subst huxy
      exact hEi ux hux hxux hyuy hxy.ne hxy
    by_cases hA31 : 31 ≤ A.card
    · obtain ⟨I, hIA, hIi, hI5⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_five_of_K4_free_31 G hG A hA31
      refine ⟨S ∪ I, Erdos151.Pack_FullNeighborhood_Threshold13Support_compatible_union_free G hG v S I hSv (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_indep hIi)
        (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right hIA), hI5]
    · have hW14 : 14 ≤ W.card := by omega
      obtain ⟨T, hTW, hTfree, hT5⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_free_five_of_fourteen G hG W hW14
      refine ⟨S ∪ T, Erdos151.Pack_FullNeighborhood_Threshold13Support_compatible_union_free G hG v S T hSv hTfree
        (fun x hx => hsafe x (hW_sub_A (hTW hx)))
        (fun x hx y hy => hW_compat x (hTW hx) y (hTW hy)), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right (hTW.trans hW_sub_A)), hT5]

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_nonfull_core_degree8 :
  ∀ {n : ℕ} (hn : 65 ≤ n)
      (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
      (hno13 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
      (hdeg12 : ∀ v, G.degree v ≤ 12)
      (hCtri : ∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b)
      (hCdens : C.edgeFinset.card ≤ (C.cliqueFinset 3).card)
      (hCdeg : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
      (hnofull : ∀ v, 0 < C.degree v → G.degree v < 12),
  ∀ v, C.degree v ≤ 8 := by
  have helper {n : ℕ} (hn : 65 ≤ n)
      (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
      (hno13 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
      (hdeg12 : ∀ v, G.degree v ≤ 12)
      (hCtri : ∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b)
      (hCdens : C.edgeFinset.card ≤ (C.cliqueFinset 3).card)
      (hCdeg : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
      (hnofull : ∀ v, 0 < C.degree v → G.degree v < 12) :
      ∀ v, C.degree v ≤ 8 := by
    classical
    let Vc := univ.filter (fun v : Fin n => 0 < C.degree v)
    let loneDeg (u : Fin n) := (univ.filter fun w => G.Adj u w ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z w).card
    let A (v : Fin n) := (insert v (C.neighborFinset v))ᶜ.filter (fun x =>
      G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
      ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    let Uval (c : ℕ) : ℕ :=
      if c = 8 then 32 else if c = 9 then 19 else if c = 10 then 11
      else if c = 11 then 4 else 0
    have hcl_le_g : ∀ v : Fin n, C.degree v + loneDeg v ≤ G.degree v := by
      intro v
      have hdis : Disjoint (C.neighborFinset v)
          (univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) := by
        refine disjoint_left.mpr fun w hwC hwL => ?_
        obtain ⟨z, hzv, hzw⟩ := hCtri v w ((C.mem_neighborFinset v w).mp hwC)
        exact (mem_filter.mp hwL).2.2 ⟨z, hCG hzv, hCG hzw⟩
      have hsub : C.neighborFinset v ∪
          (univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) ⊆ G.neighborFinset v := by
        intro w hw
        apply (G.mem_neighborFinset v w).mpr
        rcases mem_union.mp hw with h1 | h2
        · exact hCG ((C.mem_neighborFinset v w).mp h1)
        · exact (mem_filter.mp h2).2.1
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hdis, C.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hle
      exact hle
    
    have hUbound : ∀ v ∈ Vc,
        2 * (A v).card ≤ (∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) +
          Uval (C.degree v) := by
      intro v hvVc
      have hvpos : 0 < C.degree v := (mem_filter.mp hvVc).2
      have hcv8 : 8 ≤ C.degree v := hCdeg v hvpos
      have hcv12 : C.degree v ≤ 12 := (C.degree_le_of_le (v := v) hCG).trans (hdeg12 v)
      let S := C.neighborFinset v
      let L := univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w
      have hSv : ∀ u ∈ S, G.Adj v u := fun u hu => hCG ((C.mem_neighborFinset v u).mp hu)
      have hdis : Disjoint S (A v) := disjoint_left.mpr fun u hu hAv =>
        (mem_compl.mp (mem_filter.mp hAv).1) (mem_insert_of_mem hu)
      have hsafe : ∀ x ∈ A v, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
          ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a := fun x hx => (mem_filter.mp hx).2
      have hdisSL : Disjoint S L := disjoint_left.mpr fun w hwC hwL => by
        obtain ⟨z, hzv, hzw⟩ := hCtri v w ((C.mem_neighborFinset v w).mp hwC)
        exact (mem_filter.mp hwL).2.2 ⟨z, hCG hzv, hCG hzw⟩
      have hLA : L ⊆ A v := by
        intro w hw
        have hlw := (mem_filter.mp hw).2
        have hnw : ∀ u ∈ S, ¬ G.Adj w u := fun u hu hwu =>
          hlw.2 ⟨u, (hSv u hu).symm, hwu.symm⟩
        refine mem_filter.mpr ⟨mem_compl.mpr ?_, fun a ha _ _ _ _ => (hnw a ha.1 ha.2).elim,
          fun a ha hwa => (hnw a ha hwa).elim⟩
        intro hmem
        rcases mem_insert.mp hmem with rfl | hS
        · exact G.irrefl hlw.1
        · exact (disjoint_left.mp hdisSL hS) hw
      have hpartCap : ∀ u ∈ S, ((A v).filter (G.Adj u)).card ≤ 10 := by
        intro u hu
        have huvC : C.Adj v u := (C.mem_neighborFinset v u).mp hu
        obtain ⟨w, hwu, hwv⟩ := hCtri u v huvC.symm
        have hwS : w ∈ S := (C.mem_neighborFinset v w).mpr hwv.symm
        have hvw : v ≠ w := hwv.ne.symm
        have hvA : v ∉ (A v).filter (G.Adj u) := fun h =>
          (mem_compl.mp (mem_filter.mp (mem_filter.mp h).1).1) (mem_insert_self v S)
        have hwA : w ∉ (A v).filter (G.Adj u) := fun h =>
          (mem_compl.mp (mem_filter.mp (mem_filter.mp h).1).1) (mem_insert_of_mem hwS)
        have hsub : insert v (insert w ((A v).filter (G.Adj u))) ⊆ G.neighborFinset u := by
          intro x hx
          apply (G.mem_neighborFinset u x).mpr
          rcases mem_insert.mp hx with rfl | hx
          · exact hCG huvC.symm
          · rcases mem_insert.mp hx with rfl | hx
            · exact hCG hwu.symm
            · exact (mem_filter.mp hx).2
        have hle := card_le_card hsub
        rw [card_insert_of_notMem (by simp [hvw, hvA]), card_insert_of_notMem hwA,
          G.card_neighborFinset_eq_degree] at hle
        have := hdeg12 u
        omega
      have hpc := Erdos151.Pack_FullNeighborhood_Threshold13Support_partition_compatible_U34_cap10 G hG v S (A v) hSv hdis hsafe hpartCap
      have hScard : S.card = C.degree v := C.card_neighborFinset_eq_degree v
      have hcases : C.degree v = 8 ∨ C.degree v = 9 ∨ C.degree v = 10 ∨ C.degree v = 11 ∨ C.degree v = 12 := by omega
      rcases hcases with h8 | h9 | h10 | h11 | h12
      · simp only [Uval, h8, ↓reduceIte]
        by_contra! hgt
        obtain ⟨U, hUf, hUc⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_partition_compatible_U5_32 G hG v S (A v) hSv hdis hsafe hpartCap hgt
        have := hno13 U hUf
        omega
      · simp only [Uval, h9, show (9 : ℕ) ≠ 8 by omega, ↓reduceIte]
        by_contra! hgt
        obtain ⟨U, hUf, hUc⟩ := hpc.2 hgt
        have := hno13 U hUf
        omega
      · simp only [Uval, h10, show (10 : ℕ) ≠ 8 by omega, show (10 : ℕ) ≠ 9 by omega, ↓reduceIte]
        by_contra! hgt
        obtain ⟨U, hUf, hUc⟩ := hpc.1 hgt
        have := hno13 U hUf
        omega
      · simp only [Uval, h11, show (11 : ℕ) ≠ 8 by omega, show (11 : ℕ) ≠ 9 by omega,
          show (11 : ℕ) ≠ 10 by omega, ↓reduceIte]
        by_contra! hgt
        obtain ⟨U, hUf, hUc⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_extend_two_of_gt_four G hG v S (A v) hSv hdis hsafe hgt
        have := hno13 U hUf
        omega
      · simp only [Uval, h12, show (12 : ℕ) ≠ 8 by omega, show (12 : ℕ) ≠ 9 by omega,
          show (12 : ℕ) ≠ 10 by omega, show (12 : ℕ) ≠ 11 by omega, ↓reduceIte]
        by_contra! hgt
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (A v).card)
        have hIi : G.IsIndepSet (({x} : Finset (Fin n)) : Set (Fin n)) := by
          rw [← SimpleGraph.isClique_compl, coe_singleton]
          exact SimpleGraph.isClique_singleton x
        have hUfree := Erdos151.Pack_FullNeighborhood_Threshold13Support_compatible_union_free G hG v S {x} hSv (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_indep hIi)
          (fun y hy => by rw [mem_singleton.mp hy]; exact hsafe x hx)
          (fun y hy z hz hyz => (hIi hy hz hyz.ne hyz).elim)
        have hle := hno13 (S ∪ {x}) hUfree
        rw [card_union_of_disjoint (hdis.mono_right (singleton_subset_iff.mpr hx)), card_singleton, hScard, h12] at hle
        omega
    have havg := Erdos151.Pack_FullNeighborhood_Threshold13Support_core_averaged_outsider_with_slack G C hCG hCdens Vc rfl loneDeg (fun _ => rfl) A (fun _ => rfl)
    have hsumU : (∑ v ∈ Vc, 2 * (A v).card) ≤
        ∑ v ∈ Vc, ((∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) + Uval (C.degree v)) :=
      sum_le_sum hUbound
    have hpoint (v : Fin n) (hv : v ∈ Vc) :
        Uval (C.degree v) + 2 + C.degree v * (G.degree v + loneDeg v) ≤
          2 * n + 2 * C.degree v := by
      have hc8 := hCdeg v (mem_filter.mp hv).2
      have hg11 := hnofull v (mem_filter.mp hv).2
      have hcl := hcl_le_g v
      have hcases : C.degree v = 8 ∨ C.degree v = 9 ∨ C.degree v = 10 ∨ C.degree v = 11 := by omega
      rcases hcases with h8 | h9 | h10 | h11
      · simp only [Uval, h8, ↓reduceIte]; omega
      · simp only [Uval, h9, show (9 : ℕ) ≠ 8 by omega, ↓reduceIte]; omega
      · simp only [Uval, h10, show (10 : ℕ) ≠ 8 by omega, show (10 : ℕ) ≠ 9 by omega, ↓reduceIte]; omega
      · simp only [Uval, h11, show (11 : ℕ) ≠ 8 by omega, show (11 : ℕ) ≠ 9 by omega,
          show (11 : ℕ) ≠ 10 by omega, ↓reduceIte]; omega
    intro v
    by_contra! hv8
    have hv : v ∈ Vc := mem_filter.mpr ⟨mem_univ _, by omega⟩
    have hg11 := hnofull v (by omega)
    have hcl := hcl_le_g v
    have hstrict : Uval (C.degree v) + 2 + C.degree v * (G.degree v + loneDeg v) <
        2 * n + 2 * C.degree v := by
      have hcases : C.degree v = 9 ∨ C.degree v = 10 ∨ C.degree v = 11 := by omega
      rcases hcases with h9 | h10 | h11
      · simp only [Uval, h9, show (9 : ℕ) ≠ 8 by omega, ↓reduceIte]; omega
      · simp only [Uval, h10, show (10 : ℕ) ≠ 8 by omega, show (10 : ℕ) ≠ 9 by omega, ↓reduceIte]; omega
      · simp only [Uval, h11, show (11 : ℕ) ≠ 8 by omega, show (11 : ℕ) ≠ 9 by omega,
          show (11 : ℕ) ≠ 10 by omega, ↓reduceIte]; omega
    have hs := Finset.sum_lt_sum hpoint ⟨v, hv, hstrict⟩
    simp only [sum_add_distrib] at havg hsumU hs
    omega

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_local_weight_numeric65 :
  ∀ (tri r total minimum : ℕ)
      (hr : r ≤ 4) (htri : tri + r ≤ 12)
      (hhigh : total + 2*(8-r) ≤ 2*tri)
      (hlow : minimum ≤ r.choose 2) (hdouble : 2*minimum ≤ total)
      (hzero : r = 0 → total = 0)
      (hone : r = 1 → total ≤ 4)
      (htwo : r = 2 → 0 < minimum → total ≤ 7),
  2*tri + total + 2*minimum ≤ 24 + 3*r ∧
    (2*tri + total + 2*minimum = 24 + 3*r → r = 0 ∧ tri = 12) := by
  have helper (tri r total minimum : ℕ)
      (hr : r ≤ 4) (htri : tri + r ≤ 12)
      (hhigh : total + 2*(8-r) ≤ 2*tri)
      (hlow : minimum ≤ r.choose 2) (hdouble : 2*minimum ≤ total)
      (hzero : r = 0 → total = 0)
      (hone : r = 1 → total ≤ 4)
      (htwo : r = 2 → 0 < minimum → total ≤ 7) :
      2*tri + total + 2*minimum ≤ 24 + 3*r ∧
        (2*tri + total + 2*minimum = 24 + 3*r → r = 0 ∧ tri = 12) := by
    interval_cases r
    · norm_num at *
      omega
    · norm_num at *
      omega
    · norm_num at *
      by_cases hm : minimum = 0
      · omega
      · have ht := htwo (by omega)
        omega
    · norm_num at *
      omega
    · norm_num at *
      omega

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_triangles_through_edge_card :
  ∀ {n : ℕ} (C : SimpleGraph (Fin n))
      (a b : Fin n) (hab : C.Adj a b),
  (((C.cliqueFinset 3).filter (fun t => a ∈ t)).filter (fun t => b ∈ t)).card =
    ((C.neighborFinset a).filter (C.Adj b)).card := by
  have helper {n : ℕ} (C : SimpleGraph (Fin n))
      (a b : Fin n) (hab : C.Adj a b) :
      (((C.cliqueFinset 3).filter (fun t => a ∈ t)).filter (fun t => b ∈ t)).card =
        ((C.neighborFinset a).filter (C.Adj b)).card := by
    classical
    symm
    apply Finset.card_bij (fun z _ => ({a,b,z} : Finset (Fin n)))
    · intro z hz
      obtain ⟨hza, hzb⟩ := mem_filter.mp hz
      have haz := (C.mem_neighborFinset a z).mp hza
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr
        (C.is3Clique_triple_iff.mpr ⟨hab,haz,hzb⟩), by simp⟩, by simp⟩
    · intro x hx y hy hxy
      have hxa := ((C.mem_neighborFinset a x).mp (mem_filter.mp hx).1).ne.symm
      have hxb := (mem_filter.mp hx).2.ne.symm
      have hmem : x ∈ ({a,b,y} : Finset (Fin n)) := hxy ▸ (by simp)
      simpa [hxa,hxb] using hmem
    · intro t ht
      obtain ⟨hta,hbt⟩ := mem_filter.mp ht
      obtain ⟨htC,hat⟩ := mem_filter.mp hta
      have hcl := C.mem_cliqueFinset_iff.mp htC
      have hn : ¬ t ⊆ {a,b} := by
        intro hs
        have hc := card_le_card hs
        rw [hcl.2, card_pair hab.ne] at hc
        omega
      obtain ⟨z,hzt,hz⟩ := not_subset.mp hn
      have hza : z ≠ a := by intro h; apply hz; simp [h]
      have hzb : z ≠ b := by intro h; apply hz; simp [h]
      have haz := hcl.1 hat hzt hza.symm
      have hbz := hcl.1 hbt hzt hzb.symm
      refine ⟨z, mem_filter.mpr ⟨(C.mem_neighborFinset a z).mpr haz,hbz⟩, ?_⟩
      apply eq_of_subset_of_card_le
      · intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hcl.2]
        exact (C.is3Clique_triple_iff.mpr ⟨hab,haz,hbz⟩).2.ge

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_outside_incidence_identity :
  ∀ {n : ℕ} (C : SimpleGraph (Fin n))
      (A : Finset (Fin n)) (a : Fin n) (ha : a ∈ A),
  (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), (t.filter (· ∉ A)).card) =
    ∑ u ∈ (C.neighborFinset a).filter (· ∉ A),
      ((C.neighborFinset a).filter (C.Adj u)).card := by
  have helper {n : ℕ} (C : SimpleGraph (Fin n))
      (A : Finset (Fin n)) (a : Fin n) (ha : a ∈ A) :
      (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), (t.filter (· ∉ A)).card) =
        ∑ u ∈ (C.neighborFinset a).filter (· ∉ A),
          ((C.neighborFinset a).filter (C.Adj u)).card := by
    classical
    let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
    let B := (C.neighborFinset a).filter (· ∉ A)
    have heq (t : Finset (Fin n)) (ht : t ∈ T) :
        t.filter (· ∉ A) = B.filter (fun u => u ∈ t) := by
      obtain ⟨htC,hat⟩ := mem_filter.mp ht
      have hcl := (C.mem_cliqueFinset_iff.mp htC).1
      ext u
      simp only [B,mem_filter,C.mem_neighborFinset]
      constructor
      · intro ⟨hut,huA⟩
        exact ⟨⟨hcl hat hut (fun he => huA (he ▸ ha)),huA⟩,hut⟩
      · exact fun h => ⟨h.2,h.1.2⟩
    change (∑ t ∈ T, (t.filter (· ∉ A)).card) = _
    rw [sum_congr rfl (fun t ht => congrArg Finset.card (heq t ht))]
    have hdbl : (∑ u ∈ B, (T.filter (fun t => u ∈ t)).card) =
        ∑ t ∈ T, (B.filter (fun u => u ∈ t)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (u : Fin n) (t : Finset (Fin n)) => u ∈ t)
    rw [← hdbl]
    apply sum_congr rfl
    intro u hu
    exact Erdos151.Pack_Clique151Rank_triangles_through_edge_card C a u ((C.mem_neighborFinset a u).mp (mem_filter.mp hu).1)

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_local_weight_bound65 :
  let h_Clique151Rank_triangleWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
    2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)

  ∀ {n : ℕ} (C : SimpleGraph (Fin n))
      (A : Finset (Fin n)) (a : Fin n) (ha : a ∈ A) (hc : C.degree a = 8)
      (htri : ∀ u, C.Adj a u → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w u ∧ C.Adj z a ∧ C.Adj z u)
      (hprofile : ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card +
        ((C.neighborFinset a).filter (· ∉ A)).card ≤ 12)
      (hmax : ∀ u ∈ C.neighborFinset a, ((C.neighborFinset a).filter (C.Adj u)).card ≤ 4)
      (hpairs : ∀ u ∈ C.neighborFinset a, ∀ v ∈ C.neighborFinset a, C.Adj u v →
        ((C.neighborFinset a).filter (C.Adj u)).card +
          ((C.neighborFinset a).filter (C.Adj v)).card ≤ 7),
  (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), h_Clique151Rank_triangleWeight A t) ≤
      24 + 3*((C.neighborFinset a).filter (· ∉ A)).card ∧
  ((∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), h_Clique151Rank_triangleWeight A t) =
      24 + 3*((C.neighborFinset a).filter (· ∉ A)).card →
    ((C.neighborFinset a).filter (· ∉ A)).card = 0 ∧
      ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card = 12) := by
  let h_Clique151Rank_triangleWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
    2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)

  have helper {n : ℕ} (C : SimpleGraph (Fin n))
      (A : Finset (Fin n)) (a : Fin n) (ha : a ∈ A) (hc : C.degree a = 8)
      (htri : ∀ u, C.Adj a u → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w u ∧ C.Adj z a ∧ C.Adj z u)
      (hprofile : ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card +
        ((C.neighborFinset a).filter (· ∉ A)).card ≤ 12)
      (hmax : ∀ u ∈ C.neighborFinset a, ((C.neighborFinset a).filter (C.Adj u)).card ≤ 4)
      (hpairs : ∀ u ∈ C.neighborFinset a, ∀ v ∈ C.neighborFinset a, C.Adj u v →
        ((C.neighborFinset a).filter (C.Adj u)).card +
          ((C.neighborFinset a).filter (C.Adj v)).card ≤ 7) :
      (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), h_Clique151Rank_triangleWeight A t) ≤
          24 + 3*((C.neighborFinset a).filter (· ∉ A)).card ∧
      ((∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), h_Clique151Rank_triangleWeight A t) =
          24 + 3*((C.neighborFinset a).filter (· ∉ A)).card →
        ((C.neighborFinset a).filter (· ∉ A)).card = 0 ∧
          ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card = 12) := by
    classical
    let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
    let B := (C.neighborFinset a).filter (· ∉ A)
    let total := ∑ t ∈ T, (t.filter (· ∉ A)).card
    let minimum := (T.filter (fun t => (t.filter (· ∉ A)).card = 2)).card
    have htotal : total = ∑ u ∈ B, ((C.neighborFinset a).filter (C.Adj u)).card :=
      Erdos151.Pack_Clique151Rank_outside_incidence_identity C A a ha
    have hhigh := Erdos151.Pack_Clique151Rank_high_spokes_bound C A a ha hc htri
    have hlow := Erdos151.Pack_Clique151Rank_local_low_pairs C A a ha
    have hTmin : 8 ≤ T.card := by
      have h := Erdos151.Pack_Clique151Rank_high_spokes_bound C univ a (mem_univ _) hc htri
      simp only [mem_univ,not_true_eq_false,filter_false,card_empty,sum_const_zero,
        Nat.sub_zero,Nat.reduceMul,zero_add] at h
      change 16 ≤ 2*T.card at h
      omega
    have hr : B.card ≤ 4 := by change T.card + B.card ≤ 12 at hprofile; omega
    have hdouble : 2*minimum ≤ total := by
      have hp (t : Finset (Fin n)) (ht : t ∈ T) :
          (if (t.filter (· ∉ A)).card = 2 then 2 else 0) ≤ (t.filter (· ∉ A)).card := by
        split_ifs <;> omega
      have hs := sum_le_sum hp
      rw [←sum_filter] at hs
      simpa [minimum,total,Nat.mul_comm] using hs
    have hzero : B.card = 0 → total = 0 := by
      intro h
      rw [htotal,card_eq_zero.mp h]
      simp
    have hone : B.card = 1 → total ≤ 4 := by
      intro h
      rw [htotal]
      have hs := sum_le_sum (fun u (hu : u ∈ B) => hmax u (mem_filter.mp hu).1)
      simpa [h] using hs
    have htwo : B.card = 2 → 0 < minimum → total ≤ 7 := by
      intro hb hm
      obtain ⟨u,v,huv,hB⟩ := card_eq_two.mp hb
      have huB : u ∈ B := by rw [hB]; simp
      have hvB : v ∈ B := by rw [hB]; simp
      obtain ⟨t,ht⟩ := card_pos.mp hm
      obtain ⟨htT,ht2⟩ := mem_filter.mp ht
      obtain ⟨htC,hat⟩ := mem_filter.mp htT
      have cl := (C.mem_cliqueFinset_iff.mp htC).1
      have hsub : t.filter (· ∉ A) ⊆ B := by
        intro x hx
        obtain ⟨hxt,hxA⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨(C.mem_neighborFinset a x).mpr
          (cl hat hxt (fun he => hxA (he ▸ ha))),hxA⟩
      have heq : t.filter (· ∉ A) = B := eq_of_subset_of_card_le hsub (by omega)
      have hut : u ∈ t := (mem_filter.mp (heq.symm ▸ huB)).1
      have hvt : v ∈ t := (mem_filter.mp (heq.symm ▸ hvB)).1
      have hp := hpairs u (mem_filter.mp huB).1 v (mem_filter.mp hvB).1 (cl hut hvt huv)
      rw [htotal,hB,sum_pair huv]
      exact hp
    have hnum := Erdos151.Pack_Clique151Rank_local_weight_numeric65 T.card B.card total minimum hr hprofile hhigh hlow
      hdouble hzero hone htwo
    have hw := Erdos151.Pack_Clique151Rank_local_weight_sum A T
    change (∑ t ∈ T, h_Clique151Rank_triangleWeight A t) = 2*T.card+total+2*minimum at hw
    change (∑ t ∈ T, h_Clique151Rank_triangleWeight A t) ≤ 24+3*B.card ∧
      ((∑ t ∈ T, h_Clique151Rank_triangleWeight A t) = 24+3*B.card → B.card=0 ∧ T.card=12)
    rw [hw]
    exact hnum

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_closed_core_conflict_of_degree8_coloring :
  let h_OMA_TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

  ∀ (hD8 : ∀ (m : ℕ) (Q : SimpleGraph (Fin m)), Q.CliqueFree 4 →
        (∀ v, Q.degree v ≤ 8) → h_OMA_TriangleEdgeColorable Q)
      {n : ℕ} (C : SimpleGraph (Fin n)) (hC : C.CliqueFree 4)
      (hbad : ¬ h_OMA_TriangleEdgeColorable C)
      (hdel : ∀ e ∈ C.edgeSet, h_OMA_TriangleEdgeColorable (C.deleteEdges {e}))
      (A : Finset (Fin n)) (hne : ∃ a ∈ A, 0 < C.degree a)
      (hdeg : ∀ a ∈ A, C.degree a ≤ 8)
      (hclosed : ∀ a ∈ A, ∀ b, C.Adj a b → b ∈ A),
  False := by
  let h_OMA_TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

  have helper
      (hD8 : ∀ (m : ℕ) (Q : SimpleGraph (Fin m)), Q.CliqueFree 4 →
        (∀ v, Q.degree v ≤ 8) → h_OMA_TriangleEdgeColorable Q)
      {n : ℕ} (C : SimpleGraph (Fin n)) (hC : C.CliqueFree 4)
      (hbad : ¬ h_OMA_TriangleEdgeColorable C)
      (hdel : ∀ e ∈ C.edgeSet, h_OMA_TriangleEdgeColorable (C.deleteEdges {e}))
      (A : Finset (Fin n)) (hne : ∃ a ∈ A, 0 < C.degree a)
      (hdeg : ∀ a ∈ A, C.degree a ≤ 8)
      (hclosed : ∀ a ∈ A, ∀ b, C.Adj a b → b ∈ A) : False := by
    classical
    let Q : SimpleGraph (Fin n) := {
      Adj := fun a b => C.Adj a b ∧ a ∈ A ∧ b ∈ A
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
      loopless := ⟨fun _ h => C.irrefl h.1⟩ }
    letI : DecidableRel Q.Adj := fun _ _ => Classical.propDecidable _
    have hQC : Q ≤ C := fun _ _ h => h.1
    have hQ4 : Q.CliqueFree 4 := hC.anti hQC
    have hQdeg (a : Fin n) : Q.degree a ≤ 8 := by
      by_cases ha : a ∈ A
      · exact (Q.degree_le_of_le (v := a) hQC).trans (hdeg a ha)
      · have hemp : Q.neighborFinset a = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro b hb
          exact ha ((Q.mem_neighborFinset a b).mp hb).2.1
        rw [← Q.card_neighborFinset_eq_degree, hemp]
        simp
    obtain ⟨cq,hcq⟩ := hD8 n Q hQ4 hQdeg
    obtain ⟨a,ha,hapos⟩ := hne
    obtain ⟨b,hab⟩ := (C.degree_pos_iff_exists_adj a).mp hapos
    obtain ⟨cd,hcd⟩ := hdel s(a,b) hab
    let d (e : Sym2 (Fin n)) := if ∃ u ∈ A, u ∈ e then cq e else cd e
    apply hbad
    refine ⟨d, fun t ht => ?_⟩
    by_cases htA : ∃ u ∈ A, u ∈ t
    · obtain ⟨u,huA,hut⟩ := htA
      have htSub : t ⊆ A := by
        intro x hx
        by_cases hux : u = x
        · exact hux ▸ huA
        · exact hclosed u huA x (ht.1 hut hx hux)
      have htQ : Q.IsNClique 3 t :=
        ⟨fun x hx y hy hxy => ⟨ht.1 hx hy hxy,htSub hx,htSub hy⟩,ht.2⟩
      have hdeq (x y : Fin n) (hx : x ∈ t) : d s(x,y) = cq s(x,y) := by
        have he : ∃ u ∈ A, u ∈ s(x,y) := ⟨x,htSub hx,Sym2.mem_iff.mpr (Or.inl rfl)⟩
        exact if_pos he
      obtain ⟨⟨x,hx,y,hy,hxy,htrue⟩,⟨z,hz,w,hw,hzw,hfalse⟩⟩ := hcq t htQ
      exact ⟨⟨x,hx,y,hy,hxy,by rw [hdeq x y hx]; exact htrue⟩,
        ⟨z,hz,w,hw,hzw,by rw [hdeq z w hz]; exact hfalse⟩⟩
    · have hdiff {x y : Fin n} (hx : x ∈ t) (hy : y ∈ t) : s(x,y) ≠ s(a,b) := by
        intro he
        rcases Sym2.eq_iff.mp he with h | h
        · exact htA ⟨a,ha,h.1 ▸ hx⟩
        · exact htA ⟨a,ha,h.2 ▸ hy⟩
      have htD : (C.deleteEdges {s(a,b)}).IsNClique 3 t := by
        refine ⟨fun x hx y hy hxy => SimpleGraph.deleteEdges_adj.mpr ⟨ht.1 hx hy hxy,?_⟩,ht.2⟩
        exact hdiff hx hy
      have hdeq (x y : Fin n) (hx : x ∈ t) (hy : y ∈ t) : d s(x,y) = cd s(x,y) := by
        have he : ¬ ∃ u ∈ A, u ∈ s(x,y) := by
          rintro ⟨u,huA,he⟩
          rcases Sym2.mem_iff.mp he with h | h
          · exact htA ⟨u,huA,h.symm ▸ hx⟩
          · exact htA ⟨u,huA,h.symm ▸ hy⟩
        exact if_neg he
      obtain ⟨⟨x,hx,y,hy,hxy,htrue⟩,⟨z,hz,w,hw,hzw,hfalse⟩⟩ := hcd t htD
      exact ⟨⟨x,hx,y,hy,hxy,by rw [hdeq x y hx hy]; exact htrue⟩,
        ⟨z,hz,w,hw,hzw,by rw [hdeq z w hz hw]; exact hfalse⟩⟩

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_DegreeEight_nearBipartite_adapted :
  let h_DegreeEight_NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)

  ∀ {V : Type} (L : SimpleGraph V)
      (h : h_DegreeEight_NearBipartite L) (c : V → V → Bool) (hc : ∀ x y, c x y = c y x),
  ∃ d : V → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y) := by
  let h_DegreeEight_NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)

  have helper {V : Type} (L : SimpleGraph V)
      (h : h_DegreeEight_NearBipartite L) (c : V → V → Bool) (hc : ∀ x y, c x y = c y x) :
      ∃ d : V → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y) := by
    obtain ⟨side,a,b,hs⟩ := h
    let d (x : V) := if side x = side a then !(c a b) else c a b
    refine ⟨d, ?_⟩
    intro x y hxy ⟨hx,hy⟩
    have hinj (i j r k : Bool) :
        (if i = r then !k else k) = (if j = r then !k else k) → i = j := by
      cases i <;> cases j <;> cases r <;> cases k <;> decide
    have he := hinj (side x) (side y) (side a) (c a b) (hx.trans hy.symm)
    have flip (k : Bool) : (!k) ≠ k := by cases k <;> decide
    rcases hs x y hxy he with ⟨hxa,hyb⟩ | ⟨hxb,hya⟩
    · have hx' := hx
      rw [show d x = !(c a b) by simp [d, hxa]] at hx'
      rw [hxa,hyb] at hx'
      exact flip _ hx'
    · have hy' := hy
      rw [show d y = !(c a b) by simp [d, hya]] at hy'
      rw [hxb,hya,hc b a] at hy'
      exact flip _ hy'

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_DegreeEight_triangle_false :
  ∀ {V : Type} (L : SimpleGraph V) (hL : L.CliqueFree 3)
      {a b c : V} (hab : L.Adj a b) (hbc : L.Adj b c) (hac : L.Adj a c),
  False := by
  have helper {V : Type} (L : SimpleGraph V) (hL : L.CliqueFree 3)
      {a b c : V} (hab : L.Adj a b) (hbc : L.Adj b c) (hac : L.Adj a c) : False := by
    classical
    apply hL {a,b,c}
    rw [is3Clique_triple_iff]
    exact ⟨hab, hac, hbc⟩

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_DegreeEight_nearBipartite_of_two_nonneighbors :
  let h_DegreeEight_NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)

  ∀ {V : Type} [Fintype V]
      (L : SimpleGraph V) (hL : L.CliqueFree 3) (v : V)
      (hsmall : (insert v (L.neighborFinset v))ᶜ.card ≤ 2),
  h_DegreeEight_NearBipartite L := by
  let h_DegreeEight_NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)

  have helper {V : Type} [Fintype V]
      (L : SimpleGraph V) (hL : L.CliqueFree 3) (v : V)
      (hsmall : (insert v (L.neighborFinset v))ᶜ.card ≤ 2) : h_DegreeEight_NearBipartite L := by
    classical
    let T := (insert v (L.neighborFinset v))ᶜ
    let side (z : V) : Bool := decide (L.Adj v z)
    have internal (x y : V) (hxy : L.Adj x y) (hs : side x = side y) :
        x ∈ T ∧ y ∈ T := by
      have he : L.Adj v x ↔ L.Adj v y := by
        simpa [side] using congrArg (fun b : Bool => b = true) hs
      have hnx : ¬ L.Adj v x := fun h => Erdos151.Pack_DegreeEight_triangle_false L hL h hxy (he.mp h)
      have hny : ¬ L.Adj v y := fun h => hnx (he.mpr h)
      have hxv : x ≠ v := fun h => hny (h ▸ hxy)
      have hyv : y ≠ v := fun h => hnx (by simpa [h] using hxy.symm)
      simpa [T, mem_compl, mem_insert, mem_neighborFinset, not_or] using
        And.intro (And.intro hxv hnx) (And.intro hyv hny)
    by_cases hex : ∃ a ∈ T, ∃ b ∈ T, L.Adj a b
    · obtain ⟨a,ha,b,hb,hab⟩ := hex
      have heq : ({a,b} : Finset V) = T := by
        apply eq_of_subset_of_card_le
        · simp only [insert_subset_iff, singleton_subset_iff]
          exact ⟨ha,hb⟩
        · calc T.card ≤ 2 := hsmall
               _ = ({a,b} : Finset V).card := by simp [hab.ne]
      refine ⟨side,a,b,?_⟩
      intro x y hxy hs
      obtain ⟨hx,hy⟩ := internal x y hxy hs
      rw [← heq] at hx hy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (L.irrefl hxy).elim
      · exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      · exact (L.irrefl hxy).elim
    · refine ⟨side,v,v,?_⟩
      intro x y hxy hs
      obtain ⟨hx,hy⟩ := internal x y hxy hs
      exact False.elim (hex ⟨x,hx,y,hy,hxy⟩)

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_DegreeEight_max_degree_four :
  let h_DegreeEight_NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)

  ∀ {V : Type} [Fintype V] (hV : Fintype.card V = 8)
      (L : SimpleGraph V) (hL : L.CliqueFree 3) (hbad : ¬ h_DegreeEight_NearBipartite L)
      (v : V),
  L.degree v ≤ 4 := by
  let h_DegreeEight_NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)

  have helper {V : Type} [Fintype V] (hV : Fintype.card V = 8)
      (L : SimpleGraph V) (hL : L.CliqueFree 3) (hbad : ¬ h_DegreeEight_NearBipartite L)
      (v : V) : L.degree v ≤ 4 := by
    classical
    by_contra! hd
    apply hbad
    apply Erdos151.Pack_DegreeEight_nearBipartite_of_two_nonneighbors L hL v
    rw [card_compl, card_insert_of_notMem (L.notMem_neighborFinset_self v),
      card_neighborFinset_eq_degree, hV]
    omega

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_DegreeEight_nearBipartite_of_adjacent_degree_four :
  let h_DegreeEight_NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)

  ∀ {V : Type} [Fintype V]
      (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
      (x y : V) (hxy : L.Adj x y) (hx : L.degree x = 4) (hy : L.degree y = 4),
  h_DegreeEight_NearBipartite L := by
  let h_DegreeEight_NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)

  have helper {V : Type} [Fintype V]
      (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
      (x y : V) (hxy : L.Adj x y) (hx : L.degree x = 4) (hy : L.degree y = 4) :
      h_DegreeEight_NearBipartite L := by
    classical
    have hdis : Disjoint (L.neighborFinset x) (L.neighborFinset y) := by
      rw [Finset.disjoint_left]
      intro z hzx hzy
      exact Erdos151.Pack_DegreeEight_triangle_false L hL hxy ((L.mem_neighborFinset y z).mp hzy)
        ((L.mem_neighborFinset x z).mp hzx)
    have hcover : L.neighborFinset x ∪ L.neighborFinset y = univ := by
      apply Finset.eq_univ_of_card
      rw [card_union_of_disjoint hdis, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree, hx,hy,hV]
    have cover (z : V) : L.Adj x z ∨ L.Adj y z := by
      have hz : z ∈ L.neighborFinset x ∪ L.neighborFinset y := by rw [hcover]; exact mem_univ z
      simpa only [mem_union, mem_neighborFinset] using hz
    refine ⟨fun z => decide (L.Adj x z), x,x, ?_⟩
    intro a b hab hs
    have he : L.Adj x a ↔ L.Adj x b := by
      simpa using congrArg (fun q : Bool => q = true) hs
    by_cases hxa : L.Adj x a
    · exact (Erdos151.Pack_DegreeEight_triangle_false L hL hxa hab (he.mp hxa)).elim
    · have hxb : ¬ L.Adj x b := fun h => hxa (he.mpr h)
      exact (Erdos151.Pack_DegreeEight_triangle_false L hL ((cover a).resolve_left hxa) hab
        ((cover b).resolve_left hxb)).elim

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_DegreeEight_not_adjacent_degree_four :
  let h_DegreeEight_NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)

  ∀ {V : Type} [Fintype V]
      (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
      (hbad : ¬ h_DegreeEight_NearBipartite L) (x y : V)
      (hx : L.degree x = 4) (hy : L.degree y = 4),
  ¬ L.Adj x y := by
  let h_DegreeEight_NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)

  have helper {V : Type} [Fintype V]
      (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
      (hbad : ¬ h_DegreeEight_NearBipartite L) (x y : V)
      (hx : L.degree x = 4) (hy : L.degree y = 4) : ¬ L.Adj x y :=
    fun hxy => hbad (Erdos151.Pack_DegreeEight_nearBipartite_of_adjacent_degree_four hV L hL x y hxy hx hy)

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_DegreeEight_core_link_not_near :
  let h_OMA_TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

  let h_DegreeEight_NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)

  ∀ {n : ℕ} (C : SimpleGraph (Fin n))
      (hbad : ¬ h_OMA_TriangleEdgeColorable C)
      (hdel : ∀ e ∈ C.edgeSet, h_OMA_TriangleEdgeColorable (C.deleteEdges {e}))
      (v : Fin n) (hv : 0 < C.degree v),
  ¬ h_DegreeEight_NearBipartite (C.induce (C.neighborSet v)) := by
  let h_FullNeighborhood_Good {n : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
    ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false

  let h_OMA_TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

  let h_DegreeEight_NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)

  have helper {n : ℕ} (C : SimpleGraph (Fin n))
      (hbad : ¬ h_OMA_TriangleEdgeColorable C)
      (hdel : ∀ e ∈ C.edgeSet, h_OMA_TriangleEdgeColorable (C.deleteEdges {e}))
      (v : Fin n) (hv : 0 < C.degree v) :
      ¬ h_DegreeEight_NearBipartite (C.induce (C.neighborSet v)) := by
    classical
    intro hnear
    obtain ⟨u0,hu0⟩ := (C.degree_pos_iff_exists_adj v).mp hv
    obtain ⟨c,hc0⟩ := hdel s(v,u0) hu0
    have hc : h_FullNeighborhood_Good (C.deleteIncidenceSet v) c := by
      intro t ht
      apply hc0 t
      refine ⟨?_,ht.2⟩
      intro a ha b hb hab
      have h := SimpleGraph.deleteIncidenceSet_adj.mp (ht.1 ha hb hab)
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨h.1, ?_⟩
      simp only [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact h.2.1 rfl
      · exact h.2.2 rfl
    let N := C.neighborFinset v
    let L := C.induce (C.neighborSet v)
    let colEdge (i j : C.neighborSet v) : Bool := c s(i.val,j.val)
    have hsym : ∀ i j, colEdge i j = colEdge j i := fun i j => by
      simp [colEdge,Sym2.eq_swap]
    obtain ⟨d,hd⟩ := Erdos151.Pack_DegreeEight_nearBipartite_adapted L hnear colEdge hsym
    let colOf (x : Fin n) : Bool := if hx : C.Adj v x then d ⟨x,hx⟩ else false
    let c' : Sym2 (Fin n) → Bool := Sym2.lift ⟨fun x y =>
      if x = v then colOf y else if y = v then colOf x else c s(x, y), by
      intro x y
      by_cases hx : x = v <;> by_cases hy : y = v
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy, Sym2.eq_swap]⟩
    apply hbad
    refine ⟨c', fun t ht => ?_⟩
    by_cases hvt : v ∈ t
    · have hcard : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, ht.2]
      obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hcard
      have hav_ne : a ≠ v := (mem_erase.mp (by rw [heq]; simp)).1
      have hbv_ne : b ≠ v := (mem_erase.mp (by rw [heq]; simp)).1
      have htab : t = {v, a, b} := by rw [← insert_erase hvt, heq]
      subst htab
      have hva : C.Adj v a := ht.1 (by simp) (by simp) hav_ne.symm
      have hvb : C.Adj v b := ht.1 (by simp) (by simp) hbv_ne.symm
      have hab' : C.Adj a b := ht.1 (by simp) (by simp) hab
      have haN : a ∈ N := (C.mem_neighborFinset v a).mpr hva
      have hbN : b ∈ N := (C.mem_neighborFinset v b).mpr hvb
      let i : C.neighborSet v := ⟨a,hva⟩
      let j : C.neighborSet v := ⟨b,hvb⟩
      have heqvi : i.val = a := rfl
      have heqvj : j.val = b := rfl
      have hLij : L.Adj i j := by change C.Adj i.val j.val; rw [heqvi, heqvj]; exact hab'
      have hnot := hd i j hLij
      have hcva : c' s(v, a) = d i := by simp [c', colOf, hva, i]
      have hcvb : c' s(v, b) = d j := by simp [c', colOf, hvb, j]
      have hcab : c' s(a, b) = colEdge i j := by
        simp [c', hav_ne, hbv_ne, colEdge, heqvi, heqvj]
      cases h1 : d i <;> cases h2 : d j <;> cases h3 : colEdge i j
      · exact (hnot ⟨by rw [h1, h3], by rw [h2, h3]⟩).elim
      · exact ⟨⟨a, by simp, b, by simp, hab, by rw [hcab, h3]⟩,
               ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
      · exact ⟨⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩,
               ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
      · exact ⟨⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩,
               ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
      · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
               ⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩⟩
      · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
               ⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩⟩
      · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
               ⟨a, by simp, b, by simp, hab, by rw [hcab, h3]⟩⟩
      · exact (hnot ⟨by rw [h1, h3], by rw [h2, h3]⟩).elim
    · have hsurv : (C.deleteIncidenceSet v).IsNClique 3 t := by
        refine ⟨?_, ht.2⟩
        intro a ha b hb hab
        exact SimpleGraph.deleteIncidenceSet_adj.mpr
          ⟨ht.1 ha hb hab, fun h => hvt (h ▸ ha), fun h => hvt (h ▸ hb)⟩
      obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨a', ha', b', hb', hab', hfalse⟩⟩ := hc t hsurv
      have hav : a ≠ v := fun h => hvt (h ▸ ha)
      have hbv : b ≠ v := fun h => hvt (h ▸ hb)
      have hav' : a' ≠ v := fun h => hvt (h ▸ ha')
      have hbv' : b' ≠ v := fun h => hvt (h ▸ hb')
      exact ⟨⟨a, ha, b, hb, hab, by simp [c', hav, hbv, htrue]⟩,
             ⟨a', ha', b', hb', hab', by simp [c', hav', hbv', hfalse]⟩⟩

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_DegreeEight_link_triangle_free :
  ∀ {V : Type} {C : SimpleGraph V} (hC : C.CliqueFree 4) (v : V),
  (C.induce (C.neighborSet v)).CliqueFree 3 := by
  have helper {V : Type} {C : SimpleGraph V} (hC : C.CliqueFree 4) (v : V) :
      (C.induce (C.neighborSet v)).CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,hab,hac,hbc,_⟩ := SimpleGraph.is3Clique_iff.mp ht
    exact Erdos151.Pack_FullNeighborhood_Threshold13Support_not_four_clique hC a.property b.property c.property hab hac hbc

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_DegreeEight_link_degree_eq_filter :
  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (v : Fin n)
      (u : C.neighborSet v),
  (C.induce (C.neighborSet v)).degree u = ((C.neighborFinset v).filter (C.Adj u.val)).card := by
  have helper {n : ℕ} (C : SimpleGraph (Fin n)) (v : Fin n)
      (u : C.neighborSet v) :
      (C.induce (C.neighborSet v)).degree u = ((C.neighborFinset v).filter (C.Adj u.val)).card := by
    let L := C.induce (C.neighborSet v)
    rw [← L.card_neighborFinset_eq_degree u]
    symm
    apply Finset.card_bij (fun x hx => (⟨x, (C.mem_neighborFinset v x).mp
      (mem_filter.mp hx).1⟩ : C.neighborSet v))
    · intro x hx
      exact (L.mem_neighborFinset u _).mpr (mem_filter.mp hx).2
    · intro x _ y _ h
      exact congrArg Subtype.val h
    · intro w hw
      exact ⟨w.val, mem_filter.mpr ⟨(C.mem_neighborFinset v w.val).mpr w.property,
        (L.mem_neighborFinset u w).mp hw⟩, Subtype.ext rfl⟩

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_weighted_rank_equality :
  let h_OMA_TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

  let h_Clique151Rank_triangleWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
    2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)

  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
      (hram : ¬ h_OMA_TriangleEdgeColorable C)
      (hdel : ∀ e ∈ C.edgeSet, h_OMA_TriangleEdgeColorable (C.deleteEdges {e}))
      (deg : ∀ a ∈ A, C.degree a = 8)
      (localBound : ∀ a ∈ A, (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), h_Clique151Rank_triangleWeight A t)
        ≤ 24+3*((C.neighborFinset a).filter (· ∉ A)).card),
  ∀ a ∈ A, (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), h_Clique151Rank_triangleWeight A t)
    = 24+3*((C.neighborFinset a).filter (· ∉ A)).card := by
  let h_OMA_TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

  let h_Clique151Rank_triangleWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
    2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)

  have helper {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
      (hram : ¬ h_OMA_TriangleEdgeColorable C)
      (hdel : ∀ e ∈ C.edgeSet, h_OMA_TriangleEdgeColorable (C.deleteEdges {e}))
      (deg : ∀ a ∈ A, C.degree a = 8)
      (localBound : ∀ a ∈ A, (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), h_Clique151Rank_triangleWeight A t)
        ≤ 24+3*((C.neighborFinset a).filter (· ∉ A)).card) :
      ∀ a ∈ A, (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), h_Clique151Rank_triangleWeight A t)
        = 24+3*((C.neighborFinset a).filter (· ∉ A)).card := by
    classical
    intro a ha
    by_contra hne
    have strict := lt_of_le_of_ne (localBound a ha) hne
    have L := Finset.sum_lt_sum localBound ⟨a, ha, strict⟩
    have ec := Erdos151.Pack_Clique151Rank_selected_edge_identity C A
    rw [sum_congr rfl deg] at ec
    rw [sum_add_distrib,Erdos151.Pack_Clique151Rank_global_weight_sum C A,←Finset.mul_sum,Erdos151.Pack_Clique151Rank_crossing_sum_identity C A] at L
    simp only [sum_const,Nat.nsmul_eq_mul] at L ec
    have rank := Erdos151.Pack_OMA_ramsey_core_incident_triangle_count C hram hdel A
    dsimp only at rank L ec
    omega

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_case_ge65_of_degree8_coloring :
  let h_OMA_TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

  ∀ (hD8 : ∀ (m : ℕ) (Q : SimpleGraph (Fin m)), Q.CliqueFree 4 →
        (∀ v, Q.degree v ≤ 8) → h_OMA_TriangleEdgeColorable Q)
      {n : ℕ} (hn : 65 ≤ n) (hHeq : Erdos151.H n = 13)
      (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
      (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 12),
  G.cliqueTransversalNumber ≤ n - 13 := by
  let h_OMA_TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

  let h_FullNeighborhood_Threshold13Support_H1 : Prop :=
    ∀ (k : ℕ) (L : SimpleGraph (Fin k)), k ≤ 7 → L.CliqueFree 3 →
      ∀ c : Fin k → Fin k → Bool, (∀ x y, c x y = c y x) →
        ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y)

  let h_DegreeEight_NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)

  have helper
      (hD8 : ∀ (m : ℕ) (Q : SimpleGraph (Fin m)), Q.CliqueFree 4 →
        (∀ v, Q.degree v ≤ 8) → h_OMA_TriangleEdgeColorable Q)
      {n : ℕ} (hn : 65 ≤ n) (hHeq : Erdos151.H n = 13)
      (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
      (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 12) :
      G.cliqueTransversalNumber ≤ n - 13 := by
    classical
    have hlink : h_FullNeighborhood_Threshold13Support_H1 := Erdos151.Pack_FullNeighborhood_Threshold13Support_certified_link7
    have hdeg12 : ∀ v : Fin n, G.degree v ≤ 12 := by
      intro v
      have hv := hdeg v
      rw [← SimpleGraph.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree] at hv
      exact hv
    by_cases hcol : ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)
    · obtain ⟨c, hc⟩ := hcol
      simpa [hHeq] using Erdos151.Pack_FullNeighborhood_Threshold13Support_bound_of_good_coloring G c hc
    by_cases hfree13 : ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ 13 ≤ U.card
    · obtain ⟨U, hUfree, hU13⟩ := hfree13
      exact Erdos151.Pack_FullNeighborhood_Threshold13Support_transversal_le_of_free G U hU13 hUfree
    have hno13 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12 := by
      intro U hUfree
      by_contra! hgt
      exact hfree13 ⟨U, hUfree, hgt⟩
    obtain ⟨C, hCG, ⟨u0, v0, huv0⟩, hCtri, hCtwo, hCdens, hCdeg, hCbad, hCdel⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_core_with_two_triangles hlink G hG hcol
    have hC4 : C.CliqueFree 4 := hG.anti hCG
    exfalso
    by_cases hnofull : ∀ v, 0 < C.degree v → G.degree v < 12
    · have hC8 := Erdos151.Pack_FullNeighborhood_Threshold13Support_nonfull_core_degree8 hn G C hG hCG hno13 hdeg12 hCtri hCdens hCdeg hnofull
      exact hCbad (hD8 n C hC4 hC8)
    push_neg at hnofull
    obtain ⟨v,hvpos,hvfull⟩ := hnofull
    have hv12 : G.degree v = 12 := by have := hdeg12 v; omega
    let B := univ.filter fun u : Fin n => 0 < C.degree u ∧ G.degree u = 12
    have hvB : v ∈ B := mem_filter.mpr ⟨mem_univ _,hvpos,hv12⟩
    have heq (a : Fin n) : (C.neighborFinset a).filter (· ∉ B) =
        (C.neighborFinset a).filter (fun u => G.degree u < 12) := by
      ext u
      simp only [mem_filter, B, mem_univ, true_and]
      constructor
      · rintro ⟨hu, hnB⟩
        have hpos := (C.degree_pos_iff_exists_adj u).mpr ⟨a, ((C.mem_neighborFinset a u).mp hu).symm⟩
        exact ⟨hu, Nat.lt_of_le_of_ne (hdeg12 u) fun h => hnB ⟨hpos,h⟩⟩
      · rintro ⟨hu,hlt⟩
        exact ⟨hu, fun h => (Nat.ne_of_lt hlt) h.2⟩
    have hprof (a : Fin n) (ha : a ∈ B) := Erdos151.Pack_FullNeighborhood_weak_core_profile65 hn G C hG hCG hno13
      hdeg12 hCdeg hCtwo a (mem_filter.mp ha).2.2 (mem_filter.mp ha).2.1
    have hC8 (a : Fin n) (ha : a ∈ B) : C.degree a = 8 := (hprof a ha).1
    have hnear (a : Fin n) (ha : a ∈ B) :
        ¬ h_DegreeEight_NearBipartite (C.induce (C.neighborSet a)) :=
      Erdos151.Pack_DegreeEight_core_link_not_near C hCbad hCdel a (mem_filter.mp ha).2.1
    have hmax (a : Fin n) (ha : a ∈ B) (u : Fin n) (hu : u ∈ C.neighborFinset a) :
        ((C.neighborFinset a).filter (C.Adj u)).card ≤ 4 := by
      let u' : C.neighborSet a := ⟨u,(C.mem_neighborFinset a u).mp hu⟩
      rw [← Erdos151.Pack_DegreeEight_link_degree_eq_filter C a u']
      exact Erdos151.Pack_DegreeEight_max_degree_four ((C.card_neighborSet_eq_degree a).trans (hC8 a ha))
        (C.induce (C.neighborSet a)) (Erdos151.Pack_DegreeEight_link_triangle_free hC4 a) (hnear a ha) u'
    have hpairs (a : Fin n) (ha : a ∈ B) (u : Fin n) (hu : u ∈ C.neighborFinset a)
        (w : Fin n) (hw : w ∈ C.neighborFinset a) (huw : C.Adj u w) :
        ((C.neighborFinset a).filter (C.Adj u)).card +
          ((C.neighborFinset a).filter (C.Adj w)).card ≤ 7 := by
      have hu4 := hmax a ha u hu
      have hw4 := hmax a ha w hw
      by_contra! hsum
      have hu4eq : ((C.neighborFinset a).filter (C.Adj u)).card = 4 := by omega
      have hw4eq : ((C.neighborFinset a).filter (C.Adj w)).card = 4 := by omega
      let u' : C.neighborSet a := ⟨u,(C.mem_neighborFinset a u).mp hu⟩
      let w' : C.neighborSet a := ⟨w,(C.mem_neighborFinset a w).mp hw⟩
      have hdu : (C.induce (C.neighborSet a)).degree u' = 4 :=
        (Erdos151.Pack_DegreeEight_link_degree_eq_filter C a u').trans hu4eq
      have hdw : (C.induce (C.neighborSet a)).degree w' = 4 :=
        (Erdos151.Pack_DegreeEight_link_degree_eq_filter C a w').trans hw4eq
      exact Erdos151.Pack_DegreeEight_not_adjacent_degree_four ((C.card_neighborSet_eq_degree a).trans (hC8 a ha))
        (C.induce (C.neighborSet a)) (Erdos151.Pack_DegreeEight_link_triangle_free hC4 a) (hnear a ha)
        u' w' hdu hdw huw
    have htriProfile (a : Fin n) (ha : a ∈ B) :
        ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card +
          ((C.neighborFinset a).filter (· ∉ B)).card ≤ 12 := by
      rw [heq]
      have h := (hprof a ha).2.1
      rw [Erdos151.Pack_FullNeighborhood_Threshold13Support_link_eq_twice_tri C a] at h
      omega
    have hbound (a : Fin n) (ha : a ∈ B) := Erdos151.Pack_Clique151Rank_local_weight_bound65 C B a ha
      (hC8 a ha) (hCtwo a) (htriProfile a ha) (hmax a ha) (hpairs a ha)
    have hequal := Erdos151.Pack_Clique151Rank_weighted_rank_equality C B hCbad hCdel hC8
      (fun a ha => (hbound a ha).1)
    have hout (a : Fin n) (ha : a ∈ B) : ((C.neighborFinset a).filter (· ∉ B)).card = 0 :=
      ((hbound a ha).2 (hequal a ha)).1
    have hclosed (a : Fin n) (ha : a ∈ B) (b : Fin n) (hab : C.Adj a b) : b ∈ B := by
      by_contra hb
      have hm : b ∈ (C.neighborFinset a).filter (· ∉ B) :=
        mem_filter.mpr ⟨(C.mem_neighborFinset a b).mpr hab,hb⟩
      rw [card_eq_zero.mp (hout a ha)] at hm
      exact notMem_empty b hm
    exact Erdos151.Pack_FullNeighborhood_Threshold13Support_closed_core_conflict_of_degree8_coloring hD8 C hC4 hCbad hCdel B
      ⟨v,hvB,hvpos⟩ (fun a ha => (hC8 a ha).le) hclosed

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_case_ge65_unbounded_of_degree8_coloring :
  let h_OMA_TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

  ∀ (hD8 : ∀ (m : ℕ) (Q : SimpleGraph (Fin m)), Q.CliqueFree 4 →
        (∀ v, Q.degree v ≤ 8) → h_OMA_TriangleEdgeColorable Q)
      {n : ℕ} (hn : 65 ≤ n) (hH : Erdos151.H n = 13)
      (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4),
  G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  let h_OMA_TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

  have helper
      (hD8 : ∀ (m : ℕ) (Q : SimpleGraph (Fin m)), Q.CliqueFree 4 →
        (∀ v, Q.degree v ≤ 8) → h_OMA_TriangleEdgeColorable Q)
      {n : ℕ} (hn : 65 ≤ n) (hH : Erdos151.H n = 13)
      (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) :
      G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
    classical
    by_cases hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 12
    · simpa [hH] using Erdos151.Pack_FullNeighborhood_Threshold13Support_case_ge65_of_degree8_coloring hD8 hn hH G hG hdeg
    push_neg at hdeg
    obtain ⟨v,hv⟩ := hdeg
    simpa [hH] using Erdos151.Pack_FullNeighborhood_Threshold13Support_transversal_le_of_free G (univ.filter (G.Adj v)) hv
      (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_neighbor_subset (fun u hu => (mem_filter.mp hu).2))

  exact @helper

theorem Erdos151.threshold_thirteen_ge65_conditional_local :
    (∀ (m : ℕ) (Q : SimpleGraph (Fin m)), Q.CliqueFree 4 →
      (∀ v, Q.degree v ≤ 8) →
      ∃ c : Sym2 (Fin m) → Bool, ∀ t : Finset (Fin m), Q.IsNClique 3 t →
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)) →
    ∀ (n : ℕ), 65 ≤ n → Erdos151.H n = 13 → ∀ G : SimpleGraph (Fin n),
      G.CliqueFree 4 → G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  intro hD8 n hn hH G hG
  simpa [hH] using Erdos151.Pack_FullNeighborhood_Threshold13Support_case_ge65_unbounded_of_degree8_coloring hD8 hn hH G hG


namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3

/-- Every K4-free graph of maximum degree eight has a triangle-avoiding two-edge-coloring. -/
def H1 : Prop :=
  ∀ (m : ℕ) (Q : SimpleGraph (Fin m)), Q.CliqueFree 4 →
    (∀ v, Q.degree v ≤ 8) →
    ∃ c : Sym2 (Fin m) → Bool, ∀ t : Finset (Fin m), Q.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)

/-- A triangle-free 60-vertex graph with independence number at most twelve
implies this lower bound on the first order having H(n) at least thirteen. -/
def H2 : Prop := ∀ n, 13 ≤ Erdos151.H n → 61 ≤ n

/-- The four remaining orders at H(n)=13. -/
def H3 : Prop :=
  ∀ n, 61 ≤ n → n < 65 → Erdos151.H n = 13 →
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      cliqueTransversalNumber G ≤ n - Erdos151.H n

/-- The higher-threshold branch, retaining the parent degree and codegree hypotheses. -/
def H4 : Prop :=
  ∀ n, 14 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1.H2 := by
  intro hd8 hlower hsmall hlarge n hn G hG hdegree hcommon
  by_cases h14 : 14 ≤ Erdos151.H n
  · exact hlarge n h14 G hG hdegree hcommon
  have heq : Erdos151.H n = 13 := by omega
  by_cases h65 : 65 ≤ n
  · exact Erdos151.threshold_thirteen_ge65_conditional_local hd8 n h65 heq G hG
  · exact hsmall n (hlower n hn) (by omega) heq G hG

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3
