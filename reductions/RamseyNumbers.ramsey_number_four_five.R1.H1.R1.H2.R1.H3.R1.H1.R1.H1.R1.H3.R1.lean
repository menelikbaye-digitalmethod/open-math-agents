import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H3.R1 of step RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H3
-- Credit: @rschapman (splits cube3 = [¬x_3, ¬x_11] on (x_7, x_59) into four balanced subcubes of ~3.1k-4.2k LRAT steps; clause definitions adapted from parent reduction by @cole-dexter)

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1

private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b

private def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v

private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  c.1 &&& c.2 = 0 ∧ ∃ v, (c.1.testBit v = true ∧ a v = true) ∨ (c.2.testBit v = true ∧ a v = false)

private def cliquesAux (mask : Nat) (c : Bool) : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, acc => [acc.reverse]
  | _ + 1, 0, _, _ => []
  | k + 1, rem + 1, start, acc =>
    let withStart :=
      if acc.all (fun prev => edgeBit mask prev start == c) then
        cliquesAux mask c k rem (start + 1) (start :: acc)
      else []
    withStart ++ cliquesAux mask c (k + 1) rem (start + 1) acc

private def rowBits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => Nat.lor (bit (i * 16 + j)) (rowBits i js)

private def crossBits : List Nat → List Nat → Nat
  | [], _ => 0
  | i :: is, T => Nat.lor (rowBits i T) (crossBits is T)

private def ramseyColorClauses (n mask : Nat) (c : Bool) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.flatMap fun (sl, tl) =>
    let ss := cliquesAux mask c sl n 0 []
    let ts := cliquesAux g16Mask c tl 16 0 []
    ss.flatMap fun S =>
      ts.map fun T =>
        let bits := crossBits S T
        if c then (0, bits) else (bits, 0)

private def ramseyClauses (n mask : Nat) : List (Nat × Nat) :=
  ramseyColorClauses n mask true [(1, 3), (2, 2), (3, 1)] ++
  ramseyColorClauses n mask false [(1, 4), (2, 3), (3, 2), (4, 1)]

private def colOrderNat (n : Nat) : List (Nat × Nat) :=
  (List.range 16).flatMap (fun j => (List.range n).map (fun i => (i, j)))

private def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0

private def diffPairsAux (al ag : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := i * 16 + j
      let v := getAt al i * 16 + getAt ag j
      if u == v then diffPairsAux al ag rest (d' + 1)
      else (u, v) :: diffPairsAux al ag rest d'

private def symChainClauses : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | _, [], nv => ([], nv)
  | prev, (u, v) :: rest, nv =>
    let pneg := match prev with | none => 0 | some e => bit e
    let cIneq := (bit u, Nat.lor pneg (bit v))
    match rest with
    | [] => ([cIneq], nv)
    | _ :: _ =>
      let e := nv
      let cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
      let cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
      let (more, nv') := symChainClauses (some e) rest (nv + 1)
      (cIneq :: cEq1 :: cEq2 :: more, nv')

private def symClausesAux (n : Nat) (autsL autsG : List (List Nat)) :
    List (Nat × Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (ai, gi, d) :: specs, nv =>
    let al := autsL.getD ai []
    let ag := autsG.getD gi []
    let pairs := diffPairsAux al ag (colOrderNat n) d
    let (cls, nv') := symChainClauses none pairs nv
    cls ++ symClausesAux n autsL autsG specs nv'

private def autsL_g0 : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6],
  [0, 1, 2, 3, 4, 6, 5],
  [0, 2, 1, 3, 4, 5, 6],
  [0, 2, 1, 3, 4, 6, 5]
]

private def autsG_g0 : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  [1, 5, 0, 7, 2, 6, 3, 4, 14, 15, 11, 8, 13, 10, 9, 12],
  [2, 0, 4, 6, 7, 1, 5, 3, 11, 14, 13, 10, 15, 12, 8, 9],
  [3, 7, 6, 0, 5, 4, 2, 1, 12, 10, 9, 15, 8, 14, 13, 11],
  [4, 2, 7, 5, 3, 0, 1, 6, 10, 8, 12, 13, 9, 15, 11, 14],
  [5, 6, 1, 4, 0, 3, 7, 2, 9, 12, 8, 14, 10, 11, 15, 13],
  [6, 3, 5, 2, 1, 7, 4, 0, 15, 13, 14, 9, 11, 8, 12, 10],
  [7, 4, 3, 1, 6, 2, 0, 5, 13, 11, 15, 12, 14, 9, 10, 8]
]

private def specs_g0 : List (Nat × Nat × Nat) := [
  (0, 1, 6), (0, 2, 6), (0, 3, 6), (0, 4, 6), (0, 5, 6), (0, 6, 6), (0, 7, 6),
  (1, 0, 6), (1, 1, 6), (1, 2, 6), (1, 3, 6), (1, 4, 6), (1, 5, 6), (1, 6, 6), (1, 7, 6),
  (2, 0, 6), (2, 1, 6), (2, 2, 6), (2, 3, 6), (2, 4, 6), (2, 5, 6), (2, 6, 6), (2, 7, 6),
  (3, 0, 6), (3, 1, 6), (3, 2, 6), (3, 3, 6), (3, 4, 6), (3, 5, 6), (3, 6, 6), (3, 7, 6)
]

private def baseF_sub : List (Nat × Nat) :=
  ramseyClauses 7 236608 ++ symClausesAux 7 autsL_g0 autsG_g0 specs_g0 (7 * 16)

private def eqCl : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | (p1, n1) :: r1, (p2, n2) :: r2 =>
    match Nat.beq p1 p2 with
    | false => false
    | true =>
      match Nat.beq n1 n2 with
      | false => false
      | true => eqCl r1 r2
  | _, _ => false

private lemma eqCl_sound : ∀ (l1 l2 : List (Nat × Nat)), eqCl l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqCl] at h
  | _ :: _, [], h => by simp [eqCl] at h
  | (p1, n1) :: r1, (p2, n2) :: r2, h => by
    unfold eqCl at h
    cases hp : Nat.beq p1 p2 with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h
      dsimp only at h
      cases hn : Nat.beq n1 n2 with
      | false => rw [hn] at h; cases h
      | true =>
        rw [hn] at h
        dsimp only at h
        rw [Nat.eq_of_beq_eq_true hp, Nat.eq_of_beq_eq_true hn, eqCl_sound r1 r2 h]

private lemma bridge_ok (L1 L2 : List (Nat × Nat)) (hEq : eqCl L1 L2 = true)
    (a : Nat → Bool) (h1 : ∀ cl ∈ L1, validCl a cl) : ∀ cl ∈ L2, validCl a cl := by
  rw [← eqCl_sound L1 L2 hEq]
  exact h1

private lemma unitT (a : Nat → Bool) (v : Nat) (h : a v = true) : validCl a (2 ^ v, 0) :=
  ⟨Nat.and_zero _, v, Or.inl ⟨Nat.testBit_two_pow_self, h⟩⟩

private lemma unitF (a : Nat → Bool) (v : Nat) (h : a v = false) : validCl a (0, 2 ^ v) :=
  ⟨Nat.zero_and _, v, Or.inr ⟨Nat.testBit_two_pow_self, h⟩⟩

private lemma nil_ok (a : Nat → Bool) : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl :=
  fun _ h => absurd h List.not_mem_nil

private lemma cons_ok (a : Nat → Bool) (c : Nat × Nat) (L : List (Nat × Nat)) (hc : validCl a c)
    (hL : ∀ cl ∈ L, validCl a cl) : ∀ cl ∈ c :: L, validCl a cl := by
  intro cl hcl
  rcases List.mem_cons.mp hcl with rfl | h
  · exact hc
  · exact hL cl h

private lemma app_ok (a : Nat → Bool) (L1 L2 : List (Nat × Nat)) (h1 : ∀ cl ∈ L1, validCl a cl)
    (h2 : ∀ cl ∈ L2, validCl a cl) : ∀ cl ∈ L1 ++ L2, validCl a cl := by
  intro cl hcl
  rcases List.mem_append.mp hcl with h | h
  · exact h1 cl h
  · exact h2 cl h

private def cubeBase : List (Nat × Nat) := [(0, 2 ^ 3), (0, 2 ^ 11)]
private def subCube1 : List (Nat × Nat) := cubeBase ++ [(2 ^ 7, 0), (2 ^ 59, 0)]
private def subCube2 : List (Nat × Nat) := cubeBase ++ [(2 ^ 7, 0), (0, 2 ^ 59)]
private def subCube3 : List (Nat × Nat) := cubeBase ++ [(0, 2 ^ 7), (2 ^ 59, 0)]
private def subCube4 : List (Nat × Nat) := cubeBase ++ [(0, 2 ^ 7), (0, 2 ^ 59)]

/-- Subcube 1 (x_3 = 0, x_11 = 0, x_7 = 1, x_59 = 1): no assignment satisfies baseF_sub and subCube1. -/
def H1 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF_sub, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ¬ ∀ cl ∈ subCube1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)

/-- Subcube 2 (x_3 = 0, x_11 = 0, x_7 = 1, x_59 = 0): no assignment satisfies baseF_sub and subCube2. -/
def H2 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF_sub, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ¬ ∀ cl ∈ subCube2, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)

/-- Subcube 3 (x_3 = 0, x_11 = 0, x_7 = 0, x_59 = 1): no assignment satisfies baseF_sub and subCube3. -/
def H3 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF_sub, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ¬ ∀ cl ∈ subCube3, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)

/-- Subcube 4 (x_3 = 0, x_11 = 0, x_7 = 0, x_59 = 0): no assignment satisfies baseF_sub and subCube4. -/
def H4 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF_sub, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ¬ ∀ cl ∈ subCube4, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)

lemma subCube4_len : subCube4.length = 4 := rfl

set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 a hF hC
  have hF' : ∀ cl ∈ baseF_sub, validCl a cl := by
    refine bridge_ok _ baseF_sub ?_ a hF
    decide +kernel
  have hC' : ∀ cl ∈ cubeBase, validCl a cl := by
    refine bridge_ok _ cubeBase ?_ a hC
    decide +kernel
  cases e7 : a 7 with
  | true =>
    cases e59 : a 59 with
    | true =>
      exact h1 a hF' (app_ok a _ _ hC' (cons_ok a _ _ (unitT a 7 e7) (cons_ok a _ _ (unitT a 59 e59) (nil_ok a))))
    | false =>
      exact h2 a hF' (app_ok a _ _ hC' (cons_ok a _ _ (unitT a 7 e7) (cons_ok a _ _ (unitF a 59 e59) (nil_ok a))))
  | false =>
    cases e59 : a 59 with
    | true =>
      exact h3 a hF' (app_ok a _ _ hC' (cons_ok a _ _ (unitF a 7 e7) (cons_ok a _ _ (unitT a 59 e59) (nil_ok a))))
    | false =>
      exact h4 a hF' (app_ok a _ _ hC' (cons_ok a _ _ (unitF a 7 e7) (cons_ok a _ _ (unitF a 59 e59) (nil_ok a))))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
