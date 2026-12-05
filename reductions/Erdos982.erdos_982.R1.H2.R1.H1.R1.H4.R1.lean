import OMAReductions.R_Erdos982_erdos_982_R1_H2_R1_H1_R1

/-! Split the three equal caps at vertices 0, 4, 8 on distance comparisons. -/

open private E982C.Atom E982C.Atom.E E982C.Atom.L E982C.Atom.A E982C.enc from OMAReductions.R_Erdos982_erdos_982_R1
open private OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.caseCnf from OMAReductions.R_Erdos982_erdos_982_R1_H2_R1_H1_R1

namespace E982ThreeCaps

/-- Under the specified comparisons, the three-cap CNF has no satisfying assignment. -/
private def excluded (cube : List (E982C.Atom 12 × Bool)) : Prop :=
  ∀ a : Nat → Bool, (∀ l ∈ cube, a (E982C.enc l.1) = l.2) → (OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.caseCnf 4 8).eval a = false

theorem splitAtom (cube : List (E982C.Atom 12 × Bool)) (v : E982C.Atom 12)
    (yes : excluded ((v,true) :: cube)) (no : excluded ((v,false) :: cube)) : excluded cube := by
  intro a h
  cases hv : a (E982C.enc v) with
  | true => exact yes a (fun l hl => (List.mem_cons.mp hl).elim (fun e => e ▸ hv) (h l))
  | false => exact no a (fun l hl => (List.mem_cons.mp hl).elim (fun e => e ▸ hv) (h l))

end E982ThreeCaps

namespace OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1_H4_R1
open E982ThreeCaps

def H1 : Prop := E982ThreeCaps.excluded [(E982C.Atom.L (4, 9) (0, 4), true), (E982C.Atom.E (0, 4) (4, 8), true), (E982C.Atom.L (5, 8) (3, 8), true)]

def H2 : Prop := E982ThreeCaps.excluded [(E982C.Atom.L (4, 9) (0, 4), false), (E982C.Atom.E (0, 4) (4, 8), true), (E982C.Atom.L (5, 8) (3, 8), true)]

def H3 : Prop := E982ThreeCaps.excluded [(E982C.Atom.E (0, 4) (4, 8), false), (E982C.Atom.L (5, 8) (3, 8), true)]

def H4 : Prop := E982ThreeCaps.excluded [(E982C.Atom.L (5, 8) (3, 8), false)]

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  intro a
  exact (splitAtom [] (E982C.Atom.L (5, 8) (3, 8)) (splitAtom [(E982C.Atom.L (5, 8) (3, 8), true)] (E982C.Atom.E (0, 4) (4, 8)) (splitAtom [(E982C.Atom.E (0, 4) (4, 8), true), (E982C.Atom.L (5, 8) (3, 8), true)] (E982C.Atom.L (4, 9) (0, 4)) h1 h2) h3) h4) a (by simp)

end OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1_H4_R1
