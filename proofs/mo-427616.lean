import OMAStatements.S_mo_427616

/-!
The subspace lattice of the Fano plane (the lattice of subspaces of a
three-dimensional vector space over the field with two elements) refutes the
statement. Elements are coded by `Fin 16`: `0` is the bottom, `1, ..., 7` are
the points (nonzero vectors), `8, ..., 14` are the lines (the line with code
`7 + w` consists of the points orthogonal to `w`) and `15` is the top.
The two automorphisms `g1` and `g2` both fix the point `1` but no line is
fixed by both, so an equivariant bijection cannot send the point `1` anywhere.
This is the argument of David Speyer's comment on the question.
-/

namespace MO427616Proof

open OMA.S_mo_427616

def par (x : ℕ) : ℕ := (x % 2 + x / 2 % 2 + x / 4 % 2) % 2

def leB (a b : Fin 16) : Bool :=
  a.val == 0 || b.val == 15 || a.val == b.val ||
    (1 ≤ a.val && a.val ≤ 7 && 8 ≤ b.val && b.val ≤ 14 && par (a.val &&& (b.val - 7)) == 0)

def supT : Fin 16 → Fin 16 → Fin 16 := ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], ![1, 1, 11, 11, 9, 9, 13, 13, 15, 9, 15, 11, 15, 13, 15, 15], ![2, 11, 2, 11, 8, 12, 8, 12, 8, 15, 15, 11, 12, 15, 15, 15], ![3, 11, 11, 3, 10, 14, 14, 10, 15, 15, 10, 11, 15, 15, 14, 15], ![4, 9, 8, 10, 4, 9, 8, 10, 8, 9, 10, 15, 15, 15, 15, 15], ![5, 9, 12, 14, 9, 5, 14, 12, 15, 9, 15, 15, 12, 15, 14, 15], ![6, 13, 8, 14, 8, 14, 6, 13, 8, 15, 15, 15, 15, 13, 14, 15], ![7, 13, 12, 10, 10, 12, 13, 7, 15, 15, 10, 15, 12, 13, 15, 15], ![8, 15, 8, 15, 8, 15, 8, 15, 8, 15, 15, 15, 15, 15, 15, 15], ![9, 9, 15, 15, 9, 9, 15, 15, 15, 9, 15, 15, 15, 15, 15, 15], ![10, 15, 15, 10, 10, 15, 15, 10, 15, 15, 10, 15, 15, 15, 15, 15], ![11, 11, 11, 11, 15, 15, 15, 15, 15, 15, 15, 11, 15, 15, 15, 15], ![12, 15, 12, 15, 15, 12, 15, 12, 15, 15, 15, 15, 12, 15, 15, 15], ![13, 13, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 15, 13, 15, 15], ![14, 15, 15, 14, 15, 14, 14, 15, 15, 15, 15, 15, 15, 15, 14, 15], ![15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]]

def infT : Fin 16 → Fin 16 → Fin 16 := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1], ![0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 2], ![0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 3, 3], ![0, 0, 0, 0, 4, 0, 0, 0, 4, 4, 4, 0, 0, 0, 0, 4], ![0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 0, 5, 0, 5, 5], ![0, 0, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 6, 6, 6], ![0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7, 7, 0, 7], ![0, 0, 2, 0, 4, 0, 6, 0, 8, 4, 4, 2, 2, 6, 6, 8], ![0, 1, 0, 0, 4, 5, 0, 0, 4, 9, 4, 1, 5, 1, 5, 9], ![0, 0, 0, 3, 4, 0, 0, 7, 4, 4, 10, 3, 7, 7, 3, 10], ![0, 1, 2, 3, 0, 0, 0, 0, 2, 1, 3, 11, 2, 1, 3, 11], ![0, 0, 2, 0, 0, 5, 0, 7, 2, 5, 7, 2, 12, 7, 5, 12], ![0, 1, 0, 0, 0, 0, 6, 7, 6, 1, 7, 1, 7, 13, 6, 13], ![0, 0, 0, 3, 0, 5, 6, 0, 6, 5, 3, 3, 5, 6, 14, 14], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]]

lemma leB_refl : ∀ a, leB a a = true := by decide
lemma leB_trans : ∀ a b c, leB a b = true → leB b c = true → leB a c = true := by decide +kernel
lemma leB_antisymm : ∀ a b, leB a b = true → leB b a = true → a = b := by decide +kernel
lemma le_supT_left : ∀ a b, leB a (supT a b) = true := by decide +kernel
lemma le_supT_right : ∀ a b, leB b (supT a b) = true := by decide +kernel
lemma supT_le : ∀ a b c, leB a c = true → leB b c = true → leB (supT a b) c = true := by
  decide +kernel
lemma infT_le_left : ∀ a b, leB (infT a b) a = true := by decide +kernel
lemma infT_le_right : ∀ a b, leB (infT a b) b = true := by decide +kernel
lemma le_infT : ∀ a b c, leB a b = true → leB a c = true → leB a (infT b c) = true := by
  decide +kernel
lemma modT : ∀ x y z, leB x z = true → leB (infT (supT x y) z) (supT x (infT y z)) = true := by
  decide +kernel

def Fano : Type := Fin 16

instance : DecidableEq Fano := inferInstanceAs (DecidableEq (Fin 16))

instance : Lattice Fano where
  le a b := leB a b = true
  le_refl := leB_refl
  le_trans := leB_trans
  le_antisymm := leB_antisymm
  sup := supT
  inf := infT
  le_sup_left := le_supT_left
  le_sup_right := le_supT_right
  sup_le := supT_le
  inf_le_left := infT_le_left
  inf_le_right := infT_le_right
  le_inf := le_infT

instance : IsModularLattice Fano := ⟨fun {x} y {z} h => modT x y z h⟩

instance : Finite Fano := inferInstanceAs (Finite (Fin 16))

lemma le_iff (a b : Fano) : a ≤ b ↔ leB a b = true := Iff.rfl

def t1 : Fin 16 → Fin 16 := ![0, 1, 4, 5, 2, 3, 6, 7, 8, 11, 12, 9, 10, 13, 14, 15]
def t2 : Fin 16 → Fin 16 := ![0, 1, 6, 7, 5, 4, 3, 2, 14, 9, 12, 13, 8, 11, 10, 15]
def t2i : Fin 16 → Fin 16 := ![0, 1, 7, 6, 5, 4, 2, 3, 12, 9, 14, 13, 10, 11, 8, 15]

lemma t1_inv : ∀ a, t1 (t1 a) = a := by decide
lemma t2_inv1 : ∀ a, t2i (t2 a) = a := by decide
lemma t2_inv2 : ∀ a, t2 (t2i a) = a := by decide
lemma t1_le : ∀ a b, leB (t1 a) (t1 b) = leB a b := by decide +kernel
lemma t2_le : ∀ a b, leB (t2 a) (t2 b) = leB a b := by decide +kernel

def g1 : Fano ≃o Fano where
  toFun := t1
  invFun := t1
  left_inv := t1_inv
  right_inv := t1_inv
  map_rel_iff' := by intro a b; rw [le_iff, le_iff]; exact Eq.to_iff (congrArg (· = true) (t1_le a b))

def g2 : Fano ≃o Fano where
  toFun := t2
  invFun := t2i
  left_inv := t2_inv1
  right_inv := t2_inv2
  map_rel_iff' := by intro a b; rw [le_iff, le_iff]; exact Eq.to_iff (congrArg (· = true) (t2_le a b))

def pt : Fano := (1 : Fin 16)

lemma sup_pt : ∀ b c : Fin 16, supT b c = 1 → b = 1 ∨ c = 1 := by decide

lemma supIrred_pt : SupIrred pt := by
  refine ⟨fun h => ?_, fun b c hbc => sup_pt b c hbc⟩
  have h0 : leB (1 : Fin 16) 0 = true := h (b := (0 : Fin 16)) (show leB 0 1 = true by decide)
  exact absurd h0 (by decide)

lemma key : ∀ a : Fin 16,
    (∀ b c : Fin 16, infT b c = a → b = a ∨ c = a) → (∀ b : Fin 16, leB a b = true → leB b a = true) ∨
      (8 ≤ a.val ∧ a.val ≤ 14) := by
  decide +kernel

lemma infIrred_line (a : Fano) (h : InfIrred a) : 8 ≤ a.val ∧ a.val ≤ 14 := by
  rcases key a (fun b c hbc => h.2 hbc) with h1 | h1
  · exact absurd (fun b hb => h1 b hb) h.1
  · exact h1

lemma no_common_fixed_line :
    ∀ x : Fin 16, 8 ≤ x.val ∧ x.val ≤ 14 → t1 x = x → t2 x = x → False := by
  decide

theorem not_main : ¬ ∃ f : {a : Fano // SupIrred a} ≃ {a : Fano // InfIrred a},
    ∀ (σ : Fano ≃o Fano) (j j' : {a : Fano // SupIrred a}),
      (j' : Fano) = σ j → (f j' : Fano) = σ (f j) := by
  rintro ⟨f, hf⟩
  let j : {a : Fano // SupIrred a} := ⟨pt, supIrred_pt⟩
  have h1 := hf g1 j j (by show (1 : Fin 16) = t1 1; decide)
  have h2 := hf g2 j j (by show (1 : Fin 16) = t2 1; decide)
  exact no_common_fixed_line (f j).1 (infIrred_line _ (f j).2) h1.symm h2.symm

end MO427616Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427616.main) := by
  intro h
  exact MO427616Proof.not_main (h MO427616Proof.Fano)
