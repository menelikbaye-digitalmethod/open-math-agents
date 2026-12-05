import OMAStatements.S_mo_513029

/-!
Proof for MathOverflow 513029: a computable quandle whose left multiplication group has an
undecidable word problem.

The carrier is `K = Code × ℕ × Bool` (a program, a stage, a bit). The element `(c, m, b)` acts on
`(c', n, b')` by flipping the bit `b'` exactly when `evaln (n - m) c 0` succeeds, that is, when the
program `c` halts on input `0` within the step bound `n - m`; nothing else changes. The flip
condition depends only on the first two coordinates of the acting element and on the stage of the
target, which no action changes, so all left multiplications are commuting involutions and the
operation is self-distributive; an element fixes itself because `evaln 0 = none`. The operation
is primitive recursive, so the quandle is computable. The one-letter word for `(c, 0, false)`
represents the identity iff `c` never halts on input `0`, so a decision procedure for the word
problem of the left multiplication group would decide the halting problem.
-/

open Quandles

open Nat.Partrec (Code)

namespace OMA.MO513029Proof

/-- The carrier: a program, a stage and a bit. -/
abbrev K : Type := Code × ℕ × Bool

/-- `x` flips the bit of `z` iff the program of `x` halts on input `0` within `z.2.1 - x.2.1`
steps. -/
def flips (x z : K) : Bool :=
  (Code.evaln (z.2.1 - x.2.1) x.1 0).isSome

/-- The quandle operation: `kact x z` is `z` with its bit flipped when `flips x z`. -/
def kact (x z : K) : K :=
  (z.1, z.2.1, xor z.2.2 (flips x z))

theorem kact_kact (x z : K) : kact x (kact x z) = z := by
  obtain ⟨c, n, b⟩ := z
  simp [kact, flips]

theorem kact_self (x : K) : kact x x = x := by
  obtain ⟨c, n, b⟩ := x
  simp [kact, flips, Code.evaln]

theorem kact_distrib (x y z : K) : kact x (kact y z) = kact (kact x y) (kact x z) := by
  obtain ⟨c, n, b⟩ := z
  simp only [kact, flips]
  cases (Code.evaln (n - x.2.1) x.1 0).isSome <;>
    cases (Code.evaln (n - y.2.1) y.1 0).isSome <;> cases b <;> rfl

/-- The quandle structure on `K`. -/
instance kq : Quandle K where
  act := kact
  self_distrib := fun {x y z} => kact_distrib x y z
  invAct := kact
  left_inv := fun x z => kact_kact x z
  right_inv := fun x z => kact_kact x z
  fix := fun {x} => kact_self x

theorem flips_primrec : Primrec₂ flips := by
  have h : Primrec fun p : K × K => Code.evaln (p.2.2.1 - p.1.2.1) p.1.1 0 :=
    Code.primrec_evaln.comp
      (((Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
          (Primrec.fst.comp Primrec.fst)).pair (Primrec.const 0))
  exact Primrec.option_isSome.comp h

theorem kact_primrec : Primrec₂ kact := by
  have hx : Primrec fun p : K × K => xor p.2.2.2 (flips p.1 p.2) :=
    (Primrec.dom_bool₂ xor).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) flips_primrec
  exact (Primrec.fst.comp Primrec.snd).pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair hx)

theorem act_trivial_iff (c : Code) :
    (∀ z : K, kact (c, 0, false) z = z) ↔ ¬ (Code.eval c 0).Dom := by
  constructor
  · intro h hd
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hx
    have h1 := h (c, k, false)
    have hk' : Code.evaln k c 0 = some x := hk
    simp [kact, flips, hk'] at h1
  · intro h z
    obtain ⟨c', n, b⟩ := z
    have hn : (Code.evaln (n - 0) c 0).isSome = false := by
      cases e : Code.evaln (n - 0) c 0 with
      | none => rfl
      | some x => exact absurd (Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound e⟩) h
    simp only [kact, flips, hn, Bool.xor_false]

theorem wordValue_single (q : K) :
    OMA.S_mo_513029.wordValue [(q, true)] = 1 ↔ ∀ z : K, kact q z = z := by
  simp only [OMA.S_mo_513029.wordValue, OMA.S_mo_513029.letter, OMA.S_mo_513029.leftMul,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, if_true]
  rw [Subtype.ext_iff, Equiv.ext_iff]
  rfl

end OMA.MO513029Proof

theorem OMA.solution : type_of% @OMA.S_mo_513029.main := by
  refine ⟨OMA.MO513029Proof.K, OMA.MO513029Proof.kq, inferInstance, ⟨?_, ?_⟩, ?_⟩
  · exact OMA.MO513029Proof.kact_primrec.to_comp
  · exact OMA.MO513029Proof.kact_primrec.to_comp
  · intro h
    apply ComputablePred.halting_problem 0
    have hred : ManyOneReducible (fun c : Code => ¬ (Code.eval c 0).Dom)
        (fun w : List (OMA.MO513029Proof.K × Bool) => OMA.S_mo_513029.wordValue w = 1) := by
      refine ⟨fun c => [((c, 0, false), true)], ?_, ?_⟩
      · exact (Primrec.list_cons.comp
          ((Primrec.id.pair (Primrec.const ((0 : ℕ), false))).pair (Primrec.const true))
          (Primrec.const [])).to_comp
      · intro c
        show ¬ (Code.eval c 0).Dom ↔ OMA.S_mo_513029.wordValue [((c, 0, false), true)] = 1
        rw [OMA.MO513029Proof.wordValue_single, OMA.MO513029Proof.act_trivial_iff]
    have h2 := ComputablePred.computable_of_manyOneReducible hred h
    exact h2.not.of_eq fun c => not_not
