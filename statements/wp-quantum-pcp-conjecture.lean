import Mathlib

namespace OMA.S_wp_quantum_pcp_conjecture

open Turing
open scoped BigOperators

abbrev Basis (n : ℕ) := Fin (2 ^ n)
abbrev State (n : ℕ) := Basis n → ℂ

def basisIndex (n i : ℕ) : Basis n :=
  ⟨i % (2 ^ n), Nat.mod_lt _ (by positivity)⟩

def IsUnit {n : ℕ} (ψ : State n) : Prop :=
  (∑ i, ‖ψ i‖ ^ 2) = 1

structure LocalTerm where
  sites : List ℕ
  entries : Basis sites.length → Basis sites.length → ℚ × ℚ

def LocalTerm.matrix (T : LocalTerm) (i j : Basis T.sites.length) : ℂ :=
  ⟨(T.entries i j).1, (T.entries i j).2⟩

noncomputable def expectation {n : ℕ} (M : Basis n → Basis n → ℂ) (ψ : State n) : ℝ :=
  (∑ i, ∑ j, star (ψ i) * M i j * ψ j).re

def LocalTerm.Valid (T : LocalTerm) (n k : ℕ) : Prop :=
  T.sites.Nodup ∧ T.sites.length ≤ k ∧ (∀ i ∈ T.sites, i < n) ∧
    (∀ i j, T.matrix i j = star (T.matrix j i)) ∧
    ∀ ψ : State T.sites.length, IsUnit ψ → |expectation T.matrix ψ| ≤ 1

def LocalTerm.restrictIndex (T : LocalTerm) (i : ℕ) : Basis T.sites.length :=
  basisIndex T.sites.length
    (T.sites.foldl (fun a j => 2 * a + if i.testBit j then 1 else 0) 0)

/-- Extend the local matrix by the identity on the other qubits. -/
def LocalTerm.lifted {n : ℕ} (T : LocalTerm) (i j : Basis n) : ℂ :=
  if ∀ b : Fin n, b.val ∉ T.sites → i.val.testBit b.val = j.val.testBit b.val then
    T.matrix (T.restrictIndex i.val) (T.restrictIndex j.val)
  else 0

structure Instance where
  qubits : ℕ
  terms : List LocalTerm
  lower : ℚ
  upper : ℚ

def Instance.Valid (I : Instance) (k : ℕ) : Prop :=
  0 < I.terms.length ∧ I.lower < I.upper ∧ ∀ T ∈ I.terms, T.Valid I.qubits k

noncomputable def Instance.energy (I : Instance) (ψ : State I.qubits) : ℝ :=
  (I.terms.map fun T => expectation T.lifted ψ).sum

def Instance.Yes (I : Instance) : Prop :=
  ∃ ψ : State I.qubits, IsUnit ψ ∧ I.energy ψ ≤ (I.lower : ℝ)

def Instance.No (I : Instance) : Prop :=
  ∀ ψ : State I.qubits, IsUnit ψ → (I.upper : ℝ) ≤ I.energy ψ

/-- Self-delimiting binary coding for numbers and length-prefixed lists. -/
def encodeNat (n : ℕ) : List Bool :=
  (Nat.digits 2 n).flatMap (fun b => [true, decide (b = 1)]) ++ [false]

def encodeInt (z : ℤ) : List Bool := decide (z < 0) :: encodeNat z.natAbs

def encodeRat (v : ℚ) : List Bool := encodeInt v.num ++ encodeNat v.den

def encodeList {α : Type} (enc : α → List Bool) (xs : List α) : List Bool :=
  encodeNat xs.length ++ xs.flatMap enc

def LocalTerm.encode (T : LocalTerm) : List Bool :=
  encodeList encodeNat T.sites ++
    ((List.ofFn fun i => (List.ofFn fun j =>
      encodeRat (T.entries i j).1 ++ encodeRat (T.entries i j).2).flatten).flatten)

def Instance.encode (I : Instance) : List Bool :=
  List.replicate I.qubits true ++ [false] ++ encodeList LocalTerm.encode I.terms ++
    encodeRat I.lower ++ encodeRat I.upper

inductive Gate where
  | h (i : ℕ)
  | t (i : ℕ)
  | cnot (control target : ℕ)

def Gate.Valid (n : ℕ) : Gate → Prop
  | .h i | .t i => i < n
  | .cnot i j => i < n ∧ j < n ∧ i ≠ j

def Gate.encode : Gate → List Bool
  | .h i => [false, false] ++ encodeNat i
  | .t i => [false, true] ++ encodeNat i
  | .cnot i j => [true, false] ++ encodeNat i ++ encodeNat j

def flip {n : ℕ} (b : ℕ) (i : Basis n) : Basis n :=
  basisIndex n (Nat.xor i.val (2 ^ b))

noncomputable def Gate.apply {n : ℕ} (g : Gate) (ψ : State n) : State n :=
  fun i => match g with
    | .h b =>
      ((if i.val.testBit b then -ψ i else ψ i) + ψ (flip b i)) /
        ((Real.sqrt 2 : ℝ) : ℂ)
    | .t b => if i.val.testBit b then Complex.exp (Complex.I * (Real.pi : ℂ) / 4) * ψ i
        else ψ i
    | .cnot b c => ψ (if i.val.testBit b then flip c i else i)

structure Circuit where
  qubits : ℕ
  gates : List Gate
  outputBits : ℕ

def Circuit.Valid (C : Circuit) : Prop :=
  C.outputBits ≤ C.qubits ∧ ∀ g ∈ C.gates, g.Valid C.qubits

def Circuit.encode (C : Circuit) : List Bool :=
  List.replicate C.qubits true ++ [false] ++ encodeNat C.outputBits ++ encodeList Gate.encode C.gates

noncomputable def Circuit.final (C : Circuit) : State C.qubits :=
  C.gates.foldl (fun ψ g => g.apply ψ) (fun i => if i.val = 0 then 1 else 0)

def Circuit.outcome (C : Circuit) (i : Basis C.qubits) : List Bool :=
  (List.range C.outputBits).map i.val.testBit

def GoodOutcome (eps : ℚ) (I : Instance) (k : ℕ) (bits : List Bool) : Prop :=
  ∃ J : Instance, J.Valid k ∧ eps * (J.terms.length : ℚ) ≤ J.upper - J.lower ∧
    (∃ padding : ℕ, bits = J.encode ++ List.replicate padding false) ∧
    (I.Yes → J.Yes) ∧ (I.No → J.No)

/-- Born probability for the successful output strings. -/
noncomputable def Circuit.success (C : Circuit) (good : List Bool → Prop) : ℝ := by
  classical
  exact ∑ i, if good (C.outcome i) then ‖C.final i‖ ^ 2 else 0

abbrev Alphabet (s : ℕ) : Fin (s + 1) → Type := fun _ => Bool

abbrev Compiler (s l q : ℕ) :=
  Fin (l + 1) → TM2.Stmt (Alphabet s) (Fin (l + 1)) (Fin (q + 1))

def compile {s l q : ℕ} (machine : Compiler s l q) (input : List Bool) (t : ℕ) :
    TM2.Cfg (Alphabet s) (Fin (l + 1)) (Fin (q + 1)) :=
  Nat.iterate (fun c => (TM2.step machine c).getD c) t (TM2.init 0 input)

/-- The Hamiltonian formulation under quantum polynomial-time reductions. -/
theorem main :
    ∃ (k : ℕ) (eps : ℚ), 0 < k ∧ 0 < eps ∧
      ∀ gapPower : ℕ,
        ∃ (s l q B d : ℕ) (machine : Compiler s l q), 0 < B ∧
          ∀ I : Instance, I.Valid 5 →
            1 / ((I.encode.length + 1 : ℕ) : ℚ) ^ gapPower ≤ I.upper - I.lower →
            (I.Yes ∨ I.No) → ∃ (t : ℕ) (C : Circuit), C.Valid ∧
              t ≤ B * (I.encode.length + 1) ^ d ∧
              let out := compile machine I.encode t
              out.l = none ∧ out.stk 0 = C.encode ∧
                (2 / 3 : ℝ) ≤ C.success (GoodOutcome eps I k) := by
  sorry

end OMA.S_wp_quantum_pcp_conjecture
