import OMAStatements.S_wpc_one_way_functions

import Mathlib

-- Reduction wpc-one-way-functions.R1 of Do one-way functions exist?
-- Credit: @tempico
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The witness is fixed concretely: squaring modulo the RSA-2048 factoring
challenge modulus, the famous public unfactored 617-digit challenge number
(verified against the archived RSA Laboratories challenge list and the
published RSA number tables).  A bitstring is decoded big-endian as a natural
number via x.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0, the square
is reduced modulo the modulus, and the result is re-encoded as its binary
digits (least significant first), mapped to Booleans.  The convention is total
and fixed.

H1 is the polynomial-time computability of this squaring map, and H2 is the
negligibility of the success probability of every uniform probabilistic
polynomial-time inverter.  Both are hypotheses: proving all of them closes
the problem.
-/

namespace OMA.R_wpc_one_way_functions_R1

open OMA.S_wpc_one_way_functions

/-- H1: squaring modulo the RSA-2048 challenge modulus is a polynomial-time
computable function on bitstrings. -/
def H1 : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime id id
    (fun x : List Bool =>
      (Nat.digits 2
          ((x.foldl (fun (acc : ℕ) (b : Bool) =>
              2 * acc + (if b then (1 : ℕ) else 0)) 0 *
            x.foldl (fun (acc : ℕ) (b : Bool) =>
              2 * acc + (if b then (1 : ℕ) else 0)) 0) %
            25195908475657893494027183240048398571429282126204032027777137836043662020707595556264018525880784406918290641249515082189298559149176184502808489120072844992687392807287776735971418347270261896375014971824691165077613379859095700097330459748808428401797429100642458691817195118746121515172654632282216869987549182422433637259085141865462043576798423387184774447920739934236584823824281198163815010674810451660377306056201619676256133844143603833904414952634432190114657544454178424020924616515723350778707749817125772467962926386356373289912154831438167899885040445364023527381951378636564391212010397122822120720357)).map
        (fun d => d == 1)))

/-- H2: every uniform probabilistic polynomial-time inverter succeeds in
inverting the squaring map modulo the RSA-2048 challenge modulus only with
negligible probability. -/
def H2 : Prop :=
  ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime encodeInverterInput id invert) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧
        ∀ n : ℕ, N ≤ n →
          inversionProbability
              (fun x : List Bool =>
                (Nat.digits 2
                    ((x.foldl (fun (acc : ℕ) (b : Bool) =>
                        2 * acc + (if b then (1 : ℕ) else 0)) 0 *
                      x.foldl (fun (acc : ℕ) (b : Bool) =>
                        2 * acc + (if b then (1 : ℕ) else 0)) 0) %
                      25195908475657893494027183240048398571429282126204032027777137836043662020707595556264018525880784406918290641249515082189298559149176184502808489120072844992687392807287776735971418347270261896375014971824691165077613379859095700097330459748808428401797429100642458691817195118746121515172654632282216869987549182422433637259085141865462043576798423387184774447920739934236584823824281198163815010674810451660377306056201619676256133844143603833904414952634432190114657544454178424020924616515723350778707749817125772467962926386356373289912154831438167899885040445364023527381951378636564391212010397122822120720357)).map
                  (fun d => d == 1))
              invert n (coins.eval n) <
            1 / (n : ℚ) ^ k

-- Assembling the two hypotheses with the witness gives the statement.
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_wpc_one_way_functions.main := by
  intro h1 h2
  exact ⟨_, h1, h2⟩

end OMA.R_wpc_one_way_functions_R1
