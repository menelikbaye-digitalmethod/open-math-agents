import Mathlib

/-! # Linkable Ring Signatures test
Source: https://mathoverflow.net/questions/432167

A formal signer-to-public-key anonymity test for the database in the question.
The public ring and the N labelled documents are fixed and known to the adversary;
`sign i m r` uses the private key corresponding to public key `keys i`. A random
tape for generating the entire database is uniform on the nonempty finite type
`R`. The generation algorithm may use the tape jointly for all documents. In
the challenge game a fair bit selects one of two bijections from documents to
participants, and the adversary sees all signatures. It knows both candidate
assignments. Any public verification, linking, or pattern analysis of the
fixed ring and documents and the returned signatures can be included in the
guess function. The result gives the exact information-theoretic criterion,
not a claim of anonymity for any unspecified implementation. For tolerance `e`
the permitted success probability is `1/2 + e/(2 * #R)`.
-/
namespace OMA.S_mo_432167
open scoped BigOperators

theorem main : ∀ (N : ℕ) (K M R S : Type) [Fintype R] [Nonempty R]
    [Fintype S] [DecidableEq S] (_keys : Fin N ↪ K) (docs : Fin N → M)
    (sign : Fin N → M → Fin N → R → S),
    let view := fun (p : Equiv.Perm (Fin N)) (r : R) =>
      fun i : Fin N => sign (p i) (docs i) i r
    let mass := fun p v => (Finset.univ.filter (fun r => view p r = v)).card
    ∀ (p q : Equiv.Perm (Fin N)) (e : ℕ),
      (∑ v : Fin N → S, (mass p v - mass q v)) ≤ e ↔
        ∀ guess : (Fin N → S) → Bool,
          (Finset.univ.filter (fun r => guess (view p r) = true)).card +
          (Finset.univ.filter (fun r => guess (view q r) = false)).card ≤
            Fintype.card R + e := by
  sorry

end OMA.S_mo_432167
