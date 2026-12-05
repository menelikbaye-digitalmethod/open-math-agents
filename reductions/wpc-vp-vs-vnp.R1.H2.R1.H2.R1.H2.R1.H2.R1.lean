import OMAReductions.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1

/-!
# Explicit Independent-Set VNP Family and Removal of the Existential Contradiction Witness

Reduces `wpc-vp-vs-vnp.R1.H2.R1.H2.R1.H2.R1.H2` by instantiating `u n x` with the explicit
independent-set count on `m = Nat.sqrt n` vertices (whose multilinear generating family is
VNP-complete over every field, including characteristic `2`) and stripping the existential
contradiction tuple `(k, R, X, I, J, T, Y, f, l, c, g)`:

* `H1`: over every field `K`, the explicit independent-set-count multilinear family `p`
  satisfies `IsVNP p` (proved via an explicit `5 * n`-gate VP verifier over `m = Nat.sqrt n`
  Boolean witness variables).
* `H2`: over every countable algebraically closed field `K`, this explicit family `p` does not
  have polynomial-size exact circuits infinitely often.
-/

namespace OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_wpc_vp_vs_vnp
open scoped Classical

/-- Over every field `K`, the explicit independent-set-count multilinear polynomial family
on `Fin n × Bool` belongs to `IsVNP`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K],
    let u : (n : ℕ) → (Fin n → Bool) → ℕ := fun n x =>
      let m := Nat.sqrt n
      (Finset.univ.filter fun y : Fin m → Bool =>
        ∀ k : Fin n, ∀ hk : k.val < m * m, x k = true →
          ¬ (y ⟨k.val / m, Nat.div_lt_of_lt_mul hk⟩ = true ∧
             y ⟨k.val % m, Nat.mod_lt k.val
               (Nat.pos_of_ne_zero fun hm => by simp [hm] at hk)⟩ = true)).card
    let p : Family K (fun n => Fin n × Bool) := fun n =>
      ∑ x : Fin n → Bool, MvPolynomial.C (u n x : K) * ∏ i, MvPolynomial.X (i, x i)
    IsVNP p

/-- Over every countable algebraically closed field `K`, the explicit independent-set-count
multilinear family `p` has no infinitely-often polynomial-size arithmetic circuits. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Countable K],
    let u : (n : ℕ) → (Fin n → Bool) → ℕ := fun n x =>
      let m := Nat.sqrt n
      (Finset.univ.filter fun y : Fin m → Bool =>
        ∀ k : Fin n, ∀ hk : k.val < m * m, x k = true →
          ¬ (y ⟨k.val / m, Nat.div_lt_of_lt_mul hk⟩ = true ∧
             y ⟨k.val % m, Nat.mod_lt k.val
               (Nat.pos_of_ne_zero fun hm => by simp [hm] at hk)⟩ = true)).card
    let p : Family K (fun n => Fin n × Bool) := fun n =>
      ∑ x : Fin n → Bool, MvPolynomial.C (u n x : K) * ∏ i, MvPolynomial.X (i, x i)
    ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n ≥ N, ∀ s ≤ n ^ C, ¬ Computes s (p n)

theorem main : H1 → H2 → OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ _
  refine ⟨fun n x =>
    let m := Nat.sqrt n
    (Finset.univ.filter fun y : Fin m → Bool =>
      ∀ k : Fin n, ∀ hk : k.val < m * m, x k = true →
        ¬ (y ⟨k.val / m, Nat.div_lt_of_lt_mul hk⟩ = true ∧
           y ⟨k.val % m, Nat.mod_lt k.val
             (Nat.pos_of_ne_zero fun hm => by simp [hm] at hk)⟩ = true)).card,
    h1 K, ?_⟩
  intro C hC hinf
  obtain ⟨N, hN⟩ := h2 K C hC
  obtain ⟨n, hn, s, hs, hcomp⟩ := hinf N
  exact False.elim (hN n hn s hs hcomp)

end OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1_H2_R1
