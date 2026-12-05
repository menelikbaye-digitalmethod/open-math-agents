import FormalConjectures.OEIS.«238281»

-- Reduction OeisA238281.conjecture_3.R2 of Equal prime counts in adjacent intervals $(kn, (k+1)n)$ and $((k+1)n, (k+2)n)$ — conjecture 3
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Use two estimates on the block counts in the range starting at k = n / 2.
The first asks only for matching residues modulo a square-root scale, which
can be studied by a finite Fourier filter. The second is a moment estimate
on the differences of adjacent counts, with no residue restriction. The
moment bound excludes a difference as large as the modulus, so a congruence
from the first estimate must be an equality.
-/

namespace OMA.R_OeisA238281_conjecture_3_R2

open scoped BigOperators

/-- Three consecutive block counts have the same residue modulo q. -/
def H1 : Prop := ∀ n : ℕ, 4 < n →
  let q := 3 * (Nat.sqrt n + 1)
  let b (k : ℕ) := Nat.primeCounting ((k + 1) * n) - Nat.primeCounting (k * n)
  ∃ k : ℕ, n / 2 ≤ k ∧ k < Nat.nth Nat.Prime (n - 1) ∧
    q ∣ Nat.dist (b k) (b (k + 1)) ∧ q ∣ Nat.dist (b (k + 1)) (b (k + 2))

/-- A moment bound for adjacent count differences indexed by the same grid.
The upper endpoint includes the second difference from the last candidate. -/
def H2 : Prop := ∀ n : ℕ, 4 < n →
  let q := 3 * (Nat.sqrt n + 1)
  let r := 2 * Nat.log 2 n
  let b (k : ℕ) := Nat.primeCounting ((k + 1) * n) - Nat.primeCounting (k * n)
  (∑ k ∈ Finset.Ico (n / 2) (Nat.nth Nat.Prime (n - 1) + 1),
    (Nat.dist (b k) (b (k + 1))) ^ r) < q ^ r

lemma eq_of_dvd_and_moment {b : ℕ → ℕ} {s : Finset ℕ} {j q r : ℕ}
    (hj : j ∈ s) (hdvd : q ∣ Nat.dist (b j) (b (j + 1)))
    (hmoment : (∑ k ∈ s, (Nat.dist (b k) (b (k + 1))) ^ r) < q ^ r) :
    b j = b (j + 1) := by
  apply Nat.eq_of_dist_eq_zero
  by_contra hne
  have hq := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
  have hterm : (Nat.dist (b j) (b (j + 1))) ^ r ≤
      ∑ k ∈ s, (Nat.dist (b k) (b (k + 1))) ^ r :=
    Finset.single_le_sum (f := fun k ↦ (Nat.dist (b k) (b (k + 1))) ^ r)
      (fun _ _ ↦ Nat.zero_le _) hj
  exact (not_le_of_gt hmoment) ((Nat.pow_le_pow_left hq r).trans hterm)

theorem main : H1 → H2 → type_of% @OeisA238281.conjecture_3 := by
  intro hCong hMoment n hn
  obtain ⟨k, hk, hp, hd₀, hd₁⟩ := hCong n hn
  let s := Finset.Ico (n / 2) (Nat.nth Nat.Prime (n - 1) + 1)
  have hmem : k ∈ s := Finset.mem_Ico.mpr ⟨hk, by omega⟩
  have hmem' : k + 1 ∈ s := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  refine ⟨k, by omega, hp, ?_, ?_⟩
  · exact eq_of_dvd_and_moment hmem hd₀ (hMoment n hn)
  · exact eq_of_dvd_and_moment hmem' hd₁ (hMoment n hn)

end OMA.R_OeisA238281_conjecture_3_R2
