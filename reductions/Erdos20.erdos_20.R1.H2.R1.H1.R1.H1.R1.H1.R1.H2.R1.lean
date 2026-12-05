import OMAReductions.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
# Single-Network Euclidean Wire-Length Lower Bound (`2 ≤ L` Necessary for Paid Crossing)

Eliminates `L ≤ 1` from the 2D paid crossing hypothesis of
`Erdos20.erdos_20.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2`:

* `H1` (single-network crossing lower bound): any single Euclidean bit-cable tensor network
  in `ℝ²` realizing the `m`-bit 2D antipodal equality tensor between ports `(±1, 0)` and
  `(0, ±1)` has total wire-length cost at least `4 * m` (proved unconditionally via diagonal
  rank cuts `x ± y = t` and finite breakpoint telescoping).
* `H2` (multi-network border-VNP diagonalization): the exact same implication restricted to
  genuinely multi-network sums `2 ≤ L`.

`main` rules out `L = 0` by evaluating at the constant-false input (`1 = 0`) and rules out
`L = 1` using `H1` and `Nat.clog 2 1 = 0`.
-/

namespace OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

open scoped Classical

/-- Any single Euclidean bit-cable tensor network in `ℝ²` realizing the `m`-bit antipodal
equality tensor has total wire-length cost at least `4 * m`. -/
def H1 : Prop :=
  ∀ (m nv ne : ℕ) (src dst : Fin ne → Fin nv) (width : Fin ne → ℕ)
    (attach : Fin 2 × Bool → Fin nv) (pos : Fin nv → EuclideanSpace ℝ (Fin 2))
    (tbl : ∀ v : Fin nv,
      (∀ e : {e : Fin ne // src e = v ∨ dst e = v}, Fin (width e.1) → Bool) →
      (∀ _ : {p : Fin 2 × Bool // attach p = v}, Fin m → Bool) → ℂ),
    (∀ p, pos (attach p) = if p.2 then -EuclideanSpace.single p.1 1 else EuclideanSpace.single p.1 1) →
    (∀ x : Fin 2 × Bool → Fin m → Bool,
      (if ∀ i : Fin 2, x (i, false) = x (i, true) then (1 : ℂ) else 0) =
        ∑ z : ∀ e : Fin ne, Fin (width e) → Bool,
          ∏ v : Fin nv, tbl v (fun e => z e.1) (fun p => x p.1)) →
    4 * (m : ℝ) ≤ ∑ e : Fin ne, (width e : ℝ) * dist (pos (src e)) (pos (dst e))

/-- Border-VNP diagonalization and Hamiltonian transfer from a genuinely multi-network (`2 ≤ L`)
2D paid crossing identity over `ℂ`. -/
def H2 : Prop :=
 (∃ (m L : ℕ) (cap : ℝ) (nv ne : Fin L → ℕ) (src dst : ∀ a, Fin (ne a) → Fin (nv a))
 (width : ∀ a, Fin (ne a) → ℕ) (attach : ∀ a, Fin 2 × Bool → Fin (nv a))
 (pos : ∀ a, Fin (nv a) → EuclideanSpace ℝ (Fin 2))
 (tbl : ∀ a (v : Fin (nv a)), (∀ e : {e : Fin (ne a) // src a e = v ∨ dst a e = v}, Fin (width a e.1) → Bool) →
 (∀ _ : {p : Fin 2 × Bool // attach a p = v}, Fin m → Bool) → ℂ),
 2 ≤ L ∧ 0 < m ∧ (∀ a v, ‖pos a v‖ ≤ 1) ∧
 (∀ a p, pos a (attach a p) = if p.2 then -EuclideanSpace.single p.1 1 else EuclideanSpace.single p.1 1) ∧
 (∀ a, ∑ e : Fin (ne a), (width a e : ℝ) * dist (pos a (src a e)) (pos a (dst a e)) ≤ cap) ∧
 cap + 4 * (Nat.clog 2 L : ℝ) < 4 * (m : ℝ) ∧
 ∀ x : Fin 2 × Bool → Fin m → Bool, (if ∀ i : Fin 2, x (i, false) = x (i, true) then (1 : ℂ) else 0) =
 ∑ a : Fin L, ∑ z : ∀ e : Fin (ne a), Fin (width a e) → Bool, ∏ v : Fin (nv a), tbl a v (fun e => z e.1) (fun p => x p.1)) →
 ∃ (ε : ℝ) (A b : ℕ) (j : ℕ → ℕ) (f : ∀ n, MvPolynomial (Fin n × Bool) ℂ),
 0 < ε ∧ 0 < A ∧ 0 < b ∧ (∀ n, 2 ≤ j n) ∧ (∀ n, (f n).IsHomogeneous n) ∧
 (∀ᶠ n : ℕ in Filter.atTop, j n ≤ A * n ^ b) ∧
 (∀ n, ∃ p : Fin (j n) × Fin (j n) → (Fin n × Bool) ⊕ ℂ,
 f n = MvPolynomial.aeval (fun e => Sum.elim MvPolynomial.X MvPolynomial.C (p e))
 (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (j n)) => σ.IsCycleOn Set.univ),
 ∏ i : Fin (j n), (MvPolynomial.X (i, σ i) : MvPolynomial (Fin (j n) × Fin (j n)) ℂ))) ∧
 ∀ᶠ n : ℕ in Filter.atTop, ∀ (s : ℕ) (g : Fin s → MvPolynomial (Fin n × Bool) ℂ),
 (∀ i, ∃ p q : MvPolynomial (Fin n × Bool) ℂ, (p.totalDegree ≤ 1 ∨ ∃ a < i, p = g a) ∧
 (q.totalDegree ≤ 1 ∨ ∃ a < i, q = g a) ∧ (g i = p + q ∨ g i = p * q)) →
 (∃ i, MvPolynomial.homogeneousComponent n (g i) = f n) → (2 : ℝ) ^ (n : ℝ) ^ ε ≤ (s : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 hex
  obtain ⟨m, L, cap, nv, ne, src, dst, width, attach, pos, tbl, hm, hnorm, hatt, hcap, hstrict, hten⟩ := hex
  by_cases hL2 : 2 ≤ L
  · exact h2 ⟨m, L, cap, nv, ne, src, dst, width, attach, pos, tbl,
      hL2, hm, hnorm, hatt, hcap, hstrict, hten⟩
  · exfalso
    have hLcases : L = 0 ∨ L = 1 := by omega
    rcases hLcases with rfl | rfl
    · have h0 := hten (fun _ _ => false)
      simp at h0
    · let a0 : Fin 1 := ⟨0, by omega⟩
      have hten0 : ∀ x : Fin 2 × Bool → Fin m → Bool,
          (if ∀ i : Fin 2, x (i, false) = x (i, true) then (1 : ℂ) else 0) =
            ∑ z : ∀ e : Fin (ne a0), Fin (width a0 e) → Bool,
              ∏ v : Fin (nv a0), tbl a0 v (fun e => z e.1) (fun p => x p.1) := by
        intro x
        have hx := hten x
        rw [Fin.sum_univ_one] at hx
        exact hx
      have hlb := h1 m (nv a0) (ne a0) (src a0) (dst a0) (width a0) (attach a0) (pos a0) (tbl a0)
        (hatt a0) hten0
      have hub := hcap a0
      rw [Nat.clog_one_right, Nat.cast_zero, mul_zero, add_zero] at hstrict
      linarith

end OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
