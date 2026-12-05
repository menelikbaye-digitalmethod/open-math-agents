import OMAReductions.R_mo_508336_R1

-- Credit: @Cameron-Lyons, @mwiederrecht, @pankovpv
-- uses note #1022909
/-! For each middle vertex x, U and D record edges with label a to the upper and lower
layers. V counts ordered pairs (a,b) for which the move from x to x+a-b loses the upper
edge labelled b or the lower edge labelled a. The sum over x splits the two cases. -/

namespace OMA.R_mo_508336_R1_H1_R1

open OMA.S_mo_508336 Finset
open scoped Classical

/-- Exact finite edge bound when the total variation is small. -/
def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)) (H : SimpleGraph (Fin 3 × ZMod N)),
    H ≤ cyclicGraph A → (SimpleGraph.cycleGraph 4).Free H →
    let U (x a : ZMod N) := H.Adj (2, x + a) (1, x)
    let D (x a : ZMod N) := H.Adj (0, x - a) (1, x)
    let V (x : ZMod N) := ((A ×ˢ A).filter (fun p =>
      (U x p.2 ∧ ¬ U (x + p.1 - p.2) p.2) ∨ (D x p.1 ∧ ¬ D (x + p.1 - p.2) p.1))).card
    ∀ k : ℕ, 1 ≤ k → (∑ x : ZMod N, V x) ≤ N*k*(k-1) →
      H.edgeSet.ncard ≤ N*(A.card+k)

/-- The sparse Sidon density estimate restricted to high total variation. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 0 < n₀ ∧
    ∀ (n N : ℕ) [NeZero N], n₀ ≤ n → n < N → n^2 < 2*N →
    ∀ A : Finset (ZMod N), A.card = n →
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b = c+d → a=c ∨ a=d) →
    ∀ H : SimpleGraph (Fin 3 × ZMod N), H ≤ cyclicGraph A →
      (SimpleGraph.cycleGraph 4).Free H →
      let U (x a : ZMod N) := H.Adj (2, x + a) (1, x)
      let D (x a : ZMod N) := H.Adj (0, x - a) (1, x)
      let V (x : ZMod N) := ((A ×ˢ A).filter (fun p =>
        (U x p.2 ∧ ¬ U (x + p.1 - p.2) p.2) ∨ (D x p.1 ∧ ¬ D (x + p.1 - p.2) p.1))).card
      let k := ⌊ε*(n:ℝ)⌋₊+1
      N*k*(k-1) < (∑ x : ZMod N, V x) →
      (H.edgeSet.ncard:ℝ) ≤ (1/2+ε)*((cyclicGraph A).edgeSet.ncard:ℝ)

theorem main : H1 → H2 → OMA.R_mo_508336_R1.H1 := by
  intro low high ε hε
  obtain ⟨B, hB, hh⟩ := high ε hε
  obtain ⟨L, hL⟩ := exists_nat_gt (1/ε)
  refine ⟨max B L, lt_of_lt_of_le hB (le_max_left _ _), ?_⟩
  intro n N hn hnN hsparse A hA sid H hH hf
  let : NeZero N := ⟨by omega⟩
  let k := ⌊ε*(n:ℝ)⌋₊+1
  let U (x a : ZMod N) := H.Adj (2, x + a) (1, x)
  let D (x a : ZMod N) := H.Adj (0, x - a) (1, x)
  let V (x : ZMod N) := ((A ×ˢ A).filter (fun p =>
    (U x p.2 ∧ ¬ U (x + p.1 - p.2) p.2) ∨ (D x p.1 ∧ ¬ D (x + p.1 - p.2) p.1))).card
  by_cases hv : (∑ x : ZMod N, V x) ≤ N*k*(k-1)
  · have he := low N A H hH hf k (Nat.succ_pos _) hv
    rw [hA] at he
    have hnL : (L:ℝ) ≤ n := by exact_mod_cast (show L ≤ n by omega)
    have hen : 1 ≤ ε*(n:ℝ) := by
      have h := (div_lt_iff₀ hε).mp (hL.trans_le hnL)
      simpa [mul_comm] using h.le
    have hk : (k:ℝ) ≤ 2*(ε*(n:ℝ)) := by
      dsimp [k]
      push_cast
      linarith [Nat.floor_le (show 0 ≤ ε*(n:ℝ) by positivity)]
    rw [OMA.R_mo_508336_R1.cyclicGraph_edgeSet_ncard, hA]
    push_cast
    calc
      (H.edgeSet.ncard:ℝ) ≤ (N:ℝ)*((n:ℝ)+(k:ℝ)) := by exact_mod_cast he
      _ ≤ (N:ℝ)*((n:ℝ)+2*(ε*(n:ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hk _) (by positivity)
      _ = _ := by ring
  · exact hh n N (le_trans (le_max_left _ _) hn) hnN hsparse A hA sid H hH hf (lt_of_not_ge hv)

end OMA.R_mo_508336_R1_H1_R1
