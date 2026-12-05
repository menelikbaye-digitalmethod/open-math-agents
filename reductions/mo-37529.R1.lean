import OMAStatements.S_mo_37529

-- Reduction mo-37529.R1 of Covers of $Z^k$
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_37529_R1

open OMA.S_mo_37529

/-- A finite box coloring whose monochromatic blocks avoid one boundary collar
in each coordinate. Both the coloring and the block labels are finite data. -/
def H1 : Prop :=
  ∀ lam : ℕ, 2 ≤ lam → ∃ c : ℕ, ∀ k : ℕ, ∃ N : ℕ, 2 * lam ≤ N ∧
    ∃ col : (Fin k → Fin (N + 1)) → Fin (c + 1),
    ∃ block : (Fin k → Fin (N + 1)) → Fin ((N + 1) ^ k),
      (∀ u v, col u = col v →
        l1Dist (fun i => ((u i).val : ℤ)) (fun i => ((v i).val : ℤ)) < lam →
        block u = block v) ∧
      (∀ u i,
        (∀ v, col v = col u → block v = block u → lam ≤ (v i).val) ∨
        (∀ v, col v = col u → block v = block u → (v i).val ≤ N - lam))

/-- A nonexpansive fold onto a finite interval, with two families of strips.
Short jumps between lifts avoiding a given collar stay in the same strip. -/
def H2 : Prop :=
  ∀ lam N : ℕ, 2 ≤ lam → 2 * lam ≤ N → ∃ f : ℤ → Fin (N + 1),
    (∀ x y, ((f x).val - (f y).val : ℤ).natAbs ≤ (x - y).natAbs) ∧
    (∀ x y, (x - y).natAbs < lam →
      (lam ≤ (f x).val → lam ≤ (f y).val →
        x / (2 * (N : ℤ)) = y / (2 * (N : ℤ))) ∧
      ((f x).val ≤ N - lam → (f y).val ≤ N - lam →
        (x + (N : ℤ)) / (2 * (N : ℤ)) = (y + (N : ℤ)) / (2 * (N : ℤ))))

private lemma dist_le_of_same_strip {x y shift width : ℤ} (hwidth : 0 < width)
    (h : (x + shift) / width = (y + shift) / width) :
    (x - y).natAbs ≤ width.toNat := by
  have hx := Int.mul_ediv_add_emod (x + shift) width
  have hy := Int.mul_ediv_add_emod (y + shift) width
  rw [h] at hx
  have hxlo := Int.emod_nonneg (x + shift) hwidth.ne'
  have hylo := Int.emod_nonneg (y + shift) hwidth.ne'
  have hxhi := Int.emod_lt_of_pos (x + shift) hwidth
  have hyhi := Int.emod_lt_of_pos (y + shift) hwidth
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_37529.main := by
  classical
  intro hBox hFold lam hlam
  obtain ⟨c, hBox⟩ := hBox lam hlam
  refine ⟨c, fun k => ?_⟩
  obtain ⟨N, hN, col, block, hClose, hCollar⟩ := hBox k
  obtain ⟨f, hContract, hStrip⟩ := hFold lam N hlam hN
  let box (x : Fin k → ℤ) (i : Fin k) : Fin (N + 1) := f (x i)
  let avoidsLow (a : Fin (c + 1)) (b : Fin ((N + 1) ^ k)) (i : Fin k) : Prop :=
    ∀ v, col v = a → block v = b → lam ≤ (v i).val
  let strip (x : Fin k → ℤ) (i : Fin k) : ℤ :=
    (x i + if avoidsLow (col (box x)) (block (box x)) i then 0 else (N : ℤ)) /
      (2 * (N : ℤ))
  let label (x : Fin k → ℤ) := (block (box x), strip x)
  let piece (x : Fin k → ℤ) : ℕ := Encodable.encode (label x)
  have hWidth : (0 : ℤ) < 2 * (N : ℤ) := by omega
  have hWidthNat : (2 * (N : ℤ)).toNat = 2 * N := by omega
  refine ⟨k * (2 * N), col ∘ box, piece, ?_⟩
  intro x y hColor
  change col (box x) = col (box y) at hColor
  have strip_eq_shifts (hBlock : block (box x) = block (box y)) (i : Fin k) :
      (if avoidsLow (col (box x)) (block (box x)) i then (0 : ℤ) else N) =
      (if avoidsLow (col (box y)) (block (box y)) i then (0 : ℤ) else N) := by
    rw [hColor, hBlock]
  constructor
  · intro hPiece
    have hLabel : label x = label y := Encodable.encode_injective hPiece
    have hBlock : block (box x) = block (box y) := congrArg Prod.fst hLabel
    have hStripEq : strip x = strip y := congrArg Prod.snd hLabel
    unfold l1Dist
    calc
      _ ≤ ∑ i : Fin k, (2 * N) := by
        apply Finset.sum_le_sum
        intro i _
        have hi := congrFun hStripEq i
        dsimp only [strip] at hi
        rw [← strip_eq_shifts hBlock i] at hi
        simpa only [hWidthNat] using dist_le_of_same_strip hWidth hi
      _ = k * (2 * N) := by simp
  · intro hPiece
    by_contra! hxy
    have hProjected :
        l1Dist (fun i => ((box x i).val : ℤ))
          (fun i => ((box y i).val : ℤ)) < lam := by
      apply lt_of_le_of_lt _ hxy
      unfold l1Dist
      exact Finset.sum_le_sum fun i _ => hContract (x i) (y i)
    have hBlock := hClose (box x) (box y) hColor hProjected
    have hStripEq : strip x = strip y := by
      funext i
      have hi : (x i - y i).natAbs < lam :=
        lt_of_le_of_lt (Finset.single_le_sum (fun j _ => Nat.zero_le (x j - y j).natAbs)
          (Finset.mem_univ i)) hxy
      dsimp only [strip]
      rw [← strip_eq_shifts hBlock i]
      by_cases hLow : avoidsLow (col (box x)) (block (box x)) i
      · simp only [hLow, if_true, add_zero]
        exact (hStrip (x i) (y i) hi).1 (hLow (box x) rfl rfl)
          (hLow (box y) hColor.symm hBlock.symm)
      · simp only [hLow, if_false]
        have hHigh := (hCollar (box x) i).resolve_left hLow
        exact (hStrip (x i) (y i) hi).2 (hHigh (box x) rfl rfl)
          (hHigh (box y) hColor.symm hBlock.symm)
    apply hPiece
    change Encodable.encode (block (box x), strip x) =
      Encodable.encode (block (box y), strip y)
    rw [hBlock, hStripEq]

end OMA.R_mo_37529_R1
