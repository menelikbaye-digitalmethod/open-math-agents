import OMAStatements.S_arxiv_2604_17080
import Mathlib

-- Lemma 3.8, Corollary 3.9 (numerical step) and Proposition 3.19 of arXiv:2604.17080.
-- Write e_k = r * (e_k / r) + e_k % r. Sums of a function of e_k % r are r times the sum over the
-- residues, the sum of floor((s - rho) / r) over the residues is s - r + 1 (induction on s), and
-- the sum of the quotients is r (r - 1) (d - 1) / 2 by the two hypotheses.

namespace OMA.Proof_arxiv_2604_17080

open Finset

theorem shiftSum (r : ℕ) (hr : 0 < r) (s : ℕ) :
    ∑ ρ ∈ range r, ((s : ℤ) - (ρ : ℤ)) / (r : ℤ) = (s : ℤ) - (r : ℤ) + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have hn : ((n + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  induction s with
  | zero =>
    have h2 : ∀ ρ ∈ range (n + 1), (((0 : ℕ) : ℤ) - (ρ : ℤ)) / ((n + 1 : ℕ) : ℤ)
        = (if ρ = 0 then (0 : ℤ) else -1) := by
      intro ρ hρ
      have hlt : ρ < n + 1 := mem_range.mp hρ
      by_cases h0 : ρ = 0
      · simp [h0]
      · rw [if_neg h0]
        exact Int.ediv_eq_neg_one_of_neg_of_le (by omega) (by omega)
    rw [sum_congr rfl h2, sum_ite, sum_const_zero, sum_const]
    have hc : ((range (n + 1)).filter (fun ρ => ¬ ρ = 0)).card = n := by
      have : (range (n + 1)).filter (fun ρ => ¬ ρ = 0) = (range (n + 1)).erase 0 := by
        ext x; simp [and_comm]
      rw [this, card_erase_of_mem (by simp), card_range]; rfl
    rw [hc]; push_cast; simp
  | succ s ih =>
    rw [sum_range_succ] at ih
    rw [sum_range_succ']
    have h1 : ∀ ρ ∈ range n, (((s + 1 : ℕ) : ℤ) - ((ρ + 1 : ℕ) : ℤ)) / ((n + 1 : ℕ) : ℤ)
        = ((s : ℤ) - (ρ : ℤ)) / ((n + 1 : ℕ) : ℤ) := by
      intro ρ _
      congr 1; push_cast; ring
    rw [sum_congr rfl h1]
    have h2 : (((s + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) / ((n + 1 : ℕ) : ℤ)
        = ((s : ℤ) - (n : ℤ)) / ((n + 1 : ℕ) : ℤ) + 1 := by
      have : (((s + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = ((s : ℤ) - (n : ℤ)) + ((n + 1 : ℕ) : ℤ) * 1 := by
        push_cast; ring
      rw [this, Int.add_mul_ediv_left _ _ hn]
    rw [h2]
    push_cast at ih ⊢
    linarith

theorem main_proof : type_of% @OMA.S_arxiv_2604_17080.main := by
  intro r d hr hd e hres hsum
  have hrz : (r : ℤ) ≠ 0 := by positivity
  -- fibrewise summation over residues
  have fib : ∀ F : ℕ → ℤ, ∑ k, F (e k % r) = (r : ℤ) * ∑ ρ ∈ range r, F ρ := by
    intro F
    rw [← sum_fiberwise_of_maps_to (g := fun k => e k % r) (t := range r)
      (fun k _ => mem_range.mpr (Nat.mod_lt _ hr)), mul_sum]
    refine sum_congr rfl fun ρ hρ => ?_
    have : ∀ k ∈ univ.filter (fun k => e k % r = ρ), F (e k % r) = F ρ := by
      intro k hk
      rw [(mem_filter.mp hk).2]
    rw [sum_congr rfl this, sum_const, hres ρ (mem_range.mp hρ)]
    simp
  have hS : 2 * ∑ ρ ∈ range r, (ρ : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
    have h := Finset.sum_range_id_mul_two r
    have h' : ((∑ i ∈ range r, i : ℕ) : ℤ) * 2 = (r : ℤ) * ((r - 1 : ℕ) : ℤ) := by exact_mod_cast h
    rw [Nat.cast_sub hr] at h'
    push_cast at h'
    linarith
  have hmod : ∑ k, ((e k % r : ℕ) : ℤ) = (r : ℤ) * ∑ ρ ∈ range r, (ρ : ℤ) := fib (fun ρ => (ρ : ℤ))
  have hdecomp : ∑ k, (e k : ℤ) = (r : ℤ) * ∑ k, ((e k / r : ℕ) : ℤ) + ∑ k, ((e k % r : ℕ) : ℤ) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have := Nat.div_add_mod (e k) r
    exact_mod_cast this.symm
  have hsumz : 2 * ∑ k, (e k : ℤ) = (r : ℤ) ^ 2 * ((r : ℤ) - 1) * (d : ℤ) := by
    have h' : ((2 * ∑ k, e k : ℕ) : ℤ) = ((r ^ 2 * (r - 1) * d : ℕ) : ℤ) := by rw [hsum]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr] at h'
    push_cast at h'
    linarith
  -- sum of the quotients
  have hQ : 2 * ∑ k, ((e k / r : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) * ((d : ℤ) - 1) := by
    have h1 : (r : ℤ) * (2 * ∑ k, ((e k / r : ℕ) : ℤ))
        = (r : ℤ) * ((r : ℤ) * ((r : ℤ) - 1) * ((d : ℤ) - 1)) := by
      rw [hdecomp, hmod] at hsumz
      linear_combination hsumz - (r : ℤ) * hS
    exact mul_left_cancel₀ hrz h1
  have hfl : ∀ (s : ℕ) (k : Fin (r ^ 2)), ⌊((s : ℚ) - (e k : ℚ)) / (r : ℚ)⌋
      = ((s : ℤ) - ((e k % r : ℕ) : ℤ)) / (r : ℤ) - ((e k / r : ℕ) : ℤ) := by
    intro s k
    have h1 : ((s : ℚ) - (e k : ℚ)) = (((s : ℤ) - (e k : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [h1, Rat.floor_intCast_div_natCast]
    rw [Int.natCast_emod, Int.natCast_ediv, Int.emod_def, ← sub_add,
      Int.add_mul_ediv_left _ _ hrz]
    ring
  have part1 : ∀ s : ℕ, 2 * ∑ k, (⌊((s : ℚ) - (e k : ℚ)) / (r : ℚ)⌋ + 1) =
      2 * (r : ℤ) * ((s : ℤ) + 1) - (r : ℤ) * ((r : ℤ) - 1) * ((d : ℤ) - 1) := by
    intro s
    have h1 : ∑ k, (⌊((s : ℚ) - (e k : ℚ)) / (r : ℚ)⌋ + 1)
        = ∑ k, ((s : ℤ) - ((e k % r : ℕ) : ℤ)) / (r : ℤ) - ∑ k, ((e k / r : ℕ) : ℤ)
          + (r : ℤ) ^ 2 := by
      rw [← sum_sub_distrib]
      have : ((r : ℤ) ^ 2) = ∑ _k : Fin (r ^ 2), (1 : ℤ) := by simp
      rw [this, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by rw [hfl s k]
    have h2 : ∑ k, ((s : ℤ) - ((e k % r : ℕ) : ℤ)) / (r : ℤ)
        = (r : ℤ) * ∑ ρ ∈ range r, ((s : ℤ) - (ρ : ℤ)) / (r : ℤ) :=
      fib (fun ρ => ((s : ℤ) - (ρ : ℤ)) / (r : ℤ))
    rw [h1, h2, shiftSum r hr s]
    linear_combination -hQ
  refine ⟨part1, ?_, ?_⟩
  · intro s hs
    rw [← part1 s]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    apply max_eq_right
    have h1 : (-1 : ℤ) ≤ ⌊((s : ℚ) - (e k : ℚ)) / (r : ℚ)⌋ := by
      rw [Int.le_floor, le_div_iff₀ (by exact_mod_cast hr)]
      have := hs k
      have h3 : ((e k : ℕ) : ℚ) ≤ (s : ℚ) + (r : ℚ) := by exact_mod_cast this.le
      push_cast
      linarith
    linarith
  · intro k
    have hmodN : 2 * ∑ j, e j % r = r ^ 2 * (r - 1) := by
      have h1 : ((2 * ∑ j, e j % r : ℕ) : ℤ) = ((r ^ 2 * (r - 1) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_pow, hmod,
          Nat.cast_ofNat, Nat.cast_one]
        linear_combination (r : ℤ) * hS
      exact_mod_cast h1
    have hk : e k + ∑ j, e j % r ≤ ∑ j, e j + e k % r := by
      rw [← add_sum_erase univ (fun j => e j) (mem_univ k),
        ← add_sum_erase univ (fun j => e j % r) (mem_univ k)]
      have : ∑ j ∈ univ.erase k, e j % r ≤ ∑ j ∈ univ.erase k, e j :=
        sum_le_sum fun j _ => Nat.mod_le _ _
      omega
    have hlt : e k % r < r := Nat.mod_lt _ hr
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hexp : r ^ 2 * (r - 1) * (d' + 1) = r ^ 2 * (r - 1) * d' + r ^ 2 * (r - 1) := by ring
    rw [Nat.add_sub_cancel]
    omega

end OMA.Proof_arxiv_2604_17080

open OMA.Proof_arxiv_2604_17080 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_17080.main := main_proof
