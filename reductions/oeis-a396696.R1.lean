import OMAStatements.S_oeis_a396696
import Mathlib

/-!
At level L the integer u encodes a candidate constant at precision 1/(L!)².
The finite tests below allow both ends of each prime interval. Compactness
retains the closed inequalities at every level. If the upper end at level k
survives, all later levels are integral and the only possible primes are
their predecessors. A single composite predecessor rules out this endpoint.
-/

namespace OMA.R_oeis_a396696_R1

open Filter Set

/-- Finite nonemptiness of the closed prime intervals inside the seed range [2,3]. -/
def H1 : Prop := ∀ L : ℕ, 0 < L → ∃ u : ℕ,
  2*L.factorial^2 ≤ u ∧ u ≤ 3*L.factorial^2 ∧
  ∀ k : ℕ, 0 < k → k ≤ L → ∃ p : ℕ, p.Prime ∧
    p*L.factorial^2 ≤ u*k.factorial^2 ∧ u*k.factorial^2 ≤ (p+1)*L.factorial^2

/-- Escape from a nonsquare upper endpoint in the seed range. -/
def H2 : Prop := ∀ k p : ℕ, 0 < k → p.Prime → 2*k.factorial^2 ≤ p+1 →
  p+1 ≤ 3*k.factorial^2 → ¬ IsSquare (p+1) →
  ∃ m : ℕ, k < m ∧ ¬ ((p+1)*(m.factorial/k.factorial)^2-1).Prime

lemma closed_limit (blocks : H1) : ∃ C ∈ Icc (2:ℝ) 3, ∀ k : ℕ, 0 < k →
    ∃ p : ℕ, p.Prime ∧ (p:ℝ) ≤ C*(k.factorial:ℝ)^2 ∧ C*(k.factorial:ℝ)^2 ≤ p+1 := by
  classical
  choose u low high cells using fun j : ℕ => blocks (j+1) (by omega)
  let c := fun j => (u j : ℝ) / ((j+1).factorial : ℝ)^2
  have pos (k : ℕ) : (0:ℝ) < (k.factorial:ℝ)^2 := by
    exact_mod_cast Nat.pow_pos (Nat.factorial_pos k)
  have in_range (j) : c j ∈ Icc (2:ℝ) 3 := by
    constructor
    · exact (le_div_iff₀ (pos _)).mpr (by exact_mod_cast low j)
    · exact (div_le_iff₀ (pos _)).mpr (by exact_mod_cast high j)
  obtain ⟨C,hC,φ,hφ,lim⟩ := isCompact_Icc.tendsto_subseq in_range
  refine ⟨C,hC,?_⟩
  intro k hk
  let primes := (Finset.range (3*k.factorial^2+1)).filter Nat.Prime
  let bands : Set ℝ := ⋃ p ∈ primes, Icc (p:ℝ) (p+1)
  have closed : IsClosed bands := isClosed_biUnion_finset (fun _ _ => isClosed_Icc)
  have final : C*(k.factorial:ℝ)^2 ∈ bands := by
    apply closed.mem_of_tendsto (lim.mul_const ((k.factorial:ℝ)^2))
    filter_upwards [eventually_ge_atTop k] with j hj
    have level : k ≤ φ j+1 := (hj.trans (hφ.id_le j)).trans (Nat.le_succ _)
    obtain ⟨p,hp,lo,hi⟩ := cells (φ j) k hk level
    have lower : (p:ℝ) ≤ c (φ j)*(k.factorial:ℝ)^2 := by
      rw [show c (φ j)*(k.factorial:ℝ)^2 =
        (u (φ j):ℝ)*(k.factorial:ℝ)^2 / ((φ j+1).factorial:ℝ)^2 by
          dsimp [c]; ring]
      exact (le_div_iff₀ (pos _)).mpr (by exact_mod_cast lo)
    have upper : c (φ j)*(k.factorial:ℝ)^2 ≤ (p:ℝ)+1 := by
      rw [show c (φ j)*(k.factorial:ℝ)^2 =
        (u (φ j):ℝ)*(k.factorial:ℝ)^2 / ((φ j+1).factorial:ℝ)^2 by
          dsimp [c]; ring]
      exact (div_le_iff₀ (pos _)).mpr (by exact_mod_cast hi)
    have bound : p ≤ 3*k.factorial^2 := by
      exact_mod_cast lower.trans (mul_le_mul_of_nonneg_right (in_range (φ j)).2 (pos _).le)
    have mem : p ∈ primes := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    exact mem_iUnion₂.mpr ⟨p,mem,lower,upper⟩
  obtain ⟨p,hp,hcell⟩ := mem_iUnion₂.mp final
  exact ⟨p,(Finset.mem_filter.mp hp).2,hcell⟩

lemma quotient_ge_two {k m : ℕ} (hk : 0 < k) (hm : k < m) :
    2 ≤ m.factorial/k.factorial := by
  apply (Nat.le_div_iff_mul_le (Nat.factorial_pos _)).mpr
  calc
    2*k.factorial ≤ (k+1)*k.factorial := Nat.mul_le_mul_right _ (by omega)
    _ = (k+1).factorial := (Nat.factorial_succ _).symm
    _ ≤ _ := Nat.factorial_le hm

lemma predecessor {s : ℕ} (hs : 3 ≤ s) : ¬ (s^2-1).Prime := by
  have sqpos : 1 ≤ s^2 := by nlinarith
  have pred := Nat.sub_add_cancel (by omega : 1 ≤ s)
  have fact : s^2-1 = (s-1)*(s+1) := by
    nlinarith [Nat.sub_add_cancel sqpos, congrArg (fun x => x*s) pred]
  rw [fact]
  apply Nat.not_prime_of_dvd_of_lt (dvd_mul_right _ _) (by omega)
  nlinarith

lemma escape (other : H2) {k p : ℕ} (hk : 0 < k) (hp : p.Prime)
    (lo : 2*k.factorial^2 ≤ p+1) (hi : p+1 ≤ 3*k.factorial^2) :
    ∃ m : ℕ, k < m ∧ ¬ ((p+1)*(m.factorial/k.factorial)^2-1).Prime := by
  by_cases square : IsSquare (p+1)
  · obtain ⟨s,hs⟩ := square
    let d := (k+1).factorial/k.factorial
    have hd : 2 ≤ d := quotient_ge_two hk (Nat.lt_succ_self k)
    have hsp : 2 ≤ s := by have := hp.two_le; by_contra! h; interval_cases s <;> omega
    have big : 3 ≤ s*d := by nlinarith
    refine ⟨k+1, Nat.lt_succ_self k, ?_⟩
    change ¬ ((p+1)*d^2-1).Prime
    rw [hs, ← pow_two, ← mul_pow]
    exact predecessor big
  · exact other k p hk hp lo hi square

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396696.main := by
  intro blocks other
  obtain ⟨C,hC,cells⟩ := closed_limit blocks
  refine ⟨C,?_⟩
  intro k hk
  obtain ⟨p,hp,lo,hi⟩ := cells k hk
  refine ⟨p,hp,Int.floor_eq_iff.mpr ⟨by simpa using lo, ?_⟩⟩
  change C*(k.factorial:ℝ)^2 < (p:ℝ)+1
  apply lt_of_le_of_ne hi
  intro endpoint
  have low : 2*k.factorial^2 ≤ p+1 := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hC.1 (sq_nonneg (k.factorial:ℝ))).trans endpoint.le
  have high : p+1 ≤ 3*k.factorial^2 := by
    exact_mod_cast endpoint.ge.trans (mul_le_mul_of_nonneg_right hC.2 (sq_nonneg (k.factorial:ℝ)))
  obtain ⟨m,hm,bad⟩ := escape other hk hp low high
  let d := m.factorial/k.factorial
  let T := (p+1)*d^2
  have hd : 2 ≤ d := quotient_ge_two hk hm
  have mul : d*k.factorial = m.factorial := Nat.div_mul_cancel (Nat.factorial_dvd_factorial hm.le)
  have mulR : (d:ℝ)*(k.factorial:ℝ) = m.factorial := by exact_mod_cast mul
  have value : C*(m.factorial:ℝ)^2 = T := by
    rw [← mulR]
    dsimp [T]
    push_cast
    rw [← endpoint]
    ring
  have composite : ¬ T.Prime := by
    have p2 := hp.two_le
    apply Nat.not_prime_of_dvd_of_lt (m:=p+1) (dvd_mul_right _ _) (by omega)
    change p+1 < (p+1)*d^2
    have : 1 < d^2 := Nat.one_lt_pow (by decide) (by omega)
    nlinarith
  obtain ⟨q,hq,qlo,qhi⟩ := cells m (by omega)
  rw [value] at qlo qhi
  have le : q ≤ T := by exact_mod_cast qlo
  have ge : T ≤ q+1 := by exact_mod_cast qhi
  have cases : q = T ∨ q = T-1 := by omega
  rcases cases with rfl | rfl
  · exact composite hq
  · exact bad hq

end OMA.R_oeis_a396696_R1
