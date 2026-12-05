import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R1

open OMA.R_Erdos142_erdos_142_variants_lower_R42

/-- The infinite-set reciprocal-sum conjecture for odd lengths. -/
def H1 : Prop := by
  classical
  exact
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∀ A : Set ℕ, A.IsAPOfLengthFree k →
    Summable (fun x : ℕ => if x ∈ A then (x : ℝ)⁻¹ else 0)

/-- A fixed finite prefix can be extended while retaining a fixed fraction
of the reciprocal mass of any progression-free test set. An affine copy in
a residue class disjoint from the prefix provides the new terms. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ P : Finset ℕ, (P : Set ℕ).IsAPOfLengthFree k →
    ∃ D : ℝ, 0 < D ∧ ∀ S : Finset ℕ, (S : Set ℕ).IsAPOfLengthFree k →
      ∃ T : Finset ℕ, P ⊆ T ∧ (T : Set ℕ).IsAPOfLengthFree k ∧
        (∑ x ∈ S, (x : ℝ)⁻¹) ≤ D * ∑ x ∈ T, (x : ℝ)⁻¹

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1.H1 := by
  classical
  intro hinf hglue k hk hodd
  by_contra! hu
  let F := {S : Finset ℕ // (S : Set ℕ).IsAPOfLengthFree k}
  have extend (P : F) (n : ℕ) : ∃ T : F, P.val ⊆ T.val ∧
      (n : ℝ) ≤ ∑ x ∈ T.val, (x : ℝ)⁻¹ := by
    obtain ⟨D, hD, h⟩ := hglue k hk P.val P.property
    obtain ⟨S, hS, hs⟩ := hu (D * n)
    obtain ⟨T, hPT, hT, ht⟩ := h S hS
    exact ⟨⟨T, hT⟩, hPT, ((mul_lt_mul_iff_right₀ hD).mp (hs.trans_le ht)).le⟩
  obtain ⟨S, hS, _⟩ := hu 0
  let B : ℕ → F := Nat.rec ⟨S, hS⟩ fun n P => (extend P (n+1)).choose
  have step (n : ℕ) := (extend (B n) (n+1)).choose_spec
  have monoB : Monotone (fun n => (B n).val) :=
    monotone_nat_of_le_succ fun n => (step n).1
  let A : Set ℕ := {x | ∃ n, x ∈ (B n).val}
  have free : A.IsAPOfLengthFree k := by
    apply (apFree_iff (by omega : 1 < k)).2
    rintro ⟨a, d, hd, hall⟩
    choose j hj using fun i : Fin k => (hall i i.isLt : ∃ n, a + ↑i * d ∈ (B n).val)
    let N := Finset.univ.sup j
    apply (apFree_iff (by omega : 1 < k)).1 (B N).property
    refine ⟨a, d, hd, fun i hi => ?_⟩
    exact monoB (Finset.le_sup (f := j) (Finset.mem_univ (⟨i, hi⟩ : Fin k))) (hj ⟨i, hi⟩)
  let f (x : ℕ) : ℝ := if x ∈ A then (x : ℝ)⁻¹ else 0
  have hf : Summable f := hinf k hk hodd A free
  obtain ⟨n, hn⟩ := exists_nat_gt (∑' x, f x)
  have hb := hf.sum_le_tsum (B (n+1)).val (fun x _ => by dsimp [f]; split <;> positivity)
  have he : ∀ x ∈ (B (n+1)).val, f x = (x : ℝ)⁻¹ :=
    fun x hx => if_pos (show x ∈ A from ⟨n+1, hx⟩)
  rw [Finset.sum_congr rfl he] at hb
  have hm : ((n+1 : ℕ) : ℝ) ≤ ∑ x ∈ (B (n+1)).val, (x : ℝ)⁻¹ := (step n).2
  push_cast at hm
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R1
