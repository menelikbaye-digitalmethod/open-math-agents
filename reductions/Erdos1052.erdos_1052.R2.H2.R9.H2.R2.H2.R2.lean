import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R2

/-! Decompose odd-part orbits into single-halving runs and exceptional shifts. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R2_H2_R2

/-- Uniform length bound for finite Cunningham chains of the second kind
contained in the residue-one support, written in descending order. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      Odd a → (c = 3^7*139^2 → ∀ p ∈ a.primeFactors, 43 < p) →
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      let T := S.filter (fun p => p % 3 = 1)
      ∀ (x : ℕ → ℕ) (n : ℕ), (∀ i ≤ n, x i ∈ T) →
        (∀ i < n, 1 + x i = 2 * x (i+1)) → n ≤ B

/-- Sparsity of the shifts removing extra powers of two along a single
supported orbit segment. Only the exceptional indices are counted. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      Odd a → (c = 3^7*139^2 → ∀ p ∈ a.primeFactors, 43 < p) →
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      let T := S.filter (fun p => p % 3 = 1)
      let d := fun q : ℕ => ordCompl[2] (1+q)
      ∀ (p n : ℕ), (∀ i ≤ n, d^[i] p ∈ T) →
        ((Finset.range n).filter (fun i => 1 + d^[i] p ≠ 2 * d^[i+1] p)).card ≤ B

lemma count_disjoint_blocks (bad : ℕ → Prop) [DecidablePred bad] (w k : ℕ)
    (hit : ∀ j < k, ∃ i < w, bad (j*w+i)) :
    k ≤ ((Finset.range (k*w)).filter bad).card := by
  classical
  let pick (j : ℕ) := if h : j < k then j*w+(hit j h).choose else 0
  have bounds (j : ℕ) (h : j < k) :
      j*w ≤ pick j ∧ pick j < (j+1)*w ∧ bad (pick j) := by
    have spec := (hit j h).choose_spec
    simp only [pick, dif_pos h, Nat.add_mul, one_mul]
    exact ⟨by omega, by omega, spec.2⟩
  have order (i j : ℕ) (h : i < j) (hj : j < k) : pick i < pick j :=
    ((bounds i (by omega)).2.1).trans_le
      ((Nat.mul_le_mul_right w h).trans (bounds j hj).1)
  have inj : Set.InjOn pick (Finset.range k) := by
    intro i hi j hj he
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((order i j h hj).ne he)
    · exact h
    · exact False.elim ((order j i h hi).ne he.symm)
  have sub : (Finset.range k).image pick ⊆ (Finset.range (k*w)).filter bad := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have h := Finset.mem_range.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((bounds j h).2.1.trans_le (Nat.mul_le_mul_right w h)), (bounds j h).2.2⟩
  simpa only [Finset.card_image_of_injOn inj, Finset.card_range] using Finset.card_le_card sub

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R2.H2 := by
  classical
  intro runs sparse c hc hp
  obtain ⟨L, hL⟩ := runs c hc hp
  obtain ⟨M, hM⟩ := sparse c hc hp
  let w := L+1
  let n := (M+1)*w
  refine ⟨n, ?_⟩
  intro a S b u odd rough ha sc ss hs bal
  let T := S.filter (fun p => p % 3 = 1)
  let d := fun q : ℕ => ordCompl[2] (1+q)
  intro _ p _
  by_contra! stay
  have inside (i : ℕ) (hi : i ≤ n) : d^[i] p ∈ T := stay i hi
  let x := fun i : ℕ => d^[i] p
  let bad := fun i : ℕ => 1 + x i ≠ 2*x (i+1)
  have budget := hM a S odd rough ha sc ss hs bal p n inside
  have hit (j : ℕ) (hj : j < M+1) : ∃ i < w, bad (j*w+i) := by
    by_contra! miss
    have bound : (j+1)*w ≤ n := Nat.mul_le_mul_right w hj
    rw [Nat.add_mul, one_mul] at bound
    have len := hL a S odd rough ha sc ss hs bal (fun i => x (j*w+i)) w
      (fun i hi => inside _ (by omega)) (by
        intro i hi
        simpa [bad, Nat.add_assoc] using miss i hi)
    dsimp [w] at len
    omega
  have count := count_disjoint_blocks bad w (M+1) hit
  change ((Finset.range n).filter bad).card ≤ M at budget
  exact (Nat.not_succ_le_self M) (count.trans budget)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R2_H2_R2
