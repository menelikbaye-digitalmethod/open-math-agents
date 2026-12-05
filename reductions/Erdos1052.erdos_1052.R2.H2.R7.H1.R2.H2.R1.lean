import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R2

/-! Every block longer than an ordinary halving run contains a distinct extra division. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R2_H2_R1

/-- Bound the length of a Cunningham chain of the second kind in a completion. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k * 181^h) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
        let b := 2^a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p^b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p →
        ∀ (x : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, x i ∈ S) →
          (∀ i < k, x i + 1 = 2 * x (i+1)) → k ≤ B

/-- Bound the number of transitions removing extra factors of two along one live path. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k * 181^h) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
        let b := 2^a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p^b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p →
        let d := fun p : ℕ => ordCompl[2] (1+p)
        ∀ p k : ℕ, (∀ i ≤ k, d^[i] p ∈ S) →
          ((Finset.range k).filter (fun i =>
            d^[i] p + 1 ≠ 2 * d^[i+1] p)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R2.H2 := by
  classical
  intro runs jumps c hc hpow hout
  obtain ⟨A, hA⟩ := runs c hc hpow hout
  obtain ⟨B, hB⟩ := jumps c hc hpow hout
  let w := A + 1
  let k := (B+1)*w
  refine ⟨∅, k, by simp, ?_⟩
  intro a S b u ha hcard hsub hs hbal
  dsimp only
  simp only [Finset.notMem_empty, false_implies, implies_true, Finset.filter_true_of_mem]
  intro p hp
  by_contra! live
  let x (i : ℕ) := (fun q : ℕ => ordCompl[2] (1+q))^[i] p
  have mem (i : ℕ) (hi : i ≤ k) : x i ∈ S := by simpa using live i hi
  let E := (Finset.range k).filter (fun i => x i + 1 ≠ 2 * x (i+1))
  have upper : E.card ≤ B := hB a S ha hcard hsub hs hbal p k mem
  have stop (j : ℕ) (hj : j < B+1) :
      ∃ i ∈ E, j*w ≤ i ∧ i < (j+1)*w := by
    have bound : (j+1)*w ≤ k := Nat.mul_le_mul_right w hj
    rw [Nat.add_mul, one_mul] at bound ⊢
    by_contra! absent
    have run := hA a S ha hcard hsub hs hbal (fun t => x (j*w+t)) w
      (fun t ht => mem _ (by omega))
    have len : w ≤ A := run (by
      intro t ht
      change x (j*w+t) + 1 = 2 * x ((j*w+t)+1)
      by_contra bad
      have inside : j*w+t ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), bad⟩
      have := absent _ inside (by omega)
      omega)
    omega
  choose f hf using fun j : Fin (B+1) => stop j j.isLt
  have inj : Function.Injective f := by
    suffices mono : StrictMono f from mono.injective
    intro i j hij
    have sep := Nat.mul_le_mul_right w (show i.val+1 ≤ j.val from hij)
    exact (hf i).2.2.trans_le (sep.trans (hf j).2.1)
  have lower := Finset.card_le_card_of_injOn f
    (s := (Finset.univ : Finset (Fin (B+1)))) (t := E)
    (fun j _ => (hf j).1) inj.injOn
  simp at lower
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R2_H2_R1
