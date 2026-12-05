import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3
import Mathlib

/-!
High-jump chain head and chain length decomposition for simple prime shifts modulo 32
in Erdos problem 1052.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3

/-- Uniform bound on the number of chain heads among simple primes with high 2-adic shift. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧
        ¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q)).card ≤ K

/-- Uniform bound on the length of any high-jump shift chain inside S for a fixed odd core. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) → False

/-- Deduction of the uniform count bound from bounded chain heads and bounded chain length. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H2 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨K, hK⟩ := h1 c hc hpow
  obtain ⟨L, hL⟩ := h2 c hc hpow
  refine ⟨L * K, fun a S ha hS4 hSsub hpS hbal => ?_⟩
  let d : ℕ → ℕ := fun q => ordCompl[2] (1 + q)
  let T : Finset ℕ := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
  let Heads : Finset ℕ := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q ∧
    ¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ d q' = q)
  let A : ℕ → Finset ℕ := fun i =>
    T.filter (fun q => ∃ f : ℕ → ℕ, (∀ j ≤ i, f j ∈ T) ∧
      (∀ j < i, d (f j) = f (j + 1)) ∧ f i = q)
  have hHeads_le : Heads.card ≤ K := hK a S ha hS4 hSsub hpS hbal
  have hA0 : A 0 = T := by
    ext q
    simp only [A, Finset.mem_filter, and_iff_left_iff_imp]
    intro hqT
    exact ⟨fun _ => q, fun _ _ => hqT, fun j hj => by omega, rfl⟩
  have hAL : A L = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro q hq
    obtain ⟨_, f, hfT, hfd, _⟩ := Finset.mem_filter.mp hq
    exact hL a S ha hS4 hSsub hpS hbal f
      (fun j hj => (Finset.mem_filter.mp (hfT j hj)).1)
      (fun j hj => ⟨(Finset.mem_filter.mp (hfT j (by omega))).2.2, hfd j hj⟩)
  have hstep : ∀ i : ℕ, (A i).card ≤ K + (A (i + 1)).card := by
    intro i
    have hsdiff_sub : A i \ A (i + 1) ⊆ Heads.image (d^[i]) := by
      intro q hq
      obtain ⟨hqAi, hqNot⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hqT, f, hfT, hfd, rfl⟩ := Finset.mem_filter.mp hqAi
      have hiter : ∀ j ≤ i, f j = (d^[j]) (f 0) := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          rw [Function.iterate_succ_apply', ← ih (by omega), hfd j (by omega)]
      have hf0_heads : f 0 ∈ Heads := by
        obtain ⟨hf0S, hdf0S, h32f0⟩ := Finset.mem_filter.mp (hfT 0 (Nat.zero_le i))
        refine Finset.mem_filter.mpr ⟨hf0S, hdf0S, h32f0, ?_⟩
        rintro ⟨q', hq'S, h32q', hdq'⟩
        have hq'T : q' ∈ T := Finset.mem_filter.mpr ⟨hq'S, hdq'.symm ▸ hf0S, h32q'⟩
        let g : ℕ → ℕ := fun k => if k = 0 then q' else f (k - 1)
        apply hqNot
        refine Finset.mem_filter.mpr ⟨hqT, g, ?_, ?_, ?_⟩
        · intro k hk
          rcases k with _ | k
          · exact hq'T
          · exact hfT k (by omega)
        · intro k hk
          rcases k with _ | k
          · simpa [g] using hdq'
          · simpa [g] using hfd k (by omega)
        · simp [g]
      exact Finset.mem_image.mpr ⟨f 0, hf0_heads, (hiter i le_rfl).symm⟩
    have hsdiff_le : (A i \ A (i + 1)).card ≤ K :=
      ((Finset.card_le_card hsdiff_sub).trans Finset.card_image_le).trans hHeads_le
    have hunion : A i ⊆ (A i \ A (i + 1)) ∪ A (i + 1) := by
      intro q hq
      by_cases hq1 : q ∈ A (i + 1)
      · exact Finset.mem_union_right _ hq1
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, hq1⟩)
    calc (A i).card
        ≤ ((A i \ A (i + 1)) ∪ A (i + 1)).card := Finset.card_le_card hunion
      _ ≤ (A i \ A (i + 1)).card + (A (i + 1)).card := Finset.card_union_le _ _
      _ ≤ K + (A (i + 1)).card := Nat.add_le_add_right hsdiff_le _
  have hind : ∀ m : ℕ, (A 0).card ≤ m * K + (A m).card := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc (A 0).card
          ≤ m * K + (A m).card := ih
        _ ≤ m * K + (K + (A (m + 1)).card) := Nat.add_le_add_left (hstep m) _
        _ = (m + 1) * K + (A (m + 1)).card := by ring
  have hbound := hind L
  rw [hA0, hAL, Finset.card_empty, add_zero] at hbound
  exact hbound

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3
