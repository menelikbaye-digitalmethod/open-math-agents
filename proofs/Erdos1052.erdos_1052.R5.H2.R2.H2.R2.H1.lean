import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2

/-! Proof of Erdos1052.erdos_1052.R5.H2.R2.H2.R2.H1. -/

namespace OMA.P_Erdos1052_erdos_1052_R5_H2_R2_H2_R2_H1

open Finset
open scoped BigOperators

theorem h1_93588 :
    ∀ (s : Finset ℕ) (f : ℕ → ℕ) (q : ℕ), q.Prime → q ^ 2 ∣ ∏ p ∈ s, f p →
      (∃ p ∈ s, q ^ 2 ∣ f p) ∨
      (∃ p ∈ s, ∃ r ∈ s, p ≠ r ∧ q ∣ f p ∧ q ∣ f r) := by
  intro s f q hq
  induction s using Finset.induction_on with
  | empty =>
    intro h
    simp only [Finset.prod_empty] at h
    have hle : q ^ 2 ≤ 1 := Nat.le_of_dvd (by decide) h
    have := hq.two_le
    nlinarith
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    intro hdvd
    by_cases hqa : q ∣ f a
    · by_cases hq2a : q ^ 2 ∣ f a
      · exact Or.inl ⟨a, Finset.mem_insert_self a t, hq2a⟩
      · right
        rcases hqa with ⟨c, hc⟩
        have hqnc : ¬ q ∣ c := fun ⟨d, hd⟩ => hq2a ⟨d, by rw [hc, hd]; ring⟩
        have hq_prod : q ∣ ∏ p ∈ t, f p := by
          rcases hdvd with ⟨k, hk⟩
          have h1 : q ∣ c * ∏ p ∈ t, f p := by
            refine ⟨k, ?_⟩
            have hmul : q * (c * ∏ p ∈ t, f p) = q * (q * k) := by
              calc q * (c * ∏ p ∈ t, f p) = (q * c) * ∏ p ∈ t, f p := by ring
                _ = f a * ∏ p ∈ t, f p := by rw [← hc]
                _ = q ^ 2 * k := hk
                _ = q * (q * k) := by ring
            exact Nat.eq_of_mul_eq_mul_left hq.pos hmul
          exact (hq.dvd_mul.mp h1).resolve_left hqnc
        obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff _).mp hq_prod
        exact ⟨a, Finset.mem_insert_self a t, r, Finset.mem_insert_of_mem hr,
          fun h => hat (h ▸ hr), ⟨c, hc⟩, hqr⟩
    · have hcop : (q ^ 2).Coprime (f a) := (hq.coprime_iff_not_dvd.mpr hqa).pow_left 2
      have hq2t : q ^ 2 ∣ ∏ p ∈ t, f p := hcop.dvd_of_dvd_mul_left hdvd
      rcases ih hq2t with ⟨p, hp, h2⟩ | ⟨p, hp, r, hr, hne, h1, h2⟩
      · exact Or.inl ⟨p, Finset.mem_insert_of_mem hp, h2⟩
      · exact Or.inr ⟨p, Finset.mem_insert_of_mem hp, r, Finset.mem_insert_of_mem hr, hne, h1, h2⟩

end OMA.P_Erdos1052_erdos_1052_R5_H2_R2_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2.H1 :=
  OMA.P_Erdos1052_erdos_1052_R5_H2_R2_H2_R2_H1.h1_93588
