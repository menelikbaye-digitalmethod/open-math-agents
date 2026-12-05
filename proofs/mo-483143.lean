import OMAStatements.S_mo_483143

namespace Mo483143Proof

open OMA.S_mo_483143 (below q report conditionalBits coInformation)
open Finset Real

theorem main_proof : ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    (∀ B ∈ F, ∀ C ∈ F, B ∪ C ∈ F) → ∀ A ∈ F,
    q F A = (below F A).card * coInformation (below F A) A := by
  intro n F _ A hA
  have hA_mem : A ∈ below F A := mem_filter.mpr ⟨hA, Subset.rfl⟩
  have hcard_ne : ((below F A).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_pos.mpr ⟨A, hA_mem⟩).ne'
  rw [q, coInformation, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hSA : S ⊆ A := mem_powerset.mp hS
  have hdisj_iff : ∀ b ∈ below F A, Disjoint (A \ S) b ↔ b ⊆ S := by
    intro b hb
    have hbA : b ⊆ A := (mem_filter.mp hb).2
    rw [disjoint_left]
    constructor
    · intro hd x hx
      by_contra hxS
      exact hd (mem_sdiff.mpr ⟨hbA hx, hxS⟩) hx
    · intro hbS x hx hx'
      exact (mem_sdiff.mp hx).2 (hbS hx')
  have hsum :
      ∑ b ∈ below F A,
        logb 2 ((below F A).filter (fun c => report (A \ S) c = report (A \ S) b)).card =
      ∑ b ∈ below F A,
        if b ∈ below F S then logb 2 (below F S).card else 0 := by
    refine sum_congr rfl fun b hb => ?_
    have hbF : b ∈ F := (mem_filter.mp hb).1
    by_cases hbS : b ⊆ S
    · have hb_mem : b ∈ below F S := mem_filter.mpr ⟨hbF, hbS⟩
      rw [if_pos hb_mem]
      have hfilt : (below F A).filter (fun c => report (A \ S) c = report (A \ S) b) = below F S := by
        ext c
        simp only [mem_filter, below]
        constructor
        · rintro ⟨hc, heq⟩
          have hcA := hc.2
          have hdisj : Disjoint (A \ S) c := by
            have hrep_b : report (A \ S) b = none := if_pos ((hdisj_iff b hb).mpr hbS)
            rw [hrep_b] at heq
            unfold report at heq
            split_ifs at heq with hd
            exact hd
          exact ⟨hc.1, (hdisj_iff c (mem_filter.mpr ⟨hc.1, hcA⟩)).mp hdisj⟩
        · rintro ⟨hcF, hcS⟩
          refine ⟨⟨hcF, hcS.trans hSA⟩, ?_⟩
          simp [report, (hdisj_iff b hb).mpr hbS,
            (hdisj_iff c (mem_filter.mpr ⟨hcF, hcS.trans hSA⟩)).mpr hcS]
      rw [hfilt]
    · have hb_nmem : b ∉ below F S := fun h => hbS (mem_filter.mp h).2
      rw [if_neg hb_nmem]
      have hfilt : (below F A).filter (fun c => report (A \ S) c = report (A \ S) b) = {b} := by
        ext c
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨_, heq⟩
          have hrep_b : report (A \ S) b = some b := if_neg (by rwa [hdisj_iff b hb])
          rw [hrep_b] at heq
          unfold report at heq
          split_ifs at heq
          exact Option.some.inj heq
        · rintro rfl
          exact ⟨hb, rfl⟩
      rw [hfilt, card_singleton, Nat.cast_one, logb_one]
  have hterm : ((below F A).card : ℝ) * conditionalBits (below F A) (report (A \ S)) =
      (below F S).card * logb 2 (below F S).card := by
    rw [conditionalBits, mul_div_cancel₀ _ hcard_ne, hsum, ← sum_filter,
      filter_mem_eq_inter]
    have hinter : below F A ∩ below F S = below F S := by
      ext c
      simp only [mem_inter, mem_filter, below]
      exact ⟨fun h => h.2, fun ⟨hcF, hcS⟩ => ⟨⟨hcF, hcS.trans hSA⟩, ⟨hcF, hcS⟩⟩⟩
    rw [hinter, sum_const, nsmul_eq_mul]
  rw [← hterm]
  ring

end Mo483143Proof

theorem OMA.solution : type_of% @OMA.S_mo_483143.main :=
  Mo483143Proof.main_proof
