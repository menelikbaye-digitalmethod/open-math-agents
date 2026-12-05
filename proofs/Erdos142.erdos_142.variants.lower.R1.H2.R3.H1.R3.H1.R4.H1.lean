import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R4

namespace OMA.S142pd

theorem sum_filter_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (U A : Finset G) :
    ∑ s : G, (U.filter (fun x => x + s ∈ A)).card = U.card * A.card := by
  have h : ∀ x ∈ U, (∑ s : G, if x + s ∈ A then 1 else 0) = A.card := by
    intro x _
    rw [← Finset.card_filter]
    apply Finset.card_bij (fun s _ => x + s)
    · intro s hs
      simpa using hs
    · intro a _ b _ hab
      exact add_left_cancel hab
    · intro b hb
      exact ⟨b - x, by simp [hb], by simp⟩
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_congr rfl h]
  simp

theorem exists_pop {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (hG : 2 ≤ Fintype.card G) :
    ∃ d : G, d ≠ 0 ∧
      A.card * (A.card - 1) ≤ Fintype.card G * (A.filter (fun x => x + d ∈ A)).card := by
  have hsum := sum_filter_card A A
  have h0 : (A.filter (fun x => x + (0 : G) ∈ A)).card = A.card := by
    congr 1
    apply Finset.filter_true_of_mem
    intro x hx
    simpa using hx
  have hsplit : (A.filter (fun x => x + (0 : G) ∈ A)).card
      + ∑ s ∈ (Finset.univ : Finset G).erase 0, (A.filter (fun x => x + s ∈ A)).card
      = ∑ s : G, (A.filter (fun x => x + s ∈ A)).card :=
    Finset.add_sum_erase Finset.univ (fun s : G => (A.filter (fun x => x + s ∈ A)).card)
      (Finset.mem_univ 0)
  rw [h0, hsum] at hsplit
  have hS : ∑ s ∈ (Finset.univ : Finset G).erase 0, (A.filter (fun x => x + s ∈ A)).card
      = A.card * (A.card - 1) := by
    rw [Nat.mul_sub_one]
    omega
  have hcard : ((Finset.univ : Finset G).erase 0).card = Fintype.card G - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hne : ((Finset.univ : Finset G).erase 0).Nonempty := by
    rw [← Finset.card_pos, hcard]
    omega
  have hle : ∑ _s ∈ (Finset.univ : Finset G).erase 0, A.card * (A.card - 1)
      ≤ ∑ s ∈ (Finset.univ : Finset G).erase 0,
        Fintype.card G * (A.filter (fun x => x + s ∈ A)).card := by
    rw [Finset.sum_const, hcard, smul_eq_mul, ← Finset.mul_sum, hS]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  obtain ⟨d, hd, hdle⟩ := Finset.exists_le_of_sum_le hne hle
  exact ⟨d, Finset.ne_of_mem_erase hd, hdle⟩

end OMA.S142pd

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R4.H1 := by
  classical
  intro p hp hp5 A hA
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨d, hd, hpop⟩ := OMA.S142pd.exists_pop A (by rw [ZMod.card]; omega)
  rw [ZMod.card] at hpop
  have hkey := OMA.S142pd.sum_filter_card (A.filter (fun x => x + d ∈ A)) A
  simp only [Finset.filter_filter] at hkey
  refine ⟨d, hd, ?_, ?_⟩
  · convert hpop using 2
  · have hgoal : (A.card * (A.card - 1)) ^ 2
        ≤ p * A.card * ((A.filter (fun x => x + d ∈ A)).card * A.card) :=
      calc (A.card * (A.card - 1)) ^ 2
          = (A.card * (A.card - 1)) * (A.card * (A.card - 1)) := sq _
        _ ≤ (p * (A.filter (fun x => x + d ∈ A)).card) * (A.card * A.card) :=
            Nat.mul_le_mul hpop (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        _ = p * A.card * ((A.filter (fun x => x + d ∈ A)).card * A.card) := by ring
    rw [← hkey] at hgoal
    convert hgoal using 2
