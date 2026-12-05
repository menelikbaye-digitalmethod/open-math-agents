import OMAReductions.R_Erdos153_erdos_153_R1

namespace Erdos153Bridge

open scoped Pointwise

lemma exists_sidon (n : ℕ) : ∃ A : Finset ℕ, A.card = n ∧ IsSidon (A : Set ℕ) := by
  induction n with
  | zero => exact ⟨∅, rfl, by simp [IsSidon]⟩
  | succ n ih =>
    obtain ⟨A, hA, hS⟩ := ih
    rcases A.eq_empty_or_nonempty with rfl | hne
    · refine ⟨{0}, by simp at hA ⊢; omega, ?_⟩
      simp [IsSidon]
    · obtain ⟨m, hm, hS'⟩ := Finset.IsSidon.exists_insert hne hS
      refine ⟨A ∪ {m}, ?_, by rw [Finset.coe_union, Finset.coe_singleton]; exact hS'⟩
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hm),
        Finset.card_singleton, hA]

lemma card_add_le (A : Finset ℕ) : (A + A).card ≤ A.card * (A.card + 1) / 2 := by
  have hsub : A + A ⊆ A.sym2.image (Sym2.lift ⟨fun a b => a + b, fun a b => add_comm a b⟩) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    exact Finset.mem_image.mpr ⟨s(a, b), Finset.mk_mem_sym2_iff.mpr ⟨ha, hb⟩, rfl⟩
  have h1 := le_trans (Finset.card_le_card hsub) Finset.card_image_le
  rw [Finset.card_sym2, Nat.choose_two_right] at h1
  have : (A.card + 1) * (A.card + 1 - 1) = A.card * (A.card + 1) := by
    rw [Nat.add_sub_cancel, Nat.mul_comm]
  rw [this] at h1
  exact h1

lemma reindex (t : ℕ) (g : Fin t → ℕ) (hg : Monotone g) :
    (∑ i : Set.Ico 1 t, ((g ⟨i, i.2.2⟩ : ℝ) - (g ⟨i - 1, by have := i.2.2; omega⟩ : ℝ)) ^ 2) =
    ((∑ i : Fin (t - 1), (g ⟨i.1 + 1, by omega⟩ - g ⟨i.1, by omega⟩) ^ 2 : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  let e : Fin (t - 1) ≃ Set.Ico 1 t :=
    { toFun := fun i => ⟨i.1 + 1, Set.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      invFun := fun j => ⟨j.1 - 1, by have := Set.mem_Ico.mp j.2; omega⟩
      left_inv := fun i => by ext; simp
      right_inv := fun j => by
        ext
        have := Set.mem_Ico.mp j.2
        simp only
        omega }
  symm
  apply Fintype.sum_equiv e
  intro i
  have hle : g ⟨i.1, by omega⟩ ≤ g ⟨i.1 + 1, by omega⟩ := hg (by simp [Fin.le_def])
  simp only [e, Equiv.coe_fn_mk, Nat.add_sub_cancel]
  rw [Nat.cast_pow, Nat.cast_sub hle]

end Erdos153Bridge

open Filter in
open scoped Pointwise in
theorem OMA.solution : OMA.R_Erdos153_erdos_153_R1.H1 := by
  intro h
  rw [tendsto_atTop]
  intro b
  obtain ⟨M, hM⟩ := exists_nat_ge b
  obtain ⟨N, hN⟩ := h M
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  obtain ⟨A0, hA0, hS0⟩ := Erdos153Bridge.exists_sidon n
  have : Nonempty {A : Finset ℕ | A.card = n ∧ IsSidon (A : Set ℕ)} := ⟨⟨A0, hA0, hS0⟩⟩
  refine le_trans hM ?_
  unfold Erdos153.f
  apply le_ciInf
  rintro ⟨A, hA, hS⟩
  have key := hN n (le_trans (le_max_left _ _) hn) A hA hS
  have hcard := Erdos153Bridge.card_add_le A
  rw [hA] at hcard
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have htpos : 0 < (A + A).card := by
    have : A.Nonempty := Finset.card_pos.mp (by omega)
    exact Finset.card_pos.mpr (Finset.Nonempty.add this this)
  have hre := Erdos153Bridge.reindex (A + A).card
    (fun i => (((A + A).orderIsoOfFin rfl i : ℕ))) (fun i j hij => by
      simpa using ((A + A).orderIsoOfFin rfl).monotone hij)
  simp only at hre ⊢
  rw [hre, le_div_iff₀ (by exact_mod_cast htpos)]
  exact_mod_cast le_trans (Nat.mul_le_mul_left M hcard) key
