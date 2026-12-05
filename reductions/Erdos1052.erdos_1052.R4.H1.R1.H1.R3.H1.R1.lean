import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3

/-! Rank active cyclotomic indices by the length of a longest divisibility chain. -/
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3_H1_R1

open Polynomial

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    let s := ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p
    let active := ((2 * a).divisors \ a.divisors).filter fun d =>
      ¬ Nat.Coprime ((cyclotomic d ℤ).eval 2).natAbs s
    ∀ T : Finset ℕ, T ⊆ active → (T : Set ℕ).Pairwise (fun x y => x ∣ y ∨ y ∣ x) → T.card ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    let s := ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p
    let active := ((2 * a).divisors \ a.divisors).filter fun d =>
      ¬ Nat.Coprime ((cyclotomic d ℤ).eval 2).natAbs s
    ∀ T : Finset ℕ, T ⊆ active → (T : Set ℕ).Pairwise (fun x y => ¬ x ∣ y) → T.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3.H1 := by
  classical
  rintro ⟨h, hchain⟩ ⟨w, hanti⟩
  refine ⟨w * h, fun n hn => ?_⟩
  let a := n.factorization 2
  let s := ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p
  let active := ((2 * a).divisors \ a.divisors).filter fun d =>
    ¬ Nat.Coprime ((cyclotomic d ℤ).eval 2).natAbs s
  change active.card ≤ w * h
  let chain := fun T : Finset ℕ => (T : Set ℕ).Pairwise (fun x y => x ∣ y ∨ y ∣ x)
  let below := fun d : ℕ => active.powerset.filter fun T =>
    chain T ∧ ∀ x ∈ T, x ∣ d
  let rank := fun d : ℕ => (below d).sup Finset.card
  have strict : ∀ {d e}, e ∈ active → d ∣ e → d ≠ e → rank d < rank e := by
    intro d e he hde hne
    have empty_mem : ∅ ∈ below d := by simp [below, chain]
    obtain ⟨T, hT, hmax⟩ := Finset.exists_mem_eq_sup (below d) ⟨∅, empty_mem⟩ Finset.card
    obtain ⟨hsub, hch, hd⟩ := Finset.mem_filter.mp hT
    have heT : e ∉ T := fun hm => hne (Nat.dvd_antisymm hde (hd e hm))
    have hi : insert e T ∈ below e := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset he (Finset.mem_powerset.mp hsub)), ?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hxe | hxt <;> rcases Finset.mem_insert.mp hy with hye | hyt
        · exact (hxy (hxe.trans hye.symm)).elim
        · exact Or.inr (hxe ▸ (hd y hyt).trans hde)
        · exact Or.inl (hye ▸ (hd x hxt).trans hde)
        · exact hch hxt hyt hxy
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact dvd_refl _
        · exact (hd x hx).trans hde
    have bound := Finset.le_sup (f := Finset.card) hi
    change rank d = T.card at hmax
    rw [Finset.card_insert_of_notMem heT] at bound
    exact hmax ▸ bound
  have maps : ∀ d ∈ active, rank d ∈ Finset.Icc 1 h := by
    intro d hd
    apply Finset.mem_Icc.mpr
    constructor
    · have hm : {d} ∈ below d := by simp [below, chain, hd]
      simpa only [Finset.card_singleton, rank] using (Finset.le_sup (f := Finset.card) hm)
    · apply Finset.sup_le
      intro T hT
      obtain ⟨hs, hc, _⟩ := Finset.mem_filter.mp hT
      exact hchain n hn T (Finset.mem_powerset.mp hs) hc
  have fibers : ∀ k ∈ Finset.Icc 1 h, (active.filter (fun d => rank d = k)).card ≤ w := by
    intro k _
    apply hanti n hn _ (Finset.filter_subset _ _)
    intro d hd e he hne hde
    obtain ⟨_, hdk⟩ := Finset.mem_filter.mp hd
    obtain ⟨hea, hek⟩ := Finset.mem_filter.mp he
    exact (strict hea hde hne).ne (hdk.trans hek.symm)
  simpa using Finset.card_le_mul_card_image_of_maps_to maps w fibers

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3_H1_R1
