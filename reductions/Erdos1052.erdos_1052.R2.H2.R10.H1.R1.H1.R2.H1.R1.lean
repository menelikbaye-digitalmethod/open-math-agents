import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R2_H1_R1

/- A run starts when the preceding term of the second-kind Cunningham chain is absent. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ (a : ℕ) (P : Finset ℕ), Odd a → a.Prime → 53 ≤ a →
    a ∉ ({59,73,83} : Finset ℕ) →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    let F := P.filter fun q => ¬ 3 ∣ q+1
    (F.filter fun q => ¬ ∃ p ∈ F, q = 2*p-1).card ≤ B

def H2 : Prop :=
  ∃ L : ℕ, ∀ (a : ℕ) (P : Finset ℕ), Odd a → a.Prime → 53 ≤ a →
    a ∉ ({59,73,83} : Finset ℕ) →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    let F := P.filter fun q => ¬ 3 ∣ q+1
    ∀ p ∈ F, ∀ n : ℕ, (∀ i ≤ n, 2^i*(p-1)+1 ∈ F) → n ≤ L

lemma trace {F : Finset ℕ} (large : ∀ p ∈ F, 2 ≤ p) (q : ℕ) (hq : q ∈ F) :
    ∃ p ∈ F.filter (fun r => ¬ ∃ t ∈ F, r = 2*t-1), ∃ n : ℕ,
      q = 2^n*(p-1)+1 ∧ ∀ i ≤ n, 2^i*(p-1)+1 ∈ F := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases prev : ∃ t ∈ F, q = 2*t-1
    · obtain ⟨t, ht, eq⟩ := prev
      have := large t ht
      obtain ⟨p,hp,n,hn,run⟩ := ih t (by omega) ht
      have next : q = 2^(n+1)*(p-1)+1 := by
        rw [pow_succ]
        rw [mul_right_comm (2^n) 2 (p-1)]
        omega
      refine ⟨p,hp,n+1,next,?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le hi with h | rfl
      · exact run i (by omega)
      · exact next ▸ hq
    · have := large q hq
      refine ⟨q,Finset.mem_filter.mpr ⟨hq,prev⟩,0,by simp; omega,?_⟩
      intro i hi
      have : i = 0 := by omega
      simpa [this, Nat.sub_add_cancel (show 1 ≤ q by omega)] using hq

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R2.H1 := by
  rintro ⟨B, starts⟩ ⟨L, length⟩
  refine ⟨B*(L+1), ?_⟩
  intro a P odd prime low avoid good balance
  let F := P.filter fun q => ¬ 3 ∣ q+1
  let S := F.filter fun q => ¬ ∃ p ∈ F, q = 2*p-1
  have hs : S.card ≤ B := starts a P odd prime low avoid good balance
  let pairs := S ×ˢ Finset.range (L+1)
  have cover : F ⊆ pairs.image (fun x : ℕ × ℕ => 2^x.2*(x.1-1)+1) := by
    intro q hq
    obtain ⟨p,hp,n,eq,run⟩ := trace (F := F)
      (fun r hr => (good r (Finset.mem_filter.mp hr).1).1.two_le) q hq
    have hn := length a P odd prime low avoid good balance p (Finset.mem_filter.mp hp).1 n run
    exact Finset.mem_image.mpr ⟨(p,n), Finset.mem_product.mpr
      ⟨hp,Finset.mem_range.mpr (by omega)⟩,eq.symm⟩
  calc
    F.card ≤ _ := Finset.card_le_card cover
    _ ≤ pairs.card := Finset.card_image_le
    _ = S.card*(L+1) := by simp [pairs]
    _ ≤ _ := Nat.mul_le_mul_right _ hs

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R2_H1_R1
