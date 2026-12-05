import OMAReductions.R_Erdos985_erdos_985_R3_H1_R2_H1_R1

/-! # Prime supports exceeding the baseline in the primitive-root sieve

Delete the obligatory factor two. If two primes r < s remain, the strict
inequality becomes 4rs < 3(r+1)(s+1). Either r=3, or r=5 and s=7. -/
-- Credit: @Aranduil
open Finset
namespace ThreePrimeFactors

private lemma sorted_pair {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (h2 : 2<r) (hlt : r<s)
    (bad : 4*r*s < 3*(r+1)*(s+1)) : r=3 ∨ (r=5 ∧ s=7) := by
  by_cases large : 7≤r
  · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le large
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show 7 ≤ s by omega)
    rw [ha,hb] at bad
    nlinarith only [bad, Nat.zero_le a, Nat.zero_le b, Nat.zero_le (a*b)]
  have possibilities : r=3 ∨ r=5 := by
    interval_cases r <;> first | decide | norm_num1 at hr
  rcases possibilities with h | rfl
  · exact Or.inl h
  · right
    refine ⟨rfl,?_⟩
    have hu : s≤8 := by omega
    interval_cases s <;> first | rfl | norm_num1 at hs

private lemma unordered_pair {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hr2 : 2<r) (hs2 : 2<s)
    (ne : r≠s) (bad : 4*r*s < 3*(r+1)*(s+1)) :
    (∃ z : ℕ, z.Prime ∧ 3<z ∧ ({2,r,s} : Finset ℕ) = {2,3,z}) ∨
    ({2,r,s} : Finset ℕ) = {2,5,7} := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · rcases sorted_pair hr hs hr2 lt bad with rfl | ⟨rfl,rfl⟩
    · exact Or.inl ⟨s,hs,lt,rfl⟩
    · exact Or.inr rfl
  · have swapped : 4*s*r < 3*(s+1)*(r+1) := by simpa only [mul_right_comm] using bad
    rcases sorted_pair hs hr hs2 gt swapped with rfl | ⟨rfl,rfl⟩
    · exact Or.inl ⟨r,hr,gt,by ext x; simp [or_comm, or_left_comm]⟩
    · exact Or.inr (by decide)

/-- Classification of all products that exceed the baseline by a positive amount. -/
theorem classify {F : Finset ℕ} (pr : ∀ r ∈ F, r.Prime) (two : 2∈F) (cap : F.card≤3)
    (bad : 2*(∏ r ∈ F, r) < (∏ r ∈ F, (r+1))) :
    (∃ z : ℕ, z.Prime ∧ 3<z ∧ F={2,3,z}) ∨ F={2,5,7} := by
  let S := F.erase 2
  have decomp : F=insert 2 S := (Finset.insert_erase two).symm
  have count : S.card≤2 := by
    have h := Finset.card_erase_of_mem two
    dsimp [S]
    omega
  have no2 : 2∉S := Finset.notMem_erase _ _
  have ps : ∀ r ∈ S, r.Prime := fun r hr => pr r (Finset.mem_of_mem_erase hr)
  by_cases empty : S.card=0
  · rw [Finset.card_eq_zero.mp empty] at decomp
    simp [decomp] at bad
  by_cases single : S.card=1
  · obtain ⟨r,he⟩ := Finset.card_eq_one.mp single
    rw [he] at decomp no2 ps
    have hp : r.Prime := ps r (by simp)
    have ne : 2≠r := by simpa using no2
    have bound := hp.two_le
    simp [decomp,ne] at bad
    omega
  obtain ⟨r,s,ne,he⟩ := Finset.card_eq_two.mp (show S.card=2 by omega)
  rw [he] at ps no2 decomp
  have hr : r.Prime := ps r (by simp)
  have hs : s.Prime := ps s (by simp)
  have nr : 2≠r := fun h => no2 (by simp [h])
  have ns : 2≠s := fun h => no2 (by simp [h])
  have b : 4*r*s < 3*(r+1)*(s+1) := by
    simp [decomp,nr,ns,ne] at bad
    nlinarith only [bad]
  rw [decomp]
  exact unordered_pair hr hs (by have := hr.two_le; omega) (by have := hs.two_le; omega) ne b

end ThreePrimeFactors

theorem OMA.solution : OMA.R_Erdos985_erdos_985_R3_H1_R2_H1_R1.H1 := by
  intro F pr two cap bad
  exact ThreePrimeFactors.classify pr two cap bad
