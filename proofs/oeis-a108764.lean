import OMAStatements.S_oeis_a108764
import Mathlib

theorem OMA.encode_eq (r : ℕ × ℕ) (p0 : ℕ) (h : OMA.S_oeis_a108764.validNumerator r p0)
    (hlt : ∀ p < p0, ¬ OMA.S_oeis_a108764.validNumerator r p) :
    OMA.S_oeis_a108764.encode r = p0 * OMA.S_oeis_a108764.partner r p0 := by
  have hs : sInf {p : ℕ | OMA.S_oeis_a108764.validNumerator r p} = p0 := by
    apply le_antisymm (Nat.sInf_le h)
    by_contra hc
    have hm : sInf {p : ℕ | OMA.S_oeis_a108764.validNumerator r p} ∈ {p : ℕ | OMA.S_oeis_a108764.validNumerator r p} := Nat.sInf_mem ⟨p0, h⟩
    exact hlt _ (Nat.lt_of_not_le hc) hm
  have h0 : p0 ≠ 0 := by rintro rfl; exact Nat.not_prime_zero h.1
  unfold OMA.S_oeis_a108764.encode
  simp only [hs, h0, if_false]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a108764.main) := by
  intro hmain
  have hpp : OMA.S_oeis_a108764.positivePairs = [(1,1),(2,1),(3,2),(3,1),(4,3),(5,2),(5,3),(4,1),(5,4),(7,3),(8,5),(7,2),(7,5),(8,3),(7,4),(5,1)] := by
    decide
  have hall : ∀ r ∈ OMA.S_oeis_a108764.positivePairs, OMA.S_oeis_a108764.encode r ∈ OMA.S_oeis_a108764.semiprimes := by
    rw [hpp]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [OMA.encode_eq _ 2 (by decide +kernel) (by decide +kernel)]; decide +kernel
    · rw [OMA.encode_eq _ 5 (by decide +kernel) (by decide +kernel)]; decide +kernel
    · rw [OMA.encode_eq _ 5 (by decide +kernel) (by decide +kernel)]; decide +kernel
    · rw [OMA.encode_eq _ 11 (by decide +kernel) (by decide +kernel)]; decide +kernel
    · rw [OMA.encode_eq _ 3 (by decide +kernel) (by decide +kernel)]; decide +kernel
    · rw [OMA.encode_eq _ 19 (by decide +kernel) (by decide +kernel)]; decide +kernel
    · rw [OMA.encode_eq _ 19 (by decide +kernel) (by decide +kernel)]; decide +kernel
    · rw [OMA.encode_eq _ 11 (by decide +kernel) (by decide +kernel)]; decide +kernel
    · rw [OMA.encode_eq _ 29 (by decide +kernel) (by decide +kernel)]; decide +kernel
    · rw [OMA.encode_eq _ 13 (by decide +kernel) (by decide +kernel)]; decide +kernel
    · rw [OMA.encode_eq _ 31 (by decide +kernel) (by decide +kernel)]; decide +kernel
    · rw [OMA.encode_eq _ 13 (by decide +kernel) (by decide +kernel)]; decide +kernel
    · rw [OMA.encode_eq _ 41 (by decide +kernel) (by decide +kernel)]; decide +kernel
    · rw [OMA.encode_eq _ 7 (by decide +kernel) (by decide +kernel)]; decide +kernel
    · rw [OMA.encode_eq _ 13 (by decide +kernel) (by decide +kernel)]; decide +kernel
    · rw [OMA.encode_eq _ 19 (by decide +kernel) (by decide +kernel)]; decide +kernel
  rw [List.filter_eq_self.mpr (by simpa using hall), hpp] at hmain
  simp at hmain
