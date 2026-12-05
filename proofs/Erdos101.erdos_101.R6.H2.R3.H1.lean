import OMAReductions.R_Erdos101_erdos_101_R6_H2_R3

/-! Fix the first anchor. At each marked point on a line there are exactly
three other lines. Count all of them, first at the fixed anchor and then at
the other marked points of every line that meets it. -/

open EuclideanGeometry Finset OMA.R_Erdos101_erdos_101_R6_H2_R3
open scoped Classical

private abbrev meets (a q : ℝ²) := q 1 = a 0 * q 0 - a 1
private noncomputable abbrev partners (A : Finset ℝ²) (b : ℝ²) (T : Finset ℝ²) :=
  T.biUnion fun q => (A.filter fun a => meets a q).erase b

private lemma trace {A T : Finset ℝ²} {a b : ℝ²} (h : a ∈ partners A b T) :
    a ≠ b ∧ a ∈ A ∧ ∃ q ∈ T, meets a q := by
  simp only [partners, mem_biUnion, mem_erase, mem_filter] at h
  aesop

private lemma count {A Q T : Finset ℝ²} {b : ℝ²} (hb : b ∈ A)
    (hQ : ∀ q ∈ Q, (A.filter fun a => meets a q).card = 4)
    (hs : T ⊆ Q.filter (meets b)) : ((partners A b T).card : ℝ) = 3 * T.card := by
  have hit q (hq : q ∈ T) := mem_filter.mp (hs hq)
  rw [card_biUnion]
  · exact_mod_cast (sum_const_nat fun q hq => by
      rw [card_erase_of_mem (mem_filter.mpr ⟨hb,(hit q hq).2⟩), hQ q (hit q hq).1]).trans (Nat.mul_comm ..)
  · intro q hq r hr hne
    apply disjoint_left.mpr
    intro a ha hc
    simp only [mem_erase,mem_filter] at ha hc
    exact hne (dual_two_lines_inter_unique ha.1 ha.2.2 (hit q hq).2 hc.2.2 (hit r hr).2)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R3.H1 := by
  intro η hη
  refine ⟨η^2, by positivity, ⌈2/η⌉₊, ?_⟩
  intro A Q hN _ hfour hdegree
  have size : 2 ≤ (A.card : ℝ) * η :=
    (div_le_iff₀ hη).mp ((Nat.le_ceil (2 / η)).trans (by exact_mod_cast hN))
  have hA : 0 < A.card := by
    by_contra! z
    norm_num [Nat.le_zero.mp z] at size
  obtain ⟨a,ha⟩ := card_pos.mp hA
  let M (b : ℝ²) := Q.filter (meets b)
  let S := partners A a (M a)
  have large : η*A.card ≤ (S.card : ℝ) := by
    change _ ≤ ((partners A a (M a)).card : ℝ)
    rw [count ha hfour (Subset.rfl : M a ⊆ M a)]
    linarith only [hdegree a ha, size]
  let R (b d : ℝ²) := d ≠ b ∧ ∃ q ∈ M a, ∃ r ∈ M b, q ≠ r ∧ meets b q ∧ meets d r
  have rows b (hb : b ∈ S) : η*A.card ≤ ((A.bipartiteAbove R b).card : ℝ) := by
    obtain ⟨_,hbA,q,hq,hbq⟩ := trace hb
    let T := (M b).erase q
    have sub : partners A b T ⊆ A.bipartiteAbove R b := by
      intro d hd
      have ⟨hdb,hdA,r,hr,hdr⟩ := trace hd
      obtain ⟨hne,hr⟩ := mem_erase.mp hr
      exact mem_filter.mpr ⟨hdA,hdb,q,hq,r,hr,hne.symm,hbq,hdr⟩
    have num : ((M b).card : ℝ) = (T.card : ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one (mem_filter.mpr ⟨(mem_filter.mp hq).1,hbq⟩)).symm
    have bound : ((partners A b T).card : ℝ) ≤ (A.bipartiteAbove R b).card := by exact_mod_cast card_le_card sub
    rw [count hbA hfour (erase_subset _ _ : T ⊆ M b)] at bound
    nlinarith only [bound,num,hdegree b hbA,size]
  obtain ⟨d,hd,hB⟩ : ∃ d ∈ A, η^2*A.card ≤ ((S.bipartiteBelow R d).card : ℝ) := by
    by_contra! h
    have h := card_nsmul_lt_card_nsmul_of_le_of_lt R ⟨a,ha⟩ rows h
    simp only [nsmul_eq_mul] at h
    nlinarith only [h,mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ η*A.card)]
  let B := S.bipartiteBelow R d
  have Bspec b (hb : b ∈ B) := mem_filter.mp hb
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by exact_mod_cast (mul_pos (sq_pos_of_pos hη) (Nat.cast_pos.mpr hA)).trans_le hB)
  have had : a ≠ d := by
    rintro rfl
    obtain ⟨_,q,hq,r,hr,hne,hqb,hra⟩ := (Bspec b hb).2
    exact hne (dual_two_lines_inter_unique (trace (Bspec b hb).1).1
      hqb (mem_filter.mp hq).2 (mem_filter.mp hr).2 hra)
  refine ⟨a,d,ha,hd,had,B,fun b hb => (trace (Bspec b hb).1).2.1,
    fun h => (trace (Bspec a h).1).1 rfl,fun h => (Bspec d h).2.1 rfl,hB,?_⟩
  intro b hb
  obtain ⟨_,q,hq,r,hr,h⟩ := (Bspec b hb).2
  use q,r
  simp only [M, mem_filter] at hq hr
  tauto
