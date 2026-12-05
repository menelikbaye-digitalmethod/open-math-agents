import OMAStatements.S_arxiv_1910_04459
import Mathlib

lemma OMA.cnt_shift (s : Multiset ℤ) (c n : ℤ) :
    (s.map (fun x => x + c)).count n = s.count (n - c) := by
  have := Multiset.count_map_eq_count' (fun x => x + c) s (add_left_injective c) (n - c)
  simpa using this

lemma OMA.cnt_up (A B : Multiset ℤ) (n : ℤ) :
    (OMA.S_arxiv_1910_04459.up A B).count n
      = (A.count n - B.count n) + min (A.count (n-1)) (B.count (n-1)) := by
  simp [OMA.S_arxiv_1910_04459.up, Multiset.count_add, Multiset.count_sub,
    Multiset.count_inter, OMA.cnt_shift]

lemma OMA.cnt_down (A B : Multiset ℤ) (n : ℤ) :
    (OMA.S_arxiv_1910_04459.down A B).count n
      = (A.count n - B.count n) + min (A.count (n+1)) (B.count (n+1)) := by
  have h := OMA.cnt_shift (A ∩ B) (-1) n
  simp only [sub_neg_eq_add] at h
  simp only [OMA.S_arxiv_1910_04459.down, Multiset.count_add, Multiset.count_sub,
    Multiset.count_inter]
  rw [show (fun x : ℤ => x - 1) = (fun x => x + -1) by funext x; ring, h, Multiset.count_inter]

lemma OMA.down_up (A B : Multiset ℤ) :
    OMA.S_arxiv_1910_04459.down (OMA.S_arxiv_1910_04459.up A B)
      (OMA.S_arxiv_1910_04459.up B A) = A := by
  ext n
  rw [OMA.cnt_down, OMA.cnt_up, OMA.cnt_up, OMA.cnt_up, OMA.cnt_up]
  simp only [add_sub_cancel_right]
  omega

lemma OMA.up_down (C D : Multiset ℤ) :
    OMA.S_arxiv_1910_04459.up (OMA.S_arxiv_1910_04459.down C D)
      (OMA.S_arxiv_1910_04459.down D C) = C := by
  ext n
  rw [OMA.cnt_up, OMA.cnt_down, OMA.cnt_down, OMA.cnt_down, OMA.cnt_down]
  simp only [sub_add_cancel]
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_04459.main := by
  intro A B C D
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨(OMA.down_up A B).symm, (OMA.down_up B A).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨(OMA.up_down C D).symm, (OMA.up_down D C).symm⟩
