import OMAStatements.S_oeis_a085061

/-! Disproof of the two conjectures stated for A085061: the sequence computed from its
definition has `a 24 = a 28 = 594`, so it is not injective. Each of the 28 steps is pinned
down by a decidable certificate (the chosen prime is good, every smaller prime is not, and the
branch taken), checked by the kernel. -/

namespace OMA.P_oeis_a085061

open OMA.S_oeis_a085061

instance (x p y : ℕ) : Decidable (Cand x p y) := by unfold Cand; infer_instance

/-- `Good` with its existential made explicit (the candidate is `x + p` or `x - p`). -/
def GoodD (x : ℕ) (used : List ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ p ∉ used ∧ (Cand x p (x + p) ∨ (p < x ∧ Cand x p (x - p)))

instance (x : ℕ) (used : List ℕ) (p : ℕ) : Decidable (GoodD x used p) := by
  unfold GoodD; infer_instance

lemma good_iff (x : ℕ) (used : List ℕ) (p : ℕ) : Good x used p ↔ GoodD x used p := by
  unfold Good GoodD
  constructor
  · rintro ⟨hp, hu, y, hy0, hyeq, h1, h2⟩
    refine ⟨hp, hu, ?_⟩
    rcases hyeq with hyeq | hyeq
    · left; subst hyeq; exact ⟨hy0, Or.inl rfl, h1, h2⟩
    · right
      refine ⟨by omega, ?_⟩
      have hy : y = x - p := by omega
      subst hy
      exact ⟨hy0, Or.inr hyeq, h1, h2⟩
  · rintro ⟨hp, hu, h | ⟨_, h⟩⟩
    · exact ⟨hp, hu, _, h⟩
    · exact ⟨hp, hu, _, h⟩

open Classical in
lemma find_eq (x : ℕ) (used : List ℕ) (p : ℕ) (hg : GoodD x used p)
    (hmin : ∀ q < p, ¬ GoodD x used q) (hex : ∃ q, Good x used q) : Nat.find hex = p := by
  rw [Nat.find_eq_iff]
  exact ⟨(good_iff x used p).2 hg, fun q hq hgq => hmin q hq ((good_iff x used q).1 hgq)⟩

open Classical in
lemma step_up (x : ℕ) (used : List ℕ) (p : ℕ) (hg : GoodD x used p)
    (hmin : ∀ q < p, ¬ GoodD x used q) (hc : Cand x p (x + p)) :
    step (x, used) = (x + p, p :: used) := by
  have hex : ∃ q, Good x used q := ⟨p, (good_iff x used p).2 hg⟩
  have hf := find_eq x used p hg hmin hex
  unfold step
  rw [dif_pos hex]
  simp only [hf, if_pos hc]

open Classical in
lemma step_down (x : ℕ) (used : List ℕ) (p : ℕ) (hg : GoodD x used p)
    (hmin : ∀ q < p, ¬ GoodD x used q) (hc : ¬ Cand x p (x + p)) :
    step (x, used) = (x - p, p :: used) := by
  have hex : ∃ q, Good x used q := ⟨p, (good_iff x used p).2 hg⟩
  have hf := find_eq x used p hg hmin hex
  unfold step
  rw [dif_pos hex]
  simp only [hf, if_neg hc]

set_option maxRecDepth 100000 in
lemma states : st 24 = (594, [89, 79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) ∧
    st 28 = (594, [107, 103, 101, 97, 89, 79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  have h0 : st 0 = (1, []) := rfl
  have h1 : st 1 = (3, [2]) := by
    rw [show st 1 = step (st 0) from rfl, h0]
    exact step_up 1 [] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 : st 2 = (6, [3, 2]) := by
    rw [show st 2 = step (st 1) from rfl, h1]
    exact step_up 3 [2] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 : st 3 = (19, [13, 3, 2]) := by
    rw [show st 3 = step (st 2) from rfl, h2]
    exact step_up 6 [3, 2] 13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h4 : st 4 = (14, [5, 13, 3, 2]) := by
    rw [show st 4 = step (st 3) from rfl, h3]
    exact step_down 19 [13, 3, 2] 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 : st 5 = (21, [7, 5, 13, 3, 2]) := by
    rw [show st 5 = step (st 4) from rfl, h4]
    exact step_up 14 [5, 13, 3, 2] 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h6 : st 6 = (4, [17, 7, 5, 13, 3, 2]) := by
    rw [show st 6 = step (st 5) from rfl, h5]
    exact step_down 21 [7, 5, 13, 3, 2] 17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h7 : st 7 = (23, [19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 7 = step (st 6) from rfl, h6]
    exact step_up 4 [17, 7, 5, 13, 3, 2] 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h8 : st 8 = (34, [11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 8 = step (st 7) from rfl, h7]
    exact step_up 23 [19, 17, 7, 5, 13, 3, 2] 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h9 : st 9 = (57, [23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 9 = step (st 8) from rfl, h8]
    exact step_up 34 [11, 19, 17, 7, 5, 13, 3, 2] 23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h10 : st 10 = (86, [29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 10 = step (st 9) from rfl, h9]
    exact step_up 57 [23, 11, 19, 17, 7, 5, 13, 3, 2] 29 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h11 : st 11 = (117, [31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 11 = step (st 10) from rfl, h10]
    exact step_up 86 [29, 23, 11, 19, 17, 7, 5, 13, 3, 2] 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h12 : st 12 = (158, [41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 12 = step (st 11) from rfl, h11]
    exact step_up 117 [31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2] 41 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h13 : st 13 = (121, [37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 13 = step (st 12) from rfl, h12]
    exact step_down 158 [41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2] 37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h14 : st 14 = (164, [43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 14 = step (st 13) from rfl, h13]
    exact step_up 121 [37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2] 43 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h15 : st 15 = (211, [47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 15 = step (st 14) from rfl, h14]
    exact step_up 164 [43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2] 47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h16 : st 16 = (264, [53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 16 = step (st 15) from rfl, h15]
    exact step_up 211 [47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2] 53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h17 : st 17 = (205, [59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 17 = step (st 16) from rfl, h16]
    exact step_down 264 [53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2] 59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h18 : st 18 = (266, [61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 18 = step (st 17) from rfl, h17]
    exact step_up 205 [59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2] 61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h19 : st 19 = (199, [67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 19 = step (st 18) from rfl, h18]
    exact step_down 266 [61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2] 67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h20 : st 20 = (270, [71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 20 = step (st 19) from rfl, h19]
    exact step_up 199 [67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2] 71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h21 : st 21 = (353, [83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 21 = step (st 20) from rfl, h20]
    exact step_up 270 [71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2] 83 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h22 : st 22 = (426, [73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 22 = step (st 21) from rfl, h21]
    exact step_up 353 [83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2] 73 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h23 : st 23 = (505, [79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 23 = step (st 22) from rfl, h22]
    exact step_up 426 [73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2] 79 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h24 : st 24 = (594, [89, 79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 24 = step (st 23) from rfl, h23]
    exact step_up 505 [79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2] 89 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h25 : st 25 = (691, [97, 89, 79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 25 = step (st 24) from rfl, h24]
    exact step_up 594 [89, 79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2] 97 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h26 : st 26 = (590, [101, 97, 89, 79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 26 = step (st 25) from rfl, h25]
    exact step_down 691 [97, 89, 79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2] 101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h27 : st 27 = (487, [103, 101, 97, 89, 79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 27 = step (st 26) from rfl, h26]
    exact step_down 590 [101, 97, 89, 79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2] 103 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h28 : st 28 = (594, [107, 103, 101, 97, 89, 79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
    rw [show st 28 = step (st 27) from rfl, h27]
    exact step_up 487 [103, 101, 97, 89, 79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2] 107 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨h24, h28⟩

end OMA.P_oeis_a085061

open OMA.P_oeis_a085061 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a085061.main) := by
  rintro ⟨_, hinj⟩
  have h24 : OMA.S_oeis_a085061.a 24 = 594 := by
    unfold OMA.S_oeis_a085061.a; rw [states.1]
  have h28 : OMA.S_oeis_a085061.a 28 = 594 := by
    unfold OMA.S_oeis_a085061.a; rw [states.2]
  exact absurd (hinj (h24.trans h28.symm)) (by norm_num)
