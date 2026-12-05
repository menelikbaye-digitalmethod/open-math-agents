import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1

/-! Separate the first open order from the known finite range and the tail. -/

namespace ButsonSignedBlockCompression

open ButsonHadamardMatrix

private noncomputable def phase (a b : ℤ) : ℂ :=
  ⟨((a : ℝ) + b) / 2, ((b : ℝ) - a) / 2⟩

private lemma phase_root {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (phase a b)^4 = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rw [show phase 1 1 = 1 by apply Complex.ext <;> norm_num [phase]]
    norm_num
  · rw [show phase 1 (-1) = -Complex.I by apply Complex.ext <;> norm_num [phase]]
    simp [pow_succ]
  · rw [show phase (-1) 1 = Complex.I by apply Complex.ext <;> norm_num [phase]]
    exact Complex.I_pow_four
  · rw [show phase (-1) (-1) = -1 by apply Complex.ext <;> norm_num [phase]]
    norm_num

private lemma gram_re (a b c d : ℤ) :
    (phase a b * star (phase c d)).re = (((a*c + b*d : ℤ) : ℝ) / 2) := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    phase, Int.cast_add, Int.cast_mul]
  ring

private lemma gram_im (a b c d : ℤ) :
    (phase a b * star (phase c d)).im = (((b*c - a*d : ℤ) : ℝ) / 2) := by
  simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    phase, Int.cast_sub, Int.cast_mul]
  ring

/-- The two real blocks of a doubled sign matrix give quaternary entries.
The real and imaginary row identities are exactly the two block Gram conditions. -/
theorem of_blocks {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ)
    (signs : ∀ i j, (A i j = 1 ∨ A i j = -1) ∧ (B i j = 1 ∨ B i j = -1))
    (reGram : ∀ i k, (∑ j : Fin n, (A i j * A k j + B i j * B k j)) =
      if i = k then 2 * (n : ℤ) else 0)
    (imGram : ∀ i k, (∑ j : Fin n, (B i j * A k j - A i j * B k j)) = 0) :
    ∃ M, IsButsonHadamard (n := n) 4 M := by
  let M : Matrix (Fin n) (Fin n) ℂ := fun i j => phase (A i j) (B i j)
  refine ⟨M, by decide, fun i j => phase_root (signs i j).1 (signs i j).2, ?_⟩
  ext i k
  change (∑ j, phase (A i j) (B i j) * star (phase (A k j) (B k j))) = _
  apply Complex.ext
  · simp only [Complex.re_sum, gram_re, ← Finset.sum_div, ← Int.cast_sum, reGram]
    by_cases hik : i = k
    · subst k
      simp [Matrix.smul_apply]
    · simp [Matrix.smul_apply, hik]
  · simp only [Complex.im_sum, gram_im, ← Finset.sum_div, ← Int.cast_sum, imGram]
    by_cases hik : i = k
    · subst k
      simp [Matrix.smul_apply]
    · simp [Matrix.smul_apply, hik]

end ButsonSignedBlockCompression

namespace ButsonPaleyRotation

set_option maxHeartbeats 1200000 in
theorem blocks {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (h3 : Fintype.card F % 4 = 3) {n : ℕ} (hn : Fintype.card F + 1 = 2*n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, (A i j=1 ∨ A i j= -1) ∧ (B i j=1 ∨ B i j= -1)) ∧
      (∀ i k, (∑ j : Fin n, (A i j*A k j + B i j*B k j)) =
        if i=k then 2*(n:ℤ) else 0) ∧
      ∀ i k, (∑ j : Fin n, (B i j*A k j - A i j*B k j))=0 := by
  classical
  let T := {x : F // IsSquare x}
  have hneg : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (fun h => FiniteField.isSquare_neg_one_iff.mp h h3)
  have negc (x : F) : quadraticChar F (-x) = -(quadraticChar F x) := by
    rw [← neg_one_mul, map_mul, hneg, neg_one_mul]
  have c1 (x : T) (hx : (x:F) ≠ 0) : quadraticChar F (x:F) = 1 :=
    (quadraticChar_one_iff_isSquare hx).mpr x.property
  have cinv (x : F) (hx : x≠0) : quadraticChar F x⁻¹ = quadraticChar F x := by
    have e : quadraticChar F x * quadraticChar F x⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hx,map_one]
    rcases quadraticChar_dichotomy hx with h|h <;> rw [h] at e ⊢ <;> linarith
  have opp (x : F) (hx : x ≠ 0) : IsSquare (-x⁻¹) ↔ ¬IsSquare x := by
    rw [← quadraticChar_one_iff_isSquare (neg_ne_zero.mpr (inv_ne_zero hx)),
      ← quadraticChar_neg_one_iff_not_isSquare, negc, cinv x hx]
    omega
  let r (x : T) : Option F := if (x:F)=0 then none else some (-(x:F)⁻¹)
  let l (x : T) : Option F := some (x:F)
  let f : T ⊕ T → Option F := Sum.elim l r
  have fi : Function.Injective f := by
    intro x y he
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext (Option.some.inj he))
    · change some (x:F) = r y at he
      by_cases hy : (y:F)=0
      · simp [r,hy] at he
      · have h : (x:F) = -(y:F)⁻¹ := by simpa [r,hy] using he
        exact ((opp _ hy).mp (h ▸ x.property) y.property).elim
    · change r x = some (y:F) at he
      by_cases hx : (x:F)=0
      · simp [r,hx] at he
      · have h : (y:F) = -(x:F)⁻¹ := by simpa [r,hx] using he.symm
        exact ((opp _ hx).mp (h ▸ y.property) x.property).elim
    · change r x = r y at he
      by_cases hx : (x:F)=0 <;> by_cases hy : (y:F)=0
      · exact congrArg Sum.inr (Subtype.ext (hx.trans hy.symm))
      · simp [r,hx,hy] at he
      · simp [r,hx,hy] at he
      · exact congrArg Sum.inr (Subtype.ext (by simpa [r,hx,hy] using he))
  have fs : Function.Surjective f := by
    rintro (_|x)
    · exact ⟨.inr ⟨0,IsSquare.zero⟩, by simp [f,r]⟩
    · by_cases hx : IsSquare x
      · exact ⟨.inl ⟨x,hx⟩,rfl⟩
      · have hn : x≠0 := fun h => hx (h ▸ IsSquare.zero)
        exact ⟨.inr ⟨-x⁻¹,(opp x hn).mpr hx⟩, by simp [f,r,hn]⟩
  let e := Equiv.ofBijective f ⟨fi,fs⟩
  have cardT : Fintype.card T = n := by
    have h := Fintype.card_congr e
    change Fintype.card (T ⊕ T) = Fintype.card (Option F) at h
    simp only [Fintype.card_sum, Fintype.card_option] at h
    omega
  let C : Option F → Option F → ℤ
    | none,none => 0
    | none,some _ => -1
    | some _,none => 1
    | some i,some j => quadraticChar F (i-j)
  have skew (i j : Option F) : C i j = -C j i := by
    rcases i with _|i <;> rcases j with _|j <;> simp only [C] <;> first
      | rw [← negc, neg_sub]
      | norm_num
  have cg (i k : Option F) : (∑ j, C i j*C k j) =
      if i=k then (Fintype.card F:ℤ) else 0 := by
    have sum0 (x : F) : (∑ t, quadraticChar F (x-t)) = 0 :=
      (Equiv.sum_comp (Equiv.subLeft x) (quadraticChar F)).trans (quadraticChar_sum_zero hF)
    rcases i with _|i <;> rcases k with _|k
    · simp [Fintype.sum_option,C]
    · simpa [Fintype.sum_option,C, Finset.sum_neg_distrib] using sum0 k
    · simpa [Fintype.sum_option,C, Finset.sum_neg_distrib] using sum0 i
    · simp only [Fintype.sum_option, C, mul_one, QuaternaryPaley.correlation hF, Option.some.injEq]
      split_ifs <;> omega
  let H (i j : Option F) := C i j + (if i=j then 1 else 0)
  have gram (i k : Option F) : (∑ j, H i j * H k j) = if i=k then 2*(n:ℤ) else 0 := by
    have hnk : (Fintype.card F:ℤ)+1 = 2*(n:ℤ) := by exact_mod_cast hn
    simp only [H, add_mul, mul_add, Finset.sum_add_distrib, cg, mul_ite, ite_mul,
      mul_one, one_mul, mul_zero, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h := skew i k
    by_cases he : i=k <;> simp [he] at h ⊢ <;> omega
  let A (i j : T) := quadraticChar F ((i:F)-(j:F)) + if i=j then 1 else 0
  let B (i j : T) := quadraticChar F (1+(i:F)*(j:F))
  have dnon (i j : T) : 1+(i:F)*(j:F) ≠ 0 := by
    intro h
    have hij : (i:F)*(j:F) = -1 := by linear_combination h
    have hh : IsSquare (-1:F) := hij ▸ i.property.mul j.property
    exact FiniteField.isSquare_neg_one_iff.mp hh h3
  have lL (i j : T) : H (l i) (l j) = A i j := by
    simp [H,C,A,l,Subtype.coe_inj]
  have lR (i j : T) : H (l i) (r j) = B i j := by
    have hn : l i ≠ r j := fun h => Sum.inl_ne_inr (fi (show f (.inl i)=f (.inr j) from h))
    simp only [H, if_neg hn, add_zero]
    by_cases hj : (j:F)=0
    · simp [r,l,B,C,hj]
    · simp only [r,l,if_neg hj,C,B, sub_neg_eq_add]
      have split : (i:F)+(j:F)⁻¹ = (1+(i:F)*(j:F))*(j:F)⁻¹ := by field_simp; ring
      rw [split, map_mul, cinv _ hj, c1 _ hj, mul_one]
  have rL (i j : T) : H (r i) (l j) = -B i j := by
    have hn : l j ≠ r i := fun h => Sum.inl_ne_inr (fi (show f (.inl j)=f (.inr i) from h))
    have h := lR j i
    simp only [H,if_neg hn,add_zero] at h
    simp only [H,if_neg hn.symm,add_zero,skew (r i) (l j),h,B,mul_comm (i:F)]
  have rR (i j : T) : H (r i) (r j) = A i j := by
    have hinj : Function.Injective r := fun _ _ h => Sum.inr.inj (fi (show f (.inr _)=f (.inr _) from h))
    simp only [H,hinj.eq_iff,A]
    congr 1
    by_cases hi : (i:F)=0 <;> by_cases hj : (j:F)=0
    · simp [r,hi,hj,C]
    · simp [r,hi,hj,C,negc,c1 j hj]
    · simp [r,hi,hj,C,c1 i hi]
    · simp only [r,if_neg hi,if_neg hj,C]
      have split : (-(i:F)⁻¹)-(-(j:F)⁻¹) = ((i:F)-(j:F))*((i:F)⁻¹*(j:F)⁻¹) := by field_simp; ring
      rw [split,map_mul,map_mul,cinv _ hi,cinv _ hj,c1 _ hi,c1 _ hj]; ring
  have hs (i j : T) : (A i j=1 ∨ A i j= -1) ∧ (B i j=1 ∨ B i j= -1) := by
    refine ⟨?_,quadraticChar_dichotomy (dnon i j)⟩
    by_cases h : i=j
    · simp [A,h]
    · simpa [A,h] using quadraticChar_dichotomy (sub_ne_zero.mpr (fun hh => h (Subtype.ext hh)) :
        (i:F)-(j:F) ≠ 0)
  have re (i k : T) : (∑ j, (A i j*A k j + B i j*B k j)) = if i=k then 2*(n:ℤ) else 0 := by
    have h := (Equiv.sum_comp e (fun j => H (l i) j*H (l k) j)).trans (gram (l i) (l k))
    rw [Fintype.sum_sum_type] at h
    change (∑ j, H (l i) (l j)*H (l k) (l j)) + (∑ j, H (l i) (r j)*H (l k) (r j)) = _ at h
    simpa [lL,lR,Finset.sum_add_distrib,l,Subtype.coe_inj] using h
  have im (i k : T) : (∑ j, (B i j*A k j - A i j*B k j)) = 0 := by
    have hn : l i ≠ r k := fun h => Sum.inl_ne_inr (fi (show f (.inl i)=f (.inr k) from h))
    have h := (Equiv.sum_comp e (fun j => H (l i) j*H (r k) j)).trans (gram (l i) (r k))
    rw [Fintype.sum_sum_type, if_neg hn] at h
    change (∑ j, H (l i) (l j)*H (r k) (l j)) + (∑ j, H (l i) (r j)*H (r k) (r j)) = 0 at h
    simp only [lL,lR,rL,rR,mul_neg,Finset.sum_neg_distrib] at h
    rw [Finset.sum_sub_distrib]
    linear_combination h
  let u : Fin n ≃ T := Fintype.equivOfCardEq (by simpa using cardT.symm)
  refine ⟨fun i j => A (u i) (u j), fun i j => B (u i) (u j), fun i j => hs (u i) (u j), ?_, ?_⟩
  · intro i k
    rw [Equiv.sum_comp u (fun j => A (u i) j*A (u k) j + B (u i) j*B (u k) j), re]
    simp only [u.injective.eq_iff]
  · intro i k
    rw [Equiv.sum_comp u (fun j => B (u i) j*A (u k) j - A (u i) j*B (u k) j), im]

end ButsonPaleyRotation

theorem ButsonPaleyRotation.prime_power (m p k : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : 0 < k) (he : p ^ k + 1 = 4*m) :
    ∃ M, ButsonHadamardMatrix.IsButsonHadamard (n := 2*m) 4 M := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let : Fintype F := Fintype.ofFinite F
  have hF : ringChar F ≠ 2 := by rw [ringChar.eq F p]; exact hp2
  have card : Fintype.card F = p ^ k :=
    Fintype.card_eq_nat_card.trans (GaloisField.card p k hk.ne')
  have modFour : Fintype.card F % 4 = 3 := by rw [card]; omega
  have order : Fintype.card F + 1 = 2 * (2 * m) := by rw [card]; omega
  obtain ⟨A, B, signs, realGram, imagGram⟩ := ButsonPaleyRotation.blocks hF modFour order
  exact ButsonSignedBlockCompression.of_blocks A B signs realGram imagGram

namespace ButsonTwoPaleyFrontier

/-- Below the cutoff, the two Paley families leave twenty-four half-orders. -/
lemma remaining {m : ℕ} (hm : 1 < m) (odd : Odd m) (bound : m ≤ 165)
    (direct : ¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 2 * m)
    (half : ¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 4 * m) :
    m ∈ ({23, 29, 39, 43, 47, 59, 65, 67, 73, 81, 89, 93, 101, 103, 107, 109, 113, 119, 127, 133, 149, 151, 153, 163} : Finset ℕ) := by
  let table : List (ℕ × ℕ × ℕ × Bool) := [(3, 5, 1, false), (5, 3, 2, false), (7, 13, 1, false), (9, 17, 1, false), (11, 43, 1,
    true), (13, 5, 2, false), (15, 29, 1, false), (17, 67, 1, true), (19, 37, 1, false),
    (21, 41, 1, false), (25, 7, 2, false), (27, 53, 1, false), (31, 61, 1, false), (33, 131,
    1, true), (35, 139, 1, true), (37, 73, 1, false), (41, 3, 4, false), (45, 89, 1, false),
    (49, 97, 1, false), (51, 101, 1, false), (53, 211, 1, true), (55, 109, 1, false), (57,
    113, 1, false), (61, 11, 2, false), (63, 5, 3, false), (69, 137, 1, false), (71, 283, 1,
    true), (75, 149, 1, false), (77, 307, 1, true), (79, 157, 1, false), (83, 331, 1, true),
    (85, 13, 2, false), (87, 173, 1, false), (91, 181, 1, false), (95, 379, 1, true), (97,
    193, 1, false), (99, 197, 1, false), (105, 419, 1, true), (111, 443, 1, true), (115,
    229, 1, false), (117, 233, 1, false), (121, 241, 1, false), (123, 491, 1, true), (125,
    499, 1, true), (129, 257, 1, false), (131, 523, 1, true), (135, 269, 1, false), (137,
    547, 1, true), (139, 277, 1, false), (141, 281, 1, false), (143, 571, 1, true), (145,
    17, 2, false), (147, 293, 1, false), (155, 619, 1, true), (157, 313, 1, false), (159,
    317, 1, false), (161, 643, 1, true), (165, 659, 1, true)]
  have valid : table.all (fun t => decide (t.2.1.Prime ∧ t.2.1 ≠ 2 ∧ 0 < t.2.2.1 ∧
      t.2.1 ^ t.2.2.1 + 1 = (if t.2.2.2 then 4 else 2) * t.1)) = true :=
    by decide +kernel
  have coverage : ∀ k : Fin 166, k.val ≤ 1 ∨ k.val % 2 = 0 ∨
      k.val ∈ table.map Prod.fst ∨ k.val ∈ ({23, 29, 39, 43, 47, 59, 65, 67, 73, 81, 89, 93, 101, 103, 107, 109, 113, 119, 127, 133, 149, 151, 153, 163} : Finset ℕ) := by decide +kernel
  rcases coverage ⟨m, by omega⟩ with h | h | h | h
  · change m ≤ 1 at h
    omega
  · change m % 2 = 0 at h
    obtain ⟨l, hl⟩ := odd
    omega
  · obtain ⟨⟨m', p, k, flag⟩, record, hEq⟩ := List.mem_map.mp h
    change m' = m at hEq
    subst m'
    have result := of_decide_eq_true (List.all_eq_true.mp valid (m, p, k, flag) record)
    rcases result with ⟨hp, hp2, hk, he⟩
    cases flag
    · exact (direct ⟨p, k, hp, hp2, hk, by simpa using he⟩).elim
    · exact (half ⟨p, k, hp, hp2, hk, by simpa using he⟩).elim
  · exact h

end ButsonTwoPaleyFrontier

namespace ButsonTwoPaleyFrontier

/-- The gap containing order 334 and the next finite interval. -/
lemma remainingNear {m : ℕ} (hm : 165 < m) (odd : Odd m) (bound : m ≤ 221)
    (direct : ¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 2 * m)
    (half : ¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 4 * m) :
    m = 167 ∨ m ∈ ({179, 183, 189, 191, 193, 209, 213, 219} : Finset ℕ) := by
  let table : List (ℕ × ℕ × ℕ × Bool) :=
    [(169, 337, 1, false), (171, 683, 1, true), (173, 691, 1, true), (175, 349, 1, false),
     (177, 353, 1, false), (181, 19, 2, false), (185, 739, 1, true), (187, 373, 1, false),
     (195, 389, 1, false), (197, 787, 1, true), (199, 397, 1, false), (201, 401, 1, false),
     (203, 811, 1, true), (205, 409, 1, false), (207, 827, 1, true), (211, 421, 1, false),
     (215, 859, 1, true), (217, 433, 1, false), (221, 883, 1, true)]
  have valid : table.all (fun t => decide (t.2.1.Prime ∧ t.2.1 ≠ 2 ∧ 0 < t.2.2.1 ∧
      t.2.1 ^ t.2.2.1 + 1 = (if t.2.2.2 then 4 else 2) * t.1)) = true :=
    by decide +kernel
  have coverage : ∀ k : Fin 222, k.val ≤ 165 ∨ k.val % 2 = 0 ∨ k.val = 167 ∨
      k.val ∈ table.map Prod.fst ∨ k.val ∈ ({179, 183, 189, 191, 193, 209, 213, 219} : Finset ℕ) := by decide +kernel
  rcases coverage ⟨m, by omega⟩ with h | h | h | h | h
  · change m ≤ 165 at h
    omega
  · change m % 2 = 0 at h
    obtain ⟨l, hl⟩ := odd
    omega
  · exact Or.inl h
  · obtain ⟨⟨m', p, k, flag⟩, record, hEq⟩ := List.mem_map.mp h
    change m' = m at hEq
    subst m'
    rcases of_decide_eq_true (List.all_eq_true.mp valid (m, p, k, flag) record) with ⟨hp, hp2, hk, he⟩
    cases flag
    · exact (direct ⟨p, k, hp, hp2, hk, by simpa using he⟩).elim
    · exact (half ⟨p, k, hp, hp2, hk, by simpa using he⟩).elim
  · exact Or.inr h

end ButsonTwoPaleyFrontier

namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1

open ButsonHadamardMatrix

/-- The small finite cases outside the two Paley families. -/
def H1 : Prop :=
  ∀ m : ℕ, m ∈ ({23, 29, 39, 43, 47, 59, 65, 67, 73, 81, 89, 93, 101, 103, 107, 109, 113, 119, 127, 133, 149, 151, 153, 163} : Finset ℕ) →
    ∃ M, IsButsonHadamard (n := 2*m) 4 M

/-- The eight known finite cases in the next interval. -/
def H2 : Prop :=
  ∀ m : ℕ, m ∈ ({179, 183, 189, 191, 193, 209, 213, 219} : Finset ℕ) →
    ∃ M, IsButsonHadamard (n := 2*m) 4 M

/-- The first order still missing from the known finite interval. -/
def H3 : Prop :=
  ∃ M, IsButsonHadamard (n := 334) 4 M

/-- The tail outside the two Paley families and the periodic pair construction. -/
def H4 : Prop :=
  ∀ m : ℕ, 221 < m → Odd m →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2*m = p^k+1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p^k+1 = 4*m) →
    let phase (k : ZMod 4) : ℂ := ![1,Complex.I,-1,-Complex.I] k
    (¬ ∃ u v : Fin m → ZMod 4, ∀ i k : Fin m, i ≠ k →
      (∑ j : Fin m, (phase (u (j+i)) * star (phase (u (j+k))) +
        phase (v (j+i)) * star (phase (v (j+k))))) = 0) →
    ∃ M, IsButsonHadamard (n := 2*m) 4 M

theorem main : H1 → H2 → H3 → H4 → OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1.H2 := by
  classical
  intro small near first tail m hm odd noDirect phase noPair
  have direct : ¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 2*m := by
    rintro ⟨p,k,hp,ho,hk,he⟩
    exact noDirect ⟨p,k,hp,ho,hk,he.symm⟩
  have build : ∃ M, IsButsonHadamard (n := 2*m) 4 M := by
    by_cases half : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 4*m
    · obtain ⟨p,k,hp,ho,hk,he⟩ := half
      exact ButsonPaleyRotation.prime_power m p k hp ho hk he
    by_cases cutoff : m ≤ 165
    · exact small m (ButsonTwoPaleyFrontier.remaining hm odd cutoff direct half)
    by_cases upper : m ≤ 221
    · rcases ButsonTwoPaleyFrontier.remainingNear (by omega) odd upper direct half with he | member
      · subst m
        exact first
      · exact near m member
    exact tail m (by omega) odd noDirect half noPair
  have hs : (2*m-1)+1 = 2*m := by omega
  exact QuaternaryCore.core_iff.mp (hs.symm ▸ build)

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1
