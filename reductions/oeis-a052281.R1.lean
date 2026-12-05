import OMAStatements.S_oeis_a052281

/-! Reduction of Vladeta Jovovic’s lex-minimal symmetric semimagic-matrix conjecture (OEIS A052281). Separate the open six-dimensional region with automatic canonicity from its boundary. -/
namespace OMA.R_oeis_a052281_R1
open OMA.S_oeis_a052281
noncomputable section

/-- Ordinary generating series of the strictly positive off-diagonal chamber. -/
def H1 : Prop :=
  let R (n : ℕ) := {x : Fin 6 → ℕ | (0 < x 0 ∧ x 0<x 1 ∧ x 1<x 2 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5 ∧ x 3+x 4<x 1+x 2 ∧ x 3+x 5<x 0+x 2 ∧ x 4+x 5<x 0+x 1) ∧ x 0+x 1+x 2=n}
  let X := (PowerSeries.X : PowerSeries ℤ)
  (PowerSeries.mk fun n : ℕ => ((R n).ncard : ℤ)) * ((1-X)^6*(1+X)^4*(1+X+X^2)^4) = X^6 * (2 + 7*X + 16*X^2 + 40*X^3 + 81*X^4 + 104*X^5 + 100*X^6 + 85*X^7 + 60*X^8 + 29*X^9 + 11*X^10 + 4*X^11 + X^12)

/-- Generating series on the remaining comparison walls, with the literal permutation condition. -/
def H2 : Prop :=
  let M (x : Fin 6 → ℕ) : Fin 4 → Fin 4 → ℕ :=
    ![![0, x 0, x 1, x 2],
    ![x 0, x 1 + x 2 - (x 3 + x 4), x 3, x 4],
    ![x 1, x 3, x 0 + x 2 - (x 3 + x 5), x 5],
    ![x 2, x 4, x 5, x 0 + x 1 - (x 4 + x 5)]]
  let B (n : ℕ) := {x : Fin 6 → ℕ | (x 3+x 4 ≤ x 1+x 2 ∧ x 3+x 5 ≤ x 0+x 2 ∧ x 4+x 5 ≤ x 0+x 1 ∧ ∀ s t : Equiv.Perm (Fin 4), ¬flat (fun i j => M x (s i) (t j)) < flat (M x)) ∧ x 0+x 1+x 2=n ∧ ¬(0 < x 0 ∧ x 0<x 1 ∧ x 1<x 2 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5 ∧ x 3+x 4<x 1+x 2 ∧ x 3+x 5<x 0+x 2 ∧ x 4+x 5<x 0+x 1)}
  let X := (PowerSeries.X : PowerSeries ℤ)
  (PowerSeries.mk fun n : ℕ => ((B n).ncard : ℤ)) * ((1-X)^5*(1+X)^4*(1+X^2)*(1-X+X^2)*(1+X+X^2)^4*(1+X^3+X^6)) = (1 + 3*X + 6*X^2 + 11*X^3 + 23*X^4 + 49*X^5 + 96*X^6 + 169*X^7 + 268*X^8 + 381*X^9 + 495*X^10 + 609*X^11 + 685*X^12 + 724*X^13 + 741*X^14 + 704*X^15 + 625*X^16 + 538*X^17 + 416*X^18 + 288*X^19 + 185*X^20 + 98*X^21 + 35*X^22 + 8*X^23 - 4*X^24 - 6*X^25 - 2*X^26)

end
end OMA.R_oeis_a052281_R1

namespace OMA.R_oeis_a052281_R1
open OMA.S_oeis_a052281
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a052281.main := by
  classical
  intro h1 h2
  let Mat := Fin 4 → Fin 4 → ℕ
  let Z (n : ℕ) : Set Mat := {M | M ∈ S n ∧ M 0 0 = 0}
  let up (M : Mat) : Mat := fun i j => M i j + 1
  have flat_cons (M : Mat) : ∃ tail, flat M = M 0 0 :: tail := by
    refine ⟨_,rfl⟩
  have least_entry {n : ℕ} {M : Mat} (h : M ∈ S n) (i j : Fin 4) :
      M 0 0 ≤ M i j := by
    by_contra! hl
    let s := Equiv.swap (0 : Fin 4) i
    let t := Equiv.swap (0 : Fin 4) j
    obtain ⟨l,hl'⟩ := flat_cons (fun u v => M (s u) (t v))
    obtain ⟨r,hr'⟩ := flat_cons M
    apply h.2.2.2 s t
    rw [hl', hr', List.cons_lt_cons_iff]
    exact Or.inl (by simpa [s,t] using hl)
  have flat_up (M : Mat) : flat (up M) = (flat M).map (·+1) := by
    simp [flat, up, List.map_flatMap, List.map_map, Function.comp_def]
  have lex_up {l r : List ℕ} :
      l.map (·+1) < r.map (·+1) ↔ l < r := by
    induction l generalizing r with
    | nil => cases r <;> simp
    | cons x xs ih => cases r with
      | nil => simp
      | cons y ys => simp [List.cons_lt_cons_iff, ih]
  have shift (n : ℕ) (M : Mat) : up M ∈ S (n+4) ↔ M ∈ S n := by
    have rc (i : Fin 4) : (∑ j, up M i j) = (∑ j, M i j)+4 := by simp [up,Finset.sum_add_distrib]
    have cc (j : Fin 4) : (∑ i, up M i j) = (∑ i, M i j)+4 := by simp [up,Finset.sum_add_distrib]
    have lexeq (s t : Equiv.Perm (Fin 4)) :
        (flat (fun i j => up M (s i) (t j)) < flat (up M)) ↔
        flat (fun i j => M (s i) (t j)) < flat M := by
      change flat (up _) < _ ↔ _
      rw [flat_up, flat_up, lex_up]
    constructor
    · rintro ⟨hr,hc,hy,hl⟩
      exact ⟨fun i => Nat.add_right_cancel ((rc i).symm.trans (hr i)),
        fun j => Nat.add_right_cancel ((cc j).symm.trans (hc j)),
        fun i j => Nat.add_right_cancel (hy i j),
        fun s t cmp => hl s t ((lexeq s t).mpr cmp)⟩
    · rintro ⟨hr,hc,hy,hl⟩
      exact ⟨fun i => (rc i).trans (congrArg (·+4) (hr i)),
        fun j => (cc j).trans (congrArg (·+4) (hc j)),
        fun i j => congrArg (·+1) (hy i j),
        fun s t cmp => hl s t ((lexeq s t).mp cmp)⟩
  have finite_S (n : ℕ) : (S n).Finite := by
    apply (Set.finite_range (fun m : Fin 4 → Fin 4 → Fin (n+1) => fun i j => (m i j).val)).subset
    intro M h
    have hb (i j) : M i j ≤ n :=
      (Finset.single_le_sum (s:=Finset.univ) (f:=M i) (fun k _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq (h.1 i)
    exact ⟨fun i j => ⟨M i j, Nat.lt_succ_of_le (hb i j)⟩,rfl⟩
  have shift_count (n : ℕ) : a (n+4) = (Z (n+4)).ncard + a n := by
    have hinj : Function.Injective up := by
      intro M N h
      funext i j
      have := congrFun (congrFun h i) j
      simpa [up] using this
    have ds : Disjoint (Z (n+4)) (up '' S n) := by
      rw [Set.disjoint_left]
      rintro M h ⟨N,_,rfl⟩
      simpa [up] using h.2
    have decom : S (n+4) = Z (n+4) ∪ (up '' S n) := by
      ext M
      constructor
      · intro h
        by_cases h0 : M 0 0=0
        · exact Or.inl ⟨h,h0⟩
        · let N : Mat := fun i j => M i j - 1
          have he : up N = M := by
            funext i j
            have := least_entry h i j
            dsimp [up,N]; omega
          exact Or.inr ⟨N,(shift n N).mp (he ▸ h),he⟩
      · rintro (h | ⟨N,h,rfl⟩)
        · exact h.1
        · exact (shift n N).mpr h
    change (S (n+4)).ncard = _ + (S n).ncard
    rw [decom, Set.ncard_union_eq ds ((finite_S _).subset (fun _ h => h.1)) ((finite_S _).image _),
      hinj.injOn.ncard_image]
  have below_four {n : ℕ} (hn : n < 4) : Z n = S n := by
    ext M
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h,?_⟩
      have hr := h.1 0
      simp only [Fin.sum_univ_four] at hr
      have h1 := least_entry h 0 1
      have h2 := least_entry h 0 2
      have h3 := least_entry h 0 3
      omega
  have gf_shift : (PowerSeries.mk fun n : ℕ => (a n : ℤ)) * (1-PowerSeries.X^4) =
      PowerSeries.mk (fun n : ℕ => ((Z n).ncard : ℤ)) := by
    ext n
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
    simp only [PowerSeries.coeff_mk]
    split_ifs with h
    · have hc := shift_count (n-4)
      rw [Nat.sub_add_cancel h] at hc
      omega
    · rw [below_four (by omega : n<4),sub_zero]
      rfl
  let Six := Fin 6 → ℕ
  let entries (M : Mat) : Six := ![M 0 1, M 0 2, M 0 3, M 1 2, M 1 3, M 2 3]
  let matrix (x : Six) : Mat :=
    ![![0, x 0, x 1, x 2],
      ![x 0, x 1 + x 2 - (x 3 + x 4), x 3, x 4],
      ![x 1, x 3, x 0 + x 2 - (x 3 + x 5), x 5],
      ![x 2, x 4, x 5, x 0 + x 1 - (x 4 + x 5)]]
  let admissible (x : Six) : Prop :=
    x 3+x 4 ≤ x 1+x 2 ∧ x 3+x 5 ≤ x 0+x 2 ∧ x 4+x 5 ≤ x 0+x 1 ∧
    ∀ s t : Equiv.Perm (Fin 4), ¬flat (fun i j => matrix x (s i) (t j)) < flat (matrix x)
  let fiber (n : ℕ) : Set Six := {x | admissible x ∧ x 0+x 1+x 2=n}
  have entries_matrix (x : Six) : entries (matrix x) = x := by
    funext i; fin_cases i <;> rfl
  have symmetric_matrix (x : Six) (i j : Fin 4) : matrix x i j = matrix x j i := by
    fin_cases i <;> fin_cases j <;> rfl
  have fiber_matrix (n : ℕ) (x : Six) (h : x∈fiber n) : matrix x ∈ Z n := by
    obtain ⟨⟨h1,h2,h3,hlex⟩,hn⟩ := h
    have row (i : Fin 4) : ∑ j, matrix x i j = n := by
      rw [Fin.sum_univ_four]
      fin_cases i <;> simp [matrix] <;> omega
    exact ⟨⟨row,fun j => by rw [← row j]; exact Finset.sum_congr rfl (fun i _ => symmetric_matrix x i j),
      symmetric_matrix x,hlex⟩,rfl⟩
  have invert {n : ℕ} {M : Mat} (h : M ∈ Z n) :
      matrix (entries M) = M ∧ (entries M) ∈ fiber n := by
    obtain ⟨⟨rows,_,symmM,lexM⟩,h0⟩ := h
    have r0 := rows 0
    have r1 := rows 1
    have r2 := rows 2
    have r3 := rows 3
    simp only [Fin.sum_univ_four] at r0 r1 r2 r3
    simp only [h0,zero_add] at r0
    rw [symmM 1 0] at r1
    rw [symmM 2 0, symmM 2 1] at r2
    rw [symmM 3 0, symmM 3 1, symmM 3 2] at r3
    have inv : matrix (entries M) = M := by
      funext i j
      fin_cases i <;> fin_cases j <;> simp [matrix,entries] <;>
        first | exact (symmM _ _).symm | omega
    refine ⟨inv, ⟨⟨?_,?_,?_,?_⟩,?_⟩⟩
    · change M 1 2+M 1 3 ≤ M 0 2+M 0 3; omega
    · change M 1 2+M 2 3 ≤ M 0 1+M 0 3; omega
    · change M 1 3+M 2 3 ≤ M 0 1+M 0 2; omega
    · simpa only [inv] using lexM
    · exact r0
  let coordinateEquiv (n : ℕ) : Z n ≃ fiber n := {
    toFun M := ⟨entries M.1,(invert M.2).2⟩
    invFun x := ⟨matrix x.1,fiber_matrix n x.1 x.2⟩
    left_inv M := Subtype.ext (invert M.2).1
    right_inv x := Subtype.ext (entries_matrix x.1) }
  have coord_count (n : ℕ) : (Z n).ncard = (fiber n).ncard := by
    exact (Set.ncard_congr' (coordinateEquiv n))
  let regular (x : Six) : Prop :=
    0 < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧
    0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5 ∧ x 3+x 4 < x 1+x 2 ∧
    x 3+x 5 < x 0+x 2 ∧ x 4+x 5 < x 0+x 1
  have perm_four (s : Equiv.Perm (Fin 4)) (hz : s 0=0) :
      1 < s 1 ∨ (s 1=1 ∧ 2 < s 2) ∨ s = Equiv.refl _ := by
    have ne10 : s 1 ≠ s 0 := s.injective.ne (by decide)
    have ne20 : s 2 ≠ s 0 := s.injective.ne (by decide)
    have ne21 : s 2 ≠ s 1 := s.injective.ne (by decide)
    have ne30 : s 3 ≠ s 0 := s.injective.ne (by decide)
    have ne31 : s 3 ≠ s 1 := s.injective.ne (by decide)
    have ne32 : s 3 ≠ s 2 := s.injective.ne (by decide)
    by_cases h1 : s 1 = 1
    · by_cases h2 : s 2 = 2
      · right; right
        have h3 : s 3=3 := by omega
        apply Equiv.ext; intro i; fin_cases i
        · exact hz
        · exact h1
        · exact h2
        · exact h3
      · right; left; exact ⟨h1,by omega⟩
    · left; omega
  have flat_literal (M : Mat) : flat M = [M 0 0, M 0 1, M 0 2, M 0 3, M 1 0, M 1 1, M 1 2, M 1 3, M 2 0, M 2 1, M 2 2, M 2 3, M 3 0, M 3 1, M 3 2, M 3 3] := rfl
  have not_lt_at {M : Mat} {s t : Equiv.Perm (Fin 4)}
      (h : M 0 0 < M (s 0) (t 0)) :
      ¬flat (fun i j => M (s i) (t j)) < flat M := by
    rw [flat_literal, flat_literal]
    rw [List.cons_lt_cons_iff]
    omega
  have canonical_of_strict (M : Mat)
      (hp : ∀ i j, i ≠ 0 ∨ j ≠ 0 → M 0 0 < M i j)
      (row : StrictMono (M 0)) (col : StrictMono (fun i => M i 0)) :
      ∀ s t : Equiv.Perm (Fin 4), ¬flat (fun i j => M (s i) (t j)) < flat M := by
    intro s t
    by_cases hs : s 0 = 0
    · by_cases ht : t 0 = 0
      · rcases perm_four t ht with h1 | ⟨h1,h2⟩ | rfl
        · have h := row h1
          rw [flat_literal, flat_literal]
          simp only [hs, ht, List.cons_lt_cons_self, List.cons_lt_cons_iff]; omega
        · have h := row h2
          rw [flat_literal, flat_literal]
          simp only [hs, ht, h1, List.cons_lt_cons_self, List.cons_lt_cons_iff]; omega
        · rcases perm_four s hs with h1 | ⟨h1,h2⟩ | rfl
          · have h := col h1
            rw [flat_literal, flat_literal]
            simp only [hs, Equiv.refl_apply, List.cons_lt_cons_self, List.cons_lt_cons_iff]
            dsimp at h; omega
          · have h := col h2
            rw [flat_literal, flat_literal]
            simp only [hs, h1, Equiv.refl_apply, List.cons_lt_cons_self, List.cons_lt_cons_iff]
            dsimp at h; omega
          · simp
      · exact not_lt_at (hp _ _ (Or.inr ht))
    · exact not_lt_at (hp _ _ (Or.inl hs))
  have regular_admissible (x : Six) (h : regular x) : admissible x := by
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
    have row : StrictMono (matrix x 0) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [matrix] at * <;> omega
    have col : StrictMono (fun i => matrix x i 0) := by
      simpa only [show (fun i => matrix x i 0) = matrix x 0 by funext i; fin_cases i <;> rfl] using row
    refine ⟨h6.le,h7.le,h8.le,canonical_of_strict _ ?_ row col⟩
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [matrix] at * <;> omega
  let R (n : ℕ) : Set Six := {x | regular x ∧ x 0+x 1+x 2=n}
  let B (n : ℕ) : Set Six := {x | admissible x ∧ x 0+x 1+x 2=n ∧ ¬regular x}
  let X := (PowerSeries.X : PowerSeries ℤ)
  let A : PowerSeries ℤ := PowerSeries.mk fun n : ℕ => (a n : ℤ)
  let U : PowerSeries ℤ := PowerSeries.mk fun n : ℕ => ((R n).ncard : ℤ)
  let V : PowerSeries ℤ := PowerSeries.mk fun n : ℕ => ((B n).ncard : ℤ)
  have hs : A*(1-X^4) = U+V := by
    rw [show A*(1-X^4) = _ from gf_shift]
    ext n
    have hR : R n ⊆ fiber n := fun x h => ⟨regular_admissible _ h.1,h.2⟩
    have hB : B n ⊆ fiber n := fun x h => ⟨h.1,h.2.1⟩
    have hdis : Disjoint (R n) (B n) := Set.disjoint_left.mpr fun _ h h' => h'.2.2 h.1
    have part : fiber n = R n ∪ B n := by
      ext x; constructor
      · rintro ⟨ha,hd⟩
        by_cases hh : regular x
        · exact Or.inl ⟨hh,hd⟩
        · exact Or.inr ⟨ha,hd,hh⟩
      · exact fun h => h.elim (hR ·) (hB ·)
    have hz : (Z n).Finite := (finite_S n).subset (fun _ h => h.1)
    have hf : (fiber n).Finite := by
      apply (hz.image entries).subset
      intro x hx
      exact ⟨matrix x, fiber_matrix n x hx,entries_matrix x⟩
    simp only [U,V,PowerSeries.coeff_mk,map_add]
    exact_mod_cast (coord_count n).trans (part ▸ Set.ncard_union_eq hdis (hf.subset hR) (hf.subset hB))
  change U * ((1-X)^6*(1+X)^4*(1+X+X^2)^4) = X^6 * (2 + 7*X + 16*X^2 + 40*X^3 + 81*X^4 + 104*X^5 + 100*X^6 + 85*X^7 + 60*X^8 + 29*X^9 + 11*X^10 + 4*X^11 + X^12) at h1
  change V * ((1-X)^5*(1+X)^4*(1+X^2)*(1-X+X^2)*(1+X+X^2)^4*(1+X^3+X^6)) = (1 + 3*X + 6*X^2 + 11*X^3 + 23*X^4 + 49*X^5 + 96*X^6 + 169*X^7 + 268*X^8 + 381*X^9 + 495*X^10 + 609*X^11 + 685*X^12 + 724*X^13 + 741*X^14 + 704*X^15 + 625*X^16 + 538*X^17 + 416*X^18 + 288*X^19 + 185*X^20 + 98*X^21 + 35*X^22 + 8*X^23 - 4*X^24 - 6*X^25 - 2*X^26) at h2
  change A * ((1-X)*(1-X^3)^2*(1-X^4)^2*(1-X^6)*(1-X^9)) = (1 + 2*X^2 + X^3 + 8*X^4 + 9*X^5 + 23*X^6 + 23*X^7 + 43*X^8 + 42*X^9 + 60*X^10 + 59*X^11 + 70*X^12 + 65*X^13 + 76*X^14 + 59*X^15 + 64*X^16 + 48*X^17 + 45*X^18 + 28*X^19 + 33*X^20 + 15*X^21 + 17*X^22 + 9*X^23 + 6*X^24 + 3*X^25 + X^26)
  have hn : (1+X)^2 ≠ 0 := by
    intro h
    have hh := congrArg (PowerSeries.constantCoeff (R:=ℤ)) h
    norm_num [X] at hh
  apply mul_right_cancel₀ hn
  calc
    _ = (A*(1-X^4)) * (((1-X)^6*(1+X)^4*(1+X+X^2)^4)*((1+X^2)*(1-X+X^2)*(1+X^3+X^6))) := by ring
    _ = (U*((1-X)^6*(1+X)^4*(1+X+X^2)^4)) * ((1+X^2)*(1-X+X^2)*(1+X^3+X^6)) + (V*((1-X)^5*(1+X)^4*(1+X^2)*(1-X+X^2)*(1+X+X^2)^4*(1+X^3+X^6))) * (1-X) := by rw [hs]; ring
    _ = _ := by rw [h1,h2]; ring

end OMA.R_oeis_a052281_R1
