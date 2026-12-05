import OMAStatements.S_mo_473441
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-
MathOverflow question 473441 (Dominic van der Zypen, 18 June 2024):
Maximal bijection-dodging families on the natural numbers.
https://mathoverflow.net/questions/473441

A family S of subsets of ℕ is bijection-dodging if there is a bijection φ of ℕ with φ(T) ∉ S for all T ∈ S.
Question: is every bijection-dodging family contained in a maximal one?  Answer: NO.  We construct a
bijection-dodging family that is contained in no maximal bijection-dodging family.

We work on N = ℕ × B with B = {0,...,5} (n ↦ (n / 6, n mod 6) identifies ℕ with N).  The j-th block is {j} × B and
T_j ⊆ B denotes the trace of T ⊆ N on the j-th block.  We say that ψ dodges S if ψ(T) ∉ S for all T ∈ S.  A subset of
B is called trivial if it is empty or B.

1. The finite gadget (checked by the kernel).  Let a = (0 1 2 3 4 5) and b = (0 1 2 3 5 4), two 6-cycles of B.
   There is a family of 23 subsets of B, called good, namely those with the bit masks
   4, 5, 12, 13, 16, 17, 19, 20, 21, 23, 28, 31, 33, 35, 36, 37, 39, 44, 52, 54, 58, 60, 61, such that
   (a) trivial sets are not good (`good_nt`);
   (b) the permutations s of B such that s(A) is not good for every good A are exactly a, a⁻¹, b, b⁻¹
       (`good_a`, `good_b`, `classify`; all 720 permutations are checked);
   (c) for every nontrivial A one of A, b(A), b⁻¹(A) is good (`max_b`);
   (d) for every nontrivial A one of A, a(A), a²(A), a⁻¹(A) is good (`near_a`);
   (e) for F = {0} none of F, a(F), a⁻¹(F) is good, and a(F) ≠ F;
   (f) for s in {a, a⁻¹, b, b⁻¹} and x0 in B there is a good A such that the symmetric difference of s(A) and {s(x0)}
       is good (`almost`);
   (g) for A1 = {3,4} the sets b(A1) and b(a(A1)) are good.
   From (b) and (f): for every permutation s of B and every x0 there are good A, A' with x ∈ A ↔ s(x) ∈ A' for all
   x ≠ x0 (`swap_lemma`).
2. The family.  Let U be a nonprincipal ultrafilter on ℕ.  T is of type U if T_j is nontrivial for U-almost all j.
   The family SS consists of (i) the sets T of type U such that b(T_j) is good for U-almost all j, and (ii) the sets T
   that are not of type U, have a nontrivial trace, and whose first nontrivial trace T_j is good.
3. If ψ = (p_j) acts blockwise, all p_j are in {a, a⁻¹, b, b⁻¹}, and p_j ∈ {b, b⁻¹} for U-almost all j, then ψ dodges
   SS (`dod_bp`).  This is clear from 1(b).
4. Conversely let ψ dodge SS.  Then ψ maps every block onto itself (`blocks`): suppose this holds for the blocks
   k < j and that x0 ∈ B is such that ψ(j,x0) is not in block j.  The points of block j that stay in block j give an
   injection of a part of B not containing x0 into B; extend it to a permutation s of B and choose A, A' by step 1.
   Let T consist of {j} × A and of the points outside block j that ψ maps into {j} × A'.  Then T and ψ(T) are finite,
   their traces on the blocks k < j are empty, and their traces on block j are A and A'.  So both are in SS, a
   contradiction.  Hence ψ = (p_j) acts blockwise (`exists_bp`).
5. By 1(b), applied to the sets {j} × A, every p_j is in {a, a⁻¹, b, b⁻¹} (`dod_isAB`).  If p_j ∈ {a, a⁻¹} for U-almost
   all j, the set T with T_j = A1 if p_j = a and T_j = a(A1) otherwise is in SS together with ψ(T), by 1(g).  So
   p_j ∈ {b, b⁻¹} for U-almost all j (`dod_U`).
6. Let S ⊇ SS be dodged by ψ = (p_j), and let T ∈ S, T ∉ SS.  Then ψ(T) and ψ⁻¹(T) are not in S, hence not in SS.  By
   1(c) and step 5 the set T is not of type U; T has a nontrivial trace (otherwise ψ(T) = T), and for its first
   nontrivial trace T_i none of T_i, p_i(T_i), p_i⁻¹(T_i) is good, so p_i ∈ {a, a⁻¹} by 1(c), and none of T_i, a(T_i),
   a⁻¹(T_i) is good (`extra`).
7. No such S is maximal (`no_max`): choose j with p_j ∈ {b, b⁻¹}, let X = {j} × F, and let ψ' = (p'_k) with p'_j = a and
   p'_k = p_k for k ≠ j.  By 6, X and ψ'(X) are not in S, because their first nontrivial trace is in block j.
   ψ' dodges S ∪ {X}: ψ' dodges SS by 3.  If T ∈ SS then ψ'(T) ≠ X since {j} × a⁻¹(F) is not in SS; and
   if ψ'(T) ∈ S, not in SS, then by 6 its first nontrivial trace is in a block i with p_i ∈ {a, a⁻¹}, so i ≠ j, p'_i = p_i
   and T_i is not good, a contradiction.  If T ∈ S is not in SS, then its first nontrivial trace is in a block i ≠ j with
   p_i ∈ {a, a⁻¹}; ψ'(T) is not in SS since p_i(T_i) is not good, it is not X, and it is not in S either,
   since otherwise, by 6, none of T_i, a(T_i), a⁻¹(T_i), p_i(T_i), a(p_i(T_i)), a⁻¹(p_i(T_i)) is good, against 1(d).
8. Since SS is dodged by the blockwise permutation with all p_j = b, SS is bijection-dodging, and by 7 it is contained in
   no maximal bijection-dodging family.

Credits.  The question is by Dominic van der Zypen.  In the comments Claude Chaunier gives an example of a maximal
bijection-dodging family and discusses families of finite sets; Henrik Rueping, Keith Kearnes and bof made remarks.
No answer was posted; the counterexample and the argument above were found by us.  The gadget of step 1 was found with
the SAT solver CaDiCaL; its properties are verified here by kernel computation.
-/

namespace BijDodge

abbrev B := Fin 6

def W : ℕ := 3769531281587253296

def code (A : Finset B) : ℕ := ∑ x ∈ A, 2 ^ (x : ℕ)

def good (A : Finset B) : Prop := W.testBit (code A) = true

instance : DecidablePred good := fun A => inferInstanceAs (Decidable (W.testBit (code A) = true))

def a : Equiv.Perm B := ⟨![1, 2, 3, 4, 5, 0], ![5, 0, 1, 2, 3, 4], by decide, by decide⟩
def b : Equiv.Perm B := ⟨![1, 2, 3, 5, 0, 4], ![4, 0, 1, 2, 5, 3], by decide, by decide⟩

def act (s : Equiv.Perm B) (A : Finset B) : Finset B := A.map s.toEmbedding

theorem good_nt : ∀ A : Finset B, good A → A ≠ ∅ ∧ A ≠ Finset.univ := by decide +kernel

theorem good_a : ∀ A : Finset B, good A → ¬ good (act a A) := by decide +kernel

theorem good_b : ∀ A : Finset B, good A → ¬ good (act b A) := by decide +kernel

theorem max_b : ∀ A : Finset B, A ≠ ∅ → A ≠ Finset.univ → good A ∨ good (act b A) ∨ good (act b.symm A) := by decide +kernel

theorem near_a : ∀ A : Finset B, A ≠ ∅ → A ≠ Finset.univ →
    good A ∨ good (act a A) ∨ good (act a (act a A)) ∨ good (act a.symm A) := by decide +kernel

theorem testBit_code : ∀ (A : Finset B) (x : B), (code A).testBit x = decide (x ∈ A) := by decide +kernel

def imgc (p : ℕ → ℕ) (m : ℕ) : ℕ :=
  (bif m.testBit 0 then 2 ^ p 0 else 0) + (bif m.testBit 1 then 2 ^ p 1 else 0) +
  (bif m.testBit 2 then 2 ^ p 2 else 0) + (bif m.testBit 3 then 2 ^ p 3 else 0) +
  (bif m.testBit 4 then 2 ^ p 4 else 0) + (bif m.testBit 5 then 2 ^ p 5 else 0)

/-- the values of a list as a function -/
def fn (p0 p1 p2 p3 p4 p5 : ℕ) (i : ℕ) : ℕ :=
  match i with
  | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4 | _ => p5

theorem code_act (s : Equiv.Perm B) (A : Finset B) :
    code (act s A) = imgc (fn (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)) (code A) := by
  have h : code (act s A) = ∑ x : B, if x ∈ A then 2 ^ ((s x : B) : ℕ) else 0 := by
    unfold code act
    rw [Finset.sum_map, Finset.sum_ite_mem]
    simp
  rw [h]
  have t := testBit_code A
  have t0 := t 0; have t1 := t 1; have t2 := t 2; have t3 := t 3; have t4 := t 4; have t5 := t 5
  simp only [Fin.sum_univ_six, imgc, fn]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.reduceMod] at t0 t1 t2 t3 t4 t5
  rw [t0, t1, t2, t3, t4, t5]
  simp only [Bool.cond_decide]

/-- the codes of the good sets -/
def goodCodes : List ℕ := (List.range 64).filter (fun m => W.testBit m)

def killed (p0 p1 p2 p3 p4 p5 : ℕ) : Bool :=
  goodCodes.any (fun m => W.testBit (imgc (fn p0 p1 p2 p3 p4 p5) m))

def isC (p0 p1 p2 p3 p4 p5 : ℕ) : Bool :=
  [p0, p1, p2, p3, p4, p5] == [1, 2, 3, 4, 5, 0] || [p0, p1, p2, p3, p4, p5] == [5, 0, 1, 2, 3, 4] ||
  [p0, p1, p2, p3, p4, p5] == [1, 2, 3, 5, 0, 4] || [p0, p1, p2, p3, p4, p5] == [4, 0, 1, 2, 5, 3]

def chk : Bool :=
  (List.range 6).all fun p0 => (List.range 6).all fun p1 => p1 == p0 ||
  (List.range 6).all fun p2 => p2 == p0 || (p2 == p1 || (List.range 6).all fun p3 => p3 == p0 || (p3 == p1 || (p3 == p2 ||
  (List.range 6).all fun p4 => p4 == p0 || (p4 == p1 || (p4 == p2 || (p4 == p3 ||
  (List.range 6).all fun p5 => p5 == p0 || (p5 == p1 || (p5 == p2 || (p5 == p3 || (p5 == p4 ||
    (isC p0 p1 p2 p3 p4 p5 || killed p0 p1 p2 p3 p4 p5)))))))))))

theorem chk_true : chk = true := by decide +kernel

theorem code_lt (A : Finset B) : code A < 64 := by
  revert A; decide +kernel

theorem exists_code : ∀ m : Fin 64, ∃ A : Finset B, code A = m := by decide +kernel

theorem classify (s : Equiv.Perm B) (h : ∀ A, good A → ¬ good (act s A)) :
    s = a ∨ s = a.symm ∨ s = b ∨ s = b.symm := by
  have hk : killed (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) = false := by
    rw [Bool.eq_false_iff]
    intro hk
    unfold killed at hk
    rw [List.any_eq_true] at hk
    obtain ⟨m, hm, hm'⟩ := hk
    unfold goodCodes at hm
    rw [List.mem_filter, List.mem_range] at hm
    obtain ⟨A, hA⟩ := exists_code ⟨m, hm.1⟩
    simp only at hA
    refine h A ?_ ?_
    · unfold good; rw [hA]; exact hm.2
    · unfold good; rw [code_act, hA]; exact hm'
  have hne : ∀ i j : B, i ≠ j → ((s i : B) : ℕ) ≠ (s j : B) := by
    intro i j hij he
    exact hij (s.injective (Fin.ext he))
  have hc := chk_true
  unfold chk at hc
  have hr : ∀ i : B, ((s i : B) : ℕ) ∈ List.range 6 := fun i => List.mem_range.2 (s i).2
  have h1 := (List.all_eq_true.1 ((List.all_eq_true.1 hc) _ (hr 0))) _ (hr 1)
  rw [Bool.or_eq_true, beq_iff_eq, or_iff_right (hne 1 0 (by decide))] at h1
  have h2 := List.all_eq_true.1 h1 _ (hr 2)
  rw [Bool.or_eq_true, beq_iff_eq, or_iff_right (hne 2 0 (by decide)),
    Bool.or_eq_true, beq_iff_eq, or_iff_right (hne 2 1 (by decide))] at h2
  have h3 := List.all_eq_true.1 h2 _ (hr 3)
  rw [Bool.or_eq_true, beq_iff_eq, or_iff_right (hne 3 0 (by decide)),
    Bool.or_eq_true, beq_iff_eq, or_iff_right (hne 3 1 (by decide)),
    Bool.or_eq_true, beq_iff_eq, or_iff_right (hne 3 2 (by decide))] at h3
  have h4 := List.all_eq_true.1 h3 _ (hr 4)
  rw [Bool.or_eq_true, beq_iff_eq, or_iff_right (hne 4 0 (by decide)),
    Bool.or_eq_true, beq_iff_eq, or_iff_right (hne 4 1 (by decide)),
    Bool.or_eq_true, beq_iff_eq, or_iff_right (hne 4 2 (by decide)),
    Bool.or_eq_true, beq_iff_eq, or_iff_right (hne 4 3 (by decide))] at h4
  have h5 := List.all_eq_true.1 h4 _ (hr 5)
  rw [Bool.or_eq_true, beq_iff_eq, or_iff_right (hne 5 0 (by decide)),
    Bool.or_eq_true, beq_iff_eq, or_iff_right (hne 5 1 (by decide)),
    Bool.or_eq_true, beq_iff_eq, or_iff_right (hne 5 2 (by decide)),
    Bool.or_eq_true, beq_iff_eq, or_iff_right (hne 5 3 (by decide)),
    Bool.or_eq_true, beq_iff_eq, or_iff_right (hne 5 4 (by decide)), Bool.or_eq_true, hk] at h5
  have h6 : isC (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) = true := by simpa using h5
  unfold isC at h6
  simp only [Bool.or_eq_true, beq_iff_eq, List.cons.injEq, and_true] at h6
  have key : ∀ t : Equiv.Perm B, ((s 0 : B) : ℕ) = t 0 → ((s 1 : B) : ℕ) = t 1 → ((s 2 : B) : ℕ) = t 2 →
      ((s 3 : B) : ℕ) = t 3 → ((s 4 : B) : ℕ) = t 4 → ((s 5 : B) : ℕ) = t 5 → s = t := by
    intro t e0 e1 e2 e3 e4 e5
    ext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
  rcases h6 with ((⟨e0, e1, e2, e3, e4, e5⟩ | ⟨e0, e1, e2, e3, e4, e5⟩) | ⟨e0, e1, e2, e3, e4, e5⟩) | ⟨e0, e1, e2, e3, e4, e5⟩
  · exact Or.inl (key a e0 e1 e2 e3 e4 e5)
  · exact Or.inr (Or.inl (key a.symm e0 e1 e2 e3 e4 e5))
  · exact Or.inr (Or.inr (Or.inl (key b e0 e1 e2 e3 e4 e5)))
  · exact Or.inr (Or.inr (Or.inr (key b.symm e0 e1 e2 e3 e4 e5)))

theorem almost : ∀ s : Equiv.Perm B, s ∈ [a, a.symm, b, b.symm] → ∀ x0 : B, ∃ A : Finset B, good A ∧
    good (symmDiff (act s A) {s x0}) := by decide +kernel

/-! ### The infinite part -/

open Filter

abbrev P := ℕ × B

open Classical in
/-- the trace of `T` on the block `{j} × B` -/
noncomputable def blk (T : Set P) (j : ℕ) : Finset B := Finset.univ.filter (fun x => (j, x) ∈ T)

theorem mem_blk {T : Set P} {j : ℕ} {x : B} : x ∈ blk T j ↔ (j, x) ∈ T := by
  classical
  simp [blk]

/-- nontrivial subsets of `B` -/
def nt (A : Finset B) : Prop := A ≠ ∅ ∧ A ≠ Finset.univ

theorem act_symm_act (s : Equiv.Perm B) (A : Finset B) : act s.symm (act s A) = A := by
  ext x
  simp [act, Finset.mem_map_equiv]

theorem act_act_symm (s : Equiv.Perm B) (A : Finset B) : act s (act s.symm A) = A := by
  ext x
  simp [act, Finset.mem_map_equiv]

theorem nt_act_of (s : Equiv.Perm B) {A : Finset B} (h : nt A) : nt (act s A) := by
  constructor
  · intro h0
    apply h.1
    have := congrArg (act s.symm) h0
    rw [act_symm_act] at this
    rw [this]; rfl
  · intro h0
    apply h.2
    have := congrArg (act s.symm) h0
    rw [act_symm_act] at this
    rw [this]
    exact Finset.map_univ_equiv s.symm

theorem nt_act (s : Equiv.Perm B) {A : Finset B} : nt (act s A) ↔ nt A := by
  constructor
  · intro h
    have := nt_act_of s.symm h
    rwa [act_symm_act] at this
  · exact nt_act_of s

theorem act_of_not_nt (s : Equiv.Perm B) {A : Finset B} (h : ¬ nt A) : act s A = A := by
  unfold nt at h
  by_cases h0 : A = ∅
  · subst h0; rfl
  · have h1 : A = Finset.univ := by
      by_contra h1
      exact h ⟨h0, h1⟩
    subst h1
    exact Finset.map_univ_equiv s

/-- the free ultrafilter -/
noncomputable def U : Ultrafilter ℕ := hyperfilter ℕ

def typeU (T : Set P) : Prop := ∀ᶠ j in (U : Filter ℕ), nt (blk T j)

def fst (T : Set P) (j : ℕ) : Prop := nt (blk T j) ∧ ∀ k < j, ¬ nt (blk T k)

theorem fst_unique {T : Set P} {i j : ℕ} (hi : fst T i) (hj : fst T j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hi.1 (hj.2 i h)
  · exact h
  · exact absurd hj.1 (hi.2 j h)

/-- the second family of subsets of `B` -/
def good' (A : Finset B) : Prop := good (act b A)

instance : DecidablePred good' := fun A => inferInstanceAs (Decidable (good (act b A)))

theorem good'_nt {A : Finset B} (h : good' A) : nt A := (nt_act b).1 (good_nt _ h)

theorem good'_b {A : Finset B} (h : good' A) : ¬ good' (act b A) := good_b _ h

theorem good'_bs {A : Finset B} (h : good' A) : ¬ good' (act b.symm A) := by
  intro h'
  have := good'_b h'
  rw [act_act_symm] at this
  exact this h

theorem max'_b {A : Finset B} (h : nt A) (h0 : ¬ good' A) : good' (act b A) ∨ good' (act b.symm A) := by
  have hn := nt_act_of b h
  rcases max_b (act b A) hn.1 hn.2 with h1 | h1 | h1
  · exact absurd h1 h0
  · exact Or.inl h1
  · refine Or.inr ?_
    unfold good'
    rw [act_act_symm]
    rwa [act_symm_act] at h1

/-- The family `S` without maximal extension. -/
def SS : Set (Set P) := {T | (typeU T ∧ ∀ᶠ j in (U : Filter ℕ), good' (blk T j)) ∨
  (¬ typeU T ∧ ∃ j, fst T j ∧ good (blk T j))}

/-- blockwise permutations -/
def bp (p : ℕ → Equiv.Perm B) : Equiv.Perm P := Equiv.prodShear (Equiv.refl ℕ) p

theorem bp_apply (p : ℕ → Equiv.Perm B) (j : ℕ) (x : B) : bp p (j, x) = (j, p j x) := rfl

theorem bp_symm (p : ℕ → Equiv.Perm B) : (bp p).symm = bp (fun j => (p j).symm) := by
  ext x <;> rfl

theorem blk_bp (p : ℕ → Equiv.Perm B) (T : Set P) (j : ℕ) : blk (bp p '' T) j = act (p j) (blk T j) := by
  ext y
  rw [mem_blk, act, Finset.mem_map_equiv, mem_blk, Set.mem_image_equiv, bp_symm, bp_apply]

theorem typeU_bp (p : ℕ → Equiv.Perm B) (T : Set P) : typeU (bp p '' T) ↔ typeU T := by
  unfold typeU
  simp only [blk_bp, nt_act]

theorem fst_bp (p : ℕ → Equiv.Perm B) (T : Set P) (j : ℕ) : fst (bp p '' T) j ↔ fst T j := by
  unfold fst
  simp only [blk_bp, nt_act]

theorem not_typeU_of_finite {T : Set P} (h : {j | nt (blk T j)}.Finite) : ¬ typeU T :=
  h.notMem_hyperfilter

theorem eq_of_blk {T T' : Set P} (h : ∀ j, blk T j = blk T' j) : T = T' := by
  ext ⟨j, x⟩
  rw [← mem_blk, ← mem_blk, h]

theorem bp_fix {p : ℕ → Equiv.Perm B} {T : Set P} (h : ∀ j, ¬ nt (blk T j)) : bp p '' T = T := by
  apply eq_of_blk
  intro j
  rw [blk_bp, act_of_not_nt _ (h j)]

/-- `σ` dodges the family `S`. -/
def Dod {α : Type} (S : Set (Set α)) (s : Equiv.Perm α) : Prop := ∀ t ∈ S, s '' t ∉ S

theorem Dod.symm {α : Type} {S : Set (Set α)} {s : Equiv.Perm α} (h : Dod S s) : Dod S s.symm := by
  intro t ht ht'
  apply h _ ht'
  rwa [Equiv.image_symm_image] 

/-- the admissible block permutations -/
def isB (s : Equiv.Perm B) : Prop := s = b ∨ s = b.symm
def isA (s : Equiv.Perm B) : Prop := s = a ∨ s = a.symm

theorem not_isA_of_isB {s : Equiv.Perm B} (h : isB s) : ¬ isA s := by
  rcases h with rfl | rfl <;> rintro (h | h)
  · exact absurd (congrArg (fun s : Equiv.Perm B => s 3) h) (by decide)
  · exact absurd (congrArg (fun s : Equiv.Perm B => s 0) h) (by decide)
  · exact absurd (congrArg (fun s : Equiv.Perm B => s 0) h) (by decide)
  · exact absurd (congrArg (fun s : Equiv.Perm B => s 0) h) (by decide)

theorem good_act {s : Equiv.Perm B} (hs : isA s ∨ isB s) {A : Finset B} (h : good A) : ¬ good (act s A) := by
  have key : ∀ t : Equiv.Perm B, (∀ A, good A → ¬ good (act t A)) → ∀ A, good A → ¬ good (act t.symm A) := by
    intro t ht A hA hA'
    have := ht _ hA'
    rw [act_act_symm] at this
    exact this hA
  rcases hs with (rfl | rfl) | (rfl | rfl)
  · exact good_a A h
  · exact key a good_a A h
  · exact good_b A h
  · exact key b good_b A h

theorem isA_symm {s : Equiv.Perm B} (h : isA s) : isA s.symm := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem isB_symm {s : Equiv.Perm B} (h : isB s) : isB s.symm := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- (6): the admissible blockwise permutations dodge `SS`. -/
theorem dod_bp {p : ℕ → Equiv.Perm B} (h : ∀ j, isA (p j) ∨ isB (p j)) (hU : ∀ᶠ j in (U : Filter ℕ), isB (p j)) :
    Dod SS (bp p) := by
  intro T hT hT'
  rcases hT with ⟨h1, h2⟩ | ⟨h1, i, hi, hg⟩
  · rcases hT' with ⟨h3, h4⟩ | ⟨h3, _⟩
    · obtain ⟨j, hj, hj', hj''⟩ := (h2.and (h4.and hU)).exists
      rw [blk_bp] at hj'
      rcases hj'' with h5 | h5 <;> rw [h5] at hj'
      · exact good'_b hj hj'
      · exact good'_bs hj hj'
    · exact h3 ((typeU_bp p T).2 h1)
  · rcases hT' with ⟨h3, _⟩ | ⟨_, i', hi', hg'⟩
    · exact h1 ((typeU_bp p T).1 h3)
    · have : i = i' := fst_unique ((fst_bp p T i).2 hi) hi'
      subst this
      rw [blk_bp] at hg'
      exact good_act (h i) hg hg'

theorem swap_lemma (s : Equiv.Perm B) (x0 : B) : ∃ A A' : Finset B, good A ∧ good A' ∧
    ∀ x, x ≠ x0 → (x ∈ A ↔ s x ∈ A') := by
  by_cases h : ∃ A, good A ∧ good (act s A)
  · obtain ⟨A, h1, h2⟩ := h
    refine ⟨A, act s A, h1, h2, fun x _ => ?_⟩
    rw [act, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  · push Not at h
    have hs : s ∈ [a, a.symm, b, b.symm] := by
      rcases classify s h with h | h | h | h <;> simp [h]
    obtain ⟨A, h1, h2⟩ := almost s hs x0
    refine ⟨A, _, h1, h2, fun x hx => ?_⟩
    have hne : s x ≠ s x0 := fun h => hx (s.injective h)
    rw [Finset.mem_symmDiff, Finset.mem_singleton, act, Finset.mem_map_equiv, Equiv.symm_apply_apply]
    simp [hne]

/-- a permutation dodging `SS` preserves every block -/
theorem blocks {s : Equiv.Perm P} (hs : Dod SS s) : ∀ (j : ℕ) (x : B), (s (j, x)).1 = j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_contra hcon
    push Not at hcon
    obtain ⟨x0, hx0⟩ := hcon
    -- blocks below `j` are preserved in both directions
    have back : ∀ q : P, (s q).1 < j → q.1 = (s q).1 := by
      intro q hq
      have hinj : Function.Injective (fun x : B => (s ((s q).1, x)).2) := by
        intro x y hxy
        have h1 := ih _ hq x
        have h2 := ih _ hq y
        have : s ((s q).1, x) = s ((s q).1, y) := Prod.ext (h1.trans h2.symm) hxy
        exact congrArg Prod.snd (s.injective this)
      obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 hinj) (s q).2
      have : s ((s q).1, x) = s q := Prod.ext (ih _ hq x) hx
      exact (congrArg Prod.fst (s.injective this)).symm
    -- the injection of a part of the block `j` into the block
    let Q : B → Prop := fun x => (s (j, x)).1 = j
    let f : B → B := fun x => (s (j, x)).2
    have hf : Set.InjOn f {x | Q x} := by
      intro x hx y hy hxy
      have : s (j, x) = s (j, y) := Prod.ext ((show (s (j, x)).1 = j from hx).trans (show (s (j, y)).1 = j from hy).symm) hxy
      exact congrArg Prod.snd (s.injective this)
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm B, ∀ x, Q x → σ x = f x := by
      classical
      let e : {x // Q x} ≃ {y // y ∈ f '' {x | Q x}} := Equiv.Set.imageOfInjOn f {x | Q x} hf
      refine ⟨e.extendSubtype, fun x hx => ?_⟩
      rw [Equiv.extendSubtype_apply_of_mem e x hx]
      rfl
    obtain ⟨A, A', hA, hA', hAA⟩ := swap_lemma σ x0
    let T : Set P := {q | (q.1 = j ∧ q.2 ∈ A) ∨ (q.1 ≠ j ∧ (s q).1 = j ∧ (s q).2 ∈ A')}
    have hTj : blk T j = A := by
      ext x
      rw [mem_blk]
      constructor
      · rintro (h | h)
        · exact h.2
        · exact absurd rfl h.1
      · intro h
        exact Or.inl ⟨rfl, h⟩
    have hTk : ∀ k < j, blk T k = ∅ := by
      intro k hk
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_blk] at hx
      rcases hx with h | h
      · exact absurd h.1 hk.ne
      · have := ih k hk x
        rw [h.2.1] at this
        exact absurd this hk.ne'
    have hTfin : T.Finite := by
      have h1 : ({q : P | q.1 = j}).Finite := by
        have : {q : P | q.1 = j} = (fun x : B => (j, x)) '' Set.univ := by
          ext ⟨k, x⟩
          simp [eq_comm]
        rw [this]
        exact Set.toFinite _
      have h2 : (s ⁻¹' {q : P | q.1 = j}).Finite := h1.preimage (s.injective.injOn)
      refine (h1.union h2).subset ?_
      rintro q (h | h)
      · exact Or.inl h.1
      · exact Or.inr h.2.1
    have blkfin : ∀ T : Set P, T.Finite → ¬ typeU T := by
      intro T hT
      apply not_typeU_of_finite
      refine (hT.image Prod.fst).subset ?_
      intro k hk
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hk.1
      exact ⟨(k, x), mem_blk.1 hx, rfl⟩
    have not_nt_empty : ¬ nt ∅ := fun h => h.1 rfl
    have hT : T ∈ SS := by
      refine Or.inr ⟨blkfin T hTfin, j, ⟨?_, fun k hk => ?_⟩, ?_⟩
      · rw [hTj]; exact good_nt A hA
      · rw [hTk k hk]; exact not_nt_empty
      · rw [hTj]; exact hA
    apply hs T hT
    have hsj : blk (s '' T) j = A' := by
      ext y
      rw [mem_blk, Set.mem_image_equiv]
      have hq : s (s.symm (j, y)) = (j, y) := s.apply_symm_apply _
      generalize s.symm (j, y) = q at hq
      by_cases hq1 : q.1 = j
      · obtain ⟨k, x⟩ := q
        simp only at hq1
        subst hq1
        have hQ : Q x := by
          change (s (k, x)).1 = k
          rw [hq]
        have hx : x ≠ x0 := by
          rintro rfl
          exact hx0 hQ
        have hfx : σ x = y := by
          rw [hσ x hQ]
          change (s (k, x)).2 = y
          rw [hq]
        rw [← hfx, ← hAA x hx]
        constructor
        · rintro (h | h)
          · exact h.2
          · exact absurd rfl h.1
        · intro h
          exact Or.inl ⟨rfl, h⟩
      · constructor
        · rintro (h | h)
          · exact absurd h.1 hq1
          · have := h.2.2
            rwa [hq] at this
        · intro h
          refine Or.inr ⟨hq1, ?_, ?_⟩
          · rw [hq]
          · rw [hq]; exact h
    refine Or.inr ⟨blkfin _ (hTfin.image s), j, ⟨?_, fun k hk => ?_⟩, ?_⟩
    · rw [hsj]; exact good_nt A' hA'
    · have : blk (s '' T) k = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [mem_blk] at hy
        obtain ⟨q, hq, hqy⟩ := hy
        have h1 : (s q).1 = k := by rw [hqy]
        have h2 := back q (by rw [h1]; exact hk)
        rw [h1] at h2
        obtain ⟨k', x⟩ := q
        simp only at h2
        subst h2
        have : x ∈ blk T k' := mem_blk.2 hq
        rw [hTk k' hk] at this
        exact absurd this (Finset.notMem_empty x)
      rw [this]; exact not_nt_empty
    · rw [hsj]; exact hA'

theorem exists_bp {s : Equiv.Perm P} (hs : Dod SS s) : ∃ p : ℕ → Equiv.Perm B, s = bp p := by
  have h := blocks hs
  have hinj : ∀ j, Function.Injective (fun x : B => (s (j, x)).2) := by
    intro j x y hxy
    have : s (j, x) = s (j, y) := Prod.ext ((h j x).trans (h j y).symm) hxy
    exact congrArg Prod.snd (s.injective this)
  refine ⟨fun j => Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hinj j)), ?_⟩
  apply Equiv.ext
  rintro ⟨j, x⟩
  rw [bp_apply]
  exact Prod.ext (h j x) rfl

/-- the set `{j} × A` -/
def one (j : ℕ) (A : Finset B) : Set P := {q | q.1 = j ∧ q.2 ∈ A}

theorem blk_one (j : ℕ) (A : Finset B) : blk (one j A) j = A := by
  ext x
  rw [mem_blk]
  exact and_iff_right rfl

theorem blk_one_ne {j k : ℕ} (A : Finset B) (h : k ≠ j) : blk (one j A) k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  exact h (mem_blk.1 hx).1

theorem not_nt_empty : ¬ nt ∅ := fun h => h.1 rfl

theorem not_typeU_one (j : ℕ) (A : Finset B) : ¬ typeU (one j A) := by
  apply not_typeU_of_finite
  refine (Set.finite_singleton j).subset ?_
  intro k hk
  by_contra hne
  have h1 : nt (blk (one j A) k) := hk
  rw [blk_one_ne A hne] at h1
  exact not_nt_empty h1

theorem fst_one {j : ℕ} {A : Finset B} (h : nt A) : fst (one j A) j := by
  refine ⟨by rwa [blk_one], fun k hk => ?_⟩
  rw [blk_one_ne A hk.ne]
  exact not_nt_empty

theorem one_mem_SS {j : ℕ} {A : Finset B} (h : nt A) : one j A ∈ SS ↔ good A := by
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, i, hi, hg⟩)
    · exact absurd h1 (not_typeU_one j A)
    · have : i = j := fst_unique hi (fst_one h)
      subst this
      rwa [blk_one] at hg
  · intro hg
    exact Or.inr ⟨not_typeU_one j A, j, fst_one h, by rwa [blk_one]⟩

theorem bp_one (p : ℕ → Equiv.Perm B) (j : ℕ) (A : Finset B) : bp p '' one j A = one j (act (p j) A) := by
  apply eq_of_blk
  intro k
  rw [blk_bp]
  by_cases h : k = j
  · subst h
    rw [blk_one, blk_one]
  · rw [blk_one_ne _ h, blk_one_ne _ h]
    rfl

theorem dod_isAB {p : ℕ → Equiv.Perm B} (hs : Dod SS (bp p)) (j : ℕ) : isA (p j) ∨ isB (p j) := by
  have : ∀ A, good A → ¬ good (act (p j) A) := by
    intro A hA hA'
    apply hs (one j A) ((one_mem_SS (good_nt A hA)).2 hA)
    rw [bp_one]
    exact (one_mem_SS (nt_act_of _ (good_nt A hA))).2 hA'
  rcases classify (p j) this with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- a set whose image under `a` stays in the second family -/
def A1 : Finset B := {3, 4}

theorem A1_good' : good' A1 := by decide +kernel

theorem A1_good'_a : good' (act a A1) := by decide +kernel

theorem dod_U {p : ℕ → Equiv.Perm B} (hs : Dod SS (bp p)) : ∀ᶠ j in (U : Filter ℕ), isB (p j) := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have hA : ∀ᶠ j in (U : Filter ℕ), isA (p j) :=
    hcon.mono fun j hj => (dod_isAB hs j).resolve_right hj
  classical
  let C : ℕ → Finset B := fun j => if p j = a then A1 else act a A1
  let T : Set P := {q | q.2 ∈ C q.1}
  have hTj : ∀ j, blk T j = C j := by
    intro j
    ext x
    rw [mem_blk]
    rfl
  have hC : ∀ j, good' (C j) := by
    intro j
    by_cases h : p j = a
    · simp only [C, if_pos h]; exact A1_good'
    · simp only [C, if_neg h]; exact A1_good'_a
  have hT : T ∈ SS := by
    refine Or.inl ⟨Eventually.of_forall fun j => ?_, Eventually.of_forall fun j => ?_⟩
    · rw [hTj]; exact good'_nt (hC j)
    · rw [hTj]; exact hC j
  apply hs T hT
  refine Or.inl ⟨Eventually.of_forall fun j => ?_, hA.mono fun j hj => ?_⟩
  · rw [blk_bp, hTj]; exact nt_act_of _ (good'_nt (hC j))
  · rw [blk_bp, hTj]
    by_cases h : p j = a
    · simp only [C, if_pos h]; rw [h]; exact A1_good'_a
    · have h' : p j = a.symm := hj.resolve_left h
      simp only [C, if_neg h]; rw [h', act_symm_act]; exact A1_good'

/-- the free set -/
def F : Finset B := {0}

theorem F_nt : nt F := by unfold nt; decide
theorem F_good : ¬ good F := by decide +kernel
theorem F_good_a : ¬ good (act a F) := by decide +kernel
theorem F_good_as : ¬ good (act a.symm F) := by decide +kernel
theorem F_ne : act a F ≠ F := by decide +kernel

/-- the additional members of a family that contains `SS` and is dodged by `bp p` -/
theorem extra {S : Set (Set P)} (hS : SS ⊆ S) {p : ℕ → Equiv.Perm B} (hs : Dod S (bp p)) {T : Set P} (hT : T ∈ S)
    (hT' : T ∉ SS) : ¬ typeU T ∧ ∃ i, fst T i ∧ isA (p i) ∧ ¬ good (blk T i) ∧ ¬ good (act a (blk T i)) ∧
      ¬ good (act a.symm (blk T i)) := by
  have hd : Dod SS (bp p) := fun t ht ht' => hs t (hS ht) (hS ht')
  have h1 : bp p '' T ∉ SS := fun h => hs T hT (hS h)
  have h2 : bp (fun j => (p j).symm) '' T ∉ SS := by
    rw [← bp_symm]
    exact fun h => hs.symm T hT (hS h)
  have hnU : ¬ typeU T := by
    intro hU
    have h3 : ∀ᶠ j in (U : Filter ℕ), ¬ good' (blk T j) := by
      rw [Ultrafilter.eventually_not]
      exact fun h => hT' (Or.inl ⟨hU, h⟩)
    have h4 : ∀ᶠ j in (U : Filter ℕ), good' (act (p j) (blk T j)) ∨ good' (act (p j).symm (blk T j)) := by
      filter_upwards [h3, hU, dod_U hd] with j hj hj' hj''
      rcases hj'' with h | h <;> rw [h]
      · exact max'_b hj' hj
      · exact (max'_b hj' hj).symm
    rw [Ultrafilter.eventually_or] at h4
    rcases h4 with h4 | h4
    · apply h1
      refine Or.inl ⟨(typeU_bp p T).2 hU, ?_⟩
      simpa only [blk_bp] using h4
    · apply h2
      refine Or.inl ⟨(typeU_bp _ T).2 hU, ?_⟩
      simpa only [blk_bp] using h4
  refine ⟨hnU, ?_⟩
  have hex : ∃ i, nt (blk T i) := by
    by_contra hcon
    push Not at hcon
    have := hs T hT
    rw [bp_fix hcon] at this
    exact this hT
  classical
  let i := Nat.find hex
  have hi : fst T i := ⟨Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have g0 : ¬ good (blk T i) := fun h => hT' (Or.inr ⟨hnU, i, hi, h⟩)
  have g1 : ¬ good (act (p i) (blk T i)) := by
    intro h
    apply h1
    refine Or.inr ⟨fun h => hnU ((typeU_bp p T).1 h), i, (fst_bp p T i).2 hi, ?_⟩
    rwa [blk_bp]
  have g2 : ¬ good (act (p i).symm (blk T i)) := by
    intro h
    apply h2
    refine Or.inr ⟨fun h => hnU ((typeU_bp _ T).1 h), i, (fst_bp _ T i).2 hi, ?_⟩
    rwa [blk_bp]
  refine ⟨i, hi, ?_⟩
  rcases dod_isAB hd i with h | h
  · refine ⟨h, g0, ?_⟩
    rcases h with h | h <;> rw [h] at g1 g2
    · exact ⟨g1, g2⟩
    · exact ⟨g2, g1⟩
  · exfalso
    rcases h with h | h <;> rw [h] at g1 g2
    · rcases max_b _ hi.1.1 hi.1.2 with h | h | h
      · exact g0 h
      · exact g1 h
      · exact g2 h
    · rcases max_b _ hi.1.1 hi.1.2 with h | h | h
      · exact g0 h
      · exact g2 h
      · exact g1 h

/-- No dodging family that contains `SS` is maximal. -/
theorem no_max {S : Set (Set P)} (hS : SS ⊆ S) {s : Equiv.Perm P} (hs : Dod S s) :
    ∃ X, X ∉ S ∧ ∃ s' : Equiv.Perm P, Dod (insert X S) s' := by
  have hd : Dod SS s := fun t ht ht' => hs t (hS ht) (hS ht')
  obtain ⟨p, rfl⟩ := exists_bp hd
  obtain ⟨j, hj⟩ := (dod_U hd).exists
  have hnA : ¬ isA (p j) := not_isA_of_isB hj
  let p' : ℕ → Equiv.Perm B := Function.update p j a
  have hp'j : p' j = a := Function.update_self j a p
  have hp' : ∀ k, k ≠ j → p' k = p k := fun k hk => Function.update_of_ne hk a p
  have hd' : Dod SS (bp p') := by
    apply dod_bp
    · intro k
      by_cases h : k = j
      · subst h; rw [hp'j]; exact Or.inl (Or.inl rfl)
      · rw [hp' k h]; exact dod_isAB hd k
    · have hne : ∀ᶠ k in (U : Filter ℕ), k ≠ j := by
        have : ({j} : Set ℕ) ∉ U := (Set.finite_singleton j).notMem_hyperfilter
        have h2 := Ultrafilter.compl_mem_iff_notMem.2 this
        exact h2
      filter_upwards [dod_U hd, hne] with k hk hkj
      rw [hp' k hkj]; exact hk
  let X : Set P := one j F
  have hXS : X ∉ S := by
    intro hX
    obtain ⟨_, i, hi, hA, _⟩ := extra hS hs hX (fun h => F_good ((one_mem_SS F_nt).1 h))
    have : i = j := fst_unique hi (fst_one F_nt)
    subst this
    exact hnA hA
  have hX1 : bp p' '' X = one j (act a F) := by rw [bp_one, hp'j]
  have hX2 : bp p' '' X ∉ S := by
    rw [hX1]
    intro h
    obtain ⟨_, i, hi, hA, _⟩ := extra hS hs h (fun h => F_good_a ((one_mem_SS (nt_act_of a F_nt)).1 h))
    have : i = j := fst_unique hi (fst_one (nt_act_of a F_nt))
    subst this
    exact hnA hA
  refine ⟨X, hXS, bp p', ?_⟩
  intro T hT hT'
  rcases hT with rfl | hT
  · rcases hT' with h | h
    · rw [hX1] at h
      have := congrArg (fun T => blk T j) h
      simp only [X, blk_one] at this
      exact F_ne this
    · exact hX2 h
  · by_cases hTS : T ∈ SS
    · rcases hT' with h | h
      · -- T = p'⁻¹ X
        have hT2 : T = bp (fun k => (p' k).symm) '' X := by
          rw [← h, ← bp_symm, Equiv.symm_image_image]
        rw [bp_one] at hT2
        simp only [hp'j] at hT2
        rw [hT2, one_mem_SS (nt_act_of _ F_nt)] at hTS
        exact F_good_as hTS
      · have hn := hd' T hTS
        obtain ⟨hU, i, hi, hA, g0, g1, g2⟩ := extra hS hs h hn
        have hij : i ≠ j := by
          rintro rfl
          exact hnA hA
        rw [blk_bp, hp' i hij] at g1 g2
        have hTi : ¬ good (blk T i) := by
          rcases hA with h | h <;> rw [h] at g1 g2
          · rwa [act_symm_act] at g2
          · rwa [act_act_symm] at g1
        rcases hTS with ⟨h1, _⟩ | ⟨_, i', hi', hg⟩
        · exact hU ((typeU_bp p' T).2 h1)
        · have : i' = i := fst_unique hi' ((fst_bp p' T i).1 hi)
          subst this
          exact hTi hg
    · obtain ⟨hU, i, hi, hA, g0, g1, g2⟩ := extra hS hs hT hTS
      have hij : i ≠ j := by
        rintro rfl
        exact hnA hA
      have hi' : fst (bp p' '' T) i := (fst_bp p' T i).2 hi
      rcases hT' with h | h
      · rw [h] at hi'
        exact hij (fst_unique hi' (fst_one F_nt))
      · by_cases hn : bp p' '' T ∈ SS
        · rcases hn with ⟨h1, _⟩ | ⟨_, i', hi'', hg⟩
          · exact hU ((typeU_bp p' T).1 h1)
          · have : i' = i := fst_unique hi'' hi'
            subst this
            rw [blk_bp, hp' i' hij] at hg
            rcases hA with h | h <;> rw [h] at hg
            · exact g1 hg
            · exact g2 hg
        · obtain ⟨_, i', hi'', hA', k0, k1, k2⟩ := extra hS hs h hn
          have : i' = i := fst_unique hi'' hi'
          subst this
          rw [blk_bp, hp' i' hij] at k0 k1 k2
          rcases hA with h | h <;> rw [h] at k0 k1 k2
          · rcases near_a (blk T i') hi.1.1 hi.1.2 with h | h | h | h
            · exact g0 h
            · exact g1 h
            · exact k1 h
            · exact g2 h
          · have hn := nt_act_of a.symm hi.1
            rcases near_a (act a.symm (blk T i')) hn.1 hn.2 with h | h | h | h
            · exact g2 h
            · rw [act_act_symm] at h; exact g0 h
            · rw [act_act_symm] at h; exact g1 h
            · exact k2 h

end BijDodge

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473441.main) := by
  intro H
  let e : ℕ ≃ ℕ × Fin 6 := Nat.divModEquiv 6
  let S : Set (Set ℕ) := {t | e '' t ∈ BijDodge.SS}
  have himg : ∀ (s : Equiv.Perm BijDodge.P) (t : Set ℕ), e '' ((e.trans (s.trans e.symm)) '' t) = s '' (e '' t) := by
    intro s t
    rw [← Set.image_comp, ← Set.image_comp]
    congr 1
    funext x
    simp
  have himg' : ∀ (s : Equiv.Perm ℕ) (t : Set ℕ), (e.symm.trans (s.trans e)) '' (e '' t) = e '' (s '' t) := by
    intro s t
    rw [← Set.image_comp, ← Set.image_comp]
    congr 1
    funext x
    simp
  have hS : OMA.S_mo_473441.Dodges S := by
    refine ⟨e.trans ((BijDodge.bp fun _ => BijDodge.b).trans e.symm), ?_⟩
    intro t ht ht'
    have h1 : e '' ((e.trans ((BijDodge.bp fun _ => BijDodge.b).trans e.symm)) '' t) ∈ BijDodge.SS := ht'
    rw [himg] at h1
    exact BijDodge.dod_bp (p := fun _ => BijDodge.b) (fun _ => Or.inr (Or.inl rfl))
      (Filter.Eventually.of_forall fun _ => Or.inl rfl) _ ht h1
  obtain ⟨T, hST, ⟨s, hs⟩, hmax⟩ := H S hS
  let T' : Set (Set BijDodge.P) := {X | e.symm '' X ∈ T}
  have hSS : BijDodge.SS ⊆ T' := by
    intro X hX
    apply hST
    change e '' (e.symm '' X) ∈ BijDodge.SS
    rwa [Equiv.image_symm_image]
  have hs' : BijDodge.Dod T' (e.symm.trans (s.trans e)) := by
    intro X hX hX'
    have h1 : e.symm '' ((e.symm.trans (s.trans e)) '' X) ∈ T := hX'
    have h2 : (e.symm.trans (s.trans e)) '' X = e '' (s '' (e.symm '' X)) := by
      rw [← himg', Equiv.image_symm_image]
    rw [h2, Equiv.symm_image_image] at h1
    exact hs _ hX h1
  obtain ⟨X, hX, s', hs''⟩ := BijDodge.no_max hSS hs'
  refine hmax (e.symm '' X) hX ⟨e.trans (s'.trans e.symm), ?_⟩
  have key : ∀ t : Set ℕ, t ∈ insert (e.symm '' X) T → e '' t ∈ insert X T' := by
    rintro t (rfl | ht)
    · left
      rw [Equiv.image_symm_image]
    · right
      change e.symm '' (e '' t) ∈ T
      rwa [Equiv.symm_image_image]
  intro t ht ht'
  have h1 := key _ ht'
  rw [himg] at h1
  exact hs'' _ (key t ht) h1
