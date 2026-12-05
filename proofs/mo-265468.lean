import OMAStatements.S_mo_265468
import Mathlib.Combinatorics.Pigeonhole

/-!
# A signed counterexample to the Hadamard rank bound

The real-matrix construction and the tensor lemmas in the first namespace are due
to the contributor of desk note 486844. The code of those tensor lemmas is
adapted from the Apache-2.0 project fork at
https://github.com/dtcrb/open-math-agents/blob/a604de7654c41a8f90268063837365eaa3dc9a6e/proofs/mo-265468.lean
The signed seed, the equal-weight fiber bound, and the signed counterexample are
new here. They also resolve the additional question about entries in {0,1,-1}
in https://mathoverflow.net/questions/265468 .

For a seed of size b with c classes we obtain an admissible matrix indexed by
constant-sum words of length k in p letters, each with b choices at each place.
The row count is at least floor(p^k/(kp+1)) b^k, while an explicit factorization
bounds its rank by (b+pc)^k. The 24-class seed has b=34344. The strict
inequality is certified at k=10 and p=2862 without expanding the matrix.
-/

namespace Balanced265468

section Generic

variable {C Row B F : Type*} {p : ℕ}
  [Fintype C]

/-- Product of copies of an entry, with only the words in the image of w allowed. -/
noncomputable def weave (w : Row → C → Fin p)
    (M : Matrix (Fin p × B) (Fin p × B) ℝ) :
    Matrix (Row × (C → B)) (Row × (C → B)) ℝ :=
  fun x y => ∏ i, M (w x.1 i,x.2 i) (w y.1 i,y.2 i)

theorem weave_diag (w : Row → C → Fin p) (M : Matrix (Fin p × B) (Fin p × B) ℝ)
    (hdiag : ∀ x, M x x = 1) (x : Row × (C → B)) : weave w M x x = 1 := by
  simp only [weave, hdiag, Finset.prod_const_one]

private theorem word_decrease (w : Row → C → Fin p) (hw : Function.Injective w)
    (z : ℕ) (hz : ∀ x, (∑ i, (w x i).val) = z) {x y : Row} (hxy : x ≠ y) :
    ∃ i, w y i < w x i := by
  classical
  by_contra h
  have hle (i : C) : w x i ≤ w y i := le_of_not_gt (fun hi => h ⟨i,hi⟩)
  apply hxy
  apply hw
  funext i
  refine le_antisymm (hle i) (le_of_not_gt ?_)
  intro hi
  have hh : (∑ j, (w x j).val) < ∑ j, (w y j).val :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i,Finset.mem_univ i,hi⟩
  rw [hz x,hz y] at hh
  exact (lt_irrefl _ hh)

variable [DecidableEq C]

theorem weave_off [Fintype Row] [Fintype B] [DecidableEq B] (w : Row → C → Fin p) (hw : Function.Injective w)
    (z : ℕ) (hz : ∀ x, (∑ i, (w x i).val) = z)
    (M : Matrix (Fin p × B) (Fin p × B) ℝ)
    (hlo : ∀ (i j : Fin p) (a b : B), j ≤ i →
      M (i,a) (j,b) = if a=b then 1 else 0)
    (hup : ∀ (i j : Fin p) (a : B), i < j → M (i,a) (j,a)=0)
    (hreturn : ∀ (i j h : Fin p) (a : B), j < i →
      (∑ b : B, M (j,a) (h,b)*M (h,b) (i,a))=0)
    (x y : Row × (C → B)) (hne : x ≠ y) (hnz : weave w M x y ≠ 0) :
    weave w M y x = 0 ∧ (weave w M * weave w M) y x = 0 := by
  have hn (i : C) : M (w x.1 i,x.2 i) (w y.1 i,y.2 i) ≠ 0 := by
    intro h
    exact hnz (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have hfirst : x.1 ≠ y.1 := by
    intro he
    apply hne
    refine Prod.ext he (funext fun i => ?_)
    by_contra ht
    apply hn i
    have hle : w y.1 i ≤ w x.1 i := by
      simpa only [he] using (le_rfl : w y.1 i ≤ w y.1 i)
    rw [hlo _ _ _ _ hle, if_neg ht]
  obtain ⟨i,hi⟩ := word_decrease w hw z hz hfirst
  have he : x.2 i = y.2 i := by
    by_contra h
    apply hn i
    rw [hlo _ _ _ _ hi.le, if_neg h]
  constructor
  · unfold weave
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [← he]
    exact hup _ _ _ hi
  · rw [Matrix.mul_apply,Fintype.sum_prod_type]
    refine Finset.sum_eq_zero (fun v _ => ?_)
    change (∑ d : C → B,
      (∏ j, M (w y.1 j,y.2 j) (w v j,d j)) *
      (∏ j, M (w v j,d j) (w x.1 j,x.2 j))) = 0
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (j : C) (b : B) =>
      M (w y.1 j,y.2 j) (w v j,b) * M (w v j,b) (w x.1 j,x.2 j))]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [← he]
    exact hreturn _ _ _ _ hi

theorem weave_factor [Fintype F] (w : Row → C → Fin p)
    (M : Matrix (Fin p × B) (Fin p × B) ℝ)
    (L : Matrix (Fin p × B) F ℝ) (R : Matrix F (Fin p × B) ℝ)
    (hfactor : M = L*R) :
    ∃ (LL : Matrix (Row × (C → B)) (C → F) ℝ)
      (RR : Matrix (C → F) (Row × (C → B)) ℝ), weave w M = LL * RR := by
  let LL : Matrix (Row × (C → B)) (C → F) ℝ := fun x d => ∏ i, L (w x.1 i,x.2 i) (d i)
  let RR : Matrix (C → F) (Row × (C → B)) ℝ := fun d y => ∏ i, R (d i) (w y.1 i,y.2 i)
  have hf : weave w M = LL * RR := by
    ext x y
    change (∏ i, M (w x.1 i,x.2 i) (w y.1 i,y.2 i)) =
      ∑ d : C → F, (∏ i, L (w x.1 i,x.2 i) (d i)) * (∏ i, R (d i) (w y.1 i,y.2 i))
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : C) (k : F) =>
      L (w x.1 i,x.2 i) k * R k (w y.1 i,y.2 i))]
    simp only [hfactor,Matrix.mul_apply]
  exact ⟨LL, RR, hf⟩

theorem weave_rank [Fintype Row] [Fintype B] [Fintype F] (w : Row → C → Fin p)
    (M : Matrix (Fin p × B) (Fin p × B) ℝ)
    (L : Matrix (Fin p × B) F ℝ) (R : Matrix F (Fin p × B) ℝ)
    (hfactor : M = L*R) : (weave w M).rank ≤ (Fintype.card F) ^ (Fintype.card C) := by
  obtain ⟨LL,RR,hf⟩ := weave_factor w M L R hfactor
  rw [hf]
  calc
    (LL * RR).rank ≤ LL.rank := Matrix.rank_mul_le_left LL RR
    _ ≤ Fintype.card (C → F) := Matrix.rank_le_card_width LL
    _ = _ := Fintype.card_fun

end Generic

end Balanced265468

namespace SignedWeave
open scoped BigOperators
open Balanced265468
section
variable {B J : Type} [Fintype B] [Fintype J] [DecidableEq B] [DecidableEq J]
variable (p : ℕ) (cl : B → J) (v : J → B → ℝ)
private def delta (a b : B) : ℝ := if a=b then 1 else 0
private lemma delta_left (a : B) (f : B → ℝ) : (∑ b, delta a b*f b)=f a := by simp [delta,ite_mul]
private lemma delta_right (a : B) (f : B → ℝ) : (∑ b, f b*delta b a)=f a := by simp [delta,mul_ite]

noncomputable def seed : Matrix (Fin p × B) (Fin p × B) ℝ := fun x y =>
  delta x.2 y.2 - (if x.1<y.1 then v (cl x.2) y.2 else 0)
noncomputable def leftMat : Matrix (Fin p × B) (B ⊕ (Fin p × J)) ℝ := fun x z =>
  match z with
  | .inl a => delta x.2 a
  | .inr (k,r) => if x.1<k then (if cl x.2=r then -1 else 0) else 0
noncomputable def rightMat : Matrix (B ⊕ (Fin p × J)) (Fin p × B) ℝ := fun z y =>
  match z with
  | .inl a => delta a y.2
  | .inr (k,r) => if k=y.1 then v r y.2 else 0

theorem factor : seed p cl v = leftMat p cl * rightMat p v := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  change delta a b - (if i < j then v (cl a) b else 0) =
    (∑ z : B, delta a z * delta z b) +
    ∑ z : Fin p × J,
      (if i < z.1 then (if cl a=z.2 then -1 else 0) else 0) *
      (if z.1=j then v z.2 b else 0)
  rw [delta_left,Fintype.sum_prod_type]
  simp only [mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  by_cases hij : i < j <;> simp [hij,ite_mul,sub_eq_add_neg]

omit [Fintype B] [Fintype J] [DecidableEq J] in
theorem diag (x : Fin p × B) : seed p cl v x x=1 := by simp [seed,delta]
omit [Fintype B] [Fintype J] [DecidableEq J] in
theorem lower (i j : Fin p) (a b : B) (h : j ≤ i) :
    seed p cl v (i,a) (j,b)=if a=b then 1 else 0 := by simp [seed,not_lt.mpr h,delta]
omit [Fintype B] [Fintype J] [DecidableEq J] in
theorem upper (d : ∀ a, v (cl a) a=1) (i j : Fin p) (a : B) (h : i < j) :
    seed p cl v (i,a) (j,a)=0 := by simp [seed,h,delta,d]
omit [Fintype J] [DecidableEq J] in
theorem back (d : ∀ a, v (cl a) a=1)
    (hret : ∀ a, (∑ b, v (cl a) b*v (cl b) a)=1)
    (i j h : Fin p) (a : B) (hji : j < i) :
    (∑ b : B, seed p cl v (j,a) (h,b)*seed p cl v (h,b) (i,a))=0 := by
  by_cases h1 : j < h
  · by_cases h2 : h < i
    · simp only [seed,h1,h2,if_true,sub_mul,mul_sub,Finset.sum_sub_distrib]
      rw [delta_left,delta_left,delta_right,hret]
      simp [delta,d]
    · simp only [seed,h1,h2,if_true,if_false,sub_zero]
      rw [delta_right]
      simp [d,delta]
  · have h2 : h < i := lt_of_le_of_lt (le_of_not_gt h1) hji
    simp only [seed,h1,h2,if_true,if_false,sub_zero]
    rw [delta_left]
    simp [d,delta]

omit [Fintype B] [Fintype J] [DecidableEq J] in
theorem signed (d : ∀ a, v (cl a) a=1) (vs : ∀ j b, v j b=0 ∨ v j b=1 ∨ v j b= -1)
    (x y : Fin p × B) : (seed p cl v x y)^3=seed p cl v x y := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  by_cases h : i < j <;> by_cases e : a=b
  · subst b; simp [seed,h,delta,d]
  · rcases vs (cl a) b with H|H|H <;> norm_num [seed,delta,h,e,H]
  · subst b; simp [seed,h,delta]
  · simp [seed,h,e,delta]
end

private def wt (k p : ℕ) (s : Fin k → Fin p) : Fin (k*p+1) :=
  ⟨∑ i, (s i).val, by
    have h : (∑ i, (s i).val) ≤ ∑ _ : Fin k, p :=
      Finset.sum_le_sum (fun i _ => (s i).isLt.le)
    simpa [Nat.lt_succ_iff] using h⟩

theorem counterexample {B J : Type} [Fintype B] [Fintype J] [DecidableEq B] [DecidableEq J]
    (cl : B → J) (v : J → B → ℝ) (d : ∀ a, v (cl a) a=1)
    (hret : ∀ a, (∑ b, v (cl a) b * v (cl b) a)=1)
    (vs : ∀ j b, v j b=0 ∨ v j b=1 ∨ v j b= -1)
    (k p : ℕ) (gap : ((Fintype.card B+p*Fintype.card J)^k)^3 <
      ((p^k/(k*p+1))*Fintype.card B^k)^2) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), OMA.S_mo_265468.Admissible A ∧
      (∀ i j, A i j=0 ∨ A i j=1 ∨ A i j= -1) ∧ A.rank^3<n^2 := by
  classical
  let f := wt k p
  obtain ⟨z,hz⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f
    (n:=p^k/(k*p+1)) (by simp; exact Nat.mul_div_le _ _)
  let V := {s : Fin k → Fin p // f s=z}
  have count : p^k/(k*p+1) ≤ Fintype.card V := by simpa [V,Fintype.card_subtype] using hz
  let w : V → Fin k → Fin p := Subtype.val
  have wi : Function.Injective w := Subtype.val_injective
  have ws (x : V) : (∑ j, (w x j).val)=z.val := congrArg Fin.val x.property
  let M := seed p cl v
  let W := V × (Fin k → B)
  let T : Matrix W W ℝ := weave w M
  have idia := weave_diag w M (diag p cl v)
  have off := weave_off w wi z.val ws M (lower p cl v) (upper p cl v d) (back p cl v d hret)
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  refine ⟨_,T.submatrix e e,⟨fun i => idia (e i),?_⟩,?_,?_⟩
  · intro i j ij val
    obtain ⟨h₁,h₂⟩ := off (e i) (e j) (e.injective.ne ij) val
    refine ⟨h₁,?_⟩
    rw [Matrix.submatrix_mul_equiv T T e e e]
    exact h₂
  · intro i j
    let t := (T.submatrix e e) i j
    have eq : t^3=t := by
      change (∏ s, M (w (e i).1 s,(e i).2 s) (w (e j).1 s,(e j).2 s))^3 = _
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl (fun _ _ => signed p cl v d vs _ _)
    have eq' : t*(t-1)*(t+1)=0 := by linear_combination eq
    rcases mul_eq_zero.mp eq' with h|h
    · rcases mul_eq_zero.mp h with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (show t= -1 by linarith))
  · rw [Matrix.rank_submatrix]
    have hr := weave_rank w M (leftMat p cl) (rightMat p v) (factor p cl v)
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at hr
    have sz : (p^k/(k*p+1))*Fintype.card B^k ≤ Fintype.card W := by
      simpa [W,Fintype.card_fun] using Nat.mul_le_mul_right (Fintype.card B^k) count
    exact ((Nat.pow_le_pow_left hr 3).trans_lt gap).trans_le (Nat.pow_le_pow_left sz 2)

end SignedWeave

/-! Integer seed for the signed balanced-word construction. The three consecutive groups of
eight classes give the symmetric product matrix with blocks [I,-I,0; -I,I,T; 0,Tᵀ,2I−J],
where T has diagonal 1 and superdiagonals −1 at distances one and two. -/

namespace Signed265468

abbrev C := Fin 24

def size : C → ℕ :=
  ![52, 187, 425, 830, 1493, 2573, 4324, 7159,
    51, 186, 424, 829, 1492, 2572, 4323, 7158,
    108, 66, 40, 24, 14, 8, 4, 2]

abbrev B := (i : C) × Fin (size i)

def cl (a : B) : C := a.1

/-- Choose a signed matrix whose entrywise product with its transpose is the block matrix.
Its upper triangle consists of ones. -/
def pattern (i j : C) : ℤ :=
  let u := i.val % 8
  let v := j.val % 8
  if i ≤ j then 1
  else if i.val / 8 = j.val / 8 then
    if u = v then 1 else if i.val / 8 = 2 then -1 else 0
  else if j.val / 8 = 0 then
    if i.val / 8 = 1 ∧ u = v then -1 else 0
  else if u = v then 1 else if u = v + 1 ∨ u = v + 2 then -1 else 0

def val (i : C) (b : B) : ℝ := (pattern i (cl b) : ℝ)

theorem card_C : Fintype.card C = 24 := Fintype.card_fin _

theorem card_B : Fintype.card B = 34344 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  decide

theorem seed_diag (a : B) : val (cl a) a = 1 := by simp [val, pattern]

theorem seed_signed (i : C) (b : B) : val i b = 0 ∨ val i b = 1 ∨ val i b = -1 := by
  have hp : ∀ i j : C, pattern i j = 0 ∨ pattern i j = 1 ∨ pattern i j = -1 := by
    decide
  rcases hp i (cl b) with h | h | h <;> simp [val, h]

private theorem balance_certificate (i : C) :
    ∑ j : C, (size j : ℤ) * (pattern i j * pattern j i) = 1 := by
  have h : ∀ i : C, ∑ j : C, (size j : ℤ) * (pattern i j * pattern j i) = 1 := by
    decide
  exact h i

theorem seed_return (a : B) : ∑ b : B, val (cl a) b * val (cl b) a = 1 := by
  rw [Fintype.sum_sigma]
  simp only [val, cl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact_mod_cast balance_certificate a.1

end Signed265468

namespace Signed265468

theorem counterexample : ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    OMA.S_mo_265468.Admissible A ∧
    (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) ∧ A.rank ^ 3 < n ^ 2 := by
  apply SignedWeave.counterexample cl val seed_diag seed_return seed_signed 10 2862
  rw [card_B,card_C]
  decide

end Signed265468

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265468.main) := by
  intro h
  obtain ⟨n,A,ha,_,hlt⟩ := Signed265468.counterexample
  exact (Nat.not_le_of_lt hlt) (h n A ha)
