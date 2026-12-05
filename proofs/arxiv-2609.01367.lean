import OMAStatements.S_arxiv_2609_01367
import Mathlib

namespace OMA.P_arxiv_2609_01367

open OMA.S_arxiv_2609_01367

/-! ## Section 1: Explicit 4-element field `F4 = 𝔽₂[ω]/(ω² + ω + 1)` -/

private structure F4 where
  a : ZMod 2
  b : ZMod 2
  deriving DecidableEq

private instance : Fintype F4 where
  elems := {⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩}
  complete := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private instance : CommRing F4 where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.a + y.a, x.b + y.b⟩
  neg x := x
  mul x y := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  nsmul n x := if n % 2 = 0 then ⟨0, 0⟩ else x
  nsmul_zero x := rfl
  nsmul_succ n x := by
    change (if (n + 1) % 2 = 0 then (⟨0, 0⟩ : F4) else x) =
      (fun p q : F4 => ⟨p.a + q.a, p.b + q.b⟩) (if n % 2 = 0 then ⟨0, 0⟩ else x) x
    by_cases hn : n % 2 = 0
    · rw [if_pos hn, if_neg (by omega)]; revert x; decide
    · rw [if_neg hn, if_pos (by omega)]; revert x; decide
  zsmul n x := if n % 2 = 0 then ⟨0, 0⟩ else x
  zsmul_zero' x := rfl
  zsmul_succ' n x := by
    change (if ((n.succ : ℕ) : ℤ) % 2 = 0 then (⟨0, 0⟩ : F4) else x) =
      (fun p q : F4 => ⟨p.a + q.a, p.b + q.b⟩) (if (n : ℤ) % 2 = 0 then ⟨0, 0⟩ else x) x
    by_cases hn : (n : ℤ) % 2 = 0
    · rw [if_pos hn, if_neg (by omega)]; revert x; decide
    · rw [if_neg hn, if_pos (by omega)]; revert x; decide
  zsmul_neg' n x := by
    change (if Int.negSucc n % 2 = 0 then (⟨0, 0⟩ : F4) else x) =
      (if ((n.succ : ℕ) : ℤ) % 2 = 0 then ⟨0, 0⟩ else x)
    have hpar : (Int.negSucc n % 2 = 0) ↔ (((n.succ : ℕ) : ℤ) % 2 = 0) := by omega
    simp only [hpar]
  neg_add_cancel := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide

private lemma F4_mul_eq_zero {x y : F4} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  revert x y h; decide

private def F4.emb (c : ZMod 2) : F4 := ⟨c, 0⟩

private lemma F4_emb_zero : F4.emb 0 = 0 := rfl
private lemma F4_emb_one : F4.emb 1 = 1 := rfl
private lemma F4_emb_add (x y : ZMod 2) : F4.emb (x + y) = F4.emb x + F4.emb y := by
  revert x y; decide
private lemma F4_emb_mul (x y : ZMod 2) : F4.emb (x * y) = F4.emb x * F4.emb y := by
  revert x y; decide
private lemma F4_emb_inj {x y : ZMod 2} (h : F4.emb x = F4.emb y) : x = y := by
  revert x y h; decide
private lemma F4_emb_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    F4.emb (∑ i ∈ s, f i) = ∑ i ∈ s, F4.emb (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [F4_emb_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, F4_emb_add, ih]

private def F4.chi (t : ZMod 3) : F4 :=
  if t = 0 then ⟨1, 0⟩ else if t = 1 then ⟨0, 1⟩ else ⟨1, 1⟩

private lemma F4_chi_zero : F4.chi 0 = 1 := rfl
private lemma F4_chi_add (s t : ZMod 3) : F4.chi (s + t) = F4.chi s * F4.chi t := by
  revert s t; decide
private lemma F4_chi_ne_one {t : ZMod 3} (ht : t ≠ 0) : F4.chi t ≠ 1 := by
  revert t ht; decide
private lemma F4_chi_add_neg (t : ZMod 3) :
    F4.chi t + F4.chi (-t) = F4.emb (if t = 0 then 0 else 1) := by
  revert t; decide
private lemma F4_chi_sub_one_ne_zero {t : ZMod 3} (ht : t ≠ 0) : F4.chi t - 1 ≠ 0 := by
  revert t ht; decide
private lemma F4_chi_conj_lin (c : F4) (hc : c ≠ 0) :
    ∃ a b : ZMod 2, F4.emb a * c + F4.emb b * (F4.chi 2 * c) = 1 ∧
      ∃ a' b' : ZMod 2, F4.emb a' * c + F4.emb b' * (F4.chi 2 * c) = F4.chi 1 := by
  revert c hc; decide

private lemma F4_char2_natCast (n : ℕ) : (n : F4) = if n % 2 = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ih]
    have h11 : (1 : F4) + 1 = 0 := by decide
    by_cases hk : k % 2 = 0
    · rw [if_pos hk, if_neg (by omega), zero_add]
    · rw [if_neg hk, if_pos (by omega), h11]

/-! ## Section 2: Finite field `K = GaloisField 3 d` (`d` odd, `d ≥ 3`) and Frobenius group `H_q` -/

section FieldSetup

variable (d : ℕ)

private lemma prime3 : Nat.Prime 3 := by decide
private instance : Fact (Nat.Prime 3) := ⟨prime3⟩

private abbrev KF (d : ℕ) : Type := GaloisField 3 d

private noncomputable instance (d : ℕ) : Fintype (KF d) := Fintype.ofFinite (KF d)
private noncomputable instance (d : ℕ) : DecidableEq (KF d) := Classical.decEq (KF d)

private lemma KF_card (hd : d ≠ 0) : Fintype.card (KF d) = 3 ^ d := by
  rw [Fintype.card_eq_nat_card]; exact GaloisField.card 3 d hd

private lemma pow3_odd (n : ℕ) : (3 ^ n) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private lemma pow3_mod4_odd {d : ℕ} (hodd : d % 2 = 1) : (3 ^ d) % 4 = 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = 2 * m + 1 := ⟨d / 2, by omega⟩
  induction m with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
    have h9 : (3 ^ 2 : ℕ) % 4 = 1 := by decide
    omega

-- Subgroup of nonzero squares in Kˣ
private noncomputable def sqSubgroup (d : ℕ) : Subgroup (KF d)ˣ :=
  (powMonoidHom 2 : (KF d)ˣ →* (KF d)ˣ).range

private noncomputable instance (d : ℕ) : Fintype (sqSubgroup d) := Fintype.ofFinite _

private lemma mem_sqSubgroup_iff {d : ℕ} (a : (KF d)ˣ) :
    a ∈ sqSubgroup d ↔ ∃ x : (KF d)ˣ, x ^ 2 = a := Iff.rfl

private lemma char3_KF (d : ℕ) : CharP (KF d) 3 := inferInstance

private lemma neg_one_ne_one_KF (d : ℕ) : (-1 : KF d) ≠ 1 := by
  have h3 : (3 : KF d) = 0 := CharP.cast_eq_zero (KF d) 3
  intro h
  have h2 : (2 : KF d) = 0 := by linear_combination -h
  exact one_ne_zero (by linear_combination h3 - h2 : (1 : KF d) = 0)

private lemma neg_one_not_mem_sqSubgroup {d : ℕ} (hd : d ≠ 0) (hodd : d % 2 = 1) :
    (-1 : (KF d)ˣ) ∉ sqSubgroup d := by
  rintro ⟨x, hx⟩
  simp only [powMonoidHom_apply] at hx
  have hx4 : x ^ 4 = 1 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by rw [← pow_mul]
      _ = (-1) ^ 2 := by rw [hx]
      _ = 1 := by simp
  have hx2ne : x ^ 2 ≠ 1 := by
    rw [hx]; intro h
    exact neg_one_ne_one_KF d (congrArg Units.val h)
  have hord : orderOf x = 4 := by
    have hdvd : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one hx4
    have hne1 : orderOf x ≠ 1 := by
      intro h1; rw [orderOf_eq_one_iff] at h1; exact hx2ne (by rw [h1, one_pow])
    have hne2 : orderOf x ≠ 2 := by
      intro h2; exact hx2ne (by rw [← h2]; exact pow_orderOf_eq_one x)
    have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < orderOf x := orderOf_pos x
    interval_cases h : orderOf x
    · exact (hne1 rfl).elim
    · exact (hne2 rfl).elim
    · norm_num at hdvd
    · rfl
  have hdvd_card : 4 ∣ Fintype.card (KF d)ˣ := by
    rw [← hord]; exact orderOf_dvd_card
  have hcard : Fintype.card (KF d)ˣ = 3 ^ d - 1 := by
    rw [Fintype.card_units, KF_card d hd]
  rw [hcard] at hdvd_card
  have hm4 := pow3_mod4_odd hodd
  have hge1 : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by decide)
  omega

private lemma sqSubgroup_card {d : ℕ} (hd : d ≠ 0) :
    Fintype.card (sqSubgroup d) = (3 ^ d - 1) / 2 := by
  classical
  let f : (KF d)ˣ →* (KF d)ˣ := powMonoidHom 2
  have hker : Fintype.card f.ker = 2 := by
    have hset : (f.ker : Set (KF d)ˣ) = {1, -1} := by
      ext x
      change x ^ 2 = 1 ↔ x ∈ ({1, -1} : Set (KF d)ˣ)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        have h0 : (x.val - 1) * (x.val + 1) = 0 := by
          have : x.val ^ 2 = 1 := congrArg Units.val hx
          linear_combination this
        rcases mul_eq_zero.mp h0 with h1 | h2
        · left; exact Units.ext (sub_eq_zero.mp h1)
        · right; exact Units.ext (eq_neg_of_add_eq_zero_left h2)
      · rintro (rfl | rfl) <;> simp
    have hne : (1 : (KF d)ˣ) ≠ -1 := fun h => neg_one_ne_one_KF d (congrArg Units.val h).symm
    have hfin : (Finset.univ.filter (fun x : (KF d)ˣ => x ∈ f.ker)).card = 2 := by
      have hfset : Finset.univ.filter (fun x : (KF d)ˣ => x ∈ f.ker) = {1, -1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact (Set.ext_iff.mp hset x).trans (by simp)
      rw [hfset, Finset.card_pair hne]
    rw [Fintype.card_subtype]; exact hfin
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  simp only [Nat.card_eq_fintype_card] at hmul
  have hq : Fintype.card ((KF d)ˣ ⧸ f.ker) = Fintype.card (sqSubgroup d) :=
    Fintype.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  rw [hq, hker, Fintype.card_units, KF_card d hd] at hmul
  omega

private lemma sqSubgroup_card_odd {d : ℕ} (hd : d ≠ 0) (hodd : d % 2 = 1) :
    Fintype.card (sqSubgroup d) % 2 = 1 := by
  rw [sqSubgroup_card hd]
  have hm4 := pow3_mod4_odd hodd
  have hge1 : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by decide)
  omega

private lemma sq_or_neg_sq {d : ℕ} (hd : d ≠ 0) (hodd : d % 2 = 1) (u : (KF d)ˣ) :
    u ∈ sqSubgroup d ∨ -u ∈ sqSubgroup d := by
  classical
  have hnot := neg_one_not_mem_sqSubgroup hd hodd
  let S₁ : Finset (KF d)ˣ := Finset.univ.filter (· ∈ sqSubgroup d)
  let S₂ : Finset (KF d)ˣ := S₁.image (fun x => -x)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, hy1, rfl⟩
    rw [Finset.mem_filter] at hy1
    have hmem : (-y) * y⁻¹ ∈ sqSubgroup d := (sqSubgroup d).mul_mem hx1.2 ((sqSubgroup d).inv_mem hy1.2)
    have heq : (-y) * y⁻¹ = (-1 : (KF d)ˣ) := by ext; simp
    rw [heq] at hmem; exact hnot hmem
  have hc1 : S₁.card = (3 ^ d - 1) / 2 := by
    rw [← sqSubgroup_card hd]
    exact (Fintype.card_subtype (· ∈ sqSubgroup d)).symm
  have hc2 : S₂.card = (3 ^ d - 1) / 2 := by
    rw [Finset.card_image_of_injective _ (fun x y h => neg_inj.mp h), hc1]
  have hcu : (S₁ ∪ S₂).card = Fintype.card (KF d)ˣ := by
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc2, Fintype.card_units, KF_card d hd]
    have hm4 := pow3_mod4_odd hodd
    have hge1 : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by decide)
    omega
  have hall : S₁ ∪ S₂ = Finset.univ := Finset.eq_univ_of_card _ hcu
  have hu : u ∈ S₁ ∪ S₂ := by rw [hall]; exact Finset.mem_univ u
  rw [Finset.mem_union] at hu
  rcases hu with h1 | h2
  · left; exact (Finset.mem_filter.mp h1).2
  · right
    rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩
    rw [neg_neg]; exact (Finset.mem_filter.mp hy).2

-- Frobenius group Hq d = sqSubgroup d × KF d acting on KF d
private structure Hq (d : ℕ) where
  a : sqSubgroup d
  b : KF d

private noncomputable instance (d : ℕ) : DecidableEq (Hq d) := Classical.decEq _

private noncomputable instance (d : ℕ) : Fintype (Hq d) :=
  Fintype.ofEquiv (sqSubgroup d × KF d)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun h => (h.a, h.b)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma Hq_card {d : ℕ} (hd : d ≠ 0) :
    Fintype.card (Hq d) = ((3 ^ d - 1) / 2) * 3 ^ d := by
  rw [Fintype.card_congr
    { toFun := fun h : Hq d => (h.a, h.b)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl },
    Fintype.card_prod, sqSubgroup_card hd, KF_card d hd]

private lemma Hq_card_odd {d : ℕ} (hd : d ≠ 0) (hodd : d % 2 = 1) :
    Fintype.card (Hq d) % 2 = 1 := by
  rw [Hq_card hd]
  have h1 := sqSubgroup_card_odd hd hodd
  rw [sqSubgroup_card hd] at h1
  have h2 := pow3_odd d
  rw [Nat.mul_mod, h1, h2]

private noncomputable instance (d : ℕ) : Group (Hq d) where
  one := ⟨1, 0⟩
  mul x y := ⟨x.a * y.a, (x.a.val : KF d) * y.b + x.b⟩
  inv x := ⟨x.a⁻¹, -((x.a⁻¹.val : KF d) * x.b)⟩
  mul_assoc x y z := by
    cases x with | mk a₁ b₁ => cases y with | mk a₂ b₂ => cases z with | mk a₃ b₃ =>
    change Hq.mk ((a₁ * a₂) * a₃) (((a₁ * a₂).val : KF d) * b₃ + ((a₁.val : KF d) * b₂ + b₁)) =
      Hq.mk (a₁ * (a₂ * a₃)) ((a₁.val : KF d) * ((a₂.val : KF d) * b₃ + b₂) + b₁)
    congr 1
    · exact mul_assoc a₁ a₂ a₃
    · simp only [Subgroup.coe_mul, Units.val_mul]; ring
  one_mul x := by
    cases x with
    | mk a b =>
      change Hq.mk _ _ = Hq.mk _ _
      congr 1
      · exact one_mul a
      · change (1 : KF d) * b + 0 = b; ring
  mul_one x := by
    cases x with
    | mk a b =>
      change Hq.mk _ _ = Hq.mk _ _
      congr 1
      · exact mul_one a
      · change (a.val : KF d) * 0 + b = b; ring
  inv_mul_cancel x := by
    cases x with
    | mk a b =>
      change Hq.mk _ _ = Hq.mk _ _
      congr 1
      · exact inv_mul_cancel a
      · change (a⁻¹.val : KF d) * b + -((a⁻¹.val : KF d) * b) = 0; ring

private noncomputable instance (d : ℕ) : MulAction (Hq d) (KF d) where
  smul h x := (h.a.val : KF d) * x + h.b
  one_smul x := by change (1 : KF d) * x + 0 = x; ring
  mul_smul h₁ h₂ x := by
    change (((h₁.a * h₂.a).val : KF d) * x + ((h₁.a.val : KF d) * h₂.b + h₁.b)) =
      (h₁.a.val : KF d) * ((h₂.a.val : KF d) * x + h₂.b) + h₁.b
    simp only [Subgroup.coe_mul, Units.val_mul]; ring

private lemma Hq_smul_def {d : ℕ} (h : Hq d) (x : KF d) :
    h • x = (h.a.val : KF d) * x + h.b := rfl

-- Deleted permutation module Vq d = {v : KF d → ZMod 2 // ∑ x, v x = 0}
private abbrev Vq (d : ℕ) : Type := {v : KF d → ZMod 2 // ∑ x : KF d, v x = 0}

private instance (d : ℕ) : AddCommGroup (Vq d) where
  zero := ⟨0, by simp⟩
  add u v := ⟨u.1 + v.1, by simp [Pi.add_apply, Finset.sum_add_distrib, u.2, v.2]⟩
  neg u := ⟨-u.1, by simp only [Pi.neg_apply, Finset.sum_neg_distrib, u.2, neg_zero]⟩
  add_assoc u v w := Subtype.ext (add_assoc u.1 v.1 w.1)
  zero_add u := Subtype.ext (zero_add u.1)
  add_zero u := Subtype.ext (add_zero u.1)
  nsmul n u := if n % 2 = 0 then ⟨0, by simp⟩ else u
  nsmul_zero u := rfl
  nsmul_succ n u := by
    apply Subtype.ext; ext x
    change (if (n + 1) % 2 = 0 then (⟨0, by simp⟩ : Vq d) else u).1 x =
      (if n % 2 = 0 then (⟨0, by simp⟩ : Vq d) else u).1 x + u.1 x
    by_cases hn : n % 2 = 0
    · rw [if_pos hn, if_neg (by omega)]; exact (zero_add (u.1 x)).symm
    · rw [if_neg hn, if_pos (by omega)]
      have : ∀ c : ZMod 2, (0 : ZMod 2) = c + c := by decide
      exact this (u.1 x)
  zsmul n u := if n % 2 = 0 then ⟨0, by simp⟩ else u
  zsmul_zero' u := rfl
  zsmul_succ' n u := by
    apply Subtype.ext; ext x
    change (if ((n.succ : ℕ) : ℤ) % 2 = 0 then (⟨0, by simp⟩ : Vq d) else u).1 x =
      (if (n : ℤ) % 2 = 0 then (⟨0, by simp⟩ : Vq d) else u).1 x + u.1 x
    by_cases hn : (n : ℤ) % 2 = 0
    · rw [if_pos hn, if_neg (by omega)]; exact (zero_add (u.1 x)).symm
    · rw [if_neg hn, if_pos (by omega)]
      have : ∀ c : ZMod 2, (0 : ZMod 2) = c + c := by decide
      exact this (u.1 x)
  zsmul_neg' n u := by
    apply Subtype.ext; ext x
    change (if Int.negSucc n % 2 = 0 then (⟨0, by simp⟩ : Vq d) else u).1 x =
      -((if ((n.succ : ℕ) : ℤ) % 2 = 0 then (⟨0, by simp⟩ : Vq d) else u).1 x)
    have hpar : (Int.negSucc n % 2 = 0) ↔ (((n.succ : ℕ) : ℤ) % 2 = 0) := by omega
    by_cases hn : ((n.succ : ℕ) : ℤ) % 2 = 0
    · rw [if_pos (hpar.mpr hn), if_pos hn]; change (0 : ZMod 2) = -(0 : ZMod 2); decide
    · rw [if_neg (mt hpar.mp hn), if_neg hn]
      have : ∀ c : ZMod 2, c = -c := by decide
      exact this (u.1 x)
  neg_add_cancel u := Subtype.ext (neg_add_cancel u.1)
  add_comm u v := Subtype.ext (add_comm u.1 v.1)

private lemma Vq_add_self {d : ℕ} (v : Vq d) : v + v = 0 := by
  apply Subtype.ext; ext x
  change v.1 x + v.1 x = 0
  have : ∀ c : ZMod 2, c + c = 0 := by decide
  exact this (v.1 x)

private lemma Vq_neg_eq {d : ℕ} (v : Vq d) : -v = v := by
  apply Subtype.ext; ext x
  change -v.1 x = v.1 x
  have : ∀ c : ZMod 2, -c = c := by decide
  exact this (v.1 x)

private noncomputable instance (d : ℕ) : Fintype (Vq d) := inferInstance

private lemma Vq_card {d : ℕ} (hd : d ≠ 0) : Fintype.card (Vq d) = 2 ^ (3 ^ d - 1) := by
  classical
  let e : Vq d ≃ ({x : KF d // x ≠ 0} → ZMod 2) :=
    { toFun := fun v x => v.1 x.1
      invFun := fun f =>
        ⟨fun x => if hx : x = 0 then ∑ y : {y : KF d // y ≠ 0}, f y else f ⟨x, hx⟩, by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : KF d))]
          simp only [↓reduceDIte]
          have hsum : ∑ x ∈ Finset.univ.erase (0 : KF d),
              (if hx : x = 0 then ∑ y : {y : KF d // y ≠ 0}, f y else f ⟨x, hx⟩) =
              ∑ y : {y : KF d // y ≠ 0}, f y := by
            refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro y _; exact ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, rfl⟩
            · intro x hx; simp [(Finset.mem_erase.mp hx).1]
          rw [hsum]
          have : ∀ c : ZMod 2, c + c = 0 := by decide
          exact this _⟩
      left_inv := fun v => by
        apply Subtype.ext; ext x
        by_cases hx : x = 0
        · subst hx; simp only [↓reduceDIte]
          have h0 := v.2
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : KF d))] at h0
          have hsum : ∑ y : {y : KF d // y ≠ 0}, v.1 y.1 =
              ∑ y ∈ Finset.univ.erase (0 : KF d), v.1 y := by
            refine (Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩) ?_ ?_ ?_ ?_).symm
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro y _; exact ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, rfl⟩
            · intro _ _; rfl
          rw [hsum]
          have : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
          exact this _ _ h0
        · simp [hx]
      right_inv := fun f => by ext ⟨x, hx⟩; simp [hx] }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
    KF_card d hd, Fintype.card_unique]

private noncomputable instance (d : ℕ) : DistribMulAction (Hq d) (Vq d) where
  smul h v := ⟨fun x => v.1 (h⁻¹ • x), by
    have hbij : Function.Bijective (fun x : KF d => h⁻¹ • x) :=
      (MulAction.toPerm h⁻¹).bijective
    rw [Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)]
    exact v.2⟩
  one_smul v := by apply Subtype.ext; ext x; change v.1 ((1 : Hq d)⁻¹ • x) = v.1 x; rw [inv_one, one_smul]
  mul_smul h₁ h₂ v := by
    apply Subtype.ext; ext x
    change v.1 ((h₁ * h₂)⁻¹ • x) = v.1 (h₂⁻¹ • (h₁⁻¹ • x))
    rw [mul_inv_rev, mul_smul]
  smul_zero h := by apply Subtype.ext; ext x; rfl
  smul_add h u v := by apply Subtype.ext; ext x; rfl

private lemma Hq_smul_Vq_apply {d : ℕ} (h : Hq d) (v : Vq d) (x : KF d) :
    (h • v).1 x = v.1 (h⁻¹ • x) := rfl

-- Helper: nonzero ZMod 3-linear functional φ : KF d →ₗ[ZMod 3] ZMod 3 with φ 1 = 1
private lemma exists_zmod3_functional (d : ℕ) :
    ∃ φ : KF d →ₗ[ZMod 3] ZMod 3, φ 1 = 1 := by
  let S : Submodule (ZMod 3) (KF d) := Submodule.span (ZMod 3) {(1 : KF d)}
  rcases Submodule.exists_isCompl S with ⟨T, hST⟩
  have h1ne : (1 : KF d) ≠ 0 := one_ne_zero
  have hbij : Function.Bijective (LinearMap.toSpanSingleton (ZMod 3) (KF d) (1 : KF d)).rangeRestrict :=
    ⟨fun a b h => by
      have h' : a • (1 : KF d) = b • (1 : KF d) := congrArg Subtype.val h
      have hsub : (a - b) • (1 : KF d) = 0 := by rw [sub_smul, h', sub_self]
      rw [smul_eq_zero] at hsub
      exact sub_eq_zero.mp (hsub.resolve_right h1ne),
     fun ⟨y, hy⟩ => by
      rw [LinearMap.mem_range] at hy; rcases hy with ⟨a, ha⟩; exact ⟨a, Subtype.ext ha⟩⟩
  let fS : S →ₗ[ZMod 3] ZMod 3 :=
    (LinearEquiv.ofBijective _ hbij).symm.toLinearMap.comp
      (LinearEquiv.ofEq _ _ (by ext x; simp [S, Submodule.mem_span_singleton, LinearMap.mem_range])).toLinearMap
  let pS : KF d →ₗ[ZMod 3] S := Submodule.projectionOnto S T hST
  refine ⟨fS.comp pS, ?_⟩
  have h1mem : (1 : KF d) ∈ S := Submodule.subset_span (Set.mem_singleton _)
  have hp1 : pS 1 = ⟨1, h1mem⟩ := Submodule.projectionOnto_apply_left hST ⟨1, h1mem⟩
  change fS (pS 1) = 1
  rw [hp1]
  have heq_apply : (LinearEquiv.ofEq S (LinearMap.toSpanSingleton (ZMod 3) (KF d) (1 : KF d)).range
      (by ext x; simp [S, Submodule.mem_span_singleton, LinearMap.mem_range])).toLinearMap ⟨1, h1mem⟩ =
      (LinearMap.toSpanSingleton (ZMod 3) (KF d) (1 : KF d)).rangeRestrict 1 := by
    apply Subtype.ext; simp
  have hinv := (LinearEquiv.ofBijective _ hbij).symm_apply_apply 1
  change (LinearEquiv.ofBijective _ hbij).symm _ = 1
  rw [heq_apply]; exact hinv

-- Irreducibility of Hq d on Vq d (for d ≥ 1 odd) via elementary F4 Fourier projections!
private lemma Hq_irreducible {d : ℕ} (hd : d ≠ 0) (hodd : d % 2 = 1)
    (U : AddSubgroup (Vq d)) (hU : ∀ (h : Hq d) (v : Vq d), v ∈ U → h • v ∈ U)
    (hne : ∃ v ∈ U, v ≠ 0) : ∀ v : Vq d, v ∈ U := by
  classical
  rcases exists_zmod3_functional d with ⟨φ, hφ1⟩
  let χ : KF d → KF d → F4 := fun u x => F4.chi (φ (u * x))
  have hχ_add : ∀ u x y : KF d, χ u (x + y) = χ u x * χ u y := fun u x y => by
    simp only [χ, mul_add, map_add, F4_chi_add]
  have hχ_add_left : ∀ u v x : KF d, χ (u + v) x = χ u x * χ v x := fun u v x => by
    simp only [χ, add_mul, map_add, F4_chi_add]
  have hχ_zero : ∀ x : KF d, χ 0 x = 1 := fun x => by simp [χ, F4_chi_zero]
  have hχ_orth : ∀ u : KF d, (∑ x : KF d, χ u x) = if u = 0 then 1 else 0 := by
    intro u
    by_cases hu : u = 0
    · subst hu; rw [if_pos rfl]
      simp only [hχ_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        KF_card d hd, F4_char2_natCast, pow3_odd d]; decide
    · rw [if_neg hu]
      let t : KF d := u⁻¹
      have hφut : φ (u * t) = 1 := by simp [t, mul_inv_cancel₀ hu, hφ1]
      have hχt : χ u t ≠ 1 := by simp only [χ, hφut]; exact F4_chi_ne_one (by decide)
      have hshift : χ u t * (∑ x : KF d, χ u x) = ∑ x : KF d, χ u x := by
        rw [Finset.mul_sum]
        have hbij : Function.Bijective (fun x : KF d => t + x) :=
          (Equiv.addLeft t).bijective
        calc ∑ x : KF d, χ u t * χ u x = ∑ x : KF d, χ u (t + x) := by
              refine Finset.sum_congr rfl (fun x _ => (hχ_add u t x).symm)
          _ = ∑ x : KF d, χ u x := Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)
      have h0 : (χ u t - 1) * (∑ x : KF d, χ u x) = 0 := by
        rw [sub_mul, one_mul, hshift, sub_self]
      have hsubne : χ u t - 1 ≠ 0 := by
        simp only [χ, hφut]; exact F4_chi_sub_one_ne_zero (by decide)
      exact (F4_mul_eq_zero h0).resolve_left hsubne
  -- Fourier coefficient of v : Vq d at u : KF d
  let fc : KF d → Vq d → F4 := fun u v => ∑ y : KF d, F4.emb (v.1 y) * χ (-u) y
  have hfc_add : ∀ u v₁ v₂, fc u (v₁ + v₂) = fc u v₁ + fc u v₂ := fun u v₁ v₂ => by
    simp only [fc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    change F4.emb (v₁.1 y + v₂.1 y) * χ (-u) y = _; rw [F4_emb_add, add_mul]
  have hfc_0 : ∀ u : KF d, fc u 0 = 0 := fun u =>
    Finset.sum_eq_zero (fun y _ => by change F4.emb 0 * _ = 0; rw [F4_emb_zero, zero_mul])
  have hfc_zero : ∀ v : Vq d, fc 0 v = 0 := fun v => by
    simp only [fc, neg_zero, hχ_zero, mul_one, ← F4_emb_sum, v.2, F4_emb_zero]
  have hinv : ∀ (v : Vq d) (x : KF d), F4.emb (v.1 x) = ∑ u : KF d, fc u v * χ u x := by
    intro v x
    simp only [fc, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ y : KF d, (∑ u : KF d, F4.emb (v.1 y) * χ (-u) y * χ u x) =
        F4.emb (v.1 y) * if x - y = 0 then 1 else 0 := by
      intro y
      calc ∑ u : KF d, F4.emb (v.1 y) * χ (-u) y * χ u x
          = F4.emb (v.1 y) * ∑ u : KF d, χ (x - y) u := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [mul_assoc]; congr 1
            have h1 : χ (-u) y * χ u x = χ u (x - y) := by
              change F4.chi (φ (-u * y)) * F4.chi (φ (u * x)) = F4.chi (φ (u * (x - y)))
              rw [← F4_chi_add, ← map_add]; congr 2; ring
            have h2 : χ u (x - y) = χ (x - y) u := by simp only [χ, mul_comm]
            rw [h1, h2]
        _ = F4.emb (v.1 y) * if x - y = 0 then 1 else 0 := by rw [hχ_orth]
    simp_rw [hinner]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [sub_eq_zero.not.mpr (Ne.symm hyx)]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  -- Action of translation T_b = ⟨1, b⟩ on Fourier coefficients
  let Tb : KF d → Hq d := fun b => ⟨1, b⟩
  have hTb_smul : ∀ (b x : KF d) (v : Vq d), (Tb b • v).1 x = v.1 (x - b) := by
    intro b x v
    rw [Hq_smul_Vq_apply, Hq_smul_def]
    refine congrArg v.1 ?_
    change ((1 : sqSubgroup d)⁻¹.val : KF d) * x + -(((1 : sqSubgroup d)⁻¹.val : KF d) * b) = x - b
    simp only [inv_one, OneMemClass.coe_one, Units.val_one]; ring
  have hfc_Tb : ∀ (u b : KF d) (v : Vq d), fc u (Tb b • v) = χ (-u) b * fc u v := by
    intro u b v
    simp only [fc, hTb_smul, Finset.mul_sum]
    have hbij : Function.Bijective (fun y : KF d => y + b) := (Equiv.addRight b).bijective
    rw [← Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [add_sub_cancel_right, hχ_add]; ring
  -- Action of dilation D_a = ⟨a, 0⟩ on Fourier coefficients
  let Da : sqSubgroup d → Hq d := fun a => ⟨a, 0⟩
  have hDa_smul : ∀ (a : sqSubgroup d) (x : KF d) (v : Vq d), (Da a • v).1 x = v.1 ((a⁻¹.val : KF d) * x) := by
    intro a x v
    rw [Hq_smul_Vq_apply, Hq_smul_def]
    refine congrArg v.1 ?_
    change (a⁻¹.val : KF d) * x + -((a⁻¹.val : KF d) * 0) = (a⁻¹.val : KF d) * x; ring
  have hfc_Da : ∀ (u : KF d) (a : sqSubgroup d) (v : Vq d),
      fc u (Da a • v) = fc ((a.val : KF d) * u) v := by
    intro u a v
    simp only [fc, hDa_smul]
    have hbij : Function.Bijective (fun y : KF d => (a.val : KF d) * y) :=
      (Units.mulLeft a.val).bijective
    rw [← Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have h1 : (a⁻¹.val : KF d) * ((a.val : KF d) * y) = y := by
      rw [← mul_assoc]; simp
    rw [h1]; congr 1; simp only [χ]; congr 1; ring
  -- Projection Q_u : Vq d → Vq d onto {u, -u} Fourier component, as a sum of translates!
  let Qu : KF d → Vq d → Vq d := fun u v =>
    ∑ b ∈ Finset.univ.filter (fun b : KF d => φ (u * b) ≠ 0), Tb b • v
  have hQu_mem : ∀ (u : KF d) (v : Vq d), v ∈ U → Qu u v ∈ U := fun u v hv =>
    U.sum_mem (fun b _ => hU (Tb b) v hv)
  have hfc_Qu : ∀ (u w : KF d) (v : Vq d),
      fc w (Qu u v) = (if w = u then 1 else 0) * fc w v + (if w = -u then 1 else 0) * fc w v := by
    intro u w v
    have hsum_fc : ∀ (s : Finset (KF d)) (g : KF d → Vq d),
        fc w (∑ b ∈ s, g b) = ∑ b ∈ s, fc w (g b) := by
      intro s g
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty, hfc_0]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hfc_add, ih]
    rw [hsum_fc]
    have h1 : ∑ b ∈ Finset.univ.filter (fun b : KF d => φ (u * b) ≠ 0), fc w (Tb b • v) =
        ∑ b : KF d, (χ u b + χ (-u) b) * (χ (-w) b * fc w v) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : KF d => φ (u * b) ≠ 0)]
      have hzero : ∑ b ∈ Finset.univ.filter (fun b : KF d => ¬ φ (u * b) ≠ 0),
          (χ u b + χ (-u) b) * (χ (-w) b * fc w v) = 0 := by
        refine Finset.sum_eq_zero (fun b hb => ?_)
        have hφ0 : φ (u * b) = 0 := not_not.mp (Finset.mem_filter.mp hb).2
        have hch : χ u b + χ (-u) b = 0 := by
          simp only [χ, neg_mul, map_neg, F4_chi_add_neg, hφ0, ↓reduceIte, F4_emb_zero]
        rw [hch, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      have hφne : φ (u * b) ≠ 0 := (Finset.mem_filter.mp hb).2
      have hch : χ u b + χ (-u) b = 1 := by
        simp only [χ, neg_mul, map_neg, F4_chi_add_neg, if_neg hφne, F4_emb_one]
      rw [hch, one_mul, hfc_Tb]
    rw [h1]
    have h2 : ∑ b : KF d, (χ u b + χ (-u) b) * (χ (-w) b * fc w v) =
        (∑ b : KF d, χ (u - w) b) * fc w v + (∑ b : KF d, χ (-u - w) b) * fc w v := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      have ha1 : χ (u - w) b = χ u b * χ (-w) b := by rw [sub_eq_add_neg, hχ_add_left]
      have ha2 : χ (-u - w) b = χ (-u) b * χ (-w) b := by rw [sub_eq_add_neg, hχ_add_left]
      rw [ha1, ha2]; ring
    rw [h2, hχ_orth, hχ_orth]
    have he1 : (u - w = 0) ↔ (w = u) := by rw [sub_eq_zero, eq_comm]
    have he2 : (-u - w = 0) ↔ (w = -u) := by rw [sub_eq_zero, eq_comm]
    simp only [he1, he2]
  -- Pick nonzero v₀ ∈ U, find u₀ ≠ 0 with fc u₀ v₀ ≠ 0
  rcases hne with ⟨v₀, hv₀U, hv₀ne⟩
  have hex_u0 : ∃ u₀ : KF d, u₀ ≠ 0 ∧ fc u₀ v₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv₀ne; apply Subtype.ext; ext x
    apply F4_emb_inj
    rw [hinv v₀ x]
    change ∑ u : KF d, fc u v₀ * χ u x = F4.emb 0
    rw [F4_emb_zero]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    by_cases hu : u = 0
    · subst hu; rw [hfc_zero, zero_mul]
    · rw [hall u hu, zero_mul]
  rcases hex_u0 with ⟨u₀, hu₀ne, hfc0ne⟩
  -- For every nonzero v_mode and every f ∈ Vq d, Qu v_mode f ∈ U!
  have hmode_u0 : ∀ f : Vq d, Qu u₀ f ∈ U := by
    intro f
    let w₁ : Vq d := Qu u₀ v₀
    have hw₁U : w₁ ∈ U := hQu_mem u₀ v₀ hv₀U
    have hu₀_ne_neg : u₀ ≠ -u₀ := by
      intro heq
      have h2 : (2 : KF d) * u₀ = 0 := by linear_combination heq
      have h2ne : (2 : KF d) ≠ 0 := by
        intro h; exact neg_one_ne_one_KF d (by linear_combination -h)
      exact hu₀ne ((mul_eq_zero.mp h2).resolve_left h2ne)
    have hfc_w1 : fc u₀ w₁ = fc u₀ v₀ := by
      dsimp only [w₁]; rw [hfc_Qu, if_pos rfl, if_neg hu₀_ne_neg]; ring
    let b₀ : KF d := u₀⁻¹
    have hφb0 : φ (u₀ * b₀) = 1 := by simp [b₀, mul_inv_cancel₀ hu₀ne, hφ1]
    have hχb0 : χ (-u₀) b₀ = F4.chi 2 := by
      simp only [χ, neg_mul, map_neg, hφb0]; decide
    have hw₂U : Tb b₀ • w₁ ∈ U := hU (Tb b₀) w₁ hw₁U
    have hfc_w2 : fc u₀ (Tb b₀ • w₁) = F4.chi 2 * fc u₀ w₁ := by rw [hfc_Tb, hχb0]
    -- Any element of F4 is an F2-linear combination of (fc u₀ w₁) and (F4.chi 2 * fc u₀ w₁)!
    have hspan_F4 : ∀ z : F4, ∃ c₁ c₂ : ZMod 2,
        F4.emb c₁ * fc u₀ w₁ + F4.emb c₂ * (F4.chi 2 * fc u₀ w₁) = z := by
      have hne_c : fc u₀ w₁ ≠ 0 := by rw [hfc_w1]; exact hfc0ne
      rcases F4_chi_conj_lin (fc u₀ w₁) hne_c with ⟨a1, b1, h1, a2, b2, h2⟩
      intro ⟨za, zb⟩
      refine ⟨za * a1 + zb * a2, za * b1 + zb * b2, ?_⟩
      have hsplit : (⟨za, zb⟩ : F4) = F4.emb za * 1 + F4.emb zb * F4.chi 1 := by
        fin_cases za <;> fin_cases zb <;> decide
      rw [hsplit, ← h1, ← h2]
      simp only [F4_emb_add, F4_emb_mul]; ring
    rcases hspan_F4 (fc u₀ f) with ⟨c₁, c₂, hcomb⟩
    let cand : Vq d := (if c₁ = 0 then 0 else w₁) + (if c₂ = 0 then 0 else Tb b₀ • w₁)
    have hcandU : cand ∈ U :=
      U.add_mem (by split_ifs; exact U.zero_mem; exact hw₁U)
                (by split_ifs; exact U.zero_mem; exact hw₂U)
    have hfc_cand : ∀ w : KF d, fc w cand = fc w (Qu u₀ f) := by
      intro w
      have hfc_ite : ∀ (u : KF d) (c : ZMod 2) (v : Vq d),
          fc u (if c = 0 then 0 else v) = F4.emb c * fc u v := by
        intro u c v
        by_cases hc : c = 0
        · rw [hc, if_pos rfl, hfc_0, F4_emb_zero, zero_mul]
        · have hc1 : c = 1 := by revert c hc; decide
          rw [hc1, if_neg (by decide), F4_emb_one, one_mul]
      -- Prove F4.conj (fc x v) = fc (-x) v directly!
      let conj : F4 → F4 := fun p => ⟨p.a + p.b, p.b⟩
      have hconj_add : ∀ x y : F4, conj (x + y) = conj x + conj y := by decide
      have hconj_mul : ∀ x y : F4, conj (x * y) = conj x * conj y := by decide
      have hconj_emb : ∀ c : ZMod 2, conj (F4.emb c) = F4.emb c := by decide
      have hconj_chi : ∀ t : ZMod 3, conj (F4.chi t) = F4.chi (-t) := by decide
      have hconj_sum : ∀ (s : Finset (KF d)) (g : KF d → F4),
          conj (∑ y ∈ s, g y) = ∑ y ∈ s, conj (g y) := by
        intro s g; induction s using Finset.induction with
        | empty => simp only [Finset.sum_empty]; decide
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hconj_add, ih]
      have hfc_neg : ∀ (x : KF d) (v : Vq d), fc (-x) v = conj (fc x v) := by
        intro x v
        simp only [fc, hconj_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [hconj_mul, hconj_emb]
        congr 1; simp only [χ, neg_neg, neg_mul, map_neg, hconj_chi]
      rw [hfc_Qu]
      by_cases hw1 : w = u₀
      · subst hw1
        rw [if_pos rfl, if_neg hu₀_ne_neg, one_mul, zero_mul, add_zero]
        dsimp only [cand]; rw [hfc_add, hfc_ite, hfc_ite, hfc_w2, hcomb]
      · by_cases hw2 : w = -u₀
        · subst hw2
          rw [if_neg (Ne.symm hu₀_ne_neg), if_pos rfl, zero_mul, one_mul, zero_add]
          rw [hfc_neg u₀ cand, hfc_neg u₀ f]
          congr 1
          dsimp only [cand]; rw [hfc_add, hfc_ite, hfc_ite, hfc_w2, hcomb]
        · rw [if_neg hw1, if_neg hw2, zero_mul, add_zero]
          dsimp only [cand]; rw [hfc_add, hfc_ite, hfc_ite, hfc_Tb]
          have hw1_0 : fc w w₁ = 0 := by
            dsimp only [w₁]; rw [hfc_Qu, if_neg hw1, if_neg hw2]; ring
          rw [hw1_0, mul_zero, mul_zero, mul_zero, add_zero]
    have hcand_eq : cand = Qu u₀ f := by
      apply Subtype.ext; ext x; apply F4_emb_inj
      rw [hinv cand x, hinv (Qu u₀ f) x]
      refine Finset.sum_congr rfl (fun w _ => by rw [hfc_cand w])
    rw [← hcand_eq]; exact hcandU
  -- Transport from u₀ to EVERY nonzero u ∈ KF d using Da a (a ∈ sqSubgroup d)!
  have hQu_transport : ∀ (a : sqSubgroup d) (u : KF d) (f : Vq d),
      Da a • Qu ((a.val : KF d) * u) (Da a⁻¹ • f) = Qu u f := by
    intro a u f
    apply Subtype.ext; ext x; apply F4_emb_inj
    rw [hinv, hinv]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    congr 1
    rw [hfc_Da, hfc_Qu, hfc_Qu, hfc_Da]
    have hmul_eq : (a⁻¹.val : KF d) * ((a.val : KF d) * w) = w := by
      rw [← mul_assoc]; simp
    rw [hmul_eq]
    have h1 : ((a.val : KF d) * w = (a.val : KF d) * u) ↔ (w = u) :=
      mul_right_inj' a.val.ne_zero
    have h2 : ((a.val : KF d) * w = -((a.val : KF d) * u)) ↔ (w = -u) := by
      rw [← mul_neg]; exact mul_right_inj' a.val.ne_zero
    simp only [h1, h2]
  have hmode_all : ∀ (u : KF d), u ≠ 0 → ∀ f : Vq d, Qu u f ∈ U := by
    intro u hune f
    have hQu_neg : Qu (-u) f = Qu u f := by
      simp only [Qu]; congr 1; ext b; simp [neg_mul, map_neg]
    let ratio : (KF d)ˣ := Units.mk0 (u₀ * u⁻¹) (mul_ne_zero hu₀ne (inv_ne_zero hune))
    rcases sq_or_neg_sq hd hodd ratio with hsq | hnsq
    · let a : sqSubgroup d := ⟨ratio, hsq⟩
      have ha_mul : (a.val : KF d) * u = u₀ := by
        change u₀ * u⁻¹ * u = u₀; rw [inv_mul_cancel_right₀ hune]
      rw [← hQu_transport a u f, ha_mul]
      exact hU (Da a) _ (hmode_u0 _)
    · let a : sqSubgroup d := ⟨-ratio, hnsq⟩
      have ha_mul : (a.val : KF d) * (-u) = u₀ := by
        change -(u₀ * u⁻¹) * (-u) = u₀; rw [neg_mul_neg, inv_mul_cancel_right₀ hune]
      rw [← hQu_neg, ← hQu_transport a (-u) f, ha_mul]
      exact hU (Da a) _ (hmode_u0 _)
  -- Finally, every v ∈ Vq d equals ∑_{a ∈ sqSubgroup d} Qu (a.val : KF d) v ∈ U!
  intro v
  have hdecomp : v = ∑ a : sqSubgroup d, Qu (a.val : KF d) v := by
    apply Subtype.ext; ext x; apply F4_emb_inj
    rw [hinv v x, hinv (∑ a : sqSubgroup d, Qu (a.val : KF d) v) x]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    congr 1
    have hsum_fc : ∀ (s : Finset (sqSubgroup d)) (g : sqSubgroup d → Vq d),
        fc w (∑ a ∈ s, g a) = ∑ a ∈ s, fc w (g a) := by
      intro s g; induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty, hfc_0]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hfc_add, ih]
    rw [hsum_fc]
    by_cases hw : w = 0
    · subst hw; rw [hfc_zero]
      refine (Finset.sum_eq_zero (fun a _ => ?_)).symm
      rw [hfc_Qu, hfc_zero]; ring
    · let wu : (KF d)ˣ := Units.mk0 w hw
      have huniq : ∃! a : sqSubgroup d, (a.val : KF d) = w ∨ -(a.val : KF d) = w := by
        rcases sq_or_neg_sq hd hodd wu with h1 | h2
        · refine ⟨⟨wu, h1⟩, Or.inl rfl, ?_⟩
          rintro ⟨b, hb⟩ (hbw | hbw)
          · exact Subtype.ext (Units.ext hbw)
          · exfalso
            have hb_neg : b = -wu := Units.ext (by
              rw [Units.val_neg]; have : -(b : KF d) = (wu : KF d) := hbw; linear_combination -this)
            rw [hb_neg] at hb
            have hm : (-wu) * wu⁻¹ ∈ sqSubgroup d := (sqSubgroup d).mul_mem hb ((sqSubgroup d).inv_mem h1)
            have heq : (-wu) * wu⁻¹ = (-1 : (KF d)ˣ) := by ext; simp
            rw [heq] at hm; exact neg_one_not_mem_sqSubgroup hd hodd hm
        · refine ⟨⟨-wu, h2⟩, Or.inr (by simp [wu]), ?_⟩
          rintro ⟨b, hb⟩ (hbw | hbw)
          · exfalso
            have hbw' : b = wu := Units.ext hbw
            rw [hbw'] at hb
            have hm : (-wu) * wu⁻¹ ∈ sqSubgroup d := (sqSubgroup d).mul_mem h2 ((sqSubgroup d).inv_mem hb)
            have heq : (-wu) * wu⁻¹ = (-1 : (KF d)ˣ) := by ext; simp
            rw [heq] at hm; exact neg_one_not_mem_sqSubgroup hd hodd hm
          · exact Subtype.ext (Units.ext (by
              have : -(b : KF d) = (wu : KF d) := hbw
              change (b : KF d) = -(wu : KF d); linear_combination -this))
      rcases huniq with ⟨a₀, ha₀, ha₀_uniq⟩
      rw [Finset.sum_eq_single a₀]
      · rw [hfc_Qu]
        rcases ha₀ with h1 | h2
        · have hne : w ≠ -(a₀.val : KF d) := by
            rw [← h1]; intro heq
            have h2a : (2 : KF d) * (a₀.val : KF d) = 0 := by linear_combination heq
            have h2ne : (2 : KF d) ≠ 0 := fun h => neg_one_ne_one_KF d (by linear_combination -h)
            exact a₀.val.ne_zero ((mul_eq_zero.mp h2a).resolve_left h2ne)
          rw [if_pos h1.symm, if_neg hne]; ring
        · have hne : w ≠ (a₀.val : KF d) := by
            rw [← h2]; intro heq
            have h2a : (2 : KF d) * (a₀.val : KF d) = 0 := by linear_combination -heq
            have h2ne : (2 : KF d) ≠ 0 := fun h => neg_one_ne_one_KF d (by linear_combination -h)
            exact a₀.val.ne_zero ((mul_eq_zero.mp h2a).resolve_left h2ne)
          rw [if_neg hne, if_pos h2.symm]; ring
      · intro a _ ha_ne
        rw [hfc_Qu]
        have hn1 : w ≠ (a.val : KF d) := fun h => ha_ne (ha₀_uniq a (Or.inl h.symm))
        have hn2 : w ≠ -(a.val : KF d) := fun h => ha_ne (ha₀_uniq a (Or.inr h.symm))
        rw [if_neg hn1, if_neg hn2]; ring
      · intro ha; exact (ha (Finset.mem_univ a₀)).elim
  rw [hdecomp]
  exact U.sum_mem (fun a _ => hmode_all (a.val : KF d) a.val.ne_zero v)


/-! ## Section 3: Faithfulness, Fixed-Point Bound, and Regular Orbits of `Hq d` on `Vq d` -/

private lemma Hq_no_nonzero_fixed {d : ℕ} (hd : d ≠ 0) (v : Vq d)
    (hfix : ∀ h : Hq d, h • v = v) : v = 0 := by
  have hconst : ∀ x : KF d, v.1 x = v.1 0 := by
    intro x
    have h := congrArg (fun u : Vq d => u.1 x) (hfix ⟨1, x⟩)
    rw [Hq_smul_Vq_apply, Hq_smul_def] at h
    have hinv : ((⟨1, x⟩ : Hq d)⁻¹.a.val : KF d) * x + (⟨1, x⟩ : Hq d)⁻¹.b = 0 := by
      change (1 : KF d) * x + -((1 : KF d) * x) = 0; ring
    rw [hinv] at h; exact h.symm
  have hsum : ∑ x : KF d, v.1 x = v.1 0 := by
    simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, KF_card d hd]
    have hodd : ((3 ^ d : ℕ) : ZMod 2) = 1 := by
      have hm := pow3_odd d
      have h2 : (3 ^ d : ℕ) = 2 * (3 ^ d / 2) + 1 := by omega
      rw [h2]; push_cast
      have : (2 : ZMod 2) = 0 := by decide
      rw [this, zero_mul, zero_add]
    rw [hodd, one_mul]
  have hv0 : v.1 0 = 0 := by rw [← hsum]; exact v.2
  apply Subtype.ext; ext x; rw [hconst x, hv0]; rfl

private lemma Hq_faithful_on_Vq {d : ℕ} (hd3 : 3 ≤ d) :
    ∀ h : Hq d, (∀ v : Vq d, h • v = v) → h = 1 := by
  classical
  have hd : d ≠ 0 := by omega
  intro h hfix
  by_contra hne
  have hex_move : ∃ x : KF d, h⁻¹ • x ≠ x := by
    by_contra hall
    push Not at hall
    have h0 := hall 0
    have h1 := hall 1
    rw [Hq_smul_def] at h0 h1
    have hb0 : h⁻¹.b = 0 := by simpa using h0
    have ha1 : (h⁻¹.a.val : KF d) = 1 := by rw [hb0, add_zero, mul_one] at h1; exact h1
    have hinv1 : h⁻¹ = 1 := by
      cases hinv_eq : h⁻¹ with
      | mk a b =>
        rw [hinv_eq] at ha1 hb0
        dsimp only at ha1 hb0
        have ha' : a = 1 := Subtype.ext (Units.ext ha1)
        subst ha'; subst hb0; rfl
    exact hne (inv_eq_one.mp hinv1)
  rcases hex_move with ⟨x, hx⟩
  -- Pick y ∉ {x, h⁻¹ • x} since |KF d| = 3^d ≥ 27 > 2
  have hcard : 3 ≤ Fintype.card (KF d) := by
    rw [KF_card d hd]
    calc 3 ≤ 3 ^ 3 := by decide
      _ ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd3
  have hex_y : ∃ y : KF d, y ≠ x ∧ y ≠ h⁻¹ • x := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (KF d)) ⊆ {x, h⁻¹ • x} := by
      intro y _; by_cases hy : y = x
      · simp [hy]
      · simp [hall y hy]
    have hle : Fintype.card (KF d) ≤ ({x, h⁻¹ • x} : Finset (KF d)).card := Finset.card_le_card hsub
    have hle2 : ({x, h⁻¹ • x} : Finset (KF d)).card ≤ 2 := Finset.card_le_two
    omega
  rcases hex_y with ⟨y, hyx, hyhx⟩
  let v : Vq d := ⟨fun z => if z = x ∨ z = y then 1 else 0, by
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun z : KF d => z = x ∨ z = y) = {x, y} := by
      ext z; simp
    rw [hf, Finset.sum_pair hyx.symm]; decide⟩
  have hv := congrArg (fun u : Vq d => u.1 x) (hfix v)
  rw [Hq_smul_Vq_apply] at hv
  have h1 : v.1 x = 1 := by simp [v]
  have h2 : v.1 (h⁻¹ • x) = 0 := by simp [v, hx, hyhx.symm]
  rw [h1, h2] at hv
  exact (by decide : (0 : ZMod 2) ≠ 1) hv

-- Orbit-size properties of a single element h ∈ Hq d acting on KF d
private lemma Hq_elem_orbit_count_le {d : ℕ} (hd : d ≠ 0) (hodd : d % 2 = 1)
    (h : Hq d) (hne : h ≠ 1) :
    Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers h) (KF d))) ≤ (3 ^ d + 2) / 3 := by
  classical
  let G := Subgroup.zpowers h
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (Quotient (MulAction.orbitRel G (KF d))) ≤ (3 ^ d + 2) / 3
  let orb := fun q : Quotient (MulAction.orbitRel G (KF d)) =>
    Finset.univ.filter (fun x : KF d => (Quotient.mk (MulAction.orbitRel G (KF d)) x) = q)
  have hpart : ∑ q : Quotient (MulAction.orbitRel G (KF d)), (orb q).card = 3 ^ d := by
    rw [← KF_card d hd, ← Finset.card_univ]
    symm
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  -- Helper: if x ≠ h • x and x ≠ h • (h • x), then (orb ⟦x⟧).card ≥ 3!
  have hge3_of : ∀ x : KF d, h • x ≠ x → h • (h • x) ≠ x →
      3 ≤ (orb (Quotient.mk (MulAction.orbitRel G (KF d)) x)).card := by
    intro x h1 h2
    have h12 : h • x ≠ h • (h • x) := fun heq => h1 ((MulAction.injective h heq).symm)
    have hsub : ({x, h • x, h • (h • x)} : Finset (KF d)) ⊆
        orb (Quotient.mk (MulAction.orbitRel G (KF d)) x) := by
      intro y hy
      simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · rfl
      · apply Quotient.sound; exact ⟨⟨h, Subgroup.mem_zpowers h⟩, rfl⟩
      · apply Quotient.sound; exact ⟨⟨h ^ 2, Subgroup.pow_mem _ (Subgroup.mem_zpowers h) 2⟩, by
          change (h ^ 2) • x = h • (h • x); rw [sq, mul_smul]⟩
    have hcard3 : ({x, h • x, h • (h • x)} : Finset (KF d)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
      simp [h1.symm, h2.symm]
    rw [← hcard3]; exact Finset.card_le_card hsub
  by_cases ha1 : h.a = 1
  · -- Nonzero translation: h = ⟨1, b⟩ with b ≠ 0; every orbit has size ≥ 3!
    have hbne : h.b ≠ 0 := by
      intro hb0; apply hne; cases h with
      | mk a b => dsimp only at ha1 hb0; subst ha1; subst hb0; rfl
    have hall3 : ∀ q : Quotient (MulAction.orbitRel G (KF d)), 3 ≤ (orb q).card := by
      intro q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      apply hge3_of x
      · rw [Hq_smul_def, ha1]; simp [hbne]
      · rw [Hq_smul_def, Hq_smul_def, ha1]
        intro heq
        have h2b : (2 : KF d) * h.b = 0 := by
          have : (1 : KF d) * ((1 : KF d) * x + h.b) + h.b = x := heq
          linear_combination this
        have h2ne : (2 : KF d) ≠ 0 := fun h0 => neg_one_ne_one_KF d (by linear_combination -h0)
        exact hbne ((mul_eq_zero.mp h2b).resolve_left h2ne)
    have hsum_ge : 3 * Fintype.card (Quotient (MulAction.orbitRel G (KF d))) ≤ 3 ^ d := by
      rw [← hpart]
      calc 3 * Fintype.card (Quotient (MulAction.orbitRel G (KF d)))
          = ∑ _q : Quotient (MulAction.orbitRel G (KF d)), 3 := by simp [mul_comm]
        _ ≤ ∑ q : Quotient (MulAction.orbitRel G (KF d)), (orb q).card := Finset.sum_le_sum (fun q _ => hall3 q)
    omega
  · -- Nontrivial multiplier a ∈ sqSubgroup d \ {1}: unique fixed point x₀, all other orbits size ≥ 3!
    have ha_ne1 : (h.a.val : KF d) ≠ 1 := fun h1 => ha1 (Subtype.ext (Units.ext h1))
    have ha2_ne1 : (h.a.val : KF d) ^ 2 ≠ 1 := by
      intro h2
      have ha2 : h.a ^ 2 = 1 := Subtype.ext (Units.ext (by simpa [sq] using h2))
      have hord_dvd2 : orderOf h.a ∣ 2 := orderOf_dvd_of_pow_eq_one ha2
      have hord_dvd_card : orderOf h.a ∣ Fintype.card (sqSubgroup d) := orderOf_dvd_card
      have hodd_c := sqSubgroup_card_odd hd hodd
      have hord_eq1 : orderOf h.a = 1 := by
        have hle2 : orderOf h.a ≤ 2 := Nat.le_of_dvd (by decide) hord_dvd2
        have hpos : 0 < orderOf h.a := orderOf_pos h.a
        have hne2 : orderOf h.a ≠ 2 := by
          intro h2'; rw [h2'] at hord_dvd_card; omega
        omega
      exact ha1 (orderOf_eq_one_iff.mp hord_eq1)
    let x₀ : KF d := h.b * (1 - (h.a.val : KF d))⁻¹
    have h1sub : (1 : KF d) - (h.a.val : KF d) ≠ 0 := sub_ne_zero.mpr ha_ne1.symm
    have hfix_x0 : h • x₀ = x₀ := by
      rw [Hq_smul_def]
      dsimp only [x₀]
      have : (h.a.val : KF d) * (h.b * (1 - (h.a.val : KF d))⁻¹) + h.b =
          h.b * ((h.a.val : KF d) + (1 - (h.a.val : KF d))) * (1 - (h.a.val : KF d))⁻¹ := by
        field_simp [h1sub]
      rw [this]; ring
    let q₀ : Quotient (MulAction.orbitRel G (KF d)) := Quotient.mk (MulAction.orbitRel G (KF d)) x₀
    have hq0_ge1 : 1 ≤ (orb q₀).card :=
      Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hother_ge3 : ∀ q : Quotient (MulAction.orbitRel G (KF d)), q ≠ q₀ → 3 ≤ (orb q).card := by
      intro q hqne
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      have hxne : x ≠ x₀ := fun hxx0 => hqne (by rw [hxx0])
      apply hge3_of x
      · intro h1
        rw [Hq_smul_def] at h1
        have halg : ∀ a b u v : KF d, a * u + b = u → a * v + b = v → (1 - a) * (u - v) = 0 :=
          fun a b u v hu hv => by linear_combination -hu + hv
        have hmul := halg (h.a.val : KF d) h.b x x₀ h1 hfix_x0
        exact hxne (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h1sub))
      · intro h2
        rw [Hq_smul_def, Hq_smul_def] at h2
        have halg2 : ∀ a b u v : KF d, a * (a * u + b) + b = u → a * v + b = v →
            (1 - a ^ 2) * (u - v) = 0 :=
          fun a b u v hu hv => by linear_combination -hu + a * hv + hv
        have hmul := halg2 (h.a.val : KF d) h.b x x₀ h2 hfix_x0
        have h1sub2 : (1 : KF d) - (h.a.val : KF d) ^ 2 ≠ 0 := sub_ne_zero.mpr ha2_ne1.symm
        exact hxne (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h1sub2))
    have hsum_ge : 1 + 3 * (Fintype.card (Quotient (MulAction.orbitRel G (KF d))) - 1) ≤ 3 ^ d := by
      rw [← hpart, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)]
      have hcard_er : (Finset.univ.erase q₀).card =
          Fintype.card (Quotient (MulAction.orbitRel G (KF d))) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ q₀), Finset.card_univ]
      calc 1 + 3 * (Fintype.card (Quotient (MulAction.orbitRel G (KF d))) - 1)
          = 1 + ∑ _q ∈ Finset.univ.erase q₀, 3 := by rw [Finset.sum_const, hcard_er, smul_eq_mul, mul_comm]
        _ ≤ (orb q₀).card + ∑ q ∈ Finset.univ.erase q₀, (orb q).card :=
            Nat.add_le_add hq0_ge1 (Finset.sum_le_sum (fun q hq => hother_ge3 q (Finset.mem_erase.mp hq).1))
    omega

-- Number of vectors in Vq d fixed by h ≠ 1 is at most 2 ^ ((3^d + 2) / 3)
private lemma card_fixed_Vq_le {d : ℕ} (hd : d ≠ 0) (hodd : d % 2 = 1) (h : Hq d) (hne : h ≠ 1) :
    (Finset.univ.filter (fun v : Vq d => h • v = v)).card ≤ 2 ^ ((3 ^ d + 2) / 3) := by
  classical
  let G := Subgroup.zpowers h
  let Q := Quotient (MulAction.orbitRel G (KF d))
  let Φ : {v : Vq d // h • v = v} → (Q → ZMod 2) := fun v q =>
    Quotient.liftOn q v.1.1 (by
      intro x y hxy
      rcases hxy with ⟨⟨g, hg⟩, rfl⟩
      rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, rfl⟩
      have hpow : ∀ m : ℤ, (h ^ m) • v.1 = v.1 := by
        intro m
        rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
        · induction n with
          | zero => simp
          | succ r ih => rw [zpow_natCast, pow_succ', mul_smul, ← zpow_natCast, ih, v.2]
        · have hinv : h⁻¹ • v.1 = v.1 := by
            have := congrArg (fun u : Vq d => h⁻¹ • u) v.2
            simpa using this.symm
          induction n with
          | zero => simp
          | succ r ih =>
            rw [show -((r + 1 : ℕ) : ℤ) = -1 + -(r : ℤ) by omega, zpow_add, mul_smul, ih, zpow_neg_one, hinv]
      have h3 := congrArg (fun u : Vq d => u.1 (h ^ k • y)) (hpow k)
      rw [Hq_smul_Vq_apply, inv_smul_smul] at h3
      exact h3.symm)
  have hΦ_inj : Function.Injective Φ := by
    intro v₁ v₂ heq
    apply Subtype.ext; apply Subtype.ext; ext x
    have := congrFun heq (Quotient.mk (MulAction.orbitRel G (KF d)) x)
    exact this
  have hle1 : (Finset.univ.filter (fun v : Vq d => h • v = v)).card ≤ Fintype.card (Q → ZMod 2) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_le_of_injective Φ hΦ_inj
  calc (Finset.univ.filter (fun v : Vq d => h • v = v)).card
      ≤ Fintype.card (Q → ZMod 2) := hle1
    _ = 2 ^ Fintype.card Q := by rw [Fintype.card_fun, ZMod.card]
    _ ≤ 2 ^ ((3 ^ d + 2) / 3) := Nat.pow_le_pow_right (by decide) (by
      rw [Fintype.card_eq_nat_card]; exact Hq_elem_orbit_count_le hd hodd h hne)

private lemma numeric_reg_bound_clean : ∀ q : ℕ, 27 ≤ q →
    ((q - 1) / 2 * q) * (2 ^ ((q + 2) / 3) + 1) < 2 ^ (q - 1) := by
  have hmain : ∀ m : ℕ, ∀ r : ℕ, r < 3 →
      (27 + 3 * m + r) * (27 + 3 * m + r) * 2 ^ ((27 + 3 * m + r + 2) / 3 + 1) < 2 ^ (27 + 3 * m + r - 1) := by
    intro m
    induction m with
    | zero =>
      intro r hr
      interval_cases r <;> decide
    | succ k ih =>
      intro r hr
      have hprev := ih r hr
      set n := 27 + 3 * k + r
      have hn : 27 ≤ n := by omega
      have h1 : 27 + 3 * (k + 1) + r = n + 3 := by omega
      rw [h1]
      have hdiv : (n + 3 + 2) / 3 + 1 = ((n + 2) / 3 + 1) + 1 := by omega
      have hsub : n + 3 - 1 = (n - 1) + 3 := by omega
      rw [hdiv, hsub, pow_succ]
      have hsq : (n + 3) * (n + 3) ≤ 4 * (n * n) := by nlinarith
      calc (n + 3) * (n + 3) * (2 ^ ((n + 2) / 3 + 1) * 2)
          ≤ (4 * (n * n)) * (2 ^ ((n + 2) / 3 + 1) * 2) := Nat.mul_le_mul_right _ hsq
        _ = (n * n * 2 ^ ((n + 2) / 3 + 1)) * 8 := by ring
        _ < 2 ^ (n - 1) * 2 ^ 3 := Nat.mul_lt_mul_of_pos_right hprev (by decide)
        _ = 2 ^ (n - 1 + 3) := (pow_add 2 (n - 1) 3).symm
  intro q hq
  have h1 : (q - 1) / 2 * q ≤ q * q := Nat.mul_le_mul_right q (by omega)
  have h2 : 2 ^ ((q + 2) / 3) + 1 ≤ 2 ^ ((q + 2) / 3 + 1) := by
    rw [pow_succ, mul_two]; exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _
  have hm := hmain ((q - 27) / 3) ((q - 27) % 3) (Nat.mod_lt _ (by decide))
  have hqeq : 27 + 3 * ((q - 27) / 3) + (q - 27) % 3 = q := by omega
  rw [hqeq] at hm
  exact lt_of_le_of_lt (Nat.mul_le_mul h1 h2) hm

-- Regular t-tuples and regular Hq d-orbits on (Fin t → Vq d)
private def IsRegTuple (d t : ℕ) (τ : Fin t → Vq d) : Prop :=
  ∀ h : Hq d, (∀ j : Fin t, h • τ j = τ j) → h = 1

private abbrev RegTuple (d t : ℕ) : Type := {τ : Fin t → Vq d // IsRegTuple d t τ}

private noncomputable instance (d t : ℕ) : MulAction (Hq d) (RegTuple d t) where
  smul h τ := ⟨fun j => h • τ.1 j, by
    intro g hg
    have h1 : ∀ j, (h⁻¹ * g * h) • τ.1 j = τ.1 j := by
      intro j; rw [mul_smul, mul_smul, hg j, inv_smul_smul]
    have h2 : h⁻¹ * g * h = 1 := τ.2 (h⁻¹ * g * h) h1
    calc g = h * (h⁻¹ * g * h) * h⁻¹ := by group
      _ = h * 1 * h⁻¹ := by rw [h2]
      _ = 1 := by group⟩
  one_smul τ := Subtype.ext (funext fun j => one_smul (Hq d) (τ.1 j))
  mul_smul h₁ h₂ τ := Subtype.ext (funext fun j => mul_smul h₁ h₂ (τ.1 j))

private noncomputable instance (d t : ℕ) : Fintype (RegTuple d t) := by
  classical exact inferInstance

private abbrev RegOrbit (d t : ℕ) : Type :=
  Quotient (MulAction.orbitRel (Hq d) (RegTuple d t))

private noncomputable instance (d t : ℕ) : Fintype (RegOrbit d t) := by
  classical exact inferInstance

private noncomputable instance (d t : ℕ) : DecidableEq (RegOrbit d t) := by
  classical exact inferInstance

-- For d ≥ 3 odd, there are at least 2 regular Hq d-orbits on Vq d (i.e. 2 ≤ |RegOrbit d 1|)!
private lemma card_RegOrbit_one_ge_two {d : ℕ} (hd3 : 3 ≤ d) (hodd : d % 2 = 1) :
    2 ≤ Fintype.card (RegOrbit d 1) := by
  classical
  have hd : d ≠ 0 := by omega
  have hq27 : 27 ≤ 3 ^ d := by
    calc 27 = 3 ^ 3 := by decide
      _ ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd3
  let nonreg : Finset (Vq d) :=
    (Finset.univ.erase (1 : Hq d)).biUnion (fun h => Finset.univ.filter (fun v : Vq d => h • v = v))
  have hnonreg_le : nonreg.card ≤ Fintype.card (Hq d) * 2 ^ ((3 ^ d + 2) / 3) := by
    calc nonreg.card
        ≤ ∑ h ∈ Finset.univ.erase (1 : Hq d), (Finset.univ.filter (fun v : Vq d => h • v = v)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _h ∈ Finset.univ.erase (1 : Hq d), 2 ^ ((3 ^ d + 2) / 3) :=
          Finset.sum_le_sum (fun h hh => card_fixed_Vq_le hd hodd h (Finset.mem_erase.mp hh).1)
      _ = (Finset.univ.erase (1 : Hq d)).card * 2 ^ ((3 ^ d + 2) / 3) := by simp
      _ ≤ Fintype.card (Hq d) * 2 ^ ((3 ^ d + 2) / 3) :=
          Nat.mul_le_mul_right _ (by rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.erase_subset _ _))
  have hreg_sub : ∀ v : Vq d, v ∉ nonreg → IsRegTuple d 1 (fun _ => v) := by
    intro v hv h hh
    by_contra hne
    apply hv
    rw [Finset.mem_biUnion]
    exact ⟨h, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ h⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hh 0⟩⟩
  have hcard_reg : Fintype.card (Hq d) < Fintype.card (RegTuple d 1) := by
    have hlt := numeric_reg_bound_clean (3 ^ d) hq27
    rw [← Hq_card hd, ← Vq_card hd] at hlt
    have hcomp : Fintype.card (Vq d) - nonreg.card ≤ Fintype.card (RegTuple d 1) := by
      let S := Finset.univ \ nonreg
      have hScard : S.card = Fintype.card (Vq d) - nonreg.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      rw [← hScard]
      let f : {v : Vq d // v ∈ S} → RegTuple d 1 := fun v =>
        ⟨fun _ => v.1, hreg_sub v.1 (Finset.mem_sdiff.mp v.2).2⟩
      have hf_inj : Function.Injective f := fun v₁ v₂ h => by
        apply Subtype.ext; exact congrFun (congrArg Subtype.val h) 0
      rw [← Fintype.card_coe]
      exact Fintype.card_le_of_injective f hf_inj
    have hbound : Fintype.card (Hq d) * 2 ^ ((3 ^ d + 2) / 3) + Fintype.card (Hq d) < Fintype.card (Vq d) := by
      calc Fintype.card (Hq d) * 2 ^ ((3 ^ d + 2) / 3) + Fintype.card (Hq d)
          = Fintype.card (Hq d) * (2 ^ ((3 ^ d + 2) / 3) + 1) := by ring
        _ < Fintype.card (Vq d) := hlt
    omega
  -- Every orbit of Hq d on RegTuple d 1 has size ≤ |Hq d|, so |RegTuple d 1| ≤ |RegOrbit d 1| * |Hq d|!
  have hprod_le : Fintype.card (RegTuple d 1) ≤ Fintype.card (RegOrbit d 1) * Fintype.card (Hq d) := by
    let φ : RegOrbit d 1 × Hq d → RegTuple d 1 := fun p => p.2 • Quotient.out p.1
    have hsurj : Function.Surjective φ := by
      intro τ
      have hrel : MulAction.orbitRel (Hq d) (RegTuple d 1) (Quotient.out (Quotient.mk (MulAction.orbitRel (Hq d) (RegTuple d 1)) τ)) τ :=
        Quotient.exact (Quotient.out_eq _)
      rcases hrel with ⟨h, hh⟩
      exact ⟨(Quotient.mk _ τ, h⁻¹), by
        dsimp only [φ]
        have := congrArg (fun u : RegTuple d 1 => h⁻¹ • u) hh
        simpa using this.symm⟩
    calc Fintype.card (RegTuple d 1)
        ≤ Fintype.card (RegOrbit d 1 × Hq d) := Fintype.card_le_of_surjective φ hsurj
      _ = Fintype.card (RegOrbit d 1) * Fintype.card (Hq d) := Fintype.card_prod _ _
  have hHq_pos : 0 < Fintype.card (Hq d) := Fintype.card_pos_iff.mpr ⟨1⟩
  nlinarith

-- Strictly increasing: |RegOrbit d j| < |RegOrbit d (j + 1)| for all j ≥ 1 (and |RegOrbit d 0| ≤ 1 < |RegOrbit d 1|)
private lemma card_RegOrbit_strict_mono {d : ℕ} (hd3 : 3 ≤ d) (hodd : d % 2 = 1) :
    ∀ j : ℕ, 1 ≤ j → Fintype.card (RegOrbit d j) < Fintype.card (RegOrbit d (j + 1)) := by
  classical
  have hd : d ≠ 0 := by omega
  intro j hj
  let ι : RegOrbit d j × Vq d → RegOrbit d (j + 1) := fun p =>
    Quotient.mk (MulAction.orbitRel (Hq d) (RegTuple d (j + 1)))
      ⟨Fin.snoc (Quotient.out p.1).1 p.2, by
        intro h hh
        exact (Quotient.out p.1).2 h (fun k => by
          have hk := hh k.castSucc
          simpa [Fin.snoc_castSucc] using hk)⟩
  have hι_inj : Function.Injective ι := by
    rintro ⟨o₁, v₁⟩ ⟨o₂, v₂⟩ heq
    have hrel := Quotient.exact heq
    rcases hrel with ⟨h, hh⟩
    have hfront : h • Quotient.out o₂ = Quotient.out o₁ := by
      apply Subtype.ext; funext k
      have hk := congrFun (congrArg Subtype.val hh) k.castSucc
      change h • (Quotient.out o₂).1 k = (Quotient.out o₁).1 k
      change h • (Fin.snoc (α := fun _ => Vq d) (Quotient.out o₂).1 v₂ k.castSucc) =
        Fin.snoc (α := fun _ => Vq d) (Quotient.out o₁).1 v₁ k.castSucc at hk
      simpa [Fin.snoc_castSucc] using hk
    have ho : o₁ = o₂ := by
      rw [← Quotient.out_eq o₁, ← Quotient.out_eq o₂]
      exact Quotient.sound ⟨h, hfront⟩
    subst ho
    have hh1 : h = 1 := (Quotient.out o₁).2 h (fun k => congrFun (congrArg Subtype.val hfront) k)
    have hv : v₁ = v₂ := by
      have hl := congrFun (congrArg Subtype.val hh) (Fin.last j)
      simpa [Fin.snoc_last, hh1] using hl.symm
    exact Prod.ext rfl hv
  have hle : Fintype.card (RegOrbit d j) * Fintype.card (Vq d) ≤ Fintype.card (RegOrbit d (j + 1)) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_le_of_injective ι hι_inj
  have hVq_gt1 : 2 ≤ Fintype.card (Vq d) := by
    rw [Vq_card hd]
    have h1 : 1 ≤ 3 ^ d - 1 := by
      have : 27 ≤ 3 ^ d := calc 27 = 3 ^ 3 := by decide
        _ ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd3
      omega
    exact Nat.le_self_pow (by omega) 2
  have hpos : 0 < Fintype.card (RegOrbit d j) := by
    have hge2 := card_RegOrbit_one_ge_two hd3 hodd
    have hex1 : Nonempty (RegOrbit d 1) := Fintype.card_pos_iff.mp (by omega)
    rcases hex1 with ⟨o1⟩
    let τ : RegTuple d j := ⟨fun _ => (Quotient.out o1).1 0, fun h hh =>
      (Quotient.out o1).2 h (fun k => by rw [Fin.eq_zero k]; exact hh ⟨0, by omega⟩)⟩
    exact Fintype.card_pos_iff.mpr ⟨Quotient.mk _ τ⟩
  nlinarith

private lemma card_RegOrbit_ge_succ {d : ℕ} (hd3 : 3 ≤ d) (hodd : d % 2 = 1) :
    ∀ t : ℕ, 1 ≤ t → t + 1 ≤ Fintype.card (RegOrbit d t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact card_RegOrbit_one_ge_two hd3 hodd
  | succ k hk ih =>
    have hlt := card_RegOrbit_strict_mono hd3 hodd k hk
    omega

private lemma card_RegOrbit_lt_of_lt {d : ℕ} (hd3 : 3 ≤ d) (hodd : d % 2 = 1)
    {k t : ℕ} (hk : 1 ≤ k) (hkt : k < t) :
    Fintype.card (RegOrbit d k) < Fintype.card (RegOrbit d t) := by
  induction t with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k = m
    · subst hkm; exact card_RegOrbit_strict_mono hd3 hodd k hk
    · exact lt_trans (ih (by omega)) (card_RegOrbit_strict_mono hd3 hodd m (by omega))

/-! ## Section 4: The Affine Wreath Product `G_{B, d} = W ⋊ (Hq d ≀ S_r)` on `W = RegOrbit d t → Vq d` -/

private abbrev WSpace (d t : ℕ) : Type := RegOrbit d t → Vq d

private structure WreathTop (d t : ℕ) where
  f : RegOrbit d t → Hq d
  π : Equiv.Perm (RegOrbit d t)

private noncomputable instance (d t : ℕ) : Fintype (WreathTop d t) :=
  Fintype.ofEquiv ((RegOrbit d t → Hq d) × Equiv.Perm (RegOrbit d t))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun m => (m.f, m.π)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private noncomputable instance (d t : ℕ) : Group (WreathTop d t) where
  one := ⟨fun _ => 1, 1⟩
  mul m₁ m₂ := ⟨fun i => m₁.f i * m₂.f (m₁.π⁻¹ i), m₁.π * m₂.π⟩
  inv m := ⟨fun i => (m.f (m.π i))⁻¹, m.π⁻¹⟩
  mul_assoc m₁ m₂ m₃ := by
    cases m₁ with | mk f₁ π₁ => cases m₂ with | mk f₂ π₂ => cases m₃ with | mk f₃ π₃ =>
    change WreathTop.mk (fun i => (f₁ i * f₂ (π₁⁻¹ i)) * f₃ ((π₁ * π₂)⁻¹ i)) ((π₁ * π₂) * π₃) =
      WreathTop.mk (fun i => f₁ i * (f₂ (π₁⁻¹ i) * f₃ (π₂⁻¹ (π₁⁻¹ i)))) (π₁ * (π₂ * π₃))
    congr 1
    funext i; rw [mul_inv_rev, Equiv.Perm.mul_apply, mul_assoc]
  one_mul m := by
    cases m with | mk f π =>
    change WreathTop.mk (fun i => (1 : Hq d) * f ((1 : Equiv.Perm (RegOrbit d t))⁻¹ i)) (1 * π) =
      WreathTop.mk f π
    congr 1
    funext i; simp
  mul_one m := by
    cases m with | mk f π =>
    change WreathTop.mk (fun i => f i * (1 : Hq d)) (π * 1) = WreathTop.mk f π
    congr 1
    funext i; exact mul_one (f i)
  inv_mul_cancel m := by
    cases m with | mk f π =>
    change WreathTop.mk _ _ = WreathTop.mk _ _
    congr 1
    · funext i; simp
    · exact inv_mul_cancel π

private noncomputable instance (d t : ℕ) : DistribMulAction (WreathTop d t) (WSpace d t) where
  smul m w := fun i => m.f i • w (m.π⁻¹ i)
  one_smul w := funext fun i => by change (1 : Hq d) • w ((1 : Equiv.Perm (RegOrbit d t))⁻¹ i) = w i; simp
  mul_smul m₁ m₂ w := funext fun i => by
    change (m₁.f i * m₂.f (m₁.π⁻¹ i)) • w ((m₁.π * m₂.π)⁻¹ i) =
      m₁.f i • (m₂.f (m₁.π⁻¹ i) • w (m₂.π⁻¹ (m₁.π⁻¹ i)))
    rw [mul_inv_rev, Equiv.Perm.mul_apply, mul_smul]
  smul_zero m := funext fun i => by change m.f i • (0 : Vq d) = 0; exact smul_zero _
  smul_add m w₁ w₂ := funext fun i => by change m.f i • (w₁ _ + w₂ _) = _; exact smul_add _ _ _

private structure AffWreath (d t : ℕ) where
  v : WSpace d t
  m : WreathTop d t

private noncomputable instance (d t : ℕ) : Fintype (AffWreath d t) :=
  Fintype.ofEquiv (WSpace d t × WreathTop d t)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => (g.v, g.m)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private noncomputable instance (d t : ℕ) : Group (AffWreath d t) where
  one := ⟨0, 1⟩
  mul g₁ g₂ := ⟨g₁.v + g₁.m • g₂.v, g₁.m * g₂.m⟩
  inv g := ⟨-(g.m⁻¹ • g.v), g.m⁻¹⟩
  mul_assoc g₁ g₂ g₃ := by
    cases g₁ with | mk v₁ m₁ => cases g₂ with | mk v₂ m₂ => cases g₃ with | mk v₃ m₃ =>
    change AffWreath.mk ((v₁ + m₁ • v₂) + (m₁ * m₂) • v₃) ((m₁ * m₂) * m₃) =
      AffWreath.mk (v₁ + m₁ • (v₂ + m₂ • v₃)) (m₁ * (m₂ * m₃))
    congr 1
    · rw [smul_add, mul_smul, add_assoc]
    · exact mul_assoc m₁ m₂ m₃
  one_mul g := by
    cases g with | mk v m =>
    change AffWreath.mk ((0 : WSpace d t) + (1 : WreathTop d t) • v) (1 * m) = AffWreath.mk v m
    congr 1
    · rw [one_smul, zero_add]
    · exact one_mul m
  mul_one g := by
    cases g with | mk v m =>
    change AffWreath.mk (v + m • (0 : WSpace d t)) (m * 1) = AffWreath.mk v m
    congr 1
    · rw [smul_zero, add_zero]
    · exact mul_one m
  inv_mul_cancel g := by
    cases g with | mk v m =>
    change AffWreath.mk _ _ = AffWreath.mk _ _
    congr 1
    · exact neg_add_cancel (m⁻¹ • v)
    · exact inv_mul_cancel m

private noncomputable instance (d t : ℕ) : MulAction (AffWreath d t) (WSpace d t) where
  smul g w := g.v + g.m • w
  one_smul w := by change (0 : WSpace d t) + (1 : WreathTop d t) • w = w; simp
  mul_smul g₁ g₂ w := by
    change (g₁.v + g₁.m • g₂.v) + (g₁.m * g₂.m) • w = g₁.v + g₁.m • (g₂.v + g₂.m • w)
    rw [smul_add, mul_smul, add_assoc]

private lemma WSpace_add_self {d t : ℕ} (w : WSpace d t) : w + w = 0 :=
  funext fun i => Vq_add_self (w i)

private lemma WSpace_neg_eq {d t : ℕ} (w : WSpace d t) : -w = w :=
  funext fun i => Vq_neg_eq (w i)

private lemma AffWreath_faithful {d t : ℕ} (hd3 : 3 ≤ d) :
    IsFaithfulAction (AffWreath d t) (WSpace d t) := by
  classical
  intro g hfix
  have hv0 : g.v = 0 := by
    have h0 := hfix 0
    change g.v + g.m • (0 : WSpace d t) = 0 at h0
    simpa using h0
  have hm_fix : ∀ w : WSpace d t, g.m • w = w := by
    intro w; have := hfix w; change g.v + g.m • w = w at this; simpa [hv0] using this
  have hπ1 : g.m.π = 1 := by
    ext i
    by_contra hne
    -- Pick a nonzero v₀ ∈ Vq d (since |Vq d| ≥ 2)
    have hd : d ≠ 0 := by omega
    have hcard : 2 ≤ Fintype.card (Vq d) := by
      rw [Vq_card hd]
      have : 27 ≤ 3 ^ d := calc 27 = 3 ^ 3 := by decide
        _ ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd3
      exact Nat.le_self_pow (by omega) 2
    obtain ⟨v₀, hv₀ne⟩ : ∃ v₀ : Vq d, v₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have : Fintype.card (Vq d) ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [hall a, hall b])
      omega
    let w : WSpace d t := Function.update 0 (g.m.π i) v₀
    have hw := congrFun (hm_fix w) (g.m.π i)
    change g.m.f (g.m.π i) • w (g.m.π⁻¹ (g.m.π i)) = w (g.m.π i) at hw
    rw [show g.m.π⁻¹ (g.m.π i) = i from Equiv.symm_apply_apply g.m.π i] at hw
    have hne' : g.m.π i ≠ i := hne
    have h1 : w (g.m.π i) = v₀ := by simp [w]
    have h2 : w i = 0 := by simp [w, Ne.symm hne']
    rw [h1, h2, smul_zero] at hw
    exact hv₀ne hw.symm
  have hf1 : g.m.f = fun _ => 1 := by
    ext i
    apply Hq_faithful_on_Vq hd3
    intro v
    let w : WSpace d t := Function.update 0 i v
    have hw := congrFun (hm_fix w) i
    change g.m.f i • w (g.m.π⁻¹ i) = w i at hw
    simpa [hπ1, w] using hw
  cases g with
  | mk v m =>
    cases m with
    | mk f π =>
      dsimp only at hv0 hπ1 hf1
      subst hv0; subst hπ1; subst hf1; rfl

private lemma AffWreath_primitive {d t : ℕ} (hd3 : 3 ≤ d) (hodd : d % 2 = 1) (_ht : 1 ≤ t) :
    IsPrimitiveAction (AffWreath d t) (WSpace d t) := by
  classical
  have hd : d ≠ 0 := by omega
  refine ⟨fun x y => ⟨⟨y - x, 1⟩, by change (y - x) + (1 : WreathTop d t) • x = y; simp⟩, ?_⟩
  intro r hreq hr_inv
  -- Block B = {w | r 0 w} is an M-invariant AddSubgroup of WSpace d t!
  have hB_add : ∀ x y : WSpace d t, r 0 x → r 0 y → r 0 (x + y) := by
    intro x y hx hy
    have h1 := hr_inv ⟨x, 1⟩ 0 y hy
    change r (x + (1 : WreathTop d t) • 0) (x + (1 : WreathTop d t) • y) at h1
    simp only [smul_zero, add_zero, one_smul] at h1
    exact hreq.trans hx h1
  let B : AddSubgroup (WSpace d t) :=
    { carrier := {w | r 0 w}
      zero_mem' := hreq.refl 0
      add_mem' := fun hx hy => hB_add _ _ hx hy
      neg_mem' := fun {x} hx => by rw [WSpace_neg_eq]; exact hx }
  have hB_inv : ∀ (m : WreathTop d t) (w : WSpace d t), w ∈ B → m • w ∈ B := by
    intro m w hw
    have h1 := hr_inv ⟨0, m⟩ 0 w hw
    change r (0 + m • 0) (0 + m • w) at h1
    simp only [smul_zero, zero_add] at h1
    exact h1
  by_cases hne : ∃ w ∈ B, w ≠ 0
  · right
    rcases hne with ⟨w₀, hw₀B, hw₀ne⟩
    have hex_i : ∃ i₀ : RegOrbit d t, w₀ i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw₀ne (funext hall)
    rcases hex_i with ⟨i₀, hi₀⟩
    -- Since Hq d has no nonzero fixed point on Vq d, pick h ∈ Hq d with h • w₀ i₀ ≠ w₀ i₀
    have hex_h : ∃ h : Hq d, h • w₀ i₀ ≠ w₀ i₀ := by
      by_contra hall; push Not at hall
      exact hi₀ (Hq_no_nonzero_fixed hd (w₀ i₀) hall)
    rcases hex_h with ⟨h, hh⟩
    let m_i0 : WreathTop d t := ⟨Function.update (fun _ => 1) i₀ h, 1⟩
    have hdiff_B : m_i0 • w₀ + w₀ ∈ B := B.add_mem (hB_inv m_i0 w₀ hw₀B) hw₀B
    have hdiff_eq : m_i0 • w₀ + w₀ = Function.update (0 : WSpace d t) i₀ (h • w₀ i₀ + w₀ i₀) := by
      funext j; by_cases hj : j = i₀
      · subst hj; change (m_i0.f j • w₀ (m_i0.π⁻¹ j)) + w₀ j = _; simp [m_i0]
      · change (m_i0.f j • w₀ (m_i0.π⁻¹ j)) + w₀ j = _
        simp only [m_i0, Function.update_of_ne hj, one_smul, inv_one,
          Equiv.Perm.one_apply, Pi.zero_apply]
        exact Vq_add_self (w₀ j)
    have hne_nz : h • w₀ i₀ + w₀ i₀ ≠ 0 := by
      intro hz
      have : h • w₀ i₀ = w₀ i₀ := by
        calc h • w₀ i₀ = (h • w₀ i₀ + w₀ i₀) + w₀ i₀ := by rw [add_assoc, Vq_add_self, add_zero]
          _ = w₀ i₀ := by rw [hz, zero_add]
      exact hh this
    -- Coordinate i₀ slice of B is a nonzero Hq d-invariant AddSubgroup of Vq d, hence all of Vq d!
    let U : AddSubgroup (Vq d) :=
      { carrier := {v | Function.update (0 : WSpace d t) i₀ v ∈ B}
        zero_mem' := by
          have h0u : Function.update (0 : WSpace d t) i₀ 0 = 0 := by
            funext j; by_cases hj : j = i₀ <;> simp [hj]
          change Function.update (0 : WSpace d t) i₀ 0 ∈ B
          rw [h0u]; exact B.zero_mem
        add_mem' := fun {a b} ha hb => by
          have heq : Function.update (0 : WSpace d t) i₀ (a + b) =
              Function.update (0 : WSpace d t) i₀ a + Function.update (0 : WSpace d t) i₀ b := by
            funext j; by_cases hj : j = i₀ <;> simp [hj]
          change Function.update (0 : WSpace d t) i₀ (a + b) ∈ B
          rw [heq]; exact B.add_mem ha hb
        neg_mem' := fun {a} ha => by rw [Vq_neg_eq]; exact ha }
    have hU_inv : ∀ (g : Hq d) (v : Vq d), v ∈ U → g • v ∈ U := by
      intro g v hv
      let mg : WreathTop d t := ⟨Function.update (fun _ => 1) i₀ g, 1⟩
      have heq : Function.update (0 : WSpace d t) i₀ (g • v) = mg • Function.update (0 : WSpace d t) i₀ v := by
        funext j
        change Function.update (0 : WSpace d t) i₀ (g • v) j =
          mg.f j • Function.update (0 : WSpace d t) i₀ v j
        by_cases hj : j = i₀
        · subst hj; simp [mg]
        · simp [mg, hj]
      rw [show (g • v ∈ U) ↔ Function.update (0 : WSpace d t) i₀ (g • v) ∈ B from Iff.rfl, heq]
      exact hB_inv mg _ hv
    have hU_all : ∀ v : Vq d, v ∈ U :=
      Hq_irreducible hd hodd U hU_inv ⟨h • w₀ i₀ + w₀ i₀, by
        change Function.update (0 : WSpace d t) i₀ (h • w₀ i₀ + w₀ i₀) ∈ B
        rwa [← hdiff_eq], hne_nz⟩
    -- Transport to every coordinate j via Equiv.swap i₀ j!
    have hcoord_all : ∀ (j : RegOrbit d t) (v : Vq d), Function.update (0 : WSpace d t) j v ∈ B := by
      intro j v
      let msw : WreathTop d t := ⟨fun _ => 1, Equiv.swap i₀ j⟩
      have heq : Function.update (0 : WSpace d t) j v = msw • Function.update (0 : WSpace d t) i₀ v := by
        funext k
        change Function.update (0 : WSpace d t) j v k =
          (1 : Hq d) • Function.update (0 : WSpace d t) i₀ v ((Equiv.swap i₀ j).symm k)
        rw [one_smul, Equiv.symm_swap]
        by_cases hk : k = j
        · subst hk; simp
        · have hne' : Equiv.swap i₀ j k ≠ i₀ := by
            intro h; exact hk ((Equiv.swap_apply_eq_iff.mp h).trans (Equiv.swap_apply_left i₀ j))
          simp [hk, hne']
      rw [heq]; exact hB_inv msw _ (hU_all v)
    have hB_all : ∀ w : WSpace d t, w ∈ B := by
      intro w
      have hsum : w = ∑ j : RegOrbit d t, Function.update (0 : WSpace d t) j (w j) := by
        funext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk.symm]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      rw [hsum]; exact B.sum_mem (fun j _ => hcoord_all j (w j))
    intro x y
    have h1 := hr_inv ⟨x, 1⟩ 0 (y - x) (hB_all (y - x))
    change r (x + (1 : WreathTop d t) • 0) (x + (1 : WreathTop d t) • (y - x)) at h1
    simpa using h1
  · left
    push Not at hne
    intro x y; constructor
    · intro hxy
      have h1 := hr_inv ⟨-x, 1⟩ x y hxy
      change r (-x + (1 : WreathTop d t) • x) (-x + (1 : WreathTop d t) • y) at h1
      simp only [one_smul, neg_add_cancel] at h1
      have h0 : -x + y = 0 := hne (-x + y) h1
      calc x = x + 0 := (add_zero x).symm
        _ = x + (-x + y) := by rw [h0]
        _ = y := by rw [← add_assoc, add_neg_cancel, zero_add]
    · rintro rfl; exact hreq.refl x

/-! ## Section 5: Base Size `b(G_{B, d}) = B` and Generalised Saxl Graph Obstruction -/

-- Criterion: a translated tuple (0, y₁, ..., y_k) fixes only 1 in AffWreath iff columns are regular & in distinct Hq-orbits!
private lemma AffWreath_base_iff_cols {d t k : ℕ} (y : Fin k → WSpace d t) :
    (∀ g : AffWreath d t, g • (0 : WSpace d t) = 0 → (∀ j : Fin k, g • y j = y j) → g = 1) ↔
    ((∀ i : RegOrbit d t, IsRegTuple d k (fun j => y j i)) ∧
     (∀ i₁ i₂ : RegOrbit d t, ∀ h : Hq d, (∀ j : Fin k, h • y j i₁ = y j i₂) → i₁ = i₂)) := by
  classical
  constructor
  · intro hbase
    constructor
    · intro i h hh
      let m : WreathTop d t := ⟨Function.update (fun _ => 1) i h, 1⟩
      have h1 : (⟨0, m⟩ : AffWreath d t) = 1 := hbase ⟨0, m⟩ (by change 0 + m • 0 = 0; simp) (fun j => by
        change 0 + m • y j = y j; rw [zero_add]; funext l
        by_cases hl : l = i
        · subst hl; change m.f l • y j (m.π⁻¹ l) = y j l; simpa [m] using hh j
        · change m.f l • y j (m.π⁻¹ l) = y j l; simp [m, hl])
      have hf : m.f = fun _ => 1 := congrArg (fun g : AffWreath d t => g.m.f) h1
      have := congrFun hf i; simpa [m] using this
    · intro i₁ i₂ h hh
      by_contra hne
      let f : RegOrbit d t → Hq d := fun l =>
        if l = i₂ then h else if l = i₁ then h⁻¹ else 1
      let m : WreathTop d t := ⟨f, Equiv.swap i₁ i₂⟩
      have h1 : (⟨0, m⟩ : AffWreath d t) = 1 := hbase ⟨0, m⟩ (by change 0 + m • 0 = 0; simp) (fun j => by
        change 0 + m • y j = y j; rw [zero_add]; funext l
        change f l • y j ((Equiv.swap i₁ i₂).symm l) = y j l
        rw [Equiv.symm_swap]
        by_cases hl2 : l = i₂
        · subst hl2; simp [f, hh j]
        · by_cases hl1 : l = i₁
          · subst l
            have hinv : h⁻¹ • y j i₂ = y j i₁ := by
              have := congrArg (fun u : Vq d => h⁻¹ • u) (hh j); simpa using this.symm
            simp [f, hl2, hinv]
          · simp [f, hl2, hl1, Equiv.swap_apply_of_ne_of_ne hl1 hl2])
      have hπ : Equiv.swap i₁ i₂ = 1 := congrArg (fun g : AffWreath d t => g.m.π) h1
      have := congrFun (congrArg DFunLike.coe hπ) i₁
      simp at this; exact hne this.symm
  · rintro ⟨hreg, hdist⟩ ⟨v, ⟨f, π⟩⟩ h0 hy
    have hv : v = 0 := by change v + (⟨f, π⟩ : WreathTop d t) • 0 = 0 at h0; simpa using h0
    subst hv
    have hy' : ∀ (j : Fin k) (i : RegOrbit d t), f i • y j (π⁻¹ i) = y j i := fun j i => by
      have := congrFun (hy j) i
      change (0 : WSpace d t) i + f i • y j (π⁻¹ i) = y j i at this
      simpa using this
    have hπ1 : π = 1 := by
      ext i
      have heq : π⁻¹ i = i := hdist (π⁻¹ i) i (f i) (fun j => hy' j i)
      have := congrArg π heq; simpa using this.symm
    subst hπ1
    have hf1 : f = fun _ => 1 := by
      ext i; exact hreg i (f i) (fun j => by simpa using hy' j i)
    subst hf1; rfl

private lemma AffWreath_hasBaseSize {d t : ℕ} (hd3 : 3 ≤ d) (hodd : d % 2 = 1) (ht : 1 ≤ t) :
    HasBaseSize (AffWreath d t) (WSpace d t) (t + 1) := by
  classical
  constructor
  · -- Construct explicit base {0, x_0, ..., x_{t-1}} of cardinality t + 1!
    let x : Fin t → WSpace d t := fun j i => (Quotient.out i).1 j
    have hx_ne0 : ∀ j : Fin t, x j ≠ 0 := by
      have hge2 := card_RegOrbit_one_ge_two hd3 hodd
      obtain ⟨o1⟩ : Nonempty (RegOrbit d 1) := Fintype.card_pos_iff.mp (by omega)
      let v1 : Vq d := (Quotient.out o1).1 0
      have hv1_ne0 : v1 ≠ 0 := by
        intro hv0
        have h1 : ∀ h : Hq d, h = 1 := fun h =>
          (Quotient.out o1).2 h (fun k => by rw [Fin.eq_zero k]; simp [v1, hv0])
        have hHq_card : 1 < Fintype.card (Hq d) := by
          rw [Hq_card (by omega)]
          have : 27 ≤ 3 ^ d := calc 27 = 3 ^ 3 := by decide
            _ ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd3
          have : 13 ≤ (3 ^ d - 1) / 2 := by omega
          nlinarith
        have : Fintype.card (Hq d) ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [h1 a, h1 b])
        omega
      intro j hj0
      let τ : RegTuple d t := ⟨fun k => if k = j then v1 else 0, fun h hh =>
        (Quotient.out o1).2 h (fun k => by rw [Fin.eq_zero k]; simpa using hh j)⟩
      let i0 : RegOrbit d t := Quotient.mk _ τ
      have hrel := Quotient.exact (Quotient.out_eq i0)
      rcases hrel with ⟨h, hh⟩
      have hxj : x j i0 = 0 := congrFun hj0 i0
      have h1 : h • τ.1 j = (Quotient.out i0).1 j := congrFun (congrArg Subtype.val hh) j
      have h2 : h • v1 = 0 := by simpa [τ, x, hxj] using h1
      have h3 : v1 = 0 := by
        have := congrArg (fun u : Vq d => h⁻¹ • u) h2; simpa using this
      exact hv1_ne0 h3
    have hx_inj : Function.Injective x := by
      have hge2 := card_RegOrbit_one_ge_two hd3 hodd
      obtain ⟨o1⟩ : Nonempty (RegOrbit d 1) := Fintype.card_pos_iff.mp (by omega)
      let v1 : Vq d := (Quotient.out o1).1 0
      have hv1_ne0 : v1 ≠ 0 := by
        intro hv0
        have h1 : ∀ h : Hq d, h = 1 := fun h =>
          (Quotient.out o1).2 h (fun k => by rw [Fin.eq_zero k]; simp [v1, hv0])
        have hHq_card : 1 < Fintype.card (Hq d) := by
          rw [Hq_card (by omega)]
          have : 27 ≤ 3 ^ d := calc 27 = 3 ^ 3 := by decide
            _ ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd3
          have : 13 ≤ (3 ^ d - 1) / 2 := by omega
          nlinarith
        have : Fintype.card (Hq d) ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [h1 a, h1 b])
        omega
      intro j₁ j₂ heq
      by_contra hne
      let τ : RegTuple d t := ⟨fun k => if k = j₁ then v1 else 0, fun h hh =>
        (Quotient.out o1).2 h (fun k => by rw [Fin.eq_zero k]; simpa using hh j₁)⟩
      let i0 : RegOrbit d t := Quotient.mk _ τ
      have hrel := Quotient.exact (Quotient.out_eq i0)
      rcases hrel with ⟨h, hh⟩
      have h1 : h • τ.1 j₁ = (Quotient.out i0).1 j₁ := congrFun (congrArg Subtype.val hh) j₁
      have h2 : h • τ.1 j₂ = (Quotient.out i0).1 j₂ := congrFun (congrArg Subtype.val hh) j₂
      have h3 : (Quotient.out i0).1 j₁ = (Quotient.out i0).1 j₂ := congrFun heq i0
      have h4 : h • v1 = 0 := by
        calc h • v1 = (Quotient.out i0).1 j₁ := by simpa [τ] using h1
          _ = (Quotient.out i0).1 j₂ := h3
          _ = h • τ.1 j₂ := h2.symm
          _ = 0 := by simp [τ, Ne.symm hne]
      have h5 : v1 = 0 := by
        have := congrArg (fun u : Vq d => h⁻¹ • u) h4; simpa using this
      exact hv1_ne0 h5
    let S : Finset (WSpace d t) := insert 0 (Finset.univ.image x)
    have h0_not : (0 : WSpace d t) ∉ Finset.univ.image x := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j hj; exact hx_ne0 j hj
    refine ⟨S, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ hx_inj, Finset.card_fin]
    · intro g hg
      have hcols := (AffWreath_base_iff_cols x).mpr ⟨fun i => (Quotient.out i).2, fun i₁ i₂ h hh => by
        rw [← Quotient.out_eq i₁, ← Quotient.out_eq i₂]
        exact Quotient.sound ⟨h⁻¹, by
          apply Subtype.ext; funext j
          have := congrArg (fun u : Vq d => h⁻¹ • u) (hh j)
          rw [inv_smul_smul] at this
          exact this.symm⟩⟩
      exact hcols g (hg 0 (Finset.mem_insert_self _ _))
        (fun j => hg (x j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_univ j))))
  · -- Lower bound: every base S has cardinality ≥ t + 1!
    intro S hS
    by_contra hlt
    push Not at hlt
    by_cases hS0 : S.card = 0
    · rw [Finset.card_eq_zero] at hS0; subst hS0
      have h1 : (⟨0, ⟨fun _ => 1, 1⟩⟩ : AffWreath d t) = 1 := rfl
      have hcard_W : 1 < Fintype.card (WSpace d t) := by
        rw [Fintype.card_fun, Vq_card (by omega)]
        have hr_pos : 1 ≤ Fintype.card (RegOrbit d t) := by have := card_RegOrbit_ge_succ hd3 hodd t ht; omega
        have hq : 27 ≤ 3 ^ d := calc 27 = 3 ^ 3 := by decide
          _ ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd3
        have h2 : 2 ≤ 2 ^ (3 ^ d - 1) := Nat.le_self_pow (by omega) 2
        calc 1 < 2 := by decide
          _ ≤ 2 ^ (3 ^ d - 1) := h2
          _ ≤ (2 ^ (3 ^ d - 1)) ^ Fintype.card (RegOrbit d t) := Nat.le_self_pow (by omega) _
      obtain ⟨w₀, hw₀ne⟩ : ∃ w₀ : WSpace d t, w₀ ≠ 0 := by
        by_contra hall; push Not at hall
        have : Fintype.card (WSpace d t) ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [hall a, hall b])
        omega
      have htriv : (⟨w₀, 1⟩ : AffWreath d t) = 1 := hS ⟨w₀, 1⟩ (fun _ hx => (Finset.notMem_empty _ hx).elim)
      exact hw₀ne (congrArg AffWreath.v htriv)
    · -- Pick x₀ ∈ S, translate S by -x₀ to S' containing 0
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
      let S' : Finset (WSpace d t) := S.image (fun w => w - x₀)
      have hS'_base : IsBase (AffWreath d t) (WSpace d t) S' := by
        intro g hg
        let g' : AffWreath d t := ⟨x₀, 1⟩ * g * ⟨x₀, 1⟩⁻¹
        have hg' : g' = 1 := hS g' (fun w hw => by
          have hw' : w - x₀ ∈ S' := Finset.mem_image_of_mem _ hw
          have h1 := hg (w - x₀) hw'
          have h2 : (⟨x₀, 1⟩⁻¹ : AffWreath d t) • w = w - x₀ := by
            change (-(1⁻¹ • x₀)) + 1⁻¹ • w = w - x₀; simp [sub_eq_neg_add]
          calc g' • w = (⟨x₀, 1⟩ : AffWreath d t) • (g • ((⟨x₀, 1⟩⁻¹ : AffWreath d t) • w)) := by
                simp only [g', mul_smul]
            _ = (⟨x₀, 1⟩ : AffWreath d t) • (w - x₀) := by rw [h2, h1]
            _ = w := by change x₀ + (1 : WreathTop d t) • (w - x₀) = w; simp)
        calc g = ⟨x₀, 1⟩⁻¹ * g' * ⟨x₀, 1⟩ := by dsimp only [g']; group
          _ = 1 := by rw [hg']; group
      have h0mem : (0 : WSpace d t) ∈ S' := Finset.mem_image.mpr ⟨x₀, hx₀, sub_self x₀⟩
      let S'' := S'.erase 0
      have hS''_card : S''.card < t := by
        have h1 : S'.card = S.card := Finset.card_image_of_injective _ (fun a b h => sub_left_inj.mp h)
        have h2 : S''.card = S'.card - 1 := Finset.card_erase_of_mem h0mem
        omega
      let k := S''.card
      let e : Fin k ≃ S'' := (Fintype.equivFinOfCardEq (Fintype.card_coe S'')).symm
      let y : Fin k → WSpace d t := fun j => (e j).1
      have hbase_y : ∀ g : AffWreath d t, g • (0 : WSpace d t) = 0 → (∀ j : Fin k, g • y j = y j) → g = 1 := by
        intro g h0 hy
        apply hS'_base g
        intro w hw
        by_cases hw0 : w = 0
        · rw [hw0]; exact h0
        · have hw'' : w ∈ S'' := Finset.mem_erase.mpr ⟨hw0, hw⟩
          have := hy (e.symm ⟨w, hw''⟩)
          simpa [y] using this
      rcases (AffWreath_base_iff_cols y).mp hbase_y with ⟨hreg, hdist⟩
      by_cases hk0 : k = 0
      · -- Two distinct coordinates i₁ ≠ i₂ exist since |RegOrbit d t| ≥ t + 1 ≥ 2
        have hge2 : 2 ≤ Fintype.card (RegOrbit d t) := by
          have := card_RegOrbit_ge_succ hd3 hodd t ht; omega
        obtain ⟨i₁, i₂, hne⟩ : ∃ i₁ i₂ : RegOrbit d t, i₁ ≠ i₂ := by
          by_contra hall; push Not at hall
          have : Fintype.card (RegOrbit d t) ≤ 1 := Fintype.card_le_one_iff.mpr hall
          omega
        exact hne (hdist i₁ i₂ 1 (fun j => (Fin.elim0 (hk0 ▸ j))))
      · -- Pigeonhole: map RegOrbit d t → RegOrbit d k is injective, contradicting |RegOrbit d k| < |RegOrbit d t|!
        let ψ : RegOrbit d t → RegOrbit d k := fun i =>
          Quotient.mk (MulAction.orbitRel (Hq d) (RegTuple d k)) ⟨fun j => y j i, hreg i⟩
        have hψ_inj : Function.Injective ψ := by
          intro i₁ i₂ heq
          rcases Quotient.exact heq with ⟨h, hh⟩
          exact hdist i₂ i₁ h (fun j => congrFun (congrArg Subtype.val hh) j) |>.symm
        have hle := Fintype.card_le_of_injective ψ hψ_inj
        have hlt_orb := card_RegOrbit_lt_of_lt hd3 hodd (by omega : 1 ≤ k) hS''_card
        omega

-- Obstruction: z = Function.update 0 i₀ u is nonadjacent to 0 and has NO common neighbour with 0!
private lemma AffWreath_obstruction {d t : ℕ} (hd3 : 3 ≤ d) (hodd : d % 2 = 1) (ht : 1 ≤ t) :
    ∃ z : WSpace d t, z ≠ 0 ∧ ¬ SaxlAdj (AffWreath d t) (WSpace d t) (t + 1) 0 z ∧
      ∀ w : WSpace d t, ¬ (SaxlAdj (AffWreath d t) (WSpace d t) (t + 1) 0 w ∧
        SaxlAdj (AffWreath d t) (WSpace d t) (t + 1) z w) := by
  classical
  have hd : d ≠ 0 := by omega
  have hr_ge : t + 1 ≤ Fintype.card (RegOrbit d t) := card_RegOrbit_ge_succ hd3 hodd t ht
  obtain ⟨i₀⟩ : Nonempty (RegOrbit d t) := Fintype.card_pos_iff.mp (by omega)
  -- Define u ∈ Vq d: u(0) = 0, u(ω) = 1 for ω ≠ 0 (sum = 3^d - 1 ≡ 0 mod 2!)
  let u : Vq d := ⟨fun ω => if ω = 0 then 0 else 1, by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : KF d))]
    simp only [↓reduceIte, zero_add]
    have hsum : ∑ ω ∈ Finset.univ.erase (0 : KF d), (if ω = 0 then (0 : ZMod 2) else 1) =
        ∑ _ω ∈ Finset.univ.erase (0 : KF d), (1 : ZMod 2) :=
      Finset.sum_congr rfl (fun ω hω => by simp [(Finset.mem_erase.mp hω).1])
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      KF_card d hd, nsmul_eq_mul, mul_one]
    have hodd3 := pow3_odd d
    have hge1 : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by decide)
    have h2 : 3 ^ d - 1 = 2 * ((3 ^ d - 1) / 2) := by omega
    rw [h2]; push_cast
    have : (2 : ZMod 2) = 0 := by decide
    rw [this, zero_mul]⟩
  have hu_ne0 : u ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : Vq d => v.1 1) h0
    have h1ne : (1 : KF d) ≠ 0 := one_ne_zero
    simp only [u, h1ne, ↓reduceIte] at h1
    exact (by decide : (1 : ZMod 2) ≠ 0) h1
  let z : WSpace d t := Function.update 0 i₀ u
  have hz_ne0 : z ≠ 0 := fun h0 => hu_ne0 (by simpa [z] using congrFun h0 i₀)
  -- Key invariant of neighbours of 0 in Saxl graph:
  -- For EVERY x with SaxlAdj 0 x and EVERY Hq-orbit O of Vq d,
  -- |{i | x i ∈ O}| = |{o : RegOrbit d t | (Quotient.out o).1 0 ∈ O}|!
  let hqOrb : Vq d → Quotient (MulAction.orbitRel (Hq d) (Vq d)) :=
    Quotient.mk (MulAction.orbitRel (Hq d) (Vq d))
  let firstOrb : RegOrbit d t → Quotient (MulAction.orbitRel (Hq d) (Vq d)) := fun o =>
    Quotient.liftOn o (fun τ => hqOrb (τ.1 ⟨0, ht⟩)) (by
      intro τ₁ τ₂ hrel
      rcases hrel with ⟨h, hh⟩
      apply Quotient.sound
      exact ⟨h, congrFun (congrArg Subtype.val hh) ⟨0, ht⟩⟩)
  have hcount_inv : ∀ x : WSpace d t, SaxlAdj (AffWreath d t) (WSpace d t) (t + 1) 0 x →
      ∀ c : Quotient (MulAction.orbitRel (Hq d) (Vq d)),
        (Finset.univ.filter (fun i : RegOrbit d t => hqOrb (x i) = c)).card =
        (Finset.univ.filter (fun o : RegOrbit d t => firstOrb o = c)).card := by
    intro x ⟨hxne, S, hScard, hSbase, h0S, hxS⟩ c
    let S' := (S.erase 0).erase x
    have hx_in_er : x ∈ S.erase 0 := Finset.mem_erase.mpr ⟨hxne.symm, hxS⟩
    have hS'_card : S'.card = t - 1 := by
      rw [Finset.card_erase_of_mem hx_in_er, Finset.card_erase_of_mem h0S, hScard]; omega
    let e' : Fin (t - 1) ≃ S' := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS'_card])).symm
    let y : Fin t → WSpace d t := fun j =>
      if hj : j.val = 0 then x else (e' ⟨j.val - 1, by omega⟩).1
    have hy0 : y ⟨0, ht⟩ = x := by simp [y]
    have hbase_y : ∀ g : AffWreath d t, g • (0 : WSpace d t) = 0 → (∀ j : Fin t, g • y j = y j) → g = 1 := by
      intro g h0 hy
      apply hSbase g
      intro w hw
      by_cases hw0 : w = 0
      · rw [hw0]; exact h0
      · by_cases hwx : w = x
        · rw [hwx, ← hy0]; exact hy ⟨0, ht⟩
        · have hw' : w ∈ S' := Finset.mem_erase.mpr ⟨hwx, Finset.mem_erase.mpr ⟨hw0, hw⟩⟩
          let idx := e'.symm ⟨w, hw'⟩
          have hj : y ⟨idx.val + 1, by omega⟩ = w := by
            dsimp only [y, idx]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
              Nat.add_sub_cancel, Fin.eta, Equiv.apply_symm_apply]
          rw [← hj]; exact hy ⟨idx.val + 1, by omega⟩
    rcases (AffWreath_base_iff_cols y).mp hbase_y with ⟨hreg, hdist⟩
    let ψ : RegOrbit d t → RegOrbit d t := fun i =>
      Quotient.mk (MulAction.orbitRel (Hq d) (RegTuple d t)) ⟨fun j => y j i, hreg i⟩
    have hψ_inj : Function.Injective ψ := by
      intro i₁ i₂ heq
      rcases Quotient.exact heq with ⟨h, hh⟩
      exact (hdist i₂ i₁ h (fun j => congrFun (congrArg Subtype.val hh) j)).symm
    have hψ_bij : Function.Bijective ψ := Finite.injective_iff_bijective.mp hψ_inj
    have hfirst : ∀ i : RegOrbit d t, firstOrb (ψ i) = hqOrb (x i) := by
      intro i; change hqOrb (y ⟨0, ht⟩ i) = hqOrb (x i); rw [hy0]
    refine Finset.card_bij (fun i _ => ψ i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, by rw [hfirst, hi.2]⟩
    · intro i₁ _ i₂ _ h; exact hψ_inj h
    · intro o ho
      rw [Finset.mem_filter] at ho
      rcases hψ_bij.2 o with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hfirst, ho.2]⟩, rfl⟩
  -- 1. Prove ¬ SaxlAdj 0 z!
  have hz_not_adj : ¬ SaxlAdj (AffWreath d t) (WSpace d t) (t + 1) 0 z := by
    intro hadj
    -- If z is adjacent to 0, then EVERY x adjacent to 0 has the same number of 0-coordinates as z, namely r - 1!
    have hz_zeros : (Finset.univ.filter (fun i : RegOrbit d t => hqOrb (z i) = hqOrb 0)).card =
        Fintype.card (RegOrbit d t) - 1 := by
      have hset : Finset.univ.filter (fun i : RegOrbit d t => hqOrb (z i) = hqOrb 0) = Finset.univ.erase i₀ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · intro heq hi
          rw [hi] at heq
          rcases Quotient.exact heq with ⟨h, hh⟩
          have : z i₀ = 0 := by simpa using hh.symm
          exact hu_ne0 (by simpa [z] using this)
        · intro hi; simp [z, hi]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hcz := hcount_inv z hadj (hqOrb 0)
    rcases hadj with ⟨_, S, hScard, hSbase, h0S, _⟩
    let S' := S.erase 0
    have hS'_card : S'.card = t := by rw [Finset.card_erase_of_mem h0S, hScard]; omega
    let e' : Fin t ≃ S' := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS'_card])).symm
    let y : Fin t → WSpace d t := fun j => (e' j).1
    have hy_adj : ∀ j : Fin t, SaxlAdj (AffWreath d t) (WSpace d t) (t + 1) 0 (y j) := by
      intro j
      have hmem := (e' j).2
      rw [Finset.mem_erase] at hmem
      exact ⟨hmem.1.symm, S, hScard, hSbase, h0S, hmem.2⟩
    have hy_supp : ∀ j : Fin t, (Finset.univ.filter (fun i : RegOrbit d t => y j i ≠ 0)).card ≤ 1 := by
      intro j
      have hcy := hcount_inv (y j) (hy_adj j) (hqOrb 0)
      have heq0 : (Finset.univ.filter (fun i : RegOrbit d t => y j i = 0)).card =
          (Finset.univ.filter (fun i : RegOrbit d t => hqOrb (y j i) = hqOrb 0)).card := by
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; rw [h]
        · intro h; rcases Quotient.exact h with ⟨g, hg⟩
          simpa using hg.symm
      have hdisj : Disjoint (Finset.univ.filter (fun i : RegOrbit d t => y j i = 0))
          (Finset.univ.filter (fun i : RegOrbit d t => y j i ≠ 0)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      have hunion : Finset.univ.filter (fun i : RegOrbit d t => y j i = 0) ∪
          Finset.univ.filter (fun i : RegOrbit d t => y j i ≠ 0) = Finset.univ := by
        ext i; simp [em]
      have htot : (Finset.univ.filter (fun i : RegOrbit d t => y j i = 0)).card +
          (Finset.univ.filter (fun i : RegOrbit d t => y j i ≠ 0)).card = Fintype.card (RegOrbit d t) := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      rw [heq0, hcy, ← hcz, hz_zeros] at htot
      omega
    -- Union of supports of y j has size ≤ t < |RegOrbit d t|, so some column i* is all zero!
    let supp : Finset (RegOrbit d t) :=
      Finset.univ.biUnion (fun j : Fin t => Finset.univ.filter (fun i : RegOrbit d t => y j i ≠ 0))
    have hsupp_le : supp.card ≤ t := by
      calc supp.card ≤ ∑ j : Fin t, (Finset.univ.filter (fun i : RegOrbit d t => y j i ≠ 0)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin t, 1 := Finset.sum_le_sum (fun j _ => hy_supp j)
        _ = t := by simp
    have hex_zero_col : ∃ i : RegOrbit d t, i ∉ supp := by
      by_contra hall; push Not at hall
      have : Fintype.card (RegOrbit d t) ≤ supp.card := by
        rw [← Finset.card_univ]; exact Finset.card_le_card (fun i _ => hall i)
      omega
    rcases hex_zero_col with ⟨i_star, hi_star⟩
    have hall_zero : ∀ j : Fin t, y j i_star = 0 := by
      intro j; by_contra hne
      apply hi_star; rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    -- Column i_star is all zero, contradicting hreg from AffWreath_base_iff_cols!
    have hbase_y : ∀ g : AffWreath d t, g • (0 : WSpace d t) = 0 → (∀ j : Fin t, g • y j = y j) → g = 1 := by
      intro g h0 hy
      apply hSbase g; intro w hw
      by_cases hw0 : w = 0
      · rw [hw0]; exact h0
      · have hw' : w ∈ S' := Finset.mem_erase.mpr ⟨hw0, hw⟩
        simpa [y] using hy (e'.symm ⟨w, hw'⟩)
    have hreg := ((AffWreath_base_iff_cols y).mp hbase_y).1 i_star
    have htriv : ∀ h : Hq d, h = 1 := fun h => hreg h (fun j => by dsimp only; rw [hall_zero j, smul_zero])
    have hHq_card : 1 < Fintype.card (Hq d) := by
      rw [Hq_card hd]
      have : 27 ≤ 3 ^ d := calc 27 = 3 ^ 3 := by decide
        _ ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd3
      have : 13 ≤ (3 ^ d - 1) / 2 := by omega
      nlinarith
    have : Fintype.card (Hq d) ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [htriv a, htriv b])
    omega
  -- 2. Prove 0 and z have NO common neighbour!
  refine ⟨z, hz_ne0, hz_not_adj, ?_⟩
  intro x ⟨hadj0x, hadjzx⟩
  -- Translate hadjzx by +z (since z + z = 0) to get SaxlAdj 0 (x + z)!
  have hadj0xz : SaxlAdj (AffWreath d t) (WSpace d t) (t + 1) 0 (x + z) := by
    rcases hadjzx with ⟨hzx, S, hScard, hSbase, hzS, hxS⟩
    refine ⟨?_, S.image (fun w => w + z), ?_, ?_, ?_, ?_⟩
    · intro h0; apply hzx
      calc z = 0 + z := (zero_add z).symm
        _ = (x + z) + z := by rw [h0]
        _ = x := by rw [add_assoc, WSpace_add_self, add_zero]
    · rw [Finset.card_image_of_injective _ (fun a b h => add_right_cancel h), hScard]
    · intro g hg
      let g' : AffWreath d t := ⟨z, 1⟩ * g * ⟨z, 1⟩⁻¹
      have hg' : g' = 1 := hSbase g' (fun w hw => by
        have h1 := hg (w + z) (Finset.mem_image_of_mem _ hw)
        have h2 : (⟨z, 1⟩⁻¹ : AffWreath d t) • w = w + z := by
          change (-(1⁻¹ • z)) + 1⁻¹ • w = w + z
          rw [inv_one, one_smul, one_smul, WSpace_neg_eq, add_comm]
        calc g' • w = (⟨z, 1⟩ : AffWreath d t) • (g • ((⟨z, 1⟩⁻¹ : AffWreath d t) • w)) := by
              simp only [g', mul_smul]
          _ = (⟨z, 1⟩ : AffWreath d t) • (w + z) := by rw [h2, h1]
          _ = w := by change z + (1 : WreathTop d t) • (w + z) = w; rw [one_smul, add_comm w z, ← add_assoc, WSpace_add_self, zero_add])
      calc g = ⟨z, 1⟩⁻¹ * g' * ⟨z, 1⟩ := by dsimp only [g']; group
        _ = 1 := by rw [hg']; group
    · exact Finset.mem_image.mpr ⟨z, hzS, WSpace_add_self z⟩
    · exact Finset.mem_image.mpr ⟨x, hxS, rfl⟩
  -- Compare orbit-count of hqOrb (x i₀) in x and y := x + z!
  let y : WSpace d t := x + z
  have hy_eq_other : ∀ i : RegOrbit d t, i ≠ i₀ → y i = x i := fun i hi => by
    change x i + z i = x i; simp [z, hi]
  have hy_eq_i0 : y i₀ = x i₀ + u := by change x i₀ + z i₀ = x i₀ + u; simp [z]
  have hsame_orb : hqOrb (y i₀) = hqOrb (x i₀) := by
    let c := hqOrb (x i₀)
    have hcx := hcount_inv x hadj0x c
    have hcy := hcount_inv y hadj0xz c
    have hcard_eq : (Finset.univ.filter (fun i : RegOrbit d t => hqOrb (x i) = c)).card =
        (Finset.univ.filter (fun i : RegOrbit d t => hqOrb (y i) = c)).card := by rw [hcx, hcy]
    have hother_eq : (Finset.univ.erase i₀).filter (fun i : RegOrbit d t => hqOrb (x i) = c) =
        (Finset.univ.erase i₀).filter (fun i : RegOrbit d t => hqOrb (y i) = c) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor <;> rintro ⟨⟨hne, hu'⟩, heq⟩ <;> exact ⟨⟨hne, hu'⟩, by rwa [hy_eq_other i hne] at *⟩
    have hi0_in_x : i₀ ∈ Finset.univ.filter (fun i : RegOrbit d t => hqOrb (x i) = c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    by_contra hne_c
    have hi0_not_y : i₀ ∉ Finset.univ.filter (fun i : RegOrbit d t => hqOrb (y i) = c) := by
      simp [c, hne_c]
    have hx_split : (Finset.univ.filter (fun i : RegOrbit d t => hqOrb (x i) = c)).card =
        ((Finset.univ.erase i₀).filter (fun i : RegOrbit d t => hqOrb (x i) = c)).card + 1 := by
      rw [← Finset.card_erase_add_one hi0_in_x]
      congr 2; ext i; simp [and_comm]
    have hy_split : (Finset.univ.filter (fun i : RegOrbit d t => hqOrb (y i) = c)).card =
        ((Finset.univ.erase i₀).filter (fun i : RegOrbit d t => hqOrb (y i) = c)).card := by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · intro h; exact ⟨⟨fun hi => hne_c (by rw [hi] at h; exact h), trivial⟩, h⟩
      · rintro ⟨_, h⟩; exact h
    rw [hx_split, hy_split, hother_eq] at hcard_eq
    omega
  -- So ∃ h ∈ Hq d with h • (x i₀) = y i₀ = x i₀ + u, hence u = x i₀ + h • (x i₀)!
  rcases Quotient.exact hsame_orb with ⟨g, hg⟩
  have hg_u : u = x i₀ + g • (x i₀) := by
    have h3 : g • (x i₀) = x i₀ + u := by
      calc g • (x i₀) = y i₀ := hg
        _ = x i₀ + u := hy_eq_i0
    calc u = x i₀ + (x i₀ + u) := by rw [← add_assoc, Vq_add_self, zero_add]
      _ = x i₀ + g • (x i₀) := by rw [h3]
  -- Find a ⟨g⟩-orbit Λ ⊆ KF d avoiding 0!
  let Gg := Subgroup.zpowers g
  have hex_orb : ∃ ω₁ : KF d, (0 : KF d) ∉ MulAction.orbit Gg ω₁ := by
    -- If 0 were in EVERY ⟨g⟩-orbit, then KF d would be a single ⟨g⟩-orbit, so 3^d ∣ |Gg| ∣ |Hq d|?
    -- Better: we already know every element of Hq d has at least 2 orbits on KF d!
    -- Check directly: either g = 1 (pick ω₁ = 1), or g.a = 1 (g has order 3, orbit of 0 has size ≤ 3 < 27),
    -- or g.a ≠ 1 (unique fixed point x₀; if x₀ = 0 pick ω₁ = 1, if x₀ ≠ 0 pick ω₁ = x₀)!
    by_cases hga : g.a = 1
    · -- Orbit of 0 under g = ⟨1, b⟩ is contained in {0, b, 2b}, size ≤ 3 < 27!
      have hcard : 4 ≤ Fintype.card (KF d) := by
        rw [KF_card d hd]
        calc 4 ≤ 3 ^ 3 := by decide
          _ ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd3
      have hex : ∃ ω₁ : KF d, ω₁ ∉ ({0, g.b, g.b + g.b} : Finset (KF d)) := by
        by_contra hall; push Not at hall
        have hle : Fintype.card (KF d) ≤ ({0, g.b, g.b + g.b} : Finset (KF d)).card := by
          rw [← Finset.card_univ]; exact Finset.card_le_card (fun ω _ => hall ω)
        have hle3 : ({0, g.b, g.b + g.b} : Finset (KF d)).card ≤ 3 := by
          exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
        omega
      rcases hex with ⟨ω₁, hω₁⟩
      refine ⟨ω₁, fun hmem => hω₁ ?_⟩
      rcases hmem with ⟨⟨k, hk⟩, hkw⟩
      rcases Subgroup.mem_zpowers_iff.mp hk with ⟨n, rfl⟩
      have hpow_g : ∀ m : ℤ, ∀ x : KF d, (g ^ m) • x = x + (m : KF d) * g.b := by
        intro m
        have hgn : ∀ r : ℕ, ∀ x : KF d, (g ^ r) • x = x + (r : KF d) * g.b := by
          intro r; induction r with
          | zero => intro x; simp
          | succ s ih =>
            intro x; rw [pow_succ', mul_smul, ih, Hq_smul_def, hga]
            simp only [OneMemClass.coe_one, Units.val_one, one_mul, Nat.cast_succ]; ring
        have hg_inv : ∀ x : KF d, g⁻¹ • x = x - g.b := by
          intro x; rw [Hq_smul_def]
          have h1 : (g⁻¹.a.val : KF d) = 1 := by
            have : g⁻¹.a = 1 := by change g.a⁻¹ = 1; rw [hga, inv_one]
            simp [this]
          have h2 : g⁻¹.b = -g.b := by
            change -((g.a⁻¹.val : KF d) * g.b) = -g.b; rw [hga]; simp
          rw [h1, h2]; ring
        rcases Int.eq_nat_or_neg m with ⟨r, rfl | rfl⟩
        · intro x; simpa using hgn r x
        · induction r with
          | zero => intro x; simp
          | succ s ih =>
            intro x
            rw [show -((s + 1 : ℕ) : ℤ) = -1 + -(s : ℤ) by omega, zpow_add, mul_smul, ih,
              zpow_neg_one, hg_inv]
            push_cast; ring
      have h0eq : ω₁ = -((n : KF d) * g.b) := by
        have h1 : (g ^ n) • ω₁ = 0 := hkw
        rw [hpow_g n ω₁] at h1
        linear_combination h1
      have h3char : (3 : KF d) = 0 := CharP.cast_eq_zero (KF d) 3
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      have hncast : (n : KF d) = ((n % 3 : ℤ) : KF d) := by
        have hdiv := Int.emod_add_mul_ediv n 3
        have h' : (n : KF d) = (((n % 3 : ℤ) + 3 * (n / 3) : ℤ) : KF d) :=
          congrArg (Int.cast : ℤ → KF d) hdiv.symm
        push_cast at h'
        rw [h', h3char, zero_mul, add_zero]
      rw [h0eq, hncast]
      rcases hmod with hm | hm | hm
      · rw [hm]; simp
      · rw [hm]; push_cast; rw [one_mul]
        have heq : -g.b = g.b + g.b := by linear_combination -g.b * h3char
        rw [heq]; simp
      · rw [hm]; push_cast
        have heq : -((2 : KF d) * g.b) = g.b := by linear_combination -g.b * h3char
        rw [heq]; simp
    · -- g.a ≠ 1: unique fixed point x₀ = g.b * (1 - g.a)⁻¹
      have ha_ne1 : (g.a.val : KF d) ≠ 1 := fun h1 => hga (Subtype.ext (Units.ext h1))
      have h1sub : (1 : KF d) - (g.a.val : KF d) ≠ 0 := sub_ne_zero.mpr ha_ne1.symm
      let x₀ : KF d := g.b * (1 - (g.a.val : KF d))⁻¹
      have hfix_x0 : g • x₀ = x₀ := by
        rw [Hq_smul_def]; dsimp only [x₀]
        have : (g.a.val : KF d) * (g.b * (1 - (g.a.val : KF d))⁻¹) + g.b =
            g.b * ((g.a.val : KF d) + (1 - (g.a.val : KF d))) * (1 - (g.a.val : KF d))⁻¹ := by
          field_simp [h1sub]
        rw [this]; ring
      have hpow_fix_z : ∀ n : ℤ, (g ^ n) • x₀ = x₀ := by
        intro n
        rcases Int.eq_nat_or_neg n with ⟨r, rfl | rfl⟩
        · induction r with
          | zero => simp
          | succ s ih => rw [zpow_natCast, pow_succ', mul_smul, ← zpow_natCast, ih, hfix_x0]
        · have hinv : g⁻¹ • x₀ = x₀ := by
            have := congrArg (fun v : KF d => g⁻¹ • v) hfix_x0; simpa using this.symm
          induction r with
          | zero => simp
          | succ s ih =>
            rw [show -((s + 1 : ℕ) : ℤ) = -1 + -(s : ℤ) by omega, zpow_add, mul_smul, ih, zpow_neg_one, hinv]
      have hpow_fix : ∀ k : Gg, k • x₀ = x₀ := by
        rintro ⟨k, hk⟩
        rcases Subgroup.mem_zpowers_iff.mp hk with ⟨n, rfl⟩
        exact hpow_fix_z n
      by_cases hx0 : x₀ = 0
      · refine ⟨1, fun hmem => ?_⟩
        rcases hmem with ⟨k, hk⟩
        change k • (1 : KF d) = 0 at hk
        have h1 : k • (1 : KF d) = k • x₀ := by rw [hk, hpow_fix k, hx0]
        exact one_ne_zero (hx0 ▸ MulAction.injective k h1)
      · refine ⟨x₀, fun hmem => ?_⟩
        rcases hmem with ⟨k, hk⟩
        change k • x₀ = 0 at hk
        rw [hpow_fix k] at hk; exact hx0 hk
  rcases hex_orb with ⟨ω₁, h0_not_in⟩
  let Λ : Finset (KF d) := Finset.univ.filter (fun ω => ω ∈ MulAction.orbit Gg ω₁)
  -- |Λ| divides |Gg| divides |Hq d|, which is ODD!
  have hΛ_odd : Λ.card % 2 = 1 := by
    have hcard_Λ : Λ.card = Fintype.card (MulAction.orbit Gg ω₁) := by
      rw [← Fintype.card_subtype]
    have hdvd1 : Fintype.card (MulAction.orbit Gg ω₁) ∣ Fintype.card Gg := by
      have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Gg ω₁
      exact Dvd.intro _ hmul
    have hdvd2 : Fintype.card Gg ∣ Fintype.card (Hq d) := by
      simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card Gg
    have hdvd : Λ.card ∣ Fintype.card (Hq d) := by rw [hcard_Λ]; exact dvd_trans hdvd1 hdvd2
    have hodd_Hq := Hq_card_odd hd hodd
    rcases hdvd with ⟨m, hm⟩
    by_contra heven
    have h0 : Λ.card % 2 = 0 := by omega
    have hprod : (Λ.card * m) % 2 = 0 := by rw [Nat.mul_mod, h0, zero_mul, Nat.zero_mod]
    rw [← hm] at hprod; omega
  -- Sum u = x i₀ + g • (x i₀) over ω ∈ Λ in ZMod 2!
  have hsum_u : ∑ ω ∈ Λ, u.1 ω = 1 := by
    have h1 : ∑ ω ∈ Λ, u.1 ω = ∑ _ω ∈ Λ, (1 : ZMod 2) := by
      refine Finset.sum_congr rfl (fun ω hω => ?_)
      have hne0 : ω ≠ 0 := by
        intro h0; subst h0; exact h0_not_in (Finset.mem_filter.mp hω).2
      simp [u, hne0]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : Λ.card = 2 * (Λ.card / 2) + 1 := by omega
    rw [h2]; push_cast
    have : (2 : ZMod 2) = 0 := by decide
    rw [this, zero_mul, zero_add]
  have hsum_rhs : ∑ ω ∈ Λ, (x i₀ + g • (x i₀)).1 ω = 0 := by
    have hsplit : ∑ ω ∈ Λ, (x i₀ + g • (x i₀)).1 ω =
        (∑ ω ∈ Λ, (x i₀).1 ω) + (∑ ω ∈ Λ, (x i₀).1 (g⁻¹ • ω)) := by
      rw [← Finset.sum_add_distrib]; rfl
    rw [hsplit]
    have hbij : ∑ ω ∈ Λ, (x i₀).1 (g⁻¹ • ω) = ∑ ω ∈ Λ, (x i₀).1 ω := by
      refine Finset.sum_bij (fun ω _ => g⁻¹ • ω) ?_ ?_ ?_ ?_
      · intro ω hω
        rw [Finset.mem_filter] at hω ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hω.2 with ⟨⟨k, hk⟩, rfl⟩
        exact ⟨⟨g⁻¹ * k, Gg.mul_mem (Gg.inv_mem (Subgroup.mem_zpowers g)) hk⟩, by
          change (g⁻¹ * k) • ω₁ = g⁻¹ • (k • ω₁); rw [mul_smul]⟩
      · intro ω₁' _ ω₂' _ heq; exact MulAction.injective g⁻¹ heq
      · intro ω hω
        refine ⟨g • ω, ?_, by simp⟩
        rw [Finset.mem_filter] at hω ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hω.2 with ⟨⟨k, hk⟩, rfl⟩
        exact ⟨⟨g * k, Gg.mul_mem (Subgroup.mem_zpowers g) hk⟩, by
          change (g * k) • ω₁ = g • (k • ω₁); rw [mul_smul]⟩
      · intro _ _; rfl
    rw [hbij]
    have : ∀ c : ZMod 2, c + c = 0 := by decide
    exact this _
  rw [hg_u] at hsum_u
  rw [hsum_rhs] at hsum_u
  exact (by decide : (0 : ZMod 2) ≠ 1) hsum_u

end FieldSetup

/-! ## Section 6: Main Theorem Proof -/

private theorem main_proof :
    ∀ B : ℕ, 2 ≤ B → ∀ N : ℕ,
      ∃ (Ω : Type) (_ : Fintype Ω) (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulAction G Ω),
        N ≤ Fintype.card Ω ∧
        IsFaithfulAction G Ω ∧
        IsPrimitiveAction G Ω ∧
        HasBaseSize G Ω B ∧
        ∃ x y : Ω, x ≠ y ∧ ¬ SaxlAdj G Ω B x y ∧
          ∀ z : Ω, ¬ (SaxlAdj G Ω B x z ∧ SaxlAdj G Ω B y z) := by
  intro B hB N
  let t : ℕ := B - 1
  have ht : 1 ≤ t := by omega
  have hBt : t + 1 = B := by omega
  let d : ℕ := 2 * N + 3
  have hd3 : 3 ≤ d := by omega
  have hodd : d % 2 = 1 := by omega
  have hd : d ≠ 0 := by omega
  refine ⟨WSpace d t, inferInstance, AffWreath d t, inferInstance, inferInstance, inferInstance,
    ?_, AffWreath_faithful hd3, AffWreath_primitive hd3 hodd ht, ?_, ?_⟩
  · -- Cardinality bound: N ≤ |WSpace d t| = (2^(3^d - 1)) ^ |RegOrbit d t|
    rw [Fintype.card_fun, Vq_card hd]
    have hr1 : 1 ≤ Fintype.card (RegOrbit d t) := by
      have := card_RegOrbit_ge_succ hd3 hodd t ht; omega
    have hpow3 : N + 1 < 3 ^ d := by
      calc N + 1 ≤ 2 * N + 3 := by omega
        _ = d := rfl
        _ < 3 ^ d := Nat.lt_pow_self (a := 3) (n := d) (by decide)
    have hle2 : N ≤ 2 ^ (3 ^ d - 1) := le_of_lt (calc N ≤ 3 ^ d - 1 := by omega
        _ < 2 ^ (3 ^ d - 1) := Nat.lt_two_pow_self)
    exact le_trans hle2 (Nat.le_self_pow (by omega) _)
  · rw [← hBt]; exact AffWreath_hasBaseSize hd3 hodd ht
  · rcases AffWreath_obstruction hd3 hodd ht with ⟨z, hzne, hnotadj, hno_cn⟩
    rw [← hBt]
    exact ⟨0, z, hzne.symm, hnotadj, hno_cn⟩

end OMA.P_arxiv_2609_01367

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_01367.main :=
  OMA.P_arxiv_2609_01367.main_proof

