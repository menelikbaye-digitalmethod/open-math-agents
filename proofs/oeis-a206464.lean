import OMAStatements.S_oeis_a206464

namespace FactorialString
open OMA.S_oeis_a206464

def good (n bound : ℕ) (d : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, i.val = 0 → d i ≤ bound) ∧
  (∀ i : Fin n, d i ≤ n - i.val) ∧
  ∀ i j : Fin n, j.val = i.val+1 → d j ≤ d i + 1

instance (n bound : ℕ) (d : Fin n → ℕ) : Decidable (good n bound d) := by
  unfold good
  infer_instance

def digits (n bound : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (n+1)).filter (good n bound)

theorem mem_digits {n b : ℕ} {d : Fin n → ℕ} : d ∈ digits n b ↔ good n b d := by
  simp only [digits,Finset.mem_filter,and_iff_right_iff_imp]
  intro h
  apply Fintype.mem_piFinset.mpr
  intro i
  have := h.2.1 i
  simp
  omega

theorem a_eq (n : ℕ) : a n = (digits n 0).card := by
  unfold a digits good
  simp

theorem good_cons {n b z : ℕ} {d : Fin n → ℕ} :
    good (n+1) b (Fin.cons z d) ↔ z ≤ min (n+1) b ∧ good n (z+1) d := by
  constructor
  · rintro ⟨hf,hb,ha⟩
    refine ⟨le_min ?_ ?_, ?_, ?_, ?_⟩
    · simpa using hb 0
    · simpa using hf 0 rfl
    · intro i hi
      simpa using ha 0 i.succ (by simp [hi])
    · intro i
      simpa using hb i.succ
    · intro i j hj
      simpa using ha i.succ j.succ (by simpa using congrArg Nat.succ hj)
  · rintro ⟨hz,hf,hb,ha⟩
    obtain ⟨hzn,hzb⟩ := le_min_iff.mp hz
    refine ⟨?_,?_,?_⟩
    · intro i hi
      have he : i = 0 := Fin.ext hi
      simpa [he] using hzb
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hzn
      · simpa using hb j
    · intro i j
      refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) j
      · simp
      · intro h; simpa using hf v (by simpa using h)
      · simp
      · intro h; simpa using ha u v (by simpa using h)

def split (n b : ℕ) : (digits (n+1) b) ≃ Σ z : Fin (min (n+1) b + 1), digits n (z.val+1) where
  toFun D := by
    let d := D.val
    have h := mem_digits.mp D.property
    have he : Fin.cons (d 0) (Fin.tail d) = d := Fin.cons_self_tail d
    have hp := good_cons.mp (by rw [he]; exact h : good (n+1) b (Fin.cons (d 0) (Fin.tail d)))
    exact ⟨⟨d 0,by omega⟩,⟨Fin.tail d,mem_digits.mpr hp.2⟩⟩
  invFun p := ⟨Fin.cons p.1.val p.2.val,mem_digits.mpr (good_cons.mpr
    ⟨by have := p.1.isLt; omega,mem_digits.mp p.2.property⟩)⟩
  left_inv D := Subtype.ext (Fin.cons_self_tail D.val)
  right_inv p := by
    obtain ⟨z,d⟩ := p
    apply Sigma.ext (by rfl)
    rfl

theorem card_step (n b : ℕ) : (digits (n+1) b).card =
    ∑ j ∈ Finset.range (min (n+1) b + 1), (digits n (j+1)).card := by
  have he := Fintype.card_congr (split n b)
  rw [← Fin.sum_univ_eq_sum_range]
  simpa [Fintype.card_sigma] using he

def B (i l : ℕ) : ℤ := (digits i (l+1)).card
def A (i : ℕ) : ℤ := a i

theorem B_zero (i : ℕ) : B i 0 = A (i+1) := by
  simp [B,A,a_eq,card_step]

theorem B_step (i l : ℕ) :
    B (i+1) l = ∑ j ∈ Finset.range (min (i+1) (l+1) + 1), B i j := by
  simp [B,card_step]

theorem B_empty (l : ℕ) : B 0 l = 1 := by
  have : digits 0 (l+1) = {Fin.elim0} := by
    ext d
    simp [mem_digits,good,Subsingleton.elim d Fin.elim0]
  simp [B,this]

theorem B_one (i : ℕ) : B i 1 = A (i+2) - A (i+1) := by
  have he := B_step i 0
  rw [B_zero, min_eq_right (by omega)] at he
  change A (i+2) = ∑ j ∈ Finset.range 2, B i j at he
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at he
  rw [B_zero] at he
  exact eq_sub_of_add_eq' he.symm

theorem B_diff (i l : ℕ) (h : l + 2 ≤ i + 1) :
    B i (l+2) = B (i+1) (l+1) - B (i+1) l := by
  rw [B_step,B_step,min_eq_right h,min_eq_right (by omega)]
  simp [Finset.sum_range_succ]

theorem B_sat (i l : ℕ) (h : i ≤ l+1) : B i (l+1) = B i l := by
  cases i with
  | zero => simp [B_empty]
  | succ i => rw [B_step,B_step,min_eq_left (by omega),min_eq_left h]

end FactorialString

namespace FactorialString

def weight (l j : ℕ) : ℤ := (-1 : ℤ)^j * (Nat.choose (l+1-j) j : ℤ)

theorem weight_zero (l : ℕ) : weight l 0 = 1 := by simp [weight]

theorem weight_vanish (l j : ℕ) (h : l+1 < 2*j) : weight l j = 0 := by
  simp [weight,Nat.choose_eq_zero_of_lt (by omega : l+1-j < j)]

theorem weight_add (l j : ℕ) :
    weight (l+2) (j+1) = weight (l+1) (j+1) - weight l j := by
  by_cases hj : j ≤ l+1
  · have he : l+2+1-(j+1) = (l+1-j)+1 := by omega
    have he' : l+1+1-(j+1) = l+1-j := by omega
    simp only [weight,he,he',Nat.choose_succ_succ,Nat.cast_add,pow_succ]
    ring
  · rw [weight_vanish _ _ (by omega),weight_vanish _ _ (by omega),weight_vanish _ _ (by omega)]
    simp

def Q (f : ℕ → ℤ) (l n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n+1), weight l j * f (n-j)

theorem Q_split (f : ℕ → ℤ) (l n : ℕ) :
    Q f l (n+1) = f (n+1) + ∑ j ∈ Finset.range (n+1), weight l (j+1) * f (n-j) := by
  unfold Q
  rw [Finset.sum_range_succ']
  simp [weight_zero,add_comm]

theorem Q_step (f : ℕ → ℤ) (l n : ℕ) :
    Q f (l+2) (n+1) = Q f (l+1) (n+1) - Q f l n := by
  rw [Q_split,Q_split]
  simp only [weight_add,sub_mul, Finset.sum_sub_distrib,Q]
  abel

theorem Q_zero (f : ℕ → ℤ) (n : ℕ) : Q f 0 n = f n := by
  cases n with
  | zero => simp [Q,weight_zero]
  | succ n =>
    rw [Q_split]
    simp [fun j => weight_vanish 0 (j+1) (by omega)]

theorem Q_one (f : ℕ → ℤ) (n : ℕ) : Q f 1 (n+1) = f (n+1) - f n := by
  rw [Q_split,Finset.sum_range_succ']
  simp [weight]
  ring

theorem truncated {f : ℕ → ℤ} {n : ℕ} (hn : 0 < n) (hq : Q f (n/2+1) n = 0) :
    f n = ∑ k ∈ Finset.range (n/4+1), (-1 : ℤ)^k * (Nat.choose (n/2+1-k) (k+1) : ℤ) *
      f (n-1-k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Q_split] at hq
  let g (j : ℕ) := (-1 : ℤ)^j * (Nat.choose ((m+1)/2+1-j) (j+1) : ℤ) * f (m-j)
  have he (j : ℕ) : weight ((m+1)/2+1) (j+1)*f (m-j) = -(g j) := by
    have hd : (m+1)/2+1+1-(j+1) = (m+1)/2+1-j := by omega
    simp [g,weight,hd,pow_succ]
  simp only [he,Finset.sum_neg_distrib] at hq
  change f (m+1) = ∑ j ∈ Finset.range ((m+1)/4+1), g j
  have hs : ∑ j ∈ Finset.range ((m+1)/4+1), g j = ∑ j ∈ Finset.range (m+1), g j := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    have hh : (m+1)/4+1 ≤ j := by simpa using hj
    simp [g,Nat.choose_eq_zero_of_lt (by omega : (m+1)/2+1-j < j+1)]
  rw [hs]
  omega

end FactorialString

namespace FactorialString

theorem expansion (l : ℕ) : ∀ i, l ≤ i+1 → B i l = Q A l (i+l+1) := by
  induction l using Nat.twoStepInduction with
  | zero =>
    intro i _
    simp [B_zero,Q_zero]
  | one =>
    intro i _
    simpa [Q_one] using B_one i
  | more l h0 h1 =>
    intro i hi
    rw [B_diff _ _ hi,h1 (i+1) (by omega),h0 (i+1) (by omega)]
    convert (Q_step A l (i+l+2)).symm using 1 <;> congr 2 <;> omega

theorem boundary (n : ℕ) (hn : 2 ≤ n) : Q A (n/2+1) n = 0 := by
  let l := n/2-1
  let i := n-n/2-1
  have hal : n/2 = l+1 := by dsimp [l]; omega
  have he : n = (i+l+1)+1 := by dsimp [i,l]; omega
  have hi : i ≤ l+1 := by dsimp [i,l]; omega
  have hf : l+1 ≤ i+1 := by dsimp [i,l]; omega
  have hs := B_sat i l hi
  rw [expansion (l+1) i hf,expansion l i (by omega)] at hs
  rw [hal,he,Q_step]
  convert sub_eq_zero.mpr hs using 2
  congr 2

end FactorialString

open FactorialString OMA.S_oeis_a206464

theorem OMA.solution : type_of% @OMA.S_oeis_a206464.main := by
  intro n hn
  by_cases h : 2 ≤ n
  · exact truncated (f := A) hn (boundary n h)
  have he : n = 1 := by omega
  subst n
  decide
