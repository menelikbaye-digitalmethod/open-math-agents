import OMAStatements.S_oeis_a095149
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev

/-! # Staircase placements with distinct positive entries

A row of capacity c may contain any integer between zero and c.
Each positive entry can occur only once. Removing a row with a fixed
last entry is equivalent to forbidding that entry in the earlier rows.
-/

namespace Conjectures.Superprimorial
noncomputable section

structure Placement {ι : Type*} (cap : ι → ℕ) where
  val : ι → ℕ
  bounded : ∀ i, val i ≤ cap i
  unique : ∀ i j, val i ≠ 0 → val i = val j → i = j

theorem Placement.ext {ι : Type*} {cap : ι → ℕ} {a b : Placement cap}
    (h : a.val=b.val) : a=b := by
  cases a
  cases b
  cases h
  rfl

instance {ι : Type*} [Finite ι] (cap : ι → ℕ) : Finite (Placement cap) := by
  let f (v : Placement cap) (i : ι) : Fin (cap i+1) := ⟨v.val i,Nat.lt_succ_of_le (v.bounded i)⟩
  apply Finite.of_injective f
  intro a b h
  apply Placement.ext
  funext i
  exact congrArg Fin.val (congrFun h i)

abbrev Board (n : ℕ) := Placement (fun i : Fin (n+1) => i.val)
abbrev Exact (n k : ℕ) := {v : Board n // v.val (Fin.last n)=k}
abbrev Partial (n k : ℕ) := {v : Board n // v.val (Fin.last n)≤k}
abbrev Avoid (n k : ℕ) := {v : Board n // k≠0 → ∀ i, v.val i ≠ k}

def insertLast {n k : ℕ} (hk : k≤n+1) (v : Avoid n k) : Exact (n+1) k := by
  let w : Fin (n+2) → ℕ := Fin.snoc v.1.val k
  have wb : ∀ i, w i ≤ i.val := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [w] using hk
    · simpa [w] using v.1.bounded j
  have wu : ∀ i j, w i≠0 → w i=w j → i=j := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      intro j
      induction j using Fin.lastCases with
      | last => simp
      | cast j =>
        simp only [w,Fin.snoc_last,Fin.snoc_castSucc]
        intro hk h
        exact False.elim (v.2 hk j h.symm)
    | cast i =>
      intro j
      induction j using Fin.lastCases with
      | last =>
        simp only [w,Fin.snoc_last,Fin.snoc_castSucc]
        intro hi h
        exact False.elim (v.2 (h ▸ hi) i h)
      | cast j =>
        intro hi h
        apply congrArg Fin.castSucc
        apply v.1.unique i j
        · simpa [w] using hi
        · simpa [w] using h
  exact ⟨⟨w,wb,wu⟩,by simp [w]⟩

def removeLast {n k : ℕ} (v : Exact (n+1) k) : Avoid n k := by
  let b : Board n := ⟨fun i => v.1.val i.castSucc,fun i => v.1.bounded i.castSucc,
    fun i j hi h => Fin.castSucc_injective _ (v.1.unique _ _ hi h)⟩
  refine ⟨b,?_⟩
  intro hk i h
  have e := v.1.unique i.castSucc (Fin.last (n+1))
    (show v.1.val i.castSucc≠0 from fun hz => hk (h.symm.trans hz)) (h.trans v.2.symm)
  exact Fin.castSucc_ne_last i e

def removeEquiv {n k : ℕ} (hk : k≤n+1) : Exact (n+1) k ≃ Avoid n k where
  toFun := removeLast
  invFun := insertLast hk
  left_inv v := by
    apply Subtype.ext
    apply Placement.ext
    funext i
    induction i using Fin.lastCases with
    | last => simpa [insertLast,removeLast] using v.2.symm
    | cast i => simp [removeLast,insertLast] 
  right_inv v := by
    apply Subtype.ext
    apply Placement.ext
    funext i
    simp [removeLast,insertLast]

/-- Removing the forbidden value k+1 and closing the gap. -/
def down (k x : ℕ) := if x≤k then x else x-1
def up (k x : ℕ) := if x≤k then x else x+1

theorem down_up (k x : ℕ) : down k (up k x)=x := by
  unfold down up
  split_ifs <;> omega

theorem up_down (k x : ℕ) (hx : x≠k+1) : up k (down k x)=x := by
  unfold up down
  split_ifs <;> omega

def gapEquiv (n k : ℕ) : Avoid n (k+1) ≃ Placement (fun i : Fin (n+1) => down k i.val) := by
  let f (v : Avoid n (k+1)) : Placement (fun i : Fin (n+1) => down k i.val) :=
    ⟨fun i => down k (v.1.val i), by
      intro i
      have hi := v.1.bounded i
      unfold down
      split_ifs <;> omega, by
      intro i j hi h
      apply v.1.unique i j
      · intro hz
        simp [hz,down] at hi
      · have := congrArg (up k) h
        rwa [up_down _ _ (v.2 (by omega) i),up_down _ _ (v.2 (by omega) j)] at this⟩
  let g (v : Placement (fun i : Fin (n+1) => down k i.val)) : Avoid n (k+1) := by
    refine ⟨⟨fun i => up k (v.val i),?_,?_⟩,?_⟩
    · intro i
      have hi := v.bounded i
      unfold up down at *
      split_ifs at * <;> omega
    · intro i j hi h
      apply v.unique i j
      · intro hz
        simp [hz,up] at hi
      · simpa only [down_up] using congrArg (down k) h
    · intro _ i
      change up k (v.val i)≠k+1
      unfold up
      split_ifs <;> omega
  exact ⟨f,g,fun v => Subtype.ext (Placement.ext (funext fun i => up_down _ _ (v.2 (by omega) i))),
    fun v => Placement.ext (funext fun i => down_up _ _)⟩

end
end Conjectures.Superprimorial

/-! # Rotating the staircase after deleting an occupied row

Compressing the symbols above k+1 gives two rows of capacity k. Moving
the first one to the end produces the previous staircase with its last
entry bounded by k. This yields the Aitken triangle recurrence.
-/

namespace Conjectures.Superprimorial
noncomputable section

def cap (n k : ℕ) : Fin (n+1) → ℕ := Fin.lastCases k fun i => i.val

def capEquiv {n k : ℕ} (hk : k≤n) : Partial n k ≃ Placement (cap n k) := by
  let f (v : Partial n k) : Placement (cap n k) := ⟨v.1.val,by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [cap] using v.2
    · simpa [cap] using v.1.bounded j.castSucc,v.1.unique⟩
  let g (v : Placement (cap n k)) : Partial n k := by
    refine ⟨⟨v.val,?_,v.unique⟩,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact (by simpa [cap] using v.bounded (Fin.last n) : v.val (Fin.last n)≤k).trans hk
      · simpa [cap] using v.bounded j.castSucc
    · simpa [cap] using v.bounded (Fin.last n)
  exact ⟨f,g,fun _ => rfl,fun _ => rfl⟩

def reindex {ι κ : Type*} (c : ι → ℕ) (c' : κ → ℕ) (e : κ ≃ ι)
    (he : ∀ j, c (e j)=c' j) : Placement c ≃ Placement c' where
  toFun v := ⟨fun j => v.val (e j),fun j => (v.bounded _).trans_eq (he j),
    fun _ _ h h' => e.injective (v.unique _ _ h h')⟩
  invFun v := ⟨fun i => v.val (e.symm i),fun i => by simpa [← he] using v.bounded (e.symm i),
    fun _ _ h h' => e.symm.injective (v.unique _ _ h h')⟩
  left_inv v := by apply Placement.ext; funext i; simp
  right_inv v := by apply Placement.ext; funext i; simp

def rotation {n k : ℕ} (hk : k≤n) :
    Placement (fun i : Fin (n+1) => down k i.val) ≃ Placement (cap n k) := by
  let p : Fin (n+1) := ⟨k,by omega⟩
  let e := (finSuccEquiv' (Fin.last n)).trans (finSuccEquiv' p).symm
  apply reindex _ _ e
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [e,p,cap,down]
  · have hj : j.castSucc < Fin.last n := Fin.castSucc_lt_last j
    change down k (e j.castSucc).val=_
    simp only [e,Equiv.trans_apply,finSuccEquiv'_below hj,finSuccEquiv'_symm_some,
      cap,Fin.lastCases_castSucc]
    by_cases h : j.castSucc < p
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
      have : j.val<k := h
      simp [down,this.le]
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
      have : k≤j.val := le_of_not_gt h
      simp [down,show ¬j.val+1≤k by omega]

def fullEquiv (n : ℕ) : Partial n n ≃ Board n where
  toFun := Subtype.val
  invFun v := ⟨v,v.bounded (Fin.last n)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def avoidZeroEquiv (n : ℕ) : Avoid n 0 ≃ Board n where
  toFun := Subtype.val
  invFun v := ⟨v,fun h => (h rfl).elim⟩
  left_inv _ := rfl
  right_inv _ := rfl

def partialSplit (n k : ℕ) : Partial n (k+1) ≃ Partial n k ⊕ Exact n (k+1) where
  toFun v := if h : v.1.val (Fin.last n)≤k then .inl ⟨v.1,h⟩ else
    .inr ⟨v.1,by have := v.2; omega⟩
  invFun s := s.elim (fun v => ⟨v.1,v.2.trans (by omega)⟩) (fun v => ⟨v.1,v.2.le⟩)
  left_inv v := by by_cases h : v.1.val (Fin.last n)≤k <;> simp [h]
  right_inv s := by
    rcases s with v|v
    · simp [v.2]
    · simp [v.2]

def zeroPartial (n : ℕ) : Partial n 0 ≃ Exact n 0 where
  toFun v := ⟨v.1,Nat.eq_zero_of_le_zero v.2⟩
  invFun v := ⟨v.1,v.2.le⟩
  left_inv _ := rfl
  right_inv _ := rfl

def row (n k : ℕ) := Nat.card (Exact n k)
def total (n k : ℕ) := Nat.card (Partial n k)

theorem row_zero (n : ℕ) : row (n+1) 0=total n n :=
  Nat.card_congr (((removeEquiv (Nat.zero_le _)).trans (avoidZeroEquiv n)).trans (fullEquiv n).symm)

theorem row_succ {n k : ℕ} (hk : k≤n) : row (n+1) (k+1)=total n k :=
  Nat.card_congr ((((removeEquiv (Nat.succ_le_succ hk)).trans (gapEquiv n k)).trans
    (rotation hk)).trans (capEquiv hk).symm)

theorem total_zero (n : ℕ) : total n 0=row n 0 := Nat.card_congr (zeroPartial n)

theorem total_succ (n k : ℕ) : total n (k+1)=total n k+row n (k+1) := by
  rw [total,Nat.card_congr (partialSplit n k),Nat.card_sum]
  rfl

theorem total_origin : total 0 0=1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  let z : Board 0 := ⟨fun _ => 0,fun _ => Nat.zero_le _,fun _ _ h => (h rfl).elim⟩
  refine ⟨⟨z,by exact le_rfl⟩,?_⟩
  intro v
  apply Subtype.ext
  apply Placement.ext
  funext i
  have := v.1.bounded i
  have hi : i.val=0 := by omega
  change v.1.val i=0
  omega

end
end Conjectures.Superprimorial

/-! # Identification with the classical Bell and Aitken triangle

The kth partial row sum is the binomial transform of a stretch of Bell
numbers. At k=0 it is the nth Bell number, and at k=n it is the next.
-/

namespace Conjectures.Superprimorial
open Finset
noncomputable section

def aitken (n k : ℕ) := ∑ i ∈ range (k+1), k.choose i * (n-i).bell

theorem aitken_left (n : ℕ) : aitken n 0=n.bell := by simp [aitken]

theorem aitken_right (n : ℕ) : aitken n n=(n+1).bell := by
  simp [aitken,Nat.bell_succ,Nat.range_succ_eq_Iic]

theorem aitken_add (n k : ℕ) : aitken (n+1) (k+1)=aitken (n+1) k+aitken n k := by
  simp only [aitken]
  have h := sum_range_succ' (fun i => k.choose i * (n+1-i).bell) (k+1)
  rw [sum_range_succ] at h
  simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _),zero_mul,add_zero,
    Nat.choose_zero_right,one_mul,Nat.sub_zero,Nat.add_sub_add_right] at h
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ,add_mul,Nat.add_sub_add_right,sum_add_distrib,
    Nat.choose_zero_right,one_mul,Nat.sub_zero]
  simp only [Nat.succ_eq_add_one] at *
  omega

theorem total_aitken (n k : ℕ) (hk : k≤n) : total n k=aitken n k := by
  induction n generalizing k with
  | zero =>
    have : k=0 := by omega
    rw [this,total_origin,aitken_left,Nat.bell_zero]
  | succ n ih =>
    induction k with
    | zero =>
      rw [total_zero,row_zero,ih _ le_rfl,aitken_right,aitken_left]
    | succ k ik =>
      rw [total_succ,row_succ (by omega),ik (by omega),ih _ (by omega),aitken_add]

def triangle (n : ℕ) : ℕ → ℕ
  | 0 => n.bell
  | k+1 => aitken (n-1) k

theorem row_triangle (n k : ℕ) (hk : k≤n) : row n k=triangle n k := by
  cases k with
  | zero => rw [← total_zero,total_aitken _ _ (by omega),aitken_left]; rfl
  | succ k =>
    cases n with
    | zero => omega
    | succ n => rw [row_succ (by omega),total_aitken _ _ (by omega)]; rfl

end
end Conjectures.Superprimorial

/-! # Prime exponents of the divisors of a superprimorial

The primes indexing the rows are taken in descending order. The largest
row capacity is therefore the exponent of two. Unique factorization
identifies the staircase vectors with actual natural-number divisors.
-/

namespace Conjectures.Superprimorial
open Finset
noncomputable section

def label {n : ℕ} (i : Fin (n+1)) := Nat.nth Nat.Prime (n-i.val)

theorem label_prime {n : ℕ} (i : Fin (n+1)) : (label i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

theorem label_inj (n : ℕ) : Function.Injective (@label n) := by
  intro i j h
  have h' := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
  apply Fin.ext
  change n-i.val=n-j.val at h'
  omega

theorem label_last (n : ℕ) : label (Fin.last n)=2 := by simp [label]

def encode {n : ℕ} (v : Fin (n+1) → ℕ) := ∏ i, label i ^ v i

def superprimorial (n : ℕ) := encode (n := n) Fin.val

theorem encode_ne {n : ℕ} (v : Fin (n+1) → ℕ) : encode v≠0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (label_prime i).ne_zero)

theorem encode_at {n : ℕ} (v : Fin (n+1) → ℕ) (i : Fin (n+1)) :
    (encode v).factorization (label i)=v i := by
  rw [encode,Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (label_prime j).ne_zero),
    Finset.sum_eq_single i]
  · exact Nat.factorization_pow_self (label_prime i)
  · intro j _ h
    simp [Nat.factorization_pow,(label_prime j).factorization,
      Ne.symm ((label_inj n).ne h)]
  · simp

theorem encode_outside {n p : ℕ} (v : Fin (n+1) → ℕ) (hp : ∀ i : Fin (n+1), label i≠p) :
    (encode v).factorization p=0 := by
  rw [encode,Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (label_prime j).ne_zero)]
  exact Finset.sum_eq_zero fun i _ => by
    simp [Nat.factorization_pow,(label_prime i).factorization,hp i]

def distinctMultiplicities (d : ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 0<d.factorization p →
    d.factorization p=d.factorization q → p=q

def Divisors (n k : ℕ) := {d : ℕ // d∣superprimorial n ∧ distinctMultiplicities d ∧
    ∃ m : ℕ, Odd m ∧ d=m*2^k}

theorem two_part {d k : ℕ} (hd : d≠0) :
    d.factorization 2=k ↔ ∃ m : ℕ, Odd m ∧ d=m*2^k := by
  constructor
  · intro h
    refine ⟨d / 2^d.factorization 2,(Nat.coprime_ordCompl Nat.prime_two hd).odd_of_left,?_⟩
    rw [← h,mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self d 2).symm
  · rintro ⟨m,hm,rfl⟩
    have hm0 : m≠0 := by rintro rfl; simp at hm
    have hm2 : ¬2∣m := Nat.prime_two.coprime_iff_not_dvd.mp hm.coprime_two_left
    rw [Nat.factorization_mul hm0 (pow_ne_zero _ (by decide)),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hm2,Nat.factorization_pow_self Nat.prime_two,zero_add]

theorem encode_dvd {n : ℕ} (v : Board n) : encode v.val ∣ superprimorial n := by
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact pow_dvd_pow _ (v.bounded i)

theorem encode_distinct {n : ℕ} (v : Board n) : distinctMultiplicities (encode v.val) := by
  intro p q _ _ hp he
  have hit (r : ℕ) (hr : 0<(encode v.val).factorization r) :
      ∃ i : Fin (n+1), label i=r := by
    by_contra! hn
    rw [encode_outside _ hn] at hr
    omega
  obtain ⟨i,rfl⟩ := hit p hp
  obtain ⟨j,rfl⟩ := hit q (he ▸ hp)
  rw [encode_at,encode_at] at he
  rw [encode_at] at hp
  exact congrArg label (v.unique i j hp.ne' he)

def toDivisor {n k : ℕ} (v : Exact n k) : Divisors n k := by
  refine ⟨encode v.1.val,encode_dvd _,encode_distinct _,(two_part (encode_ne _)).mp ?_⟩
  rw [← label_last n,encode_at]
  exact v.2

theorem divisor_ne {n k : ℕ} (d : Divisors n k) : d.1≠0 := by
  intro h
  have hd := d.2.1
  rw [h,Nat.zero_dvd] at hd
  exact encode_ne (n := n) Fin.val hd

def toVector {n k : ℕ} (d : Divisors n k) : Exact n k := by
  let v (i : Fin (n+1)) := d.1.factorization (label i)
  have hb : ∀ i, v i ≤ i.val := by
    intro i
    have h := (Nat.factorization_le_iff_dvd (divisor_ne d) (encode_ne (n := n) Fin.val)).mpr d.2.1
    exact (h (label i)).trans_eq (encode_at _ i)
  refine ⟨⟨v,hb,?_⟩,?_⟩
  · intro i j hi h
    exact label_inj n (d.2.2.1 _ _ (label_prime i) (label_prime j) (Nat.pos_of_ne_zero hi) h)
  · change d.1.factorization (label (Fin.last n))=k
    rw [label_last]
    exact (two_part (divisor_ne d)).mpr d.2.2.2

def divisorEquiv (n k : ℕ) : Exact n k ≃ Divisors n k where
  toFun := toDivisor
  invFun := toVector
  left_inv v := by
    apply Subtype.ext
    apply Placement.ext
    funext i
    exact encode_at _ i
  right_inv d := by
    apply Subtype.ext
    apply Nat.factorization_inj (encode_ne _) (divisor_ne d)
    ext p
    by_cases h : ∃ i : Fin (n+1), label i=p
    · obtain ⟨i,rfl⟩ := h
      exact encode_at _ i
    · push Not at h
      rw [encode_outside _ h]
      have hd := (Nat.factorization_le_iff_dvd (divisor_ne d) (encode_ne (n := n) Fin.val)).mpr d.2.1
      exact Nat.eq_zero_of_le_zero ((hd p).trans_eq (encode_outside _ h)) |>.symm

end
end Conjectures.Superprimorial

/-! # The distinct-multiplicity divisors in the Bell–Aitken triangle

This proves Gus Wiseman's conjecture for OEIS A095149, including zero
indices. The divisors are natural numbers with odd part m and exact
power of two 2ᵏ. The triangle uses Mathlib's Bell numbers.
-/

namespace Conjectures.Superprimorial
open Finset
noncomputable section

/-- The defining prime product of OEIS A006939 in increasing prime order. -/
def chernoff (n : ℕ) := ∏ i : Fin n, Nat.nth Nat.Prime i.val ^ (n-i.val)

theorem prime_product (n : ℕ) : superprimorial n=chernoff n := by
  let f (i : Fin (n+1)) := Nat.nth Nat.Prime i.val ^ (n-i.val)
  have h : ∀ i : Fin (n+1), f (Fin.revPerm i)=label i ^ i.val := by
    intro i
    have hi : i.val≤n := by omega
    change Nat.nth Nat.Prime i.rev.val ^ (n-i.rev.val)=_
    simp [Fin.val_rev,Nat.sub_sub_self hi,label]
  calc
    superprimorial n = ∏ i, f (Fin.revPerm i) := by
      unfold superprimorial encode
      exact Finset.prod_congr rfl fun i _ => (h i).symm
    _ = ∏ i, f i := Equiv.prod_comp _ _
    _ = chernoff n := by simp [Fin.prod_univ_castSucc,f,chernoff]

theorem count_divisors (n k : ℕ) (hk : k≤n) :
    Nat.card {d : ℕ // d∣chernoff n ∧ distinctMultiplicities d ∧
      ∃ m : ℕ, Odd m ∧ d=m*2^k}=triangle n k := by
  rw [← prime_product]
  exact (Nat.card_congr (divisorEquiv n k)).symm.trans (row_triangle n k hk)

end
end Conjectures.Superprimorial

theorem OMA.solution : type_of% @OMA.S_oeis_a095149.main := by
  intro n k hk
  cases k with
  | zero => exact Conjectures.Superprimorial.count_divisors n 0 hk
  | succ k => exact Conjectures.Superprimorial.count_divisors n (k+1) hk
