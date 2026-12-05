import OMAStatements.S_oeis_a023108
import Mathlib.Data.List.Palindrome

/-! A palindrome formed without an increase in decimal width can have
no carrying. With overflow, its outside digits must both be one.
For the smaller seeds we check the hitting-time witnesses from A033665. -/

namespace OMA.R_oeis_a023108_R1
open OMA.S_oeis_a023108

def H1 : Prop := ∀ k : ℕ,
  let x := T^[k] 196
  let l := Nat.digits 10 x
  T x < 10^l.length → ∃ d ∈ l.zipWith (· + ·) l.reverse, 10 ≤ d

def H2 : Prop := ∀ k : ℕ,
  let x := T^[k] 196
  let w := (Nat.digits 10 x).length
  ∀ s : List ℕ, s.length+1=w → s.reverse=s → (∀ d ∈ s, d<10) →
    T x ≠ 10^w + 10*Nat.ofDigits 10 s + 1

/-- An equal-width symmetric representation with nonnegative, possibly
oversized coefficients cannot normalize to a different palindrome. -/
lemma rigid {u v : List ℕ} (pu : u.Palindrome) (pv : v.Palindrome)
    (len : u.length=v.length) (val : Nat.ofDigits 10 u=Nat.ofDigits 10 v)
    (valid : ∀ d ∈ v, d<10) : u=v := by
  induction pu generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | singleton a =>
    cases pv with
    | nil => simp at len
    | singleton b => simpa using congrArg (fun z => [z]) val
    | cons_concat b hp => simp at len
  | @cons_concat a l pl ih =>
    cases pv with
    | nil => simp at len
    | singleton b => simp at len
    | @cons_concat b s ps =>
      have ls : l.length=s.length := by simpa using len
      have vb : b<10 := valid b (by simp)
      have vs (d : ℕ) (hd : d ∈ s) : d<10 := valid d (by simp [hd])
      have bound := Nat.ofDigits_lt_base_pow_length (l := b::s) (by decide : 1<10)
        (fun d hd => by rcases List.mem_cons.mp hd with rfl|ht; exact vb; exact vs _ ht)
      have upper := val
      change Nat.ofDigits 10 ((a::l)++[a]) = Nat.ofDigits 10 ((b::s)++[b]) at upper
      simp only [Nat.ofDigits_append,Nat.ofDigits_singleton,List.length_cons,ls] at upper
      have ab : a≤b := by
        by_contra! h
        have hle := Nat.mul_le_mul_left (10^(s.length+1)) (show b+1≤a by omega)
        simp only [List.length_cons] at bound
        rw [Nat.mul_add,Nat.mul_one] at hle
        omega
      have modEq := congrArg (· % 10) val
      simp only [Nat.ofDigits_cons,Nat.add_mul_mod_self_left] at modEq
      have eq : a=b := by omega
      subst a
      have inner : Nat.ofDigits 10 l=Nat.ofDigits 10 s := by
        simp only [Nat.ofDigits_cons,Nat.ofDigits_append,ls] at val
        omega
      rw [ih ps ls inner vs]

lemma overflow_word {v : List ℕ} {w : ℕ} (hw : 0<w)
    (pal : v.Palindrome) (len : v.length=w+1)
    (lo : 10^w ≤ Nat.ofDigits 10 v) (hi : Nat.ofDigits 10 v < 2*10^w)
    (valid : ∀ d ∈ v, d<10) :
    ∃ s : List ℕ, s.length+1=w ∧ s.reverse=s ∧ (∀ d ∈ s, d<10) ∧
      Nat.ofDigits 10 v = 10^w + 10*Nat.ofDigits 10 s + 1 := by
  cases pal with
  | nil => simp at len
  | singleton d => simp at len; omega
  | @cons_concat a s ps =>
    have le : s.length+1=w := by simpa using len
    have eq : Nat.ofDigits 10 (a::(s++[a])) =
        Nat.ofDigits 10 (a::s)+10^w*a := by
      calc _ = Nat.ofDigits 10 (a::s)+10^(a::s).length*Nat.ofDigits 10 [a] :=
                 Nat.ofDigits_append (l1 := a::s) (l2 := [a])
           _ = _ := by simp [le]
    have bound := Nat.ofDigits_lt_base_pow_length (l := a::s) (by decide : 1<10)
      (fun d hd => valid d (by simpa using (show d ∈ (a::s)++[a] from List.mem_append_left _ hd)))
    simp only [List.length_cons,le] at bound
    rw [eq] at lo hi
    have ha : a=1 := by
      rcases a with _|a
      · simp at lo; omega
      · by_contra! h
        have := Nat.mul_le_mul_left (10^w) (show 2≤a+1 by omega)
        rw [Nat.mul_comm (10^w) 2] at this
        omega
    refine ⟨s,le,ps.reverse_eq,fun d hd => valid d (by simp [hd]),?_⟩
    rw [eq,ha,Nat.ofDigits_cons]
    ring

lemma next_not_pal (h₁ : H1) (h₂ : H2) (k : ℕ) : ¬ IsPalindrome (T (T^[k] 196)) := by
  let x := T^[k] 196
  let l := Nat.digits 10 x
  let v := Nat.digits 10 (T x)
  intro pal
  have pv : v.Palindrome := List.Palindrome.of_reverse_eq pal
  have valid (d : ℕ) (hd : d∈v) : d<10 := Nat.digits_lt_base (by decide) hd
  have value : Nat.ofDigits 10 v = T x := Nat.ofDigits_digits ..
  have stepval : Nat.ofDigits 10 (l.zipWith (· + ·) l.reverse) = T x := by
    rw [← Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (by simp)]
    change Nat.ofDigits 10 (Nat.digits 10 x) + rev x = _
    rw [Nat.ofDigits_digits]
    rfl
  by_cases small : T x < 10^l.length
  · have rawPal : (l.zipWith (· + ·) l.reverse).Palindrome := by
      apply List.Palindrome.of_reverse_eq
      rw [List.reverse_zipWith,List.reverse_reverse,List.zipWith_comm_of_comm Nat.add_comm]
      simp
    have vl : v.length=l.length := le_antisymm
      ((Nat.digits_length_le_iff (by decide) _).mpr small)
      (Nat.le_length_digits_le 10 _ _ (show x≤T x from Nat.le_add_right ..))
    have eq := rigid rawPal pv (by simp [vl,List.length_zipWith]) (stepval.trans value.symm) valid
    obtain ⟨d,hd,hge⟩ := h₁ k small
    exact (valid d (eq ▸ hd)).not_ge hge
  · have original : x < 10^l.length := Nat.lt_base_pow_length_digits (by decide)
    have reversed : rev x < 10^l.length := by
      simpa [rev,l] using Nat.ofDigits_lt_base_pow_length (l := l.reverse) (by decide : 1<10)
        (fun d hd => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd : d ∈ l))
    have upper : T x < 2*10^l.length := by change x+rev x < _; omega
    have vl : v.length=l.length+1 := by
      have ll := (Nat.lt_digits_length_iff (by decide : 1<10) (T x)).mpr (Nat.le_of_not_gt small)
      have ub : T x < 10^(l.length+1) := by rw [pow_succ]; omega
      have ul := (Nat.digits_length_le_iff (by decide : 1<10) (T x)).mpr ub
      change l.length < v.length at ll
      change v.length ≤ l.length+1 at ul
      omega
    have positive (j : ℕ) : 0 < T^[j] 196 := by
      induction j with
      | zero => decide
      | succ j ih => rw [Function.iterate_succ_apply',T]; omega
    have hw : 0<l.length := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (positive k).ne')
    obtain ⟨s,hs,hp,hv,eq⟩ := overflow_word hw pv vl (value ▸ Nat.le_of_not_gt small)
      (value ▸ upper) valid
    exact h₂ k s hs hp hv (value.symm.trans eq)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma smaller_seeds (n : ℕ) (hn : n<196) : ∃ k : ℕ, IsPalindrome (T^[k] n) := by
  let times : List ℕ := [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0, 1, 1,
    1, 1, 1, 2, 1, 1, 1, 1, 0, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 0, 1, 2, 1, 2, 2,
    1, 1, 1, 1, 1, 0, 1, 2, 2, 3, 1, 1, 1, 1, 2, 1, 0, 2, 3, 4, 1, 1, 1, 2, 1,
    2, 2, 0, 4, 6, 1, 1, 2, 1, 2, 2, 3, 4, 0, 24, 1, 2, 1, 2, 2, 3, 4, 6, 24, 0,
    1, 0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0, 1, 1, 1,
    1, 1, 1, 1, 2, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2,
    2, 0, 2, 2, 2, 3, 3, 3, 3, 2, 2, 0, 2, 2, 3, 3, 5, 11, 3, 2, 2, 0, 2, 2, 4,
    4, 5, 15, 3, 2, 3, 0, 6, 4, 3, 3, 3, 23, 7, 2, 7, 0, 4, 8, 3, 4]
  have cert : ∀ i : Fin 196,
      (Nat.digits 10 (T^[times.getD i.val 0] i.val)).reverse =
       Nat.digits 10 (T^[times.getD i.val 0] i.val) := by
    dsimp only [times]
    decide +kernel
  exact ⟨_,cert ⟨n,hn⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a023108.main := by
  intro h₁ h₂
  refine ⟨fun n _ hn => smaller_seeds n hn,?_⟩
  intro k
  cases k with
  | zero => change (Nat.digits 10 196).reverse ≠ Nat.digits 10 196; decide
  | succ k => rw [Function.iterate_succ_apply']; exact next_not_pal h₁ h₂ k

end OMA.R_oeis_a023108_R1
