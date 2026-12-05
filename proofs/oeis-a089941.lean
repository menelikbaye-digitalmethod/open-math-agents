import OMAStatements.S_oeis_a089941
import Mathlib

/-!
Proof of Mathar's A089941 recurrence from the defining finite row sum.
Sources: https://oeis.org/A089941 and https://oeis.org/A089940.
Credit: @rgoldman73-dev (Codex).

Pascal's rule, with zero values at negative lower binomial indices, gives
a(n+3)=a(n+2)+2a(n+1)+a(n)+B(n), where B(n)=binomial(n,floor((n-2)/2)).
The auxiliary sequence is A037955. We prove its needed second-order
recurrence directly from binomial identities in the two parity cases.
Eliminating B yields the exact fifth-order recurrence, including n=5.
-/

namespace A089941Proof
open OMA.S_oeis_a089941

def C (n : ℕ) (j : ℤ) : ℤ := if 0 ≤ j then Nat.choose n j.toNat else 0

@[simp] lemma C_nat (n k : ℕ) : C n k = (Nat.choose n k : ℤ) := by
  simp [C]

@[simp] lemma C_succ (n k : ℕ) : C n ((k:ℤ)+1) = (Nat.choose n (k+1) : ℤ) := by
  simpa only [Nat.cast_add,Nat.cast_one] using C_nat n (k+1)

lemma C_neg (n : ℕ) (j : ℤ) (hj : j < 0) : C n j = 0 := by
  simp [C,not_le.mpr hj]

lemma C_high (n : ℕ) (j : ℤ) (hj : (n:ℤ) < j) : C n j = 0 := by
  lift j to ℕ using (by omega : 0 ≤ j) with k
  rw [C_nat,Nat.choose_eq_zero_of_lt (by exact_mod_cast hj)]
  rfl

lemma C_symm (n : ℕ) (j : ℤ) : C n j = C n ((n:ℤ)-j) := by
  by_cases hj : 0 ≤ j
  · by_cases hjn : j ≤ n
    · lift j to ℕ using hj with k
      have hk : k ≤ n := by exact_mod_cast hjn
      rw [show (n:ℤ)-k=((n-k:ℕ):ℤ) by omega,C_nat,C_nat]
      exact_mod_cast (Nat.choose_symm hk).symm
    · rw [C_high _ _ (by omega),C_neg _ _ (by omega)]
  · rw [C_neg _ _ (by omega),C_high _ _ (by omega)]

lemma C_pascal (n : ℕ) (j : ℤ) : C (n+1) j = C n j + C n (j-1) := by
  by_cases hj : 0 ≤ j
  · lift j to ℕ using hj with k
    cases k with
    | zero => simp [C]
    | succ k =>
      rw [show ((k+1:ℕ):ℤ)-1=(k:ℤ) by omega]
      simp [Nat.choose_succ_succ,add_comm]
  · rw [C_neg _ _ (by omega),C_neg _ _ (by omega),C_neg _ _ (by omega)]
    ring

lemma C_step (n : ℕ) (j : ℤ) : j*C (n+1) j = (n+1)*C n (j-1) := by
  by_cases hj : 0 < j
  · lift j-1 to ℕ using (by omega : 0 ≤ j-1) with k hk
    have he : j=(k:ℤ)+1 := by omega
    rw [he]
    rw [C_succ,C_nat]
    have h : (n+1:ℤ)*(Nat.choose n k:ℤ) =
        (Nat.choose (n+1) (k+1):ℤ)*(k+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    nlinarith only [h]
  · rcases eq_or_lt_of_le (le_of_not_gt hj) with he | he
    · subst j
      simp [C]
    · rw [C_neg _ _ he,C_neg _ _ (by omega)]
      ring

lemma C_top (n : ℕ) (j : ℤ) : (n+1)*C n j = (n+1-j)*C (n+1) j := by
  linear_combination -(n+1 : ℤ)*C_pascal n j + C_step n j

lemma C_two (n : ℕ) (j : ℤ) :
    C (n+2) j = C n j + 2*C n (j-1) + C n (j-2) := by
  have h1 := C_pascal (n+1) j
  have h2 := C_pascal n j
  have h3 := C_pascal n (j-1)
  rw [show j-1-1=j-2 by ring] at h3
  linear_combination h1+h2+h3

def U (n k : ℕ) : ℤ := C (n+k) (((n:ℤ)-k)/2)

lemma U_of_le (n k : ℕ) (hk : k ≤ n) :
    U n k = (Nat.choose (n+k) ((n-k)/2) : ℤ) := by
  unfold U
  have he : ((n:ℤ)-k)/2 = (((n-k)/2:ℕ):ℤ) := by omega
  rw [he,C_nat]

lemma U_zero (n k : ℕ) (hk : n < k) : U n k = 0 := by
  apply C_neg
  omega

lemma a_sum_U (n : ℕ) : a n = ∑ k ∈ Finset.range (n+1), U n k := by
  unfold a
  apply Finset.sum_congr rfl
  intro k hk
  exact (U_of_le n k (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk))).symm

lemma sum_U (n m : ℕ) (hm : n < m) :
    ∑ k ∈ Finset.range m, U n k = a n := by
  rw [a_sum_U]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hk hk'
  apply U_zero
  simp only [Finset.mem_range] at hk hk'
  omega

lemma U_rec (n k : ℕ) : U (n+3) (k+1) =
    U (n+2) k + 2*U (n+1) (k+1) + U n (k+2) := by
  unfold U
  rw [show n+3+(k+1)=n+2+k+2 by omega,
    show n+1+(k+1)=n+2+k by omega,show n+(k+2)=n+2+k by omega]
  push_cast
  rw [show ((n:ℤ)+3-(k+1))/2=((n:ℤ)+2-k)/2 by omega,
    show ((n:ℤ)+1-(k+1))/2=((n:ℤ)+2-k)/2-1 by omega,
    show ((n:ℤ)-(k+2))/2=((n:ℤ)+2-k)/2-2 by omega]
  exact C_two (n+2+k) (((n:ℤ)+2-k)/2)

def B (n : ℕ) : ℤ := C n (((n:ℤ)-2)/2)

lemma boundary (n : ℕ) : C (n+1) (((n:ℤ)+3)/2) - U n 0 = B n := by
  rw [C_symm]
  rw [show ((n+1:ℕ):ℤ)-((n:ℤ)+3)/2=(n:ℤ)/2 by omega,C_pascal]
  simp only [U,Nat.add_zero,Nat.cast_zero,sub_zero,B]
  rw [show ((n:ℤ)-2)/2=(n:ℤ)/2-1 by omega]
  ring

lemma row_rec (n : ℕ) : a (n+3) = a (n+2)+2*a (n+1)+a n+B n := by
  have hsum : (∑ k ∈ Finset.range (n+3), U (n+3) (k+1)) =
      ∑ k ∈ Finset.range (n+3), (U (n+2) k+2*U (n+1) (k+1)+U n (k+2)) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact U_rec n k
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  rw [sum_U (n+2) (n+3) (by omega)] at hsum
  have hA := sum_U (n+3) (n+4) (by omega)
  have hB := sum_U (n+1) (n+4) (by omega)
  have hC := sum_U n (n+5) (by omega)
  rw [show n+4=(n+3)+1 by omega,Finset.sum_range_succ'] at hA hB
  rw [show n+5=(n+4)+1 by omega,Finset.sum_range_succ',
    show n+4=(n+3)+1 by omega,Finset.sum_range_succ'] at hC
  simp only [Nat.add_assoc,Nat.reduceAdd,Nat.zero_add] at hA hB hC
  have hz : U (n+3) 0 = C (n+1) (((n:ℤ)+3)/2)+2*U (n+1) 0+U n 1 := by
    unfold U
    simp only [Nat.add_zero,Nat.cast_zero,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,sub_zero]
    rw [show n+3=n+1+2 by omega,
      show ((n:ℤ)+1)/2=((n:ℤ)+3)/2-1 by omega,
      show ((n:ℤ)-1)/2=((n:ℤ)+3)/2-2 by omega]
    exact C_two (n+1) (((n:ℤ)+3)/2)
  have hb := boundary n
  linarith

lemma B_rec (n : ℕ) : (n+5:ℤ)*n*B (n+2) =
    2*(n+2)*B (n+1)+4*(n+2)*(n+1)*B n := by
  rcases Nat.even_or_odd n with ⟨r,hr⟩ | ⟨r,hr⟩
  · have hn : n=2*r := by omega
    rw [hn]
    simp only [B,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    rw [show ((2*(r:ℤ)+2)-2)/2=(r:ℤ) by omega,
      show ((2*(r:ℤ)+1)-2)/2=(r:ℤ)-1 by omega,
      show (2*(r:ℤ)-2)/2=(r:ℤ)-1 by omega]
    have h1 := C_step (2*r+1) (r:ℤ)
    have h2 := C_top (2*r) ((r:ℤ)-1)
    norm_num only [Nat.add_assoc,Nat.reduceAdd,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h1 h2
    linear_combination 2*(2*(r:ℤ)+5)*h1-4*(2*(r:ℤ)+2)*h2
  · have hn : n=2*r+1 := by omega
    rw [hn]
    norm_num only [B,Nat.add_assoc,Nat.reduceAdd,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rw [show ((2*(r:ℤ)+3)-2)/2=(r:ℤ) by omega,
      show ((2*(r:ℤ)+2)-2)/2=(r:ℤ) by omega,
      show ((2*(r:ℤ)+1)-2)/2=(r:ℤ)-1 by omega]
    have h1 := C_top (2*r+2) (r:ℤ)
    have h2 := C_step (2*r+1) (r:ℤ)
    norm_num only [Nat.add_assoc,Nat.reduceAdd,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h1 h2
    linear_combination -2*(2*(r:ℤ)+1)*h1+4*(2*(r:ℤ)+3)*h2

end A089941Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a089941.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+5 := ⟨n-5,by omega⟩
  rw [show m+5-1=m+4 by omega,show m+5-2=m+3 by omega,
    show m+5-3=m+2 by omega,show m+5-4=m+1 by omega,
    show m+5-5=m by omega]
  push_cast
  have h0 := A089941Proof.row_rec m
  have h1 := A089941Proof.row_rec (m+1)
  have h2 := A089941Proof.row_rec (m+2)
  have hb := A089941Proof.B_rec m
  norm_num only [Nat.add_assoc,Nat.reduceAdd,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at h0 h1 h2 hb
  linear_combination ((m:ℤ)+11)*(((m+5)*m)*h2-2*(m+2)*h1-4*(m+2)*(m+1)*h0+hb)
