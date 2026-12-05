import OMAStatements.S_oeis_a093963

-- Credit: @pmaster
-- Two binomial moments of the longest initial block of distinct letters.

namespace Mathar093

open Finset

def K (n d : ℕ) : ℤ := (d.factorial : ℤ) * ((n-d).choose d : ℕ)
def G (n : ℕ) : ℤ := ∑ d ∈ range (n+1), K n d
def H (n : ℕ) : ℤ := ∑ d ∈ range (n+1), (d : ℤ)*K n d

private theorem kernel_vanish {n d : ℕ} (h : n < 2*d) : K n d = 0 := by
  simp [K, Nat.choose_eq_zero_of_lt (show n-d < d by omega)]

private theorem kernel_pascal (n d : ℕ) :
    K (n+2) (d+1) = K (n+1) (d+1) + ((d:ℤ)+1)*K n d := by
  by_cases hd : d ≤ n
  · unfold K
    rw [show n+2-(d+1) = (n-d)+1 by omega,
      show n+1-(d+1) = n-d by omega,
      Nat.choose_succ_succ', Nat.factorial_succ]
    push_cast
    ring
  · rw [kernel_vanish (n:=n+2) (d:=d+1) (by omega),
      kernel_vanish (n:=n+1) (d:=d+1) (by omega),
      kernel_vanish (n:=n) (d:=d) (by omega)]
    ring

theorem H_eq (n : ℕ) : H n = G (n+2) - G (n+1) - G n := by
  have e := Finset.sum_congr (s₁:=range (n+1)) rfl
    (fun d _ => kernel_pascal n d)
  have h₁ : G (n+1) = (∑ d ∈ range (n+1), K (n+1) (d+1)) + K (n+1) 0 := by
    exact Finset.sum_range_succ' _ _
  have h₂ : G (n+2) = (∑ d ∈ range (n+1), K (n+2) (d+1)) + K (n+2) 0 := by
    unfold G
    rw [sum_range_succ, kernel_vanish (n:=n+2) (d:=n+2) (by omega), add_zero]
    exact Finset.sum_range_succ' _ _
  simp_rw [add_mul, one_mul, sum_add_distrib] at e
  rw [h₁, h₂]
  simp only [K, Nat.sub_zero, Nat.choose_zero_right, Nat.factorial_zero,
    Nat.cast_one, one_mul] at e ⊢
  unfold G H
  simp only [K] at *
  linarith

private theorem kernel_moment (t d : ℕ) :
    ((t:ℤ)+1-d)*K t d = ((t:ℤ)+1-2*d)*K (t+1) d := by
  by_cases h : 2*d ≤ t+1
  · by_cases hd : d ≤ t
    · have e := Nat.choose_mul_succ_eq (t-d) d
      have e' := congrArg (fun z : ℕ => (z : ℤ)) e
      have hsub : d ≤ (t-d)+1 := by omega
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsub] at e'
      have hz : t+1-d = (t-d)+1 := by omega
      unfold K
      rw [hz]
      push_cast [Nat.cast_sub hd] at e' ⊢
      linear_combination (d.factorial:ℤ) * e'
    · omega
  · rw [kernel_vanish (n:=t) (d:=d) (by omega),
      kernel_vanish (n:=t+1) (d:=d) (by omega)]
    ring

theorem G_rec (t : ℕ) :
    2*G (t+3)-3*G (t+2)-((t:ℤ)+2)*G (t+1)+((t:ℤ)+2)*G t = 0 := by
  have e := Finset.sum_congr (s₁:=range (t+1)) rfl
    (fun d _ => kernel_moment t d)
  simp_rw [sub_mul, mul_assoc, sum_sub_distrib, ← Finset.mul_sum] at e
  have htop : K (t+1) (t+1) = 0 := kernel_vanish (by omega)
  have gnext : G (t+1) = ∑ d ∈ range (t+1), K (t+1) d := by
    simp [G, sum_range_succ _ (t+1), htop]
  have hnext : H (t+1) = ∑ d ∈ range (t+1), (d:ℤ)*K (t+1) d := by
    simp [H, sum_range_succ _ (t+1), htop]
  change ((t:ℤ)+1)*G t - H t = _ at e
  rw [← gnext, ← hnext, H_eq, H_eq] at e
  linear_combination e

end Mathar093

namespace Mathar093

open Finset OMA.S_oeis_a093963

private def atom (k d : ℕ) : ℕ := d.factorial * k.choose d
private def weight (k d : ℕ) : ℕ := d * atom k d

private theorem atom_zero_of_lt {k d : ℕ} (hd : k < d) : atom k d = 0 := by
  simp [atom,Nat.choose_eq_zero_of_lt hd]

private theorem atom_one (k : ℕ) : atom k 1 = k := by simp [atom]

private theorem incl {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) (h : f 0 = 0) :
    ∑ d ∈ Icc 1 n, f d = ∑ d ∈ range (n+1), f d := by
  have he : range (n+1) = insert 0 (Icc 1 n) := by ext d; simp; omega
  rw [he,sum_insert (by simp),h,zero_add]

private theorem prefix_trim {k l : ℕ} (h : k+1 ≤ l) :
    ∑ d ∈ range l, weight k d = ∑ d ∈ range (k+1), weight k d := by
  symm
  apply sum_subset (Finset.range_mono h)
  intro d _ hd
  have hd' : k < d := by simpa using hd
  simp [weight,atom_zero_of_lt hd']

private theorem A_expand {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    A k l = atom k l + ∑ d ∈ range l, weight k d := by
  have hIcc (m : ℕ) :
      ∑ j ∈ Icc 1 m, j * j.factorial * k.choose j =
        ∑ j ∈ range (m+1), weight k j := by
    simpa only [weight,atom,Nat.mul_assoc] using incl (weight k) m (by simp [weight])
  by_cases h₁ : k = 1
  · subst k
    by_cases h₂ : l = 1
    · subst l; decide
    · have hl' : 2 ≤ l := by omega
      rw [A,if_pos rfl,atom_zero_of_lt (by omega : 1 < l),zero_add,prefix_trim hl']
      decide
  by_cases h₂ : l = 1
  · subst l
    simp [A,h₁,atom,weight]
  by_cases hkl : l ≤ k
  · have hp : 2 ≤ l ∧ l < k+1 := by omega
    rw [A,if_neg h₁,if_neg h₂,if_pos hp,hIcc,show l-1+1=l by omega]
    rfl
  · have hp : ¬ (2 ≤ l ∧ l < k+1) := by omega
    rw [A,if_neg h₁,if_neg h₂,if_neg hp,hIcc,atom_zero_of_lt (by omega : k < l),zero_add,prefix_trim (k:=k) (l:=l) (by omega)]

private theorem A_diff {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (A k (l+1) : ℤ) - A k l =
      (atom k (l+1) : ℤ) - atom k l + (l : ℤ) * atom k l := by
  rw [A_expand hk (by omega),A_expand hk hl,sum_range_succ]
  simp only [Nat.cast_add,weight,Nat.cast_mul]
  ring

private theorem reflect_sum {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Icc 1 n, f (n+1-k) = ∑ d ∈ Icc 1 n, f d := by
  apply sum_nbij' (fun k => n+1-k) (fun k => n+1-k)
  · intro k hk; simp only [mem_Icc] at *; omega
  · intro k hk; simp only [mem_Icc] at *; omega
  · intro k hk; simp only [mem_Icc] at *; omega
  · intro k hk; simp only [mem_Icc] at *; omega
  · intro k _; rfl

private theorem icc_add_last {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Icc 1 (n+1), f k = ∑ k ∈ Icc 1 n, f k + f (n+1) := by
  have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by ext k; simp; omega
  rw [he,sum_insert (by simp),add_comm]

private theorem atom_sum (n : ℕ) :
    ∑ k ∈ Icc 1 n, (atom k (n+1-k) : ℤ) = G (n+1) - 1 := by
  have h : ∑ k ∈ Icc 1 n, (atom k (n+1-k) : ℤ) = ∑ d ∈ Icc 1 n, K (n+1) d := by
    rw [← reflect_sum n (K (n+1))]
    apply sum_congr rfl
    intro k hk
    have hk' := (mem_Icc.mp hk).2
    simp [K,atom,show n+1-(n+1-k)=k by omega]
  rw [h]
  have he : range (n+1) = insert 0 (Icc 1 n) := by ext k; simp; omega
  simp [G,sum_range_succ _ (n+1),he,sum_insert (by simp : 0 ∉ Icc 1 n),
    K,Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ n)]

private theorem weight_sum (n : ℕ) :
    ∑ k ∈ Icc 1 n, ((n+1-k : ℕ) : ℤ) * atom k (n+1-k) = H (n+1) := by
  have h : ∑ k ∈ Icc 1 n, ((n+1-k : ℕ) : ℤ) * atom k (n+1-k) =
      ∑ d ∈ Icc 1 n, (d : ℤ)*K (n+1) d := by
    rw [← reflect_sum n (fun d => (d:ℤ)*K (n+1) d)]
    apply sum_congr rfl
    intro k hk
    have hk' := (mem_Icc.mp hk).2
    simp [K,atom,show n+1-(n+1-k)=k by omega]
  rw [h,incl _ n (by simp),H,sum_range_succ _ (n+1)]
  simp [K,Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ n)]

theorem a_difference (n : ℕ) : (a (n+1) : ℤ) - a n = G (n+2) - G (n+1) + H (n+1) := by
  have hd : ∑ k ∈ Icc 1 n, ((A k ((n+1)-k+1) : ℤ) - A k (n-k+1)) =
      ∑ k ∈ Icc 1 n, ((atom k (n+2-k) : ℤ) - atom k (n+1-k) +
        ((n+1-k : ℕ):ℤ)*atom k (n+1-k)) := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
    simpa only [show (n+1)-k+1=(n+1-k)+1 by omega,show n-k+1=n+1-k by omega,
      show n+2-k=(n+1-k)+1 by omega] using A_diff hk₁ (l:=n+1-k) (by omega)
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,atom_sum,weight_sum] at hd
  have htop := atom_sum (n+1)
  rw [icc_add_last] at htop
  simp only [show n+1+1-(n+1)=1 by omega,atom_one] at htop
  have hs : (A (n+1) 1 : ℤ) = (n+1:ℕ) := by
    rw [A_expand (by omega) (by decide),atom_one]
    simp [weight]
  unfold a
  simp only [Nat.cast_sum]
  rw [icc_add_last]
  simp only [Nat.sub_self,zero_add,hs]
  linarith

end Mathar093

namespace Mathar093
open OMA.S_oeis_a093963

theorem recurrence_of_moments
    (hH : ∀ n : ℕ, H n = G (n+2) - G (n+1) - G n)
    (hG : ∀ t : ℕ, 2*G (t+3)-3*G (t+2)-((t:ℤ)+2)*G (t+1)+((t:ℤ)+2)*G t = 0) :
    ∀ n : ℕ, 7 ≤ n →
      2 * (a n : ℤ) - 5 * (a (n-1) : ℤ) - ((n:ℤ)+2) * (a (n-2) : ℤ)
        + 2*((n:ℤ)+6)*(a (n-3) : ℤ) + ((n:ℤ)-13)*(a (n-4) : ℤ)
        - 4*((n:ℤ)-3)*(a (n-5) : ℤ) + 2*((n:ℤ)-3)*(a (n-6) : ℤ) = 0 := by
  have delta (t : ℕ) : (a (t+1) : ℤ) - a t = G (t+3) - 2*G (t+1) := by
    rw [a_difference,hH]
    ring
  intro n hn
  obtain ⟨t,rfl⟩ : ∃ t, n = t+7 := ⟨n-7,by omega⟩
  simp only [show t+7-1=t+6 by omega,show t+7-2=t+5 by omega,show t+7-3=t+4 by omega,
    show t+7-4=t+3 by omega,show t+7-5=t+2 by omega,show t+7-6=t+1 by omega,
    Nat.cast_add,Nat.cast_ofNat]
  have h6 := delta (t+6)
  have h5 := delta (t+5)
  have h4 := delta (t+4)
  have h3 := delta (t+3)
  have h2 := delta (t+2)
  have h1 := delta (t+1)
  have g6 := hG (t+6)
  have g4 := hG (t+4)
  have g2 := hG (t+2)
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.add_assoc] at h6 h5 h4 h3 h2 h1 g6 g4 g2
  norm_num1 at h6 h5 h4 h3 h2 h1 g6 g4 g2
  linear_combination 2*h6 - 3*h5 - ((t:ℤ)+12)*h4 + ((t:ℤ)+14)*h3
    + (2*(t:ℤ)+8)*h2 - (2*(t:ℤ)+8)*h1 + g6 - 4*g4 + 4*g2
end Mathar093

theorem OMA.solution : type_of% @OMA.S_oeis_a093963.main :=
  Mathar093.recurrence_of_moments Mathar093.H_eq Mathar093.G_rec
