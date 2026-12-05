import OMAStatements.S_oeis_a386657
import Mathlib

namespace OMA.S_oeis_a386657

def w0 (j : ZMod 6) : ZMod 3 :=
  if j = 0 then 1 else if j = 1 then 0 else if j = 2 then 2 else if j = 3 then 1
  else if j = 4 then 0 else 1

def Tm (v : ZMod 6 → ZMod 3) : ZMod 6 → ZMod 3 := fun j => v j + v (j+1)

def Gf (j : ℕ) : ZMod 3 := ((1 : ZMod 3) - (j : ZMod 3)) ^ (j - 1)

lemma Gf_period (j : ℕ) (hj : 2 ≤ j) : Gf (j+6) = Gf j := by
  unfold Gf
  have h1 : j + 6 - 1 = (j - 1) + 6 := by omega
  have h2 : ((1:ZMod 3) - ((j+6 : ℕ) : ZMod 3)) = (1 - (j : ZMod 3)) := by
    push_cast
    have : (6 : ZMod 3) = 0 := by decide
    rw [this]; ring
  rw [h1, pow_add, h2]
  have h6 : ∀ x : ZMod 3, x ≠ 0 → x ^ 6 = 1 := by decide
  by_cases hx : (1 - (j : ZMod 3)) = 0
  · rw [hx, zero_pow (by omega)]; simp
  · rw [h6 _ hx, mul_one]

lemma Gf_eq (j : ℕ) : Gf j = w0 (j : ZMod 6) + (if j = 1 then 1 else 0) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j < 8
    · interval_cases j <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 6 := ⟨j - 6, by omega⟩
      rw [Gf_period m (by omega), ih m (by omega)]
      have h6 : ((m + 6 : ℕ) : ZMod 6) = (m : ZMod 6) := by
        push_cast
        have : (6 : ZMod 6) = 0 := by decide
        rw [this, add_zero]
      rw [h6, if_neg (by omega), if_neg (by omega)]

def V (n i : ℕ) : ZMod 3 := ∑ j ∈ Finset.range (n+1), (n.choose j : ZMod 3) * w0 ((j + i : ℕ) : ZMod 6)

lemma pascal_sum {R : Type*} [CommRing R] (n : ℕ) (F : ℕ → R) :
    ∑ j ∈ Finset.range (n+2), ((n+1).choose j : R) * F j =
      ∑ j ∈ Finset.range (n+1), (n.choose j : R) * F j
        + ∑ j ∈ Finset.range (n+1), (n.choose j : R) * F (j+1) := by
  rw [Finset.sum_range_succ' _ (n+1)]
  have h1 : ∀ j, ((n+1).choose (j+1) : R) * F (j+1)
      = (n.choose j : R) * F (j+1) + (n.choose (j+1) : R) * F (j+1) := by
    intro j; rw [Nat.choose_succ_succ', Nat.cast_add, add_mul]
  simp only [h1, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun j => (n.choose j : R) * F j) n]
  rw [Finset.sum_range_succ (fun j => (n.choose (j+1) : R) * F (j+1)) n]
  simp
  ring

lemma V_succ (n i : ℕ) : V (n+1) i = V n i + V n (i+1) := by
  unfold V
  rw [pascal_sum n (fun j => w0 ((j + i : ℕ) : ZMod 6))]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by rw [show j + 1 + i = j + (i+1) by omega])

lemma V_iter (n : ℕ) : ∀ i : ℕ, V n i = (Tm^[n] w0) (i : ZMod 6) := by
  induction n with
  | zero => intro i; simp [V]
  | succ n ih =>
    intro i
    rw [V_succ, ih, ih, Function.iterate_succ_apply']
    simp only [Tm]
    push_cast
    rfl

lemma a_mod3 (n : ℕ) (hn : 1 ≤ n) :
    ((a n : ℤ) : ZMod 3) = (Tm^[n] w0) 0 + (n : ZMod 3) := by
  have h4 : (4 : ZMod 3) = 1 := by decide
  have e1 : ((a n : ℤ) : ZMod 3) = 1 + ∑ k ∈ Finset.range n, (n.choose k : ZMod 3) * Gf (n - k) := by
    unfold a Gf
    push_cast
    simp only [h4, one_pow, mul_one]
  have e2 : ∑ k ∈ Finset.range n, (n.choose k : ZMod 3) * Gf (n - k)
      = ∑ k ∈ Finset.range n, (n.choose (k+1) : ZMod 3) * Gf (k+1) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    have h5 : n - (n - 1 - k) = k + 1 := by omega
    rw [h5]
    have h6 : n.choose (n - 1 - k) = n.choose (k+1) := by
      rw [show n - 1 - k = n - (k + 1) by omega, Nat.choose_symm (by omega : k + 1 ≤ n)]
    rw [h6]
  have e3 : 1 + ∑ k ∈ Finset.range n, (n.choose (k+1) : ZMod 3) * Gf (k+1)
      = ∑ j ∈ Finset.range (n+1), (n.choose j : ZMod 3) * Gf j := by
    rw [Finset.sum_range_succ']
    have : Gf 0 = 1 := by decide
    simp [this, add_comm]
  rw [e1, e2, e3]
  simp only [Gf_eq, mul_add, Finset.sum_add_distrib]
  have e4 : ∑ j ∈ Finset.range (n+1), (n.choose j : ZMod 3) * (if j = 1 then (1 : ZMod 3) else 0) = n := by
    simp [mul_ite, Finset.sum_ite_eq', Finset.mem_range]
    omega
  have e5 := V_iter n 0
  unfold V at e5
  simp only [add_zero, Nat.cast_zero] at e5
  rw [e4, e5]

def c3 (n : ℕ) : ZMod 3 := ((targetMod6 n : ℤ) : ZMod 3)

lemma P_small (n : ℕ) (h6 : 6 ≤ n) (h36 : n < 36) :
    (Tm^[n] w0) 0 + (n : ZMod 3) = c3 n := by
  interval_cases n <;> decide

lemma P_per : Tm^[36] w0 = Tm^[18] w0 := by decide

lemma P_all (n : ℕ) (hn : 6 ≤ n) : (Tm^[n] w0) 0 + (n : ZMod 3) = c3 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 36
    · exact P_small n hn h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 18 := ⟨n - 18, by omega⟩
      have h1 : Tm^[m + 18] w0 = Tm^[m] w0 := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 18 := ⟨m - 18, by omega⟩
        have : Tm^[k + 18 + 18] w0 = Tm^[k] (Tm^[36] w0) := by
          rw [← Function.iterate_add_apply]
        rw [this, P_per, ← Function.iterate_add_apply]
      rw [h1]
      have := ih m (by omega) (by omega)
      have e : c3 (m + 18) = c3 m := by
        unfold c3 targetMod6
        rw [show (m + 18) % 6 = m % 6 by omega]
      rw [e, ← this]
      have : ((m + 18 : ℕ) : ZMod 3) = (m : ZMod 3) := by
        push_cast
        have : (18 : ZMod 3) = 0 := by decide
        rw [this, add_zero]
      rw [this]

lemma a_mod2 (n : ℕ) (hn : 2 ≤ n) :
    ((a n : ℤ) : ZMod 2) = (1 - (n : ZMod 2)) ^ (n - 1) := by
  have h4 : (4 : ZMod 2) = 0 := by decide
  unfold a
  push_cast
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ', h4]
  rw [zero_pow (by positivity)]
  have : ∀ k ∈ Finset.range m, ((m+1).choose (k+1) : ZMod 2) * 0 ^ ((k+1) * (k+1+1))
      * (0 ^ (k+1) - ((m + 1 - (k+1) : ℕ) : ZMod 2)) ^ (m + 1 - (k+1) - 1) = 0 := by
    intro k _
    rw [zero_pow (by positivity)]; simp
  rw [Finset.sum_eq_zero this]
  simp

theorem main_aux (n : ℕ) (hn : 6 ≤ n) : a n ≡ targetMod6 n [ZMOD 6] := by
  have h3 : ((a n : ℤ) : ZMod 3) = ((targetMod6 n : ℤ) : ZMod 3) := by
    rw [a_mod3 n (by omega)]
    exact P_all n hn
  have h2 : ((a n : ℤ) : ZMod 2) = ((targetMod6 n : ℤ) : ZMod 2) := by
    rw [a_mod2 n (by omega)]
    unfold targetMod6
    rcases Nat.even_or_odd n with he | ho
    · have hp : (n : ZMod 2) = 0 := by
        obtain ⟨r, rfl⟩ := he; push_cast; rw [← two_mul]; have h2' : (2:ZMod 2) = 0 := by decide
        rw [h2', zero_mul]
      have : n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 4 := by obtain ⟨r, rfl⟩ := he; omega
      rcases this with h | h | h <;> simp [h, hp] <;> decide
    · have hp : (n : ZMod 2) = 1 := by
        obtain ⟨r, rfl⟩ := ho; push_cast; have h2' : (2:ZMod 2) = 0 := by decide
        rw [h2']; simp
      have : n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5 := by obtain ⟨r, rfl⟩ := ho; omega
      have hz : (0 : ZMod 2) ^ (n - 1) = 0 := zero_pow (by omega)
      rcases this with h | h | h <;> simp [h, hp, hz] <;> decide
  have d2 : ((2:ℕ):ℤ) ∣ a n - targetMod6 n :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; simp [h2])
  have d3 : ((3:ℕ):ℤ) ∣ a n - targetMod6 n :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; simp [h3])
  have d6 : (6 : ℤ) ∣ a n - targetMod6 n := by
    have := IsCoprime.mul_dvd (show IsCoprime (2:ℤ) 3 by norm_num) (by exact_mod_cast d2) (by exact_mod_cast d3)
    simpa using this
  exact Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp d6)

end OMA.S_oeis_a386657

theorem OMA.solution : type_of% @OMA.S_oeis_a386657.main := by
  intro n hn
  exact OMA.S_oeis_a386657.main_aux n hn
