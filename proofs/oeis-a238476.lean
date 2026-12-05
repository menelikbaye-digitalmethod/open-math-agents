import OMAStatements.S_oeis_a238476

open OMA.S_oeis_a238476

private theorem trace_forward (m l : ℕ) (hm : m % 2 = 1)
    (h : ∀ j ∈ Finset.Icc 1 l, collatz^[j] m % 2 = 0) :
    3 * m + 1 = 2 ^ l * collatz^[l + 1] m := by
  induction l with
  | zero =>
    have hm' : m % 2 ≠ 0 := by omega
    simp [collatz, hm']
  | succ l ih =>
    have he := h (l+1) (Finset.mem_Icc.mpr (by omega))
    have hp := ih (fun j hj => h j (Finset.mem_Icc.mpr (by
      have := Finset.mem_Icc.mp hj
      omega)))
    rw [Function.iterate_succ_apply', collatz, if_pos he,
      pow_succ, mul_assoc]
    rw [show 2 * (collatz^[l+1] m / 2) = collatz^[l+1] m by omega]
    exact hp

private theorem even_blocks (l v : ℕ) :
    collatz^[l] (2^l*v) = v := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply, pow_succ,
      show (2 : ℕ)^l * 2 * v = 2 * (2^l*v) by ring, collatz]
    simp [ih]

private theorem trace_reverse (m l v : ℕ) (hm : m % 2 = 1)
    (he : 3*m+1 = 2^l*v) :
    (∀ j ∈ Finset.Icc 1 l, collatz^[j] m % 2 = 0) ∧ collatz^[l+1] m = v := by
  have hfirst (k : ℕ) : collatz^[k+1] m = collatz^[k] (3*m+1) := by
    rw [Function.iterate_succ_apply, collatz, if_neg (by omega)]
  constructor
  · intro j hj
    have ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
    have hh : 3*m+1 = 2^(j-1) * (2^(l-(j-1))*v) := by
      rw [he, ← mul_assoc, ← pow_add, show j-1+(l-(j-1)) = l by omega]
    rw [show j = j-1+1 by omega, hfirst, hh, even_blocks]
    have hp : 2^(l-(j-1)) = 2 * 2^(l-j) := by
      rw [show l-(j-1) = l-j+1 by omega, pow_succ, mul_comm]
    rw [hp, mul_assoc]
    simp
  · rw [hfirst, he, even_blocks]

private theorem pow_mod_three {n : ℕ} (hn : 1 ≤ n) : (2^(2*n-1) : ℕ) % 3 = 2 := by
  rw [show 2*n-1 = 2*(n-1)+1 by omega, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

private theorem linear_rel {n : ℕ} (k : ℕ) (hn : 1 ≤ n) :
    3 * Mo n k + 1 = (2^(2*n-1) : ℤ) * (6*(k:ℤ)-1) := by
  have hp : (2^(2*n-1) : ℤ) % 3 = 2 := by exact_mod_cast pow_mod_three hn
  have hdiv : 3 * (((2^(2*n-1) : ℤ) + 1) / 3) = (2^(2*n-1) : ℤ) + 1 := by omega
  have h4 : (2^(2*n) : ℤ) = 2^(2*n-1) * 2 := by
    rw [← pow_succ, show 2*n-1+1 = 2*n by omega]
  unfold Mo
  rw [h4]
  linear_combination -hdiv

private theorem indexed_trace {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (h : (m:ℤ) = Mo n k) :
    Follows n m ∧ (collatz^[2*n] m : ℤ) = 6*(k:ℤ)-1 := by
  let v := 6*k-1
  have hv : (v:ℤ) = 6*(k:ℤ)-1 := by
    unfold v
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  have he : 3*m+1 = 2^(2*n-1)*v := by
    exact_mod_cast (show (3*(m:ℤ)+1 : ℤ) = (2^(2*n-1) : ℤ) * (v : ℤ) by
      rw [h, linear_rel k hn, hv])
  have hp : 2^(2*n-1) = 2 * (2^(2*n-2)) := by
    rw [show 2*n-1 = 2*n-2+1 by omega, pow_succ, mul_comm]
  have hm : m%2 = 1 := by rw [hp, mul_assoc] at he; omega
  obtain ⟨hprefix, hend⟩ := trace_reverse m (2*n-1) v hm he
  rw [show 2*n-1+1 = 2*n by omega] at hend
  refine ⟨⟨hm, hprefix, ?_⟩, ?_⟩
  · rw [hend]
    dsimp [v]
    omega
  · rw [hend, hv]

theorem OMA.solution : type_of% @OMA.S_oeis_a238476.main := by
  intro n hn
  refine ⟨?_, fun k hk m hm => (indexed_trace hn hk hm).2⟩
  intro m
  constructor
  · rintro ⟨hodd, hprefix, hend⟩
    let v := collatz^[2*n] m
    have he : 3*m+1 = 2^(2*n-1)*v := by
      have := trace_forward m (2*n-1) hodd hprefix
      rwa [show 2*n-1+1 = 2*n by omega] at this
    have hmod := congrArg (fun x : ℕ => x % 3) he
    have hl : (3*m+1)%3 = 1 := by omega
    rw [hl, Nat.mul_mod, pow_mod_three hn] at hmod
    change v % 2 = 1 at hend
    let k := v/6+1
    have hkv : (v:ℤ) = 6*(k:ℤ)-1 := by
      dsimp [k]
      omega
    have hz : 3*(m:ℤ)+1 = (2^(2*n-1) : ℤ)*(v:ℤ) := by exact_mod_cast he
    have hrel := linear_rel k hn
    rw [hkv, ← hrel] at hz
    exact ⟨k, by dsimp [k]; omega, by omega⟩
  · rintro ⟨k, hk, h⟩
    exact (indexed_trace hn hk h).1
