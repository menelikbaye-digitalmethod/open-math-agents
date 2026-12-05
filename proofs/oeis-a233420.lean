import OMAStatements.S_oeis_a233420

open OMA.S_oeis_a233420

private theorem binary_square (l k : ℕ) (hk : 2^l ≤ k) (hk' : k < 2^(l+1)) :
    IsCSquare (k*(2^(l+1)+1)) := by
  have hp : 0 < 2^l := by positivity
  have hk0 : k ≠ 0 := by omega
  have he : Nat.log 2 k = l := (Nat.log_eq_iff (Or.inr ⟨by decide, hk0⟩)).mpr ⟨hk,hk'⟩
  exact ⟨k, by omega, by rw [he]⟩

private theorem dyadic_window (n : ℕ) (hn : 512 ≤ n) :
    ∃ l : ℕ, 4 ≤ 2^l ∧ 32*(2^l)^2 ≤ n ∧ n < 128*(2^l)^2 := by
  let l := Nat.log 4 (n/32)
  have hL : 4^l ≤ n/32 := Nat.pow_log_le_self 4 (by omega : n/32 ≠ 0)
  have hU : n/32 < 4^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hB : 2 ≤ l := by
    by_contra h
    have hl : l+1 ≤ 2 := by omega
    have hh := Nat.pow_le_pow_right (by decide : 0<4) hl
    norm_num at hh
    omega
  have hp : 4 ≤ 2^l := by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) hB
  have he : 4^l = (2^l)^2 := by
    rw [show (4:ℕ)=2^2 by decide, ← pow_mul, ← pow_mul, mul_comm]
  rw [he] at hL
  rw [pow_succ, he] at hU
  exact ⟨l,hp,by omega,by omega⟩

private theorem large_sum (n : ℕ) (hn : 512 ≤ n) :
    ∃ xs : List ℕ, xs.length ≤ 512 ∧ (∀ x ∈ xs, IsCSquare x) ∧ xs.sum = n := by
  obtain ⟨l, hB, hnL, hnU⟩ := dyadic_window n hn
  let b := 2^l
  change 4 ≤ b at hB
  change 32*b^2 ≤ n at hnL
  change n < 128*b^2 at hnU
  let a := 2*b
  have hA : a = 2*b := rfl
  have hA4 : 8 ≤ a := by omega
  let r := (n+2*a)%(a+1)
  let u := 2*a + (a+1-r)
  let q := (n+2*a)/(a+1)+1
  have hr : r < a+1 := Nat.mod_lt _ (by omega)
  have hu : 2*a ≤ u ∧ u ≤ 3*a+1 := by dsimp [u]; omega
  have hnu : n+u = (a+1)*q := by
    have h := Nat.mod_add_div (n+2*a) (a+1)
    change r + (a+1)*((n+2*a)/(a+1)) = n+2*a at h
    dsimp only [u,q]
    rw [mul_add,mul_one]
    omega
  have hqp : 2*u+b ≤ q := by
    have h1 : (2*u+b)*(a+1) ≤ (2*(3*a+1)+b)*(a+1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : 4*b ≤ b*b := Nat.mul_le_mul_right b hB
    have h3 : (2*u+b)*(a+1) ≤ n+u := by
      rw [hA] at h1 ⊢
      nlinarith only [h1,h2,hnL,hB,Nat.zero_le u]
    rw [hnu, mul_comm (a+1) q] at h3
    exact Nat.le_of_mul_le_mul_right h3 (by omega)
  have hqU : q < 66*b := by
    have h : (a+1)*q < (a+1)*(66*b) := by
      rw [← hnu,hA]
      have hU : u ≤ 6*b+1 := by omega
      nlinarith only [hnU,hU,hB,Nat.zero_le (b*b)]
    exact Nat.lt_of_mul_lt_mul_left h
  let v := q-2*u
  have hv : b ≤ v := by dsimp [v]; omega
  have hvU : v < 66*b := by dsimp [v]; omega
  have eq : u*(2*a+1)+v*(a+1)=n := by
    have hq : q=2*u+v := by dsimp [v]; omega
    rw [hq] at hnu
    nlinarith only [hnu]
  let k := u/2
  have hk : a ≤ k ∧ k < 2*a := by dsimp [k]; omega
  have hk' : a ≤ u-k ∧ u-k < 2*a := by dsimp [k]; omega
  let t := v/b
  let w := v%b
  have hbw : w < b := Nat.mod_lt _ (by omega)
  have ht : 0<t := Nat.div_pos hv (by omega)
  have htU : t < 66 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [mul_comm] using hvU)
  have hv_eq : v=b+w+(t-1)*b := by
    have h1 := Nat.mod_add_div v b
    change w+b*t=v at h1
    have ht' : t=(t-1)+1 := by omega
    have h2 : b*t = (t-1)*b+b := calc
      _ = b*((t-1)+1) := congrArg (fun z => b*z) ht'
      _ = _ := by ring
    omega
  have hpa : a=2^(l+1) := by rw [pow_succ']
  have hpa' : 2*a=2^((l+1)+1) := by rw [pow_succ',←hpa]
  have hpc (x : ℕ) (h₁ : a≤x) (h₂ : x<2*a) : IsCSquare (x*(2*a+1)) := by
    rw [hpa']
    exact binary_square (l+1) x (by rw [←hpa]; exact h₁) (by rw [←hpa']; exact h₂)
  have hqc (x : ℕ) (h₁ : b≤x) (h₂ : x<2*b) : IsCSquare (x*(a+1)) := by
    rw [hpa]
    exact binary_square l x h₁ (by rw [←hpa,hA]; exact h₂)
  let xs := k*(2*a+1) :: (u-k)*(2*a+1) :: (b+w)*(a+1) :: List.replicate (t-1) (b*(a+1))
  refine ⟨xs,?_,?_,?_⟩
  · simp only [xs,List.length_cons,List.length_replicate]
    omega
  · intro x hx
    simp only [xs,List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact hpc _ hk.1 hk.2
    · exact hpc _ hk'.1 hk'.2
    · exact hqc _ (by omega) (by omega)
    · have he := List.eq_of_mem_replicate hx
      rw [he]
      exact hqc _ (by omega) (by omega)
  · simp only [xs,List.sum_cons,List.sum_replicate,nsmul_eq_mul]
    have hu' : k+(u-k)=u := by omega
    have h : k*(2*a+1)+(u-k)*(2*a+1) = u*(2*a+1) := by rw [← add_mul,hu']
    have h' : (b+w)*(a+1)+(t-1)*(b*(a+1)) = v*(a+1) := by
      rw [← mul_assoc,←add_mul,← hv_eq]
    change k*(2*a+1)+((u-k)*(2*a+1)+((b+w)*(a+1)+(t-1)*(b*(a+1))))=n
    rw [← add_assoc, h, h', eq]

theorem OMA.solution : type_of% @OMA.S_oeis_a233420.main := by
  refine ⟨512, ?_⟩
  intro n _
  by_cases h : 512 ≤ n
  · obtain ⟨xs, hs, he, hn⟩ := large_sum n h
    exact ⟨xs, hs, fun x hx => Or.inr (he x hx), hn⟩
  · refine ⟨List.replicate n 1, by simp; omega, ?_, by simp⟩
    intro x hx
    exact Or.inl (List.eq_of_mem_replicate hx)