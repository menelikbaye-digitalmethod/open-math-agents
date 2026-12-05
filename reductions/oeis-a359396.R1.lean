import OMAStatements.S_oeis_a359396

namespace OMA.R_oeis_a359396_R1

open Filter

/-- Unbounded simultaneous prime values, without a condition on the next exponent. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → ∃ᶠ k : ℕ in atTop,
  ∀ j : ℕ, 1 ≤ j → j ≤ n → (k^j+2).Prime

/-- For a large prime modulus, recurrence transfers to each locally admissible class. -/
def H2 : Prop := ∀ n q r s : ℕ, 3 ≤ n → q.Prime → 2^(2*n) < q →
  (∀ j : ℕ, 1 ≤ j → j ≤ n → ¬ q ∣ r^j+2) →
  (∃ᶠ k : ℕ in atTop, k ≡ s [MOD q] ∧ ∀ j : ℕ, 1 ≤ j → j ≤ n → (k^j+2).Prime) →
  ∃ᶠ k : ℕ in atTop, k ≡ r [MOD q] ∧ ∀ j : ℕ, 1 ≤ j → j ≤ n → (k^j+2).Prime

lemma no_shared_root {n q r : ℕ} (hq : q.Prime) (hl : 2^(2*n)+2 < q)
    (ht : q ∣ r^(n+1)+2) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ n) : ¬ q ∣ r^j+2 := by
  intro divides
  let : Fact q.Prime := ⟨hq⟩
  have root {e : ℕ} (h : q ∣ r^e+2) : (r : ZMod q)^e = -2 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (r^e+2) q).mpr h
  let d := n+1-j
  have hd : 0 < d := by dsimp [d]; omega
  have hd' : d ≤ n := by dsimp [d]; omega
  have he : j+d = n+1 := by dsimp [d]; omega
  have hq2 : 2 < q := (Nat.le_add_left 2 _).trans_lt hl
  have ne : (2 : ZMod q) ≠ 0 := by
    exact_mod_cast fun h : ((2 : ℕ) : ZMod q) = 0 =>
      Nat.not_dvd_of_pos_of_lt (by decide : 0<2) hq2
        ((ZMod.natCast_eq_zero_iff 2 q).mp h)
  have hr : (r : ZMod q)^d = 1 := by
    apply mul_left_cancel₀ (show (r : ZMod q)^j ≠ 0 by rw [root divides]; exact neg_ne_zero.mpr ne)
    rw [← pow_add, he, mul_one, root ht, root divides]
  have two : (-2 : ZMod q)^d = 1 := by
    rw [← root divides, ← pow_mul, Nat.mul_comm, pow_mul, hr, one_pow]
  have twice : (2 : ZMod q)^(2*d) = 1 := calc
    (2 : ZMod q)^(2*d) = ((-2 : ZMod q)^2)^d := by rw [pow_mul]; ring
    _ = ((-2 : ZMod q)^d)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = 1 := by simp [two]
  have cong : 2^(2*d) ≡ 1 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
    simpa using twice
  have sm : 2^(2*d) < q := lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide : 0<2) (show 2*d ≤ 2*n by omega)) (by omega)
  have big : 1 < 2^(2*d) := Nat.one_lt_pow (by omega) (by decide)
  change 2^(2*d)%q = 1%q at cong
  rw [Nat.mod_eq_of_lt sm,Nat.mod_eq_of_lt (by omega : 1 < q)] at cong
  omega

lemma separating_class (n : ℕ) : ∃ q r : ℕ, q.Prime ∧ 2^(2*n) < q ∧
    q ∣ r^(n+1)+2 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ n → ¬ q ∣ r^j+2 := by
  let B := 2^(2*n)+2
  let u := 2^n*B.factorial^(n+1)
  have hu : 0 < u := by dsimp [u]; exact Nat.mul_pos (by positivity) (Nat.pow_pos (Nat.factorial_pos _))
  obtain ⟨q,hq,hdiv⟩ := Nat.exists_prime_and_dvd (show u+1 ≠ 1 by omega)
  have large : B < q := by
    by_contra! hsmall
    have hf := Nat.dvd_factorial hq.pos hsmall
    have du : q ∣ u := dvd_mul_of_dvd_right (dvd_pow hf (by omega : n+1 ≠ 0)) _
    have := (Nat.dvd_add_right du).mp hdiv
    exact hq.ne_one (Nat.dvd_one.mp this)
  let r := 2*B.factorial
  have eqn : r^(n+1)+2 = (u+1)*2 := by
    dsimp [r,u]
    rw [mul_pow, pow_succ 2]
    ring
  have ht : q ∣ r^(n+1)+2 := eqn ▸ dvd_mul_of_dvd_left hdiv 2
  exact ⟨q,r,hq,by dsimp [B] at large; omega,ht,fun _ hj hj' => no_shared_root hq large ht hj hj'⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359396.main := by
  intro many distribute n hn
  by_cases small : n ≤ 2
  · interval_cases n
    · refine ⟨5,?_,by norm_num⟩
      intro j hj hle
      interval_cases j <;> decide
    · refine ⟨9,?_,by norm_num⟩
      intro j hj hle
      interval_cases j <;> decide
  have hn3 : 3 ≤ n := by omega
  obtain ⟨q,r,hq,large,divides,admissible⟩ := separating_class n
  let P (k : ℕ) := ∀ j : ℕ, 1 ≤ j → j ≤ n → (k^j+2).Prime
  have some_class : ∃ᶠ k : ℕ in atTop, ∃ s : Fin q, k ≡ s.val [MOD q] ∧ P k := by
    apply (many n hn3).mono
    intro k hk
    exact ⟨⟨k%q,Nat.mod_lt _ hq.pos⟩, by simp [Nat.ModEq],hk⟩
  obtain ⟨s,hs⟩ := frequently_exists.mp some_class
  obtain ⟨k,hk,cong,prime⟩ := frequently_atTop.mp
    (distribute n q r s.val hn3 hq large admissible hs) (q+1)
  have d : q ∣ k^(n+1)+2 := (((cong.pow (n+1)).add_right 2).dvd_iff dvd_rfl).mpr divides
  have le : k ≤ k^(n+1) := Nat.le_self_pow (by omega : n+1 ≠ 0) k
  exact ⟨k,prime,Nat.not_prime_of_dvd_of_lt d hq.two_le (by omega)⟩

end OMA.R_oeis_a359396_R1
