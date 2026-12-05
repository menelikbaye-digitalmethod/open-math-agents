import OMAStatements.S_oeis_a268037

/-!
We construct numbers of the form `k = 2 (z² - 1)` with `z = 2^e x` and
`z - 1 = 3^t y`. A finite union bound lets us choose `x`, `y`, and `z + 1`
squarefree and coprime to 6. Taking `e + 1` to be a power of 3 and `t + 1`
to be a power of 2 makes the two divisor counts powers of the required primes
up to a factor of 2. The size bound in the sieve controls the exponents.
-/

namespace Proof_S_oeis_a268037

private def badAt (a b X p : ℕ) : Finset ℕ :=
  (Finset.range X).filter fun n => p.Prime ∧ p ^ 2 ∣ a * n + b

private def bad (a b X Q : ℕ) : Finset ℕ :=
  (Finset.Ico 5 Q).biUnion fun p => badAt a b X p

private lemma card_badAt {a b X p : ℕ} (h : (p ^ 2).Coprime a) :
    (badAt a b X p).card ≤ X / (p ^ 2) + 1 := by
  rw [← Finset.card_range (X / (p ^ 2) + 1)]
  apply Finset.card_le_card_of_injOn (fun n => n / p ^ 2)
  · intro n hn
    have hn' := (Finset.mem_filter.mp (show n ∈ badAt a b X p from hn)).1
    have hle := Nat.div_le_div_right (Finset.mem_range.mp hn').le (c := p ^ 2)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  · intro n hn m hm heq
    have hn' := (Finset.mem_filter.mp (show n ∈ badAt a b X p from hn)).2.2
    have hm' := (Finset.mem_filter.mp (show m ∈ badAt a b X p from hm)).2.2
    have hmod := (Nat.modEq_zero_iff_dvd.mpr hn').trans
      (Nat.modEq_zero_iff_dvd.mpr hm').symm
    have hnm := Nat.ModEq.cancel_left_of_coprime h
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl b) hmod)
    exact Nat.ext_div_modEq heq hnm

-- Use the telescoping bound 1/p² ≤ 1/(p-1) - 1/p.
private lemma card_bad {a b X Q : ℕ} (hQ : 5 ≤ Q)
    (h : ∀ p, p.Prime → 5 ≤ p → (p ^ 2).Coprime a) :
    ((bad a b X Q).card : ℚ) ≤ (X : ℚ) / 4 + Q := by
  have hterm (p : ℕ) (hp : p ∈ Finset.Ico 5 Q) :
      ((badAt a b X p).card : ℚ) ≤
        (X : ℚ) / ((p : ℚ) - 1) - (X : ℚ) / p + 1 := by
    have hp5 : (5 : ℚ) ≤ p := by exact_mod_cast (Finset.mem_Ico.mp hp).1
    have hp0 : (0 : ℚ) < p := by linarith
    have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    have hX : (0 : ℚ) ≤ X := by positivity
    have heq : (X : ℚ) / ((p : ℚ) - 1) - (X : ℚ) / p =
        (X : ℚ) / (((p : ℚ) - 1) * p) := by
      field_simp
      ring
    rw [heq]
    by_cases hprime : p.Prime
    · have hc : ((badAt a b X p).card : ℚ) ≤ ((X / p ^ 2 : ℕ) : ℚ) + 1 := by
        exact_mod_cast card_badAt (b := b) (X := X) (h p hprime (Finset.mem_Ico.mp hp).1)
      have hd : ((X / p ^ 2 : ℕ) : ℚ) ≤ (X : ℚ) / (p : ℚ) ^ 2 := by
        apply (le_div_iff₀ (pow_pos hp0 2)).mpr
        exact_mod_cast Nat.div_mul_le_self X (p ^ 2)
      have he := div_le_div_of_nonneg_left hX (mul_pos hp1 hp0)
        (show ((p : ℚ) - 1) * p ≤ (p : ℚ) ^ 2 by nlinarith)
      linarith
    · simp [badAt, hprime]
      positivity
  have hsum : (∑ p ∈ Finset.Ico 5 Q, ((badAt a b X p).card : ℚ)) ≤
      (X : ℚ) / 4 + Q := by
    calc
      _ ≤ ∑ p ∈ Finset.Ico 5 Q,
          ((X : ℚ) / ((p : ℚ) - 1) - (X : ℚ) / p + 1) :=
        Finset.sum_le_sum hterm
      _ = ((X : ℚ) / 4 - (X : ℚ) / ((Q : ℚ) - 1)) + (Q - 5 : ℕ) := by
        have ht := Finset.sum_Ico_sub (fun p : ℕ => -((X : ℚ) / ((p : ℚ) - 1))) hQ
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, neg_sub_neg,
          Nat.cast_ofNat] at ht
        rw [Finset.sum_add_distrib, ht]
        norm_num
      _ ≤ _ := by
        have hQ' : (5 : ℚ) ≤ Q := by exact_mod_cast hQ
        have hpos : (0 : ℚ) ≤ (X : ℚ) / ((Q : ℚ) - 1) := by
          exact div_nonneg (by positivity) (by linarith)
        have hsub : ((Q - 5 : ℕ) : ℚ) ≤ Q := by exact_mod_cast Nat.sub_le Q 5
        linarith
  apply le_trans _ hsum
  exact_mod_cast (Finset.card_biUnion_le (s := Finset.Ico 5 Q) (t := badAt a b X))

-- There are at most 3(256L/4 + 16L) = 240L excluded parameters among 256L.
private lemma squarefree_linear {L : ℕ} (hL : 0 < L) (a b : Fin 3 → ℕ)
    (hcop : ∀ i p, p.Prime → 5 ≤ p → (p ^ 2).Coprime (a i))
    (hsmall : ∀ i n, n < 256 * L → ¬2 ∣ a i * n + b i ∧ ¬3 ∣ a i * n + b i)
    (hsize : ∀ i n, n < 256 * L → 0 < a i * n + b i ∧ a i * n + b i < (16 * L) ^ 2) :
    ∃ n < 256 * L, ∀ i, Squarefree (a i * n + b i) := by
  classical
  let X := 256 * L
  let Q := 16 * L
  let s := (Finset.univ : Finset (Fin 3)).biUnion fun i => bad (a i) (b i) X Q
  have hQ : 5 ≤ Q := by dsimp [Q]; omega
  have hs : s.card < X := by
    have h₁ : (s.card : ℚ) ≤ ∑ i : Fin 3, ((bad (a i) (b i) X Q).card : ℚ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin 3)))
        (t := fun i => bad (a i) (b i) X Q))
    have h₂ : (∑ i : Fin 3, ((bad (a i) (b i) X Q).card : ℚ)) ≤
        ∑ _i : Fin 3, ((X : ℚ) / 4 + Q) :=
      Finset.sum_le_sum (fun i _ => card_bad hQ (hcop i))
    simp at h₂
    have hL' : (0 : ℚ) < L := by exact_mod_cast hL
    have : (s.card : ℚ) < X := by
      simp only [X, Q, Nat.cast_mul, Nat.cast_ofNat] at h₂ ⊢
      linarith
    exact_mod_cast this
  have hn : ∃ n ∈ Finset.range X, n ∉ s := by
    by_contra! hh
    have hc := Finset.card_le_card hh
    rw [Finset.card_range] at hc
    omega
  obtain ⟨n, hn, hns⟩ := hn
  have hnX := Finset.mem_range.mp hn
  refine ⟨n, hnX, fun i => Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
  intro p hp hd
  by_cases h5 : 5 ≤ p
  · have hpos := (hsize i n hnX).1
    have hlt := (hsize i n hnX).2
    have hpd := Nat.le_of_dvd hpos hd
    have hpQ : p < Q := by
      by_contra! hh
      have hpq := Nat.pow_le_pow_left hh 2
      exact (not_le_of_gt hlt) (hpq.trans (by simpa only [pow_two] using hpd))
    apply hns
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_Ico.mpr ⟨h5, hpQ⟩, Finset.mem_filter.mpr
        ⟨hn, hp, by simpa only [pow_two] using hd⟩⟩⟩
  · have hp23 : p = 2 ∨ p = 3 := by
      have hp2 := hp.two_le
      interval_cases p <;> first | omega | norm_num at hp
    have hpd := dvd_trans (dvd_mul_right p p) hd
    rcases hp23 with rfl | rfl
    · exact (hsmall i n hnX).1 hpd
    · exact (hsmall i n hnX).2 hpd

private lemma coprime_coefficient {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (u v : ℕ) :
    (p ^ 2).Coprime (2 ^ u * 3 ^ v) := by
  have hp2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hp3 : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  exact ((hp2.pow_right u).mul_right (hp3.pow_right v)).pow_left 2

private lemma small_divisors_affine {a b d : ℕ} (ha : d ∣ a) (hb : ¬ d ∣ b) (n : ℕ) :
    ¬ d ∣ a * n + b := by
  intro hd
  have h := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left ha n)
  have h' := Nat.modEq_zero_iff_dvd.mpr hd
  exact hb (Nat.modEq_zero_iff_dvd.mp (h.add_left_cancel (by simpa using h')))

-- Solve 2^e x ≡ 1 + 3^t modulo 3^(t+1) and choose an odd representative.
private lemma starting_values {e t : ℕ} (he : 0 < e) (ht : 0 < t) :
    ∃ x y : ℕ, 0 < x ∧ x < 2 * 3 ^ (t + 1) ∧
      2 ^ e * x = 3 ^ t * y + 1 ∧ 0 < y ∧
      (¬2 ∣ x) ∧ (¬3 ∣ x) ∧ (¬2 ∣ y) ∧ (¬3 ∣ y) ∧
      (¬2 ∣ 2 ^ e * x + 1) ∧ (¬3 ∣ 2 ^ e * x + 1) := by
  let m := 3 ^ (t + 1)
  have hm : 0 < m := by dsimp [m]; positivity
  have hm2 : ¬ 2 ∣ m := fun h => by
    have := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ 3 ^ (t + 1) from h)
    norm_num at this
  have hmOdd : m % 2 = 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hm2
    omega
  let u := (m + 1) / 2
  have hu : 2 * u = m + 1 := by dsimp [u]; omega
  let c := 1 + 3 ^ t
  have hc : c < m := by
    have ht0 : 0 < 3 ^ t := by positivity
    dsimp [c, m]
    rw [pow_succ]
    omega
  let r := c * u ^ e % m
  have hr : r < m := Nat.mod_lt _ hm
  let x := if r % 2 = 0 then r + m else r
  have hxmod : x ≡ c * u ^ e [MOD m] := by
    have hxr : x ≡ r [MOD m] := by
      dsimp [x]
      split
      · simp
      · rfl
    exact hxr.trans (Nat.mod_modEq _ _)
  have hxOdd : x % 2 = 1 := by
    dsimp [x]
    split
    · omega
    · omega
  have hxlt : x < 2 * m := by
    dsimp [x]
    split <;> omega
  have hmod : 2 ^ e * x ≡ c [MOD m] := by
    have h2u : 2 * u ≡ 1 [MOD m] := by rw [hu]; simp
    calc
      2 ^ e * x ≡ 2 ^ e * (c * u ^ e) [MOD m] := hxmod.mul_left _
      _ = c * (2 * u) ^ e := by rw [mul_pow]; ring
      _ ≡ c [MOD m] := by simpa using (h2u.pow e).mul_left c
  let y := 1 + 3 * (2 ^ e * x / m)
  have hsum : 2 ^ e * x = 3 ^ t * y + 1 := by
    have h := Nat.mod_add_div (2 ^ e * x) m
    rw [Nat.mod_eq_of_modEq hmod hc] at h
    rw [← h]
    dsimp only [y, c, m]
    rw [pow_succ]
    ring
  have hd2 : 2 ∣ 2 ^ e * x := dvd_mul_of_dvd_left
    (dvd_pow_self 2 (by omega : e ≠ 0)) _
  have hd3 : 3 ∣ 3 ^ t := dvd_pow_self 3 (by omega : t ≠ 0)
  refine ⟨x, y, by omega, hxlt, hsum, by dsimp [y]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero, hxOdd]
    decide
  · intro hx
    have h₁ := dvd_mul_of_dvd_right hx (2 ^ e)
    have h₂ := dvd_mul_of_dvd_left hd3 y
    rw [hsum, Nat.dvd_iff_mod_eq_zero] at h₁
    rw [Nat.dvd_iff_mod_eq_zero] at h₂
    omega
  · intro hy
    have h₁ := dvd_mul_of_dvd_right hy (3 ^ t)
    rw [hsum, Nat.dvd_iff_mod_eq_zero] at hd2
    rw [Nat.dvd_iff_mod_eq_zero] at h₁
    omega
  · dsimp [y]
    omega
  · rw [Nat.dvd_iff_mod_eq_zero] at hd2 ⊢
    omega
  · have h₁ := dvd_mul_of_dvd_left hd3 y
    rw [hsum, Nat.dvd_iff_mod_eq_zero]
    rw [Nat.dvd_iff_mod_eq_zero] at h₁
    omega

private lemma squarefree_values {e t : ℕ} (he : 0 < e) (ht : 0 < t) :
    let L := 2 ^ e * (2 * 3 ^ (t + 1))
    ∃ x y : ℕ, 2 ^ e * x = 3 ^ t * y + 1 ∧
      Squarefree x ∧ Squarefree y ∧ Squarefree (2 ^ e * x + 1) ∧
      (¬2 ∣ x) ∧ (¬2 ∣ y) ∧ (¬3 ∣ y) ∧ (¬2 ∣ 2 ^ e * x + 1) ∧ (¬3 ∣ 2 ^ e * x + 1) ∧
      x < 256 * L ^ 2 ∧ y < 256 * L ^ 2 ∧ 2 ^ e * x + 1 < 256 * L ^ 2 := by
  obtain ⟨x₀, y₀, hx₀, hxM, hxy, hy₀, hx2, hx3, hy2, hy3, hw2, hw3⟩ :=
    starting_values he ht
  let M := 2 * 3 ^ (t + 1)
  let L := 2 ^ e * M
  let a : Fin 3 → ℕ := ![M, 2 ^ e * 6, L]
  let b : Fin 3 → ℕ := ![x₀, y₀, 2 ^ e * x₀ + 1]
  let x (n : ℕ) := M * n + x₀
  let y (n : ℕ) := 2 ^ e * 6 * n + y₀
  let w (n : ℕ) := L * n + (2 ^ e * x₀ + 1)
  have hL : 0 < L := by dsimp [L, M]; positivity
  have he2 : 2 ≤ 2 ^ e := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ e))
  have hcop (i : Fin 3) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
      (p ^ 2).Coprime (a i) := by
    fin_cases i
    · simpa [a, M] using coprime_coefficient hp h5 1 (t + 1)
    · simpa [a, pow_succ, mul_assoc] using coprime_coefficient hp h5 (e + 1) 1
    · simpa [a, L, M, pow_succ, mul_assoc] using coprime_coefficient hp h5 (e + 1) (t + 1)
  have hd2 (i : Fin 3) : 2 ∣ a i := by
    fin_cases i
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (by decide : 2 ∣ 6) _
    · exact dvd_mul_of_dvd_right (dvd_mul_right 2 _) _
  have hd3 (i : Fin 3) : 3 ∣ a i := by
    have ht3 : 3 ∣ 3 ^ (t + 1) := dvd_pow_self _ (by omega)
    fin_cases i
    · exact dvd_mul_of_dvd_right ht3 _
    · exact dvd_mul_of_dvd_right (by decide : 3 ∣ 6) _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ht3 2) _
  have hsmall (i : Fin 3) (n : ℕ) :
      (¬2 ∣ a i * n + b i) ∧ (¬3 ∣ a i * n + b i) := by
    have hb : (¬2 ∣ b i) ∧ (¬3 ∣ b i) := by
      fin_cases i
      · exact ⟨hx2, hx3⟩
      · exact ⟨hy2, hy3⟩
      · exact ⟨hw2, hw3⟩
    exact ⟨small_divisors_affine (hd2 i) hb.1 n, small_divisors_affine (hd3 i) hb.2 n⟩
  have hz (n : ℕ) : 2 ^ e * x n = 3 ^ t * y n + 1 := by
    dsimp [x, M, y]
    rw [pow_succ]
    calc
      _ = 3 ^ t * (2 ^ e * 6 * n) + 2 ^ e * x₀ := by ring
      _ = _ := by rw [hxy]; ring
  have hw (n : ℕ) : w n = 2 ^ e * x n + 1 := by dsimp [w, x, L]; ring
  have hbound (n : ℕ) (hn : n < 256 * L) :
      x n < (16 * L) ^ 2 ∧ y n < (16 * L) ^ 2 ∧ w n < (16 * L) ^ 2 := by
    have hMn := Nat.mul_le_mul_left M (show n + 1 ≤ 256 * L by omega)
    rw [Nat.mul_add, mul_one] at hMn
    have hxstep : x n + 1 ≤ M * (256 * L) := by
      dsimp [x]
      change x₀ < M at hxM
      omega
    have hzstep := Nat.mul_le_mul_left (2 ^ e) hxstep
    rw [Nat.mul_add, mul_one, ← mul_assoc] at hzstep
    change 2 ^ e * x n + 2 ^ e ≤ L * (256 * L) at hzstep
    have hwb : w n < (16 * L) ^ 2 := by
      rw [hw, show (16 * L) ^ 2 = L * (256 * L) by ring]
      omega
    have hxle : x n ≤ 2 ^ e * x n := by
      simpa using (Nat.mul_le_mul_right (x n) (show 1 ≤ 2 ^ e by omega))
    have hyle : y n ≤ 3 ^ t * y n := by
      simpa using (Nat.mul_le_mul_right (y n) (Nat.one_le_pow t 3 (by decide)))
    rw [hw] at hwb
    exact ⟨by omega, by have := hz n; omega, by rwa [hw]⟩
  have hsize (i : Fin 3) (n : ℕ) (hn : n < 256 * L) :
      0 < a i * n + b i ∧ a i * n + b i < (16 * L) ^ 2 := by
    obtain ⟨h₁, h₂, h₃⟩ := hbound n hn
    fin_cases i
    · exact ⟨by dsimp [a, b]; omega, h₁⟩
    · exact ⟨by dsimp [a, b]; omega, h₂⟩
    · exact ⟨by dsimp [a, b]; omega, h₃⟩
  obtain ⟨n, hn, hsf⟩ := squarefree_linear hL a b hcop (fun i n _ => hsmall i n) hsize
  obtain ⟨h₁, h₂, h₃⟩ := hbound n hn
  rw [hw] at h₃
  have h₀ (u : ℕ) : (16 * u) ^ 2 = 256 * u ^ 2 := by ring
  rw [h₀] at h₁ h₂ h₃
  have hsw : Squarefree (2 ^ e * x n + 1) := hw n ▸ (hsf 2 : Squarefree (w n))
  have h2w : ¬2 ∣ 2 ^ e * x n + 1 := hw n ▸ ((hsmall 2 n).1 : ¬2 ∣ w n)
  have h3w : ¬3 ∣ 2 ^ e * x n + 1 := hw n ▸ ((hsmall 2 n).2 : ¬3 ∣ w n)
  exact ⟨x n, y n, hz n, hsf 0, hsf 1, hsw, (hsmall 0 n).1, (hsmall 1 n).1,
    (hsmall 1 n).2, h2w, h3w, h₁, h₂, h₃⟩

-- Prime factors at least 2^32 each supply 32 to the size exponent.
private lemma count_primeFactors {n E : ℕ} (hn : 0 < n)
    (hbound : n ≤ 2 ^ (7 * E)) (hE : 2 ^ 37 ≤ E) :
    4 * n.primeFactors.card ≤ E := by
  let large := n.primeFactors.filter (fun p => 2 ^ 32 ≤ p)
  let small := n.primeFactors.filter (fun p => ¬ 2 ^ 32 ≤ p)
  have hsmall : small.card ≤ 2 ^ 32 := by
    rw [← Finset.card_range (2 ^ 32)]
    exact Finset.card_le_card fun p hp =>
      Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hp).2)
  have hlarge : (2 ^ 32) ^ large.card ≤ n := calc
    _ = ∏ _p ∈ large, (2 ^ 32 : ℕ) := by simp
    _ ≤ ∏ p ∈ large, p :=
      Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2
    _ ≤ n := Nat.le_of_dvd hn
      ((Finset.prod_dvd_prod_of_subset large n.primeFactors id
        (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n))
  rw [← pow_mul] at hlarge
  have hlog : 32 * large.card ≤ 7 * E :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hlarge.trans hbound)
  have hsum : large.card + small.card = n.primeFactors.card :=
    Finset.card_filter_add_card_filter_not _
  norm_num at hsmall hE
  omega

private lemma card_divisors_squarefree_pow {n k : ℕ} (hn : Squarefree n) (hk : k ≠ 0) :
    (n ^ k).divisors.card = (k + 1) ^ n.primeFactors.card := by
  rw [Nat.card_divisors (pow_ne_zero _ hn.ne_zero), Nat.primeFactors_pow n hk]
  calc
    _ = ∏ _p ∈ n.primeFactors, (k + 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      have h := Nat.factorization_eq_one_of_squarefree hn
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      simp [Nat.factorization_pow, h]
    _ = _ := by simp

private lemma card_divisors_squarefree {n : ℕ} (hn : Squarefree n) :
    n.divisors.card = 2 ^ n.primeFactors.card := by
  simpa using card_divisors_squarefree_pow hn (by decide : 1 ≠ 0)

private lemma card_divisors_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp]
  simp

private lemma eight_mul_le_three_pow {a : ℕ} (ha : 3 ≤ a) : 8 * a ≤ 3 ^ a := by
  induction a with
  | zero => omega
  | succ a ih =>
    rw [pow_succ]
    by_cases h : a < 3
    · have : a = 2 := by omega
      subst a
      decide
    · have := ih (by omega)
      omega

private lemma bound_construction {e t E : ℕ} (he : e + 1 = E) (ht : t + 1 ≤ E)
    (hE : 8 ≤ E) :
    256 * (2 ^ e * (2 * 3 ^ (t + 1))) ^ 2 ≤ 2 ^ (7 * E) := by
  have hM : 2 * 3 ^ (t + 1) ≤ 2 ^ (1 + 2 * (t + 1)) := calc
    _ ≤ 2 * (2 ^ 2) ^ (t + 1) :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _)
    _ = _ := by
      rw [pow_add (2 : ℕ) 1 (2 * (t + 1)), pow_one, pow_mul (2 : ℕ) 2 (t + 1)]
  have hL : 2 ^ e * (2 * 3 ^ (t + 1)) ≤ 2 ^ (3 * E) := calc
    _ ≤ 2 ^ e * 2 ^ (1 + 2 * (t + 1)) := Nat.mul_le_mul_left _ hM
    _ = 2 ^ (e + (1 + 2 * (t + 1))) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 256 * (2 ^ (3 * E)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 2)
    _ = 2 ^ (8 + 3 * E * 2) := by rw [← pow_mul, pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

lemma arbitrarily_large (N : ℕ) :
    ∃ k : ℕ, N < k ∧ 0 < k ∧ (k + 2).divisors.card ∣ k ∧ k.divisors.card ∣ k + 2 := by
  let a := N + 30
  let E := 3 ^ a
  let e := E - 1
  let b := Nat.log 2 E
  let t := 2 ^ b - 1
  have hE : 2 ^ 37 ≤ E := calc
    _ ≤ 3 ^ 30 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega)
  have hEight : 8 ≤ E := (by decide : 8 ≤ 2 ^ 37).trans hE
  have hEN : N + 30 < E := Nat.lt_pow_self (by decide)
  have he : 0 < e := by dsimp [e]; omega
  have heE : e + 1 = E := by dsimp [e]; omega
  have haE : 8 * a ≤ E := eight_mul_le_three_pow (by dsimp [a]; omega)
  have hbE : 2 ^ b ≤ E := Nat.pow_log_le_self 2 (by omega)
  have hEb : E < 2 * 2 ^ b := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) E
    simpa only [Nat.succ_eq_add_one, pow_succ, mul_comm] using h
  have hblt : b < 2 ^ b := Nat.lt_pow_self (by decide)
  have ht : 0 < t := by dsimp [t]; omega
  have htb : t + 1 = 2 ^ b := by dsimp [t]; omega
  obtain ⟨x, y, hxy, hsx, hsy, hsw, hx2, hy2, hy3, hw2, hw3, hxb, hyb, hwb⟩ :=
    squarefree_values he ht
  let z := 2 ^ e * x
  let w := z + 1
  let k := 2 * (3 ^ t * (y * w))
  have hz : z = 3 ^ t * y + 1 := hxy
  have hzw : w = 3 ^ t * y + 2 := by
    change z + 1 = _
    omega
  have hB := bound_construction heE (htb.le.trans hbE) hEight
  have hcx := count_primeFactors (Nat.pos_of_ne_zero hsx.ne_zero) (hxb.le.trans hB) hE
  have hcy := count_primeFactors (Nat.pos_of_ne_zero hsy.ne_zero) (hyb.le.trans hB) hE
  have hcw : 4 * w.primeFactors.card ≤ E :=
    count_primeFactors (Nat.pos_of_ne_zero hsw.ne_zero) (hwb.le.trans hB) hE
  have hxexp : a + x.primeFactors.card ≤ t := by omega
  have hywexp : 1 + b + y.primeFactors.card + w.primeFactors.card ≤ 2 * e + 1 := by omega
  have hyw : y.Coprime w := by
    apply Nat.coprime_of_dvd
    intro p hp hpy hpw
    have hd : p ∣ 3 ^ t * y := dvd_mul_of_dvd_right hpy _
    have hpd : p ∣ 2 := by
      have hmod := Nat.modEq_zero_iff_dvd.mpr hd
      have hwmod := Nat.modEq_zero_iff_dvd.mpr hpw
      rw [hzw] at hwmod
      exact Nat.modEq_zero_iff_dvd.mp (hmod.add_left_cancel (by simpa using hwmod))
    have hp2 : p = 2 := by
      have := Nat.le_of_dvd (by decide : 0 < 2) hpd
      have := hp.two_le
      omega
    exact hy2 (hp2 ▸ hpy)
  have hp2x : (2 : ℕ).Coprime x := Nat.prime_two.coprime_iff_not_dvd.mpr hx2
  have hp2y : (2 : ℕ).Coprime y := Nat.prime_two.coprime_iff_not_dvd.mpr hy2
  have hp2w : (2 : ℕ).Coprime w := Nat.prime_two.coprime_iff_not_dvd.mpr hw2
  have hp3y : (3 : ℕ).Coprime y := Nat.prime_three.coprime_iff_not_dvd.mpr hy3
  have hp3w : (3 : ℕ).Coprime w := Nat.prime_three.coprime_iff_not_dvd.mpr hw3
  have hp23 : (2 : ℕ).Coprime 3 := by decide
  have hkz : k + 2 = 2 * z ^ 2 := by
    dsimp only [k]
    rw [hzw, hz]
    ring
  have hkadd : k + 2 = 2 ^ (2 * e + 1) * x ^ 2 := by
    rw [hkz]
    dsimp only [z]
    rw [mul_pow, ← pow_mul (2 : ℕ) e 2, Nat.mul_comm e 2, pow_succ (2 : ℕ) (2 * e)]
    ring
  have hkcard : k.divisors.card = 2 ^ (1 + b + y.primeFactors.card + w.primeFactors.card) := by
    change (2 * (3 ^ t * (y * w))).divisors.card = _
    rw [((hp23.pow_right t).mul_right (hp2y.mul_right hp2w)).card_divisors_mul,
      ((hp3y.mul_right hp3w).pow_left t).card_divisors_mul, hyw.card_divisors_mul,
      card_divisors_prime_pow Nat.prime_three, card_divisors_squarefree hsy,
      card_divisors_squarefree (show Squarefree w from hsw), htb,
      show (2 : ℕ).divisors.card = 2 by decide]
    simp only [pow_add, pow_one]
    ring
  have hkaddcard : (k + 2).divisors.card = 2 * 3 ^ (a + x.primeFactors.card) := by
    rw [hkadd, ((hp2x.pow_left (2 * e + 1)).pow_right 2).card_divisors_mul,
      card_divisors_prime_pow Nat.prime_two, card_divisors_squarefree_pow hsx (by decide),
      show 2 * e + 1 + 1 = 2 * E by omega, pow_add]
    dsimp only [E]
    norm_num
    ring
  have hkgt : N < k := by
    have hxpos : 0 < x := Nat.pos_of_ne_zero hsx.ne_zero
    have hze : 2 ^ e ≤ z := by
      simpa [z] using (Nat.mul_le_mul_left (2 ^ e) (show 1 ≤ x by omega))
    have hze' : e < 2 ^ e := Nat.lt_pow_self (by decide)
    have hzz : z ≤ z ^ 2 := by
      rw [pow_two]
      simpa using (Nat.mul_le_mul_right z (show 1 ≤ z by omega))
    omega
  refine ⟨k, hkgt, Nat.zero_lt_of_lt hkgt, ?_, ?_⟩
  · rw [hkaddcard]
    exact (Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 hxexp)).trans
      ⟨y * w, by dsimp [k]; ring⟩
  · rw [hkcard, hkadd]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hywexp) _

end Proof_S_oeis_a268037

theorem OMA.solution : type_of% @OMA.S_oeis_a268037.main := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k, hk, h⟩ := Proof_S_oeis_a268037.arbitrarily_large N
  exact ⟨k, h, hk⟩
