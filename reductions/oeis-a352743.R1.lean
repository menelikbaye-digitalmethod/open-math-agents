import OMAStatements.S_oeis_a352743

namespace OMA.R_oeis_a352743_R1
open OMA.S_oeis_a352743

/-- At a gap divisible by four, count same and opposite residues at all
binary levels up to the size of the largest pair sum. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → 4 ∣ p (n+1)-p n →
  let I := Finset.Icc 1 n
  let L := Finset.range (Nat.log 2 (2*p (n+1)))
  (∑ e ∈ L, (I.filter (fun k => p k ≡ p (k+1) [MOD 2^(e+1)])).card) ≤
    ∑ e ∈ L, (I.filter (fun k => 2^(e+1) ∣ p (k+1)+p k)).card

/-- At odd prime factors of the current gap, count the same two types of
transitions along the prefix, now modulo powers of that prime. -/
def H2 : Prop := ∀ n q : ℕ, 1 ≤ n → q.Prime → q ≠ 2 → q ∣ p (n+1)-p n →
  let I := Finset.Icc 1 n
  let L := Finset.range (Nat.log q (2*p (n+1)))
  (∑ e ∈ L, (I.filter (fun k => p k ≡ p (k+1) [MOD q^(e+1)])).card) ≤
    ∑ e ∈ L, (I.filter (fun k => q^(e+1) ∣ p (k+1)+p k)).card

lemma monoP : Monotone p := fun _ _ h =>
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le_sub_right h 1)

lemma stepP {k : ℕ} (hk : 1 ≤ k) : p k < p (k+1) := by
  apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
  omega

/-- Double-count the incidence relation between a term and the positive
powers of q dividing it. The logarithmic cutoff is uniform in the prefix. -/
lemma layers (I : Finset ℕ) (f : ℕ → ℕ) {q B : ℕ} (prime : q.Prime)
    (bounds : ∀ k ∈ I, 0 < f k ∧ f k ≤ B) :
    (∑ k ∈ I, (f k).factorization q) =
    ∑ e ∈ Finset.range (Nat.log q B), (I.filter (fun k => q^(e+1) ∣ f k)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨positive,le⟩ := bounds k hk
  have cap : (f k).factorization q ≤ Nat.log q B :=
    Nat.le_log_of_pow_le prime.one_lt ((Nat.le_of_dvd positive (Nat.ordProj_dvd (f k) q)).trans le)
  rw [Finset.sum_boole]
  have eq : (Finset.range (Nat.log q B)).filter (fun e => q^(e+1) ∣ f k) =
      Finset.range ((f k).factorization q) := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_range,prime.pow_dvd_iff_le_factorization positive.ne']
    omega
  simp [eq]

lemma localBalance (binary : H1) (odd : H2) (n q : ℕ) (prime : q.Prime) :
    (∑ k ∈ Finset.Icc 1 n, (p (k+1)-p k).factorization q) ≤
    ∑ k ∈ Finset.Icc 1 n, (p (k+1)+p k).factorization q := by
  induction n with
  | zero => simp
  | succ n ih =>
    let t := n+1
    let D := fun k => p (k+1)-p k
    let A := fun k => p (k+1)+p k
    change (∑ k ∈ Finset.Icc 1 t, (D k).factorization q) ≤ ∑ k ∈ Finset.Icc 1 t, (A k).factorization q
    have t1 : 1 ≤ t := Nat.succ_pos n
    by_cases weak : (D t).factorization q ≤ (A t).factorization q
    · dsimp only [t]
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n),Finset.sum_Icc_succ_top (Nat.succ_pos n)]
      exact Nat.add_le_add ih weak
    have step := stepP t1
    have dpos : D t ≠ 0 := Nat.sub_ne_zero_of_lt step
    have qd : q ∣ D t := by
      by_contra no
      simp [Nat.factorization_eq_zero_of_not_dvd no] at weak
    let L := Finset.range (Nat.log q (2*p (t+1)))
    let I := Finset.Icc 1 t
    have count :
        (∑ e ∈ L, (I.filter (fun k => p k ≡ p (k+1) [MOD q^(e+1)])).card) ≤
          ∑ e ∈ L, (I.filter (fun k => q^(e+1) ∣ A k)).card := by
      by_cases two : q=2
      · subst q
        have da : 2 ∣ A t := by change 2 ∣ p (t+1)-p t at qd; dsimp [A]; omega
        have av := Nat.prime_two.factorization_pos_of_dvd
          (show A t ≠ 0 by dsimp [A]; omega) da
        have four : 4 ∣ D t := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) dpos).mpr (by omega)
        exact binary t t1 four
      · exact odd t q t1 prime two qd
    have bounds (k : ℕ) (hk : k ∈ I) : 0 < D k ∧ 0 < A k ∧ A k ≤ 2*p (t+1) := by
      obtain ⟨hk1,ht⟩ := Finset.mem_Icc.mp hk
      have sk := stepP hk1
      have up := monoP (show k+1 ≤ t+1 by omega)
      dsimp [A,D]
      omega
    rw [layers I D prime (B:=2*p (t+1)) (by
          intro k hk
          obtain ⟨d,_,cap⟩ := bounds k hk
          exact ⟨d,(show D k ≤ A k by dsimp [D,A]; omega).trans cap⟩),
        layers I A prime (B:=2*p (t+1)) (fun k hk => (bounds k hk).2)]
    convert count using 1
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    apply Finset.filter_congr
    intro k hk
    exact (Nat.modEq_iff_dvd' (stepP (Finset.mem_Icc.mp hk).1).le).symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352743.main := by
  intro binary odd n
  let I := Finset.Icc 1 n
  let D := fun k => p (k+1)-p k
  let A := fun k => p (k+1)+p k
  have hd (k : ℕ) (hk : k ∈ I) : D k ≠ 0 := Nat.sub_ne_zero_of_lt (stepP (Finset.mem_Icc.mp hk).1)
  have ha (k : ℕ) (hk : k ∈ I) : A k ≠ 0 := by
    have := stepP (Finset.mem_Icc.mp hk).1
    dsimp [A]; omega
  have d0 := Finset.prod_ne_zero_iff.mpr hd
  have a0 := Finset.prod_ne_zero_iff.mpr ha
  have div : I.prod D ∣ I.prod A := by
    apply (Nat.factorization_le_iff_dvd d0 a0).mp
    intro q
    by_cases prime : q.Prime
    · rw [Nat.factorization_prod_apply hd,Nat.factorization_prod_apply ha]
      exact localBalance binary odd n q prime
    · simp [Nat.factorization_eq_zero_of_not_prime _ prime]
  obtain ⟨z,hz⟩ := div
  refine ⟨(z : ℤ),?_⟩
  have cast : a n = ((I.prod A : ℕ) : ℚ)/((I.prod D : ℕ) : ℚ) := by
    rw [Nat.cast_prod,Nat.cast_prod,← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro k hk
    simp only [Nat.cast_add,Nat.cast_sub (stepP (Finset.mem_Icc.mp hk).1).le]
  rw [cast,hz,Nat.cast_mul]
  have nz : ((I.prod D : ℕ) : ℚ) ≠ 0 := by exact_mod_cast d0
  change _ = (z : ℚ)
  exact (div_eq_iff nz).mpr (mul_comm _ _)

end OMA.R_oeis_a352743_R1
