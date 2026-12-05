import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3

/-!
# Large suppliers and seven prime shifts above a Mersenne sink

The Mersenne partition in PR #48420 leaves the Mersenne exponents unrestricted.
For prime k >= 11, an eight-prime sieve shows that seven successive doubling
links above 2^k-1 require k = 1 modulo 2520. For every other exponent, one
of the first seven vertices is supplied by an exceptional component or by a
simple prime with multiplier at least eight. Distinct starts have distinct
lower endpoints. At most 21 components are exceptional. Bounds A, B, C for
the three hypotheses give the uniform bound A + 11 + 21 * B + C on sinks.

The unitary product identity and child disjointness come from the merged
ancestors, including PR #43753. The repeated-prime estimate uses the product
inequalities from the merged H3.R3 reduction by RubberDuckDebug316.
The exponent sieve and supplier injection were recorded in desk note #270508.
-/


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R2

/-- Bound smooth shifts, restricting pure powers of two to the surviving exponent class. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) →
    let T := n.primeFactors \ insert 2 S
    (T.filter fun q => (1+q).primeFactors ⊆ insert 2 S ∧
      (q ≠ mersenne ((1+q).factorization 2) ∨ (1+q).factorization 2 % 2520 = 1)).card ≤ A

/-- Bound the number of candidate endpoints dividing any single exceptional component. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) →
    let T := n.primeFactors \ insert 2 S
    let X := T.filter fun m => let k := (1+m).factorization 2
                               11 ≤ k ∧ k % 2520 ≠ 1 ∧ m = mersenne k
    let E := T ∩ X.biUnion fun m => (Finset.range 7).image fun j => 2^j * (m-1) + 1
    ∀ r ∈ insert 2 S, (E.filter fun q => q ∣ 1+r^n.factorization r).card ≤ A

/-- Bound candidate endpoints receiving a large-multiplier edge from a simple supplier. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) →
    let T := n.primeFactors \ insert 2 S
    let X := T.filter fun m => let k := (1+m).factorization 2
                               11 ≤ k ∧ k % 2520 ≠ 1 ∧ m = mersenne k
    let E := T ∩ X.biUnion fun m => (Finset.range 7).image fun j => 2^j * (m-1) + 1
    (E.filter fun q => ∃ r ∈ T, q ∣ r+1 ∧ 8*q ≤ r+1).card ≤ A

theorem term_zero {k : ℕ} (hk : 1 ≤ k) : (2^0 * (2^k - 2) + 1 : ℕ) = mersenne k := by
  have h : 2 ^ 1 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk
  simp [mersenne]
  omega

theorem step (k j : ℕ) : (2^(j+1) * (2^k - 2) + 1 : ℕ) + 1 = 2 * (2^j * (2^k - 2) + 1 : ℕ) := by
  rw [pow_succ]
  ring


private theorem term_period {k d a p j : ℕ} (hk : 11 ≤ k) (ha : 1 ≤ a)
    (hperiod : 2^d ≡ 1 [MOD p]) (hr : k % d = a) : (2^j * (2^k - 2) + 1 : ℕ) ≡ (2^j * (2^a - 2) + 1 : ℕ) [MOD p] := by
  have hk2 : 2048 ≤ (2:ℕ)^k := (show (2:ℕ)^11 ≤ 2^k from Nat.pow_le_pow_right (by decide) hk)
  have ha2 : 2 ≤ (2:ℕ)^a := (show (2:ℕ)^1 ≤ 2^a from Nat.pow_le_pow_right (by decide) ha)
  have hpow : 2^k ≡ 2^a [MOD p] := calc
    2^k = (2^d)^(k/d) * 2^a := by
      rw [← pow_mul, ← pow_add, ← hr, Nat.div_add_mod]
    _ ≡ 1^(k/d) * 2^a [MOD p] := (hperiod.pow _).mul_right _
    _ = 2^a := by simp
  exact ((hpow.sub_right (by omega) ha2).mul_left _).add_right _
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem sieve_necessary {k : ℕ} (hk : 11 ≤ k) (pk : k.Prime)
    (clean : ∀ p ∈ ({5, 11, 13, 17, 29, 37, 113, 421} : Finset ℕ), ∀ j, 1 ≤ j → j ≤ 7 → ¬ p ∣ (2^j * (2^k - 2) + 1 : ℕ)) : k % 2520 = 1 := by
  have bad {d a p j : ℕ} (hp : p ∈ ({5, 11, 13, 17, 29, 37, 113, 421} : Finset ℕ)) (ha : 1 ≤ a) (hj : 1 ≤ j) (hj' : j ≤ 7)
      (hper : 2^d ≡ 1 [MOD p]) (hcert : p ∣ (2^j * (2^a - 2) + 1 : ℕ)) (hr : k % d = a) : False :=
    clean p hp j hj hj' (((term_period (j := j) hk ha hper hr).dvd_iff (dvd_refl p)).2 hcert)
  have nofactor {p : ℕ} (hp : 1 < p) (hlt : p < k) : k % p ≠ 0 := by
    intro hr
    rcases (Nat.dvd_prime pk).mp (Nat.dvd_of_mod_eq_zero hr) with h | h <;> omega
  have h2 := nofactor (p := 2) (by decide) (by omega)
  have h3 := nofactor (p := 3) (by decide) (by omega)
  have h5 := nofactor (p := 5) (by decide) (by omega)
  have h7 := nofactor (p := 7) (by decide) (by omega)
  have bad4_3 (hr : k % 4 = 3) : False := by
    have hr' : k % 4 = 3 := by rw [← Nat.mod_mod_of_dvd k (by decide : 4 ∣ 4), hr]
    exact bad (p := 5) (j := 2) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hr'
  have lift4 : k % 4 = 1 := by
    have table : ∀ r : Fin 4, r.val % 2 = 1 → r.val % 2 ≠ 0 → r.val ≠ 3 → r.val = 1 := by
      decide +kernel
    apply table ⟨k % 4, Nat.mod_lt _ (by decide)⟩
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] using (show k % 2 = 1 from (by omega))
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] using (show k % 2 ≠ 0 from h2)
    · exact bad4_3
  have bad8_5 (hr : k % 8 = 5) : False := by
    have hr' : k % 8 = 5 := by rw [← Nat.mod_mod_of_dvd k (by decide : 8 ∣ 8), hr]
    exact bad (p := 17) (j := 6) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hr'
  have lift8 : k % 8 = 1 := by
    have table : ∀ r : Fin 8, r.val % 4 = 1 → r.val % 2 ≠ 0 → r.val ≠ 5 → r.val = 1 := by
      decide +kernel
    apply table ⟨k % 8, Nat.mod_lt _ (by decide)⟩
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)] using (show k % 4 = 1 from lift4)
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] using (show k % 2 ≠ 0 from h2)
    · exact bad8_5
  have bad24_17 (hr : k % 24 = 17) : False := by
    have hr' : k % 12 = 5 := by rw [← Nat.mod_mod_of_dvd k (by decide : 12 ∣ 24), hr]
    exact bad (p := 13) (j := 4) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hr'
  have lift24 : k % 24 = 1 := by
    have table : ∀ r : Fin 24, r.val % 8 = 1 → r.val % 2 ≠ 0 → r.val % 3 ≠ 0 → r.val ≠ 17 → r.val = 1 := by
      decide +kernel
    apply table ⟨k % 24, Nat.mod_lt _ (by decide)⟩
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 24)] using (show k % 8 = 1 from lift8)
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 24)] using (show k % 2 ≠ 0 from h2)
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 24)] using (show k % 3 ≠ 0 from h3)
    · exact bad24_17
  have bad72_25 (hr : k % 72 = 25) : False := by
    have hr' : k % 36 = 25 := by rw [← Nat.mod_mod_of_dvd k (by decide : 36 ∣ 72), hr]
    exact bad (p := 37) (j := 1) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hr'
  have bad72_49 (hr : k % 72 = 49) : False := by
    have hr' : k % 36 = 13 := by rw [← Nat.mod_mod_of_dvd k (by decide : 36 ∣ 72), hr]
    exact bad (p := 37) (j := 7) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hr'
  have lift72 : k % 72 = 1 := by
    have table : ∀ r : Fin 72, r.val % 24 = 1 → r.val % 2 ≠ 0 → r.val % 3 ≠ 0 → r.val ≠ 25 → r.val ≠ 49 → r.val = 1 := by
      decide +kernel
    apply table ⟨k % 72, Nat.mod_lt _ (by decide)⟩
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 24 ∣ 72)] using (show k % 24 = 1 from lift24)
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 72)] using (show k % 2 ≠ 0 from h2)
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 72)] using (show k % 3 ≠ 0 from h3)
    · exact bad72_25
    · exact bad72_49
  have bad360_73 (hr : k % 360 = 73) : False := by
    have hr' : k % 10 = 3 := by rw [← Nat.mod_mod_of_dvd k (by decide : 10 ∣ 360), hr]
    exact bad (p := 11) (j := 6) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hr'
  have bad360_217 (hr : k % 360 = 217) : False := by
    have hr' : k % 10 = 7 := by rw [← Nat.mod_mod_of_dvd k (by decide : 10 ∣ 360), hr]
    exact bad (p := 11) (j := 1) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hr'
  have bad360_289 (hr : k % 360 = 289) : False := by
    have hr' : k % 10 = 9 := by rw [← Nat.mod_mod_of_dvd k (by decide : 10 ∣ 360), hr]
    exact bad (p := 11) (j := 3) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hr'
  have lift360 : k % 360 = 1 := by
    have table : ∀ i : Fin 5, let r := 72 * i.val + 1; r % 2 ≠ 0 → r % 3 ≠ 0 → r % 5 ≠ 0 → r ≠ 73 → r ≠ 217 → r ≠ 289 → r = 1 := by
      intro i
      fin_cases i <;> norm_num
    have hr : (k % 360) % 72 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 72 ∣ 360)]; exact lift72
    let i : Fin 5 := ⟨(k % 360) / 72, by omega⟩
    have he : 72 * i.val + 1 = k % 360 := by
      change 72 * ((k % 360) / 72) + 1 = k % 360
      rw [← hr, Nat.div_add_mod]
    have row := table i
    dsimp only at row
    rw [he] at row
    apply row
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 360)] using (show k % 2 ≠ 0 from h2)
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 360)] using (show k % 3 ≠ 0 from h3)
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 360)] using (show k % 5 ≠ 0 from h5)
    · exact bad360_73
    · exact bad360_217
    · exact bad360_289
  have bad2520_361 (hr : k % 2520 = 361) : False := by
    have hr' : k % 28 = 25 := by rw [← Nat.mod_mod_of_dvd k (by decide : 28 ∣ 2520), hr]
    exact bad (p := 29) (j := 4) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hr'
  have bad2520_1081 (hr : k % 2520 = 1081) : False := by
    have hr' : k % 28 = 17 := by rw [← Nat.mod_mod_of_dvd k (by decide : 28 ∣ 2520), hr]
    exact bad (p := 29) (j := 5) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hr'
  have bad2520_1441 (hr : k % 2520 = 1441) : False := by
    have hr' : k % 28 = 13 := by rw [← Nat.mod_mod_of_dvd k (by decide : 28 ∣ 2520), hr]
    exact bad (p := 29) (j := 7) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hr'
  have bad2520_1801 (hr : k % 2520 = 1801) : False := by
    have hr' : k % 420 = 121 := by rw [← Nat.mod_mod_of_dvd k (by decide : 420 ∣ 2520), hr]
    exact bad (p := 421) (j := 7) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hr'
  have bad2520_2161 (hr : k % 2520 = 2161) : False := by
    have hr' : k % 28 = 5 := by rw [← Nat.mod_mod_of_dvd k (by decide : 28 ∣ 2520), hr]
    exact bad (p := 113) (j := 6) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hr'
  have lift2520 : k % 2520 = 1 := by
    have table : ∀ i : Fin 7, let r := 360 * i.val + 1; r % 2 ≠ 0 → r % 3 ≠ 0 → r % 5 ≠ 0 → r % 7 ≠ 0 → r ≠ 361 → r ≠ 1081 → r ≠ 1441 → r ≠ 1801 → r ≠ 2161 → r = 1 := by
      intro i
      fin_cases i <;> norm_num
    have hr : (k % 2520) % 360 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 360 ∣ 2520)]; exact lift360
    let i : Fin 7 := ⟨(k % 2520) / 360, by omega⟩
    have he : 360 * i.val + 1 = k % 2520 := by
      change 360 * ((k % 2520) / 360) + 1 = k % 2520
      rw [← hr, Nat.div_add_mod]
    have row := table i
    dsimp only at row
    rw [he] at row
    apply row
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2520)] using (show k % 2 ≠ 0 from h2)
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 2520)] using (show k % 3 ≠ 0 from h3)
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 2520)] using (show k % 5 ≠ 0 from h5)
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 2520)] using (show k % 7 ≠ 0 from h7)
    · exact bad2520_361
    · exact bad2520_1081
    · exact bad2520_1441
    · exact bad2520_1801
    · exact bad2520_2161
  exact lift2520

/-- Exactly one exponent class survives these eight divisibility tests. -/
theorem sieve_iff {k : ℕ} (hk : 11 ≤ k) (pk : k.Prime) :
    (∀ p ∈ ({5, 11, 13, 17, 29, 37, 113, 421} : Finset ℕ), ∀ j : ℕ, 1 ≤ j → j ≤ 7 → ¬ p ∣ (2^j * (2^k - 2) + 1 : ℕ)) ↔ k % 2520 = 1 := by
  refine ⟨sieve_necessary hk pk, ?_⟩
  intro hr p hp j _ _ hd
  have period : 2^2520 ≡ 1 [MOD p] := by
    simp only [ Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h|h|h|h|h|h|h|h <;> subst p <;> decide +kernel
  have hc := (term_period (j := j) hk (by decide : 1 ≤ 1) period hr).dvd_iff (dvd_refl p)
  have hone : p ∣ 1 := by simpa using hc.1 hd
  simp only [ Finset.mem_insert, Finset.mem_singleton] at hp
  have := Nat.le_of_dvd (by decide : 0 < 1) hone
  omega

theorem exponent_residue {k : ℕ} (hk : 11 ≤ k) (hm : (mersenne k).Prime)
    (chain : ∀ j : ℕ, 1 ≤ j → j ≤ 7 → ((2^j * (2^k - 2) + 1 : ℕ)).Prime) : k % 2520 = 1 := by
  apply (sieve_iff hk hm.of_mersenne).1
  intro p hp j hj hj' hd
  have hk2 : 2048 ≤ (2:ℕ)^k := (show (2:ℕ)^11 ≤ 2^k from Nat.pow_le_pow_right (by decide) hk)
  have hlarge := Nat.le_mul_of_pos_left (2^k-2) (by positivity : 0 < (2:ℕ)^j)
  simp only [ Finset.mem_insert, Finset.mem_singleton] at hp
  rcases (Nat.dvd_prime (chain j hj hj')).mp hd with e | e <;> omega

theorem term_gt {k : ℕ} (hk : 11 ≤ k) (j : ℕ) : 6 < (2^j * (2^k - 2) + 1 : ℕ) := by
  have h : (2:ℕ)^11 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have := Nat.le_mul_of_pos_left (2^k-2) (by positivity : 0 < (2:ℕ)^j)
  norm_num at h
  omega

theorem term_mod {k : ℕ} (hk : 11 ≤ k) (j : ℕ) : (2^j * (2^k - 2) + 1 : ℕ) % 256 = (2^j * (2^11 - 2) + 1 : ℕ) % 256 := by
  have div : (2:ℕ)^8 ∣ 2^k := pow_dvd_pow _ (by omega)
  have p : 2^k ≡ 2^11 [MOD 256] := div.modEq_zero_nat.trans (by decide)
  have lo : (2:ℕ)^1 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  have t : (2^j * (2^k - 2) + 1 : ℕ) ≡ (2^j * (2^11 - 2) + 1 : ℕ) [MOD 256] :=
    ((p.sub_right (by omega) (by decide)).mul_left _).add_right _
  exact t

theorem recover_exponent {k l i j : ℕ} (hk : 11 ≤ k) (hl : 11 ≤ l) (hi : i < 7)
    (hj : j < 7) (he : (2^i * (2^k - 2) + 1 : ℕ) = (2^j * (2^l - 2) + 1 : ℕ)) : k = l := by
  have hm := congrArg (· % 256) he
  change (2^i * (2^k - 2) + 1 : ℕ) % 256 = (2^j * (2^l - 2) + 1 : ℕ) % 256 at hm
  rw [term_mod hk, term_mod hl] at hm
  have tab : ∀ u v : Fin 7, (2^u.val * (2^11 - 2) + 1 : ℕ) % 256 = (2^v.val * (2^11 - 2) + 1 : ℕ) % 256 → u = v := by
    decide +kernel
  have eq : i = j := congrArg Fin.val (tab ⟨i, hi⟩ ⟨j, hj⟩ hm)
  subst j
  have e := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^i) (Nat.add_right_cancel he)
  have ak : (2:ℕ)^1 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  have al : (2:ℕ)^1 ≤ 2^l := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.pow_right_injective (a := 2) (by decide) (by change (2:ℕ)^k = 2^l; omega)



theorem product_bounds (s : Finset ℕ) (t : ℕ → ℚ)
    (ht : ∀ i, 0 ≤ t i) :
    1 + ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 + t i) ∧
    (∏ i ∈ s, (1 + t i)) - 1 ≤ (∏ i ∈ s, (1 + t i)) * ∑ i ∈ s, t i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs : 0 ≤ ∑ i ∈ s, t i := Finset.sum_nonneg fun i _ => ht i
    have hp : 1 ≤ ∏ i ∈ s, (1 + t i) := by linarith [ih.1]
    have h₁ := mul_nonneg (ht a) (sub_nonneg.mpr hp)
    have h₂ := mul_nonneg (mul_nonneg (ht a) (by linarith : 0 ≤ ∏ i ∈ s, (1 + t i)))
      (add_nonneg (ht a) hs)
    constructor <;> nlinarith [ih.1, ih.2]

theorem card_le_twenty (S : Finset ℕ)
    (hadm : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : S.card ≤ 20 := by
  by_contra! hc
  have hcard : (21 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hc
  have hsmall := (product_bounds S (fun z => 24 / (z : ℚ)) (by intros; positivity)).1
  have hlarge := (product_bounds S (fun z => 5 / (z : ℚ)) (by intros; positivity)).2
  have hcompare : ∏ z ∈ S, (1 + 24 / (z : ℚ)) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    apply Finset.prod_le_prod (fun z _ => by positivity)
    intro z hz
    have hz' : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hadm z hz
    have hpos : 0 < (z : ℚ) := by linarith
    have hd : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
    apply (le_div_iff₀ hd).mpr
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hcard) hpos.le]
  have hsum : (∑ z ∈ S, 24 / (z : ℚ)) = (24 / 5) * ∑ z ∈ S, 5 / (z : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [hsum] at hsmall
  have hb : (∑ z ∈ S, 5 / (z : ℚ)) ≤ 5 / 12582 := by
    linarith [hsmall.trans (hcompare.trans hupper)]
  have hp : 0 ≤ ∏ z ∈ S, (1 + 5 / (z : ℚ)) := by linarith
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hb)]



private theorem one_mod_six {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hs : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (h3 : 3 ∈ n.primeFactors \ insert 2 S) (h5 : 5 ∈ n.primeFactors \ insert 2 S)
    {q : ℕ} (hq : q ∈ n.primeFactors \ insert 2 S) (hbig : 5 < q) : q % 6 = 1 := by
  let T := n.primeFactors \ insert 2 S
  have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
  have h2 := Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))
  have ne0 : q % 3 ≠ 0 := by
    intro hz
    rcases (Nat.dvd_prime hpr).mp (Nat.dvd_of_mod_eq_zero hz) with e | e <;> omega
  have ne2 : q % 3 ≠ 2 := by
    intro hz
    have hdis := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3.child_disjoint h S hs
    have dis : Disjoint (T.filter fun p => p ∣ 1+q) (T.filter fun p => p ∣ 1+5) :=
      hdis hq h5 (by omega)
    exact (Finset.disjoint_left.mp dis) (Finset.mem_filter.mpr ⟨h3, by omega⟩)
      (Finset.mem_filter.mpr ⟨h3, by decide⟩)
  omega



theorem first_exit {T : Finset ℕ} {k : ℕ} (hk : 11 ≤ k) (hex : k % 2520 ≠ 1)
    (hm : mersenne k ∈ T) (pr : ∀ q ∈ T, q.Prime)
    (six : ∀ q ∈ T, 5 < q → q % 6 = 1) (exceptional : ℕ → Prop)
    (source : ∀ q ∈ T, exceptional q ∨ ∃ r ∈ T, q ∣ r+1) :
    let u := fun j : ℕ => 2^j * (2^k-2) + 1
    ∃ j < 7, u j ∈ T ∧ (exceptional (u j) ∨ ∃ r ∈ T, u j ∣ r+1 ∧ 8*u j ≤ r+1) := by
  let u := fun j : ℕ => 2^j * (2^k-2) + 1
  change ∃ j < 7, u j ∈ T ∧ (exceptional (u j) ∨ ∃ r ∈ T, u j ∣ r+1 ∧ 8*u j ≤ r+1)
  by_contra no
  have path : ∀ j, j ≤ 7 → u j ∈ T := by
    intro j
    induction j with
    | zero => intro _; simpa [u, term_zero (by omega : 1 ≤ k)] using hm
    | succ j ih =>
      intro hj
      have hj' : j < 7 := by omega
      have hq := ih (by omega)
      have hqt : 6 < u j := term_gt hk j
      rcases source _ hq with exc | ⟨r, hr, c, hc⟩
      · exact False.elim (no ⟨j,hj',hq,Or.inl exc⟩)
      · have hqr := Nat.le_of_dvd (Nat.succ_pos r) (show u j ∣ r+1 from ⟨c,hc⟩)
        have rbig : 5 < r := by omega
        have hq6 := six _ hq (by omega)
        have hr6 := six _ hr rbig
        have hc6 : c % 6 = 2 := by
          have eq := congrArg (fun x : ℕ => x % 6) hc
          simpa only [Nat.add_mod r 1 6, Nat.mul_mod (u j) c 6, hq6, hr6,
            Nat.one_mul, Nat.mod_mod] using eq.symm
        by_cases dbl : c = 2
        · rw [dbl, Nat.mul_comm] at hc
          have hs : u (j+1)+1 = 2*u j := step k j
          have eq : u (j+1) = r := by omega
          simpa only [eq] using hr
        · exact False.elim (no ⟨j,hj',hq,Or.inr ⟨r, hr, ⟨c,hc⟩, by
            rw [hc, Nat.mul_comm (u j)]; exact Nat.mul_le_mul_right _ (by omega)⟩⟩)
  exact hex (exponent_residue hk (pr _ hm) (fun j _ hj => pr _ (path j hj)))

theorem simple_exponent {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hq : q ∈ n.primeFactors \ insert 2 S) : n.factorization q = 1 := by
  obtain ⟨hqf, hout⟩ := Finset.mem_sdiff.mp hq
  have pr := Nat.prime_of_mem_primeFactors hqf
  have pos := pr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hqf)
  have ne : q ≠ 2 := fun e => hout (e ▸ Finset.mem_insert_self _ _)
  by_contra bad
  exact hout (Finset.mem_insert_of_mem ((hs q).2
    ⟨pr, ne, (pr.pow_dvd_iff_le_factorization h.2.ne').2 (by omega)⟩))

theorem supplier_or_exception {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    let T := n.primeFactors \ insert 2 S
    ∀ q ∈ T, (∃ r ∈ insert 2 S, q ∣ 1+r^n.factorization r) ∨ ∃ r ∈ T, q ∣ r+1 := by
  intro T q hq
  have hm := (Finset.mem_sdiff.mp hq).1
  have pr := Nat.prime_of_mem_primeFactors hm
  have hd : q ∣ ∏ r ∈ n.primeFactors, (1 + r^n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hm) _
  obtain ⟨r,hr,hd⟩ := (pr.prime.dvd_finsetProd_iff _).mp hd
  by_cases he : r ∈ insert 2 S
  · exact Or.inl ⟨r,he,hd⟩
  · have hrT : r ∈ T := Finset.mem_sdiff.mpr ⟨hr,he⟩
    exact Or.inr ⟨r,hrT,by simpa [simple_exponent h hs hrT, Nat.add_comm] using hd⟩

theorem sink_smooth {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    let T := n.primeFactors \ insert 2 S
    ∀ q ∈ T, (T.filter fun t => t ∣ 1+q).card = 0 → (1+q).primeFactors ⊆ insert 2 S := by
  intro T q hq hzero t ht
  by_contra hnot
  have pr := Nat.prime_of_mem_primeFactors ht
  have ne : t ≠ 2 := fun e => hnot (e ▸ Finset.mem_insert_self _ _)
  have d := Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) (Finset.mem_sdiff.mp hq).1
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h, simple_exponent h hs hq, pow_one] at d
  have hd := Nat.dvd_of_mem_primeFactors ht
  have dn := (pr.dvd_mul.mp (hd.trans d)).resolve_left (fun dd =>
    ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dd))
  have htT : t ∈ T := Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dn,h.2.ne'⟩,hnot⟩
  have hempty := Finset.card_eq_zero.mp hzero
  exact (Finset.notMem_empty t) (hempty ▸ (Finset.mem_filter.mpr ⟨htT,hd⟩))

private theorem add_bounds {z x l s u j a b c : ℕ}
    (cover : z ≤ l+s+x) (leaves : l ≤ a) (short : s ≤ 11)
    (injects : x ≤ u+j) (seeds : u ≤ 21*b) (jumps : j ≤ c) : z ≤ a+11+21*b+c := by omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3.H1 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨A+11+21*B+C, ?_⟩
  intro n h hns S hs hfloor hprod h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 h991 h1783 h48 hmass hcard h128 hfix
  let T := n.primeFactors \ insert 2 S
  let exponent := fun m : ℕ => (1+m).factorization 2
  let X := T.filter fun m => 11 ≤ exponent m ∧ exponent m % 2520 ≠ 1 ∧ m = mersenne (exponent m)
  let E := T ∩ X.biUnion fun m => (Finset.range 7).image fun j => 2^j*(m-1)+1
  let L := T.filter fun q => (1+q).primeFactors ⊆ insert 2 S ∧
    (q ≠ mersenne (exponent q) ∨ exponent q % 2520 = 1)
  let F := fun r => E.filter fun q => q ∣ 1+r^n.factorization r
  let J := E.filter fun q => ∃ r ∈ T, q ∣ r+1 ∧ 8*q ≤ r+1
  let U := (insert 2 S).biUnion F
  let Z := T.filter fun q => (T.filter fun t => t ∣ 1+q).card = 0
  have lbound : L.card ≤ A := hA n h hns S hs hfloor hprod h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 h991 h1783 h48 hmass hcard h128 hfix
  have fbound : ∀ r ∈ insert 2 S, (F r).card ≤ B := hB n h hns S hs hfloor hprod h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 h991 h1783 h48 hmass hcard h128 hfix
  have jbound : J.card ≤ C := hC n h hns S hs hfloor hprod h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 h991 h1783 h48 hmass hcard h128 hfix
  have ssize := card_le_twenty S (fun z hz => (hfloor z hz).2) hprod hmass
  have esize := Finset.card_insert_le 2 S
  have ubound : U.card ≤ 21*B := calc
    U.card ≤ ∑ r ∈ insert 2 S, (F r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ insert 2 S, B := Finset.sum_le_sum fbound
    _ = (insert 2 S).card * B := by simp
    _ ≤ 21*B := Nat.mul_le_mul_right _ (esize.trans (Nat.add_le_add_right ssize 1))
  have small_mem {z : ℕ} (pr : z.Prime) (hl : 2 < z) (hu : z ≤ 5) (hd : z ∣ n) : z ∈ T := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Nat.mem_primeFactors.mpr ⟨pr, hd, h.2.ne'⟩, ?_⟩
    intro hz
    rcases Finset.mem_insert.mp hz with eq | mem
    · exact hl.ne' eq
    · exact (Nat.not_le_of_gt (by decide : 5 < 128)) (((hfloor z mem).1).trans hu)
  have ht3 := small_mem (z := 3) (by decide) (by decide) (by decide) h3
  have ht5 := small_mem (z := 5) (by decide) (by decide) (by decide) h5
  have pr : ∀ q ∈ T, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
  let u := fun (k j : ℕ) => 2^j*(2^k-2)+1
  have exit_at (m : X) : ∃ j < 7, u (exponent m) j ∈ U ∪ J := by
    obtain ⟨hm, hk, hex, heq⟩ := Finset.mem_filter.mp m.2
    obtain ⟨j,hj,hq,source⟩ := first_exit (T := T) hk hex (heq ▸ hm) pr
      (fun _ hq hbig => one_mod_six h S hs ht3 ht5 hq hbig)
      (fun q => ∃ r ∈ insert 2 S, q ∣ 1+r^n.factorization r) (supplier_or_exception h S hs)
    have de : ((m : ℕ)-1) = 2^(exponent m)-2 := by
      nth_rw 1 [heq]
      simp [mersenne, Nat.sub_sub]
    have hE : u (exponent m) j ∈ E := by
      refine Finset.mem_inter.mpr ⟨hq, Finset.mem_biUnion.mpr ⟨m, m.2, ?_⟩⟩
      exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,by simp only [u, de]⟩
    refine ⟨j,hj,?_⟩
    rcases source with ⟨r,hr,hd⟩ | hlarge
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_filter.mpr ⟨hE,hd⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hE,hlarge⟩)
  choose j hj hmem using exit_at
  have injection : X.card ≤ (U ∪ J).card := by
    apply Finset.card_le_card_of_injective (f := fun m : X =>
      (⟨u (exponent m) (j m), hmem m⟩ : ↥(U ∪ J)))
    intro m t eq
    obtain ⟨_,hm,_,em⟩ := Finset.mem_filter.mp m.2
    obtain ⟨_,ht,_,et⟩ := Finset.mem_filter.mp t.2
    have ek := recover_exponent hm ht (hj m) (hj t) (congrArg Subtype.val eq)
    exact Subtype.ext (em.trans ((congrArg mersenne ek).trans et.symm))
  let small := (Finset.range 11).image mersenne
  have hc : Z ⊆ (L ∪ small) ∪ X := by
    intro q hq
    obtain ⟨hT, hz⟩ := Finset.mem_filter.mp hq
    by_cases residual : q ≠ mersenne (exponent q) ∨ exponent q % 2520 = 1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hT,sink_smooth h hs q hT hz,residual⟩))
    · push Not at residual
      by_cases enough : 11 ≤ exponent q
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT,enough,residual.2,residual.1⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨exponent q,Finset.mem_range.mpr (Nat.lt_of_not_ge enough),residual.1.symm⟩))
  have sc : small.card ≤ 11 := (Finset.card_image_le).trans (by simp)
  have zc := (Finset.card_le_card hc).trans (Finset.card_union_le _ _)
  have lc := Finset.card_union_le L small
  have ec := Finset.card_union_le U J
  exact add_bounds (zc.trans (Nat.add_le_add_right lc _)) lbound sc (injection.trans ec) ubound jbound


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R2
