import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1
import Mathlib.NumberTheory.Multiplicity

/-! The compressed congruence forces a quadratic demand for fives. The unitary product identity then forces many donors, an exponential divisor of the binary exponent, or a larger odd donor. The parent supplies the unitary product identity and its simple-prime lemma. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1_H2_R1


theorem compressed_divisibility (w a b : ℕ)
    (hd : 2 * 5^w - 1 ∣ 1 + 5^(w*a+b)) :
    2 * 5^w - 1 ∣ 2^a + 5^b := by
  let p := 2 * 5^w - 1
  have hbase : 2 * 5^w ≡ 1 [MOD p] := by
    have h : 2 * 5^w = 1 + p := by
      dsimp [p]
      have : 0 < 5^w := by positivity
      omega
    exact h ▸ Nat.modEq_add_modulus_iff.mpr Nat.ModEq.rfl |>.symm
  have hpow : (2 * 5^w)^a ≡ 1 [MOD p] := by simpa using hbase.pow a
  have h : 2^a * (1 + 5^(w*a+b)) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)
  have heq : 2^a * (1 + 5^(w*a+b)) = 2^a + (2 * 5^w)^a * 5^b := by rw [pow_add, pow_mul, mul_pow]; ring
  rw [heq] at h
  exact Nat.modEq_zero_iff_dvd.mp ((by simpa using (hpow.mul_right (5^b)).add_left (2^a) : 2^a + (2 * 5^w)^a * 5^b ≡ 2^a + 5^b [MOD p]).symm.trans h)

theorem quadratic_gap {w e : ℕ} (hw : 0 < w) (hd : 2 * 5^w - 1 ∣ 1 + 5^e) :
    w * (2*w + 1) ≤ e := by
  let a := e / w
  let b := e % w
  have hb : b < w := Nat.mod_lt _ hw
  have he : w*a+b=e := Nat.div_add_mod e w
  have hd' := compressed_divisibility w a b (he.symm ▸ hd)
  have hsize := Nat.le_of_dvd (by positivity : 0 < 2^a + 5^b) hd'
  have ha : 2*w < a := by
    by_contra! h
    have h1 : 2^a ≤ (4:ℕ)^w := calc
      2^a ≤ 2^(2*w) := Nat.pow_le_pow_right (by decide) h
      _ = (4:ℕ)^w := by rw [pow_mul]; norm_num
    have h2 : (4:ℕ)^w < 5^w := Nat.pow_lt_pow_left (by decide) (by omega)
    have h3 : (5:ℕ)^b < 5^w := Nat.pow_lt_pow_right (by decide) hb
    omega
  calc
    w*(2*w+1) ≤ w*a := Nat.mul_le_mul_left w ha
    _ ≤ e := by omega
private theorem large_binary_exponent {a s : ℕ} (hd : 5^(s+1) ∣ 1+2^a) :
    5^s ∣ a := by
  by_cases ha : a = 0
  · simp [ha]
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have pos : 0 < (2:ℕ)^a := by positivity
  obtain ⟨y, hy⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have hmul : (1 + 2^a) ∣ 16^a - 1 := by
    refine ⟨y * ((2^a)^2 + 1), ?_⟩
    have conv : (16:ℕ)^a = (2^a)^4 := by rw [← pow_mul, Nat.mul_comm a 4, pow_mul]; norm_num
    rw [conv, hy]
    apply Nat.sub_eq_of_eq_add
    simp only [Nat.succ_eq_add_one]
    ring
  have h16 : 1 < (16:ℕ)^a := Nat.one_lt_pow (by omega) (by decide)
  have hv : s+1 ≤ padicValNat 5 (16^a-1) :=
    (padicValNat_dvd_iff_le (by omega : 16^a-1 ≠ 0)).mp (hd.trans hmul)
  have lte := padicValNat.pow_sub_pow (p := 5) (x := 16) (y := 1) (by decide : Odd 5)
      (by decide) (by decide) (by decide) ha
  have v15 : padicValNat 5 15 = 1 := by
    have h₁ := (padicValNat_dvd_iff_le (by decide : (15:ℕ) ≠ 0)).mp
      (by decide : (5:ℕ)^1 ∣ 15)
    have h₂ : ¬ 2 ≤ padicValNat 5 15 := fun h =>
      (by decide : ¬(5:ℕ)^2 ∣ 15) ((padicValNat_dvd_iff_le (by decide : (15:ℕ) ≠ 0)).mpr h)
    omega
  simp only [one_pow] at lte
  rw [lte, v15] at hv
  exact (padicValNat_dvd_iff_le ha).mpr (by omega)

private theorem donor_alternatives {n w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (hw : 0 < w) (hd : 2 * 5^w - 1 ∣ 1 + 5^n.factorization 5) :
    w < (n.primeFactors.filter (fun q => 5 ∣ 1+q^n.factorization q)).card ∨
    5^(2*w) ∣ n.factorization 2 ∨
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 5 ∧ 5^(2*w+1) ∣ q+1 := by
  let S := n.primeFactors.filter (fun q => 5 ∣ 1+q^n.factorization q)
  let v := fun q : ℕ => (1+q^n.factorization q).factorization 5
  have h5 : Nat.Prime 5 := by decide
  have n0 := hn.2.ne'
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have vals := congrArg (fun z : ℕ => z.factorization 5) bal
  change (∏ q ∈ n.primeFactors, (1+q^n.factorization q)).factorization 5 = (2*n).factorization 5 at vals
  rw [Nat.factorization_prod (by intros; omega), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) n0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5 ∣ 2), zero_add] at vals
  have vs : ∑ q ∈ S, v q = n.factorization 5 := by
    rw [← vals]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hnot
    exact Nat.factorization_eq_zero_of_not_dvd (fun h => hnot (Finset.mem_filter.mpr ⟨hq,h⟩))
  by_cases hcount : w < S.card
  · exact Or.inl hcount
  have gap := quadratic_gap hw hd
  have big : ∃ q ∈ S, 2*w < v q := by
    by_contra! h
    have upper := Finset.sum_le_sum h
    rw [vs, Finset.sum_const, smul_eq_mul] at upper
    have cap := Nat.mul_le_mul_right (2*w) (Nat.le_of_not_gt hcount)
    rw [Nat.mul_add, Nat.mul_one] at gap
    omega
  obtain ⟨q,hq,large⟩ := big
  have hqn := (Finset.mem_filter.mp hq).1
  have dv := (h5.pow_dvd_iff_le_factorization (by omega : 1+q^n.factorization q ≠ 0)).mpr
    (show 2*w+1 ≤ (1+q^n.factorization q).factorization 5 from large)
  by_cases q2 : q = 2
  · subst q
    exact Or.inr (Or.inl (large_binary_exponent dv))
  have q5 : q ≠ 5 := by
    rintro rfl
    have h5n : 5 ∈ n.primeFactors := hqn
    have hpos := h5.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors h5n)
    have hpow : 5 ∣ 5^n.factorization 5 := dvd_pow_self _ (by omega)
    have hsum := (Finset.mem_filter.mp hq).2
    omega
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2.single_five_simple n0 sole hqn q2 q5, pow_one, Nat.add_comm 1 q] at dv
  exact Or.inr (Or.inr ⟨q,hqn,q2,q5,dv⟩)

/-- Many distinct prime-power components supply a factor of five. -/
def H1 : Prop :=
  ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n → padicValNat 2 n % 52 ≠ 26 → ∀ w : ℕ,
  (2*5^w-1).Prime → 2*5^w-1 ∣ 1+5^n.factorization 5 →
    w < (n.primeFactors.filter (fun q => 5 ∣ 1 + q ^ n.factorization q)).card → w ≤ W

/-- The binary exponent is divisible by an exponentially growing power of five. -/
def H2 : Prop :=
  ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n → padicValNat 2 n % 52 ≠ 26 → ∀ w : ℕ,
  (2*5^w-1).Prime → 2*5^w-1 ∣ 1+5^n.factorization 5 →
    5^(2*w) ∣ n.factorization 2 → w ≤ W

/-- A different odd prime supplies more than twice the original exponent. -/
def H3 : Prop :=
  ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n → padicValNat 2 n % 52 ≠ 26 → ∀ w : ℕ,
  (2*5^w-1).Prime → 2*5^w-1 ∣ 1+5^n.factorization 5 →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 5 ∧ 5^(2*w+1) ∣ q+1) → w ≤ W

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1.H2 := by
  rintro ⟨U,hU⟩ ⟨V,hV⟩ ⟨Z,hZ⟩
  refine ⟨max U (max V Z), ?_⟩
  intro n hn sole large evenFive small oddTwo mod14 bits residues mod8 d313 d157 d79 mod52 w prime dvdSeed
  by_cases hw : w = 0
  · simp [hw]
  rcases donor_alternatives hn sole (Nat.pos_of_ne_zero hw) dvdSeed with h | h | h
  · have bound := hU n hn sole large evenFive small oddTwo mod14 bits residues mod8 d313 d157 d79 mod52 w prime dvdSeed h
    omega
  · have bound := hV n hn sole large evenFive small oddTwo mod14 bits residues mod8 d313 d157 d79 mod52 w prime dvdSeed h
    omega
  · have bound := hZ n hn sole large evenFive small oddTwo mod14 bits residues mod8 d313 d157 d79 mod52 w prime dvdSeed h
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1_H2_R1
