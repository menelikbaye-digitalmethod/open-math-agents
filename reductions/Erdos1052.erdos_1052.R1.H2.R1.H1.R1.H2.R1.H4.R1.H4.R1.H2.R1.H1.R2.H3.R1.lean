import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2
-- Credit: @Rexarrior.
-- Uses @adammcarter’s finite product theorem and the unitary balance lemmas
-- in the ancestor reductions. The fixed-core split follows PR 5438.
-- Related forest arguments: rodolfoquint and krezojh (desk 214638, 206895)
-- and PR 42672. Here the charge of the binary descendants alone controls
-- the size and abundancy of the complementary set, including 19^e.

/-! Binary-origin prime chains and the exponent of 19 in the repeated-19 branch. -/

namespace NineteenSupplier

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq five_dvd_two_pow_add_one kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

open scoped Classical

private theorem mem_binaryDescendants {a p : ℕ} {P : Finset ℕ} :
    p ∈ (P.filter (fun s => (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r s))) ↔ p ∈ P ∧ (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r p) := by
  classical
  simp

private theorem descendant_parent {a p : ℕ} {P : Finset ℕ}
    (h : (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r p)) :
    p ∣ 2 ^ a + 1 ∨ ∃ q ∈ P, (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r q) ∧ p ∣ q + 1 := by
  obtain ⟨r, hr, hd, path⟩ := h
  cases path with
  | refl => exact Or.inl hd
  | tail pre edge =>
    rename_i q
    have hq : q ∈ P := by
      cases pre with
      | refl => exact hr
      | tail _ edge' => exact edge'.1
    exact Or.inr ⟨q, hq, ⟨r, hr, hd, pre⟩, edge.2⟩

private theorem descendant_next {a p q : ℕ} {P : Finset ℕ}
    (h : (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r p)) (hq : q ∈ P) (hd : q ∣ p+1) :
    (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r q) := by
  obtain ⟨r, hr, hrd, path⟩ := h
  exact ⟨r, hr, hrd, path.tail ⟨hq, hd⟩⟩

private theorem factorization_simple_prod {A : Finset ℕ}
    (hA : ∀ p ∈ A, p.Prime) (q : ℕ) :
    (∏ p ∈ A, p).factorization q = if q ∈ A then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (hA p hp).ne_zero)]
  calc
    ∑ p ∈ A, p.factorization q = ∑ p ∈ A, if p = q then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      by_cases h : p = q
      · subst q
        simp [(hA p hp).factorization_self]
      · have hz : p.factorization q = 0 := by
          by_contra hn
          exact h ((hA p hp).eq_of_factorization_pos hn)
        simp [h, hz]
    _ = _ := by simp

private theorem no_binary_nineteen {a : ℕ} (ha : a % 4 = 2) :
    ¬ 19 ∣ 2 ^ a + 1 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b := ⟨a / 2, by omega⟩
  intro h
  have hz := (ZMod.natCast_eq_zero_iff _ 19).mpr h
  push_cast at hz
  rw [mul_comm 2 b, pow_mul] at hz
  exact (show ∀ x : ZMod 19, x ^ 2 + 1 ≠ 0 by decide) _ hz

private theorem binary_component {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h19P : 19 ∉ P)
    (balance : (2 ^ a + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 19 ^ e * ∏ p ∈ P, p) :
    let A := (P.filter (fun s => (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r s)))
    let X := (2 ^ a + 1) * ∏ p ∈ A, (p + 1)
    X = 2 ^ X.factorization 2 * 19 ^ X.factorization 19 * ∏ p ∈ A, p := by
  classical
  let A := (P.filter (fun s => (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r s)))
  let X := (2 ^ a + 1) * ∏ p ∈ A, (p + 1)
  have hX : X ≠ 0 := by dsimp [X]; positivity
  have hsub : A ⊆ P := fun _ hp => (mem_binaryDescendants.mp hp).1
  have hA : ∀ p ∈ A, p.Prime := fun p hp => (hP p (hsub hp)).1
  have hApos : 0 < ∏ p ∈ A, p := Finset.prod_pos fun p hp => (hA p hp).pos
  let K := ({19} : Finset ℕ)
  have hk : ∀ c : ℕ, c.Prime → c ∣ 19 ^ e → c ∈ K :=
    prime_dvd_prime_pow (by decide)
  obtain ⟨hchild, hroot, -, -, -, -, -, -⟩ := facts hP hk balance
  have htwo : (2 : ℕ) ∉ A := fun hm => (hP 2 (hsub hm)).2 rfl
  have hnine : (19 : ℕ) ∉ A := fun hm => h19P (hsub hm)
  have hXprod : X ∣ (2 ^ a + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) := by
    have hd := Finset.prod_dvd_prod_of_subset A P (fun p => p + 1) hsub
    dsimp [X]
    exact mul_dvd_mul (dvd_mul_right (2 ^ a + 1) (1 + 19 ^ e)) hd
  have hmemb (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq19 : q ≠ 19) :
      q ∣ X ↔ q ∈ A := by
    constructor
    · intro hd
      have hz : q ∉ K := by simpa [K] using hq19
      rcases hq.dvd_mul.mp hd with hd | hd
      · have hp := hroot q hq hq2 hz hd
        exact mem_binaryDescendants.mpr ⟨hp, q, hp, hd, Relation.ReflTransGen.refl⟩
      · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
        obtain ⟨hpP, hpReach⟩ := mem_binaryDescendants.mp hp
        have hqP := hchild q hq hq2 hz p hpP hd
        exact mem_binaryDescendants.mpr ⟨hqP, descendant_next hpReach hqP hd⟩
    · intro hp
      rcases descendant_parent (mem_binaryDescendants.mp hp).2 with hd | ⟨p, hp, hreach, hd⟩
      · exact hd.mul_right _
      · have hpA : p ∈ A := mem_binaryDescendants.mpr ⟨hp, hreach⟩
        exact (hd.trans (Finset.dvd_prod_of_mem (fun t => t+1) hpA)).mul_left _
  have hpow (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq19 : q ≠ 19) :
      X.factorization q = if q ∈ A then 1 else 0 := by
    by_cases hm : q ∈ A
    · have h1 : 1 ≤ X.factorization q := by
        apply (hq.pow_dvd_iff_le_factorization hX).mp
        simpa using (hmemb q hq hq2 hq19).mpr hm
      have h2 : ¬ 2 ≤ X.factorization q := by
        intro h
        apply S_sq hP hk balance hq hq2 (by simpa [K] using hq19)
        rw [← pow_two]
        exact ((hq.pow_dvd_iff_le_factorization hX).mpr h).trans hXprod
      simp [hm]
      omega
    · exact by
        simp [hm, Nat.factorization_eq_zero_of_not_dvd (fun h => hm ((hmemb q hq hq2 hq19).mp h))]
  change X = _
  apply Nat.eq_of_factorization_eq hX (by positivity)
  intro q
  rw [Nat.factorization_mul (a := 2 ^ X.factorization 2 * 19 ^ X.factorization 19)
      (by positivity) hApos.ne', Finsupp.add_apply,
    Nat.factorization_mul (a := 2 ^ X.factorization 2) (b := 19 ^ X.factorization 19)
      (by positivity) (by positivity), Finsupp.add_apply,
    Nat.prime_two.factorization_pow, (show Nat.Prime 19 by decide).factorization_pow,
    factorization_simple_prod hA]
  by_cases hq2 : q = 2
  · subst q
    simp [htwo, Finsupp.single_apply]
  by_cases hq19 : q = 19
  · subst q
    simp [hnine, Finsupp.single_apply]
  have hzero : (Finsupp.single 2 (X.factorization 2)) q = 0 := by simp [Ne.symm hq2]
  have hzero' : (Finsupp.single 19 (X.factorization 19)) q = 0 := by simp [Ne.symm hq19]
  rw [hzero, hzero', add_zero, zero_add]
  by_cases hq : q.Prime
  · exact hpow q hq hq2 hq19
  have hnot : q ∉ A := fun hm => hq (hA q hm)
  simp [Nat.factorization_eq_zero_of_not_prime _ hq, hnot]

private theorem complementary_balance {a e : ℕ} {P A : Finset ℕ}
    (hA : A ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    (balance : (2 ^ a + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 19 ^ e * ∏ p ∈ P, p)
    (i j : ℕ)
    (hX : (2 ^ a + 1) * ∏ p ∈ A, (p + 1) = 2 ^ i * 19 ^ j * ∏ p ∈ A, p) :
    let B := P \ A
    (1 + 19 ^ e) * (∏ p ∈ B, (p + 1)) * (2 ^ i * 19 ^ j) =
      2 ^ (a+1) * 19 ^ e * ∏ p ∈ B, p := by
  classical
  let B := P \ A
  have hAp : 0 < ∏ p ∈ A, p := Finset.prod_pos fun p hp => (hP p (hA hp)).pos
  have hsplit (f : ℕ → ℕ) : (∏ p ∈ B, f p) * ∏ p ∈ A, f p = ∏ p ∈ P, f p :=
    Finset.prod_sdiff hA
  change (1 + 19 ^ e) * (∏ p ∈ B, (p + 1)) * (2 ^ i * 19 ^ j) = _
  apply Nat.eq_of_mul_eq_mul_right hAp
  calc
    _ = (1 + 19 ^ e) * (∏ p ∈ B, (p + 1)) * ((2 ^ a + 1) * ∏ p ∈ A, (p + 1)) := by rw [hX]; ring
    _ = (2 ^ a + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p+1) := by rw [← hsplit]; ring
    _ = _ := by rw [balance, ← hsplit]; ring

private theorem cross_bounds {a e : ℕ} {P A : Finset ℕ}
    (hA : A ⊆ P) (h3 : 3 ∈ A) (h5 : 5 ∈ A)
    (hP : ∀ p ∈ P, p.Prime)
    (balance : (2 ^ a + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 19 ^ e * ∏ p ∈ P, p)
    (i j : ℕ)
    (hX : (2 ^ a + 1) * ∏ p ∈ A, (p + 1) = 2 ^ i * 19 ^ j * ∏ p ∈ A, p) :
    i ≤ a ∧ 8 * 2 ^ (a - i) < 5 * 19 ^ j ∧ 19 ^ j < 2 ^ (a - i + 1) := by
  classical
  let B := P \ A
  have hB : B ⊆ P := Finset.sdiff_subset
  have hBp : 0 < ∏ p ∈ B, p := Finset.prod_pos fun p hp => (hP p (hB hp)).pos
  have hlB : ∏ p ∈ B, p ≤ ∏ p ∈ B, (p + 1) := Finset.prod_le_prod' fun p _ => by omega
  have hbal' : (1 + 19 ^ e) * (∏ p ∈ B, (p + 1)) * (2 ^ i * 19 ^ j) =
      2 ^ (a+1) * 19 ^ e * ∏ p ∈ B, p :=
    complementary_balance hA hP balance i j hX
  have hstrict : 2 ^ i * 19 ^ j < 2 ^ (a + 1) := by
    have hpos : 0 < 2 ^ i * 19 ^ j := by positivity
    have hh : 19 ^ e * (∏ p ∈ B, p) < (1 + 19 ^ e) * ∏ p ∈ B, (p+1) :=
      calc
        _ < (1 + 19 ^ e) * ∏ p ∈ B, p := Nat.mul_lt_mul_of_pos_right (by omega) hBp
        _ ≤ _ := Nat.mul_le_mul_left _ hlB
    apply Nat.lt_of_mul_lt_mul_left (a := 19 ^ e * (∏ p ∈ B, p))
    calc
      _ < _ * (2 ^ i * 19 ^ j) := Nat.mul_lt_mul_of_pos_right hh hpos
      _ = _ := by rw [hbal']; ring
  have hi : i ≤ a := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+1 ≤ i by omega)
    exact (not_lt_of_ge (hh.trans (Nat.le_mul_of_pos_right _ (by positivity)))) hstrict
  have hia : a = i + (a-i) := by omega
  have hbase : (2 : ℕ) ^ a = 2 ^ i * 2 ^ (a-i) := by
    rw [← pow_add, ← hia]
  have hupper : 19 ^ j < 2 ^ (a-i+1) := by
    rw [pow_succ, hbase, mul_assoc, ← pow_succ] at hstrict
    exact Nat.lt_of_mul_lt_mul_left hstrict
  have h35 : ({3, 5} : Finset ℕ) ⊆ A := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  let C := A \ ({3, 5} : Finset ℕ)
  have hC (f : ℕ → ℕ) : (∏ p ∈ C, f p) * ∏ p ∈ ({3, 5} : Finset ℕ), f p =
      ∏ p ∈ A, f p := Finset.prod_sdiff h35
  have hCp : 0 < ∏ p ∈ C, p := Finset.prod_pos fun p hp => (hP p (hA (Finset.mem_sdiff.mp hp).1)).pos
  have hlC : ∏ p ∈ C, p ≤ ∏ p ∈ C, (p + 1) := Finset.prod_le_prod' fun p _ => by omega
  have h35Plus : (∏ p ∈ ({3, 5} : Finset ℕ), (p + 1)) = 24 := by decide
  have h35Prod : (∏ p ∈ ({3, 5} : Finset ℕ), p) = 15 := by decide
  rw [← hC (fun p => p+1), ← hC (fun p => p), h35Plus, h35Prod] at hX
  have hlt : 8 * 2 ^ a * (3 * ∏ p ∈ C, p) < (2 ^ a + 1) * ((∏ p ∈ C, (p + 1)) * 24) := by
    have hh : 2 ^ a * (∏ p ∈ C, p) < (2 ^ a + 1) * ∏ p ∈ C, (p+1) :=
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hCp).trans_le (Nat.mul_le_mul_left _ hlC)
    have := Nat.mul_lt_mul_of_pos_right hh (show 0 < 24 by decide)
    convert this using 1 <;> ring
  rw [hX] at hlt
  have hcancel : 8 * 2 ^ a < 2 ^ i * (5 * 19 ^ j) := by
    have hscaled : (8 * 2^a) * (3 * ∏ p ∈ C, p) <
        (2^i * (5 * 19^j)) * (3 * ∏ p ∈ C, p) := by
      convert hlt using 1 <;> ring
    exact Nat.lt_of_mul_lt_mul_right hscaled
  rw [hbase, mul_left_comm] at hcancel
  exact ⟨hi, Nat.lt_of_mul_lt_mul_left hcancel, hupper⟩

private theorem at_least_three {b j : ℕ} (hlo : 8 * 2 ^ b < 5 * 19 ^ j)
    (hhi : 19 ^ j < 2 ^ (b+1)) : 3 ≤ j := by
  by_contra! h
  interval_cases j
  · norm_num at hlo
    have : 0 < (2 : ℕ)^b := by positivity
    omega
  · norm_num at hlo hhi
    have hb : 4 ≤ b := by
      by_contra! hh
      have := (Nat.pow_le_pow_right (by decide : 0 < 2) (show b+1 ≤ 4 by omega) :
        2^(b+1) ≤ 2^4)
      norm_num at this
      omega
    have := (Nat.pow_le_pow_right (by decide : 0 < 2) hb : 2^4 ≤ 2^b)
    norm_num at this
    omega
  · norm_num at hlo hhi
    have hb : 8 ≤ b := by
      by_contra! hh
      have := (Nat.pow_le_pow_right (by decide : 0 < 2) (show b+1 ≤ 8 by omega) :
        2^(b+1) ≤ 2^8)
      norm_num at this
      omega
    have := (Nat.pow_le_pow_right (by decide : 0 < 2) hb : 2^8 ≤ 2^b)
    norm_num at this
    omega

/-- The binary descendants supply at least three powers of 19. Their contribution is
quantitatively tied to the 2-adic valuation of the rest of the simple-prime successors. -/
theorem binary_supplies {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h19P : 19 ∉ P)
    (balance : (2 ^ a + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 19 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) :
    let A := (P.filter (fun s => (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r s)))
    let i := ∑ p ∈ A, (p + 1).factorization 2
    let j := ∑ p ∈ A, (p + 1).factorization 19
    let B := P \ A
    i ≤ a ∧ 3 ≤ j ∧ 8 * 2 ^ (a - i) < 5 * 19 ^ j ∧ 19 ^ j < 2 ^ (a - i + 1) ∧
      (1 + 19 ^ e) * (∏ p ∈ B, (p + 1)) * (2 ^ i * 19 ^ j) =
        2 ^ (a+1) * 19 ^ e * ∏ p ∈ B, p := by
  classical
  let A := (P.filter (fun s => (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r s)))
  have hsub : A ⊆ P := fun _ hp => (mem_binaryDescendants.mp hp).1
  obtain ⟨h3, h5, -, -⟩ := setup5 hP (by decide : Nat.Prime 19) (by decide) balance ha
  have h5reach : (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r 5) :=
    ⟨5, h5, five_dvd_two_pow_add_one ha, Relation.ReflTransGen.refl⟩
  have h3reach : (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r 3) := descendant_next h5reach h3 (by decide)
  have h5A : 5 ∈ A := mem_binaryDescendants.mpr ⟨h5, h5reach⟩
  have h3A : 3 ∈ A := mem_binaryDescendants.mpr ⟨h3, h3reach⟩
  have ha0 : a ≠ 0 := by omega
  have ha2 : ¬ 2 ∣ 2 ^ a + 1 := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
    rw [pow_succ]
    omega
  have hf (q : ℕ) (h : ¬ q ∣ 2 ^ a + 1) :
      ((2 ^ a + 1) * ∏ p ∈ A, (p+1)).factorization q =
        ∑ p ∈ A, (p+1).factorization q := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h, zero_add, Nat.factorization_prod_apply (fun _ _ => by positivity)]
  have hX := binary_component hP h19P balance
  dsimp only at hX
  change (2 ^ a + 1) * ∏ p ∈ A, (p + 1) = _ at hX
  rw [hf 2 ha2, hf 19 (no_binary_nineteen ha)] at hX
  obtain ⟨hi, hlo, hhi⟩ := cross_bounds hsub h3A h5A (fun p hp => (hP p hp).1) balance _ _ hX
  exact ⟨hi, at_least_three hlo hhi, hlo, hhi,
    complementary_balance hsub (fun p hp => (hP p hp).1) balance _ _ hX⟩

/-- Binary-supply bound under the hypotheses of the exact contest step. -/
theorem exact_step_supply {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19)
    (ha : padicValNat 2 n % 4 = 2) :
    let a := padicValNat 2 n
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({19} : Finset ℕ))
    let A := (P.filter (fun s => (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r s)))
    let i := ∑ p ∈ A, (p + 1).factorization 2
    let j := ∑ p ∈ A, (p + 1).factorization 19
    let e := n.factorization 19
    let B := P \ A
    i ≤ a ∧ 3 ≤ j ∧ 8 * 2 ^ (a-i) < 5 * 19 ^ j ∧ 19 ^ j < 2 ^ (a-i+1) ∧
      (1 + 19 ^ e) * (∏ p ∈ B, (p + 1)) * (2 ^ i * 19 ^ j) =
        2 ^ (a+1) * 19 ^ e * ∏ p ∈ B, p := by
  classical
  obtain ⟨h19n, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have h19pf := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19), h19n, h.2.ne'⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one h h19pf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at balance
  exact binary_supplies hP (by simp) balance ha

private theorem complement_card_le {B : Finset ℕ} {a e i j : ℕ}
    (hB : ∀ p ∈ B, p.Prime ∧ p ≠ 2)
    (hbal : (1 + 19 ^ e) * (∏ p ∈ B, (p + 1)) * (2 ^ i * 19 ^ j) =
      2 ^ (a+1) * 19 ^ e * ∏ p ∈ B, p) :
    B.card ≤ a-i := by
  have hcore : 2 ∣ (1 + 19 ^ e) := by
    apply Nat.dvd_of_mod_eq_zero
    have he := (show 19 ≡ 1 [MOD 2] by decide).pow e
    rw [one_pow] at he
    rw [Nat.add_mod, (show 19 ^ e % 2 = 1 from he)]
  have hprod : 2 ^ B.card ∣ ∏ p ∈ B, (p+1) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hpodd := Nat.odd_iff.mp ((hB p hp).1.odd_of_ne_two (hB p hp).2)
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hd : 2 ^ (B.card + 1 + i) ∣ (1 + 19 ^ e) * (∏ p ∈ B, (p + 1)) * (2 ^ i * 19 ^ j) := by
    rw [pow_add, pow_succ']
    exact mul_dvd_mul (mul_dvd_mul hcore hprod) (dvd_mul_right _ _)
  rw [hbal] at hd
  have hBpos : 0 < ∏ p ∈ B, p := Finset.prod_pos fun p hp => (hB p hp).1.pos
  have hd' := (Nat.prime_two.pow_dvd_iff_le_factorization
    (by positivity : 2 ^ (a+1) * 19 ^ e * (∏ p ∈ B, p) ≠ 0)).mp hd
  have h2B : 2 ∉ B := fun h2 => (hB 2 h2).2 rfl
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, (show Nat.Prime 19 by decide).factorization_pow,
    factorization_simple_prod (fun p hp => (hB p hp).1)] at hd'
  simp [h2B, Finsupp.single_apply] at hd'
  omega

private theorem complement_abundancy {B : Finset ℕ} {a e i j : ℕ}
    (hB : ∀ p ∈ B, p.Prime) (hi : i ≤ a) (hnot : 19 ^ e ∉ B)
    (hbal : (1 + 19 ^ e) * (∏ p ∈ B, (p + 1)) * (2 ^ i * 19 ^ j) =
      2 ^ (a+1) * 19 ^ e * ∏ p ∈ B, p) :
    ∏ p ∈ insert (19 ^ e) B, (1 + (p : ℝ)⁻¹) = (2 : ℝ) ^ (a-i+1) / 19 ^ j := by
  have hp (p : ℕ) (hp : p ∈ insert (19 ^ e) B) : (0 : ℝ) < p := by
    rcases Finset.mem_insert.mp hp with h | h
    · rw [h]
      positivity
    · exact_mod_cast (hB p h).pos
  have hw (p : ℕ) (hp' : p ∈ insert (19 ^ e) B) :
      1 + (p : ℝ)⁻¹ = (1 + (p : ℝ)) / (p : ℝ) := by
    field_simp [(hp p hp').ne'] <;> ring
  have hpos : 0 < ∏ p ∈ insert (19 ^ e) B, (p : ℝ) := Finset.prod_pos hp
  rw [Finset.prod_congr rfl hw, Finset.prod_div_distrib]
  apply (div_eq_div_iff hpos.ne' (by positivity : (19 : ℝ) ^ j ≠ 0)).2
  rw [Finset.prod_insert hnot, Finset.prod_insert hnot]
  have hnorm : (1 + 19 ^ e) * (∏ p ∈ B, (p + 1)) * 19 ^ j =
      2 ^ (a-i+1) * 19 ^ e * ∏ p ∈ B, p := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ i)
    calc
      _ = (1 + 19 ^ e) * (∏ p ∈ B, (p + 1)) * (2 ^ i * 19 ^ j) := by ring
      _ = _ := by
        rw [hbal, show a+1 = i+(a-i+1) by omega, pow_add]
        ring
  push_cast
  have hh := congrArg (fun x : ℕ => (x : ℝ)) hnorm
  push_cast at hh
  simpa only [add_comm (1 : ℝ), mul_assoc] using hh

/-- A uniform bound on the binary 19-adic supply gives a uniform bound on
the exponent of 19 in the exact step. -/
theorem bounded_binaryCharge_bounds_exponent (J : ℕ) :
    ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
      padicValNat 2 n % 4 = 2 → (let a := padicValNat 2 n; let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({19} : Finset ℕ)); ∑ p ∈ (P.filter (fun s => (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r s))), (p+1).factorization 19) ≤ J → n.factorization 19 ≤ E := by
  classical
  let families (b j k : ℕ) : Set (Finset ℕ) :=
    {T | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧
      ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = (2 : ℝ) ^ (b+1) / 19 ^ j}
  let sets := ⋃ b ∈ Set.Iic (19 ^ J), ⋃ j ∈ Set.Iic J, ⋃ k ∈ Set.Iic (19 ^ J + 1),
    families b j k
  have hf : sets.Finite :=
    (Set.finite_Iic _).biUnion fun b _ =>
      (Set.finite_Iic _).biUnion fun j _ =>
        (Set.finite_Iic _).biUnion fun k _ =>
          OMA.R_Erdos1052_erdos_1052_R1.finite_finsets_prod_one_add_inv k _
  have hf' := hf.biUnion fun T _ => T.finite_toSet
  obtain ⟨E, hE⟩ := hf'.bddAbove
  refine ⟨E, fun n hn hS ha hJ => ?_⟩
  let a := padicValNat 2 n
  let e := n.factorization 19
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({19} : Finset ℕ))
  let A := (P.filter (fun s => (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r s)))
  let B := P \ A
  let i := ∑ p ∈ A, (p + 1).factorization 2
  let j := (let a := padicValNat 2 n; let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({19} : Finset ℕ)); ∑ p ∈ (P.filter (fun s => (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r s))), (p+1).factorization 19)
  let b := a-i
  have hB (p : ℕ) (hp : p ∈ B) : p.Prime ∧ p ≠ 2 := by
    have hpP := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpP),
      Finset.ne_of_mem_erase hpP⟩
  have hnot19 : 19 ∉ B := by simp [B, P]
  have he : e ≠ 0 := by
    have hp := ((hS 19).mpr rfl).2.2
    have hp' := ((show Nat.Prime 19 by decide).pow_dvd_iff_le_factorization hn.2.ne').mp hp
    exact (zero_lt_two.trans_le hp').ne'
  have hnot : 19 ^ e ∉ B := by
    intro hh
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 19) (hB _ hh).1).mp
      (dvd_pow_self _ he)
    exact hnot19 (heq.symm ▸ hh)
  obtain ⟨hi, -, hlo, -, hbal⟩ := exact_step_supply hn hS ha
  change i ≤ a at hi
  change 8 * 2 ^ b < 5 * 19 ^ j at hlo
  change (1 + 19 ^ e) * (∏ p ∈ B, (p + 1)) * (2 ^ i * 19 ^ j) =
    2 ^ (a+1) * 19 ^ e * ∏ p ∈ B, p at hbal
  have hb : b ≤ 19 ^ J := by
    have hb₂ := Nat.lt_pow_self (n := b) (by decide : 1 < 2)
    have hj : 19 ^ j ≤ 19 ^ J := Nat.pow_le_pow_right (by decide : 0 < 19) hJ
    omega
  let T := insert (19 ^ e) B
  have hTcard : T.card ≤ 19 ^ J + 1 := by
    have hc := complement_card_le hB hbal
    rw [show T.card = B.card + 1 from Finset.card_insert_of_notMem hnot]
    omega
  have hTpos (p : ℕ) (hp : p ∈ T) : 0 < p := by
    rcases Finset.mem_insert.mp hp with h | h
    · rw [h]
      positivity
    · exact (hB p h).1.pos
  have hT : T ∈ sets := by
    simp only [sets, Set.mem_iUnion, Set.mem_Iic]
    exact ⟨b, hb, j, hJ, T.card, hTcard, rfl, hTpos,
      complement_abundancy (fun p hp => (hB p hp).1) hi hnot hbal⟩
  have hx : 19 ^ e ≤ E := hE (Set.mem_biUnion (x := T) hT (Finset.mem_insert_self _ _))
  exact (Nat.lt_pow_self (by decide : 1 < 19)).le.trans hx


end NineteenSupplier

open scoped Classical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R1

/-- Bound the powers of 19 supplied by successors in the binary-rooted forest. -/
def H1 : Prop :=
  ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    let a := padicValNat 2 n
    let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({19} : Finset ℕ))
    let A := P.filter fun s => ∃ r ∈ P, r ∣ 2^a + 1 ∧
      Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x+1) r s
    (∑ p ∈ A, (p+1).factorization 19) ≤ J

/-- For each fixed exponent of 19, bound the exponent of 2. -/
def H2 : Prop :=
  ∀ e : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 = e → e % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2.H3 := by
  classical
  rintro ⟨J, hJ⟩ h₂
  obtain ⟨E, hE⟩ := NineteenSupplier.bounded_binaryCharge_bounds_exponent J
  let B : ℕ → ℕ := fun e => Classical.choose (h₂ e)
  refine ⟨(Finset.range (E+1)).sup B, ?_⟩
  intro n hn hs he h20 h28 h4
  have hcap := hE n hn hs h4 (hJ n hn hs he h20 h28 h4)
  have hmem : n.factorization 19 ∈ Finset.range (E+1) := Finset.mem_range.mpr (by omega)
  have hb : padicValNat 2 n ≤ B (n.factorization 19) :=
    Classical.choose_spec (h₂ (n.factorization 19)) n hn hs rfl he h20 h28 h4
  exact hb.trans (Finset.le_sup hmem)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R1
