import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R3

open scoped Classical

noncomputable section

private theorem existsOutside (A B D : Finset ℕ)
    (hcard : (B.card : ℚ) + (D.card : ℚ) < (A.card : ℚ)) :
    ∃ n ∈ A, n ∉ B ∧ n ∉ D := by
  have hnat : B.card + D.card < A.card := by exact_mod_cast hcard
  by_contra h
  have hsub : A ⊆ B ∪ D := by
    intro n hn
    apply Finset.mem_union.mpr
    by_cases hb : n ∈ B
    · exact Or.inl hb
    · by_cases hd : n ∈ D
      · exact Or.inr hd
      · exact (h ⟨n, hn, hb, hd⟩).elim
  have hunion : (B ∪ D).card ≤ B.card + D.card := by
    first
    | exact Finset.card_union_le B D
    | exact Finset.card_union_le
    | exact?
  exact (not_le_of_gt hnat) ((Finset.card_le_card hsub).trans hunion)

private theorem liftCarry (p n i j : ℕ) (hp : 0 < p) (hi : i < p)
    (hin : i ≤ n) (hd : p ∣ n - i)
    (hc : p ^ j ≤ 2 * (((n - i) / p) % p ^ j)) :
    p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) := by
  let q := (n - i) / p
  let r := q % p ^ j
  change p ^ j ≤ 2 * r at hc
  have hr : r < p ^ j := Nat.mod_lt _ (pow_pos hp _)
  have hdiv := Nat.mod_add_div (n - i) p
  rw [Nat.mod_eq_zero_of_dvd hd, zero_add] at hdiv
  have hrepr : n = i + p * q := by
    change n = i + p * ((n - i) / p)
    omega
  have hstep : r + 1 ≤ p ^ j := by omega
  have hb := Nat.mul_le_mul_left p hstep
  rw [Nat.mul_add, Nat.mul_one] at hb
  have hrem : i + p * r < p * p ^ j := by omega
  have hi' : i < p * p ^ j := by omega
  have hpm : (p * q) % (p * p ^ j) = p * r := by
    change (p * q) % (p * p ^ j) = p * (q % p ^ j)
    first
    | exact Nat.mul_mod_mul_left p q (p ^ j)
    | exact?
  have hmod : n % (p * p ^ j) = i + p * r := by
    calc
      n % (p * p ^ j) = (i + p * q) % (p * p ^ j) :=
        congrArg (fun a : ℕ => a % (p * p ^ j)) hrepr
      _ = i + p * r := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hi', hpm, Nat.mod_eq_of_lt hrem]
  rw [pow_succ', hmod]
  calc
    p * p ^ j ≤ p * (2 * r) := Nat.mul_le_mul_left p hc
    _ = 2 * (p * r) := by ring
    _ ≤ 2 * (i + p * r) := by omega

private theorem indexLePow (p j : ℕ) (hp : 2 ≤ p) : j ≤ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpos : 0 < p ^ j := pow_pos (by omega) _
    rw [pow_succ]
    calc
      j + 1 ≤ p ^ j * 2 := by omega
      _ ≤ p ^ j * p := Nat.mul_le_mul_left _ hp

def H1 : Prop :=
  ∀ k : ℕ, ∃ P u Q : ℕ, max 3 (2 * k + 1) < P ∧ 4 ≤ u ∧ 0 < Q ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ Q) ∧
    (∀ p : ℕ, p.Prime → p ≤ P → p ∣ Q) ∧
    (∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P) ∧
    ∃ ε : ℚ, 0 < ε ∧ ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
      (((k : ℚ) + 1) / (P : ℚ) +
        1000 * ((k : ℚ) + 1) * (2 / 3 : ℚ) ^ (u / 2) + ε) *
        ((X : ℚ) / (Q : ℚ)) <
      (((Finset.Ioc k X).filter (fun n =>
        Q ∣ n + 1 ∧
        ∀ p : ℕ, p.Prime → P < p → X < p ^ u → ∀ i ≤ k,
          p ∣ n - i → ¬ (p ^ 2 ∣ n - i) →
          ∃ j : ℕ, 1 ≤ j ∧ j ≤ u ∧ p ^ j ≤ 2 * (n % p ^ j))).card : ℚ)

def H2 : Prop :=
  ∀ k P Q : ℕ, 0 < Q →
    (∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P) →
    ∀ δ : ℚ, 0 < δ → ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
      (((Finset.Ioc k X).filter (fun n =>
        Q ∣ n + 1 ∧
        ∃ p : ℕ, p.Prime ∧ P < p ∧ ∃ i : ℕ, i ≤ k ∧ p ^ 2 ∣ n - i)).card : ℚ) ≤
      (((k : ℚ) + 1) / (P : ℚ) + δ) * ((X : ℚ) / (Q : ℚ))

def H3 : Prop :=
  ∀ k P u Q : ℕ, max 3 (2 * k + 1) < P → 4 ≤ u → 0 < Q →
    (∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P) →
    ∀ δ : ℚ, 0 < δ → ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
      (((Finset.Ioc k X).filter (fun n =>
        Q ∣ n + 1 ∧
        ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ u ≤ X ∧
          ∃ i : ℕ, i ≤ k ∧ p ∣ n - i ∧
            ∀ j : ℕ, 1 ≤ j → p ^ (2 * (j + 1)) ≤ X →
              ¬ (p ^ j ≤ 2 * (((n - i) / p) % p ^ j)))).card : ℚ) ≤
      (1000 * ((k : ℚ) + 1) * (2 / 3 : ℚ) ^ (u / 2) + δ) *
        ((X : ℚ) / (Q : ℚ))

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2.H2 := by
  intro h1 h2 h3 k
  obtain ⟨P, u, Q, hP, hu, hQ, hprimePow, hprimeDvd, hsupport, ε, hε, hlarge⟩ := h1 k
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨Ms, hs⟩ := h2 k P Q hQ hsupport (ε / 3) hδ
  obtain ⟨Mt, ht⟩ := h3 k P u Q hP hu hQ hsupport (ε / 3) hδ
  obtain ⟨X, hX, hcount⟩ := hlarge (max Ms Mt)
  have hsX := hs X ((le_max_left Ms Mt).trans hX)
  have htX := ht X ((le_max_right Ms Mt).trans hX)
  let a : ℚ := ((k : ℚ) + 1) / (P : ℚ)
  let b : ℚ := 1000 * ((k : ℚ) + 1) * (2 / 3 : ℚ) ^ (u / 2)
  let t : ℚ := (X : ℚ) / (Q : ℚ)
  have ht0 : 0 ≤ t := by
    dsimp [t]
    positivity
  have hbudget : (a + ε / 3) * t + (b + ε / 3) * t ≤ (a + b + ε) * t := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) ht0
  have hsum := lt_of_le_of_lt (le_trans (add_le_add hsX htX) hbudget) hcount
  obtain ⟨n, hn, hns, hnt⟩ := existsOutside _ _ _ hsum
  rw [Finset.mem_filter] at hn
  have hkn : k < n := (Finset.mem_Ioc.mp hn.1).1
  refine ⟨n, hkn, ?_, ?_⟩
  · intro p hp hpk
    exact (hprimePow p hp hpk).trans hn.2.1
  · intro p hp hkp _ i hi
    letI : Fact p.Prime := ⟨hp⟩
    by_cases hv : padicValNat p (n - i) = 0
    · rw [hv]
      exact Nat.zero_le _
    have hin : i ≤ n := by omega
    have hpos : 0 < n - i := by omega
    have hip : i < p := by omega
    have hpower : ∀ e : ℕ, e ≤ padicValNat p (n - i) → p ^ e ∣ n - i := by
      intro e he
      have hfull : p ^ padicValNat p (n - i) ∣ n - i := by
        first
        | exact pow_padicValNat_dvd p (n - i)
        | exact pow_padicValNat_dvd
        | apply pow_padicValNat_dvd <;> omega
        | exact?
      have hsplit : e + (padicValNat p (n - i) - e) = padicValNat p (n - i) := by
        omega
      rw [← hsplit, pow_add] at hfull
      exact dvd_trans ⟨p ^ (padicValNat p (n - i) - e), rfl⟩ hfull
    have hd : p ∣ n - i := by
      simpa only [pow_one] using hpower 1 (by omega)
    have hpP : P < p := by
      by_contra h
      have hpN : p ∣ n + 1 := (hprimeDvd p hp (by omega)).trans hn.2.1
      have hadd : p ∣ (n - i) + (i + 1) := by
        rw [show (n - i) + (i + 1) = n + 1 by omega]
        exact hpN
      have hdiff := Nat.dvd_sub hadd hd
      rw [show (n - i) + (i + 1) - (n - i) = i + 1 by omega] at hdiff
      have hle := Nat.le_of_dvd (show 0 < i + 1 by omega) hdiff
      omega
    have hnosquare : ¬ (p ^ 2 ∣ n - i) := by
      intro h
      apply hns
      exact Finset.mem_filter.mpr ⟨hn.1, hn.2.1, p, hp, hpP, i, hi, h⟩
    have hvle : padicValNat p (n - i) ≤ 1 := by
      by_contra h
      exact hnosquare (hpower 2 (by omega))
    have hcarry : ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j) := by
      by_cases hcut : X < p ^ u
      · obtain ⟨j, hj, _, hc⟩ := hn.2.2 p hp hpP hcut i hi hd hnosquare
        exact ⟨j, hj, hc⟩
      · by_contra hnone
        apply hnt
        refine Finset.mem_filter.mpr ⟨hn.1, hn.2.1, p, hp, hpP, le_of_not_gt hcut,
          i, hi, hd, ?_⟩
        intro j _ _ hc
        exact hnone ⟨j + 1, by omega, liftCarry p n i j hp.pos hip hin hd hc⟩
    obtain ⟨j, hj, hc⟩ := hcarry
    have hpow : p ^ j ≤ 2 * n := hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
    have hjpow := indexLePow p j hp.two_le
    apply hvle.trans
    apply Finset.card_pos.mpr
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, hc⟩⟩

end

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R3
