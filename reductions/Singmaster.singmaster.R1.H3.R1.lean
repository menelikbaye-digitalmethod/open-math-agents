import OMAReductions.R_Singmaster_singmaster_R1

-- Reduction Singmaster.singmaster.R1.H3.R1
-- of step Singmaster.singmaster.R1.H3
-- Credit: @galkatz373

/-!
# Pascal symmetry, exponential column bound, small-column elimination (`k ≤ 4`), and logarithmic-vs-intermediate edge split for Singmaster.singmaster.R1.H3

Given any target `t > 1` and the edge region
`E(t) = {p ∈ Singmaster.solutions t | ¬ (L(p.1) ≤ p.2 ∧ p.2 + L(p.1) ≤ p.1)}`
with `L(n) = Real.exp (Real.log (n : ℝ) ^ ((3 : ℝ) / 4))`:
1. **Exact Pascal symmetry & finiteness:** under `swap (n, k) = (n, n - k)`, every `(n, k) ∈ E(t)`
   maps into `EL(t) ∪ swap '' EL(t)`, where `EL(t)` restricts unconditionally to the left half
   `2 * k ≤ n` with `(k : ℝ) < L(n)`. Moreover `n ≤ Nat.choose n k = t` proves `EL(t)` is finite,
   so `E(t).ncard ≤ 2 * EL(t).ncard`.
2. **Unconditional exponential column bound:** for every `(n, k) ∈ EL(t)`, `2 * k ≤ n` forces
   `2 ^ k ≤ Nat.choose (2 * k) k ≤ Nat.choose n k = t`.
3. **Unconditional strict column monotonicity & elimination of `k ∈ {1, 2, 3, 4}`:** for fixed
   `1 ≤ k`, `n ↦ Nat.choose n k` is strictly increasing for `k ≤ n`, so `Prod.snd` is injective on
   `EL(t)`. Hence the four small columns `1 ≤ k ≤ 4` contribute at most `4` solutions in `EL(t)`
   (at most `8` in `E(t)`).
4. **Logarithmic vs. intermediate edge split for `5 ≤ k ≤ n / 2`:**
   - `H1`: bounded count of left-edge solutions with `5 ≤ k`, `2 * k ≤ n`, `2 ^ k ≤ t`, and
     `(k : ℝ) ≤ Real.log (n : ℝ)` (small-column Diophantine regime).
   - `H2`: bounded count of left-edge solutions with `5 ≤ k`, `2 * k ≤ n`, `2 ^ k ≤ t`, and
     `Real.log (n : ℝ) < (k : ℝ) < Real.exp (Real.log (n : ℝ) ^ ((3 : ℝ) / 4))` (intermediate
     analytic edge regime).
-/

namespace OMA.R_Singmaster_singmaster_R1_H3_R1

open Finset

private theorem choose_strictMono_left {k n₁ n₂ : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n₁) (hlt : n₁ < n₂) :
    Nat.choose n₁ k < Nat.choose n₂ k := by
  induction n₂, hlt using Nat.le_induction with
  | base =>
    have hkeq : (k - 1).succ = k := by omega
    have hpos : 0 < Nat.choose n₁ (k - 1) := Nat.choose_pos (by omega)
    conv_rhs => rw [← hkeq, Nat.choose_succ_succ]
    rw [hkeq]
    omega
  | succ m hm ih =>
    have hstep : Nat.choose m k < Nat.choose (m + 1) k := by
      have hkeq : (k - 1).succ = k := by omega
      have hpos : 0 < Nat.choose m (k - 1) := Nat.choose_pos (by omega)
      conv_rhs => rw [← hkeq, Nat.choose_succ_succ]
      rw [hkeq]
      omega
    exact lt_trans ih hstep

private theorem choose_ge_self {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : n ≤ Nat.choose n k := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    by_cases hk1 : k = 1
    · subst hk1; simp
    by_cases hkm : k = m
    · subst hkm
      rw [← Nat.choose_symm (by omega : k ≤ k + 1), show k + 1 - k = 1 by omega]
      simp
    have hkeq : (k - 1).succ = k := by omega
    have h1 : m ≤ Nat.choose m k := ih hk (by omega)
    have h2 : 1 ≤ Nat.choose m (k - 1) := Nat.choose_pos (by omega)
    conv_rhs => rw [← hkeq, Nat.choose_succ_succ]
    rw [hkeq]
    omega

private theorem two_pow_le_central_choose (k : ℕ) : 2 ^ k ≤ Nat.choose (2 * k) k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have h1 : Nat.choose (2 * (m + 1)) (m + 1) =
        Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ]
    have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
      have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
      rw [show 2 * m + 1 - m = m + 1 by omega] at this
      exact this
    have hge : Nat.choose (2 * m) m ≤ Nat.choose (2 * m + 1) m :=
      Nat.choose_le_choose m (by omega)
    rw [h1, hsym, pow_succ']
    omega

private theorem two_pow_le_choose_of_two_mul_le {n k : ℕ} (h2k : 2 * k ≤ n) :
    2 ^ k ≤ Nat.choose n k :=
  le_trans (two_pow_le_central_choose k) (Nat.choose_le_choose k h2k)

private theorem solutions_finite (t : ℕ) : (Singmaster.solutions t).Finite := by
  have hsub : Singmaster.solutions t ⊆
      ((Finset.Icc 1 t ×ˢ Finset.Icc 1 t : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨n, k⟩ ⟨hk1, hkn, hch⟩
    have hnt : n ≤ t := hch ▸ choose_ge_self hk1 hkn
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨by omega, hnt⟩, ⟨hk1, by omega⟩⟩
  exact (Finset.finite_toSet _).subset hsub

/-- Small-column logarithmic regime: uniformly bounded number of left-half solutions `(n, k)` to
`C(n, k) = t` with `5 ≤ k`, `2 * k ≤ n`, `2 ^ k ≤ t`, and `k ≤ log n`. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ t : ℕ, 1 < t →
    {p : ℕ × ℕ | p ∈ Singmaster.solutions t ∧ 5 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ 2 ^ p.2 ≤ t ∧
      (p.2 : ℝ) ≤ Real.log (p.1 : ℝ)}.ncard ≤ C

/-- Intermediate edge regime: uniformly bounded number of left-half solutions `(n, k)` to
`C(n, k) = t` with `5 ≤ k`, `2 * k ≤ n`, `2 ^ k ≤ t`, and
`log n < k < exp((log n)^(3/4))`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ t : ℕ, 1 < t →
    {p : ℕ × ℕ | p ∈ Singmaster.solutions t ∧ 5 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ 2 ^ p.2 ≤ t ∧
      Real.log (p.1 : ℝ) < (p.2 : ℝ) ∧
      (p.2 : ℝ) < Real.exp (Real.log (p.1 : ℝ) ^ ((3 : ℝ) / 4))}.ncard ≤ C

theorem main : H1 → H2 → OMA.R_Singmaster_singmaster_R1.H3 := by
  rintro ⟨C1, hC1⟩ ⟨C2, hC2⟩
  refine ⟨2 * (4 + C1 + C2), ?_⟩
  intro t ht
  let L : ℕ → ℝ := fun n => Real.exp (Real.log (n : ℝ) ^ ((3 : ℝ) / 4))
  let E : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p ∈ Singmaster.solutions t ∧ ¬ (L p.1 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) + L p.1 ≤ (p.1 : ℝ))}
  let EL : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p ∈ Singmaster.solutions t ∧ 2 * p.2 ≤ p.1 ∧ (p.2 : ℝ) < L p.1}
  let swap : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.1 - p.2)
  have hEL_fin : EL.Finite := (solutions_finite t).subset (fun _ hp => hp.1)
  have hE_sub : E ⊆ EL ∪ swap '' EL := by
    rintro ⟨n, k⟩ ⟨hsol, hnot⟩
    rcases hsol with ⟨hk1, hkn, hch⟩
    have hlt_or : (k : ℝ) < L n ∨ ((n - k : ℕ) : ℝ) < L n := by
      have hsubR : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hkn)]
      rw [hsubR]
      by_contra hboth
      push Not at hboth
      exact hnot ⟨hboth.1, by linarith only [hboth.2]⟩
    by_cases h2k : 2 * k ≤ n
    · left
      refine ⟨⟨hk1, hkn, hch⟩, h2k, ?_⟩
      rcases hlt_or with hkL | hnkL
      · exact hkL
      · have hle : (k : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ n - k)
        exact lt_of_le_of_lt hle hnkL
    · right
      refine ⟨(n, n - k), ⟨⟨by omega, by omega, by rw [Nat.choose_symm (le_of_lt hkn)]; exact hch⟩,
        by omega, ?_⟩, ?_⟩
      · rcases hlt_or with hkL | hnkL
        · have hle : ((n - k : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : n - k ≤ k)
          exact lt_of_le_of_lt hle hkL
        · exact hnkL
      · dsimp only [swap]; ext <;> simp; omega
  have hE_le : E.ncard ≤ 2 * EL.ncard := by
    have hfin_u : (EL ∪ swap '' EL).Finite := hEL_fin.union (hEL_fin.image swap)
    calc E.ncard ≤ (EL ∪ swap '' EL).ncard := Set.ncard_le_ncard hE_sub hfin_u
      _ ≤ EL.ncard + (swap '' EL).ncard := Set.ncard_union_le EL (swap '' EL)
      _ ≤ EL.ncard + EL.ncard := Nat.add_le_add_left (Set.ncard_image_le hEL_fin) _
      _ = 2 * EL.ncard := by ring
  let S0 : Set (ℕ × ℕ) := {p : ℕ × ℕ | p ∈ EL ∧ p.2 ≤ 4}
  let S1 : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p ∈ Singmaster.solutions t ∧ 5 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ 2 ^ p.2 ≤ t ∧
      (p.2 : ℝ) ≤ Real.log (p.1 : ℝ)}
  let S2 : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p ∈ Singmaster.solutions t ∧ 5 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ 2 ^ p.2 ≤ t ∧
      Real.log (p.1 : ℝ) < (p.2 : ℝ) ∧ (p.2 : ℝ) < L p.1}
  have hS0_fin : S0.Finite := hEL_fin.subset (fun _ hp => hp.1)
  have hS1_fin : S1.Finite := (solutions_finite t).subset (fun _ hp => hp.1)
  have hS2_fin : S2.Finite := (solutions_finite t).subset (fun _ hp => hp.1)
  have hS0_card : S0.ncard ≤ 4 := by
    have hinj : Set.InjOn Prod.snd S0 := by
      rintro ⟨n₁, k₁⟩ h1 ⟨n₂, k₂⟩ h2 heq
      dsimp only at heq
      subst heq
      have hsol1 := h1.1.1
      have hsol2 := h2.1.1
      have hneq : n₁ = n₂ := by
        rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
        · exfalso
          have := choose_strictMono_left hsol1.1 (le_of_lt hsol1.2.1) hlt
          rw [hsol1.2.2, hsol2.2.2] at this
          exact lt_irrefl t this
        · rfl
        · exfalso
          have := choose_strictMono_left hsol2.1 (le_of_lt hsol2.2.1) hgt
          rw [hsol1.2.2, hsol2.2.2] at this
          exact lt_irrefl t this
      rw [hneq]
    have himg : Prod.snd '' S0 ⊆ ((Finset.Icc 1 4 : Finset ℕ) : Set ℕ) := by
      rintro k ⟨⟨n, k'⟩, hp, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨hp.1.1.1, hp.2⟩
    calc S0.ncard = (Prod.snd '' S0).ncard := hinj.ncard_image.symm
      _ ≤ ((Finset.Icc 1 4 : Finset ℕ) : Set ℕ).ncard :=
          Set.ncard_le_ncard himg (Finset.finite_toSet _)
      _ = 4 := by rw [Set.ncard_coe_finset]; decide
  have hEL_sub : EL ⊆ S0 ∪ (S1 ∪ S2) := by
    rintro ⟨n, k⟩ hp
    rcases hp with ⟨hsol, h2k, hkL⟩
    by_cases hk4 : k ≤ 4
    · exact Or.inl ⟨⟨hsol, h2k, hkL⟩, hk4⟩
    · right
      have hk5 : 5 ≤ k := by omega
      have h2pow : 2 ^ k ≤ t := hsol.2.2 ▸ two_pow_le_choose_of_two_mul_le h2k
      by_cases hlog : (k : ℝ) ≤ Real.log (n : ℝ)
      · exact Or.inl ⟨hsol, hk5, h2k, h2pow, hlog⟩
      · exact Or.inr ⟨hsol, hk5, h2k, h2pow, lt_of_not_ge hlog, hkL⟩
  have hEL_le : EL.ncard ≤ 4 + C1 + C2 := by
    calc EL.ncard ≤ (S0 ∪ (S1 ∪ S2)).ncard :=
          Set.ncard_le_ncard hEL_sub (hS0_fin.union (hS1_fin.union hS2_fin))
      _ ≤ S0.ncard + (S1 ∪ S2).ncard := Set.ncard_union_le S0 (S1 ∪ S2)
      _ ≤ S0.ncard + (S1.ncard + S2.ncard) := Nat.add_le_add_left (Set.ncard_union_le S1 S2) _
      _ ≤ 4 + (C1 + C2) := Nat.add_le_add hS0_card (Nat.add_le_add (hC1 t ht) (hC2 t ht))
      _ = 4 + C1 + C2 := by ring
  exact le_trans hE_le (Nat.mul_le_mul_left 2 hEL_le)

end OMA.R_Singmaster_singmaster_R1_H3_R1
