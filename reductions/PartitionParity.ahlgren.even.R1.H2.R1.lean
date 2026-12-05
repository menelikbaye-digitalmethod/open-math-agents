import OMAReductions.R_PartitionParity_ahlgren_even_R1
import Mathlib.Tactic

/-!
Reduction R1 of PartitionParity.ahlgren.even.R1.H2 (Ono-Ahlgren eta-quotient cusp-form realization
for odd-square partition convolutions, Ono 1996 Proposition 1 / Ahlgren 1999 Lemma 4.2):
1. Isolates Jacobi's mod-2 triple product identity for Euler's pentagonal power series pent^3 (H1)
   and Ono's holomorphic cusp-form realization of the arithmetic-progression partition series
   multiplied by a 2^K-th power of rescaled X * pent^24 (H2).
2. Proves unconditionally the characteristic-2 Frobenius endomorphism on PowerSeries (ZMod 2)
   ((f ^ (2 ^ r)).coeff m = [2^r | m] * f.coeff (m / 2^r)) via off-diagonal swap cancellation.
3. Deduces unconditionally X * pent^24 = sum_{j >= 0} X^((2j+1)^2) in PowerSeries (ZMod 2) from H1
   at r = 3, lifts to rescaled 2^K-th Frobenius powers, and extracts the exact Cauchy convolution
   at degree 24 * (r + t * n) with d = 2 ^ K.
-/

namespace OMA.R_PartitionParity_ahlgren_even_R1_H2_R1

open scoped Classical BigOperators

/-- Jacobi's mod-2 triple product identity: the cube of Euler's pentagonal series in
PowerSeries (ZMod 2) is supported precisely on the triangular numbers j * (j + 1) / 2. -/
def H1 : Prop :=
  let pent : PowerSeries (ZMod 2) := PowerSeries.mk fun m =>
    if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0
  ∀ m : ℕ,
    PowerSeries.coeff m (pent ^ 3) =
      if ∃ j : ℕ, 2 * m = j * (j + 1) then 1 else 0

/-- Ono's holomorphic cusp-form realization (J. Reine Angew. Math. 472 (1996), Proposition 1):
multiplying the progression-restricted partition series by a sufficiently high 2^K-th power of
Delta(24 * t * tau) clears all poles at cusps, yielding an integer-weight cusp form F on Gamma_1(L)
with integer q-expansion b matching the formal product in PowerSeries (ZMod 2). -/
def H2 : Prop :=
  let pent : PowerSeries (ZMod 2) := PowerSeries.mk fun m =>
    if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0
  let delta : PowerSeries (ZMod 2) := PowerSeries.X * pent ^ 24
  ∀ (r t : ℕ), 0 < t → r < t →
    ∃ (K L : ℕ) (k : ℤ)
      (F : CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k)
      (b : ℕ → ℤ),
      0 < L ∧
      (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 F).coeff m = (b m : ℂ)) ∧
      ∀ M : ℕ, 1 ≤ M →
        ((b (M - 1) : ZMod 2) =
          PowerSeries.coeff M
            ((PowerSeries.mk fun m =>
                if m % (24 * t) = 24 * r then (Nat.partitionNumber (r + t * (m / (24 * t))) : ZMod 2) else 0) *
              ((PowerSeries.mk fun m =>
                if 24 * t ∣ m then PowerSeries.coeff (m / (24 * t)) delta else 0) ^ (2 ^ K))))

section Helpers

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private lemma odd_nat_zmod2_eq_one {n : ℕ} (hn : Odd n) : (n : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := hn
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]

private lemma odd_int_of_zmod2_eq_one {z : ℤ} (hz : (z : ZMod 2) = 1) : Odd z := by
  by_contra hnot
  rw [Int.not_odd_iff_even] at hnot
  obtain ⟨k, rfl⟩ := hnot
  have : ((k + k : ℤ) : ZMod 2) = 0 := by
    push_cast
    exact zmod2_add_self _
  rw [hz] at this
  exact one_ne_zero this

private lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (m : ℕ) :
    PowerSeries.coeff m (f ^ 2) = if 2 ∣ m then PowerSeries.coeff (m / 2) f else 0 := by
  rw [sq, PowerSeries.coeff_mul]
  let A := Finset.HasAntidiagonal.antidiagonal m
  let S_eq := A.filter (fun ab => ab.1 = ab.2)
  let S_lt := A.filter (fun ab => ab.1 < ab.2)
  let S_gt := A.filter (fun ab => ab.2 < ab.1)
  have hpart1 : A = S_eq ∪ (S_lt ∪ S_gt) := by
    ext ab
    simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      by_cases heq : ab.1 = ab.2
      · exact Or.inl ⟨h, heq⟩
      · rcases lt_or_gt_of_ne heq with hlt | hgt
        · exact Or.inr (Or.inl ⟨h, hlt⟩)
        · exact Or.inr (Or.inr ⟨h, hgt⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj_lt_gt : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    have hlt := (Finset.mem_filter.mp h1).2
    have hgt := (Finset.mem_filter.mp h2).2
    omega
  have hdisj_eq : Disjoint S_eq (S_lt ∪ S_gt) := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    have heq := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with hlt | hgt
    · have := (Finset.mem_filter.mp hlt).2; omega
    · have := (Finset.mem_filter.mp hgt).2; omega
  change ∑ p ∈ A, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f = _
  rw [hpart1, Finset.sum_union hdisj_eq, Finset.sum_union hdisj_lt_gt]
  have hswap_sum : ∑ p ∈ S_gt, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f =
      ∑ p ∈ S_lt, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro ab hab
      obtain ⟨hA, hgt⟩ := Finset.mem_filter.mp hab
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hA
      exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega), hgt⟩
    · intro a _ b _ h
      exact Prod.swap_injective h
    · intro ab hab
      obtain ⟨hA, hlt⟩ := Finset.mem_filter.mp hab
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hA
      refine ⟨Prod.swap ab, ?_, Prod.swap_swap ab⟩
      exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega), hlt⟩
    · intro ab _
      exact mul_comm _ _
  rw [hswap_sum, zmod2_add_self, add_zero]
  by_cases h2 : 2 ∣ m
  · rw [if_pos h2]
    have hS_eq : S_eq = {(m / 2, m / 2)} := by
      ext ⟨a, b⟩
      simp only [S_eq, A, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hS_eq, Finset.sum_singleton, zmod2_mul_self]
  · rw [if_neg h2]
    have hS_eq : S_eq = ∅ := by
      ext ⟨a, b⟩
      simp only [S_eq, A, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.notMem_empty, iff_false]
      omega
    rw [hS_eq, Finset.sum_empty]

private lemma coeff_pow_two_pow_zmod2 (f : PowerSeries (ZMod 2)) (r : ℕ) :
    ∀ m : ℕ, PowerSeries.coeff m (f ^ (2 ^ r)) =
      if 2 ^ r ∣ m then PowerSeries.coeff (m / 2 ^ r) f else 0 := by
  induction r with
  | zero =>
    intro m
    simp
  | succ r ih =>
    intro m
    have hpow : f ^ (2 ^ (r + 1)) = (f ^ (2 ^ r)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow, coeff_sq_zmod2]
    by_cases h2 : 2 ∣ m
    · rw [if_pos h2, ih (m / 2)]
      have hdvd_iff : (2 ^ r ∣ m / 2) ↔ (2 ^ (r + 1) ∣ m) := by
        obtain ⟨q, rfl⟩ := h2
        rw [Nat.mul_div_cancel_left q (by decide : 0 < 2), pow_succ']
        exact ⟨fun ⟨u, hu⟩ => ⟨u, by rw [hu]; ring⟩,
               fun ⟨u, hu⟩ => ⟨u, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith)⟩⟩
      by_cases hr : 2 ^ r ∣ m / 2
      · rw [if_pos hr, if_pos (hdvd_iff.mp hr), Nat.div_div_eq_div_mul, mul_comm 2 (2 ^ r), ← pow_succ]
      · rw [if_neg hr, if_neg (mt hdvd_iff.mpr hr)]
    · have hnr : ¬ (2 ^ (r + 1) ∣ m) := by
        intro hd
        apply h2
        rw [pow_succ'] at hd
        exact dvd_of_mul_right_dvd hd
      rw [if_neg h2, if_neg hnr]

private lemma coeff_X_mul_eq (g : PowerSeries (ZMod 2)) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.X * g) = if m = 0 then 0 else PowerSeries.coeff (m - 1) g := by
  rw [PowerSeries.coeff_mul]
  rcases m with _ | m'
  · simp only [ite_true]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have ha0 : ab.1 = 0 := by omega
    rw [ha0, PowerSeries.coeff_zero_X, zero_mul]
  · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have hsingle : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m' + 1),
        PowerSeries.coeff p.1 (PowerSeries.X : PowerSeries (ZMod 2)) * PowerSeries.coeff p.2 g =
        PowerSeries.coeff 1 (PowerSeries.X : PowerSeries (ZMod 2)) * PowerSeries.coeff m' g := by
      refine Finset.sum_eq_single (1, m') ?_ ?_
      · intro ab hab hne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        have ha_ne1 : ab.1 ≠ 1 := by
          intro h1
          apply hne
          ext <;> dsimp <;> omega
        rw [PowerSeries.coeff_X, if_neg ha_ne1, zero_mul]
      · intro hnot
        exfalso
        apply hnot
        exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega)
    rw [hsingle, PowerSeries.coeff_one_X, one_mul]

private lemma tri_iff_odd_sq {m' : ℕ} :
    (8 ∣ m' ∧ ∃ j : ℕ, 2 * (m' / 8) = j * (j + 1)) ↔ ∃ j : ℕ, m' + 1 = (2 * j + 1) ^ 2 := by
  constructor
  · rintro ⟨⟨q, rfl⟩, j, hj⟩
    rw [Nat.mul_div_cancel_left q (by decide : 0 < 8)] at hj
    refine ⟨j, ?_⟩
    nlinarith
  · rintro ⟨j, hj⟩
    have hmul_even : Even (j * (j + 1)) := Nat.even_mul_succ_self j
    obtain ⟨q, hq⟩ := hmul_even
    have hm'_eq : m' = 8 * q := by nlinarith
    refine ⟨⟨q, hm'_eq⟩, j, ?_⟩
    rw [hm'_eq, Nat.mul_div_cancel_left q (by decide : 0 < 8)]
    omega

end Helpers

theorem main : H1 → H2 → OMA.R_PartitionParity_ahlgren_even_R1.H2 := by
  intro hjac hono r t ht hr
  let pent : PowerSeries (ZMod 2) := PowerSeries.mk fun m =>
    if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0
  let delta : PowerSeries (ZMod 2) := PowerSeries.X * pent ^ 24
  have hdelta_coeff : ∀ m : ℕ,
      PowerSeries.coeff m delta = if ∃ j : ℕ, m = (2 * j + 1) ^ 2 then 1 else 0 := by
    intro m
    dsimp [delta]
    rw [coeff_X_mul_eq]
    rcases m with _ | m'
    · simp only [ite_true]
      have hno : ¬ ∃ j : ℕ, 0 = (2 * j + 1) ^ 2 := by
        rintro ⟨j, hj⟩
        have hpos : 0 < (2 * j + 1) ^ 2 := by positivity
        omega
      rw [if_neg hno]
    · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have h24 : pent ^ 24 = (pent ^ 3) ^ (2 ^ 3) := by ring
      rw [h24, coeff_pow_two_pow_zmod2 (pent ^ 3) 3 m']
      norm_num only
      by_cases h8 : 8 ∣ m'
      · rw [if_pos h8, hjac (m' / 8)]
        by_cases hj : ∃ j : ℕ, 2 * (m' / 8) = j * (j + 1)
        · rw [if_pos hj, if_pos (tri_iff_odd_sq.mp ⟨h8, hj⟩)]
        · have hno : ¬ ∃ j : ℕ, m' + 1 = (2 * j + 1) ^ 2 := fun h => hj (tri_iff_odd_sq.mpr h).2
          rw [if_neg hj, if_neg hno]
      · have hno : ¬ ∃ j : ℕ, m' + 1 = (2 * j + 1) ^ 2 := fun h => h8 (tri_iff_odd_sq.mpr h).1
        rw [if_neg h8, if_neg hno]
  obtain ⟨K, L, k, F, b, hL, hqexp, hprod_eq⟩ := hono r t ht hr
  let d : ℕ := 2 ^ K
  have hd_pos : 0 < d := pow_pos (by decide) K
  refine ⟨d, L, k, F, b, hd_pos, hL, hqexp, ?_⟩
  intro n hn1 hodd_sum
  let P_ser : PowerSeries (ZMod 2) := PowerSeries.mk fun m =>
    if m % (24 * t) = 24 * r then (Nat.partitionNumber (r + t * (m / (24 * t))) : ZMod 2) else 0
  let D_ser : PowerSeries (ZMod 2) :=
    (PowerSeries.mk fun m => if 24 * t ∣ m then PowerSeries.coeff (m / (24 * t)) delta else 0) ^ (2 ^ K)
  have hD_coeff : ∀ m₂ : ℕ,
      PowerSeries.coeff m₂ D_ser = if ∃ j : ℕ, m₂ = 24 * t * d * (2 * j + 1) ^ 2 then 1 else 0 := by
    intro m₂
    dsimp [D_ser]
    rw [coeff_pow_two_pow_zmod2]
    change (if d ∣ m₂ then _ else 0) = _
    by_cases hd_m : d ∣ m₂
    · rw [if_pos hd_m, PowerSeries.coeff_mk]
      by_cases h24t : 24 * t ∣ m₂ / d
      · rw [if_pos h24t, hdelta_coeff]
        obtain ⟨q₁, hq₁⟩ := hd_m
        rw [hq₁, Nat.mul_div_cancel_left q₁ hd_pos] at h24t ⊢
        obtain ⟨q₂, hq₂⟩ := h24t
        rw [hq₂, Nat.mul_div_cancel_left q₂ (by omega : 0 < 24 * t)]
        have hiff : (∃ j : ℕ, q₂ = (2 * j + 1) ^ 2) ↔
            (∃ j : ℕ, d * (24 * t * q₂) = 24 * t * d * (2 * j + 1) ^ 2) := by
          refine exists_congr fun j => ?_
          constructor
          · intro h; rw [h]; ring
          · intro h
            have hpos : 0 < 24 * t * d := by positivity
            exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
        by_cases hex : ∃ j : ℕ, q₂ = (2 * j + 1) ^ 2
        · rw [if_pos hex, if_pos (hiff.mp hex)]
        · rw [if_neg hex, if_neg (mt hiff.mpr hex)]
      · have hno : ¬ ∃ j : ℕ, m₂ = 24 * t * d * (2 * j + 1) ^ 2 := by
          rintro ⟨j, rfl⟩
          apply h24t
          have heq : 24 * t * d * (2 * j + 1) ^ 2 / d = 24 * t * (2 * j + 1) ^ 2 := by
            rw [show 24 * t * d * (2 * j + 1) ^ 2 = d * (24 * t * (2 * j + 1) ^ 2) by ring,
                Nat.mul_div_cancel_left _ hd_pos]
          rw [heq]
          exact dvd_mul_right _ _
        rw [if_neg h24t, if_neg hno]
    · have hno : ¬ ∃ j : ℕ, m₂ = 24 * t * d * (2 * j + 1) ^ 2 := by
        rintro ⟨j, rfl⟩
        apply hd_m
        exact ⟨24 * t * (2 * j + 1) ^ 2, by ring⟩
      rw [if_neg hd_m, if_neg hno]
  let M : ℕ := 24 * (r + t * n)
  have hM1 : 1 ≤ M := by
    have : 1 ≤ t * n := Nat.mul_pos ht hn1
    dsimp [M]; omega
  have hb_eq := hprod_eq M hM1
  change (b (M - 1) : ZMod 2) = PowerSeries.coeff M (P_ser * D_ser) at hb_eq
  rw [PowerSeries.coeff_mul] at hb_eq
  let Jset := (Finset.range (n + 1)).filter (fun j => d * (2 * j + 1) ^ 2 ≤ n)
  let phi (j : ℕ) : ℕ × ℕ :=
    (24 * (r + t * (n - d * (2 * j + 1) ^ 2)), 24 * t * d * (2 * j + 1) ^ 2)
  have hphi_sum : ∀ j : ℕ, d * (2 * j + 1) ^ 2 ≤ n → (phi j).1 + (phi j).2 = M := by
    intro j hle
    dsimp [phi, M]
    have hadd : t * (n - d * (2 * j + 1) ^ 2) + t * (d * (2 * j + 1) ^ 2) = t * n := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle]
    linarith
  have hsum_eq : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal M,
      PowerSeries.coeff p.1 P_ser * PowerSeries.coeff p.2 D_ser =
      ∑ j ∈ Jset, (Nat.partitionNumber (r + t * (n - d * (2 * j + 1) ^ 2)) : ZMod 2) := by
    have hsub : Jset.image phi ⊆ Finset.HasAntidiagonal.antidiagonal M := by
      intro ab hab
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hab
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (hphi_sum j (Finset.mem_filter.mp hj).2)
    have hzero_outside : ∀ ab ∈ Finset.HasAntidiagonal.antidiagonal M, ab ∉ Jset.image phi →
        PowerSeries.coeff ab.1 P_ser * PowerSeries.coeff ab.2 D_ser = 0 := by
      intro ab hab hnot
      have hsum_ab := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [hD_coeff ab.2]
      by_cases hex2 : ∃ j : ℕ, ab.2 = 24 * t * d * (2 * j + 1) ^ 2
      · rw [if_pos hex2, mul_one]
        obtain ⟨j, hj_eq⟩ := hex2
        have hle_n : d * (2 * j + 1) ^ 2 ≤ n := by
          by_contra hgt
          have hgt' : n + 1 ≤ d * (2 * j + 1) ^ 2 := by omega
          have hmul : 24 * t * (n + 1) ≤ 24 * t * (d * (2 * j + 1) ^ 2) :=
            Nat.mul_le_mul_left (24 * t) hgt'
          dsimp [M] at hsum_ab
          nlinarith
        exfalso
        apply hnot
        refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hle_n⟩, ?_⟩
        · have h1sq : j ≤ (2 * j + 1) ^ 2 := by nlinarith
          have hd_sq : (2 * j + 1) ^ 2 ≤ d * (2 * j + 1) ^ 2 := Nat.le_mul_of_pos_left _ hd_pos
          omega
        · have hp := hphi_sum j hle_n
          change ab.2 = (phi j).2 at hj_eq
          ext
          · omega
          · exact hj_eq.symm
      · rw [if_neg hex2, mul_zero]
    rw [← Finset.sum_subset hsub hzero_outside]
    have hinj : Set.InjOn phi (Jset : Set ℕ) := by
      intro j₁ _ j₂ _ heq
      have h2eq : 24 * t * d * (2 * j₁ + 1) ^ 2 = 24 * t * d * (2 * j₂ + 1) ^ 2 :=
        congrArg Prod.snd heq
      have hsq_eq : (2 * j₁ + 1) ^ 2 = (2 * j₂ + 1) ^ 2 :=
        Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 24 * t * d) h2eq
      nlinarith
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hphi2 : ∃ j' : ℕ, (phi j).2 = 24 * t * d * (2 * j' + 1) ^ 2 := ⟨j, rfl⟩
    rw [hD_coeff, if_pos hphi2, mul_one]
    dsimp [P_ser, phi]
    rw [PowerSeries.coeff_mk]
    set q := n - d * (2 * j + 1) ^ 2
    have hmod_eq : (24 * (r + t * q)) % (24 * t) = 24 * r := by
      rw [show 24 * (r + t * q) = 24 * r + 24 * t * q by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hdiv_eq : (24 * (r + t * q)) / (24 * t) = q := by
      rw [show 24 * (r + t * q) = 24 * r + (24 * t) * q by ring,
          Nat.add_mul_div_left _ _ (by omega : 0 < 24 * t),
          Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), zero_add]
    rw [if_pos hmod_eq, hdiv_eq]
  rw [hsum_eq, ← Nat.cast_sum, odd_nat_zmod2_eq_one hodd_sum] at hb_eq
  exact odd_int_of_zmod2_eq_one hb_eq

end OMA.R_PartitionParity_ahlgren_even_R1_H2_R1
