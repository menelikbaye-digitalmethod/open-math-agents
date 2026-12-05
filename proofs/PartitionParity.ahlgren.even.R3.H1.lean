import OMAReductions.R_PartitionParity_ahlgren_even_R3
import Mathlib

/-! Base certificate modulo 9 for the 16-dilated Euler-partition convolution over ZMod 2. -/

namespace OMA_Proof_PartitionParity_R3_H1

private abbrev PS2 := PowerSeries (ZMod 2)

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  revert a
  decide

private lemma zmod2_neg (a : ZMod 2) : -a = a := by
  revert a
  decide

private lemma ps2_add_self (f : PS2) : f + f = 0 := by
  ext n
  rw [map_add, map_zero]
  exact zmod2_add_self _

private lemma ps2_sub_eq_add (f g : PS2) : f - g = f + g := by
  ext n
  rw [map_sub, map_add, sub_eq_add_neg, zmod2_neg]

private noncomputable def qS : PS2 := PowerSeries.X

private lemma qS_pow_mul_left_cancel (k : ℕ) {f g : PS2} (h : qS ^ k * f = qS ^ k * g) :
    f = g := by
  ext n
  have hn := congr_arg (PowerSeries.coeff (n + k)) h
  simpa [qS, PowerSeries.coeff_X_pow_mul] using hn

private lemma coeff_mul_natCast (n m : ℕ) (f : PS2) :
    PowerSeries.coeff n (f * (m : PS2)) = (m : ZMod 2) * PowerSeries.coeff n f := by
  rw [mul_comm, ← map_natCast PowerSeries.C m, PowerSeries.coeff_C_mul]

open scoped PowerSeries.WithPiTopology in
private lemma partitionSeries_mul_pentagonal :
    (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2)) *
      PowerSeries.pentagonalSeries (ZMod 2) = 1 := by
  let : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have hcard : ∀ n : ℕ, (Nat.Partition.restricted n (fun _ => True)).card =
      Nat.partitionNumber n := by
    intro n
    change (Finset.univ.filter fun x : Nat.Partition n => ∀ i ∈ x.parts, True).card =
      (Finset.univ : Finset (Nat.Partition n)).card
    simp
  have hP : (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2)) =
      ∏' i : ℕ, ∑' j : ℕ, ((PowerSeries.X : PS2) ^ (i + 1)) ^ j := by
    have h1 : (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2)) =
        PowerSeries.mk fun n => ((Nat.Partition.restricted n (fun _ => True)).card : ZMod 2) := by
      ext n
      simp [hcard]
    rw [h1, Nat.Partition.powerSeriesMk_card_restricted_eq_tprod (ZMod 2) (fun _ => True)]
    congr 1
    ext i
    simp only [ite_true, pow_mul]
  have hE : PowerSeries.pentagonalSeries (ZMod 2) =
      ∏' i : ℕ, (1 - (PowerSeries.X : PS2) ^ (i + 1)) :=
    (PowerSeries.WithPiTopology.tprod_one_sub_X_pow (ZMod 2)).symm
  have hmP : Multipliable
      (fun i : ℕ => ∑' j : ℕ, ((PowerSeries.X : PS2) ^ (i + 1)) ^ j) := by
    have h := Nat.Partition.multipliable_powerSeriesMk_card_restricted (ZMod 2) (fun _ => True)
    simpa only [ite_true, pow_mul] using h
  have hmE : Multipliable
      (fun i : ℕ => (1 - (PowerSeries.X : PS2) ^ (i + 1))) :=
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow (ZMod 2)).multipliable
  rw [hP, hE, ← hmP.tprod_mul hmE]
  have hterm : ∀ i : ℕ,
      (∑' j : ℕ, ((PowerSeries.X : PS2) ^ (i + 1)) ^ j) *
        (1 - (PowerSeries.X : PS2) ^ (i + 1)) = 1 := by
    intro i
    refine PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero ?_
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero i)]
  simp_rw [hterm]
  exact tprod_one

private lemma expand_two_eq_sq (f : PS2) :
    PowerSeries.expand 2 (by decide) f = f ^ 2 := by
  ext n
  rw [sq, PowerSeries.coeff_expand, PowerSeries.coeff_mul]
  let s := Finset.HasAntidiagonal.antidiagonal n
  let s_lt := s.filter (fun p => p.1 < p.2)
  let s_gt := s.filter (fun p => p.2 < p.1)
  let s_eq := s.filter (fun p => p.1 = p.2)
  have hs_union : s = (s_lt ∪ s_gt) ∪ s_eq := by
    ext p
    simp only [s_lt, s_gt, s_eq, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl (Or.inr ⟨hp, h⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hdisj1 : Disjoint s_lt s_gt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [s_lt, s_gt, Finset.mem_filter] at h1 h2
    omega
  have hdisj2 : Disjoint (s_lt ∪ s_gt) s_eq := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [s_lt, s_gt, s_eq, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> omega
  have hpair : ∑ p ∈ s_lt, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f =
      ∑ p ∈ s_gt, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [s_lt, s_gt, s, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p₁ _ p₂ _ h
      have h' := Prod.mk.inj h
      exact Prod.ext h'.2 h'.1
    · intro p hp
      simp only [s_gt, s, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      refine ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩
      simp only [s_lt, s, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨by omega, hp.2⟩
    · intro p _
      exact mul_comm _ _
  change (if 2 ∣ n then PowerSeries.coeff (n / 2) f else 0) =
    ∑ p ∈ s, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f
  rw [hs_union, Finset.sum_union hdisj2, Finset.sum_union hdisj1, hpair, zmod2_add_self,
    zero_add]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2]
    obtain ⟨k, rfl⟩ := h2
    have hdiv : 2 * k / 2 = k := Nat.mul_div_cancel_left k (by decide)
    rw [hdiv]
    have hseq : s_eq = {(k, k)} := by
      ext ⟨a, b⟩
      simp only [s_eq, s, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton,
        Prod.mk.injEq]
      omega
    rw [hseq, Finset.sum_singleton, zmod2_mul_self]
  · rw [if_neg h2]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [s_eq, s, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    exact (h2 ⟨p.1, by omega⟩).elim

private lemma expand_four_eq_pow_four (f : PS2) :
    PowerSeries.expand 4 (by decide) f = f ^ 4 := by
  have h := PowerSeries.expand_mul 2 (by decide) 2 (by decide) f
  change PowerSeries.expand 4 (by decide) f =
    PowerSeries.expand 2 (by decide) (PowerSeries.expand 2 (by decide) f) at h
  rw [h, expand_two_eq_sq, expand_two_eq_sq]
  ring

private lemma expand_sixteen_eq_pow_sixteen (f : PS2) :
    PowerSeries.expand 16 (by decide) f = f ^ 16 := by
  have h := PowerSeries.expand_mul 4 (by decide) 4 (by decide) f
  change PowerSeries.expand 16 (by decide) f =
    PowerSeries.expand 4 (by decide) (PowerSeries.expand 4 (by decide) f) at h
  rw [h, expand_four_eq_pow_four, expand_four_eq_pow_four]
  ring

private lemma expand16_mul_partition_eq :
    PowerSeries.expand 16 (by decide) (PowerSeries.pentagonalSeries (ZMod 2)) *
      (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2)) =
    (PowerSeries.pentagonalSeries (ZMod 2)) ^ 3 *
      PowerSeries.expand 4 (by decide) ((PowerSeries.pentagonalSeries (ZMod 2)) ^ 3) := by
  let E := PowerSeries.pentagonalSeries (ZMod 2)
  let P := PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2)
  have hEP : E * P = 1 := by
    rw [mul_comm]
    exact partitionSeries_mul_pentagonal
  rw [expand_sixteen_eq_pow_sixteen, expand_four_eq_pow_four]
  calc
    E ^ 16 * P = E ^ 15 * (E * P) := by ring
    _ = E ^ 15 * 1 := by rw [hEP]
    _ = E ^ 3 * (E ^ 3) ^ 4 := by ring

private def tri (k : ℕ) : ℕ := k * (k + 1) / 2

private lemma two_mul_tri (k : ℕ) : 2 * tri k = k * (k + 1) := by
  have hpar : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
  set m := k / 2
  rcases hpar with hk | hk
  · rw [hk, tri, show 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  · rw [hk, tri, show (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]

private lemma tri_succ (k : ℕ) : tri (k + 1) = tri k + (k + 1) := by
  have h1 := two_mul_tri k
  have h2 := two_mul_tri (k + 1)
  nlinarith

private lemma tri_strictMono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun k => by
    rw [tri_succ]
    omega

private lemma le_tri (k : ℕ) : k ≤ tri k := by
  have h := two_mul_tri k
  cases k with
  | zero => simp [tri]
  | succ m => nlinarith

private def triIdx (N i : ℕ) : ℕ :=
  if N ≤ i then tri (i - N) else tri (N - 1 - i)

private noncomputable def D (m : ℕ) : PS2 :=
  ∏ j ∈ Finset.range m, (1 - qS ^ (j + 1))

private lemma D_zero : D 0 = 1 := by
  simp [D]

private lemma D_succ (m : ℕ) : D (m + 1) = D m * (1 - qS ^ (m + 1)) := by
  simp only [D, Finset.prod_range_succ]

private lemma constantCoeff_D (m : ℕ) : PowerSeries.constantCoeff (D m) = 1 := by
  unfold D qS
  rw [map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero j),
    sub_zero]

private lemma isUnit_D (m : ℕ) : IsUnit (D m) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_D]
  exact isUnit_one

private lemma D_eq_mul_Ico {a b : ℕ} (hab : a ≤ b) :
    D b = D a * ∏ j ∈ Finset.Ico a b, (1 - qS ^ (j + 1)) := by
  unfold D
  rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
    Finset.prod_Ico_consecutive _ (Nat.zero_le a) hab]

private lemma coeff_D_eq_pentagonal {m d : ℕ} (hd : d < m) :
    PowerSeries.coeff d (D m) = PowerSeries.coeff d (PowerSeries.pentagonalSeries (ZMod 2)) := by
  have hev := PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq (ZMod 2) d
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s₀, hs₀⟩ := hev
  let s := s₀ ∪ Finset.range m
  have hprod : PowerSeries.coeff d (∏ j ∈ s, (1 - qS ^ (j + 1))) =
      PowerSeries.coeff d (PowerSeries.pentagonalSeries (ZMod 2)) :=
    hs₀ s Finset.subset_union_left
  have hsplit : (∏ j ∈ s, (1 - qS ^ (j + 1))) =
      D m * ∏ j ∈ s \ Finset.range m, (1 - qS ^ (j + 1)) := by
    rw [D, mul_comm, Finset.prod_sdiff (Finset.subset_union_right : Finset.range m ⊆ s)]
  rw [← hprod, hsplit]
  symm
  refine PowerSeries.coeff_mul_prod_one_sub_of_lt_order d (s \ Finset.range m) (D m)
    (fun j => qS ^ (j + 1)) fun j hj => ?_
  have hj_ge : m ≤ j := by
    have hnot : j ∉ Finset.range m := (Finset.mem_sdiff.mp hj).2
    rw [Finset.mem_range] at hnot
    omega
  rw [qS, PowerSeries.order_X_pow]
  exact Nat.cast_lt.mpr (by omega)

private lemma coeff_mul_congr {n : ℕ} {f₁ g₁ f₂ g₂ : PS2}
    (h1 : ∀ d ≤ n, PowerSeries.coeff d f₁ = PowerSeries.coeff d g₁)
    (h2 : ∀ d ≤ n, PowerSeries.coeff d f₂ = PowerSeries.coeff d g₂) :
    PowerSeries.coeff n (f₁ * f₂) = PowerSeries.coeff n (g₁ * g₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

private noncomputable def AN (N : ℕ) : Polynomial PS2 :=
  ∏ j ∈ Finset.range N, (Polynomial.C (1 : PS2) + Polynomial.C (qS ^ (j + 1)) * Polynomial.X)

private noncomputable def BN (N : ℕ) : Polynomial PS2 :=
  ∏ j ∈ Finset.range N, (Polynomial.X + Polynomial.C (qS ^ j))

private noncomputable def PN (N : ℕ) : Polynomial PS2 := AN N * BN N

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (p : Polynomial R) (r : R) (k : ℕ) :
    (p.comp (Polynomial.C r * Polynomial.X)).coeff k = r ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h
      ring
    · ring

private lemma AN_natDegree_le (N : ℕ) : (AN N).natDegree ≤ N := by
  induction N with
  | zero => simp [AN]
  | succ N ih =>
    rw [AN, Finset.prod_range_succ]
    refine Polynomial.natDegree_mul_le.trans ?_
    have hlin :
        (Polynomial.C (1 : PS2) + Polynomial.C (qS ^ (N + 1)) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]
        omega
      · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    change (AN N).natDegree + _ ≤ N + 1
    omega

private lemma BN_natDegree_le (N : ℕ) : (BN N).natDegree ≤ N := by
  induction N with
  | zero => simp [BN]
  | succ N ih =>
    rw [BN, Finset.prod_range_succ]
    refine Polynomial.natDegree_mul_le.trans ?_
    have hlin : (Polynomial.X + Polynomial.C (qS ^ N)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le ?_)
      rw [Polynomial.natDegree_C]
      omega
    change (BN N).natDegree + _ ≤ N + 1
    omega

private lemma PN_natDegree_le (N : ℕ) : (PN N).natDegree ≤ 2 * N := by
  rw [PN]
  have h1 := AN_natDegree_le N
  have h2 := BN_natDegree_le N
  have h3 := Polynomial.natDegree_mul_le (p := AN N) (q := BN N)
  omega

private lemma AN_coeff_top (N : ℕ) : (AN N).coeff N = qS ^ tri N := by
  induction N with
  | zero => simp [AN, tri]
  | succ N ih =>
    have hsplit : AN (N + 1) = AN N + Polynomial.C (qS ^ (N + 1)) * (Polynomial.X * AN N) := by
      rw [AN, Finset.prod_range_succ]
      change AN N * (Polynomial.C (1 : PS2) + Polynomial.C (qS ^ (N + 1)) * Polynomial.X) = _
      rw [map_one]
      ring
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    have hzero : (AN N).coeff (N + 1) = 0 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mp (AN_natDegree_le N) (N + 1) (Nat.lt_succ_self N)
    rw [hzero, zero_add, ih, ← pow_add, tri_succ, add_comm]

private lemma BN_coeff_top (N : ℕ) : (BN N).coeff N = 1 := by
  induction N with
  | zero => simp [BN]
  | succ N ih =>
    have hsplit : BN (N + 1) = Polynomial.X * BN N + Polynomial.C (qS ^ N) * BN N := by
      rw [BN, Finset.prod_range_succ]
      change BN N * (Polynomial.X + Polynomial.C (qS ^ N)) = _
      ring
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    have hzero : (BN N).coeff (N + 1) = 0 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mp (BN_natDegree_le N) (N + 1) (Nat.lt_succ_self N)
    rw [hzero, ih, mul_zero, add_zero]

private lemma PN_coeff_top (N : ℕ) : (PN N).coeff (2 * N) = qS ^ tri N := by
  rw [PN, Polynomial.coeff_mul, Finset.sum_eq_single (N, N)]
  · rw [AN_coeff_top, BN_coeff_top, mul_one]
  · intro x hx hne
    have hsum : x.1 + x.2 = 2 * N := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases h1 : N < x.1
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero.mp (AN_natDegree_le N) x.1 h1, zero_mul]
    · have h2 : N < x.2 := by
        by_contra hle
        exact hne (Prod.ext (by omega) (by omega))
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero.mp (BN_natDegree_le N) x.2 h2, mul_zero]
  · intro hnot
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot

private lemma AN_comp_eq (M : ℕ) :
    (Polynomial.C (1 : PS2) + Polynomial.C qS * Polynomial.X) *
      (AN (M + 1)).comp (Polynomial.C qS * Polynomial.X) =
    (Polynomial.C (1 : PS2) + Polynomial.C (qS ^ (M + 2)) * Polynomial.X) * AN (M + 1) := by
  have hcomp : (AN (M + 1)).comp (Polynomial.C qS * Polynomial.X) =
      ∏ j ∈ Finset.range (M + 1),
        (Polynomial.C (1 : PS2) + Polynomial.C (qS ^ (j + 2)) * Polynomial.X) := by
    rw [AN, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_comp,
      Polynomial.X_comp, ← mul_assoc, ← map_mul, ← pow_succ]
  rw [hcomp, AN, Finset.prod_range_succ, Finset.prod_range_succ']
  simp only [Nat.zero_add, pow_one]
  ring

private lemma BN_comp_eq (M : ℕ) :
    (Polynomial.X + Polynomial.C (qS ^ M)) *
      (BN (M + 1)).comp (Polynomial.C qS * Polynomial.X) =
    Polynomial.C (qS ^ M) *
      (Polynomial.C (1 : PS2) + Polynomial.C qS * Polynomial.X) * BN (M + 1) := by
  have hcomp : (BN (M + 1)).comp (Polynomial.C qS * Polynomial.X) =
      (∏ j ∈ Finset.range M,
        (Polynomial.C qS * (Polynomial.X + Polynomial.C (qS ^ j)))) *
      (Polynomial.C (1 : PS2) + Polynomial.C qS * Polynomial.X) := by
    rw [BN, Polynomial.prod_comp, Finset.prod_range_succ']
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, pow_succ', map_mul]
      ring
    · rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, pow_zero, add_comm]
  rw [hcomp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← map_pow,
    BN, Finset.prod_range_succ]
  ring

private lemma PN_func_eq (M : ℕ) :
    (Polynomial.X + Polynomial.C (qS ^ M)) *
      (PN (M + 1)).comp (Polynomial.C qS * Polynomial.X) =
    Polynomial.C (qS ^ M) *
      (Polynomial.C (1 : PS2) + Polynomial.C (qS ^ (M + 2)) * Polynomial.X) * PN (M + 1) := by
  rw [PN, Polynomial.mul_comp]
  calc
    (Polynomial.X + Polynomial.C (qS ^ M)) *
        ((AN (M + 1)).comp (Polynomial.C qS * Polynomial.X) *
          (BN (M + 1)).comp (Polynomial.C qS * Polynomial.X))
      = (AN (M + 1)).comp (Polynomial.C qS * Polynomial.X) *
          ((Polynomial.X + Polynomial.C (qS ^ M)) *
            (BN (M + 1)).comp (Polynomial.C qS * Polynomial.X)) := by ring
    _ = (AN (M + 1)).comp (Polynomial.C qS * Polynomial.X) *
          (Polynomial.C (qS ^ M) *
            (Polynomial.C (1 : PS2) + Polynomial.C qS * Polynomial.X) * BN (M + 1)) := by
          rw [BN_comp_eq]
    _ = Polynomial.C (qS ^ M) *
          ((Polynomial.C (1 : PS2) + Polynomial.C qS * Polynomial.X) *
            (AN (M + 1)).comp (Polynomial.C qS * Polynomial.X)) * BN (M + 1) := by ring
    _ = Polynomial.C (qS ^ M) *
          ((Polynomial.C (1 : PS2) + Polynomial.C (qS ^ (M + 2)) * Polynomial.X) *
            AN (M + 1)) * BN (M + 1) := by rw [AN_comp_eq]
    _ = Polynomial.C (qS ^ M) *
          (Polynomial.C (1 : PS2) + Polynomial.C (qS ^ (M + 2)) * Polynomial.X) *
          (AN (M + 1) * BN (M + 1)) := by ring

private lemma PN_coeff_rec_raw (N i : ℕ) (hN : 1 ≤ N) (hi : 1 ≤ i) :
    qS ^ (N - 1) * (1 - qS ^ i) * (PN N).coeff i =
      (qS ^ (i - 1) - qS ^ (2 * N)) * (PN N).coeff (i - 1) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hfe := PN_func_eq M
  let Q := (PN (M + 1)).comp (Polynomial.C qS * Polynomial.X)
  have hlhs : (Polynomial.X + Polynomial.C (qS ^ M)) * Q =
      Polynomial.X * Q + Polynomial.C (qS ^ M) * Q := by ring
  have hrhs : Polynomial.C (qS ^ M) *
      (Polynomial.C (1 : PS2) + Polynomial.C (qS ^ (M + 2)) * Polynomial.X) * PN (M + 1) =
      Polynomial.C (qS ^ M) * PN (M + 1) +
        Polynomial.C (qS ^ (2 * M + 2)) * (Polynomial.X * PN (M + 1)) := by
    have hpow : Polynomial.C (qS ^ M) * Polynomial.C (qS ^ (M + 2)) =
        Polynomial.C (qS ^ (2 * M + 2)) := by
      rw [← map_mul, ← pow_add, show M + (M + 2) = 2 * M + 2 by omega]
    rw [map_one, ← hpow]
    ring
  have hcoeff := congr_arg (fun P : Polynomial PS2 => P.coeff (j + 1)) (hlhs.symm.trans (hfe.trans hrhs))
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] at hcoeff
  rw [coeff_comp_C_mul_X, coeff_comp_C_mul_X] at hcoeff
  have h2N : 2 * (M + 1) = 2 * M + 2 := by omega
  simp only [Nat.add_sub_cancel, h2N]
  calc
    qS ^ M * (1 - qS ^ (j + 1)) * (PN (M + 1)).coeff (j + 1)
      = (qS ^ M * (PN (M + 1)).coeff (j + 1) + qS ^ (2 * M + 2) * (PN (M + 1)).coeff j) -
          qS ^ M * (qS ^ (j + 1) * (PN (M + 1)).coeff (j + 1)) -
          qS ^ (2 * M + 2) * (PN (M + 1)).coeff j := by ring
    _ = (qS ^ j * (PN (M + 1)).coeff j +
            qS ^ M * (qS ^ (j + 1) * (PN (M + 1)).coeff (j + 1))) -
          qS ^ M * (qS ^ (j + 1) * (PN (M + 1)).coeff (j + 1)) -
          qS ^ (2 * M + 2) * (PN (M + 1)).coeff j := by rw [← hcoeff]
    _ = (qS ^ j - qS ^ (2 * M + 2)) * (PN (M + 1)).coeff j := by ring

private lemma PN_coeff_rec_ge (N i : ℕ) (hN : 1 ≤ N) (hNi : N ≤ i) (hi : i ≤ 2 * N) :
    (1 - qS ^ i) * (PN N).coeff i =
      qS ^ (i - N) * (1 - qS ^ (2 * N + 1 - i)) * (PN N).coeff (i - 1) := by
  have hraw := PN_coeff_rec_raw N i hN (by omega)
  refine qS_pow_mul_left_cancel (N - 1) ?_
  have h1 : qS ^ (N - 1) * qS ^ (i - N) = qS ^ (i - 1) := by
    rw [← pow_add, show N - 1 + (i - N) = i - 1 by omega]
  have h2 : qS ^ (i - 1) * qS ^ (2 * N + 1 - i) = qS ^ (2 * N) := by
    rw [← pow_add, show i - 1 + (2 * N + 1 - i) = 2 * N by omega]
  calc
    qS ^ (N - 1) * ((1 - qS ^ i) * (PN N).coeff i)
      = qS ^ (N - 1) * (1 - qS ^ i) * (PN N).coeff i := by ring
    _ = (qS ^ (i - 1) - qS ^ (2 * N)) * (PN N).coeff (i - 1) := hraw
    _ = (qS ^ (i - 1) - qS ^ (i - 1) * qS ^ (2 * N + 1 - i)) * (PN N).coeff (i - 1) := by
          rw [h2]
    _ = qS ^ (N - 1) * (qS ^ (i - N) * (1 - qS ^ (2 * N + 1 - i)) * (PN N).coeff (i - 1)) := by
          rw [← h1]
          ring

private lemma PN_coeff_rec_lt (N i : ℕ) (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hiN : i < N) :
    qS ^ (N - i) * (1 - qS ^ i) * (PN N).coeff i =
      (1 - qS ^ (2 * N + 1 - i)) * (PN N).coeff (i - 1) := by
  have hraw := PN_coeff_rec_raw N i hN hi1
  refine qS_pow_mul_left_cancel (i - 1) ?_
  have h1 : qS ^ (i - 1) * qS ^ (N - i) = qS ^ (N - 1) := by
    rw [← pow_add, show i - 1 + (N - i) = N - 1 by omega]
  have h2 : qS ^ (i - 1) * qS ^ (2 * N + 1 - i) = qS ^ (2 * N) := by
    rw [← pow_add, show i - 1 + (2 * N + 1 - i) = 2 * N by omega]
  calc
    qS ^ (i - 1) * (qS ^ (N - i) * (1 - qS ^ i) * (PN N).coeff i)
      = qS ^ (N - 1) * (1 - qS ^ i) * (PN N).coeff i := by
          rw [← h1]
          ring
    _ = (qS ^ (i - 1) - qS ^ (2 * N)) * (PN N).coeff (i - 1) := hraw
    _ = qS ^ (i - 1) * ((1 - qS ^ (2 * N + 1 - i)) * (PN N).coeff (i - 1)) := by
          rw [← h2]
          ring

private lemma PN_coeff_D_formula (N : ℕ) (hN : 1 ≤ N) :
    ∀ t ≤ 2 * N,
      D (2 * N - t) * D t * (PN N).coeff (2 * N - t) = qS ^ triIdx N (2 * N - t) * D (2 * N) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Nat.sub_zero, D_zero, mul_one, PN_coeff_top]
    have htri : triIdx N (2 * N) = tri N := by
      unfold triIdx
      rw [if_pos (by omega), show 2 * N - N = N by omega]
    rw [htri, mul_comm]
  | succ t ih =>
    intro ht
    have hih := ih (by omega)
    set i := 2 * N - t
    have hi1 : 1 ≤ i := by omega
    have hi2N : i ≤ 2 * N := by omega
    have hsub : 2 * N - (t + 1) = i - 1 := by omega
    have hts : t = 2 * N - i := by omega
    have hDi : D i = D (i - 1) * (1 - qS ^ i) := by
      have := D_succ (i - 1)
      rwa [show i - 1 + 1 = i by omega] at this
    have hDt1 : D (t + 1) = D t * (1 - qS ^ (2 * N + 1 - i)) := by
      rw [D_succ, show t + 1 = 2 * N + 1 - i by omega]
    rw [hsub]
    by_cases hNi : N ≤ i
    · have hrec := PN_coeff_rec_ge N i hN hNi hi2N
      have hmul : qS ^ (i - N) * (D (i - 1) * D (t + 1) * (PN N).coeff (i - 1)) =
          qS ^ triIdx N i * D (2 * N) := by
        calc
          qS ^ (i - N) * (D (i - 1) * D (t + 1) * (PN N).coeff (i - 1))
            = D (i - 1) * D t *
                (qS ^ (i - N) * (1 - qS ^ (2 * N + 1 - i)) * (PN N).coeff (i - 1)) := by
                rw [hDt1]
                ring
          _ = D (i - 1) * D t * ((1 - qS ^ i) * (PN N).coeff i) := by rw [← hrec]
          _ = D i * D t * (PN N).coeff i := by
                rw [hDi]
                ring
          _ = qS ^ triIdx N i * D (2 * N) := hih
      have htri : triIdx N i = (i - N) + triIdx N (i - 1) := by
        by_cases hEq : i = N
        · rw [hEq]
          unfold triIdx
          rw [if_pos le_rfl, if_neg (by omega), Nat.sub_self]
          simp [tri]
        · unfold triIdx
          rw [if_pos hNi, if_pos (by omega)]
          have hstep : i - N = (i - 1 - N) + 1 := by omega
          rw [hstep, tri_succ]
          omega
      refine qS_pow_mul_left_cancel (i - N) ?_
      rw [hmul, htri, pow_add, mul_assoc]
    · have hiN : i < N := by omega
      have hrec := PN_coeff_rec_lt N i hN hi1 hiN
      have htri : triIdx N (i - 1) = (N - i) + triIdx N i := by
        unfold triIdx
        rw [if_neg (by omega), if_neg (by omega)]
        have hstep : N - 1 - (i - 1) = (N - 1 - i) + 1 := by omega
        rw [hstep, tri_succ]
        omega
      calc
        D (i - 1) * D (t + 1) * (PN N).coeff (i - 1)
          = D (i - 1) * D t * ((1 - qS ^ (2 * N + 1 - i)) * (PN N).coeff (i - 1)) := by
              rw [hDt1]
              ring
        _ = D (i - 1) * D t * (qS ^ (N - i) * (1 - qS ^ i) * (PN N).coeff i) := by rw [← hrec]
        _ = qS ^ (N - i) * (D i * D t * (PN N).coeff i) := by
              rw [hDi]
              ring
        _ = qS ^ (N - i) * (qS ^ triIdx N i * D (2 * N)) := by rw [hih]
        _ = qS ^ triIdx N (i - 1) * D (2 * N) := by
              rw [htri, pow_add, mul_assoc]

private lemma D_mul_PN_coeff_eq (N i : ℕ) (hN : 1 ≤ N) (hi : i ≤ 2 * N) :
    let k := if N ≤ i then i - N else N - i
    D N * (PN N).coeff i =
      qS ^ triIdx N i *
        (∏ j ∈ Finset.Ico (N + k) (2 * N), (1 - qS ^ (j + 1))) *
        (∏ j ∈ Finset.Ico (N - k) N, (1 - qS ^ (j + 1))) := by
  intro k
  have hk_le : k ≤ N := by
    dsimp only [k]
    split_ifs <;> omega
  have hbase : D i * D (2 * N - i) * (PN N).coeff i = qS ^ triIdx N i * D (2 * N) := by
    have h := PN_coeff_D_formula N hN (2 * N - i) (by omega)
    rwa [show 2 * N - (2 * N - i) = i by omega] at h
  have hDD : D i * D (2 * N - i) = D (N - k) * D (N + k) := by
    dsimp only [k]
    split_ifs with h
    · rw [show N - (i - N) = 2 * N - i by omega, show N + (i - N) = i by omega, mul_comm]
    · rw [show N - (N - i) = i by omega, show N + (N - i) = 2 * N - i by omega]
  rw [hDD] at hbase
  have hDN := D_eq_mul_Ico (a := N - k) (b := N) (by omega)
  have hD2N := D_eq_mul_Ico (a := N + k) (b := 2 * N) (by omega)
  refine (isUnit_D (N + k)).mul_left_cancel ?_
  calc
    D (N + k) * (D N * (PN N).coeff i)
      = (D (N - k) * D (N + k) * (PN N).coeff i) *
          (∏ j ∈ Finset.Ico (N - k) N, (1 - qS ^ (j + 1))) := by
          rw [hDN]
          ring
    _ = (qS ^ triIdx N i * D (2 * N)) *
          (∏ j ∈ Finset.Ico (N - k) N, (1 - qS ^ (j + 1))) := by rw [hbase]
    _ = D (N + k) * (qS ^ triIdx N i *
          (∏ j ∈ Finset.Ico (N + k) (2 * N), (1 - qS ^ (j + 1))) *
          (∏ j ∈ Finset.Ico (N - k) N, (1 - qS ^ (j + 1)))) := by
          rw [hD2N]
          ring

private lemma coeff_D_mul_PN_coeff (N i n : ℕ) (hN : 1 ≤ N) (hi : i ≤ 2 * N) (hn : n < N) :
    PowerSeries.coeff n (D N * (PN N).coeff i) = PowerSeries.coeff n (qS ^ triIdx N i) := by
  let k := if N ≤ i then i - N else N - i
  have heq := D_mul_PN_coeff_eq N i hN hi
  change D N * (PN N).coeff i =
    qS ^ triIdx N i *
      (∏ j ∈ Finset.Ico (N + k) (2 * N), (1 - qS ^ (j + 1))) *
      (∏ j ∈ Finset.Ico (N - k) N, (1 - qS ^ (j + 1))) at heq
  rw [heq]
  by_cases hlt : n < triIdx N i
  · have h1 : PowerSeries.coeff n
        (qS ^ triIdx N i *
          (∏ j ∈ Finset.Ico (N + k) (2 * N), (1 - qS ^ (j + 1))) *
          (∏ j ∈ Finset.Ico (N - k) N, (1 - qS ^ (j + 1)))) = 0 := by
      rw [mul_assoc, mul_comm (qS ^ triIdx N i)]
      refine PowerSeries.coeff_mul_of_lt_order ?_
      rw [qS, PowerSeries.order_X_pow]
      exact Nat.cast_lt.mpr hlt
    rw [h1, qS, PowerSeries.coeff_X_pow, if_neg (by omega)]
  · have hle : triIdx N i ≤ n := by omega
    have hk_bound : k ≤ triIdx N i + 1 := by
      dsimp only [k, triIdx]
      split_ifs with h
      · have := le_tri (i - N)
        omega
      · have := le_tri (N - 1 - i)
        omega
    set d := n - triIdx N i
    have hnd : n = d + triIdx N i := by omega
    rw [hnd, mul_assoc,
      show qS ^ triIdx N i = (PowerSeries.X : PS2) ^ triIdx N i from rfl,
      PowerSeries.coeff_X_pow_mul]
    have hstrip2 : PowerSeries.coeff d
        ((∏ j ∈ Finset.Ico (N + k) (2 * N), (1 - qS ^ (j + 1))) *
          (∏ j ∈ Finset.Ico (N - k) N, (1 - qS ^ (j + 1)))) =
        PowerSeries.coeff d (∏ j ∈ Finset.Ico (N + k) (2 * N), (1 - qS ^ (j + 1))) := by
      refine PowerSeries.coeff_mul_prod_one_sub_of_lt_order d (Finset.Ico (N - k) N)
        (∏ j ∈ Finset.Ico (N + k) (2 * N), (1 - qS ^ (j + 1)))
        (fun j => qS ^ (j + 1)) fun j hj => ?_
      have hj_ge : N - k ≤ j := (Finset.mem_Ico.mp hj).1
      rw [qS, PowerSeries.order_X_pow]
      exact Nat.cast_lt.mpr (by omega)
    have hstrip1 : PowerSeries.coeff d
        (∏ j ∈ Finset.Ico (N + k) (2 * N), (1 - qS ^ (j + 1))) =
        PowerSeries.coeff d (1 : PS2) := by
      rw [← one_mul (∏ j ∈ Finset.Ico (N + k) (2 * N), (1 - qS ^ (j + 1)))]
      refine PowerSeries.coeff_mul_prod_one_sub_of_lt_order d (Finset.Ico (N + k) (2 * N))
        (1 : PS2) (fun j => qS ^ (j + 1)) fun j hj => ?_
      have hj_ge : N + k ≤ j := (Finset.mem_Ico.mp hj).1
      rw [qS, PowerSeries.order_X_pow]
      exact Nat.cast_lt.mpr (by omega)
    rw [hstrip2, hstrip1, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    by_cases hd0 : d = 0
    · rw [if_pos hd0, if_pos (by omega)]
    · rw [if_neg hd0, if_neg (by omega)]

private lemma eval_one_PN_deriv (M : ℕ) :
    Polynomial.eval (1 : PS2) (PN (M + 1)).derivative = D (M + 1) * D M := by
  let Q := AN (M + 1) * ∏ j ∈ Finset.range M, (Polynomial.X + Polynomial.C (qS ^ (j + 1)))
  have hfac : PN (M + 1) = (Polynomial.X + Polynomial.C (1 : PS2)) * Q := by
    rw [PN, BN, Finset.prod_range_succ', pow_zero]
    dsimp only [Q]
    ring
  rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C, add_zero, one_mul, Polynomial.eval_add]
  have hzero :
      Polynomial.eval (1 : PS2) ((Polynomial.X + Polynomial.C (1 : PS2)) * Q.derivative) = 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      ps2_add_self, zero_mul]
  rw [hzero, add_zero]
  dsimp only [Q]
  rw [Polynomial.eval_mul]
  congr 1
  · rw [AN, D, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_X, mul_one, ps2_sub_eq_add]
  · rw [D, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, ps2_sub_eq_add]

private lemma eval_one_PN_deriv_sum (N : ℕ) (hN : 1 ≤ N) :
    Polynomial.eval (1 : PS2) (PN N).derivative =
      ∑ k ∈ Finset.range N,
        ((PN N).coeff (N - 1 - k) * ((N - 1 - k : ℕ) : PS2) +
          (PN N).coeff (N + k) * ((N + k : ℕ) : PS2)) := by
  have hdeg : (PN N).derivative.natDegree < 2 * N := by
    have h1 := Polynomial.natDegree_derivative_le (PN N)
    have h2 := PN_natDegree_le N
    omega
  rw [Polynomial.eval_eq_sum_range' hdeg 1]
  let g : ℕ → PS2 := fun j => (PN N).coeff j * (j : PS2)
  have hstep1 :
      ∑ i ∈ Finset.range (2 * N), (PN N).derivative.coeff i * (1 : PS2) ^ i =
        ∑ i ∈ Finset.range (2 * N), g (i + 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g, Polynomial.coeff_derivative, one_pow, mul_one, Nat.cast_succ]
  have hg0 : g 0 = 0 := by
    simp [g]
  have hg2N : g (2 * N) = 0 := by
    have h2N : ((2 * N : ℕ) : PS2) = 0 := by
      rw [← map_natCast PowerSeries.C, Nat.cast_mul, Nat.cast_ofNat,
        show (2 : ZMod 2) = 0 by decide, zero_mul, map_zero]
    simp [g, h2N]
  have hshift : ∑ i ∈ Finset.range (2 * N), g (i + 1) = ∑ j ∈ Finset.range (2 * N), g j := by
    have h1 := Finset.sum_range_succ' g (2 * N)
    have h2 := Finset.sum_range_succ g (2 * N)
    rw [hg0, add_zero] at h1
    rw [hg2N, add_zero] at h2
    exact h1.symm.trans h2
  rw [hstep1, hshift, show 2 * N = N + N by omega, Finset.sum_range_add,
    ← Finset.sum_range_reflect g N, ← Finset.sum_add_distrib]

open Classical in
private lemma coeff_pentagonal_cube (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.pentagonalSeries (ZMod 2)) ^ 3) =
      if ∃ k : ℕ, n = tri k then 1 else 0 := by
  let E := PowerSeries.pentagonalSeries (ZMod 2)
  let N := n + 2
  have hE3 : PowerSeries.coeff n (E ^ 3) = PowerSeries.coeff n (D N * (D N * D (n + 1))) := by
    rw [show E ^ 3 = E * (E * E) by ring]
    symm
    refine coeff_mul_congr (fun d hd => coeff_D_eq_pentagonal (by omega)) fun d hd => ?_
    exact coeff_mul_congr (fun j hj => coeff_D_eq_pentagonal (by omega))
      (fun j hj => coeff_D_eq_pentagonal (by omega))
  have hprod_eq : D N * (D N * D (n + 1)) =
      ∑ k ∈ Finset.range N,
        ((D N * (PN N).coeff (N - 1 - k)) * ((N - 1 - k : ℕ) : PS2) +
          (D N * (PN N).coeff (N + k)) * ((N + k : ℕ) : PS2)) := by
    have hdev : D N * D (n + 1) =
        ∑ k ∈ Finset.range N,
          ((PN N).coeff (N - 1 - k) * ((N - 1 - k : ℕ) : PS2) +
            (PN N).coeff (N + k) * ((N + k : ℕ) : PS2)) :=
      (eval_one_PN_deriv (n + 1)).symm.trans (eval_one_PN_deriv_sum N (by omega))
    rw [hdev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hE3, hprod_eq, map_sum]
  have hsum :
      ∑ k ∈ Finset.range N,
        PowerSeries.coeff n
          ((D N * (PN N).coeff (N - 1 - k)) * ((N - 1 - k : ℕ) : PS2) +
            (D N * (PN N).coeff (N + k)) * ((N + k : ℕ) : PS2)) =
      ∑ k ∈ Finset.range N, if n = tri k then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < N := Finset.mem_range.mp hk
    rw [map_add, coeff_mul_natCast, coeff_mul_natCast,
      coeff_D_mul_PN_coeff N (N - 1 - k) n (by omega) (by omega) (by omega),
      coeff_D_mul_PN_coeff N (N + k) n (by omega) (by omega) (by omega)]
    have ht1 : triIdx N (N - 1 - k) = tri k := by
      unfold triIdx
      rw [if_neg (by omega), show N - 1 - (N - 1 - k) = k by omega]
    have ht2 : triIdx N (N + k) = tri k := by
      unfold triIdx
      rw [if_pos (by omega), show N + k - N = k by omega]
    rw [ht1, ht2, ← add_mul, ← Nat.cast_add,
      show N - 1 - k + (N + k) = 2 * (n + 1) + 1 by omega,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add, one_mul, qS, PowerSeries.coeff_X_pow]
  rw [hsum]
  by_cases h : ∃ k : ℕ, n = tri k
  · rw [if_pos h]
    obtain ⟨k₀, hk₀⟩ := h
    have hk₀_lt : k₀ < N := by
      have := le_tri k₀
      omega
    rw [Finset.sum_eq_single k₀]
    · exact if_pos hk₀
    · intro k _ hne
      exact if_neg fun h' => hne (tri_strictMono.injective (h'.symm.trans hk₀))
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk₀_lt) hnot
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k _ => ?_
    exact if_neg fun hk => h ⟨k, hk⟩

private lemma mod9_tri_obstruction :
    ∀ r s : Fin 9, (r.val * (r.val + 1) + 4 * (s.val * (s.val + 1))) % 9 ≠ 4 := by
  decide

private lemma not_tri_add_four_tri {n : ℕ} (hn : n % 9 = 2) (a b : ℕ) :
    n ≠ tri a + 4 * tri b := by
  intro h
  have ha := two_mul_tri a
  have hb := two_mul_tri b
  have h2n : 2 * n = a * (a + 1) + 4 * (b * (b + 1)) := by omega
  have hmod : (a * (a + 1) + 4 * (b * (b + 1))) % 9 = 4 := by omega
  have hcast :
      (a * (a + 1) + 4 * (b * (b + 1))) % 9 =
        ((a % 9) * ((a % 9) + 1) + 4 * ((b % 9) * ((b % 9) + 1))) % 9 := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [hcast] at hmod
  exact mod9_tri_obstruction ⟨a % 9, Nat.mod_lt a (by decide)⟩
    ⟨b % 9, Nat.mod_lt b (by decide)⟩ hmod

end OMA_Proof_PartitionParity_R3_H1

open Classical in
theorem OMA.solution : OMA.R_PartitionParity_ahlgren_even_R3.H1 := by
  intro n hn
  rw [OMA_Proof_PartitionParity_R3_H1.expand16_mul_partition_eq, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp_sum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [OMA_Proof_PartitionParity_R3_H1.coeff_pentagonal_cube, PowerSeries.coeff_expand]
  split_ifs with h1 h2
  · rw [OMA_Proof_PartitionParity_R3_H1.coeff_pentagonal_cube]
    split_ifs with h3
    · exfalso
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h3
      obtain ⟨q, hq⟩ := h2
      have hdiv : p.2 / 4 = q := by
        rw [hq]
        exact Nat.mul_div_cancel_left q (by decide)
      rw [hdiv] at hb
      exact OMA_Proof_PartitionParity_R3_H1.not_tri_add_four_tri hn a b (by omega)
    · simp
  · simp
  · simp
  · simp
