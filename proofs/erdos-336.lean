import OMAStatements.S_erdos_336

open Filter Finset
open scoped Topology Pointwise

namespace Erdos336

open OMA.S_erdos_336

/-! ## Section 1: Lower Bound (Grekos Construction) -/

private def grekosMod (k : ℕ) : ℕ := 3 * k ^ 2 + 3 * k + 1

private def grekosSet (k : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (n % grekosMod k = k ∨ n % grekosMod k = 2 * k + 1)}

private lemma grekosMod_pos (k : ℕ) : 0 < grekosMod k := by
  unfold grekosMod; omega

private lemma grekos_coprime_step (k : ℕ) : Nat.Coprime (k + 1) (grekosMod k) := by
  have hM : grekosMod k = (3 * k) * (k + 1) + 1 := by unfold grekosMod; ring
  rw [hM, Nat.coprime_mul_right_add_right]
  exact Nat.coprime_one_right _

private lemma grekos_isSum_of_mod_eq {k u v n : ℕ} (hk : 1 ≤ k) (huv : 1 ≤ u + v)
    (hmod : (u * k + v * (2 * k + 1)) % grekosMod k = n % grekosMod k)
    (hle : u * k + v * (2 * k + 1) ≤ n) :
    IsSumOfExactly (grekosSet k) (u + v) n := by
  set M := grekosMod k
  have hdvd : M ∣ (n - (u * k + v * (2 * k + 1))) :=
    (Nat.modEq_iff_dvd' hle).mp hmod
  rcases hdvd with ⟨q, hq⟩
  have hn_eq : n = u * k + v * (2 * k + 1) + M * q := by omega
  have hMk : k < M := by unfold M grekosMod; nlinarith
  have hM2k : 2 * k + 1 < M := by unfold M grekosMod; nlinarith
  have hk_mem : k ∈ grekosSet k := ⟨hk, Or.inl (Nat.mod_eq_of_lt hMk)⟩
  have h2k_mem : 2 * k + 1 ∈ grekosSet k := ⟨by omega, Or.inr (Nat.mod_eq_of_lt hM2k)⟩
  by_cases hu : 1 ≤ u
  · refine ⟨Multiset.replicate (u - 1) k + {k + M * q} + Multiset.replicate v (2 * k + 1), ?_, ?_, ?_⟩
    · simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton]; omega
    · intro a ha
      simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at ha
      rcases ha with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
      · exact hk_mem
      · exact ⟨by omega, Or.inl (by rw [show grekosMod k = M from rfl, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hMk])⟩
      · exact h2k_mem
    · simp only [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton, smul_eq_mul]
      have : (u - 1) * k + k = u * k := by
        cases u with
        | zero => omega
        | succ u' => simp [Nat.add_mul]
      linarith
  · have hv : 1 ≤ v := by omega
    refine ⟨Multiset.replicate u k + Multiset.replicate (v - 1) (2 * k + 1) + {2 * k + 1 + M * q}, ?_, ?_, ?_⟩
    · simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton]; omega
    · intro a ha
      simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at ha
      rcases ha with (⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl
      · exact hk_mem
      · exact h2k_mem
      · exact ⟨by omega, Or.inr (by rw [show grekosMod k = M from rfl, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hM2k])⟩
    · simp only [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton, smul_eq_mul]
      have : (v - 1) * (2 * k + 1) + (2 * k + 1) = v * (2 * k + 1) := by
        cases v with
        | zero => omega
        | succ v' => simp [Nat.add_mul]
      linarith

private lemma grekos_residue_cover {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (hm : m < grekosMod k) :
    ∃ u v : ℕ, 1 ≤ u + v ∧ u + v ≤ 3 * k ∧
      (u * k + v * (2 * k + 1)) % grekosMod k = m := by
  set M := grekosMod k
  have hM_pos : 0 < M := grekosMod_pos k
  let R1 : Finset (ℕ × ℕ) := Finset.range (2 * k + 1) ×ˢ Finset.range (k + 1)
  let R2 : Finset (ℕ × ℕ) := Finset.range k ×ˢ Finset.Ico (k + 1) (2 * k + 1)
  let D : Finset (ℕ × ℕ) := R1 ∪ R2
  have hdisj : Disjoint R1 R2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [R1, R2, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hp1 hp2
    omega
  have hDcard : D.card = M := by
    rw [Finset.card_union_of_disjoint hdisj]
    simp only [R1, R2, Finset.card_product, Finset.card_range, Nat.card_Ico]
    unfold M grekosMod
    have : 2 * k + 1 - (k + 1) = k := by omega
    rw [this]; ring
  let f : ℕ × ℕ → Fin M := fun p => ⟨(p.1 * k + p.2 * (2 * k + 1)) % M, Nat.mod_lt _ hM_pos⟩
  have hfinj : Set.InjOn f (D : Set (ℕ × ℕ)) := by
    intro p1 hp1 p2 hp2 hfeq
    simp only [Finset.mem_coe, D, R1, R2, Finset.mem_union, Finset.mem_product,
      Finset.mem_range, Finset.mem_Ico] at hp1 hp2
    have hval : (p1.1 * k + p1.2 * (2 * k + 1)) % M = (p2.1 * k + p2.2 * (2 * k + 1)) % M :=
      congrArg Fin.val hfeq
    have h1_bound : p1.1 * k + p1.2 * (2 * k + 1) < 2 * M := by
      unfold M grekosMod
      rcases hp1 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> nlinarith
    have h2_bound : p2.1 * k + p2.2 * (2 * k + 1) < 2 * M := by
      unfold M grekosMod
      rcases hp2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> nlinarith
    have hp1_u : p1.1 ≤ 2 * k := by rcases hp1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    have hp1_v : p1.2 ≤ 2 * k := by rcases hp1 with ⟨_, h2⟩ | ⟨_, _, h3⟩ <;> omega
    have hp2_u : p2.1 ≤ 2 * k := by rcases hp2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    have hp2_v : p2.2 ≤ 2 * k := by rcases hp2 with ⟨_, h2⟩ | ⟨_, _, h3⟩ <;> omega
    have hcop : IsCoprime (k : ℤ) ((2 * k + 1 : ℕ) : ℤ) := by
      refine ⟨-2, 1, ?_⟩; push_cast; ring
    have hdvdM : (M : ℤ) ∣ ((p1.1 : ℤ) - p2.1) * k + ((p1.2 : ℤ) - p2.2) * (2 * k + 1) := by
      have h1 : (((p1.1 * k + p1.2 * (2 * k + 1) : ℕ) : ℤ) -
          (p2.1 * k + p2.2 * (2 * k + 1) : ℕ)) % (M : ℤ) = 0 := by
        rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, hval, sub_self, Int.zero_emod]
      have h2 := Int.dvd_of_emod_eq_zero h1
      convert h2 using 1; push_cast; ring
    rcases hdvdM with ⟨t, ht⟩
    have ht_range : t = -1 ∨ t = 0 ∨ t = 1 := by
      have h1z : (p1.1 : ℤ) * k + p1.2 * (2 * k + 1) < 2 * (M : ℤ) := by exact_mod_cast h1_bound
      have h2z : (p2.1 : ℤ) * k + p2.2 * (2 * k + 1) < 2 * (M : ℤ) := by exact_mod_cast h2_bound
      have h1nn : (0 : ℤ) ≤ (p1.1 : ℤ) * k + p1.2 * (2 * k + 1) := by positivity
      have h2nn : (0 : ℤ) ≤ (p2.1 : ℤ) * k + p2.2 * (2 * k + 1) := by positivity
      have hlt : |((p1.1 : ℤ) - p2.1) * k + ((p1.2 : ℤ) - p2.2) * (2 * k + 1)| < 2 * (M : ℤ) := by
        rw [abs_lt]; constructor <;> linarith
      rw [ht, abs_mul, abs_of_pos (by exact_mod_cast hM_pos : (0 : ℤ) < M)] at hlt
      have ht_lt : |t| < 2 := by nlinarith only [hlt, hM_pos]
      rw [abs_lt] at ht_lt; omega
    have hcase_one : ∀ q1 q2 : ℕ × ℕ,
        ((q1.1 < 2 * k + 1 ∧ q1.2 < k + 1) ∨ (q1.1 < k ∧ k + 1 ≤ q1.2 ∧ q1.2 < 2 * k + 1)) →
        ((q2.1 < 2 * k + 1 ∧ q2.2 < k + 1) ∨ (q2.1 < k ∧ k + 1 ≤ q2.2 ∧ q2.2 < 2 * k + 1)) →
        ((q1.1 : ℤ) - q2.1) * k + ((q1.2 : ℤ) - q2.2) * (2 * k + 1) = (M : ℤ) → False := by
      intro q1 q2 hq1 hq2 heq
      have hM_id : (M : ℤ) = (k : ℤ) * k + (k + 1 : ℤ) * (2 * k + 1) := by
        unfold M grekosMod; push_cast; ring
      have h0 : ((q1.1 : ℤ) - q2.1 - k) * k + ((q1.2 : ℤ) - q2.2 - (k + 1)) * (2 * k + 1) = 0 := by
        linarith only [heq, hM_id]
      have hdvd2k : ((2 * k + 1 : ℕ) : ℤ) ∣ ((q1.1 : ℤ) - q2.1 - k) := by
        have h1 : ((2 * k + 1 : ℕ) : ℤ) ∣ ((q1.1 : ℤ) - q2.1 - k) * k := by
          refine ⟨-((q1.2 : ℤ) - q2.2 - (k + 1)), ?_⟩; push_cast; linarith only [h0]
        exact hcop.symm.dvd_of_dvd_mul_right h1
      rcases hdvd2k with ⟨s, hs⟩
      push_cast at hs
      have hq1_u : q1.1 ≤ 2 * k := by rcases hq1 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hq2_u : q2.1 ≤ 2 * k := by rcases hq2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hq1_v : q1.2 ≤ 2 * k := by rcases hq1 with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
      have hq2_v : q2.2 ≤ 2 * k := by rcases hq2 with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
      have hk_z : (1 : ℤ) ≤ k := by exact_mod_cast hk
      have hs_range : s = -1 ∨ s = 0 := by
        have h1 : -(3 * (k : ℤ)) ≤ (2 * k + 1) * s := by omega
        have h2 : (2 * k + 1) * s ≤ (k : ℤ) := by omega
        have hs_ge : -1 ≤ s := by
          by_contra hlt; push Not at hlt
          have : s ≤ -2 := by omega
          nlinarith only [this, h1, hk_z]
        have hs_le : s ≤ 0 := by
          by_contra hgt; push Not at hgt
          have : 1 ≤ s := by omega
          nlinarith only [this, h2, hk_z]
        omega
      rcases hs_range with rfl | rfl
      · have hdu : (q1.1 : ℤ) - q2.1 - k = -(2 * k + 1) := by linarith only [hs]
        have h0' : (-(2 * (k : ℤ) + 1)) * k + ((q1.2 : ℤ) - q2.2 - (k + 1)) * (2 * k + 1) = 0 := by
          rw [← hdu]; exact h0
        have h2k_pos : (0 : ℤ) < 2 * k + 1 := by linarith only [hk_z]
        have hdv : (q1.2 : ℤ) - q2.2 - (k + 1) = (k : ℤ) := by nlinarith only [h0', h2k_pos]
        omega
      · have hdu : (q1.1 : ℤ) - q2.1 = k := by linarith only [hs]
        have h0' : ((q1.2 : ℤ) - q2.2 - (k + 1)) * (2 * k + 1) = 0 := by
          have : (q1.1 : ℤ) - q2.1 - k = 0 := by linarith only [hdu]
          rw [this, zero_mul, zero_add] at h0; exact h0
        have h2k_pos : (0 : ℤ) < 2 * k + 1 := by linarith only [hk_z]
        have hdv : (q1.2 : ℤ) - q2.2 = k + 1 := by nlinarith only [h0', h2k_pos]
        rcases hq1 with ⟨_, h⟩ | ⟨h, _, _⟩ <;> omega
    rcases ht_range with rfl | rfl | rfl
    · exfalso; exact hcase_one p2 p1 hp2 hp1 (by linarith only [ht])
    · have h0 : ((p1.1 : ℤ) - p2.1) * k + ((p1.2 : ℤ) - p2.2) * (2 * k + 1) = 0 := by
        linarith only [ht]
      have hdvd2k : ((2 * k + 1 : ℕ) : ℤ) ∣ ((p1.1 : ℤ) - p2.1) := by
        have h1 : ((2 * k + 1 : ℕ) : ℤ) ∣ ((p1.1 : ℤ) - p2.1) * k := by
          refine ⟨-((p1.2 : ℤ) - p2.2), ?_⟩; push_cast; linarith only [h0]
        exact hcop.symm.dvd_of_dvd_mul_right h1
      rcases hdvd2k with ⟨s, hs⟩
      push_cast at hs
      have hk_z : (1 : ℤ) ≤ k := by exact_mod_cast hk
      have hs0 : s = 0 := by
        have h1 : -(2 * (k : ℤ)) ≤ (2 * k + 1) * s := by omega
        have h2 : (2 * k + 1) * s ≤ 2 * (k : ℤ) := by omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : s ≤ -1 := by omega
          nlinarith only [this, h1, hk_z]
        · have : 1 ≤ s := by omega
          nlinarith only [this, h2, hk_z]
      subst hs0
      have hu : p1.1 = p2.1 := by omega
      have h0' : ((p1.2 : ℤ) - p2.2) * (2 * k + 1) = 0 := by
        have : (p1.1 : ℤ) - p2.1 = 0 := by omega
        rw [this, zero_mul, zero_add] at h0; exact h0
      have h2k_pos : (0 : ℤ) < 2 * k + 1 := by linarith only [hk_z]
      have hv : p1.2 = p2.2 := by
        have : (p1.2 : ℤ) - p2.2 = 0 := by nlinarith only [h0', h2k_pos]
        omega
      exact Prod.ext hu hv
    · exfalso; exact hcase_one p1 p2 hp1 hp2 (by linarith only [ht])
  have himg : D.image f = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hfinj, hDcard, Fintype.card_fin]
  have hmem : (⟨m, hm⟩ : Fin M) ∈ D.image f := by rw [himg]; exact Finset.mem_univ _
  rcases Finset.mem_image.mp hmem with ⟨⟨u, v⟩, hDmem, hfeq⟩
  have hmod : (u * k + v * (2 * k + 1)) % M = m := congrArg Fin.val hfeq
  by_cases huv0 : u + v = 0
  · have hu0 : u = 0 := by omega
    have hv0 : v = 0 := by omega
    subst hu0; subst hv0
    refine ⟨k, k + 1, by omega, by omega, ?_⟩
    have hM_eq : k * k + (k + 1) * (2 * k + 1) = M := by unfold M grekosMod; ring
    rw [hM_eq, Nat.mod_self]
    simpa using hmod
  · refine ⟨u, v, by omega, ?_, hmod⟩
    simp only [D, R1, R2, Finset.mem_union, Finset.mem_product,
      Finset.mem_range, Finset.mem_Ico] at hDmem
    rcases hDmem with ⟨h1, h2⟩ | ⟨h1, _, h3⟩ <;> omega

private lemma grekos_isBasis {k r : ℕ} (hk : 1 ≤ k) (hkr : 3 * k ≤ r) :
    IsBasisOfOrder (grekosSet k) r := by
  rw [IsBasisOfOrder, Filter.eventually_atTop]
  refine ⟨3 * k * (2 * k + 1), fun n hn => ?_⟩
  rcases grekos_residue_cover hk (n % grekosMod k) (Nat.mod_lt n (grekosMod_pos k)) with
    ⟨u, v, huv1, huv3, hmod⟩
  refine ⟨u + v, by omega, grekos_isSum_of_mod_eq hk huv1 hmod ?_⟩
  nlinarith

private lemma grekos_hasExactSums {k : ℕ} (hk : 1 ≤ k) :
    HasExactSums (grekosSet k) (grekosMod k - 1) := by
  set M := grekosMod k
  have hM_pos : 0 < M := grekosMod_pos k
  have hM_ge : 2 ≤ M := by unfold M grekosMod; nlinarith
  rw [HasExactSums, Filter.eventually_atTop]
  refine ⟨(M - 1) * (2 * k + 1), fun n hn => ?_⟩
  have hcop : Nat.Coprime (k + 1) M := grekos_coprime_step k
  have : NeZero M := ⟨by omega⟩
  let uinv : ZMod M := ((k + 1 : ℕ) : ZMod M)⁻¹
  have hmul : ((k + 1 : ℕ) : ZMod M) * uinv = 1 := by
    rw [mul_comm]
    exact ZMod.inv_mul_of_unit _ (ZMod.isUnit_iff_coprime (k + 1) M |>.mpr hcop)
  let target : ZMod M := (n : ZMod M) - ((M - 1) * k : ℕ)
  let v : ℕ := (uinv * target).val
  have hv_lt : v < M := ZMod.val_lt _
  have hv_le : v ≤ M - 1 := by omega
  let u : ℕ := M - 1 - v
  have huv : u + v = M - 1 := by omega
  have hmod : (u * k + v * (2 * k + 1)) % M = n % M := by
    rw [← ZMod.natCast_eq_natCast_iff']
    have h1 : ((u * k + v * (2 * k + 1) : ℕ) : ZMod M) =
        (((M - 1) * k : ℕ) : ZMod M) + (v : ZMod M) * ((k + 1 : ℕ) : ZMod M) := by
      have hnat : u * k + v * (2 * k + 1) = (M - 1) * k + v * (k + 1) := by
        have : u + v = M - 1 := huv
        zify [hv_le] at this ⊢; nlinarith
      rw [hnat]; push_cast; ring
    rw [h1, ZMod.natCast_zmod_val, mul_assoc, mul_comm target, ← mul_assoc, mul_comm uinv, hmul,
      one_mul]
    simp [target]
  have hle : u * k + v * (2 * k + 1) ≤ n := by nlinarith
  simpa [huv] using grekos_isSum_of_mod_eq hk (by omega) hmod hle

private lemma grekos_not_hasExactSums {k j : ℕ} (hk : 1 ≤ k) (hj : j < grekosMod k - 1) :
    ¬ HasExactSums (grekosSet k) j := by
  set M := grekosMod k
  have hM_pos : 0 < M := grekosMod_pos k
  have : NeZero M := ⟨by omega⟩
  have hcop : Nat.Coprime (k + 1) M := grekos_coprime_step k
  intro hex
  rw [HasExactSums, Filter.eventually_atTop] at hex
  rcases hex with ⟨N, hN⟩
  let m_bad : ℕ := (j * k + (M - 1) * (k + 1)) % M
  let n : ℕ := m_bad + N * M
  have hn : N ≤ n := by
    have : N ≤ N * M := Nat.le_mul_of_pos_right N hM_pos
    omega
  rcases hN n hn with ⟨s, hcard, hmem, hsum⟩
  let v : ℕ := Multiset.card (s.filter (fun a => a % M = 2 * k + 1))
  have hv_le : v ≤ j := by
    rw [← hcard]; exact Multiset.card_le_card (Multiset.filter_le _ _)
  have hsum_mod : (s.sum : ZMod M) = ((j * k + v * (k + 1) : ℕ) : ZMod M) := by
    have hsplit : s = s.filter (fun a => a % M = 2 * k + 1) +
        s.filter (fun a => ¬ (a % M = 2 * k + 1)) :=
      (Multiset.filter_add_not _ s).symm
    have hcard_not : Multiset.card (s.filter (fun a => ¬ (a % M = 2 * k + 1))) = j - v := by
      have := congrArg Multiset.card hsplit
      rw [Multiset.card_add, hcard] at this; omega
    have h1 : ∀ a ∈ s.filter (fun a => a % M = 2 * k + 1), (a : ZMod M) = ((2 * k + 1 : ℕ) : ZMod M) := by
      intro a ha
      rw [Multiset.mem_filter] at ha
      rw [ZMod.natCast_eq_natCast_iff', ha.2, Nat.mod_eq_of_lt (by unfold M grekosMod; nlinarith)]
    have h2 : ∀ a ∈ s.filter (fun a => ¬ (a % M = 2 * k + 1)), (a : ZMod M) = (k : ZMod M) := by
      intro a ha
      rw [Multiset.mem_filter] at ha
      rcases (hmem a ha.1).2 with hmod | hmod
      · rw [ZMod.natCast_eq_natCast_iff', hmod, Nat.mod_eq_of_lt (by unfold M grekosMod; nlinarith)]
      · exact absurd hmod ha.2
    have hcast : ∀ (t : Multiset ℕ) (c : ZMod M), (∀ a ∈ t, (a : ZMod M) = c) →
        (t.sum : ZMod M) = (Multiset.card t : ZMod M) * c := by
      intro t c hc
      induction t using Multiset.induction_on with
      | empty => simp
      | cons x t ih =>
        simp only [Multiset.sum_cons, Nat.cast_add, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
        rw [hc x (Multiset.mem_cons_self x t),
          ih (fun a ha => hc a (Multiset.mem_cons_of_mem ha))]
        ring
    conv_lhs => rw [hsplit]
    rw [Multiset.sum_add, Nat.cast_add, hcast _ _ h1, hcast _ _ h2, hcard_not]
    have hnat : (j - v) * k + v * (2 * k + 1) = j * k + v * (k + 1) := by
      zify [hv_le]; ring
    have hcast_eq : (((j - v) * k + v * (2 * k + 1) : ℕ) : ZMod M) =
        ((j * k + v * (k + 1) : ℕ) : ZMod M) := by rw [hnat]
    push_cast at hcast_eq ⊢; linear_combination hcast_eq
  have hn_mod : (s.sum : ZMod M) = ((j * k + (M - 1) * (k + 1) : ℕ) : ZMod M) := by
    rw [hsum]
    have : (n : ZMod M) = (m_bad : ZMod M) := by
      simp [n]
    rw [this]
    simp [m_bad, ZMod.natCast_mod]
  have hveq : (v : ZMod M) * ((k + 1 : ℕ) : ZMod M) = ((M - 1 : ℕ) : ZMod M) * ((k + 1 : ℕ) : ZMod M) := by
    have h := hsum_mod.symm.trans hn_mod
    push_cast at h ⊢
    exact add_left_cancel h
  have hu := ZMod.isUnit_iff_coprime (k + 1) M |>.mpr hcop
  have hvM : (v : ZMod M) = ((M - 1 : ℕ) : ZMod M) := hu.mul_right_cancel hveq
  rw [ZMod.natCast_eq_natCast_iff'] at hvM
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hvM
  omega

private lemma grekos_exactOrder {k : ℕ} (hk : 1 ≤ k) :
    exactOrder (grekosSet k) = 3 * k ^ 2 + 3 * k := by
  have heq : grekosMod k - 1 = 3 * k ^ 2 + 3 * k := by unfold grekosMod; omega
  rw [← heq, exactOrder]
  apply le_antisymm
  · exact Nat.sInf_le (grekos_hasExactSums hk)
  · exact le_csInf ⟨grekosMod k - 1, grekos_hasExactSums hk⟩ (fun j hj => by
      by_contra hlt
      exact grekos_not_hasExactSums hk (Nat.lt_of_not_ge hlt) hj)

private lemma h_lower_bound {r : ℕ} (hr : 3 ≤ r)
    (hbdd : BddAbove {k | ∃ A : Set ℕ, IsBasisOfOrder A r ∧ (∃ m, HasExactSums A m) ∧ exactOrder A = k}) :
    3 * (r / 3) ^ 2 + 3 * (r / 3) ≤ h r := by
  have hk : 1 ≤ r / 3 := by omega
  apply le_csSup hbdd
  exact ⟨grekosSet (r / 3), grekos_isBasis hk (by omega),
    ⟨grekosMod (r / 3) - 1, grekos_hasExactSums hk⟩, grekos_exactOrder hk⟩

/-! ## Section 2: Van der Waerden and Finite Cyclic Transference -/

private def IsMonoAP {c : ℕ} (col : ℕ → Fin c) (l W : ℕ) : Prop :=
  ∃ a d : ℕ, 1 ≤ d ∧ d ≤ W ∧ a + (l - 1) * d < W ∧ ∀ i < l, col (a + i * d) = col a

private def IsFan {c : ℕ} (col : ℕ → Fin c) (l t W : ℕ) : Prop :=
  ∃ (b : ℕ) (a d : Fin t → ℕ), b < W ∧ (∀ s, 1 ≤ d s) ∧ (∀ s, a s + l * d s = b) ∧
    (∀ s, ∀ i < l, col (a s + i * d s) = col (a s)) ∧
    Function.Injective (fun s => col (a s))

private lemma vdw_theorem :
    ∀ l : ℕ, 1 ≤ l → ∀ c : ℕ, 1 ≤ c →
      ∃ W : ℕ, 1 ≤ W ∧ ∀ col : ℕ → Fin c, IsMonoAP col l W := by
  intro l
  induction l with
  | zero => intro hl; omega
  | succ l ih =>
    intro _
    by_cases hl0 : l = 0
    · subst hl0
      intro c _
      refine ⟨1, le_rfl, fun col => ⟨0, 1, le_rfl, le_rfl, by simp, fun i hi => by
        have : i = 0 := by omega
        simp [this]⟩⟩
    · have hl1 : 1 ≤ l := by omega
      intro c hc
      have hfan : ∀ t : ℕ, ∃ W : ℕ, 1 ≤ W ∧
          ∀ col : ℕ → Fin c, IsMonoAP col (l + 1) W ∨ IsFan col l t W := by
        intro t
        induction t with
        | zero =>
          refine ⟨1, le_rfl, fun col => Or.inr ⟨0, Fin.elim0, Fin.elim0, by omega,
            fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩⟩
        | succ t iht =>
          rcases iht with ⟨Wt, hWt1, hWt⟩
          have hcard : 1 ≤ Fintype.card (Fin Wt → Fin c) := by
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
            exact Nat.one_le_pow Wt c hc
          rcases ih hl1 (Fintype.card (Fin Wt → Fin c)) hcard with ⟨M, hM1, hM⟩
          let e := Fintype.equivFin (Fin Wt → Fin c)
          refine ⟨(2 * M) * Wt, by nlinarith, fun col => ?_⟩
          let blockCol : ℕ → Fin (Fintype.card (Fin Wt → Fin c)) :=
            fun m => e (fun j => col (m * Wt + j.1))
          rcases hM blockCol with ⟨m, D, hD1, hDM, hmD, hmono⟩
          have hblock_eq : ∀ i < l, ∀ j < Wt, col ((m + i * D) * Wt + j) = col (m * Wt + j) := by
            intro i hi j hj
            have h1 := e.injective (hmono i hi)
            exact congrFun h1 ⟨j, hj⟩
          let colm : ℕ → Fin c := fun j => col (m * Wt + j)
          rcases hWt colm with ⟨a, d, hd1, hdWt, had, hmap⟩ | ⟨b, a, d, hb, hd1, hab, hray, hinj⟩
          · left
            refine ⟨m * Wt + a, d, hd1, by nlinarith, ?_, fun i hi => ?_⟩
            · have hm_lt : m < M := by omega
              have : (m + 1) * Wt ≤ (2 * M) * Wt := by nlinarith
              simp only [Nat.add_sub_cancel] at had ⊢
              nlinarith
            · have h1 := hmap i hi
              simpa [colm, add_assoc] using h1
          · by_cases hhit : ∃ s : Fin t, colm b = colm (a s)
            · rcases hhit with ⟨s, hs⟩
              left
              have hle : a s + l * d s < Wt := by rw [hab s]; exact hb
              have hdle : d s ≤ (2 * M) * Wt := by nlinarith
              refine ⟨m * Wt + a s, d s, hd1 s, hdle, ?_, fun i hi => ?_⟩
              · have hm_lt : m < M := by omega
                simp only [Nat.add_sub_cancel]
                nlinarith
              · by_cases hilt : i < l
                · have := hray s i hilt
                  simpa [colm, add_assoc] using this
                · have hieq : i = l := by omega
                  rw [hieq]
                  have : m * Wt + a s + l * d s = m * Wt + b := by rw [← hab s]; ring
                  rw [this]
                  simpa [colm] using hs
            · right
              push Not at hhit
              let b' : ℕ := (m + l * D) * Wt + b
              let a' : Fin (t + 1) → ℕ :=
                Fin.snoc (fun s => m * Wt + a s) (m * Wt + b)
              let d' : Fin (t + 1) → ℕ :=
                Fin.snoc (fun s => D * Wt + d s) (D * Wt)
              have hb'_lt : b' < (2 * M) * Wt := by
                have hmlD : m + l * D < 2 * M := by
                  have h1 : (l - 1) * D + D = l * D := by
                    cases l with
                    | zero => omega
                    | succ l' => simp [Nat.add_mul]
                  omega
                have h2 : (m + l * D + 1) * Wt ≤ (2 * M) * Wt := by nlinarith
                dsimp only [b']
                nlinarith
              refine ⟨b', a', d', hb'_lt, ?_, ?_, ?_, ?_⟩
              · intro s
                refine Fin.lastCases ?_ ?_ s
                · simp only [d', Fin.snoc_last]; nlinarith
                · intro s0; simp only [d', Fin.snoc_castSucc]; have := hd1 s0; omega
              · intro s
                refine Fin.lastCases ?_ ?_ s
                · simp only [a', d', Fin.snoc_last, b']; ring
                · intro s0
                  simp only [a', d', Fin.snoc_castSucc, b']
                  have := hab s0; nlinarith
              · intro s i hi
                refine Fin.lastCases ?_ ?_ s
                · simp only [a', d', Fin.snoc_last]
                  have hidx : m * Wt + b + i * (D * Wt) = (m + i * D) * Wt + b := by ring
                  rw [hidx, hblock_eq i hi b hb]
                · intro s0
                  simp only [a', d', Fin.snoc_castSucc]
                  have hidx : m * Wt + a s0 + i * (D * Wt + d s0) =
                      (m + i * D) * Wt + (a s0 + i * d s0) := by ring
                  have hlt : a s0 + i * d s0 < Wt := by
                    have := hab s0
                    have : i * d s0 ≤ l * d s0 := Nat.mul_le_mul_right _ (le_of_lt hi)
                    omega
                  rw [hidx, hblock_eq i hi _ hlt]
                  exact hray s0 i hi
              · intro s1 s2
                refine Fin.lastCases ?_ ?_ s1
                · refine Fin.lastCases ?_ ?_ s2
                  · intro _; rfl
                  · intro s2' hcol
                    simp only [a', Fin.snoc_last, Fin.snoc_castSucc] at hcol
                    exact absurd hcol (hhit s2')
                · intro s1'
                  refine Fin.lastCases ?_ ?_ s2
                  · intro hcol
                    simp only [a', Fin.snoc_last, Fin.snoc_castSucc] at hcol
                    exact absurd hcol.symm (hhit s1')
                  · intro s2' hcol
                    simp only [a', Fin.snoc_castSucc] at hcol
                    exact congrArg Fin.castSucc (hinj hcol)
      rcases hfan c with ⟨W, hW1, hW⟩
      refine ⟨W, hW1, fun col => ?_⟩
      rcases hW col with hmono | ⟨b, a, d, hb, hd1, hab, hray, hinj⟩
      · exact hmono
      · have hsurj : Function.Surjective (fun s : Fin c => col (a s)) :=
          Finite.surjective_of_injective hinj
        rcases hsurj (col b) with ⟨s, hs⟩
        have hdle : d s ≤ W := by
          have := hab s; nlinarith
        refine ⟨a s, d s, hd1 s, hdle, ?_, fun i hi => ?_⟩
        · simp only [Nat.add_sub_cancel]; rw [hab s]; exact hb
        · by_cases hilt : i < l
          · exact hray s i hilt
          · have hieq : i = l := by omega
            rw [hieq, hab s]; exact hs.symm

private lemma vdw_ap {c k : ℕ} (hc : 1 ≤ c) (hk : 1 ≤ k) (col : ℕ → Fin c) :
    ∃ a d : ℕ, 1 ≤ d ∧ ∀ i < k, col (a + i * d) = col a := by
  rcases vdw_theorem k hk c hc with ⟨W, _, hW⟩
  rcases hW col with ⟨a, d, hd1, _, _, hmono⟩
  exact ⟨a, d, hd1, hmono⟩

private lemma isSumOfExactly_add {A : Set ℕ} {k1 k2 n1 n2 : ℕ}
    (h1 : IsSumOfExactly A k1 n1) (h2 : IsSumOfExactly A k2 n2) :
    IsSumOfExactly A (k1 + k2) (n1 + n2) := by
  rcases h1 with ⟨s1, hc1, hm1, hs1⟩
  rcases h2 with ⟨s2, hc2, hm2, hs2⟩
  refine ⟨s1 + s2, ?_, ?_, ?_⟩
  · rw [Multiset.card_add, hc1, hc2]
  · intro a ha
    rcases Multiset.mem_add.mp ha with ha | ha
    · exact hm1 a ha
    · exact hm2 a ha
  · rw [Multiset.sum_add, hs1, hs2]

private lemma isSumOfExactly_replicate {A : Set ℕ} {a m : ℕ} (ha : a ∈ A) :
    IsSumOfExactly A m (m * a) := by
  refine ⟨Multiset.replicate m a, Multiset.card_replicate m a, ?_, ?_⟩
  · intro x hx; rw [Multiset.mem_replicate.mp hx |>.2]; exact ha
  · simp [Multiset.sum_replicate]

private lemma syndetic_missing {A : Set ℕ} {r a0 : ℕ}
    (ha0 : a0 ∈ A) (hbasis : IsBasisOfOrder A r)
    (hk_gt : r + 1 < exactOrder A) (L : ℕ) :
    ∃ i ≤ r * a0, ¬ IsSumOfExactly A (exactOrder A - 1 - r) (L + i) := by
  by_contra hall
  push Not at hall
  have h1 : HasExactSums A (exactOrder A - 1) := by
    rw [IsBasisOfOrder, Filter.eventually_atTop] at hbasis
    rcases hbasis with ⟨N0, hN0⟩
    rw [HasExactSums, Filter.eventually_atTop]
    refine ⟨L + N0 + r * a0, fun n hn => ?_⟩
    have hn' : N0 ≤ n - (L + r * a0) := by omega
    rcases hN0 (n - (L + r * a0)) hn' with ⟨j, hjr, hsumj⟩
    have hrep : IsSumOfExactly A (r - j) ((r - j) * a0) := isSumOfExactly_replicate ha0
    have hmiss : IsSumOfExactly A (exactOrder A - 1 - r) (L + j * a0) :=
      hall (j * a0) (Nat.mul_le_mul_right a0 hjr)
    have hcomb := isSumOfExactly_add (isSumOfExactly_add hsumj hrep) hmiss
    have hk_eq : j + (r - j) + (exactOrder A - 1 - r) = exactOrder A - 1 := by omega
    have hn_eq : n - (L + r * a0) + (r - j) * a0 + (L + j * a0) = n := by
      have : (r - j) * a0 + j * a0 = r * a0 := by rw [← Nat.add_mul, Nat.sub_add_cancel hjr]
      omega
    rwa [hk_eq, hn_eq] at hcomb
  have hle : exactOrder A ≤ exactOrder A - 1 := Nat.sInf_le h1
  omega

private lemma multiset_card_mul_le_sum {s : Multiset ℕ} {a0 : ℕ}
    (h : ∀ a ∈ s, a0 ≤ a) : Multiset.card s * a0 ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y t ih =>
    have hy := h y (Multiset.mem_cons_self y t)
    have ht := ih (fun a ha => h a (Multiset.mem_cons_of_mem ha))
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, one_mul]
    omega

private lemma exists_coprime_core {A : Set ℕ} {a0 m0 : ℕ}
    (ha0 : a0 ∈ A) (hmin : ∀ a ∈ A, a0 ≤ a) (hex : HasExactSums A m0) :
    ∃ F : Finset ℕ, a0 ∈ F ∧ (∀ a ∈ F, a ∈ A) ∧ F.gcd (fun a => a - a0) = 1 := by
  have hex_ge1 : ∀ N : ℕ, ∃ n ≥ N, IsSumOfExactly A m0 n ∧ IsSumOfExactly A m0 (n + 1) := by
    rw [HasExactSums, Filter.eventually_atTop] at hex
    rcases hex with ⟨N0, hN0⟩
    intro N
    exact ⟨max N N0, le_max_left _ _, hN0 _ (le_max_right _ _), hN0 _ (by omega)⟩
  rcases hex_ge1 0 with ⟨n, _, ⟨s1, hc1, hm1, hs1⟩, ⟨s2, hc2, hm2, hs2⟩⟩
  let F : Finset ℕ := insert a0 (s1.toFinset ∪ s2.toFinset)
  have hFa0 : a0 ∈ F := Finset.mem_insert_self _ _
  have hFA : ∀ a ∈ F, a ∈ A := by
    intro a ha
    simp only [F, Finset.mem_insert, Finset.mem_union, Multiset.mem_toFinset] at ha
    rcases ha with rfl | ha | ha
    · exact ha0
    · exact hm1 a ha
    · exact hm2 a ha
  refine ⟨F, hFa0, hFA, ?_⟩
  set g := F.gcd (fun a => a - a0)
  have hdvd_sum : ∀ s : Multiset ℕ, (∀ a ∈ s, a ∈ F) → g ∣ (s.sum - Multiset.card s * a0) := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x t ih =>
      have hxF : x ∈ F := hs x (Multiset.mem_cons_self x t)
      have htF : ∀ a ∈ t, a ∈ F := fun a ha => hs a (Multiset.mem_cons_of_mem ha)
      have hx_ge : a0 ≤ x := hmin x (hFA x hxF)
      have ht_ge : Multiset.card t * a0 ≤ t.sum :=
        multiset_card_mul_le_sum (fun a ha => hmin a (hFA a (htF a ha)))
      have h1 : g ∣ (x - a0) := Finset.gcd_dvd hxF
      have h2 : g ∣ (t.sum - Multiset.card t * a0) := ih htF
      have heq : (x ::ₘ t).sum - Multiset.card (x ::ₘ t) * a0 =
          (x - a0) + (t.sum - Multiset.card t * a0) := by
        simp only [Multiset.sum_cons, Multiset.card_cons, Nat.add_mul, one_mul]; omega
      rw [heq]; exact Nat.dvd_add h1 h2
  have h1 : g ∣ (n - m0 * a0) := by
    rw [← hs1, ← hc1]
    exact hdvd_sum s1 (fun a ha => Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ha)))
  have h2 : g ∣ (n + 1 - m0 * a0) := by
    rw [← hs2, ← hc2]
    exact hdvd_sum s2 (fun a ha => Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha)))
  have hge : m0 * a0 ≤ n := by
    rw [← hs1, ← hc1]
    exact multiset_card_mul_le_sum (fun a ha => hmin a (hm1 a ha))
  have hdiff : (n + 1 - m0 * a0) - (n - m0 * a0) = 1 := by omega
  have hg1 : g ∣ 1 := by rw [← hdiff]; exact Nat.dvd_sub h2 h1
  exact Nat.eq_one_of_dvd_one hg1

/-- Iterated `m`-fold sumset `m • S` in an `AddCommMonoid`. -/
private def sumsetPow {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (S : Finset G) : ℕ → Finset G
  | 0 => {0}
  | m + 1 => sumsetPow S m + S

@[simp] private lemma sumsetPow_zero {G : Type*} [AddCommMonoid G] [DecidableEq G] (S : Finset G) :
    sumsetPow S 0 = {0} := rfl

@[simp] private lemma sumsetPow_succ {G : Type*} [AddCommMonoid G] [DecidableEq G] (S : Finset G) (m : ℕ) :
    sumsetPow S (m + 1) = sumsetPow S m + S := rfl

private lemma sumsetPow_one {G : Type*} [AddCommMonoid G] [DecidableEq G] (S : Finset G) :
    sumsetPow S 1 = S := by
  ext x; simp [sumsetPow, Finset.mem_add]

private lemma sumsetPow_add {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (S : Finset G) (m n : ℕ) :
    sumsetPow S (m + n) = sumsetPow S m + sumsetPow S n := by
  induction n with
  | zero => ext x; simp [Finset.mem_add]
  | succ n ih => rw [← Nat.add_assoc, sumsetPow_succ, ih, sumsetPow_succ, add_assoc]

private lemma sumsetPow_mul {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (S : Finset G) (m n : ℕ) :
    sumsetPow (sumsetPow S m) n = sumsetPow S (m * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sumsetPow_succ, ih, Nat.mul_succ, sumsetPow_add]

private lemma sumsetPow_image {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    [DecidableEq G] [DecidableEq H] (f : G →+ H) (S : Finset G) (m : ℕ) :
    (sumsetPow S m).image f = sumsetPow (S.image f) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sumsetPow_succ, sumsetPow_succ, Finset.image_add, ih]

private lemma sumsetPow_mono_of_zero_mem {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {S : Finset G} (h0 : (0 : G) ∈ S) {m n : ℕ} (hmn : m ≤ n) :
    sumsetPow S m ⊆ sumsetPow S n := by
  induction hmn with
  | refl => exact Subset.rfl
  | step _ ih =>
    intro x hx
    rw [sumsetPow_succ]
    exact Finset.mem_add.mpr ⟨x, ih hx, 0, h0, add_zero x⟩

private lemma zero_mem_sumsetPow {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {S : Finset G} (h0 : (0 : G) ∈ S) (m : ℕ) : (0 : G) ∈ sumsetPow S m := by
  induction m with
  | zero => simp
  | succ m ih => exact Finset.mem_add.mpr ⟨0, ih, 0, h0, add_zero 0⟩

private lemma sumsetPow_nonempty {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) (m : ℕ) : (sumsetPow S m).Nonempty := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih => exact ih.add hS

private lemma mem_sumsetPow_iff_multiset {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (S : Finset G) (m : ℕ) (x : G) :
    x ∈ sumsetPow S m ↔ ∃ s : Multiset G, Multiset.card s = m ∧ (∀ a ∈ s, a ∈ S) ∧ s.sum = x := by
  induction m generalizing x with
  | zero =>
    simp only [sumsetPow_zero, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, by simp, fun _ h => absurd h (Multiset.notMem_zero _), by simp⟩
    · rintro ⟨s, hc, _, hs⟩
      rw [Multiset.card_eq_zero.mp hc] at hs; exact hs.symm
  | succ m ih =>
    simp only [sumsetPow_succ, Finset.mem_add, ih]
    constructor
    · rintro ⟨y, ⟨s, hc, hmem, hsum⟩, a, ha, rfl⟩
      refine ⟨a ::ₘ s, by simp [hc], ?_, by simp [hsum, add_comm]⟩
      intro b hb
      rcases Multiset.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hmem b hb
    · rintro ⟨s, hc, hmem, hsum⟩
      have hne : s ≠ 0 := by intro h; rw [h] at hc; simp at hc
      rcases Multiset.exists_mem_of_ne_zero hne with ⟨a, ha⟩
      rcases Multiset.exists_cons_of_mem ha with ⟨t, rfl⟩
      refine ⟨t.sum, ⟨t, by simpa using hc, fun b hb => hmem b (Multiset.mem_cons_of_mem hb), rfl⟩,
        a, hmem a (Multiset.mem_cons_self a t), by simpa [add_comm] using hsum⟩

private lemma sumsetPow_translate {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (a : G) (m : ℕ) :
    sumsetPow (S.image (fun x => x - a)) m = (sumsetPow S m).image (fun x => x - m • a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    ext x
    simp only [sumsetPow_succ, Finset.mem_add, Finset.mem_image, ih]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨y + z, ⟨y, hy, z, hz, rfl⟩, ?_⟩
      rw [add_nsmul, one_nsmul]; abel
    · rintro ⟨_, ⟨y, hy, z, hz, rfl⟩, rfl⟩
      refine ⟨y - m • a, ⟨y, hy, rfl⟩, z - a, ⟨z, hz, rfl⟩, ?_⟩
      rw [add_nsmul, one_nsmul]; abel

private lemma exists_nat_mem_sumsetPow_eq_univ_of_coprime {Q : ℕ} [NeZero Q]
    {B : Finset (ZMod Q)} (h0 : (0 : ZMod Q) ∈ B)
    (hgen : AddSubgroup.closure (B : Set (ZMod Q)) = ⊤) :
    ∃ m : ℕ, 1 ≤ m ∧ sumsetPow B m = Finset.univ := by
  have hreach : ∀ g : ZMod Q, ∃ m : ℕ, g ∈ sumsetPow B m := by
    intro g
    have hg : g ∈ AddSubgroup.closure (B : Set (ZMod Q)) := by rw [hgen]; trivial
    refine AddSubgroup.closure_induction (p := fun x _ => ∃ m : ℕ, x ∈ sumsetPow B m)
      ?_ ?_ ?_ ?_ hg
    · intro x hx; exact ⟨1, by rw [sumsetPow_one]; exact hx⟩
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨m1, hm1⟩ ⟨m2, hm2⟩
      exact ⟨m1 + m2, by rw [sumsetPow_add]; exact Finset.mem_add.mpr ⟨x, hm1, y, hm2, rfl⟩⟩
    · rintro x _ ⟨m, hm⟩
      have hQ : 0 < Q := NeZero.pos Q
      refine ⟨(Q - 1) * m, ?_⟩
      have hneg : -x = (Q - 1) • x := by
        have h1 : Q • x = 0 := by
          rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        have h2 : (Q - 1) • x + x = Q • x := by
          rw [← succ_nsmul, Nat.sub_add_cancel hQ]
        exact (eq_neg_of_add_eq_zero_left (a := (Q - 1) • x) (b := x) (by rw [h2, h1])).symm
      rw [hneg]
      have hmul : ∀ n : ℕ, n • x ∈ sumsetPow B (n * m) := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Nat.succ_mul, sumsetPow_add, succ_nsmul]
          exact Finset.mem_add.mpr ⟨n • x, ihn, x, hm, rfl⟩
      exact hmul (Q - 1)
  choose fm hfm using hreach
  let M := max 1 (Finset.univ.sup fm)
  refine ⟨M, le_max_left _ _, Finset.eq_univ_iff_forall.mpr (fun g => ?_)⟩
  have hle : fm g ≤ M := le_trans (Finset.le_sup (f := fm) (Finset.mem_univ g)) (le_max_right _ _)
  exact sumsetPow_mono_of_zero_mem h0 hle (hfm g)

/-- Universal infinite-to-finite-cyclic transference for Erdős 336:
any basis `A ⊆ ℕ` of order `r` with finite exact order `k > 2 r + 1` projects to a
generating subset `B ⊆ ZMod Q` with `0 ∈ B`, covering every residue by `j • a0 + j B` (`1 ≤ j ≤ r`),
and failing to cover `ZMod Q` in `k - 2 r - 1` steps. -/
private lemma infinite_to_cyclic_transference {A : Set ℕ} {r : ℕ}
    (hbasis : IsBasisOfOrder A r) (hex_ex : ∃ m, HasExactSums A m)
    (hk_gt : 2 * r + 1 < exactOrder A) :
    ∃ (Q : ℕ) (_ : NeZero Q) (B : Finset (ZMod Q)) (a0 : ZMod Q),
      (0 : ZMod Q) ∈ B ∧
      (∀ z : ZMod Q, ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ z ∈ (sumsetPow B j).image (· + j • a0)) ∧
      (∃ m : ℕ, 1 ≤ m ∧ sumsetPow B m = Finset.univ) ∧
      sumsetPow B (exactOrder A - 1 - 2 * r) ≠ Finset.univ := by
  set k := exactOrder A
  rcases hex_ex with ⟨m0, hm0⟩
  have hA_ne : A.Nonempty := by
    rw [HasExactSums, Filter.eventually_atTop] at hm0
    rcases hm0 with ⟨N, hN⟩
    rcases hN (N + 1) (by omega) with ⟨s, _, hm, hsum⟩
    have hne : s ≠ 0 := by intro h; rw [h] at hsum; simp at hsum
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨a, ha⟩
    exact ⟨a, hm a ha⟩
  classical
  let a_min : ℕ := Nat.find hA_ne
  have ha_min : a_min ∈ A := Nat.find_spec hA_ne
  have ha_le : ∀ a ∈ A, a_min ≤ a := fun a ha => Nat.find_min' hA_ne ha
  rcases exists_coprime_core ha_min ha_le hm0 with ⟨F, hFa, hFA, hFgcd⟩
  rw [IsBasisOfOrder, Filter.eventually_atTop] at hbasis
  rcases hbasis with ⟨N0', hN0'⟩
  let N0 : ℕ := max 1 N0'
  have hN0 : ∀ n ≥ N0, ∃ j ≤ r, IsSumOfExactly A j n := fun n hn => hN0' n (by omega)
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    rcases hN0 N0 le_rfl with ⟨j, hj, s, hc, _, hsum⟩
    have hj0 : j = 0 := by omega
    rw [hj0] at hc
    rw [Multiset.card_eq_zero.mp hc] at hsum
    simp at hsum; omega
  let MF : ℕ := F.sup id
  let S : ℕ := k * (N0 + MF + 1) + 1
  let k1 : ℕ := k - 1 - r
  have hsynd : ∀ n : ℕ, ∃ i ≤ r * a_min, ¬ IsSumOfExactly A k1 (N0 + S * n + i) :=
    fun n => syndetic_missing ha_min (by
      rw [IsBasisOfOrder, Filter.eventually_atTop]; exact ⟨N0, hN0⟩) (by omega) (N0 + S * n)
  let col : ℕ → Fin (r * a_min + 1) := fun n =>
    ⟨Nat.find (hsynd n), Nat.lt_succ_of_le (Nat.find_spec (hsynd n)).1⟩
  rcases vdw_ap (c := r * a_min + 1) (k := k) (by omega) (by omega) col with ⟨a_ap, d_ap, hd_ap, hmono⟩
  let i0 : ℕ := (col a_ap).1
  have hi0_le : i0 ≤ r * a_min := Nat.le_of_lt_succ (col a_ap).2
  let c0 : ℕ := N0 + S * a_ap + i0
  let Q : ℕ := S * d_ap
  have hQ_gt : k * (N0 + MF + 1) < Q := by
    have : S ≤ Q := Nat.le_mul_of_pos_right S hd_ap
    dsimp [S] at this; omega
  have hQ_pos : 0 < Q := by nlinarith
  have : NeZero Q := ⟨by omega⟩
  have hMF_lt_Q : MF < Q := by
    have hk1 : 1 ≤ k := by omega
    have h1 : N0 + MF + 1 ≤ k * (N0 + MF + 1) := Nat.le_mul_of_pos_left _ hk1
    omega
  have hmiss : ∀ m < k, ¬ IsSumOfExactly A k1 (c0 + m * Q) := by
    intro m hm
    have heq_col : (col (a_ap + m * d_ap)).1 = i0 := congrArg Fin.val (hmono m hm)
    have hspec := (Nat.find_spec (hsynd (a_ap + m * d_ap))).2
    have hidx : N0 + S * (a_ap + m * d_ap) + Nat.find (hsynd (a_ap + m * d_ap)) = c0 + m * Q := by
      have : Nat.find (hsynd (a_ap + m * d_ap)) = i0 := heq_col
      rw [this]; dsimp [c0, Q]; ring
    rwa [hidx] at hspec
  let Afin : Finset ℕ := (Finset.range (Q + N0)).filter (· ∈ A)
  let AQ : Finset (ZMod Q) := Afin.image (Nat.cast : ℕ → ZMod Q)
  have ha_min_fin : a_min ∈ Afin := by
    simp only [Afin, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ha_min⟩
    have : a_min ≤ MF := Finset.le_sup (f := id) hFa
    omega
  have ha_min_AQ : (a_min : ZMod Q) ∈ AQ := Finset.mem_image_of_mem _ ha_min_fin
  let B : Finset (ZMod Q) := AQ.image (fun x => x - (a_min : ZMod Q))
  have h0B : (0 : ZMod Q) ∈ B := by
    refine Finset.mem_image.mpr ⟨(a_min : ZMod Q), ha_min_AQ, sub_self _⟩
  have hcover : ∀ z : ZMod Q, ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧
      z ∈ (sumsetPow B j).image (· + j • (a_min : ZMod Q)) := by
    intro z
    let n : ℕ := ((z - (N0 : ZMod Q)).val) + N0
    have hn_ge : N0 ≤ n := by omega
    have hn_lt : n < Q + N0 := by have := ZMod.val_lt (z - (N0 : ZMod Q)); omega
    have hn_mod : (n : ZMod Q) = z := by
      simp [n]
    rcases hN0 n hn_ge with ⟨j, hjr, s, hscard, hsmem, hssum⟩
    have hj1 : 1 ≤ j := by
      by_contra hj0
      have : j = 0 := by omega
      rw [this] at hscard
      rw [Multiset.card_eq_zero.mp hscard] at hssum
      simp at hssum; omega
    refine ⟨j, hj1, hjr, ?_⟩
    have hz_AQ : z ∈ sumsetPow AQ j := by
      rw [mem_sumsetPow_iff_multiset]
      refine ⟨s.map (Nat.cast : ℕ → ZMod Q), by simpa using hscard, ?_, ?_⟩
      · intro x hx
        rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
        refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hsmem a ha⟩)
        have : a ≤ s.sum := Multiset.le_sum_of_mem ha
        omega
      · rw [← Nat.cast_multiset_sum, hssum, hn_mod]
    rw [Finset.mem_image]
    refine ⟨z - j • (a_min : ZMod Q), ?_, sub_add_cancel _ _⟩
    rw [show B = AQ.image (fun x => x - (a_min : ZMod Q)) from rfl, sumsetPow_translate]
    exact Finset.mem_image_of_mem _ hz_AQ
  have hgenB : AddSubgroup.closure (B : Set (ZMod Q)) = ⊤ := by
    have h1_mem : (1 : ZMod Q) ∈ AddSubgroup.closure (B : Set (ZMod Q)) := by
      have hF_sub : ∀ a ∈ F, ((a - a_min : ℕ) : ZMod Q) ∈ B := by
        intro a haF
        have ha_le_MF : a ≤ MF := Finset.le_sup (f := id) haF
        have ha_fin : a ∈ Afin := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hFA a haF⟩
        have ha_AQ : (a : ZMod Q) ∈ AQ := Finset.mem_image_of_mem _ ha_fin
        refine Finset.mem_image.mpr ⟨(a : ZMod Q), ha_AQ, ?_⟩
        have hle := ha_le a (hFA a haF)
        exact (Nat.cast_sub hle).symm
      have hgcd_mem : ∀ S' : Finset ℕ, (∀ a ∈ S', ((a - a_min : ℕ) : ZMod Q) ∈ B) →
          ((S'.gcd (fun a => a - a_min) : ℕ) : ZMod Q) ∈ AddSubgroup.closure (B : Set (ZMod Q)) := by
        intro S'
        induction S' using Finset.induction_on with
        | empty => intro _; simp
        | insert a t hat ih =>
          intro htB
          rw [Finset.gcd_insert]
          have h1 : ((a - a_min : ℕ) : ZMod Q) ∈ AddSubgroup.closure (B : Set (ZMod Q)) :=
            AddSubgroup.subset_closure (htB a (Finset.mem_insert_self a t))
          have h2 : ((t.gcd (fun x => x - a_min) : ℕ) : ZMod Q) ∈ AddSubgroup.closure (B : Set (ZMod Q)) :=
            ih (fun x hx => htB x (Finset.mem_insert_of_mem hx))
          have hbez := Nat.gcd_eq_gcd_ab (a - a_min) (t.gcd (fun x => x - a_min))
          have hcast : ((Nat.gcd (a - a_min) (t.gcd (fun x => x - a_min)) : ℕ) : ZMod Q) =
              (Nat.gcdA (a - a_min) (t.gcd (fun x => x - a_min))) • ((a - a_min : ℕ) : ZMod Q) +
              (Nat.gcdB (a - a_min) (t.gcd (fun x => x - a_min))) • ((t.gcd (fun x => x - a_min) : ℕ) : ZMod Q) := by
            have := congrArg (Int.cast : ℤ → ZMod Q) hbez
            simpa [zsmul_eq_mul, mul_comm] using this
          rw [Nat.gcd_eq_gcd_ab] at *
          change ((Nat.gcd (a - a_min) (t.gcd (fun x => x - a_min)) : ℕ) : ZMod Q) ∈ _
          rw [hcast]
          exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ h1 _) (AddSubgroup.zsmul_mem _ h2 _)
      simpa [hFgcd] using hgcd_mem F hF_sub
    rw [eq_top_iff]
    intro x _
    have hx : x = x.val • (1 : ZMod Q) := by simp [nsmul_eq_mul]
    rw [hx]
    exact AddSubgroup.nsmul_mem _ h1_mem x.val
  have hexB : ∃ m : ℕ, 1 ≤ m ∧ sumsetPow B m = Finset.univ :=
    exists_nat_mem_sumsetPow_eq_univ_of_coprime h0B hgenB
  have hnot_univ : sumsetPow B (k - 1 - 2 * r) ≠ Finset.univ := by
    rcases hN0 c0 (by omega) with ⟨j0, hj0r, hc0_sum⟩
    let k2 : ℕ := k1 - j0
    have hk2_ge : k - 1 - 2 * r ≤ k2 := by omega
    intro huniv
    have huniv2 : sumsetPow B k2 = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun x =>
        sumsetPow_mono_of_zero_mem h0B hk2_ge (by rw [huniv]; exact Finset.mem_univ x)
    have h0AQ : (0 : ZMod Q) ∈ sumsetPow AQ k2 := by
      have hmem : -(k2 • (a_min : ZMod Q)) ∈ sumsetPow B k2 := by
        rw [huniv2]; exact Finset.mem_univ _
      rw [show B = AQ.image (fun x => x - (a_min : ZMod Q)) from rfl, sumsetPow_translate,
        Finset.mem_image] at hmem
      rcases hmem with ⟨y, hy, heq⟩
      have hy0 : y = 0 := by
        have := congrArg (· + k2 • (a_min : ZMod Q)) heq
        simpa using this
      rwa [hy0] at hy
    rw [mem_sumsetPow_iff_multiset] at h0AQ
    rcases h0AQ with ⟨sQ, hsQcard, hsQmem, hsQsum⟩
    have hlift : ∀ x ∈ AQ, ∃ a ∈ Afin, (a : ZMod Q) = x := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
    have hex_lift : ∀ t : Multiset (ZMod Q), (∀ x ∈ t, x ∈ AQ) →
        ∃ tN : Multiset ℕ, Multiset.card tN = Multiset.card t ∧
          (∀ a ∈ tN, a ∈ Afin) ∧ (tN.sum : ZMod Q) = t.sum := by
      intro t
      induction t using Multiset.induction_on with
      | empty => intro _; exact ⟨0, by simp, fun _ h => absurd h (Multiset.notMem_zero _), by simp⟩
      | cons x t ih =>
        intro ht
        rcases hlift x (ht x (Multiset.mem_cons_self _ _)) with ⟨a, ha, rfl⟩
        rcases ih (fun y hy => ht y (Multiset.mem_cons_of_mem hy)) with ⟨tN, hcN, hmN, hsN⟩
        refine ⟨a ::ₘ tN, by simp [hcN], ?_, by simp [hsN]⟩
        intro b hb
        rcases Multiset.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact hmN b hb
    rcases hex_lift sQ hsQmem with ⟨sN, hsNcard, hsNmem, hsNsum⟩
    rw [hsQcard] at hsNcard
    rw [hsQsum] at hsNsum
    have hdvdQ : Q ∣ sN.sum := (ZMod.natCast_eq_zero_iff sN.sum Q).mp hsNsum
    rcases hdvdQ with ⟨m, hm⟩
    have hsN_lt : sN.sum < k * Q := by
      have hsum_le : sN.sum ≤ k2 * (Q + N0) := by
        rw [← hsNcard]
        clear hsNcard hsNsum hm
        induction sN using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          have ha_lt : a < Q + N0 := Finset.mem_range.mp
            (Finset.mem_filter.mp (hsNmem a (Multiset.mem_cons_self _ _))).1
          have ht_le := ih (fun b hb => hsNmem b (Multiset.mem_cons_of_mem hb))
          simp only [Multiset.sum_cons, Multiset.card_cons]
          nlinarith
      have hk2_lt : k2 + 1 ≤ k := by omega
      have h1 : k2 * (Q + N0) = k2 * Q + k2 * N0 := by ring
      have h2 : k2 * N0 < Q := by nlinarith
      nlinarith
    have hm_lt : m < k := by nlinarith
    have hsN_isSum : IsSumOfExactly A k2 (m * Q) := by
      refine ⟨sN, hsNcard, fun a ha => (Finset.mem_filter.mp (hsNmem a ha)).2, ?_⟩
      linarith
    have hcomb := isSumOfExactly_add hc0_sum hsN_isSum
    have hj0k2 : j0 + k2 = k1 := by omega
    rw [hj0k2] at hcomb
    exact hmiss m hm_lt hcomb
  exact ⟨Q, inferInstance, B, (a_min : ZMod Q), h0B, hcover, hexB, hnot_univ⟩

/-! ## Section 3: Finite Kneser, Weighted Kneser, and Graph Freiman 3k - 4 -/

/-- Additive stabilizer of a finite subset `S` of an additive abelian group `G`. -/
private def addStab {G : Type*} [AddCommGroup G] (S : Finset G) : AddSubgroup G where
  carrier := {g : G | ∀ x : G, x ∈ S ↔ g + x ∈ S}
  zero_mem' := fun x => by simp
  add_mem' := fun {g1 g2} h1 h2 x => by rw [h2 x, h1 (g2 + x), add_assoc]
  neg_mem' := fun {g} hg x => by
    have := hg (-g + x)
    simpa using this.symm

private lemma mem_addStab_iff {G : Type*} [AddCommGroup G] {S : Finset G} {g : G} :
    g ∈ addStab S ↔ ∀ x : G, x ∈ S ↔ g + x ∈ S := Iff.rfl

private lemma mem_addStab_of_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} {g : G} (h : ∀ x ∈ S, g + x ∈ S) : g ∈ addStab S := by
  have hsub : g +ᵥ S ⊆ S := by
    intro y hy
    rcases Finset.mem_vadd_finset.mp hy with ⟨x, hx, rfl⟩
    exact h x hx
  have heq : g +ᵥ S = S := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_vadd_finset])
  intro x
  constructor
  · exact h x
  · intro hgx
    have : g + x ∈ g +ᵥ S := by rw [heq]; exact hgx
    rcases Finset.mem_vadd_finset.mp this with ⟨y, hy, hyx⟩
    have : y = x := add_left_cancel hyx
    rwa [← this]

private lemma addStab_subset_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) : addStab A ≤ addStab (A + B) := by
  intro g hg
  apply mem_addStab_of_subset
  intro x hx
  rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
  rw [← add_assoc]
  exact Finset.mem_add.mpr ⟨g + a, (hg a).mp ha, b, hb, rfl⟩

private lemma addStab_compl {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) : addStab Sᶜ = addStab S := by
  ext g
  simp only [mem_addStab_iff, Finset.mem_compl, not_iff_not]

private noncomputable def subFin {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) : Finset G :=
  @Finset.filter G (· ∈ H) (Classical.decPred _) Finset.univ

private lemma mem_subFin {G : Type*} [AddCommGroup G] [Fintype G]
    {H : AddSubgroup G} {x : G} : x ∈ subFin H ↔ x ∈ H := by
  simp [subFin]

private lemma card_subFin_pos {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) : 0 < (subFin H).card :=
  Finset.card_pos.mpr ⟨0, mem_subFin.mpr H.zero_mem⟩

private lemma subFin_bot {G : Type*} [AddCommGroup G] [Fintype G] :
    subFin (⊥ : AddSubgroup G) = {0} := by
  ext x; simp [mem_subFin]

private lemma mem_vadd_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    {c y : G} {S : Finset G} : y ∈ c +ᵥ S ↔ ∃ x ∈ S, c + x = y := by
  simp [Finset.mem_vadd_finset]

private lemma card_subFin_eq_one_iff {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) : (subFin H).card = 1 ↔ H = ⊥ := by
  constructor
  · intro h1
    rw [Finset.card_eq_one] at h1
    rcases h1 with ⟨a, ha⟩
    have h0 : (0 : G) ∈ subFin H := mem_subFin.mpr H.zero_mem
    rw [ha, Finset.mem_singleton] at h0
    subst h0
    ext x
    rw [← mem_subFin, ha, Finset.mem_singleton, AddSubgroup.mem_bot]
  · rintro rfl; rw [subFin_bot, Finset.card_singleton]

private lemma card_subFin_le_of_le {G : Type*} [AddCommGroup G] [Fintype G]
    {H1 H2 : AddSubgroup G} (h : H1 ≤ H2) : (subFin H1).card ≤ (subFin H2).card :=
  Finset.card_le_card (fun _ hx => mem_subFin.mpr (h (mem_subFin.mp hx)))

private lemma card_subFin_lt_of_lt {G : Type*} [AddCommGroup G] [Fintype G]
    {H1 H2 : AddSubgroup G} (h : H1 < H2) : (subFin H1).card < (subFin H2).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun _ hx => mem_subFin.mpr (h.le (mem_subFin.mp hx)), fun heq => h.ne ?_⟩
  ext x
  rw [← mem_subFin, ← mem_subFin, heq]

private lemma add_subFin_eq_self {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : Finset G} {H : AddSubgroup G} (hH : H ≤ addStab S) :
    S + subFin H = S := by
  ext x
  simp only [Finset.mem_add, mem_subFin]
  constructor
  · rintro ⟨a, ha, h, hh, rfl⟩
    rw [add_comm]
    exact (hH hh a).mp ha
  · intro hx
    exact ⟨x, hx, 0, H.zero_mem, add_zero x⟩

private lemma card_add_subFin_eq_card_image_quot {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (S : Finset G) :
    (S + subFin H).card = (S.image (QuotientAddGroup.mk' H)).card * (subFin H).card := by
  let π := QuotientAddGroup.mk' H
  have hfib : S + subFin H = (S.image π).biUnion (fun q => Finset.univ.filter (fun x => π x = q)) := by
    ext x
    simp only [Finset.mem_add, mem_subFin, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, h, hh, rfl⟩
      refine ⟨π a, ⟨a, ha, rfl⟩, ?_⟩
      change QuotientAddGroup.mk (a + h) = QuotientAddGroup.mk a
      rw [QuotientAddGroup.eq]
      have : -(a + h) + a = -h := by abel
      rw [this]
      exact H.neg_mem hh
    · rintro ⟨q, ⟨a, ha, rfl⟩, hxa⟩
      have hmem : -a + x ∈ H := QuotientAddGroup.eq.mp hxa.symm
      exact ⟨a, ha, -a + x, hmem, by abel⟩
  rw [hfib, Finset.card_biUnion]
  · rw [Finset.sum_const_nat (m := (subFin H).card)]
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨a, _, rfl⟩
    have hbij : Finset.univ.filter (fun x => π x = π a) = a +ᵥ subFin H := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_vadd_add, mem_subFin]
      constructor
      · intro hxa
        exact ⟨-a + x, QuotientAddGroup.eq.mp hxa.symm, by abel⟩
      · rintro ⟨h, hh, rfl⟩
        change QuotientAddGroup.mk (a + h) = QuotientAddGroup.mk a
        rw [QuotientAddGroup.eq]
        have : -(a + h) + a = -h := by abel
        rw [this]; exact H.neg_mem hh
    rw [hbij, Finset.card_vadd_finset]
  · intro q1 _ q2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact hne (hx1.symm.trans hx2)

private lemma addStab_image_quot_eq_bot {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) {H : AddSubgroup G} (hH : addStab S = H) [DecidableEq (G ⧸ H)] :
    addStab (S.image (QuotientAddGroup.mk' H)) = ⊥ := by
  let π := QuotientAddGroup.mk' H
  ext q
  simp only [AddSubgroup.mem_bot, mem_addStab_iff]
  constructor
  · intro hq
    rcases QuotientAddGroup.mk'_surjective H q with ⟨g, rfl⟩
    have hg : g ∈ H := by
      rw [← hH]
      apply mem_addStab_of_subset
      intro x hx
      have h1 : π (g + x) ∈ S.image π := by
        rw [map_add]
        exact (hq (π x)).mp (Finset.mem_image_of_mem π hx)
      rcases Finset.mem_image.mp h1 with ⟨y, hy, hyx⟩
      have hdiff : -y + (g + x) ∈ addStab S := hH ▸ QuotientAddGroup.eq.mp hyx
      have heq : (-y + (g + x)) + y = g + x := by abel
      rw [← heq]
      exact (hdiff y).mp hy
    exact (QuotientAddGroup.eq_zero_iff g).mpr hg
  · rintro rfl x; simp

private lemma card_le_card_add_subFin {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (H : AddSubgroup G) : S.card ≤ (S + subFin H).card := by
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_add.mpr ⟨x, hx, 0, mem_subFin.mpr H.zero_mem, add_zero x⟩

private lemma card_quot_mul_card_subFin {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [Fintype (G ⧸ H)] :
    Fintype.card (G ⧸ H) * (subFin H).card = Fintype.card G := by
  classical
  have h1 := card_add_subFin_eq_card_image_quot H (Finset.univ : Finset G)
  have h2 : (Finset.univ : Finset G) + subFin H = Finset.univ := by
    ext x
    simp only [Finset.mem_add, Finset.mem_univ, true_and, mem_subFin, iff_true]
    exact ⟨x, 0, H.zero_mem, add_zero x⟩
  have h3 : (Finset.univ : Finset G).image (QuotientAddGroup.mk' H) = Finset.univ := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact QuotientAddGroup.mk'_surjective H q
  rw [h2, h3, Finset.card_univ, Finset.card_univ] at h1
  exact h1.symm

private lemma kneser_slice_lemma {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hkneser : ∀ A B : Finset G, A.Nonempty → B.Nonempty →
      (A + subFin (addStab (A + B))).card + (B + subFin (addStab (A + B))).card ≤
        (A + B).card + (subFin (addStab (A + B))).card)
    {A1 B1 A2 B2 : Finset G} (hA1 : A1.Nonempty) (hB1 : B1.Nonempty)
    (hS_ne : ((A1 + B1) ∪ (A2 + B2)) ≠ Finset.univ)
    (hS_stab : addStab ((A1 + B1) ∪ (A2 + B2)) = ⊥) :
    (A1 ∪ B2).card + (A2 ∪ B1).card ≤ ((A1 + B1) ∪ (A2 + B2)).card + Fintype.card G + 1 := by
  classical
  set S := (A1 + B1) ∪ (A2 + B2)
  set T := Sᶜ
  have hT_ne : T.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hS_ne
    ext x
    simp only [Finset.mem_univ, iff_true]
    by_contra hx
    have : x ∈ T := Finset.mem_compl.mpr hx
    rw [hempty] at this
    exact Finset.notMem_empty x this
  by_cases hA2e : A2 = ∅
  · subst hA2e
    have hSe : S = A1 + B1 := by simp [S]
    have hK := hkneser A1 B1 hA1 hB1
    rw [← hSe, hS_stab, subFin_bot, Finset.card_singleton] at hK
    have h1 : A1.card ≤ (A1 + {0}).card := by
      rw [← subFin_bot]; exact card_le_card_add_subFin A1 ⊥
    have h2 : B1.card ≤ (B1 + {0}).card := by
      rw [← subFin_bot]; exact card_le_card_add_subFin B1 ⊥
    have hU1 : (A1 ∪ B2).card ≤ Fintype.card G := Finset.card_le_univ _
    have hA1pos : 1 ≤ A1.card := Finset.card_pos.mpr hA1
    simp only [Finset.empty_union]
    omega
  · by_cases hB2e : B2 = ∅
    · subst hB2e
      have hSe : S = A1 + B1 := by simp [S]
      have hK := hkneser A1 B1 hA1 hB1
      rw [← hSe, hS_stab, subFin_bot, Finset.card_singleton] at hK
      have h1 : A1.card ≤ (A1 + {0}).card := by
        rw [← subFin_bot]; exact card_le_card_add_subFin A1 ⊥
      have h2 : B1.card ≤ (B1 + {0}).card := by
        rw [← subFin_bot]; exact card_le_card_add_subFin B1 ⊥
      have hU2 : (A2 ∪ B1).card ≤ Fintype.card G := Finset.card_le_univ _
      have hB1pos : 1 ≤ B1.card := Finset.card_pos.mpr hB1
      simp only [Finset.union_empty]
      omega
    · have hA2 : A2.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA2e
      have hB2 : B2.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB2e
      let P : Finset G × Finset G × Finset G × Finset G → Prop := fun q =>
        A1 ⊆ q.1 ∧ B1 ⊆ q.2.1 ∧ A2 ⊆ q.2.2.1 ∧ B2 ⊆ q.2.2.2 ∧
        q.1 + q.2.1 ⊆ S ∧ q.2.2.1 + q.2.2.2 ⊆ S
      let Qs := Finset.univ.filter P
      have hQs_ne : Qs.Nonempty := ⟨(A1, B1, A2, B2), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
          Finset.subset_union_left, Finset.subset_union_right⟩⟩
      obtain ⟨⟨A1s, B1s, A2s, B2s⟩, hmem, hmax⟩ :=
        Finset.exists_max_image Qs (fun q => q.1.card + q.2.1.card + q.2.2.1.card + q.2.2.2.card) hQs_ne
      obtain ⟨hA1sub, hB1sub, hA2sub, hB2sub, hS1sub, hS2sub⟩ := (Finset.mem_filter.mp hmem).2
      have hA1s_ne : A1s.Nonempty := hA1.mono hA1sub
      have hB1s_ne : B1s.Nonempty := hB1.mono hB1sub
      have hA2s_ne : A2s.Nonempty := hA2.mono hA2sub
      have hB2s_ne : B2s.Nonempty := hB2.mono hB2sub
      have hSeq : (A1s + B1s) ∪ (A2s + B2s) = S := by
        apply Subset.antisymm (Finset.union_subset hS1sub hS2sub)
        exact Finset.union_subset_union (Finset.add_subset_add hA1sub hB1sub)
          (Finset.add_subset_add hA2sub hB2sub)
      have hA1s_eq : A1s = (T + (-B1s))ᶜ := by
        have hsub : A1s ⊆ (T + (-B1s))ᶜ := by
          intro x hx
          rw [Finset.mem_compl]
          intro hmem'
          rcases Finset.mem_add.mp hmem' with ⟨t, ht, nb, hnb, htx⟩
          rcases Finset.mem_neg.mp hnb with ⟨b, hb, rfl⟩
          have : x + b ∈ S := hS1sub (Finset.mem_add.mpr ⟨x, hx, b, hb, rfl⟩)
          have ht_eq : x + b = t := by rw [← htx]; abel
          rw [ht_eq] at this
          exact (Finset.mem_compl.mp ht) this
        have hadd : (T + (-B1s))ᶜ + B1s ⊆ S := by
          intro z hz
          rcases Finset.mem_add.mp hz with ⟨x, hx, b, hb, rfl⟩
          by_contra hnotS
          have hT : x + b ∈ T := Finset.mem_compl.mpr hnotS
          have hnb : -b ∈ -B1s := Finset.mem_neg.mpr ⟨b, hb, rfl⟩
          have : x ∈ T + (-B1s) := Finset.mem_add.mpr ⟨x + b, hT, -b, hnb, by abel⟩
          exact (Finset.mem_compl.mp hx) this
        have hle := hmax ((T + (-B1s))ᶜ, B1s, A2s, B2s) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hA1sub.trans hsub, hB1sub, hA2sub, hB2sub, hadd, hS2sub⟩)
        dsimp only at hle
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      have hB1s_eq : B1s = (T + (-A1s))ᶜ := by
        have hsub : B1s ⊆ (T + (-A1s))ᶜ := by
          intro y hy
          rw [Finset.mem_compl]
          intro hmem'
          rcases Finset.mem_add.mp hmem' with ⟨t, ht, na, hna, hty⟩
          rcases Finset.mem_neg.mp hna with ⟨a, ha, rfl⟩
          have : a + y ∈ S := hS1sub (Finset.mem_add.mpr ⟨a, ha, y, hy, rfl⟩)
          have ht_eq : a + y = t := by rw [← hty]; abel
          rw [ht_eq] at this
          exact (Finset.mem_compl.mp ht) this
        have hadd : A1s + (T + (-A1s))ᶜ ⊆ S := by
          intro z hz
          rcases Finset.mem_add.mp hz with ⟨a, ha, y, hy, rfl⟩
          by_contra hnotS
          have hT : a + y ∈ T := Finset.mem_compl.mpr hnotS
          have hna : -a ∈ -A1s := Finset.mem_neg.mpr ⟨a, ha, rfl⟩
          have : y ∈ T + (-A1s) := Finset.mem_add.mpr ⟨a + y, hT, -a, hna, by abel⟩
          exact (Finset.mem_compl.mp hy) this
        have hle := hmax (A1s, (T + (-A1s))ᶜ, A2s, B2s) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hA1sub, hB1sub.trans hsub, hA2sub, hB2sub, hadd, hS2sub⟩)
        dsimp only at hle
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      have hA2s_eq : A2s = (T + (-B2s))ᶜ := by
        have hsub : A2s ⊆ (T + (-B2s))ᶜ := by
          intro x hx
          rw [Finset.mem_compl]
          intro hmem'
          rcases Finset.mem_add.mp hmem' with ⟨t, ht, nb, hnb, htx⟩
          rcases Finset.mem_neg.mp hnb with ⟨b, hb, rfl⟩
          have : x + b ∈ S := hS2sub (Finset.mem_add.mpr ⟨x, hx, b, hb, rfl⟩)
          have ht_eq : x + b = t := by rw [← htx]; abel
          rw [ht_eq] at this
          exact (Finset.mem_compl.mp ht) this
        have hadd : (T + (-B2s))ᶜ + B2s ⊆ S := by
          intro z hz
          rcases Finset.mem_add.mp hz with ⟨x, hx, b, hb, rfl⟩
          by_contra hnotS
          have hT : x + b ∈ T := Finset.mem_compl.mpr hnotS
          have hnb : -b ∈ -B2s := Finset.mem_neg.mpr ⟨b, hb, rfl⟩
          have : x ∈ T + (-B2s) := Finset.mem_add.mpr ⟨x + b, hT, -b, hnb, by abel⟩
          exact (Finset.mem_compl.mp hx) this
        have hle := hmax (A1s, B1s, (T + (-B2s))ᶜ, B2s) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hA1sub, hB1sub, hA2sub.trans hsub, hB2sub, hS1sub, hadd⟩)
        dsimp only at hle
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      have hB2s_eq : B2s = (T + (-A2s))ᶜ := by
        have hsub : B2s ⊆ (T + (-A2s))ᶜ := by
          intro y hy
          rw [Finset.mem_compl]
          intro hmem'
          rcases Finset.mem_add.mp hmem' with ⟨t, ht, na, hna, hty⟩
          rcases Finset.mem_neg.mp hna with ⟨a, ha, rfl⟩
          have : a + y ∈ S := hS2sub (Finset.mem_add.mpr ⟨a, ha, y, hy, rfl⟩)
          have ht_eq : a + y = t := by rw [← hty]; abel
          rw [ht_eq] at this
          exact (Finset.mem_compl.mp ht) this
        have hadd : A2s + (T + (-A2s))ᶜ ⊆ S := by
          intro z hz
          rcases Finset.mem_add.mp hz with ⟨a, ha, y, hy, rfl⟩
          by_contra hnotS
          have hT : a + y ∈ T := Finset.mem_compl.mpr hnotS
          have hna : -a ∈ -A2s := Finset.mem_neg.mpr ⟨a, ha, rfl⟩
          have : y ∈ T + (-A2s) := Finset.mem_add.mpr ⟨a + y, hT, -a, hna, by abel⟩
          exact (Finset.mem_compl.mp hy) this
        have hle := hmax (A1s, B1s, A2s, (T + (-A2s))ᶜ) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hA1sub, hB1sub, hA2sub, hB2sub.trans hsub, hS1sub, hadd⟩)
        dsimp only at hle
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      set K1 := addStab (T + (-B1s))
      set K2 := addStab (T + (-B2s))
      have hK1_A1 : K1 = addStab A1s := by rw [hA1s_eq, addStab_compl]
      have hK2_A2 : K2 = addStab A2s := by rw [hA2s_eq, addStab_compl]
      have hK1_B1 : K1 ≤ addStab B1s := by
        intro g hg
        rw [hB1s_eq, addStab_compl]
        apply mem_addStab_of_subset
        intro x hx
        rcases Finset.mem_add.mp hx with ⟨t, ht, na, hna, rfl⟩
        rcases Finset.mem_neg.mp hna with ⟨a, ha, rfl⟩
        have hga : (-g) + a ∈ A1s := ((hK1_A1 ▸ K1.neg_mem hg) a).mp ha
        have hna' : g + (-a) ∈ -A1s := Finset.mem_neg.mpr ⟨(-g) + a, hga, by abel⟩
        have : g + (t + (-a)) = t + (g + (-a)) := by abel
        rw [this]
        exact Finset.mem_add.mpr ⟨t, ht, g + (-a), hna', rfl⟩
      have hK2_B2 : K2 ≤ addStab B2s := by
        intro g hg
        rw [hB2s_eq, addStab_compl]
        apply mem_addStab_of_subset
        intro x hx
        rcases Finset.mem_add.mp hx with ⟨t, ht, na, hna, rfl⟩
        rcases Finset.mem_neg.mp hna with ⟨a, ha, rfl⟩
        have hga : (-g) + a ∈ A2s := ((hK2_A2 ▸ K2.neg_mem hg) a).mp ha
        have hna' : g + (-a) ∈ -A2s := Finset.mem_neg.mpr ⟨(-g) + a, hga, by abel⟩
        have : g + (t + (-a)) = t + (g + (-a)) := by abel
        rw [this]
        exact Finset.mem_add.mpr ⟨t, ht, g + (-a), hna', rfl⟩
      have hK12_bot : K1 ⊓ K2 = ⊥ := by
        rw [eq_bot_iff, ← hS_stab, ← hSeq]
        intro g ⟨hg1, hg2⟩
        apply mem_addStab_of_subset
        intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ ((addStab_subset_add A1s B1s (hK1_A1 ▸ hg1) x).mp hx)
        · exact Finset.mem_union_right _ ((addStab_subset_add A2s B2s (hK2_A2 ▸ hg2) x).mp hx)
      set X := (A1s ∪ B2s)ᶜ
      set Y := (A2s ∪ B1s)ᶜ
      have hsub1 : T + (-B1s) ⊆ B2s ∪ X := by
        intro x hx
        have hnotA1 : x ∉ A1s := by rw [hA1s_eq, Finset.mem_compl]; exact not_not.mpr hx
        by_cases hB : x ∈ B2s
        · exact Finset.mem_union_left _ hB
        · exact Finset.mem_union_right _ (Finset.mem_compl.mpr (by simp [hnotA1, hB]))
      have hsub2 : T + (-B2s) ⊆ B1s ∪ Y := by
        intro x hx
        have hnotA2 : x ∉ A2s := by rw [hA2s_eq, Finset.mem_compl]; exact not_not.mpr hx
        by_cases hB : x ∈ B1s
        · exact Finset.mem_union_left _ hB
        · exact Finset.mem_union_right _ (Finset.mem_compl.mpr (by simp [hnotA2, hB]))
      have hcard1 : (T + (-B1s)).card ≤ B2s.card + X.card :=
        (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
      have hcard2 : (T + (-B2s)).card ≤ B1s.card + Y.card :=
        (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
      have hKn1 := hkneser T (-B1s) hT_ne hB1s_ne.neg
      have hKn2 := hkneser T (-B2s) hT_ne hB2s_ne.neg
      have hB1_stab : (-B1s + subFin K1).card = B1s.card := by
        have hnegK1 : K1 ≤ addStab (-B1s) := by
          intro g hg
          apply mem_addStab_of_subset
          intro x hx
          rcases Finset.mem_neg.mp hx with ⟨b, hb, rfl⟩
          exact Finset.mem_neg.mpr ⟨(-g) + b, (hK1_B1 (K1.neg_mem hg) b).mp hb, by abel⟩
        rw [add_subFin_eq_self hnegK1, Finset.card_neg]
      have hB2_stab : (-B2s + subFin K2).card = B2s.card := by
        have hnegK2 : K2 ≤ addStab (-B2s) := by
          intro g hg
          apply mem_addStab_of_subset
          intro x hx
          rcases Finset.mem_neg.mp hx with ⟨b, hb, rfl⟩
          exact Finset.mem_neg.mpr ⟨(-g) + b, (hK2_B2 (K2.neg_mem hg) b).mp hb, by abel⟩
        rw [add_subFin_eq_self hnegK2, Finset.card_neg]
      change (T + subFin K1).card + (-B1s + subFin K1).card ≤ (T + -B1s).card + (subFin K1).card at hKn1
      change (T + subFin K2).card + (-B2s + subFin K2).card ≤ (T + -B2s).card + (subFin K2).card at hKn2
      rw [hB1_stab] at hKn1
      rw [hB2_stab] at hKn2
      have hXY_sum : (T + subFin K1).card + (T + subFin K2).card ≤
          X.card + Y.card + (subFin K1).card + (subFin K2).card := by omega
      set a := (T.image (QuotientAddGroup.mk' K1)).card
      set b := (T.image (QuotientAddGroup.mk' K2)).card
      have hTK1 : (T + subFin K1).card = a * (subFin K1).card :=
        card_add_subFin_eq_card_image_quot K1 T
      have hTK2 : (T + subFin K2).card = b * (subFin K2).card :=
        card_add_subFin_eq_card_image_quot K2 T
      have ha1 : 1 ≤ a := Finset.card_pos.mpr (hT_ne.image _)
      have hb1 : 1 ≤ b := Finset.card_pos.mpr (hT_ne.image _)
      have hK1_pos : 1 ≤ (subFin K1).card := card_subFin_pos K1
      have hK2_pos : 1 ≤ (subFin K2).card := card_subFin_pos K2
      have hT_le_K1 : T.card ≤ a * (subFin K1).card := by
        rw [← hTK1]; exact card_le_card_add_subFin T K1
      have hT_le_K2 : T.card ≤ b * (subFin K2).card := by
        rw [← hTK2]; exact card_le_card_add_subFin T K2
      have hXY_ge : T.card - 1 ≤ X.card + Y.card := by
        by_cases hK1_one : (subFin K1).card = 1
        · have hT_eq : (T + subFin K1).card = T.card := by
            rw [(card_subFin_eq_one_iff K1).mp hK1_one, subFin_bot]; simp
          have : (subFin K2).card ≤ (T + subFin K2).card := by
            rw [hTK2]; exact Nat.le_mul_of_pos_left _ hb1
          omega
        · by_cases hK2_one : (subFin K2).card = 1
          · have hT_eq : (T + subFin K2).card = T.card := by
              rw [(card_subFin_eq_one_iff K2).mp hK2_one, subFin_bot]; simp
            have : (subFin K1).card ≤ (T + subFin K1).card := by
              rw [hTK1]; exact Nat.le_mul_of_pos_left _ ha1
            omega
          · by_cases ha_one : a = 1
            · have hinj : Set.InjOn (QuotientAddGroup.mk' K2) (T : Set G) := by
                intro t1 ht1 t2 ht2 hq
                have hdiff2 : -t1 + t2 ∈ K2 := QuotientAddGroup.eq.mp hq
                have hq1 : QuotientAddGroup.mk' K1 t1 = QuotientAddGroup.mk' K1 t2 := by
                  have hcard1' : (T.image (QuotientAddGroup.mk' K1)).card = 1 := ha_one
                  rcases Finset.card_eq_one.mp hcard1' with ⟨c, hc⟩
                  have h1 : QuotientAddGroup.mk' K1 t1 ∈ ({c} : Finset _) := by
                    rw [← hc]; exact Finset.mem_image_of_mem _ ht1
                  have h2 : QuotientAddGroup.mk' K1 t2 ∈ ({c} : Finset _) := by
                    rw [← hc]; exact Finset.mem_image_of_mem _ ht2
                  rw [Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm
                have hdiff1 : -t1 + t2 ∈ K1 := QuotientAddGroup.eq.mp hq1
                have hbot : -t1 + t2 ∈ (⊥ : AddSubgroup G) := by
                  rw [← hK12_bot]; exact ⟨hdiff1, hdiff2⟩
                rw [AddSubgroup.mem_bot] at hbot
                have : t1 = t2 := by
                  calc t1 = t1 + (-t1 + t2) := by rw [hbot, add_zero]
                    _ = t2 := by abel
                exact this
              have hb_ge : T.card ≤ b := by
                rw [show b = (T.image (QuotientAddGroup.mk' K2)).card from rfl,
                  Finset.card_image_of_injOn hinj]
              have hK2_ge2 : 2 ≤ (subFin K2).card := by omega
              have : (T.card - 1) * 2 ≤ (b - 1) * (subFin K2).card :=
                Nat.mul_le_mul (by omega) hK2_ge2
              have : (b - 1) * (subFin K2).card = (T + subFin K2).card - (subFin K2).card := by
                rw [hTK2, Nat.sub_mul, one_mul]
              have : (subFin K1).card ≤ (T + subFin K1).card := by
                rw [hTK1, ha_one, one_mul]
              omega
            · by_cases hb_one : b = 1
              · have hinj : Set.InjOn (QuotientAddGroup.mk' K1) (T : Set G) := by
                  intro t1 ht1 t2 ht2 hq
                  have hdiff1 : -t1 + t2 ∈ K1 := QuotientAddGroup.eq.mp hq
                  have hq2 : QuotientAddGroup.mk' K2 t1 = QuotientAddGroup.mk' K2 t2 := by
                    have hcard2' : (T.image (QuotientAddGroup.mk' K2)).card = 1 := hb_one
                    rcases Finset.card_eq_one.mp hcard2' with ⟨c, hc⟩
                    have h1 : QuotientAddGroup.mk' K2 t1 ∈ ({c} : Finset _) := by
                      rw [← hc]; exact Finset.mem_image_of_mem _ ht1
                    have h2 : QuotientAddGroup.mk' K2 t2 ∈ ({c} : Finset _) := by
                      rw [← hc]; exact Finset.mem_image_of_mem _ ht2
                    rw [Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm
                  have hdiff2 : -t1 + t2 ∈ K2 := QuotientAddGroup.eq.mp hq2
                  have hbot : -t1 + t2 ∈ (⊥ : AddSubgroup G) := by
                    rw [← hK12_bot]; exact ⟨hdiff1, hdiff2⟩
                  rw [AddSubgroup.mem_bot] at hbot
                  have : t1 = t2 := by
                    calc t1 = t1 + (-t1 + t2) := by rw [hbot, add_zero]
                      _ = t2 := by abel
                  exact this
                have ha_ge : T.card ≤ a := by
                  rw [show a = (T.image (QuotientAddGroup.mk' K1)).card from rfl,
                    Finset.card_image_of_injOn hinj]
                have hK1_ge2 : 2 ≤ (subFin K1).card := by omega
                have : (T.card - 1) * 2 ≤ (a - 1) * (subFin K1).card :=
                  Nat.mul_le_mul (by omega) hK1_ge2
                have : (a - 1) * (subFin K1).card = (T + subFin K1).card - (subFin K1).card := by
                  rw [hTK1, Nat.sub_mul, one_mul]
                have : (subFin K2).card ≤ (T + subFin K2).card := by
                  rw [hTK2, hb_one, one_mul]
                omega
              · have ha2 : 2 ≤ a := by omega
                have hb2 : 2 ≤ b := by omega
                have h1 : T.card ≤ 2 * ((T + subFin K1).card - (subFin K1).card) := by
                  have : (T + subFin K1).card - (subFin K1).card = (a - 1) * (subFin K1).card := by
                    rw [hTK1, Nat.sub_mul, one_mul]
                  rw [this]
                  have : a ≤ 2 * (a - 1) := by omega
                  nlinarith
                have h2 : T.card ≤ 2 * ((T + subFin K2).card - (subFin K2).card) := by
                  have : (T + subFin K2).card - (subFin K2).card = (b - 1) * (subFin K2).card := by
                    rw [hTK2, Nat.sub_mul, one_mul]
                  rw [this]
                  have : b ≤ 2 * (b - 1) := by omega
                  nlinarith
                have : (subFin K1).card ≤ (T + subFin K1).card := by
                  rw [hTK1]; exact Nat.le_mul_of_pos_left _ ha1
                have : (subFin K2).card ≤ (T + subFin K2).card := by
                  rw [hTK2]; exact Nat.le_mul_of_pos_left _ hb1
                omega
      have hU1_le : (A1 ∪ B2).card ≤ (A1s ∪ B2s).card :=
        Finset.card_le_card (Finset.union_subset_union hA1sub hB2sub)
      have hU2_le : (A2 ∪ B1).card ≤ (A2s ∪ B1s).card :=
        Finset.card_le_card (Finset.union_subset_union hA2sub hB1sub)
      have hX_c : (A1s ∪ B2s).card + X.card = Fintype.card G := by
        rw [show X = (A1s ∪ B2s)ᶜ from rfl, Finset.card_compl]
        have := Finset.card_le_univ (A1s ∪ B2s); omega
      have hY_c : (A2s ∪ B1s).card + Y.card = Fintype.card G := by
        rw [show Y = (A2s ∪ B1s)ᶜ from rfl, Finset.card_compl]
        have := Finset.card_le_univ (A2s ∪ B1s); omega
      have hT_c : S.card + T.card = Fintype.card G := by
        rw [show T = Sᶜ from rfl, Finset.card_compl]
        have := Finset.card_le_univ S; omega
      have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr hT_ne
      omega

private lemma kneser_aux.{u} :
    ∀ gcard : ℕ, ∀ (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G],
      Fintype.card G = gcard →
      ∀ s : ℕ, ∀ A B : Finset G, A.Nonempty → B.Nonempty → (A + B).card + A.card = s →
        (A + subFin (addStab (A + B))).card + (B + subFin (addStab (A + B))).card ≤
          (A + B).card + (subFin (addStab (A + B))).card := by
  intro gcard
  induction gcard using Nat.strong_induction_on with
  | h gcard ihG =>
    intro G _ _ _ hGcard s
    induction s using Nat.strong_induction_on with
    | h s ihS =>
      intro A B hA hB hs
      classical
      set K := addStab (A + B)
      by_cases hKbot : K = ⊥
      · rw [hKbot, subFin_bot, Finset.card_singleton]
        have hA0 : (A + {0}).card = A.card := by simp
        have hB0 : (B + {0}).card = B.card := by simp
        rw [hA0, hB0]
        by_cases hA1 : A.card = 1
        · rcases Finset.card_eq_one.mp hA1 with ⟨a, rfl⟩
          have : ({a} + B).card = B.card := by
            rw [Finset.singleton_add, Finset.card_vadd_finset]
          omega
        · have hAge2 : 2 ≤ A.card := by have := Finset.card_pos.mpr hA; omega
          rcases Finset.one_lt_card.mp (by omega : 1 < A.card) with ⟨a1, ha1, a2, ha2, ha12⟩
          have hStabB : addStab B = ⊥ := by
            rw [eq_bot_iff, ← hKbot]
            have := addStab_subset_add B A
            rwa [add_comm] at this
          have hnot : a1 - a2 ∉ addStab B := by
            rw [hStabB, AddSubgroup.mem_bot]; exact sub_ne_zero.mpr ha12
          have hex_b : ∃ b1 ∈ B, (a1 - a2) + b1 ∉ B := by
            by_contra hall
            push Not at hall
            exact hnot (mem_addStab_of_subset hall)
          rcases hex_b with ⟨b1, hb1, hb1_out⟩
          let e : G := a2 - b1
          let B' : Finset G := e +ᵥ B
          have hB'_card : B'.card = B.card := Finset.card_vadd_finset e B
          have hAB'_eq : A + B' = e +ᵥ (A + B) := by rw [add_vadd_comm]
          have hAB'_card : (A + B').card = (A + B).card := by
            rw [hAB'_eq, Finset.card_vadd_finset]
          have hAB'_stab : addStab (A + B') = ⊥ := by
            rw [← hKbot]
            ext g
            simp only [mem_addStab_iff, hAB'_eq, mem_vadd_add]
            constructor
            · intro hg x
              have hiff := hg (e + x)
              constructor
              · intro hx
                have h1 : ∃ y ∈ A + B, e + y = g + (e + x) := hiff.mp ⟨x, hx, rfl⟩
                rcases h1 with ⟨y, hy, hyx⟩
                have : y = g + x := add_left_cancel (by rw [hyx]; abel)
                rwa [← this]
              · intro hgx
                have h1 : ∃ y ∈ A + B, e + y = e + x := hiff.mpr ⟨g + x, hgx, by abel⟩
                rcases h1 with ⟨y, hy, hyx⟩
                have : y = x := add_left_cancel hyx
                rwa [← this]
            · intro hg x
              constructor
              · rintro ⟨y, hy, rfl⟩
                exact ⟨g + y, (hg y).mp hy, by abel⟩
              · rintro ⟨y, hy, hyx⟩
                have hgx : -e + x ∈ A + B := by
                  have h1 : g + (-e + x) = y := by
                    calc g + (-e + x) = -e + (g + x) := by abel
                      _ = -e + (e + y) := by rw [← hyx]
                      _ = y := by abel
                  exact (hg (-e + x)).mpr (h1 ▸ hy)
                exact ⟨-e + x, hgx, by abel⟩
          have hI_ne : (A ∩ B').Nonempty :=
            ⟨a2, Finset.mem_inter.mpr ⟨ha2, mem_vadd_add.mpr ⟨b1, hb1, by dsimp [e]; abel⟩⟩⟩
          have hI_lt : (A ∩ B').card < A.card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.inter_subset_left, fun heq => ?_⟩
            have ha1B' : a1 ∈ B' := by
              have : a1 ∈ A ∩ B' := by rw [heq]; exact ha1
              exact (Finset.mem_inter.mp this).2
            rcases mem_vadd_add.mp ha1B' with ⟨b2, hb2, hb2eq⟩
            have : (a1 - a2) + b1 = b2 := by
              dsimp [e] at hb2eq
              calc (a1 - a2) + b1 = (a2 - b1 + b2 - a2) + b1 := by rw [hb2eq]
                _ = b2 := by abel
            rw [this] at hb1_out
            exact hb1_out hb2
          have hU_ne : (A ∪ B').Nonempty := hA.mono Finset.subset_union_left
          let IsConv : Finset G → Prop := fun C =>
            C.Nonempty ∧ C ⊆ A + B' ∧
            (A ∩ B').card + ((A ∪ B') + subFin (addStab C)).card ≤
              C.card + (subFin (addStab C)).card
          have hC0_sub : (A ∩ B') + (A ∪ B') ⊆ A + B' := by
            intro x hx
            rcases Finset.mem_add.mp hx with ⟨u, hu, v, hv, rfl⟩
            rcases Finset.mem_inter.mp hu with ⟨huA, huB⟩
            rcases Finset.mem_union.mp hv with hvA | hvB
            · exact Finset.mem_add.mpr ⟨v, hvA, u, huB, add_comm v u⟩
            · exact Finset.mem_add.mpr ⟨u, huA, v, hvB, rfl⟩
          have hC0_conv : IsConv ((A ∩ B') + (A ∪ B')) := by
            refine ⟨hI_ne.add hU_ne, hC0_sub, ?_⟩
            have hlt : ((A ∩ B') + (A ∪ B')).card + (A ∩ B').card < s := by
              have := Finset.card_le_card hC0_sub
              omega
            have hIH0 := ihS _ hlt (A ∩ B') (A ∪ B') hI_ne hU_ne rfl
            have hleI := card_le_card_add_subFin (A ∩ B') (addStab ((A ∩ B') + (A ∪ B')))
            omega
          let Cs := Finset.univ.filter IsConv
          have hCs_ne : Cs.Nonempty := ⟨(A ∩ B') + (A ∪ B'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC0_conv⟩⟩
          obtain ⟨C, hCmem, hCmin⟩ := Finset.exists_min_image Cs (fun C => (subFin (addStab C)).card) hCs_ne
          obtain ⟨hCne, hCsub, hCineq⟩ := (Finset.mem_filter.mp hCmem).2
          set H := addStab C
          by_cases hHbot : H = ⊥
          · have h1 : (subFin H).card = 1 := by rw [hHbot, subFin_bot, Finset.card_singleton]
            have h2 : ((A ∪ B') + subFin H).card = (A ∪ B').card := by
              rw [hHbot, subFin_bot]; simp
            have h3 : (A ∩ B').card + (A ∪ B').card = A.card + B'.card := by
              rw [add_comm]; exact Finset.card_union_add_card_inter A B'
            have h4 : C.card ≤ (A + B').card := Finset.card_le_card hCsub
            omega
          · exfalso
            have hH_gt1 : 1 < (subFin H).card := by
              have hpos := card_subFin_pos H
              have hne1 : (subFin H).card ≠ 1 := fun h => hHbot ((card_subFin_eq_one_iff H).mp h)
              omega
            have hex_out : ∃ a ∈ A, ∃ b ∈ B', ¬ (a + b) +ᵥ subFin H ⊆ A + B' := by
              by_contra hall
              push Not at hall
              have hH_stab_AB : H ≤ addStab (A + B') := by
                intro h hh
                apply mem_addStab_of_subset
                intro x hx
                rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
                have hsub := hall a ha b hb
                have hmem' : h + (a + b) ∈ (a + b) +ᵥ subFin H :=
                  mem_vadd_add.mpr ⟨h, mem_subFin.mpr hh, add_comm _ _⟩
                exact hsub hmem'
              rw [hAB'_stab, le_bot_iff] at hH_stab_AB
              exact hHbot hH_stab_AB
            rcases hex_out with ⟨a0, ha0, b0, hb0, hnotSub⟩
            have hdisj_C : Disjoint C ((a0 + b0) +ᵥ subFin H) := by
              rw [Finset.disjoint_left]
              intro x hxC hxH
              rcases mem_vadd_add.mp hxH with ⟨h, hh, rfl⟩
              apply hnotSub
              intro y hy
              rcases mem_vadd_add.mp hy with ⟨h', hh', rfl⟩
              have hdiff : h' - h ∈ H := H.sub_mem (mem_subFin.mp hh') (mem_subFin.mp hh)
              have hyC : (h' - h) + ((a0 + b0) + h) ∈ C := (hdiff _).mp hxC
              have heq : (h' - h) + ((a0 + b0) + h) = (a0 + b0) + h' := by abel
              rw [heq] at hyC
              exact hCsub hyC
            have hH_lt_G : (subFin H).card < gcard := by
              have hC_ge : (subFin H).card ≤ C.card := by
                rcases hCne with ⟨c0, hc0⟩
                have hsub : c0 +ᵥ subFin H ⊆ C := by
                  intro y hy
                  rcases mem_vadd_add.mp hy with ⟨h, hh, rfl⟩
                  rw [add_comm]; exact (mem_subFin.mp hh c0).mp hc0
                calc (subFin H).card = (c0 +ᵥ subFin H).card := (Finset.card_vadd_finset _ _).symm
                  _ ≤ C.card := Finset.card_le_card hsub
              have hsum : C.card + ((a0 + b0) +ᵥ subFin H).card ≤ Fintype.card G := by
                rw [← Finset.card_union_of_disjoint hdisj_C]
                exact Finset.card_le_univ _
              rw [Finset.card_vadd_finset] at hsum
              omega
            let A1 : Finset G := A ∩ (a0 +ᵥ subFin H)
            let B1 : Finset G := B' ∩ (b0 +ᵥ subFin H)
            let A2 : Finset G := A ∩ (b0 +ᵥ subFin H)
            let B2 : Finset G := B' ∩ (a0 +ᵥ subFin H)
            have ha0_A1 : a0 ∈ A1 := Finset.mem_inter.mpr
              ⟨ha0, mem_vadd_add.mpr ⟨0, mem_subFin.mpr H.zero_mem, add_zero a0⟩⟩
            have hb0_B1 : b0 ∈ B1 := Finset.mem_inter.mpr
              ⟨hb0, mem_vadd_add.mpr ⟨0, mem_subFin.mpr H.zero_mem, add_zero b0⟩⟩
            have hA1_ne : A1.Nonempty := ⟨a0, ha0_A1⟩
            have hB1_ne : B1.Nonempty := ⟨b0, hb0_B1⟩
            let S : Finset G := (A1 + B1) ∪ (A2 + B2)
            have hS_ne : S.Nonempty := (hA1_ne.add hB1_ne).mono Finset.subset_union_left
            have hS_sub_AB : S ⊆ A + B' := Finset.union_subset
              (Finset.add_subset_add Finset.inter_subset_left Finset.inter_subset_left)
              (Finset.add_subset_add Finset.inter_subset_left Finset.inter_subset_left)
            have hS_sub_coset : S ⊆ (a0 + b0) +ᵥ subFin H := by
              intro z hz
              rcases Finset.mem_union.mp hz with hz | hz <;>
                rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
              · rcases mem_vadd_add.mp (Finset.mem_inter.mp hx).2 with ⟨h1, hh1, rfl⟩
                rcases mem_vadd_add.mp (Finset.mem_inter.mp hy).2 with ⟨h2, hh2, rfl⟩
                exact mem_vadd_add.mpr
                  ⟨h1 + h2, mem_subFin.mpr (H.add_mem (mem_subFin.mp hh1) (mem_subFin.mp hh2)), by abel⟩
              · rcases mem_vadd_add.mp (Finset.mem_inter.mp hx).2 with ⟨h1, hh1, rfl⟩
                rcases mem_vadd_add.mp (Finset.mem_inter.mp hy).2 with ⟨h2, hh2, rfl⟩
                exact mem_vadd_add.mpr
                  ⟨h1 + h2, mem_subFin.mpr (H.add_mem (mem_subFin.mp hh1) (mem_subFin.mp hh2)), by abel⟩
            have hS_ssub : S ⊂ (a0 + b0) +ᵥ subFin H := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨hS_sub_coset, fun heq => hnotSub (heq ▸ hS_sub_AB)⟩
            have hdisj_CS : Disjoint C S := Disjoint.mono_right hS_sub_coset hdisj_C
            set Hs := addStab S
            have hHs_le_H : Hs ≤ H := by
              intro g hg
              have h1 : g + (a0 + b0) ∈ S := (hg (a0 + b0)).mp
                (Finset.mem_union_left _ (Finset.mem_add.mpr ⟨a0, ha0_A1, b0, hb0_B1, rfl⟩))
              rcases mem_vadd_add.mp (hS_sub_coset h1) with ⟨h, hh, hgh⟩
              have : g = h := by
                have : (a0 + b0) + g = (a0 + b0) + h := by rw [add_comm, hgh]
                exact add_left_cancel this
              rw [this]; exact mem_subFin.mp hh
            have hHs_lt_H : Hs < H := by
              refine lt_of_le_of_ne hHs_le_H (fun heq => ?_)
              have hsub : (a0 + b0) +ᵥ subFin H ⊆ S := by
                intro y hy
                rcases mem_vadd_add.mp hy with ⟨h, hh, rfl⟩
                have hmem0 : a0 + b0 ∈ S := Finset.mem_union_left _ (Finset.mem_add.mpr
                  ⟨a0, ha0_A1, b0, hb0_B1, rfl⟩)
                have hhHs : h ∈ Hs := heq.symm ▸ mem_subFin.mp hh
                rw [add_comm]; exact (hhHs (a0 + b0)).mp hmem0
              exact hS_ssub.ne (Subset.antisymm hS_sub_coset hsub)
            let Cnew := C ∪ S
            have hStab_Cnew : addStab Cnew = Hs := by
              apply le_antisymm
              · intro g hg
                have hslice : g +ᵥ S = Cnew ∩ ((g + (a0 + b0)) +ᵥ subFin H) := by
                  ext y
                  simp only [mem_vadd_add, Finset.mem_inter, mem_subFin]
                  constructor
                  · rintro ⟨x, hx, rfl⟩
                    refine ⟨(hg x).mp (Finset.mem_union_right _ hx), ?_⟩
                    rcases mem_vadd_add.mp (hS_sub_coset hx) with ⟨h, hh, rfl⟩
                    exact ⟨h, mem_subFin.mp hh, by abel⟩
                  · rintro ⟨hyCnew, ⟨h, hh, rfl⟩⟩
                    have hpre : (a0 + b0) + h ∈ Cnew := by
                      have : g + ((a0 + b0) + h) = g + (a0 + b0) + h := by abel
                      exact (hg _).mpr (this.symm ▸ hyCnew)
                    have hnotC : (a0 + b0) + h ∉ C := fun hc =>
                      Finset.disjoint_left.mp hdisj_C hc
                        (mem_vadd_add.mpr ⟨h, mem_subFin.mpr hh, rfl⟩)
                    have hSmem : (a0 + b0) + h ∈ S := by
                      rcases Finset.mem_union.mp hpre with hc | hs'
                      · exact absurd hc hnotC
                      · exact hs'
                    exact ⟨(a0 + b0) + h, hSmem, by abel⟩
                have hgH : g ∈ H := by
                  by_contra hnotH
                  have hdisj_S : Disjoint S ((g + (a0 + b0)) +ᵥ subFin H) := by
                    rw [Finset.disjoint_left]
                    intro y hyS hyG
                    rcases mem_vadd_add.mp (hS_sub_coset hyS) with ⟨h1, hh1, rfl⟩
                    rcases mem_vadd_add.mp hyG with ⟨h2, hh2, hyEq⟩
                    have : g = h1 - h2 := by
                      have : (a0 + b0) + h1 = g + (a0 + b0) + h2 := hyEq.symm
                      calc g = (g + (a0 + b0) + h2) - (a0 + b0) - h2 := by abel
                        _ = ((a0 + b0) + h1) - (a0 + b0) - h2 := by rw [← this]
                        _ = h1 - h2 := by abel
                    rw [this] at hnotH
                    exact hnotH (H.sub_mem (mem_subFin.mp hh1) (mem_subFin.mp hh2))
                  have hinter_eq : Cnew ∩ ((g + (a0 + b0)) +ᵥ subFin H) =
                      C ∩ ((g + (a0 + b0)) +ᵥ subFin H) := by
                    ext y; simp only [Cnew, Finset.mem_inter, Finset.mem_union]
                    constructor
                    · rintro ⟨hC | hS', hyG⟩
                      · exact ⟨hC, hyG⟩
                      · exact absurd hyG (Finset.disjoint_left.mp hdisj_S hS')
                    · rintro ⟨hC, hyG⟩; exact ⟨Or.inl hC, hyG⟩
                  have hC_hit : (C ∩ ((g + (a0 + b0)) +ᵥ subFin H)).Nonempty := by
                    rw [← hinter_eq, ← hslice]; exact hS_ne.vadd_finset
                  rcases hC_hit with ⟨y0, hy0⟩
                  rcases Finset.mem_inter.mp hy0 with ⟨hy0C, hy0G⟩
                  rcases mem_vadd_add.mp hy0G with ⟨h0, hh0, rfl⟩
                  have hfull : (g + (a0 + b0)) +ᵥ subFin H ⊆ C := by
                    intro z hz
                    rcases mem_vadd_add.mp hz with ⟨h', hh', rfl⟩
                    have hdiff : h' - h0 ∈ H := H.sub_mem (mem_subFin.mp hh') (mem_subFin.mp hh0)
                    have hzC := (hdiff _).mp hy0C
                    have heq : (h' - h0) + (g + (a0 + b0) + h0) = g + (a0 + b0) + h' := by abel
                    rwa [heq] at hzC
                  have hcard_eq : (g +ᵥ S).card = ((g + (a0 + b0)) +ᵥ subFin H).card := by
                    rw [hslice, hinter_eq, Finset.inter_eq_right.mpr hfull]
                  rw [Finset.card_vadd_finset, Finset.card_vadd_finset] at hcard_eq
                  have hlt := Finset.card_lt_card hS_ssub
                  rw [Finset.card_vadd_finset] at hlt
                  omega
                have hcoset_eq : (g + (a0 + b0)) +ᵥ subFin H = (a0 + b0) +ᵥ subFin H := by
                  ext y
                  simp only [mem_vadd_add, mem_subFin]
                  constructor
                  · rintro ⟨h, hh, rfl⟩
                    exact ⟨g + h, H.add_mem hgH hh, by abel⟩
                  · rintro ⟨h, hh, rfl⟩
                    exact ⟨h - g, H.sub_mem hh hgH, by abel⟩
                rw [hcoset_eq] at hslice
                have hsubS : Cnew ∩ ((a0 + b0) +ᵥ subFin H) = S := by
                  ext y; simp only [Cnew, Finset.mem_inter, Finset.mem_union]
                  constructor
                  · rintro ⟨hC | hS', hyH⟩
                    · exact absurd hyH (Finset.disjoint_left.mp hdisj_C hC)
                    · exact hS'
                  · intro hS'; exact ⟨Or.inr hS', hS_sub_coset hS'⟩
                rw [hsubS] at hslice
                apply mem_addStab_of_subset
                intro x hx
                rw [← hslice]
                exact mem_vadd_add.mpr ⟨x, hx, rfl⟩
              · intro g hg
                apply mem_addStab_of_subset
                intro x hx
                rcases Finset.mem_union.mp hx with hxC | hxS
                · exact Finset.mem_union_left _ ((hHs_le_H hg x).mp hxC)
                · exact Finset.mem_union_right _ ((hg x).mp hxS)
            -- Now prove Cnew is a convergent!
            have hconv_step :
                ((A ∪ B') + subFin Hs).card + (subFin H).card ≤
                  ((A ∪ B') + subFin H).card + S.card + (subFin Hs).card := by
              have hHs_sub_H : subFin Hs ⊆ subFin H :=
                fun _ hx => mem_subFin.mpr (hHs_le_H (mem_subFin.mp hx))
              have hUHs_sub_UH : (A ∪ B') + subFin Hs ⊆ (A ∪ B') + subFin H :=
                Finset.add_subset_add Subset.rfl hHs_sub_H
              by_cases hsame : a0 - b0 ∈ H
              · have hcos_eq : a0 +ᵥ subFin H = b0 +ᵥ subFin H := by
                  ext y; simp only [mem_vadd_add, mem_subFin]
                  constructor
                  · rintro ⟨h, hh, rfl⟩
                    exact ⟨(a0 - b0) + h, H.add_mem hsame hh, by abel⟩
                  · rintro ⟨h, hh, rfl⟩
                    exact ⟨h - (a0 - b0), H.sub_mem hh hsame, by abel⟩
                have hA2_eq : A2 = A1 := by simp [A1, A2, hcos_eq]
                have hB2_eq : B2 = B1 := by simp [B1, B2, hcos_eq]
                have hS_eq : S = A1 + B1 := by simp [S, hA2_eq, hB2_eq]
                have hS_lt : (A1 + B1).card + A1.card < s := by
                  have h1 : (A1 + B1).card < (A + B').card := by
                    have hsub : C ∪ (A1 + B1) ⊆ A + B' :=
                      Finset.union_subset hCsub (hS_eq ▸ hS_sub_AB)
                    have hd : Disjoint C (A1 + B1) := hS_eq ▸ hdisj_CS
                    have hc := Finset.card_le_card hsub
                    rw [Finset.card_union_of_disjoint hd] at hc
                    have hCpos : 1 ≤ C.card := Finset.card_pos.mpr hCne
                    omega
                  have h2 : A1.card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
                  omega
                have hIH1 := ihS _ hS_lt A1 B1 hA1_ne hB1_ne rfl
                rw [← hS_eq] at hIH1
                have hcos_sub_UH : a0 +ᵥ subFin H ⊆ (A ∪ B') + subFin H := by
                  intro y hy
                  rcases mem_vadd_add.mp hy with ⟨h, hh, rfl⟩
                  exact Finset.mem_add.mpr ⟨a0, Finset.mem_union_left _ ha0, h, hh, rfl⟩
                have hinter : ((A ∪ B') + subFin Hs) ∩ (a0 +ᵥ subFin H) = (A1 ∪ B1) + subFin Hs := by
                  ext y
                  simp only [Finset.mem_inter, Finset.mem_add, mem_vadd_add,
                    Finset.mem_union, mem_subFin]
                  constructor
                  · rintro ⟨⟨x, hx, hs', hhs', rfl⟩, ⟨h, hh, hxy⟩⟩
                    have hxH : x ∈ a0 +ᵥ subFin H := by
                      refine mem_vadd_add.mpr ⟨h - hs',
                        mem_subFin.mpr (H.sub_mem hh (hHs_le_H hhs')), ?_⟩
                      have : a0 + h = x + hs' := hxy
                      calc a0 + (h - hs') = (a0 + h) - hs' := by abel
                        _ = (x + hs') - hs' := by rw [this]
                        _ = x := by abel
                    refine ⟨x, ?_, hs', hhs', rfl⟩
                    rcases hx with hxA | hxB
                    · exact Or.inl (Finset.mem_inter.mpr ⟨hxA, hxH⟩)
                    · exact Or.inr (Finset.mem_inter.mpr ⟨hxB, hcos_eq ▸ hxH⟩)
                  · rintro ⟨x, hxA1 | hxB1, hs', hhs', rfl⟩
                    · rcases Finset.mem_inter.mp hxA1 with ⟨hxA, hxH⟩
                      rcases mem_vadd_add.mp hxH with ⟨h, hh, rfl⟩
                      exact ⟨⟨a0 + h, Or.inl hxA, hs', hhs', rfl⟩,
                        ⟨h + hs', H.add_mem (mem_subFin.mp hh) (hHs_le_H hhs'), by abel⟩⟩
                    · rcases Finset.mem_inter.mp hxB1 with ⟨hxB, hxH⟩
                      rw [← hcos_eq] at hxH
                      rcases mem_vadd_add.mp hxH with ⟨h, hh, rfl⟩
                      exact ⟨⟨a0 + h, Or.inr hxB, hs', hhs', rfl⟩,
                        ⟨h + hs', H.add_mem (mem_subFin.mp hh) (hHs_le_H hhs'), by abel⟩⟩
                have hdiff_ge : (subFin H).card - ((A1 ∪ B1) + subFin Hs).card ≤
                    ((A ∪ B') + subFin H).card - ((A ∪ B') + subFin Hs).card := by
                  have hsub : (a0 +ᵥ subFin H) \ ((A ∪ B') + subFin Hs) ⊆
                      ((A ∪ B') + subFin H) \ ((A ∪ B') + subFin Hs) :=
                    Finset.sdiff_subset_sdiff hcos_sub_UH Subset.rfl
                  have hc := Finset.card_le_card hsub
                  have h1 := Finset.card_sdiff_add_card_inter (a0 +ᵥ subFin H) ((A ∪ B') + subFin Hs)
                  rw [Finset.inter_comm, hinter, Finset.card_vadd_finset] at h1
                  rw [Finset.card_sdiff_of_subset hUHs_sub_UH] at hc
                  omega
                have hunion_le : ((A1 ∪ B1) + subFin Hs).card ≤
                    (A1 + subFin Hs).card + (B1 + subFin Hs).card := by
                  rw [Finset.union_add]
                  exact Finset.card_union_le _ _
                have hcard_le : ((A ∪ B') + subFin Hs).card ≤ ((A ∪ B') + subFin H).card :=
                  Finset.card_le_card hUHs_sub_UH
                have hcos_le : ((A1 ∪ B1) + subFin Hs).card ≤ (subFin H).card := by
                  rw [← hinter, ← Finset.card_vadd_finset a0 (subFin H)]
                  exact Finset.card_le_card Finset.inter_subset_right
                change (A1 + subFin Hs).card + (B1 + subFin Hs).card ≤ S.card + (subFin Hs).card at hIH1
                omega
              · -- Subcase a0 + H ≠ b0 + H: use kneser_slice_lemma on H / Hs!
                have hdisj_cos : Disjoint (a0 +ᵥ subFin H) (b0 +ᵥ subFin H) := by
                  rw [Finset.disjoint_left]
                  intro y hy1 hy2
                  rcases mem_vadd_add.mp hy1 with ⟨h1, hh1, rfl⟩
                  rcases mem_vadd_add.mp hy2 with ⟨h2, hh2, hyEq⟩
                  have : a0 - b0 = h2 - h1 := by
                    have : b0 + h2 = a0 + h1 := hyEq
                    calc a0 - b0 = (a0 + h1) - b0 - h1 := by abel
                      _ = (b0 + h2) - b0 - h1 := by rw [← this]
                      _ = h2 - h1 := by abel
                  rw [this] at hsame
                  exact hsame (H.sub_mem (mem_subFin.mp hh2) (mem_subFin.mp hh1))
                have hcos1_sub : a0 +ᵥ subFin H ⊆ (A ∪ B') + subFin H := by
                  intro y hy
                  rcases mem_vadd_add.mp hy with ⟨h, hh, rfl⟩
                  exact Finset.mem_add.mpr ⟨a0, Finset.mem_union_left _ ha0, h, hh, rfl⟩
                have hcos2_sub : b0 +ᵥ subFin H ⊆ (A ∪ B') + subFin H := by
                  intro y hy
                  rcases mem_vadd_add.mp hy with ⟨h, hh, rfl⟩
                  exact Finset.mem_add.mpr ⟨b0, Finset.mem_union_right _ hb0, h, hh, rfl⟩
                have hinter1 : ((A ∪ B') + subFin Hs) ∩ (a0 +ᵥ subFin H) = (A1 ∪ B2) + subFin Hs := by
                  ext y
                  simp only [Finset.mem_inter, Finset.mem_add, mem_vadd_add,
                    Finset.mem_union, mem_subFin]
                  constructor
                  · rintro ⟨⟨x, hx, hs', hhs', rfl⟩, ⟨h, hh, hxy⟩⟩
                    have hxH : x ∈ a0 +ᵥ subFin H := mem_vadd_add.mpr
                      ⟨h - hs', mem_subFin.mpr (H.sub_mem hh (hHs_le_H hhs')), by
                        have : a0 + h = x + hs' := hxy
                        calc a0 + (h - hs') = (a0 + h) - hs' := by abel
                          _ = (x + hs') - hs' := by rw [this]
                          _ = x := by abel⟩
                    refine ⟨x, ?_, hs', hhs', rfl⟩
                    rcases hx with hxA | hxB
                    · exact Or.inl (Finset.mem_inter.mpr ⟨hxA, hxH⟩)
                    · exact Or.inr (Finset.mem_inter.mpr ⟨hxB, hxH⟩)
                  · rintro ⟨x, hxA1 | hxB2, hs', hhs', rfl⟩
                    · rcases Finset.mem_inter.mp hxA1 with ⟨hxA, hxH⟩
                      rcases mem_vadd_add.mp hxH with ⟨h, hh, rfl⟩
                      exact ⟨⟨a0 + h, Or.inl hxA, hs', hhs', rfl⟩,
                        ⟨h + hs', H.add_mem (mem_subFin.mp hh) (hHs_le_H hhs'), by abel⟩⟩
                    · rcases Finset.mem_inter.mp hxB2 with ⟨hxB, hxH⟩
                      rcases mem_vadd_add.mp hxH with ⟨h, hh, rfl⟩
                      exact ⟨⟨a0 + h, Or.inr hxB, hs', hhs', rfl⟩,
                        ⟨h + hs', H.add_mem (mem_subFin.mp hh) (hHs_le_H hhs'), by abel⟩⟩
                have hinter2 : ((A ∪ B') + subFin Hs) ∩ (b0 +ᵥ subFin H) = (A2 ∪ B1) + subFin Hs := by
                  ext y
                  simp only [Finset.mem_inter, Finset.mem_add, mem_vadd_add,
                    Finset.mem_union, mem_subFin]
                  constructor
                  · rintro ⟨⟨x, hx, hs', hhs', rfl⟩, ⟨h, hh, hxy⟩⟩
                    have hxH : x ∈ b0 +ᵥ subFin H := mem_vadd_add.mpr
                      ⟨h - hs', mem_subFin.mpr (H.sub_mem hh (hHs_le_H hhs')), by
                        have : b0 + h = x + hs' := hxy
                        calc b0 + (h - hs') = (b0 + h) - hs' := by abel
                          _ = (x + hs') - hs' := by rw [this]
                          _ = x := by abel⟩
                    refine ⟨x, ?_, hs', hhs', rfl⟩
                    rcases hx with hxA | hxB
                    · exact Or.inl (Finset.mem_inter.mpr ⟨hxA, hxH⟩)
                    · exact Or.inr (Finset.mem_inter.mpr ⟨hxB, hxH⟩)
                  · rintro ⟨x, hxA2 | hxB1, hs', hhs', rfl⟩
                    · rcases Finset.mem_inter.mp hxA2 with ⟨hxA, hxH⟩
                      rcases mem_vadd_add.mp hxH with ⟨h, hh, rfl⟩
                      exact ⟨⟨b0 + h, Or.inl hxA, hs', hhs', rfl⟩,
                        ⟨h + hs', H.add_mem (mem_subFin.mp hh) (hHs_le_H hhs'), by abel⟩⟩
                    · rcases Finset.mem_inter.mp hxB1 with ⟨hxB, hxH⟩
                      rcases mem_vadd_add.mp hxH with ⟨h, hh, rfl⟩
                      exact ⟨⟨b0 + h, Or.inr hxB, hs', hhs', rfl⟩,
                        ⟨h + hs', H.add_mem (mem_subFin.mp hh) (hHs_le_H hhs'), by abel⟩⟩
                have hdiff_ge :
                    ((subFin H).card - ((A1 ∪ B2) + subFin Hs).card) +
                    ((subFin H).card - ((A2 ∪ B1) + subFin Hs).card) ≤
                    ((A ∪ B') + subFin H).card - ((A ∪ B') + subFin Hs).card := by
                  have hsub : ((a0 +ᵥ subFin H) \ ((A ∪ B') + subFin Hs)) ∪
                      ((b0 +ᵥ subFin H) \ ((A ∪ B') + subFin Hs)) ⊆
                      ((A ∪ B') + subFin H) \ ((A ∪ B') + subFin Hs) :=
                    Finset.union_subset
                      (Finset.sdiff_subset_sdiff hcos1_sub Subset.rfl)
                      (Finset.sdiff_subset_sdiff hcos2_sub Subset.rfl)
                  have hd : Disjoint ((a0 +ᵥ subFin H) \ ((A ∪ B') + subFin Hs))
                      ((b0 +ᵥ subFin H) \ ((A ∪ B') + subFin Hs)) :=
                    Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj_cos
                  have hc := Finset.card_le_card hsub
                  rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hUHs_sub_UH] at hc
                  have h1 := Finset.card_sdiff_add_card_inter (a0 +ᵥ subFin H) ((A ∪ B') + subFin Hs)
                  rw [Finset.inter_comm, hinter1, Finset.card_vadd_finset] at h1
                  have h2 := Finset.card_sdiff_add_card_inter (b0 +ᵥ subFin H) ((A ∪ B') + subFin Hs)
                  rw [Finset.inter_comm, hinter2, Finset.card_vadd_finset] at h2
                  omega
                -- Shift A1, B2 by -a0, A2, B1 by -b0, S by -(a0+b0) into H, then quotient by HsH!
                let HsH : AddSubgroup H := Hs.addSubgroupOf H
                let Q := H ⧸ HsH
                have : Fintype H := Fintype.ofFinite H
                have : Fintype Q := Fintype.ofFinite Q
                let πQ : H →+ Q := QuotientAddGroup.mk' HsH
                have hcardH : Fintype.card H = (subFin H).card := by
                  rw [← Finset.card_univ]
                  refine Finset.card_bij (fun x _ => (x : G)) (fun x _ => mem_subFin.mpr x.2)
                    (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, mem_subFin.mp hx⟩, Finset.mem_univ _, rfl⟩)
                have hcardHsH : (subFin HsH).card = (subFin Hs).card := by
                  refine Finset.card_bij (fun x _ => (x : G))
                    (fun x hx => mem_subFin.mpr (AddSubgroup.mem_addSubgroupOf.mp (mem_subFin.mp hx)))
                    (fun _ _ _ _ h => Subtype.ext h)
                    (fun x hx => ⟨⟨x, hHs_le_H (mem_subFin.mp hx)⟩,
                      mem_subFin.mpr (AddSubgroup.mem_addSubgroupOf.mpr (mem_subFin.mp hx)), rfl⟩)
                have hcardQ_mul : Fintype.card Q * (subFin Hs).card = (subFin H).card := by
                  have h1 := card_quot_mul_card_subFin HsH
                  rw [hcardH, hcardHsH] at h1
                  exact h1
                have hQ_lt : Fintype.card Q < gcard := by
                  have hpos := card_subFin_pos Hs
                  have : Fintype.card Q ≤ (subFin H).card := by nlinarith
                  omega
                let liftH : Finset G → G → Finset H := fun X c =>
                  Finset.univ.filter (fun h : H => c + (h : G) ∈ X)
                let A1H := liftH A1 a0
                let B1H := liftH B1 b0
                let A2H := liftH A2 b0
                let B2H := liftH B2 a0
                let SH := liftH S (a0 + b0)
                have hSH_eq : SH = (A1H + B1H) ∪ (A2H + B2H) := by
                  ext h
                  simp only [SH, A1H, B1H, A2H, B2H, liftH, Finset.mem_filter, Finset.mem_univ,
                    true_and, Finset.mem_union, Finset.mem_add]
                  constructor
                  · intro hmemS
                    rcases Finset.mem_union.mp hmemS with h1 | h2
                    · left
                      rcases Finset.mem_add.mp h1 with ⟨x, hx, y, hy, hxy⟩
                      rcases mem_vadd_add.mp (Finset.mem_inter.mp hx).2 with ⟨h1', hh1', rfl⟩
                      rcases mem_vadd_add.mp (Finset.mem_inter.mp hy).2 with ⟨h2', hh2', rfl⟩
                      refine ⟨⟨h1', mem_subFin.mp hh1'⟩, hx, ⟨h2', mem_subFin.mp hh2'⟩, hy, ?_⟩
                      apply Subtype.ext
                      have : (a0 + b0) + (h1' + h2') = (a0 + b0) + (h : G) := by
                        calc (a0 + b0) + (h1' + h2') = (a0 + h1') + (b0 + h2') := by abel
                          _ = (a0 + b0) + (h : G) := hxy
                      exact add_left_cancel this
                    · right
                      rcases Finset.mem_add.mp h2 with ⟨x, hx, y, hy, hxy⟩
                      rcases mem_vadd_add.mp (Finset.mem_inter.mp hx).2 with ⟨h1', hh1', rfl⟩
                      rcases mem_vadd_add.mp (Finset.mem_inter.mp hy).2 with ⟨h2', hh2', rfl⟩
                      refine ⟨⟨h1', mem_subFin.mp hh1'⟩, hx, ⟨h2', mem_subFin.mp hh2'⟩, hy, ?_⟩
                      apply Subtype.ext
                      have : (a0 + b0) + (h1' + h2') = (a0 + b0) + (h : G) := by
                        calc (a0 + b0) + (h1' + h2') = (b0 + h1') + (a0 + h2') := by abel
                          _ = (a0 + b0) + (h : G) := hxy
                      exact add_left_cancel this
                  · rintro (⟨h1, hh1, h2, hh2, rfl⟩ | ⟨h1, hh1, h2, hh2, rfl⟩)
                    · exact Finset.mem_union_left _ (Finset.mem_add.mpr
                        ⟨a0 + h1, hh1, b0 + h2, hh2, by simp; abel⟩)
                    · exact Finset.mem_union_right _ (Finset.mem_add.mpr
                        ⟨b0 + h1, hh1, a0 + h2, hh2, by simp; abel⟩)
                have hSH_stab : addStab SH = HsH := by
                  ext h
                  simp only [mem_addStab_iff, HsH, AddSubgroup.mem_addSubgroupOf, SH, liftH,
                    Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · intro hh
                    apply mem_addStab_of_subset
                    intro x hx
                    rcases mem_vadd_add.mp (hS_sub_coset hx) with ⟨hx', hhx', rfl⟩
                    have h1 := (hh ⟨hx', mem_subFin.mp hhx'⟩).mp hx
                    have heq : (a0 + b0) + ((h : G) + hx') = (h : G) + ((a0 + b0) + hx') := by abel
                    exact heq ▸ h1
                  · intro hh x
                    have h1 := hh ((a0 + b0) + (x : G))
                    have heq : (h : G) + ((a0 + b0) + (x : G)) = (a0 + b0) + ((h + x : H) : G) := by
                      simp; abel
                    rwa [heq] at h1
                let A1Q := A1H.image πQ
                let B1Q := B1H.image πQ
                let A2Q := A2H.image πQ
                let B2Q := B2H.image πQ
                let SQ := SH.image πQ
                have hSQ_eq : SQ = (A1Q + B1Q) ∪ (A2Q + B2Q) := by
                  simp only [SQ, hSH_eq, Finset.image_union, Finset.image_add, A1Q, B1Q, A2Q, B2Q]
                have hSQ_stab : addStab SQ = ⊥ :=
                  addStab_image_quot_eq_bot SH hSH_stab
                have hSQ_card : SQ.card * (subFin Hs).card = S.card := by
                  have h1 := card_add_subFin_eq_card_image_quot HsH SH
                  rw [add_subFin_eq_self (hSH_stab ▸ le_rfl), hcardHsH] at h1
                  have hSH_card : SH.card = S.card := by
                    refine Finset.card_bij (fun h _ => (a0 + b0) + (h : G))
                      (fun h hh => (Finset.mem_filter.mp hh).2)
                      (fun _ _ _ _ heq => Subtype.ext (add_left_cancel heq))
                      (fun x hx => ?_)
                    rcases mem_vadd_add.mp (hS_sub_coset hx) with ⟨h, hh, rfl⟩
                    exact ⟨⟨h, mem_subFin.mp hh⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
                  rw [← hSH_card]; exact h1.symm
                have hSQ_ne : SQ ≠ Finset.univ := by
                  intro huniv
                  have h1 : SQ.card = Fintype.card Q := by rw [huniv, Finset.card_univ]
                  have h2 : S.card = (subFin H).card := by rw [← hSQ_card, h1, hcardQ_mul]
                  have hlt := Finset.card_lt_card hS_ssub
                  rw [Finset.card_vadd_finset] at hlt; omega
                have hA1Q_ne : A1Q.Nonempty := by
                  refine Finset.Nonempty.image ?_ πQ
                  exact ⟨⟨0, H.zero_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by simpa only [ZeroMemClass.coe_zero, add_zero] using ha0_A1⟩⟩
                have hB1Q_ne : B1Q.Nonempty := by
                  refine Finset.Nonempty.image ?_ πQ
                  exact ⟨⟨0, H.zero_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by simpa only [ZeroMemClass.coe_zero, add_zero] using hb0_B1⟩⟩
                have hKnQ : ∀ X Y : Finset Q, X.Nonempty → Y.Nonempty →
                    (X + subFin (addStab (X + Y))).card + (Y + subFin (addStab (X + Y))).card ≤
                      (X + Y).card + (subFin (addStab (X + Y))).card :=
                  fun X Y hX hY => ihG (Fintype.card Q) hQ_lt Q rfl _ X Y hX hY rfl
                have hSlice := kneser_slice_lemma hKnQ hA1Q_ne hB1Q_ne (hSQ_eq ▸ hSQ_ne) (hSQ_eq ▸ hSQ_stab)
                rw [← hSQ_eq] at hSlice
                have hU1_card : (A1Q ∪ B2Q).card * (subFin Hs).card = ((A1 ∪ B2) + subFin Hs).card := by
                  have h1 := card_add_subFin_eq_card_image_quot HsH (A1H ∪ B2H)
                  rw [Finset.image_union, hcardHsH] at h1
                  rw [← h1]
                  refine Finset.card_bij (fun h _ => a0 + (h : G)) ?_
                    (fun _ _ _ _ heq => Subtype.ext (add_left_cancel heq)) ?_
                  · intro h hh
                    rcases Finset.mem_add.mp hh with ⟨u, hu, v, hv, rfl⟩
                    refine Finset.mem_add.mpr ⟨a0 + (u : G), ?_, (v : G),
                      mem_subFin.mpr (AddSubgroup.mem_addSubgroupOf.mp (mem_subFin.mp hv)), by simp; abel⟩
                    rcases Finset.mem_union.mp hu with hu1 | hu2
                    · exact Finset.mem_union_left _ (Finset.mem_filter.mp hu1).2
                    · exact Finset.mem_union_right _ (Finset.mem_filter.mp hu2).2
                  · intro y hy
                    rcases Finset.mem_add.mp hy with ⟨x, hx, v, hv, rfl⟩
                    have hxH : x ∈ a0 +ᵥ subFin H := by
                      rcases Finset.mem_union.mp hx with hx1 | hx2
                      · exact (Finset.mem_inter.mp hx1).2
                      · exact (Finset.mem_inter.mp hx2).2
                    rcases mem_vadd_add.mp hxH with ⟨u, hu, rfl⟩
                    have hvH : v ∈ H := hHs_le_H (mem_subFin.mp hv)
                    refine ⟨⟨u + v, H.add_mem (mem_subFin.mp hu) hvH⟩, ?_, by simp; abel⟩
                    refine Finset.mem_add.mpr ⟨⟨u, mem_subFin.mp hu⟩, ?_, ⟨v, hvH⟩,
                      mem_subFin.mpr (AddSubgroup.mem_addSubgroupOf.mpr (mem_subFin.mp hv)), rfl⟩
                    rcases Finset.mem_union.mp hx with hx1 | hx2
                    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩)
                    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩)
                have hU2_card : (A2Q ∪ B1Q).card * (subFin Hs).card = ((A2 ∪ B1) + subFin Hs).card := by
                  have h1 := card_add_subFin_eq_card_image_quot HsH (A2H ∪ B1H)
                  rw [Finset.image_union, hcardHsH] at h1
                  rw [← h1]
                  refine Finset.card_bij (fun h _ => b0 + (h : G)) ?_
                    (fun _ _ _ _ heq => Subtype.ext (add_left_cancel heq)) ?_
                  · intro h hh
                    rcases Finset.mem_add.mp hh with ⟨u, hu, v, hv, rfl⟩
                    refine Finset.mem_add.mpr ⟨b0 + (u : G), ?_, (v : G),
                      mem_subFin.mpr (AddSubgroup.mem_addSubgroupOf.mp (mem_subFin.mp hv)), by simp; abel⟩
                    rcases Finset.mem_union.mp hu with hu1 | hu2
                    · exact Finset.mem_union_left _ (Finset.mem_filter.mp hu1).2
                    · exact Finset.mem_union_right _ (Finset.mem_filter.mp hu2).2
                  · intro y hy
                    rcases Finset.mem_add.mp hy with ⟨x, hx, v, hv, rfl⟩
                    have hxH : x ∈ b0 +ᵥ subFin H := by
                      rcases Finset.mem_union.mp hx with hx1 | hx2
                      · exact (Finset.mem_inter.mp hx1).2
                      · exact (Finset.mem_inter.mp hx2).2
                    rcases mem_vadd_add.mp hxH with ⟨u, hu, rfl⟩
                    have hvH : v ∈ H := hHs_le_H (mem_subFin.mp hv)
                    refine ⟨⟨u + v, H.add_mem (mem_subFin.mp hu) hvH⟩, ?_, by simp; abel⟩
                    refine Finset.mem_add.mpr ⟨⟨u, mem_subFin.mp hu⟩, ?_, ⟨v, hvH⟩,
                      mem_subFin.mpr (AddSubgroup.mem_addSubgroupOf.mpr (mem_subFin.mp hv)), rfl⟩
                    rcases Finset.mem_union.mp hx with hx1 | hx2
                    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩)
                    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩)
                have hScaled : ((A1 ∪ B2) + subFin Hs).card + ((A2 ∪ B1) + subFin Hs).card ≤
                    S.card + (subFin H).card + (subFin Hs).card := by
                  have hmul := Nat.mul_le_mul_right (subFin Hs).card hSlice
                  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, one_mul, hU1_card, hU2_card,
                    hSQ_card, hcardQ_mul] at hmul
                  exact hmul
                have hU1_leH : ((A1 ∪ B2) + subFin Hs).card ≤ (subFin H).card := by
                  rw [← hinter1, ← Finset.card_vadd_finset a0 (subFin H)]
                  exact Finset.card_le_card Finset.inter_subset_right
                have hU2_leH : ((A2 ∪ B1) + subFin Hs).card ≤ (subFin H).card := by
                  rw [← hinter2, ← Finset.card_vadd_finset b0 (subFin H)]
                  exact Finset.card_le_card Finset.inter_subset_right
                have hcard_le : ((A ∪ B') + subFin Hs).card ≤ ((A ∪ B') + subFin H).card :=
                  Finset.card_le_card hUHs_sub_UH
                omega
            have hCnew_conv : IsConv Cnew := by
              refine ⟨hCne.mono Finset.subset_union_left, Finset.union_subset hCsub hS_sub_AB, ?_⟩
              rw [hStab_Cnew, Finset.card_union_of_disjoint hdisj_CS]
              omega
            have hle_min := hCmin Cnew (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCnew_conv⟩)
            rw [hStab_Cnew] at hle_min
            have hlt_min := card_subFin_lt_of_lt hHs_lt_H
            omega
      · -- Case K ≠ ⊥: pass to quotient G ⧸ K
        have : Fintype (G ⧸ K) := Fintype.ofFinite _
        have hK_gt1 : 1 < (subFin K).card := by
          have hpos := card_subFin_pos K
          have hne1 : (subFin K).card ≠ 1 := fun h => hKbot ((card_subFin_eq_one_iff K).mp h)
          omega
        have hQ_lt : Fintype.card (G ⧸ K) < gcard := by
          have hmul := card_quot_mul_card_subFin K
          rw [hGcard] at hmul
          have hQpos : 0 < Fintype.card (G ⧸ K) := Fintype.card_pos
          nlinarith
        let π := QuotientAddGroup.mk' K
        have hIH := ihG (Fintype.card (G ⧸ K)) hQ_lt (G ⧸ K) rfl _
          (A.image π) (B.image π) (hA.image π) (hB.image π) rfl
        rw [← Finset.image_add] at hIH
        have hStabQ : addStab ((A + B).image π) = ⊥ := addStab_image_quot_eq_bot (A + B) rfl
        rw [hStabQ, subFin_bot, Finset.card_singleton] at hIH
        have h1 : ((A.image π) + {0}).card = (A.image π).card := by simp
        have h2 : ((B.image π) + {0}).card = (B.image π).card := by simp
        rw [h1, h2] at hIH
        have hmul := Nat.mul_le_mul_right (subFin K).card hIH
        rw [Nat.add_mul, Nat.add_mul, one_mul] at hmul
        rw [card_add_subFin_eq_card_image_quot K A, card_add_subFin_eq_card_image_quot K B]
        have hAB_K : (A + B).card = ((A + B).image π).card * (subFin K).card := by
          have h1' := card_add_subFin_eq_card_image_quot K (A + B)
          rw [add_subFin_eq_self (H := K) le_rfl] at h1'
          exact h1'
        rw [hAB_K]
        exact hmul

/-- **Finite Kneser Addition Theorem** for any finite abelian group. -/
private theorem kneser_theorem {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    (A + subFin (addStab (A + B))).card + (B + subFin (addStab (A + B))).card ≤
      (A + B).card + (subFin (addStab (A + B))).card :=
  kneser_aux (Fintype.card G) G rfl _ A B hA hB rfl

private lemma kneser_trivial_stab {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) (hstab : addStab (A + B) = ⊥) :
    A.card + B.card ≤ (A + B).card + 1 := by
  have h := kneser_theorem hA hB
  rw [hstab, subFin_bot, Finset.card_singleton] at h
  have hA0 : (A + {0}).card = A.card := by simp
  have hB0 : (B + {0}).card = B.card := by simp
  omega

private lemma kneser_sumsetPow {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) (n : ℕ) (hn : 1 ≤ n) :
    n * (S + subFin (addStab (sumsetPow S n))).card ≤
      (sumsetPow S n).card + (n - 1) * (subFin (addStab (sumsetPow S n))).card := by
  classical
  set H := addStab (sumsetPow S n)
  let π := QuotientAddGroup.mk' H
  have hStab_all : ∀ k, 1 ≤ k → k ≤ n → addStab (sumsetPow (S.image π) k) = ⊥ := by
    intro k hk1 hkn
    have hsub : addStab (sumsetPow (S.image π) k) ≤ addStab (sumsetPow (S.image π) n) := by
      have hsplit : n = k + (n - k) := by omega
      rw [hsplit, sumsetPow_add]
      exact addStab_subset_add _ _
    have hbot : addStab (sumsetPow (S.image π) n) = ⊥ := by
      rw [← sumsetPow_image]
      exact addStab_image_quot_eq_bot (sumsetPow S n) rfl
    exact le_bot_iff.mp (hsub.trans hbot.le)
  have hq_ind : ∀ k, 1 ≤ k → k ≤ n →
      k * (S.image π).card ≤ (sumsetPow (S.image π) k).card + (k - 1) := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ k' ihk =>
      by_cases hk0 : k' = 0
      · subst hk0; simp
      · have hk1' : 1 ≤ k' := by omega
        have h1 := ihk hk1' (by omega)
        have h2 := kneser_trivial_stab (sumsetPow_nonempty (hS.image π) k') (hS.image π)
          (hStab_all (k' + 1) (by omega) hkn)
        rw [show sumsetPow (S.image π) k' + S.image π = sumsetPow (S.image π) (k' + 1) from rfl] at h2
        rw [Nat.add_mul, one_mul]; omega
  have hqn := hq_ind n hn le_rfl
  have hmul := Nat.mul_le_mul_right (subFin H).card hqn
  rw [mul_assoc, Nat.add_mul, ← card_add_subFin_eq_card_image_quot H S,
    ← sumsetPow_image, ← card_add_subFin_eq_card_image_quot H (sumsetPow S n),
    add_subFin_eq_self (H := H) le_rfl] at hmul
  exact hmul

private lemma kneser_sumsetPow_trivial_stab {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) {n : ℕ} (hn : 1 ≤ n)
    (hstab : addStab (sumsetPow S n) = ⊥) :
    n * S.card ≤ (sumsetPow S n).card + (n - 1) := by
  have h := kneser_sumsetPow hS n hn
  rw [hstab, subFin_bot, Finset.card_singleton, mul_one] at h
  have hS0 : (S + {0}).card = S.card := by simp
  rwa [hS0] at h

/-- **Weighted Kneser `3 ∑ w` Theorem**: for any nonempty `T` in a finite abelian group `Q`
with `2 ≤ |T|` and `addStab (T + T) = ⊥`, and any weight `w : Q → ℕ`,
`3 * ∑ a ∈ T, w a ≤ ∑ c ∈ T + T, max_{a, b ∈ T, a + b = c} (w a + w b)`. -/
private def weightedSumsetMax {Q : Type*} [AddCommGroup Q] [DecidableEq Q]
    (T : Finset Q) (w : Q → ℕ) : ℕ :=
  ∑ c ∈ T + T, ((T ×ˢ T).filter (fun p => p.1 + p.2 = c)).sup (fun p => w p.1 + w p.2)

private lemma weighted_kneser_three {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    {T : Finset Q} (hT2 : 2 ≤ T.card) (hStab : addStab (T + T) = ⊥) :
    ∀ w : Q → ℕ, 3 * ∑ a ∈ T, w a ≤ weightedSumsetMax T w := by
  classical
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  suffices h : ∀ s : ℕ, ∀ w : Q → ℕ, (∑ a ∈ T, w a) = s →
      3 * ∑ a ∈ T, w a ≤ weightedSumsetMax T w by
    intro w; exact h _ w rfl
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro w hsw
    by_cases hs0 : s = 0
    · rw [hsw, hs0]; simp
    · let m := T.inf' hTne w
      by_cases hm0 : 0 < m
      · let w' : Q → ℕ := fun a => w a - m
        have hle_m : ∀ a ∈ T, m ≤ w a := fun a ha => Finset.inf'_le w ha
        have hsum_w : ∑ a ∈ T, w a = (∑ a ∈ T, w' a) + T.card * m := by
          have : ∑ a ∈ T, w a = ∑ a ∈ T, (w' a + m) :=
            Finset.sum_congr rfl fun a ha => (Nat.sub_add_cancel (hle_m a ha)).symm
          rw [this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        have hs'_lt : ∑ a ∈ T, w' a < s := by
          have : 0 < T.card * m := Nat.mul_pos (by omega) hm0
          omega
        have hIH := ih _ hs'_lt w' rfl
        have hTT : T.card + T.card ≤ (T + T).card + 1 := kneser_trivial_stab hTne hTne hStab
        have hW_eq : weightedSumsetMax T w = weightedSumsetMax T w' + (T + T).card * (2 * m) := by
          unfold weightedSumsetMax
          rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c hc => ?_
          set P := (T ×ˢ T).filter (fun p => p.1 + p.2 = c)
          have hPne : P.Nonempty := by
            rcases Finset.mem_add.mp hc with ⟨a, ha, b, hb, rfl⟩
            exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩
          apply le_antisymm
          · refine Finset.sup_le fun p hp => ?_
            have hpT := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            have h1 := hle_m p.1 hpT.1
            have h2 := hle_m p.2 hpT.2
            have h3 : w' p.1 + w' p.2 ≤ P.sup (fun q => w' q.1 + w' q.2) :=
              Finset.le_sup (f := fun q : Q × Q => w' q.1 + w' q.2) hp
            dsimp [w'] at h3 ⊢; omega
          · rcases Finset.exists_max_image P (fun q => w' q.1 + w' q.2) hPne with ⟨p, hp, hpmax⟩
            have hsup : P.sup (fun q => w' q.1 + w' q.2) ≤ w' p.1 + w' p.2 :=
              Finset.sup_le fun q hq => hpmax q hq
            have hpT := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            have h1 := hle_m p.1 hpT.1
            have h2 := hle_m p.2 hpT.2
            have hle : w p.1 + w p.2 ≤ P.sup (fun q => w q.1 + w q.2) :=
              Finset.le_sup (f := fun q : Q × Q => w q.1 + w q.2) hp
            dsimp [w'] at hsup ⊢; omega
        have h3T : 3 * (T.card * m) ≤ (T + T).card * (2 * m) := by
          have : 3 * T.card ≤ 2 * (T + T).card := by omega
          nlinarith
        omega
      · have hm_eq0 : m = 0 := by omega
        let M := T.sup' hTne w
        have hM_pos : 0 < M := by
          by_contra hM0
          have hM_eq0 : M = 0 := by omega
          have hzero : ∑ a ∈ T, w a = 0 := Finset.sum_eq_zero fun a ha => by
            have := Finset.le_sup' w ha; omega
          omega
        let U := T.filter (fun a => w a = M)
        have hUne : U.Nonempty := by
          rcases Finset.exists_mem_eq_sup' hTne w with ⟨a, ha, haM⟩
          exact ⟨a, Finset.mem_filter.mpr ⟨ha, haM.symm⟩⟩
        have hTU_ne : (T \ U).Nonempty := by
          rcases Finset.exists_mem_eq_inf' hTne w with ⟨a, ha, ham⟩
          exact ⟨a, Finset.mem_sdiff.mpr ⟨ha, fun hU => by
            have := (Finset.mem_filter.mp hU).2; omega⟩⟩
        let M2 := (T \ U).sup' hTU_ne w
        have hM2_lt : M2 < M := by
          rcases Finset.exists_mem_eq_sup' hTU_ne w with ⟨a, ha, haM2⟩
          rcases Finset.mem_sdiff.mp ha with ⟨haT, haU⟩
          have hle : w a ≤ M := Finset.le_sup' w haT
          have hne : w a ≠ M := fun h => haU (Finset.mem_filter.mpr ⟨haT, h⟩)
          omega
        let W0 := T.filter (fun b => 2 * M2 < M + w b)
        have hU_sub_W0 : U ⊆ W0 := fun a ha => by
          rcases Finset.mem_filter.mp ha with ⟨haT, haM⟩
          exact Finset.mem_filter.mpr ⟨haT, by omega⟩
        have hW0_gt_U : U.card < W0.card := by
          rcases Finset.exists_mem_eq_sup' hTU_ne w with ⟨b2, hb2, hb2M2⟩
          rcases Finset.mem_sdiff.mp hb2 with ⟨hb2T, hb2U⟩
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hU_sub_W0, fun heq => hb2U (heq ▸ Finset.mem_filter.mpr ⟨hb2T, by omega⟩)⟩
        by_cases hcaseA : 3 * U.card ≤ (U + U).card + (U + W0).card
        · -- Subcase A: peel 1 from U
          let w' : Q → ℕ := fun a => if a ∈ U then M - 1 else w a
          have hw'_le : ∀ a ∈ T, w' a ≤ w a := fun a _ => by
            dsimp [w']; split_ifs with hU
            · have := (Finset.mem_filter.mp hU).2; omega
            · exact le_rfl
          have hsum_drop : ∑ a ∈ T, w a = (∑ a ∈ T, w' a) + U.card := by
            have h1 : ∑ a ∈ T, w a = ∑ a ∈ T, (w' a + if a ∈ U then 1 else 0) :=
              Finset.sum_congr rfl fun a _ => by
                dsimp [w']; split_ifs with hU
                · have := (Finset.mem_filter.mp hU).2; omega
                · omega
            rw [h1, Finset.sum_add_distrib]
            have h2 : ∑ a ∈ T, (if a ∈ U then (1 : ℕ) else 0) = U.card := by
              rw [Finset.sum_boole]
              have : T.filter (· ∈ U) = U := by
                ext a; simp only [Finset.mem_filter, and_iff_right_iff_imp]
                exact fun ha => (Finset.mem_filter.mp ha).1
              rw [this, Nat.cast_id]
            rw [h2]
          have hs'_lt : ∑ a ∈ T, w' a < s := by
            have := Finset.card_pos.mpr hUne; omega
          have hIH := ih _ hs'_lt w' rfl
          have hUU_sub_UW0 : U + U ⊆ U + W0 := Finset.add_subset_add Subset.rfl hU_sub_W0
          have hUW0_sub_TT : U + W0 ⊆ T + T :=
            Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have hdrop_pt : ∀ c ∈ T + T,
              ((T ×ˢ T).filter (fun p => p.1 + p.2 = c)).sup (fun p => w' p.1 + w' p.2) +
              ((if c ∈ U + U then 1 else 0) + (if c ∈ U + W0 then 1 else 0)) ≤
              ((T ×ˢ T).filter (fun p => p.1 + p.2 = c)).sup (fun p => w p.1 + w p.2) := by
            intro c hc
            set P := (T ×ˢ T).filter (fun p => p.1 + p.2 = c)
            by_cases hcUU : c ∈ U + U
            · have hcUW0 : c ∈ U + W0 := hUU_sub_UW0 hcUU
              simp only [hcUU, hcUW0, ↓reduceIte]
              rcases Finset.mem_add.mp hcUU with ⟨u1, hu1, u2, hu2, rfl⟩
              have hval_old : 2 * M ≤ P.sup (fun p => w p.1 + w p.2) := by
                have hp : (u1, u2) ∈ P := Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hu1).1, (Finset.mem_filter.mp hu2).1⟩, rfl⟩
                have h1 := (Finset.mem_filter.mp hu1).2
                have h2 := (Finset.mem_filter.mp hu2).2
                have hle := Finset.le_sup (f := fun p : Q × Q => w p.1 + w p.2) hp
                dsimp only at hle
                omega
              have hval_new : P.sup (fun p => w' p.1 + w' p.2) ≤ 2 * (M - 1) := by
                refine Finset.sup_le fun p hp => ?_
                have hpT := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
                have hw1 : w' p.1 ≤ M - 1 := by
                  dsimp [w']; split_ifs with h1
                  · exact le_rfl
                  · have : w p.1 ≤ M2 := Finset.le_sup' w (Finset.mem_sdiff.mpr ⟨hpT.1, h1⟩); omega
                have hw2 : w' p.2 ≤ M - 1 := by
                  dsimp [w']; split_ifs with h2
                  · exact le_rfl
                  · have : w p.2 ≤ M2 := Finset.le_sup' w (Finset.mem_sdiff.mpr ⟨hpT.2, h2⟩); omega
                omega
              omega
            · by_cases hcUW0 : c ∈ U + W0
              · simp only [hcUU, hcUW0, ↓reduceIte, zero_add]
                rcases Finset.mem_add.mp hcUW0 with ⟨u1, hu1, b1, hb1, rfl⟩
                have hval_old_lb : M + w b1 ≤ P.sup (fun p => w p.1 + w p.2) := by
                  have hp : (u1, b1) ∈ P := Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hu1).1, (Finset.mem_filter.mp hb1).1⟩, rfl⟩
                  have h1 := (Finset.mem_filter.mp hu1).2
                  have hle := Finset.le_sup (f := fun p : Q × Q => w p.1 + w p.2) hp
                  dsimp only at hle
                  omega
                have hgt2M2 : 2 * M2 < M + w b1 := (Finset.mem_filter.mp hb1).2
                have hval_new : P.sup (fun p => w' p.1 + w' p.2) + 1 ≤
                    P.sup (fun p => w p.1 + w p.2) := by
                  have hPne : P.Nonempty := ⟨(u1, b1), Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hu1).1, (Finset.mem_filter.mp hb1).1⟩, rfl⟩⟩
                  rcases Finset.exists_max_image P (fun p => w' p.1 + w' p.2) hPne with ⟨p, hp, hpmax⟩
                  have hsup : P.sup (fun q => w' q.1 + w' q.2) ≤ w' p.1 + w' p.2 :=
                    Finset.sup_le fun q hq => hpmax q hq
                  have hpT := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
                  have hpeq := (Finset.mem_filter.mp hp).2
                  have hold : w p.1 + w p.2 ≤ P.sup (fun q => w q.1 + w q.2) :=
                    Finset.le_sup (f := fun q : Q × Q => w q.1 + w q.2) hp
                  by_cases h1 : p.1 ∈ U
                  · have h2 : p.2 ∉ U := fun h2 => hcUU (Finset.mem_add.mpr ⟨p.1, h1, p.2, h2, hpeq⟩)
                    have hw1 : w' p.1 + 1 = w p.1 := by
                      dsimp [w']; simp [h1, (Finset.mem_filter.mp h1).2]; omega
                    have hw2 : w' p.2 = w p.2 := by dsimp [w']; simp [h2]
                    omega
                  · by_cases h2 : p.2 ∈ U
                    · have hw1 : w' p.1 = w p.1 := by dsimp [w']; simp [h1]
                      have hw2 : w' p.2 + 1 = w p.2 := by
                        dsimp [w']; simp [h2, (Finset.mem_filter.mp h2).2]; omega
                      omega
                    · have hw1 : w' p.1 ≤ M2 := by
                        dsimp [w']; simp [h1]
                        exact Finset.le_sup' w (Finset.mem_sdiff.mpr ⟨hpT.1, h1⟩)
                      have hw2 : w' p.2 ≤ M2 := by
                        dsimp [w']; simp [h2]
                        exact Finset.le_sup' w (Finset.mem_sdiff.mpr ⟨hpT.2, h2⟩)
                      omega
                omega
              · simp only [hcUU, hcUW0, ↓reduceIte, add_zero]
                refine Finset.sup_le fun p hp => ?_
                have hpT := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
                exact (Nat.add_le_add (hw'_le p.1 hpT.1) (hw'_le p.2 hpT.2)).trans
                  (Finset.le_sup (f := fun q : Q × Q => w q.1 + w q.2) hp)
          have hsum_drop_W : weightedSumsetMax T w' + ((U + U).card + (U + W0).card) ≤
              weightedSumsetMax T w := by
            have h1 := Finset.sum_le_sum hdrop_pt
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
            have hUU_sum : ∑ c ∈ T + T, (if c ∈ U + U then (1 : ℕ) else 0) = (U + U).card := by
              rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (hUU_sub_UW0.trans hUW0_sub_TT), Nat.cast_id]
            have hUW0_sum : ∑ c ∈ T + T, (if c ∈ U + W0 then (1 : ℕ) else 0) = (U + W0).card := by
              rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr hUW0_sub_TT, Nat.cast_id]
            rw [hUU_sum, hUW0_sum] at h1
            exact h1
          omega
        · -- Subcase B: |U + U| + |U + W0| < 3 |U|
          set K := addStab (U + U)
          have hK_ne_bot : K ≠ ⊥ := by
            intro hbot
            have hKn := kneser_trivial_stab hUne hUne hbot
            have hUW0_ge : W0.card ≤ (U + W0).card := by
              rcases hUne with ⟨u0, hu0⟩
              calc W0.card = (u0 +ᵥ W0).card := (Finset.card_vadd_finset _ _).symm
                _ ≤ (U + W0).card := Finset.card_le_card fun y hy => by
                  rcases mem_vadd_add.mp hy with ⟨w0, hw0, rfl⟩
                  exact Finset.mem_add.mpr ⟨u0, hu0, w0, hw0, rfl⟩
            omega
          have hUK_eq : (U.image (QuotientAddGroup.mk' K)).card = 1 := by
            have hKn := kneser_theorem hUne hUne
            have hUK_card := card_add_subFin_eq_card_image_quot K U
            have hU_le := card_le_card_add_subFin U K
            have hUU_le_UW0 : (U + U).card ≤ (U + W0).card :=
              Finset.card_le_card (Finset.add_subset_add Subset.rfl hU_sub_W0)
            have hu_pos : 1 ≤ (U.image (QuotientAddGroup.mk' K)).card :=
              Finset.card_pos.mpr (hUne.image _)
            by_contra hne1
            have hu_ge2 : 2 ≤ (U.image (QuotientAddGroup.mk' K)).card := by omega
            have hKpos := card_subFin_pos K
            change (U + subFin K).card + (U + subFin K).card ≤ (U + U).card + (subFin K).card at hKn
            rw [hUK_card] at hKn hU_le
            nlinarith
          rcases hUne with ⟨a0, ha0⟩
          have hU_in_coset : U ⊆ a0 +ᵥ subFin K := by
            intro u hu
            rcases Finset.card_eq_one.mp hUK_eq with ⟨q0, hq0⟩
            have h1 : QuotientAddGroup.mk' K a0 = q0 := by
              have : QuotientAddGroup.mk' K a0 ∈ ({q0} : Finset _) :=
                hq0 ▸ Finset.mem_image_of_mem _ ha0
              exact Finset.mem_singleton.mp this
            have h2 : QuotientAddGroup.mk' K u = q0 := by
              have : QuotientAddGroup.mk' K u ∈ ({q0} : Finset _) :=
                hq0 ▸ Finset.mem_image_of_mem _ hu
              exact Finset.mem_singleton.mp this
            have hdiff : -a0 + u ∈ K := QuotientAddGroup.eq.mp (h1.trans h2.symm)
            exact mem_vadd_add.mpr ⟨-a0 + u, mem_subFin.mpr hdiff, by abel⟩
          have hUU_eq : U + U = (a0 + a0) +ᵥ subFin K := by
            apply Subset.antisymm
            · intro z hz
              rcases Finset.mem_add.mp hz with ⟨u1, hu1, u2, hu2, rfl⟩
              rcases mem_vadd_add.mp (hU_in_coset hu1) with ⟨k1, hk1, rfl⟩
              rcases mem_vadd_add.mp (hU_in_coset hu2) with ⟨k2, hk2, rfl⟩
              exact mem_vadd_add.mpr
                ⟨k1 + k2, mem_subFin.mpr (K.add_mem (mem_subFin.mp hk1) (mem_subFin.mp hk2)), by abel⟩
            · intro z hz
              rcases mem_vadd_add.mp hz with ⟨k, hk, rfl⟩
              have haa : a0 + a0 ∈ U + U := Finset.mem_add.mpr ⟨a0, ha0, a0, ha0, rfl⟩
              have h1 := (mem_subFin.mp hk (a0 + a0)).mp haa
              rw [add_comm k (a0 + a0)] at h1
              exact h1
          have hT_not_sub : ¬ T ⊆ a0 +ᵥ subFin K := by
            intro hsub
            have hTT_eq : T + T = (a0 + a0) +ᵥ subFin K := by
              apply Subset.antisymm
              · intro z hz
                rcases Finset.mem_add.mp hz with ⟨t1, ht1, t2, ht2, rfl⟩
                rcases mem_vadd_add.mp (hsub ht1) with ⟨k1, hk1, rfl⟩
                rcases mem_vadd_add.mp (hsub ht2) with ⟨k2, hk2, rfl⟩
                exact mem_vadd_add.mpr
                  ⟨k1 + k2, mem_subFin.mpr (K.add_mem (mem_subFin.mp hk1) (mem_subFin.mp hk2)), by abel⟩
              · rw [← hUU_eq]
                exact Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hK_le : K ≤ addStab (T + T) := by
              intro k hk
              apply mem_addStab_of_subset
              intro z hz
              rw [hTT_eq] at hz ⊢
              rcases mem_vadd_add.mp hz with ⟨k', hk', rfl⟩
              exact mem_vadd_add.mpr
                ⟨k + k', mem_subFin.mpr (K.add_mem hk (mem_subFin.mp hk')), by abel⟩
            rw [hStab, le_bot_iff] at hK_le
            exact hK_ne_bot hK_le
          let Tout := T \ (a0 +ᵥ subFin K)
          have hTout_ne : Tout.Nonempty := Finset.sdiff_nonempty.mpr hT_not_sub
          let Mout := Tout.sup' hTout_ne w
          rcases Finset.exists_mem_eq_sup' hTout_ne w with ⟨xout, hxout_mem, hxout_w⟩
          have hxout_T : xout ∈ T := (Finset.mem_sdiff.mp hxout_mem).1
          have hxout_notK : xout ∉ a0 +ᵥ subFin K := (Finset.mem_sdiff.mp hxout_mem).2
          have hMout_lt_M : Mout < M := by
            have hxout_notU : xout ∉ U := fun h => hxout_notK (hU_in_coset h)
            have : w xout ≤ M2 := Finset.le_sup' w (Finset.mem_sdiff.mpr ⟨hxout_T, hxout_notU⟩)
            omega
          let Ustar := T.filter (fun a => Mout < w a)
          have hU_sub_Ustar : U ⊆ Ustar := fun u hu => by
            rcases Finset.mem_filter.mp hu with ⟨huT, huM⟩
            exact Finset.mem_filter.mpr ⟨huT, by omega⟩
          have hUstar_in_coset : Ustar ⊆ a0 +ᵥ subFin K := by
            intro a ha
            rcases Finset.mem_filter.mp ha with ⟨haT, haGt⟩
            by_contra hnotK
            have : w a ≤ Mout := Finset.le_sup' w (Finset.mem_sdiff.mpr ⟨haT, hnotK⟩)
            omega
          have hUstar_le_K : Ustar.card ≤ (subFin K).card := by
            calc Ustar.card ≤ (a0 +ᵥ subFin K).card := Finset.card_le_card hUstar_in_coset
              _ = (subFin K).card := Finset.card_vadd_finset _ _
          have hUstar_ne : Ustar.Nonempty := ⟨a0, hU_sub_Ustar ha0⟩
          let w' : Q → ℕ := fun a => if a ∈ Ustar then w a - 1 else w a
          have hw'_le : ∀ a ∈ T, w' a ≤ w a := fun a _ => by
            dsimp [w']; split_ifs <;> omega
          have hsum_drop : ∑ a ∈ T, w a = (∑ a ∈ T, w' a) + Ustar.card := by
            have h1 : ∑ a ∈ T, w a = ∑ a ∈ T, (w' a + if a ∈ Ustar then 1 else 0) :=
              Finset.sum_congr rfl fun a _ => by
                dsimp [w']; split_ifs with hU
                · have := (Finset.mem_filter.mp hU).2; omega
                · omega
            rw [h1, Finset.sum_add_distrib, Finset.sum_boole]
            have : T.filter (· ∈ Ustar) = Ustar := by
              ext a; simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun ha => (Finset.mem_filter.mp ha).1
            rw [this, Nat.cast_id]
          have hs'_lt : ∑ a ∈ T, w' a < s := by
            have := Finset.card_pos.mpr hUstar_ne; omega
          have hIH := ih _ hs'_lt w' rfl
          let C1 := (a0 + a0) +ᵥ subFin K
          let C2 := xout +ᵥ Ustar
          have hC1_sub_TT : C1 ⊆ T + T := by
            rw [show C1 = U + U from hUU_eq.symm]
            exact Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have hC2_sub_TT : C2 ⊆ T + T := by
            intro y hy
            rcases mem_vadd_add.mp hy with ⟨u, hu, rfl⟩
            exact Finset.mem_add.mpr ⟨xout, hxout_T, u, (Finset.mem_filter.mp hu).1, rfl⟩
          have hdisj_C12 : Disjoint C1 C2 := by
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            rcases mem_vadd_add.mp hy1 with ⟨k1, hk1, rfl⟩
            rcases mem_vadd_add.mp hy2 with ⟨u, hu, hyEq⟩
            rcases mem_vadd_add.mp (hUstar_in_coset hu) with ⟨k2, hk2, rfl⟩
            have hxK : xout ∈ a0 +ᵥ subFin K := by
              refine mem_vadd_add.mpr
                ⟨k1 - k2, mem_subFin.mpr (K.sub_mem (mem_subFin.mp hk1) (mem_subFin.mp hk2)), ?_⟩
              have : xout + (a0 + k2) = (a0 + a0) + k1 := hyEq
              calc a0 + (k1 - k2) = ((a0 + a0) + k1) - (a0 + k2) := by abel
                _ = (xout + (a0 + k2)) - (a0 + k2) := by rw [← this]
                _ = xout := by abel
            exact hxout_notK hxK
          have hdrop_pt : ∀ c ∈ T + T,
              ((T ×ˢ T).filter (fun p => p.1 + p.2 = c)).sup (fun p => w' p.1 + w' p.2) +
              ((if c ∈ C1 then 2 else 0) + (if c ∈ C2 then 1 else 0)) ≤
              ((T ×ˢ T).filter (fun p => p.1 + p.2 = c)).sup (fun p => w p.1 + w p.2) := by
            intro c hc
            set P := (T ×ˢ T).filter (fun p => p.1 + p.2 = c)
            by_cases hc1 : c ∈ C1
            · have hc2 : c ∉ C2 := Finset.disjoint_left.mp hdisj_C12 hc1
              simp only [hc1, hc2, ↓reduceIte, add_zero]
              have hcUU : c ∈ U + U := hUU_eq.symm ▸ hc1
              rcases Finset.mem_add.mp hcUU with ⟨u1, hu1, u2, hu2, rfl⟩
              have hval_old : 2 * M ≤ P.sup (fun p => w p.1 + w p.2) := by
                have hp : (u1, u2) ∈ P := Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hu1).1, (Finset.mem_filter.mp hu2).1⟩, rfl⟩
                have h1 := (Finset.mem_filter.mp hu1).2
                have h2 := (Finset.mem_filter.mp hu2).2
                have hle := Finset.le_sup (f := fun p : Q × Q => w p.1 + w p.2) hp
                dsimp only at hle
                omega
              have hval_new : P.sup (fun p => w' p.1 + w' p.2) ≤ 2 * (M - 1) := by
                refine Finset.sup_le fun p hp => ?_
                have hpT := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
                have hw1 : w' p.1 ≤ M - 1 := by
                  dsimp [w']; split_ifs with h1
                  · have : w p.1 ≤ M := Finset.le_sup' w hpT.1; omega
                  · have : w p.1 ≤ Mout := by
                      by_contra hgt; exact h1 (Finset.mem_filter.mpr ⟨hpT.1, by omega⟩)
                    omega
                have hw2 : w' p.2 ≤ M - 1 := by
                  dsimp [w']; split_ifs with h2
                  · have : w p.2 ≤ M := Finset.le_sup' w hpT.2; omega
                  · have : w p.2 ≤ Mout := by
                      by_contra hgt; exact h2 (Finset.mem_filter.mpr ⟨hpT.2, by omega⟩)
                    omega
                omega
              omega
            · by_cases hc2 : c ∈ C2
              · simp only [hc1, hc2, ↓reduceIte, zero_add]
                rcases mem_vadd_add.mp hc2 with ⟨u, hu, rfl⟩
                have huT : u ∈ T := (Finset.mem_filter.mp hu).1
                have hu_gt : Mout < w u := (Finset.mem_filter.mp hu).2
                have hPne : P.Nonempty := ⟨(xout, u), Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨hxout_T, huT⟩, rfl⟩⟩
                have hval_old_lb : Mout + w u ≤ P.sup (fun p => w p.1 + w p.2) := by
                  have hp : (xout, u) ∈ P := Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨hxout_T, huT⟩, rfl⟩
                  have hle := Finset.le_sup (f := fun p : Q × Q => w p.1 + w p.2) hp
                  dsimp only at hle
                  omega
                rcases Finset.exists_max_image P (fun p => w' p.1 + w' p.2) hPne with ⟨p, hp, hpmax⟩
                have hsup : P.sup (fun q => w' q.1 + w' q.2) ≤ w' p.1 + w' p.2 :=
                  Finset.sup_le fun q hq => hpmax q hq
                have hpT := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
                have hold : w p.1 + w p.2 ≤ P.sup (fun q => w q.1 + w q.2) :=
                  Finset.le_sup (f := fun q : Q × Q => w q.1 + w q.2) hp
                by_cases h1 : p.1 ∈ Ustar
                · have h1gt := (Finset.mem_filter.mp h1).2
                  have hw1 : w' p.1 + 1 = w p.1 := by dsimp [w']; simp [h1]; omega
                  have hw2 := hw'_le p.2 hpT.2
                  omega
                · by_cases h2 : p.2 ∈ Ustar
                  · have h2gt := (Finset.mem_filter.mp h2).2
                    have hw2 : w' p.2 + 1 = w p.2 := by dsimp [w']; simp [h2]; omega
                    have hw1 := hw'_le p.1 hpT.1
                    omega
                  · have hw1 : w' p.1 ≤ Mout := by
                      dsimp [w']; simp [h1]
                      by_contra hgt; exact h1 (Finset.mem_filter.mpr ⟨hpT.1, by omega⟩)
                    have hw2 : w' p.2 ≤ Mout := by
                      dsimp [w']; simp [h2]
                      by_contra hgt; exact h2 (Finset.mem_filter.mpr ⟨hpT.2, by omega⟩)
                    omega
              · simp only [hc1, hc2, ↓reduceIte, add_zero]
                refine Finset.sup_le fun p hp => ?_
                have hpT := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
                exact (Nat.add_le_add (hw'_le p.1 hpT.1) (hw'_le p.2 hpT.2)).trans
                  (Finset.le_sup (f := fun q : Q × Q => w q.1 + w q.2) hp)
          have hsum_drop_W : weightedSumsetMax T w' + (2 * (subFin K).card + Ustar.card) ≤
              weightedSumsetMax T w := by
            have h1 := Finset.sum_le_sum hdrop_pt
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
            have hC1_sum : ∑ c ∈ T + T, (if c ∈ C1 then (2 : ℕ) else 0) = 2 * (subFin K).card := by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hC1_sub_TT, Finset.sum_const,
                smul_eq_mul, Finset.card_vadd_finset, mul_comm]
            have hC2_sum : ∑ c ∈ T + T, (if c ∈ C2 then (1 : ℕ) else 0) = Ustar.card := by
              rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr hC2_sub_TT, Finset.card_vadd_finset, Nat.cast_id]
            rw [hC1_sum, hC2_sum] at h1
            exact h1
          omega

/-! ### Section 3C & 3D: Unified Freiman 3k - 4 in ℤ and Graph Freiman 3k - 4 in ℤ × A -/

private lemma card_add_ge_int {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card ≤ (A + B).card + 1 := by
  let a0 := A.min' hA
  let b0 := B.max' hB
  let S1 := A.image (· + b0)
  let S2 := (B.erase b0).image (a0 + ·)
  have hS1_sub : S1 ⊆ A + B := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    exact Finset.mem_add.mpr ⟨a, ha, b0, Finset.max'_mem B hB, rfl⟩
  have hS2_sub : S2 ⊆ A + B := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
    exact Finset.mem_add.mpr ⟨a0, Finset.min'_mem A hA, b, Finset.mem_of_mem_erase hb, rfl⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨b, hb, hab⟩
    have ha_ge : a0 ≤ a := Finset.min'_le A a ha
    have hb_lt : b < b0 := lt_of_le_of_ne (Finset.le_max' B b (Finset.mem_of_mem_erase hb))
      (Finset.ne_of_mem_erase hb)
    omega
  have h1 : S1.card = A.card := Finset.card_image_of_injective A (add_left_injective b0)
  have h2 : S2.card = B.card - 1 := by
    rw [Finset.card_image_of_injective _ (add_right_injective a0),
      Finset.card_erase_of_mem (Finset.max'_mem B hB)]
  have hc := Finset.card_le_card (Finset.union_subset hS1_sub hS2_sub)
  rw [Finset.card_union_of_disjoint hdisj, h1, h2] at hc
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hB
  omega

private lemma card_add_ge_of_inj_hom {E : Type*} [AddCommGroup E] [DecidableEq E]
    (fst : E →+ ℤ) {X Y : Finset E} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hinjX : Set.InjOn fst (X : Set E))
    (hinjY : Set.InjOn fst (Y : Set E)) :
    X.card + Y.card ≤ (X + Y).card + 1 := by
  have h1 := card_add_ge_int (hX.image fst) (hY.image fst)
  rw [Finset.card_image_of_injOn hinjX, Finset.card_image_of_injOn hinjY] at h1
  have h2 : (X.image fst + Y.image fst).card ≤ (X + Y).card := by
    rw [← Finset.image_add]
    exact Finset.card_image_le
  omega

/-- Unified Fiber-Weighted Kneser Engine: if `S ⊆ E` embeds injectively into `ℤ` via `fst : E →+ ℤ`
with `|S| ≥ 20000`, `100 * |S + S| < 289 * |S|`, and `ψ : E →+ G0` maps `S` onto a generating set
`T = ψ(S)` of a finite abelian group `G0` with `0 ∈ T`, `|T| = |S| - 1`, and `|T + T| + |S| ≤ |S + S|`,
then `T + T = Finset.univ` in `G0`. -/
private lemma int_graph_quotient_full {E G0 : Type*} [AddCommGroup E] [DecidableEq E]
    [AddCommGroup G0] [Fintype G0] [DecidableEq G0]
    (fst : E →+ ℤ) {S : Finset E} {ψ : E →+ G0}
    (hk : 20000 ≤ S.card)
    (h0T : (0 : G0) ∈ S.image ψ)
    (hinj : Set.InjOn fst (S : Set E))
    (hgen : AddSubgroup.closure ((S.image ψ : Finset G0) : Set G0) = ⊤)
    (hTcard : (S.image ψ).card = S.card - 1)
    (hTT_le : (S.image ψ + S.image ψ).card + S.card ≤ (S + S).card)
    (hdbl : 100 * (S + S).card < 289 * S.card) :
    S.image ψ + S.image ψ = Finset.univ := by
  classical
  set k := S.card
  set T := S.image ψ
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hTne : T.Nonempty := hSne.image ψ
  have hTT_lt : (T + T).card < 2 * T.card - 1 := by omega
  have hfiber_wk : ∀ (K : AddSubgroup G0) [DecidableEq (G0 ⧸ K)] (SF : Finset E),
      SF ⊆ S →
      let π := QuotientAddGroup.mk' K
      let R := SF.image (fun p => π (ψ p))
      2 ≤ R.card → addStab (R + R) = ⊥ →
      3 * SF.card ≤ (SF + SF).card + (R + R).card := by
    intro K _ SF hSFsub π R hR2 hRstab
    let w : G0 ⧸ K → ℕ := fun r => (SF.filter (fun p => π (ψ p) = r)).card
    have hsum_w : ∑ r ∈ R, w r = SF.card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := fun p => π (ψ p)) (s := SF) (t := R)
        (fun p hp => Finset.mem_image_of_mem _ hp)
      exact h1.symm
    have hwk := weighted_kneser_three hR2 hRstab w
    rw [hsum_w] at hwk
    have hSS_ge : weightedSumsetMax R w ≤ (SF + SF).card + (R + R).card := by
      have hfib_sum : (SF + SF).card =
          ∑ c ∈ R + R, ((SF + SF).filter (fun z => π (ψ z) = c)).card := by
        refine Finset.card_eq_sum_card_fiberwise fun z hz => ?_
        rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
        rw [map_add, map_add]
        exact Finset.mem_add.mpr ⟨π (ψ x), Finset.mem_image_of_mem _ hx,
          π (ψ y), Finset.mem_image_of_mem _ hy, rfl⟩
      rw [hfib_sum, show (R + R).card = ∑ _c ∈ R + R, 1 from by simp, ← Finset.sum_add_distrib]
      unfold weightedSumsetMax
      refine Finset.sum_le_sum fun c hc => ?_
      refine Finset.sup_le fun q hq => ?_
      rcases Finset.mem_filter.mp hq with ⟨hqRR, hqsum⟩
      rcases Finset.mem_product.mp hqRR with ⟨hq1, hq2⟩
      let F1 := SF.filter (fun p => π (ψ p) = q.1)
      let F2 := SF.filter (fun p => π (ψ p) = q.2)
      have hF1ne : F1.Nonempty := by
        rcases Finset.mem_image.mp hq1 with ⟨p, hp, hpeq⟩
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpeq⟩⟩
      have hF2ne : F2.Nonempty := by
        rcases Finset.mem_image.mp hq2 with ⟨p, hp, hpeq⟩
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpeq⟩⟩
      have hadd_sub : F1 + F2 ⊆ (SF + SF).filter (fun z => π (ψ z) = c) := by
        intro z hz
        rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
        rcases Finset.mem_filter.mp hx with ⟨hxSF, hx1⟩
        rcases Finset.mem_filter.mp hy with ⟨hySF, hy2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_add.mpr ⟨x, hxSF, y, hySF, rfl⟩, ?_⟩
        rw [map_add, map_add, hx1, hy2, hqsum]
      have hge := card_add_ge_of_inj_hom fst hF1ne hF2ne
        (hinj.mono (Finset.coe_subset.mpr ((Finset.filter_subset _ _).trans hSFsub)))
        (hinj.mono (Finset.coe_subset.mpr ((Finset.filter_subset _ _).trans hSFsub)))
      have hle := Finset.card_le_card hadd_sub
      dsimp only [w, F1, F2] at hge hle ⊢; omega
    omega
  by_contra hne_univ
  set H := addStab (T + T)
  have hK := kneser_theorem hTne hTne
  have hH_gt1 : 2 ≤ (subFin H).card := by
    by_contra hle1
    have h1 : (subFin H).card = 1 := by have := card_subFin_pos H; omega
    have hbot := (card_subFin_eq_one_iff H).mp h1
    change (T + subFin H).card + (T + subFin H).card ≤ (T + T).card + (subFin H).card at hK
    rw [hbot, subFin_bot, Finset.card_singleton] at hK
    have : (T + {0}).card = T.card := by simp
    omega
  let πH := QuotientAddGroup.mk' H
  let Tbar := T.image πH
  have hTbar_eq : Tbar = S.image (fun p => πH (ψ p)) := by
    ext r; simp only [Tbar, T, Finset.mem_image]; aesop
  have hTbar_stab : addStab (Tbar + Tbar) = ⊥ := by
    rw [← Finset.image_add]
    exact addStab_image_quot_eq_bot (T + T) rfl
  have hTbar_gen : AddSubgroup.closure (Tbar : Set (G0 ⧸ H)) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    rcases QuotientAddGroup.mk'_surjective H q with ⟨g, rfl⟩
    have hg : g ∈ AddSubgroup.closure (T : Set G0) := by rw [hgen]; trivial
    refine AddSubgroup.closure_induction
      (p := fun x _ => πH x ∈ AddSubgroup.closure (Tbar : Set (G0 ⧸ H))) ?_ ?_ ?_ ?_ hg
    · intro x hx; exact AddSubgroup.subset_closure (Finset.mem_image_of_mem πH hx)
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact AddSubgroup.add_mem _ hx hy
    · intro x _ hx; rw [map_neg]; exact AddSubgroup.neg_mem _ hx
  have hTT_card : (T + T).card = (Tbar + Tbar).card * (subFin H).card := by
    have h1 := card_add_subFin_eq_card_image_quot H (T + T)
    rw [add_subFin_eq_self (H := H) le_rfl, Finset.image_add] at h1
    exact h1
  have h0Tbar : (0 : G0 ⧸ H) ∈ Tbar := by
    have : πH 0 ∈ Tbar := Finset.mem_image_of_mem πH h0T
    simpa using this
  have hTbar_ge2 : 2 ≤ Tbar.card := by
    by_contra hlt2
    have hpos : 0 < Tbar.card := Finset.card_pos.mpr (hTne.image πH)
    have h1 : Tbar.card = 1 := by omega
    rcases Finset.card_eq_one.mp h1 with ⟨r0, hr0⟩
    have hr0_zero : r0 = 0 := by
      have : (0 : G0 ⧸ H) ∈ ({r0} : Finset _) := hr0 ▸ h0Tbar
      exact (Finset.mem_singleton.mp this).symm
    subst hr0_zero
    have hTbar_bot : AddSubgroup.closure (Tbar : Set (G0 ⧸ H)) = ⊥ := by
      rw [hr0]; simp
    rw [hTbar_gen] at hTbar_bot
    have hQ1 : Fintype.card (G0 ⧸ H) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨0, fun q => ?_⟩
      have : q ∈ (⊥ : AddSubgroup (G0 ⧸ H)) := by rw [← hTbar_bot]; trivial
      exact AddSubgroup.mem_bot.mp this
    have hTbar_univ : Tbar + Tbar = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hr0, hQ1]; simp
    apply hne_univ
    apply Finset.eq_univ_of_card
    rw [hTT_card, hTbar_univ, Finset.card_univ, card_quot_mul_card_subFin H]
  by_cases hH25 : 25 ≤ (subFin H).card
  · -- Case 1: |H| ≥ 25
    have hwk := hfiber_wk H S Subset.rfl (hTbar_eq ▸ hTbar_ge2) (hTbar_eq ▸ hTbar_stab)
    rw [← hTbar_eq] at hwk
    have hbound : 25 * (Tbar + Tbar).card ≤ (T + T).card := by
      rw [hTT_card, mul_comm]; exact Nat.mul_le_mul_left _ hH25
    omega
  · -- Case 2: 2 ≤ |H| < 25
    have hH_le24 : (subFin H).card ≤ 24 := by omega
    have hTH_card : (T + subFin H).card = Tbar.card * (subFin H).card :=
      card_add_subFin_eq_card_image_quot H T
    have hT_le_TH : T.card ≤ Tbar.card * (subFin H).card := by
      rw [← hTH_card]; exact card_le_card_add_subFin T H
    have hKn_Tbar : Tbar.card + Tbar.card ≤ (Tbar + Tbar).card + 1 :=
      kneser_trivial_stab (hTne.image πH) (hTne.image πH) hTbar_stab
    have hdef : 2 * (Tbar.card * (subFin H).card - T.card) < (subFin H).card := by
      have h1 : (2 * Tbar.card - 1) * (subFin H).card ≤ (T + T).card := by
        rw [hTT_card]; exact Nat.mul_le_mul_right _ (by omega)
      rw [Nat.sub_mul, one_mul] at h1
      have : 2 * Tbar.card * (subFin H).card = 2 * (Tbar.card * (subFin H).card) := by ring
      omega
    -- Define F = full cosets of H in T
    let F : Finset (G0 ⧸ H) := Tbar.filter (fun r => (subFin H).card ≤ (T.filter (fun x => πH x = r)).card)
    have hmissing : (Tbar \ F).card ≤ Tbar.card * (subFin H).card - T.card := by
      have hT_fib : T.card = ∑ r ∈ Tbar, (T.filter (fun x => πH x = r)).card :=
        Finset.card_eq_sum_card_fiberwise fun x hx => Finset.mem_image_of_mem πH hx
      have hle_H : ∀ r ∈ Tbar, (T.filter (fun x => πH x = r)).card ≤ (subFin H).card := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨x0, _, rfl⟩
        have hsub : T.filter (fun x => πH x = πH x0) ⊆ x0 +ᵥ subFin H := by
          intro x hx
          have hpx := (Finset.mem_filter.mp hx).2
          exact mem_vadd_add.mpr ⟨-x0 + x, mem_subFin.mpr (QuotientAddGroup.eq.mp hpx.symm), by abel⟩
        calc (T.filter (fun x => πH x = πH x0)).card ≤ (x0 +ᵥ subFin H).card := Finset.card_le_card hsub
          _ = (subFin H).card := Finset.card_vadd_finset _ _
      have hsum_diff : ∑ r ∈ Tbar, ((subFin H).card - (T.filter (fun x => πH x = r)).card) =
          Tbar.card * (subFin H).card - T.card := by
        rw [Finset.sum_tsub_distrib _ hle_H, Finset.sum_const, smul_eq_mul, hT_fib]
      rw [← hsum_diff]
      have hsub_sdiff : Tbar \ F ⊆ Tbar := Finset.sdiff_subset
      calc (Tbar \ F).card = ∑ _r ∈ Tbar \ F, 1 := by simp
        _ ≤ ∑ r ∈ Tbar \ F, ((subFin H).card - (T.filter (fun x => πH x = r)).card) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rcases Finset.mem_sdiff.mp hr with ⟨hrT, hrF⟩
          have hlt : (T.filter (fun x => πH x = r)).card < (subFin H).card := by
            by_contra hge; exact hrF (Finset.mem_filter.mpr ⟨hrT, by omega⟩)
          omega
        _ ≤ ∑ r ∈ Tbar, ((subFin H).card - (T.filter (fun x => πH x = r)).card) :=
          Finset.sum_le_sum_of_subset hsub_sdiff
    have hTF_le : (Tbar \ F).card ≤ 11 := by omega
    let SF : Finset E := S.filter (fun p => πH (ψ p) ∈ F)
    have hSF_card_ge : k - 288 ≤ SF.card := by
      have hcompl : (S \ SF).card ≤ (Tbar \ F).card * (subFin H).card + 1 := by
        have h1 : (S \ SF).card ≤ ((T.filter (fun x => πH x ∈ Tbar \ F)).card) + 1 := by
          -- At most one pair of elements in S shares the same ψ-value (since |T| = |S| - 1)!
          have hfib : (S \ SF).card + SF.card = S.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
          have himg_SF : SF.image ψ = T.filter (fun x => πH x ∈ F) := by
            ext x; simp only [SF, T, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨p, ⟨hpS, hpF⟩, rfl⟩; exact ⟨⟨p, hpS, rfl⟩, hpF⟩
            · rintro ⟨⟨p, hpS, rfl⟩, hpF⟩; exact ⟨p, ⟨hpS, hpF⟩, rfl⟩
          have hT_split : (T.filter (fun x => πH x ∈ F)).card +
              (T.filter (fun x => πH x ∈ Tbar \ F)).card = T.card := by
            have hdisj : Disjoint (T.filter (fun x => πH x ∈ F))
                (T.filter (fun x => πH x ∈ Tbar \ F)) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).2).2 (Finset.mem_filter.mp hx1).2
            rw [← Finset.card_union_of_disjoint hdisj]
            congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
            · intro hx
              by_cases hF : πH x ∈ F
              · exact Or.inl ⟨hx, hF⟩
              · exact Or.inr ⟨hx, Finset.mem_image_of_mem πH hx, hF⟩
          have hle_SF : (SF.image ψ).card ≤ SF.card := Finset.card_image_le
          rw [himg_SF] at hle_SF
          omega
        have h2 : (T.filter (fun x => πH x ∈ Tbar \ F)).card ≤ (Tbar \ F).card * (subFin H).card := by
          have hfib := Finset.card_eq_sum_card_fiberwise (f := πH)
            (s := T.filter (fun x => πH x ∈ Tbar \ F)) (t := Tbar \ F)
            (fun x hx => (Finset.mem_filter.mp hx).2)
          rw [hfib, ← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun r hr => ?_
          have hsub : (T.filter (fun x => πH x ∈ Tbar \ F)).filter (fun x => πH x = r) ⊆
              T.filter (fun x => πH x = r) :=
            Finset.filter_subset_filter _ (Finset.filter_subset _ _)
          rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hr).1 with ⟨x0, _, rfl⟩
          have hsub2 : T.filter (fun x => πH x = πH x0) ⊆ x0 +ᵥ subFin H := by
            intro x hx
            exact mem_vadd_add.mpr
              ⟨-x0 + x, mem_subFin.mpr (QuotientAddGroup.eq.mp (Finset.mem_filter.mp hx).2.symm), by abel⟩
          calc ((T.filter (fun x => πH x ∈ Tbar \ F)).filter (fun x => πH x = πH x0)).card
              ≤ (T.filter (fun x => πH x = πH x0)).card := Finset.card_le_card hsub
            _ ≤ (x0 +ᵥ subFin H).card := Finset.card_le_card hsub2
            _ = (subFin H).card := Finset.card_vadd_finset _ _
        omega
      have hsplit : (S \ SF).card + SF.card = S.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun p => πH (ψ p) ∈ F) S)
      have hmul : (Tbar \ F).card * (subFin H).card ≤ 11 * 24 := Nat.mul_le_mul hTF_le hH_le24
      omega
    have hF_img : SF.image (fun p => πH (ψ p)) = F := by
      ext r; simp only [SF, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨_, hpF⟩, rfl⟩; exact hpF
      · intro hrF
        have hrTbar : r ∈ Tbar := (Finset.mem_filter.mp hrF).1
        rw [hTbar_eq] at hrTbar
        rcases Finset.mem_image.mp hrTbar with ⟨p, hpS, rfl⟩
        exact ⟨p, ⟨hpS, hrF⟩, rfl⟩
    have hF_ne : F.Nonempty := by
      have : SF.Nonempty := Finset.card_pos.mp (by omega)
      rw [← hF_img]; exact this.image _
    have hSF_le_FH : SF.card ≤ F.card * (subFin H).card + 1 := by
      have h1 : (SF.image ψ).card ≤ F.card * (subFin H).card := by
        have himg_sub : SF.image ψ ⊆ T.filter (fun x => πH x ∈ F) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ψ (Finset.mem_filter.mp hp).1,
            (Finset.mem_filter.mp hp).2⟩
        have hfib := Finset.card_eq_sum_card_fiberwise (f := πH)
          (s := T.filter (fun x => πH x ∈ F)) (t := F)
          (fun x hx => (Finset.mem_filter.mp hx).2)
        calc (SF.image ψ).card ≤ (T.filter (fun x => πH x ∈ F)).card := Finset.card_le_card himg_sub
          _ = ∑ r ∈ F, ((T.filter (fun x => πH x ∈ F)).filter (fun x => πH x = r)).card := hfib
          _ ≤ ∑ _r ∈ F, (subFin H).card := by
            refine Finset.sum_le_sum fun r hr => ?_
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hr).1 with ⟨x0, _, rfl⟩
            have hsub : ((T.filter (fun x => πH x ∈ F)).filter (fun x => πH x = πH x0)) ⊆
                x0 +ᵥ subFin H := fun x hx =>
              mem_vadd_add.mpr
                ⟨-x0 + x, mem_subFin.mpr (QuotientAddGroup.eq.mp (Finset.mem_filter.mp hx).2.symm), by abel⟩
            exact (Finset.card_le_card hsub).trans (by rw [Finset.card_vadd_finset])
          _ = F.card * (subFin H).card := by rw [Finset.sum_const, smul_eq_mul]
      have hdiff : S.card - T.card ≤ 1 := by omega
      have hsf_diff : SF.card - (SF.image ψ).card ≤ S.card - T.card := by
        have hsub : SF.image ψ ⊆ T := Finset.image_subset_image (Finset.filter_subset _ _)
        have hdisj : Disjoint (SF.image ψ) ((S \ SF).image ψ) → True := fun _ => trivial
        -- Even cleaner: |S| - |S.image ψ| = sum_{x ∈ T} (|fiber(x)| - 1) ≥ sum_{x ∈ SF.image ψ} (|fiber(x)| - 1) = |SF| - |SF.image ψ|
        have hSfib : S.card = ∑ x ∈ T, (S.filter (fun p => ψ p = x)).card :=
          Finset.card_eq_sum_card_fiberwise fun p hp => Finset.mem_image_of_mem ψ hp
        have hSFfib : SF.card = ∑ x ∈ SF.image ψ, (SF.filter (fun p => ψ p = x)).card :=
          Finset.card_eq_sum_card_fiberwise fun p hp => Finset.mem_image_of_mem ψ hp
        have hge1_T : ∀ x ∈ T, 1 ≤ (S.filter (fun p => ψ p = x)).card := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
        have hge1_SF : ∀ x ∈ SF.image ψ, 1 ≤ (SF.filter (fun p => ψ p = x)).card := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
        have h1' : SF.card - (SF.image ψ).card =
            ∑ x ∈ SF.image ψ, ((SF.filter (fun p => ψ p = x)).card - 1) := by
          rw [Finset.sum_tsub_distrib _ hge1_SF, Finset.sum_const, smul_eq_mul, mul_one, hSFfib]
        have h2' : S.card - T.card =
            ∑ x ∈ T, ((S.filter (fun p => ψ p = x)).card - 1) := by
          rw [Finset.sum_tsub_distrib _ hge1_T, Finset.sum_const, smul_eq_mul, mul_one, hSfib]
        rw [h1', h2']
        refine (Finset.sum_le_sum fun x _ => Nat.sub_le_sub_right
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))) 1).trans
          (Finset.sum_le_sum_of_subset hsub)
      omega
    by_cases hFF_big : 49 * F.card ≤ 25 * (F + F).card
    · -- Subcase 2a: |F + F| ≥ (49 / 25) |F|
      have hSS_ge_FF : (2 * (subFin H).card - 1) * (F + F).card ≤ (S + S).card := by
        have hfib_sum : (SF + SF).card =
            ∑ c ∈ F + F, ((SF + SF).filter (fun z => πH (ψ z) = c)).card := by
          refine Finset.card_eq_sum_card_fiberwise fun z hz => ?_
          rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
          rw [map_add, map_add]
          exact Finset.mem_add.mpr ⟨πH (ψ x), (Finset.mem_filter.mp hx).2,
            πH (ψ y), (Finset.mem_filter.mp hy).2, rfl⟩
        have hle_SS : (SF + SF).card ≤ (S + S).card :=
          Finset.card_le_card (Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        refine le_trans ?_ hle_SS
        rw [hfib_sum, mul_comm, ← Finset.sum_const_nat (m := 2 * (subFin H).card - 1) (fun _ _ => rfl)]
        refine Finset.sum_le_sum fun c hc => ?_
        rcases Finset.mem_add.mp hc with ⟨r1, hr1, r2, hr2, rfl⟩
        let F1 := SF.filter (fun p => πH (ψ p) = r1)
        let F2 := SF.filter (fun p => πH (ψ p) = r2)
        have hF1_ge : (subFin H).card ≤ F1.card := by
          have h1 := (Finset.mem_filter.mp hr1).2
          have hsub : T.filter (fun x => πH x = r1) ⊆ F1.image ψ := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxT, hxr1⟩
            rcases Finset.mem_image.mp hxT with ⟨p, hpS, rfl⟩
            exact Finset.mem_image_of_mem ψ (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨hpS, hxr1.symm ▸ hr1⟩, hxr1⟩)
          exact h1.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
        have hF2_ge : (subFin H).card ≤ F2.card := by
          have h1 := (Finset.mem_filter.mp hr2).2
          have hsub : T.filter (fun x => πH x = r2) ⊆ F2.image ψ := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxT, hxr2⟩
            rcases Finset.mem_image.mp hxT with ⟨p, hpS, rfl⟩
            exact Finset.mem_image_of_mem ψ (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨hpS, hxr2.symm ▸ hr2⟩, hxr2⟩)
          exact h1.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
        have hF1ne : F1.Nonempty := Finset.card_pos.mp (by omega)
        have hF2ne : F2.Nonempty := Finset.card_pos.mp (by omega)
        have hadd_sub : F1 + F2 ⊆ (SF + SF).filter (fun z => πH (ψ z) = r1 + r2) := by
          intro z hz
          rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_add.mpr ⟨x, (Finset.mem_filter.mp hx).1, y, (Finset.mem_filter.mp hy).1, rfl⟩,
             by rw [map_add, map_add, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]⟩
        have hge := card_add_ge_of_inj_hom fst hF1ne hF2ne
          (hinj.mono (Finset.coe_subset.mpr ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))))
          (hinj.mono (Finset.coe_subset.mpr ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))))
        have hle := Finset.card_le_card hadd_sub
        omega
      -- 2 |H| - 1 ≥ (3/2) |H| and |F + F| ≥ (49/25) |F| and |F| |H| ≥ SF - 1 ≥ k - 289
      have h3H : 3 * (subFin H).card ≤ 2 * (2 * (subFin H).card - 1) := by omega
      have h1 : 3 * (subFin H).card * (F + F).card ≤ 2 * (S + S).card := by nlinarith
      have h2 : 147 * (F.card * (subFin H).card) ≤ 50 * (S + S).card := by nlinarith
      omega
    · -- Subcase 2b: 25 * |F + F| < 49 * |F|
      set KF := addStab (F + F)
      have hKnF := kneser_theorem hF_ne hF_ne
      let πKF := QuotientAddGroup.mk' KF
      set mF := (F.image πKF).card
      have hFKF_card : (F + subFin KF).card = mF * (subFin KF).card :=
        card_add_subFin_eq_card_image_quot KF F
      have hF_le_FKF : F.card ≤ mF * (subFin KF).card := by
        rw [← hFKF_card]; exact card_le_card_add_subFin F KF
      have hKF_pos : 1 ≤ (subFin KF).card := card_subFin_pos KF
      have hmF_pos : 1 ≤ mF := Finset.card_pos.mpr (hF_ne.image πKF)
      have hmF_le24 : mF ≤ 24 := by
        change (F + subFin KF).card + (F + subFin KF).card ≤ (F + F).card + (subFin KF).card at hKnF
        rw [hFKF_card] at hKnF
        have hFF_lt : 25 * (F + F).card < 49 * F.card := by omega
        have h1 : (2 * mF - 1) * (subFin KF).card ≤ (F + F).card := by
          rw [Nat.sub_mul, one_mul, mul_assoc]; omega
        have h2 : (2 * mF - 1) + 1 = 2 * mF := by omega
        nlinarith only [h1, h2, hF_le_FKF, hFF_lt, hKF_pos, hmF_pos]
      let KF' : AddSubgroup G0 := KF.comap πH
      have hKF'_ne_top : KF' ≠ ⊤ := by
        intro htop
        have hKF_top : KF = ⊤ := by
          rw [eq_top_iff]
          intro q _
          rcases QuotientAddGroup.mk'_surjective H q with ⟨g, rfl⟩
          have : g ∈ KF' := by rw [htop]; trivial
          exact this
        have hFF_univ : F + F = Finset.univ := by
          ext q; simp only [Finset.mem_univ, iff_true]
          rcases hF_ne with ⟨f0, hf0⟩
          have hf00 : f0 + f0 ∈ F + F := Finset.mem_add.mpr ⟨f0, hf0, f0, hf0, rfl⟩
          have hmem : q - (f0 + f0) ∈ KF := by rw [hKF_top]; trivial
          have := (hmem (f0 + f0)).mp hf00
          simpa using this
        have hTbar_univ : Tbar + Tbar = Finset.univ := by
          apply Subset.antisymm (Finset.subset_univ _)
          rw [← hFF_univ]
          exact Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        apply hne_univ
        apply Finset.eq_univ_of_card
        rw [hTT_card, hTbar_univ, Finset.card_univ, card_quot_mul_card_subFin H]
      by_cases hmF1 : mF = 1
      · -- mF = 1: F lies in a single coset a0 + KF; pick xout ∈ Tbar \ (a0 + KF)
        rcases Finset.card_eq_one.mp hmF1 with ⟨q0, hq0⟩
        rcases hF_ne with ⟨a0, ha0⟩
        have hq0_eq : πKF a0 = q0 := by
          have : πKF a0 ∈ ({q0} : Finset _) := hq0 ▸ Finset.mem_image_of_mem πKF ha0
          exact Finset.mem_singleton.mp this
        have hex_out : ∃ xout ∈ Tbar, πKF xout ≠ q0 := by
          by_contra hall
          push Not at hall
          have hq0_zero : q0 = 0 := by
            have := hall 0 h0Tbar
            simpa using this.symm
          have hTbar_le_KF : AddSubgroup.closure (Tbar : Set (G0 ⧸ H)) ≤ KF := by
            rw [AddSubgroup.closure_le]
            intro r hr
            have h1 : πKF r = 0 := (hall r hr).trans hq0_zero
            exact (QuotientAddGroup.eq_zero_iff r).mp h1
          rw [hTbar_gen, top_le_iff] at hTbar_le_KF
          apply hKF'_ne_top
          rw [eq_top_iff]
          intro g _
          show πH g ∈ KF
          rw [hTbar_le_KF]; trivial
        rcases hex_out with ⟨xout, hxout_Tbar, hxout_ne⟩
        rw [hTbar_eq] at hxout_Tbar
        rcases Finset.mem_image.mp hxout_Tbar with ⟨pout, hpoutS, hpout_eq⟩
        have hdisj_SF : Disjoint (SF + SF) (pout +ᵥ SF) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          rcases Finset.mem_add.mp hz1 with ⟨x, hx, y, hy, rfl⟩
          rcases mem_vadd_add.mp hz2 with ⟨w, hw, hzw⟩
          have h1 : πKF (πH (ψ (x + y))) = q0 + q0 := by
            rw [map_add, map_add, map_add]
            have hxF := (Finset.mem_filter.mp hx).2
            have hyF := (Finset.mem_filter.mp hy).2
            have hxq : πKF (πH (ψ x)) = q0 := Finset.mem_singleton.mp (hq0 ▸ Finset.mem_image_of_mem πKF hxF)
            have hyq : πKF (πH (ψ y)) = q0 := Finset.mem_singleton.mp (hq0 ▸ Finset.mem_image_of_mem πKF hyF)
            rw [hxq, hyq]
          have h2 : πKF (πH (ψ (pout + w))) = πKF xout + q0 := by
            rw [map_add, map_add, map_add, hpout_eq]
            have hwF := (Finset.mem_filter.mp hw).2
            have hwq : πKF (πH (ψ w)) = q0 := Finset.mem_singleton.mp (hq0 ▸ Finset.mem_image_of_mem πKF hwF)
            rw [hwq]
          rw [hzw] at h2
          exact hxout_ne (add_right_cancel (h2.symm.trans h1))
        have hSF_ne : SF.Nonempty := Finset.card_pos.mp (by omega)
        have h2SF := card_add_ge_of_inj_hom fst hSF_ne hSF_ne
          (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
          (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
        have hsub_SS : (SF + SF) ∪ (pout +ᵥ SF) ⊆ S + S := by
          refine Finset.union_subset
            (Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
          intro z hz
          rcases mem_vadd_add.mp hz with ⟨w, hw, rfl⟩
          exact Finset.mem_add.mpr ⟨pout, hpoutS, w, (Finset.mem_filter.mp hw).1, rfl⟩
        have hc := Finset.card_le_card hsub_SS
        rw [Finset.card_union_of_disjoint hdisj_SF, Finset.card_vadd_finset] at hc
        omega
      · -- 2 ≤ mF ≤ 24: apply hfiber_wk to (KF', SF)!
        have hmF2 : 2 ≤ mF := by omega
        let πKF' := QuotientAddGroup.mk' KF'
        let R := SF.image (fun p => πKF' (ψ p))
        -- Canonical isomorphism (G0 ⧸ KF') ≃+ ((G0 ⧸ H) ⧸ KF) sending πKF' g ↦ πKF (πH g)
        let φ : G0 ⧸ KF' →+ (G0 ⧸ H) ⧸ KF :=
          QuotientAddGroup.lift KF' (πKF.comp πH) (fun g hg => (QuotientAddGroup.eq_zero_iff _).mpr hg)
        have hφ_inj : Function.Injective φ := by
          rw [injective_iff_map_eq_zero]
          intro q hq
          rcases QuotientAddGroup.mk'_surjective KF' q with ⟨g, rfl⟩
          have h1 : πKF (πH g) = 0 := hq
          have h2 : πH g ∈ KF := (QuotientAddGroup.eq_zero_iff _).mp h1
          exact (QuotientAddGroup.eq_zero_iff g).mpr h2
        have hφR : R.image φ = F.image πKF := by
          ext y
          simp only [R, Finset.mem_image, ← hF_img]
          constructor
          · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
            exact ⟨πH (ψ p), ⟨p, hp, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
            exact ⟨πKF' (ψ p), ⟨p, hp, rfl⟩, rfl⟩
        have hR_card : R.card = mF := by
          rw [← Finset.card_image_of_injective R hφ_inj, hφR]
        have hR_stab : addStab (R + R) = ⊥ := by
          have hFF_stab : addStab (F.image πKF + F.image πKF) = ⊥ := by
            rw [← Finset.image_add]
            exact addStab_image_quot_eq_bot (F + F) rfl
          rw [eq_bot_iff]
          intro g hg
          have hφg : φ g ∈ addStab (F.image πKF + F.image πKF) := by
            rw [← hφR, ← Finset.image_add]
            apply mem_addStab_of_subset
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            rw [← map_add]
            exact Finset.mem_image_of_mem φ ((hg x).mp hx)
          rw [hFF_stab, AddSubgroup.mem_bot] at hφg
          exact AddSubgroup.mem_bot.mpr (hφ_inj (hφg.trans (map_zero φ).symm))
        have hwk : 3 * SF.card ≤ (SF + SF).card + (R + R).card :=
          hfiber_wk KF' SF (Finset.filter_subset _ _) (by rw [hR_card]; exact hmF2) hR_stab
        have hRR_le : (R + R).card ≤ 24 * 24 :=
          (Finset.card_image₂_le (f := (· + ·)) R R).trans (by rw [hR_card]; exact Nat.mul_le_mul hmF_le24 hmF_le24)
        have hSFSF_le : (SF + SF).card ≤ (S + S).card :=
          Finset.card_le_card (Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        omega

/-- Helper: if `Y : Finset ℤ` has `Y.gcd (fun y => y.natAbs) = 1`, then `(Y.image Int.cast : Finset (ZMod M))`
generates `ZMod M`. -/
private lemma zmod_closure_eq_top_of_gcd_one {M : ℕ} [NeZero M] {Y : Finset ℤ}
    (hgcd : Y.gcd (fun y => y.natAbs) = 1) :
    AddSubgroup.closure ((Y.image (Int.cast : ℤ → ZMod M) : Finset (ZMod M)) : Set (ZMod M)) = ⊤ := by
  set Gc := AddSubgroup.closure ((Y.image (Int.cast : ℤ → ZMod M) : Finset (ZMod M)) : Set (ZMod M))
  have h1_mem : (1 : ZMod M) ∈ Gc := by
    have hrec : ∀ S' : Finset ℤ, S' ⊆ Y → ((S'.gcd (fun y => y.natAbs) : ℕ) : ZMod M) ∈ Gc := by
      intro S'
      induction S' using Finset.induction_on with
      | empty => intro _; simp
      | insert a t hat ih =>
        intro htY
        rw [Finset.gcd_insert]
        have haY : a ∈ Y := htY (Finset.mem_insert_self a t)
        have ha_mem : (a : ZMod M) ∈ Gc :=
          AddSubgroup.subset_closure (Finset.mem_image_of_mem _ haY)
        have hanat_mem : ((a.natAbs : ℕ) : ZMod M) ∈ Gc := by
          rcases Int.natAbs_eq a with heq | heq
          · have hcast : ((a.natAbs : ℕ) : ZMod M) = (a : ZMod M) := by
              have := congrArg (Int.cast : ℤ → ZMod M) heq.symm
              simpa using this
            rwa [hcast]
          · have hcast : ((a.natAbs : ℕ) : ZMod M) = -(a : ZMod M) := by
              have := congrArg (Int.cast : ℤ → ZMod M) heq
              have : (a : ZMod M) = -((a.natAbs : ℕ) : ZMod M) := by simpa using this
              exact (neg_eq_iff_eq_neg.mpr this).symm
            rw [hcast]; exact AddSubgroup.neg_mem _ ha_mem
        have ht_mem := ih (fun x hx => htY (Finset.mem_insert_of_mem hx))
        have hbez := Nat.gcd_eq_gcd_ab a.natAbs (t.gcd (fun y => y.natAbs))
        have hcast : ((Nat.gcd a.natAbs (t.gcd (fun y => y.natAbs)) : ℕ) : ZMod M) =
            (Nat.gcdA a.natAbs (t.gcd (fun y => y.natAbs))) • ((a.natAbs : ℕ) : ZMod M) +
            (Nat.gcdB a.natAbs (t.gcd (fun y => y.natAbs))) • ((t.gcd (fun y => y.natAbs) : ℕ) : ZMod M) := by
          have := congrArg (Int.cast : ℤ → ZMod M) hbez
          simpa [zsmul_eq_mul, mul_comm] using this
        change ((Nat.gcd a.natAbs (t.gcd (fun y => y.natAbs)) : ℕ) : ZMod M) ∈ Gc
        rw [hcast]
        exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ hanat_mem _)
          (AddSubgroup.zsmul_mem _ ht_mem _)
    simpa [hgcd] using hrec Y Subset.rfl
  rw [eq_top_iff]
  intro x _
  have hx : x = x.val • (1 : ZMod M) := by simp [nsmul_eq_mul]
  rw [hx]
  exact AddSubgroup.nsmul_mem _ h1_mem x.val

/-- **Freiman 3k - 4 in ℤ (for `|Y| ≥ 20000` and `|Y + Y| < 2.89 |Y|`)**:
if `0, L ∈ Y ⊆ [0, L]` with `gcd Y = 1`, `|Y| ≥ 20000`, and `100 * |Y + Y| < 289 * |Y|`,
then `|Y| + L ≤ |Y + Y|`. -/
private lemma freiman_int_of_lt_289 {Y : Finset ℤ} {L : ℤ}
    (hL : 1 ≤ L) (h0Y : (0 : ℤ) ∈ Y) (hLY : L ∈ Y)
    (hbound : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ L)
    (hgcd : Y.gcd (fun y => y.natAbs) = 1)
    (hk : 20000 ≤ Y.card)
    (hdbl : 100 * (Y + Y).card < 289 * Y.card) :
    Y.card + L.toNat ≤ (Y + Y).card := by
  classical
  set M := L.toNat
  have hML : (M : ℤ) = L := Int.toNat_of_nonneg (by omega)
  have : NeZero M := ⟨by omega⟩
  let ψ : ℤ →+ ZMod M := Int.castAddHom (ZMod M)
  have hTcard : (Y.image ψ).card = Y.card - 1 := by
    have hLY_cast : (L : ZMod M) = (0 : ZMod M) := by rw [← hML]; simp
    have hsub : Y.image ψ = (Y.erase L).image ψ := by
      ext x; simp only [Finset.mem_image, Finset.mem_erase, ψ, Int.coe_castAddHom]
      constructor
      · rintro ⟨y, hy, rfl⟩
        by_cases hyL : y = L
        · exact ⟨0, ⟨by omega, h0Y⟩, by rw [hyL, hLY_cast]; simp⟩
        · exact ⟨y, ⟨hyL, hy⟩, rfl⟩
      · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    rw [hsub, Finset.card_image_of_injOn, Finset.card_erase_of_mem hLY]
    intro y1 hy1 y2 hy2 hcast
    rcases Finset.mem_erase.mp hy1 with ⟨hy1L, hy1Y⟩
    rcases Finset.mem_erase.mp hy2 with ⟨hy2L, hy2Y⟩
    have hb1 := hbound y1 hy1Y
    have hb2 := hbound y2 hy2Y
    have hy1lt : y1 < L := lt_of_le_of_ne hb1.2 hy1L
    have hy2lt : y2 < L := lt_of_le_of_ne hb2.2 hy2L
    have hdvd : (M : ℤ) ∣ (y1 - y2) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      change (y1 : ZMod M) = (y2 : ZMod M) at hcast
      simp [hcast]
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hqne
      rcases lt_or_gt_of_ne hqne with h | h
      · have : q ≤ -1 := by omega
        nlinarith only [this, hq, hb1.1, hy1lt, hb2.1, hy2lt, hML, hL]
      · have : 1 ≤ q := by omega
        nlinarith only [this, hq, hb1.1, hy1lt, hb2.1, hy2lt, hML, hL]
    subst hq0; omega
  have hTT_le : (Y.image ψ + Y.image ψ).card + Y.card ≤ (Y + Y).card := by
    set T := Y.image ψ
    have hfib : (Y + Y).card = ∑ c ∈ T + T, ((Y + Y).filter (fun z => ψ z = c)).card := by
      refine Finset.card_eq_sum_card_fiberwise fun z hz => ?_
      rcases Finset.mem_add.mp hz with ⟨y1, hy1, y2, hy2, rfl⟩
      rw [map_add]
      exact Finset.mem_add.mpr ⟨ψ y1, Finset.mem_image_of_mem _ hy1,
        ψ y2, Finset.mem_image_of_mem _ hy2, rfl⟩
    have h0T' : (0 : ZMod M) ∈ T := Finset.mem_image.mpr ⟨0, h0Y, map_zero ψ⟩
    have hT_sub_TT : T ⊆ T + T := fun x hx =>
      Finset.mem_add.mpr ⟨x, hx, 0, h0T', add_zero x⟩
    have hpt : ∀ c ∈ T + T,
        1 + (if c ∈ T then 1 else 0) + (if c = 0 then 1 else 0) ≤
          ((Y + Y).filter (fun z => ψ z = c)).card := by
      intro c hc
      by_cases hc0 : c = 0
      · subst hc0
        simp only [h0T', ↓reduceIte]
        have hsub3 : ({0, L, L + L} : Finset ℤ) ⊆ (Y + Y).filter (fun z => ψ z = 0) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · rcases hz with hz | hz | hz
            · rw [hz]; exact Finset.mem_add.mpr ⟨0, h0Y, 0, h0Y, add_zero 0⟩
            · rw [hz]; exact Finset.mem_add.mpr ⟨0, h0Y, L, hLY, zero_add L⟩
            · rw [hz]; exact Finset.mem_add.mpr ⟨L, hLY, L, hLY, rfl⟩
          · rcases hz with hz | hz | hz
            · rw [hz]; simp [ψ]
            · rw [hz]; change (L : ZMod M) = 0; rw [← hML]; simp
            · rw [hz]; change ((L + L : ℤ) : ZMod M) = 0; rw [Int.cast_add, ← hML]; simp
        have hcard3 : ({0, L, L + L} : Finset ℤ).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp only [Finset.mem_singleton]; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
        have hle := Finset.card_le_card hsub3
        omega
      · by_cases hcT : c ∈ T
        · simp only [hcT, hc0, ↓reduceIte, add_zero]
          rcases Finset.mem_image.mp hcT with ⟨y, hyY, hyc⟩
          have hsub2 : ({y, y + L} : Finset ℤ) ⊆ (Y + Y).filter (fun z => ψ z = c) := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            refine Finset.mem_filter.mpr ⟨?_, ?_⟩
            · rcases hz with hz | hz
              · rw [hz]; exact Finset.mem_add.mpr ⟨y, hyY, 0, h0Y, add_zero y⟩
              · rw [hz]; exact Finset.mem_add.mpr ⟨y, hyY, L, hLY, rfl⟩
            · rcases hz with hz | hz
              · rw [hz]; exact hyc
              · rw [hz, map_add, hyc]; change c + (L : ZMod M) = c; rw [← hML]; simp
          have hcard2 : ({y, y + L} : Finset ℤ).card = 2 := by
            rw [Finset.card_insert_of_notMem, Finset.card_singleton]
            simp only [Finset.mem_singleton]; omega
          have hle := Finset.card_le_card hsub2
          omega
        · simp only [hcT, hc0, ↓reduceIte, add_zero]
          rcases Finset.mem_add.mp hc with ⟨c1, hc1, c2, hc2, rfl⟩
          rcases Finset.mem_image.mp hc1 with ⟨y1, hy1, rfl⟩
          rcases Finset.mem_image.mp hc2 with ⟨y2, hy2, rfl⟩
          exact Finset.card_pos.mpr ⟨y1 + y2, Finset.mem_filter.mpr
            ⟨Finset.mem_add.mpr ⟨y1, hy1, y2, hy2, rfl⟩, map_add ψ y1 y2⟩⟩
    have hsum := Finset.sum_le_sum hpt
    rw [← hfib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT_sub_TT,
      Nat.cast_id, Finset.sum_ite_eq' (T + T) 0 (fun _ => (1 : ℕ)),
      if_pos (hT_sub_TT h0T')] at hsum
    omega
  have hfull := int_graph_quotient_full (AddMonoidHom.id ℤ) (S := Y) (ψ := ψ)
    hk
    (Finset.mem_image.mpr ⟨0, h0Y, map_zero ψ⟩)
    (fun _ _ _ _ h => h)
    (by simpa [ψ] using zmod_closure_eq_top_of_gcd_one (M := M) hgcd)
    hTcard hTT_le hdbl
  have huniv_card : (Y.image ψ + Y.image ψ).card = M := by
    rw [hfull, Finset.card_univ, ZMod.card M]
  omega

/-- **Graph Freiman 3k - 4 in `ℤ × A`**: if `Y ⊆ [0, L]` has `0, L ∈ Y`, `gcd Y = 1`, `|Y| ≥ 20000`,
`s : ℤ → A` (`s 0 = 0`) into a finite abelian group `A`, and `S = {(y, s y) | y ∈ Y}` satisfies
`100 * |S + S| < 289 * |Y|`, then `s` is linear on `Y`: `∃ d : A, ∀ y ∈ Y, s y = y • d`. -/
private lemma graph_freiman_int_prod {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {Y : Finset ℤ} {L : ℤ} {s : ℤ → A}
    (hL : 1 ≤ L) (h0Y : (0 : ℤ) ∈ Y) (hLY : L ∈ Y)
    (hbound : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ L)
    (hgcd : Y.gcd (fun y => y.natAbs) = 1)
    (hs0 : s 0 = 0)
    (hk : 20000 ≤ Y.card)
    (hdbl : 100 * (Y.image (fun y => (y, s y)) + Y.image (fun y => (y, s y))).card < 289 * Y.card) :
    ∃ d : A, ∀ y ∈ Y, s y = y • d := by
  classical
  set M := L.toNat
  have hML : (M : ℤ) = L := Int.toNat_of_nonneg (by omega)
  have : NeZero M := ⟨by omega⟩
  let S : Finset (ℤ × A) := Y.image (fun y => (y, s y))
  have hScard : S.card = Y.card :=
    Finset.card_image_of_injective Y (fun _ _ h => congrArg Prod.fst h)
  let N : AddSubgroup (ℤ × A) := AddSubgroup.zmultiples (L, s L)
  let Γ := (ℤ × A) ⧸ N
  let mkΓ : ℤ × A →+ Γ := QuotientAddGroup.mk' N
  let eΓ : Fin M × A ≃ Γ :=
    Equiv.ofBijective (fun p => mkΓ ((p.1 : ℤ), p.2)) (by
      constructor
      · intro ⟨i1, a1⟩ ⟨i2, a2⟩ heq
        have hmem : -((i1 : ℤ), a1) + ((i2 : ℤ), a2) ∈ N := QuotientAddGroup.eq.mp heq
        rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨q, hq⟩
        have h1 : q * L = (i2 : ℤ) - (i1 : ℤ) := by
          have := congrArg Prod.fst hq
          simp only [Prod.smul_fst, zsmul_eq_mul, Int.cast_id, Prod.fst_add, Prod.fst_neg] at this
          linarith
        have hi1 : (i1 : ℤ) < L := by rw [← hML]; exact_mod_cast i1.2
        have hi2 : (i2 : ℤ) < L := by rw [← hML]; exact_mod_cast i2.2
        have hq0 : q = 0 := by
          by_contra hqne
          rcases lt_or_gt_of_ne hqne with h | h
          · have : q ≤ -1 := by omega
            nlinarith only [this, h1, hi1, hi2, hL]
          · have : 1 ≤ q := by omega
            nlinarith only [this, h1, hi1, hi2, hL]
        subst hq0
        have hi : i1 = i2 := Fin.ext (by omega)
        have ha : a1 = a2 := by
          have := congrArg Prod.snd hq
          simp only [zero_zsmul, Prod.snd_add, Prod.snd_neg] at this
          exact eq_of_neg_add_eq_zero this.symm
        exact Prod.ext hi ha
      · intro g
        rcases QuotientAddGroup.mk'_surjective N g with ⟨⟨x, a⟩, rfl⟩
        let q : ℤ := x / L
        let r : ℤ := x % L
        have hr_nn : 0 ≤ r := Int.emod_nonneg x (by omega)
        have hr_lt : r < L := Int.emod_lt_of_pos x (by omega)
        refine ⟨(⟨r.toNat, by omega⟩, a - q • s L), ?_⟩
        change QuotientAddGroup.mk ((r.toNat : ℤ), a - q • s L) = QuotientAddGroup.mk (x, a)
        rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        refine ⟨q, ?_⟩
        apply Prod.ext
        · have hdiv := Int.mul_ediv_add_emod x L
          have hrt : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
          simp only [Prod.smul_fst, zsmul_eq_mul, Int.cast_id, Prod.fst_add, Prod.fst_neg, hrt]
          linarith
        · simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_neg]
          abel)
  have : Fintype Γ := Fintype.ofEquiv (Fin M × A) eΓ
  let E := AddSubgroup.closure (S : Set (ℤ × A))
  let SE' : Finset E := Y.attach.image (fun y => ⟨(y.1, s y.1),
    AddSubgroup.subset_closure (Finset.mem_image_of_mem _ y.2)⟩)
  let G0 : AddSubgroup Γ := AddSubgroup.closure ((S.image mkΓ : Finset Γ) : Set Γ)
  have : Fintype G0 := Fintype.ofFinite G0
  have hmk_mem : ∀ x ∈ E, mkΓ x ∈ G0 := by
    intro x hx
    refine AddSubgroup.closure_induction (p := fun z _ => mkΓ z ∈ G0) ?_ ?_ ?_ ?_ hx
    · intro z hz; exact AddSubgroup.subset_closure (Finset.mem_image_of_mem mkΓ hz)
    · rw [map_zero]; exact G0.zero_mem
    · intro a b _ _ ha hb; rw [map_add]; exact G0.add_mem ha hb
    · intro a _ ha; rw [map_neg]; exact G0.neg_mem ha
  let fstE : E →+ ℤ :=
    { toFun := fun p => p.1.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ψE : E →+ G0 :=
    { toFun := fun p => ⟨mkΓ p.1, hmk_mem p.1 p.2⟩
      map_zero' := Subtype.ext (map_zero mkΓ)
      map_add' := fun x y => Subtype.ext (map_add mkΓ x.1 y.1) }
  have hSE'_card : SE'.card = Y.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro y1 y2 h
    exact Subtype.ext (congrArg (fun p : E => p.1.1) h)
  have hSE'_val : SE'.image (Subtype.val : E → ℤ × A) = S := by
    ext p; simp only [SE', S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    aesop
  have hSE'2_card : (SE' + SE').card = (S + S).card := by
    have hinj_val : Function.Injective (Subtype.val : E → ℤ × A) := Subtype.val_injective
    have heq : (SE' + SE').image (Subtype.val : E → ℤ × A) = S + S := by
      have : (SE' + SE').image (E.subtype) = SE'.image E.subtype + SE'.image E.subtype :=
        Finset.image_add E.subtype
      simpa [hSE'_val] using this
    rw [← heq, Finset.card_image_of_injective _ hinj_val]
  have h0S : ((0 : ℤ), (0 : A)) ∈ S := Finset.mem_image.mpr ⟨0, h0Y, by simp [hs0]⟩
  have h0SE' : (0 : E) ∈ SE' := by
    refine Finset.mem_image.mpr ⟨⟨0, h0Y⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext (by simp [hs0])
  have hLSE' : (⟨(L, s L), AddSubgroup.subset_closure (Finset.mem_image_of_mem _ hLY)⟩ : E) ∈ SE' :=
    Finset.mem_image.mpr ⟨⟨L, hLY⟩, Finset.mem_attach _ _, rfl⟩
  have hSE'_inj_fst : Set.InjOn fstE (SE' : Set E) := by
    intro p1 hp1 p2 hp2 hfst
    rcases Finset.mem_image.mp hp1 with ⟨⟨y1, hy1⟩, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨⟨y2, hy2⟩, _, rfl⟩
    dsimp [fstE] at hfst
    subst hfst; rfl
  have hψ_val : (SE'.image ψE).image (G0.subtype) = S.image mkΓ := by
    ext g
    constructor
    · intro hg
      rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨⟨y, hy⟩, _, rfl⟩
      exact Finset.mem_image.mpr ⟨(y, s y), Finset.mem_image_of_mem _ hy, rfl⟩
    · intro hg
      rcases Finset.mem_image.mp hg with ⟨q, hq, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨y, hy, rfl⟩
      let pE : E := ⟨(y, s y), AddSubgroup.subset_closure (Finset.mem_image_of_mem _ hy)⟩
      have hpE : pE ∈ SE' := Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
      exact Finset.mem_image.mpr ⟨ψE pE, Finset.mem_image_of_mem ψE hpE, rfl⟩
  have hψ_gen : AddSubgroup.closure ((SE'.image ψE : Finset G0) : Set G0) = ⊤ := by
    rw [eq_top_iff]
    intro ⟨g, hg⟩ _
    refine AddSubgroup.closure_induction
      (p := fun z hz => (⟨z, hz⟩ : G0) ∈ AddSubgroup.closure ((SE'.image ψE : Finset G0) : Set G0))
      ?_ ?_ ?_ ?_ hg
    · intro z hz
      have hmem : z ∈ (SE'.image ψE).image G0.subtype := hψ_val.symm ▸ hz
      rcases Finset.mem_image.mp hmem with ⟨u, hu, rfl⟩
      exact AddSubgroup.subset_closure hu
    · exact AddSubgroup.zero_mem _
    · intro a b ha hb iha ihb
      exact AddSubgroup.add_mem _ iha ihb
    · intro a ha iha
      exact AddSubgroup.neg_mem _ iha
  have hmk_eq_iff : ∀ y1 ∈ Y, ∀ y2 ∈ Y, y1 ≠ L → y2 ≠ L →
      mkΓ (y1, s y1) = mkΓ (y2, s y2) → y1 = y2 := by
    intro y1 hy1 y2 hy2 h1L h2L heq
    have hmem : -(y1, s y1) + (y2, s y2) ∈ N := QuotientAddGroup.eq.mp heq
    rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨q, hq⟩
    have h1 : q * L = y2 - y1 := by
      have := congrArg Prod.fst hq
      simp only [Prod.smul_fst, zsmul_eq_mul, Int.cast_id, Prod.fst_add, Prod.fst_neg] at this
      linarith
    have hb1 := hbound y1 hy1
    have hb2 := hbound y2 hy2
    have hy1lt : y1 < L := lt_of_le_of_ne hb1.2 h1L
    have hy2lt : y2 < L := lt_of_le_of_ne hb2.2 h2L
    have hq0 : q = 0 := by
      by_contra hqne
      rcases lt_or_gt_of_ne hqne with h | h
      · have : q ≤ -1 := by omega
        nlinarith only [this, h1, hb1.1, hy1lt, hb2.1, hy2lt, hL]
      · have : 1 ≤ q := by omega
        nlinarith only [this, h1, hb1.1, hy1lt, hb2.1, hy2lt, hL]
    subst hq0; omega
  have hTcard : (SE'.image ψE).card = SE'.card - 1 := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective,
      show (SE'.image ψE).image Subtype.val = S.image mkΓ from hψ_val, hSE'_card]
    have hL0 : mkΓ (L, s L) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples (L, s L))
    have hsub : S.image mkΓ = (Y.erase L).image (fun y => mkΓ (y, s y)) := by
      ext g; simp only [S, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        by_cases hyL : y = L
        · exact ⟨0, ⟨by omega, h0Y⟩, by rw [hyL, hL0, hs0]; exact map_zero mkΓ⟩
        · exact ⟨y, ⟨hyL, hy⟩, rfl⟩
      · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact ⟨(y, s y), ⟨y, hy, rfl⟩, rfl⟩
    rw [hsub, Finset.card_image_of_injOn, Finset.card_erase_of_mem hLY]
    intro y1 hy1 y2 hy2 heq
    exact hmk_eq_iff y1 (Finset.mem_erase.mp hy1).2 y2 (Finset.mem_erase.mp hy2).2
      (Finset.mem_erase.mp hy1).1 (Finset.mem_erase.mp hy2).1 heq
  have hTT_le : (SE'.image ψE + SE'.image ψE).card + SE'.card ≤ (SE' + SE').card := by
    set T := SE'.image ψE
    have hfib : (SE' + SE').card = ∑ c ∈ T + T, ((SE' + SE').filter (fun z => ψE z = c)).card := by
      refine Finset.card_eq_sum_card_fiberwise fun z hz => ?_
      rcases Finset.mem_add.mp hz with ⟨p1, hp1, p2, hp2, rfl⟩
      rw [map_add]
      exact Finset.mem_add.mpr ⟨ψE p1, Finset.mem_image_of_mem _ hp1,
        ψE p2, Finset.mem_image_of_mem _ hp2, rfl⟩
    have h0T' : (0 : G0) ∈ T := Finset.mem_image.mpr ⟨0, h0SE', map_zero ψE⟩
    have hT_sub_TT : T ⊆ T + T := fun x hx => Finset.mem_add.mpr ⟨x, hx, 0, h0T', add_zero x⟩
    let pL : E := ⟨(L, s L), AddSubgroup.subset_closure (Finset.mem_image_of_mem _ hLY)⟩
    have hpL_psi : ψE pL = 0 := Subtype.ext ((QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.mem_zmultiples (L, s L)))
    have hpL_ne0 : pL ≠ 0 := fun h => by
      have := congrArg fstE h; dsimp [fstE, pL] at this; omega
    have hpt : ∀ c ∈ T + T,
        1 + (if c ∈ T then 1 else 0) + (if c = 0 then 1 else 0) ≤
          ((SE' + SE').filter (fun z => ψE z = c)).card := by
      intro c hc
      by_cases hc0 : c = 0
      · subst hc0
        simp only [h0T', ↓reduceIte]
        have hsub3 : ({0, pL, pL + pL} : Finset E) ⊆ (SE' + SE').filter (fun z => ψE z = 0) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · rcases hz with hz | hz | hz
            · rw [hz]; exact Finset.mem_add.mpr ⟨0, h0SE', 0, h0SE', add_zero 0⟩
            · rw [hz]; exact Finset.mem_add.mpr ⟨0, h0SE', pL, hLSE', zero_add pL⟩
            · rw [hz]; exact Finset.mem_add.mpr ⟨pL, hLSE', pL, hLSE', rfl⟩
          · rcases hz with hz | hz | hz
            · rw [hz]; exact map_zero ψE
            · rw [hz]; exact hpL_psi
            · rw [hz, map_add, hpL_psi, add_zero]
        have hcard3 : ({0, pL, pL + pL} : Finset E).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp only [Finset.mem_singleton]
            intro h; have := congrArg fstE h; dsimp [fstE, pL] at this; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨hpL_ne0.symm, fun h => ?_⟩
            have := congrArg fstE h; dsimp [fstE, pL] at this; omega
        have hle := Finset.card_le_card hsub3
        omega
      · by_cases hcT : c ∈ T
        · simp only [hcT, hc0, ↓reduceIte, add_zero]
          rcases Finset.mem_image.mp hcT with ⟨p, hpSE', hpc⟩
          have hsub2 : ({p, p + pL} : Finset E) ⊆ (SE' + SE').filter (fun z => ψE z = c) := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            refine Finset.mem_filter.mpr ⟨?_, ?_⟩
            · rcases hz with hz | hz
              · rw [hz]; exact Finset.mem_add.mpr ⟨p, hpSE', 0, h0SE', add_zero p⟩
              · rw [hz]; exact Finset.mem_add.mpr ⟨p, hpSE', pL, hLSE', rfl⟩
            · rcases hz with hz | hz
              · rw [hz]; exact hpc
              · rw [hz, map_add, hpc, hpL_psi, add_zero]
          have hcard2 : ({p, p + pL} : Finset E).card = 2 := by
            rw [Finset.card_insert_of_notMem, Finset.card_singleton]
            simp only [Finset.mem_singleton]
            intro h; have := congrArg fstE h; dsimp [fstE, pL] at this; omega
          have hle := Finset.card_le_card hsub2
          omega
        · simp only [hcT, hc0, ↓reduceIte, add_zero]
          rcases Finset.mem_add.mp hc with ⟨c1, hc1, c2, hc2, rfl⟩
          rcases Finset.mem_image.mp hc1 with ⟨p1, hp1, rfl⟩
          rcases Finset.mem_image.mp hc2 with ⟨p2, hp2, rfl⟩
          exact Finset.card_pos.mpr ⟨p1 + p2, Finset.mem_filter.mpr
            ⟨Finset.mem_add.mpr ⟨p1, hp1, p2, hp2, rfl⟩, map_add ψE p1 p2⟩⟩
    have hsum := Finset.sum_le_sum hpt
    rw [← hfib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT_sub_TT,
      Nat.cast_id, Finset.sum_ite_eq' (T + T) 0 (fun _ => (1 : ℕ)),
      if_pos (hT_sub_TT h0T')] at hsum
    omega
  have hfull := int_graph_quotient_full fstE (S := SE') (ψ := ψE)
    (by omega) (Finset.mem_image.mpr ⟨0, h0SE', map_zero ψE⟩)
    hSE'_inj_fst hψ_gen hTcard hTT_le (by rw [hSE'2_card, hSE'_card]; exact hdbl)
  have hG0_card : Fintype.card G0 = (SE'.image ψE + SE'.image ψE).card := by
    rw [hfull, Finset.card_univ]
  have hG0_lt : 100 * Fintype.card G0 < 189 * Y.card := by
    rw [hG0_card]
    have h1 := hTT_le
    rw [hSE'2_card, hSE'_card] at h1
    change 100 * (S + S).card < 289 * Y.card at hdbl
    omega
  -- Define first projection π1 : G0 →+ ZMod M
  let π1Γ : Γ →+ ZMod M :=
    QuotientAddGroup.lift N
      { toFun := fun p => (p.1 : ZMod M)
        map_zero' := by simp
        map_add' := fun _ _ => by simp }
      (fun p hp => by
        rcases AddSubgroup.mem_zmultiples_iff.mp hp with ⟨q, rfl⟩
        change ((q * L : ℤ) : ZMod M) = 0
        rw [Int.cast_mul, ← hML]; simp)
  let π1 : G0 →+ ZMod M := π1Γ.comp G0.subtype
  have hπ1_surj : Function.Surjective π1 := by
    have hrange : π1.range = ⊤ := by
      rw [eq_top_iff, ← zmod_closure_eq_top_of_gcd_one (M := M) hgcd, AddSubgroup.closure_le]
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      refine ⟨⟨mkΓ (y, s y), AddSubgroup.subset_closure
        (Finset.mem_image_of_mem mkΓ (Finset.mem_image_of_mem _ hy))⟩, rfl⟩
    intro z
    have : z ∈ π1.range := by rw [hrange]; trivial
    exact this
  have hM_ge : Y.card - 1 ≤ M := by
    have hsub : Y.erase L ⊆ (Finset.range M).image (Nat.cast : ℕ → ℤ) := by
      intro y hy
      rcases Finset.mem_erase.mp hy with ⟨hyL, hyY⟩
      have hb := hbound y hyY
      refine Finset.mem_image.mpr ⟨y.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hb.1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hLY] at hc
    have h2 : ((Finset.range M).image (Nat.cast : ℕ → ℤ)).card ≤ M :=
      Finset.card_image_le.trans (by simp)
    omega
  have hker_card : Fintype.card G0 = M * (subFin π1.ker).card := by
    have hq := card_quot_mul_card_subFin π1.ker
    have heq : Fintype.card (G0 ⧸ π1.ker) = M := by
      let e := QuotientAddGroup.quotientKerEquivOfSurjective π1 hπ1_surj
      rw [Fintype.card_congr e.toEquiv, ZMod.card M]
    rw [heq] at hq
    exact hq.symm
  have hker_one : (subFin π1.ker).card = 1 := by
    have hpos := card_subFin_pos π1.ker
    by_contra hne1
    have hge2 : 2 ≤ (subFin π1.ker).card := by omega
    have : 2 * M ≤ Fintype.card G0 := by rw [hker_card]; nlinarith
    omega
  have hker_bot : π1.ker = ⊥ := (card_subFin_eq_one_iff π1.ker).mp hker_one
  have hπ1_inj : Function.Injective π1 := (AddMonoidHom.ker_eq_bot_iff π1).mp hker_bot
  rcases hπ1_surj 1 with ⟨g1, hg1⟩
  rcases eΓ.surjective g1.1 with ⟨⟨i1, d⟩, hid⟩
  -- Since π1 g1 = 1, i1 ≡ 1 (mod M), so g1.1 = mkΓ (1, d') for some d' : A!
  have hi1_mod : ((i1 : ℕ) : ZMod M) = 1 := by
    have h1 : π1Γ (eΓ (i1, d)) = 1 := by rw [hid]; exact hg1
    change (((i1 : ℕ) : ℤ) : ZMod M) = 1 at h1
    simpa using h1
  have hex_d : ∃ d' : A, mkΓ (1, d') = g1.1 := by
    by_cases hM1 : M = 1
    · refine ⟨d, ?_⟩
      rw [← hid]
      change QuotientAddGroup.mk ((1 : ℤ), d) = QuotientAddGroup.mk ((i1 : ℤ), d)
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      have hi0 : (i1 : ℕ) = 0 := by omega
      have hL1 : L = 1 := by omega
      -- Wait: if M = 1, L = 1, so Y ⊆ {0, 1}, contradicting 20000 ≤ Y.card!
      omega
    · have hi1_eq1 : (i1 : ℕ) = 1 := by
        have hlt1 : 1 < M := by omega
        have h2 : ((i1 : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) := by simpa using hi1_mod
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt i1.2, Nat.mod_eq_of_lt hlt1] at h2
        exact h2
      refine ⟨d, ?_⟩
      rw [← hid]
      change mkΓ ((1 : ℤ), d) = mkΓ ((i1 : ℤ), d)
      rw [hi1_eq1]; simp
  rcases hex_d with ⟨d, hd⟩
  refine ⟨d, fun y hy => ?_⟩
  have hgy : mkΓ (y, s y) ∈ G0 :=
    AddSubgroup.subset_closure (Finset.mem_image_of_mem mkΓ (Finset.mem_image_of_mem _ hy))
  have h1 : π1 ⟨mkΓ (y, s y), hgy⟩ = π1 (y • g1) := by
    rw [map_zsmul, hg1]
    change (y : ZMod M) = y • (1 : ZMod M)
    simp [zsmul_eq_mul]
  have h2 : (⟨mkΓ (y, s y), hgy⟩ : G0) = y • g1 := hπ1_inj h1
  have h3 : mkΓ (y, s y) = mkΓ (y, y • d) := by
    have hval := congrArg Subtype.val h2
    have h4 : (y • g1).1 = y • g1.1 := rfl
    rw [h4, ← hd, ← map_zsmul] at hval
    have h5 : y • ((1 : ℤ), d) = (y, y • d) := Prod.ext (by simp) rfl
    rwa [h5] at hval
  have hmem : -(y, s y) + (y, y • d) ∈ N := QuotientAddGroup.eq.mp h3
  rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨q, hq⟩
  have hq0 : q = 0 := by
    have hmul0 := congrArg Prod.fst hq
    simp only [Prod.smul_fst, zsmul_eq_mul, Prod.fst_add, Prod.fst_neg, neg_add_cancel] at hmul0
    exact (mul_eq_zero.mp hmul0).resolve_right (by omega)
  subst hq0
  have hs_eq := congrArg Prod.snd hq
  simp only [zero_zsmul, Prod.snd_add, Prod.snd_neg] at hs_eq
  exact eq_of_neg_add_eq_zero hs_eq.symm

/-! ## Section 4: 2D Lattice Triangle Covering Bound -/

private def hexNorm (u : ℤ × ℤ × ℤ) : ℕ :=
  max (max u.1.natAbs u.2.1.natAbs) u.2.2.natAbs

private lemma hexNorm_neg (u : ℤ × ℤ × ℤ) :
    hexNorm (-u.1, -u.2.1, -u.2.2) = hexNorm u := by
  simp [hexNorm]

private lemma hexNorm_rot (u : ℤ × ℤ × ℤ) :
    hexNorm (u.2.1, u.2.2, u.1) = hexNorm u := by
  simp only [hexNorm]
  omega

private lemma hexNorm_intCast_lt {u : ℤ × ℤ × ℤ} {M : ℤ}
    (h1 : -M < u.1 ∧ u.1 < M) (h2 : -M < u.2.1 ∧ u.2.1 < M) (h3 : -M < u.2.2 ∧ u.2.2 < M) :
    (hexNorm u : ℤ) < M := by
  simp only [hexNorm]
  omega

private lemma lattice_hex_triangle_bound_norm {D B_cov : ℤ} (hD : 1 ≤ D)
    {u v : ℤ × ℤ × ℤ}
    (hu0 : u.1 + u.2.1 + u.2.2 = 0)
    (hv0 : v.1 + v.2.1 + v.2.2 = 0)
    (hu_sign : u.1 < 0 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2)
    (hdet : u.1 * v.2.1 - u.2.1 * v.1 = D)
    (hmin : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) →
      hexNorm u ≤ hexNorm (x * u.1 + y * v.1, x * u.2.1 + y * v.2.1, x * u.2.2 + y * v.2.2))
    (htri : ∀ A B Γ : ℤ,
      (∀ x y : ℤ, ¬ (x * u.1 + y * v.1 < A ∧ x * u.2.1 + y * v.2.1 < B ∧
        x * u.2.2 + y * v.2.2 < Γ)) →
      A + B + Γ ≤ B_cov) :
    3 * D ≤ B_cov ^ 2 := by
  set a1 : ℤ := -u.1
  set b1 : ℤ := u.2.1
  set c1 : ℤ := u.2.2
  have ha1_pos : 1 ≤ a1 := by omega
  have hb1_nn : 0 ≤ b1 := hu_sign.2.1
  have hc1_nn : 0 ≤ c1 := hu_sign.2.2
  have ha1_eq : a1 = b1 + c1 := by omega
  have hnorm_u : (hexNorm u : ℤ) = a1 := by
    simp only [hexNorm]; omega
  let k : ℤ := v.1 / a1
  let vk : ℤ × ℤ × ℤ := (k * u.1 + v.1, k * u.2.1 + v.2.1, k * u.2.2 + v.2.2)
  have hvk1_eq : vk.1 = v.1 % a1 := by
    have hdiv := Int.mul_ediv_add_emod v.1 a1
    dsimp only [vk, k, a1] at hdiv ⊢
    linarith
  have hvk1_nn : 0 ≤ vk.1 := by
    rw [hvk1_eq]; exact Int.emod_nonneg v.1 (by omega)
  have hvk1_lt : vk.1 < a1 := by
    rw [hvk1_eq]; exact Int.emod_lt_of_pos v.1 (by omega)
  have hvk_sum : vk.1 + vk.2.1 + vk.2.2 = 0 := by
    dsimp only [vk]; linear_combination k * hu0 + hv0
  have hdet_vk : -a1 * vk.2.1 - b1 * vk.1 = D := by
    dsimp only [vk, a1, b1]; linear_combination hdet
  have hvk2_neg : vk.2.1 < 0 := by
    nlinarith only [hdet_vk, ha1_pos, hb1_nn, hvk1_nn, hD]
  have hmin_vk : a1 ≤ (hexNorm vk : ℤ) := by
    rw [← hnorm_u]
    have h1 := hmin k 1 (Or.inr one_ne_zero)
    simp only [one_mul] at h1
    exact_mod_cast h1
  have hvk3_nn : 0 ≤ vk.2.2 := by
    by_contra hlt
    push Not at hlt
    have hlt_norm : (hexNorm vk : ℤ) < a1 :=
      hexNorm_intCast_lt (by omega) (by omega) (by omega)
    omega
  let vk1 : ℤ × ℤ × ℤ := ((k + 1) * u.1 + v.1, (k + 1) * u.2.1 + v.2.1, (k + 1) * u.2.2 + v.2.2)
  have hmin_vk1 : a1 ≤ (hexNorm vk1 : ℤ) := by
    rw [← hnorm_u]
    have h1 := hmin (k + 1) 1 (Or.inr one_ne_zero)
    simp only [one_mul] at h1
    exact_mod_cast h1
  have hvk1_coords : vk1.1 = vk.1 - a1 ∧ vk1.2.1 = vk.2.1 + b1 ∧ vk1.2.2 = vk.2.2 + c1 := by
    refine ⟨?_, ?_, ?_⟩ <;> (dsimp only [vk1, vk, a1, b1, c1]; ring)
  have hb1_le : b1 ≤ -vk.2.1 := by
    by_contra hlt
    push Not at hlt
    by_cases h0 : vk.1 = 0
    · have hlt_norm : (hexNorm vk : ℤ) < a1 :=
        hexNorm_intCast_lt (by omega) (by omega) (by omega)
      omega
    · have hlt_norm : (hexNorm vk1 : ℤ) < a1 :=
        hexNorm_intCast_lt (by omega) (by omega) (by omega)
      omega
  set a2 : ℤ := vk.1
  set b2 : ℤ := -vk.2.1
  set c2 : ℤ := vk.2.2
  have ha2_nn : 0 ≤ a2 := hvk1_nn
  have ha2_lt : a2 < a1 := hvk1_lt
  have hb2_pos : 1 ≤ b2 := by omega
  have hb1_le_b2 : b1 ≤ b2 := hb1_le
  have hc2_nn : 0 ≤ c2 := hvk3_nn
  have hb2_eq : b2 = a2 + c2 := by omega
  have hD_eq : D = a2 * c1 + b1 * c2 + c1 * c2 := by
    have : D = a1 * b2 - a2 * b1 := by dsimp only [a2, b2]; linear_combination -hdet_vk
    rw [this, ha1_eq, hb2_eq]; ring
  have hcoords : ∀ x y : ℤ,
      x * u.1 + y * v.1 = -a1 * (x - y * k) + a2 * y ∧
      x * u.2.1 + y * v.2.1 = b1 * (x - y * k) - b2 * y ∧
      x * u.2.2 + y * v.2.2 = c1 * (x - y * k) + c2 * y := by
    intro x y
    refine ⟨?_, ?_, ?_⟩ <;> (dsimp only [a1, b1, c1, a2, b2, c2, vk]; ring)
  have hTplus : 0 + b2 + c1 ≤ B_cov := by
    apply htri 0 b2 c1
    intro x y ⟨h1, h2, h3⟩
    rcases hcoords x y with ⟨hc1, hc2, hc3⟩
    rw [hc1] at h1; rw [hc2] at h2; rw [hc3] at h3
    set x' := x - y * k
    by_cases hy0 : y = 0
    · subst hy0
      have hx' : 1 ≤ x' := by nlinarith only [h1, ha1_pos]
      nlinarith only [h3, hc1_nn, hx']
    · rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
      · have hy_le : y ≤ -1 := by omega
        by_cases hx_nn : 0 ≤ x'
        · nlinarith only [h2, hb1_nn, hb2_pos, hx_nn, hy_le]
        · have hx_le : x' ≤ -1 := by omega
          have hxy : -x' < -y := by nlinarith only [h1, ha1_pos, ha2_nn, ha2_lt, hx_le, hy_le]
          have hxy1 : -x' ≤ -y - 1 := by omega
          nlinarith only [h2, hb1_nn, hb2_pos, hb1_le_b2, hx_le, hxy1]
      · have hy_ge : 1 ≤ y := by omega
        by_cases hx_pos : 1 ≤ x'
        · nlinarith only [h3, hc1_nn, hc2_nn, hx_pos, hy_ge]
        · have hx_le : x' ≤ 0 := by omega
          nlinarith only [h1, ha1_pos, ha2_nn, hx_le, hy_ge]
  have hTminus : a1 + 0 + c2 ≤ B_cov := by
    apply htri a1 0 c2
    intro x y ⟨h1, h2, h3⟩
    rcases hcoords x y with ⟨hc1, hc2, hc3⟩
    rw [hc1] at h1; rw [hc2] at h2; rw [hc3] at h3
    set x' := x - y * k
    by_cases hy0 : y = 0
    · subst hy0
      have hx' : x' ≤ -1 := by nlinarith only [h2, hb1_nn]
      nlinarith only [h1, ha1_pos, hx']
    · rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
      · have hy_le : y ≤ -1 := by omega
        by_cases hx_nn : 0 ≤ x'
        · nlinarith only [h2, hb1_nn, hb2_pos, hx_nn, hy_le]
        · have hx_le : x' ≤ -1 := by omega
          have hyx : -y < -x' := by nlinarith only [h2, hb1_nn, hb2_pos, hb1_le_b2, hx_le, hy_le]
          have hyx1 : -y ≤ -x' - 1 := by omega
          nlinarith only [h1, ha1_pos, ha2_nn, ha2_lt, hy_le, hyx1]
      · have hy_ge : 1 ≤ y := by omega
        by_cases hx_nn : 0 ≤ x'
        · nlinarith only [h3, hc1_nn, hc2_nn, hx_nn, hy_ge]
        · have hx_le : x' ≤ -1 := by omega
          nlinarith only [h1, ha1_pos, ha2_nn, hx_le, hy_ge]
  set X : ℤ := max a2 b1
  have hX_ge_a2 : a2 ≤ X := le_max_left _ _
  have hX_ge_b1 : b1 ≤ X := le_max_right _ _
  have hX_nn : 0 ≤ X := ha2_nn.trans hX_ge_a2
  have hM_le : X + c1 + c2 ≤ B_cov := by
    have hM1 : a2 + c1 + c2 ≤ B_cov := by omega
    have hM2 : b1 + c1 + c2 ≤ B_cov := by omega
    rcases max_choice a2 b1 with h | h <;> (dsimp only [X]; rw [h]; assumption)
  have hM_nn : 0 ≤ X + c1 + c2 := by omega
  have h3D_le : 3 * D ≤ (X + c1 + c2) ^ 2 := by
    have h1 : D ≤ X * c1 + X * c2 + c1 * c2 := by
      rw [hD_eq]
      nlinarith only [hX_ge_a2, hX_ge_b1, hc1_nn, hc2_nn]
    have hsq : 3 * (X * c1 + X * c2 + c1 * c2) ≤ (X + c1 + c2) ^ 2 := by
      nlinarith [sq_nonneg (X - c1), sq_nonneg (X - c2), sq_nonneg (c1 - c2)]
    linarith
  nlinarith only [h3D_le, hM_le, hM_nn]

private lemma lattice_hex_triangle_bound {D B_cov : ℤ} (hD : 1 ≤ D)
    {u v : ℤ × ℤ × ℤ}
    (hu0 : u.1 + u.2.1 + u.2.2 = 0)
    (hv0 : v.1 + v.2.1 + v.2.2 = 0)
    (hdet : u.1 * v.2.1 - u.2.1 * v.1 = D)
    (hmin : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) →
      hexNorm u ≤ hexNorm (x * u.1 + y * v.1, x * u.2.1 + y * v.2.1, x * u.2.2 + y * v.2.2))
    (htri : ∀ A B Γ : ℤ,
      (∀ x y : ℤ, ¬ (x * u.1 + y * v.1 < A ∧ x * u.2.1 + y * v.2.1 < B ∧
        x * u.2.2 + y * v.2.2 < Γ)) →
      A + B + Γ ≤ B_cov) :
    3 * D ≤ B_cov ^ 2 := by
  have hneg_step : ∀ {u' v' : ℤ × ℤ × ℤ},
      u'.1 + u'.2.1 + u'.2.2 = 0 → v'.1 + v'.2.1 + v'.2.2 = 0 →
      u'.1 * v'.2.1 - u'.2.1 * v'.1 = D →
      (∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) →
        hexNorm u' ≤ hexNorm (x * u'.1 + y * v'.1, x * u'.2.1 + y * v'.2.1, x * u'.2.2 + y * v'.2.2)) →
      (∀ A B Γ : ℤ,
        (∀ x y : ℤ, ¬ (x * u'.1 + y * v'.1 < A ∧ x * u'.2.1 + y * v'.2.1 < B ∧
          x * u'.2.2 + y * v'.2.2 < Γ)) → A + B + Γ ≤ B_cov) →
      ((-u'.1 < 0 ∧ 0 ≤ -u'.2.1 ∧ 0 ≤ -u'.2.2) → 3 * D ≤ B_cov ^ 2) := by
    intro u' v' hu' hv' hdet' hmin' htri' hsign
    refine lattice_hex_triangle_bound_norm hD (u := (-u'.1, -u'.2.1, -u'.2.2))
      (v := (-v'.1, -v'.2.1, -v'.2.2)) (by dsimp only; omega) (by dsimp only; omega) hsign
      (by dsimp only; linear_combination hdet')
      (fun x y hxy => ?_) (fun A B Γ h => htri' A B Γ fun x y ⟨h1, h2, h3⟩ =>
        h (-x) (-y) ⟨by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith⟩)
    rw [hexNorm_neg]
    have h1 := hmin' (-x) (-y) (by rcases hxy with hx | hy <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    convert h1 using 2; ext <;> dsimp only <;> ring
  have hrot_pres : ∀ {u' v' : ℤ × ℤ × ℤ},
      u'.1 + u'.2.1 + u'.2.2 = 0 → v'.1 + v'.2.1 + v'.2.2 = 0 →
      u'.1 * v'.2.1 - u'.2.1 * v'.1 = D →
      (∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) →
        hexNorm u' ≤ hexNorm (x * u'.1 + y * v'.1, x * u'.2.1 + y * v'.2.1, x * u'.2.2 + y * v'.2.2)) →
      (∀ A B Γ : ℤ,
        (∀ x y : ℤ, ¬ (x * u'.1 + y * v'.1 < A ∧ x * u'.2.1 + y * v'.2.1 < B ∧
          x * u'.2.2 + y * v'.2.2 < Γ)) → A + B + Γ ≤ B_cov) →
      let ru := (u'.2.1, u'.2.2, u'.1)
      let rv := (v'.2.1, v'.2.2, v'.1)
      ru.1 + ru.2.1 + ru.2.2 = 0 ∧ rv.1 + rv.2.1 + rv.2.2 = 0 ∧
      ru.1 * rv.2.1 - ru.2.1 * rv.1 = D ∧
      (∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) →
        hexNorm ru ≤ hexNorm (x * ru.1 + y * rv.1, x * ru.2.1 + y * rv.2.1, x * ru.2.2 + y * rv.2.2)) ∧
      (∀ A B Γ : ℤ,
        (∀ x y : ℤ, ¬ (x * ru.1 + y * rv.1 < A ∧ x * ru.2.1 + y * rv.2.1 < B ∧
          x * ru.2.2 + y * rv.2.2 < Γ)) → A + B + Γ ≤ B_cov) := by
    intro u' v' hu' hv' hdet' hmin' htri'
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, fun x y hxy => ?_, fun A B Γ h => ?_⟩
    · dsimp only; linear_combination hdet' + u'.2.1 * hv' - v'.2.1 * hu'
    · dsimp only
      rw [hexNorm_rot]
      have h1 := hexNorm_rot (x * u'.1 + y * v'.1, x * u'.2.1 + y * v'.2.1, x * u'.2.2 + y * v'.2.2)
      dsimp only at h1
      rw [h1]
      exact hmin' x y hxy
    · have h1 := htri' Γ A B fun x y ⟨h1, h2, h3⟩ => h x y ⟨h2, h3, h1⟩
      omega
  have hrot1 := hrot_pres hu0 hv0 hdet hmin htri
  have hrot2 := hrot_pres hrot1.1 hrot1.2.1 hrot1.2.2.1 hrot1.2.2.2.1 hrot1.2.2.2.2
  have hu_ne : u.1 ≠ 0 ∨ u.2.1 ≠ 0 ∨ u.2.2 ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [hall.1, hall.2.1] at hdet; norm_num at hdet; omega
  by_cases h1 : u.1 < 0 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2
  · exact lattice_hex_triangle_bound_norm hD hu0 hv0 h1 hdet hmin htri
  · by_cases h2 : u.2.1 < 0 ∧ 0 ≤ u.2.2 ∧ 0 ≤ u.1
    · exact lattice_hex_triangle_bound_norm hD hrot1.1 hrot1.2.1 h2 hrot1.2.2.1 hrot1.2.2.2.1 hrot1.2.2.2.2
    · by_cases h3 : u.2.2 < 0 ∧ 0 ≤ u.1 ∧ 0 ≤ u.2.1
      · exact lattice_hex_triangle_bound_norm hD hrot2.1 hrot2.2.1 h3 hrot2.2.2.1 hrot2.2.2.2.1 hrot2.2.2.2.2
      · by_cases h4 : 0 < u.1 ∧ u.2.1 ≤ 0 ∧ u.2.2 ≤ 0
        · exact hneg_step hu0 hv0 hdet hmin htri (by omega)
        · by_cases h5 : 0 < u.2.1 ∧ u.2.2 ≤ 0 ∧ u.1 ≤ 0
          · exact hneg_step hrot1.1 hrot1.2.1 hrot1.2.2.1 hrot1.2.2.2.1 hrot1.2.2.2.2 (by dsimp only; omega)
          · exact hneg_step hrot2.1 hrot2.2.1 hrot2.2.2.1 hrot2.2.2.2.1 hrot2.2.2.2.2 (by dsimp only; omega)

/-- **2D Lattice Triangle Covering Theorem**: if `ZMod m` is covered by `⋃_{j=1}^r (j • a + [0, c * j])`,
then `3 * m ≤ c * (r + 2) ^ 2`. -/
private lemma lattice_triangle_covering {m c r : ℕ} [NeZero m]
    (hm : 1 ≤ m) (hc : 1 ≤ c) (a : ZMod m)
    (hcover : ∀ z : ZMod m, ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧
      ∃ t : ℕ, t ≤ c * j ∧ z = j • a + (t : ZMod m)) :
    3 * m ≤ c * (r + 2) ^ 2 := by
  set av : ℤ := (a.val : ℤ)
  have hav_cast : (av : ZMod m) = a := by simp [av]
  let e1 : ℤ × ℤ × ℤ := ((c : ℤ) + av, -av, -(c : ℤ))
  let e2 : ℤ × ℤ × ℤ := (-(m : ℤ), (m : ℤ), 0)
  let latVec : ℤ → ℤ → ℤ × ℤ × ℤ := fun p q =>
    (p * e1.1 + q * e2.1, p * e1.2.1 + q * e2.2.1, p * e1.2.2 + q * e2.2.2)
  have hlat_sum : ∀ p q : ℤ, (latVec p q).1 + (latVec p q).2.1 + (latVec p q).2.2 = 0 := by
    intro p q; dsimp only [latVec, e1, e2]; ring
  have hlat_det : ∀ p1 q1 p2 q2 : ℤ,
      (latVec p1 q1).1 * (latVec p2 q2).2.1 - (latVec p1 q1).2.1 * (latVec p2 q2).1 =
        (p1 * q2 - q1 * p2) * ((c : ℤ) * (m : ℤ)) := by
    intro p1 q1 p2 q2; dsimp only [latVec, e1, e2]; ring
  have hempty : ∀ A B Γ : ℤ,
      (∀ p q : ℤ, ¬ ((latVec p q).1 < A ∧ (latVec p q).2.1 < B ∧ (latVec p q).2.2 < Γ)) →
      A + B + Γ ≤ (c : ℤ) * ((r : ℤ) + 2) := by
    intro A B Γ hdisj
    by_contra hgt
    push Not at hgt
    let y0 : ℤ := B - 1
    let x0 : ℤ := (A + B - 2) / (c : ℤ)
    have hdiv := Int.mul_ediv_add_emod (A + B - 2) (c : ℤ)
    have hmod_nn : 0 ≤ (A + B - 2) % (c : ℤ) := Int.emod_nonneg _ (by omega)
    have hmod_lt : (A + B - 2) % (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hcx0_le : (c : ℤ) * x0 ≤ A + B - 2 := by dsimp only [x0]; linarith
    have hcx0_gt : A + B - 2 < (c : ℤ) * x0 + (c : ℤ) := by dsimp only [x0]; linarith
    rcases hcover ((x0 * av + y0 : ℤ) : ZMod m) with ⟨j, hj1, hjr, t, htcj, hzeq⟩
    let x : ℤ := x0 - (j : ℤ)
    let y : ℤ := y0 - (t : ℤ)
    have hzero : ((x * av + y : ℤ) : ZMod m) = 0 := by
      dsimp only [x, y]
      push_cast
      have h1 : ((x0 : ZMod m) * (av : ZMod m) + (y0 : ZMod m)) = j • a + (t : ZMod m) := by
        simpa [Int.cast_add, Int.cast_mul] using hzeq
      rw [hav_cast] at h1 ⊢
      rw [nsmul_eq_mul] at h1
      linear_combination h1
    have hdvd : (m : ℤ) ∣ (x * av + y) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x * av + y) m).mp hzero
    rcases hdvd with ⟨q0, hq0⟩
    have hw_eq : latVec x q0 = ((c : ℤ) * x - y, y, -(c : ℤ) * x) := by
      dsimp only [latVec, e1, e2]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> linarith
    have h1 : (latVec x q0).1 < A := by
      rw [hw_eq]
      have htcjZ : (t : ℤ) ≤ (c : ℤ) * (j : ℤ) := by exact_mod_cast htcj
      dsimp only [x, y, y0]
      nlinarith only [hcx0_le, htcjZ]
    have h2 : (latVec x q0).2.1 < B := by
      rw [hw_eq]
      dsimp only [y, y0]
      omega
    have h3 : (latVec x q0).2.2 < Γ := by
      rw [hw_eq]
      have hjrZ : (j : ℤ) ≤ (r : ℤ) := by exact_mod_cast hjr
      have hcZ : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
      dsimp only [x]
      nlinarith only [hcx0_gt, hjrZ, hcZ, hgt]
    exact hdisj x q0 ⟨h1, h2, h3⟩
  let P : ℕ → Prop := fun n => 1 ≤ n ∧ ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧ hexNorm (latVec p q) = n
  have hexP : ∃ n, P n := by
    refine ⟨m, hm, 0, 1, Or.inr one_ne_zero, ?_⟩
    simp only [latVec, e1, e2, hexNorm]
    simp
  classical
  let n0 : ℕ := Nat.find hexP
  have hn0_spec : P n0 := Nat.find_spec hexP
  rcases hn0_spec with ⟨hn0_pos, p0, q0, hpq_ne, hn0_eq⟩
  have hn0_min : ∀ n < n0, ¬ P n := fun n hn => Nat.find_min hexP hn
  have hcop : Nat.gcd p0.natAbs q0.natAbs = 1 := by
    set d := Nat.gcd p0.natAbs q0.natAbs
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hp0 := Nat.eq_zero_of_gcd_eq_zero_left hd0
      have hq0 := Nat.eq_zero_of_gcd_eq_zero_right hd0
      rcases hpq_ne with h | h <;> exact h (Int.natAbs_eq_zero.mp (by assumption))
    by_contra hne1
    have hd2 : 2 ≤ d := by omega
    have hdp : (d : ℤ) ∣ p0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hdq : (d : ℤ) ∣ q0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    rcases hdp with ⟨p1, hp1⟩
    rcases hdq with ⟨q1, hq1⟩
    have hp1q1_ne : p1 ≠ 0 ∨ q1 ≠ 0 := by
      rcases hpq_ne with h | h
      · left; intro h0; rw [h0, mul_zero] at hp1; exact h hp1
      · right; intro h0; rw [h0, mul_zero] at hq1; exact h hq1
    have hscale : hexNorm (latVec p0 q0) = d * hexNorm (latVec p1 q1) := by
      have h1 : (latVec p0 q0).1 = (d : ℤ) * (latVec p1 q1).1 := by
        dsimp only [latVec]; rw [hp1, hq1]; ring
      have h2 : (latVec p0 q0).2.1 = (d : ℤ) * (latVec p1 q1).2.1 := by
        dsimp only [latVec]; rw [hp1, hq1]; ring
      have h3 : (latVec p0 q0).2.2 = (d : ℤ) * (latVec p1 q1).2.2 := by
        dsimp only [latVec]; rw [hp1, hq1]; ring
      simp only [hexNorm, h1, h2, h3, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
    have hlt : hexNorm (latVec p1 q1) < n0 := by nlinarith only [hn0_eq, hscale, hd2, hn0_pos]
    have hpos1 : 1 ≤ hexNorm (latVec p1 q1) := by nlinarith only [hn0_eq, hscale, hd2, hn0_pos]
    exact hn0_min _ hlt ⟨hpos1, p1, q1, hp1q1_ne, rfl⟩
  let s0 : ℤ := Int.gcdA p0 q0
  let r0 : ℤ := -Int.gcdB p0 q0
  have hdet_pq : p0 * s0 - q0 * r0 = 1 := by
    have h := Int.gcd_eq_gcd_ab p0 q0
    have hgcd1 : Int.gcd p0 q0 = 1 := hcop
    rw [hgcd1] at h
    push_cast at h
    dsimp only [s0, r0]; linarith
  let u0 := latVec p0 q0
  let v0 := latVec r0 s0
  have hcomb : ∀ x y : ℤ,
      (x * u0.1 + y * v0.1, x * u0.2.1 + y * v0.2.1, x * u0.2.2 + y * v0.2.2) =
        latVec (x * p0 + y * r0) (x * q0 + y * s0) := by
    intro x y; dsimp only [u0, v0, latVec]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring
  have hD_pos : (1 : ℤ) ≤ (c : ℤ) * (m : ℤ) := by
    have : 1 ≤ c * m := by nlinarith
    exact_mod_cast this
  have hboundZ : 3 * ((c : ℤ) * (m : ℤ)) ≤ ((c : ℤ) * ((r : ℤ) + 2)) ^ 2 := by
    refine lattice_hex_triangle_bound hD_pos (hlat_sum p0 q0) (hlat_sum r0 s0)
      (by rw [hlat_det, hdet_pq, one_mul]) ?_ ?_
    · intro x y hxy
      rw [hcomb, hn0_eq]
      by_contra hlt
      push Not at hlt
      have hpq_ne' : x * p0 + y * r0 ≠ 0 ∨ x * q0 + y * s0 ≠ 0 := by
        by_contra hall
        push Not at hall
        have hx0 : x = 0 := by linear_combination s0 * hall.1 - r0 * hall.2 - x * hdet_pq
        have hy0 : y = 0 := by linear_combination -q0 * hall.1 + p0 * hall.2 - y * hdet_pq
        rcases hxy with h | h <;> exact h (by assumption)
      have hpos' : 1 ≤ hexNorm (latVec (x * p0 + y * r0) (x * q0 + y * s0)) := by
        by_contra h0
        have hzero : hexNorm (latVec (x * p0 + y * r0) (x * q0 + y * s0)) = 0 := by omega
        simp only [hexNorm] at hzero
        have h3 : (latVec (x * p0 + y * r0) (x * q0 + y * s0)).2.2 = 0 := by omega
        have h2 : (latVec (x * p0 + y * r0) (x * q0 + y * s0)).2.1 = 0 := by omega
        dsimp only [latVec, e1, e2] at h3 h2
        have hcZ : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
        have hmZ : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
        have hfp : x * p0 + y * r0 = 0 := by nlinarith only [h3, hcZ]
        rw [hfp, zero_mul, zero_add] at h2
        have hfq : x * q0 + y * s0 = 0 := by nlinarith only [h2, hmZ]
        rcases hpq_ne' with h | h <;> exact h (by assumption)
      exact hn0_min _ hlt ⟨hpos', _, _, hpq_ne', rfl⟩
    · intro A B Γ hdisj
      apply hempty A B Γ
      intro p q
      let x := s0 * p - r0 * q
      let y := -q0 * p + p0 * q
      have hp_eq : x * p0 + y * r0 = p := by dsimp only [x, y]; linear_combination p * hdet_pq
      have hq_eq : x * q0 + y * s0 = q := by dsimp only [x, y]; linear_combination q * hdet_pq
      have heq := hcomb x y
      rw [hp_eq, hq_eq] at heq
      rw [← heq]
      exact hdisj x y
  have hboundZ' : (3 : ℤ) * (m : ℤ) ≤ (c : ℤ) * ((r : ℤ) + 2) ^ 2 := by
    have hcZ : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
    nlinarith only [hboundZ, hcZ]
  exact_mod_cast hboundZ'

/-! ## Section 5: Finite Cyclic Removal Bound -/

private lemma card_ge_two_of_gen_zmod {m : ℕ} [NeZero m] (hm2 : 2 ≤ m) {B : Finset (ZMod m)}
    (h0B : (0 : ZMod m) ∈ B) (hgen : ∃ mg : ℕ, 1 ≤ mg ∧ sumsetPow B mg = Finset.univ) :
    2 ≤ B.card := by
  by_contra hlt2
  have h1 : B.card = 1 := by
    have : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, h0B⟩
    omega
  have hB0 : B = {0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h0B, fun x hx => by
    rcases Finset.card_eq_one.mp h1 with ⟨c, hc⟩
    have h0c : (0 : ZMod m) = c := Finset.mem_singleton.mp (hc ▸ h0B)
    have hxc : x = c := Finset.mem_singleton.mp (hc ▸ hx)
    rw [hxc, ← h0c]⟩
  rcases hgen with ⟨mg, hmg1, hmg⟩
  have hpow0 : sumsetPow B mg = {0} := by
    clear hmg1 hmg
    induction mg with
    | zero => rfl
    | succ n ih =>
      rw [sumsetPow_succ, ih, hB0]
      ext z; simp
  rw [hpow0] at hmg
  have hm1 : m = 1 := by
    have h := congrArg Finset.card hmg
    simp only [Finset.card_singleton, Finset.card_univ, ZMod.card] at h
    exact h.symm
  omega

private lemma zmod_subgroup_eq_ker_castHom {q : ℕ} [NeZero q] (H : AddSubgroup (ZMod q)) :
    ∃ (m : ℕ) (_ : NeZero m) (hdvd : m ∣ q),
      m * (subFin H).card = q ∧
      (ZMod.castHom hdvd (ZMod m)).toAddMonoidHom.ker = H := by
  classical
  have hpos : 1 ≤ (subFin H).card := card_subFin_pos H
  have hquot := card_quot_mul_card_subFin H
  rw [ZMod.card q] at hquot
  have hdvd_card : (subFin H).card ∣ q := ⟨Fintype.card (ZMod q ⧸ H), by linarith⟩
  set m := q / (subFin H).card
  have hmq : m * (subFin H).card = q := Nat.div_mul_cancel hdvd_card
  have hm_dvd : m ∣ q := ⟨(subFin H).card, hmq.symm⟩
  have hq_pos : 0 < q := NeZero.pos q
  have hm_pos : 0 < m := by nlinarith only [hmq, hq_pos]
  have : NeZero m := ⟨by omega⟩
  let π : ZMod q →+ ZMod m := (ZMod.castHom hm_dvd (ZMod m)).toAddMonoidHom
  have hπ_surj : Function.Surjective π := ZMod.castHom_surjective hm_dvd
  have hH_le : H ≤ π.ker := by
    intro x hx
    rw [AddMonoidHom.mem_ker]
    have hcardH : Fintype.card H = (subFin H).card := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun (a : H) _ => (a : ZMod q))
        (fun a _ => mem_subFin.mpr a.2)
        (fun a b _ _ h => Subtype.ext h)
        (fun y hy => ⟨⟨y, mem_subFin.mp hy⟩, Finset.mem_univ _, rfl⟩)
    have hnsmul : (subFin H).card • (⟨x, hx⟩ : H) = 0 := by
      rw [← hcardH]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_card (x := (⟨x, hx⟩ : H)))
    have hnsmul_q : (subFin H).card • x = 0 := congrArg Subtype.val hnsmul
    have hcast_q : (((subFin H).card * x.val : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
      exact hnsmul_q
    have hdvd_q : q ∣ (subFin H).card * x.val := (ZMod.natCast_eq_zero_iff _ q).mp hcast_q
    rcases hdvd_q with ⟨t, ht⟩
    have hdvd_m : m ∣ x.val := by
      refine ⟨t, ?_⟩
      have h1 : (subFin H).card * x.val = (subFin H).card * (m * t) := by
        calc (subFin H).card * x.val = q * t := ht
          _ = (m * (subFin H).card) * t := by rw [hmq]
          _ = (subFin H).card * (m * t) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    have hcast_m : (x.val : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff x.val m).mpr hdvd_m
    have hπx : π x = (x.val : ZMod m) := by
      have hval : ((x.val : ℕ) : ZMod q) = x := ZMod.natCast_zmod_val x
      conv_lhs => rw [← hval]
      simp [π]
    rw [hπx, hcast_m]
  have hker_card : (subFin π.ker).card = (subFin H).card := by
    have hqker := card_quot_mul_card_subFin π.ker
    rw [ZMod.card q] at hqker
    have heq : Fintype.card (ZMod q ⧸ π.ker) = m := by
      let e := QuotientAddGroup.quotientKerEquivOfSurjective π hπ_surj
      rw [Fintype.card_congr e.toEquiv, ZMod.card m]
    rw [heq] at hqker
    have : m * (subFin π.ker).card = m * (subFin H).card := hqker.trans hmq.symm
    exact Nat.eq_of_mul_eq_mul_left hm_pos this
  have hsub_eq : subFin H = subFin π.ker :=
    Finset.eq_of_subset_of_card_le (fun x hx => mem_subFin.mpr (hH_le (mem_subFin.mp hx)))
      (by omega)
  refine ⟨m, inferInstance, hm_dvd, hmq, ?_⟩
  ext x
  change x ∈ π.ker ↔ x ∈ H
  rw [← mem_subFin, ← mem_subFin, hsub_eq]

private lemma card_add_subFin_eq_card_image_hom {G G' : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup G'] [Fintype G'] [DecidableEq G']
    (π : G →+ G') (hsurj : Function.Surjective π) {H : AddSubgroup G} (hker : π.ker = H)
    (S : Finset G) :
    (S + subFin H).card = (S.image π).card * (subFin H).card := by
  classical
  have h1 := card_add_subFin_eq_card_image_quot H S
  rw [h1]
  congr 1
  let e : G ⧸ π.ker ≃+ G' := QuotientAddGroup.quotientKerEquivOfSurjective π hsurj
  subst hker
  have himg : (S.image (QuotientAddGroup.mk' π.ker)).image e = S.image π := by
    ext y; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨QuotientAddGroup.mk' π.ker x, ⟨x, hx, rfl⟩, rfl⟩
  convert (Finset.card_image_of_injective _ e.injective).symm.trans (congrArg Finset.card himg)

private lemma addStab_image_hom_eq_bot {G G' : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup G'] [Fintype G'] [DecidableEq G']
    (π : G →+ G') (hsurj : Function.Surjective π) {S : Finset G} {H : AddSubgroup G}
    (hker : π.ker = H) (hH : addStab S = H) :
    addStab (S.image π) = ⊥ := by
  classical
  let e : G ⧸ π.ker ≃+ G' := QuotientAddGroup.quotientKerEquivOfSurjective π hsurj
  subst hker
  have hbot := addStab_image_quot_eq_bot S hH
  have himg : (S.image (QuotientAddGroup.mk' π.ker)).image e = S.image π := by
    ext y; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨QuotientAddGroup.mk' π.ker x, ⟨x, hx, rfl⟩, rfl⟩
  rw [eq_bot_iff]
  intro g' hg'
  rcases e.surjective g' with ⟨q, rfl⟩
  have hq : q ∈ addStab (S.image (QuotientAddGroup.mk' π.ker)) := by
    intro x
    have h1 := hg' (e x)
    rw [← himg, ← map_add, e.injective.mem_finset_image, e.injective.mem_finset_image] at h1
    exact h1
  rw [hbot, AddSubgroup.mem_bot] at hq
  rw [AddSubgroup.mem_bot, hq, map_zero]

private lemma card_image_hom_mul_le_of_coset {G G' : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup G'] [Fintype G'] [DecidableEq G']
    (π : G →+ G') (hsurj : Function.Surjective π) {H : AddSubgroup G} (hker : π.ker = H)
    {A B : Finset G} {y0 : G} (hcos : y0 +ᵥ subFin H ⊆ A) :
    (B.image π).card * (subFin H).card ≤ (A + B).card := by
  rw [← card_add_subFin_eq_card_image_hom π hsurj hker B,
    ← Finset.card_vadd_finset y0 (B + subFin H)]
  apply Finset.card_le_card
  intro z hz
  rcases mem_vadd_add.mp hz with ⟨w, hw, rfl⟩
  rcases Finset.mem_add.mp hw with ⟨b, hb, h, hh, rfl⟩
  have hyh : y0 + h ∈ A := hcos (mem_vadd_add.mpr ⟨h, hh, rfl⟩)
  exact Finset.mem_add.mpr ⟨y0 + h, hyh, b, hb, by abel⟩

private lemma card_subFin_comap_hom {G G' : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup G'] [Fintype G'] [DecidableEq G']
    (π : G →+ G') (hsurj : Function.Surjective π) {H : AddSubgroup G} (hker : π.ker = H)
    (H' : AddSubgroup G') :
    (subFin (H'.comap π)).card = (subFin H').card * (subFin H).card := by
  have hle : H ≤ H'.comap π := fun x hx => by
    change π x ∈ H'
    rw [← hker] at hx; rw [AddMonoidHom.mem_ker.mp hx]; exact AddSubgroup.zero_mem _
  have h2 := card_add_subFin_eq_card_image_hom π hsurj hker (subFin (H'.comap π))
  have hadd : subFin (H'.comap π) + subFin H = subFin (H'.comap π) := by
    apply Subset.antisymm
    · intro z hz
      rcases Finset.mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩
      exact mem_subFin.mpr ((H'.comap π).add_mem (mem_subFin.mp ha) (hle (mem_subFin.mp hb)))
    · intro z hz
      exact Finset.mem_add.mpr ⟨z, hz, 0, mem_subFin.mpr (AddSubgroup.zero_mem _), add_zero z⟩
  have himg : (subFin (H'.comap π)).image π = subFin H' := by
    ext y; simp only [Finset.mem_image, mem_subFin]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; rcases hsurj y with ⟨x, rfl⟩; exact ⟨x, hy, rfl⟩
  rw [hadd, himg] at h2; exact h2

private lemma factor_hom_of_comap {G G1 G2 : Type*}
    [AddCommGroup G] [AddCommGroup G1] [AddCommGroup G2]
    (π1 : G →+ G1) (hsurj1 : Function.Surjective π1)
    (π2 : G →+ G2) (hsurj2 : Function.Surjective π2)
    (H1 : AddSubgroup G1) (hker2 : π2.ker = H1.comap π1) :
    ∃ φ : G1 →+ G2, Function.Surjective φ ∧ (∀ x : G, φ (π1 x) = π2 x) ∧ φ.ker = H1 := by
  have hle : π1.ker ≤ π2.ker := fun x hx => by
    rw [hker2]; change π1 x ∈ H1; rw [AddMonoidHom.mem_ker.mp hx]; exact AddSubgroup.zero_mem _
  let e1 := QuotientAddGroup.quotientKerEquivOfSurjective π1 hsurj1
  let φ : G1 →+ G2 := (QuotientAddGroup.lift π1.ker π2 hle).comp e1.symm.toAddMonoidHom
  have hcomp : ∀ x : G, φ (π1 x) = π2 x := by
    intro x
    have h1 : e1.symm (π1 x) = QuotientAddGroup.mk' π1.ker x := by
      apply e1.injective
      rw [e1.apply_symm_apply]; rfl
    change QuotientAddGroup.lift π1.ker π2 hle (e1.symm (π1 x)) = π2 x
    rw [h1]; rfl
  have hsurjφ : Function.Surjective φ := fun z => by
    rcases hsurj2 z with ⟨x, rfl⟩; exact ⟨π1 x, hcomp x⟩
  have hkerφ : φ.ker = H1 := by
    ext y; rcases hsurj1 y with ⟨x, rfl⟩
    rw [AddMonoidHom.mem_ker, hcomp]
    change x ∈ π2.ker ↔ π1 x ∈ H1
    rw [hker2]; rfl
  exact ⟨φ, hsurjφ, hcomp, hkerφ⟩

private lemma cyclic_stabilizer_quotient {Q r k : ℕ} [NeZero Q]
    {B : Finset (ZMod Q)} {a0 : ZMod Q}
    (h0B : (0 : ZMod Q) ∈ B)
    (hcover : ∀ z : ZMod Q, ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ z ∈ (sumsetPow B j).image (· + j • a0))
    (hgen : ∃ mg : ℕ, 1 ≤ mg ∧ sumsetPow B mg = Finset.univ)
    (hnot_univ : sumsetPow B k ≠ Finset.univ) :
    ∃ (q : ℕ) (_ : NeZero q) (B' : Finset (ZMod q)) (a0' : ZMod q),
      2 ≤ q ∧ (0 : ZMod q) ∈ B' ∧
      (∀ z : ZMod q, ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ z ∈ (sumsetPow B' j).image (· + j • a0')) ∧
      (∃ mg : ℕ, 1 ≤ mg ∧ sumsetPow B' mg = Finset.univ) ∧
      sumsetPow B' k ≠ Finset.univ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → addStab (sumsetPow B' j) = ⊥) := by
  set H0 := addStab (sumsetPow B k)
  rcases zmod_subgroup_eq_ker_castHom H0 with ⟨q, hq_nz, hdvd, hq_mul, hker⟩
  let π : ZMod Q →+ ZMod q := (ZMod.castHom hdvd (ZMod q)).toAddMonoidHom
  have hsurj : Function.Surjective π := ZMod.castHom_surjective hdvd
  let B' := B.image π
  let a0' := π a0
  have h0B' : (0 : ZMod q) ∈ B' := Finset.mem_image.mpr ⟨0, h0B, map_zero π⟩
  have hcover' : ∀ z : ZMod q, ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ z ∈ (sumsetPow B' j).image (· + j • a0') := by
    intro z
    rcases hsurj z with ⟨w, rfl⟩
    rcases hcover w with ⟨j, hj1, hjr, hw⟩
    rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
    refine ⟨j, hj1, hjr, Finset.mem_image.mpr ⟨π x, ?_, by rw [map_add, map_nsmul]⟩⟩
    rw [show B' = B.image π from rfl, ← sumsetPow_image]
    exact Finset.mem_image_of_mem π hx
  have hgen' : ∃ mg : ℕ, 1 ≤ mg ∧ sumsetPow B' mg = Finset.univ := by
    rcases hgen with ⟨mg, hmg1, hmg⟩
    refine ⟨mg, hmg1, ?_⟩
    rw [show B' = B.image π from rfl, ← sumsetPow_image, hmg]
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact hsurj z
  have hnot_univ' : sumsetPow B' k ≠ Finset.univ := by
    intro huniv
    have hcard := card_add_subFin_eq_card_image_hom π hsurj hker (sumsetPow B k)
    rw [add_subFin_eq_self (H := H0) le_rfl, sumsetPow_image, huniv, Finset.card_univ, ZMod.card q,
      hq_mul] at hcard
    exact hnot_univ (Finset.eq_univ_of_card _ (by rw [ZMod.card Q]; exact hcard))
  have hq_ge2 : 2 ≤ q := by
    have hq_pos : 1 ≤ q := NeZero.pos q
    by_contra hlt2
    have hq1 : q = 1 := by omega
    have hne : (sumsetPow B' k).Nonempty := sumsetPow_nonempty ⟨0, h0B'⟩ k
    have hc : (sumsetPow B' k).card = q := by
      have h1 : 1 ≤ (sumsetPow B' k).card := Finset.card_pos.mpr hne
      have h2 : (sumsetPow B' k).card ≤ q := (Finset.card_le_univ _).trans_eq (ZMod.card q)
      omega
    exact hnot_univ' (Finset.eq_univ_of_card _ (by rw [ZMod.card q]; exact hc))
  have hstab_k : addStab (sumsetPow B' k) = ⊥ := by
    rw [show B' = B.image π from rfl, ← sumsetPow_image]
    exact addStab_image_hom_eq_bot π hsurj hker rfl
  have hstab_all : ∀ j : ℕ, 1 ≤ j → j ≤ k → addStab (sumsetPow B' j) = ⊥ := by
    intro j _ hjk
    have hsplit : k = j + (k - j) := by omega
    have hsub : addStab (sumsetPow B' j) ≤ addStab (sumsetPow B' k) := by
      rw [hsplit, sumsetPow_add]
      exact addStab_subset_add _ _
    rw [hstab_k] at hsub
    exact le_bot_iff.mp hsub
  exact ⟨q, hq_nz, B', a0', hq_ge2, h0B', hcover', hgen', hnot_univ', hstab_all⟩

private lemma cyclic_geometric_high_power {ε : ℝ} (hε0 : 0 < ε) :
    let M1 : ℕ := max 10000 (Nat.ceil (1000 / ε) + 100)
    let L0 : ℕ := 6 * M1 + 4
    let Mδ : ℕ := 1000 * L0
    ∃ R0 : ℕ, 1000 ≤ R0 ∧ M1 ≤ R0 ∧
      ∀ {r q : ℕ} [NeZero q] {B : Finset (ZMod q)} {a0 : ZMod q},
        R0 ≤ r → (0 : ZMod q) ∈ B →
        (∀ z : ZMod q, ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ z ∈ (sumsetPow B j).image (· + j • a0)) →
        ∃ u : ℕ,
          200000 * r ≤ u ∧
          ((L0 * u : ℕ) : ℝ) < (ε / 100000) * (r : ℝ) ^ 2 ∧
          ((sumsetPow B (L0 * u)).card : ℝ) <
            (L0 : ℝ) * (1 + 2 / (Mδ : ℝ)) * ((sumsetPow B u).card : ℝ) := by
  intro M1 L0 Mδ
  have hM1_ge : 10000 ≤ M1 := le_max_left _ _
  have hL0_pos : (0 : ℝ) < (L0 : ℝ) := by exact_mod_cast (show 0 < L0 by omega)
  have hMδ_pos : (0 : ℝ) < (Mδ : ℝ) := by exact_mod_cast (show 0 < Mδ by omega)
  let β : ℝ := (L0 : ℝ) * (1 + 2 / (Mδ : ℝ))
  have hβ_gt_L0 : (L0 : ℝ) < β := by
    dsimp only [β]
    have h2 : (0 : ℝ) < 2 / (Mδ : ℝ) := by positivity
    nlinarith only [hL0_pos, h2]
  have hβ_gt1 : (1 : ℝ) < β := by
    have : (1 : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast (show 1 ≤ L0 by omega)
    linarith
  have hratio_nn : 0 ≤ (L0 : ℝ) / β := by positivity
  have hratio_lt1 : (L0 : ℝ) / β < 1 := (div_lt_one (by linarith)).mpr hβ_gt_L0
  have htend : Filter.Tendsto (fun n : ℕ => ((L0 : ℝ) / β) ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt1
  have htarget_pos : (0 : ℝ) < ε / (100000 * (L0 : ℝ) * 200000) := by positivity
  have hev := (Metric.tendsto_atTop.mp htend) (ε / (100000 * (L0 : ℝ) * 200000)) htarget_pos
  rcases hev with ⟨J0, hJ0⟩
  have hJ0_bound : ((L0 : ℝ) / β) ^ J0 < ε / (100000 * (L0 : ℝ) * 200000) := by
    have h1 := hJ0 J0 le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hratio_nn J0)] at h1
    exact h1
  let R0 : ℕ := max (max 1000 M1) (Nat.ceil (β ^ (J0 + 1)) + 10)
  refine ⟨R0, le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro r q _ B a0 hr h0B hcover
  have hr_ge_ceil : (Nat.ceil (β ^ (J0 + 1)) + 10 : ℕ) ≤ r := le_trans (le_max_right _ _) hr
  have hr_gt_pow : β ^ (J0 + 1) < (r : ℝ) := by
    have h1 : β ^ (J0 + 1) ≤ (Nat.ceil (β ^ (J0 + 1)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (β ^ (J0 + 1)) : ℝ) + 10 ≤ (r : ℝ) := by exact_mod_cast hr_ge_ceil
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have : 1000 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
    exact_mod_cast (show 0 < r by omega)
  have hq_le_rBr : q ≤ r * (sumsetPow B r).card := by
    have hsub : (Finset.univ : Finset (ZMod q)) ⊆
        (Finset.Icc 1 r).biUnion (fun j => (sumsetPow B j).image (· + j • a0)) := by
      intro z _
      rcases hcover z with ⟨j, hj1, hjr, hz⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjr⟩, hz⟩
    calc q = (Finset.univ : Finset (ZMod q)).card := (ZMod.card q).symm
      _ ≤ ((Finset.Icc 1 r).biUnion (fun j => (sumsetPow B j).image (· + j • a0))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.Icc 1 r, ((sumsetPow B j).image (· + j • a0)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.Icc 1 r, (sumsetPow B r).card := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
          exact Finset.card_image_le.trans (Finset.card_le_card (sumsetPow_mono_of_zero_mem h0B hjr))
      _ = r * (sumsetPow B r).card := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
  let t : ℕ → ℕ := fun j => L0 ^ j * (200000 * r)
  have ht0_ge_r : r ≤ t 0 := by dsimp only [t]; simp; omega
  have hBr_le_t0 : (sumsetPow B r).card ≤ (sumsetPow B (t 0)).card :=
    Finset.card_le_card (sumsetPow_mono_of_zero_mem h0B ht0_ge_r)
  have hq_le_rt0 : (q : ℝ) ≤ (r : ℝ) * ((sumsetPow B (t 0)).card : ℝ) := by
    have : q ≤ r * (sumsetPow B (t 0)).card := hq_le_rBr.trans (Nat.mul_le_mul_left r hBr_le_t0)
    exact_mod_cast this
  have hexJ : ∃ j : ℕ, (r : ℝ) < β ^ j := by
    rcases (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hβ_gt1) ((r : ℝ) + 1)).exists with
      ⟨j, hj⟩
    exact ⟨j, by linarith⟩
  classical
  let J : ℕ := Nat.find hexJ
  have hJ_gt : (r : ℝ) < β ^ J := Nat.find_spec hexJ
  have hJ_ge : J0 + 2 ≤ J := by
    by_contra hlt
    have hle : J ≤ J0 + 1 := by omega
    have hpow : β ^ J ≤ β ^ (J0 + 1) := pow_le_pow_right₀ (by linarith) hle
    linarith
  have hJm1_le : β ^ (J - 1) ≤ (r : ℝ) := by
    have hnot := Nat.find_min hexJ (show J - 1 < J by omega)
    linarith
  have hex_good : ∃ j < J, ((sumsetPow B (L0 * t j)).card : ℝ) < β * ((sumsetPow B (t j)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hind : ∀ j ≤ J, β ^ j * ((sumsetPow B (t 0)).card : ℝ) ≤ ((sumsetPow B (t j)).card : ℝ) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hstep := hall j (by omega)
        have ht_succ : L0 * t j = t (j + 1) := by dsimp only [t]; rw [pow_succ]; ring
        rw [ht_succ] at hstep
        have hih := ih (by omega)
        rw [pow_succ]
        nlinarith only [hstep, hih, hβ_gt1]
    have hJ_card := hind J le_rfl
    have htJ_le_q : ((sumsetPow B (t J)).card : ℝ) ≤ (q : ℝ) := by
      have : (sumsetPow B (t J)).card ≤ q := (Finset.card_le_univ _).trans_eq (ZMod.card q)
      exact_mod_cast this
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
    have h1 : (q : ℝ) / (r : ℝ) ≤ ((sumsetPow B (t 0)).card : ℝ) := (div_le_iff₀ hr_pos).mpr (by linarith)
    have h2 : β ^ J * ((q : ℝ) / (r : ℝ)) ≤ (q : ℝ) :=
      (mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) J)).trans (hJ_card.trans htJ_le_q)
    have h3 : (q : ℝ) < β ^ J * ((q : ℝ) / (r : ℝ)) := by
      have : (r : ℝ) * (q : ℝ) < β ^ J * (q : ℝ) := mul_lt_mul_of_pos_right hJ_gt hq_pos
      rw [mul_div_assoc', lt_div_iff₀ hr_pos]; linarith
    linarith
  rcases hex_good with ⟨j, hjJ, hgood⟩
  refine ⟨t j, ?_, ?_, hgood⟩
  · dsimp only [t]
    have h1 : 1 ≤ L0 ^ j := Nat.one_le_pow j L0 (by omega)
    nlinarith only [h1]
  · have hstep_le : L0 * t j ≤ t J := by
      have h1 : L0 * t j = t (j + 1) := by dsimp only [t]; rw [pow_succ]; ring
      rw [h1]; dsimp only [t]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
    have htJ_eq : ((t J : ℕ) : ℝ) =
        (L0 : ℝ) * (((L0 : ℝ) / β) ^ (J - 1) * β ^ (J - 1)) * (200000 * (r : ℝ)) := by
      dsimp only [t]
      push_cast
      have hJsplit : J = (J - 1) + 1 := by omega
      conv_lhs => rw [hJsplit, pow_succ]
      have hβ_ne : β ≠ 0 := by linarith
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hβ_ne)]
      ring
    have hpow_le : ((L0 : ℝ) / β) ^ (J - 1) ≤ ((L0 : ℝ) / β) ^ J0 :=
      pow_le_pow_of_le_one hratio_nn hratio_lt1.le (by omega)
    have h1 : ((t J : ℕ) : ℝ) ≤ (L0 : ℝ) * (((L0 : ℝ) / β) ^ J0 * (r : ℝ)) * (200000 * (r : ℝ)) := by
      rw [htJ_eq]
      have h2 : ((L0 : ℝ) / β) ^ (J - 1) * β ^ (J - 1) ≤ ((L0 : ℝ) / β) ^ J0 * (r : ℝ) :=
        mul_le_mul hpow_le hJm1_le (pow_nonneg (by linarith) _) (pow_nonneg hratio_nn _)
      have h3 : 0 ≤ (L0 : ℝ) * (200000 * (r : ℝ)) := by positivity
      have h4 := mul_le_mul_of_nonneg_left h2 h3
      linarith
    have h2 : (L0 : ℝ) * (((L0 : ℝ) / β) ^ J0 * (r : ℝ)) * (200000 * (r : ℝ)) <
        (ε / 100000) * (r : ℝ) ^ 2 := by
      have h3 : (L0 : ℝ) * 200000 * ((L0 : ℝ) / β) ^ J0 < ε / 100000 := by
        have h4 := (lt_div_iff₀ (show (0 : ℝ) < 100000 * (L0 : ℝ) * 200000 by positivity)).mp hJ0_bound
        linarith
      have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := sq_pos_of_pos hr_pos
      nlinarith only [h3, hr2_pos]
    have hcast_le : ((L0 * t j : ℕ) : ℝ) ≤ ((t J : ℕ) : ℝ) := by exact_mod_cast hstep_le
    linarith

private lemma kneser_sparse_bound {q k t C : ℕ} [NeZero q] {B : Finset (ZMod q)}
    (ht : 1 ≤ t) (htk : t < k) (h0B : (0 : ZMod q) ∈ B)
    (hnot_univ : sumsetPow B k ≠ Finset.univ)
    (hstab_all : ∀ j : ℕ, 1 ≤ j → j ≤ k → addStab (sumsetPow B j) = ⊥)
    (hV_ge : 200000 ≤ (sumsetPow B t).card)
    (hdense : q ≤ (sumsetPow B t).card * C)
    (hC_pos : 1 ≤ C) :
    k ≤ (C + 2 + C / 100000) * t := by
  set V := sumsetPow B t
  have h0V : (0 : ZMod q) ∈ V := zero_mem_sumsetPow h0B t
  let n0 : ℕ := k / t
  have hn0_pos : 1 ≤ n0 := Nat.div_pos (by omega) ht
  have hn0_mul_le : t * n0 ≤ k := by rw [mul_comm]; exact Nat.div_mul_le_self k t
  have hk_lt_n0 : k < (n0 + 1) * t := by
    have h1 := Nat.lt_div_mul_add (a := k) (b := t) (by omega)
    dsimp only [n0]; linarith
  have hVn0_lt_q : (sumsetPow V n0).card < q := by
    rw [sumsetPow_mul]
    have hsub : sumsetPow B (t * n0) ⊆ sumsetPow B k := sumsetPow_mono_of_zero_mem h0B hn0_mul_le
    have hne : sumsetPow B (t * n0) ≠ Finset.univ := fun heq =>
      hnot_univ (Finset.eq_univ_iff_forall.mpr fun x => hsub (heq ▸ Finset.mem_univ x))
    exact (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)).trans_eq (ZMod.card q)
  have hkn := kneser_sumsetPow_trivial_stab (S := V) ⟨0, h0V⟩ hn0_pos
    (by rw [sumsetPow_mul]; exact hstab_all (t * n0) (by nlinarith only [ht, hn0_pos]) hn0_mul_le)
  have hmul_lt : n0 * (V.card - 1) < q := by
    rw [Nat.mul_sub_left_distrib, mul_one]; omega
  have hn0_le : n0 ≤ C + 1 + C / 100000 := by
    have h1 : n0 * (V.card - 1) < V.card * C := lt_of_lt_of_le hmul_lt hdense
    have h2 : 100000 * (C / 100000) + 100000 > C := by omega
    have hV1 : V.card = (V.card - 1) + 1 := by omega
    nlinarith only [h1, h2, hV_ge, hV1, hC_pos]
  have h3 : (n0 + 1) * t ≤ (C + 2 + C / 100000) * t := Nat.mul_le_mul_right t (by omega)
  omega

private lemma kneser_half_full_impossible {M1 n_mult s_card k_card u_card l0_card : ℕ}
    (hM1 : 10000 ≤ M1)
    (hn_ge : 4 * M1 + 2 ≤ n_mult)
    (hs_ge : 200000 ≤ s_card)
    (hk_pos : 1 ≤ k_card)
    (hkn : (n_mult * s_card - n_mult) * k_card ≤ l0_card)
    (hhalf : 2 * u_card ≤ s_card * k_card)
    (hl0 : (l0_card : ℝ) < ((6 * M1 + 4 : ℕ) : ℝ) *
      (1 + 2 / ((1000 * (6 * M1 + 4) : ℕ) : ℝ)) * (u_card : ℝ)) : False := by
  set L0 := 6 * M1 + 4
  set Mδ := 1000 * L0
  have hsub_le : n_mult ≤ n_mult * s_card := Nat.le_mul_of_pos_right n_mult (by omega)
  have hknR : ((n_mult : ℝ) * (s_card : ℝ) - (n_mult : ℝ)) * (k_card : ℝ) ≤ (l0_card : ℝ) := by
    have h1 : (((n_mult * s_card - n_mult) * k_card : ℕ) : ℝ) ≤ (l0_card : ℝ) := by exact_mod_cast hkn
    rwa [Nat.cast_mul, Nat.cast_sub hsub_le, Nat.cast_mul] at h1
  have hhalfR : (u_card : ℝ) ≤ (1 / 2 : ℝ) * (s_card : ℝ) * (k_card : ℝ) := by
    have h : (2 : ℝ) * (u_card : ℝ) ≤ (s_card : ℝ) * (k_card : ℝ) := by exact_mod_cast hhalf
    linarith
  have hMδ_gt : (2 / (Mδ : ℝ)) ≤ 1 / 1000 := by
    have h1 : (2000 : ℝ) ≤ (Mδ : ℝ) := by exact_mod_cast (show 2000 ≤ Mδ by omega)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsR : (200000 : ℝ) ≤ (s_card : ℝ) := by exact_mod_cast hs_ge
  have hkR : (0 : ℝ) < (k_card : ℝ) := by exact_mod_cast hk_pos
  have hM1R : (10000 : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast hM1
  have hnR : 4 * (M1 : ℝ) + 2 ≤ (n_mult : ℝ) := by exact_mod_cast hn_ge
  have hL0R : (L0 : ℝ) = 6 * (M1 : ℝ) + 4 := by exact_mod_cast rfl
  have hprod_pos : (0 : ℝ) < (s_card : ℝ) * (k_card : ℝ) := by positivity
  have hupper : (l0_card : ℝ) <
      ((L0 : ℝ) * (1 + 1 / 1000) / 2) * ((s_card : ℝ) * (k_card : ℝ)) := by
    have h1 : (L0 : ℝ) * (1 + 2 / (Mδ : ℝ)) ≤ (L0 : ℝ) * (1 + 1 / 1000) := by
      have hL0pos : (0 : ℝ) ≤ (L0 : ℝ) := by positivity
      nlinarith only [hMδ_gt, hL0pos]
    have h2 : (L0 : ℝ) * (1 + 2 / (Mδ : ℝ)) * (u_card : ℝ) ≤
        (L0 : ℝ) * (1 + 1 / 1000) * ((1 / 2 : ℝ) * (s_card : ℝ) * (k_card : ℝ)) :=
      mul_le_mul h1 hhalfR (by positivity) (by positivity)
    linarith
  have hlower : ((n_mult : ℝ) - (n_mult : ℝ) / 200000) * ((s_card : ℝ) * (k_card : ℝ)) ≤
      (l0_card : ℝ) := by
    have h1 : (n_mult : ℝ) ≤ ((n_mult : ℝ) / 200000) * (s_card : ℝ) := by
      have : (0 : ℝ) ≤ (n_mult : ℝ) := by positivity
      nlinarith only [hsR, this]
    have h2 : ((n_mult : ℝ) - (n_mult : ℝ) / 200000) * (s_card : ℝ) ≤
        (n_mult : ℝ) * (s_card : ℝ) - (n_mult : ℝ) := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hkR.le
    linarith
  have hcmp : (n_mult : ℝ) - (n_mult : ℝ) / 200000 < (L0 : ℝ) * (1 + 1 / 1000) / 2 := by
    nlinarith only [hlower, hupper, hprod_pos]
  nlinarith only [hcmp, hnR, hL0R, hM1R]

private lemma cyclic_maximal_subgroup_core {ε : ℝ}
    {r q k u : ℕ} [NeZero q] {B : Finset (ZMod q)}
    (hr : 1000 ≤ r) (hq2 : 2 ≤ q) (h0B : (0 : ZMod q) ∈ B)
    (hgen : ∃ mg : ℕ, 1 ≤ mg ∧ sumsetPow B mg = Finset.univ)
    (hnot_univ : sumsetPow B k ≠ Finset.univ)
    (hstab_all : ∀ j : ℕ, 1 ≤ j → j ≤ k → addStab (sumsetPow B j) = ⊥)
    (hk_big : (1 / 3 + ε) * (r : ℝ) ^ 2 ≤ (k : ℝ))
    (hu_lo : 200000 * r ≤ u)
    (hu_hi : (((6 * max 10000 (Nat.ceil (1000 / ε) + 100) + 4) * u : ℕ) : ℝ) <
      (ε / 100000) * (r : ℝ) ^ 2)
    (hdbl_u : ((sumsetPow B ((6 * max 10000 (Nat.ceil (1000 / ε) + 100) + 4) * u)).card : ℝ) <
      ((6 * max 10000 (Nat.ceil (1000 / ε) + 100) + 4 : ℕ) : ℝ) *
        (1 + 2 / ((1000 * (6 * max 10000 (Nat.ceil (1000 / ε) + 100) + 4) : ℕ) : ℝ)) *
        ((sumsetPow B u).card : ℝ)) :
    let M1 : ℕ := max 10000 (Nat.ceil (1000 / ε) + 100)
    let L0 : ℕ := 6 * M1 + 4
    let U : Finset (ZMod q) := sumsetPow B u
    U.card * (20000 * M1) < q ∧
    (sumsetPow U L0).card * 10000 < q ∧
    ∃ (K : AddSubgroup (ZMod q)) (m : ℕ) (_ : NeZero m) (hdvd : m ∣ q) (y0 : ZMod q),
      m * (subFin K).card = q ∧
      (ZMod.castHom hdvd (ZMod m)).toAddMonoidHom.ker = K ∧
      10000 < m ∧
      (y0 + y0) +ᵥ subFin K ⊆ U + U ∧
      (∀ (K' : AddSubgroup (ZMod q)), (subFin K).card < (subFin K').card →
        ∀ y : ZMod q, 2 * (U ∩ (y +ᵥ subFin K')).card ≤ (subFin K').card) ∧
      addStab (sumsetPow (U.image (ZMod.castHom hdvd (ZMod m)).toAddMonoidHom) (6 * M1 + 2)) = ⊥ := by
  classical
  set M1 : ℕ := max 10000 (Nat.ceil (1000 / ε) + 100)
  set L0 : ℕ := 6 * M1 + 4
  set U : Finset (ZMod q) := sumsetPow B u
  have hM1_ge : 10000 ≤ M1 := le_max_left _ _
  have hu_pos : 1 ≤ u := by omega
  have hu_ge200k : 200000 ≤ u := by nlinarith only [hu_lo, hr]
  have hL0_ge1 : 1 ≤ L0 := by omega
  have hL0u_lt_k : L0 * u < k := by
    have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
    have : ((L0 * u : ℕ) : ℝ) < (k : ℝ) := by nlinarith only [hu_hi, hk_big, hr2_pos]
    exact_mod_cast this
  have hu_lt_k : u < k := by nlinarith only [hL0u_lt_k, hL0_ge1]
  have h0U : (0 : ZMod q) ∈ U := zero_mem_sumsetPow h0B u
  have hB_card2 : 2 ≤ B.card := card_ge_two_of_gen_zmod hq2 h0B hgen
  have hU_card_ge : u + 1 ≤ U.card := by
    have hkn := kneser_sumsetPow_trivial_stab (S := B) ⟨0, h0B⟩ hu_pos (hstab_all u hu_pos (by omega))
    change u * B.card ≤ U.card + (u - 1) at hkn
    have h2u : u * 2 ≤ u * B.card := Nat.mul_le_mul_left u hB_card2
    omega
  have hU_ge200k : 200000 ≤ (sumsetPow B u).card := by change 200000 ≤ U.card; omega
  have hU_sparse : U.card * (20000 * M1) < q := by
    by_contra hdense; push Not at hdense
    have hk_le := kneser_sparse_bound hu_pos hu_lt_k
      h0B hnot_univ hstab_all hU_ge200k hdense (by omega)
    have hcoeff : 20000 * M1 + 2 + 20000 * M1 / 100000 ≤ 4000 * L0 := by omega
    have hk_le2 : k ≤ 4000 * (L0 * u) := by
      have h1 := Nat.mul_le_mul_right u hcoeff
      nlinarith only [hk_le, h1]
    have hk_leR : (k : ℝ) ≤ 4000 * ((L0 * u : ℕ) : ℝ) := by exact_mod_cast hk_le2
    have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
    nlinarith only [hk_leR, hu_hi, hk_big, hr2_pos]
  have hL0U_sparse : (sumsetPow U L0).card * 10000 < q := by
    by_contra hdense; push Not at hdense
    have hUL0 : sumsetPow U L0 = sumsetPow B (L0 * u) := by rw [sumsetPow_mul, mul_comm]
    rw [hUL0] at hdense
    have hu_le_L0u : u ≤ L0 * u := Nat.le_mul_of_pos_left u hL0_ge1
    have hV0_ge : 200000 ≤ (sumsetPow B (L0 * u)).card :=
      hU_ge200k.trans (Finset.card_le_card (sumsetPow_mono_of_zero_mem h0B hu_le_L0u))
    have hk_le := kneser_sparse_bound (by nlinarith only [hL0_ge1, hu_pos]) hL0u_lt_k
      h0B hnot_univ hstab_all hV0_ge hdense (by omega)
    have hk_le2 : k ≤ 10003 * (L0 * u) := by
      have h1 : 10000 + 2 + 10000 / 100000 ≤ 10003 := by omega
      have h2 := Nat.mul_le_mul_right (L0 * u) h1
      omega
    have hk_leR : (k : ℝ) ≤ 10003 * ((L0 * u : ℕ) : ℝ) := by exact_mod_cast hk_le2
    have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
    nlinarith only [hk_leR, hu_hi, hk_big, hr2_pos]
  -- Pick maximal half-full subgroup K
  let GoodD : Finset ℕ := (Finset.range (q + 1)).filter (fun d =>
    ∃ (K : AddSubgroup (ZMod q)) (y0 : ZMod q),
      (subFin K).card = d ∧ (subFin K).card < 2 * (U ∩ (y0 +ᵥ subFin K)).card)
  have h1_mem : 1 ∈ GoodD := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⊥, 0, by simp [subFin_bot], ?_⟩
    have h0mem : (0 : ZMod q) ∈ U ∩ ((0 : ZMod q) +ᵥ subFin (⊥ : AddSubgroup (ZMod q))) :=
      Finset.mem_inter.mpr ⟨h0U, mem_vadd_add.mpr ⟨0, mem_subFin.mpr (AddSubgroup.zero_mem _), add_zero 0⟩⟩
    have hpos : 1 ≤ (U ∩ ((0 : ZMod q) +ᵥ subFin (⊥ : AddSubgroup (ZMod q)))).card :=
      Finset.card_pos.mpr ⟨0, h0mem⟩
    have hbot : (subFin (⊥ : AddSubgroup (ZMod q))).card = 1 := by simp [subFin_bot]
    omega
  let dmax : ℕ := GoodD.max' ⟨1, h1_mem⟩
  rcases (Finset.mem_filter.mp (Finset.max'_mem GoodD ⟨1, h1_mem⟩)).2 with ⟨K, y0, hKcard, hKhalf⟩
  have hK_max : ∀ (K' : AddSubgroup (ZMod q)), (subFin K).card < (subFin K').card →
      ∀ y : ZMod q, 2 * (U ∩ (y +ᵥ subFin K')).card ≤ (subFin K').card := by
    intro K' hgt y
    by_contra hlt; push Not at hlt
    have hle_q : (subFin K').card ≤ q := (Finset.card_le_univ _).trans_eq (ZMod.card q)
    have hmem : (subFin K').card ∈ GoodD :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), K', y, rfl, hlt⟩
    have hle : (subFin K').card ≤ (subFin K).card := hKcard ▸ Finset.le_max' GoodD _ hmem
    omega
  have hK_coset_UU : (y0 + y0) +ᵥ subFin K ⊆ U + U := by
    intro z hz
    rcases mem_vadd_add.mp hz with ⟨k0, hk0, rfl⟩
    let A1 := U ∩ (y0 +ᵥ subFin K)
    let A2 := A1.image (fun x => y0 + y0 + k0 - x)
    have hA1_sub : A1 ⊆ y0 +ᵥ subFin K := Finset.inter_subset_right
    have hA2_sub : A2 ⊆ y0 +ᵥ subFin K := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
      rcases mem_vadd_add.mp (hA1_sub hx) with ⟨k1, hk1, rfl⟩
      exact mem_vadd_add.mpr ⟨k0 - k1,
        mem_subFin.mpr (K.sub_mem (mem_subFin.mp hk0) (mem_subFin.mp hk1)), by abel⟩
    have hA2_card : A2.card = A1.card := Finset.card_image_of_injective A1 (fun a b h => by
      have := congrArg (fun t => y0 + y0 + k0 - t) h; simpa using this)
    have hnot_disj : ¬ Disjoint A1 A2 := by
      intro hdisj
      have hcard := Finset.card_union_of_disjoint hdisj
      have hle := Finset.card_le_card (Finset.union_subset hA1_sub hA2_sub)
      rw [Finset.card_vadd_finset] at hle
      have hA1eq : A1.card = (U ∩ (y0 +ᵥ subFin K)).card := rfl
      omega
    rcases Finset.not_disjoint_iff.mp hnot_disj with ⟨x1, hx1A1, hx1A2⟩
    rcases Finset.mem_image.mp hx1A2 with ⟨x2, hx2A1, hx1_eq⟩
    exact Finset.mem_add.mpr ⟨x1, (Finset.mem_inter.mp hx1A1).1, x2, (Finset.mem_inter.mp hx2A1).1,
      by rw [← hx1_eq]; abel⟩
  rcases zmod_subgroup_eq_ker_castHom K with ⟨m, hm_nz, hdvdK, hmK_eq, hkerK⟩
  let πK : ZMod q →+ ZMod m := (ZMod.castHom hdvdK (ZMod m)).toAddMonoidHom
  have hsurjK : Function.Surjective πK := ZMod.castHom_surjective hdvdK
  set SK := U.image πK
  set n6 := 6 * M1 + 2
  have hn6_L0 : n6 + 2 = L0 := by omega
  set H'' := addStab (sumsetPow SK n6)
  let K'' := H''.comap πK
  rcases zmod_subgroup_eq_ker_castHom K'' with ⟨m'', hm''_nz, hdvdK'', hm''K''_eq, hkerK''⟩
  let πK'' : ZMod q →+ ZMod m'' := (ZMod.castHom hdvdK'' (ZMod m'')).toAddMonoidHom
  have hsurjK'' : Function.Surjective πK'' := ZMod.castHom_surjective hdvdK''
  have hK''_card : (subFin K'').card = (subFin H'').card * (subFin K).card :=
    card_subFin_comap_hom πK hsurjK hkerK H''
  have hK''_coset_L0 : (y0 + y0) +ᵥ subFin K'' ⊆ sumsetPow U L0 := by
    intro z hz
    rcases mem_vadd_add.mp hz with ⟨k'', hk'', rfl⟩
    have h0_n6 : (0 : ZMod m) ∈ sumsetPow SK n6 :=
      zero_mem_sumsetPow (Finset.mem_image.mpr ⟨0, h0U, map_zero πK⟩) n6
    have hk''_in : πK k'' ∈ sumsetPow SK n6 := by
      have := ((mem_subFin.mp hk'') 0).mp h0_n6; simpa using this
    rw [show SK = U.image πK from rfl, ← sumsetPow_image] at hk''_in
    rcases Finset.mem_image.mp hk''_in with ⟨w, hw, hwk''⟩
    have hdiffK : k'' - w ∈ subFin K := mem_subFin.mpr (by
      rw [← hkerK, AddMonoidHom.mem_ker, map_sub, hwk'', sub_self])
    have hy0_mem : (y0 + y0) + (k'' - w) ∈ U + U :=
      hK_coset_UU (mem_vadd_add.mpr ⟨k'' - w, hdiffK, rfl⟩)
    rw [← hn6_L0, sumsetPow_add, show sumsetPow U 2 = U + U from by
      rw [sumsetPow_succ, sumsetPow_one]]
    exact Finset.mem_add.mpr ⟨w, hw, (y0 + y0) + (k'' - w), hy0_mem, by abel⟩
  have hm''_gt : 10000 < m'' := by
    by_contra hle
    have hcard_ge : (subFin K'').card ≤ (sumsetPow U L0).card := by
      rw [← Finset.card_vadd_finset (y0 + y0) (subFin K'')]
      exact Finset.card_le_card hK''_coset_L0
    have hmul : q ≤ (sumsetPow U L0).card * 10000 := by
      have h1 : m'' * (subFin K'').card ≤ 10000 * (sumsetPow U L0).card :=
        Nat.mul_le_mul (by omega) hcard_ge
      rw [hm''K''_eq] at h1; linarith
    omega
  have hm_gt : 10000 < m := by
    have hHpos : 1 ≤ (subFin H'').card := card_subFin_pos H''
    have hKpos : 1 ≤ (subFin K).card := card_subFin_pos K
    nlinarith only [hmK_eq, hm''K''_eq, hK''_card, hm''_gt, hHpos, hKpos]
  rcases factor_hom_of_comap πK hsurjK πK'' hsurjK'' H'' hkerK'' with ⟨φ'', hφ''_surj, hφ''_comp, hφ''_ker⟩
  have himg_n6 : (sumsetPow SK n6).image φ'' = sumsetPow (U.image πK'') n6 := by
    rw [sumsetPow_image, show SK = U.image πK from rfl, Finset.image_image]
    congr 1; exact Finset.image_congr fun x _ => hφ''_comp x
  have hSK''_stab : addStab (sumsetPow (U.image πK'') n6) = ⊥ := by
    rw [← himg_n6]; exact addStab_image_hom_eq_bot φ'' hφ''_surj hφ''_ker rfl
  have hgen'' : ∃ mg : ℕ, 1 ≤ mg ∧ sumsetPow (B.image πK'') mg = Finset.univ := by
    rcases hgen with ⟨mg, hmg1, hmg⟩
    refine ⟨mg, hmg1, ?_⟩
    rw [← sumsetPow_image, hmg]; ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact hsurjK'' z
  have hBK''_card2 : 2 ≤ (B.image πK'').card :=
    card_ge_two_of_gen_zmod (by omega) (Finset.mem_image.mpr ⟨0, h0B, map_zero πK''⟩) hgen''
  have hSK''_ge : u + 1 ≤ (U.image πK'').card := by
    have hUimg : U.image πK'' = sumsetPow (B.image πK'') u := sumsetPow_image πK'' B u
    have hstab_u : addStab (sumsetPow (B.image πK'') u) = ⊥ := by
      have hsplit : u * n6 = u + u * (n6 - 1) := by
        calc u * n6 = u * (1 + (n6 - 1)) := by congr 1; omega
          _ = u + u * (n6 - 1) := by rw [Nat.mul_add, mul_one]
      have hsub : addStab (sumsetPow (B.image πK'') u) ≤ addStab (sumsetPow (B.image πK'') (u * n6)) := by
        rw [hsplit, sumsetPow_add]; exact addStab_subset_add _ _
      rw [← sumsetPow_mul, ← hUimg] at hsub
      rw [hSK''_stab] at hsub
      exact le_bot_iff.mp (hUimg ▸ hsub)
    have hkn := kneser_sumsetPow_trivial_stab (S := B.image πK'')
      ⟨0, Finset.mem_image.mpr ⟨0, h0B, map_zero πK''⟩⟩ hu_pos hstab_u
    rw [← hUimg] at hkn
    have h2u : u * 2 ≤ u * (B.image πK'').card := Nat.mul_le_mul_left u hBK''_card2
    omega
  have hH''_bot : H'' = ⊥ := by
    by_contra hne
    have hH''_ge2 : 2 ≤ (subFin H'').card := by
      have hpos := card_subFin_pos H''
      have hne1 : (subFin H'').card ≠ 1 := fun h => hne ((card_subFin_eq_one_iff H'').mp h)
      omega
    have hK''_gt : (subFin K).card < (subFin K'').card := by
      have hKpos : 1 ≤ (subFin K).card := card_subFin_pos K
      nlinarith only [hK''_card, hH''_ge2, hKpos]
    have hU_half : 2 * U.card ≤ (U.image πK'').card * (subFin K'').card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := πK'') (s := U) (t := U.image πK'')
        (fun x hx => Finset.mem_image_of_mem πK'' hx)
      rw [hfib, Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun r hr => ?_
      rcases Finset.mem_image.mp hr with ⟨y, _, rfl⟩
      have hsub : U.filter (fun x => πK'' x = πK'' y) ⊆ U ∩ (y +ᵥ subFin K'') := fun x hx =>
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).1, mem_vadd_add.mpr ⟨x - y, mem_subFin.mpr (by
          rw [← hkerK'', AddMonoidHom.mem_ker, map_sub, (Finset.mem_filter.mp hx).2, sub_self]), by abel⟩⟩
      exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans (hK_max K'' hK''_gt y)
    have hkn := kneser_sumsetPow_trivial_stab (S := U.image πK'')
      ⟨0, Finset.mem_image.mpr ⟨0, h0U, map_zero πK''⟩⟩ (show 1 ≤ n6 by omega) hSK''_stab
    have hL0_ge : (sumsetPow (U.image πK'') n6).card * (subFin K'').card ≤ (sumsetPow U L0).card := by
      have h1 : (sumsetPow SK n6).card = (sumsetPow (U.image πK'') n6).card * (subFin H'').card := by
        have h2 := card_add_subFin_eq_card_image_hom φ'' hφ''_surj hφ''_ker (sumsetPow SK n6)
        rw [add_subFin_eq_self (H := H'') le_rfl, himg_n6] at h2; exact h2
      have h3 : (sumsetPow SK n6).card * (subFin K).card ≤ (sumsetPow U L0).card := by
        have hUeq : sumsetPow U L0 = (U + U) + sumsetPow U n6 := by
          rw [← hn6_L0, add_comm n6 2, sumsetPow_add, sumsetPow_succ, sumsetPow_one]
        rw [hUeq, show SK = U.image πK from rfl, ← sumsetPow_image]
        exact card_image_hom_mul_le_of_coset πK hsurjK hkerK hK_coset_UU
      rw [h1, mul_assoc, ← hK''_card] at h3; exact h3
    have hkn2 : (n6 * (U.image πK'').card - n6) * (subFin K'').card ≤ (sumsetPow U L0).card :=
      (Nat.mul_le_mul_right _ (by omega)).trans hL0_ge
    have hl0R : ((sumsetPow U L0).card : ℝ) <
        ((6 * M1 + 4 : ℕ) : ℝ) * (1 + 2 / ((1000 * (6 * M1 + 4) : ℕ) : ℝ)) * (U.card : ℝ) := by
      rw [sumsetPow_mul, mul_comm]; exact hdbl_u
    exact kneser_half_full_impossible hM1_ge (by omega) (by omega) (card_subFin_pos K'') hkn2 hU_half hl0R
  exact ⟨hU_sparse, hL0U_sparse, K, m, hm_nz, hdvdK, y0, hmK_eq, hkerK, hm_gt, hK_coset_UU, hK_max, hH''_bot⟩

private lemma cyclic_maximal_subgroup_no_coset {ε : ℝ}
    {r q u m : ℕ} [NeZero q] [NeZero m] {hdvdK : m ∣ q}
    {B : Finset (ZMod q)} {K : AddSubgroup (ZMod q)} {y0 : ZMod q}
    (hr : 1000 ≤ r) (h0B : (0 : ZMod q) ∈ B)
    (hgen : ∃ mg : ℕ, 1 ≤ mg ∧ sumsetPow B mg = Finset.univ)
    (hu_lo : 200000 * r ≤ u)
    (hkerK : (ZMod.castHom hdvdK (ZMod m)).toAddMonoidHom.ker = K)
    (hK_coset_UU : (y0 + y0) +ᵥ subFin K ⊆ sumsetPow B u + sumsetPow B u)
    (hK_max : ∀ (K' : AddSubgroup (ZMod q)), (subFin K).card < (subFin K').card →
      ∀ y : ZMod q, 2 * (sumsetPow B u ∩ (y +ᵥ subFin K')).card ≤ (subFin K').card)
    (hL0U_sparse : (sumsetPow (sumsetPow B u) (6 * max 10000 (Nat.ceil (1000 / ε) + 100) + 4)).card * 10000 < q)
    (hdbl_u : ((sumsetPow B ((6 * max 10000 (Nat.ceil (1000 / ε) + 100) + 4) * u)).card : ℝ) <
      ((6 * max 10000 (Nat.ceil (1000 / ε) + 100) + 4 : ℕ) : ℝ) *
        (1 + 2 / ((1000 * (6 * max 10000 (Nat.ceil (1000 / ε) + 100) + 4) : ℕ) : ℝ)) *
        ((sumsetPow B u).card : ℝ)) :
    ∀ (K0 : AddSubgroup (ZMod m)) (x0 : ZMod m), 2 ≤ (subFin K0).card →
      ¬ (x0 +ᵥ subFin K0 ⊆
        sumsetPow (B.image (ZMod.castHom hdvdK (ZMod m)).toAddMonoidHom)
          (max 10000 (Nat.ceil (1000 / ε) + 100) * u) +
        sumsetPow (B.image (ZMod.castHom hdvdK (ZMod m)).toAddMonoidHom)
          (max 10000 (Nat.ceil (1000 / ε) + 100) * u)) := by
  classical
  set M1 : ℕ := max 10000 (Nat.ceil (1000 / ε) + 100)
  set L0 : ℕ := 6 * M1 + 4
  set U : Finset (ZMod q) := sumsetPow B u
  let πK : ZMod q →+ ZMod m := (ZMod.castHom hdvdK (ZMod m)).toAddMonoidHom
  have hsurjK : Function.Surjective πK := ZMod.castHom_surjective hdvdK
  set SK := U.image πK
  have hM1_ge : 10000 ≤ M1 := le_max_left _ _
  have hu_pos : 1 ≤ u := by omega
  have h0U : (0 : ZMod q) ∈ U := zero_mem_sumsetPow h0B u
  have hTK_add_eq : sumsetPow (B.image πK) (M1 * u) + sumsetPow (B.image πK) (M1 * u) =
      sumsetPow SK (2 * M1) := by
    rw [show SK = U.image πK from rfl, show U = sumsetPow B u from rfl, sumsetPow_image,
      sumsetPow_mul, ← sumsetPow_add]
    congr 1; ring
  intro K0 x0 hK0_ge2 hcos0
  rw [hTK_add_eq] at hcos0
  let K1 : AddSubgroup (ZMod q) := K0.comap πK
  rcases zmod_subgroup_eq_ker_castHom K1 with ⟨m1, hm1_nz, hdvdK1, _, hkerK1⟩
  let πK1 : ZMod q →+ ZMod m1 := (ZMod.castHom hdvdK1 (ZMod m1)).toAddMonoidHom
  have hsurjK1 : Function.Surjective πK1 := ZMod.castHom_surjective hdvdK1
  have hK1_card : (subFin K1).card = (subFin K0).card * (subFin K).card :=
    card_subFin_comap_hom πK hsurjK hkerK K0
  rcases hsurjK x0 with ⟨x0', rfl⟩
  have hK1_coset : (x0' + y0 + y0) +ᵥ subFin K1 ⊆ sumsetPow U (2 * M1 + 2) := by
    intro z hz
    rcases mem_vadd_add.mp hz with ⟨k1, hk1, rfl⟩
    have hmem : πK x0' + πK k1 ∈ sumsetPow SK (2 * M1) :=
      hcos0 (mem_vadd_add.mpr ⟨πK k1, mem_subFin.mpr (show πK k1 ∈ K0 from (mem_subFin (H := K1)).mp hk1), rfl⟩)
    rw [show SK = U.image πK from rfl, ← sumsetPow_image] at hmem
    rcases Finset.mem_image.mp hmem with ⟨w, hw, hweq⟩
    have hdiff : x0' + k1 - w ∈ subFin K := mem_subFin.mpr (by
      rw [← hkerK, AddMonoidHom.mem_ker, map_sub, map_add, hweq, sub_self])
    have hy0_mem : (y0 + y0) + (x0' + k1 - w) ∈ U + U :=
      hK_coset_UU (mem_vadd_add.mpr ⟨x0' + k1 - w, hdiff, rfl⟩)
    rw [sumsetPow_add, show sumsetPow U 2 = U + U from by rw [sumsetPow_succ, sumsetPow_one]]
    exact Finset.mem_add.mpr ⟨w, hw, (y0 + y0) + (x0' + k1 - w), hy0_mem, by abel⟩
  set n4 := 4 * M1 + 2
  have hn4_L0 : (2 * M1 + 2) + n4 = L0 := by omega
  set S1 := U.image πK1
  set H1 := addStab (sumsetPow S1 n4)
  let K2 := H1.comap πK1
  rcases zmod_subgroup_eq_ker_castHom K2 with ⟨m2, hm2_nz, hdvdK2, hm2K2_eq, hkerK2⟩
  let πK2 : ZMod q →+ ZMod m2 := (ZMod.castHom hdvdK2 (ZMod m2)).toAddMonoidHom
  have hsurjK2 : Function.Surjective πK2 := ZMod.castHom_surjective hdvdK2
  have hK2_card : (subFin K2).card = (subFin H1).card * (subFin K1).card :=
    card_subFin_comap_hom πK1 hsurjK1 hkerK1 H1
  have hK2_gt_K : (subFin K).card < (subFin K2).card := by
    have hH1pos : 1 ≤ (subFin H1).card := card_subFin_pos H1
    have hKpos : 1 ≤ (subFin K).card := card_subFin_pos K
    nlinarith only [hK1_card, hK2_card, hK0_ge2, hH1pos, hKpos]
  have hK2_coset_L0 : (x0' + y0 + y0) +ᵥ subFin K2 ⊆ sumsetPow U L0 := by
    intro z hz
    rcases mem_vadd_add.mp hz with ⟨k2, hk2, rfl⟩
    have h0_n4 : (0 : ZMod m1) ∈ sumsetPow S1 n4 :=
      zero_mem_sumsetPow (Finset.mem_image.mpr ⟨0, h0U, map_zero πK1⟩) n4
    have hk2_in : πK1 k2 ∈ sumsetPow S1 n4 := by
      have := ((mem_subFin.mp hk2) 0).mp h0_n4; simpa using this
    rw [show S1 = U.image πK1 from rfl, ← sumsetPow_image] at hk2_in
    rcases Finset.mem_image.mp hk2_in with ⟨w, hw, hwk2⟩
    have hdiff : k2 - w ∈ subFin K1 := mem_subFin.mpr (by
      rw [← hkerK1, AddMonoidHom.mem_ker, map_sub, hwk2, sub_self])
    have hcos_mem : (x0' + y0 + y0) + (k2 - w) ∈ sumsetPow U (2 * M1 + 2) :=
      hK1_coset (mem_vadd_add.mpr ⟨k2 - w, hdiff, rfl⟩)
    rw [← hn4_L0, sumsetPow_add]
    exact Finset.mem_add.mpr ⟨(x0' + y0 + y0) + (k2 - w), hcos_mem, w, hw, by abel⟩
  have hm2_gt : 10000 < m2 := by
    by_contra hle
    have hcard_ge : (subFin K2).card ≤ (sumsetPow U L0).card := by
      rw [← Finset.card_vadd_finset (x0' + y0 + y0) (subFin K2)]
      exact Finset.card_le_card hK2_coset_L0
    have hmul : q ≤ (sumsetPow U L0).card * 10000 := by
      have h1 : m2 * (subFin K2).card ≤ 10000 * (sumsetPow U L0).card :=
        Nat.mul_le_mul (by omega) hcard_ge
      rw [hm2K2_eq] at h1; linarith
    omega
  rcases factor_hom_of_comap πK1 hsurjK1 πK2 hsurjK2 H1 hkerK2 with ⟨φ2, hφ2_surj, hφ2_comp, hφ2_ker⟩
  have himg_n4 : (sumsetPow S1 n4).image φ2 = sumsetPow (U.image πK2) n4 := by
    rw [sumsetPow_image, show S1 = U.image πK1 from rfl, Finset.image_image]
    congr 1; exact Finset.image_congr fun x _ => hφ2_comp x
  have hS2_stab : addStab (sumsetPow (U.image πK2) n4) = ⊥ := by
    rw [← himg_n4]; exact addStab_image_hom_eq_bot φ2 hφ2_surj hφ2_ker rfl
  have hgen2 : ∃ mg : ℕ, 1 ≤ mg ∧ sumsetPow (B.image πK2) mg = Finset.univ := by
    rcases hgen with ⟨mg, hmg1, hmg⟩
    refine ⟨mg, hmg1, ?_⟩
    rw [← sumsetPow_image, hmg]; ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact hsurjK2 z
  have hBK2_2 : 2 ≤ (B.image πK2).card :=
    card_ge_two_of_gen_zmod (by omega) (Finset.mem_image.mpr ⟨0, h0B, map_zero πK2⟩) hgen2
  have hS2_ge : u + 1 ≤ (U.image πK2).card := by
    have hUimg : U.image πK2 = sumsetPow (B.image πK2) u := sumsetPow_image πK2 B u
    have hstab_u : addStab (sumsetPow (B.image πK2) u) = ⊥ := by
      have hsplit : u * n4 = u + u * (n4 - 1) := by
        calc u * n4 = u * (1 + (n4 - 1)) := by congr 1; omega
          _ = u + u * (n4 - 1) := by rw [Nat.mul_add, mul_one]
      have hsub : addStab (sumsetPow (B.image πK2) u) ≤ addStab (sumsetPow (B.image πK2) (u * n4)) := by
        rw [hsplit, sumsetPow_add]; exact addStab_subset_add _ _
      rw [← sumsetPow_mul, ← hUimg] at hsub
      rw [hS2_stab] at hsub
      exact le_bot_iff.mp (hUimg ▸ hsub)
    have hkn := kneser_sumsetPow_trivial_stab (S := B.image πK2)
      ⟨0, Finset.mem_image.mpr ⟨0, h0B, map_zero πK2⟩⟩ hu_pos hstab_u
    rw [← hUimg] at hkn
    have h2u : u * 2 ≤ u * (B.image πK2).card := Nat.mul_le_mul_left u hBK2_2
    omega
  have hL0_ge : (sumsetPow (U.image πK2) n4).card * (subFin K2).card ≤ (sumsetPow U L0).card := by
    have h1 : (sumsetPow S1 n4).card * (subFin K1).card ≤ (sumsetPow U L0).card := by
      have hUeq : sumsetPow U L0 = sumsetPow U (2 * M1 + 2) + sumsetPow U n4 := by
        rw [← hn4_L0, sumsetPow_add]
      rw [hUeq, show S1 = U.image πK1 from rfl, ← sumsetPow_image]
      exact card_image_hom_mul_le_of_coset πK1 hsurjK1 hkerK1 hK1_coset
    have h2 : (sumsetPow S1 n4).card = (sumsetPow (U.image πK2) n4).card * (subFin H1).card := by
      have h3 := card_add_subFin_eq_card_image_hom φ2 hφ2_surj hφ2_ker (sumsetPow S1 n4)
      rw [add_subFin_eq_self (H := H1) le_rfl, himg_n4] at h3; exact h3
    rw [h2, mul_assoc, ← hK2_card] at h1; exact h1
  have hU_half : 2 * U.card ≤ (U.image πK2).card * (subFin K2).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := πK2) (s := U) (t := U.image πK2)
      (fun x hx => Finset.mem_image_of_mem πK2 hx)
    rw [hfib, Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun r hr => ?_
    rcases Finset.mem_image.mp hr with ⟨y, _, rfl⟩
    have hsub : U.filter (fun x => πK2 x = πK2 y) ⊆ U ∩ (y +ᵥ subFin K2) := fun x hx =>
      Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).1, mem_vadd_add.mpr ⟨x - y, mem_subFin.mpr (by
        rw [← hkerK2, AddMonoidHom.mem_ker, map_sub, (Finset.mem_filter.mp hx).2, sub_self]), by abel⟩⟩
    exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans (hK_max K2 hK2_gt_K y)
  have hkn := kneser_sumsetPow_trivial_stab (S := U.image πK2)
    ⟨0, Finset.mem_image.mpr ⟨0, h0U, map_zero πK2⟩⟩ (show 1 ≤ n4 by omega) hS2_stab
  have hkn2 : (n4 * (U.image πK2).card - n4) * (subFin K2).card ≤ (sumsetPow U L0).card :=
    (Nat.mul_le_mul_right _ (by omega)).trans hL0_ge
  have hl0R : ((sumsetPow U L0).card : ℝ) <
      ((6 * M1 + 4 : ℕ) : ℝ) * (1 + 2 / ((1000 * (6 * M1 + 4) : ℕ) : ℝ)) * (U.card : ℝ) := by
    rw [sumsetPow_mul, mul_comm]; exact hdbl_u
  exact kneser_half_full_impossible hM1_ge le_rfl (by nlinarith only [hu_lo, hr, hS2_ge])
    (card_subFin_pos K2) hkn2 hU_half hl0R

private lemma cyclic_maximal_subgroup_reduction {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    {r q k u : ℕ} [NeZero q] {B : Finset (ZMod q)} {a0 : ZMod q}
    (hr : 1000 ≤ r)
    (hM1_le_r : max 10000 (Nat.ceil (1000 / ε) + 100) ≤ r)
    (hq2 : 2 ≤ q) (h0B : (0 : ZMod q) ∈ B)
    (hcover : ∀ z : ZMod q, ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ z ∈ (sumsetPow B j).image (· + j • a0))
    (hgen : ∃ mg : ℕ, 1 ≤ mg ∧ sumsetPow B mg = Finset.univ)
    (hnot_univ : sumsetPow B k ≠ Finset.univ)
    (hstab_all : ∀ j : ℕ, 1 ≤ j → j ≤ k → addStab (sumsetPow B j) = ⊥)
    (hk_big : (1 / 3 + ε) * (r : ℝ) ^ 2 ≤ (k : ℝ))
    (hu_lo : 200000 * r ≤ u)
    (hu_hi : (((6 * max 10000 (Nat.ceil (1000 / ε) + 100) + 4) * u : ℕ) : ℝ) <
      (ε / 100000) * (r : ℝ) ^ 2)
    (hdbl_u : ((sumsetPow B ((6 * max 10000 (Nat.ceil (1000 / ε) + 100) + 4) * u)).card : ℝ) <
      ((6 * max 10000 (Nat.ceil (1000 / ε) + 100) + 4 : ℕ) : ℝ) *
        (1 + 2 / ((1000 * (6 * max 10000 (Nat.ceil (1000 / ε) + 100) + 4) : ℕ) : ℝ)) *
        ((sumsetPow B u).card : ℝ)) :
    let M1 : ℕ := max 10000 (Nat.ceil (1000 / ε) + 100)
    ∃ (m : ℕ) (_ : NeZero m) (K : AddSubgroup (ZMod q))
      (BK : Finset (ZMod m)) (aK : ZMod m),
      m * (subFin K).card = q ∧
      10000 < m ∧
      (0 : ZMod m) ∈ BK ∧
      (∀ z : ZMod m, ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ z ∈ (sumsetPow BK j).image (· + j • aK)) ∧
      (∃ mg : ℕ, 1 ≤ mg ∧ sumsetPow BK mg = Finset.univ) ∧
      200000 ≤ (sumsetPow BK (M1 * u)).card ∧
      1000 * (sumsetPow BK (M1 * u)).card < m ∧
      1000 * (sumsetPow BK (M1 * u) + sumsetPow BK (M1 * u)).card <
        2001 * (sumsetPow BK (M1 * u)).card ∧
      ((sumsetPow BK (M1 * u) + sumsetPow BK (M1 * u)).card : ℝ) <
        (2 + ε / 100) * ((sumsetPow BK (M1 * u)).card : ℝ) ∧
      (∀ b ∈ BK, 10000 * (((b +ᵥ sumsetPow BK (M1 * u)) \ sumsetPow BK (M1 * u)).card) <
        4 * (sumsetPow BK (M1 * u)).card) ∧
      (∀ (K0 : AddSubgroup (ZMod m)) (x0 : ZMod m), 2 ≤ (subFin K0).card →
        ¬ (x0 +ᵥ subFin K0 ⊆ sumsetPow BK (M1 * u) + sumsetPow BK (M1 * u))) ∧
      (1 - ε / 100) * (((sumsetPow BK (M1 * u)).card * (subFin K).card : ℕ) : ℝ) <
        ((sumsetPow B (M1 * u)).card : ℝ) := by
  classical
  set M1 : ℕ := max 10000 (Nat.ceil (1000 / ε) + 100)
  set L0 : ℕ := 6 * M1 + 4
  set Mδ : ℕ := 1000 * L0
  set n6 : ℕ := 6 * M1 + 2
  set U : Finset (ZMod q) := sumsetPow B u
  have hM1_ge : 10000 ≤ M1 := le_max_left _ _
  have hu_pos : 1 ≤ u := by omega
  have h0U : (0 : ZMod q) ∈ U := zero_mem_sumsetPow h0B u
  have hM1_eps : (1000 / ε : ℝ) < (M1 : ℝ) := by
    have h1 : 1000 / ε ≤ (Nat.ceil (1000 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1000 / ε) : ℝ) + 100 ≤ (M1 : ℝ) := by exact_mod_cast le_max_right 10000 _
    linarith
  rcases cyclic_maximal_subgroup_core hr hq2 h0B hgen hnot_univ hstab_all hk_big
    hu_lo hu_hi hdbl_u with
    ⟨hU_sparse, hL0U_sparse, K, m, hm_nz, hdvdK, y0, hmK_eq, hkerK, hm_gt, hK_coset_UU, hK_max, hH''_bot⟩
  let πK : ZMod q →+ ZMod m := (ZMod.castHom hdvdK (ZMod m)).toAddMonoidHom
  have hsurjK : Function.Surjective πK := ZMod.castHom_surjective hdvdK
  set BK := B.image πK
  set aK := πK a0
  set SK := U.image πK
  have h0BK : (0 : ZMod m) ∈ BK := Finset.mem_image.mpr ⟨0, h0B, map_zero πK⟩
  have hSK_eq : SK = sumsetPow BK u := sumsetPow_image πK B u
  have h0SK : (0 : ZMod m) ∈ SK := Finset.mem_image.mpr ⟨0, h0U, map_zero πK⟩
  have hcoverK : ∀ z : ZMod m, ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ z ∈ (sumsetPow BK j).image (· + j • aK) := by
    intro z; rcases hsurjK z with ⟨w, rfl⟩
    rcases hcover w with ⟨j, hj1, hjr, hw⟩
    rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
    refine ⟨j, hj1, hjr, Finset.mem_image.mpr ⟨πK x, ?_, by rw [map_add, map_nsmul]⟩⟩
    rw [show BK = B.image πK from rfl, ← sumsetPow_image]
    exact Finset.mem_image_of_mem πK hx
  have hgenK : ∃ mg : ℕ, 1 ≤ mg ∧ sumsetPow BK mg = Finset.univ := by
    rcases hgen with ⟨mg, hmg1, hmg⟩
    refine ⟨mg, hmg1, ?_⟩
    rw [show BK = B.image πK from rfl, ← sumsetPow_image, hmg]
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact hsurjK z
  have hSK_pow_le_U : ∀ j : ℕ, (sumsetPow SK j).card * (subFin K).card ≤ (sumsetPow U (j + 2)).card := by
    intro j
    rw [show SK = U.image πK from rfl, ← sumsetPow_image, add_comm, sumsetPow_add,
      show sumsetPow U 2 = U + U from by rw [sumsetPow_succ, sumsetPow_one]]
    exact card_image_hom_mul_le_of_coset πK hsurjK hkerK hK_coset_UU
  have hstab_SK : ∀ j : ℕ, 1 ≤ j → j ≤ n6 → addStab (sumsetPow SK j) = ⊥ := by
    intro j _ hjn6
    have hsplit : n6 = j + (n6 - j) := by omega
    have hsub : addStab (sumsetPow SK j) ≤ addStab (sumsetPow SK n6) := by
      rw [hsplit, sumsetPow_add]; exact addStab_subset_add _ _
    rw [hH''_bot] at hsub; exact le_bot_iff.mp hsub
  have hSK_ge : u + 1 ≤ SK.card := by
    have hBK2 : 2 ≤ BK.card := card_ge_two_of_gen_zmod (by omega) h0BK hgenK
    have hstab_u : addStab (sumsetPow BK u) = ⊥ := by
      rw [← hSK_eq]; have h1 := hstab_SK 1 le_rfl (by omega); rwa [sumsetPow_one] at h1
    have hkn := kneser_sumsetPow_trivial_stab (S := BK) ⟨0, h0BK⟩ hu_pos hstab_u
    rw [← hSK_eq] at hkn
    have h2u : u * 2 ≤ u * BK.card := Nat.mul_le_mul_left u hBK2
    omega
  have hSK_huge : 1000 * n6 < SK.card := by
    have h1 : 1000 * n6 ≤ 200000 * M1 := by omega
    have h2 : 200000 * M1 ≤ 200000 * r := Nat.mul_le_mul_left 200000 hM1_le_r
    omega
  have hU_le_SKK : U.card ≤ SK.card * (subFin K).card := by
    rw [← card_add_subFin_eq_card_image_hom πK hsurjK hkerK U]
    exact card_le_card_add_subFin U K
  have hL0Mδ : (L0 : ℝ) * (1 + 2 / (Mδ : ℝ)) = (n6 : ℝ) + 2 + 2 / 1000 := by
    have hL0n : (L0 : ℝ) = (n6 : ℝ) + 2 := by exact_mod_cast (show L0 = n6 + 2 by omega)
    have hMδe : (Mδ : ℝ) = 1000 * (L0 : ℝ) := by exact_mod_cast rfl
    have hL0ne : (L0 : ℝ) ≠ 0 := by exact_mod_cast (show L0 ≠ 0 by omega)
    rw [hMδe, mul_add, mul_one, mul_div_assoc', mul_comm (1000 : ℝ) (L0 : ℝ),
      mul_div_mul_left _ _ hL0ne, hL0n]
  have hL0_SK_upper : ((sumsetPow SK n6).card : ℝ) < ((n6 : ℝ) + 2 + 2 / 1000) * (SK.card : ℝ) := by
    have h1 : ((sumsetPow SK n6).card : ℝ) * ((subFin K).card : ℝ) ≤ ((sumsetPow U L0).card : ℝ) := by
      have := hSK_pow_le_U n6; rw [show n6 + 2 = L0 by omega] at this; exact_mod_cast this
    have h2 : ((sumsetPow U L0).card : ℝ) < (L0 : ℝ) * (1 + 2 / (Mδ : ℝ)) * (U.card : ℝ) := by
      rw [sumsetPow_mul, mul_comm]; exact hdbl_u
    have h3 : (U.card : ℝ) ≤ (SK.card : ℝ) * ((subFin K).card : ℝ) := by exact_mod_cast hU_le_SKK
    have hKpos : (0 : ℝ) < ((subFin K).card : ℝ) := by exact_mod_cast card_subFin_pos K
    have h4 : ((sumsetPow SK n6).card : ℝ) * ((subFin K).card : ℝ) <
        ((n6 : ℝ) + 2 + 2 / 1000) * (SK.card : ℝ) * ((subFin K).card : ℝ) := by
      rw [← hL0Mδ]
      have hpos : (0 : ℝ) < (L0 : ℝ) * (1 + 2 / (Mδ : ℝ)) := by positivity
      nlinarith only [h1, h2, h3, hpos]
    exact lt_of_mul_lt_mul_right h4 hKpos.le
  have hjSK_lo : ∀ j : ℕ, 1 ≤ j → j ≤ n6 →
      ((j : ℝ) - 1 / 1000) * (SK.card : ℝ) < ((sumsetPow SK j).card : ℝ) := by
    intro j hj1 hjn6
    have hkn := kneser_sumsetPow_trivial_stab (S := SK) ⟨0, h0SK⟩ hj1 (hstab_SK j hj1 hjn6)
    have hknR : (j : ℝ) * (SK.card : ℝ) ≤ ((sumsetPow SK j).card : ℝ) + ((j : ℝ) - 1) := by
      have h1 : (j * SK.card : ℝ) ≤ ((sumsetPow SK j).card + (j - 1) : ℝ) := by exact_mod_cast hkn
      have hsub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hj1
      linarith
    have hj_lt : (j : ℝ) < (SK.card : ℝ) / 1000 := by
      have h1 : (1000 : ℝ) * (j : ℝ) < (SK.card : ℝ) := by exact_mod_cast (by nlinarith only [hjn6, hSK_huge] : 1000 * j < SK.card)
      linarith
    linarith
  have hjSK_hi : ∀ j : ℕ, 1 ≤ j → j < n6 →
      ((sumsetPow SK j).card : ℝ) < ((j : ℝ) + 2 + 4 / 1000) * (SK.card : ℝ) := by
    intro j hj1 hjn6
    have hkn := kneser_trivial_stab (sumsetPow_nonempty ⟨0, h0SK⟩ j)
      (sumsetPow_nonempty ⟨0, h0SK⟩ (n6 - j))
      (by rw [← sumsetPow_add, show j + (n6 - j) = n6 by omega]; exact hstab_SK n6 (by omega) le_rfl)
    rw [← sumsetPow_add, show j + (n6 - j) = n6 by omega] at hkn
    have hknR : ((sumsetPow SK j).card : ℝ) + ((sumsetPow SK (n6 - j)).card : ℝ) ≤
        ((sumsetPow SK n6).card : ℝ) + 1 := by exact_mod_cast hkn
    have hcomp := hjSK_lo (n6 - j) (by omega) (by omega)
    rw [Nat.cast_sub (by omega)] at hcomp
    have hSK_gt1000 : (1000 : ℝ) < (SK.card : ℝ) := by exact_mod_cast (show 1000 < SK.card by omega)
    linarith
  set TK := sumsetPow BK (M1 * u)
  have hTK_eq : TK = sumsetPow SK M1 := by rw [hSK_eq, sumsetPow_mul, mul_comm]
  have hTK_add_eq : TK + TK = sumsetPow SK (2 * M1) := by rw [hTK_eq, ← sumsetPow_add, two_mul]
  have hTK_lo := hjSK_lo M1 (by omega) (by omega)
  have hTK_hi := hjSK_hi M1 (by omega) (by omega)
  have h2TK_hi := hjSK_hi (2 * M1) (by omega) (by omega)
  rw [← hTK_eq] at hTK_lo hTK_hi
  rw [← hTK_add_eq] at h2TK_hi
  have hSKpos : (0 : ℝ) < (SK.card : ℝ) := by exact_mod_cast (show 0 < SK.card by omega)
  have hM1R : (10000 : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast hM1_ge
  have hTK_ge200000 : 200000 ≤ TK.card := by
    have h1 : (200000 : ℝ) < (TK.card : ℝ) := by
      have h2 : (200000 : ℝ) ≤ (SK.card : ℝ) := by exact_mod_cast (show 200000 ≤ SK.card by omega)
      nlinarith only [hTK_lo, hM1R, h2]
    exact_mod_cast h1.le
  have hTK_small : 1000 * TK.card < m := by
    have h1 : ((n6 : ℝ) - 1 / 1000) * (SK.card : ℝ) * ((subFin K).card : ℝ) <
        ((n6 : ℝ) + 2 + 2 / 1000) * (U.card : ℝ) := by
      have ha := hjSK_lo n6 (by omega) le_rfl
      have hb : ((sumsetPow SK n6).card : ℝ) * ((subFin K).card : ℝ) ≤ ((sumsetPow U L0).card : ℝ) := by
        have := hSK_pow_le_U n6; rw [show n6 + 2 = L0 by omega] at this; exact_mod_cast this
      have hc : ((sumsetPow U L0).card : ℝ) < ((n6 : ℝ) + 2 + 2 / 1000) * (U.card : ℝ) := by
        rw [← hL0Mδ, sumsetPow_mul, mul_comm]; exact hdbl_u
      have hKpos : (0 : ℝ) < ((subFin K).card : ℝ) := by exact_mod_cast card_subFin_pos K
      nlinarith only [ha, hb, hc, hKpos]
    have hn6R : (n6 : ℝ) = 6 * (M1 : ℝ) + 2 := by exact_mod_cast rfl
    have hSKK_lt : (SK.card : ℝ) * ((subFin K).card : ℝ) < (1001 / 1000 : ℝ) * (U.card : ℝ) := by
      have hcoeff : ((n6 : ℝ) + 2 + 2 / 1000) ≤ (1001 / 1000 : ℝ) * ((n6 : ℝ) - 1 / 1000) := by
        nlinarith only [hn6R, hM1R]
      have hUpos : (0 : ℝ) ≤ (U.card : ℝ) := by positivity
      have hn6pos : (0 : ℝ) < (n6 : ℝ) - 1 / 1000 := by linarith
      nlinarith only [h1, hcoeff, hUpos, hn6pos]
    have hUspR : (U.card : ℝ) * (20000 * (M1 : ℝ)) < (m : ℝ) * ((subFin K).card : ℝ) := by
      have : U.card * (20000 * M1) < m * (subFin K).card := by rw [hmK_eq]; exact hU_sparse
      exact_mod_cast this
    have hKpos : (0 : ℝ) < ((subFin K).card : ℝ) := by exact_mod_cast card_subFin_pos K
    have hTK_lt_m : (1000 : ℝ) * (TK.card : ℝ) * ((subFin K).card : ℝ) < (m : ℝ) * ((subFin K).card : ℝ) := by
      have ha : (1000 : ℝ) * (TK.card : ℝ) < (1000 * ((M1 : ℝ) + 3)) * (SK.card : ℝ) := by
        nlinarith only [hTK_hi, hSKpos]
      have hb : (1000 * ((M1 : ℝ) + 3)) * ((SK.card : ℝ) * ((subFin K).card : ℝ)) <
          (1000 * ((M1 : ℝ) + 3)) * ((1001 / 1000 : ℝ) * (U.card : ℝ)) := by
        have hpos : (0 : ℝ) < 1000 * ((M1 : ℝ) + 3) := by positivity
        nlinarith only [hSKK_lt, hpos]
      have hc : (1000 * ((M1 : ℝ) + 3)) * ((1001 / 1000 : ℝ) * (U.card : ℝ)) ≤
          (U.card : ℝ) * (20000 * (M1 : ℝ)) := by
        have hUpos : (0 : ℝ) ≤ (U.card : ℝ) := by positivity
        nlinarith only [hM1R, hUpos]
      nlinarith only [ha, hb, hc, hUspR, hKpos]
    exact_mod_cast lt_of_mul_lt_mul_right hTK_lt_m hKpos.le
  have h2TK_2001 : 1000 * (TK + TK).card < 2001 * TK.card := by
    have h1 : (1000 : ℝ) * ((TK + TK).card : ℝ) < (2001 : ℝ) * (TK.card : ℝ) := by
      push_cast at h2TK_hi; nlinarith only [h2TK_hi, hTK_lo, hSKpos, hM1R]
    exact_mod_cast h1
  have h2TK_eps : ((TK + TK).card : ℝ) < (2 + ε / 100) * (TK.card : ℝ) := by
    push_cast at h2TK_hi
    have hM1_inv : 3 ≤ (ε / 100) * ((M1 : ℝ) - 1 / 1000) := by
      have h1 : 1000 < (M1 : ℝ) * ε := (div_lt_iff₀ hε0).mp hM1_eps
      nlinarith only [h1, hε0, hε1]
    have hpos : (0 : ℝ) < 2 + ε / 100 := by linarith
    nlinarith only [h2TK_hi, hTK_lo, hSKpos, hM1_inv, hpos]
  have hshift_TK : ∀ b ∈ BK, 10000 * ((b +ᵥ TK) \ TK).card < 4 * TK.card := by
    intro b hb
    have hbSK : b ∈ SK := by
      rw [hSK_eq]
      exact sumsetPow_mono_of_zero_mem h0BK hu_pos (by rwa [sumsetPow_one])
    have hsub1 : (b +ᵥ TK) \ TK ⊆ sumsetPow SK (M1 + 1) \ TK := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxb, hxnot⟩
      rcases mem_vadd_add.mp hxb with ⟨t, ht, rfl⟩
      refine Finset.mem_sdiff.mpr ⟨?_, hxnot⟩
      rw [sumsetPow_succ]
      exact Finset.mem_add.mpr ⟨t, hTK_eq ▸ ht, b, hbSK, add_comm t b⟩
    have hTK_sub : TK ⊆ sumsetPow SK (M1 + 1) := by
      rw [hTK_eq]; exact sumsetPow_mono_of_zero_mem h0SK (Nat.le_succ M1)
    have hcard_le : ((b +ᵥ TK) \ TK).card ≤ (sumsetPow SK (M1 + 1)).card - TK.card := by
      rw [← Finset.card_sdiff_of_subset hTK_sub]; exact Finset.card_le_card hsub1
    have hM1p1 := hjSK_hi (M1 + 1) (by omega) (by omega)
    have hdiffR : (((b +ᵥ TK) \ TK).card : ℝ) ≤ ((sumsetPow SK (M1 + 1)).card : ℝ) - (TK.card : ℝ) := by
      have hle : TK.card ≤ (sumsetPow SK (M1 + 1)).card := Finset.card_le_card hTK_sub
      have h1 : (((b +ᵥ TK) \ TK).card : ℝ) ≤ (((sumsetPow SK (M1 + 1)).card - TK.card : ℕ) : ℝ) := by
        exact_mod_cast hcard_le
      rwa [Nat.cast_sub hle] at h1
    have hfinal : (10000 : ℝ) * (((b +ᵥ TK) \ TK).card : ℝ) < (4 : ℝ) * (TK.card : ℝ) := by
      push_cast at hM1p1; nlinarith only [hdiffR, hM1p1, hTK_lo, hSKpos, hM1R]
    exact_mod_cast hfinal
  have hno_coset := cyclic_maximal_subgroup_no_coset (ε := ε) hr h0B hgen hu_lo hkerK
    hK_coset_UU hK_max hL0U_sparse hdbl_u
  have hV_lo : (1 - ε / 100) * ((TK.card * (subFin K).card : ℕ) : ℝ) <
      ((sumsetPow B (M1 * u)).card : ℝ) := by
    have hV_eq : sumsetPow B (M1 * u) = sumsetPow U M1 := by rw [sumsetPow_mul, mul_comm]
    have h1 : (sumsetPow SK (M1 - 2)).card * (subFin K).card ≤ (sumsetPow U M1).card := by
      have h := hSK_pow_le_U (M1 - 2); rwa [show (M1 - 2) + 2 = M1 by omega] at h
    have h1R : ((sumsetPow SK (M1 - 2)).card : ℝ) * ((subFin K).card : ℝ) ≤
        ((sumsetPow B (M1 * u)).card : ℝ) := by rw [hV_eq]; exact_mod_cast h1
    have hlo2 := hjSK_lo (M1 - 2) (by omega) (by omega)
    rw [Nat.cast_sub (by omega)] at hlo2
    have hKpos : (0 : ℝ) < ((subFin K).card : ℝ) := by exact_mod_cast card_subFin_pos K
    have h5 : (1 - ε / 100) * ((M1 : ℝ) + 2 + 4 / 1000) < (M1 : ℝ) - 2 - 1 / 1000 := by
      have h1000 : 1000 < (M1 : ℝ) * ε := (div_lt_iff₀ hε0).mp hM1_eps
      nlinarith only [h1000, hε0, hε1, hM1R]
    have h6 : (1 - ε / 100) * (TK.card : ℝ) < ((sumsetPow SK (M1 - 2)).card : ℝ) := by
      have h1me_pos : 0 < 1 - ε / 100 := by linarith
      nlinarith only [hTK_hi, hlo2, h5, h1me_pos, hSKpos]
    rw [Nat.cast_mul]; nlinarith only [h6, h1R, hKpos]
  exact ⟨m, hm_nz, K, BK, aK, hmK_eq, hm_gt, h0BK, hcoverK, hgenK,
    hTK_ge200000, hTK_small, h2TK_2001, h2TK_eps, hshift_TK, hno_coset, hV_lo⟩

/-! ### Fourier Parseval, Rectification, and Layer-Cake Fiber Reduction -/

private noncomputable def eZ (m : ℕ) (x : ZMod m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℝ) / (m : ℝ)))

private lemma eZ_zero {m : ℕ} [NeZero m] : eZ m 0 = 1 := by
  simp [eZ]

private lemma eZ_norm {m : ℕ} (x : ZMod m) : ‖eZ m x‖ = 1 := by
  unfold eZ
  have h : (2 : ℂ) * Real.pi * Complex.I * ((x.val : ℝ) / (m : ℝ) : ℂ) =
      (((2 * Real.pi * ((x.val : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma eZ_add {m : ℕ} [NeZero m] (x y : ZMod m) :
    eZ m (x + y) = eZ m x * eZ m y := by
  unfold eZ
  rw [← Complex.exp_add]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hdiv : (x + y).val + m * ((x.val + y.val) / m) = x.val + y.val := by
    rw [ZMod.val_add]; exact Nat.mod_add_div (x.val + y.val) m
  have hdivR : (((x + y).val : ℝ) / (m : ℝ)) + (((x.val + y.val) / m : ℕ) : ℝ) =
      ((x.val : ℝ) / (m : ℝ)) + ((y.val : ℝ) / (m : ℝ)) := by
    have h1 : ((x + y).val : ℝ) + (m : ℝ) * (((x.val + y.val) / m : ℕ) : ℝ) =
        (x.val : ℝ) + (y.val : ℝ) := by exact_mod_cast hdiv
    field_simp [hm_ne]
    linarith
  have hdivC : ((((x + y).val : ℝ) / (m : ℝ) : ℂ) + (((x.val + y.val) / m : ℕ) : ℂ)) =
      (((x.val : ℝ) / (m : ℝ) : ℂ) + ((y.val : ℝ) / (m : ℝ) : ℂ)) := by
    exact_mod_cast hdivR
  have hexp : (2 : ℂ) * Real.pi * Complex.I * ((x.val : ℝ) / (m : ℝ) : ℂ) +
      (2 : ℂ) * Real.pi * Complex.I * ((y.val : ℝ) / (m : ℝ) : ℂ) =
      (2 : ℂ) * Real.pi * Complex.I * (((x + y).val : ℝ) / (m : ℝ) : ℂ) +
      (((x.val + y.val) / m : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination -(2 * Real.pi * Complex.I) * hdivC
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma eZ_neg {m : ℕ} [NeZero m] (x : ZMod m) : eZ m (-x) = star (eZ m x) := by
  have h1 : eZ m (-x) * eZ m x = 1 := by rw [← eZ_add, neg_add_cancel, eZ_zero]
  have h2 : star (eZ m x) * eZ m x = 1 := by
    rw [mul_comm]
    change eZ m x * starRingEnd ℂ (eZ m x) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, eZ_norm]
    simp
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2.symm)

private lemma eZ_nsmul {m : ℕ} [NeZero m] (n : ℕ) (x : ZMod m) : eZ m (n • x) = (eZ m x) ^ n := by
  induction n with
  | zero => simp [eZ_zero]
  | succ n ih => rw [add_nsmul, one_nsmul, eZ_add, ih, pow_succ]

private lemma eZ_ne_one_of_ne_zero {m : ℕ} [NeZero m] {z : ZMod m} (hz : z ≠ 0) : eZ m z ≠ 1 := by
  intro heq
  unfold eZ at heq
  rw [Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨n, hn⟩
  have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  have hfracC : (((z.val : ℝ) / (m : ℝ) : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
    have h1 : (2 : ℂ) * Real.pi * Complex.I * (((z.val : ℝ) / (m : ℝ) : ℝ) : ℂ) =
        (2 : ℂ) * Real.pi * Complex.I * ((n : ℝ) : ℂ) := by
      push_cast at hn ⊢; linear_combination hn
    exact mul_left_cancel₀ h2pi_ne h1
  have hfrac : (z.val : ℝ) / (m : ℝ) = (n : ℝ) := Complex.ofReal_inj.mp hfracC
  have hz_pos : 1 ≤ z.val := Nat.pos_of_ne_zero fun h => hz (by rw [← ZMod.natCast_zmod_val z, h, Nat.cast_zero])
  have hz_lt : z.val < m := z.val_lt
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hlo : (0 : ℝ) < (n : ℝ) := by rw [← hfrac]; positivity
  have hhi : (n : ℝ) < 1 := by rw [← hfrac, div_lt_one hm_pos]; exact_mod_cast hz_lt
  have hloZ : (0 : ℤ) < n := by exact_mod_cast hlo
  have hhiZ : n < (1 : ℤ) := by exact_mod_cast hhi
  omega

private lemma sum_eZ_mul {m : ℕ} [NeZero m] (z : ZMod m) :
    ∑ ξ : ZMod m, eZ m (ξ * z) = if z = 0 then (m : ℂ) else 0 := by
  by_cases hz : z = 0
  · subst hz; simp [eZ_zero, ZMod.card]
  · rw [if_neg hz]
    have hshift : eZ m z * ∑ ξ : ZMod m, eZ m (ξ * z) = ∑ ξ : ZMod m, eZ m (ξ * z) := by
      rw [Finset.mul_sum]
      have h1 : ∀ ξ : ZMod m, eZ m z * eZ m (ξ * z) = eZ m ((ξ + 1) * z) := fun ξ => by
        rw [← eZ_add]; congr 1; ring
      simp_rw [h1]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) (fun ξ => eZ m (ξ * z))
    have h0 : (eZ m z - 1) * ∑ ξ : ZMod m, eZ m (ξ * z) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (eZ_ne_one_of_ne_zero hz))

private lemma zmod_fourier_parseval_rectify {m : ℕ} [NeZero m] {T : Finset (ZMod m)}
    (hTne : T.Nonempty) (hT_small : 1000 * T.card < m)
    (hTT_small : 1000 * (T + T).card < 2001 * T.card) :
    ∃ (ξ0 : ZMod m) (TK' : Finset (ZMod m)) (x_min : ZMod m),
      ξ0 ≠ 0 ∧
      (706 / 1000 : ℝ) * (T.card : ℝ) < ‖∑ x ∈ T, eZ m (ξ0 * x)‖ ∧
      TK' ⊆ T ∧
      706 * T.card < 1000 * TK'.card ∧
      x_min ∈ TK' ∧
      ∀ x ∈ TK', 2 * (ξ0 * (x - x_min)).val < m := by
  classical
  let fhat : ZMod m → ℂ := fun ξ => ∑ x ∈ T, eZ m (ξ * x)
  have hTcard_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hTne
  have hm_ge2 : 2 ≤ m := by have := Finset.card_pos.mpr hTne; omega
  have hL2 : ∑ ξ : ZMod m, ‖fhat ξ‖ ^ 2 = (m : ℝ) * (T.card : ℝ) := by
    have hC : ∑ ξ : ZMod m, fhat ξ * star (fhat ξ) = (m : ℂ) * (T.card : ℂ) := by
      dsimp only [fhat]
      simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ x ∈ T, ∑ ξ : ZMod m, ∑ y ∈ T, eZ m (ξ * x) * star (eZ m (ξ * y))
          = ∑ x ∈ T, ∑ y ∈ T, ∑ ξ : ZMod m, eZ m (ξ * (x - y)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun ξ _ => ?_
              rw [← eZ_neg, ← eZ_add]; congr 1; ring
        _ = ∑ x ∈ T, ∑ y ∈ T, (if x - y = 0 then (m : ℂ) else 0) := by
              simp_rw [sum_eZ_mul]
        _ = (m : ℂ) * (T.card : ℂ) := by
              have hinner : ∀ x ∈ T, ∑ y ∈ T, (if x - y = 0 then (m : ℂ) else 0) = (m : ℂ) := fun x hx => by
                have h1 : ∀ y ∈ T, (if x - y = 0 then (m : ℂ) else 0) = (if x = y then (m : ℂ) else 0) :=
                  fun y _ => by simp [sub_eq_zero]
                rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq T x (fun _ => (m : ℂ)), if_pos hx]
              rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hre := congrArg Complex.re hC
    rw [Complex.re_sum] at hre
    have hterm : ∀ ξ : ZMod m, (fhat ξ * star (fhat ξ)).re = ‖fhat ξ‖ ^ 2 := fun ξ => by
      change (fhat ξ * starRingEnd ℂ (fhat ξ)).re = ‖fhat ξ‖ ^ 2
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [hterm] at hre
    have hrhs : ((m : ℂ) * (T.card : ℂ)).re = (m : ℝ) * (T.card : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact hre.trans hrhs
  let rep : ZMod m → ℕ := fun s => ((T ×ˢ T).filter (fun p => p.1 + p.2 = s)).card
  have hfhat_sq : ∀ ξ : ZMod m, fhat ξ ^ 2 = ∑ s ∈ T + T, (rep s : ℂ) * eZ m (ξ * s) := by
    intro ξ
    rw [sq]
    dsimp only [fhat]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hfib : ∑ p ∈ T ×ˢ T, eZ m (ξ * p.1) * eZ m (ξ * p.2) =
        ∑ s ∈ T + T, ∑ p ∈ (T ×ˢ T).filter (fun p => p.1 + p.2 = s), eZ m (ξ * p.1) * eZ m (ξ * p.2) :=
      (Finset.sum_fiberwise_of_maps_to (g := fun p : ZMod m × ZMod m => p.1 + p.2)
        (fun p hp => Finset.mem_add.mpr ⟨p.1, (Finset.mem_product.mp hp).1,
          p.2, (Finset.mem_product.mp hp).2, rfl⟩) _).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hcongr : ∀ p ∈ (T ×ˢ T).filter (fun p => p.1 + p.2 = s),
        eZ m (ξ * p.1) * eZ m (ξ * p.2) = eZ m (ξ * s) := fun p hp => by
      rw [← eZ_add, ← mul_add, (Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hL4 : ∑ ξ : ZMod m, ‖fhat ξ‖ ^ 4 = (m : ℝ) * ∑ s ∈ T + T, (rep s : ℝ) ^ 2 := by
    have hC : ∑ ξ : ZMod m, (fhat ξ ^ 2) * star (fhat ξ ^ 2) =
        (m : ℂ) * ∑ s ∈ T + T, (rep s : ℂ) ^ 2 := by
      simp_rw [hfhat_sq, star_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ s ∈ T + T, ∑ ξ : ZMod m, ∑ t ∈ T + T,
              ((rep s : ℂ) * eZ m (ξ * s)) * star ((rep t : ℂ) * eZ m (ξ * t))
          = ∑ s ∈ T + T, ∑ t ∈ T + T, (rep s : ℂ) * (rep t : ℂ) *
              ∑ ξ : ZMod m, eZ m (ξ * (s - t)) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ξ _ => ?_
              rw [star_mul', star_natCast, ← eZ_neg]
              have : ξ * s + -(ξ * t) = ξ * (s - t) := by ring
              rw [← this, eZ_add]; ring
        _ = ∑ s ∈ T + T, ∑ t ∈ T + T, (rep s : ℂ) * (rep t : ℂ) *
              (if s - t = 0 then (m : ℂ) else 0) := by simp_rw [sum_eZ_mul]
        _ = ∑ s ∈ T + T, (m : ℂ) * (rep s : ℂ) ^ 2 := by
              refine Finset.sum_congr rfl fun s hs => ?_
              have h1 : ∀ t ∈ T + T, (rep s : ℂ) * (rep t : ℂ) * (if s - t = 0 then (m : ℂ) else 0) =
                  if s = t then (m : ℂ) * (rep s : ℂ) ^ 2 else 0 := fun t _ => by
                by_cases hst : s = t
                · subst hst; simp [sq, mul_comm]
                · have hne : s - t ≠ 0 := sub_ne_zero.mpr hst
                  simp [hst, hne]
              rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq (T + T) s, if_pos hs]
    have hre := congrArg Complex.re hC
    rw [Complex.re_sum] at hre
    have hterm : ∀ ξ : ZMod m, ((fhat ξ ^ 2) * star (fhat ξ ^ 2)).re = ‖fhat ξ‖ ^ 4 := fun ξ => by
      change (fhat ξ ^ 2 * starRingEnd ℂ (fhat ξ ^ 2)).re = ‖fhat ξ‖ ^ 4
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, norm_pow]
      ring
    simp_rw [hterm] at hre
    have hrhs : ((m : ℂ) * ∑ s ∈ T + T, (rep s : ℂ) ^ 2).re =
        (m : ℝ) * ∑ s ∈ T + T, (rep s : ℝ) ^ 2 := by
      have : (m : ℂ) * ∑ s ∈ T + T, (rep s : ℂ) ^ 2 =
          (((m : ℝ) * ∑ s ∈ T + T, (rep s : ℝ) ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.ofReal_re]
    exact hre.trans hrhs
  have hsum_rep : ∑ s ∈ T + T, (rep s : ℝ) = (T.card : ℝ) ^ 2 := by
    have hnat : ∑ s ∈ T + T, rep s = T.card * T.card := by
      rw [← Finset.card_product]
      exact (Finset.card_eq_sum_card_fiberwise fun p hp =>
        Finset.mem_add.mpr ⟨p.1, (Finset.mem_product.mp hp).1,
          p.2, (Finset.mem_product.mp hp).2, rfl⟩).symm
    have hR : ((∑ s ∈ T + T, rep s : ℕ) : ℝ) = ((T.card * T.card : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR; linarith [sq (T.card : ℝ)]
  have hCS : (T.card : ℝ) ^ 4 ≤ ((T + T).card : ℝ) * ∑ s ∈ T + T, (rep s : ℝ) ^ 2 := by
    have hnn : 0 ≤ ∑ s ∈ T + T, ∑ t ∈ T + T, ((rep s : ℝ) - (rep t : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ s ∈ T + T, ∑ t ∈ T + T, ((rep s : ℝ) - (rep t : ℝ)) ^ 2 =
        2 * ((T + T).card : ℝ) * (∑ s ∈ T + T, (rep s : ℝ) ^ 2) -
        2 * (∑ s ∈ T + T, (rep s : ℝ)) ^ 2 := by
      have h1 : ∀ s ∈ T + T, ∑ t ∈ T + T, ((rep s : ℝ) - (rep t : ℝ)) ^ 2 =
          ((T + T).card : ℝ) * (rep s : ℝ) ^ 2 - 2 * (rep s : ℝ) * (∑ t ∈ T + T, (rep t : ℝ)) +
          ∑ t ∈ T + T, (rep t : ℝ) ^ 2 := fun s _ => by
        have hsub : ∀ t ∈ T + T, ((rep s : ℝ) - (rep t : ℝ)) ^ 2 =
            (rep s : ℝ) ^ 2 - 2 * (rep s : ℝ) * (rep t : ℝ) + (rep t : ℝ) ^ 2 := fun _ _ => by ring
        rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hexp, hsum_rep] at hnn
    have hpow : ((T.card : ℝ) ^ 2) ^ 2 = (T.card : ℝ) ^ 4 := by ring
    linarith
  have hfhat0 : ‖fhat 0‖ = (T.card : ℝ) := by
    simp [fhat, eZ_zero]
  let S_nz : Finset (ZMod m) := Finset.univ.erase 0
  have hSnz_ne : S_nz.Nonempty := by
    have : Fact (1 < m) := ⟨by omega⟩
    refine ⟨1, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro h10
    have hval := congrArg ZMod.val h10
    rw [ZMod.val_zero, ZMod.val_one] at hval
    omega
  rcases Finset.exists_max_image S_nz (fun ξ => ‖fhat ξ‖) hSnz_ne with ⟨ξ0, hξ0_mem, hξ0_max⟩
  have hξ0_ne : ξ0 ≠ 0 := (Finset.mem_erase.mp hξ0_mem).1
  have hL2_nz : ∑ ξ ∈ S_nz, ‖fhat ξ‖ ^ 2 = ((m : ℝ) - (T.card : ℝ)) * (T.card : ℝ) := by
    have h1 := Finset.add_sum_erase Finset.univ (fun ξ => ‖fhat ξ‖ ^ 2) (Finset.mem_univ (0 : ZMod m))
    rw [hfhat0, hL2] at h1
    dsimp only [S_nz]; linarith
  have hL4_nz : (m : ℝ) * ∑ s ∈ T + T, (rep s : ℝ) ^ 2 - (T.card : ℝ) ^ 4 =
      ∑ ξ ∈ S_nz, ‖fhat ξ‖ ^ 4 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun ξ => ‖fhat ξ‖ ^ 4) (Finset.mem_univ (0 : ZMod m))
    rw [hfhat0, hL4] at h1
    dsimp only [S_nz]; linarith
  have hL4_le_max : ∑ ξ ∈ S_nz, ‖fhat ξ‖ ^ 4 ≤ ‖fhat ξ0‖ ^ 2 * ∑ ξ ∈ S_nz, ‖fhat ξ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    have hle := hξ0_max ξ hξ
    have hsq : ‖fhat ξ‖ ^ 2 ≤ ‖fhat ξ0‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (fhat ξ)]) hle
    have hnn : 0 ≤ ‖fhat ξ‖ ^ 2 := sq_nonneg _
    have hpow : ‖fhat ξ‖ ^ 4 = ‖fhat ξ‖ ^ 2 * ‖fhat ξ‖ ^ 2 := by ring
    rw [hpow]; exact mul_le_mul_of_nonneg_right hsq hnn
  have hnorm_gt : (706 / 1000 : ℝ) * (T.card : ℝ) < ‖fhat ξ0‖ := by
    have hTT_pos : (0 : ℝ) < ((T + T).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (hTne.add hTne)
    have hT_smR : (1000 : ℝ) * (T.card : ℝ) < (m : ℝ) := by exact_mod_cast hT_small
    have hTT_smR : (1000 : ℝ) * ((T + T).card : ℝ) < (2001 : ℝ) * (T.card : ℝ) := by
      exact_mod_cast hTT_small
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have h1 : ((T + T).card : ℝ) * (∑ ξ ∈ S_nz, ‖fhat ξ‖ ^ 4) ≥
        ((m : ℝ) - ((T + T).card : ℝ)) * (T.card : ℝ) ^ 4 := by
      rw [← hL4_nz]
      nlinarith only [hCS, hm_pos]
    have h2 : ((m : ℝ) - ((T + T).card : ℝ)) * (T.card : ℝ) ^ 4 ≤
        ((T + T).card : ℝ) * (‖fhat ξ0‖ ^ 2 * (((m : ℝ) - (T.card : ℝ)) * (T.card : ℝ))) := by
      rw [← hL2_nz]
      nlinarith only [h1, hL4_le_max, hTT_pos]
    have h3 : ((m : ℝ) - ((T + T).card : ℝ)) * (T.card : ℝ) ^ 3 ≤
        ((T + T).card : ℝ) * ((m : ℝ) - (T.card : ℝ)) * ‖fhat ξ0‖ ^ 2 := by
      have h4 : (T.card : ℝ) * (((m : ℝ) - ((T + T).card : ℝ)) * (T.card : ℝ) ^ 3) ≤
          (T.card : ℝ) * (((T + T).card : ℝ) * ((m : ℝ) - (T.card : ℝ)) * ‖fhat ξ0‖ ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left h4 hTcard_pos
    have h4 : ((706 / 1000 : ℝ) * (T.card : ℝ)) ^ 2 < ‖fhat ξ0‖ ^ 2 := by
      have hcoeff : ((T + T).card : ℝ) * ((m : ℝ) - (T.card : ℝ)) * ((706 / 1000 : ℝ) ^ 2) <
          ((m : ℝ) - ((T + T).card : ℝ)) * (T.card : ℝ) := by
        nlinarith only [hT_smR, hTT_smR, hTcard_pos, hTT_pos]
      have hT2 : (0 : ℝ) < (T.card : ℝ) ^ 2 := sq_pos_of_pos hTcard_pos
      have hden_pos : (0 : ℝ) < ((T + T).card : ℝ) * ((m : ℝ) - (T.card : ℝ)) := by
        have : (0 : ℝ) < (m : ℝ) - (T.card : ℝ) := by linarith
        positivity
      have h5 : ((T + T).card : ℝ) * ((m : ℝ) - (T.card : ℝ)) * ((706 / 1000 : ℝ) * (T.card : ℝ)) ^ 2 <
          ((m : ℝ) - ((T + T).card : ℝ)) * (T.card : ℝ) ^ 3 := by
        have h6 := mul_lt_mul_of_pos_right hcoeff hT2
        linarith
      nlinarith only [h3, h5, hden_pos]
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ ‖fhat ξ0‖ := norm_nonneg _
    have hsq : ‖fhat ξ0‖ ^ 2 ≤ ((706 / 1000 : ℝ) * (T.card : ℝ)) ^ 2 := by nlinarith only [hle, hnn]
    linarith
  -- Rectification via phase θ0 := Complex.arg (fhat ξ0)
  set θ0 : ℝ := Complex.arg (fhat ξ0)
  have hphase : fhat ξ0 * Complex.exp (-(θ0 * Complex.I)) = (‖fhat ξ0‖ : ℂ) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (fhat ξ0)]
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  let cosVal : ZMod m → ℝ := fun x => Real.cos (2 * Real.pi * ((ξ0 * x).val : ℝ) / (m : ℝ) - θ0)
  have hcos_sum : ∑ x ∈ T, cosVal x = ‖fhat ξ0‖ := by
    have h1 : (fhat ξ0 * Complex.exp (-(θ0 * Complex.I))).re = ‖fhat ξ0‖ := by
      rw [hphase, Complex.ofReal_re]
    rw [← h1]
    dsimp only [fhat]
    rw [Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold eZ
    rw [← Complex.exp_add]
    have harg : (2 : ℂ) * Real.pi * Complex.I * (((ξ0 * x).val : ℝ) / (m : ℝ) : ℂ) +
        -(θ0 * Complex.I) =
        (((2 * Real.pi * ((ξ0 * x).val : ℝ) / (m : ℝ) - θ0 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  let TK' : Finset (ZMod m) := T.filter (fun x => 0 < cosVal x)
  have hTK'_sub : TK' ⊆ T := Finset.filter_subset _ _
  have hTK'_card : 706 * T.card < 1000 * TK'.card := by
    have hle : ∑ x ∈ T, cosVal x ≤ (TK'.card : ℝ) := by
      have hsplit : ∑ x ∈ T, cosVal x = ∑ x ∈ TK', cosVal x + ∑ x ∈ T \ TK', cosVal x := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTK'_sub]
      rw [hsplit]
      have h1 : ∑ x ∈ TK', cosVal x ≤ ∑ _x ∈ TK', (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => Real.cos_le_one _
      have h2 : ∑ x ∈ T \ TK', cosVal x ≤ 0 :=
        Finset.sum_nonpos fun x hx => by
          have hnot : ¬ (0 < cosVal x) := fun hc =>
            (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hc⟩)
          linarith
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      linarith
    have hR : (706 : ℝ) * (T.card : ℝ) < (1000 : ℝ) * (TK'.card : ℝ) := by linarith
    exact_mod_cast hR
  have hTK'_ne : TK'.Nonempty := Finset.card_pos.mp (by have := Finset.card_pos.mpr hTne; omega)
  let ufun : ZMod m → ℝ := fun x => ((ξ0 * x).val : ℝ) / (m : ℝ) - θ0 / (2 * Real.pi)
  let zfun : ZMod m → ℤ := fun x => ((ξ0 * x).val : ℤ) - ⌊ufun x + 1 / 2⌋ * (m : ℤ)
  have hz_band : ∀ x ∈ TK',
      (θ0 / (2 * Real.pi) - 1 / 4) * (m : ℝ) < (zfun x : ℝ) ∧
      (zfun x : ℝ) < (θ0 / (2 * Real.pi) + 1 / 4) * (m : ℝ) := by
    intro x hx
    have hpos_cos : 0 < cosVal x := (Finset.mem_filter.mp hx).2
    set q : ℤ := ⌊ufun x + 1 / 2⌋
    set v : ℝ := ufun x - (q : ℝ)
    have hv_lo : -1 / 2 ≤ v := by
      have h1 : (q : ℝ) ≤ ufun x + 1 / 2 := Int.floor_le _
      linarith
    have hv_hi : v < 1 / 2 := by
      have h1 : ufun x + 1 / 2 < (q : ℝ) + 1 := Int.lt_floor_add_one _
      linarith
    have hcos_v : 0 < Real.cos (2 * Real.pi * v) := by
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have harg : 2 * Real.pi * v =
          (2 * Real.pi * ((ξ0 * x).val : ℝ) / (m : ℝ) - θ0) - (q : ℤ) * (2 * Real.pi) := by
        dsimp only [v, ufun]; field_simp [hpi]
      rw [harg, Real.cos_sub_int_mul_two_pi]
      exact hpos_cos
    have hv_gt : -1 / 4 < v := by
      by_contra hle; push Not at hle
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hle_cos : Real.cos (-(2 * Real.pi * v)) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith only [hle, hpi_pos])
          (by nlinarith only [hv_lo, hpi_pos])
      rw [Real.cos_neg] at hle_cos; linarith
    have hv_lt : v < 1 / 4 := by
      by_contra hge; push Not at hge
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hle_cos : Real.cos (2 * Real.pi * v) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith only [hge, hpi_pos])
          (by nlinarith only [hv_hi, hpi_pos])
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast NeZero.pos m
    have hzR : (zfun x : ℝ) = (v + θ0 / (2 * Real.pi)) * (m : ℝ) := by
      have hzq : zfun x = ((ξ0 * x).val : ℤ) - q * (m : ℤ) := rfl
      rw [hzq]
      dsimp only [v, ufun]
      push_cast
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      field_simp [hm_ne]; ring
    rw [hzR]
    exact ⟨by nlinarith only [hv_gt, hm_pos], by nlinarith only [hv_lt, hm_pos]⟩
  rcases Finset.exists_min_image TK' zfun hTK'_ne with ⟨x_min, hx_min, hxmin_le⟩
  refine ⟨ξ0, TK', x_min, hξ0_ne, hnorm_gt, hTK'_sub, hTK'_card, hx_min, fun x hx => ?_⟩
  have hbx := hz_band x hx
  have hbm := hz_band x_min hx_min
  have hdiff_nn : 0 ≤ zfun x - zfun x_min := by have := hxmin_le x hx; omega
  have hdiff_lt : 2 * (zfun x - zfun x_min) < (m : ℤ) := by
    have hR : 2 * ((zfun x : ℝ) - (zfun x_min : ℝ)) < (m : ℝ) := by linarith
    have hR' : ((2 * (zfun x - zfun x_min) : ℤ) : ℝ) < ((m : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast hR'
  have hcast_eq : ((zfun x - zfun x_min : ℤ) : ZMod m) = ξ0 * (x - x_min) := by
    have hzx : (zfun x : ZMod m) = ξ0 * x := by
      dsimp only [zfun]; push_cast; simp
    have hzm : (zfun x_min : ZMod m) = ξ0 * x_min := by
      dsimp only [zfun]; push_cast; simp
    rw [Int.cast_sub, hzx, hzm, mul_sub]
  have hval_eq : (ξ0 * (x - x_min)).val = (zfun x - zfun x_min).toNat := by
    have hnat : ((zfun x - zfun x_min).toNat : ℤ) = zfun x - zfun x_min := Int.toNat_of_nonneg hdiff_nn
    conv_lhs => rw [← hcast_eq, ← hnat]
    rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma layer_cake_fiber_eq_one {m : ℕ} [NeZero m] {BK TK TK' : Finset (ZMod m)}
    {ξ0 x_min : ZMod m}
    (hgenK : ∃ mg : ℕ, 1 ≤ mg ∧ sumsetPow BK mg = Finset.univ)
    (hTK_small_add : 1000 * (TK + TK).card < 2001 * TK.card)
    (hshift : ∀ b ∈ BK, 10000 * ((b +ᵥ TK) \ TK).card < 4 * TK.card)
    (hno_coset : ∀ (K0 : AddSubgroup (ZMod m)) (x0 : ZMod m), 2 ≤ (subFin K0).card →
      ¬ (x0 +ᵥ subFin K0 ⊆ TK + TK))
    (hξ0 : ξ0 ≠ 0)
    (hfour : (706 / 1000 : ℝ) * (TK.card : ℝ) < ‖∑ x ∈ TK, eZ m (ξ0 * x)‖)
    (hTK'_sub : TK' ⊆ TK)
    (hTK'_card : 706 * TK.card < 1000 * TK'.card)
    (hx_min : x_min ∈ TK')
    (hrect : ∀ x ∈ TK', 2 * (ξ0 * (x - x_min)).val < m) :
    Set.InjOn (fun x => ξ0 * x) (TK' : Set (ZMod m)) := by
  classical
  have hTK_pos : 1 ≤ TK.card := Finset.card_pos.mpr ⟨x_min, hTK'_sub hx_min⟩
  have hTK_posR : (0 : ℝ) < (TK.card : ℝ) := by exact_mod_cast hTK_pos
  -- Step 1: small phase variation ‖eZ m (ξ0 * b) - 1‖ < 15 / 10000 for all b ∈ BK
  have hphase_b : ∀ b ∈ BK, ‖eZ m (ξ0 * b) - 1‖ < 15 / 10000 := by
    intro b hb
    set f0 : ℂ := ∑ x ∈ TK, eZ m (ξ0 * x)
    have hshift_sum : eZ m (ξ0 * b) * f0 = ∑ z ∈ b +ᵥ TK, eZ m (ξ0 * z) := by
      dsimp only [f0]
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => b + x)
        (fun x hx => mem_vadd_add.mpr ⟨x, hx, rfl⟩)
        (fun x1 x2 _ _ h => add_left_cancel h)
        (fun z hz => by rcases mem_vadd_add.mp hz with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)
        (fun x _ => by rw [← eZ_add, mul_add])
    have hdiff_eq : eZ m (ξ0 * b) * f0 - f0 =
        ∑ z ∈ (b +ᵥ TK) \ TK, eZ m (ξ0 * z) - ∑ z ∈ TK \ (b +ᵥ TK), eZ m (ξ0 * z) := by
      rw [hshift_sum]
      have hd1 : Disjoint ((b +ᵥ TK) ∩ TK) ((b +ᵥ TK) \ TK) :=
        Finset.disjoint_left.mpr fun z hz1 hz2 => (Finset.mem_sdiff.mp hz2).2 (Finset.mem_inter.mp hz1).2
      have hd2 : Disjoint (TK ∩ (b +ᵥ TK)) (TK \ (b +ᵥ TK)) :=
        Finset.disjoint_left.mpr fun z hz1 hz2 => (Finset.mem_sdiff.mp hz2).2 (Finset.mem_inter.mp hz1).2
      have hu1 : (b +ᵥ TK) ∩ TK ∪ (b +ᵥ TK) \ TK = b +ᵥ TK := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hu2 : TK ∩ (b +ᵥ TK) ∪ TK \ (b +ᵥ TK) = TK := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have h1 : ∑ z ∈ b +ᵥ TK, eZ m (ξ0 * z) =
          ∑ z ∈ (b +ᵥ TK) ∩ TK, eZ m (ξ0 * z) + ∑ z ∈ (b +ᵥ TK) \ TK, eZ m (ξ0 * z) := by
        rw [← Finset.sum_union hd1, hu1]
      have h2 : f0 =
          ∑ z ∈ (b +ᵥ TK) ∩ TK, eZ m (ξ0 * z) + ∑ z ∈ TK \ (b +ᵥ TK), eZ m (ξ0 * z) := by
        dsimp only [f0]
        rw [Finset.inter_comm, ← Finset.sum_union hd2, hu2]
      rw [h1, h2]; ring
    have hcard_eq : (TK \ (b +ᵥ TK)).card = ((b +ᵥ TK) \ TK).card := by
      have h1 := Finset.card_sdiff_add_card_inter (b +ᵥ TK) TK
      have h2 := Finset.card_sdiff_add_card_inter TK (b +ᵥ TK)
      rw [Finset.card_vadd_finset] at h1
      rw [Finset.inter_comm] at h2
      omega
    have hnorm_le : ‖eZ m (ξ0 * b) * f0 - f0‖ ≤ 2 * (((b +ᵥ TK) \ TK).card : ℝ) := by
      rw [hdiff_eq]
      calc ‖∑ z ∈ (b +ᵥ TK) \ TK, eZ m (ξ0 * z) - ∑ z ∈ TK \ (b +ᵥ TK), eZ m (ξ0 * z)‖
          ≤ ‖∑ z ∈ (b +ᵥ TK) \ TK, eZ m (ξ0 * z)‖ + ‖∑ z ∈ TK \ (b +ᵥ TK), eZ m (ξ0 * z)‖ :=
            norm_sub_le _ _
        _ ≤ (∑ z ∈ (b +ᵥ TK) \ TK, ‖eZ m (ξ0 * z)‖) + (∑ z ∈ TK \ (b +ᵥ TK), ‖eZ m (ξ0 * z)‖) :=
            add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
        _ = (((b +ᵥ TK) \ TK).card : ℝ) + ((TK \ (b +ᵥ TK)).card : ℝ) := by
            simp [eZ_norm]
        _ = 2 * (((b +ᵥ TK) \ TK).card : ℝ) := by rw [hcard_eq]; ring
    have hmul_eq : ‖eZ m (ξ0 * b) * f0 - f0‖ = ‖eZ m (ξ0 * b) - 1‖ * ‖f0‖ := by
      have h1 : eZ m (ξ0 * b) * f0 - f0 = (eZ m (ξ0 * b) - 1) * f0 := by ring
      rw [h1, norm_mul]
    have hshR : (10000 : ℝ) * (((b +ᵥ TK) \ TK).card : ℝ) < (4 : ℝ) * (TK.card : ℝ) := by
      exact_mod_cast hshift b hb
    have hnn : 0 ≤ ‖eZ m (ξ0 * b) - 1‖ := norm_nonneg _
    nlinarith only [hnorm_le, hmul_eq, hshR, hfour, hTK_posR, hnn]
  -- Step 2: pick b1 ∈ BK with ξ0 * b1 ≠ 0, and show 0, b1, ..., 39 • b1 have distinct ξ0-images
  have hex_b1 : ∃ b1 ∈ BK, ξ0 * b1 ≠ 0 := by
    by_contra hall; push Not at hall
    have hall_pow : ∀ n : ℕ, ∀ x ∈ sumsetPow BK n, ξ0 * x = 0 := by
      intro n; induction n with
      | zero => intro x hx; rw [Finset.mem_singleton.mp hx, mul_zero]
      | succ n ih =>
        intro x hx
        rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
        rw [mul_add, ih a ha, hall b hb, add_zero]
    rcases hgenK with ⟨mg, _, hmg⟩
    have h1 := hall_pow mg 1 (hmg ▸ Finset.mem_univ 1)
    rw [mul_one] at h1
    exact hξ0 h1
  rcases hex_b1 with ⟨b1, hb1BK, hb1_ne⟩
  have hdist40 : ∀ i j : ℕ, i < 40 → j < 40 → ξ0 * (i • b1) = ξ0 * (j • b1) → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
    set t : ℕ := j - i
    have ht1 : 1 ≤ t := by omega
    have ht39 : t ≤ 39 := by omega
    have htz : ξ0 * (t • b1) = 0 := by
      have hj_eq : j = i + t := by omega
      rw [hj_eq, add_nsmul, mul_add] at heq
      have := add_left_cancel (heq.symm.trans (add_zero (ξ0 * (i • b1))).symm)
      exact this
    set z : ℂ := eZ m (ξ0 * b1)
    have hz_ne1 : z ≠ 1 := eZ_ne_one_of_ne_zero hb1_ne
    have hzt : z ^ t = 1 := by
      dsimp only [z]
      rw [← eZ_nsmul, show t • (ξ0 * b1) = ξ0 * (t • b1) by simp [nsmul_eq_mul]; ring, htz, eZ_zero]
    have hsum0 : ∑ k ∈ Finset.range t, z ^ k = 0 := by
      have hgeom : (z - 1) * ∑ k ∈ Finset.range t, z ^ k = z ^ t - 1 := by
        rw [mul_comm]; exact geom_sum_mul z t
      rw [hzt, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hz_ne1)
    have hpow_bound : ∀ k : ℕ, ‖1 - z ^ k‖ ≤ (k : ℝ) * ‖z - 1‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hsplit : 1 - z ^ (k + 1) = z * (1 - z ^ k) - (z - 1) := by rw [pow_succ]; ring
        rw [hsplit]
        calc ‖z * (1 - z ^ k) - (z - 1)‖ ≤ ‖z * (1 - z ^ k)‖ + ‖z - 1‖ := norm_sub_le _ _
          _ = ‖z‖ * ‖1 - z ^ k‖ + ‖z - 1‖ := by rw [norm_mul]
          _ = ‖1 - z ^ k‖ + ‖z - 1‖ := by rw [eZ_norm, one_mul]
          _ ≤ (k : ℝ) * ‖z - 1‖ + ‖z - 1‖ := by linarith
          _ = ((k + 1 : ℕ) : ℝ) * ‖z - 1‖ := by push_cast; ring
    have ht_eq : (t : ℝ) = ‖∑ k ∈ Finset.range t, (1 - z ^ k)‖ := by
      rw [Finset.sum_sub_distrib, hsum0, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, Complex.norm_natCast]
    have ht_le : (t : ℝ) ≤ (t : ℝ) * (39 : ℝ) * ‖z - 1‖ := by
      conv_lhs => rw [ht_eq]
      calc ‖∑ k ∈ Finset.range t, (1 - z ^ k)‖ ≤ ∑ k ∈ Finset.range t, ‖1 - z ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range t, (k : ℝ) * ‖z - 1‖ := Finset.sum_le_sum fun k _ => hpow_bound k
        _ ≤ ∑ _k ∈ Finset.range t, (39 : ℝ) * ‖z - 1‖ := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk39 : (k : ℝ) ≤ 39 := by exact_mod_cast (show k ≤ 39 by have := Finset.mem_range.mp hk; omega)
            exact mul_le_mul_of_nonneg_right hk39 (norm_nonneg _)
        _ = (t : ℝ) * (39 : ℝ) * ‖z - 1‖ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    have hz_lt := hphase_b b1 hb1BK
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    nlinarith only [ht_le, hz_lt, ht_pos]
  -- Step 3: every fiber of ξ0 * · in TK has size ≤ (35 / 1000) * TK.card
  have hshift_iter : ∀ j : ℕ, (((j • b1) +ᵥ TK) \ TK).card ≤ j * ((b1 +ᵥ TK) \ TK).card := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hsub : (((j + 1) • b1) +ᵥ TK) \ TK ⊆
          (b1 +ᵥ (((j • b1) +ᵥ TK) \ TK)) ∪ ((b1 +ᵥ TK) \ TK) := by
        intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hz1, hznot⟩
        rcases mem_vadd_add.mp hz1 with ⟨t, ht, rfl⟩
        have hrew : (j + 1) • b1 + t = b1 + (j • b1 + t) := by rw [add_nsmul, one_nsmul]; abel
        rw [hrew] at hznot ⊢
        by_cases hjmem : j • b1 + t ∈ TK
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨mem_vadd_add.mpr ⟨_, hjmem, rfl⟩, hznot⟩)
        · exact Finset.mem_union_left _ (mem_vadd_add.mpr
            ⟨j • b1 + t, Finset.mem_sdiff.mpr ⟨mem_vadd_add.mpr ⟨t, ht, rfl⟩, hjmem⟩, rfl⟩)
      calc (((j + 1) • b1 +ᵥ TK) \ TK).card
          ≤ ((b1 +ᵥ (((j • b1) +ᵥ TK) \ TK)) ∪ ((b1 +ᵥ TK) \ TK)).card := Finset.card_le_card hsub
        _ ≤ (b1 +ᵥ (((j • b1) +ᵥ TK) \ TK)).card + ((b1 +ᵥ TK) \ TK).card := Finset.card_union_le _ _
        _ = (((j • b1) +ᵥ TK) \ TK).card + ((b1 +ᵥ TK) \ TK).card := by rw [Finset.card_vadd_finset]
        _ ≤ j * ((b1 +ᵥ TK) \ TK).card + ((b1 +ᵥ TK) \ TK).card := by omega
        _ = (j + 1) * ((b1 +ᵥ TK) \ TK).card := by ring
  have hfiber_bound : ∀ y : ZMod m, 1000 * (TK.filter (fun x => ξ0 * x = y)).card ≤ 35 * TK.card := by
    intro y
    set F := TK.filter (fun x => ξ0 * x = y)
    have hdisj : Set.PairwiseDisjoint (Finset.range 40 : Set ℕ) (fun j => (j • b1) +ᵥ F) := by
      intro i hi j hj hij
      change Disjoint ((i • b1) +ᵥ F) ((j • b1) +ᵥ F)
      rw [Finset.disjoint_left]
      intro z hzi hzj
      rcases mem_vadd_add.mp hzi with ⟨x1, hx1, rfl⟩
      rcases mem_vadd_add.mp hzj with ⟨x2, hx2, hzeq⟩
      have hmul : ξ0 * (i • b1) = ξ0 * (j • b1) := by
        have h1 := congrArg (ξ0 * ·) hzeq
        rw [mul_add, mul_add, (Finset.mem_filter.mp hx1).2, (Finset.mem_filter.mp hx2).2] at h1
        exact add_right_cancel h1.symm
      exact hij (hdist40 i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hmul)
    have h40F : 40 * F.card = ((Finset.range 40).biUnion (fun j => (j • b1) +ᵥ F)).card := by
      rw [Finset.card_biUnion hdisj]
      simp [Finset.card_vadd_finset]
    have hsub_u : (Finset.range 40).biUnion (fun j => (j • b1) +ᵥ F) ⊆
        TK ∪ (Finset.range 40).biUnion (fun j => ((j • b1) +ᵥ TK) \ TK) := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨j, hj, hzj⟩
      by_cases hzTK : z ∈ TK
      · exact Finset.mem_union_left _ hzTK
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_sdiff.mpr ⟨?_, hzTK⟩⟩)
        rcases mem_vadd_add.mp hzj with ⟨x, hx, rfl⟩
        exact mem_vadd_add.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩
    have hsum780 : ∑ j ∈ Finset.range 40, j = 780 := by decide
    have hcard_le : 40 * F.card ≤ TK.card + 780 * ((b1 +ᵥ TK) \ TK).card := by
      calc 40 * F.card = ((Finset.range 40).biUnion (fun j => (j • b1) +ᵥ F)).card := h40F
        _ ≤ (TK ∪ (Finset.range 40).biUnion (fun j => ((j • b1) +ᵥ TK) \ TK)).card :=
            Finset.card_le_card hsub_u
        _ ≤ TK.card + ((Finset.range 40).biUnion (fun j => ((j • b1) +ᵥ TK) \ TK)).card :=
            Finset.card_union_le _ _
        _ ≤ TK.card + ∑ j ∈ Finset.range 40, (((j • b1) +ᵥ TK) \ TK).card := by
            gcongr; exact Finset.card_biUnion_le
        _ ≤ TK.card + ∑ j ∈ Finset.range 40, j * ((b1 +ᵥ TK) \ TK).card := by
            gcongr with j _; exact hshift_iter j
        _ = TK.card + 780 * ((b1 +ᵥ TK) \ TK).card := by
            rw [← Finset.sum_mul, hsum780]
    have hsh := hshift b1 hb1BK
    omega
  -- Step 4: Layer-cake sum on TK' forces hmax = 1
  let yInt : ZMod m → ℤ := fun x => ((ξ0 * (x - x_min)).val : ℤ)
  have hyInt_eq_iff : ∀ x1 ∈ TK', ∀ x2 ∈ TK', yInt x1 = yInt x2 ↔ ξ0 * x1 = ξ0 * x2 := by
    intro x1 _ x2 _
    constructor
    · intro h
      have hval : (ξ0 * (x1 - x_min)).val = (ξ0 * (x2 - x_min)).val := by
        dsimp only [yInt] at h; exact_mod_cast h
      have h1 : ξ0 * (x1 - x_min) = ξ0 * (x2 - x_min) := ZMod.val_injective m hval
      rw [mul_sub, mul_sub] at h1; exact sub_left_inj.mp h1
    · intro h
      dsimp only [yInt]; rw [mul_sub, mul_sub, h]
  have hyInt_add_cast : ∀ x1 ∈ TK', ∀ x2 ∈ TK',
      ((yInt x1 + yInt x2 : ℤ) : ZMod m) = ξ0 * (x1 + x2 - (x_min + x_min)) := by
    intro x1 _ x2 _
    dsimp only [yInt]; push_cast; simp; ring
  have hyInt_add_inj : ∀ x1 ∈ TK', ∀ x2 ∈ TK', ∀ x3 ∈ TK', ∀ x4 ∈ TK',
      ξ0 * (x1 + x2) = ξ0 * (x3 + x4) → yInt x1 + yInt x2 = yInt x3 + yInt x4 := by
    intro x1 hx1 x2 hx2 x3 hx3 x4 hx4 heq
    have h1 := hrect x1 hx1; have h2 := hrect x2 hx2
    have h3 := hrect x3 hx3; have h4 := hrect x4 hx4
    have hcast : (((ξ0 * (x1 - x_min)).val + (ξ0 * (x2 - x_min)).val : ℕ) : ZMod m) =
        (((ξ0 * (x3 - x_min)).val + (ξ0 * (x4 - x_min)).val : ℕ) : ZMod m) := by
      push_cast; simp; linear_combination heq
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcast
    dsimp only [yInt]; exact_mod_cast hcast
  let Y : Finset ℤ := TK'.image yInt
  let F : ℤ → Finset (ZMod m) := fun y => TK'.filter (fun x => yInt x = y)
  have hY_ne : Y.Nonempty := ⟨yInt x_min, Finset.mem_image_of_mem yInt hx_min⟩
  set hmax : ℕ := Y.sup (fun y => (F y).card)
  have hhmax_le : 1000 * hmax ≤ 35 * TK.card := by
    rcases Finset.exists_mem_eq_sup Y hY_ne (fun y => (F y).card) with ⟨ym, hym, hym_eq⟩
    rw [show hmax = (F ym).card from hym_eq]
    rcases Finset.mem_image.mp hym with ⟨x0, hx0, rfl⟩
    have hsub : F (yInt x0) ⊆ TK.filter (fun x => ξ0 * x = ξ0 * x0) := fun x hx =>
      Finset.mem_filter.mpr ⟨hTK'_sub (Finset.mem_filter.mp hx).1,
        (hyInt_eq_iff x (Finset.mem_filter.mp hx).1 x0 hx0).mp (Finset.mem_filter.mp hx).2⟩
    exact (Nat.mul_le_mul_left 1000 (Finset.card_le_card hsub)).trans (hfiber_bound (ξ0 * x0))
  have hhmax_le1 : hmax ≤ 1 := by
    by_contra hgt1
    have hhmax2 : 2 ≤ hmax := by omega
    let Yl : ℕ → Finset ℤ := fun i => Y.filter (fun y => i ≤ (F y).card)
    have hYl_ne : ∀ i ∈ Finset.Icc 1 hmax, (Yl i).Nonempty := by
      intro i hi
      rcases Finset.exists_mem_eq_sup Y hY_ne (fun y => (F y).card) with ⟨ym, hymY, hym_eq⟩
      refine ⟨ym, Finset.mem_filter.mpr ⟨hymY, ?_⟩⟩
      have hi_le : i ≤ hmax := (Finset.mem_Icc.mp hi).2
      omega
    have hYl_sum : ∑ i ∈ Finset.Icc 1 hmax, (Yl i).card = TK'.card := by
      calc ∑ i ∈ Finset.Icc 1 hmax, (Yl i).card
          = ∑ i ∈ Finset.Icc 1 hmax, ∑ y ∈ Y, (if i ≤ (F y).card then 1 else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [Yl]
        _ = ∑ y ∈ Y, ∑ i ∈ Finset.Icc 1 hmax, (if i ≤ (F y).card then 1 else 0) := Finset.sum_comm
        _ = ∑ y ∈ Y, (F y).card := by
              refine Finset.sum_congr rfl fun y hy => ?_
              have hle : (F y).card ≤ hmax := Finset.le_sup (f := fun y => (F y).card) hy
              have heq : (Finset.Icc 1 hmax).filter (fun i => i ≤ (F y).card) = Finset.Icc 1 (F y).card := by
                ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
              rw [Finset.sum_boole, Nat.cast_id, heq, Nat.card_Icc]; omega
        _ = TK'.card := (Finset.card_eq_sum_card_fiberwise fun x hx => Finset.mem_image_of_mem yInt hx).symm
    have hYl_mono : ∀ i, 1 ≤ i → i ≤ hmax → (Yl i).card ≤ (Yl 1).card := fun i hi _ =>
      Finset.card_le_card fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, by
        have := (Finset.mem_filter.mp hy).2; omega⟩
    have hfiber_add : ∀ y1 ∈ Y, ∀ y2 ∈ Y,
        (F y1).card + (F y2).card - 1 ≤
          ((TK' + TK').filter (fun w => ξ0 * (w - (x_min + x_min)) = ((y1 + y2 : ℤ) : ZMod m))).card := by
      intro y1 hy1 y2 hy2
      have hF1ne : (F y1).Nonempty := by
        rcases Finset.mem_image.mp hy1 with ⟨x, hx, rfl⟩
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      have hF2ne : (F y2).Nonempty := by
        rcases Finset.mem_image.mp hy2 with ⟨x, hx, rfl⟩
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      have hFsub : F y1 + F y2 ⊆ TK + TK :=
        Finset.add_subset_add ((Finset.filter_subset _ _).trans hTK'_sub)
          ((Finset.filter_subset _ _).trans hTK'_sub)
      have hstab_bot : addStab (F y1 + F y2) = ⊥ := by
        by_contra hne
        have hge2 : 2 ≤ (subFin (addStab (F y1 + F y2))).card := by
          have hpos := card_subFin_pos (addStab (F y1 + F y2))
          have hne1 : (subFin (addStab (F y1 + F y2))).card ≠ 1 := fun h =>
            hne ((card_subFin_eq_one_iff _).mp h)
          omega
        rcases hF1ne.add hF2ne with ⟨w0, hw0⟩
        have hcos : w0 +ᵥ subFin (addStab (F y1 + F y2)) ⊆ TK + TK := by
          intro z hz
          rcases mem_vadd_add.mp hz with ⟨g, hg, rfl⟩
          have hgmem := (mem_subFin.mp hg w0).mp hw0
          rw [add_comm g w0] at hgmem
          exact hFsub hgmem
        exact hno_coset (addStab (F y1 + F y2)) w0 hge2 hcos
      have hkn := kneser_trivial_stab hF1ne hF2ne hstab_bot
      have hsub_fib : F y1 + F y2 ⊆
          (TK' + TK').filter (fun w => ξ0 * (w - (x_min + x_min)) = ((y1 + y2 : ℤ) : ZMod m)) := by
        intro w hw
        rcases Finset.mem_add.mp hw with ⟨x1, hx1, x2, hx2, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_add.mpr
          ⟨x1, (Finset.mem_filter.mp hx1).1, x2, (Finset.mem_filter.mp hx2).1, rfl⟩, ?_⟩
        rw [← (Finset.mem_filter.mp hx1).2, ← (Finset.mem_filter.mp hx2).2]
        exact (hyInt_add_cast x1 (Finset.mem_filter.mp hx1).1 x2 (Finset.mem_filter.mp hx2).1).symm
      have hle := Finset.card_le_card hsub_fib
      omega
    -- Disjointness of fibers in TK' + TK' indexed by z ∈ Y + Y
    have hdisj_YY : Set.PairwiseDisjoint ((Y + Y : Finset ℤ) : Set ℤ)
        (fun z => (TK' + TK').filter (fun w => ξ0 * (w - (x_min + x_min)) = (z : ZMod m))) := by
      intro z1 hz1 z2 hz2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have hcast : (z1 : ZMod m) = (z2 : ZMod m) :=
        (Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw2).2
      rcases Finset.mem_add.mp hz1 with ⟨a1, ha1, b1, hb1, rfl⟩
      rcases Finset.mem_add.mp hz2 with ⟨a2, ha2, b2, hb2, rfl⟩
      rcases Finset.mem_image.mp ha1 with ⟨x1, hx1, rfl⟩
      rcases Finset.mem_image.mp hb1 with ⟨x2, hx2, rfl⟩
      rcases Finset.mem_image.mp ha2 with ⟨x3, hx3, rfl⟩
      rcases Finset.mem_image.mp hb2 with ⟨x4, hx4, rfl⟩
      have hξ_eq : ξ0 * (x1 + x2) = ξ0 * (x3 + x4) := by
        have h1 := hyInt_add_cast x1 hx1 x2 hx2
        have h2 := hyInt_add_cast x3 hx3 x4 hx4
        have h3 : ξ0 * (x1 + x2 - (x_min + x_min)) = ξ0 * (x3 + x4 - (x_min + x_min)) :=
          h1.symm.trans (hcast.trans h2)
        rw [mul_sub, mul_sub] at h3; exact sub_left_inj.mp h3
      exact hne (hyInt_add_inj x1 hx1 x2 hx2 x3 hx3 x4 hx4 hξ_eq)
    have hsum_TT' : ∑ z ∈ Y + Y,
        ((TK' + TK').filter (fun w => ξ0 * (w - (x_min + x_min)) = (z : ZMod m))).card ≤
          (TK' + TK').card := by
      rw [← Finset.card_biUnion hdisj_YY]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
    -- Pointwise layer-cake inequality for each z ∈ Y + Y
    have hpt_lc : ∀ z ∈ Y + Y,
        (∑ i ∈ Finset.Icc 1 hmax, if z ∈ Yl 1 + Yl i then 1 else 0) +
        (∑ j ∈ Finset.Icc 2 hmax, if z ∈ Yl j + Yl hmax then 1 else 0) ≤
          ((TK' + TK').filter (fun w => ξ0 * (w - (x_min + x_min)) = (z : ZMod m))).card := by
      intro z _
      set φz := ((TK' + TK').filter (fun w => ξ0 * (w - (x_min + x_min)) = (z : ZMod m))).card
      let A1 := (Finset.Icc 1 hmax).filter (fun i => z ∈ Yl 1 + Yl i)
      let A2 := ((Finset.Icc 2 hmax).filter (fun j => z ∈ Yl j + Yl hmax)).image (fun j => hmax + j - 1)
      have hA1_sub : A1 ⊆ Finset.Icc 1 φz := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiI, hzin⟩
        rcases Finset.mem_add.mp hzin with ⟨y1, hy1, y2, hy2, rfl⟩
        have hge := hfiber_add y1 (Finset.mem_filter.mp hy1).1 y2 (Finset.mem_filter.mp hy2).1
        have hc1 := (Finset.mem_filter.mp hy1).2
        have hc2 := (Finset.mem_filter.mp hy2).2
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hiI).1, by omega⟩
      have hA2_sub : A2 ⊆ Finset.Icc 1 φz := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        rcases Finset.mem_filter.mp hj with ⟨hjI, hzin⟩
        rcases Finset.mem_add.mp hzin with ⟨y1, hy1, y2, hy2, rfl⟩
        have hge := hfiber_add y1 (Finset.mem_filter.mp hy1).1 y2 (Finset.mem_filter.mp hy2).1
        have hc1 := (Finset.mem_filter.mp hy1).2
        have hc2 := (Finset.mem_filter.mp hy2).2
        have hj2 := (Finset.mem_Icc.mp hjI).1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hdisj12 : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        have hk_le : k ≤ hmax := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk1).1).2
        rcases Finset.mem_image.mp hk2 with ⟨j, hj, rfl⟩
        have hj2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
        omega
      have hA2_card : A2.card = ((Finset.Icc 2 hmax).filter (fun j => z ∈ Yl j + Yl hmax)).card :=
        Finset.card_image_of_injOn fun j1 hj1 j2 hj2 heq => by
          have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj1).1).1
          have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj2).1).1
          omega
      have hcard_u : A1.card + A2.card ≤ (Finset.Icc 1 φz).card := by
        rw [← Finset.card_union_of_disjoint hdisj12]
        exact Finset.card_le_card (Finset.union_subset hA1_sub hA2_sub)
      rw [Nat.card_Icc] at hcard_u
      rw [Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id]
      change A1.card + ((Finset.Icc 2 hmax).filter (fun j => z ∈ Yl j + Yl hmax)).card ≤ φz
      omega
    -- Sum layer-cake over z ∈ Y + Y and apply Cauchy-Davenport in ℤ
    have hcd_int : ∀ A B : Finset ℤ, A.Nonempty → B.Nonempty → A.card + B.card ≤ (A + B).card + 1 :=
      fun A B hA hB => card_add_ge_of_inj_hom (AddMonoidHom.id ℤ) hA hB
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    have hsum_lc := Finset.sum_le_sum hpt_lc
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Y + Y) (t := Finset.Icc 2 hmax)] at hsum_lc
    have hsum1 : ∑ i ∈ Finset.Icc 1 hmax, ∑ z ∈ Y + Y, (if z ∈ Yl 1 + Yl i then 1 else 0) =
        ∑ i ∈ Finset.Icc 1 hmax, (Yl 1 + Yl i).card := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr
        (Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hsum2 : ∑ j ∈ Finset.Icc 2 hmax, ∑ z ∈ Y + Y, (if z ∈ Yl j + Yl hmax then 1 else 0) =
        ∑ j ∈ Finset.Icc 2 hmax, (Yl j + Yl hmax).card := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr
        (Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [hsum1, hsum2] at hsum_lc
    have hlb1 : hmax * (Yl 1).card + TK'.card ≤
        (∑ i ∈ Finset.Icc 1 hmax, (Yl 1 + Yl i).card) + hmax := by
      have h1 : ∑ i ∈ Finset.Icc 1 hmax, ((Yl 1).card + (Yl i).card) ≤
          ∑ i ∈ Finset.Icc 1 hmax, ((Yl 1 + Yl i).card + 1) :=
        Finset.sum_le_sum fun i hi => hcd_int _ _ (hYl_ne 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)) (hYl_ne i hi)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        Nat.card_Icc, smul_eq_mul, smul_eq_mul, mul_one, hYl_sum] at h1
      simpa using h1
    have hsum_tail : (Yl 1).card + ∑ j ∈ Finset.Icc 2 hmax, (Yl j).card = TK'.card := by
      rw [← hYl_sum]
      have hIcc : Finset.Icc 1 hmax = insert 1 (Finset.Icc 2 hmax) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
    have hlb2 : (TK'.card - (Yl 1).card) + (hmax - 1) * (Yl hmax).card ≤
        (∑ j ∈ Finset.Icc 2 hmax, (Yl j + Yl hmax).card) + (hmax - 1) := by
      have h1 : ∑ j ∈ Finset.Icc 2 hmax, ((Yl j).card + (Yl hmax).card) ≤
          ∑ j ∈ Finset.Icc 2 hmax, ((Yl j + Yl hmax).card + 1) :=
        Finset.sum_le_sum fun j hj => hcd_int _ _
          (hYl_ne j (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩))
          (hYl_ne hmax (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        Nat.card_Icc, smul_eq_mul, smul_eq_mul, mul_one] at h1
      have hcard2 : hmax + 1 - 2 = hmax - 1 := by omega
      rw [hcard2] at h1
      omega
    have hYl1_le : (Yl 1).card ≤ TK'.card := by omega
    have hT_le_layers : TK'.card ≤ (hmax - 1) * (Yl 1).card + (hmax - 1) * (Yl hmax).card := by
      have h1 : TK'.card = (∑ i ∈ Finset.Icc 1 (hmax - 1), (Yl i).card) + (Yl hmax).card := by
        rw [← hYl_sum]
        have hIcc : Finset.Icc 1 hmax = insert hmax (Finset.Icc 1 (hmax - 1)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
      have h2 : ∑ i ∈ Finset.Icc 1 (hmax - 1), (Yl i).card ≤ (hmax - 1) * (Yl 1).card := by
        calc ∑ i ∈ Finset.Icc 1 (hmax - 1), (Yl i).card
            ≤ ∑ _i ∈ Finset.Icc 1 (hmax - 1), (Yl 1).card :=
              Finset.sum_le_sum fun i hi => hYl_mono i (Finset.mem_Icc.mp hi).1 (by have := (Finset.mem_Icc.mp hi).2; omega)
          _ = (hmax - 1) * (Yl 1).card := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
      have h3 : (Yl hmax).card ≤ (hmax - 1) * (Yl hmax).card := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hTT'_le_TT : (TK' + TK').card ≤ (TK + TK).card :=
      Finset.card_le_card (Finset.add_subset_add hTK'_sub hTK'_sub)
    have h3TK' : 3 * TK'.card ≤ (TK + TK).card + 2 * hmax - 1 := by
      have hmul : hmax * (Yl 1).card = (hmax - 1) * (Yl 1).card + (Yl 1).card := by
        conv_lhs => rw [show hmax = (hmax - 1) + 1 by omega]
        rw [Nat.add_mul, one_mul]
      omega
    omega
  -- Conclude injectivity of ξ0 * · on TK'
  intro x1 hx1 x2 hx2 heq
  have hx1' : x1 ∈ TK' := hx1
  have hx2' : x2 ∈ TK' := hx2
  have hy12 : yInt x1 = yInt x2 := (hyInt_eq_iff x1 hx1' x2 hx2').mpr heq
  have hF_le1 : (F (yInt x1)).card ≤ 1 :=
    (Finset.le_sup (f := fun y => (F y).card) (Finset.mem_image_of_mem yInt hx1')).trans hhmax_le1
  have hmem1 : x1 ∈ F (yInt x1) := Finset.mem_filter.mpr ⟨hx1', rfl⟩
  have hmem2 : x2 ∈ F (yInt x1) := Finset.mem_filter.mpr ⟨hx2', hy12.symm⟩
  exact Finset.card_le_one.mp hF_le1 x1 hmem1 x2 hmem2

/-! ### Rank-One Lift, Covering Endgame, and Final Theorem -/

private lemma finset_int_div_gcd {S : Finset ℤ} (h0 : (0 : ℤ) ∈ S)
    (hnn : ∀ y ∈ S, 0 ≤ y) (hcard2 : 2 ≤ S.card) :
    let g : ℕ := S.gcd (fun y => y.natAbs)
    1 ≤ g ∧
    (∀ y ∈ S, (g : ℤ) ∣ y) ∧
    (0 : ℤ) ∈ S.image (fun y => y / (g : ℤ)) ∧
    (S.image (fun y => y / (g : ℤ))).card = S.card ∧
    (∀ y' ∈ S.image (fun y => y / (g : ℤ)), 0 ≤ y') ∧
    (S.image (fun y => y / (g : ℤ))).gcd (fun y => y.natAbs) = 1 ∧
    (S.image (fun y => y / (g : ℤ)) + S.image (fun y => y / (g : ℤ))).card = (S + S).card := by
  intro g
  have hg_pos : 1 ≤ g := by
    by_contra h0g
    have hg0 : g = 0 := by omega
    have hsub : S ⊆ {0} := fun y hy => by
      have hd : g ∣ y.natAbs := Finset.gcd_dvd hy
      rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at hd
      exact Finset.mem_singleton.mpr hd
    have hle := Finset.card_le_card hsub
    simp at hle; omega
  have hdvd : ∀ y ∈ S, (g : ℤ) ∣ y := fun y hy => Int.natCast_dvd.mpr (Finset.gcd_dvd hy)
  set S' := S.image (fun y => y / (g : ℤ))
  have h0S' : (0 : ℤ) ∈ S' := Finset.mem_image.mpr ⟨0, h0, Int.zero_ediv _⟩
  have hmul_cancel : ∀ y ∈ S, (g : ℤ) * (y / (g : ℤ)) = y := fun y hy =>
    Int.mul_ediv_cancel' (hdvd y hy)
  have hcard : S'.card = S.card := by
    refine Finset.card_image_of_injOn fun y1 hy1 y2 hy2 heq => ?_
    rw [← hmul_cancel y1 hy1, ← hmul_cancel y2 hy2, heq]
  have hnn' : ∀ y' ∈ S', 0 ≤ y' := by
    intro y' hy'
    rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
    exact Int.ediv_nonneg (hnn y hy) (by omega)
  have hgcd' : S'.gcd (fun y => y.natAbs) = 1 := by
    set d := S'.gcd (fun y => y.natAbs)
    have hd_dvd : g * d ∣ g := by
      refine Finset.dvd_gcd fun y hy => ?_
      have hd1 : d ∣ (y / (g : ℤ)).natAbs :=
        Finset.gcd_dvd (Finset.mem_image_of_mem (fun y => y / (g : ℤ)) hy)
      have hmul_nat : g * (y / (g : ℤ)).natAbs = y.natAbs := by
        calc g * (y / (g : ℤ)).natAbs = (g : ℤ).natAbs * (y / (g : ℤ)).natAbs := by rw [Int.natAbs_natCast]
          _ = ((g : ℤ) * (y / (g : ℤ))).natAbs := (Int.natAbs_mul _ _).symm
          _ = y.natAbs := by rw [hmul_cancel y hy]
      rw [← hmul_nat]
      exact Nat.mul_dvd_mul_left g hd1
    have hd1 : d ∣ 1 := by
      rcases hd_dvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have h1 : g * 1 = g * (d * t) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    exact Nat.dvd_one.mp hd1
  have hadd_card : (S' + S').card = (S + S).card := by
    have himg : (S' + S').image (fun z => (g : ℤ) * z) = S + S := by
      ext z; simp only [Finset.mem_image, Finset.mem_add]
      constructor
      · rintro ⟨w, ⟨a', ha', b', hb', rfl⟩, rfl⟩
        rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
        exact ⟨a, ha, b, hb, by rw [mul_add, hmul_cancel a ha, hmul_cancel b hb]⟩
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨a / (g : ℤ) + b / (g : ℤ),
          ⟨a / (g : ℤ), Finset.mem_image_of_mem _ ha, b / (g : ℤ), Finset.mem_image_of_mem _ hb, rfl⟩,
          by rw [mul_add, hmul_cancel a ha, hmul_cancel b hb]⟩
    rw [← himg, Finset.card_image_of_injective]
    intro a b h
    exact mul_left_cancel₀ (by omega : (g : ℤ) ≠ 0) h
  exact ⟨hg_pos, hdvd, h0S', hcard, hnn', hgcd', hadd_card⟩

private lemma rank_one_lift_progression {m u' : ℕ} [NeZero m]
    {BK TK TK' : Finset (ZMod m)} {ξ0 x_min : ZMod m}
    (hu' : 1 ≤ u') (h0BK : (0 : ZMod m) ∈ BK) (hTK_def : TK = sumsetPow BK u')
    (hgenK : ∃ mg : ℕ, 1 ≤ mg ∧ sumsetPow BK mg = Finset.univ)
    (hTK_ge : 200000 ≤ TK.card) (hTK_small : 1000 * TK.card < m)
    (h2TK_2001 : 1000 * (TK + TK).card < 2001 * TK.card)
    (hTK'_sub : TK' ⊆ TK) (hTK'_card : 706 * TK.card < 1000 * TK'.card)
    (hx_min : x_min ∈ TK') (hrect : ∀ x ∈ TK', 2 * (ξ0 * (x - x_min)).val < m)
    (hinj_ξ : Set.InjOn (fun x => ξ0 * x) (TK' : Set (ZMod m))) :
    ∃ (u_d : (ZMod m)ˣ) (W_raw : Finset ℤ) (w_min w_max : ℤ),
      w_min ≤ 0 ∧ 0 ≤ w_max ∧
      100 * (w_max - w_min) < (m : ℤ) ∧
      w_min ∈ W_raw ∧ w_max ∈ W_raw ∧
      (∀ w ∈ W_raw, w_min ≤ w ∧ w ≤ w_max) ∧
      W_raw.image (Int.cast : ℤ → ZMod m) = TK.image (fun z => (↑(u_d⁻¹) : ZMod m) * z) ∧
      W_raw.card = TK.card ∧
      (W_raw + W_raw).card = (TK + TK).card := by
  classical
  let T0 : Finset (ZMod m) := TK.image (· - x_min)
  let T0' : Finset (ZMod m) := TK'.image (· - x_min)
  have hsub_inj : Function.Injective (fun x : ZMod m => x - x_min) := fun a b h => sub_left_inj.mp h
  have hT0_card : T0.card = TK.card := Finset.card_image_of_injective TK hsub_inj
  have hT0'_card : T0'.card = TK'.card := Finset.card_image_of_injective TK' hsub_inj
  have hT0'_sub : T0' ⊆ T0 := Finset.image_subset_image hTK'_sub
  have h0T0' : (0 : ZMod m) ∈ T0' := Finset.mem_image.mpr ⟨x_min, hx_min, sub_self x_min⟩
  have hT0_add_card : (T0 + T0).card = (TK + TK).card := by
    have heq : T0 + T0 = (TK + TK).image (· - (x_min + x_min)) := by
      ext z; simp only [T0, Finset.mem_add, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨a - x_min, ⟨a, ha, rfl⟩, b - x_min, ⟨b, hb, rfl⟩, by abel⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h => sub_left_inj.mp h)]
  have hrect0 : ∀ x ∈ T0', 2 * (ξ0 * x).val < m := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    exact hrect t ht
  have hinj0 : Set.InjOn (fun x => ((ξ0 * x).val : ℤ)) (T0' : Set (ZMod m)) := by
    intro x1 hx1 x2 hx2 hval
    rcases Finset.mem_image.mp hx1 with ⟨t1, ht1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨t2, ht2, rfl⟩
    have hv : (ξ0 * (t1 - x_min)).val = (ξ0 * (t2 - x_min)).val := by dsimp only at hval; exact_mod_cast hval
    have hmul : ξ0 * (t1 - x_min) = ξ0 * (t2 - x_min) := ZMod.val_injective m hv
    rw [mul_sub, mul_sub] at hmul
    have ht12 : t1 = t2 := hinj_ξ ht1 ht2 (sub_left_inj.mp hmul)
    rw [ht12]
  -- Build Y_raw and divide by g0 = Y_raw.gcd natAbs
  let Y_raw : Finset ℤ := T0'.image (fun x => ((ξ0 * x).val : ℤ))
  have hYraw_card : Y_raw.card = T0'.card := Finset.card_image_of_injOn hinj0
  have h0Yraw : (0 : ℤ) ∈ Y_raw := Finset.mem_image.mpr ⟨0, h0T0', by simp⟩
  have hYraw_nn : ∀ y ∈ Y_raw, 0 ≤ y := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩; exact Int.natCast_nonneg _
  have hT0'_ge20k : 20000 ≤ T0'.card := by omega
  rcases finset_int_div_gcd h0Yraw hYraw_nn (by omega) with
    ⟨hg0_pos, hg0_dvd, h0Y, hYcard, hYnn, hYgcd, hYadd_card⟩
  set g0 : ℕ := Y_raw.gcd (fun y => y.natAbs)
  set Y : Finset ℤ := Y_raw.image (fun y => y / (g0 : ℤ))
  have hY_ne : Y.Nonempty := ⟨0, h0Y⟩
  let L : ℤ := Y.max' hY_ne
  have hLY : L ∈ Y := Finset.max'_mem Y hY_ne
  have hYbound : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ L := fun y hy => ⟨hYnn y hy, Finset.le_max' Y y hy⟩
  have hL_pos : 1 ≤ L := by
    by_contra hle0
    have hL0 : L = 0 := by have := hYnn L hLY; omega
    have hsub : Y ⊆ {0} := fun y hy => by have := hYbound y hy; exact Finset.mem_singleton.mpr (by omega)
    have hc := Finset.card_le_card hsub
    simp at hc; omega
  let yMap : ZMod m → ℤ := fun x => ((ξ0 * x).val : ℤ) / (g0 : ℤ)
  have hyMap_img : T0'.image yMap = Y := by
    ext z; simp only [Y, Y_raw, yMap, Finset.mem_image]; aesop
  have hyMap_inj : Set.InjOn yMap (T0' : Set (ZMod m)) := by
    intro x1 hx1 x2 hx2 h
    have h1 := Int.mul_ediv_cancel' (hg0_dvd _ (Finset.mem_image_of_mem _ hx1))
    have h2 := Int.mul_ediv_cancel' (hg0_dvd _ (Finset.mem_image_of_mem _ hx2))
    exact hinj0 hx1 hx2 (by dsimp only [yMap] at h ⊢; rw [← h1, ← h2, h])
  let s : ℤ → ZMod m := fun y =>
    if hy : ∃ x ∈ T0', yMap x = y then Classical.choose hy else 0
  have hs_spec : ∀ x ∈ T0', s (yMap x) = x := by
    intro x hx
    have hex : ∃ x' ∈ T0', yMap x' = yMap x := ⟨x, hx, rfl⟩
    dsimp only [s]; rw [dif_pos hex]
    exact hyMap_inj (Classical.choose_spec hex).1 hx (Classical.choose_spec hex).2
  have hs0 : s 0 = 0 := by
    have h0map : yMap 0 = 0 := by simp [yMap]
    rw [← h0map]; exact hs_spec 0 h0T0'
  -- S = {(y, s y) | y ∈ Y} = T0'.image (fun x => (yMap x, x)) is Freiman 2-isomorphic to T0'
  let S : Finset (ℤ × ZMod m) := Y.image (fun y => (y, s y))
  have hS_eq : S = T0'.image (fun x => (yMap x, x)) := by
    ext p; simp only [S, ← hyMap_img, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by rw [hs_spec x hx]⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨yMap x, ⟨x, hx, rfl⟩, by rw [hs_spec x hx]⟩
  have hSS_eq_T0' : (S + S).card = (T0' + T0').card := by
    have himg : (S + S).image Prod.snd = T0' + T0' := by
      ext z; simp only [Finset.mem_image, Finset.mem_add, hS_eq]
      constructor
      · rintro ⟨_, ⟨_, ⟨x1, hx1, rfl⟩, _, ⟨x2, hx2, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x1, hx1, x2, hx2, rfl⟩
      · rintro ⟨x1, hx1, x2, hx2, rfl⟩
        exact ⟨(yMap x1 + yMap x2, x1 + x2),
          ⟨(yMap x1, x1), ⟨x1, hx1, rfl⟩, (yMap x2, x2), ⟨x2, hx2, rfl⟩, rfl⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injOn]
    intro p1 hp1 p2 hp2 hsnd
    rw [hS_eq] at hp1 hp2
    rcases Finset.mem_add.mp hp1 with ⟨_, h1, _, h2, rfl⟩
    rcases Finset.mem_add.mp hp2 with ⟨_, h3, _, h4, rfl⟩
    rcases Finset.mem_image.mp h1 with ⟨x1, hx1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨x2, hx2, rfl⟩
    rcases Finset.mem_image.mp h3 with ⟨x3, hx3, rfl⟩
    rcases Finset.mem_image.mp h4 with ⟨x4, hx4, rfl⟩
    have hxsum : x1 + x2 = x3 + x4 := hsnd
    have hr1 := hrect0 x1 hx1; have hr2 := hrect0 x2 hx2
    have hr3 := hrect0 x3 hx3; have hr4 := hrect0 x4 hx4
    have hcast : (((ξ0 * x1).val + (ξ0 * x2).val : ℕ) : ZMod m) =
        (((ξ0 * x3).val + (ξ0 * x4).val : ℕ) : ZMod m) := by
      push_cast; simp; rw [← mul_add, ← mul_add, hxsum]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcast
    have hsumZ : ((ξ0 * x1).val : ℤ) + ((ξ0 * x2).val : ℤ) =
        ((ξ0 * x3).val : ℤ) + ((ξ0 * x4).val : ℤ) := by exact_mod_cast hcast
    have hd1 := Int.mul_ediv_cancel' (hg0_dvd _ (Finset.mem_image_of_mem _ hx1))
    have hd2 := Int.mul_ediv_cancel' (hg0_dvd _ (Finset.mem_image_of_mem _ hx2))
    have hd3 := Int.mul_ediv_cancel' (hg0_dvd _ (Finset.mem_image_of_mem _ hx3))
    have hd4 := Int.mul_ediv_cancel' (hg0_dvd _ (Finset.mem_image_of_mem _ hx4))
    have hmul : (g0 : ℤ) * (yMap x1 + yMap x2) = (g0 : ℤ) * (yMap x3 + yMap x4) := by
      dsimp only [yMap]; rw [mul_add, mul_add, hd1, hd2, hd3, hd4, hsumZ]
    have hfst : yMap x1 + yMap x2 = yMap x3 + yMap x4 :=
      mul_left_cancel₀ (by omega : (g0 : ℤ) ≠ 0) hmul
    exact Prod.ext hfst hxsum
  have hT0'2_le : (T0' + T0').card ≤ (TK + TK).card := by
    rw [← hT0_add_card]; exact Finset.card_le_card (Finset.add_subset_add hT0'_sub hT0'_sub)
  have hdbl_S : 100 * (S + S).card < 289 * Y.card := by
    rw [hSS_eq_T0', hYcard, hYraw_card, hT0'_card]; omega
  -- Apply Graph Freiman 3k - 4 in ℤ × ZMod m AND Freiman 3k - 4 in ℤ!
  rcases graph_freiman_int_prod hL_pos h0Y hLY hYbound hYgcd hs0 (by omega) hdbl_S with ⟨d1, hd1⟩
  have hYY_le_SS : (Y + Y).card ≤ (S + S).card := by
    have himg : (S + S).image Prod.fst = Y + Y := by
      ext z; simp only [Finset.mem_image, Finset.mem_add, S]
      constructor
      · rintro ⟨_, ⟨_, ⟨y1, hy1, rfl⟩, _, ⟨y2, hy2, rfl⟩, rfl⟩, rfl⟩
        exact ⟨y1, hy1, y2, hy2, rfl⟩
      · rintro ⟨y1, hy1, y2, hy2, rfl⟩
        exact ⟨(y1 + y2, s y1 + s y2), ⟨(y1, s y1), ⟨y1, hy1, rfl⟩, (y2, s y2), ⟨y2, hy2, rfl⟩, rfl⟩, rfl⟩
    rw [← himg]; exact Finset.card_image_le
  have hfreiman_Y := freiman_int_of_lt_289 hL_pos h0Y hLY hYbound hYgcd (by omega) (by omega)
  have hL_bound : 1000 * L.toNat < 1300 * TK.card := by
    have : Y.card + L.toNat ≤ (TK + TK).card := hfreiman_Y.trans (hYY_le_SS.trans (hSS_eq_T0' ▸ hT0'2_le))
    omega
  -- Every x ∈ T0' is y • d1 for some y ∈ Y; pigeonhole puts every x ∈ T0 in [-L, 2L] • d1!
  have hT0'_in : ∀ x ∈ T0', ∃ y ∈ Y, x = y • d1 := by
    intro x hx
    have hyY : yMap x ∈ Y := by rw [← hyMap_img]; exact Finset.mem_image_of_mem yMap hx
    exact ⟨yMap x, hyY, by rw [← hd1 (yMap x) hyY, hs_spec x hx]⟩
  have hYY_ge : 2 * T0'.card - 1 ≤ (T0' + T0').card := by
    have hcd := card_add_ge_of_inj_hom (AddMonoidHom.id ℤ) hY_ne hY_ne
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    omega
  have hT0_in : ∀ x ∈ T0, ∃ w : ℤ, -L ≤ w ∧ w ≤ 2 * L ∧ x = w • d1 := by
    intro x hx
    have hnot_disj : ¬ Disjoint (T0' + T0') (x +ᵥ T0') := by
      intro hdisj
      have hcard := Finset.card_union_of_disjoint hdisj
      have hsub : (T0' + T0') ∪ (x +ᵥ T0') ⊆ T0 + T0 := Finset.union_subset
        (Finset.add_subset_add hT0'_sub hT0'_sub)
        (fun z hz => by
          rcases mem_vadd_add.mp hz with ⟨t, ht, rfl⟩
          exact Finset.mem_add.mpr ⟨x, hx, t, hT0'_sub ht, rfl⟩)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_vadd_finset] at hcard
      omega
    rcases Finset.not_disjoint_iff.mp hnot_disj with ⟨z, hz1, hz2⟩
    rcases Finset.mem_add.mp hz1 with ⟨a1, ha1, a2, ha2, rfl⟩
    rcases mem_vadd_add.mp hz2 with ⟨a3, ha3, hzeq⟩
    rcases hT0'_in a1 ha1 with ⟨y1, hy1, rfl⟩
    rcases hT0'_in a2 ha2 with ⟨y2, hy2, rfl⟩
    rcases hT0'_in a3 ha3 with ⟨y3, hy3, rfl⟩
    have hb1 := hYbound y1 hy1; have hb2 := hYbound y2 hy2; have hb3 := hYbound y3 hy3
    refine ⟨y1 + y2 - y3, by omega, by omega, ?_⟩
    rw [sub_zsmul, add_zsmul, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq hzeq
  -- Lift all of TK into [-3 * L, 3 * L] • d1 using 0 ∈ TK!
  have h0TK : (0 : ZMod m) ∈ TK := by rw [hTK_def]; exact zero_mem_sumsetPow h0BK u'
  have hneg_xmin : -x_min ∈ T0 := Finset.mem_image.mpr ⟨0, h0TK, zero_sub x_min⟩
  rcases hT0_in (-x_min) hneg_xmin with ⟨w0, hw0_lo, hw0_hi, hw0_eq⟩
  have hTK_in : ∀ z ∈ TK, ∃ w : ℤ, -3 * L ≤ w ∧ w ≤ 3 * L ∧ z = w • d1 := by
    intro z hz
    rcases hT0_in (z - x_min) (Finset.mem_image_of_mem _ hz) with ⟨w, hw_lo, hw_hi, hw_eq⟩
    refine ⟨w - w0, by omega, by omega, ?_⟩
    rw [sub_zsmul, ← hw_eq, ← hw0_eq]; abel
  -- Show d1 is a unit in ZMod m (since BK ⊆ TK generates ZMod m)
  have hd1_unit : IsUnit d1 := by
    have hall_pow : ∀ n : ℕ, ∀ z ∈ sumsetPow BK n, ∃ w : ℤ, z = w • d1 := by
      intro n; induction n with
      | zero => intro z hz; exact ⟨0, by rw [Finset.mem_singleton.mp hz, zero_zsmul]⟩
      | succ n ih =>
        intro z hz
        rcases Finset.mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩
        rcases ih a ha with ⟨wa, rfl⟩
        have hbTK : b ∈ TK := by
          rw [hTK_def]; exact sumsetPow_mono_of_zero_mem h0BK hu' (by rwa [sumsetPow_one])
        rcases hTK_in b hbTK with ⟨wb, _, _, rfl⟩
        exact ⟨wa + wb, by rw [add_zsmul]⟩
    rcases hgenK with ⟨mg, _, hmg⟩
    rcases hall_pow mg 1 (hmg ▸ Finset.mem_univ 1) with ⟨w1, hw1⟩
    exact ⟨⟨d1, (w1 : ZMod m), by rw [mul_comm, ← zsmul_eq_mul, ← hw1],
      by rw [← zsmul_eq_mul, ← hw1]⟩, rfl⟩
  rcases hd1_unit with ⟨u_d, hud_eq⟩
  -- Pull back TK via u_d⁻¹ into W_raw ⊆ [-3 * L, 3 * L]
  let T1 : Finset (ZMod m) := TK.image (fun z => (↑(u_d⁻¹) : ZMod m) * z)
  let W_raw : Finset ℤ := (Finset.Icc (-3 * L) (3 * L)).filter (fun w => (w : ZMod m) ∈ T1)
  have h6L_lt_m : 6 * L < (m : ℤ) := by
    have hLnat : (L.toNat : ℤ) = L := Int.toNat_of_nonneg (by omega)
    omega
  have hcast_inj : Set.InjOn (Int.cast : ℤ → ZMod m) (Finset.Icc (-3 * L) (3 * L) : Set ℤ) := by
    intro a ha b hb hcast
    have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb
    have hdvd : (m : ℤ) ∣ (a - b) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hcast
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : q ≤ -1 := by omega
        nlinarith only [this, hq, ha'.1, ha'.2, hb'.1, hb'.2, h6L_lt_m]
      · have : 1 ≤ q := by omega
        nlinarith only [this, hq, ha'.1, ha'.2, hb'.1, hb'.2, h6L_lt_m]
    subst hq0; omega
  have hWraw_img : W_raw.image (Int.cast : ℤ → ZMod m) = T1 := by
    ext x; simp only [W_raw, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨w, ⟨_, hwT1⟩, rfl⟩; exact hwT1
    · intro hxT1
      rcases Finset.mem_image.mp hxT1 with ⟨z, hzTK, rfl⟩
      rcases hTK_in z hzTK with ⟨w, hw_lo, hw_hi, rfl⟩
      have heq : (↑(u_d⁻¹) : ZMod m) * (w • d1) = (w : ZMod m) := by
        rw [zsmul_eq_mul, ← hud_eq, mul_left_comm, Units.inv_mul, mul_one]
      refine ⟨w, ⟨⟨hw_lo, hw_hi⟩, ?_⟩, heq.symm⟩
      rw [← heq]; exact Finset.mem_image_of_mem _ hzTK
  have h0Wraw : (0 : ℤ) ∈ W_raw := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Int.cast_zero]; exact Finset.mem_image.mpr ⟨0, h0TK, mul_zero _⟩
  have hWraw_ne : W_raw.Nonempty := ⟨0, h0Wraw⟩
  set w_min : ℤ := W_raw.min' hWraw_ne
  set w_max : ℤ := W_raw.max' hWraw_ne
  have hwmin_mem : w_min ∈ W_raw := Finset.min'_mem W_raw hWraw_ne
  have hwmax_mem : w_max ∈ W_raw := Finset.max'_mem W_raw hWraw_ne
  have hwmin_le0 : w_min ≤ 0 := Finset.min'_le W_raw 0 h0Wraw
  have h0_le_wmax : 0 ≤ w_max := Finset.le_max' W_raw 0 h0Wraw
  have hWraw_bound : ∀ w ∈ W_raw, w_min ≤ w ∧ w ≤ w_max := fun w hw =>
    ⟨Finset.min'_le W_raw w hw, Finset.le_max' W_raw w hw⟩
  have hwidth_small : 100 * (w_max - w_min) < (m : ℤ) := by
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hwmin_mem).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hwmax_mem).1
    have hLnat : (L.toNat : ℤ) = L := Int.toNat_of_nonneg (by omega)
    omega
  have hu_inj : Function.Injective (fun z : ZMod m => (↑(u_d⁻¹) : ZMod m) * z) := fun a b h => by
    have := congrArg (fun t => (u_d : ZMod m) * t) h
    simpa [← mul_assoc] using this
  have hWraw_card : W_raw.card = TK.card := by
    have h1 := Finset.card_image_of_injOn
      (hcast_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset (fun w : ℤ => (w : ZMod m) ∈ T1) _)))
    rw [hWraw_img] at h1
    rw [← h1, Finset.card_image_of_injective TK hu_inj]
  have hWraw_add_card : (W_raw + W_raw).card = (TK + TK).card := by
    have himg2 : (W_raw + W_raw).image (Int.cast : ℤ → ZMod m) = T1 + T1 := by
      have : (W_raw + W_raw).image (Int.castAddHom (ZMod m)) =
          W_raw.image (Int.castAddHom (ZMod m)) + W_raw.image (Int.castAddHom (ZMod m)) :=
        Finset.image_add (Int.castAddHom (ZMod m))
      simpa [hWraw_img] using this
    have hinj2 : Set.InjOn (Int.cast : ℤ → ZMod m) ((W_raw + W_raw : Finset ℤ) : Set ℤ) := by
      intro a ha b hb hcast
      rcases Finset.mem_add.mp ha with ⟨a1, ha1, a2, ha2, rfl⟩
      rcases Finset.mem_add.mp hb with ⟨b1, hb1, b2, hb2, rfl⟩
      have ha1' := hWraw_bound a1 ha1; have ha2' := hWraw_bound a2 ha2
      have hb1' := hWraw_bound b1 hb1; have hb2' := hWraw_bound b2 hb2
      have hdvd : (m : ℤ) ∣ ((a1 + a2) - (b1 + b2)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
        exact sub_eq_zero.mpr hcast
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have : q ≤ -1 := by omega
          nlinarith only [this, hq, ha1'.1, ha1'.2, ha2'.1, ha2'.2, hb1'.1, hb1'.2, hb2'.1, hb2'.2, hwidth_small]
        · have : 1 ≤ q := by omega
          nlinarith only [this, hq, ha1'.1, ha1'.2, ha2'.1, ha2'.2, hb1'.1, hb1'.2, hb2'.1, hb2'.2, hwidth_small]
      subst hq0; omega
    have hT1_add : T1 + T1 = (TK + TK).image (fun z => (↑(u_d⁻¹) : ZMod m) * z) := by
      ext x; simp only [T1, Finset.mem_add, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, by ring⟩
    rw [← Finset.card_image_of_injOn hinj2, himg2, hT1_add, Finset.card_image_of_injective _ hu_inj]
  exact ⟨u_d, W_raw, w_min, w_max, hwmin_le0, h0_le_wmax, hwidth_small, hwmin_mem, hwmax_mem,
    hWraw_bound, hWraw_img, hWraw_card, hWraw_add_card⟩

private lemma rank_one_endgame {ε : ℝ}
    {m u' r : ℕ} [NeZero m]
    {BK TK TK' : Finset (ZMod m)} {aK ξ0 x_min : ZMod m}
    (hu' : 1 ≤ u') (hm1 : 1 ≤ m)
    (h0BK : (0 : ZMod m) ∈ BK) (hTK_def : TK = sumsetPow BK u')
    (hcoverK : ∀ z : ZMod m, ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ z ∈ (sumsetPow BK j).image (· + j • aK))
    (hgenK : ∃ mg : ℕ, 1 ≤ mg ∧ sumsetPow BK mg = Finset.univ)
    (hTK_ge : 200000 ≤ TK.card) (hTK_small : 1000 * TK.card < m)
    (h2TK_2001 : 1000 * (TK + TK).card < 2001 * TK.card)
    (h2TK_eps : ((TK + TK).card : ℝ) < (2 + ε / 100) * (TK.card : ℝ))
    (hTK'_sub : TK' ⊆ TK) (hTK'_card : 706 * TK.card < 1000 * TK'.card)
    (hx_min : x_min ∈ TK') (hrect : ∀ x ∈ TK', 2 * (ξ0 * (x - x_min)).val < m)
    (hinj_ξ : Set.InjOn (fun x => ξ0 * x) (TK' : Set (ZMod m))) :
    ∃ c' : ℕ, 1 ≤ c' ∧ 3 * m ≤ c' * (r + 2) ^ 2 ∧
      ((u' * c' : ℕ) : ℝ) < (1 + ε / 100) * (TK.card : ℝ) := by
  classical
  rcases rank_one_lift_progression hu' h0BK hTK_def hgenK hTK_ge hTK_small h2TK_2001
    hTK'_sub hTK'_card hx_min hrect hinj_ξ with
    ⟨u_d, W_raw, w_min, w_max, hwmin_le0, h0_le_wmax, hwidth_small, hwmin_mem, hwmax_mem,
      hWraw_bound, hWraw_img, hWraw_card, hWraw_add_card⟩
  let mulInv : ZMod m →+ ZMod m := AddMonoidHom.mulLeft (↑(u_d⁻¹) : ZMod m)
  let B1 : Finset (ZMod m) := BK.image mulInv
  let T1 : Finset (ZMod m) := TK.image mulInv
  have hT1_eq : T1 = sumsetPow B1 u' := by dsimp only [T1, B1]; rw [hTK_def, sumsetPow_image]
  have h0B1 : (0 : ZMod m) ∈ B1 := Finset.mem_image.mpr ⟨0, h0BK, map_zero mulInv⟩
  have hB1_sub_T1 : B1 ⊆ T1 := fun x hx => by
    rw [hT1_eq]; exact sumsetPow_mono_of_zero_mem h0B1 hu' (by rwa [sumsetPow_one])
  let B_int : Finset ℤ := W_raw.filter (fun w => (w : ZMod m) ∈ B1)
  have hBint_img : B_int.image (Int.cast : ℤ → ZMod m) = B1 := by
    ext x; simp only [B_int, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨w, ⟨_, hw⟩, rfl⟩; exact hw
    · intro hxB1
      have hxT1 : x ∈ W_raw.image (Int.cast : ℤ → ZMod m) := hWraw_img.symm ▸ hB1_sub_T1 hxB1
      rcases Finset.mem_image.mp hxT1 with ⟨w, hwW, rfl⟩
      exact ⟨w, ⟨hwW, hxB1⟩, rfl⟩
  have h0Bint : (0 : ℤ) ∈ B_int := by
    have h0T1 : (0 : ZMod m) ∈ W_raw.image (Int.cast : ℤ → ZMod m) := hWraw_img.symm ▸ hB1_sub_T1 h0B1
    rcases Finset.mem_image.mp h0T1 with ⟨w, hwW, hw0⟩
    have hbw := hWraw_bound w hwW
    have hdvd : (m : ℤ) ∣ w := (ZMod.intCast_zmod_eq_zero_iff_dvd w m).mp hw0
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : q ≤ -1 := by omega
        nlinarith only [this, hq, hbw.1, hbw.2, hwmin_le0, h0_le_wmax, hwidth_small]
      · have : 1 ≤ q := by omega
        nlinarith only [this, hq, hbw.1, hbw.2, hwmin_le0, h0_le_wmax, hwidth_small]
    subst hq0
    have hw_zero : w = 0 := by omega
    subst hw_zero
    exact Finset.mem_filter.mpr ⟨hwW, by rw [Int.cast_zero]; exact h0B1⟩
  -- Key induction: sumsetPow B_int j ⊆ W_raw for all j ≤ u'!
  have hpow_sub : ∀ j ≤ u', sumsetPow B_int j ⊆ W_raw := by
    intro j
    induction j with
    | zero =>
      intro _ w hw
      rw [Finset.mem_singleton.mp hw]
      exact (Finset.mem_filter.mp h0Bint).1
    | succ j ih =>
      intro hju w hw
      rcases Finset.mem_add.mp hw with ⟨x, hx, b, hb, rfl⟩
      have hxW : x ∈ W_raw := ih (by omega) hx
      have hbW : b ∈ W_raw := (Finset.mem_filter.mp hb).1
      have hxb_cast : ((x + b : ℤ) : ZMod m) ∈ T1 := by
        rw [hT1_eq]
        have hpow_j : (sumsetPow B_int j).image (Int.cast : ℤ → ZMod m) = sumsetPow B1 j := by
          simpa [hBint_img] using sumsetPow_image (Int.castAddHom (ZMod m)) B_int j
        have hmem_j1 : ((x + b : ℤ) : ZMod m) ∈ sumsetPow B1 (j + 1) := by
          rw [sumsetPow_succ, ← hpow_j, ← hBint_img]
          exact Finset.mem_add.mpr ⟨(x : ZMod m), Finset.mem_image_of_mem _ hx,
            (b : ZMod m), Finset.mem_image_of_mem _ hb, (Int.cast_add x b).symm⟩
        exact sumsetPow_mono_of_zero_mem h0B1 hju hmem_j1
      have hT1_def : T1 = TK.image (fun z => (↑(u_d⁻¹) : ZMod m) * z) := rfl
      rw [hT1_def, ← hWraw_img] at hxb_cast
      rcases Finset.mem_image.mp hxb_cast with ⟨y, hyW, hy_eq⟩
      have hbx := hWraw_bound x hxW; have hbb := hWraw_bound b hbW; have hby := hWraw_bound y hyW
      have hdvd : (m : ℤ) ∣ ((x + b) - y) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]; exact sub_eq_zero.mpr hy_eq.symm
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have : q ≤ -1 := by omega
          nlinarith only [this, hq, hbx.1, hbx.2, hbb.1, hbb.2, hby.1, hby.2, hwmin_le0, h0_le_wmax, hwidth_small]
        · have : 1 ≤ q := by omega
          nlinarith only [this, hq, hbx.1, hbx.2, hbb.1, hbb.2, hby.1, hby.2, hwmin_le0, h0_le_wmax, hwidth_small]
      subst hq0
      have : x + b = y := by omega
      rwa [this]
  have hpow_eq : sumsetPow B_int u' = W_raw := by
    apply Finset.eq_of_subset_of_card_le (hpow_sub u' le_rfl)
    have himg : (sumsetPow B_int u').image (Int.cast : ℤ → ZMod m) = T1 := by
      have h1 := sumsetPow_image (Int.castAddHom (ZMod m)) B_int u'
      simpa [hBint_img, hT1_eq] using h1
    have hcard_T1 : T1.card = W_raw.card := by
      rw [hWraw_card]
      exact Finset.card_image_of_injective TK (fun a b h => by
        have := congrArg (fun t => (u_d : ZMod m) * t) h
        simpa [mulInv, ← mul_assoc] using this)
    rw [← hcard_T1, ← himg]
    exact Finset.card_image_le
  -- Extreme values of B_int and exact width w_max - w_min = u' * (b_max - b_min)
  have hBint_ne : B_int.Nonempty := ⟨0, h0Bint⟩
  set b_min : ℤ := B_int.min' hBint_ne
  set b_max : ℤ := B_int.max' hBint_ne
  have hbmin_mem : b_min ∈ B_int := Finset.min'_mem B_int hBint_ne
  have hbmax_mem : b_max ∈ B_int := Finset.max'_mem B_int hBint_ne
  have hBint_bound : ∀ b ∈ B_int, b_min ≤ b ∧ b ≤ b_max := fun b hb =>
    ⟨Finset.min'_le B_int b hb, Finset.le_max' B_int b hb⟩
  have hpow_bounds : ∀ j : ℕ, ∀ w ∈ sumsetPow B_int j, (j : ℤ) * b_min ≤ w ∧ w ≤ (j : ℤ) * b_max := by
    intro j; induction j with
    | zero => intro w hw; rw [Finset.mem_singleton.mp hw]; simp
    | succ j ih =>
      intro w hw
      rcases Finset.mem_add.mp hw with ⟨x, hx, b, hb, rfl⟩
      have hx' := ih x hx; have hb' := hBint_bound b hb
      push_cast; constructor <;> linarith
  have hpow_extremes : ∀ j : ℕ, (j : ℤ) * b_min ∈ sumsetPow B_int j ∧ (j : ℤ) * b_max ∈ sumsetPow B_int j := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      push_cast
      exact ⟨Finset.mem_add.mpr ⟨_, ih.1, b_min, hbmin_mem, by ring⟩,
        Finset.mem_add.mpr ⟨_, ih.2, b_max, hbmax_mem, by ring⟩⟩
  have hwmin_eq : w_min = (u' : ℤ) * b_min := by
    have h1 := (hpow_bounds u' w_min (hpow_eq.symm ▸ hwmin_mem)).1
    have h2 := (hWraw_bound _ (hpow_eq ▸ (hpow_extremes u').1)).1
    omega
  have hwmax_eq : w_max = (u' : ℤ) * b_max := by
    have h1 := (hpow_bounds u' w_max (hpow_eq.symm ▸ hwmax_mem)).2
    have h2 := (hWraw_bound _ (hpow_eq ▸ (hpow_extremes u').2)).2
    omega
  -- Shift W_raw to W ⊆ [0, D] and divide by g = W.gcd natAbs
  let W : Finset ℤ := W_raw.image (· - w_min)
  have h0W : (0 : ℤ) ∈ W := Finset.mem_image.mpr ⟨w_min, hwmin_mem, sub_self w_min⟩
  have hW_nn : ∀ w ∈ W, 0 ≤ w := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩; have := hWraw_bound x hx; omega
  have hW_card : W.card = TK.card := by
    rw [Finset.card_image_of_injective _ (fun a b h => sub_left_inj.mp h), hWraw_card]
  have hW_add_card : (W + W).card = (TK + TK).card := by
    have heq : W + W = (W_raw + W_raw).image (· - (w_min + w_min)) := by
      ext z; simp only [W, Finset.mem_add, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩; exact ⟨a - w_min, ⟨a, ha, rfl⟩, b - w_min, ⟨b, hb, rfl⟩, by abel⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h => sub_left_inj.mp h), hWraw_add_card]
  rcases finset_int_div_gcd h0W hW_nn (by omega) with
    ⟨hg_pos, hg_dvd, h0W', hW'card, hW'nn, hW'gcd, hW'add_card⟩
  set g : ℕ := W.gcd (fun y => y.natAbs)
  set W' : Finset ℤ := W.image (fun y => y / (g : ℤ))
  -- Show (g : ℤ) divides every b - b_min for b ∈ B_int, hence divides every b ∈ B_int, hence IsUnit (g : ZMod m)!
  have hBshift_sub_W : ∀ b ∈ B_int, b - b_min ∈ W := by
    intro b hb
    have hmem : b + ((u' - 1 : ℕ) : ℤ) * b_min ∈ sumsetPow B_int u' := by
      have hpow_sp : sumsetPow B_int u' = sumsetPow B_int (u' - 1) + B_int := by
        conv_lhs => rw [show u' = (u' - 1) + 1 by omega]
        rw [sumsetPow_succ]
      rw [hpow_sp]
      exact Finset.mem_add.mpr ⟨_, (hpow_extremes (u' - 1)).1, b, hb, add_comm _ _⟩
    refine Finset.mem_image.mpr ⟨b + ((u' - 1 : ℕ) : ℤ) * b_min, hpow_eq ▸ hmem, ?_⟩
    rw [hwmin_eq]
    have hsub1 : ((u' - 1 : ℕ) : ℤ) = (u' : ℤ) - 1 := by omega
    rw [hsub1]; ring
  have hg_dvd_Bint : ∀ b ∈ B_int, (g : ℤ) ∣ b := by
    have h0s : (g : ℤ) ∣ (0 - b_min) := hg_dvd _ (hBshift_sub_W 0 h0Bint)
    rw [zero_sub] at h0s
    have hbmin_dvd : (g : ℤ) ∣ b_min := dvd_neg.mp h0s
    intro b hb
    have h1 := hg_dvd _ (hBshift_sub_W b hb)
    have : b = (b - b_min) + b_min := by ring
    rw [this]; exact dvd_add h1 hbmin_dvd
  have hg_unit : IsUnit (g : ZMod m) := by
    have hall_pow : ∀ n : ℕ, ∀ x ∈ sumsetPow B1 n, ∃ z : ZMod m, x = (g : ZMod m) * z := by
      intro n; induction n with
      | zero => intro x hx; exact ⟨0, by rw [Finset.mem_singleton.mp hx, mul_zero]⟩
      | succ n ih =>
        intro x hx
        rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
        rcases ih a ha with ⟨za, rfl⟩
        rw [← hBint_img] at hb
        rcases Finset.mem_image.mp hb with ⟨bi, hbi, rfl⟩
        rcases hg_dvd_Bint bi hbi with ⟨t, ht⟩
        exact ⟨za + (t : ZMod m), by rw [ht, Int.cast_mul, Int.cast_natCast]; ring⟩
    rcases hgenK with ⟨mg, _, hmg⟩
    have h1_mem : (1 : ZMod m) ∈ sumsetPow B1 mg := by
      rw [show B1 = BK.image mulInv from rfl, ← sumsetPow_image, hmg]
      exact Finset.mem_image.mpr ⟨(u_d : ZMod m), Finset.mem_univ _, by
        change (↑(u_d⁻¹) : ZMod m) * (u_d : ZMod m) = 1; exact Units.inv_mul u_d⟩
    rcases hall_pow mg 1 h1_mem with ⟨z, hz⟩
    exact ⟨⟨(g : ZMod m), z, hz.symm, by rw [mul_comm]; exact hz.symm⟩, rfl⟩
  rcases hg_unit with ⟨u_g, hug_eq⟩
  -- Define c' := ((b_max - b_min) / g).toNat, D' := (w_max - w_min) / g = u' * c'
  have hg_dvd_span : (g : ℤ) ∣ (b_max - b_min) := hg_dvd _ (hBshift_sub_W b_max hbmax_mem)
  have hspan_pos : 1 ≤ b_max - b_min := by
    by_contra hle0
    have heq : b_max = b_min := by have := hBint_bound b_max hbmax_mem; omega
    have hw_eq : w_max = w_min := by rw [hwmax_eq, hwmin_eq, heq]
    have hsub : W_raw ⊆ {w_min} := fun w hw => by
      have := hWraw_bound w hw; exact Finset.mem_singleton.mpr (by omega)
    have hc := Finset.card_le_card hsub
    simp at hc; omega
  set cZ : ℤ := (b_max - b_min) / (g : ℤ)
  have hcZ_mul : (g : ℤ) * cZ = b_max - b_min := Int.mul_ediv_cancel' hg_dvd_span
  have hcZ_pos : 1 ≤ cZ := by nlinarith only [hcZ_mul, hspan_pos, hg_pos]
  set c' : ℕ := cZ.toNat
  have hc'_eq : (c' : ℤ) = cZ := Int.toNat_of_nonneg (by omega)
  have hc'_pos : 1 ≤ c' := by omega
  set D' : ℤ := (w_max - w_min) / (g : ℤ)
  have hD'_eq : D' = ((u' * c' : ℕ) : ℤ) := by
    have h1 : (g : ℤ) * D' = (g : ℤ) * ((u' * c' : ℕ) : ℤ) := by
      have hd := hg_dvd (w_max - w_min) (Finset.mem_image_of_mem _ hwmax_mem)
      rw [Int.mul_ediv_cancel' hd, hwmax_eq, hwmin_eq]
      push_cast; rw [hc'_eq]; linear_combination -(u' : ℤ) * hcZ_mul
    exact mul_left_cancel₀ (by omega : (g : ℤ) ≠ 0) h1
  have hD'_mem : D' ∈ W' := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hwmax_mem)
  have hW'_bound : ∀ y ∈ W', 0 ≤ y ∧ y ≤ D' := by
    intro y hy
    refine ⟨hW'nn y hy, ?_⟩
    rcases Finset.mem_image.mp hy with ⟨w, hwW, rfl⟩
    rcases Finset.mem_image.mp hwW with ⟨x, hxRaw, rfl⟩
    have hbx := hWraw_bound x hxRaw
    exact Int.ediv_le_ediv (by omega) (by omega)
  -- Apply Freiman 3k - 4 in ℤ to W'
  have hD'_pos : (1 : ℤ) ≤ D' := by
    rw [hD'_eq]; exact_mod_cast (Nat.mul_pos hu' hc'_pos)
  have hfreiman_W' := freiman_int_of_lt_289 (L := D') hD'_pos
    h0W' hD'_mem hW'_bound hW'gcd (by omega) (by rw [hW'add_card, hW_add_card, hW'card, hW_card]; omega)
  have hu'c'_lt : ((u' * c' : ℕ) : ℝ) < (1 + ε / 100) * (TK.card : ℝ) := by
    have hD'nat : D'.toNat = u' * c' := by rw [hD'_eq, Int.toNat_natCast]
    rw [hD'nat, hW'card, hW_card, hW'add_card, hW_add_card] at hfreiman_W'
    have h1 : (TK.card : ℝ) + ((u' * c' : ℕ) : ℝ) ≤ ((TK + TK).card : ℝ) := by exact_mod_cast hfreiman_W'
    linarith
  -- Apply 2D Lattice Triangle Covering Theorem in ZMod m!
  let a_cov : ZMod m := (↑(u_g⁻¹) : ZMod m) * (mulInv aK + (b_min : ZMod m))
  have hcov_lat : ∀ z : ZMod m, ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧
      ∃ t : ℕ, t ≤ c' * j ∧ z = j • a_cov + (t : ZMod m) := by
    intro z
    rcases hcoverK ((u_d : ZMod m) * ((u_g : ZMod m) * z)) with ⟨j, hj1, hjr, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
    have hxB1 : mulInv x ∈ sumsetPow B1 j := by
      rw [show B1 = BK.image mulInv from rfl, ← sumsetPow_image]
      exact Finset.mem_image_of_mem mulInv hx
    have hpow_img : (sumsetPow B_int j).image (Int.cast : ℤ → ZMod m) = sumsetPow B1 j := by
      have h1 := sumsetPow_image (Int.castAddHom (ZMod m)) B_int j
      simpa [hBint_img] using h1
    rw [← hpow_img] at hxB1
    rcases Finset.mem_image.mp hxB1 with ⟨t_raw, ht_raw, ht_cast⟩
    have ht_bnds := hpow_bounds j t_raw ht_raw
    have ht_dvd : (g : ℤ) ∣ (t_raw - (j : ℤ) * b_min) := by
      have hd_raw : ∀ n : ℕ, ∀ w ∈ sumsetPow B_int n, (g : ℤ) ∣ w := by
        intro n; induction n with
        | zero => intro w hw; rw [Finset.mem_singleton.mp hw]; exact dvd_zero _
        | succ n ih =>
          intro w hw
          rcases Finset.mem_add.mp hw with ⟨a, ha, b, hb, rfl⟩
          exact dvd_add (ih a ha) (hg_dvd_Bint b hb)
      have h0s : (g : ℤ) ∣ (0 - b_min) := hg_dvd _ (hBshift_sub_W 0 h0Bint)
      rw [zero_sub] at h0s
      exact dvd_sub (hd_raw j t_raw ht_raw) (dvd_mul_of_dvd_right (dvd_neg.mp h0s) _)
    set tZ : ℤ := (t_raw - (j : ℤ) * b_min) / (g : ℤ)
    have htZ_mul : (g : ℤ) * tZ = t_raw - (j : ℤ) * b_min := Int.mul_ediv_cancel' ht_dvd
    have htZ_nn : 0 ≤ tZ := Int.ediv_nonneg (by omega) (by omega)
    have htZ_le : tZ ≤ (c' : ℤ) * (j : ℤ) := by
      have h1 : (g : ℤ) * tZ ≤ (g : ℤ) * ((c' : ℤ) * (j : ℤ)) := by
        rw [htZ_mul, hc'_eq]
        have h2 : (g : ℤ) * (cZ * (j : ℤ)) = (j : ℤ) * (b_max - b_min) := by
          linear_combination (j : ℤ) * hcZ_mul
        rw [h2]; linarith
      nlinarith only [h1, hg_pos]
    set t : ℕ := tZ.toNat
    have ht_eq : (t : ℤ) = tZ := Int.toNat_of_nonneg htZ_nn
    have ht_le : t ≤ c' * j := by exact_mod_cast (ht_eq.symm ▸ htZ_le)
    refine ⟨j, hj1, hjr, t, ht_le, ?_⟩
    have hmul_u_d : (u_g : ZMod m) * z = mulInv x + j • mulInv aK := by
      have h1 := congrArg mulInv hxeq
      rw [map_add, map_nsmul] at h1
      have h2 : mulInv ((u_d : ZMod m) * ((u_g : ZMod m) * z)) = (u_g : ZMod m) * z := by
        change (↑(u_d⁻¹) : ZMod m) * ((u_d : ZMod m) * ((u_g : ZMod m) * z)) = (u_g : ZMod m) * z
        rw [← mul_assoc, Units.inv_mul, one_mul]
      rw [h2] at h1; exact h1.symm
    have ht_mod : (u_g : ZMod m) * (t : ZMod m) = (t_raw : ZMod m) - j • (b_min : ZMod m) := by
      rw [hug_eq]
      have h1 : (((g : ℤ) * (t : ℤ) : ℤ) : ZMod m) = ((t_raw - (j : ℤ) * b_min : ℤ) : ZMod m) := by
        rw [ht_eq, htZ_mul]
      push_cast at h1
      simpa [nsmul_eq_mul] using h1
    have hmul_u_g : (u_g : ZMod m) * z = (u_g : ZMod m) * (j • a_cov + (t : ZMod m)) := by
      rw [hmul_u_d, ← ht_cast, mul_add, ht_mod]
      dsimp only [a_cov]
      rw [nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
      have hinv : (u_g : ZMod m) * (↑(u_g⁻¹) : ZMod m) = 1 := Units.mul_inv u_g
      calc (t_raw : ZMod m) + (j : ZMod m) * mulInv aK
          = (j : ZMod m) * ((u_g : ZMod m) * (↑(u_g⁻¹) : ZMod m)) * (mulInv aK + (b_min : ZMod m)) +
              ((t_raw : ZMod m) - (j : ZMod m) * (b_min : ZMod m)) := by rw [hinv]; ring
        _ = (u_g : ZMod m) * ((j : ZMod m) * ((↑(u_g⁻¹) : ZMod m) * (mulInv aK + (b_min : ZMod m)))) +
              ((t_raw : ZMod m) - (j : ZMod m) * (b_min : ZMod m)) := by ring
    have hfinal := congrArg (fun w => (↑(u_g⁻¹) : ZMod m) * w) hmul_u_g
    simpa [← mul_assoc] using hfinal
  have hlat := lattice_triangle_covering hm1 hc'_pos a_cov hcov_lat
  exact ⟨c', hc'_pos, hlat, hu'c'_lt⟩

private lemma cyclic_exactOrder_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ∃ R0 : ℕ, ∀ {r Q k : ℕ} [NeZero Q] {B : Finset (ZMod Q)} {a0 : ZMod Q},
      R0 ≤ r → (0 : ZMod Q) ∈ B →
      (∀ z : ZMod Q, ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ z ∈ (sumsetPow B j).image (· + j • a0)) →
      (∃ mg : ℕ, 1 ≤ mg ∧ sumsetPow B mg = Finset.univ) →
      sumsetPow B k ≠ Finset.univ →
      (k : ℝ) < (1 / 3 + ε) * (r : ℝ) ^ 2 := by
  rcases cyclic_geometric_high_power hε0 with ⟨R0, hR0_1000, hR0_M1, hgeom⟩
  set M1 : ℕ := max 10000 (Nat.ceil (1000 / ε) + 100)
  set L0 : ℕ := 6 * M1 + 4
  refine ⟨R0, fun {r Q k} _ {B a0} hr h0B hcover hgen hnot_univ => ?_⟩
  by_contra hge; push Not at hge
  rcases cyclic_stabilizer_quotient h0B hcover hgen hnot_univ with
    ⟨q, hq_nz, B', a0', hq2, h0B', hcover', hgen', hnot_univ', hstab_all⟩
  rcases hgeom hr h0B' hcover' with ⟨u, hu_lo, hu_hi, hdbl_u⟩
  rcases cyclic_maximal_subgroup_reduction hε0 hε1 (by omega) (by omega) hq2 h0B' hcover' hgen'
    hnot_univ' hstab_all hge hu_lo hu_hi hdbl_u with
    ⟨m, hm_nz, K, BK, aK, hmK_eq, hm_gt, h0BK, hcoverK, hgenK, hTK_ge, hTK_small,
      h2TK_2001, h2TK_eps, hshift_TK, hno_coset, hV_lo⟩
  set u' : ℕ := M1 * u
  set TK : Finset (ZMod m) := sumsetPow BK u'
  rcases zmod_fourier_parseval_rectify (sumsetPow_nonempty ⟨0, h0BK⟩ u') hTK_small h2TK_2001 with
    ⟨ξ0, TK', x_min, hξ0, hfour, hTK'_sub, hTK'_card, hx_min, hrect⟩
  have hinj_ξ := layer_cake_fiber_eq_one hgenK h2TK_2001 hshift_TK hno_coset hξ0 hfour
    hTK'_sub hTK'_card hx_min hrect
  have hu'_pos : 1 ≤ u' := by
    have hM1_ge : 10000 ≤ M1 := le_max_left _ _
    have hu_pos : 1 ≤ u := by omega
    dsimp only [u']
    exact Nat.mul_pos (by omega) hu_pos
  rcases rank_one_endgame hu'_pos (by omega) h0BK rfl hcoverK hgenK hTK_ge hTK_small
    h2TK_2001 h2TK_eps hTK'_sub hTK'_card hx_min hrect hinj_ξ with ⟨c', hc'_pos, h3m_le, hu'c'_lt⟩
  -- Kneser on V := sumsetPow B' u' cancels |K| and contradicts hge!
  set V : Finset (ZMod q) := sumsetPow B' u'
  have hu'_lt_L0u : u' < L0 * u := by
    have hu_pos : 1 ≤ u := by omega
    have hM1L0 : M1 < L0 := by omega
    exact Nat.mul_lt_mul_of_pos_right hM1L0 hu_pos
  have hu'_hi : (u' : ℝ) < (ε / 100000) * (r : ℝ) ^ 2 := by
    have : (u' : ℝ) < ((L0 * u : ℕ) : ℝ) := by exact_mod_cast hu'_lt_L0u
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hu'_lt_k : u' < k := by
    have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := sq_pos_of_pos hr_pos
    have : (u' : ℝ) < (k : ℝ) := by nlinarith only [hu'_hi, hge, hε0, hε1, hr2_pos]
    exact_mod_cast this
  let n : ℕ := k / u'
  have hn_pos : 1 ≤ n := Nat.div_pos (by omega) hu'_pos
  have hnu'_le : u' * n ≤ k := by rw [mul_comm]; exact Nat.div_mul_le_self k u'
  have hk_lt_nu' : k < (n + 1) * u' := by
    have h1 := Nat.lt_div_mul_add (a := k) (b := u') (by omega)
    dsimp only [n]; linarith
  have hVn_lt_q : (sumsetPow V n).card < q := by
    rw [sumsetPow_mul]
    have hsub : sumsetPow B' (u' * n) ⊆ sumsetPow B' k := sumsetPow_mono_of_zero_mem h0B' hnu'_le
    have hne : sumsetPow B' (u' * n) ≠ Finset.univ := fun heq =>
      hnot_univ' (Finset.eq_univ_iff_forall.mpr fun x => hsub (heq ▸ Finset.mem_univ x))
    exact (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)).trans_eq (ZMod.card q)
  have hkn := kneser_sumsetPow_trivial_stab (S := V) ⟨0, zero_mem_sumsetPow h0B' u'⟩ hn_pos
    (by rw [sumsetPow_mul]; exact hstab_all (u' * n) (by nlinarith only [hu'_pos, hn_pos]) hnu'_le)
  have hmul_lt : n * (V.card - 1) < m * (subFin K).card := by
    rw [hmK_eq, Nat.mul_sub_left_distrib, mul_one]; omega
  have hV_ge2 : 1 ≤ V.card := Finset.card_pos.mpr ⟨0, zero_mem_sumsetPow h0B' u'⟩
  have hmul_ltR : (n : ℝ) * ((V.card : ℝ) - 1) < (m : ℝ) * ((subFin K).card : ℝ) := by
    have h1 : ((n * (V.card - 1) : ℕ) : ℝ) < ((m * (subFin K).card : ℕ) : ℝ) := by exact_mod_cast hmul_lt
    rw [Nat.cast_mul, Nat.cast_sub hV_ge2, Nat.cast_mul] at h1
    simpa using h1
  have hKposR : (0 : ℝ) < ((subFin K).card : ℝ) := by exact_mod_cast card_subFin_pos K
  have hTKposR : (200000 : ℝ) ≤ (TK.card : ℝ) := by exact_mod_cast hTK_ge
  have hV_m1 : (1 - ε / 50) * (TK.card : ℝ) * ((subFin K).card : ℝ) < (V.card : ℝ) - 1 := by
    have h1 : (1 - ε / 100) * ((TK.card : ℝ) * ((subFin K).card : ℝ)) < (V.card : ℝ) := by
      simpa [Nat.cast_mul] using hV_lo
    have h2 : (1 : ℝ) ≤ (ε / 100) * ((TK.card : ℝ) * ((subFin K).card : ℝ)) := by
      have hM1_eps : (1000 / ε : ℝ) < (M1 : ℝ) := by
        have ha : 1000 / ε ≤ (Nat.ceil (1000 / ε) : ℝ) := Nat.le_ceil _
        have hb : (Nat.ceil (1000 / ε) : ℝ) + 100 ≤ (M1 : ℝ) := by exact_mod_cast le_max_right 10000 _
        linarith
      have h1000 : 1000 < (M1 : ℝ) * ε := (div_lt_iff₀ hε0).mp hM1_eps
      have hM1_le_TK : (M1 : ℝ) ≤ (TK.card : ℝ) := by
        have hc'1 : (1 : ℝ) ≤ (c' : ℝ) := by exact_mod_cast hc'_pos
        have h2M1u : 2 * (M1 : ℝ) ≤ (u' : ℝ) := by
          have hu2 : 2 ≤ u := by omega
          have h1 : 2 * M1 ≤ M1 * u := by rw [mul_comm]; exact Nat.mul_le_mul_left M1 hu2
          exact_mod_cast h1
        have h1pe : (u' : ℝ) * (c' : ℝ) < (1 + ε / 100) * (TK.card : ℝ) := by
          simpa [Nat.cast_mul] using hu'c'_lt
        have hM1nn : (0 : ℝ) ≤ (M1 : ℝ) := by positivity
        nlinarith only [hc'1, h2M1u, h1pe, hε0, hε1, hM1nn]
      have hK1 : (1 : ℝ) ≤ ((subFin K).card : ℝ) := by exact_mod_cast card_subFin_pos K
      have hA : (10 : ℝ) < (ε / 100) * (TK.card : ℝ) := by nlinarith only [h1000, hM1_le_TK, hε0]
      nlinarith only [hA, hK1]
    nlinarith only [h1, h2]
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hc'_posR : (0 : ℝ) < (c' : ℝ) := by exact_mod_cast hc'_pos
  have hnu'_bound : (n : ℝ) * (1 - ε / 50) * (TK.card : ℝ) < (m : ℝ) := by
    have h1 : (n : ℝ) * ((1 - ε / 50) * (TK.card : ℝ) * ((subFin K).card : ℝ)) <
        (m : ℝ) * ((subFin K).card : ℝ) := by
      have := mul_lt_mul_of_pos_left hV_m1 hn_posR
      linarith
    have h2 : ((n : ℝ) * (1 - ε / 50) * (TK.card : ℝ)) * ((subFin K).card : ℝ) <
        (m : ℝ) * ((subFin K).card : ℝ) := by linarith
    exact lt_of_mul_lt_mul_right h2 hKposR.le
  have h3mR : (3 : ℝ) * (m : ℝ) ≤ (c' : ℝ) * ((r : ℝ) + 2) ^ 2 := by exact_mod_cast h3m_le
  have hu'c'_ltR : (u' : ℝ) * (c' : ℝ) < (1 + ε / 100) * (TK.card : ℝ) := by
    simpa [Nat.cast_mul] using hu'c'_lt
  have hnu'_lt : 3 * (1 - ε / 50) * ((n : ℝ) * (u' : ℝ)) < (1 + ε / 100) * ((r : ℝ) + 2) ^ 2 := by
    have h1 : 3 * (1 - ε / 50) * ((n : ℝ) * ((u' : ℝ) * (c' : ℝ))) <
        3 * (1 - ε / 50) * ((n : ℝ) * ((1 + ε / 100) * (TK.card : ℝ))) := by
      have hpos : (0 : ℝ) < 3 * (1 - ε / 50) * (n : ℝ) := by
        have : 0 < 1 - ε / 50 := by linarith
        positivity
      nlinarith only [hu'c'_ltR, hpos]
    have h2 : 3 * (1 - ε / 50) * ((n : ℝ) * ((1 + ε / 100) * (TK.card : ℝ))) <
        3 * (1 + ε / 100) * (m : ℝ) := by
      have hpos : (0 : ℝ) < 3 * (1 + ε / 100) := by linarith
      nlinarith only [hnu'_bound, hpos]
    have h3 : 3 * (1 + ε / 100) * (m : ℝ) ≤ (1 + ε / 100) * ((c' : ℝ) * ((r : ℝ) + 2) ^ 2) := by
      have hpos : (0 : ℝ) < 1 + ε / 100 := by linarith
      nlinarith only [h3mR, hpos]
    have h4 : (3 * (1 - ε / 50) * ((n : ℝ) * (u' : ℝ))) * (c' : ℝ) <
        ((1 + ε / 100) * ((r : ℝ) + 2) ^ 2) * (c' : ℝ) := by linarith
    exact lt_of_mul_lt_mul_right h4 hc'_posR.le
  have hr_gt_eps : (1000 / ε : ℝ) < (r : ℝ) := by
    have h1 : 1000 / ε ≤ (Nat.ceil (1000 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1000 / ε) : ℝ) + 100 ≤ (M1 : ℝ) := by exact_mod_cast le_max_right 10000 _
    have h3 : (M1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show M1 ≤ r by omega)
    linarith
  have hr_eps_prod : 1000 < (r : ℝ) * ε := (div_lt_iff₀ hε0).mp hr_gt_eps
  have hr2_bound : ((r : ℝ) + 2) ^ 2 < (1 + ε / 200) * (r : ℝ) ^ 2 := by
    have hr1000 : (1000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1000 ≤ r by omega)
    nlinarith only [hr_eps_prod, hr1000, hε0]
  have hk_lt_R : (k : ℝ) < (n : ℝ) * (u' : ℝ) + (u' : ℝ) := by
    have h1 : (k : ℝ) < (((n + 1) * u' : ℕ) : ℝ) := by exact_mod_cast hk_lt_nu'
    push_cast at h1; linarith
  have hnu'_ge : (1 / 3 + ε - ε / 100000) * (r : ℝ) ^ 2 < (n : ℝ) * (u' : ℝ) := by linarith
  have h1pe : (0 : ℝ) < 1 + ε / 100 := by linarith
  have h1me : (0 : ℝ) < 1 - ε / 50 := by linarith
  have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := sq_pos_of_pos hr_pos
  have hleft : 3 * (1 - ε / 50) * ((1 / 3 + ε - ε / 100000) * (r : ℝ) ^ 2) <
      3 * (1 - ε / 50) * ((n : ℝ) * (u' : ℝ)) := by
    nlinarith only [hnu'_ge, h1me]
  have hright : (1 + ε / 100) * ((r : ℝ) + 2) ^ 2 <
      (1 + ε / 100) * ((1 + ε / 200) * (r : ℝ) ^ 2) := by
    nlinarith only [hr2_bound, h1pe]
  have hcontra : 3 * (1 - ε / 50) * (1 / 3 + ε - ε / 100000) < (1 + ε / 100) * (1 + ε / 200) := by
    nlinarith only [hleft, hnu'_lt, hright, hr2_pos]
  nlinarith only [hcontra, hε0, hε1]

/-! ## Section 6: Upper Bound Assembly and Limit Proof -/

private lemma h_upper_bound_eventually {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ∃ R0 : ℕ, ∀ r ≥ R0,
      BddAbove {k | ∃ A : Set ℕ, IsBasisOfOrder A r ∧ (∃ m, HasExactSums A m) ∧ exactOrder A = k} ∧
      (h r : ℝ) ≤ (1 / 3 + ε) * (r : ℝ) ^ 2 := by
  rcases cyclic_exactOrder_bound (ε := ε / 2) (by linarith) (by linarith) with ⟨R1, hR1⟩
  let R0 : ℕ := max (max R1 100) (Nat.ceil (10 / ε) + 10)
  refine ⟨R0, fun r hr => ?_⟩
  have hr_R1 : R1 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  have hr_100 : 100 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
  have hr_eps : (10 / ε : ℝ) < (r : ℝ) := by
    have h1 : 10 / ε ≤ (Nat.ceil (10 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (10 / ε) : ℝ) + 10 ≤ (r : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hr
    linarith
  have hr_eps_prod : 10 < (r : ℝ) * ε := (div_lt_iff₀ hε0).mp hr_eps
  set S_r := {k | ∃ A : Set ℕ, IsBasisOfOrder A r ∧ (∃ m, HasExactSums A m) ∧ exactOrder A = k}
  have hall_le : ∀ k ∈ S_r, (k : ℝ) ≤ (1 / 3 + ε) * (r : ℝ) ^ 2 := by
    rintro k ⟨A, hbasis, hex_ex, rfl⟩
    by_cases hsmall : exactOrder A ≤ 2 * r + 1
    · have h1 : (exactOrder A : ℝ) ≤ 2 * (r : ℝ) + 1 := by exact_mod_cast hsmall
      have hr100R : (100 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_100
      nlinarith only [h1, hr100R, hε0]
    · have hbig : 2 * r + 1 < exactOrder A := by omega
      rcases infinite_to_cyclic_transference hbasis hex_ex hbig with
        ⟨Q, _, B, a0, h0B, hcover, hgen, hnot_univ⟩
      have hcyc := hR1 hr_R1 h0B hcover hgen hnot_univ
      have hsub : ((exactOrder A - 1 - 2 * r : ℕ) : ℝ) = (exactOrder A : ℝ) - 1 - 2 * (r : ℝ) := by
        have hle : 2 * r + 1 ≤ exactOrder A := by omega
        have h1 : exactOrder A - 1 - 2 * r = exactOrder A - (2 * r + 1) := by omega
        rw [h1, Nat.cast_sub hle]; push_cast; ring
      rw [hsub] at hcyc
      have hr100R : (100 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_100
      nlinarith only [hcyc, hr_eps_prod, hr100R, hε0]
  have hbdd : BddAbove S_r := by
    refine ⟨Nat.floor ((1 / 3 + ε) * (r : ℝ) ^ 2), fun k hk => ?_⟩
    exact Nat.le_floor (hall_le k hk)
  refine ⟨hbdd, ?_⟩
  have hS_ne : S_r.Nonempty := by
    have hk : 1 ≤ r / 3 := by omega
    exact ⟨3 * (r / 3) ^ 2 + 3 * (r / 3), grekosSet (r / 3),
      grekos_isBasis hk (by omega), ⟨grekosMod (r / 3) - 1, grekos_hasExactSums hk⟩,
      grekos_exactOrder hk⟩
  have hle_floor : h r ≤ Nat.floor ((1 / 3 + ε) * (r : ℝ) ^ 2) :=
    csSup_le hS_ne fun k hk => Nat.le_floor (hall_le k hk)
  have hnn : 0 ≤ (1 / 3 + ε) * (r : ℝ) ^ 2 := by positivity
  exact (Nat.cast_le.mpr hle_floor).trans (Nat.floor_le hnn)

private theorem erdos_336_main :
    Tendsto (fun r : ℕ => (h r : ℝ) / (r : ℝ) ^ 2) atTop (𝓝 (1 / 3)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 20)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 / 10 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _
  rcases h_upper_bound_eventually hδ0 hδ1 with ⟨R0, hR0⟩
  let R1 : ℕ := max (max R0 100) (Nat.ceil (10 / ε) + 10)
  refine ⟨R1, fun r hr => ?_⟩
  have hr_R0 : R0 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  have hr_100 : 100 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
  have hr_eps : (10 / ε : ℝ) < (r : ℝ) := by
    have h1 : 10 / ε ≤ (Nat.ceil (10 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (10 / ε) : ℝ) + 10 ≤ (r : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hr
    linarith
  have hr_eps_prod : 10 < (r : ℝ) * ε := (div_lt_iff₀ hε).mp hr_eps
  rcases hR0 r hr_R0 with ⟨hbdd, hub⟩
  have hlb := h_lower_bound (by omega) hbdd
  have hlbR : (3 * ((r / 3 : ℕ) : ℝ) ^ 2 + 3 * ((r / 3 : ℕ) : ℝ)) ≤ (h r : ℝ) := by
    exact_mod_cast hlb
  have hdiv3 : (r : ℝ) - 2 ≤ 3 * ((r / 3 : ℕ) : ℝ) := by
    have hnat : r ≤ 3 * (r / 3) + 2 := by omega
    have hR : (r : ℝ) ≤ 3 * ((r / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hnat
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := sq_pos_of_pos hr_pos
  have hr100R : (100 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_100
  have hhi : (h r : ℝ) / (r : ℝ) ^ 2 - 1 / 3 < ε := by
    have h1 : (h r : ℝ) / (r : ℝ) ^ 2 ≤ 1 / 3 + δ := (div_le_iff₀ hr2_pos).mpr hub
    linarith
  have hlo : -ε < (h r : ℝ) / (r : ℝ) ^ 2 - 1 / 3 := by
    have h1 : ((r : ℝ) - 2) ^ 2 ≤ (3 * ((r / 3 : ℕ) : ℝ)) ^ 2 := by
      have : 0 ≤ (r : ℝ) - 2 := by linarith
      nlinarith only [hdiv3, this]
    have h2 : ((r : ℝ) ^ 2 - (r : ℝ) - 2) / 3 ≤ (h r : ℝ) := by
      nlinarith only [hlbR, h1, hdiv3]
    have h3 : (1 / 3 - ε) * (r : ℝ) ^ 2 < (h r : ℝ) := by
      nlinarith only [h2, hr_eps_prod, hr100R, hε]
    have h4 : 1 / 3 - ε < (h r : ℝ) / (r : ℝ) ^ 2 := (lt_div_iff₀ hr2_pos).mpr h3
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨hlo, hhi⟩

end Erdos336

theorem OMA.solution : type_of% @OMA.S_erdos_336.main :=
  Erdos336.erdos_336_main
