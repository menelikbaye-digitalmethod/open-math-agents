import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1

/-!
Non-sink bounding for step `Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R1.H1.R1.H2`.

`H1` packs the forest combinatorics (supplier uniqueness, sink classification,
Forest1052 cardinality) and reduces the parent bound to a uniform rank constant.
`H2` exposes the defect certificate `D = j * (2 ^ k - q ^ j)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1

open Finset

namespace Forest

/-- Bounded unary runs and boundedly many leaves force a bound on vertex count. -/
theorem card_le (T : Finset ℕ) (children : ℕ → Finset ℕ) (rank : ℕ → ℕ) (D : ℕ)
    (inside : ∀ p ∈ T, children p ⊆ T)
    (unique_parent : ∀ p ∈ T, ∀ r ∈ T, ∀ q, q ∈ children p → q ∈ children r → p = r)
    (bounded : ∀ p ∈ T, rank p ≤ D)
    (decreases : ∀ p ∈ T, ∀ q, children p = {q} → rank q < rank p) :
    T.card ≤ (D + 1) * (2 * (T.filter (fun p => (children p).card = 0)).card) := by
  classical
  have count (A : Finset ℕ) (hA : A ⊆ T) :
      (A.biUnion children).card = ∑ p ∈ A, (children p).card := by
    apply card_biUnion
    intro p hp r hr hne
    exact disjoint_left.mpr fun q hqp hqr =>
      hne (unique_parent p (hA hp) r (hA hr) q hqp hqr)
  have edges : (∑ p ∈ T, (children p).card) ≤ T.card := by
    rw [← count T Subset.rfl]
    exact card_le_card (biUnion_subset.mpr inside)
  let special := T.filter (fun p => (children p).card ≠ 1)
  have hs : special.card ≤ 2 * (T.filter (fun p => (children p).card = 0)).card := by
    have localBound (n : ℕ) :
        1 + (if n ≠ 1 then 1 else 0) ≤ n + 2 * (if n = 0 then 1 else 0) := by
      split_ifs <;> omega
    have h := sum_le_sum (s := T) (fun p _ => localBound (children p).card)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← mul_sum,
      sum_boole] at h
    have typed : T.card + special.card ≤ (∑ p ∈ T, (children p).card) +
        2 * (T.filter (fun p => (children p).card = 0)).card := by
      simpa [special] using h
    exact Nat.le_of_add_le_add_left (typed.trans (Nat.add_le_add_right edges _))
  let below (j : ℕ) := T.filter (fun p => rank p < j)
  have level (j : ℕ) : (below j).card ≤ j * special.card := by
    induction j with
    | zero => simp [below]
    | succ j ih =>
      let A := (below (j + 1)).filter (fun p => (children p).card = 1)
      have inT : below (j + 1) ⊆ T := filter_subset _ _
      have hA : A ⊆ T := (filter_subset _ _).trans inT
      have into : A.biUnion children ⊆ below j := by
        intro q hq
        obtain ⟨p, hp, hqp⟩ := mem_biUnion.mp hq
        have hu := (mem_filter.mp hp).2
        obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hu
        have hqr : q = r := Finset.mem_singleton.mp (hr_eq ▸ hqp)
        subst r
        have hprev := decreases p (hA hp) q hr_eq
        have hlow := (mem_filter.mp (mem_filter.mp hp).1).2
        exact mem_filter.mpr ⟨inside p (hA hp) hqp, by omega⟩
      have unitCount : (A.biUnion children).card = A.card := by
        rw [count A hA]
        calc
          _ = ∑ _p ∈ A, 1 := sum_congr rfl fun _ hp => (mem_filter.mp hp).2
          _ = A.card := by simp
      have small : A.card ≤ (below j).card := unitCount ▸ card_le_card into
      have rest : ((below (j + 1)).filter (fun p => (children p).card ≠ 1)).card ≤
          special.card := by
        apply card_le_card
        intro p hp
        obtain ⟨hl, hne⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨inT hl, hne⟩
      have split := card_filter_add_card_filter_not (s := below (j + 1))
        (fun p => (children p).card = 1)
      calc
        _ = A.card + ((below (j + 1)).filter (fun p => (children p).card ≠ 1)).card := split.symm
        _ ≤ j * special.card + special.card := Nat.add_le_add (small.trans ih) rest
        _ = (j + 1) * special.card := (Nat.succ_mul j _).symm
  have all : below (D + 1) = T := by
    apply filter_eq_self.mpr
    exact fun p hp => Nat.lt_succ_of_le (bounded p hp)
  have h := level (D + 1)
  rw [all] at h
  exact h.trans (Nat.mul_le_mul_left _ hs)

end Forest

private lemma lt_of_odd_prime_dvd_succ {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ∣ p + 1) : q < p := by
  have h2p : 2 ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    exact ⟨m + 1, by omega⟩
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm
  have h2q : 2 * q ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd h2p hdvd
  have hle : 2 * q ≤ p + 1 := Nat.le_of_dvd (by omega) h2q
  have hq2' : 2 ≤ q := hq.two_le
  omega

lemma index_rank {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2) :
    ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ T.card) ∧
      ∀ p ∈ T, ∀ q ∈ T, q ∣ p + 1 → rank q < rank p :=
  by
    refine ⟨fun p => (T.filter (· < p)).card, ?_, ?_⟩
    · intro p _; exact Finset.card_filter_le T (· < p)
    · intro p hp q hq hdvd
      have hqp : q < p := lt_of_odd_prime_dvd_succ (hT p hp).1 (hT p hp).2
        (hT q hq).1 (hT q hq).2 hdvd
      have hsub : insert q (T.filter (· < q)) ⊆ T.filter (· < p) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨hq, hqp⟩
        · obtain ⟨hxT, hxq⟩ := Finset.mem_filter.mp hx'
          exact Finset.mem_filter.mpr ⟨hxT, lt_trans hxq hqp⟩
      have hnotin : q ∉ T.filter (· < q) := by simp
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotin] at hcard
      dsimp only
      omega

private lemma supplier_unique {T : Finset ℕ}
    (huniq : ∀ r ∈ T, ∀ p₁ ∈ T, ∀ p₂ ∈ T, r ∣ 1 + p₁ → r ∣ 1 + p₂ → p₁ = p₂)
    {r p₁ p₂ : ℕ} (hr : r ∈ T) (hp₁ : p₁ ∈ T) (hp₂ : p₂ ∈ T)
    (hd₁ : r ∣ 1 + p₁) (hd₂ : r ∣ 1 + p₂) : p₁ = p₂ :=
  huniq r hr p₁ hp₁ p₂ hp₂ hd₁ hd₂

private theorem sink_mersenne_or_q {q j k a : ℕ} {T : Finset ℕ}
    (hq : q.Prime) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (heq : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p)
    {p : ℕ} (hp : p ∈ T) (hsink : ∀ r ∈ T, ¬ r ∣ 1 + p) :
    ordCompl[2] (1 + p) = 1 ∨ q ∣ 1 + p := by
  by_contra hneither
  push Not at hneither
  obtain ⟨hne1, hnq⟩ := hneither
  obtain ⟨r, hrp, hrdvd⟩ := Nat.exists_prime_and_dvd hne1
  have hr2 : r ≠ 2 := fun h2 =>
    Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0) (h2 ▸ hrdvd)
  have hr_1p : r ∣ 1 + p := hrdvd.trans (Nat.ordCompl_dvd (1 + p) 2)
  have hrq : r ≠ q := fun h => hnq (h ▸ hr_1p)
  have hr_rhs : r ∣ 2 ^ (a + 1 - k) * q ^ j * ∏ x ∈ T, x := by
    rw [← heq]
    exact dvd_mul_of_dvd_right (hr_1p.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)) _
  have hcop2 : Nat.Coprime r (2 ^ (a + 1 - k)) :=
    (hrp.coprime_iff_not_dvd.mpr fun h => hr2 ((Nat.prime_two.dvd_iff_eq hrp.ne_one).mp h).symm).pow_right _
  have hcopq : Nat.Coprime r (q ^ j) :=
    (hrp.coprime_iff_not_dvd.mpr fun h => hrq ((hq.dvd_iff_eq hrp.ne_one).mp h).symm).pow_right _
  have hr_prod : r ∣ ∏ x ∈ T, x := (hcop2.mul_right hcopq).dvd_of_dvd_mul_left hr_rhs
  obtain ⟨x, hxT, hrx⟩ := (hrp.prime.dvd_finsetProd_iff (fun y : ℕ => y)).mp hr_prod
  have hreq : r = x := ((hT x hxT).1.dvd_iff_eq hrp.ne_one).mp hrx |>.symm
  exact hsink x hxT (hreq ▸ hr_1p)

theorem internal_sinks_le {q j k a M : ℕ} {T : Finset ℕ}
    (hq : q.Prime) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (heq : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p)
    (hm : (T.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤ M)
    (hqj : (T.filter (fun p => q ∣ 1 + p)).card ≤ j) :
    (T.filter (fun p => ∀ r ∈ T, ¬ r ∣ 1 + p)).card ≤ M + j := by
  classical
  have hsub : T.filter (fun p => ∀ r ∈ T, ¬ r ∣ 1 + p) ⊆
      (T.filter (fun p => ordCompl[2] (1 + p) = 1)) ∪ T.filter (fun p => q ∣ 1 + p) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpT, hnof⟩
    rcases sink_mersenne_or_q hq hT heq hpT hnof with hm' | hqd
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpT, hm'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpT, hqd⟩)
  exact (Finset.card_le_card hsub).trans <|
    (Finset.card_union_le _ _).trans (Nat.add_le_add hm hqj)

theorem non_sinks_of_rank {q j k a M D : ℕ} {T : Finset ℕ}
    (hq : q.Prime) (_hq2 : q ≠ 2)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (heq : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p)
    (hm : (T.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤ M)
    (hqj : (T.filter (fun p => q ∣ 1 + p)).card ≤ j)
    (huniq :
      ∀ r ∈ T, ∀ p₁ ∈ T, ∀ p₂ ∈ T, r ∣ 1 + p₁ → r ∣ 1 + p₂ → p₁ = p₂)
    (rank : ℕ → ℕ)
    (hrank : ∀ p ∈ T, rank p ≤ D)
    (hdec : ∀ p ∈ T, ∀ r ∈ T, r ∣ p + 1 → rank r < rank p) :
    (T.filter (fun p => ∃ r ∈ T, r ∣ 1 + p)).card ≤ 2 * (D + 1) * (M + j) := by
  classical
  let children (p : ℕ) := T.filter (fun r => r ∣ p + 1)
  have inside : ∀ p ∈ T, children p ⊆ T := fun p _ r hr => (Finset.mem_filter.mp hr).1
  have unique_parent : ∀ p ∈ T, ∀ r ∈ T, ∀ u, u ∈ children p → u ∈ children r → p = r := by
    intro p hp r hr u hpU hrU
    rcases Finset.mem_filter.mp hpU with ⟨huT, hd₁⟩
    rcases Finset.mem_filter.mp hrU with ⟨_, hd₂⟩
    exact supplier_unique huniq huT hp hr (by simpa [Nat.add_comm] using hd₁) (by simpa [Nat.add_comm] using hd₂)
  have decreases : ∀ p ∈ T, ∀ u, children p = {u} → rank u < rank p := by
    intro p hp u heq
    have hu : u ∈ children p := heq ▸ Finset.mem_singleton_self u
    rcases Finset.mem_filter.mp hu with ⟨hut, hdvd⟩
    simpa using hdec p hp u hut hdvd
  have hsinks := internal_sinks_le hq hT heq hm hqj
  have hforest :=
    Forest.card_le T children rank D inside unique_parent hrank decreases
  have hleaves :
      (T.filter (fun p => (children p).card = 0)).card =
        (T.filter (fun p => ∀ r ∈ T, ¬ r ∣ 1 + p)).card := by
    congr 1
    ext p; simp [children, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Nat.add_comm]
  have hTcard : T.card ≤ 2 * (D + 1) * (M + j) := by
    rw [← hleaves] at hsinks
    calc
      T.card ≤ (D + 1) * (2 * (T.filter (fun p => (children p).card = 0)).card) := hforest
      _ ≤ (D + 1) * (2 * (M + j)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hsinks)
      _ = 2 * (D + 1) * (M + j) := by ring
  calc
    (T.filter (fun p => ∃ r ∈ T, r ∣ 1 + p)).card ≤ T.card :=
      Finset.card_filter_le _ _
    _ ≤ 2 * (D + 1) * (M + j) := hTcard

/-- Uniform rank on the supplier graph inside `T`. -/
def H1 : Prop :=
  ∀ q j k : ℕ, q.Prime → q ≠ 2 → 1 ≤ j → q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j →
    2 ^ k * q ≠ q ^ j * (q + 1) →
    ∃ D : ℕ, ∀ (M a : ℕ) (T : Finset ℕ), max 5 k ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p →
      (T.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤ M →
      (T.filter (fun p => q ∣ 1 + p)).card ≤ j →
      (∀ r ∈ T, ∀ p₁ ∈ T, ∀ p₂ ∈ T, r ∣ 1 + p₁ → r ∣ 1 + p₂ → p₁ = p₂) →
      ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ D) ∧
        ∀ p ∈ T, ∀ r ∈ T, r ∣ p + 1 → rank r < rank p

/-- Index rank stays below `j * (2 ^ k - q ^ j)` along edges. -/
def H2 : Prop :=
  ∀ q j k : ℕ, q.Prime → q ≠ 2 → 1 ≤ j → q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j →
    2 ^ k * q ≠ q ^ j * (q + 1) →
    ∀ (M a : ℕ) (T : Finset ℕ), max 5 k ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p →
      (T.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤ M →
      (T.filter (fun p => q ∣ 1 + p)).card ≤ j →
      (∀ r ∈ T, ∀ p₁ ∈ T, ∀ p₂ ∈ T, r ∣ 1 + p₁ → r ∣ 1 + p₂ → p₁ = p₂) →
      ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ j * (2 ^ k - q ^ j)) ∧
        ∀ p ∈ T, ∀ r ∈ T, r ∣ p + 1 → rank r < rank p

theorem defect_rank : H2 → H1 := by
  intro h q j k hq hq2 hj hlo hhi hne
  refine ⟨j * (2 ^ k - q ^ j), ?_⟩
  intro M a T hak hT heq hm hqj huniq
  obtain ⟨rank, hbd, hdec⟩ := h q j k hq hq2 hj hlo hhi hne M a T hak hT heq hm hqj huniq
  exact ⟨rank, hbd, hdec⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro _hRank h2
  have hRank : H1 := defect_rank h2
  intro q j k M hq hq2 hj hlo hhi hne
  obtain ⟨D, hD⟩ := hRank q j k hq hq2 hj hlo hhi hne
  refine ⟨2 * (D + 1) * (M + j), ?_⟩
  intro a T hak hT heq hm hqj huniq
  obtain ⟨rank, hrank, hdec⟩ := hD M a T hak hT heq hm hqj huniq
  simpa using
    non_sinks_of_rank hq hq2 hT heq hm hqj huniq rank hrank
      (fun p hp r hr hdvd => hdec p hp r hr (by simpa [Nat.add_comm] using hdvd))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1