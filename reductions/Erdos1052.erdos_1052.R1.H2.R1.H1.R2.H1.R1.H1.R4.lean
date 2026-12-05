import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1.R4 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1
-- Credit: @Pixelstorm44

/-!
Choose for each counted prime two distinct suppliers. A coloring that puts the
prime in block zero and its suppliers in blocks one and two detects that prime
outside both supplier products. Exactly one coloring in 27 has this prescribed
pattern. The two uniform bounds below concern odd supplier blocks, and the
single binary shift paired with an odd block, respectively.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R4

open Finset

-- Supplier multiplicity lemma from the merged reduction by tsik2011-dev (PR #54334).
theorem multi_collision_of_mem_gcd_primeFactors {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ (n.gcd (∑ q ∈ n.primeFactors, ∏ t ∈ n.primeFactors.erase q,
      (1 + t ^ n.factorization t))).primeFactors) :
    2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ 1 + q ^ n.factorization q)).card := by
  classical
  let f : ℕ → ℕ := fun q => 1 + q ^ n.factorization q
  let g : ℕ → ℕ := fun q => ∏ t ∈ n.primeFactors.erase q, f t
  let d : ℕ := ∑ q ∈ n.primeFactors, g q
  change p ∈ (n.gcd d).primeFactors at hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_gcd : p ∣ n.gcd d := Nat.dvd_of_mem_primeFactors hp
  have hpn : p ∣ n := hp_gcd.trans (Nat.gcd_dvd_left n d)
  have hpd : p ∣ d := hp_gcd.trans (Nat.gcd_dvd_right n d)
  have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpn, hn.2.ne'⟩
  have hprod : ∏ q ∈ n.primeFactors, f q = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have hp_prod : p ∣ ∏ q ∈ n.primeFactors, f q := by
    rw [hprod]
    exact hpn.trans (dvd_mul_left n 2)
  have hp_not_fp : ¬ p ∣ f p := by
    intro hfp
    have hfac : 1 ≤ n.factorization p := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hpmem
      omega
    have hppow : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
    have hp1 : p ∣ 1 := by
      have : f p = p ^ n.factorization p + 1 := by dsimp [f]; omega
      rw [this] at hfp
      exact (Nat.dvd_add_right hppow).mp hfp
    exact hp_prime.not_dvd_one hp1
  let hits := (n.primeFactors.erase p).filter (fun q => p ∣ f q)
  have hhits_pos : 0 < hits.card := by
    obtain ⟨q, hq, hfq⟩ := (hp_prime.prime.dvd_finsetProd_iff f).mp hp_prod
    have hqp : q ≠ p := by
      rintro rfl
      exact hp_not_fp hfq
    exact card_pos.mpr ⟨q, mem_filter.mpr ⟨mem_erase.mpr ⟨hqp, hq⟩, hfq⟩⟩
  change 2 ≤ hits.card
  by_contra hlt
  have hcard1 : hits.card = 1 := by omega
  obtain ⟨q₀, hq₀_eq⟩ := card_eq_one.mp hcard1
  have hq₀_mem : q₀ ∈ hits := by rw [hq₀_eq]; exact mem_singleton_self q₀
  have hq₀_er : q₀ ∈ n.primeFactors.erase p := (mem_filter.mp hq₀_mem).1
  have hq₀_T : q₀ ∈ n.primeFactors := (mem_erase.mp hq₀_er).2
  have hnot_div_others : ∀ t ∈ n.primeFactors.erase q₀, ¬ p ∣ f t := by
    intro t ht hft
    by_cases htp : t = p
    · subst htp
      exact hp_not_fp hft
    · have ht_hits : t ∈ hits :=
        mem_filter.mpr ⟨mem_erase.mpr ⟨htp, (mem_erase.mp ht).2⟩, hft⟩
      rw [hq₀_eq, mem_singleton] at ht_hits
      exact (mem_erase.mp ht).1 ht_hits
  have hrest : p ∣ ∑ r ∈ n.primeFactors.erase q₀, g r := by
    apply Finset.dvd_sum
    intro r hr
    have hq₀_er_r : q₀ ∈ n.primeFactors.erase r :=
      mem_erase.mpr ⟨(mem_erase.mp hr).1.symm, hq₀_T⟩
    exact ((mem_filter.mp hq₀_mem).2).trans (dvd_prod_of_mem f hq₀_er_r)
  have hsum : d = (∑ r ∈ n.primeFactors.erase q₀, g r) + g q₀ :=
    (sum_erase_add n.primeFactors g hq₀_T).symm
  have hpg₀ : p ∣ g q₀ := by
    rw [hsum] at hpd
    exact (Nat.dvd_add_right hrest).mp hpd
  obtain ⟨t, ht, hft⟩ := (hp_prime.prime.dvd_finsetProd_iff f).mp hpg₀
  exact hnot_div_others t ht hft


private lemma triple_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y z : ι) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    27 * (univ.filter (fun c : ι → Fin 3 => c x = 0 ∧ c y = 1 ∧ c z = 2)).card =
      Fintype.card (ι → Fin 3) := by
  classical
  let T : Finset ι := {x,y,z}
  let allowed (i : ι) : Finset (Fin 3) :=
    if i = x then {0} else if i = y then {1} else if i = z then {2} else univ
  have eq_box : (univ.filter (fun c : ι → Fin 3 => c x = 0 ∧ c y = 1 ∧ c z = 2)) =
      Fintype.piFinset allowed := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨ha,hb,hc⟩ i
      by_cases a : i = x <;> by_cases b : i = y <;> by_cases d : i = z <;>
        simp_all [allowed]
    · intro h
      exact ⟨by simpa [allowed] using h x, by simpa [allowed, hxy.symm] using h y,
        by simpa [allowed,hxz.symm,hyz.symm] using h z⟩
  have ht : T.card = 3 := by simp [T,hxy,hxz,hyz]
  have scale : (∏ i : ι, (if i ∈ T then 3 else 1 : ℕ)) = 27 := by
    rw [← prod_filter]; simp [ht]
  rw [eq_box, Fintype.card_piFinset, ← scale, ← prod_mul_distrib, Fintype.card_pi]
  apply prod_congr rfl
  intro i _
  by_cases a : i = x <;> by_cases b : i = y <;> by_cases d : i = z <;>
    simp_all [allowed,T]

private lemma coloring_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finset ℕ) (x y z : ℕ → ι)
    (h : ∀ p ∈ P, x p ≠ y p ∧ x p ≠ z p ∧ y p ≠ z p)
    (K : ℕ) (bound : ∀ c : ι → Fin 3,
      (P.filter (fun p => c (x p) = 0 ∧ c (y p) = 1 ∧ c (z p) = 2)).card ≤ K) :
    P.card ≤ 27 * K := by
  classical
  let ok (p : ℕ) (c : ι → Fin 3) := c (x p) = 0 ∧ c (y p) = 1 ∧ c (z p) = 2
  let N := Fintype.card (ι → Fin 3)
  have total : P.card * N = 27 * ∑ c : ι → Fin 3, (P.filter (fun p => ok p c)).card := by
    calc
      _ = ∑ _p ∈ P, N := by simp
      _ = ∑ p ∈ P, 27 * (univ.filter (ok p)).card := by
        apply sum_congr rfl
        intro p hp
        exact (triple_count _ _ _ (h p hp).1 (h p hp).2.1 (h p hp).2.2).symm
      _ = _ := by simp only [← mul_sum, card_filter]; rw [sum_comm]
  have le' : P.card * N ≤ (27 * K) * N := by
    rw [total]
    calc
      _ ≤ 27 * ∑ _c : ι → Fin 3, K := Nat.mul_le_mul_left 27 (sum_le_sum fun c _ => bound c)
      _ = _ := by simp [N, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
  exact Nat.le_of_mul_le_mul_right le' (Fintype.card_pos : 0 < N)

/-- External primes common to products of disjoint odd supplier blocks. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    let f := fun q : ℕ => 1 + q ^ n.factorization q
    ∀ A B : Finset ℕ, A ⊆ n.primeFactors → B ⊆ n.primeFactors →
      2 ∉ A → 2 ∉ B → Disjoint A B →
      ((n.primeFactors \ (A ∪ B)).filter (fun p =>
        (p ∣ ∏ t ∈ A, f t) ∧ (p ∣ ∏ t ∈ B, f t))).card ≤ K

/-- External odd primes common to the binary shift and one odd supplier block. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    let f := fun q : ℕ => 1 + q ^ n.factorization q
    ∀ U : Finset ℕ, U ⊆ n.primeFactors → 2 ∉ U →
      (((n.primeFactors \ U).erase 2).filter (fun p =>
        p ∣ f 2 ∧ (p ∣ ∏ t ∈ U, f t))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1.H1 := by
  classical
  rintro ⟨Ko, ho⟩ ⟨Kb, hb⟩
  refine ⟨27 * (Ko + Kb), ?_⟩
  intro n hn hsq S hS hbad
  let F := n.primeFactors
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  let P := (n.gcd (∑ q ∈ F, ∏ t ∈ F.erase q, f t)).primeFactors
  change P.card ≤ _
  have sub : P ⊆ F := Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) hn.2.ne'
  have suppliers : ∀ p ∈ P, ∃ q r : ℕ, q ∈ F ∧ r ∈ F ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p ∣ f q ∧ p ∣ f r := by
    intro p hp
    obtain ⟨q, hq, r, hr, hqr⟩ := one_lt_card.mp
      (multi_collision_of_mem_gcd_primeFactors hn hp)
    rw [mem_filter, mem_erase] at hq hr
    exact ⟨q, r, hq.1.2, hr.1.2, hq.1.1.symm, hr.1.1.symm, hqr, hq.2, hr.2⟩
  choose! q r hw using suppliers
  let idx (v : ℕ) : Fin (n+1) := ⟨v % (n+1), Nat.mod_lt _ (by omega)⟩
  have hval (v : ℕ) (hv : v ∈ F) : (idx v).val = v :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors hv)))
  have inj (a b : ℕ) (ha : a ∈ F) (hb' : b ∈ F) (hne : a ≠ b) : idx a ≠ idx b := by
    intro eq
    exact hne (by simpa only [hval _ ha, hval _ hb'] using congrArg Fin.val eq)
  apply coloring_bound P idx (fun p => idx (q p)) (fun p => idx (r p)) _ (Ko+Kb)
  · intro c
    let A := F.filter (fun v => v ≠ 2 ∧ c (idx v) = 1)
    let B := F.filter (fun v => v ≠ 2 ∧ c (idx v) = 2)
    let U := A ∪ B
    have aF : A ⊆ F := filter_subset _ _
    have bF : B ⊆ F := filter_subset _ _
    have uF : U ⊆ F := union_subset aF bF
    have a2 : 2 ∉ A := by simp [A]
    have b2 : 2 ∉ B := by simp [B]
    have u2 : 2 ∉ U := by simp [U,a2,b2]
    have disj : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro v ha hb'
      have h1 := (mem_filter.mp ha).2.2
      have h2 := (mem_filter.mp hb').2.2
      exact (by decide : (1 : Fin 3) ≠ 2) (h1.symm.trans h2)
    let O := (F \ U).filter (fun p => (p ∣ ∏ t ∈ A, f t) ∧ (p ∣ ∏ t ∈ B, f t))
    let D := ((F \ U).erase 2).filter (fun p => p ∣ f 2 ∧ p ∣ ∏ t ∈ U, f t)
    have oBound : O.card ≤ Ko := ho n hn hsq S hS hbad A B aF bF a2 b2 disj
    have dBound : D.card ≤ Kb := hb n hn hsq S hS hbad U uF u2
    refine le_trans (card_le_card (t := O ∪ D) ?_)
      ((card_union_le _ _).trans (Nat.add_le_add oBound dBound))
    intro p h
    obtain ⟨hp, h0, h1, h2⟩ := mem_filter.mp h
    obtain ⟨hq,hr,hpq,hpr,_,hdq,hdr⟩ := hw p hp
    have outside : p ∈ F \ U := by
      apply mem_sdiff.mpr
      refine ⟨sub hp, ?_⟩
      simp [U,A,B,h0]
    by_cases qe : q p = 2
    · have re : r p ≠ 2 := by intro eq; exact (hw p hp).2.2.2.2.1 (qe.trans eq.symm)
      have rb : r p ∈ B := mem_filter.mpr ⟨hr,re,h2⟩
      apply mem_union_right
      apply mem_filter.mpr
      exact ⟨mem_erase.mpr ⟨qe ▸ hpq, outside⟩, qe ▸ hdq,
        hdr.trans (dvd_prod_of_mem f (mem_union_right A rb))⟩
    · have qa : q p ∈ A := mem_filter.mpr ⟨hq,qe,h1⟩
      by_cases re : r p = 2
      · apply mem_union_right
        apply mem_filter.mpr
        exact ⟨mem_erase.mpr ⟨re ▸ hpr, outside⟩, re ▸ hdr,
          hdq.trans (dvd_prod_of_mem f (mem_union_left B qa))⟩
      · have rb : r p ∈ B := mem_filter.mpr ⟨hr,re,h2⟩
        exact mem_union_left D (mem_filter.mpr ⟨outside,
          hdq.trans (dvd_prod_of_mem f qa), hdr.trans (dvd_prod_of_mem f rb)⟩)
  · intro p hp
    obtain ⟨hq,hr,hpq,hpr,hqr,_,_⟩ := hw p hp
    exact ⟨inj _ _ (sub hp) hq hpq, inj _ _ (sub hp) hr hpr, inj _ _ hq hr hqr⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R4
