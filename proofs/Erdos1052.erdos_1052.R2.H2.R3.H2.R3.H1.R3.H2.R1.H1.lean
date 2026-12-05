import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R3.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R3.H2.R1
-- Credit: @Rexarrior

/-!
# Exact Proof of `H1`: Exponential 2-Adic Valuation Collapse on the Kernel-Rooted Forest `Sker`

Every non-root vertex in `Sker \ Rker` is covered by a unique immediate shift-parent in `Sker`,
yielding a disjoint union `Sker.biUnion C = Sker \ Rker` where `C x = S.filter (· ∣ ordCompl[2] (1 + x))`.
Multiplying `2 ^ ((1 + x).factorization 2) * ∏ y ∈ C x, y ≤ 1 + x` across `x ∈ Sker`, combining
with `2 ^ (uc.factorization 2) * ∏ r ∈ Rker, r ≤ uc` and the strict complement bound
`2 ^ a * ∏ x ∈ S \ Sker, x < (2 ^ a + 1) * ∏ x ∈ S \ Sker, (1 + x)`, and cancelling the strictly
positive factor `2 ^ a * ∏ x ∈ S, x` against full unitary balance yields
`2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) < 2 * c`.
-/

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R1

/-- Product of distinct primes in a finite set divides `m` whenever each prime divides `m`. -/
lemma prod_primes_dvd_of_forall_dvd {A : Finset ℕ} {m : ℕ}
    (hp : ∀ p ∈ A, p.Prime) (hdvd : ∀ p ∈ A, p ∣ m) :
    (∏ p ∈ A, p) ∣ m := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hpP : p.Prime := hp p (Finset.mem_insert_self p s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hsD : ∀ q ∈ s, q ∣ m := fun q hq => hdvd q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      refine hpP.coprime_iff_not_dvd.mpr fun hqp => ?_
      have heq := ((hsP q hq).dvd_iff_eq hpP.ne_one).mp hqp
      exact hps (heq ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s)) (ih hsP hsD)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R1.H1 := by
  classical
  intro c a S hc ha b u uc uodd reaches Sker hp hbal
  let step := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ ordCompl[2] (1 + y)
  let Rker := S.filter (fun r => r ∣ uodd)
  let C := fun x : ℕ => S.filter (fun y => y ∣ ordCompl[2] (1 + x))
  have huc_pos : 0 < uc := Finset.prod_pos fun p _ => by positivity
  have huodd_pos : 0 < uodd := Nat.ordCompl_pos 2 huc_pos.ne'
  have hp1 : ∀ p ∈ S, p.Prime := fun p hpS => (hp p hpS).1
  -- 1. Kernel roots belong to `Sker` and admit no shift-parent in `S`.
  have hR_sub : Rker ⊆ Sker := by
    intro r hr
    obtain ⟨hrS, hru⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hrS, r, hrS, hru, Relation.ReflTransGen.refl⟩
  have hR_no_parent : ∀ r ∈ Rker, ∀ x ∈ S, ¬ r ∣ ordCompl[2] (1 + x) := by
    intro r hr x hxS hrd
    obtain ⟨hrS, hru⟩ := Finset.mem_filter.mp hr
    have hrP : r.Prime := hp1 r hrS
    have hval := exact_prime_valuation_one hc ha hp hbal hrS
    change (2 ^ a + 1).factorization r + uodd.factorization r +
      ∑ z ∈ S, (ordCompl[2] (1 + z)).factorization r = 1 at hval
    have hvu : 1 ≤ uodd.factorization r :=
      (hrP.dvd_iff_one_le_factorization huodd_pos.ne').mp hru
    have hvx : 1 ≤ (ordCompl[2] (1 + x)).factorization r :=
      (hrP.dvd_iff_one_le_factorization (Nat.ordCompl_pos 2 (by omega : 1 + x ≠ 0)).ne').mp hrd
    have hle : (ordCompl[2] (1 + x)).factorization r ≤
        ∑ z ∈ S, (ordCompl[2] (1 + z)).factorization r :=
      Finset.single_le_sum (f := fun z => (ordCompl[2] (1 + z)).factorization r)
        (fun _ _ => Nat.zero_le _) hxS
    omega
  -- 2. Exact disjoint covering of all non-root vertices `Sker \ Rker` by unique parents in `Sker`.
  have hbiUnion : Sker.biUnion C = Sker \ Rker := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨x, hxKer, hyC⟩
      obtain ⟨hxS, t, htS, htu, hxt⟩ := Finset.mem_filter.mp hxKer
      obtain ⟨hyS, hyd⟩ := Finset.mem_filter.mp hyC
      have hylt : y < x := lt_of_dvd_ordCompl ha hp hyS hxS hyd
      have hyt : reaches y t := Relation.ReflTransGen.head ⟨hyS, hxS, hylt, hyd⟩ hxt
      refine ⟨Finset.mem_filter.mpr ⟨hyS, t, htS, htu, hyt⟩, ?_⟩
      intro hyR
      exact hR_no_parent y hyR x hxS hyd
    · rintro ⟨hyKer, hyNotR⟩
      obtain ⟨hyS, t, htS, htu, hyt⟩ := Finset.mem_filter.mp hyKer
      rcases hyt.cases_head with rfl | ⟨x, ⟨_, hxS, _, hyd⟩, hxt⟩
      · exact absurd (Finset.mem_filter.mpr ⟨hyS, htu⟩) hyNotR
      · exact ⟨x, Finset.mem_filter.mpr ⟨hxS, t, htS, htu, hxt⟩,
          Finset.mem_filter.mpr ⟨hyS, hyd⟩⟩
  have hdisj : (Sker : Set ℕ).PairwiseDisjoint C := by
    intro x₁ hx₁ x₂ hx₂ hne
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ => hne ?_
    obtain ⟨hyS, hd₁⟩ := Finset.mem_filter.mp hy₁
    obtain ⟨_, hd₂⟩ := Finset.mem_filter.mp hy₂
    exact unique_shift_parent hc ha hp hbal hyS
      (Finset.mem_filter.mp hx₁).1 (Finset.mem_filter.mp hx₂).1 hd₁ hd₂
  -- 3. Subforest product bound in `ℕ`.
  have hvertex : ∀ x ∈ Sker,
      2 ^ ((1 + x).factorization 2) * (∏ y ∈ C x, y) ≤ 1 + x := by
    intro x _
    have hd_pos : 0 < ordCompl[2] (1 + x) := Nat.ordCompl_pos 2 (by omega : 1 + x ≠ 0)
    have hprod_dvd : (∏ y ∈ C x, y) ∣ ordCompl[2] (1 + x) :=
      prod_primes_dvd_of_forall_dvd
        (fun y hy => hp1 y (Finset.mem_filter.mp hy).1)
        (fun y hy => (Finset.mem_filter.mp hy).2)
    have hprod_le : (∏ y ∈ C x, y) ≤ ordCompl[2] (1 + x) := Nat.le_of_dvd hd_pos hprod_dvd
    calc
      2 ^ ((1 + x).factorization 2) * (∏ y ∈ C x, y)
        ≤ 2 ^ ((1 + x).factorization 2) * ordCompl[2] (1 + x) :=
          Nat.mul_le_mul_left _ hprod_le
      _ = 1 + x := Nat.ordProj_mul_ordCompl_eq_self (1 + x) 2
  have hprod_ker0 :
      (2 ^ ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ y ∈ Sker \ Rker, y) ≤
        ∏ x ∈ Sker, (1 + x) := by
    have hp_le := Finset.prod_le_prod' hvertex
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_biUnion hdisj, hbiUnion] at hp_le
    exact hp_le
  have hprod_ker :
      (2 ^ ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x) ≤
        (∏ r ∈ Rker, r) * (∏ x ∈ Sker, (1 + x)) := by
    have hm := Nat.mul_le_mul_right (∏ r ∈ Rker, r) hprod_ker0
    rw [mul_assoc, Finset.prod_sdiff hR_sub] at hm
    simpa [mul_comm, mul_left_comm, mul_assoc] using hm
  have hroots_le : 2 ^ (uc.factorization 2) * (∏ r ∈ Rker, r) ≤ uc := by
    have hrdvd : (∏ r ∈ Rker, r) ∣ uodd :=
      prod_primes_dvd_of_forall_dvd
        (fun r hr => hp1 r (Finset.mem_filter.mp hr).1)
        (fun r hr => (Finset.mem_filter.mp hr).2)
    calc
      2 ^ (uc.factorization 2) * (∏ r ∈ Rker, r)
        ≤ 2 ^ (uc.factorization 2) * uodd :=
          Nat.mul_le_mul_left _ (Nat.le_of_dvd huodd_pos hrdvd)
      _ = uc := Nat.ordProj_mul_ordCompl_eq_self uc 2
  have hker_uc :
      2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x) ≤
        uc * (∏ x ∈ Sker, (1 + x)) := by
    calc
      2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x)
        = 2 ^ (uc.factorization 2) *
            ((2 ^ ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x)) := by
          rw [pow_add]; ring
      _ ≤ 2 ^ (uc.factorization 2) * ((∏ r ∈ Rker, r) * (∏ x ∈ Sker, (1 + x))) :=
          Nat.mul_le_mul_left _ hprod_ker
      _ = (2 ^ (uc.factorization 2) * (∏ r ∈ Rker, r)) * (∏ x ∈ Sker, (1 + x)) := by ring
      _ ≤ uc * (∏ x ∈ Sker, (1 + x)) := Nat.mul_le_mul_right _ hroots_le
  -- 4. Strict complement factor and positive-multiplier cancellation against full balance.
  have hSker_sub : Sker ⊆ S := Finset.filter_subset _ S
  let Scomp := S \ Sker
  have hcomp_pos : 0 < ∏ x ∈ Scomp, x :=
    Finset.prod_pos fun x hx => (hp1 x (Finset.sdiff_subset hx)).pos
  have hker_pos : 0 < ∏ x ∈ Sker, x :=
    Finset.prod_pos fun x hx => (hp1 x (hSker_sub hx)).pos
  have hcomp_le : (∏ x ∈ Scomp, x) ≤ ∏ x ∈ Scomp, (1 + x) :=
    Finset.prod_le_prod' fun x _ => by omega
  have hcomp_strict :
      2 ^ a * (∏ x ∈ Scomp, x) < (2 ^ a + 1) * (∏ x ∈ Scomp, (1 + x)) := by
    calc
      2 ^ a * (∏ x ∈ Scomp, x)
        < (2 ^ a + 1) * (∏ x ∈ Scomp, x) :=
          Nat.mul_lt_mul_of_pos_right (by omega : 2 ^ a < 2 ^ a + 1) hcomp_pos
      _ ≤ (2 ^ a + 1) * (∏ x ∈ Scomp, (1 + x)) :=
          Nat.mul_le_mul_left _ hcomp_le
  have hA_pos : 0 < 2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) *
      (∏ x ∈ Sker, x) :=
    Nat.mul_pos (by positivity) hker_pos
  have hprod_strict :
      (2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x)) *
        (2 ^ a * (∏ x ∈ Scomp, x)) <
      (uc * (∏ x ∈ Sker, (1 + x))) * ((2 ^ a + 1) * (∏ x ∈ Scomp, (1 + x))) := by
    calc
      (2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x)) *
          (2 ^ a * (∏ x ∈ Scomp, x))
        < (2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x)) *
            ((2 ^ a + 1) * (∏ x ∈ Scomp, (1 + x))) :=
          Nat.mul_lt_mul_of_pos_left hcomp_strict hA_pos
      _ ≤ (uc * (∏ x ∈ Sker, (1 + x))) * ((2 ^ a + 1) * (∏ x ∈ Scomp, (1 + x))) :=
          Nat.mul_le_mul_right _ hker_uc
  have hsplit_x : (∏ x ∈ Scomp, x) * (∏ x ∈ Sker, x) = ∏ x ∈ S, x :=
    Finset.prod_sdiff hSker_sub
  have hsplit_1x : (∏ x ∈ Scomp, (1 + x)) * (∏ x ∈ Sker, (1 + x)) = ∏ x ∈ S, (1 + x) :=
    Finset.prod_sdiff hSker_sub
  have hu_eq : u = (2 ^ a + 1) * uc := sigma_power_two_times (by omega : 0 < a) hc
  have hlhs_eq :
      (2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x)) *
        (2 ^ a * (∏ x ∈ Scomp, x)) =
      2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) *
        (2 ^ a * ∏ x ∈ S, x) := by
    calc
      (2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) * (∏ x ∈ Sker, x)) *
          (2 ^ a * (∏ x ∈ Scomp, x))
        = 2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) *
            (2 ^ a * ((∏ x ∈ Scomp, x) * (∏ x ∈ Sker, x))) := by ring
      _ = 2 ^ (uc.factorization 2 + ∑ x ∈ Sker, (1 + x).factorization 2) *
            (2 ^ a * ∏ x ∈ S, x) := by rw [hsplit_x]
  have hrhs_eq :
      (uc * (∏ x ∈ Sker, (1 + x))) * ((2 ^ a + 1) * (∏ x ∈ Scomp, (1 + x))) =
      (2 * c) * (2 ^ a * ∏ x ∈ S, x) := by
    calc
      (uc * (∏ x ∈ Sker, (1 + x))) * ((2 ^ a + 1) * (∏ x ∈ Scomp, (1 + x)))
        = ((2 ^ a + 1) * uc) * ((∏ x ∈ Scomp, (1 + x)) * (∏ x ∈ Sker, (1 + x))) := by ring
      _ = u * (∏ x ∈ S, (1 + x)) := by rw [← hu_eq, hsplit_1x]
      _ = (2 * b) * (∏ x ∈ S, x) := hbal
      _ = (2 * c) * (2 ^ a * ∏ x ∈ S, x) := by dsimp [b]; ring
  rw [hlhs_eq, hrhs_eq] at hprod_strict
  have hfactor_pos : 0 < 2 ^ a * ∏ x ∈ S, x :=
    Nat.mul_pos (by positivity) (Finset.prod_pos fun x hx => (hp1 x hx).pos)
  exact Nat.lt_of_mul_lt_mul_right hprod_strict
