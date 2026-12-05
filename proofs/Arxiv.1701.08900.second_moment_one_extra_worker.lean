import FormalConjectures.Arxiv.«1701.08900».SecondMoment

/-!
Disproof of Pittel's second-moment conjecture for `n` firms and `n + 1` workers
(`Arxiv.1701.08900.second_moment_one_extra_worker`).
Shows along `n = 16 P ^ 4` that `E[S] ≤ 10 n / log n` while
`E[S ^ 2] ≥ exp (-75) n ^ 2 / (115200 log n)`.
-/

namespace OMA

open StableMarriage.Unbalanced Finset Classical MeasureTheory unitInterval Filter Topology

/- ### Part 1: Permutation counting, unit-interval integrals, and worker expansions -/

section CountingAndIntegrals

private lemma card_first {N : ℕ} (a : Fin N) (T : Finset (Fin N)) (ha : a ∉ T) :
    (T.card + 1) * (univ.filter fun π : Equiv.Perm (Fin N) => ∀ j ∈ T, π a < π j).card =
      N.factorial := by
  set S := insert a T
  have haS : a ∈ S := mem_insert_self a T
  let R (b : Fin N) := univ.filter fun π : Equiv.Perm (Fin N) => ∀ j ∈ S, j ≠ b → π b < π j
  have hkey (π : Equiv.Perm (Fin N)) :
      (S.filter fun b => ∀ j ∈ S, j ≠ b → π b < π j).card = 1 := by
    obtain ⟨b, hb, hmin⟩ := S.exists_min_image (fun j => π j) ⟨a, haS⟩
    rw [card_eq_one]; refine ⟨b, ?_⟩; ext c; simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hc, hcmin⟩ => by_contra fun hne => absurd (hcmin b hb (Ne.symm hne)) (not_lt.mpr (hmin c hc)),
      by rintro rfl; exact ⟨hb, fun j hj hjb => lt_of_le_of_ne (hmin j hj) fun h => hjb (π.injective h).symm⟩⟩
  have hswap {b c} (hb : b ∈ S) (hc : c ∈ S) {π} (hπ : π ∈ R b) : π * Equiv.swap b c ∈ R c := by
    simp only [R, mem_filter, mem_univ, true_and] at hπ ⊢
    intro j hj hjc
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    by_cases hjb : j = b
    · subst hjb; rw [Equiv.swap_apply_left]; exact hπ c hc (Ne.symm hjc)
    · rw [Equiv.swap_apply_of_ne_of_ne hjb hjc]; exact hπ j hj hjb
  have hcard : ∀ b ∈ S, (R b).card = (R a).card := fun b hb =>
    card_equiv (Equiv.mulRight (Equiv.swap b a)) fun π =>
      ⟨hswap hb haS, fun h => by
        have h1 : π * Equiv.swap b a * Equiv.swap a b ∈ R b := hswap haS hb h
        rwa [mul_assoc, Equiv.swap_comm a b, Equiv.swap_mul_self, mul_one] at h1⟩
  have htot : ∑ b ∈ S, (R b).card = N.factorial := by
    rw [show ∑ b ∈ S, (R b).card = ∑ π : Equiv.Perm (Fin N),
      (S.filter fun b => ∀ j ∈ S, j ≠ b → π b < π j).card by simp only [R, card_filter]; rw [sum_comm]]
    simp [hkey, Fintype.card_perm]
  have hRa : R a = univ.filter fun π : Equiv.Perm (Fin N) => ∀ j ∈ T, π a < π j := by
    ext π; simp only [R, mem_filter, mem_univ, true_and, S]
    exact ⟨fun h j hj => h j (mem_insert_of_mem hj) fun h' => ha (h' ▸ hj),
      fun h j hj hja => (mem_insert.mp hj).elim (absurd · hja) (h j)⟩
  rw [← hRa, ← htot, sum_congr rfl hcard, sum_const, smul_eq_mul, card_insert_of_notMem ha]

private lemma card_last {N : ℕ} (a : Fin N) (T : Finset (Fin N)) (ha : a ∉ T) :
    (T.card + 1) * (univ.filter fun π : Equiv.Perm (Fin N) => ∀ j ∈ T, π j < π a).card =
      N.factorial := by
  rw [← card_first a T ha]; congr 1
  refine card_equiv (Equiv.mulLeft Fin.revPerm) fun π => ?_
  simp only [mem_filter, mem_univ, true_and]
  show (∀ j ∈ T, π j < π a) ↔
    ∀ j ∈ T, (Fin.revPerm : Equiv.Perm (Fin N)) (π a) < (Fin.revPerm : Equiv.Perm (Fin N)) (π j)
  simp [Fin.rev_lt_rev]

private lemma card_first_real {N : ℕ} (a : Fin N) (T : Finset (Fin N)) (ha : a ∉ T) :
    ((univ.filter fun π : Equiv.Perm (Fin N) => ∀ j ∈ T, π a < π j).card : ℝ) =
      (N.factorial : ℝ) / ((T.card : ℝ) + 1) := by
  rw [eq_div_iff (by positivity)]
  have h : ((T.card + 1 : ℕ) : ℝ) *
      ((univ.filter fun π : Equiv.Perm (Fin N) => ∀ j ∈ T, π a < π j).card : ℝ) = (N.factorial : ℝ) := by
    exact_mod_cast card_first a T ha
  push_cast at h; linarith

private lemma card_last_real {N : ℕ} (a : Fin N) (T : Finset (Fin N)) (ha : a ∉ T) :
    ((univ.filter fun π : Equiv.Perm (Fin N) => ∀ j ∈ T, π j < π a).card : ℝ) =
      (N.factorial : ℝ) / ((T.card : ℝ) + 1) := by
  rw [eq_div_iff (by positivity)]
  have h : ((T.card + 1 : ℕ) : ℝ) *
      ((univ.filter fun π : Equiv.Perm (Fin N) => ∀ j ∈ T, π j < π a).card : ℝ) = (N.factorial : ℝ) := by
    exact_mod_cast card_last a T ha
  push_cast at h; linarith

private lemma card_first_two {N : ℕ} (a b : Fin N) (T : Finset (Fin N)) (ha : a ∉ T) (hb : b ∉ T)
    (hab : a ≠ b) :
    ((univ.filter fun π : Equiv.Perm (Fin N) => π b < π a ∧ ∀ j ∈ T, π a < π j).card : ℝ) =
      (N.factorial : ℝ) / (((T.card : ℝ) + 1) * ((T.card : ℝ) + 2)) := by
  have ha' : a ∉ insert b T := fun h => (mem_insert.mp h).elim hab ha
  have h1 := card_first_real a T ha
  have h2 := card_first_real a (insert b T) ha'
  rw [card_insert_of_notMem hb] at h2
  have hpart : (univ.filter fun π : Equiv.Perm (Fin N) => ∀ j ∈ T, π a < π j).card =
      (univ.filter fun π : Equiv.Perm (Fin N) => π b < π a ∧ ∀ j ∈ T, π a < π j).card +
      (univ.filter fun π : Equiv.Perm (Fin N) => ∀ j ∈ insert b T, π a < π j).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext π; simp only [mem_filter, mem_univ, true_and, mem_union, mem_insert, forall_eq_or_imp]
      exact ⟨fun h => (lt_or_gt_of_ne fun h' : π b = π a => hab (π.injective h').symm).elim
        (fun h3 => Or.inl ⟨h3, h⟩) (fun h3 => Or.inr ⟨h3, h⟩), by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h⟩
    · rw [disjoint_left]; intro π h3 h4
      simp only [mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp] at h3 h4
      exact absurd h3.1 (not_lt.mpr h4.1.le)
  have hp' : ((univ.filter fun π : Equiv.Perm (Fin N) => ∀ j ∈ T, π a < π j).card : ℝ) =
      ((univ.filter fun π : Equiv.Perm (Fin N) => π b < π a ∧ ∀ j ∈ T, π a < π j).card : ℝ) +
      ((univ.filter fun π : Equiv.Perm (Fin N) => ∀ j ∈ insert b T, π a < π j).card : ℝ) := by
    exact_mod_cast hpart
  rw [h1, h2] at hp'; push_cast at hp'
  rw [show (T.card : ℝ) + 1 + 1 = (T.card : ℝ) + 2 by ring] at hp'
  have hsub : ((univ.filter fun π : Equiv.Perm (Fin N) => π b < π a ∧ ∀ j ∈ T, π a < π j).card : ℝ) =
      (N.factorial : ℝ) / ((T.card : ℝ) + 1) - (N.factorial : ℝ) / ((T.card : ℝ) + 2) := by linarith
  have ht1 : ((T.card : ℝ) + 1) ≠ 0 := ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) T.card])
  have ht2 : ((T.card : ℝ) + 2) ≠ 0 := ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) T.card])
  rw [hsub]; field_simp; ring

private lemma integral_I (f : ℝ → ℝ) : ∫ t : I, f t = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe f

private lemma integral_I_pow (N : ℕ) : ∫ t : I, (t : ℝ) ^ N = 1 / ((N : ℝ) + 1) := by
  rw [integral_I (fun t => t ^ N), integral_pow]; simp

private lemma integral_I_one_sub_pow (N : ℕ) : ∫ t : I, (1 - (t : ℝ)) ^ N = 1 / ((N : ℝ) + 1) := by
  rw [integral_I (fun t => (1 - t) ^ N), intervalIntegral.integral_comp_sub_left (fun t => t ^ N) 1,
    integral_pow]; simp

private lemma integrable_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → ℝ} (hf : Continuous f) : Integrable f ν :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

private lemma integral_I_mul_one_sub_pow (N : ℕ) :
    ∫ t : I, (t : ℝ) * (1 - (t : ℝ)) ^ N = 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
  simp only [show ∀ t : I, (t : ℝ) * (1 - (t : ℝ)) ^ N = (1 - (t : ℝ)) ^ N - (1 - (t : ℝ)) ^ (N + 1)
    from fun t => by ring]
  rw [integral_sub (integrable_of_continuous (by fun_prop)) (integrable_of_continuous (by fun_prop)),
    integral_I_one_sub_pow, integral_I_one_sub_pow]
  push_cast; field_simp; ring

/-- Unified worker expansion for an arbitrary forced-ahead set `B` disjoint from `S`. -/
private lemma sum_perm_prod_gen {n : ℕ} (S B : Finset (Fin n)) (a : Fin n)
    (haS : a ∉ S) (haB : a ∉ B) (hSB : Disjoint S B) (c : Fin n → ℝ) :
    ∑ ρ : Equiv.Perm (Fin n), (if ∀ b ∈ B, ρ b < ρ a then (1 : ℝ) else 0) *
        ∏ i ∈ S, (if ρ i < ρ a then 1 - c i else 1) =
      (n.factorial : ℝ) * ∫ y : I, (y : ℝ) ^ B.card * ∏ i ∈ S, (1 - c i * (y : ℝ)) := by
  have hQ (ρ : Equiv.Perm (Fin n)) :
      (if ∀ b ∈ B, ρ b < ρ a then (1 : ℝ) else 0) * ∏ i ∈ S, (if ρ i < ρ a then 1 - c i else 1) =
      ∑ T ∈ S.powerset, (∏ i ∈ T, (-c i)) * (if ∀ i ∈ T ∪ B, ρ i < ρ a then 1 else 0) := by
    rw [show ∏ i ∈ S, (if ρ i < ρ a then 1 - c i else 1) =
      ∏ i ∈ S, (1 + if ρ i < ρ a then -c i else 0) from prod_congr rfl fun _ _ => by split_ifs <;> ring,
      prod_one_add, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_ite_zero]; simp only [mem_union]
    by_cases h1 : ∀ b ∈ B, ρ b < ρ a
    · by_cases h2 : ∀ i ∈ T, ρ i < ρ a
      · rw [if_pos h1, if_pos h2, if_pos fun i hi => hi.elim (h2 i) (h1 i)]; ring
      · rw [if_pos h1, if_neg h2, if_neg fun h => h2 fun i hi => h i (Or.inl hi)]; ring
    · rw [if_neg h1, zero_mul, if_neg fun h => h1 fun b hb => h b (Or.inr hb), mul_zero]
  have hint : ∫ y : I, (y : ℝ) ^ B.card * ∏ i ∈ S, (1 - c i * (y : ℝ)) =
      ∑ T ∈ S.powerset, (∏ i ∈ T, (-c i)) * (1 / ((T.card + B.card : ℝ) + 1)) := by
    simp only [show ∀ y : I, (y : ℝ) ^ B.card * ∏ i ∈ S, (1 - c i * (y : ℝ)) =
      ∑ T ∈ S.powerset, (∏ i ∈ T, (-c i)) * (y : ℝ) ^ (T.card + B.card) from fun y => by
        simp only [show ∀ i, 1 - c i * (y : ℝ) = 1 + (-c i) * y from fun _ => by ring]
        rw [prod_one_add, mul_sum]
        refine sum_congr rfl fun T _ => ?_
        rw [prod_mul_distrib, prod_const, pow_add]; ring]
    rw [integral_finsetSum _ fun _ _ => integrable_of_continuous (by fun_prop)]
    refine sum_congr rfl fun T _ => ?_
    rw [integral_const_mul, integral_I_pow]; push_cast; rfl
  simp only [hQ]; rw [sum_comm, hint, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have hTS := mem_powerset.mp hT
  have haTB : a ∉ T ∪ B := fun h => (mem_union.mp h).elim (fun h1 => haS (hTS h1)) haB
  have hTB : (T ∪ B).card = T.card + B.card := card_union_of_disjoint (Disjoint.mono_left hTS hSB)
  rw [← mul_sum, sum_boole, card_last_real a (T ∪ B) haTB, hTB]; push_cast; ring

end CountingAndIntegrals

/- ### Part 2: Unified Knuth–Pittel / pair integrals and profile equivalence -/

section UnifiedIntegrals

private def profileEquiv (n m : ℕ) :
    Profile n m ≃ (Fin n → Equiv.Perm (Fin m)) × (Fin m → Equiv.Perm (Fin n)) where
  toFun p := (p.firmRank, p.workerRank)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_profile (n m : ℕ) : Fintype.card (Profile n m) = m.factorial ^ n * n.factorial ^ m := by
  rw [Fintype.card_congr (profileEquiv n m)]; simp [Fintype.card_perm]

private lemma numStableMatchings_eq {n m : ℕ} (p : Profile n m) :
    numStableMatchings p = (univ.filter fun μ : Matching n m => IsStable p μ).card :=
  Fintype.card_subtype _

/-- The firm-side integral with exponent `e'` on `t` and `d` on `1 - t`. -/
private noncomputable def hh {n : ℕ} (d e' : ℕ) (y : Fin n → I) (i : Fin n) : ℝ :=
  ∫ t : I, (t : ℝ) ^ e' * (1 - (t : ℝ)) ^ d * ∏ k ∈ univ.erase i, (1 - (t : ℝ) * (y k : ℝ))

/-- Unified integrand with exponents `e` on firms and workers (recovers Knuth–Pittel at `e = 0`). -/
private noncomputable def KPe (n d : ℕ) (e : Fin n → ℕ) (x : Fin n → I) : ℝ :=
  (∏ i, (x i : ℝ) ^ e i) * ((∏ i, (1 - (x i : ℝ))) ^ d *
    ∏ k, ∫ y : I, (y : ℝ) ^ e k * ∏ i ∈ univ.erase k, (1 - (x i : ℝ) * (y : ℝ)))

private lemma integral_KPe_eq (n d : ℕ) (e : Fin n → ℕ) :
    ∫ x : Fin n → I, KPe n d e x =
      ∫ y : Fin n → I, (∏ k, (y k : ℝ) ^ e k) * ∏ i, hh d (e i) y i := by
  let F : (Fin n → I) → (Fin n → I) → ℝ := fun x y =>
    (∏ k, (y k : ℝ) ^ e k) * ∏ i, ((x i : ℝ) ^ e i * (1 - (x i : ℝ)) ^ d *
      ∏ k ∈ univ.erase i, (1 - (x i : ℝ) * (y k : ℝ)))
  have hKP (x : Fin n → I) : KPe n d e x = ∫ y : Fin n → I, F x y := by
    have h1 (y : Fin n → I) : F x y = (∏ i, (x i : ℝ) ^ e i) *
        ((∏ i, (1 - (x i : ℝ))) ^ d * ∏ k, ((y k : ℝ) ^ e k *
          ∏ i ∈ univ.erase k, (1 - (x i : ℝ) * (y k : ℝ)))) := by
      have hcomm : ∏ i, ∏ k ∈ univ.erase i, (1 - (x i : ℝ) * (y k : ℝ)) =
          ∏ k, ∏ i ∈ univ.erase k, (1 - (x i : ℝ) * (y k : ℝ)) :=
        prod_comm' fun i k => by simp [ne_comm]
      dsimp only [F]; simp only [prod_mul_distrib, prod_pow, hcomm]; ring
    simp only [h1]; rw [integral_const_mul, integral_const_mul, KPe]
    congr 2; exact (integral_fintype_prod_volume_eq_prod
      (fun k (t : I) => (t : ℝ) ^ e k * ∏ i ∈ univ.erase k, (1 - (x i : ℝ) * (t : ℝ)))).symm
  have hint : Integrable (Function.uncurry F) (volume.prod volume) :=
    integrable_of_continuous (show Continuous fun z : (Fin n → I) × (Fin n → I) => F z.1 z.2 by
      dsimp only [F]; fun_prop)
  simp only [hKP]; rw [integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only [F]; rw [integral_const_mul]; congr 1
  exact integral_fintype_prod_volume_eq_prod
    (fun i (t : I) => (t : ℝ) ^ e i * (1 - (t : ℝ)) ^ d * ∏ k ∈ univ.erase i, (1 - (t : ℝ) * (y k : ℝ)))

private lemma hh_nonneg {n : ℕ} (d e' : ℕ) (y : Fin n → I) (i : Fin n) : 0 ≤ hh d e' y i :=
  integral_nonneg fun t => mul_nonneg
    (mul_nonneg (pow_nonneg t.2.1 _) (pow_nonneg (sub_nonneg.mpr t.2.2) _))
    (prod_nonneg fun k _ => sub_nonneg.mpr (mul_le_one₀ t.2.2 (y k).2.1 (y k).2.2))

end UnifiedIntegrals

/- ### Part 3: First moment — Knuth–Pittel formula and upper bound `10 n / log n` -/

section FirstMoment

private noncomputable def threat {n m : ℕ} (μ : Matching n m)
    (w : Fin m → Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin m) :=
  univ.filter fun j => μ i ≠ j ∧ ∀ k, μ k = j → w j i < w j k

private lemma isStable_iff {n m : ℕ} (p : Profile n m) (μ : Matching n m) :
    IsStable p μ ↔ ∀ i, ∀ j ∈ threat μ p.workerRank i, p.firmRank i (μ i) < p.firmRank i j := by
  constructor
  · intro h i j hj
    simp only [threat, mem_filter, mem_univ, true_and] at hj
    have h2 : ¬ p.firmRank i j < p.firmRank i (μ i) := fun hlt => h i j ⟨hj.1, hlt, hj.2⟩
    exact lt_of_le_of_ne (not_lt.mp h2) fun heq => hj.1 ((p.firmRank i).injective heq)
  · intro h i j ⟨hne, hlt, hw⟩
    exact absurd hlt (not_lt.mpr (h i j (by simp only [threat, mem_filter, mem_univ, true_and]; exact ⟨hne, hw⟩)).le)

private lemma card_stable {n m : ℕ} (μ : Matching n m) :
    (univ.filter fun p : Profile n m => IsStable p μ).card =
      ∑ w : Fin m → Equiv.Perm (Fin n), ∏ i : Fin n,
        (univ.filter fun π : Equiv.Perm (Fin m) => ∀ j ∈ threat μ w i, π (μ i) < π j).card := by
  rw [card_filter, ← (profileEquiv n m).symm.sum_comp, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun w _ => ?_
  rw [← card_filter, ← Fintype.card_piFinset]; congr 1; ext f
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  exact isStable_iff ((profileEquiv n m).symm (f, w)) μ

private noncomputable def Q {n m : ℕ} (μ : Matching n m) (x : Fin n → ℝ) (j : Fin m)
    (ρ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ i : Fin n, if (μ i ≠ j ∧ ∀ k, μ k = j → ρ i < ρ k) then 1 - x i else 1

private lemma prod_pow_threat {n m : ℕ} (μ : Matching n m) (x : Fin n → ℝ)
    (w : Fin m → Equiv.Perm (Fin n)) :
    ∏ i : Fin n, (1 - x i) ^ (threat μ w i).card = ∏ j : Fin m, Q μ x j (w j) := by
  unfold Q; rw [Finset.prod_comm]; exact prod_congr rfl fun i _ => by rw [← prod_const, threat, prod_filter]

private lemma sum_Q_matched {n m : ℕ} (μ : Matching n m) (x : Fin n → ℝ) (k : Fin n) :
    ∑ ρ : Equiv.Perm (Fin n), Q μ x (μ k) ρ =
      (n.factorial : ℝ) * ∫ y : I, ∏ i ∈ univ.erase k, (1 - x i * (y : ℝ)) := by
  have h := sum_perm_prod_gen (univ.erase k) ∅ k (notMem_erase k univ) (notMem_empty k)
    (disjoint_empty_right _) x
  simp only [notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte, one_mul, card_empty,
    pow_zero] at h
  rw [← h]; refine sum_congr rfl fun ρ _ => ?_
  unfold Q; rw [← mul_prod_erase univ _ (mem_univ k), if_neg (by simp), one_mul]
  refine prod_congr rfl fun i hi => ?_
  have hik : i ≠ k := ne_of_mem_erase hi
  have hcond : (μ i ≠ μ k ∧ ∀ k', μ k' = μ k → ρ i < ρ k') ↔ ρ i < ρ k :=
    ⟨fun h => h.2 k rfl, fun h => ⟨fun h' => hik (μ.injective h'), fun k' hk' => by rw [μ.injective hk']; exact h⟩⟩
  by_cases hc : ρ i < ρ k
  · rw [if_pos (hcond.mpr hc), if_pos hc]
  · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]

private lemma prod_sum_Q {n m : ℕ} (μ : Matching n m) (x : Fin n → I) :
    ∏ j : Fin m, ∑ ρ : Equiv.Perm (Fin n), Q μ (fun i => (x i : ℝ)) j ρ =
      (n.factorial : ℝ) ^ m * KPe n (m - n) (fun _ => 0) x := by
  have hnm : n ≤ m := by simpa using Fintype.card_le_of_embedding μ
  set s : Finset (Fin m) := univ.map μ
  rw [← prod_mul_prod_compl s]
  have h1 : ∏ j ∈ s, ∑ ρ : Equiv.Perm (Fin n), Q μ (fun i => (x i : ℝ)) j ρ =
      (n.factorial : ℝ) ^ n * ∏ k, ∫ y : I, ∏ i ∈ univ.erase k, (1 - (x i : ℝ) * (y : ℝ)) := by
    rw [prod_map]; simp only [sum_Q_matched, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have h2 : ∏ j ∈ sᶜ, ∑ ρ : Equiv.Perm (Fin n), Q μ (fun i => (x i : ℝ)) j ρ =
      ((n.factorial : ℝ) * ∏ i, (1 - (x i : ℝ))) ^ (m - n) := by
    have hc : sᶜ.card = m - n := by rw [card_compl, card_map, card_univ, Fintype.card_fin, Fintype.card_fin]
    rw [← hc, ← prod_const]; refine prod_congr rfl fun j hj => ?_
    have hj' : ∀ k, μ k ≠ j := fun k hk => (mem_compl.mp hj) (mem_map.mpr ⟨k, mem_univ k, hk⟩)
    have hQ : ∀ ρ : Equiv.Perm (Fin n), Q μ (fun i => (x i : ℝ)) j ρ = ∏ i, (1 - (x i : ℝ)) := fun ρ =>
      prod_congr rfl fun i _ => if_pos ⟨hj' i, fun k hk => absurd hk (hj' k)⟩
    simp [hQ, Fintype.card_perm]
  rw [h1, h2, KPe]; simp only [pow_zero, one_mul, prod_const_one, mul_pow]
  rw [show (n.factorial : ℝ) ^ m = (n.factorial : ℝ) ^ n * (n.factorial : ℝ) ^ (m - n) by
    rw [← pow_add, Nat.add_sub_cancel' hnm]]; ring

private lemma expected_eq (n m : ℕ) :
    expectedNumStableMatchings n m =
      (m.descFactorial n : ℝ) * ∫ y : Fin n → I, ∏ i, hh (m - n) 0 y i := by
  have hcard_st (μ : Matching n m) :
      ((univ.filter fun p : Profile n m => IsStable p μ).card : ℝ) =
        (m.factorial : ℝ) ^ n * (n.factorial : ℝ) ^ m * ∫ x : Fin n → I, KPe n (m - n) (fun _ => 0) x := by
    have hprod (w : Fin m → Equiv.Perm (Fin n)) :
        ∏ i : Fin n, ((univ.filter fun π : Equiv.Perm (Fin m) =>
          ∀ j ∈ threat μ w i, π (μ i) < π j).card : ℝ) =
          (m.factorial : ℝ) ^ n * ∫ x : Fin n → I, ∏ j : Fin m, Q μ (fun i => (x i : ℝ)) j (w j) := by
      have hfirm (i : Fin n) :
          ((univ.filter fun π : Equiv.Perm (Fin m) => ∀ j ∈ threat μ w i, π (μ i) < π j).card : ℝ) =
            (m.factorial : ℝ) * ∫ t : I, (1 - (t : ℝ)) ^ (threat μ w i).card := by
        rw [card_first_real (μ i) (threat μ w i) (by simp [threat]), integral_I_one_sub_pow]; ring
      simp only [hfirm, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]; congr 1
      rw [← integral_fintype_prod_volume_eq_prod (fun i (t : I) => (1 - (t : ℝ)) ^ (threat μ w i).card)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => prod_pow_threat μ (fun i => (x i : ℝ)) w)
    rw [card_stable]; push_cast; simp only [hprod]
    rw [← mul_sum, ← integral_finsetSum _ fun w _ => by
      rw [show (fun x : Fin n → I => ∏ j : Fin m, Q μ (fun i => (x i : ℝ)) j (w j)) =
        fun x => ∏ i : Fin n, (1 - (x i : ℝ)) ^ (threat μ w i).card from
        funext fun x => (prod_pow_threat μ (fun i => (x i : ℝ)) w).symm]
      exact integrable_of_continuous (by fun_prop)]
    rw [mul_assoc]; congr 1; rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [← prod_sum_Q μ x, Fintype.prod_sum])
  have h1 : expectedNumStableMatchings n m =
      (Fintype.card (Profile n m) : ℝ)⁻¹ * ∑ μ : Matching n m,
        ((univ.filter fun p : Profile n m => IsStable p μ).card : ℝ) := by
    unfold expectedNumStableMatchings uniformProfile
    rw [PMF.integral_eq_sum, mul_sum]
    have h2 : ∑ p : Profile n m, (numStableMatchings p : ℝ) =
        ∑ μ : Matching n m, ((univ.filter fun p : Profile n m => IsStable p μ).card : ℝ) := by
      simp only [numStableMatchings_eq, card_filter]; push_cast; exact sum_comm
    rw [← mul_sum, ← h2, mul_sum]; exact sum_congr rfl fun p _ => by simp [PMF.uniformOfFintype_apply]
  rw [h1]; simp only [hcard_st, sum_const, card_univ, nsmul_eq_mul]
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, card_profile, integral_KPe_eq]
  simp only [pow_zero, prod_const_one, one_mul]; push_cast
  have hP : (0 : ℝ) < (m.factorial : ℝ) ^ n * (n.factorial : ℝ) ^ m := by positivity
  field_simp

private noncomputable def aa {n : ℕ} (y : Fin n → I) : ℝ := 1 + ∑ k, (y k : ℝ)

private lemma aa_sub {n : ℕ} (y : Fin n → I) (i : Fin n) :
    aa y - (y i : ℝ) = 1 + ∑ k ∈ univ.erase i, (y k : ℝ) := by
  unfold aa; rw [← add_sum_erase univ _ (mem_univ i)]; ring

private lemma one_le_aa_sub {n : ℕ} (y : Fin n → I) (i : Fin n) : 1 ≤ aa y - (y i : ℝ) := by
  rw [aa_sub]; linarith [sum_nonneg fun k (_ : k ∈ univ.erase i) => (y k).2.1]

private lemma one_le_aa {n : ℕ} (y : Fin n → I) : 1 ≤ aa y := by
  unfold aa; linarith [sum_nonneg fun k (_ : k ∈ univ) => (y k).2.1]

private lemma aa_pos {n : ℕ} (y : Fin n → I) : 0 < aa y := lt_of_lt_of_le one_pos (one_le_aa y)

private lemma continuous_aa {n : ℕ} : Continuous fun y : Fin n → I => aa y := by unfold aa; fun_prop

private lemma hasDerivAt_exp_neg_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-(c * s))) (-c * Real.exp (-(c * t))) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(c * s)) (-c) t := by
    simpa [mul_comm] using (hasDerivAt_id t).neg.mul_const c
  simpa [mul_comm] using h1.exp

private lemma integral_I_exp_neg (c : ℝ) (hc : 0 < c) :
    ∫ t : I, Real.exp (-(c * (t : ℝ))) = (1 - Real.exp (-c)) / c := by
  rw [integral_I (fun t => Real.exp (-(c * t)))]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => -(Real.exp (-(c * s)) / c)) (Real.exp (-(c * t))) t := fun t _ => by
    refine (((hasDerivAt_exp_neg_mul c t).div_const c).neg).congr_deriv ?_; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [Real.exp_zero]; ring

private lemma prod_h_one_le {n : ℕ} (y : Fin n → I) :
    ∏ i, hh 1 0 y i ≤ Real.exp 1 / aa y ^ n := by
  have hapos := aa_pos y
  have hcpos (i : Fin n) : 0 < aa y - (y i : ℝ) := lt_of_lt_of_le one_pos (one_le_aa_sub y i)
  have hle (i : Fin n) : hh 1 0 y i ≤ 1 / (aa y - (y i : ℝ)) := by
    have hint : ∫ t : I, Real.exp (-((aa y - (y i : ℝ)) * (t : ℝ))) ≤ 1 / (aa y - (y i : ℝ)) := by
      rw [integral_I_exp_neg _ (hcpos i), div_le_div_iff_of_pos_right (hcpos i)]
      linarith [Real.exp_pos (-(aa y - (y i : ℝ)))]
    refine le_trans ?_ hint
    unfold hh; refine integral_mono (integrable_of_continuous (by fun_prop))
      (integrable_of_continuous (by fun_prop)) fun t => ?_
    have hf0 (k : Fin n) : 0 ≤ 1 - (t : ℝ) * (y k : ℝ) := sub_nonneg.mpr (mul_le_one₀ t.2.2 (y k).2.1 (y k).2.2)
    have h2 : ∏ k ∈ univ.erase i, (1 - (t : ℝ) * (y k : ℝ)) ≤
        Real.exp (∑ k ∈ univ.erase i, -((t : ℝ) * (y k : ℝ))) := by
      rw [Real.exp_sum]
      exact prod_le_prod (fun k _ => hf0 k) fun k _ => by linarith [Real.add_one_le_exp (-((t : ℝ) * (y k : ℝ)))]
    simp only [pow_zero, one_mul, pow_one]
    calc (1 - (t : ℝ)) * ∏ k ∈ univ.erase i, (1 - (t : ℝ) * (y k : ℝ))
        ≤ Real.exp (-(t : ℝ)) * Real.exp (∑ k ∈ univ.erase i, -((t : ℝ) * (y k : ℝ))) :=
          mul_le_mul (by linarith [Real.add_one_le_exp (-(t : ℝ))]) h2 (prod_nonneg fun k _ => hf0 k) (Real.exp_pos _).le
      _ = Real.exp (-((aa y - (y i : ℝ)) * (t : ℝ))) := by
          rw [← Real.exp_add, aa_sub, sum_neg_distrib, ← mul_sum]; congr 1; ring
  have h5 : ∑ i, (y i : ℝ) / (aa y - (y i : ℝ)) ≤ 1 := by
    rcases le_total (∑ k, (y k : ℝ)) 1 with hs | hs
    · exact (sum_le_sum fun i _ => div_le_self (y i).2.1 (one_le_aa_sub y i)).trans hs
    · have hspos : 0 < ∑ k, (y k : ℝ) := by linarith
      calc ∑ i, (y i : ℝ) / (aa y - (y i : ℝ))
          ≤ ∑ i, (y i : ℝ) / (∑ k, (y k : ℝ)) :=
            sum_le_sum fun i _ => div_le_div_of_nonneg_left (y i).2.1 hspos (by unfold aa; linarith [(y i).2.2])
        _ = 1 := by rw [← sum_div, div_self hspos.ne']
  calc ∏ i, hh 1 0 y i ≤ ∏ i, (1 / (aa y - (y i : ℝ))) :=
        prod_le_prod (fun i _ => hh_nonneg 1 0 y i) (fun i _ => hle i)
    _ ≤ ∏ i, ((1 / aa y) * Real.exp ((y i : ℝ) / (aa y - (y i : ℝ)))) :=
        prod_le_prod (fun i _ => div_nonneg zero_le_one (hcpos i).le) fun i _ => by
          have hc := (hcpos i).ne'
          rw [show 1 / (aa y - (y i : ℝ)) = (1 / aa y) * ((y i : ℝ) / (aa y - (y i : ℝ)) + 1) by field_simp; ring]
          exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
    _ = (1 / aa y) ^ n * Real.exp (∑ i, (y i : ℝ) / (aa y - (y i : ℝ))) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Real.exp_sum]
    _ ≤ (1 / aa y) ^ n * Real.exp 1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h5) (by positivity)
    _ = Real.exp 1 / aa y ^ n := by rw [one_div, inv_pow]; ring

private lemma integral_pow_mul_exp_Ioi (q : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ q * Real.exp (-(r * t)) = (q.factorial : ℝ) / r ^ (q + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((q + 1 : ℕ) : ℝ)) (by positivity) hr
  rw [show (((q + 1 : ℕ) : ℝ) - 1) = (q : ℝ) by push_cast; ring] at h
  simp only [Real.rpow_natCast] at h; rw [h]; push_cast
  rw [Real.Gamma_nat_eq_factorial, one_div, inv_pow]; ring

private lemma integrableOn_pow_mul_exp (q : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ q * Real.exp (-(r * t))) (Set.Ioi 0) :=
  Integrable.of_integral_ne_zero (by rw [integral_pow_mul_exp_Ioi q hr]; positivity)

private lemma laplace {n : ℕ} (p : ℕ) (hp : 1 ≤ p) (f : Fin n → I → ℝ)
    (hf : ∀ j, Continuous (f j)) :
    ∫ y : Fin n → I, (∏ j, f j (y j)) / aa y ^ p =
      (1 / ((p - 1).factorial : ℝ)) * ∫ l in Set.Ioi (0 : ℝ),
        l ^ (p - 1) * Real.exp (-l) * ∏ j, ∫ t : I, f j t * Real.exp (-(l * (t : ℝ))) := by
  let Φ : (Fin n → I) → ℝ → ℝ := fun y l => (∏ j, f j (y j)) * (l ^ (p - 1) * Real.exp (-(aa y * l)))
  have hcontf : Continuous fun y : Fin n → I => ∏ j, f j (y j) :=
    continuous_finsetProd _ fun j _ => (hf j).comp (continuous_apply j)
  have hpt (y : Fin n → I) : (∏ j, f j (y j)) / aa y ^ p =
      (1 / ((p - 1).factorial : ℝ)) * ∫ l in Set.Ioi (0 : ℝ), Φ y l := by
    dsimp only [Φ]
    rw [integral_const_mul, integral_pow_mul_exp_Ioi (p - 1) (aa_pos y), Nat.sub_add_cancel hp]
    have : ((p - 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hint : Integrable (Function.uncurry Φ)
      ((volume : Measure (Fin n → I)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hdom := (integrable_of_continuous (ν := volume) hcontf.abs).mul_prod
      (show Integrable (fun t : ℝ => t ^ (p - 1) * Real.exp (-t)) (volume.restrict (Set.Ioi 0)) by
        simpa [IntegrableOn] using integrableOn_pow_mul_exp (p - 1) one_pos)
    have hae : ∀ᵐ z ∂((volume : Measure (Fin n → I)).prod (volume.restrict (Set.Ioi (0 : ℝ)))),
        z.2 ∈ Set.Ioi (0 : ℝ) := by
      rw [show (volume : Measure (Fin n → I)).prod (volume.restrict (Set.Ioi (0 : ℝ))) =
        ((volume : Measure (Fin n → I)).prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ)) by
          rw [← Measure.prod_restrict, Measure.restrict_univ]]
      exact (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)).mono fun _ hz => hz.2
    refine hdom.mono' (Continuous.aestronglyMeasurable ?_) ?_
    · have : Continuous fun z : (Fin n → I) × ℝ => ∏ j, f j (z.1 j) := hcontf.comp continuous_fst
      have : Continuous fun z : (Fin n → I) × ℝ => aa z.1 := continuous_aa.comp continuous_fst
      show Continuous fun z : (Fin n → I) × ℝ => (∏ j, f j (z.1 j)) * (z.2 ^ (p - 1) * Real.exp (-(aa z.1 * z.2)))
      fun_prop
    · filter_upwards [hae] with z hz
      have hl : 0 < z.2 := hz
      show ‖(∏ j, f j (z.1 j)) * (z.2 ^ (p - 1) * Real.exp (-(aa z.1 * z.2)))‖ ≤
        |∏ j, f j (z.1 j)| * (z.2 ^ (p - 1) * Real.exp (-z.2))
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ z.2 ^ (p - 1) * Real.exp (-(aa z.1 * z.2)) by positivity)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hl.le _)) (abs_nonneg _)
      nlinarith [one_le_aa z.1]
  simp only [hpt]; rw [integral_const_mul]; congr 1
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun l _ => ?_
  dsimp only [Φ]
  rw [← integral_fintype_prod_volume_eq_prod (fun j (t : I) => f j t * Real.exp (-(l * (t : ℝ)))), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have e1 : Real.exp (-(aa y * l)) = Real.exp (-l) * ∏ j, Real.exp (-(l * (y j : ℝ))) := by
    rw [← Real.exp_sum, ← Real.exp_add, sum_neg_distrib, ← mul_sum]; congr 1; unfold aa; ring
  dsimp only; rw [prod_mul_distrib]; linear_combination ((∏ j, f j (y j)) * l ^ (p - 1)) * e1

private lemma one_sub_exp_neg_mem {l : ℝ} (hl : 0 < l) :
    0 ≤ 1 - Real.exp (-l) ∧ 1 - Real.exp (-l) ≤ 1 :=
  ⟨by linarith [Real.exp_le_one_iff.mpr (by linarith : -l ≤ 0)], by linarith [Real.exp_pos (-l)]⟩

private lemma integrableOn_exp_neg : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) := by
  simpa using integrableOn_pow_mul_exp 0 one_pos

private lemma integrableOn_exp_mul_pow (N : ℕ) :
    IntegrableOn (fun l : ℝ => Real.exp (-l) * (1 - Real.exp (-l)) ^ N) (Set.Ioi 0) := by
  refine integrableOn_exp_neg.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun l hl => ?_
  have h := one_sub_exp_neg_mem (show (0 : ℝ) < l from hl)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg h.1 _))]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ h.1 h.2)

private lemma integral_exp_mul_pow_Ioi (N : ℕ) :
    ∫ l in Set.Ioi (0 : ℝ), Real.exp (-l) * (1 - Real.exp (-l)) ^ N = 1 / ((N : ℝ) + 1) := by
  have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ l ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun l : ℝ => (1 - Real.exp (-l)) ^ (N + 1) / ((N : ℝ) + 1))
        (Real.exp (-l) * (1 - Real.exp (-l)) ^ N) l := fun l _ => by
    have h1 : HasDerivAt (fun l : ℝ => 1 - Real.exp (-l)) (Real.exp (-l)) l := by
      simpa using ((hasDerivAt_neg l).exp).const_sub 1
    refine ((h1.pow (N + 1)).div_const ((N : ℝ) + 1)).congr_deriv ?_; push_cast; field_simp
  have htend : Tendsto (fun l : ℝ => (1 - Real.exp (-l)) ^ (N + 1) / ((N : ℝ) + 1)) atTop
      (𝓝 (1 / ((N : ℝ) + 1))) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero).pow
      (N + 1)).div_const ((N : ℝ) + 1)
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto
    (Continuous.continuousWithinAt (by fun_prop)) hderiv (integrableOn_exp_mul_pow N) htend

private lemma I0_le (N : ℕ) (hN : 1 ≤ N) (L : ℝ) (hL : 0 < L) :
    ∫ l in Set.Ioi (0 : ℝ), Real.exp (-l) * (1 - Real.exp (-l)) ^ N / l ≤
      2 / L * (1 / ((N : ℝ) + 1)) + (1 - Real.exp (-(L / 2))) ^ (N - 1) := by
  have hc0 : 0 ≤ 1 - Real.exp (-(L / 2)) := (one_sub_exp_neg_mem (by positivity)).1
  have hrhs : ∫ l in Set.Ioi (0 : ℝ), (2 / L * (Real.exp (-l) * (1 - Real.exp (-l)) ^ N) +
      Real.exp (-l) * (1 - Real.exp (-(L / 2))) ^ (N - 1)) =
      2 / L * (1 / ((N : ℝ) + 1)) + (1 - Real.exp (-(L / 2))) ^ (N - 1) := by
    rw [integral_add ((integrableOn_exp_mul_pow N).const_mul _) (integrableOn_exp_neg.mul_const _),
      integral_const_mul, integral_mul_const, integral_exp_mul_pow_Ioi,
      show ∫ l in Set.Ioi (0 : ℝ), Real.exp (-l) = 1 by simpa using integral_pow_mul_exp_Ioi 0 one_pos, one_mul]
  rw [← hrhs]
  refine integral_mono_of_nonneg
    ((ae_restrict_mem measurableSet_Ioi).mono fun l hl =>
      div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (one_sub_exp_neg_mem hl).1 _)) (le_of_lt hl))
    (((integrableOn_exp_mul_pow N).const_mul _).add (integrableOn_exp_neg.mul_const _))
    ((ae_restrict_mem measurableSet_Ioi).mono fun l hl => ?_)
  have hl0 : (0 : ℝ) < l := hl
  have h := one_sub_exp_neg_mem hl0
  rcases le_or_gt (L / 2) l with hcase | hcase
  · have h1 : Real.exp (-l) * (1 - Real.exp (-l)) ^ N / l ≤ 2 / L * (Real.exp (-l) * (1 - Real.exp (-l)) ^ N) := by
      rw [div_eq_mul_inv, mul_comm (2 / L)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (pow_nonneg h.1 _))
      rw [inv_le_comm₀ hl0 (by positivity), inv_div]; exact hcase
    linarith [mul_nonneg (Real.exp_pos (-l)).le (pow_nonneg hc0 (N - 1))]
  · have h1 : (1 - Real.exp (-l)) ^ N / l ≤ (1 - Real.exp (-(L / 2))) ^ (N - 1) := by
      rw [show (1 - Real.exp (-l)) ^ N = (1 - Real.exp (-l)) ^ (N - 1) * (1 - Real.exp (-l)) by
        rw [← pow_succ, Nat.sub_add_cancel hN], mul_div_assoc]
      calc (1 - Real.exp (-l)) ^ (N - 1) * ((1 - Real.exp (-l)) / l)
          ≤ (1 - Real.exp (-l)) ^ (N - 1) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hl0).mpr (by linarith [Real.add_one_le_exp (-l)])) (pow_nonneg h.1 _)
        _ ≤ (1 - Real.exp (-(L / 2))) ^ (N - 1) := by
            rw [mul_one]; exact pow_le_pow_left₀ h.1 (by linarith [Real.exp_le_exp.mpr (by linarith : -(L / 2) ≤ -l)]) _
    have h2 : 0 ≤ 2 / L * (Real.exp (-l) * (1 - Real.exp (-l)) ^ N) :=
      mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (pow_nonneg h.1 _))
    nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-l)).le,
      show Real.exp (-l) * (1 - Real.exp (-l)) ^ N / l = Real.exp (-l) * ((1 - Real.exp (-l)) ^ N / l) by ring]

private lemma expected_le (n : ℕ) (hn : 200000 ≤ n) :
    expectedNumStableMatchings n (n + 1) ≤ 10 * n / Real.log n := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (200000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 0 < Real.log n := Real.log_pos (by linarith)
  have hinv : ∫ y : Fin n → I, 1 / aa y ^ n = (1 / ((n - 1).factorial : ℝ)) *
      ∫ l in Set.Ioi (0 : ℝ), Real.exp (-l) * (1 - Real.exp (-l)) ^ n / l := by
    have h := laplace (n := n) n hn1 (fun _ _ => 1) (fun _ => continuous_const)
    simp only [prod_const_one, one_mul] at h; rw [h]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
    have hl0 : (0 : ℝ) < l := hl
    simp only [integral_I_exp_neg l hl0, prod_const, card_univ, Fintype.card_fin]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn1
    rw [Nat.add_sub_cancel_left, div_pow]; field_simp; ring
  have h1 : ∫ y : Fin n → I, ∏ i, hh 1 0 y i ≤ Real.exp 1 * ∫ y : Fin n → I, 1 / aa y ^ n := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun y => prod_nonneg fun i _ => hh_nonneg 1 0 y i)
      (integrable_of_continuous (continuous_const.mul (Continuous.div continuous_const
        (continuous_aa.pow n) fun y => (pow_pos (aa_pos y) n).ne')))
      (Filter.Eventually.of_forall fun y => by dsimp only; rw [mul_one_div]; exact prod_h_one_le y)
  have hdf : (n + 1).descFactorial n = (n + 1).factorial := by
    have h4 := Nat.factorial_mul_descFactorial (show n ≤ n + 1 by omega)
    simpa [Nat.add_sub_cancel_left] using h4
  have hfact : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * n * ((n - 1).factorial : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn1
    rw [Nat.add_sub_cancel_left, Nat.factorial_succ, show 1 + k = k + 1 by ring, Nat.factorial_succ]
    push_cast; ring
  have haux : expectedNumStableMatchings n (n + 1) ≤
      Real.exp 1 * n * (n + 1) * (2 / Real.log n * (1 / ((n : ℝ) + 1)) +
        (1 - Real.exp (-(Real.log n / 2))) ^ (n - 1)) := by
    rw [expected_eq, Nat.add_sub_cancel_left, hdf]
    calc ((n + 1).factorial : ℝ) * ∫ y : Fin n → I, ∏ i, hh 1 0 y i
        ≤ ((n + 1).factorial : ℝ) * (Real.exp 1 * ((1 / ((n - 1).factorial : ℝ)) *
            ∫ l in Set.Ioi (0 : ℝ), Real.exp (-l) * (1 - Real.exp (-l)) ^ n / l)) := by
          rw [← hinv]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.exp 1 * n * (n + 1) *
            ∫ l in Set.Ioi (0 : ℝ), Real.exp (-l) * (1 - Real.exp (-l)) ^ n / l := by
          rw [hfact]; have : (0 : ℝ) < ((n - 1).factorial : ℝ) := (by positivity); field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (I0_le n hn1 (Real.log n) hL) (by positivity)
  set x := Real.exp (-(Real.log n / 2))
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hxx : x * x = 1 / n := by
    dsimp only [x]; rw [← Real.exp_add, show -(Real.log n / 2) + -(Real.log n / 2) = -Real.log n by ring,
      Real.exp_neg, Real.exp_log hn0, one_div]
  have hxn : x * n = 1 / x := by
    have : x * x * n = 1 := by rw [hxx]; field_simp
    field_simp; linarith
  have hpow6 : (n : ℝ) ^ 3 / 720 ≤ Real.exp (1 / x) := by
    have h6 := Real.pow_div_factorial_le_exp (1 / x) (by positivity) 6
    have hs6 : (1 / x) ^ 6 = (n : ℝ) ^ 3 := by
      have h7 : (1 / x) ^ 2 = n := by rw [div_pow, one_pow, pow_two, hxx]; field_simp
      calc (1 / x) ^ 6 = ((1 / x) ^ 2) ^ 3 := by ring
        _ = (n : ℝ) ^ 3 := by rw [h7]
    rw [hs6, show ((Nat.factorial 6 : ℕ) : ℝ) = 720 by norm_num] at h6; exact h6
  have htail_pow : (1 - x) ^ (n - 1) ≤ Real.exp 1 * 720 / (n : ℝ) ^ 3 := by
    have h1 : (1 - x) ^ (n - 1) ≤ Real.exp (1 - 1 / x) := by
      have h2 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 - x) (show 1 - x ≤ Real.exp (-x) by linarith [Real.add_one_le_exp (-x)]) (n - 1)
      rw [← Real.exp_nat_mul] at h2
      refine h2.trans (Real.exp_le_exp.mpr ?_)
      rw [Nat.cast_sub hn1, Nat.cast_one]; nlinarith [hxn]
    rw [Real.exp_sub] at h1
    calc (1 - x) ^ (n - 1) ≤ Real.exp 1 / Real.exp (1 / x) := h1
      _ ≤ Real.exp 1 / ((n : ℝ) ^ 3 / 720) := div_le_div_of_nonneg_left (Real.exp_pos 1).le (by positivity) hpow6
      _ = Real.exp 1 * 720 / (n : ℝ) ^ 3 := by field_simp
  have he := Real.exp_one_lt_d9
  have htail : Real.exp 1 * n * (n + 1) * (1 - x) ^ (n - 1) ≤ 4 * n / Real.log n := by
    refine (mul_le_mul_of_nonneg_left htail_pow (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hL]
    have hLn : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hn0]
    have he2 : Real.exp 1 * Real.exp 1 ≤ 8 := by nlinarith [Real.exp_pos 1]
    calc Real.exp 1 * n * (n + 1) * (Real.exp 1 * 720) * Real.log n
        = (Real.exp 1 * Real.exp 1) * (n * (n + 1) * 720 * Real.log n) := by ring
      _ ≤ 8 * (n * (2 * n) * 720 * n) :=
          mul_le_mul he2 (mul_le_mul (by nlinarith) hLn hL.le (by positivity)) (by positivity) (by norm_num)
      _ ≤ 4 * n * (n : ℝ) ^ 3 := by nlinarith [show (0 : ℝ) < (n : ℝ) ^ 3 by positivity]
  have hmain : Real.exp 1 * n * (n + 1) * (2 / Real.log n * (1 / ((n : ℝ) + 1))) ≤ 6 * n / Real.log n := by
    rw [show Real.exp 1 * n * (n + 1) * (2 / Real.log n * (1 / ((n : ℝ) + 1))) = 2 * Real.exp 1 * n / Real.log n by field_simp,
      div_le_div_iff_of_pos_right hL]; nlinarith
  rw [mul_add] at haux; linarith [show 6 * (n : ℝ) / Real.log n + 4 * n / Real.log n = 10 * n / Real.log n by ring]

end FirstMoment

/- ### Part 4: Typed pairs, sufficient event, and second-moment lower bound `second_moment_ge` -/

section SecondMomentSetup

variable {n m : ℕ}

private structure Typed (A B : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) : Prop where
  disj : Disjoint A B
  mapA : ∀ i ∈ A, τ i ∈ A ∧ τ i ≠ i
  mapB : ∀ i ∈ B, τ i ∈ B ∧ τ i ≠ i
  fix : ∀ i, i ∉ A → i ∉ B → τ i = i

private lemma Typed.symm_fix {A B : Finset (Fin n)} {τ : Equiv.Perm (Fin n)} (h : Typed A B τ)
    {i : Fin n} (hiA : i ∉ A) (hiB : i ∉ B) : τ.symm i = i := by
  rw [Equiv.symm_apply_eq]; exact (h.fix i hiA hiB).symm

private lemma Typed.ne_of_mem {A B : Finset (Fin n)} {τ : Equiv.Perm (Fin n)} (h : Typed A B τ)
    {i : Fin n} (hi : i ∈ A ∪ B) : τ i ≠ i :=
  (mem_union.mp hi).elim (fun h1 => (h.mapA i h1).2) (fun h1 => (h.mapB i h1).2)

private lemma Typed.symm_ne_of_mem {A B : Finset (Fin n)} {τ : Equiv.Perm (Fin n)} (h : Typed A B τ)
    {i : Fin n} (hi : i ∈ A ∪ B) : τ.symm i ≠ i := fun h1 =>
  h.ne_of_mem hi ((Equiv.symm_apply_eq τ).mp h1).symm

private def secondMatching (μ : Matching n m) (τ : Equiv.Perm (Fin n)) : Matching n m :=
  τ.toEmbedding.trans μ

private noncomputable def wk (A : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (i : Fin n) : Fin n :=
  if i ∈ A then τ i else i

private noncomputable def bk (A : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (i : Fin n) : Fin n :=
  if i ∈ A then i else τ i

private noncomputable def phi (B : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (k : Fin n) : Fin n :=
  if k ∈ B then τ.symm k else k

private noncomputable def psi (B : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (k : Fin n) : Fin n :=
  if k ∈ B then k else τ.symm k

private noncomputable def threat2 (μ : Matching n m) (B : Finset (Fin n)) (τ : Equiv.Perm (Fin n))
    (w : Fin m → Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin m) :=
  univ.filter fun j => (∀ k, μ k ≠ j) ∨
    ∃ k, μ k = j ∧ k ≠ i ∧ k ≠ τ i ∧ w j i < w j (phi B τ k)

private def FirmOK (μ : Matching n m) (A B : Finset (Fin n)) (τ : Equiv.Perm (Fin n))
    (w : Fin m → Equiv.Perm (Fin n)) (i : Fin n) (π : Equiv.Perm (Fin m)) : Prop :=
  (∀ j ∈ threat2 μ B τ w i, π (μ (wk A τ i)) < π j) ∧
    (i ∈ A ∪ B → π (μ (bk A τ i)) < π (μ (wk A τ i)))

private def WOK (μ : Matching n m) (A B : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (j : Fin m)
    (ρ : Equiv.Perm (Fin n)) : Prop :=
  ∀ k, μ k = j → k ∈ A ∪ B → ρ (psi B τ k) < ρ (phi B τ k)

private def WorkerOK (μ : Matching n m) (A B : Finset (Fin n)) (τ : Equiv.Perm (Fin n))
    (w : Fin m → Equiv.Perm (Fin n)) : Prop :=
  ∀ k ∈ A ∪ B, w (μ k) (psi B τ k) < w (μ k) (phi B τ k)

private def Suff (p : Profile n m) (μ : Matching n m) (A B : Finset (Fin n))
    (τ : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, FirmOK μ A B τ p.workerRank i (p.firmRank i)) ∧ WorkerOK μ A B τ p.workerRank

private lemma suff_stable {A B : Finset (Fin n)} {τ : Equiv.Perm (Fin n)} (h : Typed A B τ)
    (p : Profile n m) (μ : Matching n m) (hs : Suff p μ A B τ) :
    IsStable p μ ∧ IsStable p (secondMatching μ τ) := by
  obtain ⟨hF, hW⟩ := hs
  constructor
  · intro i j ⟨hne, hlt, hw⟩
    have hle : p.firmRank i (μ i) ≤ p.firmRank i (μ (wk A τ i)) := by
      by_cases hiA : i ∈ A
      · have h1 := (hF i).2 (mem_union_left B hiA); simp only [bk, wk, if_pos hiA] at h1 ⊢; exact h1.le
      · simp [wk, hiA]
    have hlt2 := lt_of_lt_of_le hlt hle
    refine absurd hlt2 (not_lt.mpr ((hF i).1 j ?_).le)
    simp only [threat2, mem_filter, mem_univ, true_and]
    by_cases hj : ∀ k, μ k ≠ j
    · exact Or.inl hj
    · right; push Not at hj; obtain ⟨k, hk⟩ := hj
      have hki : k ≠ i := fun h' => hne (h' ▸ hk)
      have h3 := hw k hk
      refine ⟨k, hk, hki, fun hkτ => ?_, ?_⟩
      · by_cases hiA : i ∈ A
        · simp only [wk, if_pos hiA] at hlt2; rw [← hk, hkτ] at hlt2; exact lt_irrefl _ hlt2
        · have hiB : i ∈ B := by_contra fun hiB => hki (hkτ.trans (h.fix i hiA hiB))
          have hkB : k ∈ B := hkτ ▸ (h.mapB i hiB).1
          have h1 := hW k (mem_union_right A hkB); simp only [psi, phi, if_pos hkB] at h1
          rw [show τ.symm k = i by rw [hkτ, Equiv.symm_apply_apply], hk] at h1; exact lt_asymm h1 h3
      · by_cases hkB : k ∈ B
        · have h1 := hW k (mem_union_right A hkB); simp only [psi, phi, if_pos hkB] at h1 ⊢
          rw [hk] at h1; exact lt_trans h3 h1
        · simpa [phi, hkB] using h3
  · intro i j ⟨hne, hlt, hw⟩
    change μ (τ i) ≠ j at hne; change p.firmRank i j < p.firmRank i (μ (τ i)) at hlt
    have hle : p.firmRank i (μ (τ i)) ≤ p.firmRank i (μ (wk A τ i)) := by
      by_cases hiA : i ∈ A
      · simp [wk, hiA]
      · by_cases hiB : i ∈ B
        · have h1 := (hF i).2 (mem_union_right A hiB); simp only [bk, wk, if_neg hiA] at h1 ⊢; exact h1.le
        · simp [wk, hiA, h.fix i hiA hiB]
    have hlt2 := lt_of_lt_of_le hlt hle
    refine absurd hlt2 (not_lt.mpr ((hF i).1 j ?_).le)
    simp only [threat2, mem_filter, mem_univ, true_and]
    by_cases hj : ∀ k, μ k ≠ j
    · exact Or.inl hj
    · right; push Not at hj; obtain ⟨k, hk⟩ := hj
      have hkτ : k ≠ τ i := fun h' => hne (h' ▸ hk)
      have h3 := hw (τ.symm k) (by change μ (τ (τ.symm k)) = j; rwa [Equiv.apply_symm_apply])
      refine ⟨k, hk, fun hki => ?_, hkτ, ?_⟩
      · by_cases hiA : i ∈ A
        · have hiB : i ∉ B := Finset.disjoint_left.mp h.disj hiA
          have h1 := hW i (mem_union_left B hiA); simp only [psi, phi, if_neg hiB] at h1
          rw [hki] at hk h3; rw [hk] at h1; exact lt_asymm h1 h3
        · simp only [wk, if_neg hiA] at hlt2; rw [← hk, hki] at hlt2; exact lt_irrefl _ hlt2
      · by_cases hkB : k ∈ B
        · simpa [phi, hkB] using h3
        · by_cases hkA : k ∈ A
          · have h1 := hW k (mem_union_left B hkA); simp only [psi, phi, if_neg hkB] at h1 ⊢
            rw [hk] at h1; exact lt_trans h3 h1
          · simp only [phi, if_neg hkB]; rwa [h.symm_fix hkA hkB] at h3

private noncomputable def Q2 (μ : Matching n m) (B : Finset (Fin n)) (τ : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) (j : Fin m) (ρ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ i : Fin n, if ((∀ k, μ k ≠ j) ∨
    ∃ k, μ k = j ∧ k ≠ i ∧ k ≠ τ i ∧ ρ i < ρ (phi B τ k)) then 1 - x i else 1

private noncomputable def RR (μ : Matching n m) (A B : Finset (Fin n)) (τ : Equiv.Perm (Fin n))
    (c : Fin n → ℝ) (j : Fin m) : ℝ :=
  ∑ ρ : Equiv.Perm (Fin n), (if WOK μ A B τ j ρ then (1 : ℝ) else 0) * Q2 μ B τ c j ρ

private noncomputable def JJ (n d : ℕ) (D : Finset (Fin n)) : ℝ :=
  ∫ y : Fin n → I, (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) *
    ∏ i, hh d (if i ∈ D then 1 else 0) y i

private lemma card_suff_ge {A B : Finset (Fin n)} {τ : Equiv.Perm (Fin n)} (h : Typed A B τ)
    (μ : Matching n m) :
    (m.factorial : ℝ) ^ n * (n.factorial : ℝ) ^ m * JJ n (m - n) (A ∪ B) ≤
      ((univ.filter fun p : Profile n m => Suff p μ A B τ).card : ℝ) := by
  have hnot_t2 (w : Fin m → Equiv.Perm (Fin n)) (i k₀ : Fin n) (hk₀ : k₀ = i ∨ k₀ = τ i) :
      μ k₀ ∉ threat2 μ B τ w i := fun hmem => by
    rcases (mem_filter.mp hmem).2 with h1 | ⟨k, hk, hki, hkτ, _⟩
    · exact h1 k₀ rfl
    · have := μ.injective hk; subst this; exact hk₀.elim hki hkτ
  have hfirm (w : Fin m → Equiv.Perm (Fin n)) (i : Fin n) :
      ((univ.filter fun π : Equiv.Perm (Fin m) => FirmOK μ A B τ w i π).card : ℝ) =
        (m.factorial : ℝ) * ∫ t : I, (t : ℝ) ^ (if i ∈ A ∪ B then 1 else 0) *
          (1 - (t : ℝ)) ^ (threat2 μ B τ w i).card := by
    have ha := hnot_t2 w i (wk A τ i) (by unfold wk; split_ifs <;> simp)
    have hb := hnot_t2 w i (bk A τ i) (by unfold bk; split_ifs <;> simp)
    by_cases hi : i ∈ A ∪ B
    · have hab : μ (wk A τ i) ≠ μ (bk A τ i) := fun h2 => by
        have h1 := h.ne_of_mem hi; have h3 := μ.injective h2
        unfold wk bk at h3; split_ifs at h3 <;> [exact h1 h3; exact h1 h3.symm]
      have hset : (univ.filter fun π : Equiv.Perm (Fin m) => FirmOK μ A B τ w i π) =
          univ.filter fun π : Equiv.Perm (Fin m) => π (μ (bk A τ i)) < π (μ (wk A τ i)) ∧
            ∀ j ∈ threat2 μ B τ w i, π (μ (wk A τ i)) < π j := by
        ext π; rw [mem_filter, mem_filter]; simp only [mem_univ, true_and, FirmOK]
        exact ⟨fun h2 => ⟨h2.2 hi, h2.1⟩, fun h2 => ⟨h2.2, fun _ => h2.1⟩⟩
      rw [hset, card_first_two _ _ _ ha hb hab, if_pos hi]; simp only [pow_one]; rw [integral_I_mul_one_sub_pow]; ring
    · have hset : (univ.filter fun π : Equiv.Perm (Fin m) => FirmOK μ A B τ w i π) =
          univ.filter fun π : Equiv.Perm (Fin m) => ∀ j ∈ threat2 μ B τ w i, π (μ (wk A τ i)) < π j := by
        ext π; rw [mem_filter, mem_filter]; simp only [mem_univ, true_and, FirmOK]
        exact ⟨fun h2 => h2.1, fun h2 => ⟨h2, fun h3 => absurd h3 hi⟩⟩
      rw [hset, card_first_real _ _ ha, if_neg hi]; simp only [pow_zero, one_mul]; rw [integral_I_one_sub_pow]; ring
  have hpow2 (x : Fin n → ℝ) (w : Fin m → Equiv.Perm (Fin n)) :
      ∏ i : Fin n, (1 - x i) ^ (threat2 μ B τ w i).card = ∏ j : Fin m, Q2 μ B τ x j (w j) := by
    unfold Q2; rw [Finset.prod_comm]; exact prod_congr rfl fun i _ => by rw [← prod_const, threat2, prod_filter]
  have hcsuff : (univ.filter fun p : Profile n m => Suff p μ A B τ).card =
      ∑ w : Fin m → Equiv.Perm (Fin n), (if WorkerOK μ A B τ w then 1 else 0) *
        ∏ i : Fin n, (univ.filter fun π : Equiv.Perm (Fin m) => FirmOK μ A B τ w i π).card := by
    rw [card_filter, ← (profileEquiv n m).symm.sum_comp, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun w _ => ?_
    by_cases hW : WorkerOK μ A B τ w
    · rw [if_pos hW, one_mul, ← card_filter, ← Fintype.card_piFinset]; congr 1; ext f
      rw [mem_filter, Fintype.mem_piFinset]; simp only [mem_filter, mem_univ, true_and, Suff, profileEquiv]
      exact ⟨fun h2 => h2.1, fun h2 => ⟨h2, hW⟩⟩
    · rw [if_neg hW, zero_mul]; exact sum_eq_zero fun f _ => if_neg fun h2 => hW h2.2
  have hprod_w (w : Fin m → Equiv.Perm (Fin n)) :
      ∏ i : Fin n, ((univ.filter fun π : Equiv.Perm (Fin m) => FirmOK μ A B τ w i π).card : ℝ) =
        (m.factorial : ℝ) ^ n * ∫ x : Fin n → I, (∏ i, (x i : ℝ) ^ (if i ∈ A ∪ B then 1 else 0)) *
          ∏ j : Fin m, Q2 μ B τ (fun i => (x i : ℝ)) j (w j) := by
    simp only [hfirm, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]; congr 1
    rw [← integral_fintype_prod_volume_eq_prod (fun i (t : I) =>
      (t : ℝ) ^ (if i ∈ A ∪ B then 1 else 0) * (1 - (t : ℝ)) ^ (threat2 μ B τ w i).card)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only [prod_mul_distrib, hpow2 (fun i => (x i : ℝ)) w])
  have hcsuff_eq : ((univ.filter fun p : Profile n m => Suff p μ A B τ).card : ℝ) =
      (m.factorial : ℝ) ^ n * ∫ x : Fin n → I,
        (∏ i, (x i : ℝ) ^ (if i ∈ A ∪ B then 1 else 0)) *
          ∏ j : Fin m, RR μ A B τ (fun i => (x i : ℝ)) j := by
    rw [hcsuff]; push_cast
    have hterm (w : Fin m → Equiv.Perm (Fin n)) :
        (if WorkerOK μ A B τ w then (1 : ℝ) else 0) *
          ∏ i : Fin n, ((univ.filter fun π : Equiv.Perm (Fin m) => FirmOK μ A B τ w i π).card : ℝ) =
        (m.factorial : ℝ) ^ n * ∫ x : Fin n → I, (if WorkerOK μ A B τ w then (1 : ℝ) else 0) *
          ((∏ i, (x i : ℝ) ^ (if i ∈ A ∪ B then 1 else 0)) * ∏ j : Fin m, Q2 μ B τ (fun i => (x i : ℝ)) j (w j)) := by
      rw [hprod_w w, integral_const_mul]; ring
    simp only [hterm]; rw [← mul_sum, ← integral_finsetSum _ fun w _ => by
      have h6 : (fun x : Fin n → I => (∏ i, (x i : ℝ) ^ (if i ∈ A ∪ B then 1 else 0)) *
          ∏ j : Fin m, Q2 μ B τ (fun i => (x i : ℝ)) j (w j)) = fun x =>
          (∏ i, (x i : ℝ) ^ (if i ∈ A ∪ B then 1 else 0)) * ∏ i : Fin n, (1 - (x i : ℝ)) ^ (threat2 μ B τ w i).card :=
        funext fun x => by rw [hpow2 (fun i => (x i : ℝ)) w]
      exact integrable_of_continuous (continuous_const.mul (h6 ▸ by fun_prop))]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; unfold RR; rw [Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [prod_mul_distrib, prod_boole]
    have h7 : (∀ j ∈ (univ : Finset (Fin m)), WOK μ A B τ j (w j)) ↔ WorkerOK μ A B τ w :=
      ⟨fun h1 k hkD => h1 (μ k) (mem_univ _) k rfl hkD, fun h1 j _ k hk hkD => hk ▸ h1 k hkD⟩
    by_cases hW : WorkerOK μ A B τ w
    · rw [if_pos hW, if_pos (h7.mpr hW)]; ring
    · rw [if_neg hW, if_neg fun h8 => hW (h7.mp h8)]; ring
  have hRR_ge (x : Fin n → I) :
      (n.factorial : ℝ) ^ m * ((∏ i, (1 - (x i : ℝ))) ^ (m - n) *
        ∏ k, ∫ y : I, (y : ℝ) ^ (if k ∈ A ∪ B then 1 else 0) *
          ∏ i ∈ univ.erase k, (1 - (x i : ℝ) * (y : ℝ))) ≤
      ∏ j : Fin m, RR μ A B τ (fun i => (x i : ℝ)) j := by
    have hnm : n ≤ m := by simpa using Fintype.card_le_of_embedding μ
    set s : Finset (Fin m) := univ.map μ
    rw [← prod_mul_prod_compl s]
    have h1 : (n.factorial : ℝ) ^ n * ∏ k, ∫ y : I, (y : ℝ) ^ (if k ∈ A ∪ B then 1 else 0) *
          ∏ i ∈ univ.erase k, (1 - (x i : ℝ) * (y : ℝ)) ≤
        ∏ j ∈ s, RR μ A B τ (fun i => (x i : ℝ)) j := by
      rw [prod_map, show (n.factorial : ℝ) ^ n = ∏ _k : Fin n, (n.factorial : ℝ) by simp, ← prod_mul_distrib]
      refine prod_le_prod (fun k _ => mul_nonneg (by positivity) (integral_nonneg fun y =>
        mul_nonneg (pow_nonneg y.2.1 _) (prod_nonneg fun i _ => sub_nonneg.mpr (mul_le_one₀ (x i).2.2 y.2.1 y.2.2))))
        fun k _ => ?_
      by_cases hk : k ∈ A ∪ B
      · have hsk : τ.symm k ≠ k := h.symm_ne_of_mem hk
        have hphi : phi B τ k = k ∨ phi B τ k = τ.symm k := by unfold phi; split_ifs <;> simp
        have hpsi : psi B τ k = k ∨ psi B τ k = τ.symm k := by unfold psi; split_ifs <;> simp
        have hne : phi B τ k ≠ psi B τ k := by unfold phi psi; split_ifs <;> [exact hsk; exact hsk.symm]
        have hnot (k₀ : Fin n) (h1 : k₀ = k ∨ k₀ = τ.symm k) : k₀ ∉ (univ.erase k).erase (τ.symm k) := by
          simp only [mem_erase, not_and]; intro h2 h3 _; exact h1.elim h3 h2
        have hgen := sum_perm_prod_gen ((univ.erase k).erase (τ.symm k)) {psi B τ k} (phi B τ k)
          (hnot _ hphi) (by simp [hne]) (disjoint_singleton_right.mpr (hnot _ hpsi)) (fun i => (x i : ℝ))
        simp only [mem_singleton, forall_eq, card_singleton, pow_one] at hgen
        have hRR_in : RR μ A B τ (fun i => (x i : ℝ)) (μ k) =
            (n.factorial : ℝ) * ∫ y : I, (y : ℝ) * ∏ i ∈ (univ.erase k).erase (τ.symm k), (1 - (x i : ℝ) * (y : ℝ)) := by
          rw [← hgen]; unfold RR; refine sum_congr rfl fun ρ _ => ?_
          have hW : WOK μ A B τ (μ k) ρ ↔ ρ (psi B τ k) < ρ (phi B τ k) :=
            ⟨fun h1 => h1 k rfl hk, fun h1 k' hk' _ => μ.injective hk' ▸ h1⟩
          have hQ : Q2 μ B τ (fun i => (x i : ℝ)) (μ k) ρ =
              ∏ i ∈ (univ.erase k).erase (τ.symm k), (if ρ i < ρ (phi B τ k) then 1 - (x i : ℝ) else 1) := by
            unfold Q2; rw [← prod_subset (subset_univ _)]
            · refine prod_congr rfl fun i hi => ?_
              rw [mem_erase, mem_erase] at hi
              have hcond : ((∀ k', μ k' ≠ μ k) ∨ ∃ k', μ k' = μ k ∧ k' ≠ i ∧ k' ≠ τ i ∧ ρ i < ρ (phi B τ k')) ↔
                  ρ i < ρ (phi B τ k) :=
                ⟨by rintro (h1 | ⟨k', hk', _, _, h2⟩); exact absurd rfl (h1 k); rwa [μ.injective hk'] at h2,
                 fun h2 => Or.inr ⟨k, rfl, Ne.symm hi.2.1, fun h3 => hi.1 (by rw [h3, Equiv.symm_apply_apply]), h2⟩⟩
              by_cases hc : ρ i < ρ (phi B τ k)
              · rw [if_pos (hcond.mpr hc), if_pos hc]
              · rw [if_neg fun h => hc (hcond.mp h), if_neg hc]
            · intro i _ hi; rw [if_neg]; rintro (h1 | ⟨k', hk', hk'i, hk'τ, _⟩)
              · exact h1 k rfl
              · have := μ.injective hk'; subst this
                exact hi (mem_erase.mpr ⟨fun h4 => hk'τ (by rw [h4, Equiv.apply_symm_apply]),
                  mem_erase.mpr ⟨Ne.symm hk'i, mem_univ i⟩⟩)
          rw [hQ]; by_cases hc : ρ (psi B τ k) < ρ (phi B τ k) <;> simp [hW, hc]
        simp only [if_pos hk, pow_one]; rw [hRR_in]
        refine mul_le_mul_of_nonneg_left (integral_mono (integrable_of_continuous (by fun_prop))
          (integrable_of_continuous (by fun_prop)) fun y => mul_le_mul_of_nonneg_left ?_ y.2.1) (by positivity)
        rw [← prod_sdiff (erase_subset (τ.symm k) (univ.erase k))]
        exact mul_le_of_le_one_left (prod_nonneg fun i _ => sub_nonneg.mpr (mul_le_one₀ (x i).2.2 y.2.1 y.2.2))
          (prod_le_one (fun i _ => sub_nonneg.mpr (mul_le_one₀ (x i).2.2 y.2.1 y.2.2))
            fun i _ => by linarith [mul_nonneg (x i).2.1 y.2.1])
      · have hkA : k ∉ A := fun h1 => hk (mem_union_left B h1)
        have hkB : k ∉ B := fun h1 => hk (mem_union_right A h1)
        have hgen := sum_perm_prod_gen (univ.erase k) ∅ k (notMem_erase k univ) (notMem_empty k)
          (disjoint_empty_right _) (fun i => (x i : ℝ))
        simp only [notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte, one_mul, card_empty, pow_zero] at hgen
        have hRR_out : RR μ A B τ (fun i => (x i : ℝ)) (μ k) =
            (n.factorial : ℝ) * ∫ y : I, ∏ i ∈ univ.erase k, (1 - (x i : ℝ) * (y : ℝ)) := by
          rw [← hgen]; unfold RR; refine sum_congr rfl fun ρ _ => ?_
          rw [if_pos (show WOK μ A B τ (μ k) ρ from fun k' hk' hk'D => absurd (μ.injective hk' ▸ hk'D) hk), one_mul]
          unfold Q2; rw [← mul_prod_erase univ _ (mem_univ k), if_neg (by
            rintro (h1 | ⟨k', hk', hk'k, _⟩); exact h1 k rfl; exact hk'k (μ.injective hk')), one_mul]
          refine prod_congr rfl fun i hi => ?_
          have hik : i ≠ k := ne_of_mem_erase hi
          have hcond : ((∀ k', μ k' ≠ μ k) ∨ ∃ k', μ k' = μ k ∧ k' ≠ i ∧ k' ≠ τ i ∧ ρ i < ρ (phi B τ k')) ↔ ρ i < ρ k :=
            ⟨by rintro (h1 | ⟨k', hk', _, _, h2⟩); exact absurd rfl (h1 k); have := μ.injective hk'; subst this; simpa [phi, hkB] using h2,
             fun h2 => Or.inr ⟨k, rfl, Ne.symm hik, fun h3 => hik (by
               have h4 : τ.symm k = i := by rw [h3, Equiv.symm_apply_apply]
               rw [h.symm_fix hkA hkB] at h4; exact h4.symm), by simpa [phi, hkB] using h2⟩⟩
          by_cases hc : ρ i < ρ k
          · rw [if_pos (hcond.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
        rw [if_neg hk, hRR_out]; simp only [pow_zero, one_mul]; exact le_rfl
    have h2 : ∏ j ∈ sᶜ, RR μ A B τ (fun i => (x i : ℝ)) j =
        ((n.factorial : ℝ) * ∏ i, (1 - (x i : ℝ))) ^ (m - n) := by
      have hc : sᶜ.card = m - n := by rw [card_compl, card_map, card_univ, Fintype.card_fin, Fintype.card_fin]
      rw [← hc, ← prod_const]; refine prod_congr rfl fun j hj => ?_
      have hj' : ∀ k, μ k ≠ j := fun k hk => (mem_compl.mp hj) (mem_map.mpr ⟨k, mem_univ k, hk⟩)
      have hterm (ρ : Equiv.Perm (Fin n)) :
          (if WOK μ A B τ j ρ then (1 : ℝ) else 0) * Q2 μ B τ (fun i => (x i : ℝ)) j ρ = ∏ i, (1 - (x i : ℝ)) := by
        rw [if_pos (show WOK μ A B τ j ρ from fun k hk _ => absurd hk (hj' k)), one_mul]
        exact prod_congr rfl fun i _ => if_pos (Or.inl hj')
      unfold RR; simp [hterm, Fintype.card_perm]
    rw [h2, mul_pow, show (n.factorial : ℝ) ^ m = (n.factorial : ℝ) ^ n * (n.factorial : ℝ) ^ (m - n) by
      rw [← pow_add, Nat.add_sub_cancel' hnm]]
    have hnn : 0 ≤ (n.factorial : ℝ) ^ (m - n) * (∏ i, (1 - (x i : ℝ))) ^ (m - n) :=
      mul_nonneg (by positivity) (pow_nonneg (prod_nonneg fun i _ => sub_nonneg.mpr (x i).2.2) _)
    calc (n.factorial : ℝ) ^ n * (n.factorial : ℝ) ^ (m - n) * ((∏ i, (1 - (x i : ℝ))) ^ (m - n) *
            ∏ k, ∫ y : I, (y : ℝ) ^ (if k ∈ A ∪ B then 1 else 0) * ∏ i ∈ univ.erase k, (1 - (x i : ℝ) * (y : ℝ)))
        = ((n.factorial : ℝ) ^ n * ∏ k, ∫ y : I, (y : ℝ) ^ (if k ∈ A ∪ B then 1 else 0) *
            ∏ i ∈ univ.erase k, (1 - (x i : ℝ) * (y : ℝ))) *
          ((n.factorial : ℝ) ^ (m - n) * (∏ i, (1 - (x i : ℝ))) ^ (m - n)) := by ring
      _ ≤ (∏ j ∈ s, RR μ A B τ (fun i => (x i : ℝ)) j) *
          ((n.factorial : ℝ) ^ (m - n) * (∏ i, (1 - (x i : ℝ))) ^ (m - n)) := mul_le_mul_of_nonneg_right h1 hnn
  rw [hcsuff_eq, JJ, ← integral_KPe_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => mul_nonneg (by positivity) (mul_nonneg
      (prod_nonneg fun i _ => pow_nonneg (x i).2.1 _)
      (mul_nonneg (pow_nonneg (prod_nonneg fun i _ => sub_nonneg.mpr (x i).2.2) _)
        (prod_nonneg fun k _ => integral_nonneg fun y =>
          mul_nonneg (pow_nonneg y.2.1 _) (prod_nonneg fun i _ => sub_nonneg.mpr (mul_le_one₀ (x i).2.2 y.2.1 y.2.2))))))
    (integrable_of_continuous (Continuous.mul (by fun_prop) (continuous_finsetProd _ fun j _ =>
      continuous_finsetSum _ fun ρ _ => continuous_const.mul (continuous_finsetProd _ fun i _ => by
        by_cases hc : ((∀ k, μ k ≠ j) ∨ ∃ k, μ k = j ∧ k ≠ i ∧ k ≠ τ i ∧ ρ i < ρ (phi B τ k)) <;>
          simp only [hc, ↓reduceIte] <;> fun_prop))))
    (Filter.Eventually.of_forall fun x => by
      unfold KPe
      calc (n.factorial : ℝ) ^ m * ((∏ i, (x i : ℝ) ^ (if i ∈ A ∪ B then 1 else 0)) *
              ((∏ i, (1 - (x i : ℝ))) ^ (m - n) *
                ∏ k, ∫ y : I, (y : ℝ) ^ (if k ∈ A ∪ B then 1 else 0) * ∏ i ∈ univ.erase k, (1 - (x i : ℝ) * (y : ℝ))))
          = (∏ i, (x i : ℝ) ^ (if i ∈ A ∪ B then 1 else 0)) *
              ((n.factorial : ℝ) ^ m * ((∏ i, (1 - (x i : ℝ))) ^ (m - n) *
                ∏ k, ∫ y : I, (y : ℝ) ^ (if k ∈ A ∪ B then 1 else 0) * ∏ i ∈ univ.erase k, (1 - (x i : ℝ) * (y : ℝ)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hRR_ge x) (prod_nonneg fun i _ => pow_nonneg (x i).2.1 _))

private noncomputable def Der (C : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun τ => (∀ i ∈ C, τ i ∈ C ∧ τ i ≠ i) ∧ ∀ i, i ∉ C → τ i = i

private lemma typed_mul {A B : Finset (Fin n)} {τA τB : Equiv.Perm (Fin n)} (hd : Disjoint A B)
    (hA : τA ∈ Der A) (hB : τB ∈ Der B) : Typed A B (τA * τB) := by
  simp only [Der, mem_filter, mem_univ, true_and] at hA hB
  refine ⟨hd, fun i hi => ?_, fun i hi => ?_, fun i hiA hiB => by rw [Equiv.Perm.mul_apply, hB.2 i hiB, hA.2 i hiA]⟩
  · rw [Equiv.Perm.mul_apply, hB.2 i (Finset.disjoint_left.mp hd hi)]; exact hA.1 i hi
  · have h1 := hB.1 i hi; rw [Equiv.Perm.mul_apply, hA.2 _ (Finset.disjoint_right.mp hd h1.1)]; exact h1

private lemma second_moment_ge (n m : ℕ) :
    (m.descFactorial n : ℝ) * ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        (if Disjoint A B then ((Der A).card : ℝ) * ((Der B).card : ℝ) * JJ n (m - n) (A ∪ B) else 0) ≤
      secondMomentNumStableMatchings n m := by
  let Obj := Finset (Fin n) × Finset (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n)
  let IsObj (o : Obj) : Prop := Disjoint o.1 o.2.1 ∧ o.2.2.1 ∈ Der o.1 ∧ o.2.2.2 ∈ Der o.2.1
  have hobj_inj {p : Profile n m} {μ : Matching n m} {o1 o2 : Obj}
      (ho1 : IsObj o1) (ho2 : IsObj o2)
      (s1 : Suff p μ o1.1 o1.2.1 (o1.2.2.1 * o1.2.2.2)) (s2 : Suff p μ o2.1 o2.2.1 (o2.2.2.1 * o2.2.2.2))
      (heq : secondMatching μ (o1.2.2.1 * o1.2.2.2) = secondMatching μ (o2.2.2.1 * o2.2.2.2)) : o1 = o2 := by
    rcases o1 with ⟨A1, B1, a1, b1⟩; rcases o2 with ⟨A2, B2, a2, b2⟩
    have hτ : a1 * b1 = a2 * b2 := Equiv.ext fun i => μ.injective (DFunLike.congr_fun heq i)
    have T1 := typed_mul ho1.1 ho1.2.1 ho1.2.2; have T2 := typed_mul ho2.1 ho2.2.1 ho2.2.2
    rw [← hτ] at T2 s2
    have hAsub {X Y X' Y' : Finset (Fin n)} {τ : Equiv.Perm (Fin n)}
        (T : Typed X Y τ) (T' : Typed X' Y' τ) (s : Suff p μ X Y τ) (s' : Suff p μ X' Y' τ) : X ⊆ X' := fun i hi =>
      by_contra fun hi' => by
        have hiY' : i ∈ Y' := by_contra fun hb => (T.mapA i hi).2 (T'.fix i hi' hb)
        have f1 := (s.1 i).2 (mem_union_left Y hi); simp only [bk, wk, if_pos hi] at f1
        have f2 := (s'.1 i).2 (mem_union_right X' hiY'); simp only [bk, wk, if_neg hi'] at f2
        exact lt_asymm f1 f2
    have hA : A1 = A2 := Finset.Subset.antisymm (hAsub T1 T2 s1 s2) (hAsub T2 T1 s2 s1)
    subst hA
    have hBsub {Y Y' : Finset (Fin n)} {τ : Equiv.Perm (Fin n)} (T : Typed A1 Y τ) (T' : Typed A1 Y' τ) : Y ⊆ Y' :=
      fun i hi => by_contra fun hi' => (T.mapB i hi).2 (T'.fix i (Finset.disjoint_right.mp T.disj hi) hi')
    have hB : B1 = B2 := Finset.Subset.antisymm (hBsub T1 T2) (hBsub T2 T1)
    subst hB
    obtain ⟨d1, ha1, hb1⟩ := ho1; obtain ⟨_, ha2, hb2⟩ := ho2
    simp only [Der, mem_filter, mem_univ, true_and] at ha1 hb1 ha2 hb2
    have hb : b1 = b2 := Equiv.ext fun i => by
      by_cases hi : i ∈ B1
      · have h1 := DFunLike.congr_fun hτ i; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h1
        rwa [ha1.2 _ (Finset.disjoint_right.mp d1 (hb1.1 i hi).1),
          ha2.2 _ (Finset.disjoint_right.mp d1 (hb2.1 i hi).1)] at h1
      · rw [hb1.2 i hi, hb2.2 i hi]
    subst hb; exact Prod.ext rfl (Prod.ext rfl (Prod.ext (mul_right_cancel hτ) rfl))
  have hper (p : Profile n m) :
      ∑ μ : Matching n m, ((univ : Finset Obj).filter fun o => IsObj o ∧ Suff p μ o.1 o.2.1 (o.2.2.1 * o.2.2.2)).card ≤
        numStableMatchings p ^ 2 := by
    rw [numStableMatchings_eq, pow_two, show (univ.filter fun μ : Matching n m => IsStable p μ).card *
      (univ.filter fun μ : Matching n m => IsStable p μ).card =
      ∑ μ : Matching n m, if IsStable p μ then (univ.filter fun μ : Matching n m => IsStable p μ).card else 0 by
        rw [← sum_filter, sum_const, smul_eq_mul]]
    refine sum_le_sum fun μ _ => ?_
    by_cases hst : IsStable p μ
    · rw [if_pos hst]
      refine card_le_card_of_injOn (fun o => secondMatching μ (o.2.2.1 * o.2.2.2))
        (fun o ho => by
          rw [mem_coe, mem_filter] at ho ⊢
          exact ⟨mem_univ _, (suff_stable (typed_mul ho.2.1.1 ho.2.1.2.1 ho.2.1.2.2) p μ ho.2.2).2⟩)
        (fun o1 ho1 o2 ho2 heq => by
          rw [mem_coe, mem_filter] at ho1 ho2
          exact hobj_inj ho1.2.1 ho2.2.1 ho1.2.2 ho2.2.2 heq)
    · rw [if_neg hst, Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      exact fun o _ ho => hst (suff_stable (typed_mul ho.1.1 ho.1.2.1 ho.1.2.2) p μ ho.2).1
  have hsum : ∑ μ : Matching n m, ∑ o : Obj,
      (if IsObj o then (m.factorial : ℝ) ^ n * (n.factorial : ℝ) ^ m * JJ n (m - n) (o.1 ∪ o.2.1) else 0) ≤
      ∑ p : Profile n m, (numStableMatchings p : ℝ) ^ 2 := by
    calc _ ≤ ∑ μ : Matching n m, ∑ o : Obj,
            (if IsObj o then ((univ.filter fun p : Profile n m => Suff p μ o.1 o.2.1 (o.2.2.1 * o.2.2.2)).card : ℝ) else 0) :=
          sum_le_sum fun μ _ => sum_le_sum fun o _ => by
            by_cases ho : IsObj o
            · rw [if_pos ho, if_pos ho]; exact card_suff_ge (typed_mul ho.1 ho.2.1 ho.2.2) μ
            · simp [ho]
      _ = ∑ p : Profile n m, ∑ μ : Matching n m, ∑ o : Obj,
            (if IsObj o ∧ Suff p μ o.1 o.2.1 (o.2.2.1 * o.2.2.2) then (1 : ℝ) else 0) := by
          have e1 (μ : Matching n m) (o : Obj) :
              (if IsObj o then ((univ.filter fun p : Profile n m => Suff p μ o.1 o.2.1 (o.2.2.1 * o.2.2.2)).card : ℝ) else 0) =
              ∑ p : Profile n m, (if IsObj o ∧ Suff p μ o.1 o.2.1 (o.2.2.1 * o.2.2.2) then (1 : ℝ) else 0) := by
            by_cases ho : IsObj o
            · rw [if_pos ho, card_filter]; push_cast; exact sum_congr rfl fun p _ => by simp [ho]
            · simp [ho]
          simp only [e1]; exact (sum_congr rfl fun μ _ => sum_comm).trans sum_comm
      _ ≤ ∑ p : Profile n m, (numStableMatchings p : ℝ) ^ 2 := sum_le_sum fun p _ => by
          have h5 : ((∑ μ : Matching n m, ((univ : Finset Obj).filter fun o =>
              IsObj o ∧ Suff p μ o.1 o.2.1 (o.2.2.1 * o.2.2.2)).card : ℕ) : ℝ) ≤ ((numStableMatchings p ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast hper p
          simpa [card_filter] using h5
  have h10 : ∑ o : Obj, (if IsObj o then (m.factorial : ℝ) ^ n * (n.factorial : ℝ) ^ m * JJ n (m - n) (o.1 ∪ o.2.1) else 0) =
      (m.factorial : ℝ) ^ n * (n.factorial : ℝ) ^ m * ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        (if Disjoint A B then ((Der A).card : ℝ) * ((Der B).card : ℝ) * JJ n (m - n) (A ∪ B) else 0) := by
    rw [Fintype.sum_prod_type, mul_sum]; refine sum_congr rfl fun A _ => ?_
    rw [Fintype.sum_prod_type, mul_sum]; refine sum_congr rfl fun B _ => ?_
    rw [Fintype.sum_prod_type]
    by_cases hd : Disjoint A B
    · rw [if_pos hd]
      simp only [show ∀ a b : Equiv.Perm (Fin n),
        (if IsObj (A, B, a, b) then (m.factorial : ℝ) ^ n * (n.factorial : ℝ) ^ m * JJ n (m - n) (A ∪ B) else 0) =
        (if a ∈ Der A then (1 : ℝ) else 0) * ((if b ∈ Der B then (1 : ℝ) else 0) *
          ((m.factorial : ℝ) ^ n * (n.factorial : ℝ) ^ m * JJ n (m - n) (A ∪ B))) from fun a b => by
            by_cases ha : a ∈ Der A <;> by_cases hb : b ∈ Der B <;> simp [IsObj, hd, ha, hb]]
      simp only [← mul_sum, ← sum_mul, sum_boole, filter_mem_eq_inter, univ_inter]; ring
    · rw [if_neg hd, mul_zero]; exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => if_neg fun h => hd h.1
  have hsm : secondMomentNumStableMatchings n m =
      (Fintype.card (Profile n m) : ℝ)⁻¹ * ∑ p : Profile n m, (numStableMatchings p : ℝ) ^ 2 := by
    unfold secondMomentNumStableMatchings uniformProfile
    rw [PMF.integral_eq_sum, mul_sum]; exact sum_congr rfl fun p _ => by simp [PMF.uniformOfFintype_apply]
  simp only [h10, sum_const, card_univ, nsmul_eq_mul] at hsum
  rw [hsm, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin] at *
  rw [card_profile]; push_cast
  have hP : (0 : ℝ) < (m.factorial : ℝ) ^ n * (n.factorial : ℝ) ^ m := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hP]; linarith

end SecondMomentSetup

/- ### Part 5: Analytic lower bound for `JJ` -/

section AnalyticLower

variable {n : ℕ}

private noncomputable def Eint (j : ℕ) (l : ℝ) : ℝ :=
  ∫ t : I, (t : ℝ) ^ j * Real.exp (-(l * (t : ℝ)))

private lemma Eint_nonneg (j : ℕ) (l : ℝ) : 0 ≤ Eint j l :=
  integral_nonneg fun t => mul_nonneg (pow_nonneg t.2.1 _) (Real.exp_pos _).le

private lemma Eint_succ (j : ℕ) (l : ℝ) :
    ((j : ℝ) + 1) * Eint j l - l * Eint (j + 1) l = Real.exp (-l) := by
  unfold Eint
  rw [integral_I (fun t => t ^ j * Real.exp (-(l * t))), integral_I (fun t => t ^ (j + 1) * Real.exp (-(l * t)))]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => s ^ (j + 1) * Real.exp (-(l * s)))
        (((j : ℝ) + 1) * (t ^ j * Real.exp (-(l * t))) - l * (t ^ (j + 1) * Real.exp (-(l * t)))) t := fun t _ => by
    refine ((hasDerivAt_pow (j + 1) t).mul (hasDerivAt_exp_neg_mul l t)).congr_deriv ?_
    simp only [Nat.add_sub_cancel]; push_cast; ring
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hF
  simpa using hF

private lemma Eint_zero {l : ℝ} (hl : 0 < l) : Eint 0 l = (1 - Real.exp (-l)) / l := by
  unfold Eint; simp only [pow_zero, one_mul]; exact integral_I_exp_neg l hl

private lemma Eint_one {l : ℝ} (hl : 0 < l) : Eint 1 l = (1 - (1 + l) * Real.exp (-l)) / l ^ 2 := by
  have h := Eint_succ 0 l; rw [Eint_zero hl] at h; simp only [Nat.cast_zero, zero_add, one_mul] at h
  field_simp at h ⊢; linarith

private lemma Eint_succ_le (j : ℕ) {l : ℝ} (hl : 0 < l) : Eint (j + 1) l ≤ ((j : ℝ) + 1) / l * Eint j l := by
  have h := Eint_succ j l; rw [div_mul_eq_mul_div, le_div_iff₀ hl]; linarith [Real.exp_pos (-l)]

private lemma Eint_zero_le {l : ℝ} (hl : 0 < l) : Eint 0 l ≤ 1 / l := by
  rw [Eint_zero hl, div_le_div_iff_of_pos_right hl]; linarith [Real.exp_pos (-l)]

private lemma Eint_one_le {l : ℝ} (hl : 0 < l) : Eint 1 l ≤ 1 / l ^ 2 := by
  calc Eint 1 l ≤ 1 / l * Eint 0 l := by simpa using Eint_succ_le 0 hl
    _ ≤ 1 / l * (1 / l) := mul_le_mul_of_nonneg_left (Eint_zero_le hl) (by positivity)
    _ = 1 / l ^ 2 := by ring

private lemma Eint_add_two_le (e : ℕ) (he : e ≤ 1) {l : ℝ} (hl : 0 < l) :
    Eint (e + 2) l ≤ 6 / l ^ 2 * Eint e l := by
  have h1 := Eint_succ_le (e + 1) hl; have h2 := Eint_succ_le e hl
  have hE : (e : ℝ) ≤ 1 := by exact_mod_cast he
  push_cast at h1
  calc Eint (e + 2) l ≤ ((e : ℝ) + 1 + 1) / l * (((e : ℝ) + 1) / l * Eint e l) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (((e : ℝ) + 1 + 1) * ((e : ℝ) + 1)) / l ^ 2 * Eint e l := by field_simp
    _ ≤ 6 / l ^ 2 * Eint e l := mul_le_mul_of_nonneg_right
        ((div_le_div_iff_of_pos_right (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) e])) (Eint_nonneg e l)

private noncomputable def qq (y : Fin n → I) : ℝ := ∑ k, (y k : ℝ) ^ 2

private lemma qq_nonneg (y : Fin n → I) : 0 ≤ qq y := sum_nonneg fun k _ => by positivity

private noncomputable def eps (y : Fin n → I) : ℝ :=
  (1 + aa y) * Real.exp (-aa y) + 6 * (1 + qq y) / aa y ^ 2

private lemma continuous_eps : Continuous fun y : Fin n → I => eps y := by
  unfold eps; refine Continuous.add (Continuous.mul (continuous_const.add continuous_aa)
    (Real.continuous_exp.comp continuous_aa.neg))
    (Continuous.div (continuous_const.mul (continuous_const.add (by unfold qq; fun_prop)))
      (continuous_aa.pow 2) fun y => (pow_pos (aa_pos y) 2).ne')

private lemma eps_nonneg (y : Fin n → I) : 0 ≤ eps y := by
  unfold eps; have := aa_pos y; have := qq_nonneg y; positivity

private lemma exp_neg_two_mul_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) :
    Real.exp (-(2 * z)) ≤ 1 - z := by
  have h2 := Real.add_one_le_exp (2 * z)
  have h3 : Real.exp (-(2 * z)) * Real.exp (2 * z) = 1 := by rw [← Real.exp_add]; simp
  by_contra hc; rw [not_le] at hc
  nlinarith [mul_lt_mul_of_pos_right hc (Real.exp_pos (2 * z)),
    mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - z)]

private lemma sum_indicator (D : Finset (Fin n)) :
    ∑ i : Fin n, (1 + (if i ∈ D then 1 else 0)) = n + D.card := by
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, sum_boole]
  simp

private lemma hh_ge (y : Fin n → I) (i : Fin n) (e' : ℕ) (he : e' ≤ 1) :
    (1 - eps y) / aa y ^ (1 + e') ≤ hh 1 e' y i := by
  have hprod_lb (t : I) : Real.exp (-(aa y * (t : ℝ))) * (1 - (t : ℝ) ^ 2 * (1 + qq y)) ≤
      (1 - (t : ℝ)) * ∏ k ∈ univ.erase i, (1 - (t : ℝ) * (y k : ℝ)) := by
    have hz0 (k : Fin n) : 0 ≤ (t : ℝ) * (y k : ℝ) := mul_nonneg t.2.1 (y k).2.1
    have hz1 (k : Fin n) : (t : ℝ) * (y k : ℝ) ≤ 1 := mul_le_one₀ t.2.2 (y k).2.1 (y k).2.2
    have hexp_sq {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : Real.exp (-z) * (1 - z ^ 2) ≤ 1 - z := by
      have h2 : Real.exp (-z) * (1 + z) ≤ 1 := by
        have h4 : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.add_one_le_exp z, Real.exp_pos (-z)]
      rw [show Real.exp (-z) * (1 - z ^ 2) = Real.exp (-z) * (1 + z) * (1 - z) by ring]
      exact mul_le_of_le_one_left (by linarith) h2
    have h1 : ∏ k, (1 - (t : ℝ) * (y k : ℝ)) ≤ ∏ k ∈ univ.erase i, (1 - (t : ℝ) * (y k : ℝ)) := by
      rw [← mul_prod_erase univ _ (mem_univ i)]
      exact mul_le_of_le_one_left (prod_nonneg fun k _ => sub_nonneg.mpr (hz1 k)) (by linarith [hz0 i])
    have h2 : Real.exp (∑ k, -((t : ℝ) * (y k : ℝ))) * ∏ k, (1 - ((t : ℝ) * (y k : ℝ)) ^ 2) ≤
        ∏ k, (1 - (t : ℝ) * (y k : ℝ)) := by
      rw [Real.exp_sum, ← prod_mul_distrib]
      exact prod_le_prod (fun k _ => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (pow_le_one₀ (hz0 k) (hz1 k))))
        fun k _ => hexp_sq (hz0 k) (hz1 k)
    have h3 : 1 - ∑ k, ((t : ℝ) * (y k : ℝ)) ^ 2 ≤ ∏ k, (1 - ((t : ℝ) * (y k : ℝ)) ^ 2) := by
      have hgen : ∀ (s : Finset (Fin n)), 1 - ∑ k ∈ s, ((t : ℝ) * (y k : ℝ)) ^ 2 ≤
          ∏ k ∈ s, (1 - ((t : ℝ) * (y k : ℝ)) ^ 2) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert k s hk ih =>
          rw [sum_insert hk, prod_insert hk]
          have hsq : ((t : ℝ) * (y k : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ (hz0 k) (hz1 k)
          nlinarith [mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 - ((t : ℝ) * (y k : ℝ)) ^ 2),
            mul_nonneg (sq_nonneg ((t : ℝ) * (y k : ℝ))) (sum_nonneg fun j (_ : j ∈ s) => sq_nonneg ((t : ℝ) * (y j : ℝ)))]
      exact hgen univ
    have h4 : ∑ k, ((t : ℝ) * (y k : ℝ)) ^ 2 = (t : ℝ) ^ 2 * qq y := by
      unfold qq; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have h7 : 1 - (t : ℝ) ^ 2 * (1 + qq y) ≤ (1 - (t : ℝ) ^ 2) * ∏ k, (1 - ((t : ℝ) * (y k : ℝ)) ^ 2) := by
      rw [show (t : ℝ) ^ 2 * (1 + qq y) = (t : ℝ) ^ 2 + ∑ k, ((t : ℝ) * (y k : ℝ)) ^ 2 by rw [h4]; ring]
      nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr (pow_le_one₀ t.2.1 t.2.2 : (t : ℝ) ^ 2 ≤ 1)),
        mul_nonneg (sq_nonneg (t : ℝ)) (sum_nonneg fun k (_ : k ∈ univ) => sq_nonneg ((t : ℝ) * (y k : ℝ)))]
    have hexp : Real.exp (-(aa y * (t : ℝ))) = Real.exp (-(t : ℝ)) * Real.exp (∑ k, -((t : ℝ) * (y k : ℝ))) := by
      rw [← Real.exp_add, sum_neg_distrib, ← mul_sum]; congr 1; unfold aa; ring
    calc Real.exp (-(aa y * (t : ℝ))) * (1 - (t : ℝ) ^ 2 * (1 + qq y))
        ≤ (Real.exp (-(t : ℝ)) * (1 - (t : ℝ) ^ 2)) *
            (Real.exp (∑ k, -((t : ℝ) * (y k : ℝ))) * ∏ k, (1 - ((t : ℝ) * (y k : ℝ)) ^ 2)) := by
          rw [hexp, show (Real.exp (-(t : ℝ)) * (1 - (t : ℝ) ^ 2)) *
            (Real.exp (∑ k, -((t : ℝ) * (y k : ℝ))) * ∏ k, (1 - ((t : ℝ) * (y k : ℝ)) ^ 2)) =
            Real.exp (-(t : ℝ)) * Real.exp (∑ k, -((t : ℝ) * (y k : ℝ))) *
            ((1 - (t : ℝ) ^ 2) * ∏ k, (1 - ((t : ℝ) * (y k : ℝ)) ^ 2)) by ring]
          exact mul_le_mul_of_nonneg_left h7 (by positivity)
      _ ≤ (1 - (t : ℝ)) * ∏ k, (1 - (t : ℝ) * (y k : ℝ)) :=
          mul_le_mul (hexp_sq t.2.1 t.2.2) h2
            (mul_nonneg (Real.exp_pos _).le (prod_nonneg fun k _ => sub_nonneg.mpr (pow_le_one₀ (hz0 k) (hz1 k))))
            (sub_nonneg.mpr t.2.2)
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr t.2.2)
  have hhh_lb : Eint e' (aa y) - (1 + qq y) * Eint (e' + 2) (aa y) ≤ hh 1 e' y i := by
    have h1 : Eint e' (aa y) - (1 + qq y) * Eint (e' + 2) (aa y) =
        ∫ t : I, (t : ℝ) ^ e' * (Real.exp (-(aa y * (t : ℝ))) * (1 - (t : ℝ) ^ 2 * (1 + qq y))) := by
      unfold Eint; rw [← integral_const_mul, ← integral_sub (integrable_of_continuous (by fun_prop))
        (integrable_of_continuous (by fun_prop))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
    rw [h1]; unfold hh
    refine integral_mono (integrable_of_continuous (by fun_prop)) (integrable_of_continuous (by fun_prop)) fun t => ?_
    rw [pow_one, mul_assoc]; exact mul_le_mul_of_nonneg_left (hprod_lb t) (pow_nonneg t.2.1 _)
  have ha := aa_pos y; have hq := qq_nonneg y
  refine le_trans ?_ hhh_lb
  have h3 := mul_le_mul_of_nonneg_left (Eint_add_two_le e' he ha) (by linarith : (0 : ℝ) ≤ 1 + qq y)
  interval_cases e'
  · have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Eint_zero_le ha) (by positivity : (0 : ℝ) ≤ 6 / aa y ^ 2)) (by linarith : (0 : ℝ) ≤ 1 + qq y)
    rw [show (1 - eps y) / aa y ^ (1 + 0) = (1 - Real.exp (-aa y)) / aa y - aa y * Real.exp (-aa y) / aa y -
      (1 + qq y) * (6 / aa y ^ 2 * (1 / aa y)) by unfold eps; field_simp; ring, Eint_zero ha]
    linarith [show 0 ≤ aa y * Real.exp (-aa y) / aa y by positivity]
  · have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Eint_one_le ha) (by positivity : (0 : ℝ) ≤ 6 / aa y ^ 2)) (by linarith : (0 : ℝ) ≤ 1 + qq y)
    rw [show (1 - eps y) / aa y ^ (1 + 1) = (1 - (1 + aa y) * Real.exp (-aa y)) / aa y ^ 2 -
      (1 + qq y) * (6 / aa y ^ 2 * (1 / aa y ^ 2)) by unfold eps; field_simp; ring, Eint_one ha]
    linarith

private noncomputable def TT (n : ℕ) (D : Finset (Fin n)) : ℝ :=
  ∫ y : Fin n → I, (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) / aa y ^ (n + D.card)

private noncomputable def RRr (n : ℕ) (D : Finset (Fin n)) : ℝ :=
  ∫ y : Fin n → I, (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) * eps y / aa y ^ (n + D.card)

private lemma JJ_ge (D : Finset (Fin n)) (K : ℝ) (hK : 0 ≤ K) :
    Real.exp (-K) * ((1 + K) * TT n D - (2 * n + 2 + 2 * K) * RRr n D) ≤ JJ n 1 D := by
  have hprod_ge (y : Fin n → I) :
      Real.exp (-K) * ((1 + K) - (2 * n + 2 + 2 * K) * eps y) / aa y ^ (n + D.card) ≤
        ∏ i, hh 1 (if i ∈ D then 1 else 0) y i := by
    have ha := aa_pos y; have he := eps_nonneg y; have haN : 0 < aa y ^ (n + D.card) := pow_pos ha _
    rcases le_or_gt (eps y) (1 / 2) with hcase | hcase
    · have h1 : (1 - eps y) ^ n / aa y ^ (n + D.card) ≤ ∏ i, hh 1 (if i ∈ D then 1 else 0) y i := by
        rw [← sum_indicator D, ← prod_pow_eq_pow_sum, show (1 - eps y) ^ n = ∏ _i : Fin n, (1 - eps y) by simp,
          ← prod_div_distrib]
        exact prod_le_prod (fun _ _ => div_nonneg (by linarith) (pow_nonneg ha.le _))
          fun i _ => hh_ge y i _ (by split_ifs <;> omega)
      have h3 : Real.exp ((n : ℝ) * -(2 * eps y)) ≤ (1 - eps y) ^ n := by
        rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le he hcase) n
      have h4 : Real.exp (-K) * ((1 + K) - (2 * n + 2 + 2 * K) * eps y) ≤ Real.exp ((n : ℝ) * -(2 * eps y)) := by
        rw [show Real.exp ((n : ℝ) * -(2 * eps y)) = Real.exp (-K) * Real.exp (K - 2 * n * eps y) by
          rw [← Real.exp_add]; congr 1; ring]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        nlinarith [Real.add_one_le_exp (K - 2 * n * eps y), mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + 2 * K) he]
      exact (div_le_div_of_nonneg_right (h4.trans h3) haN.le).trans h1
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])) haN.le)
        (prod_nonneg fun i _ => hh_nonneg _ _ y i)
  have hcP : Continuous fun y : Fin n → I => ∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0) := by fun_prop
  have hcT : Continuous fun y : Fin n → I => (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) / aa y ^ (n + D.card) :=
    Continuous.div hcP (continuous_aa.pow _) fun y => (pow_pos (aa_pos y) _).ne'
  have hcR : Continuous fun y : Fin n → I => (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) * eps y / aa y ^ (n + D.card) :=
    Continuous.div (hcP.mul continuous_eps) (continuous_aa.pow _) fun y => (pow_pos (aa_pos y) _).ne'
  have hint_JJ : Integrable (fun y : Fin n → I => (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) *
      ∏ i, hh 1 (if i ∈ D then 1 else 0) y i) volume := by
    let F : (Fin n → I) × (Fin n → I) → ℝ := fun z => (∏ k, (z.2 k : ℝ) ^ (if k ∈ D then 1 else 0)) *
      ∏ i, ((z.1 i : ℝ) ^ (if i ∈ D then 1 else 0) * (1 - (z.1 i : ℝ)) ^ 1 *
        ∏ k ∈ univ.erase i, (1 - (z.1 i : ℝ) * (z.2 k : ℝ)))
    refine (integrable_of_continuous (ν := volume.prod volume) (show Continuous F by dsimp only [F]; fun_prop)).integral_prod_right.congr
      (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [F]; rw [integral_const_mul]; congr 1
    exact integral_fintype_prod_volume_eq_prod fun i (t : I) =>
      (t : ℝ) ^ (if i ∈ D then 1 else 0) * (1 - (t : ℝ)) ^ 1 * ∏ k ∈ univ.erase i, (1 - (t : ℝ) * (y k : ℝ))
  have h1 : Real.exp (-K) * ((1 + K) * TT n D - (2 * n + 2 + 2 * K) * RRr n D) =
      ∫ y : Fin n → I, (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) *
        (Real.exp (-K) * ((1 + K) - (2 * n + 2 + 2 * K) * eps y) / aa y ^ (n + D.card)) := by
    unfold TT RRr
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub
      ((integrable_of_continuous hcT).const_mul _) ((integrable_of_continuous hcR).const_mul _), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have ha := (pow_pos (aa_pos y) (n + D.card)).ne'; field_simp
  rw [h1]; unfold JJ
  refine integral_mono (integrable_of_continuous (hcP.mul (Continuous.div
    (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_eps)))
    (continuous_aa.pow _) fun y => (pow_pos (aa_pos y) _).ne'))) hint_JJ fun y =>
    mul_le_mul_of_nonneg_left (hprod_ge y) (prod_nonneg fun k _ => pow_nonneg (y k).2.1 _)

private noncomputable def ww (n : ℕ) (D : Finset (Fin n)) (l : ℝ) : ℝ :=
  l ^ (n + D.card - 1) * Real.exp (-l) * ∏ j : Fin n, Eint (if j ∈ D then 1 else 0) l

private lemma ww_nonneg (D : Finset (Fin n)) {l : ℝ} (hl : 0 ≤ l) : 0 ≤ ww n D l :=
  mul_nonneg (mul_nonneg (pow_nonneg hl _) (Real.exp_pos _).le) (prod_nonneg fun _ _ => Eint_nonneg _ _)

private lemma TT_eq (hn : 1 ≤ n) (D : Finset (Fin n)) :
    TT n D = 1 / ((n + D.card - 1).factorial : ℝ) * ∫ l in Set.Ioi (0 : ℝ), ww n D l := by
  have h := laplace (n := n) (n + D.card) (by omega) (fun j t => (t : ℝ) ^ (if j ∈ D then 1 else 0)) (fun _ => by fun_prop)
  exact h

private lemma integrableOn_ww (hn : 1 ≤ n) (D : Finset (Fin n)) : IntegrableOn (ww n D) (Set.Ioi 0) := by
  have hTT_pos : 0 < TT n D := by
    have h1 : ∫ y : Fin n → I, (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) / ((n : ℝ) + 1) ^ (n + D.card) ≤ TT n D :=
      integral_mono (integrable_of_continuous (by fun_prop))
        (integrable_of_continuous (Continuous.div (by fun_prop) (continuous_aa.pow _) fun y => (pow_pos (aa_pos y) _).ne'))
        fun y => div_le_div_of_nonneg_left (prod_nonneg fun k _ => pow_nonneg (y k).2.1 _)
          (pow_pos (aa_pos y) _) (pow_le_pow_left₀ (aa_pos y).le (by
            unfold aa; linarith [sum_le_sum fun k (_ : k ∈ univ) => (y k).2.2,
              show ∑ _k : Fin n, (1 : ℝ) = n by simp]) _)
    rw [integral_div, integral_fintype_prod_volume_eq_prod (fun k (t : I) => (t : ℝ) ^ (if k ∈ D then 1 else 0))] at h1
    simp only [integral_I_pow] at h1
    exact lt_of_lt_of_le (div_pos (prod_pos fun _ _ => by positivity) (by positivity)) h1
  refine Integrable.of_integral_ne_zero fun h0 => ?_
  have h := TT_eq hn D; rw [h0, mul_zero] at h; linarith

private lemma RRr_le (hn : 1 ≤ n) (D : Finset (Fin n)) (Λ : ℝ) (_hΛ : 0 < Λ) :
    RRr n D ≤ 1 / ((n + D.card + 1).factorial : ℝ) *
      ((22 * Λ ^ 2 + 36 * n) * (∫ l in Set.Ioi (0 : ℝ), ww n D l) + 88 * Real.exp (-(Λ / 2))) := by
  have heps_le (y : Fin n → I) : eps y ≤ (22 + 6 * qq y) / aa y ^ 2 := by
    have ha := aa_pos y
    have h1 : (1 + aa y) * Real.exp (-aa y) ≤ 16 / aa y ^ 2 := by
      have h2 : (aa y / 4 + 1) ^ 4 ≤ Real.exp (aa y) := by
        have h3 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (aa y / 4)) 4
        rwa [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (aa y / 4) = aa y by push_cast; ring] at h3
      have h4 : aa y ^ 2 * (1 + aa y) ≤ 16 * Real.exp (aa y) := by
        nlinarith [sq_nonneg (aa y), pow_pos ha 3, pow_pos ha 4]
      have h5 : Real.exp (-aa y) * Real.exp (aa y) = 1 := by rw [← Real.exp_add]; simp
      rw [le_div_iff₀ (by positivity)]
      calc (1 + aa y) * Real.exp (-aa y) * aa y ^ 2 = Real.exp (-aa y) * (aa y ^ 2 * (1 + aa y)) := by ring
        _ ≤ Real.exp (-aa y) * (16 * Real.exp (aa y)) := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
        _ = 16 := by rw [mul_comm 16, ← mul_assoc, h5, one_mul]
    unfold eps; rw [show (22 + 6 * qq y) / aa y ^ 2 = 16 / aa y ^ 2 + 6 * (1 + qq y) / aa y ^ 2 by field_simp; ring]; linarith
  have hsq_ww : ∫ l in Set.Ioi (0 : ℝ), l ^ 2 * ww n D l ≤
      Λ ^ 2 * (∫ l in Set.Ioi (0 : ℝ), ww n D l) + 4 * Real.exp (-(Λ / 2)) := by
    have hfun : (fun l : ℝ => l * Real.exp (-(l / 2))) = fun l => l ^ 1 * Real.exp (-(1 / 2 * l)) :=
      funext fun l => by rw [pow_one]; congr 2; ring
    have hint_id : IntegrableOn (fun l : ℝ => l * Real.exp (-(l / 2))) (Set.Ioi 0) :=
      hfun ▸ integrableOn_pow_mul_exp 1 (by norm_num)
    have hval_id : ∫ l in Set.Ioi (0 : ℝ), l * Real.exp (-(l / 2)) = 4 := by
      rw [hfun, integral_pow_mul_exp_Ioi 1 (by norm_num)]; norm_num
    have hrhs : ∫ l in Set.Ioi (0 : ℝ), (Λ ^ 2 * ww n D l + Real.exp (-(Λ / 2)) * (l * Real.exp (-(l / 2)))) =
        Λ ^ 2 * (∫ l in Set.Ioi (0 : ℝ), ww n D l) + 4 * Real.exp (-(Λ / 2)) := by
      rw [integral_add ((integrableOn_ww hn D).const_mul _) (hint_id.const_mul _),
        integral_const_mul, integral_const_mul, hval_id]; ring
    rw [← hrhs]
    refine integral_mono_of_nonneg
      ((ae_restrict_mem measurableSet_Ioi).mono fun l hl => mul_nonneg (sq_nonneg l) (ww_nonneg D (le_of_lt hl)))
      (((integrableOn_ww hn D).const_mul _).add (hint_id.const_mul _))
      ((ae_restrict_mem measurableSet_Ioi).mono fun l hl => ?_)
    have hl0 : (0 : ℝ) < l := hl
    rcases le_or_gt l Λ with hcase | hcase
    · linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl0.le hcase 2) (ww_nonneg D hl0.le),
        show 0 ≤ Real.exp (-(Λ / 2)) * (l * Real.exp (-(l / 2))) by positivity]
    · have hww_inv : ww n D l ≤ Real.exp (-l) / l := by
        unfold ww
        have hpe : ∏ j : Fin n, Eint (if j ∈ D then 1 else 0) l ≤ 1 / l ^ (n + D.card) := by
          rw [← sum_indicator D, ← prod_pow_eq_pow_sum, show (1 : ℝ) = ∏ _j : Fin n, (1 : ℝ) by simp, ← prod_div_distrib]
          exact prod_le_prod (fun _ _ => Eint_nonneg _ _) fun j _ => by
            split_ifs
            · simpa using Eint_one_le hl0
            · simpa using Eint_zero_le hl0
        obtain ⟨N, hN⟩ : ∃ N, n + D.card = N + 1 := ⟨n + D.card - 1, by omega⟩
        rw [show Real.exp (-l) / l = l ^ (n + D.card - 1) * Real.exp (-l) * (1 / l ^ (n + D.card)) by
          rw [hN, Nat.add_sub_cancel, pow_succ]; field_simp]
        exact mul_le_mul_of_nonneg_left hpe (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hww_inv (sq_nonneg l)
      rw [show l ^ 2 * (Real.exp (-l) / l) = l * Real.exp (-l) by field_simp,
        show Real.exp (-l) = Real.exp (-(l / 2)) * Real.exp (-(l / 2)) by rw [← Real.exp_add]; congr 1; ring] at h2
      have h5 : Real.exp (-(l / 2)) ≤ Real.exp (-(Λ / 2)) := Real.exp_le_exp.mpr (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h5 (show 0 ≤ l * Real.exp (-(l / 2)) by positivity),
        mul_nonneg (sq_nonneg Λ) (ww_nonneg D hl0.le)]
  have hdiv2 : ∫ y : Fin n → I, (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) / aa y ^ (n + D.card + 2) =
      1 / ((n + D.card + 1).factorial : ℝ) * ∫ l in Set.Ioi (0 : ℝ), l ^ 2 * ww n D l := by
    have h := laplace (n := n) (n + D.card + 2) (by omega)
      (fun j t => (t : ℝ) ^ (if j ∈ D then 1 else 0)) (fun _ => by fun_prop)
    rw [h, show n + D.card + 2 - 1 = n + D.card + 1 by omega]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun l _ => ?_
    show l ^ (n + D.card + 1) * Real.exp (-l) * ∏ j : Fin n, Eint (if j ∈ D then 1 else 0) l =
      l ^ 2 * (l ^ (n + D.card - 1) * Real.exp (-l) * ∏ j : Fin n, Eint (if j ∈ D then 1 else 0) l)
    rw [show l ^ (n + D.card + 1) = l ^ 2 * l ^ (n + D.card - 1) by rw [← pow_add]; congr 1; omega]; ring
  have hsq_j (j0 : Fin n) : ∫ y : Fin n → I, (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) * (y j0 : ℝ) ^ 2 /
        aa y ^ (n + D.card + 2) ≤ 1 / ((n + D.card + 1).factorial : ℝ) * (6 * ∫ l in Set.Ioi (0 : ℝ), ww n D l) := by
    have h := laplace (n := n) (n + D.card + 2) (by omega)
      (fun j t => (t : ℝ) ^ ((if j ∈ D then 1 else 0) + (if j = j0 then 2 else 0))) (fun _ => by fun_prop)
    simp only [show ∀ y : Fin n → I, ∏ j, (y j : ℝ) ^ ((if j ∈ D then 1 else 0) + (if j = j0 then 2 else 0)) =
      (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) * (y j0 : ℝ) ^ 2 from fun y => by
        simp only [pow_add, prod_mul_distrib]; congr 1
        rw [prod_eq_single j0] <;> simp +contextual] at h
    rw [h, show n + D.card + 2 - 1 = n + D.card + 1 by omega]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg
      ((ae_restrict_mem measurableSet_Ioi).mono fun l hl =>
        mul_nonneg (by have : (0 : ℝ) < l := hl; positivity) (prod_nonneg fun _ _ => Eint_nonneg _ _))
      ((integrableOn_ww hn D).const_mul _) ((ae_restrict_mem measurableSet_Ioi).mono fun l hl => ?_)
    have hl0 : (0 : ℝ) < l := hl
    have h1 : ∏ j : Fin n, Eint ((if j ∈ D then 1 else 0) + (if j = j0 then 2 else 0)) l ≤
        6 / l ^ 2 * ∏ j : Fin n, Eint (if j ∈ D then 1 else 0) l := by
      rw [← mul_prod_erase univ _ (mem_univ j0), ← mul_prod_erase univ (fun j : Fin n => Eint (if j ∈ D then 1 else 0) l)
        (mem_univ j0), ← mul_assoc, if_pos rfl,
        prod_congr rfl fun j hj => by rw [if_neg (ne_of_mem_erase hj), add_zero]]
      exact mul_le_mul_of_nonneg_right (Eint_add_two_le _ (by split_ifs <;> omega) hl0)
        (prod_nonneg fun _ _ => Eint_nonneg _ _)
    calc l ^ (n + D.card + 1) * Real.exp (-l) * ∏ j : Fin n, Eint ((if j ∈ D then 1 else 0) + (if j = j0 then 2 else 0)) l
        ≤ l ^ (n + D.card + 1) * Real.exp (-l) * (6 / l ^ 2 * ∏ j : Fin n, Eint (if j ∈ D then 1 else 0) l) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 6 * ww n D l := by
          unfold ww; rw [show l ^ (n + D.card + 1) = l ^ 2 * l ^ (n + D.card - 1) by rw [← pow_add]; congr 1; omega]
          field_simp
  have hcP : Continuous fun y : Fin n → I => ∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0) := by fun_prop
  have hc0 : Continuous fun y : Fin n → I => (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) / aa y ^ (n + D.card + 2) :=
    Continuous.div hcP (continuous_aa.pow _) fun y => (pow_pos (aa_pos y) _).ne'
  have hcj (j0 : Fin n) : Continuous fun y : Fin n → I =>
      (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) * (y j0 : ℝ) ^ 2 / aa y ^ (n + D.card + 2) :=
    Continuous.div (hcP.mul (by fun_prop)) (continuous_aa.pow _) fun y => (pow_pos (aa_pos y) _).ne'
  have h1 : RRr n D ≤ 22 * (∫ y : Fin n → I, (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) / aa y ^ (n + D.card + 2)) +
      ∑ j0 : Fin n, 6 * (∫ y : Fin n → I, (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) * (y j0 : ℝ) ^ 2 /
        aa y ^ (n + D.card + 2)) := by
    have hsplit : 22 * (∫ y : Fin n → I, (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) / aa y ^ (n + D.card + 2)) +
        ∑ j0 : Fin n, 6 * (∫ y : Fin n → I, (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) * (y j0 : ℝ) ^ 2 /
          aa y ^ (n + D.card + 2)) = ∫ y : Fin n → I,
        (22 * ((∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) / aa y ^ (n + D.card + 2)) +
          ∑ j0 : Fin n, 6 * ((∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) * (y j0 : ℝ) ^ 2 /
            aa y ^ (n + D.card + 2))) := by
      rw [integral_add ((integrable_of_continuous hc0).const_mul _)
        (integrable_finsetSum _ fun j0 _ => (integrable_of_continuous (hcj j0)).const_mul _),
        integral_const_mul, integral_finsetSum _ fun j0 _ => (integrable_of_continuous (hcj j0)).const_mul _]
      congr 1; exact sum_congr rfl fun j0 _ => (integral_const_mul _ _).symm
    rw [hsplit]; unfold RRr
    refine integral_mono (integrable_of_continuous (Continuous.div (hcP.mul continuous_eps)
      (continuous_aa.pow _) fun y => (pow_pos (aa_pos y) _).ne'))
      (integrable_of_continuous ((hc0.const_mul 22).add (continuous_finsetSum _ fun j0 _ => (hcj j0).const_mul 6))) fun y => ?_
    have ha := aa_pos y
    have h2 : ∑ j0 : Fin n, 6 * ((∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) * (y j0 : ℝ) ^ 2 / aa y ^ (n + D.card + 2)) =
        6 * ((∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) * qq y / aa y ^ (n + D.card + 2)) := by
      unfold qq; rw [mul_sum, sum_div, mul_sum]
    rw [h2, show 22 * ((∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) / aa y ^ (n + D.card + 2)) +
      6 * ((∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) * qq y / aa y ^ (n + D.card + 2)) =
      (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) * ((22 + 6 * qq y) / aa y ^ 2) / aa y ^ (n + D.card) by
        rw [pow_add]; field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (heps_le y) (prod_nonneg fun k _ => pow_nonneg (y k).2.1 _))
      (pow_pos ha _).le
  have h4 : ∑ j0 : Fin n, 6 * (∫ y : Fin n → I, (∏ k, (y k : ℝ) ^ (if k ∈ D then 1 else 0)) * (y j0 : ℝ) ^ 2 /
        aa y ^ (n + D.card + 2)) ≤ (n : ℝ) * (6 * (1 / ((n + D.card + 1).factorial : ℝ) *
        (6 * ∫ l in Set.Ioi (0 : ℝ), ww n D l))) := by
    calc _ ≤ ∑ _j0 : Fin n, 6 * (1 / ((n + D.card + 1).factorial : ℝ) * (6 * ∫ l in Set.Ioi (0 : ℝ), ww n D l)) :=
          sum_le_sum fun j0 _ => mul_le_mul_of_nonneg_left (hsq_j j0) (by norm_num)
      _ = _ := by simp
  rw [hdiv2] at h1
  have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_ww (by positivity : (0 : ℝ) ≤ 1 / ((n + D.card + 1).factorial : ℝ))) (by norm_num : (0 : ℝ) ≤ 22)
  linarith

private lemma JJ_lower (hn : 76 ≤ n) (D : Finset (Fin n)) (L : ℝ) (hL1 : 1 ≤ L)
    (hLn : Real.exp (-L) = 1 / n) (hL2 : 1 + L ≤ n / 2) (hk : (D.card : ℝ) * (1 + L) ≤ n / 2)
    (H1 : 5472 * (n : ℝ) + 5632 * n * L ^ 2 + 428032 * L ^ 2 ≤ 2 * n ^ 2)
    (H2 : 35200 * L ≤ (n : ℝ) ^ 2) :
    Real.exp (-75) / (100 * n * L * ((n + D.card - 1).factorial : ℝ)) ≤ JJ n 1 D := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (76 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  set W := ∫ l in Set.Ioi (0 : ℝ), ww n D l
  have hWge : 1 / (100 * n * L) ≤ W := by
    set c0 : ℝ := 1 - 1 / n; set c1 : ℝ := 1 - (1 + L) / n
    have hc0_nn : 0 ≤ c0 := by dsimp [c0]; rw [sub_nonneg, div_le_one hn0]; linarith
    have hc0_le : c0 ≤ 1 := by dsimp [c0]; linarith [show (0 : ℝ) ≤ 1 / n by positivity]
    have hc1_nn : 0 ≤ c1 := by dsimp [c1]; rw [sub_nonneg, div_le_one hn0]; linarith
    have hprodc : Real.exp (-2) / 2 ≤ ∏ j : Fin n, (if j ∈ D then c1 else c0) := by
      rw [prod_ite, prod_const, prod_const, show (univ.filter fun j : Fin n => j ∈ D).card = D.card by simp]
      have h1 : 1 / 2 ≤ c1 ^ D.card := by
        have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((1 + L) / n) by
          have : (1 + L) / n ≤ 1 / 2 := (div_le_iff₀ hn0).mpr (by linarith)
          linarith) D.card
        have h4 : (D.card : ℝ) * ((1 + L) / n) ≤ 1 / 2 := by rw [← mul_div_assoc, div_le_iff₀ hn0]; linarith
        rw [show 1 + -((1 + L) / n) = c1 by dsimp [c1]; ring] at h2; linarith
      have h6 : Real.exp (-2) ≤ c0 ^ (univ.filter fun j : Fin n => ¬ j ∈ D).card := by
        have h8 := pow_le_pow_left₀ (Real.exp_pos _).le
          (exp_neg_two_mul_le (z := 1 / (n : ℝ)) (by positivity) ((div_le_div_iff₀ hn0 (by norm_num)).mpr (by linarith))) n
        rw [← Real.exp_nat_mul, show (n : ℝ) * -(2 * (1 / (n : ℝ))) = -2 by field_simp] at h8
        exact h8.trans (pow_le_pow_of_le_one hc0_nn hc0_le ((card_le_card (filter_subset _ _)).trans (by simp)))
      linarith [mul_le_mul h1 h6 (Real.exp_pos (-2)).le (pow_nonneg hc1_nn _)]
    have hpt : ∀ l ∈ Set.Icc L (L + 1), Real.exp (-3) / (2 * n * (L + 1)) ≤ ww n D l := fun l hl => by
      have hl0 : 0 < l := by linarith [hl.1]
      have hprod : (∏ j : Fin n, (if j ∈ D then c1 else c0)) / l ^ (n + D.card) ≤
          ∏ j : Fin n, Eint (if j ∈ D then 1 else 0) l := by
        rw [← sum_indicator D, ← prod_pow_eq_pow_sum, ← prod_div_distrib]
        refine prod_le_prod (fun j _ => div_nonneg (by split_ifs; exacts [hc1_nn, hc0_nn]) (pow_nonneg hl0.le _)) fun j _ => ?_
        by_cases hj : j ∈ D
        · simp only [if_pos hj, Eint_one hl0, show (1 + 1 : ℕ) = 2 by norm_num]
          rw [div_le_div_iff_of_pos_right (by positivity)]
          have hanti : (1 + l) * Real.exp (-l) ≤ (1 + L) * Real.exp (-L) := by
            rw [show Real.exp (-L) = Real.exp (l - L) * Real.exp (-l) by rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (by nlinarith [Real.add_one_le_exp (l - L), mul_nonneg hL0.le (sub_nonneg.mpr hl.1)]) (Real.exp_pos _).le
          rw [hLn] at hanti; dsimp [c1]; linarith [show (1 + L) * (1 / (n : ℝ)) = (1 + L) / n by ring]
        · simp only [if_neg hj, Eint_zero hl0, add_zero, pow_one, div_le_div_iff_of_pos_right hl0, c0]
          linarith [hLn ▸ Real.exp_le_exp.mpr (by linarith [hl.1] : -l ≤ -L)]
      unfold ww; obtain ⟨N, hN⟩ : ∃ N, n + D.card = N + 1 := ⟨n + D.card - 1, by omega⟩
      have h6 := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ l ^ (n + D.card - 1) * Real.exp (-l))
      rw [show l ^ (n + D.card - 1) * Real.exp (-l) * ((∏ j : Fin n, (if j ∈ D then c1 else c0)) / l ^ (n + D.card)) =
        Real.exp (-l) * (∏ j : Fin n, (if j ∈ D then c1 else c0)) / l by rw [hN, Nat.add_sub_cancel, pow_succ]; field_simp] at h6
      refine le_trans ?_ h6
      have h4 : Real.exp (-(L + 1)) = 1 / n * Real.exp (-1) := by rw [neg_add, Real.exp_add, hLn]
      rw [show Real.exp (-3) / (2 * n * (L + 1)) = Real.exp (-(L + 1)) * (Real.exp (-2) / 2) / (L + 1) by
        rw [h4, show Real.exp (-3) = Real.exp (-1) * Real.exp (-2) by rw [← Real.exp_add]; norm_num]; field_simp]
      calc Real.exp (-(L + 1)) * (Real.exp (-2) / 2) / (L + 1)
          ≤ Real.exp (-l) * (∏ j : Fin n, (if j ∈ D then c1 else c0)) / (L + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul (Real.exp_le_exp.mpr (by linarith [hl.2])) hprodc
              (by positivity) (Real.exp_pos _).le) (by linarith)
        _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (by linarith [show (0 : ℝ) ≤ Real.exp (-2) / 2 by positivity])) hl0 hl.2
    have hsub : Set.Icc L (L + 1) ⊆ Set.Ioi (0 : ℝ) := fun l hl => lt_of_lt_of_le hL0 hl.1
    have h2 := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Icc
      (measure_Icc_lt_top (a := L) (b := L + 1)).ne hpt ((integrableOn_ww hn1 D).mono_set hsub)
    rw [show (volume : Measure ℝ).real (Set.Icc L (L + 1)) = 1 by simp [Measure.real, Real.volume_Icc], mul_one] at h2
    have hmono := setIntegral_mono_set (integrableOn_ww hn1 D)
      ((ae_restrict_mem measurableSet_Ioi).mono fun l hl => ww_nonneg D (le_of_lt hl)) hsub.eventuallyLE
    refine le_trans ?_ (h2.trans hmono)
    have he3 : Real.exp 3 ≤ 21 := by
      have h1 := Real.exp_one_lt_d9; have h2 := Real.exp_pos 1
      rw [show Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 by rw [← Real.exp_add, ← Real.exp_add]; norm_num]
      nlinarith [show Real.exp 1 * Real.exp 1 ≤ 7.4 by nlinarith]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : 2 * (n : ℝ) * (L + 1) * Real.exp 3 ≤ 100 * n * L := by
      nlinarith [mul_le_mul_of_nonneg_left he3 (show (0 : ℝ) ≤ 2 * n * (L + 1) by positivity)]
    have h6 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-3)).le
    have h7 : Real.exp (-3) * Real.exp 3 = 1 := by rw [← Real.exp_add]; simp
    nlinarith [show Real.exp (-3) * (2 * (n : ℝ) * (L + 1) * Real.exp 3) = 2 * n * (L + 1) by
      linear_combination (2 * (n : ℝ) * (L + 1)) * h7]
  have hWpos : 0 < W := lt_of_lt_of_le (by positivity) hWge
  have hT := TT_eq hn1 D
  have hR := RRr_le hn1 D (4 * L) (by linarith)
  rw [show Real.exp (-(4 * L / 2)) = 1 / (n : ℝ) ^ 2 by
    rw [show -(4 * L / 2) = -L + -L by ring, Real.exp_add, hLn]; field_simp] at hR
  obtain ⟨N, hN⟩ : ∃ N, n + D.card = N + 1 := ⟨n + D.card - 1, by omega⟩
  rw [hN] at hT hR ⊢; simp only [Nat.add_sub_cancel] at hT ⊢
  have hNn : (n : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (show n ≤ N + 1 by omega)
  have hfact : ((N + 1 + 1).factorial : ℝ) = ((N : ℝ) + 2) * ((N : ℝ) + 1) * (N.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hkey : (2 * (n : ℝ) + 2 + 2 * 75) * RRr n D ≤ 75 * TT n D := by
    rw [hT]; refine (mul_le_mul_of_nonneg_left hR (by positivity)).trans ?_; rw [hfact]
    have h3 : (2 * (n : ℝ) + 2 + 2 * 75) * (88 * (1 / (n : ℝ) ^ 2)) ≤ (n : ℝ) ^ 2 * W := by
      calc (2 * (n : ℝ) + 2 + 2 * 75) * (88 * (1 / (n : ℝ) ^ 2))
          ≤ 352 / n := by
            rw [show (2 * (n : ℝ) + 2 + 2 * 75) * (88 * (1 / (n : ℝ) ^ 2)) = (2 * (n : ℝ) + 152) * 88 / (n : ℝ) ^ 2 by ring,
              div_le_div_iff₀ (by positivity) hn0]; nlinarith
        _ ≤ (n : ℝ) ^ 2 * (1 / (100 * n * L)) := by
            rw [show (n : ℝ) ^ 2 * (1 / (100 * n * L)) = n / (100 * L) by field_simp,
              div_le_div_iff₀ hn0 (by positivity)]; nlinarith
        _ ≤ (n : ℝ) ^ 2 * W := mul_le_mul_of_nonneg_left hWge (by positivity)
    have hnum : (2 * (n : ℝ) + 2 + 2 * 75) * ((22 * (4 * L) ^ 2 + 36 * n) * W + 88 * (1 / (n : ℝ) ^ 2)) ≤
        75 * (n : ℝ) ^ 2 * W := by
      have h2 : (2 * (n : ℝ) + 2 + 2 * 75) * (22 * (4 * L) ^ 2 + 36 * n) ≤ 74 * (n : ℝ) ^ 2 := by
        nlinarith [sq_nonneg L, mul_nonneg hn0.le (sq_nonneg L)]
      rw [mul_add]; linarith [mul_le_mul_of_nonneg_right h2 hWpos.le]
    rw [show (2 * (n : ℝ) + 2 + 2 * 75) * (1 / (((N : ℝ) + 2) * ((N : ℝ) + 1) * (N.factorial : ℝ)) *
      ((22 * (4 * L) ^ 2 + 36 * n) * W + 88 * (1 / (n : ℝ) ^ 2))) =
      (2 * (n : ℝ) + 2 + 2 * 75) * ((22 * (4 * L) ^ 2 + 36 * n) * W + 88 * (1 / (n : ℝ) ^ 2)) /
      (((N : ℝ) + 2) * ((N : ℝ) + 1) * (N.factorial : ℝ)) by ring,
      div_le_iff₀ (by positivity)]
    have hN2 : (n : ℝ) ^ 2 ≤ ((N : ℝ) + 2) * ((N : ℝ) + 1) := by nlinarith
    have h10 : 75 * (1 / (N.factorial : ℝ) * W) * (((N : ℝ) + 2) * ((N : ℝ) + 1) * (N.factorial : ℝ)) =
        75 * W * (((N : ℝ) + 2) * ((N : ℝ) + 1)) := by have : (0 : ℝ) < N.factorial := (by positivity); field_simp
    rw [h10]; nlinarith [mul_le_mul_of_nonneg_left hN2 (by positivity : (0 : ℝ) ≤ 75 * W)]
  calc Real.exp (-75) / (100 * n * L * (N.factorial : ℝ))
      = Real.exp (-75) * (1 / (N.factorial : ℝ) * (1 / (100 * n * L))) := by field_simp
    _ ≤ Real.exp (-75) * TT n D := by
        rw [hT]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWge (by positivity)) (Real.exp_pos _).le
    _ ≤ JJ n 1 D := le_trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le) (JJ_ge D 75 (by norm_num))

end AnalyticLower

/- ### Part 6: Counting typed pairs and final refutation -/

section Refutation

private lemma card_Der_ge {n : ℕ} (C : Finset (Fin n)) : numDerangements C.card ≤ (Der C).card := by
  rw [← Fintype.card_coe C, ← card_derangements_eq_numDerangements, ← Finset.card_univ]
  refine card_le_card_of_injOn (fun g => Equiv.Perm.ofSubtype g.1) (fun g _ => ?_)
    (fun _ _ _ _ h => Subtype.ext (Equiv.Perm.ofSubtype_injective h))
  rw [mem_coe, Der, mem_filter]
  exact ⟨mem_univ _, fun i hi => by
    rw [Equiv.Perm.ofSubtype_apply_of_mem g.1 hi]
    exact ⟨(g.1 ⟨i, hi⟩).2, fun h => g.2 ⟨i, hi⟩ (Subtype.ext h)⟩,
    fun i hi => Equiv.Perm.ofSubtype_apply_of_not_mem g.1 hi⟩

private lemma numDerangements_ge (a : ℕ) (ha : 2 ≤ a) : a.factorial ≤ 3 * numDerangements a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    match a, ha with
    | 2, _ => decide
    | 3, _ => decide
    | (a + 4), _ =>
      have h1 := ih (a + 2) (by omega) (by omega); have h2 := ih (a + 3) (by omega) (by omega)
      rw [numDerangements_add_two (a + 2), show (a + 4).factorial = (a + 3) * ((a + 2).factorial + (a + 3).factorial) by
        rw [Nat.factorial_succ (a + 3), Nat.factorial_succ (a + 2)]; ring]
      calc (a + 3) * ((a + 2).factorial + (a + 3).factorial)
          ≤ (a + 3) * (3 * numDerangements (a + 2) + 3 * numDerangements (a + 3)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring

private lemma factorial_add_le (m k : ℕ) : (m + k).factorial ≤ m.factorial * (m + k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ, pow_succ]
    calc (m + k + 1) * (m + k).factorial ≤ (m + k + 1) * (m.factorial * (m + k) ^ k) := Nat.mul_le_mul_left _ ih
      _ ≤ (m + k + 1) * (m.factorial * (m + k + 1) ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k))
      _ = _ := by ring

private lemma sum_pairs_ge {n : ℕ} (M : ℕ) (hM : 2 * M ≤ n) (β : ℕ → ℝ) (hβ0 : ∀ k, 0 ≤ β k)
    (hβ : ∀ D : Finset (Fin n), D.card ≤ 2 * M → β D.card ≤ JJ n 1 D) :
    ∑ a ∈ Icc 2 M, ∑ b ∈ Icc 2 M, ((n.choose a : ℝ) * ((n - a).choose b : ℝ) *
        (numDerangements a : ℝ) * (numDerangements b : ℝ) * β (a + b)) ≤
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        (if Disjoint A B then ((Der A).card : ℝ) * ((Der B).card : ℝ) * JJ n 1 (A ∪ B) else 0) := by
  have hG0 (A B : Finset (Fin n)) : (0 : ℝ) ≤
      if Disjoint A B then ((Der A).card : ℝ) * ((Der B).card : ℝ) * JJ n 1 (A ∪ B) else 0 := by
    split_ifs
    · exact mul_nonneg (by positivity) (integral_nonneg fun y =>
        mul_nonneg (prod_nonneg fun k _ => pow_nonneg (y k).2.1 _) (prod_nonneg fun i _ => hh_nonneg _ _ y i))
    · exact le_rfl
  rw [show ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      (if Disjoint A B then ((Der A).card : ℝ) * ((Der B).card : ℝ) * JJ n 1 (A ∪ B) else 0) =
    ∑ a ∈ range (n + 1), ∑ A ∈ powersetCard a (univ : Finset (Fin n)), ∑ B : Finset (Fin n),
      (if Disjoint A B then ((Der A).card : ℝ) * ((Der B).card : ℝ) * JJ n 1 (A ∪ B) else 0) by
        rw [← powerset_univ, sum_powerset, card_univ, Fintype.card_fin]]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Icc 2 M) (fun a ha => by rw [mem_Icc] at ha; rw [mem_range]; omega)
    fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hG0 _ _)
  refine sum_le_sum fun a ha => ?_
  rw [mem_Icc] at ha
  have hinner : ∀ A ∈ powersetCard a (univ : Finset (Fin n)),
      ∑ b ∈ Icc 2 M, (((n - a).choose b : ℝ) * (numDerangements a : ℝ) * (numDerangements b : ℝ) * β (a + b)) ≤
      ∑ B : Finset (Fin n), (if Disjoint A B then ((Der A).card : ℝ) * ((Der B).card : ℝ) * JJ n 1 (A ∪ B) else 0) := by
    intro A hA
    have hAcard : A.card = a := (mem_powersetCard.mp hA).2
    have hAc : Aᶜ.card = n - a := by rw [card_compl, hAcard, Fintype.card_fin]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ Aᶜ.powerset) fun _ _ _ => hG0 A _)
    rw [sum_powerset]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Icc 2 M)
      (fun b hb => by rw [mem_Icc] at hb; rw [mem_range, hAc]; omega) fun _ _ _ => sum_nonneg fun _ _ => hG0 A _)
    refine sum_le_sum fun b hb => ?_
    rw [mem_Icc] at hb
    have h3 : ∀ B ∈ powersetCard b Aᶜ, (numDerangements a : ℝ) * (numDerangements b : ℝ) * β (a + b) ≤
        if Disjoint A B then ((Der A).card : ℝ) * ((Der B).card : ℝ) * JJ n 1 (A ∪ B) else 0 := fun B hB => by
      rw [mem_powersetCard] at hB
      have hd : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB => (mem_compl.mp (hB.1 hiB)) hiA
      have hcard : (A ∪ B).card = a + b := by rw [card_union_of_disjoint hd, hAcard, hB.2]
      rw [if_pos hd]
      have hJ := hβ (A ∪ B) (by rw [hcard]; omega); rw [hcard] at hJ
      have hDA : (numDerangements a : ℝ) ≤ ((Der A).card : ℝ) := by exact_mod_cast (hAcard ▸ card_Der_ge A)
      have hDB : (numDerangements b : ℝ) ≤ ((Der B).card : ℝ) := by exact_mod_cast (hB.2 ▸ card_Der_ge B)
      exact mul_le_mul (mul_le_mul hDA hDB (by positivity) (by positivity)) hJ (hβ0 _) (by positivity)
    have h5 := sum_le_sum h3; rw [sum_const, card_powersetCard, hAc, nsmul_eq_mul] at h5
    exact le_trans (le_of_eq (by ring)) h5
  have h8 := sum_le_sum hinner
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul] at h8
  exact le_trans (le_of_eq (by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring)) h8

private lemma term_ge (M n a b : ℕ) (hn : n = 16 * M ^ 2) (hM : 2 ≤ M) (ha2 : 2 ≤ a) (haM : a ≤ M)
    (hb2 : 2 ≤ b) (hbM : b ≤ M) :
    (n : ℝ) * (n + 1) / 18 * ((n + (a + b) - 1).factorial : ℝ) ≤
      ((n + 1).factorial : ℝ) * ((n.choose a : ℝ) * ((n - a).choose b : ℝ) *
        (numDerangements a : ℝ) * (numDerangements b : ℝ)) := by
  have hMn : 2 * M ≤ n := by rw [hn]; nlinarith
  have hn1 : 1 ≤ n := by omega
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hnR : (n : ℝ) = 16 * (M : ℝ) ^ 2 := by rw [hn]; push_cast; ring
  set u : ℝ := (n : ℝ) - 2 * M; set v : ℝ := (n : ℝ) + 2 * M
  have hu0 : 0 ≤ u := by dsimp [u]; rw [hnR]; nlinarith
  have hv0 : 0 < v := by dsimp [v]; rw [hnR]; positivity
  have hA : u ^ a ≤ (a.factorial : ℝ) * (n.choose a : ℝ) := by
    have h2 : ((n + 1 - a : ℕ) : ℝ) ^ a ≤ (a.factorial : ℝ) * (n.choose a : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n a ▸ Nat.pow_sub_le_descFactorial n a)
    refine le_trans (pow_le_pow_left₀ hu0 ?_ a) h2
    rw [Nat.cast_sub (by omega)]; push_cast; dsimp [u]; linarith [show (a : ℝ) ≤ M by exact_mod_cast haM]
  have hB : u ^ b ≤ (b.factorial : ℝ) * ((n - a).choose b : ℝ) := by
    have h2 : ((n - a + 1 - b : ℕ) : ℝ) ^ b ≤ (b.factorial : ℝ) * ((n - a).choose b : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (n - a) b ▸ Nat.pow_sub_le_descFactorial (n - a) b)
    refine le_trans (pow_le_pow_left₀ hu0 ?_ b) h2
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; dsimp [u]
    linarith [show (a : ℝ) ≤ M by exact_mod_cast haM, show (b : ℝ) ≤ M by exact_mod_cast hbM]
  have hDa : (a.factorial : ℝ) ≤ 3 * (numDerangements a : ℝ) := by exact_mod_cast numDerangements_ge a ha2
  have hDb : (b.factorial : ℝ) ≤ 3 * (numDerangements b : ℝ) := by exact_mod_cast numDerangements_ge b hb2
  have hX : u ^ (a + b) ≤ 9 * ((n.choose a : ℝ) * ((n - a).choose b : ℝ) *
      (numDerangements a : ℝ) * (numDerangements b : ℝ)) := by
    rw [pow_add]
    calc u ^ a * u ^ b ≤ ((a.factorial : ℝ) * (n.choose a : ℝ)) * ((b.factorial : ℝ) * ((n - a).choose b : ℝ)) :=
          mul_le_mul hA hB (pow_nonneg hu0 _) (by positivity)
      _ ≤ ((3 * (numDerangements a : ℝ)) * (n.choose a : ℝ)) * ((3 * (numDerangements b : ℝ)) * ((n - a).choose b : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hDa (by positivity)) (mul_le_mul_of_nonneg_right hDb (by positivity))
            (by positivity) (by positivity)
      _ = _ := by ring
  have hF : ((n + (a + b) - 1).factorial : ℝ) ≤ ((n - 1).factorial : ℝ) * v ^ (a + b) := by
    have h3 : ((n + (a + b) - 1).factorial : ℝ) ≤ ((n - 1).factorial : ℝ) * ((n + (a + b) - 1 : ℕ) : ℝ) ^ (a + b) := by
      have h1 := factorial_add_le (n - 1) (a + b); rw [show n - 1 + (a + b) = n + (a + b) - 1 by omega] at h1
      exact_mod_cast h1
    refine h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _) (by positivity))
    have h5 : ((n + (a + b) - 1 : ℕ) : ℝ) ≤ ((n + 2 * M : ℕ) : ℝ) := by exact_mod_cast (show n + (a + b) - 1 ≤ n + 2 * M by omega)
    push_cast at h5; exact h5
  have hratio : v ^ (a + b) ≤ 2 * u ^ (a + b) := by
    have h3 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(4 * M / v) by
      have : 4 * (M : ℝ) / v ≤ 2 := (div_le_iff₀ hv0).mpr (by dsimp [v]; nlinarith); linarith) (a + b)
    rw [show 1 + -(4 * (M : ℝ) / v) = u / v by dsimp [u, v]; field_simp; ring, div_pow] at h3
    have h5 : ((a + b : ℕ) : ℝ) * (4 * (M : ℝ) / v) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hv0]; dsimp [v]; rw [hnR]
      have : ((a + b : ℕ) : ℝ) ≤ 2 * M := by exact_mod_cast (show a + b ≤ 2 * M by omega)
      nlinarith
    have h7 : (1 : ℝ) / 2 ≤ u ^ (a + b) / v ^ (a + b) := by linarith
    rw [le_div_iff₀ (pow_pos hv0 _)] at h7; linarith
  have hfact : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * n * ((n - 1).factorial : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn1
    rw [Nat.add_sub_cancel_left, Nat.factorial_succ, show 1 + k = k + 1 by ring, Nat.factorial_succ]; push_cast; ring
  rw [hfact]
  calc (n : ℝ) * (n + 1) / 18 * ((n + (a + b) - 1).factorial : ℝ)
      ≤ (n : ℝ) * (n + 1) / 18 * (((n - 1).factorial : ℝ) * (2 * u ^ (a + b))) :=
        mul_le_mul_of_nonneg_left (hF.trans (mul_le_mul_of_nonneg_left hratio (by positivity))) (by positivity)
    _ = ((n : ℝ) + 1) * n * ((n - 1).factorial : ℝ) / 9 * u ^ (a + b) := by ring
    _ ≤ ((n : ℝ) + 1) * n * ((n - 1).factorial : ℝ) / 9 * (9 * ((n.choose a : ℝ) * ((n - a).choose b : ℝ) *
          (numDerangements a : ℝ) * (numDerangements b : ℝ))) := mul_le_mul_of_nonneg_left hX (by positivity)
    _ = _ := by ring

private lemma second_moment_lower (P n : ℕ) (hP : 200 ≤ P) (hn : n = 16 * P ^ 4) :
    Real.exp (-75) * (n : ℝ) ^ 2 / (115200 * Real.log n) ≤ secondMomentNumStableMatchings n (n + 1) := by
  have hPR : (200 : ℝ) ≤ P := by exact_mod_cast hP
  set L := Real.log n; set M := P ^ 2
  have hMR : (M : ℝ) = (P : ℝ) ^ 2 := by dsimp [M]; push_cast; ring
  have hM4 : (40000 : ℝ) ≤ M := by rw [hMR]; nlinarith
  have hnM : n = 16 * M ^ 2 := by rw [hn]; dsimp [M]; ring
  have hnR : (n : ℝ) = 16 * (M : ℝ) ^ 2 := by rw [hnM]; push_cast; ring
  have hn0 : (0 : ℝ) < n := by rw [hnR]; positivity
  have hL1 : 1 ≤ L := by
    rw [Real.le_log_iff_exp_le hn0]; linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ n by rw [hnR]; nlinarith]
  have hL8 : L ≤ 8 * P := by
    dsimp only [L]; rw [show (n : ℝ) = (2 * (P : ℝ)) ^ 4 by rw [hn]; push_cast; ring, Real.log_pow]
    push_cast; linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * P by positivity)]
  have hLn : Real.exp (-L) = 1 / n := by rw [Real.exp_neg, Real.exp_log hn0, one_div]
  have hLsq : L ^ 2 ≤ 64 * (M : ℝ) := by
    have := pow_le_pow_left₀ (by linarith) hL8 2; rw [hMR]; nlinarith
  have hPM : (P : ℝ) ≤ M := by rw [hMR]; nlinarith
  have H1 : 5472 * (n : ℝ) + 5632 * n * L ^ 2 + 428032 * L ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hLsq (show (0 : ℝ) ≤ 5632 * n by positivity)
    have h2 := mul_le_mul_of_nonneg_left hLsq (by norm_num : (0 : ℝ) ≤ 428032)
    rw [hnR] at h1 ⊢
    have h3 : (M : ℝ) ^ 2 ≥ 40000 * M := by nlinarith
    have h4 : (M : ℝ) ^ 3 ≥ 40000 * (M : ℝ) ^ 2 := by nlinarith
    have h5 : (M : ℝ) ^ 4 ≥ 40000 * (M : ℝ) ^ 3 := by nlinarith
    nlinarith
  have H2 : 35200 * L ≤ (n : ℝ) ^ 2 := by
    rw [hnR]; have : (M : ℝ) ^ 2 ≥ 40000 * M := (by nlinarith); nlinarith [sq_nonneg ((M : ℝ) ^ 2)]
  let β (k : ℕ) : ℝ := Real.exp (-75) / (100 * n * L * ((n + k - 1).factorial : ℝ))
  have hM2 : 2 ≤ M := by exact_mod_cast (show (2 : ℝ) ≤ M by linarith)
  have hMn : 2 * M ≤ n := by rw [hnM]; nlinarith
  have hn76 : 76 ≤ n := by exact_mod_cast (show (76 : ℝ) ≤ n by rw [hnR]; nlinarith)
  have hβ : ∀ D : Finset (Fin n), D.card ≤ 2 * M → β D.card ≤ JJ n 1 D := fun D hD =>
    JJ_lower hn76 D L hL1 hLn (by rw [hnR]; nlinarith)
      (by
        have hDr : (D.card : ℝ) ≤ 2 * M := by exact_mod_cast hD
        have hL4 : 1 + L ≤ 4 * (M : ℝ) := by rw [hMR]; nlinarith
        rw [hnR]; nlinarith) H1 H2
  have hsm := second_moment_ge n (n + 1)
  rw [Nat.add_sub_cancel_left, show (n + 1).descFactorial n = (n + 1).factorial by
    simpa [Nat.add_sub_cancel_left] using Nat.factorial_mul_descFactorial (show n ≤ n + 1 by omega)] at hsm
  refine le_trans ?_ hsm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_pairs_ge M hMn β (fun _ => by positivity) hβ) (by positivity))
  have hcard : ((Icc 2 M).card : ℝ) = (M : ℝ) - 1 := by rw [Nat.card_Icc, Nat.cast_sub (by omega)]; push_cast; ring
  have hdouble : ((M : ℝ) - 1) * (((M : ℝ) - 1) * (((n : ℝ) + 1) * Real.exp (-75) / (1800 * L))) ≤
      ((n + 1).factorial : ℝ) * ∑ a ∈ Icc 2 M, ∑ b ∈ Icc 2 M,
        ((n.choose a : ℝ) * ((n - a).choose b : ℝ) * (numDerangements a : ℝ) * (numDerangements b : ℝ) * β (a + b)) := by
    rw [mul_sum]
    have h1 : ∀ a ∈ Icc 2 M, ((M : ℝ) - 1) * (((n : ℝ) + 1) * Real.exp (-75) / (1800 * L)) ≤
        ((n + 1).factorial : ℝ) * ∑ b ∈ Icc 2 M,
          ((n.choose a : ℝ) * ((n - a).choose b : ℝ) * (numDerangements a : ℝ) * (numDerangements b : ℝ) * β (a + b)) := by
      intro a ha; rw [mul_sum]
      have hterm : ∀ b ∈ Icc 2 M, ((n : ℝ) + 1) * Real.exp (-75) / (1800 * L) ≤
          ((n + 1).factorial : ℝ) * ((n.choose a : ℝ) * ((n - a).choose b : ℝ) *
            (numDerangements a : ℝ) * (numDerangements b : ℝ) * β (a + b)) := fun b hb => by
        rw [mem_Icc] at ha hb
        have ht := term_ge M n a b hnM hM2 ha.1 ha.2 hb.1 hb.2
        have hpos : (0 : ℝ) ≤ β (a + b) := by positivity
        calc ((n : ℝ) + 1) * Real.exp (-75) / (1800 * L)
            = ((n : ℝ) * (n + 1) / 18 * ((n + (a + b) - 1).factorial : ℝ)) * β (a + b) := by
              dsimp only [β]; have : (0 : ℝ) < ((n + (a + b) - 1).factorial : ℝ) := (by positivity); field_simp; ring
          _ ≤ (((n + 1).factorial : ℝ) * ((n.choose a : ℝ) * ((n - a).choose b : ℝ) *
                (numDerangements a : ℝ) * (numDerangements b : ℝ))) * β (a + b) := mul_le_mul_of_nonneg_right ht hpos
          _ = _ := by ring
      have h2 := sum_le_sum hterm
      rwa [sum_const, nsmul_eq_mul, hcard] at h2
    have h3 := sum_le_sum h1; rwa [sum_const, nsmul_eq_mul, hcard] at h3
  refine le_trans ?_ hdouble
  have hsq : (n : ℝ) / 64 ≤ ((M : ℝ) - 1) * ((M : ℝ) - 1) := by rw [hnR]; nlinarith
  calc Real.exp (-75) * (n : ℝ) ^ 2 / (115200 * L)
      ≤ (n : ℝ) / 64 * (((n : ℝ) + 1) * Real.exp (-75) / (1800 * L)) := by
        rw [div_le_iff₀ (by positivity),
          show (n : ℝ) / 64 * (((n : ℝ) + 1) * Real.exp (-75) / (1800 * L)) * (115200 * L) =
            Real.exp (-75) * (n * (n + 1)) by field_simp; ring]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsq (by positivity)

private lemma not_second_moment : ¬ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    secondMomentNumStableMatchings n (n + 1) ≤ C * (expectedNumStableMatchings n (n + 1)) ^ 2 := by
  rintro ⟨C, hC, hev⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  set K : ℝ := 100 * C * 115200 * Real.exp 75
  set P : ℕ := max 200 (max N0 (⌈Real.exp K⌉₊ + 1))
  have hP200 : 200 ≤ P := le_max_left _ _
  have hPn : P ≤ 16 * P ^ 4 := by have := Nat.le_self_pow (by norm_num : 4 ≠ 0) P; omega
  have hn2 : 200000 ≤ 16 * P ^ 4 := by have := Nat.pow_le_pow_left hP200 4; norm_num at this; omega
  have h2 := second_moment_lower P (16 * P ^ 4) hP200 rfl
  have h1 := expected_le (16 * P ^ 4) hn2
  have h0 : 0 ≤ expectedNumStableMatchings (16 * P ^ 4) (16 * P ^ 4 + 1) :=
    integral_nonneg fun _ => Nat.cast_nonneg _
  have h3 := hN0 (16 * P ^ 4) ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hPn)
  have hnR0 : (0 : ℝ) < ((16 * P ^ 4 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 16 * P ^ 4 by omega)
  generalize hndef : ((16 * P ^ 4 : ℕ) : ℝ) = x at *
  generalize hLdef : Real.log x = L at *
  have hLK : K < L := by
    have hPK : ((⌈Real.exp K⌉₊ + 1 : ℕ) : ℝ) ≤ P := by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
    push_cast at hPK
    rw [← hLdef, Real.lt_log_iff_exp_lt hnR0]
    linarith [Nat.le_ceil (Real.exp K), show (P : ℝ) ≤ x by rw [← hndef]; exact_mod_cast hPn]
  have hL0 : 0 < L := lt_trans (by positivity) hLK
  have h8 : Real.exp (-75) * x ^ 2 / (115200 * L) ≤ 100 * C * x ^ 2 / L ^ 2 := by
    rw [show 100 * C * x ^ 2 / L ^ 2 = C * (10 * x / L) ^ 2 by field_simp; ring]
    exact h2.trans (h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) hC.le))
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h8
  have h11 : Real.exp (-75) * L ≤ 100 * C * 115200 :=
    le_of_mul_le_mul_right (by linarith : (Real.exp (-75) * L) * (x ^ 2 * L) ≤ (100 * C * 115200) * (x ^ 2 * L)) (by positivity)
  have h14 : L ≤ K := by
    calc L = Real.exp 75 * (Real.exp (-75) * L) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp 75 * (100 * C * 115200) := mul_le_mul_of_nonneg_left h11 (Real.exp_pos _).le
      _ = K := by dsimp [K]; ring
  linarith

end Refutation

end OMA

theorem OMA.disproof :
    ¬ (type_of% @Arxiv.«1701.08900».second_moment_one_extra_worker) :=
  OMA.not_second_moment
