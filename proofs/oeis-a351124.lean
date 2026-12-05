import OMAStatements.S_oeis_a351124

-- Problem: A351124: a(n) is the least k > 0 such that the set { prime(n), ..., prime(n+k-1) } can be partitioned into two disjoint sets with equal sum
-- Upstream: formal-conjectures statements/oeis-a351124.lean:0 (declaration OMA.S_oeis_a351124.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset

namespace A351124

def SubsetSum (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ P ⊆ S, ∑ p ∈ P, p = x

def Covers (S : Finset ℕ) (L U : ℕ) : Prop :=
  ∀ x : ℕ, L ≤ x → x ≤ U → SubsetSum S x

private lemma subsetSum_add {S T : Finset ℕ} {s t : ℕ} (hST : Disjoint S T)
    (hs : SubsetSum S s) (ht : SubsetSum T t) :
    SubsetSum (S ∪ T) (s + t) := by
  obtain ⟨P, hP, hPs⟩ := hs
  obtain ⟨Q, hQ, hQt⟩ := ht
  exact ⟨P ∪ Q, union_subset_union hP hQ, by
    rw [sum_union (hST.mono hP hQ), hPs, hQt]⟩

private lemma covers_insert {S : Finset ℕ} {L U p : ℕ} (h : Covers S L U)
    (hp : p ∉ S) (hfit : L + p ≤ U + 1) : Covers (insert p S) L (U + p) := by
  intro x hxL hxU
  by_cases hx : x ≤ U
  · obtain ⟨P, hP, hsum⟩ := h x hxL hx
    exact ⟨P, hP.trans (subset_insert _ _), hsum⟩
  · obtain ⟨P, hP, hsum⟩ := h (x - p) (by omega) (by omega)
    refine ⟨insert p P, insert_subset_insert _ hP, ?_⟩
    rw [sum_insert (fun hmem => hp (hP hmem)), hsum]
    omega

private lemma covers_union {S T : Finset ℕ} {L U : ℕ} (h : Covers S L U)
    (hST : Disjoint S T) (hfit : ∀ p ∈ T, L + p ≤ U + 1) :
    Covers (S ∪ T) L (U + ∑ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simpa using h
  | @insert p T hp ih =>
    have hsub : T ⊆ insert p T := subset_insert _ _
    have hprev := ih (hST.mono_right hsub) (fun q hq => hfit q (hsub hq))
    have hno : p ∉ S ∪ T := by
      simp only [mem_union, not_or]
      exact ⟨fun hpS => disjoint_left.mp hST hpS (mem_insert_self _ _), hp⟩
    have hf := hfit p (mem_insert_self _ _)
    have hnext := covers_insert hprev hno (by omega)
    simpa only [union_insert, sum_insert hp, Nat.add_left_comm, Nat.add_comm,
      Nat.add_assoc] using hnext

private lemma residue_sums {d p₀ : ℕ} (hd : 0 < d) (hcop : Nat.Coprime p₀ d)
    (R : Finset ℕ) (hR : R.card = d) (hmod : ∀ p ∈ R, p % d = p₀ % d) :
    ∀ x : ℕ, ∃ y, SubsetSum R y ∧ y % d = x % d := by
  have : NeZero d := ⟨hd.ne'⟩
  intro x
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime p₀ hcop
  let j := ((x : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)).val
  have hj : j < d := ZMod.val_lt _
  obtain ⟨P, hP, hjc⟩ := exists_subset_card_eq (show j ≤ R.card by omega)
  refine ⟨∑ p ∈ P, p, ⟨P, hP, rfl⟩, ?_⟩
  have hval : (j : ZMod d) = (x : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) :=
    ZMod.natCast_zmod_val _
  have he : ((↑(∑ p ∈ P, p) : ZMod d)) = (x : ZMod d) := by
    rw [Nat.cast_sum]
    calc
      (∑ p ∈ P, (p : ZMod d)) = ∑ _p ∈ P, (u : ZMod d) := by
        apply sum_congr rfl
        intro p hp
        rw [show (u : ZMod d) = (p₀ : ZMod d) from ZMod.coe_unitOfCoprime _ _]
        exact (ZMod.natCast_eq_natCast_iff p p₀ d).mpr (hmod p (hP hp))
      _ = (j : ZMod d) * (u : ZMod d) := by rw [sum_const, nsmul_eq_mul, hjc]
      _ = (x : ZMod d) := by rw [hval, mul_assoc, Units.inv_mul, mul_one]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val he

-- A subset of the reserve corrects the residue using a sum at most B.
private lemma covers_of_progression {S R : Finset ℕ} {L d c B : ℕ} (hd : 0 < d)
    (hSR : Disjoint S R) (hprog : ∀ j ≤ c, SubsetSum S (L + d * j))
    (hres : ∀ x : ℕ, ∃ y, SubsetSum R y ∧ y % d = x % d)
    (hB : (∑ p ∈ R, p) ≤ B) :
    Covers (S ∪ R) (L + B) (L + d * c) := by
  intro x hxL hxU
  obtain ⟨y, hy, hmod⟩ := hres (x - L)
  have hyB : y ≤ B := by
    obtain ⟨P, hP, hs⟩ := hy
    rw [← hs]
    exact (sum_le_sum_of_subset hP).trans hB
  let j := (x - L) / d - y / d
  have hquot : y / d ≤ (x - L) / d := Nat.div_le_div_right (by omega)
  have he : d * j + y = x - L := by
    dsimp [j]
    rw [Nat.mul_sub]
    have hyq := Nat.mod_add_div y d
    have hxq := Nat.mod_add_div (x - L) d
    have hmul := Nat.mul_le_mul_left d hquot
    omega
  have hj : j ≤ c := Nat.le_of_mul_le_mul_left (by omega) hd
  have hx : L + d * j + y = x := by omega
  exact hx ▸ subsetSum_add hSR (hprog j hj) hy

private lemma sum_pair_gaps_le (f : ℕ → ℕ) (hf : Monotone f) (m : ℕ) :
    ∑ i ∈ range m, (f (2 * i + 1) - f (2 * i)) ≤ f (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have h₁ := hf (show 2 * m ≤ 2 * m + 1 by omega)
    have h₂ := hf (show 2 * m + 1 ≤ 2 * (m + 1) by omega)
    omega

-- The sum of the gaps bounds how many pairs must be discarded.
private lemma repeated_gap (t : ℕ) (ht : 0 < t) (f : ℕ → ℕ) (hf : StrictMono f)
    (hb : f (2 * (2 * t ^ 9)) ≤ t ^ 10) :
    ∃ d, 0 < d ∧ d ≤ t ∧ ∃ F : Finset ℕ,
      F ⊆ range (2 * t ^ 9) ∧ t ^ 8 ≤ F.card ∧
        ∀ i ∈ F, f (2 * i + 1) = f (2 * i) + d := by
  let s := range (2 * t ^ 9)
  let gap (i : ℕ) := f (2 * i + 1) - f (2 * i)
  let good := s.filter (fun i => gap i ≤ t)
  let bad := s.filter (fun i => ¬ gap i ≤ t)
  have hbad : bad.card ≤ t ^ 9 := by
    have hsum : (∑ i ∈ s, gap i) ≤ t ^ 10 :=
      (sum_pair_gaps_le f hf.monotone (2 * t ^ 9)).trans hb
    have hcost : t * bad.card ≤ t ^ 10 := by
      calc
        t * bad.card = ∑ _i ∈ bad, t := by simp [Nat.mul_comm]
        _ ≤ ∑ i ∈ bad, gap i :=
          sum_le_sum fun i hi => by have := (mem_filter.mp hi).2; omega
        _ ≤ ∑ i ∈ s, gap i := sum_le_sum_of_subset (filter_subset _ _)
        _ ≤ t ^ 10 := hsum
    rw [show t ^ 10 = t * t ^ 9 by rw [pow_succ, Nat.mul_comm]] at hcost
    exact Nat.le_of_mul_le_mul_left hcost ht
  have hcards : good.card + bad.card = 2 * t ^ 9 := by
    simpa only [good, bad, s, card_range] using
      (card_filter_add_card_filter_not (s := s) (p := fun i => gap i ≤ t))
  have hgood : t ^ 9 ≤ good.card := by omega
  have hmaps : ∀ i ∈ good, gap i ∈ Icc 1 t := by
    intro i hi
    apply mem_Icc.mpr
    have hh := hf (show 2 * i < 2 * i + 1 by omega)
    exact ⟨by dsimp [gap]; omega, (mem_filter.mp hi).2⟩
  have hgoodpos : 0 < good.card := (pow_pos ht _).trans_le hgood
  obtain ⟨i, hi⟩ := card_pos.mp hgoodpos
  have hsize : (Icc 1 t).card * t ^ 8 ≤ good.card := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel, ← pow_succ'] using hgood
  obtain ⟨d, hd, hF⟩ :=
    exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps ⟨gap i, hmaps i hi⟩ hsize
  refine ⟨d, (mem_Icc.mp hd).1, (mem_Icc.mp hd).2,
    good.filter (fun i => gap i = d), (filter_subset _ _).trans (filter_subset _ _), hF, ?_⟩
  intro i hi
  have hh := hf (show 2 * i < 2 * i + 1 by omega)
  have hg := (mem_filter.mp hi).2
  dsimp [gap] at hg
  omega

private lemma pair_subset_sums {f : ℕ → ℕ} (hf : StrictMono f)
    (F : Finset ℕ) {d : ℕ} (hgap : ∀ i ∈ F, f (2 * i + 1) = f (2 * i) + d) :
    ∃ S : Finset ℕ, ∃ L : ℕ,
      (∀ p ∈ S, ∃ i ∈ F, p = f (2 * i) ∨ p = f (2 * i + 1)) ∧
      (∑ p ∈ S, p) = 2 * L + d * F.card ∧
      ∀ j ≤ F.card, SubsetSum S (L + d * j) := by
  classical
  let left (i : ℕ) := f (2 * i)
  let right (i : ℕ) := f (2 * i + 1)
  let L := ∑ i ∈ F, left i
  let S := F.image left ∪ F.image right
  have hleft : Function.Injective left := by
    intro i j hij
    have : 2 * i = 2 * j := hf.injective hij
    omega
  have hright : Function.Injective right := by
    intro i j hij
    have : 2 * i + 1 = 2 * j + 1 := hf.injective hij
    omega
  have hdj : Disjoint (F.image left) (F.image right) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨i, _, hi⟩ := mem_image.mp hp
    obtain ⟨j, _, hj⟩ := mem_image.mp hq
    have : 2 * i = 2 * j + 1 := hf.injective (hi.trans hj.symm)
    omega
  refine ⟨S, L, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      exact ⟨i, hi, Or.inl rfl⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      exact ⟨i, hi, Or.inr rfl⟩
  · rw [sum_union hdj, sum_image hleft.injOn, sum_image hright.injOn]
    have he : (∑ i ∈ F, right i) = L + F.card * d := by
      calc
        _ = ∑ i ∈ F, (left i + d) := sum_congr rfl hgap
        _ = _ := by simp [L, sum_add_distrib]
    rw [he]
    ring
  · intro j hj
    obtain ⟨J, hJ, hjc⟩ := exists_subset_card_eq hj
    let index (i : ℕ) := if i ∈ J then 2 * i + 1 else 2 * i
    have hindex : Function.Injective index := by
      intro a b hab
      dsimp [index] at hab
      split_ifs at hab <;> omega
    refine ⟨F.image (f ∘ index), ?_, ?_⟩
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      by_cases h : i ∈ J
      · exact mem_union_right _ (mem_image.mpr ⟨i, hi, by simp [index, h, right]⟩)
      · exact mem_union_left _ (mem_image.mpr ⟨i, hi, by simp [index, h, left]⟩)
    · rw [sum_image (hf.injective.comp hindex).injOn]
      have hfilter : F.filter (fun i => i ∈ J) = J := by
        ext i
        exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hJ h, h⟩⟩
      calc
        (∑ i ∈ F, (f ∘ index) i) = ∑ i ∈ F, (left i + if i ∈ J then d else 0) := by
          apply sum_congr rfl
          intro i hi
          by_cases h : i ∈ J
          · simpa [index, h, left] using hgap i hi
          · simp [index, h, left]
        _ = L + d * j := by
          rw [sum_add_distrib, ← sum_filter, hfilter]
          simp [L, hjc, Nat.mul_comm]

open Filter in
private lemma choose_scale (B : ℕ) :
    ∃ t : ℕ, B ≤ t ∧ 64 ≤ t ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 10 →
      8 * t ^ (k - 1) ≤ Nat.primeCounting (t ^ k) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hcast.eventually (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 1000 by norm_num)))
  let t := max (max B 64) N
  have htB : B ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
  have ht64 : 64 ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨t, htB, ht64, ?_⟩
  have ht : (64 : ℝ) ≤ t := by exact_mod_cast ht64
  have htlog := hN t (le_max_right _ _)
  change ‖Real.log (t : ℝ)‖ ≤ (1 / 1000 : ℝ) * ‖(t : ℝ)‖ at htlog
  have htlog_nonneg : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg htlog_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg t)] at htlog
  intro k hk hk10
  have hkR : (k : ℝ) ≤ 10 := by exact_mod_cast hk10
  let x : ℝ := (t : ℝ) ^ k
  have hx : (t : ℝ) ≤ x := by
    exact le_self_pow₀ (by linarith) (by omega)
  have hxlog : Real.log x ≤ (t : ℝ) / 100 := by
    exact (show Real.log x ≤ 10 * Real.log (t : ℝ) by
      rw [show x = (t : ℝ) ^ k from rfl, Real.log_pow]
      exact mul_le_mul_of_nonneg_right hkR htlog_nonneg).trans (by linarith)
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hxnext : Real.log (x + 1) ≤ 1 + Real.log x := by
    calc
      _ ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) (by linarith)
      _ ≤ _ := by linarith [Real.log_two_lt_d9]
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hnum : x / 4 ≤ x * Real.log 2 - Real.log (x + 1) := by
    linarith [mul_le_mul_of_nonneg_left hhalf (show 0 ≤ x by linarith)]
  have hcheb := (div_le_iff₀ (show 0 < Real.log ((↑(t ^ k : ℕ)) : ℝ) by
    simpa only [Nat.cast_pow] using hlogpos)).mp (Chebyshev.pi_ge (t ^ k))
  push_cast at hcheb
  change x * Real.log 2 - Real.log (x + 1) ≤ (Nat.primeCounting (t ^ k) : ℝ) * Real.log x at hcheb
  have hmul : (8 * (t : ℝ) ^ (k - 1)) * Real.log x ≤ x / 4 := by
    have hr : (t : ℝ) ^ (k - 1) * (t : ℝ) = x := by
      change (t : ℝ) ^ (k - 1) * (t : ℝ) = (t : ℝ) ^ k
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    calc
      _ = (8 * Real.log x) * (t : ℝ) ^ (k - 1) := by ring
      _ ≤ (t : ℝ) / 4 * (t : ℝ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((t : ℝ) ^ (k - 1) * (t : ℝ)) / 4 := by ring
      _ = x / 4 := by rw [hr]
  have hreal : 8 * (t : ℝ) ^ (k - 1) ≤ (Nat.primeCounting (t ^ k) : ℝ) :=
    (mul_le_mul_iff_of_pos_right hlogpos).mp (hmul.trans (hnum.trans hcheb))
  exact_mod_cast hreal

private def primesBetween (lo hi : ℕ) : Finset ℕ :=
  Nat.primesLE hi \ Nat.primesLE lo

private lemma mem_primesBetween {p lo hi : ℕ} :
    p ∈ primesBetween lo hi ↔ Nat.Prime p ∧ lo < p ∧ p ≤ hi := by
  rw [primesBetween, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hhi, hp⟩, hnot⟩
    exact ⟨hp, lt_of_not_ge fun h => hnot ⟨h, hp⟩, hhi⟩
  · rintro ⟨hp, hlo, hhi⟩
    exact ⟨⟨hhi, hp⟩, fun h => (not_le_of_gt hlo) h.1⟩

private lemma cards_primesBetween {lo hi : ℕ} (h : lo ≤ hi) :
    (primesBetween lo hi).card + Nat.primeCounting lo = Nat.primeCounting hi := by
  simpa only [primesBetween, Nat.primesLE_card_eq_primeCounting] using
    card_sdiff_add_card_eq_card (Nat.primesLE_mono h)

private lemma prime_count_le (x : ℕ) : Nat.primeCounting x ≤ x + 1 := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← card_range (x + 1)]
  exact card_le_card fun p hp => mem_range.mpr (by have := (Nat.mem_primesLE.mp hp).1; omega)

private lemma nth_bound_iff {i x : ℕ} : Nat.nth Nat.Prime i ≤ x ↔ i < Nat.primeCounting x := by
  have h : Nat.count Nat.Prime (x + 1) ≤ i ↔ x + 1 ≤ Nat.nth Nat.Prime i :=
    Nat.count_le_iff_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime
  change Nat.nth Nat.Prime i ≤ x ↔ i < Nat.count Nat.Prime (x + 1)
  omega

private lemma select_residue {E : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (hcard : d * d ≤ E.card) (hcop : ∀ p ∈ E, Nat.Coprime p d) :
    ∃ R ⊆ E, R.card = d ∧
      ∀ x : ℕ, ∃ y, SubsetSum R y ∧ y % d = x % d := by
  have hmaps : ∀ p ∈ E, p % d ∈ range d := fun p _ => mem_range.mpr (Nat.mod_lt p hd)
  have hsize : (range d).card * d ≤ E.card := by simpa only [card_range] using hcard
  obtain ⟨r, _, hr⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps
    ⟨0, mem_range.mpr hd⟩ hsize
  obtain ⟨R, hR, hRc⟩ := exists_subset_card_eq hr
  have hRE : R ⊆ E := hR.trans (filter_subset _ _)
  obtain ⟨p₀, hp₀⟩ := card_pos.mp (show 0 < R.card by omega)
  refine ⟨R, hRE, hRc, residue_sums hd (hcop p₀ (hRE hp₀)) R hRc ?_⟩
  intro p hp
  exact ((mem_filter.mp (hR hp)).2).trans ((mem_filter.mp (hR hp₀)).2).symm

private lemma prime_seed (B : ℕ) :
    ∃ X : ℕ, ∃ S : Finset ℕ, ∃ L U : ℕ,
      2 ≤ X ∧ B ≤ X ∧ (∀ p ∈ S, Nat.Prime p ∧ B ≤ p ∧ p ≤ X) ∧
      Covers S L U ∧ L + 2 * X ≤ U + 1 ∧
      2 * L ≤ (∑ p ∈ S, p) ∧ (∑ p ∈ S, p) ≤ 2 * U := by
  obtain ⟨t, hBt, ht, hcount⟩ := choose_scale B
  have htpos : 0 < t := by omega
  have hpow (i j : ℕ) (hij : i ≤ j) : t ^ i ≤ t ^ j :=
    Nat.pow_le_pow_right htpos hij
  have hself (i : ℕ) (hi : i ≠ 0) : t ≤ t ^ i := le_self_pow₀ (by omega) hi
  let X := t ^ 10
  let f (i : ℕ) := Nat.nth Nat.Prime (Nat.primeCounting (t ^ 6) + i)
  have hf : StrictMono f := by
    intro i j hij
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (show
      Nat.primeCounting (t ^ 6) + i < Nat.primeCounting (t ^ 6) + j by omega)
  have hb : f (2 * (2 * t ^ 9)) ≤ X := by
    change Nat.nth Nat.Prime (Nat.primeCounting (t ^ 6) + 2 * (2 * t ^ 9)) ≤ X
    apply nth_bound_iff.mpr
    have h₁ := prime_count_le (t ^ 6)
    have h₂ := hpow 6 9 (by decide)
    have h₃ : 0 < t ^ 9 := by positivity
    have h₄ : 8 * t ^ 9 ≤ Nat.primeCounting X := hcount 10 (by decide) (by decide)
    omega
  have hflo (i : ℕ) : t ^ 6 < f i := by
    apply lt_of_not_ge
    intro hi
    have hbad : Nat.primeCounting (t ^ 6) + i < Nat.primeCounting (t ^ 6) :=
      nth_bound_iff.mp hi
    omega
  obtain ⟨d, hd, hdt, F, hF, hFc, hgap⟩ := repeated_gap t htpos f hf hb
  obtain ⟨P, A, hpair, hsumP, hprog⟩ := pair_subset_sums hf F hgap
  have hP (p : ℕ) (hp : p ∈ P) : Nat.Prime p ∧ t ^ 6 < p ∧ p ≤ X := by
    obtain ⟨i, hi, hpi⟩ := hpair p hp
    have hhi := mem_range.mp (hF hi)
    have hfhi (j : ℕ) (hj : j ≤ 2 * (2 * t ^ 9)) : f j ≤ X :=
      (hf.monotone hj).trans hb
    rcases hpi with rfl | rfl
    · exact ⟨Nat.prime_nth_prime _, hflo _, hfhi _ (by omega)⟩
    · exact ⟨Nat.prime_nth_prime _, hflo _, hfhi _ (by omega)⟩
  let E := primesBetween t (t ^ 3)
  have hEc : t ^ 2 ≤ E.card := by
    have h₁ := cards_primesBetween (hself 3 (by decide))
    have h₂ := prime_count_le t
    have h₃ := hself 2 (by decide)
    have h₄ : 0 < t ^ 2 := by positivity
    have h₅ : 8 * t ^ 2 ≤ Nat.primeCounting (t ^ 3) := hcount 3 (by decide) (by decide)
    change E.card + Nat.primeCounting t = Nat.primeCounting (t ^ 3) at h₁
    omega
  have hEcop (p : ℕ) (hp : p ∈ E) : Nat.Coprime p d := by
    obtain ⟨hp', htp, _⟩ := mem_primesBetween.mp hp
    exact (Nat.Prime.coprime_iff_not_dvd hp').mpr
      (fun h => by have := Nat.le_of_dvd hd h; omega)
  obtain ⟨R, hRE, hRc, hres⟩ := select_residue hd
    (by rw [pow_two] at hEc; exact (Nat.mul_le_mul hdt hdt).trans hEc) hEcop
  have hsumR : (∑ p ∈ R, p) ≤ t ^ 4 := by
    calc
      _ ≤ ∑ _p ∈ R, t ^ 3 :=
        sum_le_sum fun p hp => (mem_primesBetween.mp (hRE hp)).2.2
      _ = d * t ^ 3 := by simp [hRc]
      _ ≤ t * t ^ 3 := Nat.mul_le_mul_right _ hdt
      _ = t ^ 4 := by ring
  have hPR : Disjoint P R := by
    refine disjoint_left.mpr fun p hp hr => ?_
    have hlo := (hP p hp).2.1
    have hhi := (mem_primesBetween.mp (hRE hr)).2.2
    exact (not_lt_of_ge (hhi.trans (hpow 3 6 (by decide)))) hlo
  have hcover := covers_of_progression hd hPR hprog hres hsumR
  -- The middle band makes the interval wide enough to absorb primes up to 2X.
  let M := primesBetween (t ^ 5) (t ^ 6)
  have hMc : 4 * t ^ 5 ≤ M.card := by
    have h₁ := cards_primesBetween (hpow 5 6 (by decide))
    have h₂ := prime_count_le (t ^ 5)
    have h₃ : 0 < t ^ 5 := by positivity
    have h₄ : 8 * t ^ 5 ≤ Nat.primeCounting (t ^ 6) := hcount 6 (by decide) (by decide)
    change M.card + Nat.primeCounting (t ^ 5) = Nat.primeCounting (t ^ 6) at h₁
    omega
  have hsumM : 4 * X ≤ ∑ p ∈ M, p := by
    calc
      4 * X = t ^ 5 * (4 * t ^ 5) := by dsimp [X]; ring
      _ ≤ t ^ 5 * M.card := Nat.mul_le_mul_left _ hMc
      _ = ∑ _p ∈ M, t ^ 5 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun p hp => (mem_primesBetween.mp hp).2.1.le
  have hPM : Disjoint (P ∪ R) M := by
    refine disjoint_left.mpr fun p hp hm => ?_
    obtain ⟨_, hmlo, hmhi⟩ := mem_primesBetween.mp hm
    rcases mem_union.mp hp with hp | hr
    · exact (not_lt_of_ge hmhi) (hP p hp).2.1
    · have hrhi := (mem_primesBetween.mp (hRE hr)).2.2
      exact (not_lt_of_ge (hrhi.trans (hpow 3 5 (by decide)))) hmlo
  have hwidth : t ^ 4 + t ^ 6 ≤ d * F.card := by
    calc
      _ ≤ 2 * t ^ 6 := by have := hpow 4 6 (by decide); omega
      _ ≤ t ^ 2 * t ^ 6 := Nat.mul_le_mul_right _ (by have := hself 2 (by decide); omega)
      _ = t ^ 8 := by ring
      _ ≤ 1 * F.card := by simpa using hFc
      _ ≤ d * F.card := Nat.mul_le_mul_right _ hd
  let S := (P ∪ R) ∪ M
  let L := A + t ^ 4
  let U := A + d * F.card + ∑ p ∈ M, p
  have hSsum : (∑ p ∈ S, p) = 2 * A + d * F.card + (∑ p ∈ R, p) + (∑ p ∈ M, p) := by
    dsimp [S]
    rw [sum_union hPM, sum_union hPR, hsumP]
  have hB4 : t ^ 4 ≤ X := hpow 4 10 (by decide)
  have htX : t ≤ X := hself 10 (by decide)
  refine ⟨X, S, L, U, by omega, hBt.trans htX, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp | hm
    · rcases mem_union.mp hp with hp | hr
      · obtain ⟨hpp, hplo, hphi⟩ := hP p hp
        exact ⟨hpp, (hBt.trans (hself 6 (by decide))).trans hplo.le, hphi⟩
      · obtain ⟨hpp, hplo, hphi⟩ := mem_primesBetween.mp (hRE hr)
        exact ⟨hpp, hBt.trans hplo.le, hphi.trans (hpow 3 10 (by decide))⟩
    · obtain ⟨hpp, hplo, hphi⟩ := mem_primesBetween.mp hm
      exact ⟨hpp, (hBt.trans (hself 5 (by decide))).trans hplo.le, hphi.trans (hpow 6 10 (by decide))⟩
  · exact covers_union hcover hPM (fun p hp => by
      have := (mem_primesBetween.mp hp).2.2
      omega)
  · dsimp [L, U]
    omega
  · rw [hSsum]
    dsimp [L]
    omega
  · rw [hSsum]
    dsimp [U]
    omega

open OMA.S_oeis_a351124

private lemma mem_rank_window {n r p : ℕ} (hn : 1 ≤ n) (hnr : n ≤ r) :
    p ∈ window n (r + 1 - n) ↔
      Nat.Prime p ∧ prime n ≤ p ∧ Nat.count Nat.Prime p < r := by
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  constructor
  · intro hp
    change p ∈ (Ico n (n + (r + 1 - n))).image prime at hp
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    obtain ⟨hjn, hjr⟩ := mem_Ico.mp hj
    refine ⟨Nat.prime_nth_prime _, hm.monotone (by omega), ?_⟩
    change Nat.count Nat.Prime (Nat.nth Nat.Prime (j - 1)) < r
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    omega
  · rintro ⟨hp, hlo, hlt⟩
    let j := Nat.count Nat.Prime p + 1
    have hjp : prime j = p := by
      simp only [prime, j, Nat.add_sub_cancel, Nat.nth_count hp]
    have hjn : n - 1 ≤ Nat.count Nat.Prime p := hm.le_iff_le.mp (by
      change Nat.nth Nat.Prime (n - 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p)
      rwa [Nat.nth_count hp])
    change p ∈ (Ico n (n + (r + 1 - n))).image prime
    exact mem_image.mpr ⟨j, mem_Ico.mpr (by dsimp [j]; omega), hjp⟩

private lemma even_window {n X : ℕ} (hn : 1 ≤ n) (hX : 2 ≤ X) (hstart : prime n ≤ X) :
    ∃ k : ℕ, 0 < k ∧ (∀ p ∈ window n k, p ≤ 2 * X) ∧
      (∀ p : ℕ, Nat.Prime p → prime n ≤ p → p ≤ X → p ∈ window n k) ∧
      Even (∑ p ∈ window n k, p) := by
  let r := Nat.primeCounting X
  let q := Nat.nth Nat.Prime r
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hnr' : n - 1 < r := nth_bound_iff.mp hstart
  have hnr : n ≤ r := by omega
  have hq : Nat.Prime q := Nat.prime_nth_prime _
  have hqgt : X < q := by
    apply lt_of_not_ge
    exact fun h => (lt_irrefl r) (nth_bound_iff.mp h)
  have hqle : q ≤ 2 * X := by
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul X (by omega)
    have hi : r ≤ Nat.count Nat.Prime p := by
      by_contra! h
      have h' := (nth_bound_iff (i := Nat.count Nat.Prime p) (x := X)).mpr h
      rw [Nat.nth_count hp] at h'
      omega
    have hqp : q ≤ p := (hm.monotone hi).trans_eq (Nat.nth_count hp)
    exact hqp.trans hle
  have hqrank : Nat.count Nat.Prime q = r :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  have hqlo : prime n ≤ q := hm.monotone hnr'.le
  have hqnot : q ∉ window n (r + 1 - n) := by
    intro h
    have hh := ((mem_rank_window hn hnr).mp h).2.2
    omega
  have hinsert : window n ((r + 1) + 1 - n) = insert q (window n (r + 1 - n)) := by
    ext p
    rw [mem_rank_window hn (show n ≤ r + 1 by omega), mem_insert, mem_rank_window hn hnr]
    constructor
    · rintro ⟨hp, hlo, hlt⟩
      by_cases h : Nat.count Nat.Prime p < r
      · exact Or.inr ⟨hp, hlo, h⟩
      · have he : Nat.count Nat.Prime p = r := by omega
        exact Or.inl (by rw [← Nat.nth_count hp, he])
    · rintro (rfl | ⟨hp, hlo, hlt⟩)
      · exact ⟨hq, hqlo, by omega⟩
      · exact ⟨hp, hlo, by omega⟩
  have hparity : ∃ r' : ℕ, r ≤ r' ∧ r' ≤ r + 1 ∧
      Even (∑ p ∈ window n (r' + 1 - n), p) := by
    -- The next prime changes the parity and still fits in the interval.
    by_cases he : Even (∑ p ∈ window n (r + 1 - n), p)
    · exact ⟨r, le_rfl, by omega, he⟩
    · refine ⟨r + 1, by omega, le_rfl, ?_⟩
      rw [hinsert, sum_insert hqnot, Nat.even_iff]
      have hE : (∑ p ∈ window n (r + 1 - n), p) % 2 ≠ 0 :=
        fun h => he (Nat.even_iff.mpr h)
      have hO : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
      omega
  obtain ⟨r', hlo, hhi, hev⟩ := hparity
  have hn' : n ≤ r' := hnr.trans hlo
  refine ⟨r' + 1 - n, by omega, ?_, ?_, hev⟩
  · intro p hp
    obtain ⟨hp', _, hpr⟩ := (mem_rank_window hn hn').mp hp
    have hpq : p ≤ q := by
      rw [← Nat.nth_count hp']
      exact hm.monotone (by omega)
    exact hpq.trans hqle
  · intro p hp hpn hpX
    have hpi : Nat.count Nat.Prime p < r :=
      nth_bound_iff.mp (by rwa [Nat.nth_count hp])
    exact (mem_rank_window hn hn').mpr ⟨hp, hpn, hpi.trans_le hlo⟩

private lemma balanced_exists {n : ℕ} (hn : 1 ≤ n) : ∃ k, 0 < k ∧ Balanced (window n k) := by
  obtain ⟨X, S, L, U, hX, hstart, hS, hc, hw, hl, hu⟩ := prime_seed (prime n)
  obtain ⟨k, hk, hbound, hmem, heven⟩ := even_window hn hX hstart
  let W := window n k
  let T := W \ S
  have hSW : S ⊆ W := by
    intro p hp
    obtain ⟨hp', hpmin, hpmax⟩ := hS p hp
    exact hmem p hp' hpmin hpmax
  have hdis : Disjoint S T := disjoint_left.mpr fun p hp ht => (mem_sdiff.mp ht).2 hp
  have hW : S ∪ T = W := by
    rw [union_comm]
    exact sdiff_union_of_subset hSW
  have hsum : (∑ p ∈ W, p) = (∑ p ∈ S, p) + ∑ p ∈ T, p := by
    rw [← hW, sum_union hdis]
  have hc' : Covers W L (U + ∑ p ∈ T, p) := by
    rw [← hW]
    exact covers_union hc hdis
      (fun p hp => by have := hbound p (mem_sdiff.mp hp).1; omega)
  obtain ⟨m, hm⟩ := heven
  change (∑ p ∈ W, p) = m + m at hm
  obtain ⟨P, hP, hsumP⟩ := hc' m (by omega) (by omega)
  refine ⟨k, hk, P, hP, ?_⟩
  have hpart : (∑ p ∈ W \ P, p) + ∑ p ∈ P, p = ∑ p ∈ W, p := sum_sdiff hP
  change (∑ p ∈ P, p) = ∑ p ∈ W \ P, p
  omega

end A351124

theorem OMA.solution : type_of% @OMA.S_oeis_a351124.main := by
  intro n hn
  have h := A351124.balanced_exists hn
  rw [OMA.S_oeis_a351124.a, dif_pos h]
  exact_mod_cast (Nat.find_spec h).1
