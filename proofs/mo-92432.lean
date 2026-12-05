import OMAStatements.S_mo_92432

-- Proof against a statement another account has sent (pull request 119463); not merged yet.
-- Proof of OMA.S_mo_92432.main via reduced numerator recurrence and polynomial Mason-Stothers.

open Polynomial Finset Filter Topology

namespace ProofMO92432

lemma derivative_prod_mul_rad {S : Finset ℂ} (e : ℂ → ℕ) :
    derivative (∏ α ∈ S, (X - C α) ^ e α) * (∏ α ∈ S, (X - C α)) =
      (∏ α ∈ S, (X - C α) ^ e α) *
        (∑ α ∈ S, C (e α : ℂ) * ∏ β ∈ S.erase α, (X - C β)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    rw [derivative_mul, derivative_pow, derivative_X_sub_C, mul_one]
    have herase_a : (insert a s).erase a = s := Finset.erase_insert ha
    rw [herase_a]
    have hsum : (∑ x ∈ s, C (e x : ℂ) * ∏ β ∈ (insert a s).erase x, (X - C β)) =
        (X - C a) * (∑ x ∈ s, C (e x : ℂ) * ∏ β ∈ s.erase x, (X - C β)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : a ≠ x := fun h => ha (h ▸ hx)
      have heq : (insert a s).erase x = insert a (s.erase x) := Finset.erase_insert_of_ne hne
      have hnot : a ∉ s.erase x := fun h => ha (Finset.mem_of_mem_erase h)
      rw [heq, Finset.prod_insert hnot]
      ring
    rw [hsum]
    calc (↑(e a) * (X - C a) ^ (e a - 1) * ∏ x ∈ s, (X - C x) ^ e x +
            (X - C a) ^ e a * derivative (∏ x ∈ s, (X - C x) ^ e x)) *
          ((X - C a) * ∏ x ∈ s, (X - C x))
        = (↑(e a) * (X - C a) ^ (e a - 1) * (X - C a)) * (∏ x ∈ s, (X - C x) ^ e x) * (∏ x ∈ s, (X - C x)) +
          (X - C a) ^ e a * (X - C a) * (derivative (∏ x ∈ s, (X - C x) ^ e x) * ∏ x ∈ s, (X - C x)) := by ring
      _ = (C (e a : ℂ) * (X - C a) ^ e a) * (∏ x ∈ s, (X - C x) ^ e x) * (∏ x ∈ s, (X - C x)) +
          (X - C a) ^ e a * (X - C a) *
            ((∏ x ∈ s, (X - C x) ^ e x) * ∑ x ∈ s, C (e x : ℂ) * ∏ β ∈ s.erase x, (X - C β)) := by
          rw [ih]
          congr 2
          cases he : e a with
          | zero => simp
          | succ m =>
            rw [Nat.add_sub_cancel, pow_succ, map_natCast]
            ring
      _ = (X - C a) ^ e a * (∏ x ∈ s, (X - C x) ^ e x) *
            (C (e a : ℂ) * ∏ β ∈ s, (X - C β) +
              (X - C a) * ∑ x ∈ s, C (e x : ℂ) * ∏ β ∈ s.erase x, (X - C β)) := by ring

lemma eval_derivative_prod_linear (S : Finset ℂ) (α : ℂ) (hα : α ∈ S) :
    (derivative (∏ β ∈ S, (X - C β))).eval α = ∏ β ∈ S.erase α, (α - β) := by
  classical
  have hfac : (∏ β ∈ S, (X - C β)) = (X - C α) * ∏ β ∈ S.erase α, (X - C β) :=
    (Finset.mul_prod_erase S (fun β => X - C β) hα).symm
  rw [hfac, derivative_mul, derivative_X_sub_C, one_mul]
  simp [Polynomial.eval_prod]

lemma eval_derivative_prod_linear_ne_zero (S : Finset ℂ) (α : ℂ) (hα : α ∈ S) :
    (derivative (∏ β ∈ S, (X - C β))).eval α ≠ 0 := by
  rw [eval_derivative_prod_linear S α hα]
  rw [Finset.prod_ne_zero_iff]
  intro β hβ
  have hne : β ≠ α := (Finset.mem_erase.mp hβ).1
  exact sub_ne_zero.mpr hne.symm

lemma multiset_prod_map_eq_pow {α β : Type*} [CommMonoid β] [DecidableEq α]
    (s : Multiset α) (f : α → β) :
    (s.map f).prod = ∏ a ∈ s.toFinset, f a ^ s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    by_cases ha : a ∈ s
    · have ha' : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
      have htf : (a ::ₘ s).toFinset = s.toFinset := by
        ext x; simp [ha]
      rw [htf, ← Finset.mul_prod_erase s.toFinset (fun x => f x ^ (a ::ₘ s).count x) ha',
          ← Finset.mul_prod_erase s.toFinset (fun x => f x ^ s.count x) ha']
      have hca : (a ::ₘ s).count a = s.count a + 1 := by simp [Multiset.count_cons_self]
      rw [hca, pow_succ', mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun x hx => ?_
      have hne : x ≠ a := (Finset.mem_erase.mp hx).1
      have hcx : (a ::ₘ s).count x = s.count x := by simp [Multiset.count_cons, hne]
      rw [hcx]
    · have ha' : a ∉ s.toFinset := fun h => ha (Multiset.mem_toFinset.mp h)
      have htf : (a ::ₘ s).toFinset = insert a s.toFinset := Multiset.toFinset_cons a s
      rw [htf, Finset.prod_insert ha']
      have hca : (a ::ₘ s).count a = 1 := by
        simp [Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem ha]
      rw [hca, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun x hx => ?_
      have hne : x ≠ a := fun h => ha' (h ▸ hx)
      have hcx : (a ::ₘ s).count x = s.count x := by simp [Multiset.count_cons, hne]
      rw [hcx]

lemma multiset_card_eq_sum_count {α : Type*} [DecidableEq α] (s : Multiset α) :
    s.card = ∑ a ∈ s.toFinset, s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, ih]
    by_cases ha : a ∈ s
    · have ha' : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
      have htf : (a ::ₘ s).toFinset = s.toFinset := by
        ext x; simp [ha]
      rw [htf, ← Finset.add_sum_erase s.toFinset (fun x => (a ::ₘ s).count x) ha',
          ← Finset.add_sum_erase s.toFinset (fun x => s.count x) ha']
      have hca : (a ::ₘ s).count a = s.count a + 1 := by simp [Multiset.count_cons_self]
      have hrest : ∑ x ∈ s.toFinset.erase a, (a ::ₘ s).count x =
          ∑ x ∈ s.toFinset.erase a, s.count x :=
        Finset.sum_congr rfl fun x hx => by
          have hne : x ≠ a := (Finset.mem_erase.mp hx).1
          simp [Multiset.count_cons, hne]
      rw [hca, hrest]
      omega
    · have ha' : a ∉ s.toFinset := fun h => ha (Multiset.mem_toFinset.mp h)
      have htf : (a ::ₘ s).toFinset = insert a s.toFinset := Multiset.toFinset_cons a s
      rw [htf, Finset.sum_insert ha']
      have hca : (a ::ₘ s).count a = 1 := by
        simp [Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem ha]
      have hrest : ∑ x ∈ s.toFinset, (a ::ₘ s).count x = ∑ x ∈ s.toFinset, s.count x :=
        Finset.sum_congr rfl fun x hx => by
          have hne : x ≠ a := fun h => ha' (h ▸ hx)
          simp [Multiset.count_cons, hne]
      rw [hca, hrest]
      omega

lemma eq_leadingCoeff_mul_prod_roots_multiset :
    ∀ (n : ℕ) (p : Polynomial ℂ), p.natDegree = n → p ≠ 0 →
      p = C p.leadingCoeff * (p.roots.map fun a => X - C a).prod := by
  intro n
  induction n with
  | zero =>
    intro p hdeg hp
    have hC : p = C p.leadingCoeff := by
      have := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      rw [this, Polynomial.leadingCoeff_C]
    have hroots : p.roots = 0 := by
      rw [hC]
      exact Polynomial.roots_C p.leadingCoeff
    rw [hroots]
    simpa using hC
  | succ n ih =>
    intro p hdeg hp
    have hdeg_pos : 0 < p.degree := by
      rw [Polynomial.degree_eq_natDegree hp, hdeg]
      exact WithBot.coe_pos.mpr (Nat.succ_pos n)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (ne_of_gt hdeg_pos)
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hq0 : q ≠ 0 := fun h0 => hp (by rw [hq, h0, mul_zero])
    have hXr0 : (X - C r : Polynomial ℂ) ≠ 0 := (Polynomial.monic_X_sub_C r).ne_zero
    have hqdeg : q.natDegree = n := by
      have hmul := Polynomial.natDegree_mul hXr0 hq0
      rw [← hq, hdeg, Polynomial.natDegree_X_sub_C] at hmul
      omega
    have hlc : p.leadingCoeff = q.leadingCoeff := by
      rw [hq, Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C r).leadingCoeff, one_mul]
    have hroots : p.roots = r ::ₘ q.roots := by
      rw [hq, Polynomial.roots_mul (mul_ne_zero hXr0 hq0), Polynomial.roots_X_sub_C]
      simp
    have hi := ih q hqdeg hq0
    rw [hroots, Multiset.map_cons, Multiset.prod_cons, hlc]
    calc p = (X - C r) * q := hq
      _ = (X - C r) * (C q.leadingCoeff * (q.roots.map fun a => X - C a).prod) := by rw [← hi]
      _ = C q.leadingCoeff * ((X - C r) * (q.roots.map fun a => X - C a).prod) := by ring

lemma eq_leadingCoeff_mul_prod_roots {p : Polynomial ℂ} (hp : p ≠ 0) :
    p = C p.leadingCoeff * ∏ α ∈ p.roots.toFinset, (X - C α) ^ p.rootMultiplicity α := by
  classical
  have h1 := eq_leadingCoeff_mul_prod_roots_multiset p.natDegree p rfl hp
  conv_lhs => rw [h1]
  congr 1
  rw [multiset_prod_map_eq_pow]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [Polynomial.count_roots]

lemma natDegree_eq_sum_rootMultiplicity {p : Polynomial ℂ} (hp : p ≠ 0) :
    p.natDegree = ∑ α ∈ p.roots.toFinset, p.rootMultiplicity α := by
  classical
  have hsp : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = p.natDegree := (Polynomial.Splits.natDegree_eq_card_roots hsp).symm
  rw [← hcard, multiset_card_eq_sum_count]
  refine Finset.sum_congr rfl fun α _ => ?_
  exact Polynomial.count_roots p

noncomputable def radPoly (p : Polynomial ℂ) : Polynomial ℂ :=
  ∏ α ∈ p.roots.toFinset, (X - C α)

noncomputable def logDerivNum (p : Polynomial ℂ) : Polynomial ℂ :=
  ∑ α ∈ p.roots.toFinset, C (p.rootMultiplicity α : ℂ) * ∏ β ∈ p.roots.toFinset.erase α, (X - C β)

noncomputable def invDerivNum (p : Polynomial ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | k + 1 =>
      derivative (invDerivNum p k) * radPoly p -
        invDerivNum p k * (logDerivNum p + C (k : ℂ) * derivative (radPoly p))

lemma radPoly_monic (p : Polynomial ℂ) : (radPoly p).Monic := by
  unfold radPoly
  exact Polynomial.monic_prod_of_monic _ _ fun α _ => Polynomial.monic_X_sub_C α

lemma radPoly_natDegree (p : Polynomial ℂ) : (radPoly p).natDegree = p.roots.toFinset.card := by
  unfold radPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ fun α _ => Polynomial.monic_X_sub_C α]
  simp [Polynomial.natDegree_X_sub_C]

lemma radPoly_eval_eq_zero_iff {p : Polynomial ℂ} (hp : p ≠ 0) (z : ℂ) :
    (radPoly p).eval z = 0 ↔ p.eval z = 0 := by
  unfold radPoly
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [Polynomial.mem_roots hp, sub_eq_zero]

lemma derivative_mul_radPoly {p : Polynomial ℂ} (hp : p ≠ 0) :
    derivative p * radPoly p = p * logDerivNum p := by
  have hfac := eq_leadingCoeff_mul_prod_roots hp
  have hdp : derivative p =
      C p.leadingCoeff * derivative (∏ α ∈ p.roots.toFinset, (X - C α) ^ p.rootMultiplicity α) := by
    conv_lhs => rw [hfac]
    rw [derivative_C_mul]
  have h := derivative_prod_mul_rad (S := p.roots.toFinset) (fun α => p.rootMultiplicity α)
  rw [hdp]
  conv_rhs => arg 1; rw [hfac]
  unfold radPoly logDerivNum
  rw [mul_assoc, h, ← mul_assoc]

lemma logDerivNum_eval_root {p : Polynomial ℂ} {α : ℂ} (hα : α ∈ p.roots.toFinset) :
    (logDerivNum p).eval α = (p.rootMultiplicity α : ℂ) * (derivative (radPoly p)).eval α := by
  classical
  unfold logDerivNum radPoly
  rw [Polynomial.eval_finset_sum]
  rw [Finset.sum_eq_single α]
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, eval_derivative_prod_linear _ _ hα]
    simp
  · intro β _ hne
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    have hmem : α ∈ p.roots.toFinset.erase β := Finset.mem_erase.mpr ⟨hne.symm, hα⟩
    have h0 : (∏ γ ∈ p.roots.toFinset.erase β, (X - C γ).eval α) = 0 := by
      refine Finset.prod_eq_zero hmem ?_
      simp
    rw [h0, mul_zero]
  · intro h; exact absurd hα h

lemma invDerivNum_eval_root_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0) (k : ℕ)
    {α : ℂ} (hα : α ∈ p.roots.toFinset) :
    (invDerivNum p k).eval α ≠ 0 := by
  induction k with
  | zero => simp [invDerivNum]
  | succ k ih =>
    unfold invDerivNum
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C]
    have hP0 : (radPoly p).eval α = 0 := by
      rw [radPoly_eval_eq_zero_iff hp]
      exact (Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hα)
    rw [hP0, mul_zero, zero_sub, logDerivNum_eval_root hα]
    have hmul_pos : 0 < p.rootMultiplicity α :=
      (Polynomial.rootMultiplicity_pos hp).mpr ((Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hα))
    have hsum_ne : ((p.rootMultiplicity α : ℂ) + (k : ℂ)) ≠ 0 := by
      have : (p.rootMultiplicity α : ℂ) + (k : ℂ) = ((p.rootMultiplicity α + k : ℕ) : ℂ) := by push_cast; rfl
      rw [this]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hder_ne : (derivative (radPoly p)).eval α ≠ 0 :=
      eval_derivative_prod_linear_ne_zero _ _ hα
    have hfac : (invDerivNum p k).eval α *
        ((p.rootMultiplicity α : ℂ) * (derivative (radPoly p)).eval α +
          (k : ℂ) * (derivative (radPoly p)).eval α) =
        (invDerivNum p k).eval α * ((p.rootMultiplicity α : ℂ) + (k : ℂ)) *
          (derivative (radPoly p)).eval α := by ring
    rw [hfac, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero ih hsum_ne) hder_ne

lemma logDerivNum_natDegree_le {p : Polynomial ℂ} :
    (logDerivNum p).natDegree ≤ p.roots.toFinset.card - 1 := by
  classical
  unfold logDerivNum
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun α hα => ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_prod_of_monic _ _ fun β _ => Polynomial.monic_X_sub_C β]
  simp [Finset.card_erase_of_mem hα]

lemma logDerivNum_coeff_top {p : Polynomial ℂ} (hp : p ≠ 0) (hr : 1 ≤ p.roots.toFinset.card) :
    (logDerivNum p).coeff (p.roots.toFinset.card - 1) = (p.natDegree : ℂ) := by
  classical
  unfold logDerivNum
  rw [Polynomial.finset_sum_coeff]
  have hterm : ∀ α ∈ p.roots.toFinset,
      (C (p.rootMultiplicity α : ℂ) * ∏ β ∈ p.roots.toFinset.erase α, (X - C β)).coeff
        (p.roots.toFinset.card - 1) = (p.rootMultiplicity α : ℂ) := by
    intro α hα
    rw [Polynomial.coeff_C_mul]
    have hmon : (∏ β ∈ p.roots.toFinset.erase α, (X - C β)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun β _ => Polynomial.monic_X_sub_C β
    have hdeg : (∏ β ∈ p.roots.toFinset.erase α, (X - C β)).natDegree =
        p.roots.toFinset.card - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun β _ => Polynomial.monic_X_sub_C β]
      simp [Finset.card_erase_of_mem hα]
    rw [← hdeg, hmon.coeff_natDegree, mul_one]
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, ← natDegree_eq_sum_rootMultiplicity hp]

lemma radPoly_deriv_natDegree_le (p : Polynomial ℂ) :
    (derivative (radPoly p)).natDegree ≤ p.roots.toFinset.card - 1 := by
  have h := Polynomial.natDegree_derivative_le (radPoly p)
  rwa [radPoly_natDegree] at h

lemma radPoly_deriv_coeff_top (p : Polynomial ℂ) (hr : 1 ≤ p.roots.toFinset.card) :
    (derivative (radPoly p)).coeff (p.roots.toFinset.card - 1) = (p.roots.toFinset.card : ℂ) := by
  rw [Polynomial.coeff_derivative]
  have hsub : p.roots.toFinset.card - 1 + 1 = p.roots.toFinset.card := by omega
  rw [hsub]
  have hmon := radPoly_monic p
  have hdeg := radPoly_natDegree p
  rw [← hdeg, hmon.coeff_natDegree, one_mul, hdeg]
  exact_mod_cast hsub

lemma coeff_mul_add_of_natDegree_le {P Q : Polynomial ℂ} {m n : ℕ}
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n) :
    (P * Q).coeff (m + n) = P.coeff m * Q.coeff n := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (m, n)]
  · intro x hx hne
    have hx' : x.1 + x.2 = m + n := by simpa using hx
    by_cases h1 : m < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP h1), zero_mul]
    · have h2 : n < x.2 := by
        have : x.1 ≠ m ∨ x.2 ≠ n := by
          by_contra h
          push_neg at h
          exact hne (Prod.ext h.1 h.2)
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ h2), mul_zero]
  · intro hnot
    exact (hnot (by simp)).elim

lemma invDerivNum_natDegree_and_coeff {p : Polynomial ℂ} (hp : p ≠ 0) (hr : 1 ≤ p.roots.toFinset.card)
    (k : ℕ) :
    (invDerivNum p k).natDegree = k * (p.roots.toFinset.card - 1) ∧
    (invDerivNum p k).coeff (k * (p.roots.toFinset.card - 1)) ≠ 0 := by
  set r := p.roots.toFinset.card
  have hd : 1 ≤ p.natDegree := by
    rw [natDegree_eq_sum_rootMultiplicity hp]
    obtain ⟨α, hα⟩ := Finset.card_pos.mp (by omega : 0 < p.roots.toFinset.card)
    have hpos : 0 < p.rootMultiplicity α :=
      (Polynomial.rootMultiplicity_pos hp).mpr ((Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hα))
    have hle : p.rootMultiplicity α ≤ ∑ β ∈ p.roots.toFinset, p.rootMultiplicity β :=
      Finset.single_le_sum (f := fun β => p.rootMultiplicity β) (fun _ _ => Nat.zero_le _) hα
    omega
  induction k with
  | zero => simp [invDerivNum]
  | succ k ih =>
    obtain ⟨hdeg_k, hcoeff_k⟩ := ih
    set g := invDerivNum p k
    set M := logDerivNum p + C (k : ℂ) * derivative (radPoly p)
    have hM_deg : M.natDegree ≤ r - 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le logDerivNum_natDegree_le ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (radPoly_deriv_natDegree_le p)
    have hM_coeff : M.coeff (r - 1) = (p.natDegree : ℂ) + (k : ℂ) * (r : ℂ) := by
      dsimp [M]
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, logDerivNum_coeff_top hp hr,
          radPoly_deriv_coeff_top p hr]
    have h1_le : (derivative g * radPoly p).natDegree ≤ (k + 1) * (r - 1) := by
      by_cases hdg : derivative g = 0
      · simp [hdg]
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have hdg_le : (derivative g).natDegree ≤ k * (r - 1) - 1 := by
          have := Polynomial.natDegree_derivative_le g
          omega
        have hr_deg : (radPoly p).natDegree = r := radPoly_natDegree p
        have hpos_g : 1 ≤ k * (r - 1) := by
          by_contra h0
          have hg0 : g.natDegree = 0 := by omega
          have : derivative g = 0 := Polynomial.derivative_eq_zero.mpr hg0
          exact hdg this
        have hk1 : (k + 1) * (r - 1) = k * (r - 1) + (r - 1) := by ring
        omega
    have h2_le : (g * M).natDegree ≤ (k + 1) * (r - 1) := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have : (k + 1) * (r - 1) = k * (r - 1) + (r - 1) := by ring
      omega
    have hsub_le : (invDerivNum p (k + 1)).natDegree ≤ (k + 1) * (r - 1) := by
      unfold invDerivNum
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1_le h2_le)
    have h1_coeff : (derivative g * radPoly p).coeff ((k + 1) * (r - 1)) =
        ((k * (r - 1) : ℕ) : ℂ) * g.coeff (k * (r - 1)) := by
      by_cases h0 : k * (r - 1) = 0
      · have hg0 : g.natDegree = 0 := by omega
        have hdg0 : derivative g = 0 := Polynomial.derivative_eq_zero.mpr hg0
        simp [hdg0, h0]
      · have hk1 : (k + 1) * (r - 1) = k * (r - 1) + (r - 1) := by ring
        have hsum_deg : (k + 1) * (r - 1) = (k * (r - 1) - 1) + r := by omega
        rw [hsum_deg]
        have hdg_le : (derivative g).natDegree ≤ k * (r - 1) - 1 := by
          have := Polynomial.natDegree_derivative_le g; omega
        have hP_le : (radPoly p).natDegree ≤ r := (radPoly_natDegree p).le
        rw [coeff_mul_add_of_natDegree_le hdg_le hP_le]
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ k * (r - 1))]
        have hP_top : (radPoly p).coeff r = 1 := by
          have hr_eq : r = (radPoly p).natDegree := (radPoly_natDegree p).symm
          rw [hr_eq]
          exact (radPoly_monic p).coeff_natDegree
        have hcast1 : ((k * (r - 1) - 1 : ℕ) : ℂ) + 1 = ((k * (r - 1) : ℕ) : ℂ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ k * (r - 1))
        rw [hP_top, mul_one, mul_comm, hcast1]
    have h2_coeff : (g * M).coeff ((k + 1) * (r - 1)) =
        g.coeff (k * (r - 1)) * ((p.natDegree : ℂ) + (k : ℂ) * (r : ℂ)) := by
      have hsum_deg : (k + 1) * (r - 1) = k * (r - 1) + (r - 1) := by ring
      rw [hsum_deg, coeff_mul_add_of_natDegree_le hdeg_k.le hM_deg, hM_coeff]
    have htop : (invDerivNum p (k + 1)).coeff ((k + 1) * (r - 1)) =
        -(((p.natDegree + k : ℕ) : ℂ)) * g.coeff (k * (r - 1)) := by
      unfold invDerivNum
      rw [Polynomial.coeff_sub, h1_coeff, h2_coeff]
      have hcast : ((k * (r - 1) : ℕ) : ℂ) = (k : ℂ) * ((r : ℂ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one]
      rw [hcast]
      push_cast
      ring
    have htop_ne : (invDerivNum p (k + 1)).coeff ((k + 1) * (r - 1)) ≠ 0 := by
      rw [htop]
      exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))) hcoeff_k
    refine ⟨le_antisymm hsub_le (Polynomial.le_natDegree_of_ne_zero htop_ne), htop_ne⟩

lemma pow_dvd_iterated_T {p Q : Polynomial ℂ} (hp : p ≠ 0) {z0 : ℂ} {N : ℕ}
    (h0 : (X - C z0) ^ N ∣ Q * p - 1) (j : ℕ) (hj : j ≤ N) :
    (X - C z0) ^ (N - j) ∣ (derivative^[j] Q) * p * (radPoly p) ^ j - invDerivNum p j := by
  induction j with
  | zero => simpa [invDerivNum] using h0
  | succ j ih =>
    have hjN : j ≤ N := by omega
    have hTj := ih hjN
    set T := (derivative^[j] Q) * p * (radPoly p) ^ j - invDerivNum p j
    have hstep : (derivative^[j + 1] Q) * p * (radPoly p) ^ (j + 1) - invDerivNum p (j + 1) =
        derivative T * radPoly p - T * (logDerivNum p + C (j : ℂ) * derivative (radPoly p)) := by
      have hiter : derivative^[j + 1] Q = derivative (derivative^[j] Q) :=
        Function.iterate_succ_apply' derivative j Q
      rw [hiter]
      dsimp only [T]
      have hrec : invDerivNum p (j + 1) =
          derivative (invDerivNum p j) * radPoly p -
            invDerivNum p j * (logDerivNum p + C (j : ℂ) * derivative (radPoly p)) := rfl
      rw [hrec, derivative_sub, derivative_mul, derivative_mul, derivative_pow]
      simp only [map_natCast]
      have hpr := derivative_mul_radPoly hp
      cases j with
      | zero =>
        simp only [pow_zero, pow_one, mul_one, Nat.cast_zero, zero_mul, add_zero, zero_sub]
        linear_combination -(derivative^[0] Q) * hpr
      | succ m =>
        rw [Nat.add_sub_cancel]
        have hpow1 : (radPoly p) ^ (m + 1) = (radPoly p) ^ m * radPoly p := pow_succ _ _
        have hpow2 : (radPoly p) ^ (m + 2) = (radPoly p) ^ (m + 1) * radPoly p := pow_succ _ _
        rw [hpow2, hpow1]
        linear_combination -(derivative^[m + 1] Q) * ((radPoly p) ^ m * radPoly p) * hpr
    rw [hstep]
    have hsub : N - j = (N - (j + 1)) + 1 := by omega
    rw [hsub] at hTj
    obtain ⟨U, hU⟩ := hTj
    have hderiv_dvd : (X - C z0) ^ (N - (j + 1)) ∣ derivative T := by
      rw [hU, derivative_mul, derivative_pow, derivative_X_sub_C, mul_one, pow_succ]
      refine dvd_add ?_ ?_
      · refine ⟨C ((N - (j + 1) + 1 : ℕ) : ℂ) * U, ?_⟩; push_cast; ring
      · refine ⟨(X - C z0) * derivative U, ?_⟩; ring
    have hT_dvd : (X - C z0) ^ (N - (j + 1)) ∣ T := by
      rw [hU, pow_succ]
      exact ⟨(X - C z0) * U, by ring⟩
    exact dvd_sub (dvd_mul_of_dvd_left hderiv_dvd _) (dvd_mul_of_dvd_left hT_dvd _)

lemma rootMultiplicity_sub_one_le_derivative {P : Polynomial ℂ} (hP : P ≠ 0) (α : ℂ) :
    P.rootMultiplicity α - 1 ≤ (derivative P).rootMultiplicity α := by
  set m := P.rootMultiplicity α with hm_def
  by_cases h0 : m ≤ 1
  · omega
  · have hpos : 1 ≤ m := by omega
    have hdvd : (X - C α) ^ m ∣ P := Polynomial.pow_rootMultiplicity_dvd P α
    obtain ⟨U, hU⟩ := hdvd
    have hder_dvd : (X - C α) ^ (m - 1) ∣ derivative P := by
      have hpow : (X - C α) ^ m = (X - C α) ^ (m - 1) * (X - C α) := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      have hdP : derivative P =
          C (m : ℂ) * (X - C α) ^ (m - 1) * U + (X - C α) ^ m * derivative U := by
        conv_lhs => rw [hU]
        rw [derivative_mul, derivative_pow, derivative_X_sub_C, mul_one]
      rw [hdP]
      refine dvd_add ?_ ?_
      · exact ⟨C (m : ℂ) * U, by ring⟩
      · rw [hpow]; exact ⟨(X - C α) * derivative U, by ring⟩
    by_cases hd0 : derivative P = 0
    · have hdeg0 : P.natDegree = 0 := Polynomial.derivative_eq_zero.mp hd0
      have hmle : m ≤ P.natDegree := by
        rw [hm_def, ← Polynomial.count_roots]
        exact (Multiset.count_le_card α P.roots).trans (Polynomial.card_roots' P)
      omega
    · exact (Polynomial.le_rootMultiplicity_iff hd0).mpr hder_dvd

lemma mason_stothers_one {A C : Polynomial ℂ} (hAC : A - C = 1) (hAdeg : 1 ≤ A.natDegree) :
    C.natDegree + 1 ≤ A.roots.toFinset.card + C.roots.toFinset.card := by
  classical
  have hA0 : A ≠ 0 := fun h => by rw [h] at hAdeg; simp at hAdeg
  have hAeq : A = C + 1 := by linear_combination hAC
  have hCdeg_eq : C.natDegree = A.natDegree := by
    rw [hAeq]
    have h1 : (1 : Polynomial ℂ).natDegree < C.natDegree ∨ C.natDegree = 0 := by
      rw [Polynomial.natDegree_one]; omega
    rcases h1 with hlt | hc0
    · exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).symm
    · have : (C + 1).natDegree ≤ 0 := (Polynomial.natDegree_add_le C 1).trans (by simp [hc0])
      omega
  have hC0 : C ≠ 0 := fun h => by rw [h] at hCdeg_eq; simp at hCdeg_eq; omega
  have hder_eq : derivative A = derivative C := by rw [hAeq, derivative_add, derivative_one, add_zero]
  have hder0 : derivative A ≠ 0 := by
    intro h0
    have hnat := Polynomial.derivative_eq_zero.mp h0
    omega
  have hdisj : Disjoint A.roots.toFinset C.roots.toFinset := by
    rw [Finset.disjoint_left]
    intro α hαA hαC
    have h1 : A.eval α = 0 := (Polynomial.mem_roots hA0).mp (Multiset.mem_toFinset.mp hαA)
    have h2 : C.eval α = 0 := (Polynomial.mem_roots hC0).mp (Multiset.mem_toFinset.mp hαC)
    have h3 := congrArg (Polynomial.eval α) hAC
    simp [h1, h2] at h3
  have hsumA : ∑ α ∈ A.roots.toFinset, (A.rootMultiplicity α - 1) ≤
      ∑ α ∈ A.roots.toFinset, (derivative A).rootMultiplicity α :=
    Finset.sum_le_sum fun α _ => rootMultiplicity_sub_one_le_derivative hA0 α
  have hsumC : ∑ α ∈ C.roots.toFinset, (C.rootMultiplicity α - 1) ≤
      ∑ α ∈ C.roots.toFinset, (derivative A).rootMultiplicity α := by
    rw [hder_eq]
    exact Finset.sum_le_sum fun α _ => rootMultiplicity_sub_one_le_derivative hC0 α
  have hvalA : A.natDegree ≤ (∑ α ∈ A.roots.toFinset, (A.rootMultiplicity α - 1)) + A.roots.toFinset.card := by
    have hcard : A.roots.toFinset.card = ∑ _α ∈ A.roots.toFinset, 1 := by simp
    rw [natDegree_eq_sum_rootMultiplicity hA0, hcard, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun α _ => by omega
  have hvalC : C.natDegree ≤ (∑ α ∈ C.roots.toFinset, (C.rootMultiplicity α - 1)) + C.roots.toFinset.card := by
    have hcard : C.roots.toFinset.card = ∑ _α ∈ C.roots.toFinset, 1 := by simp
    rw [natDegree_eq_sum_rootMultiplicity hC0, hcard, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun α _ => by omega
  have hder_sum : (∑ α ∈ A.roots.toFinset, (derivative A).rootMultiplicity α) +
      (∑ α ∈ C.roots.toFinset, (derivative A).rootMultiplicity α) ≤ (derivative A).natDegree := by
    rw [← Finset.sum_union hdisj, natDegree_eq_sum_rootMultiplicity hder0]
    have hsub : ((A.roots.toFinset ∪ C.roots.toFinset).filter (fun α => α ∈ (derivative A).roots.toFinset)) ⊆
        (derivative A).roots.toFinset := fun α hα => (Finset.mem_filter.mp hα).2
    calc ∑ α ∈ A.roots.toFinset ∪ C.roots.toFinset, (derivative A).rootMultiplicity α
        = ∑ α ∈ (A.roots.toFinset ∪ C.roots.toFinset).filter (fun α => α ∈ (derivative A).roots.toFinset),
            (derivative A).rootMultiplicity α := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro α _ hnot
          simp only [Finset.mem_filter, not_and] at hnot
          have hnot' : α ∉ (derivative A).roots.toFinset := fun h => hnot (by assumption) h
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hder0] at hnot'
          exact Polynomial.rootMultiplicity_eq_zero hnot'
      _ ≤ ∑ α ∈ (derivative A).roots.toFinset, (derivative A).rootMultiplicity α :=
          Finset.sum_le_sum_of_subset hsub
  have hder_deg : (derivative A).natDegree ≤ A.natDegree - 1 := Polynomial.natDegree_derivative_le A
  omega

lemma isCoprime_X_sub_C_of_eval_ne_zero {P : Polynomial ℂ} {z0 : ℂ} (h : P.eval z0 ≠ 0) :
    IsCoprime P (X - C z0) := by
  have hrem : P %ₘ (X - C z0) = C (P.eval z0) := Polynomial.modByMonic_X_sub_C_eq_C_eval P z0
  have hdiv := Polynomial.modByMonic_add_div P (X - C z0)
  rw [hrem] at hdiv
  refine ⟨C (P.eval z0)⁻¹, -(C (P.eval z0)⁻¹ * (P /ₘ (X - C z0))), ?_⟩
  have h1 : C (P.eval z0)⁻¹ * P - C (P.eval z0)⁻¹ * (P /ₘ (X - C z0)) * (X - C z0) =
      C (P.eval z0)⁻¹ * (P - (X - C z0) * (P /ₘ (X - C z0))) := by ring
  have h2 : P - (X - C z0) * (P /ₘ (X - C z0)) = C (P.eval z0) := by
    linear_combination -hdiv
  rw [neg_mul, ← sub_eq_add_neg, h1, h2, ← map_mul, inv_mul_cancel₀ h, map_one]

lemma natDegree_lt_of_iterate_derivative_eq_zero :
    ∀ (j : ℕ) (P : Polynomial ℂ), 1 ≤ j → derivative^[j] P = 0 → P.natDegree < j := by
  intro j
  induction j with
  | zero => intro _ hj; omega
  | succ j ih =>
    intro P _ h
    by_cases hP0 : P = 0
    · simp [hP0]
    · by_cases hdeg0 : P.natDegree = 0
      · omega
      · by_cases hj0 : j = 0
        · subst hj0
          simp only [Nat.zero_add, Function.iterate_one] at h
          have := Polynomial.derivative_eq_zero.mp h
          omega
        · rw [Function.iterate_succ_apply] at h
          have hlt := ih (derivative P) (by omega) h
          have hder_deg : (derivative P).natDegree = P.natDegree - 1 := by
            have hle := Polynomial.natDegree_derivative_le P
            have hge : P.natDegree - 1 ≤ (derivative P).natDegree := by
              refine Polynomial.le_natDegree_of_ne_zero ?_
              rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ P.natDegree)]
              have hcast : ((P.natDegree - 1 : ℕ) : ℂ) + 1 = (P.natDegree : ℂ) := by
                have : (P.natDegree - 1 : ℕ) + 1 = P.natDegree := by omega
                exact_mod_cast this
              rw [hcast]
              exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP0) (Nat.cast_ne_zero.mpr hdeg0)
            omega
          omega

lemma exists_two_distinct_roots_invDerivNum {p : Polynomial ℂ} (hp : p ≠ 0)
    {k : ℕ} (hk : 2 ≤ k) {z0 : ℂ} (hz0 : (invDerivNum p k).eval z0 = 0) :
    ∃ z1 : ℂ, z1 ≠ z0 ∧ (invDerivNum p k).eval z1 = 0 := by
  classical
  by_contra hall
  push_neg at hall
  set g := invDerivNum p k
  set r := p.roots.toFinset.card
  have hr2 : 2 ≤ r := by
    by_cases hr0 : r = 0
    · have hempty : p.roots.toFinset = ∅ := Finset.card_eq_zero.mp hr0
      have hP0 : radPoly p = 1 := by unfold radPoly; simp [hempty]
      have hL0 : logDerivNum p = 0 := by unfold logDerivNum; simp [hempty]
      have hg0 : ∀ j, 1 ≤ j → invDerivNum p j = 0 := by
        intro j hj
        induction j with
        | zero => omega
        | succ m ihm =>
          cases m with
          | zero => simp [invDerivNum, hP0, hL0]
          | succ m' =>
            have hprev := ihm (by omega)
            rw [invDerivNum, hprev]; simp
      have hgk0 : g = 0 := hg0 k (by omega)
      have h1 : g.eval (z0 + 1) = 0 := by rw [hgk0]; simp
      exact False.elim (hall (z0 + 1) (by simp) h1)
    · by_cases hr1 : r = 1
      · have hpair := invDerivNum_natDegree_and_coeff hp (by omega) k
        have hdeg : g.natDegree = 0 := by
          change (invDerivNum p k).natDegree = 0
          rw [hpair.1]; change k * (r - 1) = 0; rw [hr1]; simp
        have hcoeff : g.coeff 0 ≠ 0 := by
          have h := hpair.2
          have hidx : k * (p.roots.toFinset.card - 1) = 0 := by
            change k * (r - 1) = 0; rw [hr1]; simp
          rw [hidx] at h
          exact h
        have hconst := Polynomial.eq_C_of_natDegree_eq_zero hdeg
        have hev : g.eval z0 = g.coeff 0 := by rw [hconst]; simp
        have h0 : g.coeff 0 = 0 := hev.symm.trans hz0
        exact False.elim (hcoeff h0)
      · omega
  have hpair := invDerivNum_natDegree_and_coeff hp (by omega) k
  set m := k * (r - 1)
  have hg_deg : g.natDegree = m := hpair.1
  have hg_coeff : g.coeff m ≠ 0 := hpair.2
  have hg0 : g ≠ 0 := fun h => by rw [h] at hg_coeff; simp at hg_coeff
  have hm_pos : 2 ≤ m := by
    have : 2 * 1 ≤ k * (r - 1) := Nat.mul_le_mul hk (by omega)
    omega
  have hg_roots_sub : ∀ z ∈ g.roots, z = z0 := by
    intro z hz
    have hev : g.eval z = 0 := (Polynomial.mem_roots hg0).mp hz
    by_contra hne
    exact hall z hne hev
  have hg_fac : g = C g.leadingCoeff * (X - C z0) ^ m := by
    have hsp := eq_leadingCoeff_mul_prod_roots hg0
    have htofin : g.roots.toFinset = {z0} := by
      ext z
      simp only [Multiset.mem_toFinset, Finset.mem_singleton]
      exact ⟨hg_roots_sub z, fun h => h ▸ (Polynomial.mem_roots hg0).mpr hz0⟩
    rw [htofin, Finset.prod_singleton] at hsp
    have hmult : g.rootMultiplicity z0 = m := by
      have hd := natDegree_eq_sum_rootMultiplicity hg0
      rw [htofin, Finset.sum_singleton] at hd
      exact hd.symm.trans hg_deg
    rw [hmult] at hsp
    exact hsp
  have hpz0 : p.eval z0 ≠ 0 := by
    intro h0
    have hmem : z0 ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h0)
    exact invDerivNum_eval_root_ne_zero hp k hmem hz0
  have hcop_lin : IsCoprime p (X - C z0) := isCoprime_X_sub_C_of_eval_ne_zero hpz0
  have hcop_pow : IsCoprime p ((X - C z0) ^ (k + m)) := hcop_lin.pow_right
  obtain ⟨U0, V0, hUV⟩ := hcop_pow
  set M := (X - C z0) ^ (k + m)
  have hM_mon : M.Monic := (Polynomial.monic_X_sub_C z0).pow (k + m)
  have hM_deg : M.natDegree = k + m := by
    dsimp [M]; rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  set Q := U0 %ₘ M
  have hQ_deg_lt : Q.natDegree < k + m := by
    have hM_ne : M ≠ 1 := fun h => by rw [h] at hM_deg; simp at hM_deg; omega
    have hlt : Q.natDegree < M.natDegree := Polynomial.natDegree_modByMonic_lt U0 hM_mon hM_ne
    omega
  have hMdvd : M ∣ Q * p - 1 := by
    have hmod := Polynomial.modByMonic_add_div U0 M
    refine ⟨-(V0 + (U0 /ₘ M) * p), ?_⟩
    linear_combination p * hmod + hUV
  have hTk := pow_dvd_iterated_T hp hMdvd k (by omega)
  rw [Nat.add_sub_cancel_left] at hTk
  have hg_dvd : (X - C z0) ^ m ∣ g := by
    rw [hg_fac]; exact ⟨C g.leadingCoeff, by ring⟩
  have hprod_dvd : (X - C z0) ^ m ∣ (derivative^[k] Q) * (p * (radPoly p) ^ k) := by
    have heq : (derivative^[k] Q) * (p * (radPoly p) ^ k) =
        ((derivative^[k] Q) * p * (radPoly p) ^ k - g) + g := by ring
    rw [heq]
    exact dvd_add hTk hg_dvd
  have hcop_rad : IsCoprime (radPoly p) (X - C z0) := by
    refine isCoprime_X_sub_C_of_eval_ne_zero ?_
    rw [ne_eq, radPoly_eval_eq_zero_iff hp]; exact hpz0
  have hcop_den : IsCoprime ((X - C z0) ^ m) (p * (radPoly p) ^ k) :=
    (hcop_lin.mul_left (hcop_rad.pow_left)).symm.pow_left
  have hQk_dvd : (X - C z0) ^ m ∣ derivative^[k] Q :=
    hcop_den.dvd_of_dvd_mul_right hprod_dvd
  have hQk_deg_le : ∀ j, (derivative^[j] Q).natDegree ≤ Q.natDegree - j := by
    intro j
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [Function.iterate_succ_apply']
      have := Polynomial.natDegree_derivative_le (derivative^[j] Q)
      omega
  have hQk0 : derivative^[k] Q = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hQk_dvd hne
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hle
    have hle2 := hQk_deg_le k
    omega
  have hQ_lt_k : Q.natDegree < k :=
    natDegree_lt_of_iterate_derivative_eq_zero k Q (by omega) hQk0
  obtain ⟨R, hR⟩ := hMdvd
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_sub] at hR
    have hev := congrArg (Polynomial.eval z0) hR
    have hM0 : M.eval z0 = 0 := by
      dsimp [M]; rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self, zero_pow (by omega)]
    simp [hM0] at hev
  have hR0 : R ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hR
    have hQp1 : Q * p = 1 := sub_eq_zero.mp hR
    have hdeg1 : (Q * p).natDegree = 0 := by rw [hQp1]; simp
    rw [Polynomial.natDegree_mul hQ0 hp] at hdeg1
    have hp_deg1 : 1 ≤ p.natDegree := by
      rw [natDegree_eq_sum_rootMultiplicity hp]
      obtain ⟨α, hα⟩ := Finset.card_pos.mp (by omega : 0 < r)
      have hpos : 0 < p.rootMultiplicity α :=
        (Polynomial.rootMultiplicity_pos hp).mpr ((Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hα))
      have hle : p.rootMultiplicity α ≤ ∑ β ∈ p.roots.toFinset, p.rootMultiplicity β :=
        Finset.single_le_sum (f := fun β => p.rootMultiplicity β) (fun _ _ => Nat.zero_le _) hα
      omega
    omega
  have hAdeg_eq : (Q * p).natDegree = Q.natDegree + p.natDegree := Polynomial.natDegree_mul hQ0 hp
  have hCdeg_eq : (M * R).natDegree = (k + m) + R.natDegree := by
    rw [Polynomial.natDegree_mul hM_mon.ne_zero hR0, hM_deg]
  have hAC_eq : (Q * p).natDegree = (M * R).natDegree := by
    have h1 : Q * p = M * R + 1 := eq_add_of_sub_eq hR
    rw [h1]
    have hlt : (1 : Polynomial ℂ).natDegree < (M * R).natDegree := by
      rw [Polynomial.natDegree_one, hCdeg_eq]; omega
    exact Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
  have hR_sub : Q * p - M * R = 1 := by linear_combination hR
  have hMS := mason_stothers_one (A := Q * p) (C := M * R) hR_sub (by rw [hAC_eq, hCdeg_eq]; omega)
  have hradA : (Q * p).roots.toFinset.card ≤ Q.natDegree + r := by
    have hsub : (Q * p).roots.toFinset ⊆ Q.roots.toFinset ∪ p.roots.toFinset := by
      intro α hα
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (mul_ne_zero hQ0 hp),
          Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero] at hα
      rw [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_toFinset,
          Polynomial.mem_roots hQ0, Polynomial.mem_roots hp, Polynomial.IsRoot.def, Polynomial.IsRoot.def]
      exact hα
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le Q.roots.toFinset p.roots.toFinset
    have h3 : Q.roots.toFinset.card ≤ Q.natDegree :=
      (Multiset.toFinset_card_le Q.roots).trans (Polynomial.card_roots' Q)
    omega
  have hradC : (M * R).roots.toFinset.card ≤ 1 + R.natDegree := by
    have hsub : (M * R).roots.toFinset ⊆ {z0} ∪ R.roots.toFinset := by
      intro α hα
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (mul_ne_zero hM_mon.ne_zero hR0),
          Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero] at hα
      rw [Finset.mem_union, Finset.mem_singleton, Multiset.mem_toFinset,
          Polynomial.mem_roots hR0, Polynomial.IsRoot.def]
      rcases hα with hMα | hRα
      · left
        dsimp [M] at hMα
        rw [Polynomial.eval_pow, pow_eq_zero_iff (by omega), Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hMα
        exact hMα
      · exact Or.inr hRα
    have h1 := Finset.card_le_card hsub
    have h2 : ({z0} ∪ R.roots.toFinset : Finset ℂ).card ≤ 1 + R.roots.toFinset.card := by
      simpa using Finset.card_union_le ({z0} : Finset ℂ) R.roots.toFinset
    have h3 : R.roots.toFinset.card ≤ R.natDegree :=
      (Multiset.toFinset_card_le R.roots).trans (Polynomial.card_roots' R)
    omega
  have hm_le : m ≤ r - 1 := by omega
  have : 2 * (r - 1) ≤ k * (r - 1) := Nat.mul_le_mul_right (r - 1) hk
  omega

lemma iteratedDeriv_inv_eval {p : Polynomial ℂ} (hp : p ≠ 0) (k : ℕ) :
    ∀ z : ℂ, p.eval z ≠ 0 →
      iteratedDeriv k (fun w : ℂ => 1 / p.eval w) z =
        (invDerivNum p k).eval z / (p.eval z * (radPoly p).eval z ^ k) := by
  induction k with
  | zero =>
    intro z _
    simp [invDerivNum]
  | succ k ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {w : ℂ | p.eval w ≠ 0} := isOpen_ne.preimage p.continuous
    have hnhds : {w : ℂ | p.eval w ≠ 0} ∈ 𝓝 z := hopen.mem_nhds hz
    have heq : iteratedDeriv k (fun w : ℂ => 1 / p.eval w) =ᶠ[𝓝 z]
        fun w : ℂ => (invDerivNum p k).eval w / (p.eval w * (radPoly p).eval w ^ k) := by
      filter_upwards [hnhds] with w hw
      exact ih w hw
    rw [heq.deriv_eq]
    have h1 : HasDerivAt (fun w : ℂ => (invDerivNum p k).eval w)
        ((derivative (invDerivNum p k)).eval z) z := (invDerivNum p k).hasDerivAt z
    have h2 : HasDerivAt (fun w : ℂ => p.eval w) ((derivative p).eval z) z := p.hasDerivAt z
    have h3 : HasDerivAt (fun w : ℂ => (radPoly p).eval w ^ k)
        (((k : ℂ) * (radPoly p).eval z ^ (k - 1)) * (derivative (radPoly p)).eval z) z :=
      ((radPoly p).hasDerivAt z).pow k
    have hPz : (radPoly p).eval z ≠ 0 := by
      rw [ne_eq, radPoly_eval_eq_zero_iff hp]; exact hz
    have hden : p.eval z * (radPoly p).eval z ^ k ≠ 0 := mul_ne_zero hz (pow_ne_zero k hPz)
    have hdiv : HasDerivAt (fun w : ℂ => (invDerivNum p k).eval w / (p.eval w * (radPoly p).eval w ^ k))
        (((derivative (invDerivNum p k)).eval z * (p.eval z * (radPoly p).eval z ^ k) -
          (invDerivNum p k).eval z *
            ((derivative p).eval z * (radPoly p).eval z ^ k +
              p.eval z * (((k : ℂ) * (radPoly p).eval z ^ (k - 1)) * (derivative (radPoly p)).eval z))) /
          (p.eval z * (radPoly p).eval z ^ k) ^ 2) z :=
      h1.div (h2.mul h3) hden
    rw [hdiv.deriv]
    have hpr : (derivative p).eval z * (radPoly p).eval z = p.eval z * (logDerivNum p).eval z := by
      have h := congrArg (Polynomial.eval z) (derivative_mul_radPoly hp)
      simpa [Polynomial.eval_mul] using h
    have hp' : (derivative p).eval z = p.eval z * (logDerivNum p).eval z / (radPoly p).eval z :=
      eq_div_of_mul_eq hPz hpr
    have hrec : (invDerivNum p (k + 1)).eval z =
        (derivative (invDerivNum p k)).eval z * (radPoly p).eval z -
          (invDerivNum p k).eval z *
            ((logDerivNum p).eval z + (k : ℂ) * (derivative (radPoly p)).eval z) := by
      simp [invDerivNum]
    rw [hrec, hp']
    cases k with
    | zero =>
      simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]
      field_simp
      ring
    | succ m =>
      rw [Nat.add_sub_cancel]
      have hpow1 : (radPoly p).eval z ^ (m + 1) = (radPoly p).eval z ^ m * (radPoly p).eval z :=
        pow_succ _ _
      have hpow2 : (radPoly p).eval z ^ (m + 2) = (radPoly p).eval z ^ (m + 1) * (radPoly p).eval z :=
        pow_succ _ _
      rw [hpow2, hpow1]
      field_simp

end ProofMO92432

theorem OMA.solution : type_of% @OMA.S_mo_92432.main := by
  intro p k hk ⟨z0, hz0_ne, hz0_eq⟩
  have hp : p ≠ 0 := fun h => by rw [h] at hz0_ne; simp at hz0_ne
  rw [ProofMO92432.iteratedDeriv_inv_eval hp k z0 hz0_ne] at hz0_eq
  have hP0z0 : (ProofMO92432.radPoly p).eval z0 ≠ 0 := by
    rw [ne_eq, ProofMO92432.radPoly_eval_eq_zero_iff hp]; exact hz0_ne
  have hden0 : p.eval z0 * (ProofMO92432.radPoly p).eval z0 ^ k ≠ 0 :=
    mul_ne_zero hz0_ne (pow_ne_zero k hP0z0)
  have hg0 : (ProofMO92432.invDerivNum p k).eval z0 = 0 :=
    (div_eq_zero_iff.mp hz0_eq).resolve_right hden0
  obtain ⟨z1, hz1_ne_z0, hz1_g⟩ := ProofMO92432.exists_two_distinct_roots_invDerivNum hp hk hg0
  have hpz1 : p.eval z1 ≠ 0 := by
    intro h0
    have hmem : z1 ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h0)
    exact ProofMO92432.invDerivNum_eval_root_ne_zero hp k hmem hz1_g
  have hz1_mem : z1 ∈ OMA.S_mo_92432.zeroSet p k := by
    refine ⟨hpz1, ?_⟩
    rw [ProofMO92432.iteratedDeriv_inv_eval hp k z1 hpz1, hz1_g, zero_div]
  have hz0_mem : z0 ∈ OMA.S_mo_92432.zeroSet p k := by
    refine ⟨hz0_ne, ?_⟩
    rw [ProofMO92432.iteratedDeriv_inv_eval hp k z0 hz0_ne, hg0, zero_div]
  exact ⟨z0, hz0_mem, z1, hz1_mem, hz1_ne_z0.symm⟩
