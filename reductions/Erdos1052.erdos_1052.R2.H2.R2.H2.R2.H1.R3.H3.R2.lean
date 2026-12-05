import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3

/-!
The balance equation makes each support prime divide at most one shifted
support prime. This separates the descendant branches of a fork. If a branch
ends immediately, the shifted leaf has odd part dividing the fixed core, and
its dyadic exponent is constrained by the other support primes.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R2

open scoped BigOperators

/-- A fork whose two children both continue in disjoint parts of the support graph. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ q ∈ S, Relation.ReflTransGen sole t q →
        ∀ p ∈ S, ∀ r ∈ S, p ≠ r → edge q p → edge q r →
          (∃ x, edge p x) → (∃ y, edge r y) →
          (∀ z, ¬ (Relation.ReflTransGen edge p z ∧ Relation.ReflTransGen edge r z)) →
          min p r ≤ B

/-- Below the full seed, a fork with a leaf whose shifted odd part divides the
fixed core and whose dyadic exponent consumes part of the global budget. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ q ∈ S, Relation.ReflTransGen sole t q →
        q < 2 ^ a + 1 →
        ∀ p ∈ S, ∀ r ∈ S, p ≠ r → edge q p → edge q r →
          ∀ e d : ℕ, 3 ≤ e → Odd d → d ∣ c → 1 + p = 2 ^ e * d →
            e + S.card ≤ a + 2 → min p r ≤ B

-- uses note #277338
theorem support_square_not_dvd {S : Finset ℕ} {b u p : ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hp : p ∈ S) (hcop : p.Coprime (2 * b))
    (hbal : u * (∏ s ∈ S, (1 + s)) = (2 * b) * (∏ s ∈ S, s)) :
    ¬ p ^ 2 ∣ ∏ s ∈ S, (1 + s) := by
  have hsq : Squarefree (∏ s ∈ S, s) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun x hx y hy hne =>
        Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS x hx) (hS y hy)).mpr hne))
      (fun x hx => (hS x hx).squarefree)
  intro hd
  have h := hd.mul_left u
  rw [hbal] at h
  exact (Nat.squarefree_iff_prime_squarefree.mp hsq p (hS p hp))
    (by simpa only [pow_two] using (hcop.pow_left 2).dvd_of_dvd_mul_left h)

theorem unique_shift_parent {S : Finset ℕ} {x y z : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hxz : z ∣ 1 + x) (hyz : z ∣ 1 + y)
    (hno : ¬ z ^ 2 ∣ ∏ s ∈ S, (1 + s)) : x = y := by
  by_contra hne
  have hsub : {x, y} ⊆ S := by simp [Finset.insert_subset_iff, hx, hy]
  apply hno
  exact (by simpa only [pow_two] using Nat.mul_dvd_mul hxz hyz :
    z ^ 2 ∣ (1 + x) * (1 + y)).trans (by
      simpa [hne] using Finset.prod_dvd_prod_of_subset {x, y} S (fun s => 1 + s) hsub)

theorem shift_child_lt {x y : ℕ} (hx : Odd x) (hy : Odd y) (hy3 : 3 ≤ y)
    (hd : y ∣ 1 + x) : y < x := by
  have hle := Nat.le_of_dvd (by omega : 0 < 1 + x) hd
  have hnext : y ≠ 1 + x := by
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    omega
  have hsame : y ≠ x := by
    intro he
    subst y
    have hone : x ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl x)).mpr
      (by simpa only [add_comm] using hd)
    have := Nat.le_of_dvd (by decide : 0 < 1) hone
    omega
  omega

theorem disjoint_fork_descendants {S : Finset ℕ} {q p r : ℕ}
    (oddS : ∀ x ∈ S, Odd x) (largeS : ∀ x ∈ S, 3 ≤ x)
    (noSquare : ∀ x ∈ S, ¬ x ^ 2 ∣ ∏ s ∈ S, (1 + s))
    (hq : q ∈ S) (hne : p ≠ r)
    (hqp : p ∈ S ∧ p ∣ 1 + q) (hqr : r ∈ S ∧ r ∣ 1 + q) :
    let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
    ∀ z, ¬ (Relation.ReflTransGen edge p z ∧ Relation.ReflTransGen edge r z) := by
  intro edge
  have path_bound {x y : ℕ} (hx : x ∈ S) (hxy : Relation.ReflTransGen edge x y) :
      y ∈ S ∧ y ≤ x := by
    induction hxy with
    | refl => exact ⟨hx, le_rfl⟩
    | @tail v w _ last ih =>
      exact ⟨last.1, (shift_child_lt (oddS v ih.1) (oddS w last.1)
        (largeS w last.1) last.2).le.trans ih.2⟩
  have hpq := shift_child_lt (oddS q hq) (oddS p hqp.1) (largeS p hqp.1) hqp.2
  have hrq := shift_child_lt (oddS q hq) (oddS r hqr.1) (largeS r hqr.1) hqr.2
  intro z hz
  obtain ⟨hpz, hrz⟩ := hz
  induction hpz with
  | refl =>
    rcases hrz.cases_tail with heq | ⟨v, hrv, hvp⟩
    · exact hne heq
    · obtain ⟨hv, hvr⟩ := path_bound hqr.1 hrv
      have heq := unique_shift_parent hq hv hqp.2 hvp.2 (noSquare p hqp.1)
      omega
  | @tail x y hpx hxy ih =>
    obtain ⟨hx, hxp⟩ := path_bound hqp.1 hpx
    rcases hrz.cases_tail with heq | ⟨v, hrv, hvy⟩
    · subst y
      have heq := unique_shift_parent hq hx hqr.2 hxy.2 (noSquare r hqr.1)
      omega
    · obtain ⟨hv, _⟩ := path_bound hqr.1 hrv
      have heq := unique_shift_parent hx hv hxy.2 hvy.2 (noSquare y hxy.1)
      exact ih (heq ▸ hrv)

theorem leaf_shift_and_budget {S : Finset ℕ} {a c u p : ℕ}
    (hc : Odd c) (hS : ∀ x ∈ S, x.Prime) (oddS : ∀ x ∈ S, Odd x) (hp : p ∈ S)
    (hbal : u * (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * (∏ s ∈ S, s))
    (hleaf : ¬ ∃ x ∈ S, x ∣ 1 + p) :
    ∃ e d : ℕ, Odd d ∧ d ∣ c ∧ 1 + p = 2 ^ e * d ∧ e + S.card ≤ a + 2 := by
  let e := (1 + p).factorization 2
  let d := (1 + p) / 2 ^ e
  have hform : 2 ^ e * d = 1 + p := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  have hodd : Odd d := Nat.coprime_two_left.mp
    (Nat.coprime_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0))
  have hd : d ∣ 1 + p := by rw [← hform]; exact dvd_mul_left d (2 ^ e)
  have hdS : d.Coprime (∏ s ∈ S, s) := Nat.coprime_prod_right_iff.mpr (by
    intro x hx
    exact ((hS x hx).coprime_iff_not_dvd.mpr (fun h => hleaf ⟨x, hx, h.trans hd⟩)).symm)
  have h2 : d.Coprime 2 := (Nat.coprime_two_left.mpr hodd).symm
  have hdtotal := (hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)).mul_left u
  rw [hbal] at hdtotal
  have hdcore : d ∣ c :=
    ((h2.mul_right (h2.pow_right a)).mul_right hdS).dvd_of_dvd_mul_left (by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hdtotal)
  have hcard := Finset.card_erase_add_one hp
  have others : 2 ^ (S.erase p).card ∣ ∏ x ∈ S.erase p, (1 + x) := by
    simpa using Finset.prod_dvd_prod_of_dvd (fun _ => (2 : ℕ)) (fun x => 1 + x)
      (s := S.erase p) (fun x hx => by
        obtain ⟨k, hk⟩ := oddS x (Finset.mem_of_mem_erase hx)
        omega)
  have hpow : 2 ^ (e + (S.erase p).card) ∣ u * (∏ s ∈ S, (1 + s)) := by
    apply Dvd.dvd.mul_left _ u
    rw [pow_add, ← Finset.prod_erase_mul _ _ hp, mul_comm (2 ^ e)]
    apply Nat.mul_dvd_mul others
    rw [← hform]
    exact dvd_mul_right _ _
  rw [hbal] at hpow
  have hcop : (2 : ℕ).Coprime (c * (∏ s ∈ S, s)) :=
    (Nat.coprime_two_left.mpr hc).mul_right
      (Nat.coprime_prod_right_iff.mpr fun x hx => Nat.coprime_two_left.mpr (oddS x hx))
  have hcancel : 2 ^ (e + (S.erase p).card) ∣ 2 ^ (a + 1) :=
    (hcop.pow_left _).dvd_of_dvd_mul_right (by
      convert hpow using 1
      rw [pow_succ]
      ring)
  have hle : e + (S.erase p).card ≤ a + 1 :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hcancel
  exact ⟨e, d, hodd, hdcore, hform.symm, by omega⟩

/-- A child of the full prime seed cannot have a shift divisible by eight. -/
theorem full_seed_child_shift {a p : ℕ} (ha : 5 ≤ a) (hseed : (2 ^ a + 1).Prime)
    (hp : p.Prime) (hp2 : p ≠ 2) (hdiv : p ∣ 1 + (2 ^ a + 1)) : ¬ 8 ∣ 1 + p := by
  have heven : Even a := by
    by_contra h
    have hthree : 3 ∣ 2 ^ a + 1 := by
      simpa using (Nat.not_even_iff_odd.mp h).nat_add_dvd_pow_add_pow 2 1
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hseed).mp hthree
    have hlarge : 32 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    omega
  obtain ⟨k, hk⟩ := heven
  let : Fact p.Prime := ⟨hp⟩
  have hsquare : IsSquare (-2 : ZMod p) := by
    refine ⟨(2 : ZMod p) ^ k, ?_⟩
    have hzero := (ZMod.natCast_eq_zero_iff (1 + (2 ^ a + 1)) p).mpr hdiv
    push_cast at hzero
    rw [hk, pow_add] at hzero
    linear_combination -hzero
  have hclass := (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsquare
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3.H3 := by
  intro continuing leaves c hc hcPow
  obtain ⟨B₁, hB₁⟩ := continuing c hc hcPow
  obtain ⟨B₂, hB₂⟩ := leaves c hc hcPow
  let B := max (4 * c) (max B₁ B₂)
  refine ⟨B, ?_⟩
  intro a S b u ha hcard hsub hs hbal edge sole t ht htseed q hq hpath _ hqt hta p r _ _ _ hfork
  have hprimes : ∀ x ∈ S, x.Prime := fun x hx => (hs x hx).1
  have largeS : ∀ x ∈ S, 3 ≤ x := fun _ hx => (Finset.mem_Icc.mp (hsub hx)).1
  have oddS : ∀ x ∈ S, Odd x := fun x hx => (hprimes x hx).odd_of_ne_two (by
    have := largeS x hx
    omega)
  have noSquare (x : ℕ) (hx : x ∈ S) : ¬ x ^ 2 ∣ ∏ s ∈ S, (1 + s) :=
    support_square_not_dvd hprimes hx
      (((Nat.coprime_two_left.mpr (oddS x hx)).symm).mul_right
        ((hprimes x hx).coprime_iff_not_dvd.mpr (hs x hx).2)) hbal
  have leafBound (x y : ℕ) (hx : edge q x) (hy : edge q y) (hne : x ≠ y)
      (hleaf : ¬ ∃ z, edge x z) : min x y ≤ B := by
    obtain ⟨e, d, hodd, hd, hform, hbudget⟩ :=
      leaf_shift_and_budget hc hprimes oddS hx.1 hbal (by simpa [edge] using hleaf)
    by_cases he : 3 ≤ e
    · have hq' : q < 2 ^ a + 1 := by
        by_contra h
        have heq : q = 2 ^ a + 1 := le_antisymm (hqt.trans hta) (Nat.le_of_not_gt h)
        have hdiv : 8 ∣ 1 + x := by
          rw [hform]
          exact (pow_dvd_pow 2 he).trans (dvd_mul_right _ _)
        have hx2 : x ≠ 2 := by
          have := largeS x hx.1
          omega
        exact full_seed_child_shift ha (heq ▸ hprimes q hq) (hprimes x hx.1) hx2
          (heq ▸ hx.2) hdiv
      exact (hB₂ a S ha hcard hsub hs hbal t ht htseed q hq hpath hq' x hx.1 y hy.1 hne
        hx hy e d he hodd hd hform hbudget).trans
        ((le_max_right B₁ B₂).trans (le_max_right _ _))
    · have hpow : 2 ^ e ≤ (4 : ℕ) := Nat.pow_le_pow_right (by decide) (show e ≤ 2 by omega)
      have hdc := Nat.le_of_dvd hc.pos hd
      have hsmall : x ≤ 4 * c := by
        have := Nat.mul_le_mul hpow hdc
        omega
      exact (min_le_left x y).trans (hsmall.trans (le_max_left _ _))
  rcases hfork with ⟨hne, hp, hr, _⟩ | ⟨_, hp, hsquare⟩
  · by_cases hpNext : ∃ x, edge p x
    · by_cases hrNext : ∃ y, edge r y
      · exact (hB₁ a S ha hcard hsub hs hbal t ht htseed q hq hpath p hp.1 r hr.1 hne
          hp hr hpNext hrNext (disjoint_fork_descendants oddS largeS noSquare hq hne hp hr)).trans
          ((le_max_left B₁ B₂).trans (le_max_right _ _))
      · simpa only [min_comm] using leafBound r p hr hp hne.symm hrNext
    · exact leafBound p r hp hr hne hpNext
  · exact False.elim (noSquare p hp.1
      (((dvd_mul_left (p ^ 2) 2).trans hsquare).trans
        (Finset.dvd_prod_of_mem (fun s => 1 + s) hq)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R2
