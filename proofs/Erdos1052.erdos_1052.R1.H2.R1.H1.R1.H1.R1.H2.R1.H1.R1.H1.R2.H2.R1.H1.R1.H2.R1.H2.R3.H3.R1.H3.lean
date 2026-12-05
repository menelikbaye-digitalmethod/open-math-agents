import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R3_H3_R1
import Mathlib

/-!
# The 53 obstruction

Every prime divisor exceeding three in the shifted product has multiplicity
at most one. Charge a non-Mersenne prime r congruent to 1 modulo 3 to an odd
prime q dividing r+1. The charges are distinct and 2q ≤ r+1. Telescoping with
the potential q/(q-1) leaves a product over the exceptional and Mersenne
primes. The latter contribute at most 8/7, by a geometric telescoping bound.
-/

namespace UnitarySupport

/-- The equality permits each prime above three to occur at most once across
all the shifted factors. That prime must itself lie in the support. -/
theorem uniqueness_budget (p k : ℕ) (T : Finset ℕ) (pr : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (eqn : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r))
    (q : ℕ) (_hq : q.Prime) (large : 3 < q) :
    (∑ r ∈ T, (r+1).factorization q) ≤ (if q ∈ T then 1 else 0) := by
  classical
  have prodQ : (∏ r ∈ T, r).factorization q = (if q ∈ T then 1 else 0) := by
    rw [Nat.factorization_prod_apply (fun r hr => (pr r hr).1.ne_zero)]
    calc (∑ r ∈ T, r.factorization q) = ∑ r ∈ T, (if r=q then 1 else 0) := by
           apply Finset.sum_congr rfl
           intro r hr
           rw [(pr r hr).1.factorization]
           by_cases h : r=q <;> simp [h]
         _ = _ := by simp
  have two : (2 : ℕ).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
  have three : (3 : ℕ).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    intro h; have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)
  have h := congrArg (fun x : ℕ => x.factorization q) eqn
  change ((2^p+1)*(∏ r ∈ T, (r+1))).factorization q =
    (2^(p-3*k)*9^k*(∏ r ∈ T, r)).factorization q at h
  rw [Nat.factorization_mul (by positivity) (Finset.prod_pos fun r _ => Nat.succ_pos r).ne',
    Nat.factorization_mul (by positivity) (Finset.prod_pos fun r hr => (pr r hr).1.pos).ne',
    Finsupp.add_apply, Finsupp.add_apply, prodQ,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_prod_apply (fun r _ => Nat.succ_ne_zero r)] at h
  simp only [show 9 = 3^2 by decide, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    two, three, mul_zero, add_zero, zero_add] at h
  change (2^p+1).factorization q + (∑ r ∈ T, (r+1).factorization q) = _ at h
  omega

private def weight (r : ℕ) : ℚ := (r+1 : ℕ) / (r : ℚ)
private def potential (r : ℕ) : ℚ := (r : ℚ) / ((r : ℚ)-1)
private def leafWeight (r : ℕ) : ℚ := ((r : ℚ)+1) / ((r : ℚ)-1)

private lemma weight_mul_potential (r : ℕ) (hr : 1 < r) :
    weight r * potential r = leafWeight r := by
  unfold weight potential leafWeight
  push_cast; field_simp

private lemma one_le_potential (r : ℕ) (hr : 1 < r) : 1 ≤ potential r := by
  have h : (1 : ℚ) < r := by exact_mod_cast hr
  simp [potential, le_div_iff₀ (by linarith : 0 < (r:ℚ)-1)]

private lemma charge (r q : ℕ) (hr : 1 < r) (hq : 1 < q) (half : 2*q ≤ r+1) :
    leafWeight r ≤ potential q := by
  have ar : (1 : ℚ) < r := by exact_mod_cast hr
  have aq : (1 : ℚ) < q := by exact_mod_cast hq
  have half' : 2*(q:ℚ) ≤ (r:ℚ)+1 := by exact_mod_cast half
  rw [leafWeight, potential, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Charge each nonleaf's factor to one of its prime children. The squarefree
right-hand side ensures that the chosen children are pairwise different. -/
theorem leaf_product_bound (T : Finset ℕ) (pr : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (C : Finset ℕ) (hc : C ⊆ T)
    (budget : ∀ q : ℕ, q.Prime → 3 < q →
      (∑ r ∈ T, (r+1).factorization q) ≤ (if q ∈ T then 1 else 0))
    (children : ∀ r ∈ C, ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ r+1 ∧ 2*q ≤ r+1) :
    (∏ r ∈ T, weight r) ≤ ∏ r ∈ T \ C, leafWeight r := by
  classical
  let f (r : ℕ) := if hr : r ∈ C then (children r hr).choose else 0
  have spec (r : ℕ) (hr : r ∈ C) :
      (f r).Prime ∧ 3 < f r ∧ f r ∣ r+1 ∧ 2*(f r) ≤ r+1 := by
    simpa [f, hr] using (children r hr).choose_spec
  have single (r : ℕ) (hr : r ∈ C) : 0 < (r+1).factorization (f r) :=
    (spec r hr).1.factorization_pos_of_dvd (Nat.succ_ne_zero _) (spec r hr).2.2.1
  have mem (r : ℕ) (hr : r ∈ C) : f r ∈ T := by
    have cap := budget (f r) (spec r hr).1 (spec r hr).2.1
    have term := Finset.single_le_sum (f := fun j => (j+1).factorization (f r))
      (fun j _ => Nat.zero_le _) (hc hr)
    by_contra h
    rw [if_neg h] at cap
    exact (Nat.not_lt_of_ge (term.trans cap)) (single r hr)
  have inj : Set.InjOn f C := by
    intro r hr t ht e
    by_contra ne
    have h1 := single r hr
    have h2 := single t ht
    rw [← e] at h2
    have sum := Finset.add_le_sum (f := fun j : ℕ => (j+1).factorization (f r))
      (fun j _ => Nat.zero_le _) (hc hr) (hc ht) ne
    have cap := budget (f r) (spec r hr).1 (spec r hr).2.1
    rw [if_pos (mem r hr)] at cap
    omega
  have image_sub : C.image f ⊆ T := by
    rintro x hx
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    exact mem r hr
  have cap : (∏ r ∈ C, leafWeight r) ≤ ∏ r ∈ T, potential r := calc
    _ ≤ ∏ r ∈ C, potential (f r) := by
      apply Finset.prod_le_prod
      · intro r hr; unfold leafWeight
        have h := (pr r (hc hr)).2
        have h' : (1:ℚ) < r := by exact_mod_cast (show 1 < r by omega)
        positivity
      · intro r hr
        have h := (pr r (hc hr)).2
        have q := spec r hr
        exact charge r (f r) (by omega) (by omega) q.2.2.2
    _ = ∏ q ∈ C.image f, potential q := (Finset.prod_image inj).symm
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le image_sub
      (fun r hr => (one_le_potential _ (by have := (pr r (image_sub hr)).2; omega)).trans' (by norm_num))
      (fun r hr _ => one_le_potential _ (by have := (pr r hr).2; omega))
  have potpos : 0 < ∏ r ∈ T, potential r := Finset.prod_pos
    fun r hr => lt_of_lt_of_le zero_lt_one (one_le_potential _ (by have := (pr r hr).2; omega))
  apply (mul_le_mul_iff_left₀ potpos).mp
  calc
    (∏ r ∈ T, weight r) * (∏ r ∈ T, potential r) = ∏ r ∈ T, leafWeight r := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r hr => weight_mul_potential r (by have := (pr r hr).2; omega)
    _ = (∏ r ∈ T \ C, leafWeight r) * (∏ r ∈ C, leafWeight r) :=
      (Finset.prod_sdiff hc).symm
    _ ≤ _ := by
      gcongr
      apply Finset.prod_nonneg
      intro r hr
      have h := (pr r (Finset.mem_sdiff.mp hr).1).2
      have h' : (1:ℚ) < r := by exact_mod_cast (show 1 < r by omega)
      unfold leafWeight; positivity


private def majorant (j : ℕ) : ℚ :=
  (2:ℚ)^(j+5) / ((2:ℚ)^(j+5)-2)

private lemma majorant_prod (N : ℕ) :
    ∏ j ∈ Finset.range N, majorant j ≤ (8/7 : ℚ) * (1-4/(2:ℚ)^(N+5)) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ]
    let x : ℚ := (2:ℚ)^(n+5)
    have hx : 32 ≤ x := calc
      (32:ℚ) = (2:ℚ)^5 := by norm_num
      _ ≤ x := pow_le_pow_right₀ (by norm_num) (by omega)
    have pos : 0 < x-2 := by linarith
    change (∏ j ∈ Finset.range n, majorant j) * (x/(x-2)) ≤ _
    have sx : (2:ℚ)^(n+1+5) = 2*x := by dsimp [x]; ring
    rw [sx]
    change (∏ j ∈ Finset.range n, majorant j) ≤ (8/7:ℚ)*(1-4/x) at ih
    calc
      _ ≤ ((8/7:ℚ)*(1-4/x)) * (x/(x-2)) := by gcongr
      _ ≤ _ := by field_simp [show 0 < x by linarith, pos]; nlinarith

/-- Each prime of the form 2^a-1 in this branch has a ≥ 5. The product of
their leaf weights is at most 8/7, even if there are infinitely many Mersenne primes. -/
private theorem mersenne_leaf_bound (M : Finset ℕ)
    (hp : ∀ r ∈ M, r.Prime ∧ 3 < r ∧ r ≠ 7)
    (powers : ∀ r ∈ M, ∃ a : ℕ, r+1 = 2^a) :
    ∏ r ∈ M, leafWeight r ≤ (8/7 : ℚ) := by
  classical
  let idx (r : ℕ) := Nat.log 2 (r+1) - 5
  have he (r : ℕ) (hr : r ∈ M) : r+1 = 2^(idx r + 5) := by
    obtain ⟨a, e⟩ := powers r hr
    have ha : 5 ≤ a := by
      by_contra! h
      obtain ⟨prime, gt, ne⟩ := hp r hr
      have ne15 : r ≠ 15 := by intro eq; rw [eq] at prime; norm_num at prime
      interval_cases a <;> norm_num at e <;> omega
    simp [idx, e, Nat.log_pow (by decide : 1<2), Nat.sub_add_cancel ha]
  let I := M.image idx
  have inj : Set.InjOn idx M := by
    intro r hr s hs eq
    have a := he r hr
    have b := he s hs
    rw [eq] at a
    omega
  have mapped : (∏ r ∈ M, leafWeight r) = ∏ j ∈ I, majorant j := by
    rw [Finset.prod_image inj]
    apply Finset.prod_congr rfl
    intro r hr
    have eq : (r:ℚ)+1=(2:ℚ)^(idx r+5) := by exact_mod_cast he r hr
    unfold majorant leafWeight
    rw [← eq]
    ring_nf
  rw [mapped]
  let N := I.sup id + 1
  have sub : I ⊆ Finset.range N := fun j hj =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  have lower (j : ℕ) : (1:ℚ) ≤ majorant j := by
    have hx : (32:ℚ) ≤ (2:ℚ)^(j+5) :=
      (show (2:ℚ)^5 ≤ (2:ℚ)^(j+5) from pow_le_pow_right₀ (by norm_num) (by omega))
    rw [majorant, le_div_iff₀ (by linarith)]; linarith
  calc
    _ ≤ ∏ j ∈ Finset.range N, majorant j :=
      Finset.prod_le_prod_of_subset_of_one_le sub (fun j _ => zero_le_one.trans (lower j))
        (fun j _ _ => lower j)
    _ ≤ _ := majorant_prod _
    _ ≤ 8/7 := by
      have h : 0 ≤ 4/(2:ℚ)^(N+5) := by positivity
      linarith


/-- The shift r+1 at every remaining prime either has a unique available
odd-prime charge or is a power of two. The latter factors contribute ≤ 8/7. -/
private theorem support_bound (p k : ℕ) (T : Finset ℕ)
    (pr : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ≠ 7)
    (eqn : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r)) :
    (∏ r ∈ T, weight r) ≤ (8/7 : ℚ) * ∏ r ∈ T.filter (fun r => r%3=2), leafWeight r := by
  classical
  let E := T.filter fun r => r%3=2
  let M := (T \ E).filter fun r => ∃ a : ℕ, r+1=2^a
  let C := (T \ E) \ M
  have hc : C ⊆ T := fun _ hr => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr).1).1
  have hm : M ⊆ T := fun _ hr => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1
  have he : E ⊆ T := Finset.filter_subset _ _
  have child (r : ℕ) (hr : r ∈ C) : ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ r+1 ∧ 2*q ≤ r+1 := by
    obtain ⟨hr', hn⟩ := Finset.mem_sdiff.mp hr
    have notpow : ¬ (∃ a : ℕ, r+1=2^a) := fun h => hn (Finset.mem_filter.mpr ⟨hr',h⟩)
    obtain ⟨q,hq,dq,oq⟩ := (Nat.eq_two_pow_or_exists_odd_prime_and_dvd (r+1)).resolve_left notpow
    have modr : r % 3 ≠ 2 := fun h =>
      (Finset.mem_sdiff.mp hr').2 (Finset.mem_filter.mpr ⟨hc hr,h⟩)
    have qne : q ≠ 3 := by rintro rfl; omega
    have og := (pr r (hc hr)).1.odd_of_ne_two (by have := (pr r (hc hr)).2.1; omega)
    obtain ⟨b,ob⟩ := oq
    obtain ⟨a,oa⟩ := og
    have qgt := hq.two_le
    obtain ⟨m,em⟩ := dq
    have hm2 : 2 ≤ m := by
      by_contra! small
      rcases (show m=0 ∨ m=1 by omega) with h | h <;> simp [h] at em <;> omega
    refine ⟨q,hq,by omega,⟨m,em⟩,?_⟩
    rw [em]
    nlinarith
  have bound := leaf_product_bound T (fun r hr => ⟨(pr r hr).1,(pr r hr).2.1⟩) C hc
    (uniqueness_budget p k T (fun r hr => ⟨(pr r hr).1,(pr r hr).2.1⟩) eqn) child
  have partition : T \ C = M ∪ E := by
    ext r
    simp only [C, M, E, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union]
    tauto
  have disjoint : Disjoint M E := Finset.disjoint_left.mpr fun _ hr =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).2
  rw [partition, Finset.prod_union disjoint] at bound
  have mb := mersenne_leaf_bound M (fun r hr => pr r (hm hr))
    (fun _ hr => (Finset.mem_filter.mp hr).2)
  apply bound.trans
  apply mul_le_mul_of_nonneg_right mb
  apply Finset.prod_nonneg
  intro r hr
  have h := (pr r (he hr)).2.1
  have h' : (1:ℚ) < r := by exact_mod_cast (show 1 < r by omega)
  unfold leafWeight; positivity


private lemma exact_ratio (p k : ℕ) (T : Finset ℕ) (hp : 3*k ≤ p)
    (pos : ∀ r ∈ T, 0 < r)
    (eqn : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r)) :
    (9:ℚ)^k = (8:ℚ)^k * (((2:ℚ)^p+1)/(2:ℚ)^p) * ∏ r ∈ T, weight r := by
  have pow_eq : 8^k * 2^(p-3*k) = 2^p := calc
    8^k * 2^(p-3*k) = (2^3)^k * 2^(p-3*k) := by norm_num
    _ = 2^p := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have h : 9^k * 2^p * (∏ r ∈ T, r) = 8^k * ((2^p+1)*(∏ r ∈ T, (r+1))) := by
    rw [eqn, ← pow_eq]; ring
  have cast : (9:ℚ)^k * 2^p * (∏ r ∈ T, (r:ℚ)) =
      8^k * ((2^p+1)*(∏ r ∈ T, ((r:ℚ)+1))) := by
    have hc := congrArg (fun x : ℕ => (x:ℚ)) h
    push_cast at hc
    exact hc
  have nz : (∏ r ∈ T, (r:ℚ)) ≠ 0 :=
    (Finset.prod_pos (s := T) (f := fun r : ℕ => (r:ℚ)) fun r hr => Nat.cast_pos.mpr (pos r hr)).ne'
  simp only [weight, Nat.cast_add, Nat.cast_one, Finset.prod_div_distrib]
  field_simp
  linear_combination cast

/-- With 53 present, its three factors of 3 leave at most two other primes
congruent to 2 modulo 3. If 5 and 11 are absent those primes are at least 23,
and the product falls strictly short of the required ratio. -/
theorem fiftythree_forces_small (p k : ℕ) (T : Finset ℕ) (hp : 400 < p)
    (hk : 2 ≤ k) (hk' : k ≤ 3)
    (pr : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ≠ 7 ∧ r ≠ 17)
    (eqn : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r))
    (h53 : 53 ∈ T)
    (bud : (T.filter (fun r => r%3=2)).card + 3 ≤ 2*k) : 5 ∈ T ∨ 11 ∈ T := by
  classical
  by_contra! neg
  let E := T.filter fun r => r%3=2
  have e53 : 53 ∈ E := Finset.mem_filter.mpr ⟨h53, by decide⟩
  have small : ∀ r ∈ E.erase 53, 23 ≤ r := by
    intro r hr
    obtain ⟨_, em⟩ := Finset.mem_erase.mp hr
    obtain ⟨rt, rem⟩ := Finset.mem_filter.mp em
    obtain ⟨rp,gt,_,ne⟩ := pr r rt
    have nr5 : r ≠ 5 := fun e => neg.1 (e ▸ rt)
    have nr11 : r ≠ 11 := fun e => neg.2 (e ▸ rt)
    by_contra! h
    interval_cases r <;> norm_num at *
  have cardBd : (E.erase 53).card ≤ 2*k-4 := by
    rw [Finset.card_erase_of_mem e53]
    change E.card + 3 ≤ 2*k at bud
    omega
  have boundE : (∏ r ∈ E, leafWeight r) ≤ (27/26 : ℚ)*(12/11)^(2*k-4) := by
    rw [← Finset.mul_prod_erase E leafWeight e53]
    have eq : leafWeight 53 = 27/26 := by norm_num [leafWeight]
    rw [eq]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ ∏ _r ∈ E.erase 53, (12/11:ℚ) := by
        apply Finset.prod_le_prod
        · intro r hr
          have h : (23:ℚ) ≤ r := by exact_mod_cast small r hr
          exact div_nonneg (by positivity) (by linarith)
        · intro r hr
          have h : (23:ℚ) ≤ r := by exact_mod_cast small r hr
          rw [leafWeight, div_le_iff₀ (by linarith)]; linarith
      _ = (12/11:ℚ)^(E.erase 53).card := by rw [Finset.prod_const]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) cardBd
  have bound := support_bound p k T (fun r hr => ⟨(pr r hr).1,(pr r hr).2.1,(pr r hr).2.2.1⟩) eqn
  change (∏ r ∈ T, weight r) ≤ (8/7 : ℚ)*(∏ r ∈ E, leafWeight r) at bound
  have support := bound.trans (mul_le_mul_of_nonneg_left boundE (by norm_num))
  have power : (256:ℚ) ≤ 2^p :=
    (show (2:ℚ)^8 ≤ 2^p from pow_le_pow_right₀ (by decide) (by omega))
  have extra : ((2:ℚ)^p+1)/(2:ℚ)^p ≤ 257/256 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have impossible : (9:ℚ)^k ≤ 8^k*(257/256)*((8/7)*((27/26)*(12/11)^(2*k-4))) := calc
    _ = _ := exact_ratio p k T (by omega) (fun r hr => (pr r hr).1.pos) eqn
    _ ≤ _ := by
      gcongr
      exact Finset.prod_nonneg fun r _ => show 0 ≤ ((r+1:ℕ):ℚ)/(r:ℚ) by positivity
  interval_cases k <;> norm_num at impossible

end UnitarySupport

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R3_H3_R1.H3 := by
  intro p k hp hk hk' T pr eqn h53 bud
  exact UnitarySupport.fiftythree_forces_small p k T hp hk hk' pr eqn h53 bud
