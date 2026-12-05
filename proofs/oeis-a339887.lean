import OMAStatements.S_oeis_a339887

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_oeis_a339887

namespace A339887Proof

/-! ## Section 1: Prime indexing helpers -/

noncomputable def q0 (i : ℕ) : ℕ := Nat.nth Nat.Prime i

lemma q3 (i : ℕ) : (q0 i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

lemma q47 : StrictMono q0 :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma q22 {i j : ℕ} (h : q0 i = q0 j) : i = j :=
  q47.injective h

lemma q65 (i : ℕ) : (q0 i).primeCounting = i + 1 := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ, if_pos (q3 i)]
  rw [q0, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i]

lemma q7 {p : ℕ} (hp : p.Prime) : 1 ≤ p.primeCounting := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ, if_pos hp]
  omega

lemma q5 {p : ℕ} (hp : p.Prime) :
    q0 (p.primeCounting - 1) = p := by
  have hpc : p.primeCounting = Nat.count Nat.Prime p + 1 := by
    unfold Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_succ, if_pos hp]
  rw [hpc, Nat.add_sub_cancel]
  exact Nat.nth_count hp

lemma q48 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    p ≠ q * r := by
  intro h
  have hnp : ¬ (q * r).Prime := Nat.not_prime_mul hq.ne_one hr.ne_one
  exact hnp (h ▸ hp)

lemma q83 {i j a b : ℕ} (hij : i < j) (hab : a < b)
    (heq : q0 i * q0 j = q0 a * q0 b) : i = a ∧ j = b := by
  have hi : (q0 i).Prime := q3 i
  have ha : (q0 a).Prime := q3 a
  have hb : (q0 b).Prime := q3 b
  have hdvd : q0 i ∣ q0 a * q0 b := heq ▸ dvd_mul_right _ _
  have hia : i = a ∨ i = b := by
    rcases hi.dvd_mul.mp hdvd with h1 | h2
    · left; exact q22 ((Nat.prime_dvd_prime_iff_eq hi ha).mp h1)
    · right; exact q22 ((Nat.prime_dvd_prime_iff_eq hi hb).mp h2)
  have hdvd2 : q0 a ∣ q0 i * q0 j := heq.symm ▸ dvd_mul_right _ _
  have hai : a = i ∨ a = j := by
    rcases ha.dvd_mul.mp hdvd2 with h1 | h2
    · left; exact q22 ((Nat.prime_dvd_prime_iff_eq ha hi).mp h1)
    · right; exact q22 ((Nat.prime_dvd_prime_iff_eq ha (q3 j)).mp h2)
  have hia_eq : i = a := by omega
  subst hia_eq
  have hjb : q0 j = q0 b := Nat.eq_of_mul_eq_mul_left hi.pos heq
  exact ⟨rfl, q22 hjb⟩

lemma q60 (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) (i : ℕ) :
    (l.map Nat.primeCounting).count (i + 1) = l.count (q0 i) := by
  induction l with
  | nil => simp
  | cons p t ih =>
    have hp : p.Prime := hl p (by simp)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hl q (by simp [hq])
    simp only [List.map_cons, List.count_cons, ih ht]
    congr 1
    by_cases h : p = q0 i
    · subst h; simp [q65]
    · have hne : p.primeCounting ≠ i + 1 := by
        intro hpc
        apply h
        have := q5 hp
        rw [hpc, Nat.add_sub_cancel] at this
        exact this.symm
      simp [beq_iff_eq, h, hne]

lemma q61 (M : ℕ) (l : List ℕ)
    (hl : ∀ p ∈ l, p.Prime ∧ p.primeCounting ≤ M) :
    (∏ i : Fin M, (q0 i.val) ^ (l.count (q0 i.val))) = l.prod := by
  induction l with
  | nil => simp
  | cons p t ih =>
    have ⟨hp, hpm⟩ := hl p (by simp)
    have ht : ∀ q ∈ t, q.Prime ∧ q.primeCounting ≤ M := fun q hq => hl q (by simp [hq])
    have hp_pos : 1 ≤ p.primeCounting := q7 hp
    let k : Fin M := ⟨p.primeCounting - 1, by omega⟩
    have hk : q0 k.val = p := q5 hp
    have hcount : ∀ i : Fin M,
        (p :: t).count (q0 i.val) = t.count (q0 i.val) + if i = k then 1 else 0 := by
      intro i
      rw [List.count_cons]
      by_cases hik : i = k
      · subst hik; simp [hk]
      · have hne : p ≠ q0 i.val := by
          intro heq
          apply hik
          exact Fin.ext (q22 (heq.symm.trans hk.symm))
        simp [beq_iff_eq, hne, hik]
    calc
      (∏ i : Fin M, (q0 i.val) ^ ((p :: t).count (q0 i.val)))
          = ∏ i : Fin M, ((q0 i.val) ^ (t.count (q0 i.val)) *
              (q0 i.val) ^ (if i = k then 1 else 0)) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hcount i, pow_add]
      _ = (∏ i : Fin M, (q0 i.val) ^ (t.count (q0 i.val))) *
            (∏ i : Fin M, (q0 i.val) ^ (if i = k then 1 else 0)) :=
            Finset.prod_mul_distrib
      _ = t.prod * q0 k.val := by
            rw [ih ht]
            congr 1
            rw [Finset.prod_eq_single k]
            · simp
            · intro i _ hik; simp [hik]
            · intro hk_abs; exact absurd (Finset.mem_univ k) hk_abs
      _ = (p :: t).prod := by rw [hk, List.prod_cons, mul_comm]

lemma q42 (M : ℕ) (f : Fin M → ℕ) (k : Fin M) :
    (∏ i : Fin M, (q0 i.val) ^ (f i)).factorization (q0 k.val) = f k := by
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin M)), (q0 i.val) ^ (f i) ≠ 0 := by
    intro i _
    exact pow_ne_zero _ (q3 i.val).ne_zero
  rw [Nat.factorization_prod hne]
  simp only [Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single k]
  · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        (q3 k.val).factorization_self, mul_one]
  · intro i _ hik
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hne' : q0 i.val ≠ q0 k.val := fun h => hik (Fin.ext (q22 h))
    rw [Nat.Prime.factorization (q3 i.val), Finsupp.single_apply, if_neg hne', mul_zero]
  · intro hk_abs; exact absurd (Finset.mem_univ k) hk_abs

/-! ## Section 2: Bijection between factorizations and symmetric matrices -/

def q88 (M : ℕ) (c : Fin M → ℕ) (A : Fin M → Fin M → ℕ) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i, ∑ j : Fin M, A i j = c i)

noncomputable def q6 (M : ℕ) (A : Fin M → Fin M → ℕ) : Multiset ℕ :=
  (∑ i : Fin M, Multiset.replicate (A i i) (q0 i.val)) +
  (∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
    Multiset.replicate (A p.1 p.2) (q0 p.1.val * q0 p.2.val))

noncomputable def q10 (M : ℕ) (m : Multiset ℕ) (i j : Fin M) : ℕ :=
  if i = j then m.count (q0 i.val)
  else m.count (q0 i.val * q0 j.val)

lemma q51 (M : ℕ) (m : Multiset ℕ) (i j : Fin M) :
    q10 M m i j = q10 M m j i := by
  unfold q10
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', mul_comm]

lemma q34 (M : ℕ) (A : Fin M → Fin M → ℕ) (k : Fin M) :
    (q6 M A).count (q0 k.val) = A k k := by
  unfold q6
  rw [Multiset.count_add, Multiset.count_sum', Multiset.count_sum']
  have h1 : (∑ i : Fin M, (Multiset.replicate (A i i) (q0 i.val)).count (q0 k.val)) = A k k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      rw [Multiset.count_replicate]
      have hne : q0 i.val ≠ q0 k.val := fun h => hik (Fin.ext (q22 h))
      simp [hne]
    · intro hk_abs; exact absurd (Finset.mem_univ k) hk_abs
  have h2 : (∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
      (Multiset.replicate (A p.1 p.2) (q0 p.1.val * q0 p.2.val)).count (q0 k.val)) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Multiset.count_replicate]
    have hne : q0 p.1.val * q0 p.2.val ≠ q0 k.val :=
      (q48 (q3 k.val) (q3 p.1.val) (q3 p.2.val)).symm
    simp [hne]
  rw [h1, h2, add_zero]

lemma q23 (M : ℕ) (A : Fin M → Fin M → ℕ) {i j : Fin M} (hij : i < j) :
    (q6 M A).count (q0 i.val * q0 j.val) = A i j := by
  unfold q6
  rw [Multiset.count_add, Multiset.count_sum', Multiset.count_sum']
  have h1 : (∑ k : Fin M, (Multiset.replicate (A k k) (q0 k.val)).count
      (q0 i.val * q0 j.val)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Multiset.count_replicate]
    have hne : q0 k.val ≠ q0 i.val * q0 j.val :=
      q48 (q3 k.val) (q3 i.val) (q3 j.val)
    simp [hne]
  have h2 : (∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
      (Multiset.replicate (A p.1 p.2) (q0 p.1.val * q0 p.2.val)).count
        (q0 i.val * q0 j.val)) = A i j := by
    rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro p hp hne
      rw [Multiset.count_replicate]
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hmul_ne : q0 p.1.val * q0 p.2.val ≠ q0 i.val * q0 j.val := by
        intro heq
        have ⟨h1', h2'⟩ := q83 hp_lt hij heq
        apply hne
        exact Prod.ext (Fin.ext h1') (Fin.ext h2')
      simp [hmul_ne]
    · intro hmem
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩) hmem
  rw [h1, h2, zero_add]

lemma q49 (M : ℕ) (A : Fin M → Fin M → ℕ) (hsym : ∀ i j, A i j = A j i) :
    q10 M (q6 M A) = A := by
  funext i j
  unfold q10
  by_cases h : i = j
  · subst h; simp [q34]
  · simp only [if_neg h]
    rcases lt_or_gt_of_ne h with hij | hji
    · exact q23 M A hij
    · rw [mul_comm, q23 M A hji, hsym]

lemma q62 (M : ℕ) (A : Fin M → Fin M → ℕ) {x : ℕ}
    (hx : x ∈ q6 M A) :
    Nat.Prime x ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ x = p * q := by
  unfold q6 at hx
  rcases Multiset.mem_add.mp hx with h1 | h2
  · rw [Multiset.mem_sum] at h1
    rcases h1 with ⟨i, _, hi⟩
    rw [Multiset.mem_replicate] at hi
    left; exact hi.2 ▸ q3 i.val
  · rw [Multiset.mem_sum] at h2
    rcases h2 with ⟨p, hp, hxp⟩
    rw [Multiset.mem_replicate] at hxp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    right
    refine ⟨q0 p.1.val, q0 p.2.val, q3 _, q3 _, ?_, hxp.2⟩
    exact ne_of_lt (q47 hlt)

lemma q52 (M : ℕ) (A : Fin M → Fin M → ℕ) (hsym : ∀ i j, A i j = A j i) :
    (q6 M A).prod = ∏ i : Fin M, (q0 i.val) ^ (∑ j : Fin M, A i j) := by
  unfold q6
  rw [Multiset.prod_add, Multiset.prod_sum, Multiset.prod_sum]
  simp only [Multiset.prod_replicate]
  have hsplit :
      (∏ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
        (q0 p.1.val * q0 p.2.val) ^ (A p.1 p.2)) =
      (∏ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
        (q0 p.1.val) ^ (A p.1 p.2)) *
      (∏ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
        (q0 p.2.val) ^ (A p.1 p.2)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => mul_pow _ _ _
  have hpart1 :
      (∏ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
        (q0 p.1.val) ^ (A p.1 p.2)) =
      ∏ i : Fin M, (q0 i.val) ^ (∑ j ∈ Finset.univ.filter (fun j : Fin M => i < j), A i j) := by
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    dsimp only
    rw [Finset.prod_pow_eq_pow_sum]
  have hpart2 :
      (∏ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
        (q0 p.2.val) ^ (A p.1 p.2)) =
      ∏ i : Fin M, (q0 i.val) ^ (∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i), A i j) := by
    rw [Finset.prod_filter, Fintype.prod_prod_type_right]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    dsimp only
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => hsym j i
  rw [hsplit, hpart1, hpart2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_add]
  congr 1
  have htri : ∑ j : Fin M, A i j =
      (∑ j : Fin M, if j = i then A i j else 0) +
      ((∑ j : Fin M, if i < j then A i j else 0) +
       (∑ j : Fin M, if j < i then A i j else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy j i with hlt | heq | hgt
    · have h1 : ¬ (j = i) := ne_of_lt hlt
      have h2 : ¬ (i < j) := not_lt_of_gt hlt
      simp [hlt, h1, h2]
    · subst heq
      simp
    · have h1 : ¬ (j = i) := ne_of_gt hgt
      have h2 : ¬ (j < i) := not_lt_of_gt hgt
      simp [hgt, h1, h2]
  rw [htri, Finset.sum_ite_eq' Finset.univ i (fun j => A i j)]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_filter]

lemma q28 {n : ℕ} (hn : 1 ≤ n) {m : Multiset ℕ}
    (hvalid : ∀ x ∈ m, Nat.Prime x ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ x = p * q)
    (hprod : m.prod = n) :
    q6 n.primeCounting (q10 n.primeCounting m) = m := by
  set M := n.primeCounting
  ext x
  by_cases h1 : ∃ i : Fin M, x = q0 i.val
  · rcases h1 with ⟨i, rfl⟩
    rw [q34]
    simp [q10]
  · by_cases h2 : ∃ i j : Fin M, i < j ∧ x = q0 i.val * q0 j.val
    · rcases h2 with ⟨i, j, hij, rfl⟩
      rw [q23 M _ hij]
      have hne : i ≠ j := ne_of_lt hij
      simp [q10, hne]
    · have hleft : (q6 M (q10 M m)).count x = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        unfold q6 at hmem
        rcases Multiset.mem_add.mp hmem with ha | hb
        · rw [Multiset.mem_sum] at ha
          rcases ha with ⟨i, _, hi⟩
          rw [Multiset.mem_replicate] at hi
          exact h1 ⟨i, hi.2⟩
        · rw [Multiset.mem_sum] at hb
          rcases hb with ⟨p, hp, hxp⟩
          rw [Multiset.mem_replicate] at hxp
          exact h2 ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, hxp.2⟩
      have hright : m.count x = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        have hdvd : x ∣ n := hprod ▸ Multiset.dvd_prod hmem
        rcases hvalid x hmem with hxprime | ⟨p, q, hp, hq, hpq, hxeq⟩
        · have hle : x ≤ n := Nat.le_of_dvd (by omega) hdvd
          have hpc_le : x.primeCounting ≤ M := Nat.monotone_primeCounting hle
          have hpc_pos : 1 ≤ x.primeCounting := q7 hxprime
          exact h1 ⟨⟨x.primeCounting - 1, by omega⟩, (q5 hxprime).symm⟩
        · have hpdvd : p ∣ n := dvd_trans (hxeq ▸ dvd_mul_right p q) hdvd
          have hqdvd : q ∣ n := dvd_trans (hxeq ▸ dvd_mul_left q p) hdvd
          have hp_le : p.primeCounting ≤ M := Nat.monotone_primeCounting (Nat.le_of_dvd (by omega) hpdvd)
          have hq_le : q.primeCounting ≤ M := Nat.monotone_primeCounting (Nat.le_of_dvd (by omega) hqdvd)
          have hp_pos : 1 ≤ p.primeCounting := q7 hp
          have hq_pos : 1 ≤ q.primeCounting := q7 hq
          let i : Fin M := ⟨p.primeCounting - 1, by omega⟩
          let j : Fin M := ⟨q.primeCounting - 1, by omega⟩
          have hi : q0 i.val = p := q5 hp
          have hj : q0 j.val = q := q5 hq
          have hij_ne : i ≠ j := by
            intro heq; apply hpq; rw [← hi, ← hj, heq]
          rcases lt_or_gt_of_ne hij_ne with hij | hji
          · exact h2 ⟨i, j, hij, by rw [hi, hj, hxeq]⟩
          · exact h2 ⟨j, i, hji, by rw [hi, hj, hxeq, mul_comm]⟩
      rw [hleft, hright]

noncomputable def q31 (n : ℕ) (i : Fin n.primeCounting) : ℕ :=
  (↑(n.primeFactorsList.map Nat.primeCounting) : Multiset ℕ).count (i.val + 1)

lemma q20 {n : ℕ} (hn : 1 ≤ n) :
    (∏ i : Fin n.primeCounting, (q0 i.val) ^ (q31 n i)) = n := by
  have hl : ∀ p ∈ n.primeFactorsList, p.Prime ∧ p.primeCounting ≤ n.primeCounting := by
    intro p hp
    have hmem := (Nat.mem_primeFactorsList (by omega)).mp hp
    exact ⟨hmem.1, Nat.monotone_primeCounting (Nat.le_of_dvd (by omega) hmem.2)⟩
  have hpc : ∀ i : Fin n.primeCounting, q31 n i = n.primeFactorsList.count (q0 i.val) := by
    intro i
    unfold q31
    rw [Multiset.coe_count]
    exact q60 n.primeFactorsList (fun p hp => (hl p hp).1) i.val
  simp_rw [hpc]
  rw [q61 n.primeCounting n.primeFactorsList hl]
  exact Nat.prod_primeFactorsList (by omega)

noncomputable def q81 {n : ℕ} (hn : 1 ≤ n) :
    {m : Multiset ℕ //
      (∀ x ∈ m, Nat.Prime x ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ x = p * q) ∧ m.prod = n} ≃
    {A : Fin n.primeCounting → Fin n.primeCounting → ℕ //
      q88 n.primeCounting (q31 n) A} where
  toFun m := ⟨q10 n.primeCounting m.1, by
    refine ⟨q51 _ _, fun k => ?_⟩
    have hprod_eq : (∏ i : Fin n.primeCounting,
        (q0 i.val) ^ (∑ j : Fin n.primeCounting, q10 n.primeCounting m.1 i j)) =
        ∏ i : Fin n.primeCounting, (q0 i.val) ^ (q31 n i) := by
      rw [← q52 _ _ (q51 _ _),
          q28 hn m.2.1 m.2.2, m.2.2, q20 hn]
    have hfac := congrArg (fun x => x.factorization (q0 k.val)) hprod_eq
    simpa only [q42] using hfac⟩
  invFun A := ⟨q6 n.primeCounting A.1, by
    refine ⟨fun x hx => q62 _ _ hx, ?_⟩
    rw [q52 _ _ A.2.1]
    simp_rw [A.2.2]
    exact q20 hn⟩
  left_inv m := Subtype.ext (q28 hn m.2.1 m.2.2)
  right_inv A := Subtype.ext (q49 _ _ A.2.1)

/-! ## Section 3: Fomin growth diagram local rules and symmetric RSK bijection -/

def q1 (μ lam : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, lam r ≤ μ r ∧ μ (r + 1) ≤ lam r

def q12 (lam μ ν : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => max (μ 0) (ν 0) + a
  | r + 1 => max (μ (r + 1)) (ν (r + 1)) + min (μ r) (ν r) - lam r

def q25 (μ ν γ : ℕ → ℕ) : ℕ → ℕ :=
  fun r => min (μ r) (ν r) + max (μ (r + 1)) (ν (r + 1)) - γ (r + 1)

def q39 (μ ν γ : ℕ → ℕ) : ℕ :=
  γ 0 - max (μ 0) (ν 0)

lemma q76 (lam μ ν : ℕ → ℕ) (a : ℕ) :
    q12 lam μ ν a = q12 lam ν μ a := by
  funext r; cases r <;> simp [q12, max_comm, min_comm]

lemma q73 (μ ν γ : ℕ → ℕ) :
    q25 μ ν γ = q25 ν μ γ := by
  funext r; simp [q25, max_comm, min_comm]

lemma q86 (μ ν γ : ℕ → ℕ) :
    q39 μ ν γ = q39 ν μ γ := by
  simp [q39, max_comm]

lemma q21 {lam μ ν : ℕ → ℕ}
    (hμ : q1 μ lam) (hν : q1 ν lam) (a : ℕ) :
    q1 (q12 lam μ ν a) μ := by
  intro r
  constructor
  · cases r with
    | zero => simp [q12]; omega
    | succ r =>
      have h1 := (hμ r).1
      have h2 := (hν r).1
      simp only [q12]
      omega
  · have h1 := (hμ r).2
    have h2 := (hν r).2
    have h3 := (hμ r).1
    have h4 := (hν r).1
    simp only [q12]
    omega

lemma q35 {lam μ ν : ℕ → ℕ}
    (hμ : q1 μ lam) (hν : q1 ν lam) (a : ℕ) :
    q1 (q12 lam μ ν a) ν := by
  rw [q76]
  exact q21 hν hμ a

lemma q19 {μ ν γ : ℕ → ℕ}
    (hμ : q1 γ μ) (hν : q1 γ ν) :
    q1 μ (q25 μ ν γ) := by
  intro r
  have hμr := hμ r
  have hνr := hν r
  have hμs := hμ (r + 1)
  have hνs := hν (r + 1)
  simp only [q25]
  omega

lemma q32 {μ ν γ : ℕ → ℕ}
    (hμ : q1 γ μ) (hν : q1 γ ν) :
    q1 ν (q25 μ ν γ) := by
  rw [q73]
  exact q19 hν hμ

lemma q77 {lam μ ν : ℕ → ℕ}
    (hμ : q1 μ lam) (hν : q1 ν lam) (a : ℕ) :
    q25 μ ν (q12 lam μ ν a) = lam := by
  funext r
  have h1 := (hμ r).1
  have h2 := (hν r).1
  simp only [q25, q12]
  omega

lemma q78 (lam μ ν : ℕ → ℕ) (a : ℕ) :
    q39 μ ν (q12 lam μ ν a) = a := by
  simp [q39, q12]

lemma q82 {μ ν γ : ℕ → ℕ}
    (hμ : q1 γ μ) (hν : q1 γ ν) :
    q12 (q25 μ ν γ) μ ν (q39 μ ν γ) = γ := by
  funext r
  cases r with
  | zero =>
    have h1 := (hμ 0).1
    have h2 := (hν 0).1
    simp only [q12, q39]
    omega
  | succ r =>
    have h1 := (hμ r).2
    have h2 := (hν r).2
    have h3 := (hμ (r + 1)).1
    have h4 := (hν (r + 1)).1
    simp only [q12, q25]
    omega

lemma q71 {lam μ ν : ℕ → ℕ}
    (hμ : q1 μ lam) (hν : q1 ν lam) (a N : ℕ) :
    (∑ r ∈ Finset.range (N + 1), q12 lam μ ν a r) + (∑ r ∈ Finset.range N, lam r) =
      (∑ r ∈ Finset.range N, μ r) + (∑ r ∈ Finset.range N, ν r) + max (μ N) (ν N) + a := by
  induction N with
  | zero => simp [q12]
  | succ N ih =>
    rw [Finset.sum_range_succ (q12 lam μ ν a), Finset.sum_range_succ lam,
        Finset.sum_range_succ μ, Finset.sum_range_succ ν]
    have h1 := (hμ N).1
    have h2 := (hν N).1
    have hf : q12 lam μ ν a (N + 1) = max (μ (N + 1)) (ν (N + 1)) + min (μ N) (ν N) - lam N := rfl
    omega

lemma q72 {lam : ℕ → ℕ} (h : q1 (fun _ => 0) lam) :
    lam = fun _ => 0 := by
  funext r
  have h0 : lam r ≤ 0 := (h r).1
  omega

lemma q40 {μ lam : ℕ → ℕ} (h : q1 μ lam) {k : ℕ}
    (hlam : ∀ r, k ≤ r → lam r = 0) : ∀ r, k + 1 ≤ r → μ r = 0 := by
  intro r hr
  cases r with
  | zero => omega
  | succ r =>
    have := (h r).2
    have := hlam r (by omega)
    omega

lemma q74 {μ lam : ℕ → ℕ} (h : q1 μ lam) : Antitone μ := by
  refine antitone_nat_of_succ_le fun r => ?_
  have := h r
  omega

def q11 (A : ℕ → ℕ → ℕ) : ℕ → ℕ → (ℕ → ℕ)
  | 0, _ => fun _ => 0
  | _, 0 => fun _ => 0
  | i + 1, j + 1 => q12 (q11 A i j) (q11 A (i + 1) j) (q11 A i (j + 1)) (A i j)

@[simp] lemma fwdGrid_zero_left (A : ℕ → ℕ → ℕ) (j : ℕ) :
    q11 A 0 j = fun _ => 0 := by simp [q11]

@[simp] lemma fwdGrid_zero_right (A : ℕ → ℕ → ℕ) (i : ℕ) :
    q11 A i 0 = fun _ => 0 := by cases i <;> simp [q11]

@[simp] lemma fwdGrid_succ_succ (A : ℕ → ℕ → ℕ) (i j : ℕ) :
    q11 A (i + 1) (j + 1) =
      q12 (q11 A i j) (q11 A (i + 1) j) (q11 A i (j + 1)) (A i j) := by
  simp [q11]

lemma q90 {A : ℕ → ℕ → ℕ} (hsym : ∀ i j, A i j = A j i) (i j : ℕ) :
    q11 A i j = q11 A j i := by
  induction i generalizing j with
  | zero => simp
  | succ i ihi =>
    induction j with
    | zero => simp
    | succ j ihj =>
      simp only [fwdGrid_succ_succ]
      rw [ihi j, ihi (j + 1), ihj, hsym i j, q76]

lemma q14 (A : ℕ → ℕ → ℕ) (i j : ℕ) :
    q1 (q11 A (i + 1) j) (q11 A i j) ∧
    q1 (q11 A i (j + 1)) (q11 A i j) := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero =>
      constructor <;> (intro r; simp)
    | succ j ihj =>
      constructor
      · rw [fwdGrid_succ_succ]
        exact q35 ihj.1 ihj.2 (A 0 j)
      · intro r; simp
  | succ i ihi =>
    induction j with
    | zero =>
      constructor
      · intro r; simp
      · rw [fwdGrid_succ_succ]
        exact q21 (ihi 0).1 (ihi 0).2 (A i 0)
    | succ j ihj =>
      constructor
      · rw [fwdGrid_succ_succ]
        exact q35 ihj.1 ihj.2 (A (i + 1) j)
      · rw [fwdGrid_succ_succ]
        exact q21 (ihi (j + 1)).1 (ihi (j + 1)).2 (A i (j + 1))

lemma q33 (A : ℕ → ℕ → ℕ) (i j r : ℕ) (hr : i ≤ r) :
    q11 A i j r = 0 := by
  induction i generalizing r with
  | zero => simp
  | succ i ih =>
    exact q40 (q14 A i j).1 ih r hr

lemma q66 (A : ℕ → ℕ → ℕ) (M i j : ℕ) (hi : i < M) (hj : j ≤ M) :
    (∑ r ∈ Finset.range M, q11 A (i + 1) j r) =
      (∑ r ∈ Finset.range M, q11 A i j r) + (∑ k ∈ Finset.range j, A i k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := q71 (q14 A i j).1 (q14 A i j).2 (A i j) M
    have h0 : q11 A (i + 1) (j + 1) M = 0 := q33 A (i + 1) (j + 1) M (by omega)
    have h1 : q11 A (i + 1) j M = 0 := q33 A (i + 1) j M (by omega)
    have h2 : q11 A i (j + 1) M = 0 := q33 A i (j + 1) M (by omega)
    rw [Finset.sum_range_succ (q12 _ _ _ _)] at hstep
    simp only [← fwdGrid_succ_succ] at hstep
    rw [h0, h1, h2] at hstep
    have ih' := ih (by omega)
    rw [Finset.sum_range_succ]
    omega

def q4 (M : ℕ) (Q : ℕ → (ℕ → ℕ)) : ℕ → ℕ → (ℕ → ℕ)
  | 0, v => Q (M - v)
  | u + 1, 0 => Q (M - (u + 1))
  | u + 1, v + 1 => q25 (q4 M Q u (v + 1)) (q4 M Q (u + 1) v) (q4 M Q u v)

@[simp] lemma bwdGrid_edge_left (M : ℕ) (Q : ℕ → (ℕ → ℕ)) (v : ℕ) :
    q4 M Q 0 v = Q (M - v) := by simp [q4]

@[simp] lemma bwdGrid_edge_right (M : ℕ) (Q : ℕ → (ℕ → ℕ)) (u : ℕ) :
    q4 M Q u 0 = Q (M - u) := by cases u <;> simp [q4]

@[simp] lemma bwdGrid_succ_succ (M : ℕ) (Q : ℕ → (ℕ → ℕ)) (u v : ℕ) :
    q4 M Q (u + 1) (v + 1) =
      q25 (q4 M Q u (v + 1)) (q4 M Q (u + 1) v) (q4 M Q u v) := by
  simp [q4]

lemma q53 (M : ℕ) (Q : ℕ → (ℕ → ℕ)) (u v : ℕ) :
    q4 M Q u v = q4 M Q v u := by
  induction u generalizing v with
  | zero => simp
  | succ u ihu =>
    induction v with
    | zero => simp
    | succ v ihv =>
      simp only [bwdGrid_succ_succ]
      rw [ihu (v + 1), ihv, ihu v, q73]

lemma q41 (M : ℕ) (Q : ℕ → (ℕ → ℕ))
    (hQ : ∀ k < M, q1 (Q (k + 1)) (Q k)) (u v : ℕ) :
    (u < M → v ≤ M → q1 (q4 M Q u v) (q4 M Q (u + 1) v)) ∧
    (u ≤ M → v < M → q1 (q4 M Q u v) (q4 M Q u (v + 1))) := by
  induction u generalizing v with
  | zero =>
    induction v with
    | zero =>
      constructor
      · intro hu _; simp only [bwdGrid_edge_right, Nat.sub_zero]
        simpa [Nat.sub_add_cancel hu] using hQ (M - 1) (by omega)
      · intro _ hv; simp only [bwdGrid_edge_left, Nat.sub_zero]
        simpa [Nat.sub_add_cancel hv] using hQ (M - 1) (by omega)
    | succ v ihv =>
      constructor
      · intro hu hv
        rw [bwdGrid_succ_succ M Q 0 v]
        have h1 : q1 (q4 M Q 0 v) (q4 M Q 0 (v + 1)) := ihv.2 (by omega) (by omega)
        have h2 : q1 (q4 M Q 0 v) (q4 M Q 1 v) := ihv.1 hu (by omega)
        exact q19 h1 h2
      · intro _ hv
        simp only [bwdGrid_edge_left]
        have hsub : M - (v + 1) = M - (v + 2) + 1 := by omega
        rw [hsub]
        exact hQ (M - (v + 2)) (by omega)
  | succ u ihu =>
    induction v with
    | zero =>
      constructor
      · intro hu _
        simp only [bwdGrid_edge_right]
        have hsub : M - (u + 1) = M - (u + 2) + 1 := by omega
        rw [hsub]
        exact hQ (M - (u + 2)) (by omega)
      · intro hu hv
        rw [bwdGrid_succ_succ M Q u 0]
        have h1 := (ihu 0).1 (by omega) (by omega)
        have h2 := (ihu 0).2 (by omega) hv
        exact q32 h2 h1
    | succ v ihv =>
      constructor
      · intro hu hv
        rw [bwdGrid_succ_succ M Q (u + 1) v]
        have h2 : q1 (q4 M Q (u + 1) v) (q4 M Q (u + 1) (v + 1)) :=
          ihv.2 (by omega) (by omega)
        have h1' : q1 (q4 M Q (u + 1) v) (q4 M Q (u + 2) v) := ihv.1 hu (by omega)
        exact q19 h2 h1'
      · intro hu hv
        rw [bwdGrid_succ_succ M Q u (v + 1)]
        have h1 : q1 (q4 M Q u (v + 1)) (q4 M Q (u + 1) (v + 1)) :=
          (ihu (v + 1)).1 (by omega) (by omega)
        have h2' : q1 (q4 M Q u (v + 1)) (q4 M Q u (v + 2)) :=
          (ihu (v + 1)).2 (by omega) hv
        exact q32 h2' h1

lemma q50 (M : ℕ) (Q : ℕ → (ℕ → ℕ))
    (hQ0 : Q 0 = fun _ => 0) (hQ : ∀ k < M, q1 (Q (k + 1)) (Q k))
    (v : ℕ) (hv : v ≤ M) : q4 M Q M v = fun _ => 0 := by
  induction v with
  | zero => cases M <;> simp [hQ0]
  | succ v ih =>
    have hprev : q4 M Q M v = fun _ => 0 := ih (by omega)
    have hint : q1 (q4 M Q M v) (q4 M Q M (v + 1)) :=
      (q41 M Q hQ M v).2 le_rfl (by omega)
    rw [hprev] at hint
    exact q72 hint

lemma q79 (M : ℕ) (Q : ℕ → (ℕ → ℕ))
    (hQ0 : Q 0 = fun _ => 0) (hQ : ∀ k < M, q1 (Q (k + 1)) (Q k))
    (u : ℕ) (hu : u ≤ M) : q4 M Q u M = fun _ => 0 := by
  rw [q53]
  exact q50 M Q hQ0 hQ u hu

def q36 (M : ℕ) (c : Fin M → ℕ) (Q : Fin (M + 1) → (ℕ → ℕ)) : Prop :=
  Q 0 = (fun _ => 0) ∧
  (∀ k : Fin M, q1 (Q k.succ) (Q k.castSucc)) ∧
  (∀ k : Fin M, (∑ r ∈ Finset.range M, Q k.succ r) = (∑ r ∈ Finset.range M, Q k.castSucc r) + c k)

def extA (M : ℕ) (A : Fin M → Fin M → ℕ) (i j : ℕ) : ℕ :=
  if h : i < M ∧ j < M then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

def extQ (M : ℕ) (Q : Fin (M + 1) → (ℕ → ℕ)) (k : ℕ) : ℕ → ℕ :=
  if h : k ≤ M then Q ⟨k, Nat.lt_succ_of_le h⟩ else fun _ => 0

def q43 (M : ℕ) (A : Fin M → Fin M → ℕ) : Fin (M + 1) → (ℕ → ℕ) :=
  fun k => q11 (extA M A) k.val M

def q18 (M : ℕ) (Q : Fin (M + 1) → (ℕ → ℕ)) (i j : Fin M) : ℕ :=
  q39
    (q4 M (extQ M Q) (M - 1 - i.val) (M - j.val))
    (q4 M (extQ M Q) (M - i.val) (M - 1 - j.val))
    (q4 M (extQ M Q) (M - 1 - i.val) (M - 1 - j.val))

lemma q8 {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : q36 M c Q) : ∀ k < M, q1 (extQ M Q (k + 1)) (extQ M Q k) := by
  intro k hk
  have hk1 : k + 1 ≤ M := hk
  have hk0 : k ≤ M := by omega
  simp only [extQ, dif_pos hk1, dif_pos hk0]
  exact hQ.2.1 ⟨k, hk⟩

lemma q58 {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : q36 M c Q) : extQ M Q 0 = fun _ => 0 := by
  simp only [extQ, dif_pos (Nat.zero_le M)]
  exact hQ.1

lemma q29 {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : q36 M c Q) (i j : ℕ) (hi : i ≤ M) (hj : j ≤ M) :
    q11 (extA M (q18 M Q)) i j = q4 M (extQ M Q) (M - i) (M - j) := by
  induction i generalizing j with
  | zero =>
    simp only [fwdGrid_zero_left, Nat.sub_zero]
    exact (q50 M (extQ M Q) (q58 hQ) (q8 hQ) (M - j) (Nat.sub_le M j)).symm
  | succ i ihi =>
    induction j with
    | zero =>
      simp only [fwdGrid_zero_right, Nat.sub_zero]
      exact (q79 M (extQ M Q) (q58 hQ) (q8 hQ) (M - (i + 1)) (Nat.sub_le M _)).symm
    | succ j ihj =>
      rw [fwdGrid_succ_succ]
      rw [ihi j (by omega) (by omega), ihi (j + 1) (by omega) hj, ihj (by omega)]
      set u := M - 1 - i
      set v := M - 1 - j
      have hu1 : M - i = u + 1 := by omega
      have hv1 : M - j = v + 1 := by omega
      have hu0 : M - (i + 1) = u := by omega
      have hv0 : M - (j + 1) = v := by omega
      have hexta : extA M (q18 M Q) i j =
          q39 (q4 M (extQ M Q) u (v + 1)) (q4 M (extQ M Q) (u + 1) v)
            (q4 M (extQ M Q) u v) := by
        have hij : i < M ∧ j < M := ⟨by omega, by omega⟩
        simp only [extA, dif_pos hij, q18, hu1, hv1]
        rfl
      rw [hu1, hv1, hu0, hv0, hexta, bwdGrid_succ_succ]
      have h1 : q1 (q4 M (extQ M Q) u v) (q4 M (extQ M Q) u (v + 1)) :=
        (q41 M (extQ M Q) (q8 hQ) u v).2 (by omega) (by omega)
      have h2 : q1 (q4 M (extQ M Q) u v) (q4 M (extQ M Q) (u + 1) v) :=
        (q41 M (extQ M Q) (q8 hQ) u v).1 (by omega) (by omega)
      exact q82 h1 h2

lemma q30 {M : ℕ} {c : Fin M → ℕ} {A : Fin M → Fin M → ℕ}
    (hA : q88 M c A) (u v : ℕ) (hu : u ≤ M) (hv : v ≤ M) :
    q4 M (extQ M (q43 M A)) u v = q11 (extA M A) (M - u) (M - v) := by
  have hsym_ext : ∀ i j, extA M A i j = extA M A j i := by
    intro i j
    unfold extA
    by_cases h : i < M ∧ j < M
    · have h' : j < M ∧ i < M := ⟨h.2, h.1⟩
      simp only [dif_pos h, dif_pos h']
      exact hA.1 ⟨i, h.1⟩ ⟨j, h.2⟩
    · have h' : ¬ (j < M ∧ i < M) := fun ⟨hj, hi⟩ => h ⟨hi, hj⟩
      simp [h, h']
  induction u generalizing v with
  | zero =>
    simp only [bwdGrid_edge_left, Nat.sub_zero, extQ, dif_pos (Nat.sub_le M v), q43]
    exact q90 hsym_ext (M - v) M
  | succ u ihu =>
    induction v with
    | zero =>
      simp only [bwdGrid_edge_right, Nat.sub_zero, extQ, dif_pos (Nat.sub_le M (u + 1)), q43]
    | succ v ihv =>
      rw [bwdGrid_succ_succ]
      rw [ihu (v + 1) (by omega) hv, ihv (by omega), ihu v (by omega) (by omega)]
      set i := M - (u + 1)
      set j := M - (v + 1)
      have hi1 : M - u = i + 1 := by omega
      have hj1 : M - v = j + 1 := by omega
      rw [hi1, hj1, fwdGrid_succ_succ]
      exact q77 (q14 (extA M A) i j).1
        (q14 (extA M A) i j).2 (extA M A i j)

def q84 (M : ℕ) (c : Fin M → ℕ) :
    {A : Fin M → Fin M → ℕ // q88 M c A} ≃
    {Q : Fin (M + 1) → (ℕ → ℕ) // q36 M c Q} where
  toFun A := ⟨q43 M A.1, by
    refine ⟨?_, ?_, ?_⟩
    · simp [q43]
    · intro k
      exact (q14 (extA M A.1) k.val M).1
    · intro k
      have hrow := q66 (extA M A.1) M k.val M k.isLt le_rfl
      have hsum : (∑ j ∈ Finset.range M, extA M A.1 k.val j) = c k := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => extA M A.1 k.val j) M]
        have : ∀ j : Fin M, extA M A.1 k.val j.val = A.1 k j := fun j => by
          simp [extA, k.isLt, j.isLt]
        simp_rw [this]
        exact A.2.2 k
      simpa only [q43, Fin.val_succ, Fin.val_castSucc, hsum] using hrow⟩
  invFun Q := ⟨q18 M Q.1, by
    refine ⟨fun i j => ?_, fun k => ?_⟩
    · simp only [q18]
      rw [q53 M (extQ M Q.1) (M - 1 - i.val) (M - j.val),
          q53 M (extQ M Q.1) (M - i.val) (M - 1 - j.val),
          q53 M (extQ M Q.1) (M - 1 - i.val) (M - 1 - j.val),
          q86]
    · have hrow := q66 (extA M (q18 M Q.1)) M k.val M k.isLt le_rfl
      have h1 : q11 (extA M (q18 M Q.1)) (k.val + 1) M = Q.1 k.succ := by
        rw [q29 Q.2 (k.val + 1) M (by omega) le_rfl, Nat.sub_self,
            bwdGrid_edge_right, Nat.sub_sub_self (by omega)]
        simp only [extQ, dif_pos (show k.val + 1 ≤ M by omega)]
        rfl
      have h2 : q11 (extA M (q18 M Q.1)) k.val M = Q.1 k.castSucc := by
        rw [q29 Q.2 k.val M (by omega) le_rfl, Nat.sub_self,
            bwdGrid_edge_right, Nat.sub_sub_self (by omega)]
        simp only [extQ, dif_pos (show k.val ≤ M by omega)]
        rfl
      rw [h1, h2, Q.2.2.2 k] at hrow
      have hsum : (∑ j ∈ Finset.range M, extA M (q18 M Q.1) k.val j) =
          ∑ j : Fin M, q18 M Q.1 k j := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => extA M (q18 M Q.1) k.val j) M]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [extA, k.isLt, j.isLt]
      omega⟩
  left_inv A := by
    apply Subtype.ext
    funext i j
    simp only [q18]
    rw [q30 A.2 (M - 1 - i.val) (M - j.val) (by omega) (by omega),
        q30 A.2 (M - i.val) (M - 1 - j.val) (by omega) (by omega),
        q30 A.2 (M - 1 - i.val) (M - 1 - j.val) (by omega) (by omega)]
    have hi1 : M - (M - 1 - i.val) = i.val + 1 := by omega
    have hj1 : M - (M - 1 - j.val) = j.val + 1 := by omega
    have hi0 : M - (M - i.val) = i.val := by omega
    have hj0 : M - (M - j.val) = j.val := by omega
    rw [hi1, hj1, hi0, hj0, fwdGrid_succ_succ, q78]
    simp [extA, i.isLt, j.isLt]
  right_inv Q := by
    apply Subtype.ext
    funext k
    simp only [q43]
    rw [q29 Q.2 k.val M (Nat.le_of_lt_succ k.isLt) le_rfl, Nat.sub_self,
        bwdGrid_edge_right, Nat.sub_sub_self (Nat.le_of_lt_succ k.isLt)]
    simp only [extQ, dif_pos (Nat.le_of_lt_succ k.isLt)]

/-! ## Section 4: Bijection between interlacing chains and SSYTs -/

lemma q26 {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) {j k : ℕ} (hj : j < l.length) :
    l.getD j 0 ≤ k ↔ j < (l.filter (fun x => decide (x ≤ k))).length := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    by_cases hak : a ≤ k
    · simp only [List.filter_cons, decide_eq_true hak, ↓reduceIte, List.length_cons]
      cases j with
      | zero => simp [hak]
      | succ j =>
        simp only [List.getD_cons_succ, List.length_cons] at hj ⊢
        rw [ih hl.2 (by omega)]
        omega
    · have hnil : (a :: t).filter (fun x => decide (x ≤ k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hak
        · have := hl.1 x hxt
          omega
      rw [hnil]
      simp only [List.length_nil, Nat.not_lt_zero, iff_false]
      cases j with
      | zero => simpa using hak
      | succ j =>
        simp only [List.getD_cons_succ, List.length_cons] at hj ⊢
        have hmem : t.getD j 0 ∈ t := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          simp
        have := hl.1 _ hmem
        omega

lemma q67 {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·))
    (hc : ∀ x, l₁.count x = l₂.count x) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t₂ =>
      have := hc b
      simp at this
  | cons a t₁ ih =>
    cases l₂ with
    | nil =>
      have := hc a
      simp at this
    | cons b t₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have ha_mem : a ∈ b :: t₂ := by
        rw [← List.count_pos_iff, ← hc a]
        simp
      have hb_mem : b ∈ a :: t₁ := by
        rw [← List.count_pos_iff, hc b]
        simp
      have hba : b ≤ a := by
        rcases List.mem_cons.mp ha_mem with rfl | ht
        · exact le_rfl
        · exact h₂.1 a ht
      have hab : a ≤ b := by
        rcases List.mem_cons.mp hb_mem with rfl | ht
        · exact le_rfl
        · exact h₁.1 b ht
      have heq : a = b := le_antisymm hab hba
      subst heq
      congr 1
      apply ih h₁.2 h₂.2
      intro x
      have := hc x
      simp only [List.count_cons] at this
      omega

def q13 (q : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => q13 q m ++ List.replicate (q (m + 1) - q m) (m + 1)

lemma q85 {q : ℕ → ℕ} (hq0 : q 0 = 0) (m : ℕ)
    (hmono : ∀ k < m, q k ≤ q (k + 1)) :
    (q13 q m).length = q m := by
  induction m with
  | zero => simp [q13, hq0]
  | succ m ih =>
    simp only [q13, List.length_append, List.length_replicate]
    rw [ih (fun k hk => hmono k (by omega))]
    have := hmono m (Nat.lt_succ_self m)
    omega

lemma q46 {q : ℕ → ℕ} (m : ℕ) {x : ℕ} (hx : x ∈ q13 q m) :
    1 ≤ x ∧ x ≤ m := by
  induction m with
  | zero => simp [q13] at hx
  | succ m ih =>
    simp only [q13, List.mem_append, List.mem_replicate] at hx
    rcases hx with h1 | ⟨_, rfl⟩
    · have := ih h1; omega
    · omega

lemma q27 {q : ℕ → ℕ} (m : ℕ) :
    (q13 q m).Pairwise (· ≤ ·) := by
  induction m with
  | zero => simp [q13]
  | succ m ih =>
    simp only [q13, List.pairwise_append]
    refine ⟨ih, List.pairwise_replicate.mpr (Or.inr le_rfl), fun a ha b hb => ?_⟩
    have ha' := q46 m ha
    rw [List.mem_replicate] at hb
    omega

lemma q24 {q : ℕ → ℕ} (hq0 : q 0 = 0) (m : ℕ)
    (hmono : ∀ k < m, q k ≤ q (k + 1)) (k : ℕ) :
    ((q13 q m).filter (fun x => decide (x ≤ k))).length = q (min k m) := by
  induction m with
  | zero => simp [q13, hq0]
  | succ m ih =>
    simp only [q13, List.filter_append, List.length_append]
    rw [ih (fun j hj => hmono j (by omega))]
    by_cases hkm : m + 1 ≤ k
    · have hfilt : (List.replicate (q (m + 1) - q m) (m + 1)).filter (fun x => decide (x ≤ k)) =
          List.replicate (q (m + 1) - q m) (m + 1) := by
        rw [List.filter_eq_self]
        intro x hx
        rw [List.mem_replicate] at hx
        simp [hx.2, hkm]
      rw [hfilt, List.length_replicate, min_eq_right (by omega), min_eq_right hkm]
      have := hmono m (Nat.lt_succ_self m)
      omega
    · have hfilt : (List.replicate (q (m + 1) - q m) (m + 1)).filter (fun x => decide (x ≤ k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rw [List.mem_replicate] at hx
        simp [hx.2, hkm]
      rw [hfilt, List.length_nil, add_zero, min_eq_left (by omega), min_eq_left (by omega)]

lemma q68 {q : ℕ → ℕ} (m k : ℕ) :
    (q13 q m).count (k + 1) = if k < m then q (k + 1) - q k else 0 := by
  induction m with
  | zero => simp [q13]
  | succ m ih =>
    simp only [q13, List.count_append, List.count_replicate, ih]
    by_cases hkm : k = m
    · subst hkm; simp
    · by_cases hlt : k < m
      · have hlt' : k < m + 1 := by omega
        simp [hlt, hlt', Ne.symm hkm]
      · have hlt' : ¬ (k < m + 1) := by omega
        simp [hlt, hlt', Ne.symm hkm]

lemma q69 {S : Finset ℕ}
    (hdown : ∀ a b, b ∈ S → a < b → a ∈ S) (r : ℕ) :
    r < S.card ↔ r ∈ S := by
  have hEq : S = Finset.range S.card := by
    by_contra hne
    have hcard : S.card = (Finset.range S.card).card := by simp
    have hnot : ¬ (S ⊆ Finset.range S.card) := by
      intro hsub'
      exact hne (Finset.eq_of_subset_of_card_le hsub' (by simp))
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨x, hxS, hxnot⟩
    rw [Finset.mem_range] at hxnot
    have hrange_sub : Finset.range (x + 1) ⊆ S := by
      intro y hy
      rw [Finset.mem_range] at hy
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hy) with hlt | rfl
      · exact hdown y x hxS hlt
      · exact hxS
    have hle := Finset.card_le_card hrange_sub
    rw [Finset.card_range] at hle
    omega
  conv_rhs => rw [hEq, Finset.mem_range]

lemma q89 {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : q36 M c Q) (k : Fin (M + 1)) (r : ℕ) (hr : k.val ≤ r) : Q k r = 0 := by
  rcases k with ⟨k, hk⟩
  induction k generalizing r with
  | zero =>
    have := congrFun hQ.1 r
    exact this
  | succ k ih =>
    exact q40 (hQ.2.1 ⟨k, by omega⟩) (fun r' hr' => ih r' (by omega) hr') r hr

lemma chain_mono {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : q36 M c Q) (r : ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ M) :
    extQ M Q a r ≤ extQ M Q b r := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) ((q8 hQ b (by omega) r).1)

lemma q37 {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : q36 M c Q) : Antitone (Q (Fin.last M)) := by
  cases M with
  | zero =>
    have h0 : Q (Fin.last 0) = fun _ => 0 := hQ.1
    rw [h0]; exact antitone_const
  | succ M =>
    exact q74 (hQ.2.1 ⟨M, Nat.lt_succ_self M⟩)

def q15 (M : ℕ) (Q : Fin (M + 1) → (ℕ → ℕ)) (r : ℕ) : List ℕ :=
  q13 (fun k => extQ M Q k r) M

def q54 (M : ℕ) (Q : Fin (M + 1) → (ℕ → ℕ)) : ℕ :=
  ((Finset.range M).filter (fun r => 0 < Q (Fin.last M) r)).card

def q9 (M : ℕ) (Q : Fin (M + 1) → (ℕ → ℕ)) : List (List ℕ) :=
  (List.range (q54 M Q)).map (q15 M Q)

def q2 (M : ℕ) (T : List (List ℕ)) : Fin (M + 1) → (ℕ → ℕ) :=
  fun k r => ((T.getD r []).filter (fun x => decide (x ≤ k.val))).length

lemma q55 {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : q36 M c Q) (r : ℕ) :
    r < q54 M Q ↔ 0 < Q (Fin.last M) r := by
  set S := (Finset.range M).filter (fun r => 0 < Q (Fin.last M) r)
  have hdown : ∀ a b, b ∈ S → a < b → a ∈ S := by
    intro a b hb hab
    rw [Finset.mem_filter, Finset.mem_range] at hb ⊢
    refine ⟨by omega, lt_of_lt_of_le hb.2 (q37 hQ (le_of_lt hab))⟩
  have hiff := q69 hdown r
  change r < S.card ↔ 0 < Q (Fin.last M) r
  rw [hiff, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hpos
    refine ⟨?_, hpos⟩
    by_contra hge
    have hzero := q89 hQ (Fin.last M) r (by simp; omega)
    omega

lemma q16 {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : q36 M c Q) (r : ℕ) :
    (q15 M Q r).length = Q (Fin.last M) r := by
  unfold q15
  have h0 : extQ M Q 0 r = 0 := congrFun (q58 hQ) r
  have hm : ∀ k < M, extQ M Q k r ≤ extQ M Q (k + 1) r := fun k hk =>
    (q8 hQ k hk r).1
  rw [q85 h0 M hm]
  simp [extQ, Fin.last]

lemma q45 {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : q36 M c Q) (r : ℕ) :
    (q9 M Q).getD r [] = q15 M Q r := by
  unfold q9
  by_cases hr : r < q54 M Q
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hr])]
    simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    simp only [Option.getD_none]
    have hzero : Q (Fin.last M) r = 0 := by
      have := (q55 hQ r).not.mp hr
      omega
    have hlen : (q15 M Q r).length = 0 := by rw [q16 hQ r, hzero]
    exact (List.eq_nil_of_length_eq_zero hlen).symm

lemma q80 {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : q36 M c Q) : IsSSYT (q9 M Q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro row hrow
    simp only [q9, List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨r, hr, rfl⟩
    intro hnil
    have hlen := q16 hQ r
    rw [hnil, List.length_nil] at hlen
    have hpos := (q55 hQ r).mp hr
    omega
  · unfold q9
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro a b _ _ hab
    rw [q16 hQ a, q16 hQ b]
    exact q37 hQ (le_of_lt hab)
  · intro row hrow
    simp only [q9, List.mem_map] at hrow
    rcases hrow with ⟨r, _, rfl⟩
    exact q27 M
  · intro i j hi hj
    rw [q45 hQ (i + 1)] at hj ⊢
    rw [q45 hQ i]
    have h0_i : extQ M Q 0 i = 0 := congrFun (q58 hQ) i
    have h0_i1 : extQ M Q 0 (i + 1) = 0 := congrFun (q58 hQ) (i + 1)
    have hm_i : ∀ k < M, extQ M Q k i ≤ extQ M Q (k + 1) i := fun k hk => (q8 hQ k hk i).1
    have hm_i1 : ∀ k < M, extQ M Q k (i + 1) ≤ extQ M Q (k + 1) (i + 1) := fun k hk => (q8 hQ k hk (i + 1)).1
    set v := (q15 M Q (i + 1)).getD j 0
    have hv_mem : v ∈ q15 M Q (i + 1) := by
      change (q15 M Q (i + 1)).getD j 0 ∈ q15 M Q (i + 1)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      simp
    have hv_bounds : 1 ≤ v ∧ v ≤ M := q46 M hv_mem
    have hj_lt_v : j < extQ M Q v (i + 1) := by
      have h1 := (q26 (q27 M) hj).mp (le_refl v)
      rw [q24 h0_i1 M hm_i1 v] at h1
      rwa [min_eq_left hv_bounds.2] at h1
    have hint : extQ M Q v (i + 1) ≤ extQ M Q (v - 1) i := by
      have hv_eq : v = (v - 1) + 1 := by omega
      have h := (q8 hQ (v - 1) (by omega) i).2
      rwa [← hv_eq] at h
    have hj_lt_prev : j < extQ M Q (v - 1) i := lt_of_lt_of_le hj_lt_v hint
    have hj_i : j < (q15 M Q i).length := by
      rw [q16 hQ i]
      rw [q16 hQ (i + 1)] at hj
      exact lt_of_lt_of_le hj (q37 hQ (Nat.le_succ i))
    have hup_le : (q15 M Q i).getD j 0 ≤ v - 1 := by
      unfold q15
      rw [q26 (q27 M) hj_i,
          q24 h0_i M hm_i (v - 1), min_eq_left (by omega)]
      exact hj_lt_prev
    omega

lemma q63 {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : q36 M c Q) : q2 M (q9 M Q) = Q := by
  funext k r
  simp only [q2, q45 hQ r]
  have h0 : extQ M Q 0 r = 0 := congrFun (q58 hQ) r
  have hm : ∀ j < M, extQ M Q j r ≤ extQ M Q (j + 1) r := fun j hj => (q8 hQ j hj r).1
  rw [show ((q15 M Q r).filter (fun x => decide (x ≤ k.val))).length = extQ M Q (min k.val M) r from
    q24 h0 M hm k.val]
  have hk_le : k.val ≤ M := Nat.le_of_lt_succ k.isLt
  rw [min_eq_left hk_le]
  simp [extQ, hk_le]

lemma q56 (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]

lemma q17 (l : List ℕ) (k : ℕ) :
    (l.filter (fun x => decide (x ≤ k + 1))).length =
      (l.filter (fun x => decide (x ≤ k))).length + l.count (k + 1) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.count_cons]
    by_cases h1 : a ≤ k
    · have h2 : a ≤ k + 1 := by omega
      have h3 : ¬ (a = k + 1) := by omega
      simp [h1, h2, beq_iff_eq, h3, ih]; omega
    · by_cases h2 : a = k + 1
      · subst h2; simp [h1, ih]; omega
      · have h3 : ¬ (a ≤ k + 1) := by omega
        simp [h1, h3, beq_iff_eq, h2, ih]

lemma q57 (L : List (List ℕ)) (x : ℕ) :
    L.flatten.count x = (L.map (fun r => r.count x)).sum := by
  induction L with
  | nil => simp
  | cons r t ih => simp [List.count_append, ih]

lemma q75 {M : ℕ} {μ : Multiset ℕ}
    (hμ : ∀ x ∈ μ, 1 ≤ x ∧ x ≤ M)
    {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : q36 M (fun k => μ.count (k.val + 1)) Q) :
    (↑(q9 M Q).flatten : Multiset ℕ) = μ := by
  ext x
  rw [Multiset.coe_count, q57]
  have hsum_rows : ((q9 M Q).map (fun r => r.count x)).sum =
      ∑ r ∈ Finset.range M, (q15 M Q r).count x := by
    unfold q9
    rw [List.map_map]
    change ((List.range (q54 M Q)).map (fun r => (q15 M Q r).count x)).sum = _
    rw [q56]
    have hL_le : q54 M Q ≤ M := by
      unfold q54
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    rw [← Finset.sum_subset (Finset.range_mono hL_le)]
    intro r hr hnot
    rw [Finset.mem_range] at hr hnot
    have hzero : Q (Fin.last M) r = 0 := by
      have := (q55 hQ r).not.mp hnot
      omega
    have hnil : q15 M Q r = [] := List.eq_nil_of_length_eq_zero (by rw [q16 hQ r, hzero])
    simp [hnil]
  rw [hsum_rows]
  by_cases hx : 1 ≤ x ∧ x ≤ M
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < M ∧ x = k + 1 := ⟨x - 1, by omega, by omega⟩
    have hcnt : ∀ r, (q15 M Q r).count (k + 1) = Q ⟨k + 1, by omega⟩ r - Q ⟨k, by omega⟩ r := by
      intro r
      unfold q15
      rw [q68 M k, if_pos hk]
      simp [extQ, show k + 1 ≤ M by omega, show k ≤ M by omega]
    simp_rw [hcnt]
    have hle : ∀ r ∈ Finset.range M, Q ⟨k, by omega⟩ r ≤ Q ⟨k + 1, by omega⟩ r := fun r _ =>
      (hQ.2.1 ⟨k, hk⟩ r).1
    have hadd : (∑ r ∈ Finset.range M, (Q ⟨k + 1, by omega⟩ r - Q ⟨k, by omega⟩ r)) +
        (∑ r ∈ Finset.range M, Q ⟨k, by omega⟩ r) =
        ∑ r ∈ Finset.range M, Q ⟨k + 1, by omega⟩ r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => Nat.sub_add_cancel (hle r hr)
    have hsum_eq := hQ.2.2 ⟨k, hk⟩
    change (∑ r ∈ Finset.range M, Q ⟨k + 1, by omega⟩ r) =
      (∑ r ∈ Finset.range M, Q ⟨k, by omega⟩ r) + μ.count (k + 1) at hsum_eq
    omega
  · have hleft : (∑ r ∈ Finset.range M, (q15 M Q r).count x) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [List.count_eq_zero]
      intro hmem
      exact hx (q46 M hmem)
    have hright : μ.count x = 0 := by
      rw [Multiset.count_eq_zero]
      intro hmem
      exact hx (hμ x hmem)
    rw [hleft, hright]

lemma q59 {T : List (List ℕ)} (hT : IsSSYT T) {i j : ℕ} (hij : i ≤ j) :
    (T.getD j []).length ≤ (T.getD i []).length := by
  by_cases hj : j < T.length
  · have hi : i < T.length := lt_of_le_of_lt hij hj
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    simp only [Option.getD_some]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hT.2.1 i j hi hj hlt
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

lemma q44 {T : List (List ℕ)} (hT : IsSSYT T) (r : ℕ) :
    (T.getD r []).Pairwise (· ≤ ·) := by
  by_cases hr : r < T.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
    simp only [Option.getD_some]
    exact hT.2.2.1 _ (List.getElem_mem hr)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

lemma q38 {T : List (List ℕ)} {r x : ℕ} (hx : x ∈ T.getD r []) :
    x ∈ T.flatten := by
  by_cases hr : r < T.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr] at hx
    simp only [Option.getD_some] at hx
    exact List.mem_flatten.mpr ⟨T[r], List.getElem_mem hr, hx⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hx
    simp at hx

lemma q70 {M : ℕ} {μ : Multiset ℕ}
    (hμ : ∀ x ∈ μ, 1 ≤ x ∧ x ≤ M)
    {T : List (List ℕ)} (hT : IsSSYT T) (hflat : (↑T.flatten : Multiset ℕ) = μ) :
    q36 M (fun k => μ.count (k.val + 1)) (q2 M T) := by
  have hmem_bounds : ∀ r x, x ∈ T.getD r [] → 1 ≤ x ∧ x ≤ M := by
    intro r x hx
    have hf : x ∈ (↑T.flatten : Multiset ℕ) := Multiset.mem_coe.mpr (q38 hx)
    rw [hflat] at hf
    exact hμ x hf
  have hQ0 : q2 M T 0 = fun _ => 0 := by
    funext r
    simp only [q2, Fin.val_zero]
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx
    have := (hmem_bounds r x hx).1
    simp; omega
  have hInt : ∀ k : Fin M, q1 (q2 M T k.succ) (q2 M T k.castSucc) := by
    intro k r
    constructor
    · simp only [q2, Fin.val_succ, Fin.val_castSucc]
      rw [q17]
      omega
    · simp only [q2, Fin.val_succ, Fin.val_castSucc]
      by_contra hlt
      push Not at hlt
      set j := ((T.getD r []).filter (fun x => decide (x ≤ k.val))).length
      have hj_lt : j < ((T.getD (r + 1) []).filter (fun x => decide (x ≤ k.val + 1))).length := hlt
      have hj_len1 : j < (T.getD (r + 1) []).length :=
        lt_of_lt_of_le hj_lt (List.length_filter_le _ _)
      have hr1 : r + 1 < T.length := by
        by_contra hge
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hj_len1
        simp at hj_len1
      have hj_len0 : j < (T.getD r []).length :=
        lt_of_lt_of_le hj_len1 (q59 hT (Nat.le_succ r))
      have hdown : (T.getD (r + 1) []).getD j 0 ≤ k.val + 1 :=
        (q26 (q44 hT (r + 1)) hj_len1).mpr hj_lt
      have hcol := hT.2.2.2 r j hr1 hj_len1
      have hup : (T.getD r []).getD j 0 ≤ k.val := by omega
      have hcontra := (q26 (q44 hT r) hj_len0).mp hup
      exact lt_irrefl j hcontra
  have hTlen : T.length ≤ M := by
    by_contra hgt
    have hM_lt : M < T.length := by omega
    have hne : T.getD M [] ≠ [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hM_lt]
      simp only [Option.getD_some]
      exact hT.1 _ (List.getElem_mem hM_lt)
    have hfilt_eq : (T.getD M []).filter (fun x => decide (x ≤ M)) = T.getD M [] := by
      rw [List.filter_eq_self]
      intro x hx
      simp [(hmem_bounds M x hx).2]
    have hpos : 0 < q2 M T (Fin.last M) M := by
      simp only [q2, Fin.val_last, hfilt_eq]
      exact List.length_pos_of_ne_nil hne
    have hzero : q2 M T (Fin.last M) M = 0 := by
      have hsup : ∀ (k : ℕ) (hk : k ≤ M) (r : ℕ), k ≤ r → q2 M T ⟨k, Nat.lt_succ_of_le hk⟩ r = 0 := by
        intro k
        induction k with
        | zero => intro _ r _; exact congrFun hQ0 r
        | succ k ih =>
          intro hk r hr
          exact q40 (hInt ⟨k, by omega⟩) (fun r' hr' => ih (by omega) r' hr') r hr
      exact hsup M le_rfl M le_rfl
    omega
  refine ⟨hQ0, hInt, fun k => ?_⟩
  have hrow_diff : ∀ r, q2 M T k.succ r = q2 M T k.castSucc r + (T.getD r []).count (k.val + 1) := by
    intro r
    simp only [q2, Fin.val_succ, Fin.val_castSucc]
    exact q17 _ _
  simp_rw [hrow_diff, Finset.sum_add_distrib]
  congr 1
  have hflat_cnt : μ.count (k.val + 1) = (T.map (fun r => r.count (k.val + 1))).sum := by
    rw [← hflat, Multiset.coe_count, q57]
  rw [hflat_cnt]
  have hmap_sum : (T.map (fun r => r.count (k.val + 1))).sum =
      ∑ r ∈ Finset.range T.length, (T.getD r []).count (k.val + 1) := by
    rw [← q56]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi1)]
      simp
  rw [hmap_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono hTlen) fun r _ hr => ?_
  rw [Finset.mem_range] at hr
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  simp

lemma q64 {M : ℕ} {μ : Multiset ℕ}
    (hμ : ∀ x ∈ μ, 1 ≤ x ∧ x ≤ M)
    {T : List (List ℕ)} (hT : IsSSYT T) (hflat : (↑T.flatten : Multiset ℕ) = μ) :
    q9 M (q2 M T) = T := by
  have hchain := q70 hμ hT hflat
  have hmem_bounds : ∀ r x, x ∈ T.getD r [] → 1 ≤ x ∧ x ≤ M := by
    intro r x hx
    have hf : x ∈ (↑T.flatten : Multiset ℕ) := Multiset.mem_coe.mpr (q38 hx)
    rw [hflat] at hf
    exact hμ x hf
  have hlast : ∀ r, q2 M T (Fin.last M) r = (T.getD r []).length := by
    intro r
    simp only [q2, Fin.val_last]
    have hfilt : (T.getD r []).filter (fun x => decide (x ≤ M)) = T.getD r [] := by
      rw [List.filter_eq_self]
      intro x hx
      simp [(hmem_bounds r x hx).2]
    rw [hfilt]
  have hlen : q54 M (q2 M T) = T.length := by
    have hiff : ∀ r, r < q54 M (q2 M T) ↔ r < T.length := by
      intro r
      rw [q55 hchain r, hlast r]
      constructor
      · intro hpos
        by_contra hge
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hpos
        simp at hpos
      · intro hr
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
        simp only [Option.getD_some]
        exact List.length_pos_of_ne_nil (hT.1 _ (List.getElem_mem hr))
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact (lt_irrefl _ ((hiff _).mpr h1))
    · exact (lt_irrefl _ ((hiff _).mp h2))
  apply List.ext_getElem
  · simp [q9, hlen]
  · intro r hr1 hr2
    have hrow_eq : (q9 M (q2 M T))[r] = q15 M (q2 M T) r := by
      simp [q9]
    rw [hrow_eq]
    have hgetD : T[r] = T.getD r [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr2]; simp
    rw [hgetD]
    apply q67 (q27 M) (q44 hT r)
    intro x
    by_cases hx : 1 ≤ x ∧ x ≤ M
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < M ∧ x = k + 1 := ⟨x - 1, by omega, by omega⟩
      rw [q68 M k, if_pos hk]
      simp only [extQ, dif_pos (show k + 1 ≤ M by omega), dif_pos (show k ≤ M by omega)]
      have hdiff : q2 M T ⟨k + 1, by omega⟩ r =
          q2 M T ⟨k, by omega⟩ r + (T.getD r []).count (k + 1) := by
        simp only [q2]
        exact q17 _ _
      omega
    · have hl : (q13 (fun k => extQ M (q2 M T) k r) M).count x = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        exact hx (q46 M hmem)
      have hr' : (T.getD r []).count x = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        exact hx (hmem_bounds r x hmem)
      rw [hl, hr']

def q87 {M : ℕ} {μ : Multiset ℕ} (hμ : ∀ x ∈ μ, 1 ≤ x ∧ x ≤ M) :
    {Q : Fin (M + 1) → (ℕ → ℕ) // q36 M (fun k => μ.count (k.val + 1)) Q} ≃
    {T : List (List ℕ) // IsSSYT T ∧ (↑T.flatten : Multiset ℕ) = μ} where
  toFun Q := ⟨q9 M Q.1, q80 Q.2, q75 hμ Q.2⟩
  invFun T := ⟨q2 M T.1, q70 hμ T.2.1 T.2.2⟩
  left_inv Q := Subtype.ext (q63 Q.2)
  right_inv T := Subtype.ext (q64 hμ T.2.1 T.2.2)

/-! ## Section 5: Main theorem -/

lemma main_proof : ∀ n : ℕ, 1 ≤ n → a339887 n = a323437 n := by
  intro n hn
  unfold a339887 a323437
  rw [Set.ncard_def, Set.ncard_def]
  have hμ : ∀ x ∈ (↑(n.primeFactorsList.map Nat.primeCounting) : Multiset ℕ),
      1 ≤ x ∧ x ≤ n.primeCounting := by
    intro x hx
    rw [Multiset.mem_coe, List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    have hmem := (Nat.mem_primeFactorsList (by omega)).mp hp
    exact ⟨q7 hmem.1,
           Nat.monotone_primeCounting (Nat.le_of_dvd (by omega) hmem.2)⟩
  have e1 := q81 hn
  have e2 := q84 n.primeCounting (q31 n)
  have e3 := q87 hμ
  exact Nat.card_congr (e1.trans (e2.trans e3))

end A339887Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a339887.main :=
  A339887Proof.main_proof
