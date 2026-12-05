import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10

/-! After cancellation of the forced prime block, a prime dividing one plus
another residual prime has a unique successor. Bounds on the number of
Mersenne primes and on chain length bound the entire residual support. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2

/-- Bound the number of Mersenne primes after the eight forced primes are removed. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (P : Finset ℕ), 5 ≤ a →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    (P.filter fun q => ordCompl[2] (q+1) = 1).card ≤ M

/-- Bound the length of a chain of residual primes in which each prime divides
one plus the next prime. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ (a : ℕ) (P : Finset ℕ), 5 ≤ a →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i ≤ n, f i ∈ P) →
      (∀ i < n, f i ∣ f (i+1) + 1) → n ≤ L

/-- A root has no residual prime dividing its successor integer. Every
non-Mersenne root spends at least one of the four threes or two copies of 139. -/
lemma roots_card {P : Finset ℕ} (hp : ∀ r ∈ P, r.Prime)
    (cap : (∏ q ∈ P, ordCompl[2] (q+1)) ∣ 1565001 * ∏ q ∈ P, q) :
    let R := P.filter fun q => ∀ r ∈ P, ¬ r ∣ q+1
    R.card ≤ (P.filter fun q => ordCompl[2] (q+1) = 1).card + 6 := by
  intro R
  let A := P.filter fun q => ordCompl[2] (q+1) = 1
  let B := fun p : ℕ => R.filter fun q => p ∣ ordCompl[2] (q+1)
  have root {q} (hq : q ∈ R) := (Finset.mem_filter.mp hq : q ∈ P ∧ ∀ r ∈ P, ¬r ∣ q+1)
  have charge (p : ℕ) (pp : p.Prime) : (B p).card ≤ (1565001 : ℕ).factorization p := by
    apply Core19181Capacity.charge_card cap (by decide) pp hp
    · exact fun q h => (root (Finset.mem_filter.mp h).1).1
    · exact fun q h => (root (Finset.mem_filter.mp h).1).2
    · exact fun q h => (Finset.mem_filter.mp h).2
  have cover : R ⊆ A ∪ B 3 ∪ B 139 := by
    intro q hq
    let d := ordCompl[2] (q+1)
    by_cases hd : d = 1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(root hq).1, hd⟩))
    have pr := Nat.minFac_prime hd
    have fd := Nat.minFac_dvd d
    have div := fd.trans (Core19181Capacity.root_dvd cap hp (root hq).1 (root hq).2)
    change d.minFac ∣ 3^4 * 139^2 at div
    rcases pr.dvd_mul.mp div with h | h
    · have eq := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow h)
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, eq ▸ fd⟩))
    · have eq := (Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 139)).mp (pr.dvd_of_dvd_pow h)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, eq ▸ fd⟩)
  have fac : (1565001 : ℕ).factorization = Finsupp.single 3 4 + Finsupp.single 139 2 := by
    change (3^4 * 139^2 : ℕ).factorization = _
    rw [Nat.factorization_mul (by decide) (by decide), Nat.prime_three.factorization_pow,
      (by norm_num : Nat.Prime 139).factorization_pow]
  have b3 := charge 3 Nat.prime_three
  have b139 := charge 139 (by norm_num)
  simp [fac] at b3 b139
  have c := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have c' := Finset.card_union_le A (B 3)
  change R.card ≤ A.card + 6
  omega

/-- Each prime can feed at most one successor. Choosing that successor
enumerates the support by a root and a distance along its chain. -/
lemma support_card {P : Finset ℕ} {L : ℕ} (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (unique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    (length_bound : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i ≤ n, f i ∈ P) →
      (∀ i < n, f i ∣ f (i+1) + 1) → n ≤ L) :
    P.card ≤ (P.filter fun q => ∀ r ∈ P, ¬r ∣ q+1).card * (L+1) := by
  classical
  let R := P.filter fun q => ∀ r ∈ P, ¬ r ∣ q+1
  let step := fun r : ℕ => if h : ∃ q ∈ P, r ∣ q+1 then h.choose else r
  have stays {r} (hr : r ∈ P) : step r ∈ P := by
    dsimp only [step]
    split_ifs with h
    · exact h.choose_spec.1
    · exact hr
  have step_eq {r q} (hr : r ∈ P) (hq : q ∈ P) (d : r ∣ q+1) : step r = q := by
    have h : ∃ p ∈ P, r ∣ p+1 := ⟨q,hq,d⟩
    exact (dif_pos h).trans (unique r hr _ h.choose_spec.1 q hq h.choose_spec.2 d)
  have reach (q : ℕ) (hq : q ∈ P) : ∃ r ∈ R, ∃ n : ℕ, step^[n] r = q ∧
      ∀ i < n, step^[i] r ∣ step^[i+1] r + 1 := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      by_cases root : ∀ r ∈ P, ¬r ∣ q+1
      · exact ⟨q, Finset.mem_filter.mpr ⟨hq,root⟩, 0, rfl, by simp⟩
      push Not at root
      obtain ⟨p, hP, d⟩ := root
      have lt : p < q := by
        obtain ⟨j,hj⟩ := (hp q hq).1.odd_of_ne_two (hp q hq).2
        have div : p ∣ 2*(j+1) := by
          convert d using 1
          omega
        have small := (hp p hP).1.dvd_mul.mp div
        have ne : ¬p ∣ 2 := fun u => (hp p hP).2 ((Nat.prime_dvd_prime_iff_eq (hp p hP).1 Nat.prime_two).mp u)
        have bound := Nat.le_of_dvd (Nat.succ_pos j) (small.resolve_left ne)
        have := (hp q hq).1.two_le
        omega
      obtain ⟨r,hr,n,last,edges⟩ := ih p lt hP
      have last' : step^[n+1] r = q := by rw [Function.iterate_succ_apply',last,step_eq hP hq d]
      refine ⟨r,hr,n+1,last',?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact edges i hi
      · simpa only [last,last'] using d
  let path := fun r : ℕ => (Finset.range (L+1)).image fun i => step^[i] r
  have cover : P ⊆ R.biUnion path := by
    intro q hq
    obtain ⟨r,hr,n,eq,edges⟩ := reach q hq
    have inside (i : ℕ) : step^[i] r ∈ P := by
      induction i with
      | zero => exact (Finset.mem_filter.mp hr).1
      | succ i ih => rw [Function.iterate_succ_apply']; exact stays ih
    have hn := length_bound n (fun i => step^[i] r) (fun i _ => inside i) edges
    exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (by omega),eq⟩⟩
  exact (Finset.card_le_card cover).trans (Finset.card_biUnion_le_card_mul R path (L+1)
    (fun r _ => Finset.card_image_le.trans (Finset.card_range _).le))

-- The bounded-cardinality product argument is from reduction Erdos1052.R4.
theorem pow_le_linear {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ j : ℕ, (1 + x) ^ j ≤ 1 + ((2 : ℚ) ^ j - 1) * x := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hc : (0 : ℚ) ≤ 2 ^ j - 1 := by
      have := one_le_pow₀ (M₀ := ℚ) (a := 2) (by norm_num) (n := j)
      linarith
    have hxx : x * x ≤ x := by nlinarith
    calc (1 + x) ^ (j + 1) = (1 + x) ^ j * (1 + x) := pow_succ _ _
      _ ≤ (1 + ((2 : ℚ) ^ j - 1) * x) * (1 + x) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + (2 ^ j) * x + (2 ^ j - 1) * (x * x) := by ring
      _ ≤ 1 + (2 ^ j) * x + (2 ^ j - 1) * x := by
          have := mul_le_mul_of_nonneg_left hxx hc
          linarith
      _ = 1 + ((2 : ℚ) ^ (j + 1) - 1) * x := by ring

theorem one_le_prod_aux (S : Finset ℕ) :
    1 ≤ ∏ q ∈ S, (1 + 1 / (q : ℚ)) := by
  have h := Finset.prod_le_prod (s := S) (f := fun _ : ℕ => (1 : ℚ))
    (g := fun q : ℕ => 1 + 1 / (q : ℚ)) (fun _ _ => zero_le_one) (fun q _ => by
      have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      linarith)
  simpa using h

-- Bound on the least element.
theorem min_le_bound {k : ℕ} {r : ℚ} {T : Finset ℕ} (hT : T ∈ {T : Finset ℕ | T.card ≤ (k + 1) ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + 1 / (q : ℚ)) = r}) {m : ℕ}
    (hm : m ∈ T) (hmin : ∀ q ∈ T, m ≤ q) :
    m ≤ ⌈(2 : ℚ) ^ (k + 1) / (r - 1)⌉₊ := by
  obtain ⟨hcard, hpos, hprod⟩ := hT
  have hm0 : 0 < m := hpos m hm
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm0
  have hx0 : (0 : ℚ) ≤ 1 / (m : ℚ) := by positivity
  have hx1 : 1 / (m : ℚ) ≤ 1 := by
    rw [div_le_one hmq]; exact_mod_cast hm0
  -- lower bound: r ≥ 1 + 1 / m
  have hlow : 1 + 1 / (m : ℚ) ≤ r := by
    rw [← hprod, ← Finset.mul_prod_erase T _ hm]
    have h1 := one_le_prod_aux (T.erase m)
    have h2 : (0 : ℚ) ≤ 1 + 1 / (m : ℚ) := by linarith
    nlinarith
  -- upper bound: r ≤ 1 + (2 ^ (k+1) - 1) / m
  have hup : r ≤ 1 + ((2 : ℚ) ^ (k + 1) - 1) * (1 / (m : ℚ)) := by
    have h1 : r ≤ (1 + 1 / (m : ℚ)) ^ T.card := by
      rw [← hprod, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun q hq => ?_) (fun q hq => ?_)
      · have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
        linarith
      · have hq0 : (0 : ℚ) < q := by exact_mod_cast hpos q hq
        have hmq' : (m : ℚ) ≤ q := by exact_mod_cast hmin q hq
        have : 1 / (q : ℚ) ≤ 1 / (m : ℚ) := one_div_le_one_div_of_le hmq hmq'
        linarith
    have h2 : (1 + 1 / (m : ℚ)) ^ T.card ≤ (1 + 1 / (m : ℚ)) ^ (k + 1) :=
      pow_le_pow_right₀ (by linarith) hcard
    exact h1.trans (h2.trans (pow_le_linear hx0 hx1 (k + 1)))
  have hm1 : (0 : ℚ) < 1 / (m : ℚ) := by positivity
  have hr : 0 < r - 1 := by linarith
  have key : (r - 1) * m ≤ (2 : ℚ) ^ (k + 1) := by
    have h3 : (r - 1) * m ≤ ((2 : ℚ) ^ (k + 1) - 1) * (1 / (m : ℚ)) * m :=
      mul_le_mul_of_nonneg_right (by linarith) hmq.le
    have h4 : ((2 : ℚ) ^ (k + 1) - 1) * (1 / (m : ℚ)) * m = (2 : ℚ) ^ (k + 1) - 1 := by
      field_simp
    linarith
  have hmle : (m : ℚ) ≤ (2 : ℚ) ^ (k + 1) / (r - 1) := by
    rw [le_div_iff₀ hr]; linarith
  have := hmle.trans (Nat.le_ceil _)
  exact_mod_cast this

theorem good_finite : ∀ (k : ℕ) (r : ℚ), {T : Finset ℕ | T.card ≤ k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + 1 / (q : ℚ)) = r}.Finite := by
  intro k
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    intro T hT
    exact Finset.card_eq_zero.mp (Nat.le_zero.mp hT.1)
  | succ k ih =>
    intro r
    set B := ⌈(2 : ℚ) ^ (k + 1) / (r - 1)⌉₊
    refine ((Set.finite_singleton (∅ : Finset ℕ)).union
      ((Finset.range (B + 1)).finite_toSet.biUnion fun m _ =>
        (ih (r / (1 + 1 / (m : ℚ)))).image (insert m))).subset ?_
    intro T hT
    rcases T.eq_empty_or_nonempty with hE | hne
    · exact Or.inl hE
    right
    set m := T.min' hne
    have hm : m ∈ T := T.min'_mem hne
    have hmin : ∀ q ∈ T, m ≤ q := fun q hq => T.min'_le q hq
    have hB := min_le_bound hT hm hmin
    obtain ⟨hcard, hpos, hprod⟩ := hT
    simp only [Set.mem_iUnion, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    refine ⟨m, by omega, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hm⟩
    · rw [Finset.card_erase_of_mem hm]; omega
    · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
    · have hmq : (0 : ℚ) < m := by exact_mod_cast hpos m hm
      have hf : (0 : ℚ) < 1 + 1 / (m : ℚ) := by positivity
      rw [eq_div_iff hf.ne', mul_comm]
      exact (Finset.mul_prod_erase T (fun q : ℕ => 1 + 1 / (q : ℚ)) hm).trans hprod

/-- Inserting the binary component turns the varying residual ratio into
the single rational number 1565001 / 1048576. -/
lemma insert_binary {a : ℕ} {P : Finset ℕ} (ha : 0 < a)
    (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q)) :
    (∏ q ∈ insert (2^a) P, (1+1/(q:ℚ))) = 1565001/1048576 := by
  have outside : 2^a ∉ P := by
    intro h
    exact (hp _ h).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp _ h).1).mp
      (dvd_pow_self 2 ha.ne')).symm
  rw [Finset.prod_insert outside, Core3139Seed.mass_add_inv (fun q h => (hp q h).1.pos),
    Core3139Seed.residual_mass_exact (fun q h => (hp q h).1.pos) E, Nat.cast_pow, Nat.cast_ofNat]
  have hx : (0:ℚ) < 2^a := by positivity
  field_simp
  ring

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10.H1 := by
  rintro ⟨M, mersenne⟩ ⟨L, chains⟩
  let K := (M+6)*(L+1)
  have finite := good_finite (K+1) (1565001/1048576)
  apply (finite.biUnion fun T _ => T.finite_toSet.image (fun n : ℕ => n.factorization 2)).subset
  rintro a ⟨_, low, S, _, _, primeS, balance⟩
  have pos : 0 < a := by omega
  obtain ⟨ps,ex,E⟩ := Core42255027.balance_of_test pos primeS balance
  have primeS' (p : ℕ) (h : p ∈ S) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 139 := by
    have avoid := ex p h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at avoid
    exact ⟨(ps p h).1,(ps p h).2,avoid⟩
  let P := S \ {5,19,23,137,151,547,4831,9661}
  obtain ⟨_,_,pr,en,eo,_⟩ := Core3139Seed.residual pos primeS' E
  have hp (q : ℕ) (h : q ∈ P) : q.Prime ∧ q ≠ 2 := ⟨(pr q h).1,(pr q h).2.1⟩
  have good (q : ℕ) (h : q ∈ P) :
      q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) := by
    obtain ⟨pp,h2,h3,h139,other⟩ := pr q h
    refine ⟨pp,?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at other ⊢
    tauto
  have cap : (∏ q ∈ P, ordCompl[2] (q+1)) ∣ 1565001 * ∏ q ∈ P, q :=
    eo ▸ dvd_mul_left _ _
  have unique := Sparse139.unique_consumers (R := P) (D := 1565001) (by
    intro q h
    refine ⟨(hp q h).1,(hp q h).2,?_⟩
    change ¬q ∣ 3^4 * 139^2
    intro d
    rcases (hp q h).1.dvd_mul.mp d with d | d
    · exact (pr q h).2.2.1 ((Nat.prime_dvd_prime_iff_eq (hp q h).1 Nat.prime_three).mp
        ((hp q h).1.dvd_of_dvd_pow d))
    · exact (pr q h).2.2.2.1 ((Nat.prime_dvd_prime_iff_eq (hp q h).1 (by norm_num : Nat.Prime 139)).mp
        ((hp q h).1.dvd_of_dvd_pow d))) cap
  have cr := (roots_card (fun q h => (hp q h).1) cap).trans
    (Nat.add_le_add_right (mersenne a P low good en) 6)
  have count : P.card ≤ K := (support_card hp unique (chains a P low good en)).trans
    (Nat.mul_le_mul_right _ cr)
  simp only [Set.mem_iUnion, Set.mem_image]
  refine ⟨insert (2^a) P, ⟨(Finset.card_insert_le _ _).trans (Nat.add_le_add_right count 1), ?_,
    insert_binary pos hp en⟩, 2^a, Finset.mem_insert_self _ _, ?_⟩
  · intro q h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Nat.two_pow_pos _
    · exact (hp q h).1.pos
  · simp [Nat.prime_two.factorization_pow]

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2
