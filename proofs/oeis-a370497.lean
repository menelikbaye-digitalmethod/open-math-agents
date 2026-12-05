import OMAStatements.S_oeis_a370497

/-!
Every composite integer > 1 appears via the three-Bertrand-interval argument
from OEIS A370496 once we verify that large primes cannot occur past the
omitted composite threshold (since Omega p = 1 != Omega m). Once all
composites > 1 appear, any prime p0 appears as well by evaluating at a large
prime power r^e with r != p0 and e = 1 (mod p0).
-/

namespace OMA.A370497Proof

open OMA.S_oeis_a370497

private theorem sum_le_prod (l : List ℕ) (h : ∀ p ∈ l, 2 ≤ p) :
    l.sum ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := h p (by simp)
    have hl : ∀ q ∈ l, 2 ≤ q := fun q hq => h q (List.mem_cons_of_mem _ hq)
    cases l with
    | nil => simp
    | cons q t =>
      have hq := hl q (by simp)
      simp only [List.sum_cons, List.prod_cons] at *
      exact (Nat.add_le_mul hp (by omega)).trans (Nat.mul_le_mul_left _ (ih hl))

private theorem sopfr_le {x : ℕ} (hx : 0 < x) : sopfr x ≤ x := by
  unfold sopfr
  simpa only [Nat.prod_primeFactorsList hx.ne'] using
    sum_le_prod x.primeFactorsList (fun _ hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)

private theorem sopfr_pos {x : ℕ} (hx : 1 < x) : 0 < sopfr x := by
  have hn : x.primeFactorsList ≠ [] := fun he => by
    rcases (Nat.primeFactorsList_eq_nil x).mp he with he | he <;> omega
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hn
  exact List.sum_pos_iff_exists_pos_nat.mpr ⟨p, hp, (Nat.prime_of_mem_primeFactorsList hp).pos⟩

private theorem sopfr_prime {p : ℕ} (hp : p.Prime) : sopfr p = p := by
  simp [sopfr, Nat.primeFactorsList_prime hp]

private theorem sopfr_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sopfr (p ^ e) = e * p := by
  simp [sopfr, hp.primeFactorsList_pow, smul_eq_mul]

private theorem Omega_prime {p : ℕ} (hp : p.Prime) : Omega p = 1 := by
  simp [Omega, Nat.primeFactorsList_prime hp]

private theorem Omega_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Omega (p ^ e) = e := by
  simp [Omega, hp.primeFactorsList_pow]

private theorem prime_of_Omega_eq_one {m : ℕ} (hm : 1 < m) (hO : Omega m = 1) : m.Prime := by
  have hlen : m.primeFactorsList.length = 1 := hO
  obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp hlen
  have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList (hq ▸ List.mem_singleton.mpr rfl)
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList (by omega)
  rw [hq, List.prod_singleton] at hprod
  exact hprod ▸ hqp

private def eligible (L : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ L ∧ m.Coprime (L.headD 0) ∧
    (sopfr m).Coprime (sopfr (L.headD 0)) ∧ Omega m ≠ Omega (L.headD 0)

private theorem next_ok (L : List ℕ) (h : 1 < L.headD 0) : eligible L (next L) := by
  let x := L.headD 0
  obtain ⟨p, hb, hp⟩ := Nat.exists_infinite_primes (L.sum + x + Omega x + 2)
  have hxp : x < p := by omega
  have hs : sopfr x ≤ x := sopfr_le (by omega)
  have hp_le : p ≤ p ^ p := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hp.pos
  have hcop_px : p.Coprime x := Nat.coprime_of_lt_prime (by omega) hxp hp
  have hcop_ps : p.Coprime (sopfr x) :=
    Nat.coprime_of_lt_prime (sopfr_pos h).ne' (hs.trans_lt hxp) hp
  apply Nat.sInf_mem (s := {m | eligible L m})
  refine ⟨p ^ p, pow_pos hp.pos p, ?_, hcop_px.pow_left p, ?_, ?_⟩
  · intro hm
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) (p ^ p) hm
    omega
  · rw [sopfr_prime_pow hp]
    exact hcop_ps.mul_left hcop_ps
  · rw [Omega_prime_pow hp]
    change p ≠ Omega x
    omega

private theorem next_le {L : List ℕ} {m : ℕ} (h : eligible L m) : next L ≤ m :=
  Nat.sInf_le (s := {m | eligible L m}) h

private noncomputable def f (n : ℕ) : ℕ := (terms n).headD 0

private theorem f_zero : f 0 = 2 := rfl

private theorem f_succ (n : ℕ) : f (n + 1) = next (terms n) := rfl

private theorem terms_succ (n : ℕ) : terms (n + 1) = f (n + 1) :: terms n := rfl

private theorem one_mem (n : ℕ) : 1 ∈ terms n := by
  induction n with
  | zero => simp [terms]
  | succ n ih => exact List.mem_cons_of_mem _ ih

private theorem f_gt_one (n : ℕ) : 1 < f n := by
  induction n with
  | zero => rw [f_zero]; decide
  | succ n ih =>
    have h := next_ok (terms n) ih
    rw [f_succ]
    have hn : next (terms n) ≠ 1 := fun he => h.2.1 (he ▸ one_mem n)
    have := h.1
    omega

private theorem mem_terms (n m : ℕ) :
    m ∈ terms n ↔ m = 1 ∨ ∃ i ≤ n, f i = m := by
  induction n with
  | zero => simp [terms, f_zero, eq_comm, or_comm]
  | succ n ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨i, hi, he⟩)
      · exact Or.inr ⟨n + 1, le_rfl, h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, he⟩
    · rintro (h | ⟨i, hi, he⟩)
      · exact Or.inr (Or.inl h)
      · by_cases ht : i ≤ n
        · exact Or.inr (Or.inr ⟨i, ht, he⟩)
        · have : i = n + 1 := by omega
          exact Or.inl (this ▸ he).symm

private theorem f_inj : Function.Injective f := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij he
  cases j with
  | zero => omega
  | succ j =>
    have hn := (next_ok (terms j) (f_gt_one j)).2.1
    apply hn
    rw [← f_succ, ← he]
    exact (mem_terms j _).mpr (Or.inr ⟨i, by omega, rfl⟩)

private theorem terms_length (n : ℕ) : (terms n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms_succ, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem reverse_first (k : ℕ) : (terms k).reverse.getD 0 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms_succ, List.reverse_cons, List.getD_append, ih]
    simp [terms_length]

private theorem reverse_get {i k : ℕ} (h : i ≤ k) :
    (terms k).reverse.getD (i + 1) 0 = f i := by
  induction k with
  | zero =>
    have he : i = 0 := by omega
    subst i
    rfl
  | succ k ih =>
    rw [terms_succ, List.reverse_cons]
    by_cases hi : i ≤ k
    · rw [List.getD_append _ _ _ _ (by simp [terms_length]; omega), ih hi]
    · have he : i = k + 1 := by omega
      subst i
      rw [List.getD_append_right _ _ _ _ (by simp [terms_length])]
      rw [List.length_reverse, terms_length, show k + 1 + 1 = k + 2 by omega, Nat.sub_self]
      rfl

private theorem a_one : a 1 = 1 := by
  simpa [a] using reverse_first 1

private theorem a_add_two (i : ℕ) : a (i + 2) = f i := by
  unfold a
  rw [show i + 2 - 1 = i + 1 by omega]
  exact reverse_get (by omega)

private theorem eventually_large (B : ℕ) : ∃ N, ∀ n ≥ N, B ≤ f n := by
  have hf : ({n : ℕ | f n < B}).Finite := (Set.finite_lt_nat B).preimage f_inj.injOn
  obtain ⟨N, hN⟩ := hf.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra! hlt
  have := hN hlt
  omega

private theorem exists_ascent (N : ℕ) : ∃ n ≥ N, f n < f (n + 1) := by
  by_contra! h
  have hbound : ∀ n ≥ N, f n ≤ f N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (h n hn).trans ih
  obtain ⟨K, hK⟩ := eventually_large (f N + 1)
  have := hK (max N K) (le_max_right ..)
  have := hbound (max N K) (le_max_left ..)
  omega

private theorem prime_dvd_of_skipped {n p : ℕ} (hp : p.Prime) (hu : p ∉ terms n)
    (hOm : Omega (f n) ≠ 1) (hlt : p < f (n + 1)) : p ∣ f n * sopfr (f n) := by
  by_contra hd
  have hx : ¬ p ∣ f n := fun h => hd (dvd_mul_of_dvd_left h _)
  have hs : ¬ p ∣ sopfr (f n) := fun h => hd (dvd_mul_of_dvd_right h _)
  have he : eligible (terms n) p := by
    refine ⟨hp.pos, hu, hp.coprime_iff_not_dvd.mpr hx, ?_, ?_⟩
    · rw [sopfr_prime hp]
      exact hp.coprime_iff_not_dvd.mpr hs
    · rw [Omega_prime hp]
      exact hOm.symm
  exact (not_le_of_gt hlt) ((f_succ n).trans_le (next_le he))

private theorem f_hits_composite {m : ℕ} (hm : 1 < m) (hnp : ¬ m.Prime) : ∃ n, f n = m := by
  by_contra! hmiss
  have hOm : Omega m ≠ 1 := fun h => hnp (prime_of_Omega_eq_one hm h)
  obtain ⟨N, hN⟩ := eventually_large (m + 1)
  let B := (terms N).sum + m
  have unused : ∀ p, p.Prime → B < p → ∀ n, p ∉ terms n := by
    intro p hp hb n hmem
    have hmp : m < p := by dsimp [B] at hb; omega
    have hsmall : ¬ p ∈ terms N := by
      intro h
      have := List.single_le_sum (fun _ _ => Nat.zero_le _) p h
      dsimp [B] at hb
      omega
    rcases (mem_terms n p).mp hmem with h | ⟨i, _, hi⟩
    · exact hp.ne_one h
    have hNi : N < i := by
      by_contra! hh
      exact hsmall ((mem_terms N p).mpr (Or.inr ⟨i, hh, hi⟩))
    have hnot : m ∉ terms i := by
      rintro h
      rcases (mem_terms i m).mp h with h | ⟨j, _, hj⟩
      · omega
      · exact hmiss j hj
    have hc : eligible (terms i) m := by
      change 0 < m ∧ m ∉ terms i ∧ m.Coprime (f i) ∧
        (sopfr m).Coprime (sopfr (f i)) ∧ Omega m ≠ Omega (f i)
      rw [hi, sopfr_prime hp, Omega_prime hp]
      exact ⟨by omega, hnot, (Nat.coprime_of_lt_prime (by omega) hmp hp).symm,
        (Nat.coprime_of_lt_prime (sopfr_pos hm).ne' ((sopfr_le (by omega)).trans_lt hmp) hp).symm,
        hOm⟩
    have hle : f (i + 1) ≤ m := (f_succ i).trans_le (next_le hc)
    have := hN (i + 1) (by omega)
    omega
  obtain ⟨K, hK⟩ := eventually_large (8 * (B + 82))
  obtain ⟨n, hn, hasc⟩ := exists_ascent K
  let x := f n
  let t := x / 8
  have hlarge : 8 * (B + 82) ≤ x := hK n hn
  have ht : B + 82 ≤ t := by dsimp [t]; omega
  have hx : x ≤ 9 * t := by dsimp [t]; omega
  have hx_nonprime : ¬ x.Prime := by
    intro hxp
    exact unused x hxp (by dsimp [B] at hlarge ⊢; omega) n ((mem_terms n x).mpr (Or.inr ⟨n, le_rfl, rfl⟩))
  have hxOm : Omega x ≠ 1 := fun h => hx_nonprime (prime_of_Omega_eq_one (f_gt_one n) h)
  obtain ⟨p, hp, hpt, hp'⟩ := Nat.exists_prime_lt_and_le_two_mul t (by omega)
  obtain ⟨q, hq, hqt, hq'⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * t) (by omega)
  obtain ⟨r, hr, hrt, hr'⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * t) (by omega)
  have hpx : p ≤ x := by dsimp [t] at hp'; omega
  have hqx : q ≤ x := by dsimp [t] at hq'; omega
  have hrx : r ≤ x := by dsimp [t] at hr'; omega
  have hd (s : ℕ) (hs : s.Prime) (hb : B < s) (hle : s ≤ x) :
      s ∣ x * sopfr x :=
    prime_dvd_of_skipped hs (unused s hs hb n) hxOm (hle.trans_lt hasc)
  have hpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
  have hpr : p.Coprime r := (Nat.coprime_primes hp hr).mpr (by omega)
  have hqr : q.Coprime r := (Nat.coprime_primes hq hr).mpr (by omega)
  have hdvd : p * q * r ∣ x * sopfr x :=
    (hpr.mul_left hqr).mul_dvd_of_dvd_of_dvd
      (hpq.mul_dvd_of_dvd_of_dvd (hd p hp (by omega) hpx) (hd q hq (by omega) hqx))
      (hd r hr (by omega) hrx)
  have hxpos : 1 < x := f_gt_one n
  have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) (sopfr_pos hxpos)) hdvd
  have hprod : t * t * t ≤ p * q * r :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hstrict : (9 * t) * (9 * t) < t * t * t := by
    have hh := Nat.mul_lt_mul_of_pos_right (show 81 < t by omega)
      (Nat.mul_pos (show 0 < t by omega) (show 0 < t by omega))
    convert hh using 1 <;> ring
  exact (not_lt_of_ge (hprod.trans (hle.trans
    (Nat.mul_le_mul hx ((sopfr_le (by omega)).trans hx))))) hstrict

private theorem f_hits {m : ℕ} (hm : 1 < m) : ∃ n, f n = m := by
  by_cases hmp : m.Prime
  · by_contra! hmiss
    obtain ⟨N, hN⟩ := eventually_large (m + 1)
    let r := if m = 2 then 3 else 2
    have hrp : r.Prime := by
      dsimp [r]
      split_ifs <;> decide
    have hrm : r ≠ m := by
      dsimp [r]
      split_ifs with he
      · omega
      · exact fun h => he h.symm
    let e := m * ((terms N).sum + 2) + 1
    have hmul_le : (terms N).sum + 2 ≤ m * ((terms N).sum + 2) :=
      Nat.le_mul_of_pos_left ((terms N).sum + 2) hmp.pos
    have he2 : 2 ≤ e := by
      dsimp [e]
      omega
    let c := r ^ e
    have hc1 : 1 < c := Nat.one_lt_pow (by omega) hrp.one_lt
    have hc_nonprime : ¬ c.Prime := by
      intro hcp
      have := Omega_prime hcp
      rw [Omega_prime_pow hrp] at this
      omega
    obtain ⟨i, hi⟩ := f_hits_composite hc1 hc_nonprime
    have he_lt_c : e < c := by
      have : 2 ^ e ≤ c := Nat.pow_le_pow_left hrp.two_le e
      exact (Nat.lt_two_pow_self (n := e)).trans_le this
    have hc_gt_sum : (terms N).sum < c := by
      have : (terms N).sum < e := by
        dsimp [e]
        omega
      exact this.trans he_lt_c
    have hNi : N < i := by
      by_contra! hh
      have hmem : c ∈ terms N := (mem_terms N c).mpr (Or.inr ⟨i, hh, hi⟩)
      have := List.single_le_sum (fun _ _ => Nat.zero_le _) c hmem
      omega
    have hm_fresh : m ∉ terms i := by
      intro hmem
      rcases (mem_terms i m).mp hmem with h1 | ⟨j, _, hj⟩
      · exact hmp.ne_one h1
      · exact hmiss j hj
    have hcop_mr : m.Coprime r := (Nat.coprime_primes hmp hrp).mpr hrm.symm
    have hcop_me : m.Coprime e := by
      refine Nat.Coprime.symm ?_
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd : e.gcd m ∣ e := Nat.gcd_dvd_left e m
      have hm_dvd : e.gcd m ∣ m := Nat.gcd_dvd_right e m
      have hm_mul : e.gcd m ∣ m * ((terms N).sum + 2) := dvd_mul_of_dvd_left hm_dvd _
      have h1 : e.gcd m ∣ 1 := (Nat.dvd_add_right hm_mul).mp hd
      exact Nat.dvd_one.mp h1
    have helig : eligible (terms i) m := by
      change 0 < m ∧ m ∉ terms i ∧ m.Coprime (f i) ∧
        (sopfr m).Coprime (sopfr (f i)) ∧ Omega m ≠ Omega (f i)
      refine ⟨hmp.pos, hm_fresh, ?_, ?_, ?_⟩
      · rw [hi]
        exact hcop_mr.pow_right e
      · rw [hi, sopfr_prime hmp, sopfr_prime_pow hrp]
        exact hcop_me.mul_right hcop_mr
      · rw [hi, Omega_prime hmp, Omega_prime_pow hrp]
        omega
    have hle : f (i + 1) ≤ m := (f_succ i).trans_le (next_le helig)
    have hgt := hN (i + 1) (by omega)
    omega
  · exact f_hits_composite hm hmp

end OMA.A370497Proof

open OMA.A370497Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a370497.main := by
  have index_cases (n : ℕ) (hn : 1 ≤ n) : n = 1 ∨ ∃ i, n = i + 2 := by
    by_cases h : n = 1
    · exact Or.inl h
    · exact Or.inr ⟨n - 2, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rcases index_cases n hn with rfl | ⟨i, rfl⟩
    · rw [Set.mem_ofPred_eq, a_one]
    · rw [Set.mem_ofPred_eq, a_add_two]
      exact (f_gt_one i).le
  · intro n hn m hm he
    rcases index_cases n hn with rfl | ⟨i, rfl⟩ <;>
      rcases index_cases m hm with rfl | ⟨j, rfl⟩
    · rfl
    · rw [a_one, a_add_two] at he
      have := f_gt_one j
      omega
    · rw [a_one, a_add_two] at he
      have := f_gt_one i
      omega
    · rw [a_add_two, a_add_two] at he
      rw [f_inj he]
  · intro m hm
    change 1 ≤ m at hm
    by_cases h : m = 1
    · exact ⟨1, by change 1 ≤ 1; exact le_rfl, a_one.trans h.symm⟩
    · obtain ⟨i, hi⟩ := f_hits (show 1 < m by omega)
      exact ⟨i + 2, by change 1 ≤ i + 2; omega, (a_add_two i).trans hi⟩
