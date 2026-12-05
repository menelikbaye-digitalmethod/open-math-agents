import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2_H1_R1

/-! Direct Finset.prod prime-factorization decomposition replacing Nat.recOnPrimePow. -/
-- Credit: @dynamicwebpaige

open Finset

private lemma sqf (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime) : Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [prod_insert hx, Nat.squarefree_mul_iff]
    have q := h x (mem_insert_self x s)
    exact ⟨Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes q (h p (mem_insert_of_mem hp))).mpr
      fun r => hx (r ▸ hp), q.squarefree, ih fun p hp => h p (mem_insert_of_mem hp)⟩

private lemma factor3 {K u x y : ℕ} (hx : 0 < x) (hxy : x * y = K * u ^ 3)
    (hcp : Nat.Coprime x y) (hr : ∀ p, p.Prime → p ∣ K → p ∣ u) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ Squarefree b ∧ Squarefree c ∧
      Nat.Coprime b c ∧ x = a ^ 3 * b ^ 4 * c ^ 5 := by
  let P := x.primeFactors
  let e := x.factorization
  have hp : ∀ p ∈ P, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
  let S (k : ℕ) := P.filter (e · % 3 = k)
  have hS (k : ℕ) : ∀ p ∈ S k, p.Prime := fun p h => hp p (mem_filter.mp h).1
  refine ⟨∏ p ∈ P, p ^ (e p / 3 - if e p % 3 = 0 then 0 else 1), ∏ p ∈ S 1, p, ∏ p ∈ S 2, p,
    prod_pos fun p h => pow_pos (hp p h).pos _,
    prod_pos fun p h => (hS 1 p h).pos, prod_pos fun p h => (hS 2 p h).pos,
    sqf (S 1) (hS 1), sqf (S 2) (hS 2),
    Nat.Coprime.prod_left fun p h1 => Nat.Coprime.prod_right fun q h2 =>
      (Nat.coprime_primes (hS 1 p h1) (hS 2 q h2)).mpr fun r => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; subst r; omega, ?_⟩
  simp only [S, prod_filter, ← prod_pow, ← prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hx.ne']
  change (∏ p ∈ P, p ^ e p) = _
  refine prod_congr rfl fun p h => ?_
  have q := hp p h
  have d := Nat.dvd_of_mem_primeFactors h
  have hu : p ∣ u := (q.dvd_mul.mp (hxy ▸ d.mul_right y)).elim (hr p q) q.dvd_of_dvd_pow
  have hf : p ^ 3 ∣ x := ((q.coprime_iff_not_dvd.mpr fun hy =>
    q.not_dvd_one (hcp.gcd_eq_one ▸ Nat.dvd_gcd d hy)).pow_left 3).dvd_of_dvd_mul_right
      (hxy ▸ (pow_dvd_pow_of_dvd hu 3).mul_left K)
  have he : 3 ≤ e p := (q.pow_dvd_iff_le_factorization hx.ne').mp hf
  have h3 : e p % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases r : e p % 3 <;> simp [← pow_mul, ← pow_add] <;> congr 1 <;> omega

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R1.H2 := by
  intro K u n hK _ hn hc hr
  have he : n * (n + 1) = K * u ^ 3 := Nat.eq_of_mul_eq_mul_left (pow_pos hK 2)
    (by linear_combination hc)
  have hcp := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  obtain ⟨a, b, c, ha, hb, hcz, hbs, hcs, hbc, h1⟩ := factor3 hn he hcp hr
  obtain ⟨d, e, f, hd, her, hf, hes, hfs, hef, h2⟩ :=
    factor3 (by omega : 0 < n + 1) (by rw [mul_comm, he]) hcp.symm hr
  exact ⟨a, b, c, d, e, f, ha, hb, hcz, hd, her, hf, hbs, hcs, hbc, hes, hfs, hef, h1, h2,
    by rw [show (e ^ 4 * f ^ 5 * d) ^ 3 = (e ^ 4 * f ^ 5) ^ 2 * (d ^ 3 * e ^ 4 * f ^ 5) by ring, ← h2, h1]; ring⟩
