import OMAStatements.S_mo_515132

/-!
# A fourth-root cutoff for the Ulam spiral

Write S(n) for the axis prime sum and P(n) for the diagonal prime product.
Every prime in a ring beyond r exceeds (2r+1)^2. After stripping the gcd
of S(n) with P(r), a successful sum can therefore have at most one prime
factor left, counted with multiplicity, as soon as S(n) ≤ (2r+1)^4.
The cutoff depends on the axis sum. The two hypotheses address a residual
of one and a residual that is itself a late diagonal prime, respectively.
-/

namespace OMA.R_mo_515132_R1

open OMA.S_mo_515132

-- uses note #594759
private lemma after_cutoff {r k p : ℕ} (hrk : r < k) (hp : p ∈ diagonalEntries k) :
    (2 * r + 1)^2 < p := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hbase : (2 * r + 1)^2 ≤ (2 * j + 1)^2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hsub : 2 * (j + 1) ≤ 4 * (j + 1)^2 := by nlinarith
  have hl : (2 * j + 1)^2 < 4 * (j + 1)^2 - 2 * (j + 1) + 1 := by
    nlinarith [Nat.sub_add_cancel hsub]
  simp only [diagonalEntries, Finset.mem_insert, Finset.mem_singleton] at hp
  simp only [Nat.succ_eq_add_one] at hp
  rcases hp with h | h | h | h <;> omega

/-- Exact divisibility test for any positive input and any sufficiently large cutoff. -/
theorem cutoff_test {m n r u : ℕ} (hm : 0 < m) (hr : r ≤ n)
    (hsize : r = n ∨ m ≤ ((2 * r + 1)^2)^2)
    (hu : u = m / m.gcd (diagonalPrimeProduct r)) :
    m ∣ diagonalPrimeProduct n ↔
      u = 1 ∨ u.Prime ∧ ∃ k : ℕ, r < k ∧ k ≤ n ∧ u ∈ diagonalEntries k := by
  let g := m.gcd (diagonalPrimeProduct r)
  let tail := ∏ k ∈ Finset.Ioc r n, ((diagonalEntries k).filter Nat.Prime).prod id
  have hsplit : diagonalPrimeProduct n = diagonalPrimeProduct r * tail := by
    have hs : Finset.Icc 1 n = Finset.Icc 1 r ∪ Finset.Ioc r n := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
      omega
    have hd : Disjoint (Finset.Icc 1 r) (Finset.Ioc r n) := by
      apply Finset.disjoint_left.mpr
      intro k hk hk'
      exact (not_lt_of_ge (Finset.mem_Icc.mp hk).2) (Finset.mem_Ioc.mp hk').1
    simp only [diagonalPrimeProduct, hs, Finset.prod_union hd, tail]
  have hgm : g ∣ m := Nat.gcd_dvd_left _ _
  have hgp : g ∣ diagonalPrimeProduct r := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hmu : g * u = m := hu ▸ Nat.mul_div_cancel' hgm
  have hreduce : m ∣ diagonalPrimeProduct n ↔ u ∣ tail := by
    rw [hsplit]
    constructor
    · intro h
      have hc : u.Coprime (diagonalPrimeProduct r / g) := hu ▸ Nat.coprime_div_gcd_div_gcd hg
      apply hc.dvd_of_dvd_mul_left
      apply Nat.dvd_of_mul_dvd_mul_left hg
      simpa only [← Nat.mul_assoc, hmu, Nat.mul_div_cancel' hgp] using h
    · intro h
      rw [← hmu]
      exact Nat.mul_dvd_mul hgp h
  have hsupport (p : ℕ) (hp : p.Prime) :
      p ∣ tail ↔ ∃ k : ℕ, r < k ∧ k ≤ n ∧ p ∈ diagonalEntries k := by
    constructor
    · intro h
      obtain ⟨k, hk, hpk⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
      obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpk
      obtain ⟨hqmem, hqprime⟩ := Finset.mem_filter.mp hq
      have heq : p = q := ((Nat.dvd_prime hqprime).mp hdq).resolve_left hp.ne_one
      exact ⟨k, (Finset.mem_Ioc.mp hk).1, (Finset.mem_Ioc.mp hk).2, heq ▸ hqmem⟩
    · rintro ⟨k, hrk, hkn, hpk⟩
      exact dvd_trans (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hpk, hp⟩))
        (Finset.dvd_prod_of_mem (fun j => ((diagonalEntries j).filter Nat.Prime).prod id)
          (Finset.mem_Ioc.mpr ⟨hrk, hkn⟩))
  rw [hreduce]
  constructor
  · intro hd
    by_cases h1 : u = 1
    · exact Or.inl h1
    right
    have huprime : u.Prime := by
      by_contra hnp
      have hp := Nat.minFac_prime h1
      obtain ⟨k, hrk, hkn, hpk⟩ := (hsupport _ hp).mp ((Nat.minFac_dvd u).trans hd)
      have hlow := Nat.pow_lt_pow_left (after_cutoff hrk hpk) (by decide : 2 ≠ 0)
      have hup : u ≤ m := hu ▸ Nat.div_le_self _ _
      have hpos : 0 < u := by
        rw [hu]
        exact Nat.div_pos (Nat.gcd_le_left _ hm) hg
      have hfac := Nat.minFac_sq_le_self hpos hnp
      rcases hsize with heq | hb <;> omega
    exact ⟨huprime, (hsupport _ huprime).mp hd⟩
  · rintro (rfl | ⟨hp, hl⟩)
    · exact one_dvd _
    · exact (hsupport _ hp).mpr hl

private lemma cutoff_size (m : ℕ) : m < ((2 * ((m.sqrt.sqrt + 1) / 2) + 1)^2)^2 := by
  apply Nat.sqrt_lt'.mp
  apply Nat.sqrt_lt'.mp
  omega

private lemma initial_radii : ∀ n : Fin 20, 0 < n.val →
    (axisPrimeSum n.val ∣ diagonalPrimeProduct n.val ↔ n.val = 18 ∨ n.val = 19) := by
  decide +kernel

/-- No axis sum beyond the two known solutions is already absorbed by the cutoff product. -/
def H1 : Prop := ∀ n : ℕ, 20 ≤ n →
  let m := axisPrimeSum n
  let r := min n ((m.sqrt.sqrt + 1) / 2)
  m / Nat.gcd m (diagonalPrimeProduct r) ≠ 1

/-- If the residual is prime, it does not occur in any of the remaining rings. -/
def H2 : Prop := ∀ n : ℕ, 20 ≤ n →
  let m := axisPrimeSum n
  let r := min n ((m.sqrt.sqrt + 1) / 2)
  let q := m / Nat.gcd m (diagonalPrimeProduct r)
  q.Prime → ∀ k : ℕ, r < k → k ≤ n → q ∉ diagonalEntries k

theorem main : H1 → H2 → type_of% @OMA.S_mo_515132.main := by
  intro hsmall hlate n hn
  by_cases hinit : n < 20
  · exact initial_radii ⟨n, hinit⟩ hn
  have h20 : 20 ≤ n := by omega
  let m := axisPrimeSum n
  let r := min n ((m.sqrt.sqrt + 1) / 2)
  let u := m / m.gcd (diagonalPrimeProduct r)
  have hm : 0 < m := by
    have hfirst : 0 < ((axisEntries 1).filter Nat.Prime).sum id := by decide
    apply hfirst.trans_le
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (((axisEntries i).filter Nat.Prime).sum id))
      (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
  have hs : r = n ∨ m ≤ ((2 * r + 1)^2)^2 := by
    by_cases h : n ≤ (m.sqrt.sqrt + 1) / 2
    · exact Or.inl (min_eq_left h)
    · right
      simpa only [r, min_eq_right (by omega : (m.sqrt.sqrt + 1) / 2 ≤ n)] using
        (cutoff_size m).le
  constructor
  · intro h
    rcases (cutoff_test hm (min_le_left _ _) hs (rfl : u = _)).mp h with h1 | ⟨hp, k, hrk, hkn, hpk⟩
    · exact ((hsmall n h20) h1).elim
    · exact ((hlate n h20 hp k hrk hkn) hpk).elim
  · omega

end OMA.R_mo_515132_R1
