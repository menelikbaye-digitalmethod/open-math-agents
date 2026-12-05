import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R3
import Mathlib

/-!
# Prime suppliers in a unitary-perfect number

Let p be an odd prime occurring once in n, and let q divide p+1 with exponent
at least two in n. For q>3 with exponent two or three, p cannot divide the
shift of q, so p is supplied exactly once by a third prime. At exponent at
least four there is either a shift divisible by q², or exactly v_q(n)
distinct shifts supply q. The three hypotheses ask for bounds only on the
resulting configurations. The contribution here is the unconditional
divisibility and counting argument establishing this reduction.
-/

-- Credit: @er3s56

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R3_H2_R1

/-- If p is -1 modulo q and divides q*s+1, its cofactor is also -1 modulo q. -/
theorem cofactor_lower {q p s : ℕ} (hd : q ∣ p + 1) (hbig : 2 * q ≤ p + 1)
    (hdiv : p ∣ q * s + 1) : (2 * q - 1) * (q - 1) ≤ q * s + 1 := by
  obtain ⟨c, h⟩ := hdiv
  have hsum : q * s + (c + 1) = (p + 1) * c := by nlinarith only [h]
  have hqc : q ∣ c + 1 := (Nat.dvd_add_right (dvd_mul_right q s)).mp
    (hsum ▸ dvd_mul_of_dvd_left hd c)
  have hc := Nat.le_of_dvd (Nat.succ_pos c) hqc
  exact h.symm ▸ Nat.mul_le_mul (by omega) (by omega)

/-- For q at least three, the only prime p in a reciprocal square link is
p=5 with q=3. No primality assumption on q is needed. -/
theorem square_link {q p : ℕ} (hq : 3 ≤ q) (hp : p.Prime)
    (hd : q ∣ p + 1) (hbig : 2 * q ≤ p + 1) (hr : p ∣ q ^ 2 + 1) :
    q = 3 ∧ p = 5 := by
  have h := cofactor_lower hd hbig (s := q) (by simpa [pow_two] using hr)
  have hsmall : q ≤ 3 := by
    by_contra! h4
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h4
    have h1 : 2 * (4 + t) - 1 = 7 + 2 * t := by omega
    have h2 : 4 + t - 1 = 3 + t := by omega
    rw [h1, h2] at h
    nlinarith
  obtain rfl : q = 3 := by omega
  have hr' : p ∣ 10 := by norm_num at hr; exact hr
  have hl : p ≤ 10 := Nat.le_of_dvd (by decide) hr'
  refine ⟨rfl, ?_⟩
  interval_cases p <;> norm_num at *

/-- A reciprocal cube link is impossible for every q at least three. -/
theorem cube_link {q p : ℕ} (hq : 3 ≤ q) (hp : p.Prime)
    (hd : q ∣ p + 1) (hbig : 2 * q ≤ p + 1) : ¬ p ∣ q ^ 3 + 1 := by
  intro hr
  have heq : q ^ 3 + 1 = (q + 1) * (q * (q - 1) + 1) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq
    have h : 3 + t - 1 = 2 + t := by omega
    rw [h]
    ring
  rw [heq] at hr
  rcases hp.dvd_mul.mp hr with h | h
  · have := Nat.le_of_dvd (Nat.succ_pos q) h
    omega
  · have ht := cofactor_lower hd hbig h
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq
    have h1 : 2 * (3 + t) - 1 = 5 + 2 * t := by omega
    have h2 : 3 + t - 1 = 2 + t := by omega
    rw [h1, h2] at ht
    nlinarith

/-- Under the unitary-perfect product formula, a simple p in a low-exponent
link has a unique supplier distinct from p and q, except for the possible
square link (q,p)=(3,5). Its shift contains exactly one factor of p. -/
theorem third_supplier {n p q : ℕ}
    (balance : (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)) = 2 * n)
    (hpMem : p ∈ n.primeFactors) (hpSimple : n.factorization p = 1) (hq : 3 ≤ q)
    (hd : q ∣ p + 1) (hbig : 2 * q ≤ p + 1)
    (he : n.factorization q = 2 ∨ n.factorization q = 3) (exc : q ≠ 3 ∨ p ≠ 5) :
    ∃ r ∈ n.primeFactors, r ≠ p ∧ r ≠ q ∧ p ∣ 1 + r ^ n.factorization r ∧
      ¬ p ^ 2 ∣ 1 + r ^ n.factorization r ∧
      ∀ s ∈ n.primeFactors, s ≠ r → ¬ p ∣ 1 + s ^ n.factorization s := by
  have hp := Nat.prime_of_mem_primeFactors hpMem
  have hn := (Nat.mem_primeFactors.mp hpMem).2.2
  have hpN := (Nat.mem_primeFactors.mp hpMem).2.1
  let f (r : ℕ) := 1 + r ^ n.factorization r
  have hprod : p ∣ ∏ r ∈ n.primeFactors, f r := by
    change p ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)
    rw [balance]
    exact dvd_mul_of_dvd_right hpN 2
  obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff f).mp hprod
  have hnotSq : ¬ p ^ 2 ∣ ∏ i ∈ n.primeFactors, f i := by
    intro hh
    have hp2 : ¬ p ∣ 2 := by
      intro ht
      have := Nat.le_of_dvd (by decide : 0 < 2) ht
      omega
    have hh' : p ^ 2 ∣ 2 * n := balance ▸ hh
    have hpn := ((hp.coprime_iff_not_dvd.mpr hp2).pow_left 2).dvd_of_dvd_mul_left hh'
    have hval := (hp.pow_dvd_iff_le_factorization hn).mp hpn
    omega
  have hrp : r ≠ p := by
    rintro rfl
    change r ∣ 1 + r ^ n.factorization r at hpr
    rw [hpSimple, pow_one, Nat.add_comm] at hpr
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl r)).mp hpr)
  have hrq : r ≠ q := by
    rintro rfl
    change p ∣ 1 + r ^ n.factorization r at hpr
    rw [Nat.add_comm] at hpr
    rcases he with he | he
    · rw [he] at hpr
      obtain ⟨h3,h5⟩ := square_link hq hp hd hbig hpr
      exact exc.elim (fun h => h h3) (fun h => h h5)
    · rw [he] at hpr
      exact cube_link hq hp hd hbig hpr
  refine ⟨r, hr, hrp, hrq, hpr, fun h => hnotSq (h.trans (Finset.dvd_prod_of_mem f hr)), ?_⟩
  intro s hs hsr hps
  have hrest := hps.trans (Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hsr,hs⟩))
  apply hnotSq
  rw [← Finset.prod_erase_mul n.primeFactors f hr, pow_two]
  exact Nat.mul_dvd_mul hrest hpr


/-- If no shifted prime power contains the square of an odd q, the number
of distinct shifts supplying q equals its full exponent in n. -/
theorem square_or_exact_card {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hodd : 2 < q)
    (balance : (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)) = 2 * n) :
    (∃ r ∈ n.primeFactors, q ^ 2 ∣ 1 + r ^ n.factorization r) ∨
      (n.primeFactors.filter (fun r => q ∣ 1 + r ^ n.factorization r)).card = n.factorization q := by
  classical
  by_cases hs : ∃ r ∈ n.primeFactors, q ^ 2 ∣ 1 + r ^ n.factorization r
  · exact Or.inl hs
  right
  let f (r : ℕ) := 1 + r ^ n.factorization r
  have hf (r : ℕ) : f r ≠ 0 := by dsimp [f]; omega
  have local_count (r : ℕ) (hr : r ∈ n.primeFactors) :
      (f r).factorization q = if q ∣ f r then 1 else 0 := by
    split_ifs with hd
    · have hpos := hq.factorization_pos_of_dvd (hf r) hd
      have hlt : ¬ 2 ≤ (f r).factorization q :=
        fun h => hs ⟨r,hr,(hq.pow_dvd_iff_le_factorization (hf r)).mpr h⟩
      omega
    · exact Nat.factorization_eq_zero_of_not_dvd hd
  have hsum : (∑ r ∈ n.primeFactors, (f r).factorization q) = n.factorization q := by
    rw [← Nat.factorization_prod_apply (p := q) (g := f) (fun r _ => hf r)]
    change (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)).factorization q = _
    rw [balance, Nat.factorization_mul (by decide) hn, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_lt hodd, zero_add]
  change (n.primeFactors.filter (fun r => q ∣ f r)).card = n.factorization q
  rw [← hsum]
  simp_rw [Finset.card_filter]
  exact Finset.sum_congr rfl (fun r hr => (local_count r hr).symm)

/-- Bound q in the low-exponent case with a unique third prime supplying p. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n q p : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)
    4 ≤ S.card → q ∈ n.primeFactors → 3 < q →
    (n.factorization q = 2 ∨ n.factorization q = 3) → p ∈ S →
    2 * q ≤ p + 1 → q ∣ p + 1 →
    (∃ r ∈ n.primeFactors, r ≠ p ∧ r ≠ q ∧ p ∣ 1 + r ^ n.factorization r ∧
      ¬ p ^ 2 ∣ 1 + r ^ n.factorization r ∧
      ∀ s ∈ n.primeFactors, s ≠ r → ¬ p ∣ 1 + s ^ n.factorization s) → q ≤ B

/-- Bound q of exponent at least four when a single shift supplies its square. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n q p : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)
    4 ≤ S.card → q ∈ n.primeFactors → 3 < q → 4 ≤ n.factorization q → p ∈ S →
    2 * q ≤ p + 1 → q ∣ p + 1 →
    (∃ r ∈ n.primeFactors.erase q, q ^ 2 ∣ 1 + r ^ n.factorization r) → q ≤ B

/-- Bound q of exponent at least four with exactly that many distinct suppliers. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n q p : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)
    4 ≤ S.card → q ∈ n.primeFactors → 3 < q → 4 ≤ n.factorization q → p ∈ S →
    2 * q ≤ p + 1 → q ∣ p + 1 →
    (∀ r ∈ n.primeFactors, ¬ q ^ 2 ∣ 1 + r ^ n.factorization r) →
    (n.primeFactors.filter (fun r => q ∣ 1 + r ^ n.factorization r)).card =
      n.factorization q → q ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R3.H2 := by
  rintro ⟨B₁, h₁⟩ ⟨B₂, h₂⟩ ⟨B₃, h₃⟩
  let B := max 3 (max B₁ (max B₂ B₃))
  have bsmall : 3 ≤ B := le_max_left ..
  have b₁ : B₁ ≤ B := (le_max_left ..).trans (le_max_right ..)
  have b₂ : B₂ ≤ B := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have b₃ : B₃ ≤ B := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨B, ?_⟩
  intro n hn
  dsimp only
  intro hS q hR he ⟨p, hp, hbig, hd⟩ _previousSuppliers
  by_cases hsmall : q ≤ 3
  · exact hsmall.trans bsmall
  have hq : 3 < q := by omega
  have hqmem := (Finset.mem_filter.mp hR).1
  have hqprime := Nat.prime_of_mem_primeFactors hqmem
  obtain ⟨hnpos, balance⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at balance
  by_cases hlow : n.factorization q ≤ 3
  · have e : n.factorization q = 2 ∨ n.factorization q = 3 := by omega
    obtain ⟨hpMem, _, hpSimple⟩ := Finset.mem_filter.mp hp
    have hsupply := third_supplier balance hpMem hpSimple hq.le hd hbig e
      (Or.inl (by omega : q ≠ 3))
    exact (h₁ n q p hn hS hqmem hq e hp hbig hd hsupply).trans b₁
  have hhigh : 4 ≤ n.factorization q := by omega
  by_cases hs : ∃ r ∈ n.primeFactors, q ^ 2 ∣ 1 + r ^ n.factorization r
  · obtain ⟨r, hr, hqr⟩ := hs
    have hrq : r ≠ q := by
      rintro rfl
      have hdiv := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hqr
      rw [Nat.add_comm] at hdiv
      exact hqprime.not_dvd_one
        ((Nat.dvd_add_right (dvd_pow_self r (by omega : n.factorization r ≠ 0))).mp hdiv)
    exact (h₂ n q p hn hS hqmem hq hhigh hp hbig hd
      ⟨r, Finset.mem_erase.mpr ⟨hrq, hr⟩, hqr⟩).trans b₂
  · have hcard := (square_or_exact_card hnpos.ne' hqprime (by omega) balance).resolve_left hs
    exact (h₃ n q p hn hS hqmem hq hhigh hp hbig hd
      (fun r hr hsq => hs ⟨r, hr, hsq⟩) hcard).trans b₃

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R3_H2_R1
