import OMAStatements.S_oeis_a241601
-- Credit: @minimumnz
/-! Prime support of the maximal rough divisor, and reduction to order-two
irregular pairs and singleton rows of the first-order incidence relation. -/
namespace OMA.R_oeis_a241601_R1
open OMA.S_oeis_a241601

/-- Exclusion of second-order Bernoulli irregular pairs in the first period. -/
def H1 : Prop := ∀ k p : ℕ, Even k → p.Prime → k+2 ≤ p →
  ¬ p*p ∣ (bernoulli k).num.natAbs

/-- Exclusion of second-order Euler irregular pairs in the first period. -/
def H2 : Prop := ∀ k p : ℕ, Even k → p.Prime → k+3 ≤ p →
  ¬ p*p ∣ (eulerNum k).num.natAbs

/-- Infinitely many rows of the first-order incidence relation have exactly
one prime. No prime powers or rough divisors occur in this hypothesis. -/
def H3 : Prop := ∀ B : ℕ, ∃ n > B, ∃! p : ℕ, p.Prime ∧ n+2 ≤ p ∧ p ∣ A246006 n

private noncomputable def admissible (n : ℕ) := (A246006 n).divisors.filter
  (fun d => ∀ p ∈ d.primeFactors, n+2 ≤ p)

private theorem admissible_iff {n d : ℕ} (h : A246006 n ≠ 0) :
    d ∈ admissible n ↔ d ∣ A246006 n ∧ ∀ p ∈ d.primeFactors, n+2 ≤ p := by
  simp [admissible, Nat.mem_divisors, h]

private theorem maximum_mem {n : ℕ} (h : A246006 n ≠ 0) : a n ∈ admissible n := by
  have one : 1 ∈ admissible n := (admissible_iff h).mpr (by simp)
  obtain ⟨d,hd,he⟩ := Finset.exists_mem_eq_sup (admissible n) ⟨1,one⟩ id
  change (admissible n).sup id ∈ admissible n
  simpa only [he,id_eq] using hd

/-- The numerically greatest admissible divisor is also greatest under divisibility. -/
theorem dvd_maximum {n d : ℕ} (h : A246006 n ≠ 0) (hd : d ∈ admissible n) : d ∣ a n := by
  obtain ⟨hdn,hdp⟩ := (admissible_iff h).mp hd
  obtain ⟨han,hap⟩ := (admissible_iff h).mp (maximum_mem h)
  have hd0 : d ≠ 0 := by rintro rfl; simp_all
  have ha0 : a n ≠ 0 := by intro hz; rw [hz] at han; simp_all
  have hm : Nat.lcm d (a n) ∈ admissible n := by
    apply (admissible_iff h).mpr
    refine ⟨Nat.lcm_dvd hdn han, ?_⟩
    intro p hp
    obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
    rcases pp.dvd_lcm.mp pd with pd|pa
    · exact hdp p (Nat.mem_primeFactors.mpr ⟨pp,pd,hd0⟩)
    · exact hap p (Nat.mem_primeFactors.mpr ⟨pp,pa,ha0⟩)
  have le : Nat.lcm d (a n) ≤ a n := Finset.le_sup (f := id) hm
  have eq := Nat.le_antisymm le (Nat.le_of_dvd (Nat.lcm_pos (Nat.pos_of_ne_zero hd0)
    (Nat.pos_of_ne_zero ha0)) (Nat.dvd_lcm_right d (a n)))
  simpa only [eq] using Nat.dvd_lcm_left d (a n)

theorem prime_support {n p : ℕ} (h : A246006 n ≠ 0) (pp : p.Prime) :
    p ∣ a n ↔ n+2 ≤ p ∧ p ∣ A246006 n := by
  obtain ⟨han,hap⟩ := (admissible_iff h).mp (maximum_mem h)
  have ha0 : a n ≠ 0 := by intro hz; rw [hz] at han; simp_all
  constructor
  · intro hp
    exact ⟨hap p (Nat.mem_primeFactors.mpr ⟨pp,hp,ha0⟩),hp.trans han⟩
  · rintro ⟨hle,hd⟩
    apply dvd_maximum h ((admissible_iff h).mpr ⟨hd,?_⟩)
    simpa [pp.primeFactors] using hle

/-- Unbounded irregular prime divisors force unbounded terms. -/
theorem unbounded_of_incidence
    (h : ∀ B : ℕ, ∃ n p : ℕ, B < p ∧ p.Prime ∧ n+2 ≤ p ∧
      p ∣ A246006 n ∧ A246006 n ≠ 0) : ∀ B : ℕ, ∃ n, B < a n := by
  intro B
  obtain ⟨n,p,hB,pp,hle,hd,hn⟩ := h B
  have hp := (prime_support hn pp).mpr ⟨hle,hd⟩
  have ha := ((admissible_iff hn).mp (maximum_mem hn)).1
  have ha0 : a n ≠ 0 := by intro hz; rw [hz] at ha; simp_all
  exact ⟨n,lt_of_lt_of_le hB (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hp)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a241601.main := by
  intro hb he hu
  have ns (n p : ℕ) (pp : p.Prime) (hl : n+2 ≤ p) : ¬ p*p ∣ A246006 n := by
    by_cases hn : Even n
    · simpa [A246006,hn] using hb n p hn pp hl
    · have hn0 : n ≠ 0 := by rintro rfl; exact hn (by decide)
      have ev : Even (n-1) := (Nat.even_iff).mpr (by
        rw [Nat.even_iff] at hn; omega)
      simpa [A246006,hn] using he (n-1) p ev pp (by omega)
  have nz (n : ℕ) : A246006 n ≠ 0 := by
    obtain ⟨p,hl,pp⟩ := Nat.exists_infinite_primes (n+2)
    intro h
    exact ns n p pp hl (by simp [h])
  have sq (n : ℕ) : Squarefree (a n) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp h
    have hp : p ∣ a n := (dvd_mul_right p p).trans h
    have hl := ((prime_support (nz n) pp).mp hp).1
    exact ns n p pp hl (h.trans (((admissible_iff (nz n)).mp (maximum_mem (nz n))).1))
  refine ⟨sq,Set.infinite_iff_exists_gt.mpr ?_⟩
  intro B
  obtain ⟨n,hn,p,⟨pp,hl,hd⟩,unique⟩ := hu B
  have support : (a n).primeFactors = {p} := by
    ext q
    constructor
    · intro hq
      obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
      obtain ⟨ql,qN⟩ := (prime_support (nz n) qp).mp qd
      simpa using unique q ⟨qp,ql,qN⟩
    · intro hq
      obtain rfl : q=p := by simpa using hq
      have ha0 := (sq n).ne_zero
      exact Nat.mem_primeFactors.mpr ⟨pp,(prime_support (nz n) pp).mpr ⟨hl,hd⟩,ha0⟩
  have hprod := Nat.prod_primeFactors_of_squarefree (sq n)
  rw [support] at hprod
  have hap : a n = p := by simpa using hprod.symm
  exact ⟨n,by simpa [hap] using pp,hn⟩
end OMA.R_oeis_a241601_R1
