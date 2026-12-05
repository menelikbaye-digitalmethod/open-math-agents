import FormalConjectures.ErdosProblems.«409»

/-!
Complementary divisors pair to zero modulo 3 or 4 in the residue class of
minus one. A composite in either class has two distinct nontrivial complementary
divisors, whose sum forces the integer square root to increase by at least one.
A divisor coprime to its cofactor forces the next term into these classes
if its residue modulo 12 is outside {0, 1, 4, 9}. Every squarefree composite
also enters these classes in one step.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- An orbit in either invariant class eventually falls below the quadratic bound. -/
def H1 : Prop := ∀ n : ℕ, n % 3 = 2 ∨ n % 4 = 3 →
  ∃ i : ℕ, (fun m : ℕ => σ 1 m - 1)^[i] n < i ^ 2

/-- If every divisor coprime to its cofactor in every iterate is a square residue modulo 12,
the orbit eventually reaches a squarefree integer. -/
def H2 : Prop := ∀ n : ℕ, 1 < n →
  (∀ i a b : ℕ, (fun m : ℕ => σ 1 m - 1)^[i] n = a * b → a.Coprime b →
    a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) →
  ∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)

theorem paired_sigma {k n : ℕ} [NeZero k] (hn : n ≠ 0) (hr : (n : ZMod k) = -1)
    (table : ∀ a b : ZMod k, a * b = -1 → a + b = 0 ∧ a ≠ b) : k ∣ σ 1 n := by
  have pair (d : ℕ) (hd : d ∈ n.divisors) :
      (d : ZMod k) + (↑(n / d) : ZMod k) = 0 ∧
        (d : ZMod k) ≠ (↑(n / d) : ZMod k) := by
    apply table
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1, hr]
  rw [sigma_one_apply, ← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  refine Finset.sum_involution (fun d _ => n / d) (fun d hd => (pair d hd).1) ?_ ?_ ?_
  · intro d hd _ heq
    exact (pair d hd).2 (congrArg (fun a : ℕ => (a : ZMod k)) heq.symm)
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hn⟩
  · intro d hd
    exact Nat.div_div_self (Nat.mem_divisors.mp hd).1 hn

theorem sigma_trap {n : ℕ} (hn : n % 3 = 2 ∨ n % 4 = 3) :
    3 ∣ σ 1 n ∨ 4 ∣ σ 1 n := by
  rcases hn with h | h
  · left
    apply paired_sigma (by omega)
    · rw [← ZMod.natCast_mod n 3, h]
      decide
    · decide
  · right
    apply paired_sigma (by omega)
    · rw [← ZMod.natCast_mod n 4, h]
      decide
    · decide

theorem nonsquare {n : ℕ} (hn : n % 3 = 2 ∨ n % 4 = 3) (d : ℕ) : d * d ≠ n := by
  rintro rfl
  rcases hn with h | h
  · rw [Nat.mul_mod] at h
    have := Nat.mod_lt d (by decide : 0 < 3)
    interval_cases (d % 3) <;> norm_num at h
  · rw [Nat.mul_mod] at h
    have := Nat.mod_lt d (by decide : 0 < 4)
    interval_cases (d % 4) <;> norm_num at h

theorem sqrt_growth {n : ℕ} (hn : n % 3 = 2 ∨ n % 4 = 3) (hc : ¬ n.Prime) :
    n.sqrt + 1 ≤ (σ 1 n - 1).sqrt := by
  obtain ⟨a, ha, ha2, han⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hc
  obtain ⟨b, hab⟩ := ha
  have hb2 : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp_all
  have hbn : b < n := by nlinarith
  have hne : a ≠ b := fun h => nonsquare hn b (h ▸ hab.symm)
  have hs : ({1, a, b, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_, by omega⟩
    rcases hd with h | h | h | h <;> subst d
    · exact one_dvd _
    · exact ⟨b, hab⟩
    · exact ⟨a, by rw [hab, mul_comm]⟩
    · exact dvd_refl _
  have hsum := Finset.sum_le_sum_of_subset (f := id) hs
  simp [hne, ne_of_lt han, ne_of_lt hbn, show 1 ≠ a by omega,
    show 1 ≠ b by omega, show 1 ≠ n by omega, ← sigma_one_apply] at hsum
  have hroot : n.sqrt * n.sqrt < n := lt_of_le_of_ne (Nat.sqrt_le n) (nonsquare hn _)
  have ham : 2 * n.sqrt ≤ a + b := by
    by_contra! h
    have hsq := Nat.mul_self_lt_mul_self h
    nlinarith [Nat.sqrt_le n, sq_nonneg ((a : ℤ) - b)]
  apply Nat.le_sqrt.mpr
  have hlow : n + a + b ≤ σ 1 n - 1 := by omega
  nlinarith

theorem hits_of_trap (h : H1) {n : ℕ} (hn : n % 3 = 2 ∨ n % 4 = 3) :
    ∃ i : ℕ, ((fun m : ℕ => σ 1 m - 1)^[i] n).Prime := by
  let f := fun m : ℕ => σ 1 m - 1
  change ∃ i, (f^[i] n).Prime
  by_contra! hc
  have hg (i : ℕ) : ((f^[i] n) % 3 = 2 ∨ (f^[i] n) % 4 = 3) ∧ i ≤ (f^[i] n).sqrt := by
    induction i with
    | zero => exact ⟨hn, Nat.zero_le _⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hr, hi⟩ := ih
      have hpos := sigma_pos 1 _ (by omega : f^[i] n ≠ 0)
      have hd := sigma_trap hr
      have hg := sqrt_growth hr (hc i)
      refine ⟨?_, (Nat.add_le_add_right hi 1).trans hg⟩
      change (σ 1 (f^[i] n) - 1) % 3 = 2 ∨ (σ 1 (f^[i] n) - 1) % 4 = 3
      omega
  obtain ⟨i, hi⟩ := h n hn
  exact (Nat.not_lt_of_ge (Nat.le_sqrt'.mp (hg i).2)) hi

theorem sigma_of_nonresidue {a : ℕ} (hr : ¬ a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) :
    3 ∣ σ 1 a ∨ 4 ∣ σ 1 a := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  by_cases h : a % 3 = 2 ∨ a % 4 = 3
  · exact sigma_trap h
  have ha : a % 4 = 2 := by omega
  have he : a = 2 * (a / 2) := by omega
  have hcop : (2 : ℕ).Coprime (a / 2) := by
    rw [Nat.coprime_two_left]
    exact ⟨a / 4, by omega⟩
  left
  conv_rhs => rw [he, isMultiplicative_sigma.map_mul_of_coprime hcop]
  exact dvd_mul_of_dvd_left (by decide : 3 ∣ σ 1 2) _

theorem even_sigma_of_odd_squarefree {n : ℕ} (hn : 1 < n) (ho : n % 2 = 1)
    (hs : Squarefree n) : 2 ∣ σ 1 n := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨b, hb⟩ := Nat.minFac_dvd n
  change n = p * b at hb
  rw [hb] at hs ⊢
  have hcop := Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul hs)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
  apply dvd_mul_of_dvd_left
  have hop : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by
    intro he
    rw [hb, he] at ho
    omega)
  have hsig : σ 1 p = p + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using sigma_one_apply_prime_pow (i := 1) hp
  omega

theorem squarefree_composite_sigma {n : ℕ} (hn : 1 < n) (hs : Squarefree n) (hc : ¬ n.Prime) :
    3 ∣ σ 1 n ∨ 4 ∣ σ 1 n := by
  by_cases he : 2 ∣ n
  · obtain ⟨b, rfl⟩ := he
    have hcop := Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul hs)
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
    exact Or.inl (dvd_mul_of_dvd_left (by decide : 3 ∣ σ 1 2) _)
  · obtain ⟨a, ⟨b, hab⟩, ha, han⟩ := Nat.exists_dvd_of_not_prime2 hn hc
    have hb : 1 < b := by
      by_contra! h
      interval_cases b <;> simp_all
    rw [hab] at hs he ⊢
    have haOdd : a % 2 = 1 := by
      have h : ¬ 2 ∣ a := fun hd => he (dvd_mul_of_dvd_left hd b)
      omega
    have hbOdd : b % 2 = 1 := by
      have h : ¬ 2 ∣ b := fun hd => he (dvd_mul_of_dvd_right hd a)
      omega
    have hcop := Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul hs)
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
    exact Or.inr (Nat.mul_dvd_mul (even_sigma_of_odd_squarefree ha haOdd hs.of_mul_left)
      (even_sigma_of_odd_squarefree hb hbOdd hs.of_mul_right))

theorem main : H1 → H2 → type_of% @Erdos409.erdos_409.variants.sigma_termination := by
  intro h1 h2 n hn
  let f := fun m : ℕ => σ 1 m - 1
  change ∃ i, (f^[i] n).Prime
  by_contra! hc
  have hgt (i : ℕ) : 1 < f^[i] n := by
    induction i with
    | zero => exact hn
    | succ i ih =>
      let x := f^[i] n
      change 1 < x at ih
      have hs : ({1, x} : Finset ℕ) ⊆ x.divisors := by
        simp [Finset.insert_subset_iff, Nat.mem_divisors, show x ≠ 0 by omega]
      have hl := Finset.sum_le_sum_of_subset (f := id) hs
      simp [show 1 ≠ x by omega, ← sigma_one_apply] at hl
      rw [Function.iterate_succ_apply']
      change 1 < σ 1 x - 1
      omega
  have avoid (i : ℕ) : ¬ (3 ∣ σ 1 (f^[i] n) ∨ 4 ∣ σ 1 (f^[i] n)) := by
    intro hd
    have hn0 : f^[i] n ≠ 0 := by have := hgt i; omega
    have hp := sigma_pos 1 _ hn0
    have ht : (f^[i + 1] n) % 3 = 2 ∨ (f^[i + 1] n) % 4 = 3 := by
      rw [Function.iterate_succ_apply']
      change (σ 1 (f^[i] n) - 1) % 3 = 2 ∨ (σ 1 (f^[i] n) - 1) % 4 = 3
      omega
    obtain ⟨j, hj⟩ := hits_of_trap h1 ht
    exact hc (j + (i + 1)) (by rwa [Function.iterate_add_apply])
  obtain ⟨i, hsq⟩ := h2 n hn (by
    intro i a b hab hcop
    by_contra hr
    apply avoid i
    change f^[i] n = a * b at hab
    rw [hab, isMultiplicative_sigma.map_mul_of_coprime hcop]
    exact (sigma_of_nonresidue hr).imp (fun h => dvd_mul_of_dvd_left h _)
      (fun h => dvd_mul_of_dvd_left h _))
  exact avoid i (squarefree_composite_sigma (hgt i) hsq (hc i))

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2
