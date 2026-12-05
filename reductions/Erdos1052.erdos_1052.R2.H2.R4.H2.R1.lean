import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4

/-!
For fixed k, write B = 2^(2^k). On odd indices the normalized quotient
(B^d+1)/(B+1) preserves divisibility. Both tests descend to divisors:
the expansion test cancels the complementary factor using f(n) ≥ n,
and the marked test uses positivity of g on that factor.

Consequently it suffices to bound the passing prime indices, and to
find one failing index on each odd prime-power tower. These need no
information about indices having two or more distinct prime factors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ k : ℕ, {p : ℕ | p.Prime ∧ Odd p ∧
      let x := (2^((2^k)*p) + 1) / (2^(2^k : ℕ) + 1)
      (∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
        (∀ q, Nat.Prime q → 3 ≤ q → f q ≤ f (1+q)) →
        f x ≤ 2 * f c * x) ∧
      (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
        (∀ q, Nat.Prime q → 3 ≤ q →
          g q ≤ (if q = r then 2 else 1) * g (1+q)) →
        g x ≤ 2 * g c)}.Finite

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ k p : ℕ, p.Prime → Odd p → ∃ e : ℕ,
      let x := (2^((2^k)*(p^e)) + 1) / (2^(2^k : ℕ) + 1)
      ¬ ((∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
        (∀ q, Nat.Prime q → 3 ≤ q → f q ≤ f (1+q)) →
        f x ≤ 2 * f c * x) ∧
      (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
        (∀ q, Nat.Prime q → 3 ≤ q →
          g q ≤ (if q = r then 2 else 1) * g (1+q)) →
        g x ≤ 2 * g c))

theorem odd_cofactor_dvd {B m d : ℕ} (hd : Odd d) (hm : m ∣ d) :
    (B^m+1)/(B+1) ∣ (B^d+1)/(B+1) := by
  obtain ⟨t, rfl⟩ := hm
  have ht := hd.of_dvd_nat (dvd_mul_left t m)
  have hbase : B+1 ∣ B^m+1 := by
    simpa only [one_pow] using (hd.of_dvd_nat (dvd_mul_right m t)).nat_add_dvd_pow_add_pow B 1
  have hstep : B^m+1 ∣ B^(m*t)+1 := by
    simpa only [pow_mul, one_pow] using ht.nat_add_dvd_pow_add_pow (B^m) 1
  obtain ⟨u, hu⟩ := hstep
  rw [hu, Nat.mul_comm (B^m+1) u, Nat.mul_div_assoc u hbase]
  exact dvd_mul_left _ _

theorem tests_descend {c x y : ℕ} (hy : 0 < y) (hxy : x ∣ y)
    (h : (∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
        (∀ q, Nat.Prime q → 3 ≤ q → f q ≤ f (1+q)) →
        f y ≤ 2 * f c * y) ∧
      (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
        (∀ q, Nat.Prime q → 3 ≤ q →
          g q ≤ (if q = r then 2 else 1) * g (1+q)) →
        g y ≤ 2 * g c)) :
    (∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
        (∀ q, Nat.Prime q → 3 ≤ q → f q ≤ f (1+q)) →
        f x ≤ 2 * f c * x) ∧
      (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
        (∀ q, Nat.Prime q → 3 ≤ q →
          g q ≤ (if q = r then 2 else 1) * g (1+q)) →
        g x ≤ 2 * g c) := by
  obtain ⟨t, rfl⟩ := hxy
  have ht : 0 < t := Nat.pos_of_ne_zero (fun e => by simp [e] at hy)
  constructor
  · intro f htwo hdom hstep
    have hle := h.1 f htwo hdom hstep
    rw [map_mul, ← mul_assoc] at hle
    exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left (f x) (hdom t)).trans hle) ht
  · intro r g htwo hpos hstep
    have hle := h.2 r g htwo hpos hstep
    rw [map_mul] at hle
    exact (Nat.le_mul_of_pos_right _ (hpos t ht)).trans hle

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4.H2 := by
  classical
  intro hprimes htower c hc hpower k
  let X := fun d : ℕ => (2^((2^k)*d) + 1) / (2^(2^k : ℕ) + 1)
  let Pass := fun d : ℕ =>
    let x := X d
    (∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
        (∀ q, Nat.Prime q → 3 ≤ q → f q ≤ f (1+q)) →
        f x ≤ 2 * f c * x) ∧
      (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
        (∀ q, Nat.Prime q → 3 ≤ q →
          g q ≤ (if q = r then 2 else 1) * g (1+q)) →
        g x ≤ 2 * g c)
  change {d : ℕ | Odd d ∧ Pass d}.Finite
  have descend {d m : ℕ} (hd : Odd d) (hm : m ∣ d) (h : Pass d) : Pass m := by
    have hdiv : X m ∣ X d := by
      simpa only [X, pow_mul] using odd_cofactor_dvd (B := 2^(2^k : ℕ)) hd hm
    have hpos : 0 < X d := by
      apply Nat.div_pos _ (by positivity)
      exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide)
        (Nat.le_mul_of_pos_right _ hd.pos)) 1
    exact tests_descend hpos hdiv h
  have hfinite : {p : ℕ | p.Prime ∧ Odd p ∧ Pass p}.Finite := hprimes c hc hpower k
  let S := hfinite.toFinset
  have fails (p : ℕ) (hp : p ∈ S) : ∃ e : ℕ, ¬ Pass (p^e) :=
    let h := hfinite.mem_toFinset.mp hp
    htower c hc hpower k p h.1 h.2.1
  let E (p : ℕ) := if hp : p ∈ S then (fails p hp).choose else 0
  have hE (p : ℕ) (hp : p ∈ S) : ¬ Pass (p^(E p)) := by
    simpa only [E, dif_pos hp] using (fails p hp).choose_spec
  apply (Set.finite_Iic (∏ p ∈ S, p^(E p))).subset
  intro d hd
  obtain ⟨hodd, hpass⟩ := hd
  have hsub : d.primeFactors ⊆ S := by
    intro p hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact hfinite.mem_toFinset.mpr ⟨hprime, hodd.of_dvd_nat hdvd, descend hodd hdvd hpass⟩
  calc
    d = ∏ p ∈ d.primeFactors, p^d.factorization p :=
      Nat.prod_primeFactors_pow_factorization hodd.pos.ne'
    _ ≤ ∏ p ∈ d.primeFactors, p^(E p) := by
      apply Finset.prod_le_prod' (fun p hp => ?_)
      have hprime := Nat.prime_of_mem_primeFactors hp
      apply Nat.pow_le_pow_right hprime.pos
      by_contra! hlt
      have hdvd := (hprime.pow_dvd_iff_le_factorization hodd.pos.ne').mpr hlt.le
      exact hE p (hsub hp) (descend hodd hdvd hpass)
    _ ≤ ∏ p ∈ S, p^(E p) := by
      apply Finset.prod_le_prod_of_subset_of_one_le' hsub
      intro p hp _
      exact Nat.one_le_pow _ _ (hfinite.mem_toFinset.mp hp).1.pos

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1
