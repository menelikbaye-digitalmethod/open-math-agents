import OMAReductions.R_Erdos828_erdos_828_R1
import Mathlib

/-!
# One-prime completion for Erdős 828

For an odd cofactor u > max(1, |a|), any solution n = up whose last prime
p exceeds every prime divisor of u must have

  D = φ(u) − (u mod φ(u)),   p = 1 + (u+a)/D.

The division is exact. Conversely, when the computed p is prime and larger
than every prime dividing u, up is a solution. The theorem parent_iff_children
shows that the two unbounded-cofactor assertions recover the registered problem.

Bhattacharjee gives the squarefree, unit-shift completion criterion in
Proposition 9.2 and Corollary 9.3 of the Lehmer manuscript (commit 0cccef6b11f5
of creelie/eLhmr). See also Pomerance, “On composite n for which φ(n) divides
n−1, II”, Pacific Journal of Mathematics 69 (1977), on the regular exceptions.
The registered parent is reduction #2075 by @jagong-cmu.
-/

namespace OMA.R_Erdos828_erdos_828_R1_H2_R1

namespace ShiftCofactor

/-- The last-prime divisor condition holds at both positive and negative shifts. -/
theorem predecessor_dvd {a : ℤ} {u p : ℕ} (hp : p.Prime) (hc : u.Coprime p)
    (hit : (↑((u*p).totient) : ℤ) ∣ (↑(u*p) : ℤ)+a) :
    (↑(p-1 : ℕ) : ℤ) ∣ (u:ℤ)+a := by
  rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul] at hit
  have full := (dvd_mul_left (↑(p-1 : ℕ):ℤ) (↑u.totient:ℤ)).trans hit
  have mult : (↑(p-1 : ℕ):ℤ) ∣ (u:ℤ)*↑(p-1 : ℕ) := dvd_mul_left _ _
  have div := dvd_sub full mult
  rw [Nat.cast_sub hp.one_le,Nat.cast_one] at div ⊢
  have eq : (u:ℤ)*(p:ℤ)+a - (u:ℤ)*((p:ℤ)-1) = (u:ℤ)+a := by ring
  simpa only [eq] using div

/-- A zero remainder would give exactly a regular shift; all other cases bound the last prime. -/
theorem bound {a : ℤ} {u p : ℕ} (hu : 0 < u) (hp : p.Prime) (hc : u.Coprime p)
    (hnr : ¬(a=0 ∨ ∃ m : ℕ, 0 < m ∧ m.totient ∣ m ∧ a = -(m : ℤ)))
    (hit : (↑((u*p).totient) : ℤ) ∣ (↑(u*p) : ℤ)+a) :
    (u:ℤ)+a ≠ 0 ∧ p≤u+a.natAbs+1 := by
  have ne : (u:ℤ)+a ≠ 0 := by
    intro zero
    have ha : a = -(u:ℤ) := by omega
    apply hnr
    refine Or.inr ⟨u,hu,?_,ha⟩
    rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul, ha] at hit
    have eq : (u:ℤ)*(p:ℤ)+ -(u:ℤ)=(u:ℤ)*↑(p-1:ℕ) := by
      rw [Nat.cast_sub hp.one_le,Nat.cast_one]
      ring
    rw [eq] at hit
    have pn : (↑(p-1:ℕ):ℤ) ≠ 0 := by exact_mod_cast (Nat.sub_ne_zero_of_lt hp.one_lt)
    exact Int.natCast_dvd_natCast.mp ((mul_dvd_mul_iff_right pn).mp hit)
  have div := Int.natCast_dvd.mp (predecessor_dvd hp hc hit)
  have lower := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) div
  have upper := Int.natAbs_add_le (u:ℤ) a
  rw [Int.natAbs_natCast] at upper
  exact ⟨ne,by omega⟩

theorem product_bound {a : ℤ} {u p : ℕ} (hu : 0 < u) (hp : p.Prime) (hc : u.Coprime p)
    (hnr : ¬(a=0 ∨ ∃ m : ℕ, 0 < m ∧ m.totient ∣ m ∧ a = -(m : ℤ)))
    (hit : (↑((u*p).totient) : ℤ) ∣ (↑(u*p) : ℤ)+a) :
    u*p ≤ u*(u+a.natAbs+1) :=
  Nat.mul_le_mul_left _ (bound hu hp hc hnr hit).2

end ShiftCofactor

namespace E828Proof

/-- A common divisor of the input and its totient divides the absolute shift. -/
theorem common_dvd_shift {a : ℤ} {n d : ℕ}
    (dn : d ∣ n) (dφ : d ∣ n.totient) (hit : (n.totient : ℤ) ∣ (n : ℤ) + a) :
    d ∣ a.natAbs := by
  apply Int.natCast_dvd.mp
  have h := dvd_sub ((Int.natCast_dvd_natCast.mpr dφ).trans hit) (Int.natCast_dvd_natCast.mpr dn)
  simpa using h

/-- The quotient of n by its squarefree radical divides the absolute shift. -/
theorem repeated_part_dvd {a : ℤ} {n : ℕ} (hit : (n.totient : ℤ) ∣ (n : ℤ) + a) :
    (n / ∏ p ∈ n.primeFactors, p) ∣ a.natAbs := by
  apply common_dvd_shift (n := n) _ _ hit
  · exact ⟨_, (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)).symm⟩
  · exact ⟨_, Nat.totient_eq_div_primeFactors_mul n⟩

/-- A repeated prime of any solution divides the absolute shift. -/
theorem square_prime_dvd_shift {a : ℤ} {n p : ℕ} (hp : p.Prime) (sq : p^2 ∣ n)
    (hit : (n.totient : ℤ) ∣ (n : ℤ) + a) : p ∣ a.natAbs := by
  apply common_dvd_shift ((dvd_pow_self p (by decide : 2 ≠ 0)).trans sq) _ hit
  apply dvd_trans _ (Nat.totient_dvd_of_dvd sq)
  rw [Nat.totient_prime_pow_succ hp 1, pow_one]
  exact dvd_mul_right _ _

/-- The totient is even beyond 2, so an odd shift requires odd n. -/
theorem odd_solution {a : ℤ} {n : ℕ} (ha : Odd a) (hn : 2 < n)
    (hit : (n.totient : ℤ) ∣ (n : ℤ) + a) : Odd n := by
  have ed : (2 : ℤ) ∣ (n : ℤ)+a :=
    (Int.natCast_dvd_natCast.mpr (even_iff_two_dvd.mp (Nat.totient_even hn))).trans hit
  obtain ⟨j, hj⟩ := ed
  obtain ⟨k, hk⟩ := ha
  exact Nat.odd_iff.mpr (by omega)

/-- If all primes in the support are bounded, the solution itself is bounded. -/
theorem bounded_support {a : ℤ} {n M : ℕ} (ha : a ≠ 0)
    (hit : (n.totient : ℤ) ∣ (n : ℤ) + a) (small : ∀ q ∈ n.primeFactors, q ≤ M) :
    n ≤ a.natAbs * M.factorial := by
  have rad : (∏ p ∈ n.primeFactors, p) ∣ M.factorial := by
    apply (Nat.prod_primeFactors_dvd_iff (Nat.factorial_ne_zero _)).mpr
    intro q hq
    have qp := Nat.prime_of_mem_primeFactors hq
    exact Nat.mem_primeFactors.mpr ⟨qp, Nat.dvd_factorial qp.pos (small _ hq), Nat.factorial_ne_zero _⟩
  have e := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (repeated_part_dvd hit)
  have r := Nat.le_of_dvd (Nat.factorial_pos M) rad
  simpa only [Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)] using Nat.mul_le_mul e r

/-- Every infinite family for an odd, nonregular shift has arbitrarily large odd cofactors
whose deleted largest prime occurs exactly once in the solution. -/
theorem unbounded_decomposition {a : ℤ} (ha : Odd a) (hnr : ¬ (a = 0 ∨ ∃ m : ℕ, 0 < m ∧ m.totient ∣ m ∧ a = -(m : ℤ)))
    (hinf : Set.Infinite {n : ℕ | (n.totient : ℤ) ∣ (n : ℤ) + a}) (B : ℕ) :
    ∃ u p : ℕ, B < u ∧ a.natAbs < u ∧ 1 < u ∧ Odd u ∧ p.Prime ∧
      (∀ q ∈ u.primeFactors, q < p) ∧
      ((u*p).totient : ℤ) ∣ ((u*p : ℕ) : ℤ) + a := by
  classical
  let M := B + 2 * a.natAbs + 3
  have a0 : a ≠ 0 := fun h => hnr (Or.inl h)
  obtain ⟨n, hit, hn⟩ := Set.Infinite.exists_gt hinf (max 2 (a.natAbs * M.factorial))
  change (n.totient : ℤ) ∣ (n : ℤ) + a at hit
  have n2 : 2 < n := lt_of_le_of_lt (le_max_left _ _) hn
  have large : ∃ q ∈ n.primeFactors, M < q := by
    by_contra! allsmall
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) hn)) (bounded_support a0 hit allsmall)
  obtain ⟨q, hq, qlarge⟩ := large
  let p := n.primeFactors.max' ⟨q, hq⟩
  have pmem : p ∈ n.primeFactors := n.primeFactors.max'_mem _
  have pbig : M < p := lt_of_lt_of_le qlarge (Finset.le_max' _ _ hq)
  obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp pmem
  obtain ⟨u, hnu⟩ := divides
  have hnup : n = u*p := hnu.trans (Nat.mul_comm _ _)
  have un0 : 0 < u := by
    by_contra! h
    have : u = 0 := by omega
    simp [this] at hnup
    omega
  have simple : ¬ p ∣ u := by
    intro h
    have square : p^2 ∣ n := by
      rw [hnup, pow_two]
      exact mul_dvd_mul h dvd_rfl
    have upper := Nat.le_of_dvd (Int.natAbs_pos.mpr a0) (square_prime_dvd_shift prime square hit)
    dsimp [M] at pbig
    omega
  have cop : u.Coprime p := Nat.coprime_comm.mp (prime.coprime_iff_not_dvd.mpr simple)
  have done : ((u*p).totient : ℤ) ∣ ((u*p : ℕ) : ℤ)+a := hnup ▸ hit
  have bound := (ShiftCofactor.bound un0 prime cop hnr done).2
  have oddn := odd_solution ha n2 hit
  rw [hnup, Nat.odd_mul] at oddn
  refine ⟨u, p, ?_, ?_, ?_, oddn.1, prime, ?_, done⟩
  · dsimp [M] at pbig
    omega
  · dsimp [M] at pbig
    omega
  · dsimp [M] at pbig
    omega
  · intro s hs
    obtain ⟨sp, su, _⟩ := Nat.mem_primeFactors.mp hs
    have sn : s ∣ n := hnup ▸ su.trans (dvd_mul_right _ _)
    have le : s ≤ p := Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨sp, sn, by omega⟩)
    exact lt_of_le_of_ne le fun eq => simple (eq ▸ su)

end E828Proof

namespace E828Proof

/-- Omitting factors from the telescoping product of q/(q-1), for 3 ≤ q ≤ m,
leaves a product at most m/2. -/
private lemma product_telescope (m : ℕ) (hm : 2 ≤ m) :
    ∀ S : Finset ℕ, (∀ q ∈ S, 3 ≤ q ∧ q ≤ m) →
      2 * (∏ q ∈ S, q) ≤ m * ∏ q ∈ S, (q - 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro S hs
    have hempty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ by
      have := hs q hq
      omega
    simp [hempty]
  | succ m _ ih =>
    intro S hs
    by_cases hit : m + 1 ∈ S
    · have h := ih (S.erase (m + 1)) fun q hq ↦ by
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
        obtain ⟨hl, hr⟩ := hs q hmem
        exact ⟨hl, by omega⟩
      rw [← Finset.mul_prod_erase S (fun q : ℕ ↦ q) hit,
        ← Finset.mul_prod_erase S (fun q : ℕ ↦ q - 1) hit]
      simpa only [Nat.add_sub_cancel, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
        Nat.mul_le_mul_left (m + 1) h
    · have h := ih S fun q hq ↦ by
        obtain ⟨hl, hr⟩ := hs q hq
        have hn : q ≠ m + 1 := fun eq ↦ hit (eq ▸ hq)
        exact ⟨hl, by omega⟩
      exact h.trans (Nat.mul_le_mul_right _ (Nat.le_succ m))

lemma prime_estimate {u p : ℕ} (hu : 1 < u) (ou : Odd u) (hp : p.Prime)
    (op : Odd p) (largest : ∀ q ∈ u.primeFactors, q < p) :
    2 * u ≤ (p - 1) * u.totient := by
  have hp3 : 2 ≤ p - 1 := by
    obtain ⟨k, hk⟩ := op
    have := hp.two_le
    omega
  have qlower (q : ℕ) (hq : q ∈ u.primeFactors) : 3 ≤ q := by
    have hprime := (Nat.prime_of_mem_primeFactors hq).two_le
    by_contra! h
    have eq : q = 2 := by omega
    have hdiv := Nat.dvd_of_mem_primeFactors hq
    rw [eq] at hdiv
    obtain ⟨j, hj⟩ := ou
    omega
  have ratio := product_telescope (p - 1) hp3 u.primeFactors fun q hq ↦
    ⟨qlower q hq, by have := largest q hq; omega⟩
  let A := ∏ q ∈ u.primeFactors, q
  let B := ∏ q ∈ u.primeFactors, (q - 1)
  have eqn : u.totient * A = u * B := Nat.totient_mul_prod_primeFactors u
  have hB : 0 < B := Finset.prod_pos fun q hq ↦ by have := qlower q hq; omega
  have hφ : 0 < u.totient := Nat.totient_pos.mpr (by omega)
  apply Nat.le_of_mul_le_mul_right _ hB
  calc
    (2 * u) * B = 2 * (u * B) := by ring
    _ = u.totient * (2 * A) := by rw [← eqn]; ring
    _ ≤ u.totient * ((p - 1) * B) := (mul_le_mul_iff_of_pos_left hφ).mpr ratio
    _ = ((p - 1) * u.totient) * B := by ring


/-- If a positive increment smaller than `h*t` makes `u*h+z` divisible by `h*t`,
then the increment divided by `h` reaches the next multiple of `t` above `u`. -/
lemma completion_increment {u h t : ℕ} {z : ℤ} (hh : 0 < h) (ht : 0 < t)
    (positive : 0 < z) (small : z < (h : ℤ) * t)
    (solution : ((h : ℤ) * t) ∣ (u : ℤ) * h + z) :
    z = (h : ℤ) * (t - u % t : ℕ) := by
  obtain ⟨w, sw⟩ := solution
  have hp : (0 : ℤ) < h := by exact_mod_cast hh
  have tp : (0 : ℤ) < t := by exact_mod_cast ht
  have rem_lt : ((u % t : ℕ) : ℤ) < t := by exact_mod_cast Nat.mod_lt u ht
  have rem_nonneg : (0 : ℤ) ≤ (u % t : ℕ) := by exact_mod_cast Nat.zero_le _
  have decomp : ((u % t : ℕ) : ℤ) + (t : ℤ) * (u / t : ℕ) = u := by
    exact_mod_cast Nat.mod_add_div u t
  have eqn : z = (h : ℤ) * ((t : ℤ) * w - u) := by linarith only [sw]
  have diff_pos : 0 < (t : ℤ) * w - u := by
    by_contra! no
    have := mul_nonpos_of_nonneg_of_nonpos hp.le no
    linarith only [this, eqn, positive]
  have diff_lt : (t : ℤ) * w - u < t := by
    by_contra! no
    have := mul_le_mul_of_nonneg_left no hp.le
    linarith only [this, eqn, small]
  have lo : ((u / t : ℕ) : ℤ) < w := by
    by_contra! no
    have := mul_le_mul_of_nonneg_left no tp.le
    linarith only [this, decomp, rem_nonneg, diff_pos]
  have hi : w < ((u / t : ℕ) : ℤ) + 2 := by
    by_contra! no
    have := mul_le_mul_of_nonneg_left no tp.le
    linarith only [this, decomp, rem_lt, diff_lt]
  have quotient : w = ((u / t : ℕ) : ℤ) + 1 := by omega
  rw [eqn, Nat.cast_sub (Nat.mod_lt u ht).le]
  congr 1
  rw [quotient]
  linarith only [decomp]

/-- The totient gap determines the sole possible completing prime for a large odd cofactor. -/
lemma necessary {a : ℤ} {u p : ℕ} (hu : 1 < u) (odd_u : Odd u)
    (hp : p.Prime) (largest : ∀ q ∈ u.primeFactors, q < p)
    (large : a.natAbs < u) (solution : ((u * p).totient : ℤ) ∣ ((u * p : ℕ) : ℤ) + a) :
    let s := ((u : ℤ) + a).toNat
    let d := u.totient - u % u.totient
    let l := 1 + s / d
    p = l ∧ d ∣ s ∧ l.Prime ∧ ∀ q ∈ u.primeFactors, q < l := by
  have hu0 : u ≠ 0 := by omega
  have ht : 0 < u.totient := Nat.totient_pos.mpr (by omega)
  have qprime := Nat.minFac_prime (ne_of_gt hu)
  have qmem : u.minFac ∈ u.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨qprime, Nat.minFac_dvd u, by omega⟩
  have qlt := largest _ qmem
  have odd_p := hp.odd_of_ne_two (by have := qprime.two_le; omega)
  have estimate := prime_estimate hu odd_u hp odd_p largest
  have hp1 := hp.one_lt
  have hpred : 0 < p - 1 := by omega
  have hpnd : ¬ p ∣ u := by
    intro dv
    exact (lt_irrefl p) (largest p (Nat.mem_primeFactors.mpr ⟨hp, dv, hu0⟩))
  have pp : (↑(p - 1) : ℤ) + 1 = p := by omega
  have bound : |a| < (u : ℤ) := by simpa only [Int.natCast_natAbs] using (show (a.natAbs : ℤ) < u by exact_mod_cast large)
  obtain ⟨an, ap⟩ := abs_lt.mp bound
  have positive : 0 < (u : ℤ) + a := by omega
  have small : (u : ℤ) + a < ((p - 1 : ℕ) : ℤ) * u.totient := by
    have est : 2 * (u : ℤ) ≤ ((p - 1 : ℕ) : ℤ) * u.totient := by exact_mod_cast estimate
    linarith only [est, ap]
  have phi : (u*p).totient = (p-1)*u.totient := by
    rw [Nat.mul_comm u p, Nat.totient_mul_of_prime_of_not_dvd hp hpnd]
  rw [phi, Nat.cast_mul, Nat.cast_mul] at solution
  have rhs : (u : ℤ) * p + a = (u : ℤ) * (p - 1 : ℕ) + ((u : ℤ) + a) := by
    conv_lhs => rw [← pp]
    ring
  rw [rhs] at solution
  have inc := completion_increment hpred ht positive small solution
  let s := ((u : ℤ) + a).toNat
  let d := u.totient - u % u.totient
  let l := 1 + s / d
  change p = l ∧ d ∣ s ∧ l.Prime ∧ ∀ q ∈ u.primeFactors, q < l
  have natural_eq : s = (p - 1) * d := by
    unfold s
    rw [inc, ← Nat.cast_mul]
    rfl
  have gpos : 0 < d := Nat.sub_pos_of_lt (Nat.mod_lt u ht)
  have determined : p = l := by
    rw [show l = 1 + s / d from rfl, natural_eq, Nat.mul_div_cancel _ gpos]
    omega
  refine ⟨determined, ?_, determined ▸ hp, ?_⟩
  · rw [natural_eq]
    exact dvd_mul_left _ _
  · simpa only [← determined] using largest

end E828Proof

namespace E828Proof

theorem gap_identity {u : ℕ} (hu : 0 < u) :
    u + (u.totient - u % u.totient) = u.totient * (1 + u / u.totient) := by
  have rem := Nat.mod_lt u (Nat.totient_pos.mpr hu)
  have eqn := Nat.mod_add_div u u.totient
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- D is the distance to the next strictly larger multiple of φ(u).
The exact division by D reconstructs a solution when the resulting p is prime. -/
theorem sufficient {a : ℤ} {u d p : ℕ} (large : a.natAbs < u)
    (gap_eq : d = u.totient - u % u.totient)
    (prime_eq : p = 1 + ((u : ℤ) + a).toNat / d)
    (dv : d ∣ ((u : ℤ) + a).toNat) (prime : p.Prime)
    (largest : ∀ q ∈ u.primeFactors, q < p) :
    ((u * p).totient : ℤ) ∣ ((u * p : ℕ) : ℤ) + a := by
  let k := ((u : ℤ) + a).toNat / d
  let c := 1 + u / u.totient
  have hgap : u + d = u.totient * c := gap_eq ▸ gap_identity (by omega)
  have nonneg : 0 ≤ (u : ℤ) + a := by
    have h := Int.le_natAbs (a := -a)
    rw [Int.natAbs_neg] at h
    omega
  have castGap : (u : ℤ) + (d : ℤ) = (u.totient : ℤ) * (c : ℤ) := by exact_mod_cast hgap
  have eqn : d * k = ((u : ℤ) + a).toNat := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel dv)
  have product : (d : ℤ) * (k : ℤ) = (u : ℤ) + a := by
    rw [← Int.toNat_of_nonneg nonneg]
    exact_mod_cast eqn
  have nd : ¬ p ∣ u := fun h =>
    (Nat.lt_irrefl _) (largest _ (Nat.mem_primeFactors.mpr ⟨prime, h, by omega⟩))
  have tot : (u * p).totient = k * u.totient := by
    rw [Nat.mul_comm u, Nat.totient_mul_of_prime_of_not_dvd prime nd, prime_eq]
    simp [k]
  refine ⟨(c : ℤ), ?_⟩
  rw [tot, prime_eq]
  change ((u * (1+k) : ℕ) : ℤ) + a = ((k*u.totient:ℕ):ℤ) * (c:ℤ)
  push_cast
  linear_combination (k : ℤ) * castGap - product

/-- Any cofactor u of a solution has gcd(u,φ(u)) dividing the shift. -/
theorem cofactor_gcd_dvd_shift {a : ℤ} {u n : ℕ} (un : u ∣ n)
    (hit : (n.totient : ℤ) ∣ (n : ℤ) + a) : u.gcd u.totient ∣ a.natAbs := by
  let g := u.gcd u.totient
  have gn : g ∣ n := (Nat.gcd_dvd_left u _).trans un
  have gf : g ∣ n.totient := (Nat.gcd_dvd_right u _).trans (Nat.totient_dvd_of_dvd un)
  have gn' : (g : ℤ) ∣ (n : ℤ) := by exact_mod_cast gn
  have gf' : (g : ℤ) ∣ (n.totient : ℤ) := by exact_mod_cast gf
  apply Int.ofNat_dvd_left.mp
  simpa only [add_sub_cancel_left] using dvd_sub (gf'.trans hit) gn'

theorem odd_large_exclusion {a : ℤ} (odd : Odd a) (large : 1 < a.natAbs) :
    ¬ (a = 0 ∨ ∃ m : ℕ, 0 < m ∧ m.totient ∣ m ∧ a = -(m : ℤ)) := by
  rintro (rfl | ⟨m, hm, hd, rfl⟩)
  · simp at large
  · have mlarge : 1 < m := by simpa using large
    have om : Odd m := by
      obtain ⟨k, hk⟩ := odd
      exact Nat.odd_iff.mpr (by omega)
    obtain ⟨k, hk⟩ := om
    have h2 : 2 < m := by omega
    have even := (Nat.totient_even h2).two_dvd
    have := even.trans hd
    omega

end E828Proof

namespace E828Proof

/-- A repeated prime would divide both the prefix and its totient. -/
theorem squarefree_of_coprime_totient {u : ℕ} (h : u.Coprime u.totient) : Squarefree u := by
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  intro p hp hsq
  have ht := Nat.totient_dvd_of_dvd hsq
  have phi : (p * p).totient = p * (p - 1) := by
    simpa only [pow_succ, pow_zero, one_mul] using Nat.totient_prime_pow_succ hp 1
  rw [phi] at ht
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p, hp, (dvd_mul_right p p).trans hsq, (dvd_mul_right p _).trans ht⟩) h

end E828Proof

namespace E828Proof

/-- The totient of a doubled index always divides twice the original totient. -/
theorem totient_double_dvd (n : ℕ) : (2 * n).totient ∣ 2 * n.totient := by
  rcases n.even_or_odd with h | h
  · rw [Nat.totient_two_mul_of_even h]
  · rw [Nat.totient_two_mul_of_odd h]
    exact dvd_mul_left _ _

/-- Doubling the index injects the solutions for a into those for 2a. -/
theorem double_solutions {a : ℤ}
    (h : Set.Infinite {n : ℕ | (n.totient : ℤ) ∣ (n : ℤ) + a}) :
    Set.Infinite {n : ℕ | (n.totient : ℤ) ∣ (n : ℤ) + 2 * a} := by
  apply Set.infinite_of_injOn_mapsTo (f := fun n : ℕ => 2 * n) ?_ ?_ h
  · intro x _ y _ eq
    change 2 * x = 2 * y at eq
    omega
  · intro n sol
    change (n.totient : ℤ) ∣ (n : ℤ) + a at sol
    change ((2 * n).totient : ℤ) ∣ ((2 * n : ℕ):ℤ) + 2 * a
    have step : ((2 * n).totient : ℤ) ∣ 2*(n.totient : ℤ) := by
      exact_mod_cast totient_double_dvd n
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_add] using
      step.trans (mul_dvd_mul_left (2 : ℤ) sol)

/-- If the doubled shift lies outside the known cases, so does the original. -/
theorem nonregular_half {a : ℤ}
    (h : ¬ (2 * a = 0 ∨ ∃ m : ℕ, 0 < m ∧ m.totient ∣ m ∧ 2 * a = -(m : ℤ))) :
    ¬ (a = 0 ∨ ∃ m : ℕ, 0 < m ∧ m.totient ∣ m ∧ a = -(m : ℤ)) := by
  intro reg
  apply h
  rcases reg with eq | ⟨m, hm, d, eq⟩
  · exact Or.inl (by rw [eq, mul_zero])
  · refine Or.inr ⟨2 * m, by omega, (totient_double_dvd m).trans (Nat.mul_dvd_mul_left 2 d), ?_⟩
    rw [eq]
    push_cast
    ring

/-- Repeated halving reduces the conjecture to the shift +1 and odd shifts
of larger absolute value. The shift −1 has known witness m=1. -/
theorem all_shifts
    (one : Set.Infinite {n : ℕ | (n.totient : ℤ) ∣ (n : ℤ) + 1})
    (odds : ∀ a : ℤ, Odd a → 1 < a.natAbs →
      ¬ (a = 0 ∨ ∃ m : ℕ, 0 < m ∧ m.totient ∣ m ∧ a = -(m : ℤ)) →
      Set.Infinite {n : ℕ | (n.totient : ℤ) ∣ (n : ℤ) + a}) :
    OMA.R_Erdos828_erdos_828_R1.H2 := by
  intro a ha
  have all (k : ℕ) : ∀ b : ℤ, b.natAbs = k →
      ¬ (b = 0 ∨ ∃ m : ℕ, 0 < m ∧ m.totient ∣ m ∧ b = -(m : ℤ)) →
      Set.Infinite {n : ℕ | (n.totient : ℤ) ∣ (n : ℤ) + b} := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro b size nonregular_b
      have nz : b ≠ 0 := fun e => nonregular_b (Or.inl e)
      rcases b.even_or_odd with ⟨c, eq⟩ | odd
      · have twice : b = 2 * c := by omega
        have nc : c ≠ 0 := fun e => nz (by rw [twice, e, mul_zero])
        have pos := Int.natAbs_pos.mpr nc
        have scale := congrArg Int.natAbs twice
        rw [Int.natAbs_mul] at scale
        change b.natAbs = 2 * c.natAbs at scale
        have lt : c.natAbs < k := by omega
        rw [twice] at nonregular_b ⊢
        exact double_solutions (ih c.natAbs lt c rfl (nonregular_half nonregular_b))
      · by_cases large : 1 < b.natAbs
        · exact odds b odd large nonregular_b
        · have pos := Int.natAbs_pos.mpr nz
          rcases Int.natAbs_eq_iff.mp (show b.natAbs = 1 by omega) with eq | eq
          · simpa only [eq, Int.natCast_one] using one
          · exact False.elim (nonregular_b (Or.inr ⟨1, by decide, by decide, eq⟩))
  exact all a.natAbs a rfl ha

theorem one_nonregular :
    ¬ ((1 : ℤ) = 0 ∨ ∃ m : ℕ, 0 < m ∧ m.totient ∣ m ∧ (1 : ℤ) = -(m : ℤ)) := by
  rintro (impossible | ⟨m, _, _, eq⟩)
  · omega
  · omega

/-- The two odd-shift assertions jointly characterize the registered open child. -/
theorem all_shifts_iff : OMA.R_Erdos828_erdos_828_R1.H2 ↔
    (Set.Infinite {n : ℕ | (n.totient : ℤ) ∣ (n : ℤ) + 1}) ∧
    ∀ a : ℤ, Odd a → 1 < a.natAbs →
      ¬ (a = 0 ∨ ∃ m : ℕ, 0 < m ∧ m.totient ∣ m ∧ a = -(m : ℤ)) →
      Set.Infinite {n : ℕ | (n.totient : ℤ) ∣ (n : ℤ) + a} :=
  ⟨fun h => ⟨h 1 one_nonregular, fun a _ _ hn => h a hn⟩,
    fun h => all_shifts h.1 h.2⟩

end E828Proof

open E828Proof

/-- Find arbitrarily large odd squarefree cofactors u for shift +1. The
candidate last prime p is computed from u, and the division must be exact. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ u : ℕ, B < u ∧ 1 < u ∧ Odd u ∧ Squarefree u ∧ u.Coprime u.totient ∧
    let d := u.totient - u % u.totient
    let s := ((u : ℤ) + 1).toNat
    let p := 1 + s / d
    d ∣ s ∧ p.Prime ∧ ∀ q ∈ u.primeFactors, q < p

/-- For odd signed shifts of larger absolute value the cofactor can have
repeated prime factors. It obeys a gcd restriction and the same exact test. -/
def H2 : Prop :=
  ∀ a : ℤ, Odd a → 1 < a.natAbs → ∀ B : ℕ, ∃ u : ℕ,
    B < u ∧ a.natAbs < u ∧ Odd u ∧ (u.gcd u.totient ∣ a.natAbs) ∧
    let d := u.totient - u % u.totient
    let s := ((u : ℤ) + a).toNat
    let p := 1 + s / d
    d ∣ s ∧ p.Prime ∧ ∀ q ∈ u.primeFactors, q < p

theorem main : H1 → H2 → OMA.R_Erdos828_erdos_828_R1.H2 := by
  intro h₁ h₂
  apply all_shifts
  · apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨u, bound, hu, _, _, _, exactDiv, prime, largest⟩ := h₁ B
    let d := u.totient - u % u.totient
    let p := 1 + ((u : ℤ) + 1).toNat / d
    exact ⟨u*p, sufficient (a := 1) (u := u) (d := d) (p := p) hu rfl rfl exactDiv prime largest,
      bound.trans_le (Nat.le_mul_of_pos_right _ prime.pos)⟩
  · intro a odd large _
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨u, bound, hu, _, _, exactDiv, prime, largest⟩ := h₂ a odd large B
    let d := u.totient - u % u.totient
    let p := 1 + ((u : ℤ) + a).toNat / d
    exact ⟨u*p, sufficient (a := a) (u := u) (d := d) (p := p) hu rfl rfl exactDiv prime largest,
      bound.trans_le (Nat.le_mul_of_pos_right _ prime.pos)⟩

/-- Conversely, any infinite family from the registered problem supplies the
required unbounded cofactors by deleting the largest prime of a large solution. -/
theorem parent_iff_children : OMA.R_Erdos828_erdos_828_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro parent
    constructor
    · intro B
      obtain ⟨u, p, bound, large, hu, parity, prime, largest, hit⟩ :=
        unbounded_decomposition (a := 1) (by decide) one_nonregular (parent 1 one_nonregular) B
      obtain ⟨_, exactDiv, computed, last⟩ := necessary hu parity prime largest large hit
      have g := cofactor_gcd_dvd_shift (u := u) (dvd_mul_right u p) hit
      have cop : u.Coprime u.totient := Nat.eq_one_of_dvd_one (by simpa using g)
      exact ⟨u, bound, hu, parity, squarefree_of_coprime_totient cop, cop, exactDiv, computed, last⟩
    · intro a odd big B
      have nonreg := odd_large_exclusion odd big
      obtain ⟨u, p, bound, large, hu, parity, prime, largest, hit⟩ :=
        unbounded_decomposition odd nonreg (parent a nonreg) B
      obtain ⟨_, exactDiv, computed, last⟩ := necessary hu parity prime largest large hit
      exact ⟨u, bound, large, parity, cofactor_gcd_dvd_shift (dvd_mul_right u p) hit,
        exactDiv, computed, last⟩
  · rintro ⟨one, other⟩
    exact main one other

end OMA.R_Erdos828_erdos_828_R1_H2_R1
