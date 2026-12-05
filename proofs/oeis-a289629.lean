import OMAStatements.S_oeis_a289629
import Mathlib

/-!
# A289629: the pattern `(15m, 7)` fails at `m = 2`, so the conjecture is false

The conjecture claims that `E(15m, 7) = 8^(15m) + (-7)^(15m)` is never squarefree. For `m = 2`,
`E(30, 7) = 8^30 + 7^30 = 1260479379576072532986987473`
`= 113 · 3361 · 25741 · 12001921 · 10742679301`,
a product of five distinct primes, so it is squarefree.

The small primes are certified by `norm_num`. `10742679301` gets a Lucas certificate: `2` is a
primitive root, and `p - 1 = 2^2 · 3 · 5^2 · 35808931`. The modular powers are computed by a
structurally recursive binary exponentiation (`powModAux`) that the kernel evaluates.
-/

namespace OMA.P289629

open OMA.S_oeis_a289629

/-- Binary modular exponentiation with explicit fuel (structural recursion, kernel friendly). -/
def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then powModAux m fuel (b * b % m) (e / 2) * b % m
    else powModAux m fuel (b * b % m) (e / 2)

theorem powModAux_eq (m : ℕ) : ∀ (fuel b e : ℕ), e < 2 ^ fuel →
    powModAux m fuel b e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [powModAux]
  | succ fuel ih =>
    intro b e he
    have hhalf : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at he
      omega
    by_cases h0 : e = 0
    · subst h0; simp [powModAux]
    · have key : (b * b % m) ^ (e / 2) % m = (b * b) ^ (e / 2) % m :=
        (Nat.pow_mod (b * b) (e / 2) m).symm
      by_cases h1 : e % 2 = 1
      · simp only [powModAux, h0, h1, if_false, if_true]
        rw [ih _ _ hhalf, key]
        have hpow : b ^ e = (b * b) ^ (e / 2) * b := by
          rw [← sq, ← pow_mul, ← pow_succ]
          congr 1
          omega
        rw [hpow, Nat.mod_mul_mod]
      · simp only [powModAux, h0, h1, if_false]
        rw [ih _ _ hhalf, key]
        have hpow : b ^ e = (b * b) ^ (e / 2) := by
          rw [← sq, ← pow_mul]
          congr 1
          omega
        rw [hpow]

/-- Exponents below `2 ^ 64` suffice here. -/
def powMod (b e m : ℕ) : ℕ := powModAux m 64 b e

theorem powMod_eq {b e m : ℕ} (he : e < 2 ^ 64) : powMod b e m = b ^ e % m :=
  powModAux_eq m 64 b e he

/-- Lucas primality certificate in kernel-checkable form. -/
theorem prime_of_lucas (p a : ℕ) (L : List ℕ) (hp : 1 < p) (hbits : p < 2 ^ 64)
    (hL : ∀ f ∈ L, f.Prime) (hprod : L.prod = p - 1)
    (ha : powMod a (p - 1) p = 1) (hd : ∀ f ∈ L, powMod a ((p - 1) / f) p ≠ 1) : p.Prime := by
  have hcast : ∀ e, e < 2 ^ 64 → ((a : ZMod p)) ^ e = ((powMod a e p : ℕ) : ZMod p) := by
    intro e he
    rw [powMod_eq he, ZMod.natCast_mod, Nat.cast_pow]
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [hcast _ (by omega), ha, Nat.cast_one]
  · intro q hq hqd
    have hq' : q ∈ L := by
      rw [← hprod] at hqd
      obtain ⟨f, hf, hqf⟩ := (Nat.Prime.prime hq).dvd_prod_iff.1 hqd
      rwa [(Nat.prime_dvd_prime_iff_eq hq (hL f hf)).1 hqf]
    have he : (p - 1) / q < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [hcast _ he]
    intro h1
    have hlt : powMod a ((p - 1) / q) p < p := by
      rw [powMod_eq he]; exact Nat.mod_lt _ (by omega)
    have h1' : ((powMod a ((p - 1) / q) p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      h1.trans Nat.cast_one.symm
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp] at h1'
    exact hd q hq' h1'

theorem prime_big : Nat.Prime 10742679301 := by
  refine prime_of_lucas 10742679301 2 [2, 2, 3, 5, 5, 35808931] (by norm_num) (by norm_num)
    ?_ (by decide) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma coprime_of_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) : p.Coprime q :=
  (Nat.coprime_primes hp hq).2 h

theorem squarefree_E30 : Squarefree (E (15 * 2) 7) := by
  have p1 : Nat.Prime 113 := by norm_num
  have p2 : Nat.Prime 3361 := by norm_num
  have p3 : Nat.Prime 25741 := by norm_num
  have p4 : Nat.Prime 12001921 := by norm_num
  have p5 := prime_big
  have hE : E (15 * 2) 7 = ((113 * (3361 * (25741 * (12001921 * 10742679301))) : ℕ) : ℤ) := by
    norm_num [E]
  rw [hE, Int.squarefree_natCast]
  have c45 : Nat.Coprime 12001921 10742679301 := coprime_of_primes p4 p5 (by norm_num)
  have c3 : Nat.Coprime 25741 (12001921 * 10742679301) :=
    Nat.Coprime.mul_right (coprime_of_primes p3 p4 (by norm_num))
      (coprime_of_primes p3 p5 (by norm_num))
  have c2 : Nat.Coprime 3361 (25741 * (12001921 * 10742679301)) :=
    Nat.Coprime.mul_right (coprime_of_primes p2 p3 (by norm_num))
      (Nat.Coprime.mul_right (coprime_of_primes p2 p4 (by norm_num))
        (coprime_of_primes p2 p5 (by norm_num)))
  have c1 : Nat.Coprime 113 (3361 * (25741 * (12001921 * 10742679301))) :=
    Nat.Coprime.mul_right (coprime_of_primes p1 p2 (by norm_num))
      (Nat.Coprime.mul_right (coprime_of_primes p1 p3 (by norm_num))
        (Nat.Coprime.mul_right (coprime_of_primes p1 p4 (by norm_num))
          (coprime_of_primes p1 p5 (by norm_num))))
  refine Nat.squarefree_mul_iff.2 ⟨c1, p1.squarefree, ?_⟩
  refine Nat.squarefree_mul_iff.2 ⟨c2, p2.squarefree, ?_⟩
  refine Nat.squarefree_mul_iff.2 ⟨c3, p3.squarefree, ?_⟩
  exact Nat.squarefree_mul_iff.2 ⟨c45, p4.squarefree, p5.squarefree⟩

end OMA.P289629

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289629.main) := by
  intro h
  exact (h 2 (by norm_num)).2.2.2.2.1 OMA.P289629.squarefree_E30
