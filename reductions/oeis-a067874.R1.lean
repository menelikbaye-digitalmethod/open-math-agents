import OMAStatements.S_oeis_a067874

/-!
# Separate lower and upper repeated prime factors of a primorial

For x>1, the Pell equation at y=1 gives D=x²−1, and uniqueness is equivalent
to squarefreeness of x²−1. The neighbors of an even x are coprime. A prime q≤p
divides primorial p and hence cannot divide either neighbor.

The explicit factorizations below settle every prime p≤101. Lean checks each
factor using trial division for small primes or a Lucas primality certificate.
The modular powers are evaluated by repeated squaring and the final certificate
is checked by kernel reduction.
-/

namespace OMA.R_oeis_a067874_R1.PrimorialPell

private def IsTerm (x : ℕ) : Prop :=
  0 < x ∧ ∃! D : ℤ, ∃ y : ℤ, (x : ℤ)^2 - D * y ^ 2 = 1

theorem isTerm_iff_squarefree {x : ℕ} (hx : 1 < x) :
    IsTerm x ↔ Squarefree (x^2 - 1) := by
  let A : ℤ := (x : ℤ)^2 - 1
  have hA : A = ((x^2 - 1 : ℕ) : ℤ) := by
    dsimp [A]
    rw [Nat.cast_sub (by nlinarith : 1 ≤ x^2)]
    norm_cast
  have hn : A ≠ 0 := by
    have hx' : 1 < (x : ℤ) := by exact_mod_cast hx
    dsimp [A]
    nlinarith
  have heq : ∃ y : ℤ, (x : ℤ)^2 - A * y ^ 2 = 1 := ⟨1, by dsimp [A]; ring⟩
  rw [← Int.squarefree_natCast, ← hA]
  constructor
  · rintro ⟨-, D, hD, hd⟩
    have hAD := hd A heq
    intro y hy
    obtain ⟨b, hb⟩ := hy
    have eqb : (x : ℤ)^2 - b * y ^ 2 = 1 := by
      dsimp [A] at hb
      rw [pow_two]
      linear_combination hb
    have hbA : b = A := (hd b ⟨y, eqb⟩).trans hAD.symm
    rw [hbA] at hb
    have hy' : A * (y*y) = A * 1 := by linear_combination -hb
    exact isUnit_iff_exists_inv.mpr ⟨y, mul_left_cancel₀ hn hy'⟩
  · intro h
    refine ⟨by omega, A, heq, ?_⟩
    rintro b ⟨y, hy⟩
    have hdiv : y*y ∣ A := ⟨b, by dsimp [A]; rw [pow_two] at hy; linear_combination hy⟩
    have hu := Int.isUnit_iff.mp (h y hdiv)
    rcases hu with rfl | rfl <;> norm_num at hy ⊢ <;> dsimp [A] <;> linarith

private theorem square_identity {x : ℕ} (hx : 1 < x) :
    x^2 - 1 = (x-1)*(x+1) := by
  have h₁ : 1 ≤ x := by omega
  have h₂ : 1 ≤ x^2 := by nlinarith
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub h₁, Nat.cast_sub h₂]
  ring

theorem isTerm_iff_squarefree_neighbors {x : ℕ} (hx : 1 < x) (he : 2 ∣ x) :
    IsTerm x ↔ Squarefree (x-1) ∧ Squarefree (x+1) := by
  rw [isTerm_iff_squarefree hx, square_identity hx, squarefree_mul_iff]
  have hc : (x-1).Coprime (x+1) := by
    rw [show x+1 = 2 + (x-1) by omega, Nat.coprime_add_self_right, Nat.coprime_two_right]
    exact Nat.odd_iff.mpr (by omega)
  exact ⟨fun h => h.2, fun h => ⟨Nat.coprime_iff_isRelPrime.mp hc, h⟩⟩

private theorem primorial_gt_one {p : ℕ} (hp : p.Prime) : 1 < primorial p :=
  hp.one_lt.trans_le (Nat.le_of_dvd (primorial_pos p) hp.dvd_primorial)

theorem primorial_neighbors {p : ℕ} (hp : p.Prime) :
    IsTerm (primorial p) ↔ Squarefree (primorial p - 1) ∧ Squarefree (primorial p + 1) :=
  isTerm_iff_squarefree_neighbors (primorial_gt_one hp) (Nat.prime_two.dvd_primorial_iff.mpr hp.two_le)

theorem prime_gt_of_dvd_neighbor {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : q ∣ primorial p - 1 ∨ q ∣ primorial p + 1) : p < q := by
  by_contra! hle
  have hq0 : q ∣ primorial p := hq.dvd_primorial_iff.mpr hle
  have hpos := primorial_gt_one hp
  rcases h with h | h
  · have h₁ : q ∣ primorial p - 1 + 1 := by rwa [Nat.sub_add_cancel (by omega)]
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right h).mpr h₁)
  · exact hq.not_dvd_one ((Nat.dvd_add_iff_right hq0).mpr h)

theorem primorial_neighbors_iff {p : ℕ} (hp : p.Prime) :
    IsTerm (primorial p) ↔
      (∀ q : ℕ, q.Prime → p < q → ¬ q*q ∣ primorial p - 1) ∧
      (∀ q : ℕ, q.Prime → p < q → ¬ q*q ∣ primorial p + 1) := by
  rw [primorial_neighbors hp, Nat.squarefree_iff_prime_squarefree, Nat.squarefree_iff_prime_squarefree]
  constructor
  · rintro ⟨hm, hp⟩
    exact ⟨fun q hq _ => hm q hq, fun q hq _ => hp q hq⟩
  · rintro ⟨hm, hh⟩
    constructor
    · intro q hq hd
      exact hm q hq (prime_gt_of_dvd_neighbor hp hq (Or.inl ((dvd_mul_right q q).trans hd))) hd
    · intro q hq hd
      exact hh q hq (prime_gt_of_dvd_neighbor hp hq (Or.inr ((dvd_mul_right q q).trans hd))) hd

end OMA.R_oeis_a067874_R1.PrimorialPell

namespace OMA.R_oeis_a067874_R1.PrimorialPellCertificates

private def powerMod (a m e : ℕ) : ℕ :=
  if e = 0 then 1 % m else
    let half := powerMod a m (e / 2)
    if e % 2 = 0 then (half * half) % m else (half * half * a) % m
termination_by e
decreasing_by omega

private theorem powerMod_modEq (a m e : ℕ) : powerMod a m e ≡ a ^ e [MOD m] := by
  rw [powerMod]
  split
  · next he => simpa only [he, pow_zero] using Nat.mod_modEq 1 m
  · next he =>
    have hhalf := powerMod_modEq a m (e / 2)
    simp only
    split
    · next hpar =>
      have hp : a ^ e = a ^ (e/2) * a ^ (e/2) := by
        conv_lhs => rw [show e = e/2 + e/2 by omega]
        rw [pow_add]
      rw [hp]
      exact (Nat.mod_modEq _ _).trans (hhalf.mul hhalf)
    · next hpar =>
      have hp : a ^ e = a ^ (e/2) * a ^ (e/2) * a := by
        conv_lhs => rw [show e = (e/2 + e/2) + 1 by omega]
        rw [pow_succ, pow_add]
      rw [hp]
      exact (Nat.mod_modEq _ _).trans ((hhalf.mul hhalf).mul (Nat.ModEq.refl _))
termination_by e
decreasing_by omega

private theorem powerMod_lt (a m e : ℕ) (hm : 0 < m) : powerMod a m e < m := by
  rw [powerMod]
  split
  · exact Nat.mod_lt _ hm
  · split <;> exact Nat.mod_lt _ hm

private theorem powerMod_iff (a m e : ℕ) (hm : 1 < m) :
    (a : ZMod m) ^ e = 1 ↔ powerMod a m e = 1 := by
  have hcast : (powerMod a m e : ZMod m) = (a : ZMod m) ^ e := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (powerMod_modEq a m e)
  rw [← hcast, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (powerMod_lt a m e (by omega)), Nat.mod_eq_of_lt hm]

private theorem prime_dvd_list {q : ℕ} (hq : q.Prime) {L : List ℕ}
    (h : q ∣ L.prod) : ∃ p ∈ L, q ∣ p := by
  induction L with
  | nil => exact (hq.not_dvd_one h).elim
  | cons p ps ih =>
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with h | h
    · exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨r, hr, hd⟩ := ih h
      exact ⟨r, List.mem_cons_of_mem _ hr, hd⟩

private structure PrimeEntry where
  p : ℕ
  witness : ℕ
  factors : List ℕ

private def verifyPrimeEntry (known : List ℕ) (e : PrimeEntry) : Bool :=
  if e.p ≤ 100 then decide e.p.Prime else
    decide (e.factors.prod = e.p - 1 ∧ powerMod e.witness e.p (e.p - 1) = 1) &&
      e.factors.all (fun q => decide (q ∈ known ∧ powerMod e.witness e.p ((e.p - 1) / q) ≠ 1))

private theorem verifyPrimeEntry_sound (known : List ℕ) (e : PrimeEntry)
    (hk : ∀ p ∈ known, Nat.Prime p) (hv : verifyPrimeEntry known e = true) : e.p.Prime := by
  unfold verifyPrimeEntry at hv
  split at hv
  · exact of_decide_eq_true hv
  · next hs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
    have hp : 1 < e.p := by omega
    refine lucas_primality e.p (e.witness : ZMod e.p) ((powerMod_iff _ _ _ hp).mpr hv.1.2) ?_
    intro q hq hd
    rw [← hv.1.1] at hd
    obtain ⟨r, hr, hqr⟩ := prime_dvd_list hq hd
    have hrec := hv.2 r hr
    have hqr' : q = r := (Nat.prime_dvd_prime_iff_eq hq (hk r hrec.1)).mp hqr
    subst q
    exact fun h => hrec.2 ((powerMod_iff _ _ _ hp).mp h)

private def collectPrimes : List ℕ → List PrimeEntry → List ℕ
  | known, [] => known
  | known, e :: rest =>
      collectPrimes (if verifyPrimeEntry known e then e.p :: known else known) rest

private theorem collectPrimes_sound {known : List ℕ} {entries : List PrimeEntry}
    (hk : ∀ p ∈ known, Nat.Prime p) (p : ℕ) (hp : p ∈ collectPrimes known entries) : p.Prime := by
  induction entries generalizing known with
  | nil => exact hk p hp
  | cons e rest ih =>
    simp only [collectPrimes] at hp
    split at hp
    · next hv =>
      refine ih (fun q hq => ?_) hp
      rcases List.mem_cons.mp hq with rfl | hq
      · exact verifyPrimeEntry_sound known e hk hv
      · exact hk q hq
    · exact ih hk hp

private structure NeighborRow where
  p : ℕ
  lower : List ℕ
  upper : List ℕ

private def verifyFactors (known factors : List ℕ) (n : ℕ) : Bool :=
  decide (factors.prod = n ∧ factors.Nodup) && factors.all (fun q => decide (q ∈ known))

private theorem verifyFactors_sound {known factors : List ℕ} {n : ℕ}
    (hk : ∀ q ∈ known, Nat.Prime q) (hn : n ≠ 0) (h : verifyFactors known factors n = true) :
    Squarefree n := by
  simp only [verifyFactors, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hp : ∀ q ∈ factors, Nat.Prime q := fun q hq => hk q (h.2 q hq)
  rw [Nat.squarefree_iff_nodup_primeFactorsList hn]
  exact (Nat.primeFactorsList_unique h.1.1 hp).nodup_iff.mp h.1.2

private def verifyRow (known : List ℕ) (r : NeighborRow) : Bool :=
  verifyFactors known r.lower (primorial r.p - 1) && verifyFactors known r.upper (primorial r.p + 1)

theorem verified_neighbors (entries : List PrimeEntry) (rows : List NeighborRow) (bound : ℕ)
    (hv : rows.all (verifyRow (collectPrimes [] entries)) = true)
    (hc : ∀ p : Fin (bound+1), p.val.Prime → p.val ∈ rows.map NeighborRow.p)
    {p : ℕ} (hp : p.Prime) (h : p ≤ bound) :
    Squarefree (primorial p - 1) ∧ Squarefree (primorial p + 1) := by
  obtain ⟨r, hr, hrp⟩ := List.mem_map.mp (hc ⟨p, by omega⟩ hp)
  have hrow := List.all_eq_true.mp hv r hr
  rw [verifyRow, Bool.and_eq_true] at hrow
  have hknown : ∀ q ∈ collectPrimes [] entries, Nat.Prime q :=
    collectPrimes_sound (by simp)
  have hgt : 1 < primorial p := hp.one_lt.trans_le (Nat.le_of_dvd (primorial_pos p) hp.dvd_primorial)
  change r.p = p at hrp
  subst p
  exact ⟨verifyFactors_sound hknown (by omega) hrow.1,
    verifyFactors_sound hknown (by omega) hrow.2⟩

end OMA.R_oeis_a067874_R1.PrimorialPellCertificates

namespace OMA.R_oeis_a067874_R1.PrimorialPellCertificates

private def entries : List PrimeEntry := [
  ⟨2, 0, []⟩,
  ⟨3, 0, []⟩,
  ⟨5, 0, []⟩,
  ⟨7, 0, []⟩,
  ⟨11, 0, []⟩,
  ⟨13, 0, []⟩,
  ⟨17, 0, []⟩,
  ⟨19, 0, []⟩,
  ⟨23, 0, []⟩,
  ⟨29, 0, []⟩,
  ⟨31, 0, []⟩,
  ⟨37, 0, []⟩,
  ⟨41, 0, []⟩,
  ⟨43, 0, []⟩,
  ⟨47, 0, []⟩,
  ⟨53, 0, []⟩,
  ⟨59, 0, []⟩,
  ⟨61, 0, []⟩,
  ⟨67, 0, []⟩,
  ⟨71, 0, []⟩,
  ⟨73, 0, []⟩,
  ⟨79, 0, []⟩,
  ⟨83, 0, []⟩,
  ⟨89, 0, []⟩,
  ⟨97, 0, []⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨149, 2, [2, 2, 37]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨167, 5, [2, 83]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨211, 2, [2, 3, 5, 7]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨227, 2, [2, 113]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨263, 5, [2, 131]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨271, 6, [2, 3, 3, 3, 5]⟩,
  ⟨277, 5, [2, 2, 3, 23]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩,
  ⟨313, 10, [2, 2, 2, 3, 13]⟩,
  ⟨317, 2, [2, 2, 79]⟩,
  ⟨331, 3, [2, 3, 5, 11]⟩,
  ⟨337, 10, [2, 2, 2, 2, 3, 7]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨353, 3, [2, 2, 2, 2, 2, 11]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨367, 6, [2, 3, 61]⟩,
  ⟨379, 2, [2, 3, 3, 3, 7]⟩,
  ⟨383, 5, [2, 191]⟩,
  ⟨419, 2, [2, 11, 19]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨461, 2, [2, 2, 5, 23]⟩,
  ⟨499, 7, [2, 3, 83]⟩,
  ⟨509, 2, [2, 2, 127]⟩,
  ⟨523, 2, [2, 3, 3, 29]⟩,
  ⟨541, 2, [2, 2, 3, 3, 3, 5]⟩,
  ⟨571, 3, [2, 3, 5, 19]⟩,
  ⟨577, 5, [2, 2, 2, 2, 2, 2, 3, 3]⟩,
  ⟨593, 3, [2, 2, 2, 2, 37]⟩,
  ⟨599, 7, [2, 13, 23]⟩,
  ⟨617, 3, [2, 2, 2, 7, 11]⟩,
  ⟨619, 2, [2, 3, 103]⟩,
  ⟨631, 3, [2, 3, 3, 5, 7]⟩,
  ⟨659, 2, [2, 7, 47]⟩,
  ⟨677, 2, [2, 2, 13, 13]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨719, 11, [2, 359]⟩,
  ⟨743, 5, [2, 7, 53]⟩,
  ⟨761, 6, [2, 2, 2, 5, 19]⟩,
  ⟨811, 3, [2, 3, 3, 3, 3, 5]⟩,
  ⟨823, 3, [2, 3, 137]⟩,
  ⟨839, 11, [2, 419]⟩,
  ⟨929, 3, [2, 2, 2, 2, 2, 29]⟩,
  ⟨953, 3, [2, 2, 2, 7, 17]⟩,
  ⟨971, 6, [2, 5, 97]⟩,
  ⟨977, 3, [2, 2, 2, 2, 61]⟩,
  ⟨1013, 3, [2, 2, 11, 23]⟩,
  ⟨1021, 10, [2, 2, 3, 5, 17]⟩,
  ⟨1039, 3, [2, 3, 173]⟩,
  ⟨1063, 3, [2, 3, 3, 59]⟩,
  ⟨1091, 2, [2, 5, 109]⟩,
  ⟨1109, 2, [2, 2, 277]⟩,
  ⟨1193, 3, [2, 2, 2, 149]⟩,
  ⟨1213, 2, [2, 2, 3, 101]⟩,
  ⟨1229, 2, [2, 2, 307]⟩,
  ⟨1231, 3, [2, 3, 5, 41]⟩,
  ⟨1301, 2, [2, 2, 5, 5, 13]⟩,
  ⟨1319, 13, [2, 659]⟩,
  ⟨1361, 3, [2, 2, 2, 2, 5, 17]⟩,
  ⟨1367, 5, [2, 683]⟩,
  ⟨1373, 2, [2, 2, 7, 7, 7]⟩,
  ⟨1381, 2, [2, 2, 3, 5, 23]⟩,
  ⟨1399, 13, [2, 3, 233]⟩,
  ⟨1549, 2, [2, 2, 3, 3, 43]⟩,
  ⟨1697, 3, [2, 2, 2, 2, 2, 53]⟩,
  ⟨1709, 3, [2, 2, 7, 61]⟩,
  ⟨1733, 2, [2, 2, 433]⟩,
  ⟨1747, 2, [2, 3, 3, 97]⟩,
  ⟨1787, 2, [2, 19, 47]⟩,
  ⟨1847, 5, [2, 13, 71]⟩,
  ⟨1879, 6, [2, 3, 313]⟩,
  ⟨1901, 2, [2, 2, 5, 5, 19]⟩,
  ⟨1987, 2, [2, 3, 331]⟩,
  ⟨2029, 2, [2, 2, 3, 13, 13]⟩,
  ⟨2069, 2, [2, 2, 11, 47]⟩,
  ⟨2293, 2, [2, 2, 3, 191]⟩,
  ⟨2309, 2, [2, 2, 577]⟩,
  ⟨2311, 3, [2, 3, 5, 7, 11]⟩,
  ⟨2347, 3, [2, 3, 17, 23]⟩,
  ⟨2411, 6, [2, 5, 241]⟩,
  ⟨2437, 2, [2, 2, 3, 7, 29]⟩,
  ⟨2459, 2, [2, 1229]⟩,
  ⟨2521, 17, [2, 2, 2, 3, 3, 5, 7]⟩,
  ⟨2531, 2, [2, 5, 11, 23]⟩,
  ⟨2557, 2, [2, 2, 3, 3, 71]⟩,
  ⟨2683, 2, [2, 3, 3, 149]⟩,
  ⟨2689, 19, [2, 2, 2, 2, 2, 2, 2, 3, 7]⟩,
  ⟨2719, 3, [2, 3, 3, 151]⟩,
  ⟨2843, 2, [2, 7, 7, 29]⟩,
  ⟨3067, 2, [2, 3, 7, 73]⟩,
  ⟨3253, 2, [2, 2, 3, 271]⟩,
  ⟨3467, 2, [2, 1733]⟩,
  ⟨4139, 2, [2, 2069]⟩,
  ⟨4337, 3, [2, 2, 2, 2, 271]⟩,
  ⟨4421, 3, [2, 2, 5, 13, 17]⟩,
  ⟨4549, 6, [2, 2, 3, 379]⟩,
  ⟨4919, 13, [2, 2459]⟩,
  ⟨4933, 2, [2, 2, 3, 3, 137]⟩,
  ⟨5701, 2, [2, 2, 3, 5, 5, 19]⟩,
  ⟨5711, 19, [2, 5, 571]⟩,
  ⟨5827, 2, [2, 3, 971]⟩,
  ⟨5857, 7, [2, 2, 2, 2, 2, 3, 61]⟩,
  ⟨5881, 31, [2, 2, 2, 3, 5, 7, 7]⟩,
  ⟨6089, 3, [2, 2, 2, 761]⟩,
  ⟨6299, 2, [2, 47, 67]⟩,
  ⟨6571, 3, [2, 3, 3, 5, 73]⟩,
  ⟨7507, 2, [2, 3, 3, 3, 139]⟩,
  ⟨7517, 2, [2, 2, 1879]⟩,
  ⟨7817, 3, [2, 2, 2, 977]⟩,
  ⟨8317, 6, [2, 2, 3, 3, 3, 7, 11]⟩,
  ⟨8369, 3, [2, 2, 2, 2, 523]⟩,
  ⟨8867, 2, [2, 11, 13, 31]⟩,
  ⟨9199, 3, [2, 3, 3, 7, 73]⟩,
  ⟨9941, 2, [2, 2, 5, 7, 71]⟩,
  ⟨10433, 3, [2, 2, 2, 2, 2, 2, 163]⟩,
  ⟨10847, 5, [2, 11, 17, 29]⟩,
  ⟨11351, 7, [2, 5, 5, 227]⟩,
  ⟨11423, 5, [2, 5711]⟩,
  ⟨11593, 5, [2, 2, 2, 3, 3, 7, 23]⟩,
  ⟨12269, 2, [2, 2, 3067]⟩,
  ⟨13537, 7, [2, 2, 2, 2, 2, 3, 3, 47]⟩,
  ⟨14083, 3, [2, 3, 2347]⟩,
  ⟨15139, 2, [2, 3, 3, 29, 29]⟩,
  ⟨16249, 17, [2, 2, 2, 3, 677]⟩,
  ⟨17293, 7, [2, 2, 3, 11, 131]⟩,
  ⟨20759, 7, [2, 97, 107]⟩,
  ⟨20983, 3, [2, 3, 13, 269]⟩,
  ⟨21529, 11, [2, 2, 2, 3, 3, 13, 23]⟩,
  ⟨22093, 6, [2, 2, 3, 7, 263]⟩,
  ⟨22741, 7, [2, 2, 3, 5, 379]⟩,
  ⟨25121, 3, [2, 2, 2, 2, 2, 5, 157]⟩,
  ⟨26417, 3, [2, 2, 2, 2, 13, 127]⟩,
  ⟨26849, 3, [2, 2, 2, 2, 2, 839]⟩,
  ⟨26881, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7]⟩,
  ⟨27953, 3, [2, 2, 2, 2, 1747]⟩,
  ⟨28603, 2, [2, 3, 3, 7, 227]⟩,
  ⟨28753, 10, [2, 2, 2, 2, 3, 599]⟩,
  ⟨29147, 2, [2, 13, 19, 59]⟩,
  ⟨30029, 2, [2, 2, 7507]⟩,
  ⟨30763, 2, [2, 3, 3, 1709]⟩,
  ⟨34231, 6, [2, 3, 5, 7, 163]⟩,
  ⟨35317, 5, [2, 2, 3, 3, 3, 3, 109]⟩,
  ⟨38669, 2, [2, 2, 7, 1381]⟩,
  ⟨41161, 22, [2, 2, 2, 3, 5, 7, 7, 7]⟩,
  ⟨41519, 7, [2, 20759]⟩,
  ⟨42131, 2, [2, 5, 11, 383]⟩,
  ⟨46027, 2, [2, 3, 3, 2557]⟩,
  ⟨46727, 5, [2, 61, 383]⟩,
  ⟨51853, 11, [2, 2, 3, 29, 149]⟩,
  ⟨59197, 2, [2, 2, 3, 4933]⟩,
  ⟨59951, 11, [2, 5, 5, 11, 109]⟩,
  ⟨60611, 10, [2, 5, 11, 19, 29]⟩,
  ⟨66683, 5, [2, 7, 11, 433]⟩,
  ⟨70573, 2, [2, 2, 3, 5881]⟩,
  ⟨70937, 3, [2, 2, 2, 8867]⟩,
  ⟨75787, 5, [2, 3, 17, 743]⟩,
  ⟨82723, 2, [2, 3, 17, 811]⟩,
  ⟨87337, 5, [2, 2, 2, 3, 3, 1213]⟩,
  ⟨105229, 2, [2, 2, 3, 3, 37, 79]⟩,
  ⟨116437, 2, [2, 2, 3, 31, 313]⟩,
  ⟨133387, 2, [2, 3, 11, 43, 47]⟩,
  ⟨136447, 3, [2, 3, 22741]⟩,
  ⟨140831, 11, [2, 5, 14083]⟩,
  ⟨141269, 2, [2, 2, 35317]⟩,
  ⟨157739, 2, [2, 7, 19, 593]⟩,
  ⟨160117, 2, [2, 2, 3, 11, 1213]⟩,
  ⟨163997, 5, [2, 2, 7, 5857]⟩,
  ⟨172519, 3, [2, 3, 28753]⟩,
  ⟨207517, 2, [2, 2, 3, 17293]⟩,
  ⟨228737, 3, [2, 2, 2, 2, 2, 2, 2, 1787]⟩,
  ⟨230273, 3, [2, 2, 2, 2, 2, 2, 2, 7, 257]⟩,
  ⟨265739, 2, [2, 11, 47, 257]⟩,
  ⟨303049, 11, [2, 2, 2, 3, 3, 3, 23, 61]⟩,
  ⟨321961, 7, [2, 2, 2, 3, 5, 2683]⟩,
  ⟨326257, 15, [2, 2, 2, 2, 3, 7, 971]⟩,
  ⟨347981, 11, [2, 2, 5, 127, 137]⟩,
  ⟨367687, 3, [2, 3, 3, 3, 11, 619]⟩,
  ⟨423439, 6, [2, 3, 70573]⟩,
  ⟨450451, 2, [2, 3, 3, 5, 5, 7, 11, 13]⟩,
  ⟨454723, 5, [2, 3, 75787]⟩,
  ⟨598841, 3, [2, 2, 2, 5, 11, 1361]⟩,
  ⟨629491, 2, [2, 3, 5, 20983]⟩,
  ⟨676421, 2, [2, 2, 5, 31, 1091]⟩,
  ⟨687901, 6, [2, 2, 3, 5, 5, 2293]⟩,
  ⟨703763, 2, [2, 31, 11351]⟩,
  ⟨740533, 2, [2, 2, 3, 13, 47, 101]⟩,
  ⟨787447, 3, [2, 3, 3, 11, 41, 97]⟩,
  ⟨876817, 5, [2, 2, 2, 2, 3, 3, 6089]⟩,
  ⟨954599, 7, [2, 19, 25121]⟩,
  ⟨960703, 3, [2, 3, 160117]⟩,
  ⟨1160749, 2, [2, 2, 3, 3, 19, 1697]⟩,
  ⟨1283753, 3, [2, 2, 2, 37, 4337]⟩,
  ⟨2206123, 2, [2, 3, 367687]⟩,
  ⟨2336993, 3, [2, 2, 2, 2, 2, 7, 10433]⟩,
  ⟨2682037, 2, [2, 2, 3, 3, 7, 29, 367]⟩,
  ⟨4535159, 13, [2, 17, 133387]⟩,
  ⟨4642997, 2, [2, 2, 1160749]⟩,
  ⟨9055159, 3, [2, 3, 7, 37, 5827]⟩,
  ⟨11072701, 2, [2, 2, 3, 3, 3, 3, 5, 5, 1367]⟩,
  ⟨13458889, 7, [2, 2, 2, 3, 3, 107, 1747]⟩,
  ⟨13848803, 2, [2, 11, 629491]⟩,
  ⟨15405037, 2, [2, 2, 3, 1283753]⟩,
  ⟨15441781, 10, [2, 2, 3, 5, 17, 15139]⟩,
  ⟨16074431, 7, [2, 5, 31, 51853]⟩,
  ⟨19581193, 5, [2, 2, 2, 3, 3, 431, 631]⟩,
  ⟨29360389, 6, [2, 2, 3, 37, 89, 743]⟩,
  ⟨35221517, 2, [2, 2, 11, 19, 42131]⟩,
  ⟨42230501, 2, [2, 2, 5, 5, 5, 13, 73, 89]⟩,
  ⟨53835557, 2, [2, 2, 13458889]⟩,
  ⟨59799107, 2, [2, 2437, 12269]⟩,
  ⟨81894851, 2, [2, 5, 5, 151, 10847]⟩,
  ⟨85738903, 3, [2, 3, 1901, 7517]⟩,
  ⟨87394343, 7, [2, 7, 7, 7, 23, 29, 191]⟩,
  ⟨92650687, 17, [2, 3, 15441781]⟩,
  ⟨146827781, 2, [2, 2, 5, 11, 31, 21529]⟩,
  ⟨149817559, 11, [2, 3, 11, 1229, 1847]⟩,
  ⟨154050371, 10, [2, 5, 15405037]⟩,
  ⟨180962261, 2, [2, 2, 5, 337, 26849]⟩,
  ⟨187838879, 7, [2, 43, 71, 30763]⟩,
  ⟨222535301, 2, [2, 2, 5, 5, 13, 71, 2411]⟩,
  ⟨289813429, 2, [2, 2, 3, 3, 59, 136447]⟩,
  ⟨308243329, 19, [2, 2, 2, 2, 2, 2, 2, 3, 617, 1301]⟩,
  ⟨396254083, 2, [2, 3, 7, 7, 19, 70937]⟩,
  ⟨1143707681, 3, [2, 2, 2, 2, 2, 5, 659, 10847]⟩,
  ⟨1232973317, 2, [2, 2, 308243329]⟩,
  ⟨1503181961, 13, [2, 2, 2, 5, 7, 19, 43, 6571]⟩,
  ⟨1873195913, 3, [2, 2, 2, 7, 7, 353, 13537]⟩,
  ⟨3437918863, 3, [2, 3, 7, 19, 37, 116437]⟩,
  ⟨5339109779, 2, [2, 11593, 230273]⟩,
  ⟨6620951893, 2, [2, 2, 3, 97, 137, 41519]⟩,
  ⟨6701284981, 10, [2, 2, 3, 3, 3, 5, 13, 954599]⟩,
  ⟨7609688771, 2, [2, 5, 9199, 82723]⟩,
  ⟨13808181181, 6, [2, 2, 3, 5, 1109, 207517]⟩,
  ⟨14149661161, 7, [2, 2, 2, 3, 5, 719, 163997]⟩,
  ⟨15219377543, 5, [2, 7609688771]⟩,
  ⟨17416228873, 5, [2, 2, 2, 3, 7, 131, 179, 4421]⟩,
  ⟨19026377261, 2, [2, 2, 5, 11, 67, 113, 11423]⟩,
  ⟨27600124633, 5, [2, 2, 2, 3, 127, 9055159]⟩,
  ⟨54730729297, 7, [2, 2, 2, 2, 3, 3, 3, 3, 42230501]⟩,
  ⟨69664915493, 2, [2, 2, 17416228873]⟩,
  ⟨92608862041, 26, [2, 2, 2, 3, 3, 5, 17, 47, 321961]⟩,
  ⟨106782195581, 2, [2, 2, 5, 5339109779]⟩,
  ⟨185647618603, 2, [2, 3, 3, 3, 3437918863]⟩,
  ⟨200560490131, 34, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]⟩,
  ⟨260681003321, 3, [2, 2, 2, 5, 823, 1013, 7817]⟩,
  ⟨498348672643, 2, [2, 3, 3, 3, 1021, 1987, 4549]⟩,
  ⟨1146665184811, 2, [2, 3, 5, 31, 1232973317]⟩,
  ⟨2892214489673, 3, [2, 2, 2, 193, 1873195913]⟩,
  ⟨2990092035859, 2, [2, 3, 498348672643]⟩,
  ⟨3663952901803, 3, [2, 3, 3, 3, 3, 41, 67, 2531, 3253]⟩,
  ⟨4896243013349, 2, [2, 2, 4139, 4933, 59951]⟩,
  ⟨9792486026699, 2, [2, 4896243013349]⟩,
  ⟨18119091500633, 3, [2, 2, 2, 23, 127, 167, 4642997]⟩,
  ⟨18564761860301, 2, [2, 2, 5, 5, 185647618603]⟩,
  ⟨21098028085469, 2, [2, 2, 29147, 180962261]⟩,
  ⟨38031282940901, 2, [2, 2, 5, 5, 1709, 222535301]⟩,
  ⟨74866755807733, 2, [2, 2, 3, 7, 7, 19, 6701284981]⟩,
  ⟨78339888213593, 3, [2, 2, 2, 9792486026699]⟩,
  ⟨120409385898983, 5, [2, 461, 59197, 2206123]⟩,
  ⟨143581524529603, 2, [2, 3, 1373, 41161, 423439]⟩,
  ⟨304250263527209, 3, [2, 2, 2, 38031282940901]⟩,
  ⟨346710928220677, 5, [2, 2, 3, 3, 79, 26881, 4535159]⟩,
  ⟨637345002379871, 11, [2, 5, 687901, 92650687]⟩,
  ⟨2140320249725509, 6, [2, 2, 3, 3, 3, 17, 47, 109, 1319, 172519]⟩,
  ⟨2619441889562419, 3, [2, 3, 79, 1231, 5701, 787447]⟩,
  ⟨17975352936245519, 11, [2, 11, 223, 3663952901803]⟩,
  ⟨23601730345676111, 13, [2, 5, 16074431, 146827781]⟩,
  ⟨45072420668688011, 6, [2, 5, 13, 346710928220677]⟩,
  ⟨96888414202798247, 5, [2, 7, 454723, 15219377543]⟩,
  ⟨3967739403462756749, 2, [2, 2, 149817559, 6620951893]⟩,
  ⟨29366851644838352357, 2, [2, 2, 347981, 21098028085469]⟩,
  ⟨31088770643609114251, 3, [2, 3, 5, 5, 5, 1399, 157739, 187838879]⟩,
  ⟨347370267227661001699, 3, [2, 3, 11, 223, 23601730345676111]⟩,
  ⟨525956867082542470777, 7, [2, 2, 2, 3, 37, 4919, 120409385898983]⟩,
  ⟨4087579236069144692507, 2, [2, 7, 28603, 35221517, 289813429]⟩,
  ⟨4507916250522667371853, 2, [2, 2, 3, 67, 396254083, 14149661161]⟩,
  ⟨5164580690485510422647, 5, [2, 7, 140831, 2619441889562419]⟩,
  ⟨12622040881305300385907, 2, [2, 7, 29, 31088770643609114251]⟩,
  ⟨71237436024091007473549, 6, [2, 2, 3, 37, 2029, 740533, 106782195581]⟩,
  ⟨16156160491570418147806951, 3, [2, 3, 5, 5, 7, 7, 29360389, 74866755807733]⟩,
  ⟨64225891884294373371806141, 2, [2, 2, 5, 11, 9941, 29366851644838352357]⟩,
  ⟨67992793012774152815161439, 11, [2, 8317, 4087579236069144692507]⟩,
  ⟨72730720785932715377476303, 6, [2, 3, 2689, 4507916250522667371853]⟩,
  ⟨77877992237653703381046191, 7, [2, 5, 617, 12622040881305300385907]⟩,
  ⟨130126775077472920609013813, 2, [2, 2, 6299, 5164580690485510422647]⟩,
  ⟨1004988035964897329167431269, 7, [2, 2, 11, 47, 1399, 347370267227661001699]⟩,
  ⟨34575048572282567142346657278943, 13, [2, 3, 499, 18119091500633, 637345002379871]⟩,
  ⟨242387464553038099079594127301057, 5, [2, 2, 2, 2, 2, 2, 3, 16249, 19581193, 3967739403462756749]⟩,
  ⟨23768741896345550770650537601358309, 2, [2, 2, 87394343, 67992793012774152815161439]⟩]

private def rows : List NeighborRow := [
  ⟨2, [], [3]⟩,
  ⟨3, [5], [7]⟩,
  ⟨5, [29], [31]⟩,
  ⟨7, [11, 19], [211]⟩,
  ⟨11, [2309], [2311]⟩,
  ⟨13, [30029], [59, 509]⟩,
  ⟨17, [61, 8369], [19, 97, 277]⟩,
  ⟨19, [53, 197, 929], [347, 27953]⟩,
  ⟨23, [37, 131, 46027], [317, 703763]⟩,
  ⟨29, [79, 81894851], [331, 571, 34231]⟩,
  ⟨31, [228737, 876817], [200560490131]⟩,
  ⟨37, [229, 541, 1549, 38669], [181, 60611, 676421]⟩,
  ⟨41, [304250263527209], [61, 450451, 11072701]⟩,
  ⟨43, [141269, 92608862041], [167, 78339888213593]⟩,
  ⟨47, [191, 53835557, 59799107], [953, 46727, 13808181181]⟩,
  ⟨53, [87337, 326257, 1143707681], [73, 139, 173, 18564761860301]⟩,
  ⟨59, [27600124633, 69664915493], [277, 3467, 105229, 19026377261]⟩,
  ⟨61, [1193, 85738903, 1146665184811], [223, 525956867082542470777]⟩,
  ⟨67, [163, 2682037, 17975352936245519], [54730729297, 143581524529603]⟩,
  ⟨71, [260681003321, 2140320249725509], [1063, 303049, 598841, 2892214489673]⟩,
  ⟨73, [313, 130126775077472920609013813], [2521, 16156160491570418147806951]⟩,
  ⟨79, [163, 2843, 154050371, 45072420668688011], [22093, 1503181961, 96888414202798247]⟩,
  ⟨83, [139, 26417, 72730720785932715377476303], [265739, 1004988035964897329167431269]⟩,
  ⟨89, [23768741896345550770650537601358309], [131, 1039, 2719, 64225891884294373371806141]⟩,
  ⟨97, [66683, 34575048572282567142346657278943], [2336993, 13848803, 71237436024091007473549]⟩,
  ⟨101, [2990092035859, 77877992237653703381046191], [960703, 242387464553038099079594127301057]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem checked_initial_range {p : ℕ} (hp : p.Prime) (h : p ≤ 101) :
    Squarefree (primorial p - 1) ∧ Squarefree (primorial p + 1) := by
  apply verified_neighbors entries rows 101 _ _ hp h <;> decide +kernel

end OMA.R_oeis_a067874_R1.PrimorialPellCertificates

namespace OMA.R_oeis_a067874_R1

/-- A primorial beyond the certified range has no repeated prime in its lower neighbor. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → 101 < p → q.Prime → p < q → ¬ q * q ∣ primorial p - 1

/-- The corresponding upper-neighbor assertion. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → 101 < p → q.Prime → p < q → ¬ q * q ∣ primorial p + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a067874.main := by
  intro h₁ h₂ p hp
  change PrimorialPell.IsTerm (primorial p)
  by_cases hsmall : p ≤ 101
  · exact (PrimorialPell.primorial_neighbors hp).mpr
      (PrimorialPellCertificates.checked_initial_range hp hsmall)
  · exact (PrimorialPell.primorial_neighbors_iff hp).mpr
      ⟨fun q hq hpq => h₁ p q hp (by omega) hq hpq,
        fun q hq hpq => h₂ p q hp (by omega) hq hpq⟩

end OMA.R_oeis_a067874_R1
