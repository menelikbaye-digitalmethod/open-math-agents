import OMAReductions.R_oeis_a024206_R1

/-!
# A024206, reduction of R1.H2

A composite root of the primorial discriminant needs at least four exceptional
primes on each side of the consecutive product. A prime is exceptional if it
does not divide the square of the least prime factor of the root minus one.
The children distinguish which consecutive factor contains the cutoff prime.
-/

namespace OMA.R_oeis_a024206_R1_H2_R1

private theorem twice_dvd_of_squarefree {g u : ℕ} (hg : Squarefree g)
    (hgu : g ∣ u ^ 2 - 1) (hu : Odd u) : 2 * g ∣ u ^ 2 - 1 := by
  obtain ⟨k, hk⟩ := hgu
  have h₈ : 2 ^ 3 ∣ g * k := hk ▸ Nat.eight_dvd_sq_sub_one_of_odd hu
  have h₄ : 4 ∣ k :=
    hg.pow_dvd_of_squarefree_of_pow_succ_dvd_mul_right (k := 2) Nat.prime_two.prime h₈
  rw [hk, mul_comm 2 g]
  exact Nat.mul_dvd_mul_left _ ((by decide : 2 ∣ 4).trans h₄)

/-- The squarefree gcds divide the gap and the sum with a factor of two to spare. -/
private theorem twice_gcd_dvd_gap_and_sum {m u v : ℕ} (hm : Squarefree (m * (m + 1)))
    (hu : Odd u) (huv : u ≤ v) (hq : u * v = 2 * m + 1) :
    2 * m.gcd (u ^ 2 - 1) ∣ v - u ∧ 2 * (m + 1).gcd (u ^ 2 - 1) ∣ u + v := by
  have sf := Nat.squarefree_mul_iff.mp hm
  have hu₂ : 1 ≤ u ^ 2 := Nat.one_le_pow _ _ hu.pos
  have hz : (u : ℤ) * v = 2 * (m : ℤ) + 1 := by exact_mod_cast hq
  have hd (s : ℕ) (hs : Squarefree s) :
      (2 * (s.gcd (u ^ 2 - 1) : ℕ) : ℤ) ∣ (u : ℤ)^2 - 1 := by
    have h := twice_dvd_of_squarefree (hs.squarefree_of_dvd (Nat.gcd_dvd_left ..))
      (Nat.gcd_dvd_right s (u ^ 2 - 1)) hu
    rw [← Int.natCast_dvd_natCast, Int.ofNat_sub hu₂] at h
    simpa using h
  constructor
  · let g := m.gcd (u ^ 2 - 1)
    have h₁ : (2 * (g : ℕ) : ℤ) ∣ (u : ℤ) * v - 1 := by
      rw [hz, show 2 * (m : ℤ) + 1 - 1 = 2 * m by ring]
      exact mul_dvd_mul_left _ (by exact_mod_cast Nat.gcd_dvd_left m (u ^ 2 - 1))
    have h := dvd_sub (dvd_mul_of_dvd_right h₁ (u : ℤ))
      (dvd_mul_of_dvd_right (hd m sf.2.1) (v : ℤ))
    rw [show (u : ℤ) * ((u : ℤ) * v - 1) - (v : ℤ) * ((u : ℤ)^2 - 1) = v - u by ring] at h
    rw [← Int.natCast_dvd_natCast, Int.ofNat_sub huv]
    push_cast
    exact h
  · let g := (m + 1).gcd (u ^ 2 - 1)
    have h₁ : (2 * (g : ℕ) : ℤ) ∣ (u : ℤ) * v + 1 := by
      rw [hz, show 2 * (m : ℤ) + 1 + 1 = 2 * (m + 1) by ring]
      exact mul_dvd_mul_left _ (by exact_mod_cast Nat.gcd_dvd_left (m + 1) (u ^ 2 - 1))
    have h := dvd_sub (dvd_mul_of_dvd_right (hd (m + 1) sf.2.2) (v : ℤ))
      (dvd_mul_of_dvd_right h₁ (u : ℤ))
    rw [show (v : ℤ) * ((u : ℤ)^2 - 1) - (u : ℤ) * ((u : ℤ) * v + 1) = -(u + v) by ring,
      dvd_neg] at h
    exact_mod_cast h

/-- Both exceptional products constrain the height even when they exceed the cutoff. -/
private theorem exceptional_height_bounds {m u v : ℕ} (hm : Squarefree (m*(m+1)))
    (hu : Odd u) (hu₂ : 2 ≤ u) (huv : u < v) (hq : u*v = 2*m+1) :
    u*v ≤ (m / m.gcd (u^2-1))^3 ∧
      u*v ≤ ((m+1) / (m+1).gcd (u^2-1))^3 +
        2*((m+1) / (m+1).gcd (u^2-1))^2 := by
  obtain ⟨hl, hr⟩ := twice_gcd_dvd_gap_and_sum hm hu huv.le hq
  constructor
  · let g := m.gcd (u^2-1)
    let E := m/g
    change u*v ≤ E^3
    have hg : g*E = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    obtain ⟨k, hk⟩ := hl
    have hk₁ : 1 ≤ k := by
      by_contra! h
      have hkz : k = 0 := by omega
      simp [hkz] at hk
      omega
    have hgap : (v-u)+u = v := Nat.sub_add_cancel huv.le
    have hbalance : E*v+k = E*u+k*(u*v) := by
      have h := congrArg (E * ·) hgap
      rw [mul_add, hk] at h
      have heq : E * (2*g*k) = 2*m*k := by
        calc
          _ = 2*(g*E)*k := by ring
          _ = _ := by rw [hg]
      rw [heq] at h
      rw [hq]
      nlinarith
    have hU : k*u < E := by
      by_contra! h
      have hle := Nat.mul_le_mul_right (v-u) h
      have hgap' := congrArg (fun x => k*u*x) hgap
      have hbal' := congrArg (E * ·) hgap
      have hs : 1 < u*u := by nlinarith
      have hs' := Nat.mul_lt_mul_of_pos_left hs (show 0 < k by omega)
      nlinarith only [hle, hgap', hbal', hbalance, hs']
    have hh : (E-k*u)*(E+k*v) + k^2 = E^2 := by
      have ht : E-k*u+k*u = E := Nat.sub_add_cancel hU.le
      have ht' := congrArg (fun t => t*(E+k*v)) ht
      have hb := congrArg (k * ·) hbalance
      nlinarith only [ht', hb]
    have hle : E+k*v ≤ E^2 := by
      have h := Nat.mul_le_mul_right (E+k*v) (show 1 ≤ E-k*u by omega)
      simp only [one_mul] at h
      omega
    have huE : u ≤ E := (by simpa using Nat.mul_le_mul_right u hk₁ : u ≤ k*u).trans hU.le
    have hvE : v ≤ k*v := by simpa using Nat.mul_le_mul_right v hk₁
    calc
      u*v ≤ E*E^2 := Nat.mul_le_mul huE (hvE.trans (by omega))
      _ = E^3 := by ring
  · let g := (m+1).gcd (u^2-1)
    let E := (m+1)/g
    change u*v ≤ E^3+2*E^2
    have hg : g*E = m+1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    obtain ⟨k, hk⟩ := hr
    have hk₁ : 1 ≤ k := by
      by_contra! h
      have hkz : k = 0 := by omega
      simp [hkz] at hk
      omega
    have hbalance : (u+v)*E = k*(u*v+1) := by
      calc
        _ = k*(2*(g*E)) := by rw [hk]; ring
        _ = _ := by rw [hg, hq]; ring
    have hU : E < k*u := by
      by_contra! h
      have hle := Nat.mul_le_mul_left (u+v) h
      have hs : 1 < u*u := by nlinarith
      have hs' := Nat.mul_lt_mul_of_pos_left hs (show 0 < k by omega)
      nlinarith only [hle, hbalance, hs']
    have hV : E < k*v := hU.trans_le (Nat.mul_le_mul_left k huv.le)
    let x := k*u-(E+1)
    let y := k*v-(E+1)
    have hx : k*u = E+1+x := by dsimp [x]; omega
    have hy : k*v = E+1+y := by dsimp [y]; omega
    have hpoly : (k*u+k*v)*E = (k*u)*(k*v)+k^2 := by
      have hb := congrArg (k * ·) hbalance
      nlinarith only [hb]
    have hsum : k*u+k*v ≤ E^2+2*E := by
      rw [hx, hy] at hpoly ⊢
      nlinarith only [hpoly, Nat.zero_le (x*y), Nat.one_le_pow 2 k (by omega)]
    have hmul := Nat.mul_le_mul_right E hsum
    rw [hpoly] at hmul
    have hlarge : u*v ≤ (k*u)*(k*v) := by
      apply Nat.mul_le_mul <;> simpa using Nat.mul_le_mul_right _ hk₁
    calc
      u*v ≤ (k*u)*(k*v)+k^2 := by omega
      _ ≤ (E^2+2*E)*E := hmul
      _ = E^3+2*E^2 := by ring

set_option maxRecDepth 5000 in
private theorem pow_eighteen_le_primorial {n : ℕ} (hn : 100 ≤ n) : n^18 ≤ primorial n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have band (a b : ℕ) (ha : a ≤ n) (hb : n ≤ b) (h : b^18 ≤ primorial a) :
        n^18 ≤ primorial n := (Nat.pow_le_pow_left hb 18).trans (h.trans (primorial_mono ha))
    by_cases h₁ : n ≤ 101
    · exact band 100 101 hn h₁ (by decide +kernel)
    by_cases h₂ : n ≤ 113
    · exact band 101 113 (by omega) h₂ (by decide +kernel)
    by_cases h₃ : n ≤ 200
    · exact band 113 200 (by omega) h₃ (by decide +kernel)
    by_cases h₄ : n ≤ 500
    · exact band 200 500 (by omega) h₄ (by decide +kernel)
    by_cases h₅ : n ≤ 1000000
    · exact band 500 1000000 (by omega) h₅ (by decide +kernel)
    let k := n / 2
    have hk : 500000 ≤ k := by dsimp [k]; omega
    have hkn : k < n := by dsimp [k]; omega
    obtain ⟨r, hr, hkr, hr2k⟩ := Nat.bertrand k (by omega)
    have hrn : r ≤ n := by dsimp [k] at hr2k; omega
    have hcop : r.Coprime (primorial k) := hr.coprime_iff_not_dvd.mpr
      (fun hd => (not_le_of_gt hkr) (hr.dvd_primorial_iff.mp hd))
    have hdiv : r * primorial k ∣ primorial n :=
      hcop.mul_dvd_of_dvd_of_dvd (hr.dvd_primorial_iff.mpr hrn) (primorial_dvd_primorial hkn.le)
    have hpow := Nat.pow_le_pow_left (show 100*n ≤ 201*k by dsimp [k] at *; omega) 18
    rw [mul_pow, mul_pow] at hpow
    norm_num at hpow
    exact (show n^18 ≤ 500000*k^18 by omega).trans
      ((Nat.mul_le_mul (by omega) (ih k hkn (by omega))).trans (Nat.le_of_dvd (primorial_pos _) hdiv))

private theorem both_exceptional_products_gt_cube {p m u v : ℕ} (hp : 100 ≤ p)
    (hm : m*(m+1) = primorial p) (hu : Odd u) (hu₂ : 2 ≤ u)
    (huv : u < v) (hq : u*v = 2*m+1) :
    p^3 < m / m.gcd (u^2-1) ∧ p^3 < (m+1) / (m+1).gcd (u^2-1) := by
  obtain ⟨hl, hr⟩ := exceptional_height_bounds (hm ▸ squarefree_primorial p) hu hu₂ huv hq
  have hdisc : (u*v)^2 = 4*primorial p+1 := by rw [hq, ← hm]; ring
  have hheight : 2*p^9 < u*v := by
    by_contra! h
    have hs := Nat.pow_le_pow_left h 2
    rw [hdisc, show (2*p^9)^2 = 4*p^18 by ring] at hs
    have := pow_eighteen_le_primorial hp
    omega
  constructor
  · by_contra! h
    have h₃ := hl.trans (Nat.pow_le_pow_left h 3)
    rw [← pow_mul] at h₃
    norm_num only [Nat.reduceMul] at h₃
    omega
  · by_contra! h
    have h₃ := Nat.pow_le_pow_left h 3
    have h₂ := Nat.pow_le_pow_left h 2
    rw [← pow_mul] at h₃ h₂
    norm_num only [Nat.reduceMul] at h₃ h₂
    have h69 : 2*p^6 ≤ p^9 := by
      have h₂p : 2 ≤ p^3 := by
        have := Nat.pow_le_pow_left (by omega : 2 ≤ p) 3
        omega
      calc
        2*p^6 ≤ p^3*p^6 := Nat.mul_le_mul_right _ h₂p
        _ = p^9 := by ring
    omega

private theorem four_prime_factors_of_cube_lt {p E : ℕ} (hd : E ∣ primorial p)
    (hp : 100 ≤ p) (he : p^3 < E) : 4 ≤ E.primeFactors.card := by
  have hsf := (squarefree_primorial p).squarefree_of_dvd hd
  have hbound : E ≤ p^E.primeFactors.card := calc
    E = ∏ l ∈ E.primeFactors, l := (Nat.prod_primeFactors_of_squarefree hsf).symm
    _ ≤ ∏ _l ∈ E.primeFactors, p := by
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun l hl => ?_)
      obtain ⟨hlp, hld, _⟩ := Nat.mem_primeFactors.mp hl
      exact hlp.dvd_primorial_iff.mp (hld.trans hd)
    _ = _ := by simp
  by_contra! hc
  exact (not_le_of_gt he) (hbound.trans (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem finite_scan :
    ∀ p : Fin 101, (p : ℕ).Prime →
      (4 * primorial p + 1).sqrt ^ 2 = 4 * primorial p + 1 →
      (4 * primorial p + 1).sqrt.Prime := by
  decide +kernel

private theorem prime_of_small_cutoff {p q : ℕ} (hp : p.Prime) (hle : p ≤ 100)
    (hq : q^2 = 4*primorial p+1) : q.Prime := by
  have hs : (4*primorial p+1).sqrt = q := by rw [← hq, Nat.sqrt_eq']
  exact hs ▸ finite_scan ⟨p, by omega⟩ hp (by rw [hs]; exact hq)

private theorem no_square_root_square {p u : ℕ} (hp : p.Prime)
    (he : (u^2)^2 = 4*primorial p+1) : False := by
  have h₂ := Nat.prime_two.dvd_primorial_iff.mpr hp.two_le
  have hn := Nat.squarefree_iff_prime_squarefree.mp (squarefree_primorial p) 2 Nat.prime_two
  change ¬4 ∣ primorial p at hn
  have hm : primorial p % 4 = 2 := by omega
  have mod16 : (u^2)^2 % 16 = 9 := by omega
  rw [← pow_mul, Nat.pow_mod] at mod16
  have hr := Nat.mod_lt u (by decide : 0 < 16)
  interval_cases u % 16 <;> norm_num at mod16

/-- The cutoff prime lies in the smaller consecutive factor. -/
def H1 : Prop :=
  ∀ p m u v : ℕ, p.Prime → 100 < p → p ∣ m → u.Prime → p < u → u < v →
    u = (2*m+1).minFac → m*(m+1) = primorial p → u*v = 2*m+1 →
    p^3 < m / m.gcd (u^2-1) → p^3 < (m+1) / (m+1).gcd (u^2-1) →
    4 ≤ (m / m.gcd (u^2-1)).primeFactors.card →
    4 ≤ ((m+1) / (m+1).gcd (u^2-1)).primeFactors.card → False

/-- The cutoff prime lies in the larger consecutive factor. -/
def H2 : Prop :=
  ∀ p m u v : ℕ, p.Prime → 100 < p → p ∣ m+1 → u.Prime → p < u → u < v →
    u = (2*m+1).minFac → m*(m+1) = primorial p → u*v = 2*m+1 →
    p^3 < m / m.gcd (u^2-1) → p^3 < (m+1) / (m+1).gcd (u^2-1) →
    4 ≤ (m / m.gcd (u^2-1)).primeFactors.card →
    4 ≤ ((m+1) / (m+1).gcd (u^2-1)).primeFactors.card → False

theorem main : H1 → H2 → OMA.R_oeis_a024206_R1.H2 := by
  intro hleft hright n p hn hp _ ho hd hr
  by_cases hsmall : p ≤ 100
  · exact prime_of_small_cutoff hp hsmall hd
  by_contra hnp
  let u := (n+1).minFac
  have hu : u.Prime := Nat.minFac_prime (by omega)
  have hud : u ∣ n+1 := Nat.minFac_dvd _
  have hpu := hr u hu hud
  have hou : Odd u := hu.odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := hud
  have hsq : u*u ≤ u*v := by
    rw [← pow_two, ← hv]
    exact Nat.minFac_sq_le_self (by omega) hnp
  have huv := Nat.le_of_mul_le_mul_left hsq hu.pos
  have hlt : u < v := by
    apply lt_of_le_of_ne huv
    intro he
    have hpow : n+1 = u^2 := by rw [hv, ← he, pow_two]
    exact no_square_root_square hp (hpow ▸ hd)
  obtain ⟨m, hodd⟩ := ho
  have hnq : n+1 = 2*m+1 := by omega
  have hq : u*v = 2*m+1 := hv.symm.trans hnq
  have hm : m*(m+1) = primorial p := by
    rw [hnq] at hd
    nlinarith
  have hmin : u = (2*m+1).minFac := congrArg Nat.minFac hnq
  obtain ⟨hl, hs⟩ := both_exceptional_products_gt_cube (by omega) hm hou hu.two_le hlt hq
  have hc₁ : 4 ≤ (m / m.gcd (u^2-1)).primeFactors.card :=
    four_prime_factors_of_cube_lt ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)).trans
      (hm ▸ dvd_mul_right m (m+1))) (by omega) hl
  have hc₂ : 4 ≤ ((m+1) / (m+1).gcd (u^2-1)).primeFactors.card :=
    four_prime_factors_of_cube_lt ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)).trans
      (hm ▸ dvd_mul_left (m+1) m)) (by omega) hs
  rcases hp.dvd_mul.mp (hm ▸ hp.dvd_primorial) with hlp | hrp
  · exact hleft p m u v hp (by omega) hlp hu hpu hlt hmin hm hq hl hs hc₁ hc₂
  · exact hright p m u v hp (by omega) hrp hu hpu hlt hmin hm hq hl hs hc₁ hc₂

end OMA.R_oeis_a024206_R1_H2_R1
