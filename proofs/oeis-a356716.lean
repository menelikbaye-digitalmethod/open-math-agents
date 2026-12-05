import OMAStatements.S_oeis_a356716

/-!
# Proof of OEIS A356716 Conjecture (i)

Given `m = x^2 + x * y - y^2` with `gcd(x, y) = 1`, define the sequences `d, c, w : ℕ → ℤ` via
Fibonacci numbers (`fibZ`):
* for odd `n = 2*k + 1` (`k >= 0`): `d(2*k+1) = x * F(2*k) - y * F(2*k-1)`
* for even `n = 2*k + 2` (`k >= 0`): `d(2*k+2) = x * F(2*k) + y * F(2*k+1)`
* `c(n) = d(n + 2) - d(n)`
* `w(n) = c(n)^2 + c(n) * d(n) - d(n)^2`.

By the Fibonacci identity `F(r + 2) = 3 * F(r) - F(r - 2)` and Cassini's identity:
1. `c(n)^2 - c(n) * d(n) - d(n)^2 = m`,
2. `2 * (c(n)^2)^3 + 2 * (-(d(n)^2))^3 + (-w(n))^3 = (c(n)^2 - c(n)*d(n) - d(n)^2)^3 = m^3`,
3. `(c(n), d(n))` is obtained from `(x, y)` by a unimodular integer matrix, so `gcd(c(n), d(n)) = 1`
   and hence `gcd(c(n)^2, -(d(n)^2), -w(n)) = 1`,
4. `d(n) = 3 * d(n - 2) - d(n - 4)` and `w(n) = 8 * w(n - 2) - 8 * w(n - 4) + w(n - 6)`.
-/

namespace OMA.A356716Proof

open OMA.S_oeis_a356716

/-! ### Part 1: Fibonacci helpers and Cassini identity -/

private def fibZ : ℤ → ℤ
  | Int.ofNat n => (Nat.fib n : ℤ)
  | Int.negSucc n => if n % 2 = 0 then (Nat.fib (n + 1) : ℤ) else -(Nat.fib (n + 1) : ℤ)

private lemma fibZ_add_two (k : ℤ) : fibZ (k + 2) = fibZ (k + 1) + fibZ k := by
  cases k with
  | ofNat n =>
    change (Nat.fib (n + 2) : ℤ) = (Nat.fib (n + 1) : ℤ) + (Nat.fib n : ℤ)
    rw [Nat.fib_add_two]
    push_cast; ring
  | negSucc n =>
    cases n with
    | zero => decide
    | succ m =>
      cases m with
      | zero => decide
      | succ r =>
        change fibZ (Int.negSucc r) = fibZ (Int.negSucc (r + 1)) + fibZ (Int.negSucc (r + 2))
        unfold fibZ
        have hfib : (Nat.fib (r + 3) : ℤ) = (Nat.fib (r + 2) : ℤ) + (Nat.fib (r + 1) : ℤ) := by
          rw [Nat.fib_add_two]; push_cast; ring
        have hmod1 : (r + 2) % 2 = r % 2 := by omega
        by_cases hr : r % 2 = 0
        · have hr1 : ¬ ((r + 1) % 2 = 0) := by omega
          simp only [hr, hr1, hmod1, ↓reduceIte]
          linarith
        · have hr1 : (r + 1) % 2 = 0 := by omega
          simp only [hr, hr1, hmod1, ↓reduceIte]
          linarith

private lemma fibZ_step_two (k : ℤ) : fibZ (k + 4) = 3 * fibZ (k + 2) - fibZ k := by
  have h1 : fibZ (k + 4) = fibZ (k + 3) + fibZ (k + 2) := by
    simpa [show k + 2 + 2 = k + 4 by ring, show k + 2 + 1 = k + 3 by ring] using fibZ_add_two (k + 2)
  have h2 : fibZ (k + 3) = fibZ (k + 2) + fibZ (k + 1) := by
    simpa [show k + 1 + 2 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring] using fibZ_add_two (k + 1)
  have h3 := fibZ_add_two k
  linarith

private lemma cassini_even (k : ℕ) :
    fibZ (2 * (k : ℤ) + 1) * fibZ (2 * (k : ℤ) - 1) - fibZ (2 * (k : ℤ)) ^ 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 := fibZ_add_two (2 * (k : ℤ) + 1)
    have h2 := fibZ_add_two (2 * (k : ℤ))
    have h3 := fibZ_add_two (2 * (k : ℤ) - 1)
    have ha : (2 * ((k + 1 : ℕ) : ℤ) + 1) = 2 * (k : ℤ) + 3 := by push_cast; ring
    have hb : (2 * ((k + 1 : ℕ) : ℤ) - 1) = 2 * (k : ℤ) + 1 := by push_cast; ring
    have hc : (2 * ((k + 1 : ℕ) : ℤ)) = 2 * (k : ℤ) + 2 := by push_cast; ring
    rw [ha, hb, hc]
    have h1' : fibZ (2 * (k : ℤ) + 3) = fibZ (2 * (k : ℤ) + 2) + fibZ (2 * (k : ℤ) + 1) := by
      simpa [show 2 * (k : ℤ) + 1 + 2 = 2 * (k : ℤ) + 3 by ring,
        show 2 * (k : ℤ) + 1 + 1 = 2 * (k : ℤ) + 2 by ring] using h1
    have h3' : fibZ (2 * (k : ℤ) + 1) = fibZ (2 * (k : ℤ)) + fibZ (2 * (k : ℤ) - 1) := by
      simpa [show 2 * (k : ℤ) - 1 + 2 = 2 * (k : ℤ) + 1 by ring,
        show 2 * (k : ℤ) - 1 + 1 = 2 * (k : ℤ) by ring] using h3
    rw [h1', h2]
    linear_combination ih + (fibZ (2 * (k : ℤ) + 1)) * h3'

private lemma cassini_odd (k : ℕ) :
    fibZ (2 * (k : ℤ) + 2) * fibZ (2 * (k : ℤ)) - fibZ (2 * (k : ℤ) + 1) ^ 2 = -1 := by
  have he := cassini_even k
  have h1 := fibZ_add_two (2 * (k : ℤ))
  have h2 := fibZ_add_two (2 * (k : ℤ) - 1)
  have h2' : fibZ (2 * (k : ℤ) + 1) = fibZ (2 * (k : ℤ)) + fibZ (2 * (k : ℤ) - 1) := by
    simpa [show 2 * (k : ℤ) - 1 + 2 = 2 * (k : ℤ) + 1 by ring,
      show 2 * (k : ℤ) - 1 + 1 = 2 * (k : ℤ) by ring] using h2
  rw [h1]
  linear_combination -he - fibZ (2 * (k : ℤ) + 1) * h2'

/-! ### Part 2: General quadratic recurrence and coprimality under unimodular maps -/

private lemma quad_rec (u v : ℕ → ℤ)
    (hu : ∀ k, u (k + 2) = 3 * u (k + 1) - u k)
    (hv : ∀ k, v (k + 2) = 3 * v (k + 1) - v k)
    (k : ℕ) :
    let q := fun j => u j ^ 2 + u j * v j - v j ^ 2
    q (k + 3) = 8 * q (k + 2) - 8 * q (k + 1) + q k := by
  dsimp only
  have hu2 := hu k
  have hu3 := hu (k + 1)
  have hv2 := hv k
  have hv3 := hv (k + 1)
  rw [hu3, hu2, hv3, hv2]
  ring

private lemma gcd_unimodular {a b c d x y : ℤ}
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1)
    (hcop : Int.gcd x y = 1) :
    Int.gcd (a * x + b * y) (c * x + d * y) = 1 := by
  set u := a * x + b * y
  set v := c * x + d * y
  set g : ℤ := (Int.gcd u v : ℤ)
  have hgu : g ∣ u := Int.gcd_dvd_left u v
  have hgv : g ∣ v := Int.gcd_dvd_right u v
  have hgx : g ∣ x := by
    rcases hdet with h1 | hm1
    · have : x = d * u - b * v := by dsimp only [u, v]; linear_combination -x * h1
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hgu d) (dvd_mul_of_dvd_right hgv b)
    · have : x = b * v - d * u := by dsimp only [u, v]; linear_combination x * hm1
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hgv b) (dvd_mul_of_dvd_right hgu d)
  have hgy : g ∣ y := by
    rcases hdet with h1 | hm1
    · have : y = a * v - c * u := by dsimp only [u, v]; linear_combination -y * h1
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hgv a) (dvd_mul_of_dvd_right hgu c)
    · have : y = c * u - a * v := by dsimp only [u, v]; linear_combination y * hm1
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hgu c) (dvd_mul_of_dvd_right hgv a)
  have hgdvd : Int.gcd u v ∣ Int.gcd x y := Int.dvd_gcd hgx hgy
  rw [hcop] at hgdvd
  exact Nat.eq_one_of_dvd_one hgdvd

private lemma gcd_sq_triple {c d w : ℤ} (hcop : Int.gcd c d = 1) :
    Int.gcd (c ^ 2) (Int.gcd (-(d ^ 2)) (-w)) = 1 := by
  have hcop2 : Int.gcd (c ^ 2) (d ^ 2) = 1 := by
    have hnat : Nat.Coprime c.natAbs d.natAbs := hcop
    have hsq : Nat.Coprime (c.natAbs ^ 2) (d.natAbs ^ 2) := (hnat.pow_left 2).pow_right 2
    simpa [Int.gcd, Int.natAbs_pow] using hsq
  set g := Int.gcd (c ^ 2) (Int.gcd (-(d ^ 2)) (-w))
  have hg1 : (g : ℤ) ∣ c ^ 2 := Int.gcd_dvd_left _ _
  have hg23 : (g : ℤ) ∣ (Int.gcd (-(d ^ 2)) (-w) : ℤ) := Int.gcd_dvd_right _ _
  have hg2' : (g : ℤ) ∣ -(d ^ 2) := dvd_trans hg23 (Int.gcd_dvd_left _ _)
  have hg2 : (g : ℤ) ∣ d ^ 2 := dvd_neg.mp hg2'
  have hgdvd : g ∣ Int.gcd (c ^ 2) (d ^ 2) := Int.dvd_gcd hg1 hg2
  rw [hcop2] at hgdvd
  exact Nat.eq_one_of_dvd_one hgdvd

/-! ### Part 3: Main Theorem -/

theorem main_proof :
    ∀ m : ℤ, IsA089270 m → 5 < m →
      ∃ d c w : ℕ → ℤ,
        (∀ n ≥ 1,
          2 * (c n ^ 2) ^ 3 + 2 * (-(d n ^ 2)) ^ 3 + (-w n) ^ 3 = m ^ 3 ∧
          Int.gcd (c n ^ 2) (Int.gcd (-(d n ^ 2)) (-w n)) = 1) ∧
        (∀ n ≥ 5, d n = 3 * d (n - 2) - d (n - 4)) ∧
        (∀ n ≥ 1, c n = d (n + 2) - d n) ∧
        (∀ n ≥ 7, w n = 8 * w (n - 2) - 8 * w (n - 4) + w (n - 6)) := by
  intro m hm _
  rcases hm with ⟨_, x, y, hcop, hm_eq⟩
  let d : ℕ → ℤ := fun n =>
    if n % 2 = 1 then
      let k := (n - 1) / 2
      x * fibZ (2 * (k : ℤ)) - y * fibZ (2 * (k : ℤ) - 1)
    else
      let k := (n - 2) / 2
      x * fibZ (2 * (k : ℤ)) + y * fibZ (2 * (k : ℤ) + 1)
  let c : ℕ → ℤ := fun n => d (n + 2) - d n
  let w : ℕ → ℤ := fun n => c n ^ 2 + c n * d n - d n ^ 2
  have hd_odd : ∀ k : ℕ, d (2 * k + 1) = x * fibZ (2 * (k : ℤ)) - y * fibZ (2 * (k : ℤ) - 1) := by
    intro k; dsimp only [d]; simp [show (2 * k + 1) % 2 = 1 by omega]
  have hd_even : ∀ k : ℕ, d (2 * k + 2) = x * fibZ (2 * (k : ℤ)) + y * fibZ (2 * (k : ℤ) + 1) := by
    intro k; dsimp only [d]
    simp
  have hc_odd : ∀ k : ℕ, c (2 * k + 1) = x * fibZ (2 * (k : ℤ) + 1) - y * fibZ (2 * (k : ℤ)) := by
    intro k
    dsimp only [c]
    rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega, hd_odd (k + 1), hd_odd k]
    have h1 := fibZ_add_two (2 * (k : ℤ))
    have h2 := fibZ_add_two (2 * (k : ℤ) - 1)
    have h2' : fibZ (2 * (k : ℤ) + 1) = fibZ (2 * (k : ℤ)) + fibZ (2 * (k : ℤ) - 1) := by
      simpa [show 2 * (k : ℤ) - 1 + 2 = 2 * (k : ℤ) + 1 by ring,
        show 2 * (k : ℤ) - 1 + 1 = 2 * (k : ℤ) by ring] using h2
    have ha : 2 * ((k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 2 := by push_cast; ring
    have hb : 2 * ((k + 1 : ℕ) : ℤ) - 1 = 2 * (k : ℤ) + 1 := by push_cast; ring
    rw [hb, ha, h1, h2']; ring
  have hc_even : ∀ k : ℕ, c (2 * k + 2) = x * fibZ (2 * (k : ℤ) + 1) + y * fibZ (2 * (k : ℤ) + 2) := by
    intro k
    dsimp only [c]
    rw [show 2 * k + 2 + 2 = 2 * (k + 1) + 2 by omega, hd_even (k + 1), hd_even k]
    have h1 := fibZ_add_two (2 * (k : ℤ))
    have h2 := fibZ_add_two (2 * (k : ℤ) + 1)
    have ha : 2 * ((k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 2 := by push_cast; ring
    have hb : 2 * ((k + 1 : ℕ) : ℤ) + 1 = 2 * (k : ℤ) + 3 := by push_cast; ring
    have h2' : fibZ (2 * (k : ℤ) + 3) = fibZ (2 * (k : ℤ) + 2) + fibZ (2 * (k : ℤ) + 1) := by
      simpa [show 2 * (k : ℤ) + 1 + 2 = 2 * (k : ℤ) + 3 by ring,
        show 2 * (k : ℤ) + 1 + 1 = 2 * (k : ℤ) + 2 by ring] using h2
    rw [hb, ha, h2', h1]; ring
  have hd_rec_odd : ∀ k : ℕ, d (2 * (k + 2) + 1) = 3 * d (2 * (k + 1) + 1) - d (2 * k + 1) := by
    intro k
    rw [hd_odd (k + 2), hd_odd (k + 1), hd_odd k]
    have h1 := fibZ_step_two (2 * (k : ℤ))
    have h2 := fibZ_step_two (2 * (k : ℤ) - 1)
    have ha : 2 * ((k + 2 : ℕ) : ℤ) = 2 * (k : ℤ) + 4 := by push_cast; ring
    have hb : 2 * ((k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 2 := by push_cast; ring
    have hc : 2 * ((k + 2 : ℕ) : ℤ) - 1 = 2 * (k : ℤ) - 1 + 4 := by push_cast; ring
    have hd' : 2 * ((k + 1 : ℕ) : ℤ) - 1 = 2 * (k : ℤ) - 1 + 2 := by push_cast; ring
    rw [hc, hd', ha, hb, h1, h2]; ring
  have hd_rec_even : ∀ k : ℕ, d (2 * (k + 2) + 2) = 3 * d (2 * (k + 1) + 2) - d (2 * k + 2) := by
    intro k
    rw [hd_even (k + 2), hd_even (k + 1), hd_even k]
    have h1 := fibZ_step_two (2 * (k : ℤ))
    have h2 := fibZ_step_two (2 * (k : ℤ) + 1)
    have ha : 2 * ((k + 2 : ℕ) : ℤ) = 2 * (k : ℤ) + 4 := by push_cast; ring
    have hb : 2 * ((k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 2 := by push_cast; ring
    have hc : 2 * ((k + 2 : ℕ) : ℤ) + 1 = 2 * (k : ℤ) + 1 + 4 := by push_cast; ring
    have hd' : 2 * ((k + 1 : ℕ) : ℤ) + 1 = 2 * (k : ℤ) + 1 + 2 := by push_cast; ring
    rw [hc, hd', ha, hb, h1, h2]; ring
  refine ⟨d, c, w, ?_, ?_, fun _ _ => rfl, ?_⟩
  · intro n hn
    rcases Nat.even_or_odd (n - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hne : n = 2 * k + 1 := by omega
      rw [hne]
      have hform : c (2 * k + 1) ^ 2 - c (2 * k + 1) * d (2 * k + 1) - d (2 * k + 1) ^ 2 = m := by
        rw [hc_odd k, hd_odd k, ← hm_eq]
        have hcas := cassini_even k
        have hfib : fibZ (2 * (k : ℤ) + 1) = fibZ (2 * (k : ℤ)) + fibZ (2 * (k : ℤ) - 1) := by
          simpa [show 2 * (k : ℤ) - 1 + 2 = 2 * (k : ℤ) + 1 by ring,
            show 2 * (k : ℤ) - 1 + 1 = 2 * (k : ℤ) by ring] using fibZ_add_two (2 * (k : ℤ) - 1)
        rw [hfib] at hcas ⊢
        linear_combination (x ^ 2 + x * y - y ^ 2) * hcas
      have hcube : 2 * (c (2 * k + 1) ^ 2) ^ 3 + 2 * (-(d (2 * k + 1) ^ 2)) ^ 3 +
          (-w (2 * k + 1)) ^ 3 = m ^ 3 := by
        rw [← hform]; dsimp only [w]; ring
      have hcd_cop : Int.gcd (c (2 * k + 1)) (d (2 * k + 1)) = 1 := by
        rw [hc_odd k, hd_odd k]
        have hdet : fibZ (2 * (k : ℤ) + 1) * (-fibZ (2 * (k : ℤ) - 1)) -
            (-fibZ (2 * (k : ℤ))) * fibZ (2 * (k : ℤ)) = -1 := by
          linarith [cassini_even k]
        have hres := gcd_unimodular (a := fibZ (2 * (k : ℤ) + 1)) (b := -fibZ (2 * (k : ℤ)))
          (c := fibZ (2 * (k : ℤ))) (d := -fibZ (2 * (k : ℤ) - 1)) (Or.inr hdet) hcop
        have h1eq : fibZ (2 * (k : ℤ) + 1) * x + (-fibZ (2 * (k : ℤ))) * y =
            x * fibZ (2 * (k : ℤ) + 1) - y * fibZ (2 * (k : ℤ)) := by ring
        have h2eq : fibZ (2 * (k : ℤ)) * x + (-fibZ (2 * (k : ℤ) - 1)) * y =
            x * fibZ (2 * (k : ℤ)) - y * fibZ (2 * (k : ℤ) - 1) := by ring
        rwa [h1eq, h2eq] at hres
      exact ⟨hcube, gcd_sq_triple hcd_cop⟩
    · have hne : n = 2 * k + 2 := by omega
      rw [hne]
      have hform : c (2 * k + 2) ^ 2 - c (2 * k + 2) * d (2 * k + 2) - d (2 * k + 2) ^ 2 = m := by
        rw [hc_even k, hd_even k, ← hm_eq]
        have hcas := cassini_odd k
        have hfib := fibZ_add_two (2 * (k : ℤ))
        rw [hfib] at hcas ⊢
        linear_combination -(x ^ 2 + x * y - y ^ 2) * hcas
      have hcube : 2 * (c (2 * k + 2) ^ 2) ^ 3 + 2 * (-(d (2 * k + 2) ^ 2)) ^ 3 +
          (-w (2 * k + 2)) ^ 3 = m ^ 3 := by
        rw [← hform]; dsimp only [w]; ring
      have hcd_cop : Int.gcd (c (2 * k + 2)) (d (2 * k + 2)) = 1 := by
        rw [hc_even k, hd_even k]
        have hdet : fibZ (2 * (k : ℤ) + 1) * fibZ (2 * (k : ℤ) + 1) -
            fibZ (2 * (k : ℤ) + 2) * fibZ (2 * (k : ℤ)) = 1 := by
          linarith [cassini_odd k]
        have hres := gcd_unimodular (Or.inl hdet) hcop
        have h1eq : fibZ (2 * (k : ℤ) + 1) * x + fibZ (2 * (k : ℤ) + 2) * y =
            x * fibZ (2 * (k : ℤ) + 1) + y * fibZ (2 * (k : ℤ) + 2) := by ring
        have h2eq : fibZ (2 * (k : ℤ)) * x + fibZ (2 * (k : ℤ) + 1) * y =
            x * fibZ (2 * (k : ℤ)) + y * fibZ (2 * (k : ℤ) + 1) := by ring
        rwa [h1eq, h2eq] at hres
      exact ⟨hcube, gcd_sq_triple hcd_cop⟩
  · intro n hn
    rcases Nat.even_or_odd (n - 5) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show n - 2 = 2 * (k + 1) + 1 by omega, show n - 4 = 2 * k + 1 by omega,
        show n = 2 * (k + 2) + 1 by omega]
      exact hd_rec_odd k
    · rw [show n - 2 = 2 * (k + 1) + 2 by omega, show n - 4 = 2 * k + 2 by omega,
        show n = 2 * (k + 2) + 2 by omega]
      exact hd_rec_even k
  · intro n hn
    rcases Nat.even_or_odd (n - 7) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show n - 2 = 2 * (k + 2) + 1 by omega, show n - 4 = 2 * (k + 1) + 1 by omega,
        show n - 6 = 2 * k + 1 by omega, show n = 2 * (k + 3) + 1 by omega]
      have hcu : ∀ t, c (2 * (t + 2) + 1) = 3 * c (2 * (t + 1) + 1) - c (2 * t + 1) := by
        intro t
        dsimp only [c]
        have h1 := hd_rec_odd (t + 1)
        have h2 := hd_rec_odd t
        rw [show 2 * (t + 2) + 1 + 2 = 2 * (t + 1 + 2) + 1 by omega,
          show 2 * (t + 1) + 1 + 2 = 2 * (t + 1 + 1) + 1 by omega,
          show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by omega]
        linarith
      exact quad_rec (fun t => c (2 * t + 1)) (fun t => d (2 * t + 1)) hcu hd_rec_odd k
    · rw [show n - 2 = 2 * (k + 2) + 2 by omega, show n - 4 = 2 * (k + 1) + 2 by omega,
        show n - 6 = 2 * k + 2 by omega, show n = 2 * (k + 3) + 2 by omega]
      have hcu : ∀ t, c (2 * (t + 2) + 2) = 3 * c (2 * (t + 1) + 2) - c (2 * t + 2) := by
        intro t
        dsimp only [c]
        have h1 := hd_rec_even (t + 1)
        have h2 := hd_rec_even t
        rw [show 2 * (t + 2) + 2 + 2 = 2 * (t + 1 + 2) + 2 by omega,
          show 2 * (t + 1) + 2 + 2 = 2 * (t + 1 + 1) + 2 by omega,
          show 2 * t + 2 + 2 = 2 * (t + 1) + 2 by omega]
        linarith
      exact quad_rec (fun t => c (2 * t + 2)) (fun t => d (2 * t + 2)) hcu hd_rec_even k

end OMA.A356716Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a356716.main :=
  OMA.A356716Proof.main_proof
