import OMAStatements.S_oeis_a343311

/-!
Proof of OEIS A343311: a positive integer n is the sum of three distinct positive
integers dividing their product iff n is composite, > 1, and not in {4, 8, 9, 25}.
-/

set_option maxRecDepth 100000 in

private theorem smallCertificate :
    ∀ x y z : Fin 26, 0 < x.val → 0 < y.val → 0 < z.val →
      x.val ≠ y.val → x.val ≠ z.val → y.val ≠ z.val →
      (x.val + y.val + z.val = 8 ∨ x.val + y.val + z.val = 9 ∨
        x.val + y.val + z.val = 25) →
      ¬ (x.val + y.val + z.val) ∣ x.val * y.val * z.val := by
  decide +kernel

private theorem smallExcluded {n x y z : Nat}
    (hn : n = 8 ∨ n = 9 ∨ n = 25)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hsum : x + y + z = n) (hdvd : n ∣ x * y * z) : False := by
  have h := smallCertificate ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨z, by omega⟩
    hx hy hz hxy hxz hyz (by change x + y + z = 8 ∨ x + y + z = 9 ∨ x + y + z = 25; omega)
  exact h (hsum ▸ hdvd)

theorem OMA.solution : type_of% @OMA.S_oeis_a343311.main := by
  intro n
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, hsum, hdvd⟩
    have hn6 : 6 ≤ n := by omega
    refine ⟨by omega, ?_, by omega, ?_, ?_, ?_⟩
    · intro hp
      have hdiv : n ∣ x ∨ n ∣ y ∨ n ∣ z := by
        rcases hp.dvd_mul.mp hdvd with hxy' | hz'
        · rcases hp.dvd_mul.mp hxy' with hx' | hy'
          · exact Or.inl hx'
          · exact Or.inr (Or.inl hy')
        · exact Or.inr (Or.inr hz')
      rcases hdiv with h | h | h
      · have := Nat.le_of_dvd hx h; omega
      · have := Nat.le_of_dvd hy h; omega
      · have := Nat.le_of_dvd hz h; omega
    · intro h
      exact smallExcluded (Or.inl h) hx hy hz hxy hxz hyz hsum hdvd
    · intro h
      exact smallExcluded (Or.inr (Or.inl h)) hx hy hz hxy hxz hyz hsum hdvd
    · intro h
      exact smallExcluded (Or.inr (Or.inr h)) hx hy hz hxy hxz hyz hsum hdvd
  · rintro ⟨h1, hprime, hn4, hn8, hn9, hn25⟩
    rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2
    · have hn_ne2 : n ≠ 2 := by
        rintro rfl
        exact hprime Nat.prime_two
      set k := n / 2
      have hk : 2 * k = n := by omega
      have hk3 : 3 ≤ k := by omega
      have hk4 : k ≠ 4 := by omega
      exact ⟨2, k, k - 2, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by rw [← hk]; exact dvd_mul_right _ _⟩
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hp2 : p ≠ 2 := by
        rintro hp2eq
        rw [hp2eq] at hpn
        omega
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      set b := n / p
      have hnb : p * b = n := Nat.mul_div_cancel' hpn
      have hsq : p * p ≤ n := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) hprime
      have hpb_le : p ≤ b := by
        have : p * p ≤ p * b := by omega
        exact Nat.le_of_mul_le_mul_left this hp.pos
      by_cases hpb : p = b
      · have hnp : n = p * p := by rw [← hnb, hpb]
        have hp7 : 7 ≤ p := by
          by_contra hlt
          have hcases : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
          rcases hcases with h | h | h | h <;> (rw [h] at hnp; omega)
        have hlt : 5 * p < n := by nlinarith
        refine ⟨p, 2 * p, n - 3 * p, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, ?_⟩
        refine ⟨2 * (n - 3 * p), ?_⟩
        calc
          p * (2 * p) * (n - 3 * p) = (p * p) * (2 * (n - 3 * p)) := by ring
          _ = n * (2 * (n - 3 * p)) := by rw [← hnp]
      · have hlt_pb : p < b := by omega
        have hlt_bz : p + 2 * b < n := by nlinarith
        refine ⟨p, b, n - p - b, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, ?_⟩
        rw [← hnb]
        exact dvd_mul_right _ _
