import OMAStatements.S_mo_98766

/-!
# Proof of mo-98766: Products of two primes form a primitive set

If `p * q ∣ r * s` with `p, q, r, s` prime, then `p` divides `r` or `s`. Since `p, r, s` are prime,
`p = r` or `p = s`. Cancelling that prime from `p * q ∣ r * s` leaves the remaining prime `q`
dividing the remaining prime on the right, forcing equality `p * q = r * s`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_98766.main := by
  intro p q r s hp hq hr hs hdvd
  rcases hp.dvd_mul.mp (dvd_of_mul_right_dvd hdvd) with hpr | hps
  · have h_eq : p = r := (hr.eq_one_or_self_of_dvd p hpr).resolve_left hp.ne_one
    subst h_eq
    have hqs : q ∣ s := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
    have h_eq2 : q = s := (hs.eq_one_or_self_of_dvd q hqs).resolve_left hq.ne_one
    subst h_eq2
    rfl
  · have h_eq : p = s := (hs.eq_one_or_self_of_dvd p hps).resolve_left hp.ne_one
    subst h_eq
    have hqr : q ∣ r := by
      rw [mul_comm] at hdvd
      exact (Nat.mul_dvd_mul_iff_right hp.pos).mp hdvd
    have h_eq2 : q = r := (hr.eq_one_or_self_of_dvd q hqr).resolve_left hq.ne_one
    subst h_eq2
    exact mul_comm p q
