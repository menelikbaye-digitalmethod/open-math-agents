import OMAStatements.S_oeis_a346659

open OMA.S_oeis_a346659

private lemma oma_prime_square_obstruction {q p r : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hr : r.Prime) (h : q ^ 2 ∣ p * r) : p * r = q ^ 2 := by
  rw [pow_two] at h ⊢
  have left {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
      (h : q * q ∣ a * b) (hd : q ∣ a) : a * b = q * q := by
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq ha).mp hd
    rw [(Nat.prime_dvd_prime_iff_eq hq hb).mp (Nat.dvd_of_mul_dvd_mul_left hq.pos h)]
  rcases hq.dvd_mul.mp ((dvd_mul_right q q).trans h) with hp' | hr'
  · exact left hp hr h hp'
  · rw [mul_comm p r] at h ⊢
    exact left hr hp h hr'

/-- Every prime in this progression has a repeated prime factor on either side. -/
private lemma progression_included {r : ℕ} (hr : r.Prime)
    (hclass : r ≡ 173 [MOD 225]) : r ∈ S := by
  change r % 225 = 173 % 225 at hclass
  refine ⟨hr, ?_⟩
  rintro ⟨p,q,hp,hq,h | h⟩
  · have hd : 3^2 ∣ p*q := by omega
    have he := oma_prime_square_obstruction (by decide : Nat.Prime 3) hp hq hd
    omega
  · have hd : 5^2 ∣ p*q := by omega
    have he := oma_prime_square_obstruction (by decide : Nat.Prime 5) hp hq hd
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a346659.main := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨r,hr,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (q:=225) (a:=173) (by decide) (by decide)
  exact ⟨r, progression_included hp hmod, hr⟩
