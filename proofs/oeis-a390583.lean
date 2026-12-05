import OMAStatements.S_oeis_a390583
import Mathlib

/-! A390583: with `y = x + d`, `x = a g`, `d = D g`, `gcd a D = 1`, Descartes' relation for radii `x, y, R, R` gives `R D² = 4 a (a+D) (2a+D) g`; as `gcd g R = 1`, `D² = g q` with `q ∣ 16`, and the cases `q = 1, 4, 8` give `d = D³, 2 (D/2)³, (D/2)³` while `q = 2, 16` contradict coprimality. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a390583.main := by
  intro x y R hx hxy hyR hc hd
  obtain ⟨d, rfl⟩ := le_iff_exists_add.1 hxy
  have hR : 0 < R := by omega
  rw [OMA.S_oeis_a390583.descartes] at hd
  field_simp at hd
  norm_cast at hd
  obtain ⟨g, a, D, hg, hab, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left d hx)
  simp [Nat.gcd_mul_right, hab.gcd_eq_one] at hc ⊢
  have hF : R * D ^ 2 = 4 * a * (a + D) * (2 * a + D) * g :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < R * g ^ 2) (by linarith)
  obtain ⟨q, hq⟩ := hc.dvd_of_dvd_mul_left (Dvd.intro_left _ hF.symm)
  have hG : R * q = 4 * a * (a + D) * (2 * a + D) := Nat.eq_of_mul_eq_mul_right hg (by grind)
  have hqc : q.Coprime (a * (a + D)) := .coprime_dvd_left ⟨g, by lia⟩
    (by simpa [Nat.coprime_mul_iff_right] using hab.symm : (D ^ 2).Coprime _)
  obtain ⟨t, ht⟩ : q ∣ 4 * (2 * a + D) := hqc.dvd_of_dvd_mul_right ⟨R, by grind⟩
  have h16 : q ∣ 16 := hqc.dvd_of_dvd_mul_right
    ((Nat.dvd_add_right (b := 4 * D ^ 2) ⟨4 * g, by grind⟩).1 ⟨(2 * a + D) * t, by grind⟩)
  have := Nat.le_of_dvd (by simp) h16
  interval_cases q <;> simp at h16
  · exact ⟨D, .inl (by grind)⟩
  all_goals obtain ⟨E, rfl | rfl⟩ := D.even_or_odd' <;> try grind
  · cases Nat.eq_one_of_dvd_coprimes hc (by grind : 2 ∣ g) (by grind : 2 ∣ R)
  iterate 2 exact ⟨E, by grind⟩
  obtain ⟨F, rfl | rfl⟩ := E.even_or_odd'
  · cases Nat.eq_one_of_dvd_coprimes hqc (by decide : 2 ∣ 16) (Dvd.dvd.mul_right (by omega) _)
  grind
