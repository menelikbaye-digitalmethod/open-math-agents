import OMAStatements.S_oeis_a078132

namespace OMA.A078132

private theorem prime_mod_ne_zero {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hne : p ≠ m) : p % m ≠ 0 := by
  intro hz
  exact hne ((Nat.dvd_prime_two_le hp hm).mp (Nat.dvd_of_mod_eq_zero hz)).symm

private theorem cube_mod_seven {p : ℕ} (hp : p.Prime) (hne : p ≠ 7) :
    p ^ 3 % 7 = 1 ∨ p ^ 3 % 7 = 6 := by
  have hz := prime_mod_ne_zero hp (by decide : 2 ≤ 7) hne
  have hlt := Nat.mod_lt p (by decide : 0 < 7)
  have hpow : p ^ 3 % 7 = (p % 7) ^ 3 % 7 := Nat.pow_mod ..
  rw [hpow]
  interval_cases h : p % 7 <;> simp_all

private theorem cube_mod_thirteen {p : ℕ} (hp : p.Prime) (hne : p ≠ 13) :
    p ^ 3 % 13 = 1 ∨ p ^ 3 % 13 = 5 ∨ p ^ 3 % 13 = 8 ∨ p ^ 3 % 13 = 12 := by
  have hz := prime_mod_ne_zero hp (by decide : 2 ≤ 13) hne
  have hlt := Nat.mod_lt p (by decide : 0 < 13)
  have hpow : p ^ 3 % 13 = (p % 13) ^ 3 % 13 := Nat.pow_mod ..
  rw [hpow]
  interval_cases h : p % 13 <;> simp_all

private theorem cube_mod_nine (p : ℕ) :
    p ^ 3 % 9 = 0 ∨ p ^ 3 % 9 = 1 ∨ p ^ 3 % 9 = 8 := by
  have hlt := Nat.mod_lt p (by decide : 0 < 9)
  have hpow : p ^ 3 % 9 = (p % 9) ^ 3 % 9 := Nat.pow_mod ..
  rw [hpow]
  interval_cases h : p % 9 <;> simp_all

end OMA.A078132

open OMA.A078132 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078132.main) := by
  rintro ⟨N, hN⟩
  let n := 1638 * (N + 1) + 1058
  have hn7 : n % 7 = 1 := by dsimp [n]; omega
  have hn13 : n % 13 = 5 := by dsimp [n]; omega
  have hn9 : n % 9 = 5 := by dsimp [n]; omega
  obtain ⟨l, hlen, hp, hsum⟩ :=
    hN n (by dsimp [n]; omega) ⟨819 * (N + 1) + 529, by dsimp [n]; omega⟩
      (Or.inr (Or.inr (Or.inr (Or.inl hn9))))
  have hseven : 7 ∈ l := by
    by_contra h
    have hr : ∀ p ∈ l, p ^ 3 % 7 = 1 ∨ p ^ 3 % 7 = 6 :=
      fun p hm => cube_mod_seven (hp p hm).1 (fun he => h (he ▸ hm))
    obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp hlen
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
    rcases hr a (by simp) with ha | ha <;>
      rcases hr b (by simp) with hb | hb <;>
      rcases hr c (by simp) with hc | hc <;>
      rcases hr d (by simp) with hd | hd <;> omega
  have hperm := List.perm_cons_erase hseven
  have hlen₃ : (l.erase 7).length = 3 := by
    have he := hperm.length_eq
    simp only [List.length_cons] at he
    omega
  have hsum₃ : 7 ^ 3 + ((l.erase 7).map (· ^ 3)).sum = n := by
    simpa using ((hperm.map (· ^ 3)).sum_eq.symm.trans hsum)
  have hthirteen : 13 ∈ l.erase 7 := by
    by_contra h
    have hr : ∀ p ∈ l.erase 7,
        p ^ 3 % 13 = 1 ∨ p ^ 3 % 13 = 5 ∨ p ^ 3 % 13 = 8 ∨ p ^ 3 % 13 = 12 :=
      fun p hm => cube_mod_thirteen (hp p (List.mem_of_mem_erase hm)).1 (fun he => h (he ▸ hm))
    obtain ⟨a, b, c, he⟩ := List.length_eq_three.mp hlen₃
    rw [he] at hr hsum₃
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum₃
    rcases hr a (by simp) with ha | ha | ha | ha <;>
      rcases hr b (by simp) with hb | hb | hb | hb <;>
      rcases hr c (by simp) with hc | hc | hc | hc <;> omega
  have hperm' := List.perm_cons_erase hthirteen
  have hlen₂ : ((l.erase 7).erase 13).length = 2 := by
    have he := hperm'.length_eq
    simp only [List.length_cons] at he
    omega
  have hsum₂ : 7 ^ 3 + (13 ^ 3 + (((l.erase 7).erase 13).map (· ^ 3)).sum) = n := by
    have he : 13 ^ 3 + (((l.erase 7).erase 13).map (· ^ 3)).sum =
        ((l.erase 7).map (· ^ 3)).sum := by
      simpa only [List.map_cons, List.sum_cons] using (hperm'.map (· ^ 3)).sum_eq.symm
    rw [he, hsum₃]
  obtain ⟨a, b, he⟩ := List.length_eq_two.mp hlen₂
  rw [he] at hsum₂
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum₂
  rcases cube_mod_nine a with ha | ha | ha <;>
    rcases cube_mod_nine b with hb | hb | hb <;> omega
