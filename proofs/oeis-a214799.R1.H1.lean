import OMAReductions.R_oeis_a214799_R1

open OMA.S_oeis_a214799

namespace OMA_oeis_a214799

private def e2 (m : ℕ) (i : Fin (m + 3)) : ℕ :=
  if i.val ≤ m then i.val else m + 1

private def e3 (m : ℕ) (i : Fin (m + 3)) : ℕ :=
  if i.val ≤ m then (m - i.val) / 2 + 1 else 0

private def p57 (m : ℕ) (i : Fin (m + 3)) : ℕ :=
  if i.val ≤ m then (if (m - i.val) % 2 = 0 then 5 else 7)
  else (if i.val = m + 1 then 5 else 7)

private def elem (m : ℕ) (i : Fin (m + 3)) : ℕ :=
  2 ^ e2 m i * 3 ^ e3 m i * p57 m i

private lemma p57_mem (m : ℕ) (i : Fin (m + 3)) : p57 m i = 5 ∨ p57 m i = 7 := by
  unfold p57
  split_ifs <;> simp

private lemma elem_pos (m : ℕ) (i : Fin (m + 3)) : 0 < elem m i := by
  unfold elem
  rcases p57_mem m i with h | h <;> rw [h] <;> positivity

private lemma gcd_mul_split {a b c d : ℕ}
    (hab : Nat.Coprime a b) (had : Nat.Coprime a d) (hbc : Nat.Coprime b c) :
    Nat.gcd (a * b) (c * d) = Nat.gcd a c * Nat.gcd b d := by
  rw [Nat.gcd_comm (a * b), hab.gcd_mul (c * d), Nat.gcd_comm _ a, Nat.gcd_comm _ b]
  have h1 : Nat.gcd a (c * d) = Nat.gcd a c := had.symm.gcd_mul_right_cancel_right c
  have h2 : Nat.gcd b (c * d) = Nat.gcd b d := hbc.symm.gcd_mul_left_cancel_right d
  rw [h1, h2]

private lemma gcd_pow_prime (p a b : ℕ) : Nat.gcd (p ^ a) (p ^ b) = p ^ min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, Nat.gcd_eq_left (Nat.pow_dvd_pow p h)]
  · rw [min_eq_right h, Nat.gcd_eq_right (Nat.pow_dvd_pow p h)]

private lemma gcd_23p (a₁ a₂ b₁ b₂ q₁ q₂ : ℕ) (hq₁ : q₁ = 5 ∨ q₁ = 7) (hq₂ : q₂ = 5 ∨ q₂ = 7) :
    Nat.gcd (2 ^ a₁ * 3 ^ b₁ * q₁) (2 ^ a₂ * 3 ^ b₂ * q₂) =
      2 ^ min a₁ a₂ * 3 ^ min b₁ b₂ * Nat.gcd q₁ q₂ := by
  have hcop23 : ∀ x y, Nat.Coprime (2 ^ x) (3 ^ y) := fun x y =>
    Nat.Coprime.pow x y (by decide)
  have hcop2q : ∀ x q, (q = 5 ∨ q = 7) → Nat.Coprime (2 ^ x) q := by
    intro x q hq; rcases hq with rfl | rfl <;> exact Nat.Coprime.pow_left x (by decide)
  have hcop3q : ∀ y q, (q = 5 ∨ q = 7) → Nat.Coprime (3 ^ y) q := by
    intro y q hq; rcases hq with rfl | rfl <;> exact Nat.Coprime.pow_left y (by decide)
  have h1 : Nat.gcd (2 ^ a₁ * (3 ^ b₁ * q₁)) (2 ^ a₂ * (3 ^ b₂ * q₂)) =
      Nat.gcd (2 ^ a₁) (2 ^ a₂) * Nat.gcd (3 ^ b₁ * q₁) (3 ^ b₂ * q₂) :=
    gcd_mul_split
      ((hcop23 a₁ b₁).mul_right (hcop2q a₁ q₁ hq₁))
      ((hcop23 a₁ b₂).mul_right (hcop2q a₁ q₂ hq₂))
      (((hcop23 a₂ b₁).mul_right (hcop2q a₂ q₁ hq₁)).symm)
  have h2 : Nat.gcd (3 ^ b₁ * q₁) (3 ^ b₂ * q₂) =
      Nat.gcd (3 ^ b₁) (3 ^ b₂) * Nat.gcd q₁ q₂ :=
    gcd_mul_split (hcop3q b₁ q₁ hq₁) (hcop3q b₁ q₂ hq₂) (hcop3q b₂ q₁ hq₁).symm
  rw [mul_assoc, mul_assoc, h1, h2, gcd_pow_prime, gcd_pow_prime, mul_assoc]

private lemma eq_23q_parts {u₁ u₂ v₁ v₂ q₁ q₂ : ℕ}
    (hq₁ : q₁ = 1 ∨ q₁ = 5 ∨ q₁ = 7) (hq₂ : q₂ = 1 ∨ q₂ = 5 ∨ q₂ = 7)
    (heq : 2 ^ u₁ * 3 ^ v₁ * q₁ = 2 ^ u₂ * 3 ^ v₂ * q₂) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ q₁ = q₂ := by
  have hfac2 : ∀ u v q, (q = 1 ∨ q = 5 ∨ q = 7) → (2 ^ u * 3 ^ v * q).factorization 2 = u := by
    intro u v q hq
    have hq0 : q ≠ 0 := by rcases hq with rfl | rfl | rfl <;> decide
    rw [Nat.factorization_mul (by positivity) hq0, Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3)]
    have hfq : q.factorization 2 = 0 := by
      rcases hq with rfl | rfl | rfl
      · simp
      · exact Nat.factorization_eq_zero_of_not_dvd (by decide)
      · exact Nat.factorization_eq_zero_of_not_dvd (by decide)
    omega
  have hfac3 : ∀ u v q, (q = 1 ∨ q = 5 ∨ q = 7) → (2 ^ u * 3 ^ v * q).factorization 3 = v := by
    intro u v q hq
    have hq0 : q ≠ 0 := by rcases hq with rfl | rfl | rfl <;> decide
    rw [Nat.factorization_mul (by positivity) hq0, Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2)]
    have hfq : q.factorization 3 = 0 := by
      rcases hq with rfl | rfl | rfl
      · simp
      · exact Nat.factorization_eq_zero_of_not_dvd (by decide)
      · exact Nat.factorization_eq_zero_of_not_dvd (by decide)
    omega
  have hu : u₁ = u₂ := by
    have := congrArg (fun x => x.factorization 2) heq
    rwa [hfac2 u₁ v₁ q₁ hq₁, hfac2 u₂ v₂ q₂ hq₂] at this
  have hv : v₁ = v₂ := by
    have := congrArg (fun x => x.factorization 3) heq
    rwa [hfac3 u₁ v₁ q₁ hq₁, hfac3 u₂ v₂ q₂ hq₂] at this
  subst hu; subst hv
  have hpos : 0 < 2 ^ u₁ * 3 ^ v₁ := by positivity
  exact ⟨rfl, rfl, Nat.eq_of_mul_eq_mul_left hpos heq⟩

private lemma eq_of_e3_p57 {m : ℕ} {i j : Fin (m + 3)}
    (he3 : e3 m i = e3 m j) (hp : p57 m i = p57 m j) : i = j := by
  apply Fin.ext
  unfold e3 at he3
  unfold p57 at hp
  have hi := i.isLt; have hj := j.isLt
  split_ifs at he3 hp <;> omega

private lemma elem_inj (m : ℕ) : Function.Injective (elem m) := by
  intro i j heq
  have h1 := eq_23q_parts (Or.inr (p57_mem m i)) (Or.inr (p57_mem m j)) heq
  exact eq_of_e3_p57 h1.2.1 h1.2.2

private lemma elem_le (m : ℕ) (i : Fin (m + 3)) : elem m i ≤ 15 * 2 ^ m := by
  unfold elem e2 e3 p57
  have hi := i.isLt
  by_cases hle : i.val ≤ m
  · simp only [hle, ↓reduceIte]
    set d := m - i.val
    set t := d / 2
    have hpow34 : 3 ^ t ≤ 2 ^ (2 * t) := by
      have : 2 ^ (2 * t) = 4 ^ t := by rw [pow_mul]; norm_num
      rw [this]
      exact Nat.pow_le_pow_left (by omega) t
    rcases Nat.mod_two_eq_zero_or_one d with hmod | hmod
    · simp only [hmod, ↓reduceIte]
      have hd : d = 2 * t := by omega
      have hm_eq : i.val + 2 * t = m := by omega
      calc 2 ^ i.val * 3 ^ (t + 1) * 5
          = 15 * (2 ^ i.val * 3 ^ t) := by rw [pow_succ]; ring
        _ ≤ 15 * (2 ^ i.val * 2 ^ (2 * t)) :=
            Nat.mul_le_mul_left 15 (Nat.mul_le_mul_left _ hpow34)
        _ = 15 * 2 ^ m := by rw [← pow_add, hm_eq]
    · simp only [hmod, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      have hd : d = 2 * t + 1 := by omega
      have hm_eq : (i.val + 1) + 2 * t = m := by omega
      have h2 : 2 * (2 ^ i.val * 3 ^ (t + 1) * 7) ≤ 2 * (15 * 2 ^ m) := by
        calc 2 * (2 ^ i.val * 3 ^ (t + 1) * 7)
            = 21 * (2 ^ (i.val + 1) * 3 ^ t) := by rw [pow_succ, pow_succ]; ring
          _ ≤ 21 * (2 ^ (i.val + 1) * 2 ^ (2 * t)) :=
              Nat.mul_le_mul_left 21 (Nat.mul_le_mul_left _ hpow34)
          _ = 21 * 2 ^ m := by rw [← pow_add, hm_eq]
          _ ≤ 30 * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * (15 * 2 ^ m) := by ring
      omega
  · simp only [hle, ↓reduceIte, pow_zero, mul_one]
    split_ifs <;> (rw [pow_succ]; omega)

private lemma e2_mono (m : ℕ) {i j : Fin (m + 3)} (hij : i < j) : e2 m i ≤ e2 m j := by
  unfold e2
  have hi := i.isLt; have hj := j.isLt
  split_ifs <;> omega

private lemma e3_anti (m : ℕ) {i j : Fin (m + 3)} (hij : i < j) : e3 m j ≤ e3 m i := by
  unfold e3
  have hi := i.isLt; have hj := j.isLt
  split_ifs <;> omega

private lemma gcd_elem_inj (m : ℕ) {i₁ j₁ i₂ j₂ : Fin (m + 3)}
    (h1 : i₁ < j₁) (h2 : i₂ < j₂)
    (hgcd : Nat.gcd (elem m i₁) (elem m j₁) = Nat.gcd (elem m i₂) (elem m j₂)) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  unfold elem at hgcd
  rw [gcd_23p _ _ _ _ _ _ (p57_mem m i₁) (p57_mem m j₁),
      gcd_23p _ _ _ _ _ _ (p57_mem m i₂) (p57_mem m j₂)] at hgcd
  have hgmem : ∀ a b, (a = 5 ∨ a = 7) → (b = 5 ∨ b = 7) →
      Nat.gcd a b = 1 ∨ Nat.gcd a b = 5 ∨ Nat.gcd a b = 7 := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> decide
  have hparts := eq_23q_parts
    (hgmem _ _ (p57_mem m i₁) (p57_mem m j₁))
    (hgmem _ _ (p57_mem m i₂) (p57_mem m j₂)) hgcd
  rw [min_eq_left (e2_mono m h1), min_eq_left (e2_mono m h2),
      min_eq_right (e3_anti m h1), min_eq_right (e3_anti m h2)] at hparts
  rcases hparts with ⟨he2, he3, hgp⟩
  have hi12 : i₁ = i₂ := by
    apply Fin.ext
    unfold e2 at he2
    have h1v : i₁.val < j₁.val := h1
    have h2v : i₂.val < j₂.val := h2
    have hj1 := j₁.isLt; have hj2 := j₂.isLt
    split_ifs at he2 <;> omega
  subst hi12
  have hpj : p57 m j₁ = p57 m j₂ := by
    rcases p57_mem m i₁ with hi | hi <;>
    rcases p57_mem m j₁ with hj1 | hj1 <;>
    rcases p57_mem m j₂ with hj2 | hj2 <;>
    simp_all
  exact ⟨rfl, eq_of_e3_p57 he3 hpj⟩

lemma construct (n : ℕ) (hn : 6 ≤ n) :
    (15 * 2 ^ (n - 3)) ∈
      {M : ℕ | ∃ S : Finset ℕ, S.card = n ∧ Good S ∧ M ∈ S ∧ ∀ x ∈ S, x ≤ M} := by
  set m := n - 3
  have hm3 : 3 ≤ m := by omega
  have hmn : m + 3 = n := by omega
  let S : Finset ℕ := Finset.univ.image (elem m)
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (elem_inj m), Finset.card_univ, Fintype.card_fin, hmn]
  · refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact elem_pos m i
    · intro a ha b hb c hc d hd hab hcd hgcd
      rcases Finset.mem_image.mp ha with ⟨ia, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨ib, _, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨ic, _, rfl⟩
      rcases Finset.mem_image.mp hd with ⟨id, _, rfl⟩
      have hne_ab : ia ≠ ib := fun h => by subst h; exact lt_irrefl _ hab
      have hne_cd : ic ≠ id := fun h => by subst h; exact lt_irrefl _ hcd
      rcases lt_or_gt_of_ne hne_ab with hab' | hba' <;>
      rcases lt_or_gt_of_ne hne_cd with hcd' | hdc'
      · obtain ⟨rfl, rfl⟩ := gcd_elem_inj m hab' hcd' hgcd
        exact ⟨rfl, rfl⟩
      · rw [Nat.gcd_comm (elem m ic) (elem m id)] at hgcd
        obtain ⟨rfl, rfl⟩ := gcd_elem_inj m hab' hdc' hgcd
        omega
      · rw [Nat.gcd_comm (elem m ia) (elem m ib)] at hgcd
        obtain ⟨rfl, rfl⟩ := gcd_elem_inj m hba' hcd' hgcd
        omega
      · rw [Nat.gcd_comm (elem m ia) (elem m ib), Nat.gcd_comm (elem m ic) (elem m id)] at hgcd
        obtain ⟨rfl, rfl⟩ := gcd_elem_inj m hba' hdc' hgcd
        exact ⟨rfl, rfl⟩
  · refine Finset.mem_image.mpr ⟨⟨m, by omega⟩, Finset.mem_univ _, ?_⟩
    unfold elem e2 e3 p57
    simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.zero_div, Nat.zero_mod, zero_add, pow_one]
    ring
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact elem_le m i

end OMA_oeis_a214799

theorem OMA.solution : OMA.R_oeis_a214799_R1.H1 :=
  fun n hn => OMA_oeis_a214799.construct n hn
