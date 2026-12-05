import OMAStatements.S_oeis_a268507

-- Reduction oeis-a268507.R2 of A268507: Number of ordered ways to write n as w^2 + x^2 + y^2 + z^2 with w > 0, w >= x <= y <= z such that x^2*y^2 + y^2*z^2 + z^2*x^2 is a
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a268507_R2

-- The required part of the three-square theorem, with the witnesses sorted.
def H1 : Prop :=
  ∀ n : ℕ, n % 4 ≠ 0 → n % 8 ≠ 7 →
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ n = a ^ 2 + b ^ 2 + c ^ 2

-- A three-square representation in a fixed cone, away from four small exceptions.
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → n % 8 = 7 → n % 3 ≠ 0 →
    n ≠ 31 → n ≠ 55 → n ≠ 439 → n ≠ 455 →
    ∃ a b c : ℕ, a ≤ b ∧ 2 * b ≤ c ∧
      a % 3 ≠ 0 ∧ b % 3 ≠ 0 ∧ c % 3 ≠ 0 ∧
      a ^ 2 + b ^ 2 + c ^ 2 = 3 * n

lemma triangle_witness {n : ℕ} (hn : n % 8 = 7) (w u v : ℕ)
    (heq : n = w ^ 2 + u ^ 2 + v ^ 2 + (u + v) ^ 2)
    (horder : u ≤ w ∨ v ≤ w) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
      n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
  have hw : 0 < w := by
    by_contra! hw
    have hzero : w = 0 := by omega
    have heven : n = 2 * (u ^ 2 + u * v + v ^ 2) := by rw [heq, hzero]; ring
    omega
  rcases le_total u v with huv | hvu
  · refine ⟨w, u, v, u + v, hw, by omega, huv, by omega, heq, u ^ 2 + u * v + v ^ 2, ?_⟩
    ring
  · refine ⟨w, v, u, u + v, hw, by omega, hvu, by omega, ?_, v ^ 2 + v * u + u ^ 2, ?_⟩
    · rw [heq]; ring
    · ring

lemma aligned_witness {n : ℕ} (hn : n % 8 = 7) (p q r : ℤ)
    (hpq : p ≤ q) (hqr : q ≤ r) (hpmod : p % 3 = r % 3) (hqmod : q % 3 = r % 3)
    (hsum : 0 ≤ p + q + r) (horder : q - p ≤ p + q + r ∨ r - q ≤ p + q + r)
    (hsquares : p ^ 2 + q ^ 2 + r ^ 2 = 3 * (n : ℤ)) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
      n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
  let w := (p + q + r) / 3
  let u := (q - p) / 3
  let v := (r - q) / 3
  have hw : 3 * w = p + q + r := by dsimp [w]; omega
  have hu : 3 * u = q - p := by dsimp [u]; omega
  have hv : 3 * v = r - q := by dsimp [v]; omega
  have hwcast : (w.toNat : ℤ) = w := Int.toNat_of_nonneg (by omega)
  have hucast : (u.toNat : ℤ) = u := Int.toNat_of_nonneg (by omega)
  have hvcast : (v.toNat : ℤ) = v := Int.toNat_of_nonneg (by omega)
  have hidentity : 9 * (n : ℤ) = 9 * (w ^ 2 + u ^ 2 + v ^ 2 + (u + v) ^ 2) := by
    calc
      _ = 3 * (p ^ 2 + q ^ 2 + r ^ 2) := by rw [hsquares]; ring
      _ = (p + q + r) ^ 2 + (q - p) ^ 2 + (r - q) ^ 2 + ((q - p) + (r - q)) ^ 2 := by ring
      _ = _ := by rw [← hw, ← hu, ← hv]; ring
  apply triangle_witness hn w.toNat u.toNat v.toNat
  · apply Int.ofNat_inj.mp
    push_cast
    rw [hwcast, hucast, hvcast]
    omega
  · omega

lemma align_sign (a c : ℕ) (ha : a % 3 ≠ 0) (hc : c % 3 ≠ 0) :
    ∃ p : ℤ, (p = (a : ℤ) ∨ p = -(a : ℤ)) ∧ p % 3 = (c : ℤ) % 3 := by
  by_cases h : (a : ℤ) % 3 = (c : ℤ) % 3
  · exact ⟨a, Or.inl rfl, h⟩
  · exact ⟨-(a : ℤ), Or.inr rfl, by omega⟩

lemma cone_witness {n a b c : ℕ} (hn : n % 8 = 7) (hab : a ≤ b) (hbc : 2 * b ≤ c)
    (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) (hc : c % 3 ≠ 0)
    (hsq : a ^ 2 + b ^ 2 + c ^ 2 = 3 * n) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
      n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
  obtain ⟨s, hs, hsmod⟩ := align_sign a c ha hc
  obtain ⟨t, ht, htmod⟩ := align_sign b c hb hc
  have hsq' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * (n : ℤ) := by exact_mod_cast hsq
  have hst : s ^ 2 + t ^ 2 + (c : ℤ) ^ 2 = 3 * (n : ℤ) := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simpa using hsq'
  rcases le_total s t with h | h
  · refine aligned_witness hn s t c h ?_ hsmod htmod ?_ (Or.inl ?_) hst
    all_goals rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> omega
  · refine aligned_witness hn t s c h ?_ htmod hsmod ?_ (Or.inl ?_) (by rw [add_comm (t ^ 2)]; exact hst)
    all_goals rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> omega

lemma scale_witness {n k : ℕ} (hk : 0 < k)
    (h : ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
      n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
      k ^ 2 * n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
  obtain ⟨w, x, y, z, hw, hxw, hxy, hyz, heq, s, hs⟩ := h
  refine ⟨k * w, k * x, k * y, k * z, Nat.mul_pos hk hw, Nat.mul_le_mul_left k hxw,
    Nat.mul_le_mul_left k hxy, Nat.mul_le_mul_left k hyz, by rw [heq]; ring, k ^ 2 * s, ?_⟩
  calc
    _ = k ^ 4 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by ring
    _ = _ := by rw [hs]; ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268507.main := by
  intro three cone n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hsqfree : ¬ Squarefree n
    · obtain ⟨m, k, hm, hk, hfac, hmfree⟩ := Nat.sq_mul_squarefree_of_pos hn
      have hkl : 1 < k := by
        by_contra! h
        have hOne : k = 1 := by omega
        have heq : m = n := by simpa [hOne] using hfac
        exact hsqfree (heq ▸ hmfree)
      have hlt : m < n := calc
        m < 2 * m := by omega
        _ ≤ k ^ 2 * m := Nat.mul_le_mul_right m (by nlinarith)
        _ = n := hfac
      simpa only [hfac] using scale_witness hk (ih m hlt hm)
    have hnfree : Squarefree n := not_not.mp hsqfree
    have h4 : n % 4 ≠ 0 := fun h => by
      have hd : 2 ^ 2 ∣ n := Nat.dvd_of_mod_eq_zero h
      have hunit := hnfree 2 (by simpa [pow_two] using hd)
      simpa using hunit
    by_cases h7 : n % 8 = 7
    · by_cases h3 : 3 ∣ n
      · obtain ⟨m, rfl⟩ := h3
        obtain ⟨a, b, c, hab, hbc, hm⟩ := three m (by omega) (by omega)
        have hm' : (m : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 := by exact_mod_cast hm
        refine aligned_witness h7 (3 * (a : ℤ)) (3 * (b : ℤ)) (3 * (c : ℤ))
          (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) ?_
        push_cast
        rw [hm']; ring
      by_cases h31 : n = 31
      · subst n; exact triangle_witness h7 5 1 1 (by decide) (Or.inl (by decide))
      by_cases h55 : n = 55
      · subst n; exact triangle_witness h7 7 1 1 (by decide) (Or.inl (by decide))
      by_cases h439 : n = 439
      · subst n; exact triangle_witness h7 19 2 5 (by decide) (Or.inl (by decide))
      by_cases h455 : n = 455
      · subst n; exact triangle_witness h7 21 1 2 (by decide) (Or.inl (by decide))
      obtain ⟨a, b, c, hab, hbc, ha, hb, hc, hsq⟩ :=
        cone n hnfree h7 (fun h => h3 (Nat.dvd_of_mod_eq_zero h)) h31 h55 h439 h455
      exact cone_witness h7 hab hbc ha hb hc hsq
    obtain ⟨a, b, c, hab, hbc, heq⟩ := three n h4 h7
    have hc : 0 < c := by
      by_contra! hc
      have hzero : a = 0 ∧ b = 0 ∧ c = 0 := by omega
      simp [hzero.1, hzero.2.1, hzero.2.2] at heq
      omega
    exact ⟨c, 0, a, b, hc, Nat.zero_le _, Nat.zero_le _, hab, by rw [heq]; ring, a * b, by ring⟩

end OMA.R_oeis_a268507_R2
