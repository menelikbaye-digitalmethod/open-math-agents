import OMAStatements.S_oeis_a069761

namespace A069761

private def Lift (S : AddSubmonoid ℤ) (d c : ℕ) (z : ℤ) : Prop :=
  ∃ t ∈ S, ∃ k : ℕ, z = (d : ℤ) * t + (k : ℤ) * c

private theorem residue_repr (d c : ℕ) (hd : 0 < d) (hcop : c.Coprime d) (z : ℤ) :
    ∃ (k : ℕ) (t : ℤ), k < d ∧ z = (d : ℤ) * t + (k : ℤ) * c := by
  obtain ⟨e, he⟩ := Int.mod_coprime hcop
  obtain ⟨k, hk, hke⟩ := Int.existsUnique_equiv_nat (e * z) (by exact_mod_cast hd : 0 < (d : ℤ))
  have hmod : (k : ℤ) * c ≡ z [ZMOD (d : ℤ)] := calc
    (k : ℤ) * c ≡ (e * z) * c [ZMOD (d : ℤ)] := hke.mul_right _
    _ = (c * e) * z := by ring
    _ ≡ z [ZMOD (d : ℤ)] := by simpa using he.mul_right z
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
  exact ⟨k, t, by exact_mod_cast hk, by linarith only [ht]⟩

theorem frobenius_step (S : AddSubmonoid ℤ) (d c : ℕ) (hd : 0 < d) (hcop : c.Coprime d)
    (hc : (c : ℤ) ∈ S) (F : ℤ) (hmissing : F ∉ S) (hlarge : ∀ z > F, z ∈ S) :
    ¬ Lift S d c ((d : ℤ) * F + ((d : ℤ) - 1) * c) ∧
      ∀ z > (d : ℤ) * F + ((d : ℤ) - 1) * c, Lift S d c z := by
  have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
  constructor
  · rintro ⟨t, ht, k, h⟩
    let j := k % d
    let q := k / d
    have hj : (j : ℤ) < d := by exact_mod_cast Nat.mod_lt k hd
    have hk : (k : ℤ) = (j : ℤ) + (d : ℤ) * q := by
      exact_mod_cast (Nat.mod_add_div k d).symm
    have hsum : (d : ℤ) * F + ((d : ℤ) - 1) * c =
        (d : ℤ) * (t + (q : ℤ) * c) + (j : ℤ) * c := by
      rw [h, hk]
      ring
    have hmod : ((d : ℤ) - 1) * c ≡ (j : ℤ) * c [ZMOD (d : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨F - (t + (q : ℤ) * c), ?_⟩
      linear_combination -hsum
    obtain ⟨e, he⟩ := Int.mod_coprime hcop
    have hjmod : ((d : ℤ) - 1) ≡ (j : ℤ) [ZMOD (d : ℤ)] := calc
      ((d : ℤ) - 1) ≡ ((d : ℤ) - 1) * ((c : ℤ) * e) [ZMOD (d : ℤ)] := by
        simpa using (he.mul_left ((d : ℤ) - 1)).symm
      _ = (((d : ℤ) - 1) * c) * e := by ring
      _ ≡ (((j : ℤ) * c) * e) [ZMOD (d : ℤ)] := hmod.mul_right _
      _ = (j : ℤ) * ((c : ℤ) * e) := by ring
      _ ≡ (j : ℤ) [ZMOD (d : ℤ)] := by simpa using he.mul_left (j : ℤ)
    have hjeq : (d : ℤ) - 1 = j := by
      change ((d : ℤ) - 1) % (d : ℤ) = (j : ℤ) % (d : ℤ) at hjmod
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by positivity) hj] at hjmod
      exact hjmod
    have hF : F = t + (q : ℤ) * c := by
      rw [hjeq, add_left_inj] at hsum
      exact mul_left_cancel₀ hd'.ne' hsum
    apply hmissing
    rw [hF]
    exact S.add_mem ht (by simpa [nsmul_eq_mul] using S.nsmul_mem hc q)
  · intro z hz
    obtain ⟨k, t, hk, hrepr⟩ := residue_repr d c hd hcop z
    have hkt : (k : ℤ) ≤ (d : ℤ) - 1 := by
      have : (k : ℤ) < (d : ℤ) := by exact_mod_cast hk
      omega
    have hprod := mul_le_mul_of_nonneg_right hkt (by positivity : 0 ≤ (c : ℤ))
    have ht : F < t := by
      by_contra! h
      have := mul_le_mul_of_nonneg_left h hd'.le
      linarith only [this, hprod, hrepr, hz]
    exact ⟨t, hlarge t ht, k, hrepr⟩


private def nonnegative : AddSubmonoid ℤ where
  carrier := {x | 0 ≤ x}
  zero_mem' := by show (0 : ℤ) ≤ 0; exact le_rfl
  add_mem' := by
    intro a b ha hb
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    change 0 ≤ a + b
    exact add_nonneg ha hb

private def lifted (S : AddSubmonoid ℤ) (d c : ℕ) : AddSubmonoid ℤ where
  carrier := {z | Lift S d c z}
  zero_mem' := ⟨0, S.zero_mem, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨t, ht, k, rfl⟩ ⟨u, hu, l, rfl⟩
    exact ⟨t + u, S.add_mem ht hu, k + l, by push_cast; ring⟩

private theorem closure_four (m a b c d : ℕ) :
    m ∈ AddSubmonoid.closure ({a, b, c, d} : Set ℕ) ↔
      ∃ i j k l : ℕ, m = i * a + j * b + k * c + l * d := by
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem x hx =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨1, 0, 0, 0, by simp⟩
        · exact ⟨0, 1, 0, 0, by simp⟩
        · exact ⟨0, 0, 1, 0, by simp⟩
        · exact ⟨0, 0, 0, 1, by simp⟩
    | zero => exact ⟨0, 0, 0, 0, by simp⟩
    | add x y _ _ hx hy =>
        obtain ⟨i, j, k, l, rfl⟩ := hx
        obtain ⟨i', j', k', l', rfl⟩ := hy
        exact ⟨i+i', j+j', k+k', l+l', by ring⟩
  · rintro ⟨i, j, k, l, rfl⟩
    let S := AddSubmonoid.closure ({a, b, c, d} : Set ℕ)
    have ha : a ∈ S := AddSubmonoid.subset_closure (by simp)
    have hb : b ∈ S := AddSubmonoid.subset_closure (by simp)
    have hc : c ∈ S := AddSubmonoid.subset_closure (by simp)
    have hd : d ∈ S := AddSubmonoid.subset_closure (by simp)
    simpa [nsmul_eq_mul] using
      S.add_mem (S.add_mem (S.add_mem (S.nsmul_mem ha i) (S.nsmul_mem hb j)) (S.nsmul_mem hc k))
        (S.nsmul_mem hd l)

theorem frobenius_four (e f g b c d : ℕ)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hb : b.Coprime e) (hc : c.Coprime f) (hd : d.Coprime g)
    (hrepc : ∃ x y : ℕ, c = e * x + b * y)
    (hrepd : ∃ x y z : ℕ, d = e * f * x + b * f * y + c * z)
    (F : ℤ) (hF0 : 0 ≤ F)
    (hF : F = ((e : ℤ) - 1) * b * f * g + ((f : ℤ) - 1) * c * g
        + ((g : ℤ) - 1) * d - e * f * g) :
    FrobeniusNumber F.toNat ({e * f * g, b * f * g, c * g, d} : Set ℕ) := by
  let S₁ := lifted nonnegative e b
  let S₂ := lifted S₁ f c
  let S₃ := lifted S₂ g d
  let F₁ : ℤ := (e : ℤ) * (-1) + ((e : ℤ) - 1) * b
  let F₂ : ℤ := (f : ℤ) * F₁ + ((f : ℤ) - 1) * c
  have hB : (b : ℤ) ∈ nonnegative := by change 0 ≤ (b : ℤ); positivity
  have hC : (c : ℤ) ∈ S₁ := by
    obtain ⟨x, y, hxy⟩ := hrepc
    refine ⟨x, by change 0 ≤ (x : ℤ); positivity, y, ?_⟩
    rw [mul_comm (y : ℤ) (b : ℤ)]
    exact_mod_cast hxy
  have hD : (d : ℤ) ∈ S₂ := by
    obtain ⟨x, y, z, hxyz⟩ := hrepd
    refine ⟨(e : ℤ) * x + (b : ℤ) * y, ⟨x, by change 0 ≤ (x : ℤ); positivity, y, by ring⟩, z, ?_⟩
    have hcast : (d : ℤ) = (e : ℤ) * f * x + (b : ℤ) * f * y + (c : ℤ) * z := by
      exact_mod_cast hxyz
    linear_combination hcast
  have h₁ : F₁ ∉ S₁ ∧ ∀ z > F₁, z ∈ S₁ := by
    exact frobenius_step nonnegative e b he hb hB (-1)
      (by norm_num [nonnegative]) (fun z hz => by change 0 ≤ z; omega)
  have h₂ : F₂ ∉ S₂ ∧ ∀ z > F₂, z ∈ S₂ :=
    frobenius_step S₁ f c hf hc hC F₁ h₁.1 h₁.2
  have heq : (g : ℤ) * F₂ + ((g : ℤ) - 1) * d = F := by
    rw [hF]
    dsimp [F₂, F₁]
    ring
  have h₃ : F ∉ S₃ ∧ ∀ z > F, z ∈ S₃ := by
    change ¬ Lift S₂ g d F ∧ ∀ z > F, Lift S₂ g d z
    simpa only [heq] using (frobenius_step S₂ g d hg hd hD F₂ h₂.1 h₂.2 :
      (g : ℤ) * F₂ + ((g : ℤ) - 1) * d ∉ S₃ ∧
      ∀ z > (g : ℤ) * F₂ + ((g : ℤ) - 1) * d, z ∈ S₃)
  have hmem (m : ℕ) : (m : ℤ) ∈ S₃ ↔
      m ∈ AddSubmonoid.closure ({e * f * g, b * f * g, c * g, d} : Set ℕ) := by
    rw [closure_four]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, y, rfl⟩, z, rfl⟩, w, hm⟩
      have hx' : 0 ≤ x := hx
      refine ⟨x.toNat, y, z, w, ?_⟩
      apply Int.ofNat_inj.mp
      push_cast
      rw [Int.toNat_of_nonneg hx', hm]
      ring
    · rintro ⟨x,y,z,w,rfl⟩
      refine ⟨_, ⟨_, ⟨x, by change 0 ≤ (x : ℤ); positivity, y, rfl⟩, z, rfl⟩, w, ?_⟩
      push_cast
      ring
  apply frobeniusNumber_iff.mpr
  constructor
  · intro h
    apply h₃.1
    simpa only [Int.toNat_of_nonneg hF0] using (hmem _).mpr h
  · intro z hz
    apply (hmem _).mp
    apply h₃.2
    have : (F.toNat : ℤ) < (z : ℤ) := by exact_mod_cast hz
    simpa only [Int.toNat_of_nonneg hF0] using this

private theorem coprime_of_bezout {m n : ℕ} (x y : ℤ)
    (h : x * (m : ℤ) + y * (n : ℤ) = 1) : m.Coprime n := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  have hm : (Nat.gcd m n : ℤ) ∣ (m : ℤ) := by exact_mod_cast Nat.gcd_dvd_left m n
  have hn : (Nat.gcd m n : ℤ) ∣ (n : ℤ) := by exact_mod_cast Nat.gcd_dvd_right m n
  have hd : (Nat.gcd m n : ℤ) ∣ 1 := h ▸ dvd_add (dvd_mul_of_dvd_right hm x)
    (dvd_mul_of_dvd_right hn y)
  exact Nat.dvd_one.mp (by exact_mod_cast hd)

private theorem tetra_of_mul (n v : ℕ) (h : n * (n + 1) * (n + 2) = v * 6) :
    OMA.S_oeis_a069761.T n = v := by
  rw [OMA.S_oeis_a069761.T, h]
  omega

private theorem value_of_frobenius (n : ℕ) (F : ℤ) (hF : 0 ≤ F)
    (h : FrobeniusNumber F.toNat
      ({OMA.S_oeis_a069761.T n, OMA.S_oeis_a069761.T (n+1),
        OMA.S_oeis_a069761.T (n+2), OMA.S_oeis_a069761.T (n+3)} : Set ℕ)) :
    (OMA.S_oeis_a069761.a n : ℤ) = F := by
  unfold FrobeniusNumber at h
  rw [OMA.S_oeis_a069761.a, h.csSup_eq, Int.toNat_of_nonneg hF]

private def quartic (R : Type*) [Ring R] (q : R) : ℕ → R
  | 0 => 396 * q ^ 4 + 540 * q ^ 3 + 265 * q ^ 2 + 43 * q - 1
  | 1 => 396 * q ^ 4 + 684 * q ^ 3 + 409 * q ^ 2 + 83 * q - 1
  | 2 => 396 * q ^ 4 + 972 * q ^ 3 + 877 * q ^ 2 + 333 * q + 41
  | 3 => 396 * q ^ 4 + 1404 * q ^ 3 + 1885 * q ^ 2 + 1125 * q + 249
  | 4 => 396 * q ^ 4 + 1476 * q ^ 3 + 2029 * q ^ 2 + 1203 * q + 253
  | 5 => 396 * q ^ 4 + 1908 * q ^ 3 + 3469 * q ^ 2 + 2811 * q + 853
  | _ => 0

private theorem quartic_value_0 (q : ℕ) (hq : 0 < q) :
    (OMA.S_oeis_a069761.a (6 * q + 0) : ℤ) = quartic ℤ q 0 := by
  have h0 : OMA.S_oeis_a069761.T (6 * q + 0) = (2 * q) * (6 * q + 1) * (3 * q + 1) := tetra_of_mul _ _ (by ring)
  have h1 : OMA.S_oeis_a069761.T (6 * q + 0 + 1) = (2 * q + 1) * (6 * q + 1) * (3 * q + 1) := tetra_of_mul _ _ (by ring)
  have h2 : OMA.S_oeis_a069761.T (6 * q + 0 + 2) = ((2 * q + 1) * (6 * q + 4)) * (3 * q + 1) := tetra_of_mul _ _ (by ring)
  have h3 : OMA.S_oeis_a069761.T (6 * q + 0 + 3) = ((2 * q + 1) * (3 * q + 2) * (6 * q + 5)) := tetra_of_mul _ _ (by ring)
  have hB : (2 * q + 1).Coprime (2 * q) :=
    coprime_of_bezout (1) (-1) (by push_cast; ring)
  have hC : ((2 * q + 1) * (6 * q + 4)).Coprime (6 * q + 1) := by
    apply Nat.Coprime.mul_left
    · exact coprime_of_bezout (-3 * (q : ℤ) + 1) ((q : ℤ)) (by push_cast; ring)
    · exact coprime_of_bezout (-2 * (q : ℤ)) (2 * (q : ℤ) + 1) (by push_cast; ring)
  have hD : ((2 * q + 1) * (3 * q + 2) * (6 * q + 5)).Coprime (3 * q + 1) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · exact coprime_of_bezout (3) (-2) (by push_cast; ring)
      · exact coprime_of_bezout (1) (-1) (by push_cast; ring)
    · exact coprime_of_bezout (2 * (q : ℤ) + 1) (-4 * (q : ℤ) - 4) (by push_cast; ring)
  have hq' : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hpos : 0 ≤ quartic ℤ q 0 := by
    simp only [quartic]
    have hhigh : 0 ≤ 396 * (q : ℤ) ^ 4 + 540 * (q : ℤ) ^ 3 + 265 * (q : ℤ) ^ 2 := by
      positivity
    linarith only [hhigh, hq']
  have hw := frobenius_four (2 * q) (6 * q + 1) (3 * q + 1) (2 * q + 1) ((2 * q + 1) * (6 * q + 4)) ((2 * q + 1) * (3 * q + 2) * (6 * q + 5))
    (by omega) (by omega) (by omega) hB hC hD
    ⟨0, 6*q+4, by ring⟩ ⟨0, 3*q+2, 2, by ring⟩
    (quartic ℤ q 0) hpos (by simp only [quartic]; push_cast; ring)
  apply value_of_frobenius _ _ hpos
  simpa only [h0, h1, h2, h3] using hw

private theorem quartic_value_1 (q : ℕ) (hq : 0 < q) :
    (OMA.S_oeis_a069761.a (6 * q + 1) : ℤ) = quartic ℤ q 1 := by
  have h0 : OMA.S_oeis_a069761.T (6 * q + 1) = (6 * q + 1) * (3 * q + 1) * (2 * q + 1) := tetra_of_mul _ _ (by ring)
  have h1 : OMA.S_oeis_a069761.T (6 * q + 1 + 1) = (6 * q + 4) * (3 * q + 1) * (2 * q + 1) := tetra_of_mul _ _ (by ring)
  have h2 : OMA.S_oeis_a069761.T (6 * q + 1 + 2) = ((3 * q + 2) * (6 * q + 5)) * (2 * q + 1) := tetra_of_mul _ _ (by ring)
  have h3 : OMA.S_oeis_a069761.T (6 * q + 1 + 3) = ((3 * q + 2) * (6 * q + 5) * (2 * q + 2)) := tetra_of_mul _ _ (by ring)
  have hB : (6 * q + 4).Coprime (6 * q + 1) :=
    coprime_of_bezout (-2 * (q : ℤ)) (2 * (q : ℤ) + 1) (by push_cast; ring)
  have hC : ((3 * q + 2) * (6 * q + 5)).Coprime (3 * q + 1) := by
    apply Nat.Coprime.mul_left
    · exact coprime_of_bezout (1) (-1) (by push_cast; ring)
    · exact coprime_of_bezout (2 * (q : ℤ) + 1) (-4 * (q : ℤ) - 4) (by push_cast; ring)
  have hD : ((3 * q + 2) * (6 * q + 5) * (2 * q + 2)).Coprime (2 * q + 1) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · exact coprime_of_bezout (2) (-3) (by push_cast; ring)
      · exact coprime_of_bezout (-3 * (q : ℤ) - 1) (9 * (q : ℤ) + 6) (by push_cast; ring)
    · exact coprime_of_bezout (1) (-1) (by push_cast; ring)
  have hq' : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hpos : 0 ≤ quartic ℤ q 1 := by
    simp only [quartic]
    have hhigh : 0 ≤ 396 * (q : ℤ) ^ 4 + 684 * (q : ℤ) ^ 3 + 409 * (q : ℤ) ^ 2 := by
      positivity
    linarith only [hhigh, hq']
  have hw := frobenius_four (6 * q + 1) (3 * q + 1) (2 * q + 1) (6 * q + 4) ((3 * q + 2) * (6 * q + 5)) ((3 * q + 2) * (6 * q + 5) * (2 * q + 2))
    (by omega) (by omega) (by omega) hB hC hD
    ⟨3*q+2, 2, by ring⟩ ⟨0, 0, 2*q+2, by ring⟩
    (quartic ℤ q 1) hpos (by simp only [quartic]; push_cast; ring)
  apply value_of_frobenius _ _ hpos
  simpa only [h0, h1, h2, h3] using hw

private theorem quartic_value_2 (q : ℕ) :
    (OMA.S_oeis_a069761.a (6 * q + 2) : ℤ) = quartic ℤ q 2 := by
  have h0 : OMA.S_oeis_a069761.T (6 * q + 2) = (6 * q + 2) * (2 * q + 1) * (3 * q + 2) := tetra_of_mul _ _ (by ring)
  have h1 : OMA.S_oeis_a069761.T (6 * q + 2 + 1) = (6 * q + 5) * (2 * q + 1) * (3 * q + 2) := tetra_of_mul _ _ (by ring)
  have h2 : OMA.S_oeis_a069761.T (6 * q + 2 + 2) = ((6 * q + 5) * (2 * q + 2)) * (3 * q + 2) := tetra_of_mul _ _ (by ring)
  have h3 : OMA.S_oeis_a069761.T (6 * q + 2 + 3) = ((6 * q + 5) * (q + 1) * (6 * q + 7)) := tetra_of_mul _ _ (by ring)
  have hB : (6 * q + 5).Coprime (6 * q + 2) :=
    coprime_of_bezout (2 * (q : ℤ) + 1) (-2 * (q : ℤ) - 2) (by push_cast; ring)
  have hC : ((6 * q + 5) * (2 * q + 2)).Coprime (2 * q + 1) := by
    apply Nat.Coprime.mul_left
    · exact coprime_of_bezout (-3 * (q : ℤ) - 1) (9 * (q : ℤ) + 6) (by push_cast; ring)
    · exact coprime_of_bezout (1) (-1) (by push_cast; ring)
  have hD : ((6 * q + 5) * (q + 1) * (6 * q + 7)).Coprime (3 * q + 2) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · exact coprime_of_bezout (1) (-2) (by push_cast; ring)
      · exact coprime_of_bezout (3) (-1) (by push_cast; ring)
    · exact coprime_of_bezout (-2 * (q : ℤ) - 1) (4 * (q : ℤ) + 4) (by push_cast; ring)
  have hpos : 0 ≤ quartic ℤ q 2 := by simp only [quartic]; positivity
  have hw := frobenius_four (6 * q + 2) (2 * q + 1) (3 * q + 2) (6 * q + 5) ((6 * q + 5) * (2 * q + 2)) ((6 * q + 5) * (q + 1) * (6 * q + 7))
    (by omega) (by omega) (by omega) hB hC hD
    ⟨0, 2*q+2, by ring⟩ ⟨0, 3*q+3, 2, by ring⟩
    (quartic ℤ q 2) hpos (by simp only [quartic]; push_cast; ring)
  apply value_of_frobenius _ _ hpos
  simpa only [h0, h1, h2, h3] using hw

private theorem quartic_value_3 (q : ℕ) :
    (OMA.S_oeis_a069761.a (6 * q + 3) : ℤ) = quartic ℤ q 3 := by
  have h0 : OMA.S_oeis_a069761.T (6 * q + 3) = (2 * q + 1) * (3 * q + 2) * (6 * q + 5) := tetra_of_mul _ _ (by ring)
  have h1 : OMA.S_oeis_a069761.T (6 * q + 3 + 1) = (2 * q + 2) * (3 * q + 2) * (6 * q + 5) := tetra_of_mul _ _ (by ring)
  have h2 : OMA.S_oeis_a069761.T (6 * q + 3 + 2) = ((q + 1) * (6 * q + 7)) * (6 * q + 5) := tetra_of_mul _ _ (by ring)
  have h3 : OMA.S_oeis_a069761.T (6 * q + 3 + 3) = ((q + 1) * (6 * q + 7) * (6 * q + 8)) := tetra_of_mul _ _ (by ring)
  have hB : (2 * q + 2).Coprime (2 * q + 1) :=
    coprime_of_bezout (1) (-1) (by push_cast; ring)
  have hC : ((q + 1) * (6 * q + 7)).Coprime (3 * q + 2) := by
    apply Nat.Coprime.mul_left
    · exact coprime_of_bezout (3) (-1) (by push_cast; ring)
    · exact coprime_of_bezout (-2 * (q : ℤ) - 1) (4 * (q : ℤ) + 4) (by push_cast; ring)
  have hD : ((q + 1) * (6 * q + 7) * (6 * q + 8)).Coprime (6 * q + 5) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · exact coprime_of_bezout (6) (-1) (by push_cast; ring)
      · exact coprime_of_bezout (-3 * (q : ℤ) - 2) (3 * (q : ℤ) + 3) (by push_cast; ring)
    · exact coprime_of_bezout (2 * (q : ℤ) + 2) (-2 * (q : ℤ) - 3) (by push_cast; ring)
  have hpos : 0 ≤ quartic ℤ q 3 := by simp only [quartic]; positivity
  have hw := frobenius_four (2 * q + 1) (3 * q + 2) (6 * q + 5) (2 * q + 2) ((q + 1) * (6 * q + 7)) ((q + 1) * (6 * q + 7) * (6 * q + 8))
    (by omega) (by omega) (by omega) hB hC hD
    ⟨3*q+3, 2, by ring⟩ ⟨0, 0, 6*q+8, by ring⟩
    (quartic ℤ q 3) hpos (by simp only [quartic]; push_cast; ring)
  apply value_of_frobenius _ _ hpos
  simpa only [h0, h1, h2, h3] using hw

private theorem quartic_value_4 (q : ℕ) :
    (OMA.S_oeis_a069761.a (6 * q + 4) : ℤ) = quartic ℤ q 4 := by
  have h0 : OMA.S_oeis_a069761.T (6 * q + 4 + 3) = (2 * q + 3) * (3 * q + 4) * (6 * q + 7) := tetra_of_mul _ _ (by ring)
  have h1 : OMA.S_oeis_a069761.T (6 * q + 4 + 2) = (2 * q + 2) * (3 * q + 4) * (6 * q + 7) := tetra_of_mul _ _ (by ring)
  have h2 : OMA.S_oeis_a069761.T (6 * q + 4 + 1) = ((6 * q + 5) * (q + 1)) * (6 * q + 7) := tetra_of_mul _ _ (by ring)
  have h3 : OMA.S_oeis_a069761.T (6 * q + 4) = ((3 * q + 2) * (6 * q + 5) * (2 * q + 2)) := tetra_of_mul _ _ (by ring)
  have hB : (2 * q + 2).Coprime (2 * q + 3) :=
    coprime_of_bezout (-1) (1) (by push_cast; ring)
  have hC : ((6 * q + 5) * (q + 1)).Coprime (3 * q + 4) := by
    apply Nat.Coprime.mul_left
    · exact coprime_of_bezout (-2 * (q : ℤ) - 3) (4 * (q : ℤ) + 4) (by push_cast; ring)
    · exact coprime_of_bezout (-3) (1) (by push_cast; ring)
  have hD : ((3 * q + 2) * (6 * q + 5) * (2 * q + 2)).Coprime (6 * q + 7) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · exact coprime_of_bezout (-2 * (q : ℤ) - 3) ((q : ℤ) + 1) (by push_cast; ring)
      · exact coprime_of_bezout (3 * (q : ℤ) + 3) (-3 * (q : ℤ) - 2) (by push_cast; ring)
    · exact coprime_of_bezout (-3) (1) (by push_cast; ring)
  have hpos : 0 ≤ quartic ℤ q 4 := by simp only [quartic]; positivity
  have hw := frobenius_four (2 * q + 3) (3 * q + 4) (6 * q + 7) (2 * q + 2) ((6 * q + 5) * (q + 1)) ((3 * q + 2) * (6 * q + 5) * (2 * q + 2))
    (by omega) (by omega) (by omega) hB hC hD
    ⟨q+1, 2*q+1, by ring⟩ ⟨0, 0, 6*q+4, by ring⟩
    (quartic ℤ q 4) hpos (by simp only [quartic]; push_cast; ring)
  apply value_of_frobenius _ _ hpos
  simp only [h0, h1, h2, h3]
  convert hw using 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem quartic_value_5 (q : ℕ) :
    (OMA.S_oeis_a069761.a (6 * q + 5) : ℤ) = quartic ℤ q 5 := by
  have h0 : OMA.S_oeis_a069761.T (6 * q + 5 + 3) = (6 * q + 10) * (2 * q + 3) * (3 * q + 4) := tetra_of_mul _ _ (by ring)
  have h1 : OMA.S_oeis_a069761.T (6 * q + 5 + 2) = (6 * q + 7) * (2 * q + 3) * (3 * q + 4) := tetra_of_mul _ _ (by ring)
  have h2 : OMA.S_oeis_a069761.T (6 * q + 5 + 1) = ((2 * q + 2) * (6 * q + 7)) * (3 * q + 4) := tetra_of_mul _ _ (by ring)
  have h3 : OMA.S_oeis_a069761.T (6 * q + 5) = ((6 * q + 5) * (q + 1) * (6 * q + 7)) := tetra_of_mul _ _ (by ring)
  have hB : (6 * q + 7).Coprime (6 * q + 10) :=
    coprime_of_bezout (2 * (q : ℤ) + 3) (-2 * (q : ℤ) - 2) (by push_cast; ring)
  have hC : ((2 * q + 2) * (6 * q + 7)).Coprime (2 * q + 3) := by
    apply Nat.Coprime.mul_left
    · exact coprime_of_bezout (-1) (1) (by push_cast; ring)
    · exact coprime_of_bezout (3 * (q : ℤ) + 4) (-9 * (q : ℤ) - 9) (by push_cast; ring)
  have hD : ((6 * q + 5) * (q + 1) * (6 * q + 7)).Coprime (3 * q + 4) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · exact coprime_of_bezout (-2 * (q : ℤ) - 3) (4 * (q : ℤ) + 4) (by push_cast; ring)
      · exact coprime_of_bezout (-3) (1) (by push_cast; ring)
    · exact coprime_of_bezout (-1) (2) (by push_cast; ring)
  have hpos : 0 ≤ quartic ℤ q 5 := by simp only [quartic]; positivity
  have hw := frobenius_four (6 * q + 10) (2 * q + 3) (3 * q + 4) (6 * q + 7) ((2 * q + 2) * (6 * q + 7)) ((6 * q + 5) * (q + 1) * (6 * q + 7))
    (by omega) (by omega) (by omega) hB hC hD
    ⟨0, 2*q+2, by ring⟩ ⟨0, q+1, 2*q+1, by ring⟩
    (quartic ℤ q 5) hpos (by simp only [quartic]; push_cast; ring)
  apply value_of_frobenius _ _ hpos
  simp only [h0, h1, h2, h3]
  convert hw using 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto


open PowerSeries

private theorem quartic_value (n : ℕ) (hn : 2 ≤ n) :
    (OMA.S_oeis_a069761.a n : ℚ) = quartic ℚ (n / 6 : ℕ) (n % 6) := by
  let q := n / 6
  let r := n % 6
  have hnr : n = 6 * q + r := by dsimp [q, r]; omega
  have hr : r < 6 := Nat.mod_lt _ (by decide)
  change (OMA.S_oeis_a069761.a n : ℚ) = quartic ℚ q r
  rw [hnr]
  have hsum : 2 ≤ 6 * q + r := hnr ▸ hn
  interval_cases r
  · have h := quartic_value_0 q (by omega)
    simp only [quartic] at h ⊢
    exact_mod_cast h
  · have h := quartic_value_1 q (by omega)
    simp only [quartic] at h ⊢
    exact_mod_cast h
  · have h := quartic_value_2 q
    simp only [quartic] at h ⊢
    exact_mod_cast h
  · have h := quartic_value_3 q
    simp only [quartic] at h ⊢
    exact_mod_cast h
  · have h := quartic_value_4 q
    simp only [quartic] at h ⊢
    exact_mod_cast h
  · have h := quartic_value_5 q
    simp only [quartic] at h ⊢
    exact_mod_cast h

private def sequence (n : ℕ) : ℚ :=
  if n < 2 then 0 else quartic ℚ (n / 6 : ℕ) (n % 6)

private noncomputable def series : ℚ⟦X⟧ := mk sequence

private noncomputable def denominator : ℚ⟦X⟧ :=
  (1 + X) ^ 4 * (X ^ 2 - X + 1) ^ 4 * (1 + X + X ^ 2) ^ 4 * (X - 1) ^ 5

private noncomputable def numerator : ℚ⟦X⟧ :=
  X ^ 2 * (-41 - 208 * X - 4 * X ^ 2 - 600 * X ^ 3 - 390 * X ^ 4 - 328 * X ^ 5
    - 884 * X ^ 6 - 1608 * X ^ 7 - 282 * X ^ 8 - 1680 * X ^ 9 - 804 * X ^ 10
    - 496 * X ^ 11 - 772 * X ^ 12 - 768 * X ^ 13 - 144 * X ^ 14 - 312 * X ^ 15
    - 102 * X ^ 16 - 40 * X ^ 17 - 32 * X ^ 18 - 8 * X ^ 19 - 2 * X ^ 20 + X ^ 24)

private noncomputable def geometric : ℚ⟦X⟧ := 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5

private noncomputable def fromCoefficients (cs : List ℚ) : ℚ⟦X⟧ :=
  ∑ i ∈ Finset.range cs.length, C (cs.getD i 0) * X ^ i

private theorem coeff_fromCoefficients (n : ℕ) (cs : List ℚ) :
    coeff n (fromCoefficients cs) = cs.getD n 0 := by
  simp only [fromCoefficients, map_sum, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · intro hn
    have hl : cs.length ≤ n := Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))
    rw [if_pos rfl, List.getD_eq_default _ _ hl]

private def numeratorCoeffs : List ℚ :=
  [0, 0, -41, -208, -4, -600, -390, -328, -884, -1608, -282,
   -1680, -804, -496, -772, -768, -144, -312, -102, -40, -32, -8,
   -2, 0, 0, 0, 1]

private def productCoeffs : List ℚ :=
  [0, 0, -41, -249, -253, -853, -1243, -1571, -2414, -3814, -4092,
   -5172, -5586, -5754, -5642, -4802, -4664, -3296, -2594, -2138, -1398, -638,
   -496, -184, -82, -42, -9, -1, 1, 1, 1, 1]

private theorem numerator_eq : numerator = fromCoefficients numeratorCoeffs := by
  simp [numerator, fromCoefficients, numeratorCoeffs, Finset.sum_range_succ, map_ofNat]
  ring

private theorem numerator_mul_geometric :
    numerator * geometric = fromCoefficients productCoeffs := by
  simp [numerator, geometric, fromCoefficients, productCoeffs, Finset.sum_range_succ, map_ofNat]
  ring

private def shift (n d : ℕ) : ℚ := if d ≤ n then sequence (n - d) else 0

private theorem coeff_series_shift (n d : ℕ) :
    coeff n (series * X ^ d) = shift n d := by
  rw [coeff_mul_X_pow']
  simp only [series, coeff_mk, shift]

private theorem coeff_series_C_shift (n d : ℕ) (c : ℚ) :
    coeff n (C c * (series * X ^ d)) = c * shift n d := by
  rw [coeff_C_mul, coeff_series_shift]

private theorem fifth_difference (n : ℕ) :
    - shift n 0 + 5 * shift n 6 - 10 * shift n 12 + 10 * shift n 18
      - 5 * shift n 24 + shift n 30 = productCoeffs.getD n 0 := by
  by_cases hs : n < 32
  · interval_cases n <;> norm_num [shift, sequence, quartic, productCoeffs, List.getD]
  · have hlo : 32 ≤ n := by omega
    have hlen : productCoeffs.length ≤ n := by
      change 32 ≤ n
      exact hlo
    rw [List.getD_eq_default _ _ hlen]
    let q := n / 6
    let r := n % 6
    have hnr : n = 6 * q + r := by dsimp [q, r]; omega
    have hq : 5 ≤ q := by dsimp [q]; omega
    have hr : r < 6 := Nat.mod_lt _ (by decide)
    have hshift (i : ℕ) (hi : i ≤ 5) :
        shift n (6 * i) = quartic ℚ ((q : ℚ) - i) r := by
      have hsub : n - 6 * i = 6 * (q - i) + r := by omega
      have hqsub : (n - 6 * i) / 6 = q - i := by rw [hsub]; omega
      have hrsub : (n - 6 * i) % 6 = r := by rw [hsub]; omega
      rw [shift, if_pos (by omega), sequence, if_neg (by omega), hqsub, hrsub,
        Nat.cast_sub (by omega : i ≤ q)]
    have h0 := hshift 0 (by decide)
    have h1 := hshift 1 (by decide)
    have h2 := hshift 2 (by decide)
    have h3 := hshift 3 (by decide)
    have h4 := hshift 4 (by decide)
    have h5 := hshift 5 (by decide)
    norm_num at h0 h1 h2 h3 h4 h5
    rw [h0, h1, h2, h3, h4, h5]
    interval_cases r <;> simp only [quartic] <;> ring

private theorem series_identity : series * denominator = numerator := by
  have hgeom : geometric ≠ 0 := by
    intro h
    have h0 := congrArg (coeff (R := ℚ) 0) h
    norm_num [geometric, coeff_X_pow, coeff_X, coeff_one] at h0
  have hden : denominator * geometric = -((1 - (X : ℚ⟦X⟧) ^ 6) ^ 5) := by
    unfold denominator geometric
    ring
  have hmul : series * (-((1 - X ^ 6) ^ 5) : ℚ⟦X⟧) =
      -(series * X ^ 0) + C 5 * (series * X ^ 6) - C 10 * (series * X ^ 12)
      + C 10 * (series * X ^ 18) - C 5 * (series * X ^ 24) + series * X ^ 30 := by
    simp only [pow_zero, mul_one, map_ofNat]
    ring
  apply mul_right_cancel₀ hgeom
  rw [mul_assoc, hden, hmul, numerator_mul_geometric]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, map_neg, coeff_series_shift, coeff_series_C_shift,
    coeff_fromCoefficients]
  exact fifth_difference n

private theorem recurrence (n : ℕ) (hn : 27 ≤ n) :
    (OMA.S_oeis_a069761.a n : ℤ) =
      OMA.S_oeis_a069761.a (n - 1) + 4 * (OMA.S_oeis_a069761.a (n - 6) : ℤ)
      - 4 * (OMA.S_oeis_a069761.a (n - 7) : ℤ) - 6 * (OMA.S_oeis_a069761.a (n - 12) : ℤ)
      + 6 * (OMA.S_oeis_a069761.a (n - 13) : ℤ) + 4 * (OMA.S_oeis_a069761.a (n - 18) : ℤ)
      - 4 * (OMA.S_oeis_a069761.a (n - 19) : ℤ) - (OMA.S_oeis_a069761.a (n - 24) : ℤ)
      + OMA.S_oeis_a069761.a (n - 25) := by
  have hmul : series * denominator =
    -(series * X ^ 0) + series * X ^ 1 + C 4 * (series * X ^ 6) - C 4 * (series * X ^ 7)
      - C 6 * (series * X ^ 12) + C 6 * (series * X ^ 13) + C 4 * (series * X ^ 18)
      - C 4 * (series * X ^ 19) - series * X ^ 24 + series * X ^ 25 := by
    simp only [denominator, pow_zero, mul_one, pow_one, map_ofNat]
    ring
  have he := congrArg (coeff (R := ℚ) n) series_identity
  rw [hmul, numerator_eq] at he
  simp only [map_add, map_sub, map_neg, coeff_series_shift, coeff_series_C_shift,
    coeff_fromCoefficients] at he
  have hlen : numeratorCoeffs.length ≤ n := by
    change 27 ≤ n
    exact hn
  rw [List.getD_eq_default _ _ hlen] at he
  have hsmall (j : ℕ) (hj : j ≤ 25) :
      shift n j = (OMA.S_oeis_a069761.a (n - j) : ℚ) := by
    rw [shift, if_pos (by omega), sequence, if_neg (by omega)]
    exact (quartic_value (n - j) (by omega)).symm
  rw [hsmall 0 (by decide), hsmall 1 (by decide), hsmall 6 (by decide),
    hsmall 7 (by decide), hsmall 12 (by decide), hsmall 13 (by decide), hsmall 18 (by decide),
    hsmall 19 (by decide), hsmall 24 (by decide), hsmall 25 (by decide), Nat.sub_zero] at he
  apply (Int.cast_injective (α := ℚ))
  push_cast
  linarith only [he]

private theorem original_series :
    (mk fun n => if n < 2 then (0 : ℚ) else (OMA.S_oeis_a069761.a n : ℚ)) = series := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_mk, series, sequence]
  by_cases hn : n < 2
  · simp [hn]
  · simpa only [if_neg hn] using quartic_value n (by omega)

end A069761

theorem OMA.solution : type_of% @OMA.S_oeis_a069761.main := by
  constructor
  · change _ * A069761.denominator = A069761.numerator
    rw [A069761.original_series]
    exact A069761.series_identity
  · intro n hn
    exact A069761.recurrence n hn
