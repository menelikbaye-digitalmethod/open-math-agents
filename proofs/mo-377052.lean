import OMAStatements.S_mo_377052

namespace MO377052

open OMA.S_mo_377052

/-- The first block and a block of multiples shifted by one. -/
def ruler (k : ℕ) : Finset ℕ :=
  Finset.Icc 1 k ∪ (Finset.Icc 1 k).image (fun i => i * k + 1)

theorem ruler_card {k : ℕ} (hk : 0 < k) : (ruler k).card = 2 * k := by
  have hd : Disjoint (Finset.Icc 1 k)
      ((Finset.Icc 1 k).image (fun i => i * k + 1)) := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha ha'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha'
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hik : k ≤ i * k := by simpa using Nat.mul_le_mul_right k hi1
    have ha2 := (Finset.mem_Icc.mp ha).2
    omega
  have hinj : Function.Injective (fun i : ℕ => i * k + 1) := by
    intro i j h
    change i * k + 1 = j * k + 1 at h
    exact Nat.eq_of_mul_eq_mul_right hk (Nat.add_right_cancel h)
  simp [ruler, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hinj,
    Nat.card_Icc, two_mul]

theorem ruler_bounds {k a : ℕ} (h : a ∈ ruler k) : 0 < a ∧ a ≤ k * k + 1 := by
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨ha, hak⟩ := Finset.mem_Icc.mp h
    have hk : 1 ≤ k := ha.trans hak
    have hkk : k ≤ k*k := by simpa using Nat.mul_le_mul_right k hk
    omega
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    have hik := Nat.mul_le_mul_right k (Finset.mem_Icc.mp hi).2
    omega

theorem ruler_difference {k j : ℕ} (hk : 0 < k) (hj : 0 < j) (hj' : j ≤ k*k) :
    ∃ a ∈ ruler k, ∃ b ∈ ruler k, a < b ∧ b = a + j := by
  let q := (j - 1) / k
  let r := (j - 1) % k
  have hq : q < k := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  have hr : r < k := Nat.mod_lt _ hk
  have hqr : r + q * k = j - 1 := by
    simpa [q, r, Nat.mul_comm] using Nat.mod_add_div (j-1) k
  have hqrng : q+1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨Nat.succ_pos q, hq⟩
  refine ⟨k-r, Finset.mem_union_left _ (Finset.mem_Icc.mpr (by omega)), (q+1)*k+1,
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q+1, hqrng, rfl⟩),
    ?_, ?_⟩ <;> rw [Nat.add_mul, Nat.one_mul] <;> omega

theorem ruler_upper {k : ℕ} (hk : 0 < k) (p t : ℕ) :
    ∃ a ∈ ruler k, ∃ b ∈ ruler k, a < b ∧
    gap p ((t : ℤ)*b - (t : ℤ)*a) ≤ 1 / ((k*k : ℕ) + 1 : ℝ) := by
  obtain ⟨j, hj, hj', hd⟩ := Real.exists_nat_abs_mul_sub_round_le ((t : ℝ)/p)
    (Nat.mul_pos hk hk)
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := ruler_difference hk hj hj'
  refine ⟨a, ha, a+j, hb, hab, ?_⟩
  have he : (((t : ℤ) * ((a+j : ℕ) : ℤ) - (t : ℤ) * a : ℤ) : ℝ) / p =
      (j : ℝ) * ((t : ℝ) / p) := by push_cast; ring
  simpa only [gap, he] using hd

/-- Circular distance in integer residue units. -/
noncomputable def radius (p : ℕ) (x : ℤ) : ℕ :=
  (x - round ((x : ℝ) / p) * (p : ℤ)).natAbs

theorem gap_eq_radius {p : ℕ} (hp : 0 < p) (x : ℤ) :
    gap p x = (radius p x : ℝ) / (p : ℝ) := by
  have hr : 0 < (p : ℝ) := by exact_mod_cast hp
  have h : (x : ℝ) / p - (round ((x : ℝ) / p) : ℝ) =
      ((x : ℝ) - (round ((x : ℝ) / p) : ℝ) * p) / p := by
    field_simp
  simp only [gap, radius, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  rw [h, abs_div, abs_of_pos hr]

/-- Every dilation has a distinct pair within the stated integer bound. -/
theorem radius_upper {k p : ℕ} (hk : 0 < k) (hp : 0 < p) (t : ℕ) :
    ∃ a ∈ ruler k, ∃ b ∈ ruler k, a < b ∧
      radius p ((t : ℤ)*b - (t : ℤ)*a) ≤ p / (k*k+1) := by
  obtain ⟨a, ha, b, hb, hab, hu⟩ := ruler_upper hk p t
  refine ⟨a, ha, b, hb, hab, ?_⟩
  rw [gap_eq_radius hp] at hu
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hcross := (div_le_div_iff₀ hp' (by positivity)).mp hu
  rw [one_mul] at hcross
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by exact_mod_cast hcross)

/-- The dilation selected by integer division certifies the reverse inequality. -/
theorem radius_lower {k p a b : ℕ} (ha : a ∈ ruler k) (hb : b ∈ ruler k) (hab : a < b) :
    let m := p / (k*k+1)
    m ≤ radius p ((m : ℤ)*b - (m : ℤ)*a) := by
  let m := p / (k*k+1)
  change m ≤ radius p ((m : ℤ)*b - (m : ℤ)*a)
  have ha' := ruler_bounds ha
  have hb' := ruler_bounds hb
  have hd : 1 ≤ b-a := by omega
  have hD : b-a ≤ k*k := by omega
  have hxlo : m ≤ (b-a)*m := by simpa using Nat.mul_le_mul_right m hd
  have hxhi : (b-a)*m + m ≤ p := calc
    (b-a)*m + m = (b-a+1)*m := by ring
    _ ≤ (k*k+1)*m := Nat.mul_le_mul_right m (by omega)
    _ ≤ p := Nat.mul_div_le p (k*k+1)
  let x : ℤ := (m : ℤ)*b - (m : ℤ)*a
  have hxeq : x = (((b-a)*m : ℕ) : ℤ) := by
    dsimp [x]
    rw [Nat.cast_sub hab.le]
    ring
  have hl : (m : ℤ) ≤ x := by rw [hxeq]; exact_mod_cast hxlo
  have hu : x + (m : ℤ) ≤ p := by rw [hxeq]; exact_mod_cast hxhi
  let z := round ((x : ℝ) / p)
  change m ≤ (x - z * (p : ℤ)).natAbs
  have hdist : (m : ℤ) ≤ |x-z*p| := by
    by_cases hz : z ≤ 0
    · have hzp : z*(p : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hz (by positivity)
      exact (by omega : (m : ℤ) ≤ x-z*p).trans (le_abs_self _)
    · have hzp : (p : ℤ) ≤ z*p := by
        simpa using (mul_le_mul_of_nonneg_right (by omega : (1:ℤ) ≤ z) (by positivity : (0:ℤ) ≤ p))
      exact (by omega : (m : ℤ) ≤ -(x-z*p)).trans (neg_le_abs _)
  exact Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using hdist)

/-- Together the two bounds identify the exact finite maximum of the pairwise minimum. -/
theorem exact_finite_radius {k p : ℕ} (hk : 0 < k) (hp : k*k+1 < p) :
    (∀ t < p, ∃ a ∈ ruler k, ∃ b ∈ ruler k, a < b ∧
        radius p ((t : ℤ)*b - (t : ℤ)*a) ≤ p/(k*k+1)) ∧
    (∃ t < p, ∀ a ∈ ruler k, ∀ b ∈ ruler k, a < b →
        p/(k*k+1) ≤ radius p ((t : ℤ)*b - (t : ℤ)*a)) := by
  have hD : 1 < k*k+1 := by have := Nat.mul_pos hk hk; omega
  exact ⟨fun t _ => radius_upper hk (by omega) t,
    ⟨p/(k*k+1), Nat.div_lt_self (by omega) hD,
      fun _ ha _ hb hab => radius_lower ha hb hab⟩⟩


theorem disproof : ¬ PolynomialSeparationEstimate := by
  intro h
  obtain ⟨N, hN⟩ := h 1 (by decide)
  let k := max N 4
  have hk4 : 4 ≤ k := le_max_right _ _
  have hk : 0 < k := by omega
  have hN' : N ≤ 2*k := by have := le_max_left N 4; omega
  obtain ⟨b, hb, hb2, hA⟩ := hN (2*k) hN' (by omega)
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hc : 1 / (4*(k : ℝ)) < 1 / (b*((2*k : ℕ) : ℝ)) := by
    push_cast
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith
  obtain ⟨P, hP⟩ := hA (fun _ => ruler k) _ hc
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (max P (k*k+2))
  have hPp : P ≤ p := (le_max_left _ _).trans hp
  have hkp : k*k+1 < p := by have := (le_max_right P (k*k+2)).trans hp; omega
  have hgood : ∀ a ∈ ruler k, 0 < a ∧ a < p := fun a ha =>
    ⟨(ruler_bounds ha).1, (ruler_bounds ha).2.trans_lt hkp⟩
  have hX : Admissible p 1 Polynomial.X := by
    simp [Admissible, Function.Injective]
  obtain ⟨t, _, ht⟩ := hP p hPp hpp (ruler_card hk) hgood Polynomial.X hX
  obtain ⟨a, ha, a', ha', haa', hsmall⟩ := ruler_upper hk p t
  have hlarge := ht a ha a' ha' haa'
  simp only [Polynomial.eval_X] at hlarge
  have hstrict : 1 / ((k*k : ℕ) + 1 : ℝ) < 1 / (4*(k : ℝ)) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    push_cast
    have hr : (4:ℝ) ≤ k := by exact_mod_cast hk4
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) hkr.le]
  exact (not_lt_of_ge (hlarge.trans hsmall)) hstrict

end MO377052

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377052.main) :=
  MO377052.disproof





