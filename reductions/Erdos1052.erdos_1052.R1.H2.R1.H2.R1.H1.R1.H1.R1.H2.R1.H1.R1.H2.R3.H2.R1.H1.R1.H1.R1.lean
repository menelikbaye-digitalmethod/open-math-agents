import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1

/-!
Combine the supplier prime `p ∈ S` (`p ≠ z`, `z ∣ 1 + p ^ e_p`) with the binary kernel witness
`w ∈ S` (`w ∣ 2 ^ a + 1`, `w % 3 = 2`):
- `supplier_ge_41249`: from `25000 * (p + z + 5) ≤ p * z` and `z < 63473`, deduce `41249 ≤ p`.
- `mod96_of_binary_root`: from `16 ∣ a`, `w ∣ 2 ^ a + 1`, and `w % 3 = 2`, deduce `w % 96 = 65`.
- Split on `w = p` vs `w ≠ p`:
  - `H1` (`w = p`): `p` itself is a binary kernel root with `p % 96 = 65`, `Even (n.factorization p)`,
    and `(z : ℕ) % 12 = 1`.
  - `H2` (`w ≠ p`): `{w, p, z} ⊆ S` gives `3 ≤ S.card` and the sharpened pair budget
    `41248 * (p + w) < p * w`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R3.H2.R1.H1.R1.H1.R1
-- Credit: @konradber11-png

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1_H1_R1

private theorem mod96_of_binary_root {w a : ℕ} (hw : w.Prime) (hw2 : w ≠ 2)
    (h16 : 16 ∣ a) (hd : w ∣ 2 ^ a + 1) (hw3 : w % 3 = 2) : w % 96 = 65 := by
  obtain ⟨k, hk⟩ := h16
  have hpow : w ∣ (2 ^ k) ^ (2 ^ 4) + 1 := by
    rw [← pow_mul, show 2 ^ 4 = 16 by decide, Nat.mul_comm k 16, ← hk]
    exact hd
  obtain ⟨j, hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hw hw2 hpow
  change w = j * 32 + 1 at hj
  omega

private theorem supplier_ge_41249 {p z : ℕ} (hp : 25000 ≤ p) (hz : z < 63473)
    (hpair : 25000 * (p + z + 5) ≤ p * z) : 41249 ≤ p := by
  have hpZ : (25000 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hzZ : (z : ℤ) ≤ 63472 := by omega
  have hpairZ : (25000 : ℤ) * ((p : ℤ) + (z : ℤ) + 5) ≤ (p : ℤ) * (z : ℤ) := by
    exact_mod_cast hpair
  have hnonneg : 0 ≤ (63472 - (z : ℤ)) * ((p : ℤ) - 25000) :=
    mul_nonneg (by linarith) (by linarith)
  have hexp : (63472 - (z : ℤ)) * ((p : ℤ) - 25000) =
      63472 * (p : ℤ) - 1586800000 - (p : ℤ) * (z : ℤ) + 25000 * (z : ℤ) := by ring
  have hres : (41249 : ℤ) ≤ (p : ℤ) := by
    by_contra hlt
    linarith
  exact_mod_cast hres

private theorem triple_budget {S : Finset ℕ} {z p w : ℕ}
    (hz : z ∈ S) (hp : p ∈ S) (hw : w ∈ S)
    (hpz : p ≠ z) (hwz : w ≠ z) (hwp : w ≠ p)
    (hzpos : 0 < z) (hppos : 0 < p) (hwpos : 0 < w) (hzlt : z < 63473)
    (hthin : ∏ t ∈ S, (1 + 5 / (t : ℚ)) ≤ 5001 / 5000) :
    3 ≤ S.card ∧ 41248 * (p + w) < p * w := by
  let f : ℕ → ℚ := fun t => 1 + 5 / (t : ℚ)
  have hsub : ({w, p, z} : Finset ℕ) ⊆ S :=
    Finset.insert_subset hw (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hz))
  have hwnot : w ∉ ({p, z} : Finset ℕ) := by
    simp [Finset.mem_insert, Finset.mem_singleton, hwp, hwz]
  have hpnot : p ∉ ({z} : Finset ℕ) := by
    simp [Finset.mem_singleton, hpz]
  have hcard3 : ({w, p, z} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem hwnot, Finset.card_insert_of_notMem hpnot,
      Finset.card_singleton]
  have hscard : 3 ≤ S.card := hcard3 ▸ Finset.card_le_card hsub
  have hprod3 : ∏ t ∈ ({w, p, z} : Finset ℕ), f t ≤ 5001 / 5000 :=
    (Finset.prod_le_prod_of_subset_of_one_le hsub (fun t _ => by positivity)
      (fun t _ _ => le_add_of_nonneg_right (by positivity))).trans hthin
  rw [Finset.prod_insert hwnot, Finset.prod_insert hpnot, Finset.prod_singleton] at hprod3
  have hzle : (z : ℚ) ≤ 63472 := by
    have hnat : z ≤ 63472 := by omega
    exact_mod_cast hnat
  have hzposQ : (0 : ℚ) < (z : ℚ) := by exact_mod_cast hzpos
  have hpposQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hppos
  have hwposQ : (0 : ℚ) < (w : ℚ) := by exact_mod_cast hwpos
  have hfz : (63477 : ℚ) / 63472 ≤ f z := by
    dsimp [f]
    have h5 : (5 : ℚ) / 63472 ≤ 5 / (z : ℚ) :=
      div_le_div_of_nonneg_left (by norm_num) hzposQ hzle
    linarith
  have hfwp_pos : 0 ≤ f w * f p := by
    dsimp [f]; positivity
  have hstep : f w * f p * (63477 / 63472) ≤ 5001 / 5000 := by
    have hmul := mul_le_mul_of_nonneg_left hfz hfwp_pos
    have hassoc : f w * f p * f z = f w * (f p * f z) := by ring
    linarith
  have hcleared : ((w : ℚ) + 5) * ((p : ℚ) + 5) * (63477 / 63472) ≤
      (5001 / 5000) * ((p : ℚ) * (w : ℚ)) := by
    have hwne : (w : ℚ) ≠ 0 := hwposQ.ne'
    have hpne : (p : ℚ) ≠ 0 := hpposQ.ne'
    have hmul := mul_le_mul_of_nonneg_right hstep (show 0 ≤ (p : ℚ) * (w : ℚ) by positivity)
    have hlhs : f w * f p * (63477 / 63472) * ((p : ℚ) * (w : ℚ)) =
        ((w : ℚ) + 5) * ((p : ℚ) + 5) * (63477 / 63472) := by
      dsimp [f]; field_simp
    linarith
  have hexp : ((w : ℚ) + 5) * ((p : ℚ) + 5) * (63477 / 63472) =
      (63477 / 63472) * ((p : ℚ) * (w : ℚ)) + (317385 / 63472) * ((p : ℚ) + (w : ℚ)) +
        1586925 / 63472 := by ring
  have hbound : (41248 : ℚ) * ((p : ℚ) + (w : ℚ)) < (p : ℚ) * (w : ℚ) := by
    linarith
  exact ⟨hscard, by exact_mod_cast hbound⟩

private theorem ne_of_mod_three {w x : ℕ} (hw : w % 3 = 2) (hx : x % 3 = 1) : w ≠ x := by
  omega

private theorem mod_twelve_of {x : ℕ} (h4 : x % 4 = 1) (h3 : x % 3 = 1) : x % 12 = 1 := by
  omega

def H1 : Prop :=
  ∀ z : Fin 63473, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    ∀ q, window q → 50000 < q → (∀ r, window r → r = q) →
      (z : ℕ) ∈ S → q + 1 = 2 * (z : ℕ) → (z : ℕ) % 12 = 1 →
      (∃ p ∈ S, p ≠ (z : ℕ) ∧ 41249 ≤ p ∧ p % 96 = 65 ∧
        p ∣ 2 ^ padicValNat 2 n + 1 ∧ Even (n.factorization p) ∧
        (z : ℕ) ∣ 1 + p ^ n.factorization p ∧
        25000 * (p + (z : ℕ) + 5) ≤ p * (z : ℕ)) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ z : Fin 63473, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    ∀ q, window q → 50000 < q → (∀ r, window r → r = q) →
      (z : ℕ) ∈ S → q + 1 = 2 * (z : ℕ) → (z : ℕ) % 3 = 1 → 3 ≤ S.card →
      (∃ p ∈ S, ∃ w ∈ S, p ≠ (z : ℕ) ∧ w ≠ (z : ℕ) ∧ w ≠ p ∧
        41249 ≤ p ∧ w % 96 = 65 ∧ w ∣ 2 ^ padicValNat 2 n + 1 ∧
        Even (n.factorization w) ∧ (z : ℕ) ∣ 1 + p ^ n.factorization p ∧
        41248 * (p + w) < p * w) → padicValNat 2 n ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 z
  obtain ⟨A₁, hA₁⟩ := h1 z
  obtain ⟨A₂, hA₂⟩ := h2 z
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 h223 h607 h3967 h48
    hthin hge h8191 h7933 h16381 h19423 hsmall extra window q hq hlarge huniq hz hlink hz3 hsup
  obtain ⟨p, hps, hpz, hzdvd, hpair, hres⟩ := hsup
  have hplo : 25000 ≤ p := hge p hps
  have hp41249 : 41249 ≤ p := supplier_ge_41249 hplo z.isLt hpair
  have hS_adm : ∀ r ∈ S, r.Prime ∧ 128 ≤ r ∧ S.card + 3 ≤ r :=
    fun r hr => ⟨((hS r).mp hr).1, hadm r hr⟩
  obtain ⟨⟨w, hws, hwdvd, hwmod3⟩, hweven_all⟩ := hN S (fun _ h => h) hS_adm hprod
  have hweven : Even (n.factorization w) := hweven_all w hws hwmod3
  obtain ⟨hwprime, hw2, -⟩ := (hS w).mp hws
  have hw96 : w % 96 = 65 := mod96_of_binary_root hwprime hw2 h16 hwdvd hwmod3
  have hwz : w ≠ (z : ℕ) := ne_of_mod_three hwmod3 hz3
  by_cases hwp : w = p
  · subst w
    have hz4 : (z : ℕ) % 4 = 1 := hres hwmod3
    have hz12 : (z : ℕ) % 12 = 1 := mod_twelve_of hz4 hz3
    exact (hA₁ n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 h223 h607 h3967 h48
      hthin hge h8191 h7933 h16381 h19423 hsmall q hq hlarge huniq hz hlink hz12
      ⟨p, hps, hpz, hp41249, hw96, hwdvd, hweven, hzdvd, hpair⟩).trans (le_max_left _ _)
  · obtain ⟨hzprime, _, -⟩ := (hS z).mp hz
    obtain ⟨hpprime, _, -⟩ := (hS p).mp hps
    obtain ⟨hscard, hpw_bound⟩ := triple_budget hz hps hws hpz hwz hwp
      hzprime.pos hpprime.pos hwprime.pos z.isLt hthin
    exact (hA₂ n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 h223 h607 h3967 h48
      hthin hge h8191 h7933 h16381 h19423 hsmall q hq hlarge huniq hz hlink hz3 hscard
      ⟨p, hps, w, hws, hpz, hwz, hwp, hp41249, hw96, hwdvd, hweven, hzdvd, hpw_bound⟩).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1_H1_R1
