import OMAStatements.S_oeis_a401036

-- Credit: @perturbedmuffin
-- Count unit exponents before quotienting by Frobenius rotation.

open scoped BigOperators Classical

namespace OMA.R_oeis_a401036_R1

private lemma rotation_nat_period {N d k : ℕ} (hN : 2 ≤ N) :
    (d*2^k)%(2^N-1)=(d*2^(k%N))%(2^N-1) := by
  have hpow : (2^N) ≡ 1 [MOD 2^N-1] := Nat.modEq_sub (by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hN
    norm_num at h
    omega)
  have hperiod : 2^(N*(k/N)) ≡ 1 [MOD 2^N-1] := by
    simpa only [pow_mul, one_pow] using hpow.pow (k/N)
  change d*2^k ≡ d*2^(k%N) [MOD 2^N-1]
  calc
    d*2^k = d*(2^(k%N)*2^(N*(k/N))) := by rw [← pow_add, Nat.mod_add_div]
    _ ≡ d*2^(k%N) [MOD 2^N-1] := by
      simpa only [mul_one] using (hperiod.mul_left (2^(k%N))).mul_left d

private lemma rotation_nat_injective {N d : ℕ} (hN : 2 ≤ N) (hd : d.Coprime (2^N-1)) :
    Function.Injective (fun k : Fin N => (d*2^(k:ℕ))%(2^N-1)) := by
  have hbound {k : ℕ} (hk : k < N) : 2^k < 2^N-1 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hk)
    have h4 := Nat.pow_le_pow_right (by decide : 0 < 2) hN
    rw [pow_succ] at h
    norm_num at h4
    omega
  intro a b e
  change d*2^(a:ℕ) ≡ d*2^(b:ℕ) [MOD 2^N-1] at e
  have he := Nat.ModEq.cancel_left_of_coprime hd.symm e
  change 2^(a:ℕ) % (2^N-1) = 2^(b:ℕ) % (2^N-1) at he
  rw [Nat.mod_eq_of_lt (hbound a.isLt), Nat.mod_eq_of_lt (hbound b.isLt)] at he
  exact Fin.ext ((Nat.pow_right_injective (by decide : 2 ≤ 2)) he)

private lemma rotation_nat_preserves_coprime {N d k : ℕ} (hN : 2 ≤ N)
    (hd : d.Coprime (2^N-1)) : ((d*2^k)%(2^N-1)).Coprime (2^N-1) := by
  have hpow : 2^N = 2^(N-1)*2 := by
    calc
      2^N = 2^(N-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]
      _ = _ := pow_succ _ _
  have hp0 : 0 < 2^(N-1) := by positivity
  have hc : Nat.Coprime 2 (2^N-1) := by
    rw [Nat.coprime_two_left, Nat.odd_iff, hpow]
    omega
  have hm := hd.mul_left (hc.pow_left k)
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
  exact hm.symm

private lemma count_rotation_orbits {N : ℕ} (hN : 2 ≤ N) (A : Finset ℕ)
    (hbound : ∀ d ∈ A, d < 2 ^ N - 1)
    (hcop : ∀ d ∈ A, d.Coprime (2 ^ N - 1))
    (hclosed : ∀ d ∈ A, ∀ k : ℕ, (d * 2 ^ k) % (2 ^ N - 1) ∈ A) :
    A.card = N * (A.filter (fun d => ∀ k : ℕ, d ≤ (d * 2 ^ k) % (2 ^ N - 1))).card := by
  classical
  let M := 2 ^ N - 1
  let rotate (d k : ℕ) := (d * 2 ^ k) % M
  let orbit (d : ℕ) : Finset ℕ := Finset.univ.image (fun k : Fin N => rotate d k.val)
  let R := A.filter (fun d => ∀ k : ℕ, d ≤ rotate d k)
  have hNpos : 0 < N := by omega
  have hzero (d : ℕ) (hd : d ∈ A) : rotate d 0 = d := by
    simpa only [rotate, pow_zero, mul_one] using Nat.mod_eq_of_lt (hbound d hd)
  have hcombine (d i j : ℕ) : rotate (rotate d i) j = rotate d (i + j) := by
    change ((d * 2 ^ i) % M * 2 ^ j) % M = (d * 2 ^ (i + j)) % M
    rw [Nat.mod_mul_mod, pow_add, mul_assoc]
  have hrotate_mem (d k : ℕ) : rotate d k ∈ orbit d := by
    apply Finset.mem_image.mpr
    refine ⟨⟨k % N, Nat.mod_lt _ hNpos⟩, Finset.mem_univ _, ?_⟩
    exact (rotation_nat_period (d := d) (k := k) hN).symm
  have horbit_subset (d : ℕ) (hd : d ∈ A) : orbit d ⊆ A := by
    intro e he
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    exact hclosed d hd k.val
  have hself (d : ℕ) (hd : d ∈ A) : d ∈ orbit d := by
    have h := hrotate_mem d 0
    rwa [hzero d hd] at h
  have horbit_trans {d e f : ℕ} (he : e ∈ orbit d) (hf : f ∈ orbit e) : f ∈ orbit d := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
    rw [hcombine]
    exact hrotate_mem d (i.val + j.val)
  have horbit_symm {d e : ℕ} (hd : d ∈ A) (he : e ∈ orbit d) : d ∈ orbit e := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    have hback : rotate (rotate d k.val) (N - k.val) = d := by
      rw [hcombine, Nat.add_sub_of_le k.isLt.le]
      change (d * 2 ^ N) % M = d
      rw [rotation_nat_period hN, Nat.mod_self]
      exact hzero d hd
    have h := hrotate_mem (rotate d k.val) (N - k.val)
    rwa [hback] at h
  have horbit_eq {d e : ℕ} (hd : d ∈ A) (he : e ∈ orbit d) : orbit e = orbit d := by
    apply Finset.Subset.antisymm
    · intro f hf
      exact horbit_trans he hf
    · intro f hf
      exact horbit_trans (horbit_symm hd he) hf
  have distinct_orbits : (R : Set ℕ).PairwiseDisjoint orbit := by
    intro d hd e he hne
    obtain ⟨hdA, hdmin⟩ := Finset.mem_filter.mp hd
    obtain ⟨heA, hemin⟩ := Finset.mem_filter.mp he
    apply Finset.disjoint_left.mpr
    intro f hfd hfe
    have heq : orbit d = orbit e := (horbit_eq hdA hfd).symm.trans (horbit_eq heA hfe)
    have hed : e ∈ orbit d := heq.symm ▸ hself e heA
    have hde : d ∈ orbit e := heq ▸ hself d hdA
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hed
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hde
    exact hne (le_antisymm (hi ▸ hdmin i.val) (hj ▸ hemin j.val))
  have partition : R.biUnion orbit = A := by
    ext d
    constructor
    · intro hd
      obtain ⟨e, he, hde⟩ := Finset.mem_biUnion.mp hd
      exact horbit_subset e (Finset.mem_filter.mp he).1 hde
    · intro hd
      have hnonempty : (orbit d).Nonempty := ⟨d, hself d hd⟩
      let r := (orbit d).min' hnonempty
      have hr : r ∈ orbit d := Finset.min'_mem _ _
      have heq := horbit_eq hd hr
      have hmin : ∀ k : ℕ, r ≤ rotate r k := by
        intro k
        exact Finset.min'_le _ _ (heq ▸ hrotate_mem r k)
      exact Finset.mem_biUnion.mpr
        ⟨r, Finset.mem_filter.mpr ⟨horbit_subset d hd hr, hmin⟩, heq.symm ▸ hself d hd⟩
  have hcard (d : ℕ) (hd : d ∈ R) : (orbit d).card = N := by
    have hf := rotation_nat_injective hN (hcop d (Finset.mem_filter.mp hd).1)
    change (Finset.univ.image (fun k : Fin N => rotate d k.val)).card = N
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  change A.card = N * R.card
  rw [← partition, Finset.card_biUnion distinct_orbits]
  calc
    ∑ r ∈ R, (orbit r).card = ∑ _r ∈ R, N := Finset.sum_congr rfl hcard
    _ = N * R.card := by simp [Nat.mul_comm]

/-- Almost bent monomials in odd dimension have unit exponents modulo the group order. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ d : ℕ,
    1 ≤ d → d ≤ 2 ^ (2 * n + 1) - 2 → OMA.S_oeis_a401036.IsAB (2 * n + 1) d →
    d.Coprime (2 ^ (2 * n + 1) - 1)

/-- Multiplying a unit exponent by a Frobenius power preserves the Walsh bound. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ d k : ℕ,
    1 ≤ d → d ≤ 2 ^ (2 * n + 1) - 2 → d.Coprime (2 ^ (2 * n + 1) - 1) →
    OMA.S_oeis_a401036.IsAB (2 * n + 1) d →
    OMA.S_oeis_a401036.IsAB (2 * n + 1) ((d * 2 ^ k) % (2 ^ (2 * n + 1) - 1))

/-- The count of all qualifying unit exponents before quotienting by Frobenius. -/
def H3 : Prop := ∀ n : ℕ, 5 ≤ n →
    Set.ncard {d : ℕ | 1 ≤ d ∧ d ≤ 2 ^ (2 * n + 1) - 2 ∧
      OMA.S_oeis_a401036.IsAB (2 * n + 1) d ∧ d.Coprime (2 ^ (2 * n + 1) - 1)} =
      (2 * n + 1) * (2 * Nat.totient (2 * n + 1) + 2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a401036.main := by
  intro hunit hstable htotal n hn
  classical
  let N := 2 * n + 1
  let M := 2 ^ N - 1
  let A : Finset ℕ := (Finset.Icc 1 (2 ^ N - 2)).filter
    (fun d => OMA.S_oeis_a401036.IsAB N d ∧ d.Coprime M)
  let R := A.filter (fun d => ∀ k : ℕ, d ≤ (d * 2 ^ k) % M)
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hM : 1 < M := by
    have hp : 4 ≤ (2 : ℕ) ^ N := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hN
    dsimp [M]
    omega
  have hmem (d : ℕ) : d ∈ A ↔ 1 ≤ d ∧ d ≤ 2 ^ N - 2 ∧
      OMA.S_oeis_a401036.IsAB N d ∧ d.Coprime M := by
    simp only [A, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  have hclosed (d : ℕ) (hd : d ∈ A) (k : ℕ) : (d * 2 ^ k) % M ∈ A := by
    obtain ⟨hdl, hdu, hab, hcop⟩ := (hmem d).mp hd
    let e := (d * 2 ^ k) % M
    have hecop : e.Coprime M := rotation_nat_preserves_coprime hN hcop
    have heM : e < M := Nat.mod_lt _ (by omega)
    have hene : e ≠ 0 := by
      intro he
      rw [he] at hecop
      simp at hecop
      omega
    exact (hmem e).mpr ⟨by omega, by dsimp [M] at heM; omega, hstable n hn d k hdl hdu hcop hab, hecop⟩
  have hcard : A.card = N * R.card := count_rotation_orbits hN A
    (fun d hd => by have := ((hmem d).mp hd).2.1; omega)
    (fun d hd => ((hmem d).mp hd).2.2.2) hclosed
  have hA : A.card = N * (2 * Nat.totient N + 2) := by
    rw [← Set.ncard_coe_finset A]
    convert htotal n hn using 2
    ext d
    exact hmem d
  have hreps : (R : Set ℕ) = {d : ℕ | 1 ≤ d ∧ d ≤ 2 ^ N - 2 ∧
      OMA.S_oeis_a401036.IsAB N d ∧ ∀ k : ℕ, d ≤ (d * 2 ^ k) % M} := by
    ext d
    change d ∈ R ↔ _
    rw [Finset.mem_filter, hmem]
    constructor
    · rintro ⟨⟨hlo, hhi, hab, _⟩, hmin⟩
      exact ⟨hlo, hhi, hab, hmin⟩
    · rintro ⟨hlo, hhi, hab, hmin⟩
      exact ⟨⟨hlo, hhi, hab, hunit n hn d hlo hhi hab⟩, hmin⟩
  change Set.ncard {d : ℕ | 1 ≤ d ∧ d ≤ 2 ^ N - 2 ∧ OMA.S_oeis_a401036.IsAB N d ∧
      ∀ k : ℕ, d ≤ (d * 2 ^ k) % M} = 2 * Nat.totient N + 2
  rw [← hreps, Set.ncard_coe_finset]
  exact Nat.eq_of_mul_eq_mul_left (by omega) (hcard.symm.trans hA)

end OMA.R_oeis_a401036_R1
