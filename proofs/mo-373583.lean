import OMAStatements.S_mo_373583
import Mathlib

namespace OMA.S_mo_373583.Proof
open Polynomial

/-- The shift of the coordinates by `t`. -/
def Sh (K : Type) [Field K] (n : ℕ) (t : ZMod n) : (ZMod n → K) →ₗ[K] (ZMod n → K) where
  toFun x := fun j => x (j - t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma Sh_pow {K : Type} [Field K] {n : ℕ} (t : ZMod n) (k : ℕ) :
    (Sh K n t) ^ k = Sh K n (k • t) := by
  induction k with
  | zero =>
    refine LinearMap.ext fun x => funext fun j => ?_
    simp [Sh]
  | succ k ih =>
    rw [pow_succ, ih]
    refine LinearMap.ext fun x => funext fun j => ?_
    show x (j - k • t - t) = x (j - (k + 1) • t)
    rw [succ_nsmul]
    congr 1
    abel

lemma key {K V : Type} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V)
    (U : V →ₗ[K] V) (hU : ∀ (c : K) (y : V), U y - c • y ∈ W → y ∈ W) (s : Finset K) :
    ∀ y : V, (aeval U (∏ c ∈ s, (X - C c))) y ∈ W → y ∈ W := by
  classical
  induction s using Finset.induction_on with
  | empty => intro y hy; simpa using hy
  | insert a s ha ih =>
    intro y hy
    rw [Finset.prod_insert ha, map_mul] at hy
    apply ih
    apply hU a
    simpa using hy

lemma prod_eq (K : Type) [Field K] [Fintype K] :
    (∏ c : K, (X - C c)) = (X ^ Fintype.card K - X : K[X]) := by
  have hmonic : (X ^ Fintype.card K - X : K[X]).Monic :=
    monic_X_pow_sub (by simpa using Fintype.one_lt_card)
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
    (by rw [FiniteField.roots_X_pow_card_sub_X,
          FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]; rfl)
  rw [FiniteField.roots_X_pow_card_sub_X] at h
  exact h

lemma sum_modEq (q r : ℕ) (hq : 1 ≤ q) : (∑ k ∈ Finset.range r, q ^ k) ≡ r [MOD (q - 1)] := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  simp

end OMA.S_mo_373583.Proof

open Polynomial OMA.S_mo_373583.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_373583.main := by
  intro K _ _ r n _ h hn hne huniq ⟨p, a, hcyc⟩
  classical
  have hq1 : 1 ≤ Fintype.card K := Fintype.card_pos
  have hn0 : n ≠ 0 := NeZero.ne n
  have hmod : n ≡ r [MOD (Fintype.card K - 1)] := by
    rw [hn]; exact sum_modEq _ r hq1
  have hgcd := hmod.gcd_eq
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← hgcd]
  by_contra hd
  obtain ⟨m, hm⟩ : Nat.gcd n (Fintype.card K - 1) ∣ n := Nat.gcd_dvd_left _ _
  obtain ⟨e, he⟩ : Nat.gcd n (Fintype.card K - 1) ∣ Fintype.card K - 1 := Nat.gcd_dvd_right _ _
  generalize Nat.gcd n (Fintype.card K - 1) = d at hd hm he
  have hd0 : d ≠ 0 := by rintro rfl; simp at hm; exact hn0 hm
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hn0 hm
  have hd2 : 2 ≤ d := by omega
  have hmn : m < n := by
    have : 2 * m ≤ d * m := Nat.mul_le_mul_right m hd2
    omega
  have ht : ((m : ℕ) : ZMod n) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h0
    omega
  have hqt : Fintype.card K • ((m : ℕ) : ZMod n) = (m : ZMod n) := by
    have h1 : Fintype.card K * m = m + n * e := by
      have : Fintype.card K = (Fintype.card K - 1) + 1 := by omega
      rw [this, he, hm]; ring
    rw [nsmul_eq_mul, ← Nat.cast_mul, h1]
    simp
  set g : ZMod n → Fin r → K := fun j => (a j : K) • h (p j) with hg
  set H : (ZMod n → K) →ₗ[K] (Fin r → K) := Fintype.linearCombination K g with hH
  set W : Submodule K (ZMod n → K) := LinearMap.ker H with hW
  have hS : ∀ x, x ∈ W → Sh K n 1 x ∈ W := by
    intro x hx
    rw [hW, LinearMap.mem_ker] at hx ⊢
    exact hcyc x hx
  have hSk : ∀ k : ℕ, ∀ x, x ∈ W → (Sh K n 1 ^ k) x ∈ W := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      rw [pow_succ]
      exact ih _ (hS x hx)
  set U := Sh K n (m : ZMod n) with hUdef
  have hUW : ∀ x, x ∈ W → U x ∈ W := by
    intro x hx
    have := hSk m x hx
    rwa [Sh_pow, nsmul_one] at this
  have hsingle : ∀ (j : ZMod n) (c : K), H (Pi.single j c) = c • g j := fun j c =>
    Fintype.linearCombination_apply_single K g j c
  have hUsingle : ∀ (j : ZMod n) (c : K), U (Pi.single j c) = Pi.single (j + (m : ZMod n)) c := by
    intro j c
    funext i
    show (Pi.single j c : ZMod n → K) (i - (m : ZMod n)) = _
    simp only [Pi.single_apply, sub_eq_iff_eq_add]
  have hkey : ∀ (c : K) (y : ZMod n → K), U y - c • y ∈ W → y ∈ W := by
    intro c y hy
    by_contra hyW
    have hv : H y ≠ 0 := fun h0 => hyW (LinearMap.mem_ker.2 h0)
    obtain ⟨j0, ⟨c', hc'⟩, -⟩ := huniq (H y) hv
    obtain ⟨j, rfl⟩ := p.surjective j0
    have hc'0 : c' ≠ 0 := by rintro rfl; simp at hc'; exact hv hc'
    set k : K := c' * ((a j : K))⁻¹ with hk
    have hk0 : k ≠ 0 := mul_ne_zero hc'0 (inv_ne_zero (a j).ne_zero)
    have hz : y - Pi.single j k ∈ W := by
      rw [hW, LinearMap.mem_ker, map_sub, hsingle, hc', hg, sub_eq_zero]
      show c' • h (p j) = k • ((a j : K) • h (p j))
      rw [smul_smul, hk, inv_mul_cancel_right₀ (a j).ne_zero]
    have h1 : U (y - Pi.single j k) - c • (y - Pi.single j k) ∈ W :=
      W.sub_mem (hUW _ hz) (W.smul_mem c hz)
    have h2 : U (Pi.single j k) - c • Pi.single j k ∈ W := by
      have := W.sub_mem hy h1
      have e : U y - c • y - (U (y - Pi.single j k) - c • (y - Pi.single j k))
          = U (Pi.single j k) - c • Pi.single j k := by
        rw [map_sub, smul_sub]; abel
      rwa [e] at this
    rw [hUsingle, hW, LinearMap.mem_ker, map_sub, map_smul, hsingle, hsingle, sub_eq_zero] at h2
    have h3 : g (j + (m : ZMod n)) = c • g j := by
      have := congrArg (fun z => k⁻¹ • z) h2
      simpa [smul_smul, hk0, mul_comm] using this
    have h4 : h (p (j + (m : ZMod n))) = (((a (j + (m : ZMod n)) : K))⁻¹ * c * (a j : K)) • h (p j) := by
      have := congrArg (fun z => ((a (j + (m : ZMod n)) : K))⁻¹ • z) h3
      simpa [hg, smul_smul, mul_assoc] using this
    obtain ⟨j1, -, hj1⟩ := huniq (h (p (j + (m : ZMod n)))) (hne _)
    have e1 := hj1 (p (j + (m : ZMod n))) ⟨1, by simp⟩
    have e2 := hj1 (p j) ⟨_, h4⟩
    have := p.injective (e1.trans e2.symm)
    exact ht (by simpa using this)
  have hfin := key W U hkey Finset.univ (Pi.single 0 1) (by
    rw [prod_eq, map_sub, map_pow, aeval_X, hUdef, Sh_pow, hqt, sub_self]
    exact W.zero_mem)
  rw [hW, LinearMap.mem_ker, hsingle, one_smul] at hfin
  have h5 : h (p 0) = 0 := by
    have := congrArg (fun z => ((a 0 : K))⁻¹ • z) hfin
    simpa [hg, smul_smul] using this
  exact hne _ h5
