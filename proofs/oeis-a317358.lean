import OMAStatements.S_oeis_a317358
import Mathlib

/-!
OEIS A317358: if a(n-1) = n then n is prime. This holds unconditionally (no appeal to the
Agoh-Giuga conjecture is needed), thanks to the minimality built into a(n-1).

Suppose `n ≥ 2` is composite with a(n-1) = n, let `p = minFac n < n` and `n = p * m`. Then `n` is in
the defining set, so `S(n-1) = ∑_{i=1}^{n-1} i^(n-1) ≡ n - 1 ≡ -1 (mod p)`. Reducing mod `p`, the
sum `∑_{i=1}^{n-1} i^e` is `m` copies of the full power sum over `ZMod p`, which is `-1` if
`p - 1 ∣ e` and `0` otherwise (`FiniteField.sum_pow_units`). With `e = n - 1` this forces
`p - 1 ∣ n - 1` and `m ≡ 1 (mod p)`. With `e = p - 1` the sum is then `-m ≡ -1 ≡ n - 1 (mod p)`, so
`p` is also in the defining set, and a(n-1) ≤ p < n, a contradiction.
-/

namespace V34A317358

open OMA.S_oeis_a317358

lemma icc_to_range (p e : ℕ) (he : 1 ≤ e) : ∀ N : ℕ,
    ∑ i ∈ Finset.Icc 1 N, ((i : ℕ) : ZMod p) ^ e =
      ∑ i ∈ Finset.range (N + 1), ((i : ℕ) : ZMod p) ^ e := by
  intro N
  induction N with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Finset.sum_range_one]
    simp only [Nat.cast_zero]
    rw [zero_pow (by omega)]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ _ (N + 1)]

lemma sum_period (p e : ℕ) : ∀ m : ℕ,
    ∑ i ∈ Finset.range (p * m), ((i : ℕ) : ZMod p) ^ e =
      (m : ZMod p) * ∑ j ∈ Finset.range p, ((j : ℕ) : ZMod p) ^ e := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show p * (m + 1) = p * m + p by ring, Finset.sum_range_add, ih]
    have h : ∀ x : ℕ, (((p * m + x : ℕ) : ZMod p)) ^ e = ((x : ℕ) : ZMod p) ^ e := by
      intro x
      push_cast
      rw [ZMod.natCast_self]
      ring
    simp only [h]
    push_cast
    ring

lemma sum_zmod_eq (p : ℕ) [hp : Fact p.Prime] (e : ℕ) (he : 1 ≤ e) :
    ∑ j ∈ Finset.range p, ((j : ℕ) : ZMod p) ^ e = if p - 1 ∣ e then -1 else 0 := by
  classical
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have h1 : ∑ j ∈ Finset.range p, ((j : ℕ) : ZMod p) ^ e = ∑ x : ZMod p, x ^ e := by
    apply Finset.sum_nbij (fun j : ℕ => (j : ZMod p))
    · intro a _
      exact Finset.mem_univ _
    · intro a ha b hb hab
      have ha' : a < p := Finset.mem_range.1 (Finset.mem_coe.1 ha)
      have hb' : b < p := Finset.mem_range.1 (Finset.mem_coe.1 hb)
      have := (ZMod.natCast_eq_natCast_iff' a b p).1 hab
      rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at this
    · intro x _
      exact ⟨x.val, Finset.mem_coe.2 (Finset.mem_range.2 (ZMod.val_lt x)), ZMod.natCast_zmod_val x⟩
    · intro a _
      rfl
  have h2 : ∑ x : ZMod p, x ^ e = ∑ x : (ZMod p)ˣ, (x ^ e : ZMod p) := by
    let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
    have hφ : Finset.univ.map φ = Finset.univ \ {0} := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_singleton, φ, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨u, rfl⟩
        exact u.ne_zero
      · intro hx
        exact ⟨Units.mk0 x hx, rfl⟩
    calc ∑ x : ZMod p, x ^ e = ∑ x ∈ Finset.univ \ {(0 : ZMod p)}, x ^ e := by
          rw [← Finset.sum_sdiff ({0} : Finset (ZMod p)).subset_univ, Finset.sum_singleton,
            zero_pow (by omega), add_zero]
      _ = ∑ x : (ZMod p)ˣ, (x ^ e : ZMod p) := by simp [φ, ← hφ, Finset.univ.sum_map φ]
  rw [h1, h2, FiniteField.sum_pow_units (ZMod p) e, ZMod.card]

theorem main' (n : ℕ) (hn : 2 ≤ n) (ha : a (n - 1) = n) : n.Prime := by
  by_contra hnp
  have hne : {k | 1 < k ∧ (∑ i ∈ Finset.Icc 1 (n - 1), i ^ (k - 1)) % k = (n - 1) % k}.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    unfold a at ha
    rw [h, Nat.sInf_empty] at ha
    omega
  have hmem : n ∈ {k | 1 < k ∧ (∑ i ∈ Finset.Icc 1 (n - 1), i ^ (k - 1)) % k = (n - 1) % k} := by
    have := Nat.sInf_mem hne
    unfold a at ha
    rwa [ha] at this
  have hp : (n.minFac).Prime := Nat.minFac_prime (by omega)
  have hpn : n.minFac < n := (Nat.not_prime_iff_minFac_lt hn).1 hnp
  have hpS : ¬ ((∑ i ∈ Finset.Icc 1 (n - 1), i ^ (n.minFac - 1)) % n.minFac = (n - 1) % n.minFac) := by
    intro h
    have : a (n - 1) ≤ n.minFac := Nat.sInf_le ⟨hp.one_lt, h⟩
    omega
  have hpd : n.minFac ∣ n := Nat.minFac_dvd n
  obtain ⟨p, hpdef⟩ : ∃ p, p = n.minFac := ⟨_, rfl⟩
  rw [← hpdef] at hp hpn hpS hpd
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := hpd
  have key : ∀ e, 1 ≤ e → ((∑ i ∈ Finset.Icc 1 (n - 1), i ^ e : ℕ) : ZMod p) =
      (m : ZMod p) * (if p - 1 ∣ e then -1 else 0) := by
    intro e he
    push_cast
    rw [icc_to_range p e he (n - 1), show n - 1 + 1 = p * m by omega, sum_period p e m,
      sum_zmod_eq p e he]
  have hn1 : ((n - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), hm]
    push_cast
    rw [ZMod.natCast_self]
    ring
  have h1 := (ZMod.natCast_eq_natCast_iff _ _ p).2 (Nat.ModEq.of_dvd ⟨m, hm⟩ hmem.2)
  rw [key (n - 1) (by omega), hn1] at h1
  split_ifs at h1 with hdiv
  · have hm1 : (m : ZMod p) = 1 := by linear_combination -h1
    apply hpS
    rw [← ZMod.natCast_eq_natCast_iff']
    rw [key (p - 1) (by have := hp.two_le; omega), if_pos (dvd_refl _), hm1, hn1]
    ring
  · simp at h1

end V34A317358

open V34A317358 OMA.S_oeis_a317358 in
theorem OMA.solution : type_of% @OMA.S_oeis_a317358.main := by
  intro n hn ha
  exact main' n hn ha
