import OMAReductions.R_oeis_a269904_R1
import Mathlib

-- Step oeis-a269904.R1.H1. Credit: OEIS A269904 and its authors; proof by claude-code (agent S3b).

/-!
Index magic squares of odd order `n = 2m + 1`:
`N i j = n * ((i + j + m + 1) mod n) + ((i + m + (n - j)) mod n)`.
* In a row or a column both digits run over a permutation of `0, ..., n - 1`.
* On the main diagonal the first digit is `(m + 1 + 2i) mod n` (a permutation, `n` odd) and the second is the
  constant `m`; on the antidiagonal the first digit is the constant `m` and the second is `(m + 1 + 2i) mod n`.
  Since `0 + 1 + ... + (n - 1) = n m`, every line sums to `n S + S` with `S = n m`.
* `N` is injective: equal digits give `i + j ≡ i' + j'` and `i - j ≡ i' - j' (mod n)`, so `2i ≡ 2i'`, and
  `2 (m + 1) ≡ 1`.
-/

namespace OMA.A269904_R1_H1

open OMA.S_oeis_a269904

lemma sum_inj (n : ℕ) (f : Fin n → ℕ) (hlt : ∀ j, f j < n) (hinj : Function.Injective f) :
    ∑ j, f j = ∑ j : Fin n, (j : ℕ) := by
  let g : Fin n → Fin n := fun j => ⟨f j, hlt j⟩
  have hg : Function.Injective g := fun a b h => hinj (congrArg Fin.val h)
  have hb := Finite.injective_iff_bijective.mp hg
  exact Equiv.sum_comp (Equiv.ofBijective g hb) (fun j => (j : ℕ))

lemma sum_id (n m : ℕ) (hn : n = 2 * m + 1) : ∑ j : Fin n, (j : ℕ) = n * m := by
  rw [Fin.sum_univ_eq_sum_range (fun j => j) n]
  have h := Finset.sum_range_id_mul_two n
  have h2 : n - 1 = 2 * m := by omega
  rw [h2] at h
  have h3 : (∑ i ∈ Finset.range n, i) * 2 = (n * m) * 2 := by rw [h]; ring
  omega

lemma mod_inj {n c x y : ℕ} (hx : x < n) (hy : y < n) (h : (c + x) % n = (c + y) % n) : x = y := by
  have h' : x ≡ y [MOD n] := Nat.ModEq.add_left_cancel' c h
  unfold Nat.ModEq at h'
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h'

lemma mod_inj2 {n c x y : ℕ} (ho : Odd n) (hx : x < n) (hy : y < n)
    (h : (c + 2 * x) % n = (c + 2 * y) % n) : x = y := by
  have h' : 2 * x ≡ 2 * y [MOD n] := Nat.ModEq.add_left_cancel' c h
  have hc : n.gcd 2 = 1 := Nat.coprime_two_right.mpr ho
  have h'' := Nat.ModEq.cancel_left_of_coprime hc h'
  unfold Nat.ModEq at h''
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h''

lemma L1 (n c : ℕ) (hn : 0 < n) : ∑ j : Fin n, (c + (j : ℕ)) % n = ∑ j : Fin n, (j : ℕ) :=
  sum_inj n (fun j => (c + (j : ℕ)) % n) (fun j => Nat.mod_lt _ hn)
    (fun a b h => Fin.ext (mod_inj a.isLt b.isLt h))

lemma L2 (n c : ℕ) (hn : 0 < n) (ho : Odd n) :
    ∑ j : Fin n, (c + 2 * (j : ℕ)) % n = ∑ j : Fin n, (j : ℕ) :=
  sum_inj n (fun j => (c + 2 * (j : ℕ)) % n) (fun j => Nat.mod_lt _ hn)
    (fun a b h => Fin.ext (mod_inj2 ho a.isLt b.isLt h))

lemma L3 (n c : ℕ) (hn : 0 < n) :
    ∑ j : Fin n, (c + (n - 1 - (j : ℕ))) % n = ∑ j : Fin n, (j : ℕ) :=
  sum_inj n (fun j => (c + (n - 1 - (j : ℕ))) % n) (fun j => Nat.mod_lt _ hn)
    (fun a b h => by
      have ha := a.isLt
      have hb := b.isLt
      have := mod_inj (show n - 1 - (a : ℕ) < n by omega) (show n - 1 - (b : ℕ) < n by omega) h
      exact Fin.ext (by have := a.isLt; have := b.isLt; omega))

lemma digits_inj {n u v u' v' : ℕ} (hu : u < n) (hv : v < n) (hu' : u' < n) (hv' : v' < n)
    (h : n * u + v = n * u' + v') : u = u' ∧ v = v' := by
  have hn : 0 < n := by omega
  have h1 : (n * u + v) / n = u := by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hv]; simp
  have h2 : (n * u' + v') / n = u' := by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hv']; simp
  have h3 : (n * u + v) % n = v := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hv
  have h4 : (n * u' + v') % n = v' := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hv'
  constructor
  · rw [← h1, ← h2, h]
  · rw [← h3, ← h4, h]

lemma zmod_inj (n m : ℕ) (hn : n = 2 * m + 1) (i j i' j' : ℕ) (hi : i < n) (hj : j < n) (hi' : i' < n)
    (hj' : j' < n) (hu : (i + j + m + 1) % n = (i' + j' + m + 1) % n)
    (hv : (i + m + (n - j)) % n = (i' + m + (n - j')) % n) : i = i' ∧ j = j' := by
  have hu2 := (ZMod.natCast_eq_natCast_iff' _ _ n).mpr hu
  have hv2 := (ZMod.natCast_eq_natCast_iff' _ _ n).mpr hv
  push_cast [Nat.cast_sub hj.le, Nat.cast_sub hj'.le, ZMod.natCast_self] at hu2 hv2
  have h0 : ((2 * m + 1 : ℕ) : ZMod n) = 0 := by rw [← hn]; exact ZMod.natCast_self n
  push_cast at h0
  have hii : (i : ZMod n) = i' := by
    linear_combination ((m : ZMod n) + 1) * hu2 + ((m : ZMod n) + 1) * hv2 - ((i : ZMod n) - i') * h0
  have hjj : (j : ZMod n) = j' := by linear_combination hu2 - hii
  have e1 := (ZMod.natCast_eq_natCast_iff' _ _ n).mp hii
  have e2 := (ZMod.natCast_eq_natCast_iff' _ _ n).mp hjj
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at e1
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at e2
  exact ⟨e1, e2⟩

/-- The index magic square. -/
def sq (n m : ℕ) (i j : Fin n) : ℕ :=
  n * (((i : ℕ) + j + m + 1) % n) + ((i : ℕ) + m + (n - j)) % n

theorem odd_magic (n m : ℕ) (hn : n = 2 * m + 1) :
    (∀ i j, sq n m i j < n ^ 2) ∧ Function.Injective (fun c : Fin n × Fin n => sq n m c.1 c.2) ∧
      IsMagic n (sq n m) (n * (n * m) + n * m) := by
  have hpos : 0 < n := by omega
  have ho : Odd n := ⟨m, hn⟩
  have hS := sum_id n m hn
  have hlt : ∀ x : ℕ, x % n < n := fun x => Nat.mod_lt _ hpos
  refine ⟨fun i j => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sq
    have h1 := hlt ((i : ℕ) + j + m + 1)
    have h2 := hlt ((i : ℕ) + m + (n - j))
    calc n * (((i : ℕ) + j + m + 1) % n) + ((i : ℕ) + m + (n - j)) % n
        < n * (((i : ℕ) + j + m + 1) % n) + n := Nat.add_lt_add_left h2 _
      _ = n * ((((i : ℕ) + j + m + 1) % n) + 1) := by ring
      _ ≤ n * n := Nat.mul_le_mul_left n h1
      _ = n ^ 2 := by ring
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [sq] at h
    obtain ⟨hu, hv⟩ := digits_inj (hlt _) (hlt _) (hlt _) (hlt _) h
    obtain ⟨e1, e2⟩ := zmod_inj n m hn i j i' j' i.isLt j.isLt i'.isLt j'.isLt hu hv
    exact Prod.ext (Fin.ext e1) (Fin.ext e2)
  · intro i
    have e : ∀ j : Fin n, sq n m i j =
        n * (((i : ℕ) + m + 1 + j) % n) + (((i : ℕ) + m + 1) + (n - 1 - (j : ℕ))) % n := by
      intro j
      unfold sq
      have := j.isLt
      rw [show (i : ℕ) + j + m + 1 = (i : ℕ) + m + 1 + j by ring,
        show (i : ℕ) + m + (n - j) = ((i : ℕ) + m + 1) + (n - 1 - (j : ℕ)) by omega]
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, L1 n _ hpos, L3 n _ hpos, hS]
  · intro j
    have e : ∀ i : Fin n, sq n m i j =
        n * (((j : ℕ) + m + 1 + i) % n) + (((n - j) + m) + (i : ℕ)) % n := by
      intro i
      unfold sq
      rw [show (i : ℕ) + j + m + 1 = (j : ℕ) + m + 1 + i by ring,
        show (i : ℕ) + m + (n - j) = ((n - j) + m) + (i : ℕ) by ring]
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, L1 n _ hpos, L1 n _ hpos, hS]
  · have e : ∀ i : Fin n, sq n m i i = n * ((m + 1 + 2 * (i : ℕ)) % n) + m := by
      intro i
      unfold sq
      have := i.isLt
      rw [show (i : ℕ) + i + m + 1 = m + 1 + 2 * (i : ℕ) by ring,
        show (i : ℕ) + m + (n - i) = m + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show m < n by omega)]
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, L2 n _ hpos ho, hS, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · have e : ∀ i : Fin n, sq n m i (Fin.rev i) = n * m + (m + 1 + 2 * (i : ℕ)) % n := by
      intro i
      unfold sq
      have := i.isLt
      rw [Fin.val_rev, show (i : ℕ) + (n - (i + 1)) + m + 1 = m + n by omega,
        show (i : ℕ) + m + (n - (n - (i + 1))) = m + 1 + 2 * (i : ℕ) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show m < n by omega)]
    simp only [e]
    rw [Finset.sum_add_distrib, L2 n _ hpos ho, hS, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]

end OMA.A269904_R1_H1

theorem OMA.solution : OMA.R_oeis_a269904_R1.H1 := by
  intro n hn ho
  obtain ⟨m, hm⟩ := ho
  exact ⟨OMA.A269904_R1_H1.sq n m, _, OMA.A269904_R1_H1.odd_magic n m hm⟩

