import OMAStatements.S_mo_194842
import Mathlib

/-!
# `LIS(π) + LIS(σ) + LIS(σ π⁻¹)` can be as small as `3 n^(1/3)`

For `n = m^3` identify the positions with triples `(a, b, c)`, `a, b, c < m`, read in
lexicographic order (`E`). Let `π` send the triple at lexicographic rank `r` to the rank of the
same triple in the lexicographic order of `(m-1-a, b, m-1-c)` (`P2`), and `σ` likewise for
`(m-1-a, m-1-b, c)` (`P3`).

* On an increasing subsequence of `π` the coordinate `b` is injective (`conf12`): two triples with
  the same `b` are ordered oppositely by the two orders. So `LIS(π) ≤ m`.
* In the same way `c` is injective on an increasing subsequence of `σ` (`conf13`), and `a` on
  one of `σ π⁻¹` (`conf23`).

Hence the sum is at most `3m`, while `c √(m^3) > 3m` as soon as `m > 9 / c^2`.
-/

namespace OMA.B194842

open OMA.S_mo_194842

theorem lexlt (m x y x' y' : ℕ) (hy : y < m) (hy' : y' < m) :
    y + m * x < y' + m * x' ↔ x < x' ∨ (x = x' ∧ y < y') := by
  rcases lt_trichotomy x x' with h | h | h
  · have h1 := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at h1
    constructor
    · intro _
      exact Or.inl h
    · intro _
      omega
  · subst h
    constructor
    · intro h1
      exact Or.inr ⟨rfl, by omega⟩
    · rintro (h1 | ⟨_, h1⟩)
      · omega
      · omega
  · have h1 := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at h1
    constructor
    · intro h2
      omega
    · rintro (h2 | ⟨h2, _⟩)
      · omega
      · omega

theorem lexeq (m x y x' y' : ℕ) (hy : y < m) (hy' : y' < m) :
    y + m * x = y' + m * x' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    rcases lt_trichotomy x x' with h1 | h1 | h1
    · have h2 := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h1)
      rw [Nat.mul_succ] at h2
      omega
    · subst h1
      exact ⟨rfl, by omega⟩
    · have h2 := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h1)
      rw [Nat.mul_succ] at h2
      omega
  · rintro ⟨rfl, rfl⟩
    rfl

theorem key_lt (m a b c a' b' c' : ℕ) (hb : b < m) (hc : c < m) (hb' : b' < m) (hc' : c' < m) :
    c + m * (b + m * a) < c' + m * (b' + m * a') ↔
      a < a' ∨ (a = a' ∧ (b < b' ∨ (b = b' ∧ c < c'))) := by
  rw [lexlt m _ c _ c' hc hc', lexlt m a b a' b' hb hb', lexeq m a b a' b' hb hb']
  constructor <;> intro h <;> omega

theorem conf12 (m a b c a' b' c' : ℕ) (ha : a < m) (hb : b < m) (hc : c < m)
    (ha' : a' < m) (hb' : b' < m) (hc' : c' < m)
    (h1 : c + m * (b + m * a) < c' + m * (b' + m * a'))
    (h2 : (m - (c + 1)) + m * (b + m * (m - (a + 1))) <
      (m - (c' + 1)) + m * (b' + m * (m - (a' + 1))))
    (he : b = b') : False := by
  rw [key_lt m a b c a' b' c' hb hc hb' hc'] at h1
  rw [key_lt m _ b _ _ b' _ hb (by omega) hb' (by omega)] at h2
  omega

theorem conf13 (m a b c a' b' c' : ℕ) (ha : a < m) (hb : b < m) (hc : c < m)
    (ha' : a' < m) (hb' : b' < m) (hc' : c' < m)
    (h1 : c + m * (b + m * a) < c' + m * (b' + m * a'))
    (h2 : c + m * ((m - (b + 1)) + m * (m - (a + 1))) <
      c' + m * ((m - (b' + 1)) + m * (m - (a' + 1))))
    (he : c = c') : False := by
  rw [key_lt m a b c a' b' c' hb hc hb' hc'] at h1
  rw [key_lt m _ _ c _ _ c' (by omega) hc (by omega) hc'] at h2
  omega

theorem conf23 (m a b c a' b' c' : ℕ) (ha : a < m) (hb : b < m) (hc : c < m)
    (ha' : a' < m) (hb' : b' < m) (hc' : c' < m)
    (h1 : c + m * (b + m * a) < c' + m * (b' + m * a'))
    (h2 : (m - (c + 1)) + m * ((m - (b + 1)) + m * (m - ((m - (a + 1)) + 1))) <
      (m - (c' + 1)) + m * ((m - (b' + 1)) + m * (m - ((m - (a' + 1)) + 1))))
    (he : a = a') : False := by
  rw [key_lt m a b c a' b' c' hb hc hb' hc'] at h1
  rw [key_lt m _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)] at h2
  omega

/-- Triples in lexicographic order. -/
def E (m : ℕ) : (Fin m × Fin m) × Fin m ≃ Fin (m * m * m) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin m))).trans finProdFinEquiv

def R2 (m : ℕ) : (Fin m × Fin m) × Fin m ≃ (Fin m × Fin m) × Fin m :=
  Equiv.prodCongr (Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin m))) Fin.revPerm

def R3 (m : ℕ) : (Fin m × Fin m) × Fin m ≃ (Fin m × Fin m) × Fin m :=
  Equiv.prodCongr (Equiv.prodCongr Fin.revPerm Fin.revPerm) (Equiv.refl (Fin m))

def P2 (m : ℕ) : Equiv.Perm (Fin (m * m * m)) := (E m).symm.trans ((R2 m).trans (E m))

def P3 (m : ℕ) : Equiv.Perm (Fin (m * m * m)) := (E m).symm.trans ((R3 m).trans (E m))

theorem E_val (m : ℕ) (t : (Fin m × Fin m) × Fin m) :
    ((E m t : Fin (m * m * m)) : ℕ) = t.2 + m * (t.1.2 + m * t.1.1) := rfl

theorem P2_val (m : ℕ) (t : (Fin m × Fin m) × Fin m) :
    ((P2 m (E m t) : Fin (m * m * m)) : ℕ) =
      (m - (t.2 + 1)) + m * (t.1.2 + m * (m - (t.1.1 + 1))) := by
  rw [P2, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, E_val]
  rfl

theorem P3_val (m : ℕ) (t : (Fin m × Fin m) × Fin m) :
    ((P3 m (E m t) : Fin (m * m * m)) : ℕ) =
      t.2 + m * ((m - (t.1.2 + 1)) + m * (m - (t.1.1 + 1))) := by
  rw [P3, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, E_val]
  rfl

theorem P32_val (m : ℕ) (t : (Fin m × Fin m) × Fin m) :
    (((P3 m * (P2 m)⁻¹) (E m t) : Fin (m * m * m)) : ℕ) =
      (m - (t.2 + 1)) + m * ((m - (t.1.2 + 1)) + m * (m - ((m - (t.1.1 + 1)) + 1))) := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, P2, P3]
  simp only [Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.symm_symm]
  rw [E_val]
  rfl

theorem lis_le {n : ℕ} (m : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin n → Fin m)
    (h : ∀ x y, x < y → π x < π y → f x ≠ f y) : lis π ≤ m := by
  unfold lis
  apply Finset.sup_le
  intro S hS
  have hmono : StrictMonoOn π (↑S : Set (Fin n)) := (Finset.mem_filter.mp hS).2
  have hinj : Set.InjOn f (↑S : Set (Fin n)) := by
    intro x hx y hy hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h x y hlt (hmono hx hy hlt) hxy
    · exact h y x hgt (hmono hy hx hgt) hxy.symm
  calc S.card ≤ (Finset.univ : Finset (Fin m)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = m := by simp

theorem lis_P2 (m : ℕ) : lis (P2 m) ≤ m := by
  refine lis_le m (P2 m) (fun x => ((E m).symm x).1.2) ?_
  intro x y hxy hπ
  obtain ⟨t, rfl⟩ := (E m).surjective x
  obtain ⟨t', rfl⟩ := (E m).surjective y
  rw [Fin.lt_def] at hxy hπ
  rw [E_val, E_val] at hxy
  rw [P2_val, P2_val] at hπ
  simp only [Equiv.symm_apply_apply]
  intro heq
  exact conf12 m _ _ _ _ _ _ t.1.1.isLt t.1.2.isLt t.2.isLt t'.1.1.isLt t'.1.2.isLt t'.2.isLt
    hxy hπ (congrArg Fin.val heq)

theorem lis_P3 (m : ℕ) : lis (P3 m) ≤ m := by
  refine lis_le m (P3 m) (fun x => ((E m).symm x).2) ?_
  intro x y hxy hπ
  obtain ⟨t, rfl⟩ := (E m).surjective x
  obtain ⟨t', rfl⟩ := (E m).surjective y
  rw [Fin.lt_def] at hxy hπ
  rw [E_val, E_val] at hxy
  rw [P3_val, P3_val] at hπ
  simp only [Equiv.symm_apply_apply]
  intro heq
  exact conf13 m _ _ _ _ _ _ t.1.1.isLt t.1.2.isLt t.2.isLt t'.1.1.isLt t'.1.2.isLt t'.2.isLt
    hxy hπ (congrArg Fin.val heq)

theorem lis_P32 (m : ℕ) : lis (P3 m * (P2 m)⁻¹) ≤ m := by
  refine lis_le m (P3 m * (P2 m)⁻¹) (fun x => ((E m).symm x).1.1) ?_
  intro x y hxy hπ
  obtain ⟨t, rfl⟩ := (E m).surjective x
  obtain ⟨t', rfl⟩ := (E m).surjective y
  rw [Fin.lt_def] at hxy hπ
  rw [E_val, E_val] at hxy
  rw [P32_val, P32_val] at hπ
  simp only [Equiv.symm_apply_apply]
  intro heq
  exact conf23 m _ _ _ _ _ _ t.1.1.isLt t.1.2.isLt t.2.isLt t'.1.1.isLt t'.1.2.isLt t'.2.isLt
    hxy hπ (congrArg Fin.val heq)

end OMA.B194842

open OMA.S_mo_194842 OMA.B194842 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194842.main) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (9 / c ^ 2)
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have h1 := h (m * m * m) (P2 m) (P3 m)
  have h2 : ((lis (P2 m) + lis (P3 m) + lis (P3 m * (P2 m)⁻¹) : ℕ) : ℝ) ≤ 3 * m := by
    have a1 := lis_P2 m
    have a2 := lis_P3 m
    have a3 := lis_P32 m
    have a4 : lis (P2 m) + lis (P3 m) + lis (P3 m * (P2 m)⁻¹) ≤ 3 * m := by omega
    exact_mod_cast a4
  have hs2 : Real.sqrt ((m * m * m : ℕ) : ℝ) ^ 2 = (m : ℝ) * m * m := by
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have h3 : c * Real.sqrt ((m * m * m : ℕ) : ℝ) ≤ 3 * m := le_trans h1 h2
  have h4 : 9 < (m : ℝ) * c ^ 2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < c ^ 2)).mp hm
  have h5 : (c * Real.sqrt ((m * m * m : ℕ) : ℝ)) ^ 2 ≤ (3 * (m : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  rw [mul_pow, hs2] at h5
  nlinarith [mul_pos (mul_pos hm0 hm0) (sub_pos.mpr h4)]
