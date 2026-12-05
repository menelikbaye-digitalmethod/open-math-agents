import OMAStatements.S_oeis_a014766

/-!
For a deck of size (3^{m+1}), the shuffle moves the least significant ternary digit
to the front. The other generators permute the leading digit. These operations
preserve the relation that two positions differ in every digit.

For a deck of size (12m), the three generators have positive sign. The shuffle
sign comes from counting the inversions of the rectangular transpose.
-/
namespace OMA.A014766

open OMA.S_oeis_a014766
open Equiv Equiv.Perm
open scoped BigOperators

private theorem thirds_val (n) (b : Fin 3) (c : Fin n) :
    (thirds n (b, c)).val = c.val + n * b.val := rfl

private theorem triples_val (n) (c : Fin n) (b : Fin 3) :
    (triples n (c, b)).val = b.val + 3 * c.val := rfl

private theorem s_triples (n) (c : Fin n) (b : Fin 3) :
    s n (triples n (c, b)) = thirds n (b, c) := by simp [s]

private theorem change_third (n) (f : Perm (Fin 3)) (b : Fin 3) (c : Fin n) :
    (thirds n).permCongr (prodCongr f (Equiv.refl (Fin n))) (thirds n (b, c)) =
      thirds n (f b, c) := by simp

/-- The two positions differ in each of their first `m` ternary digits, starting at the units digit. -/
private def allDiff : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | m+1, x, y => x % 3 ≠ y % 3 ∧ allDiff m (x / 3) (y / 3)

private theorem allDiff_low (m x y b d : ℕ) (hb : b < 3) (hd : d < 3) :
    allDiff (m+1) (b + 3*x) (d + 3*y) ↔ b ≠ d ∧ allDiff m x y := by
  rw [allDiff]
  have hx : (b + 3*x) / 3 = x := by omega
  have hy : (d + 3*y) / 3 = y := by omega
  have hbx : (b + 3*x) % 3 = b := by omega
  have hdy : (d + 3*y) % 3 = d := by omega
  rw [hx, hy, hbx, hdy]

private theorem allDiff_high (m x y b d : ℕ) (hx : x < 3^m) (hy : y < 3^m)
    (hb : b < 3) (hd : d < 3) :
    allDiff (m+1) (x + 3^m*b) (y + 3^m*d) ↔ b ≠ d ∧ allDiff m x y := by
  induction m generalizing x y with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    have hy0 : y = 0 := by simpa using hy
    subst x
    subst y
    simpa using allDiff_low 0 0 0 b d hb hd
  | succ m ih =>
    have hxp : x / 3 < 3^m := by
      rw [pow_succ] at hx
      omega
    have hyp : y / 3 < 3^m := by
      rw [pow_succ] at hy
      omega
    have split (a e : ℕ) :
        a + 3^(m+1)*e = a % 3 + 3*(a/3 + 3^m*e) := by
      rw [pow_succ]
      have h := Nat.mod_add_div a 3
      conv_lhs => rw [← h]
      ring
    rw [split x b, split y d, allDiff_low _ _ _ _ _ (by omega) (by omega),
      ih _ _ hxp hyp]
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    tauto

private def preserves {α : Type*} (r : α → α → Prop) : Subgroup (Perm α) where
  carrier := {f | ∀ x y, r (f x) (f y) ↔ r x y}
  one_mem' := by intro x y; rfl
  mul_mem' := by
    intro f g hf hg x y
    exact (hf (g x) (g y)).trans (hg x y)
  inv_mem' := by
    intro f hf x y
    simpa using (hf (f⁻¹ x) (f⁻¹ y)).symm

private theorem power_proper (m : ℕ) (hm : 1 ≤ m) : shuffleGroup (3^m) ≠ ⊤ := by
  let n := 3^m
  let r (x y : Fin (3*n)) := allDiff (m+1) x.val y.val
  have hthird (f : Perm (Fin 3)) :
      (thirds n).permCongr (prodCongr f (Equiv.refl (Fin n))) ∈ preserves r := by
    change ∀ x y, r _ _ ↔ r x y
    intro x y
    obtain ⟨⟨b, c⟩, rfl⟩ := (thirds n).surjective x
    obtain ⟨⟨d, e⟩, rfl⟩ := (thirds n).surjective y
    simp only [change_third, r, thirds_val]
    rw [allDiff_high _ _ _ _ _ c.isLt e.isLt (f b).isLt (f d).isLt,
      allDiff_high _ _ _ _ _ c.isLt e.isLt b.isLt d.isLt]
    simp only [ne_eq, Fin.val_inj, Equiv.apply_eq_iff_eq]
  have hshuffle : s n ∈ preserves r := by
    change ∀ x y, r (s n x) (s n y) ↔ r x y
    intro x y
    obtain ⟨⟨c, b⟩, rfl⟩ := (triples n).surjective x
    obtain ⟨⟨e, d⟩, rfl⟩ := (triples n).surjective y
    simp only [s_triples, r, thirds_val, triples_val]
    rw [allDiff_high _ _ _ _ _ c.isLt e.isLt b.isLt d.isLt,
      allDiff_low _ _ _ _ _ b.isLt d.isLt]
  have hsub : shuffleGroup n ≤ preserves r := by
    apply (Subgroup.closure_le _).mpr
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact hthird _
    · exact hthird _
    · exact hshuffle
  have hn : 3 ≤ n := by
    exact Nat.le_pow (by omega)
  let a : Fin (3*n) := ⟨0, by omega⟩
  let b : Fin (3*n) := ⟨1, by omega⟩
  let c : Fin (3*n) := ⟨3*n-1, by omega⟩
  have hmax (j : ℕ) : allDiff j 0 (3^j-1) := by
    induction j with
    | zero => trivial
    | succ j ih =>
      have hp : 0 < 3^j := by positivity
      have he : 3^(j+1)-1 = 2+3*(3^j-1) := by rw [pow_succ]; omega
      rw [he]
      exact (allDiff_low j 0 _ 0 2 (by decide) (by decide)).2 ⟨by decide, ih⟩
  have hac : r a c := by simpa [r, a, c, n, pow_succ, Nat.mul_comm] using hmax (m+1)
  have hab : ¬ r a b := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j+1 := ⟨m-1, by omega⟩
    simp [r, a, b, allDiff]
  intro ht
  have hmem : swap b c ∈ shuffleGroup n := by rw [ht]; trivial
  have h := hsub hmem a b
  rw [swap_apply_of_ne_of_ne (show a ≠ b by intro h; have := congrArg Fin.val h; change 0 = 1 at this; omega)
    (show a ≠ c by intro h; have := congrArg Fin.val h; change 0 = 3*n-1 at this; omega),
    swap_apply_left] at h
  exact hab (h.mp hac)


private theorem block_lt {n u v a b : ℕ} (hu : u < n) (hv : v < n) :
    u + n*a < v + n*b ↔ a < b ∨ a = b ∧ u < v := by
  have step {a b : ℕ} (h : a < b) (w : ℕ) (hw : w < n) (z : ℕ) :
      w + n*a < z + n*b := by
    have hmul := Nat.mul_le_mul_left n (show a+1 ≤ b by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, step h u hu v]
  · simp
  · have hh := step h v hv u
    omega

-- Reading by triples orders positions by row first. Reading by thirds orders by column first.
private theorem inversion_iff (n : ℕ) (x y : Fin n × Fin 3) :
    (triples n x < triples n y ∧ s n (triples n y) < s n (triples n x)) ↔
      x.1 < y.1 ∧ y.2 < x.2 := by
  obtain ⟨c, b⟩ := x
  obtain ⟨e, d⟩ := y
  simp only [s_triples, Fin.lt_def, triples_val, thirds_val]
  rw [block_lt b.isLt d.isLt, block_lt e.isLt c.isLt]
  omega

private theorem shuffle_sign (n : ℕ) :
    sign (s n) = (-1) ^ (n * (n-1) / 2) := by
  classical
  have inner (y : Fin n × Fin 3) :
      (∏ i ∈ Finset.Iio (triples n y), (if s n i < s n (triples n y) then 1 else -1 : ℤˣ)) =
        (-1) ^ (y.1.val * (2-y.2.val)) := by
    let t := (Finset.Iio y.1).product (Finset.Ioi y.2)
    let u := (Finset.Iio (triples n y)).filter
      (fun i => s n (triples n y) < s n i)
    have hmem (x : Fin n × Fin 3) : triples n x ∈ u ↔ x ∈ t := by
      simpa [u, t] using inversion_iff n x y
    calc
      _ = ∏ i ∈ u, (-1 : ℤˣ) := by
        rw [Finset.prod_filter]
        apply Finset.prod_congr rfl
        intro i hi
        have hn : s n i ≠ s n (triples n y) :=
          fun h => (Finset.mem_Iio.mp hi).ne ((s n).injective h)
        rcases lt_or_gt_of_ne hn with h | h <;> simp [h, h.not_gt]
      _ = ∏ _x ∈ t, (-1 : ℤˣ) := by
        symm
        apply Finset.prod_bij (fun x _ => triples n x)
        · intro x hx
          exact (hmem x).2 hx
        · intro a _ b _ h
          exact (triples n).injective h
        · intro i hi
          obtain ⟨x, rfl⟩ := (triples n).surjective i
          exact ⟨x, (hmem x).1 hi, rfl⟩
        · intros
          rfl
      _ = _ := by simp [t, Finset.prod_const, Fin.card_Iio, Fin.card_Ioi]
  rw [sign_eq_prod_prod_Iio]
  calc
    _ = ∏ y : Fin n × Fin 3, (-1 : ℤˣ) ^ (y.1.val * (2-y.2.val)) :=
      (Fintype.prod_equiv (triples n) _ _ (fun y => (inner y).symm)).symm
    _ = ∏ c : Fin n, (-1 : ℤˣ) ^ c.val := by
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro c _
      rw [Fin.prod_univ_three]
      change (-1 : ℤˣ) ^ (c.val * 2) * (-1) ^ (c.val * 1) *
        (-1) ^ (c.val * 0) = _
      rw [(show Even (c.val * 2) from ⟨c.val, by omega⟩).neg_one_pow]
      simp
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n), Finset.sum_range_id]

private theorem third_sign (n : ℕ) (f : Perm (Fin 3)) :
    sign ((thirds n).permCongr (prodCongr f (Equiv.refl (Fin n)))) = sign f ^ n := by
  rw [sign_permCongr]
  have he : prodCongr f (Equiv.refl (Fin n)) = prodCongrLeft (fun _ : Fin n => f) := by
    ext x : 1
    obtain ⟨b, c⟩ := x
    rfl
  rw [he, sign_prodCongrLeft]
  simp

private theorem multiple_proper (m : ℕ) (hm : 1 ≤ m) : shuffleGroup (4*m) ≠ ⊤ := by
  let n := 4*m
  have hn : Even n := ⟨2*m, by dsimp [n]; omega⟩
  have hsub : shuffleGroup n ≤ (sign : Perm (Fin (3*n)) →* ℤˣ).ker := by
    apply (Subgroup.closure_le _).mpr
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    change sign f = 1
    rcases hf with rfl | rfl | rfl
    · rw [p, third_sign, sign_swap (by decide : (0 : Fin 3) ≠ 2)]
      exact hn.neg_one_pow
    · rw [q, third_sign, sign_finRotate]
      simp
    · rw [shuffle_sign]
      apply Even.neg_one_pow
      refine ⟨m*(n-1), ?_⟩
      have he : n * (n-1) = 4 * (m*(n-1)) := by dsimp [n]; ring
      rw [he]
      omega
  let a : Fin (3*n) := ⟨0, by dsimp [n]; omega⟩
  let b : Fin (3*n) := ⟨1, by dsimp [n]; omega⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    change 0 = 1 at this
    omega
  intro ht
  have hh : swap a b ∈ shuffleGroup n := by rw [ht]; trivial
  have hs : sign (swap a b) = 1 := hsub hh
  rw [sign_swap hab] at hs
  exact (by decide : (-1 : ℤˣ) ≠ 1) hs

end OMA.A014766

theorem OMA.solution : type_of% @OMA.S_oeis_a014766.main := by
  intro k _ hk
  obtain ⟨m, hm, rfl | rfl⟩ := hk
  · exact ⟨3^m, by rw [pow_succ, Nat.mul_comm], OMA.A014766.power_proper m hm⟩
  · exact ⟨4*m, by omega, OMA.A014766.multiple_proper m hm⟩
