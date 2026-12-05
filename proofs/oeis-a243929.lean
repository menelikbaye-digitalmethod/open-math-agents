import OMAStatements.S_oeis_a243929

/-!
# A243929: every rational occurs in exactly one row

One argument for every positive integer factor `d`, with `T x = x + 1` and `S x = -d / x`.
* `R d x`: `x` is produced at some depth.  `0` is produced (`-d = S 1`, then `d` steps `T`), so `S`
  needs no side condition (`S 0 = 0` in `ℚ`).
* `R.b`: `x - 1 = T S T^d S T^2 S T^d S x`, so the produced numbers are closed under `x - 1`.
* `all`: Euclid's algorithm on an arbitrary fraction `a / b` (not necessarily reduced), by strong
  induction on `b`: `a / b = r / b + q` with `0 ≤ r < b`, and `r / b = S (-(d b) / r)`.
* `key`: the row of `x` is the least depth at which `x` is produced.
-/

namespace OMA.S_oeis_a243929

def R (d : ℕ) (x : ℚ) : Prop := ∃ k, x ∈ seen d k

variable {d : ℕ} {x : ℚ}

theorem R.p (h : R d x) : R d (x + 1) := h.elim fun n hn => ⟨n + 1, .inl (.inr ⟨x, hn, rfl⟩)⟩

theorem R.a (h : R d x) (n : ℕ) : R d (x + n) := by
  induction n with
  | zero => simpa using h
  | succ n ih => simpa [add_assoc] using ih.p

theorem m : R d (-(d : ℚ)) := ⟨1, .inr ⟨1, ⟨rfl, one_ne_zero⟩, div_one _⟩⟩

theorem z : R d 0 := by simpa using (m (d := d)).a d

theorem R.s (h : R d x) : R d (-d / x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using z
  · exact h.elim fun n hn => ⟨n + 1, .inr ⟨x, ⟨hn, hx⟩, rfl⟩⟩

theorem R.b (hd : d ≠ 0) (h : R d x) : R d (x - 1) := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  rcases eq_or_ne x 0 with rfl | h0
  · simpa [hd'] using ((z (d := d)).a d).s
  rcases eq_or_ne x 1 with rfl | h1
  · simpa using z
  rcases eq_or_ne x 2 with rfl | h2
  · norm_num; exact ⟨0, rfl⟩
  have h1' := sub_ne_zero.mpr h1
  have h2' := sub_ne_zero.mpr h2
  have e1 : -(d : ℚ) / x + d = d * (x - 1) / x := by field_simp; ring
  have e2 : -(d : ℚ) / (d * (x - 1) / x) + (2 : ℕ) = (x - 2) / (x - 1) := by
    push_cast; field_simp; ring
  convert ((e2 ▸ (e1 ▸ h.s.a d).s.a 2).s.a d).s.p using 1
  field_simp; ring

theorem R.t (hd : d ≠ 0) (h : R d x) (q : ℤ) : R d (x + q) := by
  induction q using Int.induction_on with
  | zero => simpa using h
  | succ n ih => convert ih.p using 1; push_cast; ring
  | pred n ih => convert ih.b hd using 1; push_cast; ring

theorem all (hd : d ≠ 0) (b : ℕ) : ∀ a : ℤ, 0 < b → R d (a / b) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb
    have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg a (by omega : (b : ℤ) ≠ 0))
    have hlt := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < b)
    have e := Int.emod_add_mul_ediv a b
    rw [hr] at hlt e
    have hz : R d ((r : ℚ) / b) := by
      rcases Nat.eq_zero_or_pos r with rfl | h0
      · simpa using z
      · have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
        have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
        convert (ih r (by omega) (-(d * b)) h0).s using 1
        push_cast; field_simp
    convert hz.t hd (a / b) using 1
    rw [show (a : ℚ) = r + b * (a / b : ℤ) by exact_mod_cast e.symm]
    field_simp

theorem key (hd : d ≠ 0) (x : ℚ) : ∃! n, x ∈ row d n := by
  have h := all hd x.den x.num x.den_pos
  rw [Rat.num_div_den] at h
  classical
  exact ⟨Nat.find h, ⟨Nat.find_spec h, fun _ => Nat.find_min' h⟩,
    fun n hn => hn.unique ⟨Nat.find_spec h, fun _ => Nat.find_min' h⟩⟩

end OMA.S_oeis_a243929

theorem OMA.solution : type_of% @OMA.S_oeis_a243929.main :=
  fun x => by exact_mod_cast OMA.S_oeis_a243929.key (d := 3) three_ne_zero x
