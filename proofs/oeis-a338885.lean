import OMAStatements.S_oeis_a338885

/-!
# A diagonal lattice rectangle of width 655

The rectangle has height 104, as also recorded in pull request #55450. To bound the value in A228286, fix the
positive integer `y`. Among positive `x,z` with `x*y+z=655`, the
quantity `x+y*z` is minimized at `x=654/y`. Thus the finite certificate
uses one arithmetic inequality per possible `y`.
-/

namespace OMA.A338885

open S_oeis_a338885

private theorem small_height : (104 : ℕ) ∈ row 655 := by
  change Touches 655 104
  let p : ℤ × ℤ := (0, 42)
  let u : ℤ × ℤ := (4, -42)
  let v : ℤ × ℤ := (651, 62)
  refine ⟨p, u, v, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simp only [verts, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  · exact ⟨p, by simp [verts], by decide⟩
  · exact ⟨p + u + v, by simp [verts], by decide⟩
  · exact ⟨p + u, by simp [verts], by decide⟩
  · exact ⟨p + v, by simp [verts], by decide⟩

private theorem finite_floor_bound :
    ∀ y : Fin 105, 0 < y.val →
      104 < 654 / y.val + y.val * (655 - (654 / y.val) * y.val) := by
  decide

private theorem cost_bound {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hm : x * y + z = 655) : 104 < x + y * z := by
  by_contra! hsmall
  have hyle : y ≤ 104 := by
    have hz' : 1 ≤ z := hz
    have hyz : y ≤ y * z := by simpa using Nat.mul_le_mul_left y hz'
    omega
  let u := 654 / y
  let v := 655 - u * y
  have hxu : x ≤ u := (Nat.le_div_iff_mul_le hy).2 (by omega)
  have huv : u * y + v = 655 := by
    apply Nat.add_sub_of_le
    exact (Nat.div_mul_le_self _ _).trans (by decide)
  let d := u - x
  have hux : x + d = u := Nat.add_sub_of_le hxu
  have hprod : x * y + d * y = u * y := by rw [← Nat.add_mul, hux]
  have hshift : v + d * y = z := by omega
  have hy' : 1 ≤ y := hy
  have hd₁ : d ≤ d * y := by simpa using Nat.mul_le_mul_left d hy'
  have hd₂ : d * y ≤ y * (d * y) := by simpa using Nat.mul_le_mul_right (d * y) hy'
  have hfloor : 104 < u + y * v :=
    finite_floor_bound ⟨y, Nat.lt_succ_of_le hyle⟩ hy
  have hminimal : u + y * v ≤ x + y * z := by
    rw [← hshift, Nat.mul_add, ← hux]
    omega
  exact (not_lt_of_ge hsmall) (hfloor.trans_le hminimal)

theorem disproof : ¬ (type_of% @S_oeis_a338885.main) := by
  intro h
  have hle := (h 655 (by decide)).1.2 small_height
  have hn : (sums 655).Nonempty :=
    ⟨655, 1, 1, 654, by decide, by decide, by decide, by decide, by decide⟩
  have hgt : 105 ≤ b 655 := by
    apply le_csInf hn
    rintro m ⟨x,y,z,hx,hy,hz,hm,rfl⟩
    exact cost_bound hx hy hz hm
  omega

end OMA.A338885

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a338885.main) := OMA.A338885.disproof
