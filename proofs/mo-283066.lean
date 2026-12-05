import OMAStatements.S_mo_283066

-- If ab = cd then a = xy, b = zw, c = xz, d = yw. Distinct pairs force y ≠ z and x ≠ w, so with
-- X = max x w, Y = max y z we get u = XY · ZW ≤ XY (X-1)(Y-1) with XY ≤ n. For p = min X Y ≤ √n
-- and q = ⌊n/p⌋ this is at most p(p-1)q(q-1). The value is attained by
-- pq · (p-1)(q-1) = p(q-1) · (p-1)q.

namespace OMA.P_mo_283066

open OMA.S_mo_283066

theorem key' (X Y Z W n : ℕ) (hW : 0 < W) (hWX : W < X) (hZY : Z < Y) (hXY : X * Y ≤ n)
    (hle : X ≤ Y) : X * Y * (Z * W) ≤ largest n := by
  have hX2 : 2 ≤ X := by omega
  have hXs : X ≤ n.sqrt := Nat.le_sqrt.2 (le_trans (Nat.mul_le_mul_left X hle) hXY)
  have hYq : Y ≤ n / X := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; exact hXY)
  have h1 : X * Y * (Z * W) ≤ X * Y * ((Y - 1) * (X - 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have h2 : X * Y * ((Y - 1) * (X - 1)) = X * (X - 1) * (Y * (Y - 1)) := by ring
  have h3 : Y * (Y - 1) ≤ (n / X) * (n / X - 1) := Nat.mul_le_mul hYq (Nat.sub_le_sub_right hYq 1)
  have h4 : score X (n / X) ≤ largest n := by
    unfold largest
    exact Finset.le_sup (f := fun p => score p (n / p)) (Finset.mem_Icc.2 ⟨hX2, hXs⟩)
  calc X * Y * (Z * W) ≤ X * (X - 1) * (Y * (Y - 1)) := h2 ▸ h1
    _ ≤ X * (X - 1) * ((n / X) * (n / X - 1)) := Nat.mul_le_mul_left _ h3
    _ = score X (n / X) := rfl
    _ ≤ largest n := h4

theorem key (X Y Z W n : ℕ) (hW : 0 < W) (hZ : 0 < Z) (hWX : W < X) (hZY : Z < Y)
    (hXY : X * Y ≤ n) : X * Y * (Z * W) ≤ largest n := by
  rcases le_total X Y with h | h
  · exact key' X Y Z W n hW hWX hZY hXY h
  · have := key' Y X W Z n hZ hZY hWX (by rw [Nat.mul_comm]; exact hXY) h
    calc X * Y * (Z * W) = Y * X * (W * Z) := by ring
      _ ≤ largest n := this

theorem upper (n u : ℕ) (h : HasTwoFactorPairs n u) : u ≤ largest n := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, han, hbn, hcn, hdn, hab, hcd, hne1, hne2⟩ := h
  have hdiv : c ∣ a * b := ⟨d, by rw [hab, hcd]⟩
  obtain ⟨x, z, hx, hz, rfl⟩ := Nat.dvd_mul.1 hdiv
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hz
  have hx0 : 0 < x := Nat.pos_of_mul_pos_right ha
  have hy0 : 0 < y := Nat.pos_of_mul_pos_left ha
  have hz0 : 0 < z := Nat.pos_of_mul_pos_right hb
  have hw0 : 0 < w := Nat.pos_of_mul_pos_left hb
  have hd' : d = y * w := by
    have e : x * z * d = x * z * (y * w) := by rw [hcd, ← hab]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hx0 hz0) e
  subst hd'
  have hyz : y ≠ z := by
    rintro rfl
    exact hne1 (by rw [Prod.mk.injEq]; constructor <;> ring)
  have hxw : x ≠ w := by
    rintro rfl
    exact hne2 (by rw [Prod.mk.injEq]; constructor <;> ring)
  rw [← hab]
  rcases lt_or_gt_of_ne hyz with hyz' | hyz' <;> rcases lt_or_gt_of_ne hxw with hxw' | hxw'
  · -- y < z, x < w: X = w, Y = z, product w * z = b
    have := key w z y x n hx0 hy0 hxw' hyz' (by rw [Nat.mul_comm]; exact hbn)
    calc x * y * (z * w) = w * z * (y * x) := by ring
      _ ≤ largest n := this
  · -- y < z, w < x: X = x, Y = z, product x * z = c
    have := key x z y w n hw0 hy0 hxw' hyz' hcn
    calc x * y * (z * w) = x * z * (y * w) := by ring
      _ ≤ largest n := this
  · -- z < y, x < w: X = w, Y = y, product w * y = d
    have := key w y z x n hx0 hz0 hxw' hyz' (by rw [Nat.mul_comm]; exact hdn)
    calc x * y * (z * w) = w * y * (z * x) := by ring
      _ ≤ largest n := this
  · -- z < y, w < x: X = x, Y = y, product x * y = a
    exact key x y z w n hw0 hz0 hxw' hyz' han

theorem attained (n : ℕ) : largest n ∈ insert 0 {u | HasTwoFactorPairs n u} := by
  rcases (Finset.Icc 2 n.sqrt).eq_empty_or_nonempty with he | hne
  · left
    unfold largest
    rw [he, Finset.sup_empty]
    rfl
  · right
    obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun p => score p (n / p))
    obtain ⟨hp2, hps⟩ := Finset.mem_Icc.1 hp
    have hpp : p * p ≤ n := Nat.le_sqrt.1 hps
    have hpq : p ≤ n / p := (Nat.le_div_iff_mul_le (by omega)).2 hpp
    have hqn : p * (n / p) ≤ n := Nat.mul_div_le n p
    show HasTwoFactorPairs n (largest n)
    unfold largest
    rw [hsup]
    obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by omega⟩
    generalize hq : n / (P + 1) = q at hpq hqn
    obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by omega⟩
    have hP : 1 ≤ P := by omega
    have hQ : 1 ≤ Q := by omega
    refine ⟨(P + 1) * (Q + 1), P * Q, (P + 1) * Q, P * (Q + 1), by positivity,
      Nat.mul_pos (by omega) (by omega), Nat.mul_pos (by omega) (by omega),
      Nat.mul_pos (by omega) (by omega), hqn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · simp [score]; ring
    · simp [score]; ring
    · intro h
      rw [Prod.mk.injEq] at h
      nlinarith [h.1]
    · intro h
      rw [Prod.mk.injEq] at h
      nlinarith [h.1]

end OMA.P_mo_283066

open OMA.P_mo_283066 in
theorem OMA.solution : type_of% @OMA.S_mo_283066.main := by
  intro n
  exact ⟨attained n, by
    rintro u (rfl | hu)
    · exact Nat.zero_le _
    · exact upper n u hu⟩
