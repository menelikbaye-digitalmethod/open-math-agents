import OMAStatements.S_oeis_a286885

/-!
# A modulo 27 sieve for representations of 6n + 1 by x² + 3y² + 54z²

Source: https://oeis.org/A286885
Credit: @William7743

Remove square factors from 6n + 1 and write t for its squarefree part.
The first input is the Gauss–Legendre three-square theorem restricted to 2t.

A triple of squared norm 2t yields the desired representation if a signed sum
of its coordinates is divisible by 9. A reflection across the plane
perpendicular to (1,1,1) also works when 27 divides a+b−5c, after signs and
permutations. Normalize each residue modulo 27 up to sign into [0,13] and
sort the three residues. The kernel checks the complementary list of 54
triples among the 225 compatible with squared norm 2 modulo 3. The remaining
global input asks for another representation of the same norm outside that list.
-/

namespace OMA.R_oeis_a286885_R2

private theorem squarefree_reduction
    (solve : ∀ t : ℕ, Squarefree t → t % 6 = 1 →
      ∃ x y z : ℕ, x^2 + 3*y^2 + 54*z^2 = t)
    (n : ℕ) : ∃ x y z : ℕ, x^2 + 3*y^2 + 54*z^2 = 6*n+1 := by
  obtain ⟨t, b, hfactor, ht⟩ := Nat.sq_mul_squarefree (6*n+1)
  have hmod : (b^2 * t) % 6 = 1 := by
    rw [hfactor]
    omega
  have htmod : t % 6 = 1 := by
    rw [pow_two, Nat.mul_mod (b*b) t 6, Nat.mul_mod b b 6] at hmod
    generalize hb : b % 6 = r at hmod
    generalize hs : t % 6 = s at hmod ⊢
    have hr : r < 6 := hb ▸ Nat.mod_lt _ (by decide)
    have hslt : s < 6 := hs ▸ Nat.mod_lt _ (by decide)
    interval_cases r <;> interval_cases s <;> norm_num at *
  obtain ⟨x, y, z, h⟩ := solve t ht htmod
  refine ⟨b*x, b*y, b*z, ?_⟩
  calc
    (b*x)^2 + 3*(b*y)^2 + 54*(b*z)^2 =
        b^2 * (x^2 + 3*y^2 + 54*z^2) := by ring
    _ = 6*n+1 := by rw [h, hfactor]

private theorem three_to_diag (m : ℤ) (a b c : ℤ)
    (hn : a ^ 2 + b ^ 2 + c ^ 2 = 2 * m)
    (ha : Odd a) (hb : Odd b) (hc : Even c) (h9 : 9 ∣ a - b - c) :
    ∃ x y z : ℤ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = m := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  obtain ⟨w, hw⟩ := hc
  obtain ⟨k, hk⟩ := h9
  let x := (a + b) / 2
  let y := (a - b + 2 * c) / 6
  let z := (a - b - c) / 18
  have hx : a + b = 2 * x := by dsimp [x]; omega
  have hy : a - b + 2 * c = 6 * y := by dsimp [y]; omega
  have hz : a - b - c = 18 * z := by dsimp [z]; omega
  have hA : a = x + y + 6 * z := by omega
  have hB : b = x - y - 6 * z := by omega
  have hC : c = 2 * y - 6 * z := by omega
  rw [hA, hB, hC] at hn
  refine ⟨x, y, z, ?_⟩
  have he : 2 * (x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2) = 2 * m := by
    linear_combination hn
  omega

private theorem square_mod_four (a : ℤ) : a ^ 2 % 4 = a % 2 := by
  have ha : 0 ≤ a % 4 := Int.emod_nonneg _ (by decide)
  have hb : a % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  rw [pow_two, Int.mul_emod]
  interval_cases h : a % 4 <;> norm_num <;> omega

private theorem orient_triple {m a b c : ℤ}
    (hm : m % 2 = 1) (h : a ^ 2 + b ^ 2 + c ^ 2 = 2 * m) (h9 : 9 ∣ a + b + c) :
    ∃ x y z : ℤ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = m := by
  have habc : (a % 2 + b % 2 + c % 2) % 4 = 2 := by
    have hh := congrArg (fun n : ℤ => n % 4) h
    rw [Int.add_emod (a ^ 2 + b ^ 2), Int.add_emod (a ^ 2)] at hh
    rw [square_mod_four a, square_mod_four b, square_mod_four c] at hh
    omega
  have hparity : (a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 1) ∨
      (a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 1) ∨
      (a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 0) := by omega
  obtain ⟨k, hk⟩ := h9
  rcases hparity with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · apply three_to_diag m b (-c) (-a)
    · linear_combination h
    · exact ⟨b / 2, by omega⟩
    · exact ⟨(-c) / 2, by omega⟩
    · exact ⟨(-a) / 2, by omega⟩
    · exact ⟨k, by omega⟩
  · apply three_to_diag m a (-c) (-b)
    · linear_combination h
    · exact ⟨a / 2, by omega⟩
    · exact ⟨(-c) / 2, by omega⟩
    · exact ⟨(-b) / 2, by omega⟩
    · exact ⟨k, by omega⟩
  · apply three_to_diag m a (-b) (-c)
    · linear_combination h
    · exact ⟨a / 2, by omega⟩
    · exact ⟨(-b) / 2, by omega⟩
    · exact ⟨(-c) / 2, by omega⟩
    · exact ⟨k, by omega⟩

private theorem sorted_residues (a b c : ℤ) :
    ∃ u v w : ℤ, u^2+v^2+w^2 = a^2+b^2+c^2 ∧
      u%27 ≤ v%27 ∧ v%27 ≤ w%27 ∧ w%27 ≤ 13 := by
  have normalize (z : ℤ) : ∃ t : ℤ, t ^ 2 = z ^ 2 ∧ t % 27 ≤ 13 := by
    by_cases hz : z % 27 ≤ 13
    · exact ⟨z, rfl, hz⟩
    · refine ⟨-z, by ring, ?_⟩
      omega
  obtain ⟨x, hx, hx_bound⟩ := normalize a
  obtain ⟨y, hy, hy_bound⟩ := normalize b
  obtain ⟨z, hz, hz_bound⟩ := normalize c
  rcases le_total (x % 27) (y % 27) with hxy | hyx
  · rcases le_total (y % 27) (z % 27) with hyz | hzy
    · exact ⟨x, y, z, by rw [hx, hy, hz], hxy, hyz, hz_bound⟩
    · rcases le_total (x % 27) (z % 27) with hxz | hzx
      · exact ⟨x, z, y, by rw [hx, hy, hz]; ring, hxz, hzy, hy_bound⟩
      · exact ⟨z, x, y, by rw [hx, hy, hz]; ring, hzx, hxy, hy_bound⟩
  · rcases le_total (x % 27) (z % 27) with hxz | hzx
    · exact ⟨y, x, z, by rw [hx, hy, hz]; ring, hyx, hxz, hz_bound⟩
    · rcases le_total (y % 27) (z % 27) with hyz | hzy
      · exact ⟨y, z, x, by rw [hx, hy, hz]; ring, hyz, hzx, hx_bound⟩
      · exact ⟨z, y, x, by rw [hx, hy, hz]; ring, hzy, hyx, hx_bound⟩

/-- Reflect (a,b,c) in the plane perpendicular to (1,1,1), then negate the last coordinate. -/
private theorem reflect_three {a b c m : ℤ}
    (hn : a^2 + b^2 + c^2 = 2*m) (hit : 27 ∣ a+b-5*c) :
    ∃ x y z : ℤ, x^2 + y^2 + z^2 = 2*m ∧ 9 ∣ x+y+z := by
  obtain ⟨k,hk⟩ := hit
  let d := (a+b+c)/3
  have hd : 3*d = a+b+c := by dsimp [d]; omega
  refine ⟨a-2*d,b-2*d,-(c-2*d),?_,k,?_⟩
  · nlinarith [show d*(3*d-(a+b+c)) = 0 by rw [hd]; ring]
  · omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem filter_shell (a b c t : ℤ) (hn : a^2+b^2+c^2 = 2*t)
    (ht : t % 3 = 1) (hab : a%27 ≤ b%27) (hbc : b%27 ≤ c%27) (hc : c%27 ≤ 13) :
    let rems : List (ℤ × ℤ × ℤ) := [(0,1,2), (0,1,4), (0,1,7), (0,1,13), (0,2,4), (0,2,8),
      (0,2,13), (0,4,8), (0,4,11), (0,5,7), (0,5,8), (0,5,10),
      (0,5,11), (0,7,10), (0,7,13), (0,8,11), (0,10,11), (0,10,13),
      (1,1,3), (1,1,12), (1,5,9), (1,6,8), (1,6,10), (1,9,11),
      (2,2,3), (2,2,6), (2,5,9), (2,7,12), (2,9,10), (2,11,12),
      (3,4,5), (3,4,13), (3,5,13), (3,7,7), (3,8,8), (3,10,10),
      (3,11,11), (4,4,6), (4,4,12), (4,7,9), (4,9,10), (5,5,6),
      (5,5,12), (6,7,7), (6,8,10), (6,11,11), (6,13,13), (7,8,9),
      (7,11,12), (8,8,12), (8,9,13), (9,11,13), (10,10,12), (12,13,13)]
    (∃ u v w : ℤ, u^2+v^2+w^2 = 2*t ∧ 9 ∣ u+v+w) ∨ (a%27,b%27,c%27) ∈ rems := by
  intro rems
  let good (x y z : ℤ) : Prop := ∃ sb sc : Bool,
    let v := if sb then -y else y
    let w := if sc then -z else z
    9 ∣ x+v+w ∨ 27 ∣ x+v-5*w ∨ 27 ∣ x+w-5*v ∨ 27 ∣ v+w-5*x
  have table : ∀ i j k : Fin 14, i ≤ j → j ≤ k →
      ((i.val : ℤ)^2 + (j.val : ℤ)^2 + (k.val : ℤ)^2) % 3 = 2 →
      (good i.val j.val k.val ↔ ((i.val : ℤ),(j.val : ℤ),(k.val : ℤ)) ∉ rems) := by
    unfold good rems
    decide +kernel
  have coord (x : ℤ) : x % 27 ≡ x [ZMOD 3] := by unfold Int.ModEq; omega
  have hs := (((coord a).pow 2).add ((coord b).pow 2)).add ((coord c).pow 2)
  change _ % 3 = _ % 3 at hs
  rw [hn] at hs
  let ix (x : ℤ) (h : x%27 ≤ 13) : Fin 14 := ⟨(x%27).toNat, by omega⟩
  have cast_ix (x : ℤ) (h : x%27 ≤ 13) : ((ix x h).val : ℤ) = x%27 := by dsimp [ix]; omega
  have res := table (ix a (by omega)) (ix b (by omega)) (ix c hc)
    (by change (a%27).toNat ≤ (b%27).toNat; omega)
    (by change (b%27).toNat ≤ (c%27).toNat; omega)
  simp only [cast_ix] at res
  by_cases miss : (a%27,b%27,c%27) ∈ rems
  · exact Or.inr miss
  · left
    obtain ⟨s,r,h⟩ := (res (by omega)).2 miss
    let v := if s then -b else b
    let w := if r then -c else c
    have hv : v^2 = b^2 := by cases s <;> simp [v]
    have hw : w^2 = c^2 := by cases r <;> simp [w]
    have norm : a^2+v^2+w^2 = 2*t := by rwa [hv,hw]
    have hits : 9 ∣ a+v+w ∨ 27 ∣ a+v-5*w ∨ 27 ∣ a+w-5*v ∨ 27 ∣ v+w-5*a := by
      cases s <;> cases r <;> simp [v,w] at h ⊢ <;> omega
    rcases hits with h | h | h | h
    · exact ⟨a,v,w,norm,h⟩
    · exact reflect_three norm h
    · exact reflect_three (by linarith [norm] : a^2+w^2+v^2 = 2*t) h
    · exact reflect_three (by linarith [norm] : v^2+w^2+a^2 = 2*t) h

/-- The needed slice of the Gauss–Legendre three-square theorem. -/
def H1 : Prop := ∀ t : ℕ, Squarefree t → t % 6 = 1 →
    ∃ a b c : ℤ, a^2+b^2+c^2 = 2*(t : ℤ)

/-- An occupied squarefree shell cannot be supported solely on the exceptional residues. -/
def H2 : Prop :=
  let bad : List (ℤ × ℤ × ℤ) := [(0,1,2), (0,1,4), (0,1,7), (0,1,13), (0,2,4), (0,2,8),
      (0,2,13), (0,4,8), (0,4,11), (0,5,7), (0,5,8), (0,5,10),
      (0,5,11), (0,7,10), (0,7,13), (0,8,11), (0,10,11), (0,10,13),
      (1,1,3), (1,1,12), (1,5,9), (1,6,8), (1,6,10), (1,9,11),
      (2,2,3), (2,2,6), (2,5,9), (2,7,12), (2,9,10), (2,11,12),
      (3,4,5), (3,4,13), (3,5,13), (3,7,7), (3,8,8), (3,10,10),
      (3,11,11), (4,4,6), (4,4,12), (4,7,9), (4,9,10), (5,5,6),
      (5,5,12), (6,7,7), (6,8,10), (6,11,11), (6,13,13), (7,8,9),
      (7,11,12), (8,8,12), (8,9,13), (9,11,13), (10,10,12), (12,13,13)]
  ∀ t : ℕ, Squarefree t → t % 6 = 1 →
    ∀ a b c : ℤ, a^2+b^2+c^2 = 2*(t : ℤ) → (a%27,b%27,c%27) ∈ bad →
    ∃ u v w : ℤ, u^2+v^2+w^2 = 2*(t : ℤ) ∧
      u%27 ≤ v%27 ∧ v%27 ≤ w%27 ∧ w%27 ≤ 13 ∧ (u%27,v%27,w%27) ∉ bad

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a286885.main := by
  intro spheres escape n
  apply squarefree_reduction _ n
  intro t sq ht
  obtain ⟨a,b,c,hn⟩ := spheres t sq ht
  obtain ⟨u,v,w,eq,hu,hv,hw⟩ := sorted_residues a b c
  have t3 : (t : ℤ) % 3 = 1 := by omega
  have t2 : (t : ℤ) % 2 = 1 := by omega
  have integral : ∃ x y z : ℤ, x^2+3*y^2+54*z^2 = t := by
    rcases filter_shell u v w t (eq.trans hn) t3 hu hv hw with hit | bad
    · obtain ⟨i,j,k,h,h9⟩ := hit
      exact orient_triple t2 h h9
    · obtain ⟨i,j,k,h,hi,hj,hk,out⟩ := escape t sq ht u v w (eq.trans hn) bad
      obtain ⟨i',j',k',h',h9⟩ := (filter_shell i j k t h t3 hi hj hk).resolve_right out
      exact orient_triple t2 h' h9
  obtain ⟨x,y,z,h⟩ := integral
  exact ⟨x.natAbs,y.natAbs,z.natAbs,by
    exact_mod_cast (show (x.natAbs : ℤ)^2 + 3*(y.natAbs : ℤ)^2 + 54*(z.natAbs : ℤ)^2 = t by
      simpa only [Int.natCast_natAbs, sq_abs] using h)⟩

/-- The general three-square characterization, in the form formalized at
https://github.com/jtraverso/three-squares-gauss-legendre, supplies H1. -/
theorem square_shells_of_three_squares (legendre : ∀ m : ℕ,
    (∃ x y z : ℕ, x^2+y^2+z^2 = m) ↔ ¬ ∃ a b : ℕ, m = 4^a*(8*b+7)) : H1 := by
  intro t _ ht
  have good : ¬ ∃ a b : ℕ, 2*t = 4^a*(8*b+7) := by
    rintro ⟨a,b,h⟩
    cases a with
    | zero => simp only [pow_zero, one_mul] at h; omega
    | succ a =>
      rw [pow_succ, mul_right_comm (4^a) 4, Nat.mul_comm _ 4] at h
      omega
  obtain ⟨x,y,z,h⟩ := (legendre _).2 good
  exact ⟨x,y,z,by exact_mod_cast h⟩

end OMA.R_oeis_a286885_R2
