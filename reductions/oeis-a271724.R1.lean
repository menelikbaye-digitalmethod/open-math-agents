import OMAStatements.S_oeis_a271724

-- Reduction oeis-a271724.R1 of A271724: Number of ordered ways to write n as w^2 + x^2 + y^2 + z^2 with w*(x+2*y+3*z) a square, where w,x,y,z are nonnegative integers wit
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a271724_R1

open OMA.S_oeis_a271724

/-- The primitive three-square theorem, restricted to the residues needed here. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → ¬ 4 ∣ n → n % 8 ≠ 7 →
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n ∧ x.gcd (y.gcd z) = 1

/-- On the remaining residue class, seek two distinct integral points on the
binary norm slices V² + 14U² = 70(n-w²) - 5L², with V = 14z-3L.
The seven allowed w give explicit square classes for L. The last four conditions
select integral coordinates with x positive and y nonnegative. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 8 = 7 → n ∉ ({7, 15, 23, 47, 71, 151} : Finset ℕ) →
    let C : (ℕ × ℕ × ℕ × ℤ) → Prop := fun (w, L, z, u) =>
      (w ∈ ({1, 2, 3, 5, 6, 7, 9} : Finset ℕ) ∧
        ∃ r : ℕ, L = (if w = 9 then 1 else w) * r ^ 2) ∧
      (14*(z : ℤ)-3*(L : ℤ))^2 + 14*u^2 + 5*(L : ℤ)^2 + 70*(w : ℤ)^2 = 70*(n : ℤ) ∧
      0 < (L : ℤ)-3*(z : ℤ)+2*u ∧ 0 ≤ 2*((L : ℤ)-3*(z : ℤ))-u ∧
      (5 : ℤ) ∣ (L : ℤ)-3*(z : ℤ)+2*u ∧ (5 : ℤ) ∣ 2*((L : ℤ)-3*(z : ℤ))-u
    ∃ v v', C v ∧ C v' ∧ v ≠ v'

lemma finite_representations (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  have h := Set.finite_Iic n
  apply (h.prod (h.prod (h.prod h))).subset
  rintro ⟨w, x, y, z⟩ ⟨_, _, hn⟩
  change w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = n at hn
  change w ≤ n ∧ x ≤ n ∧ y ≤ n ∧ z ≤ n
  have hw := Nat.le_self_pow (by decide : 2 ≠ 0) w
  have hx := Nat.le_self_pow (by decide : 2 ≠ 0) x
  have hy := Nat.le_self_pow (by decide : 2 ≠ 0) y
  have hz := Nat.le_self_pow (by decide : 2 ≠ 0) z
  exact ⟨by omega, by omega, by omega, by omega⟩

lemma a_pos_of_rep {n w x y z : ℕ} (h : P n w x y z) : 0 < a n :=
  (Set.ncard_pos (finite_representations n)).mpr ⟨⟨w, x, y, z⟩, h⟩

lemma two_le_a_of_reps {n : ℕ} {s t : ℕ × ℕ × ℕ × ℕ}
    (hs : P n s.1 s.2.1 s.2.2.1 s.2.2.2) (ht : P n t.1 t.2.1 t.2.2.1 t.2.2.2)
    (hne : s ≠ t) : 2 ≤ a n :=
  (Set.one_lt_ncard_iff (finite_representations n)).mpr ⟨s, t, hs, ht, hne⟩

lemma scale_rep {n w x y z d : ℕ} (hd : 0 < d) (h : P n w x y z) :
    P (d ^ 2 * n) (d*w) (d*x) (d*y) (d*z) := by
  obtain ⟨hx, ⟨c,hc⟩, hn⟩ := h
  refine ⟨Nat.mul_pos hd hx, ⟨d*c, ?_⟩, ?_⟩
  · calc
      d * w * (d * x + 2 * (d * y) + 3 * (d * z)) =
        d ^ 2 * (w * (x + 2*y + 3*z)) := by ring
      _ = d*c * (d*c) := by rw [hc]; ring
  · rw [← hn]
    ring

lemma scale_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (fun t : ℕ × ℕ × ℕ × ℕ =>
      (d*t.1, d*t.2.1, d*t.2.2.1, d*t.2.2.2)) := by
  rintro ⟨a,b,c,e⟩ ⟨a',b',c',e'⟩ h
  simpa only [Prod.mk.injEq, Nat.mul_right_inj hd.ne'] using h

lemma a_le_a_scale {n d : ℕ} (hd : 0 < d) : a n ≤ a (d ^ 2 * n) := by
  apply Set.ncard_le_ncard_of_injOn
    (fun t : ℕ × ℕ × ℕ × ℕ => (d*t.1, d*t.2.1, d*t.2.2.1, d*t.2.2.2))
    (fun t ht => scale_rep hd ht) (scale_injective hd).injOn (finite_representations _)

lemma exceptional_single {n : ℕ}
    (hn : n ∈ ({1, 7, 15, 23, 47, 71, 151} : Finset ℕ)) :
    ∃ t : ℕ × ℕ × ℕ × ℕ, P n t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0, 1, 0, 0), by decide, ⟨0, rfl⟩, rfl⟩
  · exact ⟨(1, 1, 1, 2), by decide, ⟨3, rfl⟩, rfl⟩
  · exact ⟨(2, 3, 1, 1), by decide, ⟨4, rfl⟩, rfl⟩
  · exact ⟨(1, 3, 2, 3), by decide, ⟨4, rfl⟩, rfl⟩
  · exact ⟨(1, 1, 3, 6), by decide, ⟨5, rfl⟩, rfl⟩
  · exact ⟨(1, 6, 5, 3), by decide, ⟨5, rfl⟩, rfl⟩
  · exact ⟨(9, 6, 5, 3), by decide, ⟨15, rfl⟩, rfl⟩

lemma exceptional_pair {n : ℕ} (hn : n ∈ ({2, 3, 28, 60, 188, 604} : Finset ℕ)) :
    ∃ t u : ℕ × ℕ × ℕ × ℕ, t ≠ u ∧
      P n t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ P n u.1 u.2.1 u.2.2.1 u.2.2.2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0, 1, 1, 0), (0, 1, 0, 1), by decide,
      ⟨by decide, ⟨0, rfl⟩, rfl⟩, by decide, ⟨0, rfl⟩, rfl⟩
  · exact ⟨(0, 1, 1, 1), (1, 1, 0, 1), by decide,
      ⟨by decide, ⟨0, rfl⟩, rfl⟩, by decide, ⟨2, rfl⟩, rfl⟩
  · exact ⟨(2, 2, 2, 4), (3, 3, 3, 1), by decide,
      ⟨by decide, ⟨6, rfl⟩, rfl⟩, by decide, ⟨6, rfl⟩, rfl⟩
  · exact ⟨(1, 7, 3, 1), (3, 7, 1, 1), by decide,
      ⟨by decide, ⟨4, rfl⟩, rfl⟩, by decide, ⟨6, rfl⟩, rfl⟩
  · exact ⟨(2, 2, 6, 12), (3, 7, 7, 9), by decide,
      ⟨by decide, ⟨10, rfl⟩, rfl⟩, by decide, ⟨12, rfl⟩, rfl⟩
  · exact ⟨(5, 13, 17, 11), (9, 19, 9, 9), by decide,
      ⟨by decide, ⟨20, rfl⟩, rfl⟩, by decide, ⟨24, rfl⟩, rfl⟩

theorem two_of_primitive_three {n x y z : ℕ}
    (hn : 3 < n) (hsum : x^2 + y^2 + z^2 = n) (hcop : x.gcd (y.gcd z) = 1) :
    ∃ s t : ℕ × ℕ × ℕ × ℕ,
      P n s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ P n t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ s ≠ t := by
  have hperm : (0 < x ∧ y ≠ z) ∨ (0 < y ∧ x ≠ z) ∨ (0 < z ∧ x ≠ y) := by
    by_contra! h
    by_cases hx : x = 0
    · subst x
      by_cases hy : y = 0
      · subst y
        simp at hcop
        subst z
        norm_num at hsum
        omega
      · have hz : z = 0 := (h.2.1 (by omega)).symm
        subst z
        simp at hcop
        subst y
        norm_num at hsum
        omega
    · have hyz := h.1 (by omega)
      subst z
      by_cases hy : y = 0
      · subst y
        simp at hcop
        subst x
        norm_num at hsum
        omega
      · have hxy := h.2.1 (by omega)
        subst x
        simp at hcop
        subst y
        norm_num at hsum
        omega
  obtain ⟨a,b,c,ha,hbc,h⟩ : ∃ a b c : ℕ, 0 < a ∧ b ≠ c ∧ a^2+b^2+c^2=n := by
    rcases hperm with ⟨hx,h⟩ | ⟨hy,h⟩ | ⟨hz,h⟩
    · exact ⟨x,y,z,hx,h,hsum⟩
    · exact ⟨y,x,z,hy,h,by linarith⟩
    · exact ⟨z,x,y,hz,h,by linarith⟩
  refine ⟨(0,a,b,c),(0,a,c,b),?_,?_,?_⟩
  · exact ⟨ha, ⟨0, by simp⟩, by simpa using h⟩
  · exact ⟨ha, ⟨0, by simp⟩, by simp; linarith⟩
  · intro heq
    exact hbc (congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) heq)

lemma rep_of_binary {w L z n : ℕ} {u : ℤ}
    (hsq : IsSquare (w*L))
    (heq : (14*(z : ℤ)-3*(L : ℤ))^2 + 14*u^2 + 5*(L : ℤ)^2 + 70*(w : ℤ)^2 = 70*(n : ℤ))
    (hxpos : 0 < (L : ℤ)-3*(z : ℤ)+2*u)
    (hynonneg : 0 ≤ 2*((L : ℤ)-3*(z : ℤ))-u)
    (hxdiv : (5 : ℤ) ∣ (L : ℤ)-3*(z : ℤ)+2*u)
    (hydiv : (5 : ℤ) ∣ 2*((L : ℤ)-3*(z : ℤ))-u) :
    ∃ x y : ℕ, P n w x y z ∧ L = x+2*y+3*z ∧ u = 2*(x : ℤ)-(y : ℤ) := by
  obtain ⟨X, hX⟩ := hxdiv
  obtain ⟨Y, hY⟩ := hydiv
  have hXpos : 0 < X := by omega
  have hYnonneg : 0 ≤ Y := by omega
  lift X to ℕ using hXpos.le with x
  lift Y to ℕ using hYnonneg with y
  have hL : (L : ℤ) = (x : ℤ) + 2*(y : ℤ) + 3*(z : ℤ) := by omega
  have hu : u = 2*(x : ℤ) - (y : ℤ) := by omega
  have hLnat : L = x+2*y+3*z := by exact_mod_cast hL
  refine ⟨x, y, ⟨?_, ?_, ?_⟩, hLnat, hu⟩
  · exact_mod_cast hXpos
  · rwa [← hLnat]
  · rw [hL, hu] at heq
    have hnorm : (w : ℤ)^2 + (x : ℤ)^2 + (y : ℤ)^2 + (z : ℤ)^2 = (n : ℤ) := by
      linarith only [heq]
    exact_mod_cast hnorm


lemma square_of_parameter {w L : ℕ} (h : ∃ r : ℕ, L = (if w = 9 then 1 else w) * r^2) :
    IsSquare (w*L) := by
  obtain ⟨r,rfl⟩ := h
  by_cases hw : w = 9
  · subst w
    refine ⟨3*r, ?_⟩
    simp only [if_true, one_mul]
    ring
  · rw [if_neg hw]
    exact ⟨w*r, by ring⟩

lemma binary_pair (hb : H2) {n : ℕ} (h7 : n % 8 = 7)
    (hn : n ∉ ({7, 15, 23, 47, 71, 151} : Finset ℕ)) : 2 ≤ a n := by
  obtain ⟨⟨w,L,z,u⟩, ⟨w',L',z',u'⟩, ⟨hs,he,hx,hy,hd,hf⟩,
    ⟨hs',he',hx',hy',hd',hf'⟩, hne⟩ := hb n h7 hn
  obtain ⟨x,y,hr,hL,hu⟩ := rep_of_binary (square_of_parameter hs.2) he hx hy hd hf
  obtain ⟨x',y',hr',hL',hu'⟩ := rep_of_binary (square_of_parameter hs'.2) he' hx' hy' hd' hf'
  apply two_le_a_of_reps (s := (w,x,y,z)) (t := (w',x',y',z')) hr hr'
  intro eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  apply hne
  rw [hL, hL', hu, hu']

lemma count_explicit {n : ℕ} (hn : n ∈ ({2, 3, 28, 60, 188, 604} : Finset ℕ)) :
    2 ≤ a n := by
  obtain ⟨s,t,hne,hs,ht⟩ := exceptional_pair hn
  exact two_le_a_of_reps hs ht hne

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271724.main := by
  intro ternary binary n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hd : 4 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      obtain ⟨hpos, huniq⟩ := ih m (by omega) (by omega)
      have hscale : a m ≤ a (4*m) := a_le_a_scale (d := 2) (by decide)
      refine ⟨hpos.trans_le hscale, fun hone => ?_⟩
      rcases huniq (by omega) with h | ⟨k,q,hq,hqeq⟩
      · have liftSet : 4*m ∈ ({2, 3, 28, 60, 188, 604} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          omega
        have := count_explicit liftSet
        omega
      · right
        exact ⟨k+1, q, hq, by rw [hqeq, pow_succ]; ring⟩
    · by_cases hs : n ∈ ({1, 7, 15, 23, 47, 71, 151} : Finset ℕ)
      · obtain ⟨t,ht⟩ := exceptional_single hs
        refine ⟨a_pos_of_rep ht, fun _ => ?_⟩
        by_cases hsmall : n ∈ ({7, 15, 47, 151} : Finset ℕ)
        · exact Or.inl hsmall
        · right
          refine ⟨0,n,?_,by simp⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsmall ⊢
          omega
      · suffices htwo : 2 ≤ a n by exact ⟨by omega, fun h => by omega⟩
        by_cases h3 : n ≤ 3
        · apply count_explicit
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
          omega
        by_cases h7 : n % 8 = 7
        · apply binary_pair binary h7
          intro hh
          apply hs
          exact Finset.mem_insert_of_mem hh
        · obtain ⟨x,y,z,heq,hg⟩ := ternary n (by omega) hd h7
          obtain ⟨s,t,ha,hb,hne⟩ := two_of_primitive_three (by omega) heq hg
          exact two_le_a_of_reps ha hb hne

end OMA.R_oeis_a271724_R1
