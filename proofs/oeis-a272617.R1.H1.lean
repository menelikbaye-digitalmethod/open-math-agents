import OMAReductions.R_oeis_a272617_R1

-- Credit: @bhcir
-- A compositeness certificate for the finite subproblem of OEIS A272617.

open OMA.S_oeis_a272617

def squareMod (m x : ℕ) := x * x % m

def powerWindow (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    let x := powerWindow m k (e / 16)
    squareMod m (squareMod m (squareMod m (squareMod m x))) * 2 ^ (e % 16) % m

theorem square_cast (m x : ℕ) :
    ((squareMod m x : ℕ) : ZMod m) = (x : ZMod m) ^ 2 := by
  simp [squareMod, ZMod.natCast_mod, pow_two]

theorem window_cast (m k e : ℕ) (he : e < 16 ^ k) :
    ((powerWindow m k e : ℕ) : ZMod m) = 2 ^ e := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    simp [powerWindow, ZMod.natCast_mod]
  | succ k ih =>
    have hk : e / 16 < 16 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
      simpa [pow_succ] using he
    simp only [powerWindow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      square_cast, ih _ hk, ← pow_mul, ← pow_add]
    congr 1
    omega

theorem compositeByPower (m k : ℕ) (hk : m < 16 ^ k)
    (hw : powerWindow m k m % m ≠ 2 % m) : ¬m.Prime := by
  intro hp
  letI : Fact m.Prime := ⟨hp⟩
  have H : ((powerWindow m k m : ℕ) : ZMod m) = ((2 : ℕ) : ZMod m) := by
    rw [window_cast m k m hk, ZMod.pow_card]
    norm_num
  exact hw ((ZMod.natCast_eq_natCast_iff _ _ _).mp H)

theorem compositeByFactor (m q : ℕ) (hsmall : 1 < q ∧ q < m) (hrem : m % q = 0) :
    ¬m.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hrem) with h | h <;> omega


/-- Explicit proper divisors for the terms that have small factors. -/
def factors : List (ℕ × ℕ) :=
  [(7, 7), (13, 7), (19, 661), (31, 11), (37, 23), (43, 13), (49, 18587),
   (61, 17), (67, 11), (79, 67), (91, 1399), (97, 7), (103, 41), (109, 17),
   (121, 1091), (127, 303827), (139, 877), (151, 47), (157, 59), (169, 97), (181, 92699),
   (187, 181), (193, 19), (199, 17), (217, 113), (223, 89), (229, 23), (241, 761),
   (247, 37), (253, 163), (259, 229), (271, 79), (277, 631), (283, 31), (289, 29),
   (307, 19), (313, 761), (319, 311), (331, 149551), (343, 2111), (349, 54673), (361, 811),
   (367, 42433), (373, 17), (379, 1208149), (391, 439), (403, 225583), (409, 23), (421, 19),
   (427, 47), (433, 283), (457, 73), (463, 281579), (469, 37), (481, 12421), (487, 29),
   (493, 983), (499, 73), (511, 47), (517, 9041), (523, 571), (529, 37), (541, 1558387),
   (547, 131), (553, 17), (559, 29), (589, 163), (619, 29), (631, 1777), (649, 19),
   (661, 45139), (667, 31), (673, 15559), (691, 37), (703, 47), (709, 541), (721, 199),
   (727, 59), (733, 761), (739, 31), (751, 37), (757, 47), (763, 19), (769, 17),
   (781, 173), (793, 89), (799, 1513159), (811, 383), (817, 29), (823, 131), (829, 199),
   (841, 47), (847, 9103), (853, 4021), (859, 17), (877, 19), (883, 97841), (889, 101),
   (901, 541), (907, 1861), (913, 37), (919, 94063), (931, 1619), (937, 495037), (943, 23),
   (949, 233), (961, 103), (967, 179951), (973, 23), (979, 47), (991, 19), (997, 83)]

def checkFactor (v : ℕ × ℕ) : Bool :=
  decide (1 < v.2 ∧ v.2 < a v.1 ∧ a v.1 % v.2 = 0)

theorem factors_checked : factors.all checkFactor = true := by decide +kernel

theorem checked_composite {n : ℕ} (h : n ∈ factors.map Prod.fst) : ¬(a n).Prime := by
  obtain ⟨⟨k, q⟩, hmem, rfl⟩ := List.mem_map.mp h
  have hc := List.all_eq_true.mp factors_checked (k, q) hmem
  change decide (1 < q ∧ q < a k ∧ a k % q = 0) = true at hc
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true hc
  exact compositeByFactor _ q ⟨h1, h2⟩ h3

/- For the remaining terms, base two violates Fermat's little theorem.
The second argument is the number of hexadecimal digits of the term. -/

theorem term73 : ¬(a 73).Prime :=
  compositeByPower _ 228 (by decide +kernel) (by decide +kernel)

theorem term133 : ¬(a 133).Prime :=
  compositeByPower _ 483 (by decide +kernel) (by decide +kernel)

theorem term163 : ¬(a 163).Prime :=
  compositeByPower _ 633 (by decide +kernel) (by decide +kernel)

theorem term211 : ¬(a 211).Prime :=
  compositeByPower _ 872 (by decide +kernel) (by decide +kernel)

theorem term301 : ¬(a 301).Prime :=
  compositeByPower _ 1321 (by decide +kernel) (by decide +kernel)

theorem term337 : ¬(a 337).Prime :=
  compositeByPower _ 1500 (by decide +kernel) (by decide +kernel)

theorem term397 : ¬(a 397).Prime :=
  compositeByPower _ 1799 (by decide +kernel) (by decide +kernel)

theorem term439 : ¬(a 439).Prime :=
  compositeByPower _ 2008 (by decide +kernel) (by decide +kernel)

theorem term451 : ¬(a 451).Prime :=
  compositeByPower _ 2068 (by decide +kernel) (by decide +kernel)

theorem term571 : ¬(a 571).Prime :=
  compositeByPower _ 2666 (by decide +kernel) (by decide +kernel)

theorem term577 : ¬(a 577).Prime :=
  compositeByPower _ 2696 (by decide +kernel) (by decide +kernel)

theorem term583 : ¬(a 583).Prime :=
  compositeByPower _ 2726 (by decide +kernel) (by decide +kernel)

theorem term601 : ¬(a 601).Prime :=
  compositeByPower _ 2816 (by decide +kernel) (by decide +kernel)

theorem term607 : ¬(a 607).Prime :=
  compositeByPower _ 2846 (by decide +kernel) (by decide +kernel)

theorem term613 : ¬(a 613).Prime :=
  compositeByPower _ 2875 (by decide +kernel) (by decide +kernel)

theorem term637 : ¬(a 637).Prime :=
  compositeByPower _ 2995 (by decide +kernel) (by decide +kernel)

theorem term643 : ¬(a 643).Prime :=
  compositeByPower _ 3025 (by decide +kernel) (by decide +kernel)

theorem term679 : ¬(a 679).Prime :=
  compositeByPower _ 3204 (by decide +kernel) (by decide +kernel)

theorem term697 : ¬(a 697).Prime :=
  compositeByPower _ 3294 (by decide +kernel) (by decide +kernel)

theorem term787 : ¬(a 787).Prime :=
  compositeByPower _ 3743 (by decide +kernel) (by decide +kernel)

theorem term871 : ¬(a 871).Prime :=
  compositeByPower _ 4161 (by decide +kernel) (by decide +kernel)

theorem cover : ∀ k : Fin 1000, 1 < k.val → k.val % 6 = 1 → k.val % 5 ≠ 0 →
    k.val ∈ factors.map Prod.fst ++ [73, 133, 163, 211, 301, 337, 397, 439, 451, 571, 577, 583,
   601, 607, 613, 637, 643, 679, 697, 787, 871] := by decide +kernel

theorem bounded (n : ℕ) (h1 : 1 < n) (h6 : n % 6 = 1) (h5 : n % 5 ≠ 0) (hn : n < 1000) :
    ¬(a n).Prime := by
  rcases List.mem_append.mp (cover ⟨n, hn⟩ h1 h6 h5) with small | large
  · exact checked_composite small
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at large
    rcases large with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact term73
    · exact term133
    · exact term163
    · exact term211
    · exact term301
    · exact term337
    · exact term397
    · exact term439
    · exact term451
    · exact term571
    · exact term577
    · exact term583
    · exact term601
    · exact term607
    · exact term613
    · exact term637
    · exact term643
    · exact term679
    · exact term697
    · exact term787
    · exact term871

theorem OMA.solution : OMA.R_oeis_a272617_R1.H1 := by exact bounded
