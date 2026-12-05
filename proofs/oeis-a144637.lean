import OMAStatements.S_oeis_a144637

-- Problem: A144637: Column 2 of triangle in A144633.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! From B^3 + 3*B^2 + 6*B = 6*X and 2*A = B^2, the series A satisfies Phi(X, A) = 0 with
Phi = 2*y^3 + 3*y^2 + 18*(1+x)*y - 9*x^2 (Bala's algebraic equation). With c(n) = [x^n] A, the claim is
(n-2)! times 5*(6n-13)*n*(n-1)*c(n) + 3*(24n^2-88n+73)*(n-1)*c(n-1) + (3n-7)*(3n-8)*(6n-7)*c(n-2) = 0.
Differentiating Phi(X, A) = 0 three times and eliminating the derivatives (with the partial derivative
Phi_y, whose constant term is 18, as multiplier) shows that the differential operator read off this
recurrence maps A to -5*x^2; its coefficients beyond x^2 give the recurrence. The lemmas `cnum` and
`dnum` and the coefficient-extraction pattern are taken from the merged proof of A390424 on main. -/

open PowerSeries

namespace A144637Aux

theorem cnum (n : ℕ) [n.AtLeastTwo] :
    constantCoeff (OfNat.ofNat n : ℚ⟦X⟧) = (OfNat.ofNat n : ℚ) := map_ofNat constantCoeff n

theorem dnum (n : ℕ) [n.AtLeastTwo] : derivative ℚ (OfNat.ofNat n : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem key1 (G : ℚ⟦X⟧) (hP : (-9 * X ^ 2 + 18 * G + 18 * X * G + 3 * G ^ 2 + 2 * G ^ 3 : ℚ⟦X⟧) = 0) (h0 : constantCoeff G = (0 : ℚ)) :
    (10 * X ^ 2 * G - 21 * X ^ 2 * (derivative ℚ G) + 12 * X ^ 3 * (derivative ℚ G) - 5 * X ^ 2 * (derivative ℚ (derivative ℚ G)) + 96 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 153 * X ^ 4 * (derivative ℚ (derivative ℚ G)) + 30 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 72 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 54 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) = (-5 * X ^ 2 : ℚ⟦X⟧) := by
  have d2 : derivative ℚ (2 : ℚ⟦X⟧) = 0 := dnum 2
  have d3 : derivative ℚ (3 : ℚ⟦X⟧) = 0 := dnum 3
  have d6 : derivative ℚ (6 : ℚ⟦X⟧) = 0 := dnum 6
  have d9 : derivative ℚ (9 : ℚ⟦X⟧) = 0 := dnum 9
  have d12 : derivative ℚ (12 : ℚ⟦X⟧) = 0 := dnum 12
  have d18 : derivative ℚ (18 : ℚ⟦X⟧) = 0 := dnum 18
  have d36 : derivative ℚ (36 : ℚ⟦X⟧) = 0 := dnum 36
  have hq0 : ((-9) * X * X + 18 * G + 18 * X * G + 3 * G * G + 2 * G * G * G : ℚ⟦X⟧) = 0 := by linear_combination hP
  have hL1 : derivative ℚ ((-9) * X * X + 18 * G + 18 * X * G + 3 * G * G + 2 * G * G * G : ℚ⟦X⟧) =
      (-18 * X + 18 * G + 18 * (derivative ℚ G) + 18 * X * (derivative ℚ G) + 6 * G * (derivative ℚ G) + 6 * G ^ 2 * (derivative ℚ G) : ℚ⟦X⟧) := by
    simp [Derivation.leibniz, d2, d3, d9, d18]
    ring
  have hd1 : (-18 * X + 18 * G + 18 * (derivative ℚ G) + 18 * X * (derivative ℚ G) + 6 * G * (derivative ℚ G) + 6 * G ^ 2 * (derivative ℚ G) : ℚ⟦X⟧) = 0 := by rw [← hL1, hq0, map_zero]
  have hq1 : ((-18) * X + 18 * G + 18 * (derivative ℚ G) + 18 * X * (derivative ℚ G) + 6 * G * (derivative ℚ G) + 6 * G * G * (derivative ℚ G) : ℚ⟦X⟧) = 0 := by linear_combination hd1
  have hL2 : derivative ℚ ((-18) * X + 18 * G + 18 * (derivative ℚ G) + 18 * X * (derivative ℚ G) + 6 * G * (derivative ℚ G) + 6 * G * G * (derivative ℚ G) : ℚ⟦X⟧) =
      (-18 + 36 * (derivative ℚ G) + 6 * (derivative ℚ G) ^ 2 + 12 * G * (derivative ℚ G) ^ 2 + 18 * (derivative ℚ (derivative ℚ G)) + 18 * X * (derivative ℚ (derivative ℚ G)) + 6 * G * (derivative ℚ (derivative ℚ G)) + 6 * G ^ 2 * (derivative ℚ (derivative ℚ G)) : ℚ⟦X⟧) := by
    simp [Derivation.leibniz, d6, d18]
    ring
  have hd2 : (-18 + 36 * (derivative ℚ G) + 6 * (derivative ℚ G) ^ 2 + 12 * G * (derivative ℚ G) ^ 2 + 18 * (derivative ℚ (derivative ℚ G)) + 18 * X * (derivative ℚ (derivative ℚ G)) + 6 * G * (derivative ℚ (derivative ℚ G)) + 6 * G ^ 2 * (derivative ℚ (derivative ℚ G)) : ℚ⟦X⟧) = 0 := by rw [← hL2, hq1, map_zero]
  have hq2 : ((-18) + 36 * (derivative ℚ G) + 6 * (derivative ℚ G) * (derivative ℚ G) + 12 * G * (derivative ℚ G) * (derivative ℚ G) + 18 * (derivative ℚ (derivative ℚ G)) + 18 * X * (derivative ℚ (derivative ℚ G)) + 6 * G * (derivative ℚ (derivative ℚ G)) + 6 * G * G * (derivative ℚ (derivative ℚ G)) : ℚ⟦X⟧) = 0 := by linear_combination hd2
  have hL3 : derivative ℚ ((-18) + 36 * (derivative ℚ G) + 6 * (derivative ℚ G) * (derivative ℚ G) + 12 * G * (derivative ℚ G) * (derivative ℚ G) + 18 * (derivative ℚ (derivative ℚ G)) + 18 * X * (derivative ℚ (derivative ℚ G)) + 6 * G * (derivative ℚ (derivative ℚ G)) + 6 * G * G * (derivative ℚ (derivative ℚ G)) : ℚ⟦X⟧) =
      (12 * (derivative ℚ G) ^ 3 + 54 * (derivative ℚ (derivative ℚ G)) + 18 * (derivative ℚ G) * (derivative ℚ (derivative ℚ G)) + 36 * G * (derivative ℚ G) * (derivative ℚ (derivative ℚ G)) + 18 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 18 * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 6 * G * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 6 * G ^ 2 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) := by
    simp [Derivation.leibniz, d6, d12, d18, d36]
    ring
  have hd3 : (12 * (derivative ℚ G) ^ 3 + 54 * (derivative ℚ (derivative ℚ G)) + 18 * (derivative ℚ G) * (derivative ℚ (derivative ℚ G)) + 36 * G * (derivative ℚ G) * (derivative ℚ (derivative ℚ G)) + 18 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 18 * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 6 * G * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 6 * G ^ 2 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) = 0 := by rw [← hL3, hq2, map_zero]
  have hfull : (18 + 18 * X + 6 * G + 6 * G ^ 2 : ℚ⟦X⟧) ^ 5 * (5 * X ^ 2 + 10 * X ^ 2 * G - 21 * X ^ 2 * (derivative ℚ G) + 12 * X ^ 3 * (derivative ℚ G) - 5 * X ^ 2 * (derivative ℚ (derivative ℚ G)) + 96 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 153 * X ^ 4 * (derivative ℚ (derivative ℚ G)) + 30 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 72 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 54 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) = 0 := by
    linear_combination ((2379456 * X ^ 2 + 14836608 * X ^ 3 + 15816384 * X ^ 4 - 5878656 * X ^ 5 - 2519424 * X ^ 6 + 7558272 * X ^ 7 + 3825792 * X ^ 2 * G + 34198848 * X ^ 3 * G + 46049472 * X ^ 4 * G - 25614144 * X ^ 5 * G - 44089920 * X ^ 6 * G + 6073056 * X ^ 2 * G ^ 2 + 45069696 * X ^ 3 * G ^ 2 + 94548384 * X ^ 4 * G ^ 2 + 45349632 * X ^ 5 * G ^ 2 - 12597120 * X ^ 6 * G ^ 2 + 4790016 * X ^ 2 * G ^ 3 + 16609536 * X ^ 3 * G ^ 3 + 34432128 * X ^ 4 * G ^ 3 + 20995200 * X ^ 5 * G ^ 3 + 3701376 * X ^ 2 * G ^ 4 + 6065280 * X ^ 3 * G ^ 4 + 6228576 * X ^ 4 * G ^ 4 + 1632960 * X ^ 2 * G ^ 5 + 1399680 * X ^ 3 * G ^ 5 + 2099520 * X ^ 4 * G ^ 5 + 730944 * X ^ 2 * G ^ 6 + 93312 * X ^ 3 * G ^ 6 + 155520 * X ^ 2 * G ^ 7 + 38880 * X ^ 2 * G ^ 8 : ℚ⟦X⟧)) * hP + ((-1154736 * X ^ 2 - 8643024 * X ^ 3 - 21904992 * X ^ 4 - 18195840 * X ^ 5 + 1784592 * X ^ 6 + 2204496 * X ^ 7 - 3779136 * X ^ 8 - 2064528 * X ^ 2 * G - 26967168 * X ^ 3 * G - 71407008 * X ^ 4 * G - 56757024 * X ^ 5 * G + 14591664 * X ^ 6 * G + 25824096 * X ^ 7 * G - 3475872 * X ^ 2 * G ^ 2 - 40198032 * X ^ 3 * G ^ 2 - 117876384 * X ^ 4 * G ^ 2 - 131464944 * X ^ 5 * G ^ 2 - 44089920 * X ^ 6 * G ^ 2 + 6298560 * X ^ 7 * G ^ 2 - 2896560 * X ^ 2 * G ^ 3 - 18118080 * X ^ 3 * G ^ 3 - 45687888 * X ^ 4 * G ^ 3 - 48009024 * X ^ 5 * G ^ 3 - 15956352 * X ^ 6 * G ^ 3 - 2321136 * X ^ 2 * G ^ 4 - 7725456 * X ^ 3 * G ^ 4 - 13973472 * X ^ 4 * G ^ 4 - 10112688 * X ^ 5 * G ^ 4 - 1069200 * X ^ 2 * G ^ 5 - 1391904 * X ^ 3 * G ^ 5 - 2461104 * X ^ 4 * G ^ 5 - 2449440 * X ^ 5 * G ^ 5 - 489888 * X ^ 2 * G ^ 6 - 46656 * X ^ 3 * G ^ 6 + 186624 * X ^ 4 * G ^ 6 - 108864 * X ^ 2 * G ^ 7 + 62208 * X ^ 3 * G ^ 7 - 27216 * X ^ 2 * G ^ 8 + 15552 * X ^ 3 * G ^ 8 + 174960 * X ^ 2 * (derivative ℚ G) + 6613488 * X ^ 3 * (derivative ℚ G) + 25614144 * X ^ 4 * (derivative ℚ G) + 40170816 * X ^ 5 * (derivative ℚ G) + 25719120 * X ^ 6 * (derivative ℚ G) + 944784 * X ^ 7 * (derivative ℚ G) - 3779136 * X ^ 8 * (derivative ℚ G) + 524880 * X ^ 2 * G * (derivative ℚ G) + 17565984 * X ^ 3 * G * (derivative ℚ G) + 71663616 * X ^ 4 * G * (derivative ℚ G) + 125971200 * X ^ 5 * G * (derivative ℚ G) + 103611312 * X ^ 6 * G * (derivative ℚ G) + 32122656 * X ^ 7 * G * (derivative ℚ G) + 583200 * X ^ 2 * G ^ 2 * (derivative ℚ G) + 6706800 * X ^ 3 * G ^ 2 * (derivative ℚ G) + 22126608 * X ^ 4 * G ^ 2 * (derivative ℚ G) + 38036304 * X ^ 5 * G ^ 2 * (derivative ℚ G) + 27398736 * X ^ 6 * G ^ 2 * (derivative ℚ G) + 5038848 * X ^ 7 * G ^ 2 * (derivative ℚ G) + 589680 * X ^ 2 * G ^ 3 * (derivative ℚ G) + 2091744 * X ^ 3 * G ^ 3 * (derivative ℚ G) + 6473520 * X ^ 4 * G ^ 3 * (derivative ℚ G) + 16306272 * X ^ 5 * G ^ 3 * (derivative ℚ G) + 11127456 * X ^ 6 * G ^ 3 * (derivative ℚ G) + 324000 * X ^ 2 * G ^ 4 * (derivative ℚ G) - 3013200 * X ^ 3 * G ^ 4 * (derivative ℚ G) - 7348320 * X ^ 4 * G ^ 4 * (derivative ℚ G) - 874800 * X ^ 5 * G ^ 4 * (derivative ℚ G) + 2099520 * X ^ 6 * G ^ 4 * (derivative ℚ G) + 174960 * X ^ 2 * G ^ 5 * (derivative ℚ G) - 2309472 * X ^ 3 * G ^ 5 * (derivative ℚ G) - 5353776 * X ^ 4 * G ^ 5 * (derivative ℚ G) - 1889568 * X ^ 5 * G ^ 5 * (derivative ℚ G) + 45360 * X ^ 2 * G ^ 6 * (derivative ℚ G) - 870912 * X ^ 3 * G ^ 6 * (derivative ℚ G) - 1388016 * X ^ 4 * G ^ 6 * (derivative ℚ G) + 12960 * X ^ 2 * G ^ 7 * (derivative ℚ G) - 248832 * X ^ 3 * G ^ 7 * (derivative ℚ G) - 396576 * X ^ 4 * G ^ 7 * (derivative ℚ G) - 1049760 * X ^ 3 * (derivative ℚ G) ^ 2 - 6718464 * X ^ 4 * (derivative ℚ G) ^ 2 - 17216064 * X ^ 5 * (derivative ℚ G) ^ 2 - 22254912 * X ^ 6 * (derivative ℚ G) ^ 2 - 14486688 * X ^ 7 * (derivative ℚ G) ^ 2 - 3779136 * X ^ 8 * (derivative ℚ G) ^ 2 + 2799360 * X ^ 3 * G * (derivative ℚ G) ^ 2 + 11617344 * X ^ 4 * G * (derivative ℚ G) ^ 2 + 18895680 * X ^ 5 * G * (derivative ℚ G) ^ 2 + 13856832 * X ^ 6 * G * (derivative ℚ G) ^ 2 + 3779136 * X ^ 7 * G * (derivative ℚ G) ^ 2 + 5015520 * X ^ 3 * G ^ 2 * (derivative ℚ G) ^ 2 + 19035648 * X ^ 4 * G ^ 2 * (derivative ℚ G) ^ 2 + 27923616 * X ^ 5 * G ^ 2 * (derivative ℚ G) ^ 2 + 17635968 * X ^ 6 * G ^ 2 * (derivative ℚ G) ^ 2 + 3779136 * X ^ 7 * G ^ 2 * (derivative ℚ G) ^ 2 + 4821120 * X ^ 3 * G ^ 3 * (derivative ℚ G) ^ 2 + 15769728 * X ^ 4 * G ^ 3 * (derivative ℚ G) ^ 2 + 18755712 * X ^ 5 * G ^ 3 * (derivative ℚ G) ^ 2 + 7558272 * X ^ 6 * G ^ 3 * (derivative ℚ G) ^ 2 + 3382560 * X ^ 3 * G ^ 4 * (derivative ℚ G) ^ 2 + 10217664 * X ^ 4 * G ^ 4 * (derivative ℚ G) ^ 2 + 11127456 * X ^ 5 * G ^ 4 * (derivative ℚ G) ^ 2 + 3779136 * X ^ 6 * G ^ 4 * (derivative ℚ G) ^ 2 + 1166400 * X ^ 3 * G ^ 5 * (derivative ℚ G) ^ 2 + 2799360 * X ^ 4 * G ^ 5 * (derivative ℚ G) ^ 2 + 2099520 * X ^ 5 * G ^ 5 * (derivative ℚ G) ^ 2 + 388800 * X ^ 3 * G ^ 6 * (derivative ℚ G) ^ 2 + 933120 * X ^ 4 * G ^ 6 * (derivative ℚ G) ^ 2 + 699840 * X ^ 5 * G ^ 6 * (derivative ℚ G) ^ 2 : ℚ⟦X⟧)) * hd1 + ((-524880 * X ^ 2 - 1469664 * X ^ 3 + 2204496 * X ^ 4 + 9237888 * X ^ 5 + 7663248 * X ^ 6 + 629856 * X ^ 7 - 944784 * X ^ 8 - 699840 * X ^ 2 * G + 1889568 * X ^ 3 * G + 18055872 * X ^ 4 * G + 32052672 * X ^ 5 * G + 20995200 * X ^ 6 * G + 4408992 * X ^ 7 * G - 1049760 * X ^ 2 * G ^ 2 + 4758912 * X ^ 3 * G ^ 2 + 31142880 * X ^ 4 * G ^ 2 + 46959264 * X ^ 5 * G ^ 2 + 26034048 * X ^ 6 * G ^ 2 + 4408992 * X ^ 7 * G ^ 2 - 777600 * X ^ 2 * G ^ 3 + 6804000 * X ^ 3 * G ^ 3 + 29206656 * X ^ 4 * G ^ 3 + 31562784 * X ^ 5 * G ^ 3 + 10077696 * X ^ 6 * G ^ 3 - 589680 * X ^ 2 * G ^ 4 + 6189696 * X ^ 3 * G ^ 4 + 22383216 * X ^ 4 * G ^ 4 + 20155392 * X ^ 5 * G ^ 4 + 5038848 * X ^ 6 * G ^ 4 - 259200 * X ^ 2 * G ^ 5 + 3693600 * X ^ 3 * G ^ 5 + 9891072 * X ^ 4 * G ^ 5 + 5248800 * X ^ 5 * G ^ 5 - 116640 * X ^ 2 * G ^ 6 + 1811808 * X ^ 3 * G ^ 6 + 4222368 * X ^ 4 * G ^ 6 + 1749600 * X ^ 5 * G ^ 6 - 25920 * X ^ 2 * G ^ 7 + 497664 * X ^ 3 * G ^ 7 + 793152 * X ^ 4 * G ^ 7 - 6480 * X ^ 2 * G ^ 8 + 124416 * X ^ 3 * G ^ 8 + 198288 * X ^ 4 * G ^ 8 - 3149280 * X ^ 3 * (derivative ℚ G) - 17006112 * X ^ 4 * (derivative ℚ G) - 37791360 * X ^ 5 * (derivative ℚ G) - 42830208 * X ^ 6 * (derivative ℚ G) - 24564384 * X ^ 7 * (derivative ℚ G) - 5668704 * X ^ 8 * (derivative ℚ G) - 9447840 * X ^ 3 * G * (derivative ℚ G) - 47869056 * X ^ 4 * G * (derivative ℚ G) - 99517248 * X ^ 5 * G * (derivative ℚ G) - 104556096 * X ^ 6 * G * (derivative ℚ G) - 54797472 * X ^ 7 * G * (derivative ℚ G) - 11337408 * X ^ 8 * G * (derivative ℚ G) - 10497600 * X ^ 3 * G ^ 2 * (derivative ℚ G) - 45139680 * X ^ 4 * G ^ 2 * (derivative ℚ G) - 76212576 * X ^ 5 * G ^ 2 * (derivative ℚ G) - 58576608 * X ^ 6 * G ^ 2 * (derivative ℚ G) - 17006112 * X ^ 7 * G ^ 2 * (derivative ℚ G) - 10614240 * X ^ 3 * G ^ 3 * (derivative ℚ G) - 42270336 * X ^ 4 * G ^ 3 * (derivative ℚ G) - 65714976 * X ^ 5 * G ^ 3 * (derivative ℚ G) - 45349632 * X ^ 6 * G ^ 3 * (derivative ℚ G) - 11337408 * X ^ 7 * G ^ 3 * (derivative ℚ G) - 5832000 * X ^ 3 * G ^ 4 * (derivative ℚ G) - 19245600 * X ^ 4 * G ^ 4 * (derivative ℚ G) - 23094720 * X ^ 5 * G ^ 4 * (derivative ℚ G) - 9447840 * X ^ 6 * G ^ 4 * (derivative ℚ G) - 3149280 * X ^ 3 * G ^ 5 * (derivative ℚ G) - 9657792 * X ^ 4 * G ^ 5 * (derivative ℚ G) - 10707552 * X ^ 5 * G ^ 5 * (derivative ℚ G) - 3779136 * X ^ 6 * G ^ 5 * (derivative ℚ G) - 816480 * X ^ 3 * G ^ 6 * (derivative ℚ G) - 1959552 * X ^ 4 * G ^ 6 * (derivative ℚ G) - 1469664 * X ^ 5 * G ^ 6 * (derivative ℚ G) - 233280 * X ^ 3 * G ^ 7 * (derivative ℚ G) - 559872 * X ^ 4 * G ^ 7 * (derivative ℚ G) - 419904 * X ^ 5 * G ^ 7 * (derivative ℚ G) : ℚ⟦X⟧)) * hd2 + ((3149280 * X ^ 3 + 20155392 * X ^ 4 + 54797472 * X ^ 5 + 80621568 * X ^ 6 + 67394592 * X ^ 7 + 30233088 * X ^ 8 + 5668704 * X ^ 9 + 4199040 * X ^ 3 * G + 22674816 * X ^ 4 * G + 50388480 * X ^ 5 * G + 57106944 * X ^ 6 * G + 32752512 * X ^ 7 * G + 7558272 * X ^ 8 * G + 6298560 * X ^ 3 * G ^ 2 + 31912704 * X ^ 4 * G ^ 2 + 66344832 * X ^ 5 * G ^ 2 + 69704064 * X ^ 6 * G ^ 2 + 36531648 * X ^ 7 * G ^ 2 + 7558272 * X ^ 8 * G ^ 2 + 4665600 * X ^ 3 * G ^ 3 + 20062080 * X ^ 4 * G ^ 3 + 33872256 * X ^ 5 * G ^ 3 + 26034048 * X ^ 6 * G ^ 3 + 7558272 * X ^ 7 * G ^ 3 + 3538080 * X ^ 3 * G ^ 4 + 14090112 * X ^ 4 * G ^ 4 + 21904992 * X ^ 5 * G ^ 4 + 15116544 * X ^ 6 * G ^ 4 + 3779136 * X ^ 7 * G ^ 4 + 1555200 * X ^ 3 * G ^ 5 + 5132160 * X ^ 4 * G ^ 5 + 6158592 * X ^ 5 * G ^ 5 + 2519424 * X ^ 6 * G ^ 5 + 699840 * X ^ 3 * G ^ 6 + 2146176 * X ^ 4 * G ^ 6 + 2379456 * X ^ 5 * G ^ 6 + 839808 * X ^ 6 * G ^ 6 + 155520 * X ^ 3 * G ^ 7 + 373248 * X ^ 4 * G ^ 7 + 279936 * X ^ 5 * G ^ 7 + 38880 * X ^ 3 * G ^ 8 + 93312 * X ^ 4 * G ^ 8 + 69984 * X ^ 5 * G ^ 8 : ℚ⟦X⟧)) * hd3
  have k6 : constantCoeff (6 : ℚ⟦X⟧) = 6 := cnum 6
  have k18 : constantCoeff (18 : ℚ⟦X⟧) = 18 := cnum 18
  have hPG : (18 + 18 * X + 6 * G + 6 * G ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp [h0, k6, k18] at h' <;> norm_num at h'
  have h2 := (mul_eq_zero.mp hfull).resolve_left (pow_ne_zero 5 hPG)
  linear_combination h2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem keyC1 (G : ℚ⟦X⟧) (hP : (-9 * X ^ 2 + 18 * G + 18 * X * G + 3 * G ^ 2 + 2 * G ^ 3 : ℚ⟦X⟧) = 0) (h0 : constantCoeff G = (0 : ℚ)) :
    G * X * X * C (10) +
      (derivative ℚ G) * X * X * C (-21) +
      (derivative ℚ G) * X * X * X * C (12) +
      (derivative ℚ (derivative ℚ G)) * X * X * C (-5) +
      (derivative ℚ (derivative ℚ G)) * X * X * X * C (96) +
      (derivative ℚ (derivative ℚ G)) * X * X * X * X * C (153) +
      (derivative ℚ (derivative ℚ (derivative ℚ G))) * X * X * X * C (30) +
      (derivative ℚ (derivative ℚ (derivative ℚ G))) * X * X * X * X * C (72) +
      (derivative ℚ (derivative ℚ (derivative ℚ G))) * X * X * X * X * X * C (54) =
      C (-5) * X * X := by
  have h := key1 G hP h0
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem r1_3 (G : ℚ⟦X⟧) (hP : (-9 * X ^ 2 + 18 * G + 18 * X * G + 3 * G ^ 2 + 2 * G ^ 3 : ℚ⟦X⟧) = 0) (h0 : constantCoeff G = (0 : ℚ)) :
    5 * (6 * ((3 : ℕ) : ℚ) - 13) * (((Nat.factorial (3) : ℕ) : ℚ) * coeff (3) G) =
        -3 * (24 * ((3 : ℕ) : ℚ) ^ 2 - 88 * ((3 : ℕ) : ℚ) + 73) * (((Nat.factorial (3 - 1) : ℕ) : ℚ) * coeff (3 - 1) G) -
        (3 * ((3 : ℕ) : ℚ) - 7) * (3 * ((3 : ℕ) : ℚ) - 8) * (6 * ((3 : ℕ) : ℚ) - 7) * (((Nat.factorial (3 - 2) : ℕ) : ℚ) * coeff (3 - 2) G) := by
  rw [show Nat.factorial 3 = 6 from rfl, show Nat.factorial (3 - 1) = 2 from rfl, show Nat.factorial (3 - 2) = 1 from rfl]
  have h := congrArg (coeff (0 + 1 + 1 + 1)) (keyC1 G hP h0)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative, PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_mul_X] at h
  norm_num at h ⊢
  linear_combination (1 : ℚ) * h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem r1_4 (G : ℚ⟦X⟧) (hP : (-9 * X ^ 2 + 18 * G + 18 * X * G + 3 * G ^ 2 + 2 * G ^ 3 : ℚ⟦X⟧) = 0) (h0 : constantCoeff G = (0 : ℚ)) :
    5 * (6 * ((4 : ℕ) : ℚ) - 13) * (((Nat.factorial (4) : ℕ) : ℚ) * coeff (4) G) =
        -3 * (24 * ((4 : ℕ) : ℚ) ^ 2 - 88 * ((4 : ℕ) : ℚ) + 73) * (((Nat.factorial (4 - 1) : ℕ) : ℚ) * coeff (4 - 1) G) -
        (3 * ((4 : ℕ) : ℚ) - 7) * (3 * ((4 : ℕ) : ℚ) - 8) * (6 * ((4 : ℕ) : ℚ) - 7) * (((Nat.factorial (4 - 2) : ℕ) : ℚ) * coeff (4 - 2) G) := by
  rw [show Nat.factorial 4 = 24 from rfl, show Nat.factorial (4 - 1) = 6 from rfl, show Nat.factorial (4 - 2) = 2 from rfl]
  have h := congrArg (coeff (0 + 1 + 1 + 1 + 1)) (keyC1 G hP h0)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative, PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_mul_X] at h
  norm_num at h ⊢
  linear_combination (2 : ℚ) * h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem r1_gen (G : ℚ⟦X⟧) (hP : (-9 * X ^ 2 + 18 * G + 18 * X * G + 3 * G ^ 2 + 2 * G ^ 3 : ℚ⟦X⟧) = 0) (h0 : constantCoeff G = (0 : ℚ)) (m : ℕ) :
    5 * (6 * ((m + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 13) * (((Nat.factorial (m + 1 + 1 + 1 + 1 + 1) : ℕ) : ℚ) * coeff (m + 1 + 1 + 1 + 1 + 1) G) =
        -3 * (24 * ((m + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) ^ 2 - 88 * ((m + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) + 73) * (((Nat.factorial (m + 1 + 1 + 1 + 1 + 1 - 1) : ℕ) : ℚ) * coeff (m + 1 + 1 + 1 + 1 + 1 - 1) G) -
        (3 * ((m + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 7) * (3 * ((m + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 8) * (6 * ((m + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 7) * (((Nat.factorial (m + 1 + 1 + 1 + 1 + 1 - 2) : ℕ) : ℚ) * coeff (m + 1 + 1 + 1 + 1 + 1 - 2) G) := by
  have e1 : m + 1 + 1 + 1 + 1 + 1 - 1 = m + 1 + 1 + 1 + 1 := rfl
  have e2 : m + 1 + 1 + 1 + 1 + 1 - 2 = m + 1 + 1 + 1 := rfl
  rw [e1, e2]
  simp only [Nat.factorial_succ]
  have h := congrArg (coeff (m + 1 + 1 + 1 + 1 + 1)) (keyC1 G hP h0)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative, PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_mul_X] at h
  push_cast at h ⊢
  ring_nf at h ⊢
  linear_combination (((Nat.factorial m : ℕ) : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) + 2) * ((m : ℚ) + 3)) * h

end A144637Aux

open A144637Aux in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a144637.main := by
  intro B A hB0 hB hA n hn
  have h0 : constantCoeff A = (0 : ℚ) := by
    have h := congrArg constantCoeff hA
    rw [map_mul, map_pow, hB0, cnum 2] at h
    linear_combination h / 2
  have hP12 : (12 : ℚ⟦X⟧) * (-9 * X ^ 2 + 18 * A + 18 * X * A + 3 * A ^ 2 + 2 * A ^ 3 : ℚ⟦X⟧) = 0 := by
    linear_combination (108 + 108 * X + 18 * A + 12 * A ^ 2 + 9 * (B) ^ 2 + 6 * A * (B) ^ 2 + 3 * (B) ^ 4 : ℚ⟦X⟧) * hA + (18 * X + 18 * (B) - 9 * (B) ^ 2 + 3 * (B) ^ 3 : ℚ⟦X⟧) * hB
  have h12 : (12 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    rw [cnum 12, map_zero] at h'
    norm_num at h'
  have hP : (-9 * X ^ 2 + 18 * A + 18 * X * A + 3 * A ^ 2 + 2 * A ^ 3 : ℚ⟦X⟧) = 0 := (mul_eq_zero.mp hP12).resolve_left h12
  rcases (by omega : n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | h5
  · exact r1_3 A hP h0
  · exact r1_4 A hP h0
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 + 1 + 1 := ⟨n - 5, by omega⟩
    exact r1_gen A hP h0 m
