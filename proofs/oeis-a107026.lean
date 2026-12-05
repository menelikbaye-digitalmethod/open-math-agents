import OMAStatements.S_oeis_a107026

-- Problem: A107026: Row sums of inverse of Riordan array (1/(1+x),x/(1+x)^4).
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! From T = 1 + X*T^4 and G*(2 - T) = T, the series G satisfies Phi(X, G) = 0 with
Phi = 16*x*y^4 - (y+1)^3*(y-1). Differentiating Phi(X, G) = 0 three times and eliminating the derivatives
(with the partial derivative Phi_y, whose constant term is -8, as multiplier) shows that the differential
operator read off the first recurrence maps G to a polynomial of degree 3; its coefficients beyond x^3
give the first recurrence. For the second recurrence, c(x) times its operator is a left multiple
(by an operator of order 2) of the first operator, with c(0) ≠ 0; so it also maps G to a polynomial
(here -84*x), and its coefficients beyond x^1 give the second recurrence. The lemmas `cnum` and `dnum`
and the coefficient-extraction pattern are taken from the merged proof of A390424 on main. -/

open PowerSeries

namespace A107026Aux

theorem cnum (n : ℕ) [n.AtLeastTwo] :
    constantCoeff (OfNat.ofNat n : ℚ⟦X⟧) = (OfNat.ofNat n : ℚ) := map_ofNat constantCoeff n

theorem dnum (n : ℕ) [n.AtLeastTwo] : derivative ℚ (OfNat.ofNat n : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

theorem canc (q s : ℚ⟦X⟧) (k : ℕ) (hq : constantCoeff q ≠ 0) (h : X ^ k * q * s = 0) : s = 0 := by
  have hne : X ^ k * q ≠ 0 :=
    mul_ne_zero (pow_ne_zero k X_ne_zero) (fun h0 => hq (by rw [h0, map_zero]))
  exact (mul_eq_zero.mp h).resolve_left hne

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem key1 (G : ℚ⟦X⟧) (hP : (1 + 2 * G - 2 * G ^ 3 - G ^ 4 + 16 * X * G ^ 4 : ℚ⟦X⟧) = 0) (h0 : constantCoeff G = (1 : ℚ)) :
    (-2520 * X * G + 136320 * X ^ 2 * G - 1118208 * X ^ 3 * G - 196608 * X ^ 4 * G + 378 * X * (derivative ℚ G) - 122256 * X ^ 2 * (derivative ℚ G) + 2913024 * X ^ 3 * (derivative ℚ G) - 23470080 * X ^ 4 * (derivative ℚ G) - 6684672 * X ^ 5 * (derivative ℚ G) + 3402 * X ^ 2 * (derivative ℚ (derivative ℚ G)) - 223632 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 4405248 * X ^ 4 * (derivative ℚ (derivative ℚ G)) - 25092096 * X ^ 5 * (derivative ℚ (derivative ℚ G)) - 9437184 * X ^ 6 * (derivative ℚ (derivative ℚ G)) + 1701 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 74448 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 1036800 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 4366336 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 2097152 * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) = (-1764 * X - 37632 * X ^ 2 + 6144 * X ^ 3 : ℚ⟦X⟧) := by
  have d2 : derivative ℚ (2 : ℚ⟦X⟧) = 0 := dnum 2
  have d16 : derivative ℚ (16 : ℚ⟦X⟧) = 0 := dnum 16
  have hq0 : (1 + 2 * G + (-2) * G * G * G + (-1) * G * G * G * G + 16 * X * G * G * G * G : ℚ⟦X⟧) = 0 := by linear_combination hP
  have hL1 : derivative ℚ (1 + 2 * G + (-2) * G * G * G + (-1) * G * G * G * G + 16 * X * G * G * G * G : ℚ⟦X⟧) =
      (16 * G ^ 4 + 2 * (derivative ℚ G) - 6 * G ^ 2 * (derivative ℚ G) - 4 * G ^ 3 * (derivative ℚ G) + 64 * X * G ^ 3 * (derivative ℚ G) : ℚ⟦X⟧) := by
    simp [Derivation.leibniz, d2, d16]
    ring
  have hE1 : (16 * G ^ 4 + 2 * (derivative ℚ G) - 6 * G ^ 2 * (derivative ℚ G) - 4 * G ^ 3 * (derivative ℚ G) + 64 * X * G ^ 3 * (derivative ℚ G) : ℚ⟦X⟧) = 0 := by rw [← hL1, hq0, map_zero]
  have hS1raw : (-864 * X + 63488 * X ^ 2 - 1851392 * X ^ 3 + 26738688 * X ^ 4 - 190840832 * X ^ 5 + 536870912 * X ^ 6 : ℚ⟦X⟧) * (derivative ℚ G) - (-48 + 3072 * X - 73728 * X ^ 2 + 786432 * X ^ 3 - 3145728 * X ^ 4 + 96 * G - 8192 * X * G + 278528 * X ^ 2 * G - 4718592 * X ^ 3 * G + 39845888 * X ^ 4 * G - 134217728 * X ^ 5 * G + 48 * G ^ 2 - 4096 * X * G ^ 2 + 139264 * X ^ 2 * G ^ 2 - 2359296 * X ^ 3 * G ^ 2 + 19922944 * X ^ 4 * G ^ 2 - 67108864 * X ^ 5 * G ^ 2 - 96 * G ^ 3 + 7680 * X * G ^ 3 - 245760 * X ^ 2 * G ^ 3 + 3932160 * X ^ 3 * G ^ 3 - 31457280 * X ^ 4 * G ^ 3 + 100663296 * X ^ 5 * G ^ 3 : ℚ⟦X⟧) = 0 := by
    linear_combination ((39 - 2864 * X + 83456 * X ^ 2 - 1204224 * X ^ 3 + 8585216 * X ^ 4 - 24117248 * X ^ 5 + 30 * G - 1984 * X * G + 48128 * X ^ 2 * G - 458752 * X ^ 3 * G - 131072 * X ^ 4 * G + 29360128 * X ^ 5 * G - 134217728 * X ^ 6 * G - 39 * G ^ 2 + 2544 * X * G ^ 2 - 59904 * X ^ 2 * G ^ 2 + 516096 * X ^ 3 * G ^ 2 + 1376256 * X ^ 4 * G ^ 2 - 47185920 * X ^ 5 * G ^ 2 + 201326592 * X ^ 6 * G ^ 2 - 30 * G ^ 3 + 2688 * X * G ^ 3 - 99840 * X ^ 2 * G ^ 3 + 1966080 * X ^ 3 * G ^ 3 - 21626880 * X ^ 4 * G ^ 3 + 125829120 * X ^ 5 * G ^ 3 - 301989888 * X ^ 6 * G ^ 3 : ℚ⟦X⟧)) * hE1 + ((48 - 3072 * X + 73728 * X ^ 2 - 786432 * X ^ 3 + 3145728 * X ^ 4 - 192 * G + 14336 * X * G - 425984 * X ^ 2 * G + 6291456 * X ^ 3 * G - 46137344 * X ^ 4 * G + 134217728 * X ^ 5 * G + 336 * G ^ 2 - 24576 * X * G ^ 2 + 712704 * X ^ 2 * G ^ 2 - 10223616 * X ^ 3 * G ^ 2 + 72351744 * X ^ 4 * G ^ 2 - 201326592 * X ^ 5 * G ^ 2 - 480 * G ^ 3 + 35328 * X * G ^ 3 - 1032192 * X ^ 2 * G ^ 3 + 14942208 * X ^ 3 * G ^ 3 - 106954752 * X ^ 4 * G ^ 3 + 301989888 * X ^ 5 * G ^ 3 - 78 * (derivative ℚ G) + 4864 * X * (derivative ℚ G) - 103424 * X ^ 2 * (derivative ℚ G) + 557056 * X ^ 3 * (derivative ℚ G) + 9568256 * X ^ 4 * (derivative ℚ G) - 142606336 * X ^ 5 * (derivative ℚ G) + 536870912 * X ^ 6 * (derivative ℚ G) + 96 * G * (derivative ℚ G) - 5760 * X * G * (derivative ℚ G) + 110592 * X ^ 2 * G * (derivative ℚ G) - 196608 * X ^ 3 * G * (derivative ℚ G) - 18874368 * X ^ 4 * G * (derivative ℚ G) + 226492416 * X ^ 5 * G * (derivative ℚ G) - 805306368 * X ^ 6 * G * (derivative ℚ G) + 120 * G ^ 2 * (derivative ℚ G) - 10752 * X * G ^ 2 * (derivative ℚ G) + 399360 * X ^ 2 * G ^ 2 * (derivative ℚ G) - 7864320 * X ^ 3 * G ^ 2 * (derivative ℚ G) + 86507520 * X ^ 4 * G ^ 2 * (derivative ℚ G) - 503316480 * X ^ 5 * G ^ 2 * (derivative ℚ G) + 1207959552 * X ^ 6 * G ^ 2 * (derivative ℚ G) : ℚ⟦X⟧)) * hP
  have k16 : constantCoeff (16 : ℚ⟦X⟧) = 16 := cnum 16
  have k1024 : constantCoeff (1024 : ℚ⟦X⟧) = 1024 := cnum 1024
  have k24576 : constantCoeff (24576 : ℚ⟦X⟧) = 24576 := cnum 24576
  have k262144 : constantCoeff (262144 : ℚ⟦X⟧) = 262144 := cnum 262144
  have k1048576 : constantCoeff (1048576 : ℚ⟦X⟧) = 1048576 := cnum 1048576
  have hS1 : (-54 * X + 512 * X ^ 2 : ℚ⟦X⟧) * (derivative ℚ G) - (-3 + 6 * G - 128 * X * G + 3 * G ^ 2 - 64 * X * G ^ 2 - 6 * G ^ 3 + 96 * X * G ^ 3 : ℚ⟦X⟧) = 0 := by
    refine canc (16 - 1024 * X + 24576 * X ^ 2 - 262144 * X ^ 3 + 1048576 * X ^ 4 : ℚ⟦X⟧) _ 0 (by simp [k16, k1024, k24576, k262144, k1048576] <;> norm_num) ?_
    linear_combination hS1raw
  have d3 : derivative ℚ (3 : ℚ⟦X⟧) = 0 := dnum 3
  have d6 : derivative ℚ (6 : ℚ⟦X⟧) = 0 := dnum 6
  have d54 : derivative ℚ (54 : ℚ⟦X⟧) = 0 := dnum 54
  have d64 : derivative ℚ (64 : ℚ⟦X⟧) = 0 := dnum 64
  have d96 : derivative ℚ (96 : ℚ⟦X⟧) = 0 := dnum 96
  have d128 : derivative ℚ (128 : ℚ⟦X⟧) = 0 := dnum 128
  have d512 : derivative ℚ (512 : ℚ⟦X⟧) = 0 := dnum 512
  have hm1 : (3 + (-6) * G + 128 * X * G + (-3) * G * G + 64 * X * G * G + 6 * G * G * G + (-96) * X * G * G * G + (-54) * X * (derivative ℚ G) + 512 * X * X * (derivative ℚ G) : ℚ⟦X⟧) = 0 := by linear_combination hS1
  have hL2 : derivative ℚ (3 + (-6) * G + 128 * X * G + (-3) * G * G + 64 * X * G * G + 6 * G * G * G + (-96) * X * G * G * G + (-54) * X * (derivative ℚ G) + 512 * X * X * (derivative ℚ G) : ℚ⟦X⟧) =
      (128 * G + 64 * G ^ 2 - 96 * G ^ 3 - 60 * (derivative ℚ G) + 1152 * X * (derivative ℚ G) - 6 * G * (derivative ℚ G) + 128 * X * G * (derivative ℚ G) + 18 * G ^ 2 * (derivative ℚ G) - 288 * X * G ^ 2 * (derivative ℚ G) - 54 * X * (derivative ℚ (derivative ℚ G)) + 512 * X ^ 2 * (derivative ℚ (derivative ℚ G)) : ℚ⟦X⟧) := by
    simp [Derivation.leibniz, d3, d6, d54, d64, d96, d128, d512]
    ring
  have hdS1 : (128 * G + 64 * G ^ 2 - 96 * G ^ 3 - 60 * (derivative ℚ G) + 1152 * X * (derivative ℚ G) - 6 * G * (derivative ℚ G) + 128 * X * G * (derivative ℚ G) + 18 * G ^ 2 * (derivative ℚ G) - 288 * X * G ^ 2 * (derivative ℚ G) - 54 * X * (derivative ℚ (derivative ℚ G)) + 512 * X ^ 2 * (derivative ℚ (derivative ℚ G)) : ℚ⟦X⟧) = 0 := by rw [← hL2, hm1, map_zero]
  have hS2raw : (-157464 * X ^ 3 + 9517824 * X ^ 4 - 226105344 * X ^ 5 + 2639790080 * X ^ 6 - 15166603264 * X ^ 7 + 34359738368 * X ^ 8 : ℚ⟦X⟧) * (derivative ℚ (derivative ℚ G)) - (26244 * X - 1378944 * X ^ 2 + 26723328 * X ^ 3 - 226099200 * X ^ 4 + 704643072 * X ^ 5 + 8748 * X * G - 82944 * X ^ 2 * G - 11142144 * X ^ 3 * G + 318865408 * X ^ 4 * G - 3154116608 * X ^ 5 * G + 10737418240 * X ^ 6 * G - 26244 * X * G ^ 2 + 1612224 * X ^ 2 * G ^ 2 - 39496704 * X ^ 3 * G ^ 2 + 485048320 * X ^ 4 * G ^ 2 - 3003121664 * X ^ 5 * G ^ 2 + 7516192768 * X ^ 6 * G ^ 2 - 8748 * X * G ^ 3 - 10368 * X ^ 2 * G ^ 3 + 15455232 * X ^ 3 * G ^ 3 - 389414912 * X ^ 4 * G ^ 3 + 3628072960 * X ^ 5 * G ^ 3 - 11811160064 * X ^ 6 * G ^ 3 : ℚ⟦X⟧) = 0 := by
    linear_combination ((2916 * X ^ 2 - 148608 * X ^ 3 + 2778112 * X ^ 4 - 22544384 * X ^ 5 + 67108864 * X ^ 6 : ℚ⟦X⟧)) * hdS1 + ((-2916 * X + 176256 * X ^ 2 - 3924992 * X ^ 3 + 38010880 * X ^ 4 - 134217728 * X ^ 5 : ℚ⟦X⟧)) * hS1 + ((-324 * X + 20352 * X ^ 2 - 467968 * X ^ 3 + 4653056 * X ^ 4 - 16777216 * X ^ 5 - 324 * X * G + 20352 * X ^ 2 * G - 467968 * X ^ 3 * G + 4653056 * X ^ 4 * G - 16777216 * X ^ 5 * G + 972 * X * G ^ 2 - 55872 * X ^ 2 * G ^ 2 + 1188864 * X ^ 3 * G ^ 2 - 11059200 * X ^ 4 * G ^ 2 + 37748736 * X ^ 5 * G ^ 2 : ℚ⟦X⟧)) * hS1 + ((-16524 * X + 789120 * X ^ 2 - 13544448 * X ^ 3 + 98107392 * X ^ 4 - 251658240 * X ^ 5 + 5832 * X * G - 335232 * X ^ 2 * G + 7133184 * X ^ 3 * G - 66355200 * X ^ 4 * G + 226492416 * X ^ 5 * G : ℚ⟦X⟧)) * hP
  have k27 : constantCoeff (27 : ℚ⟦X⟧) = 27 := cnum 27
  have k1120 : constantCoeff (1120 : ℚ⟦X⟧) = 1120 := cnum 1120
  have k15104 : constantCoeff (15104 : ℚ⟦X⟧) = 15104 := cnum 15104
  have k65536 : constantCoeff (65536 : ℚ⟦X⟧) = 65536 := cnum 65536
  have hS2 : (5832 * X ^ 2 - 110592 * X ^ 3 + 524288 * X ^ 4 : ℚ⟦X⟧) * (derivative ℚ (derivative ℚ G)) - (-972 + 10752 * X - 324 * G - 10368 * X * G + 163840 * X ^ 2 * G + 972 * G ^ 2 - 19392 * X * G ^ 2 + 114688 * X ^ 2 * G ^ 2 + 324 * G ^ 3 + 13824 * X * G ^ 3 - 180224 * X ^ 2 * G ^ 3 : ℚ⟦X⟧) = 0 := by
    refine canc (-27 + 1120 * X - 15104 * X ^ 2 + 65536 * X ^ 3 : ℚ⟦X⟧) _ 1 (by simp [k27, k1120, k15104, k65536] <;> norm_num) ?_
    linear_combination hS2raw
  have d324 : derivative ℚ (324 : ℚ⟦X⟧) = 0 := dnum 324
  have d972 : derivative ℚ (972 : ℚ⟦X⟧) = 0 := dnum 972
  have d5832 : derivative ℚ (5832 : ℚ⟦X⟧) = 0 := dnum 5832
  have d10368 : derivative ℚ (10368 : ℚ⟦X⟧) = 0 := dnum 10368
  have d10752 : derivative ℚ (10752 : ℚ⟦X⟧) = 0 := dnum 10752
  have d13824 : derivative ℚ (13824 : ℚ⟦X⟧) = 0 := dnum 13824
  have d19392 : derivative ℚ (19392 : ℚ⟦X⟧) = 0 := dnum 19392
  have d110592 : derivative ℚ (110592 : ℚ⟦X⟧) = 0 := dnum 110592
  have d114688 : derivative ℚ (114688 : ℚ⟦X⟧) = 0 := dnum 114688
  have d163840 : derivative ℚ (163840 : ℚ⟦X⟧) = 0 := dnum 163840
  have d180224 : derivative ℚ (180224 : ℚ⟦X⟧) = 0 := dnum 180224
  have d524288 : derivative ℚ (524288 : ℚ⟦X⟧) = 0 := dnum 524288
  have hm2 : (972 + (-10752) * X + 324 * G + 10368 * X * G + (-163840) * X * X * G + (-972) * G * G + 19392 * X * G * G + (-114688) * X * X * G * G + (-324) * G * G * G + (-13824) * X * G * G * G + 180224 * X * X * G * G * G + 5832 * X * X * (derivative ℚ (derivative ℚ G)) + (-110592) * X * X * X * (derivative ℚ (derivative ℚ G)) + 524288 * X * X * X * X * (derivative ℚ (derivative ℚ G)) : ℚ⟦X⟧) = 0 := by linear_combination hS2
  have hL3 : derivative ℚ (972 + (-10752) * X + 324 * G + 10368 * X * G + (-163840) * X * X * G + (-972) * G * G + 19392 * X * G * G + (-114688) * X * X * G * G + (-324) * G * G * G + (-13824) * X * G * G * G + 180224 * X * X * G * G * G + 5832 * X * X * (derivative ℚ (derivative ℚ G)) + (-110592) * X * X * X * (derivative ℚ (derivative ℚ G)) + 524288 * X * X * X * X * (derivative ℚ (derivative ℚ G)) : ℚ⟦X⟧) =
      (-10752 + 10368 * G - 327680 * X * G + 19392 * G ^ 2 - 229376 * X * G ^ 2 - 13824 * G ^ 3 + 360448 * X * G ^ 3 + 324 * (derivative ℚ G) + 10368 * X * (derivative ℚ G) - 163840 * X ^ 2 * (derivative ℚ G) - 1944 * G * (derivative ℚ G) + 38784 * X * G * (derivative ℚ G) - 229376 * X ^ 2 * G * (derivative ℚ G) - 972 * G ^ 2 * (derivative ℚ G) - 41472 * X * G ^ 2 * (derivative ℚ G) + 540672 * X ^ 2 * G ^ 2 * (derivative ℚ G) + 11664 * X * (derivative ℚ (derivative ℚ G)) - 331776 * X ^ 2 * (derivative ℚ (derivative ℚ G)) + 2097152 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 5832 * X ^ 2 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 110592 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 524288 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) := by
    simp [Derivation.leibniz, d324, d972, d5832, d10368, d10752, d13824, d19392, d110592, d114688, d163840, d180224, d524288]
    ring
  have hdS2 : (-10752 + 10368 * G - 327680 * X * G + 19392 * G ^ 2 - 229376 * X * G ^ 2 - 13824 * G ^ 3 + 360448 * X * G ^ 3 + 324 * (derivative ℚ G) + 10368 * X * (derivative ℚ G) - 163840 * X ^ 2 * (derivative ℚ G) - 1944 * G * (derivative ℚ G) + 38784 * X * G * (derivative ℚ G) - 229376 * X ^ 2 * G * (derivative ℚ G) - 972 * G ^ 2 * (derivative ℚ G) - 41472 * X * G ^ 2 * (derivative ℚ G) + 540672 * X ^ 2 * G ^ 2 * (derivative ℚ G) + 11664 * X * (derivative ℚ (derivative ℚ G)) - 331776 * X ^ 2 * (derivative ℚ (derivative ℚ G)) + 2097152 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 5832 * X ^ 2 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 110592 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 524288 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) = 0 := by rw [← hL3, hm2, map_zero]
  have hS3raw : (-1836660096 * X ^ 5 + 145844416512 * X ^ 6 - 4907596087296 * X ^ 7 + 90781557719040 * X ^ 8 - 997871226716160 * X ^ 9 + 6523402487595008 * X ^ 10 - 23503160555339776 * X ^ 11 + 36028797018963968 * X ^ 12 : ℚ⟦X⟧) * (derivative ℚ (derivative ℚ (derivative ℚ G))) - (-589545216 * X ^ 2 + 51204773376 * X ^ 3 - 1736009293824 * X ^ 4 + 29989891473408 * X ^ 5 - 281936752803840 * X ^ 6 + 1379045279268864 * X ^ 7 - 2757575162462208 * X ^ 8 - 249422976 * X ^ 2 * G + 24388024320 * X ^ 3 * G - 705038598144 * X ^ 4 * G + 6208838959104 * X ^ 5 * G + 55034133872640 * X ^ 6 * G - 1466894540341248 * X ^ 7 * G + 10350802463883264 * X ^ 8 * G - 25332747903959040 * X ^ 9 * G + 589545216 * X ^ 2 * G ^ 2 - 54258315264 * X ^ 3 * G ^ 2 + 2060376735744 * X ^ 4 * G ^ 2 - 42034793545728 * X ^ 5 * G ^ 2 + 499723152654336 * X ^ 6 * G ^ 2 - 3477828293099520 * X ^ 7 * G ^ 2 + 13184243928662016 * X ^ 8 * G ^ 2 - 21110623253299200 * X ^ 9 * G ^ 2 + 249422976 * X ^ 2 * G ^ 3 - 24690355200 * X ^ 3 * G ^ 3 + 674939879424 * X ^ 4 * G ^ 3 - 3792469229568 * X ^ 5 * G ^ 3 - 115685455822848 * X ^ 6 * G ^ 3 + 2178804697006080 * X ^ 7 * G ^ 3 - 14376664288985088 * X ^ 8 * G ^ 3 + 34199209670344704 * X ^ 9 * G ^ 3 : ℚ⟦X⟧) = 0 := by
    linear_combination ((-314928 * X ^ 3 + 19035648 * X ^ 4 - 452210688 * X ^ 5 + 5279580160 * X ^ 6 - 30333206528 * X ^ 7 + 68719476736 * X ^ 8 : ℚ⟦X⟧)) * hdS2 + ((629856 * X ^ 2 - 44043264 * X ^ 3 + 1208770560 * X ^ 4 - 16248733696 * X ^ 5 + 106837311488 * X ^ 6 - 274877906944 * X ^ 7 : ℚ⟦X⟧)) * hS2 + ((-1889568 * X ^ 2 + 35831808 * X ^ 3 + 2236833792 * X ^ 4 - 91694039040 * X ^ 5 + 1334325542912 * X ^ 6 - 8778913153024 * X ^ 7 + 21990232555520 * X ^ 8 + 11337408 * X ^ 2 * G - 803976192 * X ^ 3 * G + 23666245632 * X ^ 4 * G - 371319373824 * X ^ 5 * G + 3284106477568 * X ^ 6 * G - 15547781611520 * X ^ 7 * G + 30786325577728 * X ^ 8 * G + 5668704 * X ^ 2 * G ^ 2 - 47029248 * X ^ 3 * G ^ 2 - 10078691328 * X ^ 4 * G ^ 2 + 347297808384 * X ^ 5 * G ^ 2 - 4743556497408 * X ^ 6 * G ^ 2 + 29944511987712 * X ^ 7 * G ^ 2 - 72567767433216 * X ^ 8 * G ^ 2 : ℚ⟦X⟧)) * hS1 + ((-17006112 * X ^ 2 - 5116110336 * X ^ 3 + 285491920896 * X ^ 4 - 5786508460032 * X ^ 5 + 56147570589696 * X ^ 6 - 262955077730304 * X ^ 7 + 474989023199232 * X ^ 8 + 34012224 * X ^ 2 * G - 282175488 * X ^ 3 * G - 60472147968 * X ^ 4 * G + 2083786850304 * X ^ 5 * G - 28461338984448 * X ^ 6 * G + 179667071926272 * X ^ 7 * G - 435406604599296 * X ^ 8 * G : ℚ⟦X⟧)) * hP
  have k729 : constantCoeff (729 : ℚ⟦X⟧) = 729 := cnum 729
  have k25488 : constantCoeff (25488 : ℚ⟦X⟧) = 25488 := cnum 25488
  have k286720 : constantCoeff (286720 : ℚ⟦X⟧) = 286720 := cnum 286720
  have hS3 : (2519424 * X ^ 3 - 111974400 * X ^ 4 + 1826095104 * X ^ 5 - 13019119616 * X ^ 6 + 34359738368 * X ^ 7 : ℚ⟦X⟧) * (derivative ℚ (derivative ℚ (derivative ℚ G))) - (808704 - 41965056 * X + 596066304 * X ^ 2 - 2629828608 * X ^ 3 + 342144 * G - 21491712 * X * G + 81149952 * X ^ 2 * G + 3265265664 * X ^ 3 * G - 24159191040 * X ^ 4 * G - 808704 * G ^ 2 + 46153728 * X * G ^ 2 - 894566400 * X ^ 2 * G ^ 2 + 7068450816 * X ^ 3 * G ^ 2 - 20132659200 * X ^ 4 * G ^ 2 - 342144 * G ^ 3 + 21906432 * X * G ^ 3 - 25362432 * X ^ 2 * G ^ 3 - 4792516608 * X ^ 3 * G ^ 3 + 32614907904 * X ^ 4 * G ^ 3 : ℚ⟦X⟧) = 0 := by
    refine canc (-729 + 25488 * X - 286720 * X ^ 2 + 1048576 * X ^ 3 : ℚ⟦X⟧) _ 2 (by simp [k729, k25488, k286720, k1048576] <;> norm_num) ?_
    linear_combination hS3raw
  have k793437161472 : constantCoeff (793437161472 : ℚ⟦X⟧) = 793437161472 := cnum 793437161472
  have k57832753102848 : constantCoeff (57832753102848 : ℚ⟦X⟧) = 57832753102848 := cnum 57832753102848
  have k1792136190099456 : constantCoeff (1792136190099456 : ℚ⟦X⟧) = 1792136190099456 := cnum 1792136190099456
  have k30644967466598400 : constantCoeff (30644967466598400 : ℚ⟦X⟧) = 30644967466598400 := cnum 30644967466598400
  have k312602150892994560 : constantCoeff (312602150892994560 : ℚ⟦X⟧) = 312602150892994560 := cnum 312602150892994560
  have k1903756004982521856 : constantCoeff (1903756004982521856 : ℚ⟦X⟧) = 1903756004982521856 := cnum 1903756004982521856
  have k6413125869375586304 : constantCoeff (6413125869375586304 : ℚ⟦X⟧) = 6413125869375586304 := cnum 6413125869375586304
  have k9223372036854775808 : constantCoeff (9223372036854775808 : ℚ⟦X⟧) = 9223372036854775808 := cnum 9223372036854775808
  have hfin : X ^ 6 * (-793437161472 + 57832753102848 * X - 1792136190099456 * X ^ 2 + 30644967466598400 * X ^ 3 - 312602150892994560 * X ^ 4 + 1903756004982521856 * X ^ 5 - 6413125869375586304 * X ^ 6 + 9223372036854775808 * X ^ 7 : ℚ⟦X⟧) * (1764 * X + 37632 * X ^ 2 - 6144 * X ^ 3 - 2520 * X * G + 136320 * X ^ 2 * G - 1118208 * X ^ 3 * G - 196608 * X ^ 4 * G + 378 * X * (derivative ℚ G) - 122256 * X ^ 2 * (derivative ℚ G) + 2913024 * X ^ 3 * (derivative ℚ G) - 23470080 * X ^ 4 * (derivative ℚ G) - 6684672 * X ^ 5 * (derivative ℚ G) + 3402 * X ^ 2 * (derivative ℚ (derivative ℚ G)) - 223632 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 4405248 * X ^ 4 * (derivative ℚ (derivative ℚ G)) - 25092096 * X ^ 5 * (derivative ℚ (derivative ℚ G)) - 9437184 * X ^ 6 * (derivative ℚ (derivative ℚ G)) + 1701 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 74448 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 1036800 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 4366336 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 2097152 * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) = 0 := by
    linear_combination ((5554060130304 * X ^ 6 - 2148510287020032 * X ^ 7 + 165909125372313600 * X ^ 8 - 6163480722184077312 * X ^ 9 + 134843774697612509184 * X ^ 10 - 1867437188164444225536 * X ^ 11 + 16609619978051917971456 * X ^ 12 - 91871055342179796910080 * X ^ 13 + 284497864838141114843136 * X ^ 14 - 351770186113604294541312 * X ^ 15 - 120420345313175952949248 * X ^ 16 : ℚ⟦X⟧)) * hS1 + ((-462838344192 * X ^ 6 + 55383872974848 * X ^ 7 - 2770527290720256 * X ^ 8 + 76178763206885376 * X ^ 9 - 1265057173616984064 * X ^ 10 + 13024856725939814400 * X ^ 11 - 81101288282618068992 * X ^ 12 + 275855047325651042304 * X ^ 13 - 361008546130018959360 * X ^ 14 - 166020696663385964544 * X ^ 15 : ℚ⟦X⟧)) * hS2 + ((-535692528 * X ^ 6 + 38683236096 * X ^ 7 - 1137892810752 * X ^ 8 + 17442510077952 * X ^ 9 - 146497710587904 * X ^ 10 + 630380939968512 * X ^ 11 - 993958511509504 * X ^ 12 - 562949953421312 * X ^ 13 : ℚ⟦X⟧)) * hS3
  have h2 := canc (-793437161472 + 57832753102848 * X - 1792136190099456 * X ^ 2 + 30644967466598400 * X ^ 3 - 312602150892994560 * X ^ 4 + 1903756004982521856 * X ^ 5 - 6413125869375586304 * X ^ 6 + 9223372036854775808 * X ^ 7 : ℚ⟦X⟧) _ 6 (by simp [k793437161472, k57832753102848, k1792136190099456, k30644967466598400, k312602150892994560, k1903756004982521856, k6413125869375586304, k9223372036854775808] <;> norm_num) hfin
  linear_combination h2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem key2 (G : ℚ⟦X⟧) (hk : (-2520 * X * G + 136320 * X ^ 2 * G - 1118208 * X ^ 3 * G - 196608 * X ^ 4 * G + 378 * X * (derivative ℚ G) - 122256 * X ^ 2 * (derivative ℚ G) + 2913024 * X ^ 3 * (derivative ℚ G) - 23470080 * X ^ 4 * (derivative ℚ G) - 6684672 * X ^ 5 * (derivative ℚ G) + 3402 * X ^ 2 * (derivative ℚ (derivative ℚ G)) - 223632 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 4405248 * X ^ 4 * (derivative ℚ (derivative ℚ G)) - 25092096 * X ^ 5 * (derivative ℚ (derivative ℚ G)) - 9437184 * X ^ 6 * (derivative ℚ (derivative ℚ G)) + 1701 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 74448 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 1036800 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 4366336 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 2097152 * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) = (-1764 * X - 37632 * X ^ 2 + 6144 * X ^ 3 : ℚ⟦X⟧)) :
    (-120 * X * G + 21120 * X ^ 2 * G + 18 * X * (derivative ℚ G) - 14640 * X ^ 2 * (derivative ℚ G) + 1954560 * X ^ 3 * (derivative ℚ G) + 402 * X ^ 2 * (derivative ℚ (derivative ℚ G)) - 268800 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 7000320 * X ^ 4 * (derivative ℚ (derivative ℚ G)) + 4209 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 428080 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 5501440 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 3672 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) - 160800 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) + 1323008 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) + 594 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) - 15136 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) + 90112 * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) : ℚ⟦X⟧) = (-84 * X : ℚ⟦X⟧) := by
  have hF : (1764 * X + 37632 * X ^ 2 - 6144 * X ^ 3 - 2520 * X * G + 136320 * X ^ 2 * G - 1118208 * X ^ 3 * G - 196608 * X ^ 4 * G + 378 * X * (derivative ℚ G) - 122256 * X ^ 2 * (derivative ℚ G) + 2913024 * X ^ 3 * (derivative ℚ G) - 23470080 * X ^ 4 * (derivative ℚ G) - 6684672 * X ^ 5 * (derivative ℚ G) + 3402 * X ^ 2 * (derivative ℚ (derivative ℚ G)) - 223632 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 4405248 * X ^ 4 * (derivative ℚ (derivative ℚ G)) - 25092096 * X ^ 5 * (derivative ℚ (derivative ℚ G)) - 9437184 * X ^ 6 * (derivative ℚ (derivative ℚ G)) + 1701 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 74448 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 1036800 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 4366336 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 2097152 * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) = 0 := by linear_combination hk
  have d378 : derivative ℚ (378 : ℚ⟦X⟧) = 0 := dnum 378
  have d1701 : derivative ℚ (1701 : ℚ⟦X⟧) = 0 := dnum 1701
  have d1764 : derivative ℚ (1764 : ℚ⟦X⟧) = 0 := dnum 1764
  have d2520 : derivative ℚ (2520 : ℚ⟦X⟧) = 0 := dnum 2520
  have d3402 : derivative ℚ (3402 : ℚ⟦X⟧) = 0 := dnum 3402
  have d6144 : derivative ℚ (6144 : ℚ⟦X⟧) = 0 := dnum 6144
  have d7182 : derivative ℚ (7182 : ℚ⟦X⟧) = 0 := dnum 7182
  have d8505 : derivative ℚ (8505 : ℚ⟦X⟧) = 0 := dnum 8505
  have d18432 : derivative ℚ (18432 : ℚ⟦X⟧) = 0 := dnum 18432
  have d37632 : derivative ℚ (37632 : ℚ⟦X⟧) = 0 := dnum 37632
  have d74448 : derivative ℚ (74448 : ℚ⟦X⟧) = 0 := dnum 74448
  have d75264 : derivative ℚ (75264 : ℚ⟦X⟧) = 0 := dnum 75264
  have d122256 : derivative ℚ (122256 : ℚ⟦X⟧) = 0 := dnum 122256
  have d136320 : derivative ℚ (136320 : ℚ⟦X⟧) = 0 := dnum 136320
  have d196608 : derivative ℚ (196608 : ℚ⟦X⟧) = 0 := dnum 196608
  have d223632 : derivative ℚ (223632 : ℚ⟦X⟧) = 0 := dnum 223632
  have d247032 : derivative ℚ (247032 : ℚ⟦X⟧) = 0 := dnum 247032
  have d272640 : derivative ℚ (272640 : ℚ⟦X⟧) = 0 := dnum 272640
  have d521424 : derivative ℚ (521424 : ℚ⟦X⟧) = 0 := dnum 521424
  have d786432 : derivative ℚ (786432 : ℚ⟦X⟧) = 0 := dnum 786432
  have d793152 : derivative ℚ (793152 : ℚ⟦X⟧) = 0 := dnum 793152
  have d1036800 : derivative ℚ (1036800 : ℚ⟦X⟧) = 0 := dnum 1036800
  have d1118208 : derivative ℚ (1118208 : ℚ⟦X⟧) = 0 := dnum 1118208
  have d2097152 : derivative ℚ (2097152 : ℚ⟦X⟧) = 0 := dnum 2097152
  have d2913024 : derivative ℚ (2913024 : ℚ⟦X⟧) = 0 := dnum 2913024
  have d3354624 : derivative ℚ (3354624 : ℚ⟦X⟧) = 0 := dnum 3354624
  have d4366336 : derivative ℚ (4366336 : ℚ⟦X⟧) = 0 := dnum 4366336
  have d4405248 : derivative ℚ (4405248 : ℚ⟦X⟧) = 0 := dnum 4405248
  have d6684672 : derivative ℚ (6684672 : ℚ⟦X⟧) = 0 := dnum 6684672
  have d8875392 : derivative ℚ (8875392 : ℚ⟦X⟧) = 0 := dnum 8875392
  have d9437184 : derivative ℚ (9437184 : ℚ⟦X⟧) = 0 := dnum 9437184
  have d9589248 : derivative ℚ (9589248 : ℚ⟦X⟧) = 0 := dnum 9589248
  have d20534016 : derivative ℚ (20534016 : ℚ⟦X⟧) = 0 := dnum 20534016
  have d23470080 : derivative ℚ (23470080 : ℚ⟦X⟧) = 0 := dnum 23470080
  have d24117248 : derivative ℚ (24117248 : ℚ⟦X⟧) = 0 := dnum 24117248
  have d25092096 : derivative ℚ (25092096 : ℚ⟦X⟧) = 0 := dnum 25092096
  have d33619968 : derivative ℚ (33619968 : ℚ⟦X⟧) = 0 := dnum 33619968
  have d51290112 : derivative ℚ (51290112 : ℚ⟦X⟧) = 0 := dnum 51290112
  have d63307776 : derivative ℚ (63307776 : ℚ⟦X⟧) = 0 := dnum 63307776
  have d94998528 : derivative ℚ (94998528 : ℚ⟦X⟧) = 0 := dnum 94998528
  have d148930560 : derivative ℚ (148930560 : ℚ⟦X⟧) = 0 := dnum 148930560
  have hq0 : (1764 * X + 37632 * X * X + (-6144) * X * X * X + (-2520) * X * G + 136320 * X * X * G + (-1118208) * X * X * X * G + (-196608) * X * X * X * X * G + 378 * X * (derivative ℚ G) + (-122256) * X * X * (derivative ℚ G) + 2913024 * X * X * X * (derivative ℚ G) + (-23470080) * X * X * X * X * (derivative ℚ G) + (-6684672) * X * X * X * X * X * (derivative ℚ G) + 3402 * X * X * (derivative ℚ (derivative ℚ G)) + (-223632) * X * X * X * (derivative ℚ (derivative ℚ G)) + 4405248 * X * X * X * X * (derivative ℚ (derivative ℚ G)) + (-25092096) * X * X * X * X * X * (derivative ℚ (derivative ℚ G)) + (-9437184) * X * X * X * X * X * X * (derivative ℚ (derivative ℚ G)) + 1701 * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-74448) * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 1036800 * X * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-4366336) * X * X * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-2097152) * X * X * X * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) = 0 := by linear_combination hF
  have hL1 : derivative ℚ (1764 * X + 37632 * X * X + (-6144) * X * X * X + (-2520) * X * G + 136320 * X * X * G + (-1118208) * X * X * X * G + (-196608) * X * X * X * X * G + 378 * X * (derivative ℚ G) + (-122256) * X * X * (derivative ℚ G) + 2913024 * X * X * X * (derivative ℚ G) + (-23470080) * X * X * X * X * (derivative ℚ G) + (-6684672) * X * X * X * X * X * (derivative ℚ G) + 3402 * X * X * (derivative ℚ (derivative ℚ G)) + (-223632) * X * X * X * (derivative ℚ (derivative ℚ G)) + 4405248 * X * X * X * X * (derivative ℚ (derivative ℚ G)) + (-25092096) * X * X * X * X * X * (derivative ℚ (derivative ℚ G)) + (-9437184) * X * X * X * X * X * X * (derivative ℚ (derivative ℚ G)) + 1701 * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-74448) * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 1036800 * X * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-4366336) * X * X * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-2097152) * X * X * X * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) =
      (1764 + 75264 * X - 18432 * X ^ 2 - 2520 * G + 272640 * X * G - 3354624 * X ^ 2 * G - 786432 * X ^ 3 * G + 378 * (derivative ℚ G) - 247032 * X * (derivative ℚ G) + 8875392 * X ^ 2 * (derivative ℚ G) - 94998528 * X ^ 3 * (derivative ℚ G) - 33619968 * X ^ 4 * (derivative ℚ G) + 7182 * X * (derivative ℚ (derivative ℚ G)) - 793152 * X ^ 2 * (derivative ℚ (derivative ℚ G)) + 20534016 * X ^ 3 * (derivative ℚ (derivative ℚ G)) - 148930560 * X ^ 4 * (derivative ℚ (derivative ℚ G)) - 63307776 * X ^ 5 * (derivative ℚ (derivative ℚ G)) + 8505 * X ^ 2 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 521424 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 9589248 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 51290112 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 24117248 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 1701 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) - 74448 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) + 1036800 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) - 4366336 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) - 2097152 * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) : ℚ⟦X⟧) := by
    simp [Derivation.leibniz, d378, d1701, d1764, d2520, d3402, d6144, d37632, d74448, d122256, d136320, d196608, d223632, d1036800, d1118208, d2097152, d2913024, d4366336, d4405248, d6684672, d9437184, d23470080, d25092096]
    ring
  have hd1 : (1764 + 75264 * X - 18432 * X ^ 2 - 2520 * G + 272640 * X * G - 3354624 * X ^ 2 * G - 786432 * X ^ 3 * G + 378 * (derivative ℚ G) - 247032 * X * (derivative ℚ G) + 8875392 * X ^ 2 * (derivative ℚ G) - 94998528 * X ^ 3 * (derivative ℚ G) - 33619968 * X ^ 4 * (derivative ℚ G) + 7182 * X * (derivative ℚ (derivative ℚ G)) - 793152 * X ^ 2 * (derivative ℚ (derivative ℚ G)) + 20534016 * X ^ 3 * (derivative ℚ (derivative ℚ G)) - 148930560 * X ^ 4 * (derivative ℚ (derivative ℚ G)) - 63307776 * X ^ 5 * (derivative ℚ (derivative ℚ G)) + 8505 * X ^ 2 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 521424 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 9589248 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 51290112 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 24117248 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 1701 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) - 74448 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) + 1036800 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) - 4366336 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) - 2097152 * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) : ℚ⟦X⟧) = 0 := by rw [← hL1, hq0, map_zero]
  have hq1 : (1764 + 75264 * X + (-18432) * X * X + (-2520) * G + 272640 * X * G + (-3354624) * X * X * G + (-786432) * X * X * X * G + 378 * (derivative ℚ G) + (-247032) * X * (derivative ℚ G) + 8875392 * X * X * (derivative ℚ G) + (-94998528) * X * X * X * (derivative ℚ G) + (-33619968) * X * X * X * X * (derivative ℚ G) + 7182 * X * (derivative ℚ (derivative ℚ G)) + (-793152) * X * X * (derivative ℚ (derivative ℚ G)) + 20534016 * X * X * X * (derivative ℚ (derivative ℚ G)) + (-148930560) * X * X * X * X * (derivative ℚ (derivative ℚ G)) + (-63307776) * X * X * X * X * X * (derivative ℚ (derivative ℚ G)) + 8505 * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-521424) * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 9589248 * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-51290112) * X * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-24117248) * X * X * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 1701 * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) + (-74448) * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) + 1036800 * X * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) + (-4366336) * X * X * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) + (-2097152) * X * X * X * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) : ℚ⟦X⟧) = 0 := by linear_combination hd1
  have hL2 : derivative ℚ (1764 + 75264 * X + (-18432) * X * X + (-2520) * G + 272640 * X * G + (-3354624) * X * X * G + (-786432) * X * X * X * G + 378 * (derivative ℚ G) + (-247032) * X * (derivative ℚ G) + 8875392 * X * X * (derivative ℚ G) + (-94998528) * X * X * X * (derivative ℚ G) + (-33619968) * X * X * X * X * (derivative ℚ G) + 7182 * X * (derivative ℚ (derivative ℚ G)) + (-793152) * X * X * (derivative ℚ (derivative ℚ G)) + 20534016 * X * X * X * (derivative ℚ (derivative ℚ G)) + (-148930560) * X * X * X * X * (derivative ℚ (derivative ℚ G)) + (-63307776) * X * X * X * X * X * (derivative ℚ (derivative ℚ G)) + 8505 * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-521424) * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 9589248 * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-51290112) * X * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-24117248) * X * X * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 1701 * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) + (-74448) * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) + 1036800 * X * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) + (-4366336) * X * X * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) + (-2097152) * X * X * X * X * X * X * X * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) : ℚ⟦X⟧) =
      (75264 - 36864 * X + 272640 * G - 6709248 * X * G - 2359296 * X ^ 2 * G - 249552 * (derivative ℚ G) + 18023424 * X * (derivative ℚ G) - 288350208 * X ^ 2 * (derivative ℚ G) - 135266304 * X ^ 3 * (derivative ℚ G) + 7560 * (derivative ℚ (derivative ℚ G)) - 1833336 * X * (derivative ℚ (derivative ℚ G)) + 70477440 * X ^ 2 * (derivative ℚ (derivative ℚ G)) - 690720768 * X ^ 3 * (derivative ℚ (derivative ℚ G)) - 350158848 * X ^ 4 * (derivative ℚ (derivative ℚ G)) + 24192 * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 2357424 * X ^ 2 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 58891008 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 405381120 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 208011264 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 13608 * X ^ 2 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) - 819216 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) + 14773248 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) - 77488128 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) - 38797312 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) + 1701 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) - 74448 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) + 1036800 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) - 4366336 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) - 2097152 * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) : ℚ⟦X⟧) := by
    simp [Derivation.leibniz, d378, d1701, d1764, d2520, d7182, d8505, d18432, d74448, d75264, d247032, d272640, d521424, d786432, d793152, d1036800, d2097152, d3354624, d4366336, d8875392, d9589248, d20534016, d24117248, d33619968, d51290112, d63307776, d94998528, d148930560]
    ring
  have hd2 : (75264 - 36864 * X + 272640 * G - 6709248 * X * G - 2359296 * X ^ 2 * G - 249552 * (derivative ℚ G) + 18023424 * X * (derivative ℚ G) - 288350208 * X ^ 2 * (derivative ℚ G) - 135266304 * X ^ 3 * (derivative ℚ G) + 7560 * (derivative ℚ (derivative ℚ G)) - 1833336 * X * (derivative ℚ (derivative ℚ G)) + 70477440 * X ^ 2 * (derivative ℚ (derivative ℚ G)) - 690720768 * X ^ 3 * (derivative ℚ (derivative ℚ G)) - 350158848 * X ^ 4 * (derivative ℚ (derivative ℚ G)) + 24192 * X * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 2357424 * X ^ 2 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 58891008 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 405381120 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 208011264 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 13608 * X ^ 2 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) - 819216 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) + 14773248 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) - 77488128 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) - 38797312 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) + 1701 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) - 74448 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) + 1036800 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) - 4366336 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) - 2097152 * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) : ℚ⟦X⟧) = 0 := by rw [← hL2, hq1, map_zero]
  have hfull : (3969 - 145152 * X + 1262592 * X ^ 2 + 1179648 * X ^ 3 + 262144 * X ^ 4 : ℚ⟦X⟧) * (84 * X - 120 * X * G + 21120 * X ^ 2 * G + 18 * X * (derivative ℚ G) - 14640 * X ^ 2 * (derivative ℚ G) + 1954560 * X ^ 3 * (derivative ℚ G) + 402 * X ^ 2 * (derivative ℚ (derivative ℚ G)) - 268800 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 7000320 * X ^ 4 * (derivative ℚ (derivative ℚ G)) + 4209 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 428080 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 5501440 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 3672 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) - 160800 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) + 1323008 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) + 594 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) - 15136 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) + 90112 * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) : ℚ⟦X⟧) = 0 := by
    linear_combination ((2709 - 87744 * X - 65024 * X ^ 2 : ℚ⟦X⟧)) * hF + ((-2520 * X + 71424 * X ^ 2 + 43008 * X ^ 3 : ℚ⟦X⟧)) * hd1 + ((1386 * X ^ 2 - 25344 * X ^ 3 - 11264 * X ^ 4 : ℚ⟦X⟧)) * hd2
  have k3969 : constantCoeff (3969 : ℚ⟦X⟧) = 3969 := cnum 3969
  have k145152 : constantCoeff (145152 : ℚ⟦X⟧) = 145152 := cnum 145152
  have k262144 : constantCoeff (262144 : ℚ⟦X⟧) = 262144 := cnum 262144
  have k1179648 : constantCoeff (1179648 : ℚ⟦X⟧) = 1179648 := cnum 1179648
  have k1262592 : constantCoeff (1262592 : ℚ⟦X⟧) = 1262592 := cnum 1262592
  have hc : (3969 - 145152 * X + 1262592 * X ^ 2 + 1179648 * X ^ 3 + 262144 * X ^ 4 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp [k3969, k145152, k262144, k1179648, k1262592] at h' <;> norm_num at h'
  have h2 := (mul_eq_zero.mp hfull).resolve_left hc
  linear_combination h2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem keyC1 (G : ℚ⟦X⟧) (hP : (1 + 2 * G - 2 * G ^ 3 - G ^ 4 + 16 * X * G ^ 4 : ℚ⟦X⟧) = 0) (h0 : constantCoeff G = (1 : ℚ)) :
    G * X * C (-2520) +
      G * X * X * C (136320) +
      G * X * X * X * C (-1118208) +
      G * X * X * X * X * C (-196608) +
      (derivative ℚ G) * X * C (378) +
      (derivative ℚ G) * X * X * C (-122256) +
      (derivative ℚ G) * X * X * X * C (2913024) +
      (derivative ℚ G) * X * X * X * X * C (-23470080) +
      (derivative ℚ G) * X * X * X * X * X * C (-6684672) +
      (derivative ℚ (derivative ℚ G)) * X * X * C (3402) +
      (derivative ℚ (derivative ℚ G)) * X * X * X * C (-223632) +
      (derivative ℚ (derivative ℚ G)) * X * X * X * X * C (4405248) +
      (derivative ℚ (derivative ℚ G)) * X * X * X * X * X * C (-25092096) +
      (derivative ℚ (derivative ℚ G)) * X * X * X * X * X * X * C (-9437184) +
      (derivative ℚ (derivative ℚ (derivative ℚ G))) * X * X * X * C (1701) +
      (derivative ℚ (derivative ℚ (derivative ℚ G))) * X * X * X * X * C (-74448) +
      (derivative ℚ (derivative ℚ (derivative ℚ G))) * X * X * X * X * X * C (1036800) +
      (derivative ℚ (derivative ℚ (derivative ℚ G))) * X * X * X * X * X * X * C (-4366336) +
      (derivative ℚ (derivative ℚ (derivative ℚ G))) * X * X * X * X * X * X * X * C (-2097152) =
      C (-1764) * X + C (-37632) * X * X + C (6144) * X * X * X := by
  have h := key1 G hP h0
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem keyC2 (G : ℚ⟦X⟧) (hk : (-2520 * X * G + 136320 * X ^ 2 * G - 1118208 * X ^ 3 * G - 196608 * X ^ 4 * G + 378 * X * (derivative ℚ G) - 122256 * X ^ 2 * (derivative ℚ G) + 2913024 * X ^ 3 * (derivative ℚ G) - 23470080 * X ^ 4 * (derivative ℚ G) - 6684672 * X ^ 5 * (derivative ℚ G) + 3402 * X ^ 2 * (derivative ℚ (derivative ℚ G)) - 223632 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 4405248 * X ^ 4 * (derivative ℚ (derivative ℚ G)) - 25092096 * X ^ 5 * (derivative ℚ (derivative ℚ G)) - 9437184 * X ^ 6 * (derivative ℚ (derivative ℚ G)) + 1701 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 74448 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 1036800 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 4366336 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 2097152 * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) = (-1764 * X - 37632 * X ^ 2 + 6144 * X ^ 3 : ℚ⟦X⟧)) :
    G * X * C (-120) +
      G * X * X * C (21120) +
      (derivative ℚ G) * X * C (18) +
      (derivative ℚ G) * X * X * C (-14640) +
      (derivative ℚ G) * X * X * X * C (1954560) +
      (derivative ℚ (derivative ℚ G)) * X * X * C (402) +
      (derivative ℚ (derivative ℚ G)) * X * X * X * C (-268800) +
      (derivative ℚ (derivative ℚ G)) * X * X * X * X * C (7000320) +
      (derivative ℚ (derivative ℚ (derivative ℚ G))) * X * X * X * C (4209) +
      (derivative ℚ (derivative ℚ (derivative ℚ G))) * X * X * X * X * C (-428080) +
      (derivative ℚ (derivative ℚ (derivative ℚ G))) * X * X * X * X * X * C (5501440) +
      (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) * X * X * X * X * C (3672) +
      (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) * X * X * X * X * X * C (-160800) +
      (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) * X * X * X * X * X * X * C (1323008) +
      (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) * X * X * X * X * X * C (594) +
      (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) * X * X * X * X * X * X * C (-15136) +
      (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))))) * X * X * X * X * X * X * X * C (90112) =
      C (-84) * X := by
  have h := key2 G hk
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem r1_4 (G : ℚ⟦X⟧) (hP : (1 + 2 * G - 2 * G ^ 3 - G ^ 4 + 16 * X * G ^ 4 : ℚ⟦X⟧) = 0) (h0 : constantCoeff G = (1 : ℚ)) :
    189 * ((4 : ℕ) : ℚ) * (3 * ((4 : ℕ) : ℚ) - 1) * (3 * ((4 : ℕ) : ℚ) - 2) * coeff (4) G +
        72 * (-1034 * ((4 : ℕ) : ℚ) ^ 3 + 3098 * ((4 : ℕ) : ℚ) ^ 2 - 3754 * ((4 : ℕ) : ℚ) + 1655) * coeff (4 - 1) G +
        384 * (2700 * ((4 : ℕ) : ℚ) ^ 3 - 12828 * ((4 : ℕ) : ℚ) ^ 2 + 20426 * ((4 : ℕ) : ℚ) - 10785) * coeff (4 - 2) G +
        4096 * (-1066 * ((4 : ℕ) : ℚ) ^ 3 + 6666 * ((4 : ℕ) : ℚ) ^ 2 - 12950 * ((4 : ℕ) : ℚ) + 7365) * coeff (4 - 3) G -
        65536 * (4 * ((4 : ℕ) : ℚ) - 15) * (2 * ((4 : ℕ) : ℚ) - 7) * (4 * ((4 : ℕ) : ℚ) - 13) * coeff (4 - 4) G = 0 := by
  have h := congrArg (coeff (0 + 1 + 1 + 1 + 1)) (keyC1 G hP h0)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative, PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_mul_X] at h
  norm_num at h ⊢
  linear_combination h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem r1_5 (G : ℚ⟦X⟧) (hP : (1 + 2 * G - 2 * G ^ 3 - G ^ 4 + 16 * X * G ^ 4 : ℚ⟦X⟧) = 0) (h0 : constantCoeff G = (1 : ℚ)) :
    189 * ((5 : ℕ) : ℚ) * (3 * ((5 : ℕ) : ℚ) - 1) * (3 * ((5 : ℕ) : ℚ) - 2) * coeff (5) G +
        72 * (-1034 * ((5 : ℕ) : ℚ) ^ 3 + 3098 * ((5 : ℕ) : ℚ) ^ 2 - 3754 * ((5 : ℕ) : ℚ) + 1655) * coeff (5 - 1) G +
        384 * (2700 * ((5 : ℕ) : ℚ) ^ 3 - 12828 * ((5 : ℕ) : ℚ) ^ 2 + 20426 * ((5 : ℕ) : ℚ) - 10785) * coeff (5 - 2) G +
        4096 * (-1066 * ((5 : ℕ) : ℚ) ^ 3 + 6666 * ((5 : ℕ) : ℚ) ^ 2 - 12950 * ((5 : ℕ) : ℚ) + 7365) * coeff (5 - 3) G -
        65536 * (4 * ((5 : ℕ) : ℚ) - 15) * (2 * ((5 : ℕ) : ℚ) - 7) * (4 * ((5 : ℕ) : ℚ) - 13) * coeff (5 - 4) G = 0 := by
  have h := congrArg (coeff (0 + 1 + 1 + 1 + 1 + 1)) (keyC1 G hP h0)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative, PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_mul_X] at h
  norm_num at h ⊢
  linear_combination h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem r1_6 (G : ℚ⟦X⟧) (hP : (1 + 2 * G - 2 * G ^ 3 - G ^ 4 + 16 * X * G ^ 4 : ℚ⟦X⟧) = 0) (h0 : constantCoeff G = (1 : ℚ)) :
    189 * ((6 : ℕ) : ℚ) * (3 * ((6 : ℕ) : ℚ) - 1) * (3 * ((6 : ℕ) : ℚ) - 2) * coeff (6) G +
        72 * (-1034 * ((6 : ℕ) : ℚ) ^ 3 + 3098 * ((6 : ℕ) : ℚ) ^ 2 - 3754 * ((6 : ℕ) : ℚ) + 1655) * coeff (6 - 1) G +
        384 * (2700 * ((6 : ℕ) : ℚ) ^ 3 - 12828 * ((6 : ℕ) : ℚ) ^ 2 + 20426 * ((6 : ℕ) : ℚ) - 10785) * coeff (6 - 2) G +
        4096 * (-1066 * ((6 : ℕ) : ℚ) ^ 3 + 6666 * ((6 : ℕ) : ℚ) ^ 2 - 12950 * ((6 : ℕ) : ℚ) + 7365) * coeff (6 - 3) G -
        65536 * (4 * ((6 : ℕ) : ℚ) - 15) * (2 * ((6 : ℕ) : ℚ) - 7) * (4 * ((6 : ℕ) : ℚ) - 13) * coeff (6 - 4) G = 0 := by
  have h := congrArg (coeff (0 + 1 + 1 + 1 + 1 + 1 + 1)) (keyC1 G hP h0)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative, PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_mul_X] at h
  norm_num at h ⊢
  linear_combination h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem r1_gen (G : ℚ⟦X⟧) (hP : (1 + 2 * G - 2 * G ^ 3 - G ^ 4 + 16 * X * G ^ 4 : ℚ⟦X⟧) = 0) (h0 : constantCoeff G = (1 : ℚ)) (m : ℕ) :
    189 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) * (3 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 1) * (3 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 2) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1) G +
        72 * (-1034 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) ^ 3 + 3098 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) ^ 2 - 3754 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) + 1655) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 1) G +
        384 * (2700 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) ^ 3 - 12828 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) ^ 2 + 20426 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 10785) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 2) G +
        4096 * (-1066 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) ^ 3 + 6666 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) ^ 2 - 12950 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) + 7365) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 3) G -
        65536 * (4 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 15) * (2 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 7) * (4 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 13) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 4) G = 0 := by
  have e1 : m + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 1 = m + 1 + 1 + 1 + 1 + 1 + 1 := rfl
  have e2 : m + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 2 = m + 1 + 1 + 1 + 1 + 1 := rfl
  have e3 : m + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 3 = m + 1 + 1 + 1 + 1 := rfl
  have e4 : m + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 4 = m + 1 + 1 + 1 := rfl
  rw [e1, e2, e3, e4]
  have h := congrArg (coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1)) (keyC1 G hP h0)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative, PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_mul_X] at h
  push_cast at h ⊢
  ring_nf at h ⊢
  linear_combination h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem r2_2 (G : ℚ⟦X⟧) (hk : (-2520 * X * G + 136320 * X ^ 2 * G - 1118208 * X ^ 3 * G - 196608 * X ^ 4 * G + 378 * X * (derivative ℚ G) - 122256 * X ^ 2 * (derivative ℚ G) + 2913024 * X ^ 3 * (derivative ℚ G) - 23470080 * X ^ 4 * (derivative ℚ G) - 6684672 * X ^ 5 * (derivative ℚ G) + 3402 * X ^ 2 * (derivative ℚ (derivative ℚ G)) - 223632 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 4405248 * X ^ 4 * (derivative ℚ (derivative ℚ G)) - 25092096 * X ^ 5 * (derivative ℚ (derivative ℚ G)) - 9437184 * X ^ 6 * (derivative ℚ (derivative ℚ G)) + 1701 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 74448 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 1036800 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 4366336 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 2097152 * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) = (-1764 * X - 37632 * X ^ 2 + 6144 * X ^ 3 : ℚ⟦X⟧)) :
    3 * ((2 : ℕ) : ℚ) * (3 * ((2 : ℕ) : ℚ) - 1) * (3 * ((2 : ℕ) : ℚ) - 2) * (22 * ((2 : ℕ) : ℚ) ^ 2 - 62 * ((2 : ℕ) : ℚ) + 43) * coeff (2) G +
        8 * (-1892 * ((2 : ℕ) : ℚ) ^ 5 + 8280 * ((2 : ℕ) : ℚ) ^ 4 - 13330 * ((2 : ℕ) : ℚ) ^ 3 + 9660 * ((2 : ℕ) : ℚ) ^ 2 - 3048 * ((2 : ℕ) : ℚ) + 315) *
          coeff (2 - 1) G +
        128 * (4 * ((2 : ℕ) : ℚ) - 7) * (2 * ((2 : ℕ) : ℚ) - 3) * (4 * ((2 : ℕ) : ℚ) - 5) * (22 * ((2 : ℕ) : ℚ) ^ 2 - 18 * ((2 : ℕ) : ℚ) + 3) * coeff (2 - 2) G = 0 := by
  have h := congrArg (coeff (0 + 1 + 1)) (keyC2 G hk)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative, PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_mul_X] at h
  norm_num at h ⊢
  linear_combination h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem r2_3 (G : ℚ⟦X⟧) (hk : (-2520 * X * G + 136320 * X ^ 2 * G - 1118208 * X ^ 3 * G - 196608 * X ^ 4 * G + 378 * X * (derivative ℚ G) - 122256 * X ^ 2 * (derivative ℚ G) + 2913024 * X ^ 3 * (derivative ℚ G) - 23470080 * X ^ 4 * (derivative ℚ G) - 6684672 * X ^ 5 * (derivative ℚ G) + 3402 * X ^ 2 * (derivative ℚ (derivative ℚ G)) - 223632 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 4405248 * X ^ 4 * (derivative ℚ (derivative ℚ G)) - 25092096 * X ^ 5 * (derivative ℚ (derivative ℚ G)) - 9437184 * X ^ 6 * (derivative ℚ (derivative ℚ G)) + 1701 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 74448 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 1036800 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 4366336 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 2097152 * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) = (-1764 * X - 37632 * X ^ 2 + 6144 * X ^ 3 : ℚ⟦X⟧)) :
    3 * ((3 : ℕ) : ℚ) * (3 * ((3 : ℕ) : ℚ) - 1) * (3 * ((3 : ℕ) : ℚ) - 2) * (22 * ((3 : ℕ) : ℚ) ^ 2 - 62 * ((3 : ℕ) : ℚ) + 43) * coeff (3) G +
        8 * (-1892 * ((3 : ℕ) : ℚ) ^ 5 + 8280 * ((3 : ℕ) : ℚ) ^ 4 - 13330 * ((3 : ℕ) : ℚ) ^ 3 + 9660 * ((3 : ℕ) : ℚ) ^ 2 - 3048 * ((3 : ℕ) : ℚ) + 315) *
          coeff (3 - 1) G +
        128 * (4 * ((3 : ℕ) : ℚ) - 7) * (2 * ((3 : ℕ) : ℚ) - 3) * (4 * ((3 : ℕ) : ℚ) - 5) * (22 * ((3 : ℕ) : ℚ) ^ 2 - 18 * ((3 : ℕ) : ℚ) + 3) * coeff (3 - 2) G = 0 := by
  have h := congrArg (coeff (0 + 1 + 1 + 1)) (keyC2 G hk)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative, PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_mul_X] at h
  norm_num at h ⊢
  linear_combination h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem r2_4 (G : ℚ⟦X⟧) (hk : (-2520 * X * G + 136320 * X ^ 2 * G - 1118208 * X ^ 3 * G - 196608 * X ^ 4 * G + 378 * X * (derivative ℚ G) - 122256 * X ^ 2 * (derivative ℚ G) + 2913024 * X ^ 3 * (derivative ℚ G) - 23470080 * X ^ 4 * (derivative ℚ G) - 6684672 * X ^ 5 * (derivative ℚ G) + 3402 * X ^ 2 * (derivative ℚ (derivative ℚ G)) - 223632 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 4405248 * X ^ 4 * (derivative ℚ (derivative ℚ G)) - 25092096 * X ^ 5 * (derivative ℚ (derivative ℚ G)) - 9437184 * X ^ 6 * (derivative ℚ (derivative ℚ G)) + 1701 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 74448 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 1036800 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 4366336 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 2097152 * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) = (-1764 * X - 37632 * X ^ 2 + 6144 * X ^ 3 : ℚ⟦X⟧)) :
    3 * ((4 : ℕ) : ℚ) * (3 * ((4 : ℕ) : ℚ) - 1) * (3 * ((4 : ℕ) : ℚ) - 2) * (22 * ((4 : ℕ) : ℚ) ^ 2 - 62 * ((4 : ℕ) : ℚ) + 43) * coeff (4) G +
        8 * (-1892 * ((4 : ℕ) : ℚ) ^ 5 + 8280 * ((4 : ℕ) : ℚ) ^ 4 - 13330 * ((4 : ℕ) : ℚ) ^ 3 + 9660 * ((4 : ℕ) : ℚ) ^ 2 - 3048 * ((4 : ℕ) : ℚ) + 315) *
          coeff (4 - 1) G +
        128 * (4 * ((4 : ℕ) : ℚ) - 7) * (2 * ((4 : ℕ) : ℚ) - 3) * (4 * ((4 : ℕ) : ℚ) - 5) * (22 * ((4 : ℕ) : ℚ) ^ 2 - 18 * ((4 : ℕ) : ℚ) + 3) * coeff (4 - 2) G = 0 := by
  have h := congrArg (coeff (0 + 1 + 1 + 1 + 1)) (keyC2 G hk)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative, PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_mul_X] at h
  norm_num at h ⊢
  linear_combination h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem r2_5 (G : ℚ⟦X⟧) (hk : (-2520 * X * G + 136320 * X ^ 2 * G - 1118208 * X ^ 3 * G - 196608 * X ^ 4 * G + 378 * X * (derivative ℚ G) - 122256 * X ^ 2 * (derivative ℚ G) + 2913024 * X ^ 3 * (derivative ℚ G) - 23470080 * X ^ 4 * (derivative ℚ G) - 6684672 * X ^ 5 * (derivative ℚ G) + 3402 * X ^ 2 * (derivative ℚ (derivative ℚ G)) - 223632 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 4405248 * X ^ 4 * (derivative ℚ (derivative ℚ G)) - 25092096 * X ^ 5 * (derivative ℚ (derivative ℚ G)) - 9437184 * X ^ 6 * (derivative ℚ (derivative ℚ G)) + 1701 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 74448 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 1036800 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 4366336 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 2097152 * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) = (-1764 * X - 37632 * X ^ 2 + 6144 * X ^ 3 : ℚ⟦X⟧)) :
    3 * ((5 : ℕ) : ℚ) * (3 * ((5 : ℕ) : ℚ) - 1) * (3 * ((5 : ℕ) : ℚ) - 2) * (22 * ((5 : ℕ) : ℚ) ^ 2 - 62 * ((5 : ℕ) : ℚ) + 43) * coeff (5) G +
        8 * (-1892 * ((5 : ℕ) : ℚ) ^ 5 + 8280 * ((5 : ℕ) : ℚ) ^ 4 - 13330 * ((5 : ℕ) : ℚ) ^ 3 + 9660 * ((5 : ℕ) : ℚ) ^ 2 - 3048 * ((5 : ℕ) : ℚ) + 315) *
          coeff (5 - 1) G +
        128 * (4 * ((5 : ℕ) : ℚ) - 7) * (2 * ((5 : ℕ) : ℚ) - 3) * (4 * ((5 : ℕ) : ℚ) - 5) * (22 * ((5 : ℕ) : ℚ) ^ 2 - 18 * ((5 : ℕ) : ℚ) + 3) * coeff (5 - 2) G = 0 := by
  have h := congrArg (coeff (0 + 1 + 1 + 1 + 1 + 1)) (keyC2 G hk)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative, PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_mul_X] at h
  norm_num at h ⊢
  linear_combination h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem r2_6 (G : ℚ⟦X⟧) (hk : (-2520 * X * G + 136320 * X ^ 2 * G - 1118208 * X ^ 3 * G - 196608 * X ^ 4 * G + 378 * X * (derivative ℚ G) - 122256 * X ^ 2 * (derivative ℚ G) + 2913024 * X ^ 3 * (derivative ℚ G) - 23470080 * X ^ 4 * (derivative ℚ G) - 6684672 * X ^ 5 * (derivative ℚ G) + 3402 * X ^ 2 * (derivative ℚ (derivative ℚ G)) - 223632 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 4405248 * X ^ 4 * (derivative ℚ (derivative ℚ G)) - 25092096 * X ^ 5 * (derivative ℚ (derivative ℚ G)) - 9437184 * X ^ 6 * (derivative ℚ (derivative ℚ G)) + 1701 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 74448 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 1036800 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 4366336 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 2097152 * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) = (-1764 * X - 37632 * X ^ 2 + 6144 * X ^ 3 : ℚ⟦X⟧)) :
    3 * ((6 : ℕ) : ℚ) * (3 * ((6 : ℕ) : ℚ) - 1) * (3 * ((6 : ℕ) : ℚ) - 2) * (22 * ((6 : ℕ) : ℚ) ^ 2 - 62 * ((6 : ℕ) : ℚ) + 43) * coeff (6) G +
        8 * (-1892 * ((6 : ℕ) : ℚ) ^ 5 + 8280 * ((6 : ℕ) : ℚ) ^ 4 - 13330 * ((6 : ℕ) : ℚ) ^ 3 + 9660 * ((6 : ℕ) : ℚ) ^ 2 - 3048 * ((6 : ℕ) : ℚ) + 315) *
          coeff (6 - 1) G +
        128 * (4 * ((6 : ℕ) : ℚ) - 7) * (2 * ((6 : ℕ) : ℚ) - 3) * (4 * ((6 : ℕ) : ℚ) - 5) * (22 * ((6 : ℕ) : ℚ) ^ 2 - 18 * ((6 : ℕ) : ℚ) + 3) * coeff (6 - 2) G = 0 := by
  have h := congrArg (coeff (0 + 1 + 1 + 1 + 1 + 1 + 1)) (keyC2 G hk)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative, PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_mul_X] at h
  norm_num at h ⊢
  linear_combination h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem r2_gen (G : ℚ⟦X⟧) (hk : (-2520 * X * G + 136320 * X ^ 2 * G - 1118208 * X ^ 3 * G - 196608 * X ^ 4 * G + 378 * X * (derivative ℚ G) - 122256 * X ^ 2 * (derivative ℚ G) + 2913024 * X ^ 3 * (derivative ℚ G) - 23470080 * X ^ 4 * (derivative ℚ G) - 6684672 * X ^ 5 * (derivative ℚ G) + 3402 * X ^ 2 * (derivative ℚ (derivative ℚ G)) - 223632 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 4405248 * X ^ 4 * (derivative ℚ (derivative ℚ G)) - 25092096 * X ^ 5 * (derivative ℚ (derivative ℚ G)) - 9437184 * X ^ 6 * (derivative ℚ (derivative ℚ G)) + 1701 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 74448 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 1036800 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 4366336 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 2097152 * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) = (-1764 * X - 37632 * X ^ 2 + 6144 * X ^ 3 : ℚ⟦X⟧)) (m : ℕ) :
    3 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) * (3 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 1) * (3 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 2) * (22 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) ^ 2 - 62 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) + 43) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1) G +
        8 * (-1892 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) ^ 5 + 8280 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) ^ 4 - 13330 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) ^ 3 + 9660 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) ^ 2 - 3048 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) + 315) *
          coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 1) G +
        128 * (4 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 7) * (2 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 3) * (4 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) - 5) * (22 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) ^ 2 - 18 * ((m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℚ) + 3) * coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 2) G = 0 := by
  have e1 : m + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 1 = m + 1 + 1 + 1 + 1 + 1 + 1 := rfl
  have e2 : m + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 2 = m + 1 + 1 + 1 + 1 + 1 := rfl
  rw [e1, e2]
  have h := congrArg (coeff (m + 1 + 1 + 1 + 1 + 1 + 1 + 1)) (keyC2 G hk)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative, PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_mul_X] at h
  push_cast at h ⊢
  ring_nf at h ⊢
  linear_combination h

end A107026Aux

open A107026Aux in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a107026.main := by
  intro T G hT hG
  have hT0 : constantCoeff T = 1 := by
    have h := congrArg constantCoeff hT
    simpa using h
  have h0 : constantCoeff G = (1 : ℚ) := by
    have h := congrArg constantCoeff hG
    simp only [map_mul, map_sub, hT0, map_ofNat] at h
    linear_combination h
  have hP : (1 + 2 * G - 2 * G ^ 3 - G ^ 4 + 16 * X * G ^ 4 : ℚ⟦X⟧) = 0 := by
    linear_combination (-(1 + G) ^ 4) * hT + (-((1 + G) ^ 3 - X * ((T * (1 + G) - 2 * G) ^ 3 + 8 * G * (T * (1 + G) - 2 * G) ^ 2 + 24 * G ^ 2 * (T * (1 + G) - 2 * G) + 32 * G ^ 3))) * hG
  have hk : (-2520 * X * G + 136320 * X ^ 2 * G - 1118208 * X ^ 3 * G - 196608 * X ^ 4 * G + 378 * X * (derivative ℚ G) - 122256 * X ^ 2 * (derivative ℚ G) + 2913024 * X ^ 3 * (derivative ℚ G) - 23470080 * X ^ 4 * (derivative ℚ G) - 6684672 * X ^ 5 * (derivative ℚ G) + 3402 * X ^ 2 * (derivative ℚ (derivative ℚ G)) - 223632 * X ^ 3 * (derivative ℚ (derivative ℚ G)) + 4405248 * X ^ 4 * (derivative ℚ (derivative ℚ G)) - 25092096 * X ^ 5 * (derivative ℚ (derivative ℚ G)) - 9437184 * X ^ 6 * (derivative ℚ (derivative ℚ G)) + 1701 * X ^ 3 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 74448 * X ^ 4 * (derivative ℚ (derivative ℚ (derivative ℚ G))) + 1036800 * X ^ 5 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 4366336 * X ^ 6 * (derivative ℚ (derivative ℚ (derivative ℚ G))) - 2097152 * X ^ 7 * (derivative ℚ (derivative ℚ (derivative ℚ G))) : ℚ⟦X⟧) = (-1764 * X - 37632 * X ^ 2 + 6144 * X ^ 3 : ℚ⟦X⟧) := key1 G hP h0
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rcases (by omega : n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n) with rfl | rfl | rfl | h7
    · exact r1_4 G hP h0
    · exact r1_5 G hP h0
    · exact r1_6 G hP h0
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 + 1 + 1 + 1 + 1 := ⟨n - 7, by omega⟩
      exact r1_gen G hP h0 m
  · rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n) with rfl | rfl | rfl | rfl | rfl | h7
    · exact r2_2 G hk
    · exact r2_3 G hk
    · exact r2_4 G hk
    · exact r2_5 G hk
    · exact r2_6 G hk
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 + 1 + 1 + 1 + 1 := ⟨n - 7, by omega⟩
      exact r2_gen G hk m
