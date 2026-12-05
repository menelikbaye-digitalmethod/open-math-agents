import OMAReductions.R_oeis_a235187_R1

open OMA.S_oeis_a235187

private def eligible (p : ℕ) : Bool :=
  if p ≤ 120 then decide (p.Prime)
  else decide (p ≤ 14400 ∧ p.gcd (Nat.factorial 120) = 1)

private theorem eligible_sound {p : ℕ} (h : eligible p = true) : p.Prime := by
  unfold eligible at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hp
    obtain ⟨hle, hgcd⟩ : p ≤ 14400 ∧ p.gcd (Nat.factorial 120) = 1 := of_decide_eq_true h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro m htwo hsmall hdvd
    have hs : p.sqrt < 121 := Nat.sqrt_lt.mpr (by omega)
    have hfac : m ∣ Nat.factorial 120 := Nat.dvd_factorial (by omega) (by omega)
    have hdiv := Nat.dvd_gcd hdvd hfac
    rw [hgcd, Nat.dvd_one] at hdiv
    omega


private def primeTest (n : ℕ) := if n ≤ 14400 then eligible n else decide n.Prime

private theorem primeTest_iff (n : ℕ) : primeTest n = true ↔ n.Prime := by
  unfold primeTest
  split
  · rename_i hbound
    refine ⟨eligible_sound, fun hp => ?_⟩
    unfold eligible
    split
    · exact decide_eq_true hp
    · rename_i hlarge
      have hc := (Nat.coprime_factorial_iff hp.ne_one).mpr
        (show 120 < n.minFac by rw [hp.minFac_eq]; omega)
      exact decide_eq_true ⟨hbound, hc⟩
  · simp

private theorem count_same {p q : ℕ → Prop} [dp : DecidablePred p] [dq : DecidablePred q]
    (h : p = q) (n : ℕ) : Nat.count p n = Nat.count q n := by
  subst q
  cases Subsingleton.elim dp dq
  rfl

-- Count primes in adjacent intervals to certify the sparse table of prime indices.
private theorem count_step (a d c e : ℕ) (h : Nat.count Nat.Prime a = c)
    (h' : c + Nat.count (fun k => primeTest (a+k) = true) d = e) :
    Nat.count Nat.Prime (a+d) = e  := by
  rw [Nat.count_add, h]
  have he : (fun k => Nat.Prime (a+k)) = (fun k => primeTest (a+k) = true) :=
    funext fun k => propext (primeTest_iff _).symm
  rw [count_same he d, h']

private theorem count_0 : Nat.count Nat.Prime 0 = 0 := rfl
private theorem count_5 : Nat.count Nat.Prime 5 = 2 :=
  count_step 0 5 0 2 count_0 (by decide +kernel)
private theorem count_11 : Nat.count Nat.Prime 11 = 4 :=
  count_step 5 6 2 4 count_5 (by decide +kernel)
private theorem count_17 : Nat.count Nat.Prime 17 = 6 :=
  count_step 11 6 4 6 count_11 (by decide +kernel)
private theorem count_31 : Nat.count Nat.Prime 31 = 10 :=
  count_step 17 14 6 10 count_17 (by decide +kernel)
private theorem count_41 : Nat.count Nat.Prime 41 = 12 :=
  count_step 31 10 10 12 count_31 (by decide +kernel)
private theorem count_59 : Nat.count Nat.Prime 59 = 16 :=
  count_step 41 18 12 16 count_41 (by decide +kernel)
private theorem count_67 : Nat.count Nat.Prime 67 = 18 :=
  count_step 59 8 16 18 count_59 (by decide +kernel)
private theorem count_83 : Nat.count Nat.Prime 83 = 22 :=
  count_step 67 16 18 22 count_67 (by decide +kernel)
private theorem count_100 : Nat.count Nat.Prime 100 = 25 :=
  count_step 83 17 22 25 count_83 (by decide +kernel)
private theorem count_109 : Nat.count Nat.Prime 109 = 28 :=
  count_step 100 9 25 28 count_100 (by decide +kernel)
private theorem count_127 : Nat.count Nat.Prime 127 = 30 :=
  count_step 109 18 28 30 count_109 (by decide +kernel)
private theorem count_157 : Nat.count Nat.Prime 157 = 36 :=
  count_step 127 30 30 36 count_127 (by decide +kernel)
private theorem count_179 : Nat.count Nat.Prime 179 = 40 :=
  count_step 157 22 36 40 count_157 (by decide +kernel)
private theorem count_191 : Nat.count Nat.Prime 191 = 42 :=
  count_step 179 12 40 42 count_179 (by decide +kernel)
private theorem count_200 : Nat.count Nat.Prime 200 = 46 :=
  count_step 191 9 42 46 count_191 (by decide +kernel)
private theorem count_211 : Nat.count Nat.Prime 211 = 46 :=
  count_step 200 11 46 46 count_200 (by decide +kernel)
private theorem count_241 : Nat.count Nat.Prime 241 = 52 :=
  count_step 211 30 46 52 count_211 (by decide +kernel)
private theorem count_277 : Nat.count Nat.Prime 277 = 58 :=
  count_step 241 36 52 58 count_241 (by decide +kernel)
private theorem count_283 : Nat.count Nat.Prime 283 = 60 :=
  count_step 277 6 58 60 count_277 (by decide +kernel)
private theorem count_300 : Nat.count Nat.Prime 300 = 62 :=
  count_step 283 17 60 62 count_283 (by decide +kernel)
private theorem count_331 : Nat.count Nat.Prime 331 = 66 :=
  count_step 300 31 62 66 count_300 (by decide +kernel)
private theorem count_353 : Nat.count Nat.Prime 353 = 70 :=
  count_step 331 22 66 70 count_331 (by decide +kernel)
private theorem count_367 : Nat.count Nat.Prime 367 = 72 :=
  count_step 353 14 70 72 count_353 (by decide +kernel)
private theorem count_400 : Nat.count Nat.Prime 400 = 78 :=
  count_step 367 33 72 78 count_367 (by decide +kernel)
private theorem count_401 : Nat.count Nat.Prime 401 = 78 :=
  count_step 400 1 78 78 count_400 (by decide +kernel)
private theorem count_431 : Nat.count Nat.Prime 431 = 82 :=
  count_step 401 30 78 82 count_401 (by decide +kernel)
private theorem count_461 : Nat.count Nat.Prime 461 = 88 :=
  count_step 431 30 82 88 count_431 (by decide +kernel)
private theorem count_500 : Nat.count Nat.Prime 500 = 95 :=
  count_step 461 39 88 95 count_461 (by decide +kernel)
private theorem count_509 : Nat.count Nat.Prime 509 = 96 :=
  count_step 500 9 95 96 count_500 (by decide +kernel)
private theorem count_547 : Nat.count Nat.Prime 547 = 100 :=
  count_step 509 38 96 100 count_509 (by decide +kernel)
private theorem count_563 : Nat.count Nat.Prime 563 = 102 :=
  count_step 547 16 100 102 count_547 (by decide +kernel)
private theorem count_587 : Nat.count Nat.Prime 587 = 106 :=
  count_step 563 24 102 106 count_563 (by decide +kernel)
private theorem count_599 : Nat.count Nat.Prime 599 = 108 :=
  count_step 587 12 106 108 count_587 (by decide +kernel)
private theorem count_600 : Nat.count Nat.Prime 600 = 109 :=
  count_step 599 1 108 109 count_599 (by decide +kernel)
private theorem count_617 : Nat.count Nat.Prime 617 = 112 :=
  count_step 600 17 109 112 count_600 (by decide +kernel)
private theorem count_700 : Nat.count Nat.Prime 700 = 125 :=
  count_step 617 83 112 125 count_617 (by decide +kernel)
private theorem count_709 : Nat.count Nat.Prime 709 = 126 :=
  count_step 700 9 125 126 count_700 (by decide +kernel)
private theorem count_739 : Nat.count Nat.Prime 739 = 130 :=
  count_step 709 30 126 130 count_709 (by decide +kernel)
private theorem count_773 : Nat.count Nat.Prime 773 = 136 :=
  count_step 739 34 130 136 count_739 (by decide +kernel)
private theorem count_797 : Nat.count Nat.Prime 797 = 138 :=
  count_step 773 24 136 138 count_773 (by decide +kernel)
private theorem count_800 : Nat.count Nat.Prime 800 = 139 :=
  count_step 797 3 138 139 count_797 (by decide +kernel)
private theorem count_859 : Nat.count Nat.Prime 859 = 148 :=
  count_step 800 59 139 148 count_800 (by decide +kernel)
private theorem count_877 : Nat.count Nat.Prime 877 = 150 :=
  count_step 859 18 148 150 count_859 (by decide +kernel)
private theorem count_900 : Nat.count Nat.Prime 900 = 154 :=
  count_step 877 23 150 154 count_877 (by decide +kernel)
private theorem count_919 : Nat.count Nat.Prime 919 = 156 :=
  count_step 900 19 154 156 count_900 (by decide +kernel)
private theorem count_967 : Nat.count Nat.Prime 967 = 162 :=
  count_step 919 48 156 162 count_919 (by decide +kernel)
private theorem count_991 : Nat.count Nat.Prime 991 = 166 :=
  count_step 967 24 162 166 count_967 (by decide +kernel)
private theorem count_1000 : Nat.count Nat.Prime 1000 = 168 :=
  count_step 991 9 166 168 count_991 (by decide +kernel)
private theorem count_1063 : Nat.count Nat.Prime 1063 = 178 :=
  count_step 1000 63 168 178 count_1000 (by decide +kernel)
private theorem count_1087 : Nat.count Nat.Prime 1087 = 180 :=
  count_step 1063 24 178 180 count_1063 (by decide +kernel)
private theorem count_1100 : Nat.count Nat.Prime 1100 = 184 :=
  count_step 1087 13 180 184 count_1087 (by decide +kernel)
private theorem count_1153 : Nat.count Nat.Prime 1153 = 190 :=
  count_step 1100 53 184 190 count_1100 (by decide +kernel)
private theorem count_1171 : Nat.count Nat.Prime 1171 = 192 :=
  count_step 1153 18 190 192 count_1153 (by decide +kernel)
private theorem count_1200 : Nat.count Nat.Prime 1200 = 196 :=
  count_step 1171 29 192 196 count_1171 (by decide +kernel)
private theorem count_1201 : Nat.count Nat.Prime 1201 = 196 :=
  count_step 1200 1 196 196 count_1200 (by decide +kernel)
private theorem count_1217 : Nat.count Nat.Prime 1217 = 198 :=
  count_step 1201 16 196 198 count_1201 (by decide +kernel)
private theorem count_1297 : Nat.count Nat.Prime 1297 = 210 :=
  count_step 1217 80 198 210 count_1217 (by decide +kernel)
private theorem count_1300 : Nat.count Nat.Prime 1300 = 211 :=
  count_step 1297 3 210 211 count_1297 (by decide +kernel)
private theorem count_1400 : Nat.count Nat.Prime 1400 = 222 :=
  count_step 1300 100 211 222 count_1300 (by decide +kernel)
private theorem count_1409 : Nat.count Nat.Prime 1409 = 222 :=
  count_step 1400 9 222 222 count_1400 (by decide +kernel)
private theorem count_1447 : Nat.count Nat.Prime 1447 = 228 :=
  count_step 1409 38 222 228 count_1409 (by decide +kernel)
private theorem count_1471 : Nat.count Nat.Prime 1471 = 232 :=
  count_step 1447 24 228 232 count_1447 (by decide +kernel)
private theorem count_1500 : Nat.count Nat.Prime 1500 = 239 :=
  count_step 1471 29 232 239 count_1471 (by decide +kernel)
private theorem count_1523 : Nat.count Nat.Prime 1523 = 240 :=
  count_step 1500 23 239 240 count_1500 (by decide +kernel)
private theorem count_1597 : Nat.count Nat.Prime 1597 = 250 :=
  count_step 1523 74 240 250 count_1523 (by decide +kernel)
private theorem count_1600 : Nat.count Nat.Prime 1600 = 251 :=
  count_step 1597 3 250 251 count_1597 (by decide +kernel)
private theorem count_1621 : Nat.count Nat.Prime 1621 = 256 :=
  count_step 1600 21 251 256 count_1600 (by decide +kernel)
private theorem count_1669 : Nat.count Nat.Prime 1669 = 262 :=
  count_step 1621 48 256 262 count_1621 (by decide +kernel)
private theorem count_1700 : Nat.count Nat.Prime 1700 = 266 :=
  count_step 1669 31 262 266 count_1669 (by decide +kernel)
private theorem count_1723 : Nat.count Nat.Prime 1723 = 268 :=
  count_step 1700 23 266 268 count_1700 (by decide +kernel)
private theorem count_1741 : Nat.count Nat.Prime 1741 = 270 :=
  count_step 1723 18 268 270 count_1723 (by decide +kernel)
private theorem count_1787 : Nat.count Nat.Prime 1787 = 276 :=
  count_step 1741 46 270 276 count_1741 (by decide +kernel)
private theorem count_1800 : Nat.count Nat.Prime 1800 = 278 :=
  count_step 1787 13 276 278 count_1787 (by decide +kernel)
private theorem count_1847 : Nat.count Nat.Prime 1847 = 282 :=
  count_step 1800 47 278 282 count_1800 (by decide +kernel)
private theorem count_1900 : Nat.count Nat.Prime 1900 = 290 :=
  count_step 1847 53 282 290 count_1847 (by decide +kernel)
private theorem count_2000 : Nat.count Nat.Prime 2000 = 303 :=
  count_step 1900 100 290 303 count_1900 (by decide +kernel)
private theorem count_2081 : Nat.count Nat.Prime 2081 = 312 :=
  count_step 2000 81 303 312 count_2000 (by decide +kernel)
private theorem count_2100 : Nat.count Nat.Prime 2100 = 317 :=
  count_step 2081 19 312 317 count_2081 (by decide +kernel)
private theorem count_2200 : Nat.count Nat.Prime 2200 = 327 :=
  count_step 2100 100 317 327 count_2100 (by decide +kernel)
private theorem count_2221 : Nat.count Nat.Prime 2221 = 330 :=
  count_step 2200 21 327 330 count_2200 (by decide +kernel)
private theorem count_2269 : Nat.count Nat.Prime 2269 = 336 :=
  count_step 2221 48 330 336 count_2221 (by decide +kernel)
private theorem count_2300 : Nat.count Nat.Prime 2300 = 342 :=
  count_step 2269 31 336 342 count_2269 (by decide +kernel)
private theorem count_2341 : Nat.count Nat.Prime 2341 = 346 :=
  count_step 2300 41 342 346 count_2300 (by decide +kernel)
private theorem count_2400 : Nat.count Nat.Prime 2400 = 357 :=
  count_step 2341 59 346 357 count_2341 (by decide +kernel)
private theorem count_2477 : Nat.count Nat.Prime 2477 = 366 :=
  count_step 2400 77 357 366 count_2400 (by decide +kernel)
private theorem count_2500 : Nat.count Nat.Prime 2500 = 367 :=
  count_step 2477 23 366 367 count_2477 (by decide +kernel)
private theorem count_2600 : Nat.count Nat.Prime 2600 = 378 :=
  count_step 2500 100 367 378 count_2500 (by decide +kernel)
private theorem count_2609 : Nat.count Nat.Prime 2609 = 378 :=
  count_step 2600 9 378 378 count_2600 (by decide +kernel)
private theorem count_2647 : Nat.count Nat.Prime 2647 = 382 :=
  count_step 2609 38 378 382 count_2609 (by decide +kernel)
private theorem count_2683 : Nat.count Nat.Prime 2683 = 388 :=
  count_step 2647 36 382 388 count_2647 (by decide +kernel)
private theorem count_2700 : Nat.count Nat.Prime 2700 = 393 :=
  count_step 2683 17 388 393 count_2683 (by decide +kernel)
private theorem count_2749 : Nat.count Nat.Prime 2749 = 400 :=
  count_step 2700 49 393 400 count_2700 (by decide +kernel)
private theorem count_2800 : Nat.count Nat.Prime 2800 = 407 :=
  count_step 2749 51 400 407 count_2749 (by decide +kernel)
private theorem count_2900 : Nat.count Nat.Prime 2900 = 419 :=
  count_step 2800 100 407 419 count_2800 (by decide +kernel)
private theorem count_2909 : Nat.count Nat.Prime 2909 = 420 :=
  count_step 2900 9 419 420 count_2900 (by decide +kernel)
private theorem count_3000 : Nat.count Nat.Prime 3000 = 430 :=
  count_step 2909 91 420 430 count_2909 (by decide +kernel)
private theorem count_3001 : Nat.count Nat.Prime 3001 = 430 :=
  count_step 3000 1 430 430 count_3000 (by decide +kernel)
private theorem count_3067 : Nat.count Nat.Prime 3067 = 438 :=
  count_step 3001 66 430 438 count_3001 (by decide +kernel)
private theorem count_3100 : Nat.count Nat.Prime 3100 = 442 :=
  count_step 3067 33 438 442 count_3067 (by decide +kernel)
private theorem count_3109 : Nat.count Nat.Prime 3109 = 442 :=
  count_step 3100 9 442 442 count_3100 (by decide +kernel)
private theorem count_3169 : Nat.count Nat.Prime 3169 = 448 :=
  count_step 3109 60 442 448 count_3109 (by decide +kernel)
private theorem count_3200 : Nat.count Nat.Prime 3200 = 452 :=
  count_step 3169 31 448 452 count_3169 (by decide +kernel)
private theorem count_3259 : Nat.count Nat.Prime 3259 = 460 :=
  count_step 3200 59 452 460 count_3200 (by decide +kernel)
private theorem count_3300 : Nat.count Nat.Prime 3300 = 463 :=
  count_step 3259 41 460 463 count_3259 (by decide +kernel)
private theorem count_3400 : Nat.count Nat.Prime 3400 = 478 :=
  count_step 3300 100 463 478 count_3300 (by decide +kernel)
private theorem count_3500 : Nat.count Nat.Prime 3500 = 489 :=
  count_step 3400 100 478 489 count_3400 (by decide +kernel)
private theorem count_3517 : Nat.count Nat.Prime 3517 = 490 :=
  count_step 3500 17 489 490 count_3500 (by decide +kernel)
private theorem count_3600 : Nat.count Nat.Prime 3600 = 503 :=
  count_step 3517 83 490 503 count_3517 (by decide +kernel)
private theorem count_3700 : Nat.count Nat.Prime 3700 = 516 :=
  count_step 3600 100 503 516 count_3600 (by decide +kernel)
private theorem count_3761 : Nat.count Nat.Prime 3761 = 522 :=
  count_step 3700 61 516 522 count_3700 (by decide +kernel)
private theorem count_3800 : Nat.count Nat.Prime 3800 = 528 :=
  count_step 3761 39 522 528 count_3761 (by decide +kernel)
private theorem count_3900 : Nat.count Nat.Prime 3900 = 539 :=
  count_step 3800 100 528 539 count_3800 (by decide +kernel)
private theorem count_4000 : Nat.count Nat.Prime 4000 = 550 :=
  count_step 3900 100 539 550 count_3900 (by decide +kernel)
private theorem count_4100 : Nat.count Nat.Prime 4100 = 565 :=
  count_step 4000 100 550 565 count_4000 (by decide +kernel)
private theorem count_4200 : Nat.count Nat.Prime 4200 = 574 :=
  count_step 4100 100 565 574 count_4100 (by decide +kernel)
private theorem count_4273 : Nat.count Nat.Prime 4273 = 586 :=
  count_step 4200 73 574 586 count_4200 (by decide +kernel)
private theorem count_4300 : Nat.count Nat.Prime 4300 = 590 :=
  count_step 4273 27 586 590 count_4273 (by decide +kernel)
private theorem count_4339 : Nat.count Nat.Prime 4339 = 592 :=
  count_step 4300 39 590 592 count_4300 (by decide +kernel)
private theorem count_4400 : Nat.count Nat.Prime 4400 = 599 :=
  count_step 4339 61 592 599 count_4339 (by decide +kernel)
private theorem count_4500 : Nat.count Nat.Prime 4500 = 610 :=
  count_step 4400 100 599 610 count_4400 (by decide +kernel)
private theorem count_4517 : Nat.count Nat.Prime 4517 = 612 :=
  count_step 4500 17 610 612 count_4500 (by decide +kernel)
private theorem count_4549 : Nat.count Nat.Prime 4549 = 616 :=
  count_step 4517 32 612 616 count_4517 (by decide +kernel)
private theorem count_4600 : Nat.count Nat.Prime 4600 = 622 :=
  count_step 4549 51 616 622 count_4549 (by decide +kernel)
private theorem count_4700 : Nat.count Nat.Prime 4700 = 634 :=
  count_step 4600 100 622 634 count_4600 (by decide +kernel)
private theorem count_4759 : Nat.count Nat.Prime 4759 = 640 :=
  count_step 4700 59 634 640 count_4700 (by decide +kernel)
private theorem count_4800 : Nat.count Nat.Prime 4800 = 646 :=
  count_step 4759 41 640 646 count_4759 (by decide +kernel)
private theorem count_4900 : Nat.count Nat.Prime 4900 = 654 :=
  count_step 4800 100 646 654 count_4800 (by decide +kernel)
private theorem count_5000 : Nat.count Nat.Prime 5000 = 669 :=
  count_step 4900 100 654 669 count_4900 (by decide +kernel)
private theorem count_5100 : Nat.count Nat.Prime 5100 = 681 :=
  count_step 5000 100 669 681 count_5000 (by decide +kernel)
private theorem count_5200 : Nat.count Nat.Prime 5200 = 692 :=
  count_step 5100 100 681 692 count_5100 (by decide +kernel)
private theorem count_5300 : Nat.count Nat.Prime 5300 = 702 :=
  count_step 5200 100 692 702 count_5200 (by decide +kernel)
private theorem count_5400 : Nat.count Nat.Prime 5400 = 712 :=
  count_step 5300 100 702 712 count_5300 (by decide +kernel)
private theorem count_5500 : Nat.count Nat.Prime 5500 = 725 :=
  count_step 5400 100 712 725 count_5400 (by decide +kernel)
private theorem count_5600 : Nat.count Nat.Prime 5600 = 738 :=
  count_step 5500 100 725 738 count_5500 (by decide +kernel)
private theorem count_5700 : Nat.count Nat.Prime 5700 = 750 :=
  count_step 5600 100 738 750 count_5600 (by decide +kernel)
private theorem count_5800 : Nat.count Nat.Prime 5800 = 760 :=
  count_step 5700 100 750 760 count_5700 (by decide +kernel)
private theorem count_5869 : Nat.count Nat.Prime 5869 = 772 :=
  count_step 5800 69 760 772 count_5800 (by decide +kernel)
private theorem count_5900 : Nat.count Nat.Prime 5900 = 776 :=
  count_step 5869 31 772 776 count_5869 (by decide +kernel)
private theorem count_6000 : Nat.count Nat.Prime 6000 = 783 :=
  count_step 5900 100 776 783 count_5900 (by decide +kernel)
private theorem count_6100 : Nat.count Nat.Prime 6100 = 795 :=
  count_step 6000 100 783 795 count_6000 (by decide +kernel)
private theorem count_6200 : Nat.count Nat.Prime 6200 = 806 :=
  count_step 6100 100 795 806 count_6100 (by decide +kernel)
private theorem count_6300 : Nat.count Nat.Prime 6300 = 819 :=
  count_step 6200 100 806 819 count_6200 (by decide +kernel)
private theorem count_6400 : Nat.count Nat.Prime 6400 = 834 :=
  count_step 6300 100 819 834 count_6300 (by decide +kernel)
private theorem count_6500 : Nat.count Nat.Prime 6500 = 842 :=
  count_step 6400 100 834 842 count_6400 (by decide +kernel)
private theorem count_6600 : Nat.count Nat.Prime 6600 = 853 :=
  count_step 6500 100 842 853 count_6500 (by decide +kernel)
private theorem count_6691 : Nat.count Nat.Prime 6691 = 862 :=
  count_step 6600 91 853 862 count_6600 (by decide +kernel)
private theorem count_6700 : Nat.count Nat.Prime 6700 = 863 :=
  count_step 6691 9 862 863 count_6691 (by decide +kernel)
private theorem count_6800 : Nat.count Nat.Prime 6800 = 875 :=
  count_step 6700 100 863 875 count_6700 (by decide +kernel)
private theorem count_6900 : Nat.count Nat.Prime 6900 = 887 :=
  count_step 6800 100 875 887 count_6800 (by decide +kernel)
private theorem count_7000 : Nat.count Nat.Prime 7000 = 900 :=
  count_step 6900 100 887 900 count_6900 (by decide +kernel)
private theorem count_7100 : Nat.count Nat.Prime 7100 = 909 :=
  count_step 7000 100 900 909 count_7000 (by decide +kernel)
private theorem count_7200 : Nat.count Nat.Prime 7200 = 919 :=
  count_step 7100 100 909 919 count_7100 (by decide +kernel)
private theorem count_7300 : Nat.count Nat.Prime 7300 = 930 :=
  count_step 7200 100 919 930 count_7200 (by decide +kernel)
private theorem count_7400 : Nat.count Nat.Prime 7400 = 939 :=
  count_step 7300 100 930 939 count_7300 (by decide +kernel)
private theorem count_7417 : Nat.count Nat.Prime 7417 = 940 :=
  count_step 7400 17 939 940 count_7400 (by decide +kernel)
private theorem count_7500 : Nat.count Nat.Prime 7500 = 950 :=
  count_step 7417 83 940 950 count_7417 (by decide +kernel)
private theorem count_7600 : Nat.count Nat.Prime 7600 = 965 :=
  count_step 7500 100 950 965 count_7500 (by decide +kernel)
private theorem count_7700 : Nat.count Nat.Prime 7700 = 977 :=
  count_step 7600 100 965 977 count_7600 (by decide +kernel)
private theorem count_7800 : Nat.count Nat.Prime 7800 = 987 :=
  count_step 7700 100 977 987 count_7700 (by decide +kernel)
private theorem count_7900 : Nat.count Nat.Prime 7900 = 997 :=
  count_step 7800 100 987 997 count_7800 (by decide +kernel)
private theorem count_8000 : Nat.count Nat.Prime 8000 = 1007 :=
  count_step 7900 100 997 1007 count_7900 (by decide +kernel)
private theorem count_8100 : Nat.count Nat.Prime 8100 = 1018 :=
  count_step 8000 100 1007 1018 count_8000 (by decide +kernel)
private theorem count_8101 : Nat.count Nat.Prime 8101 = 1018 :=
  count_step 8100 1 1018 1018 count_8100 (by decide +kernel)

private def small (i : ℕ) : ℕ := 6964059894201445667874927405765884129845063739758925823276023297307325451208495753183707336221891781149260643834413707393123465349355694135038662110355369852827217613171460605399435907006906576878588105148950807932960652568332555623983045202154499 / 1024^i % 1024

private def large (i : ℕ) : ℕ := 781938518674777629298321694447854462006622040277496554591118026845007875987045239759959777997143345922078773650162359572958038393860565232072569857246729409733048834643575774239291591207105537389361877687471351985681685076214095901857746782402369407223321833983633201321183046378252468170103748628144106038487060853121029 / 8192^i % 8192

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem index_sound (i : Fin 82) : pr (small i.val) = large i.val := by
  fin_cases i
  · change Nat.nth Nat.Prime 2 = 5
    rw [← count_5]
    exact Nat.nth_count (eligible_sound (p := 5) (by decide +kernel))
  · change Nat.nth Nat.Prime 4 = 11
    rw [← count_11]
    exact Nat.nth_count (eligible_sound (p := 11) (by decide +kernel))
  · change Nat.nth Nat.Prime 6 = 17
    rw [← count_17]
    exact Nat.nth_count (eligible_sound (p := 17) (by decide +kernel))
  · change Nat.nth Nat.Prime 10 = 31
    rw [← count_31]
    exact Nat.nth_count (eligible_sound (p := 31) (by decide +kernel))
  · change Nat.nth Nat.Prime 12 = 41
    rw [← count_41]
    exact Nat.nth_count (eligible_sound (p := 41) (by decide +kernel))
  · change Nat.nth Nat.Prime 16 = 59
    rw [← count_59]
    exact Nat.nth_count (eligible_sound (p := 59) (by decide +kernel))
  · change Nat.nth Nat.Prime 18 = 67
    rw [← count_67]
    exact Nat.nth_count (eligible_sound (p := 67) (by decide +kernel))
  · change Nat.nth Nat.Prime 22 = 83
    rw [← count_83]
    exact Nat.nth_count (eligible_sound (p := 83) (by decide +kernel))
  · change Nat.nth Nat.Prime 28 = 109
    rw [← count_109]
    exact Nat.nth_count (eligible_sound (p := 109) (by decide +kernel))
  · change Nat.nth Nat.Prime 30 = 127
    rw [← count_127]
    exact Nat.nth_count (eligible_sound (p := 127) (by decide +kernel))
  · change Nat.nth Nat.Prime 36 = 157
    rw [← count_157]
    exact Nat.nth_count (eligible_sound (p := 157) (by decide +kernel))
  · change Nat.nth Nat.Prime 40 = 179
    rw [← count_179]
    exact Nat.nth_count (eligible_sound (p := 179) (by decide +kernel))
  · change Nat.nth Nat.Prime 42 = 191
    rw [← count_191]
    exact Nat.nth_count (eligible_sound (p := 191) (by decide +kernel))
  · change Nat.nth Nat.Prime 46 = 211
    rw [← count_211]
    exact Nat.nth_count (eligible_sound (p := 211) (by decide +kernel))
  · change Nat.nth Nat.Prime 52 = 241
    rw [← count_241]
    exact Nat.nth_count (eligible_sound (p := 241) (by decide +kernel))
  · change Nat.nth Nat.Prime 58 = 277
    rw [← count_277]
    exact Nat.nth_count (eligible_sound (p := 277) (by decide +kernel))
  · change Nat.nth Nat.Prime 60 = 283
    rw [← count_283]
    exact Nat.nth_count (eligible_sound (p := 283) (by decide +kernel))
  · change Nat.nth Nat.Prime 66 = 331
    rw [← count_331]
    exact Nat.nth_count (eligible_sound (p := 331) (by decide +kernel))
  · change Nat.nth Nat.Prime 70 = 353
    rw [← count_353]
    exact Nat.nth_count (eligible_sound (p := 353) (by decide +kernel))
  · change Nat.nth Nat.Prime 72 = 367
    rw [← count_367]
    exact Nat.nth_count (eligible_sound (p := 367) (by decide +kernel))
  · change Nat.nth Nat.Prime 78 = 401
    rw [← count_401]
    exact Nat.nth_count (eligible_sound (p := 401) (by decide +kernel))
  · change Nat.nth Nat.Prime 82 = 431
    rw [← count_431]
    exact Nat.nth_count (eligible_sound (p := 431) (by decide +kernel))
  · change Nat.nth Nat.Prime 88 = 461
    rw [← count_461]
    exact Nat.nth_count (eligible_sound (p := 461) (by decide +kernel))
  · change Nat.nth Nat.Prime 96 = 509
    rw [← count_509]
    exact Nat.nth_count (eligible_sound (p := 509) (by decide +kernel))
  · change Nat.nth Nat.Prime 100 = 547
    rw [← count_547]
    exact Nat.nth_count (eligible_sound (p := 547) (by decide +kernel))
  · change Nat.nth Nat.Prime 102 = 563
    rw [← count_563]
    exact Nat.nth_count (eligible_sound (p := 563) (by decide +kernel))
  · change Nat.nth Nat.Prime 106 = 587
    rw [← count_587]
    exact Nat.nth_count (eligible_sound (p := 587) (by decide +kernel))
  · change Nat.nth Nat.Prime 108 = 599
    rw [← count_599]
    exact Nat.nth_count (eligible_sound (p := 599) (by decide +kernel))
  · change Nat.nth Nat.Prime 112 = 617
    rw [← count_617]
    exact Nat.nth_count (eligible_sound (p := 617) (by decide +kernel))
  · change Nat.nth Nat.Prime 126 = 709
    rw [← count_709]
    exact Nat.nth_count (eligible_sound (p := 709) (by decide +kernel))
  · change Nat.nth Nat.Prime 130 = 739
    rw [← count_739]
    exact Nat.nth_count (eligible_sound (p := 739) (by decide +kernel))
  · change Nat.nth Nat.Prime 136 = 773
    rw [← count_773]
    exact Nat.nth_count (eligible_sound (p := 773) (by decide +kernel))
  · change Nat.nth Nat.Prime 138 = 797
    rw [← count_797]
    exact Nat.nth_count (eligible_sound (p := 797) (by decide +kernel))
  · change Nat.nth Nat.Prime 148 = 859
    rw [← count_859]
    exact Nat.nth_count (eligible_sound (p := 859) (by decide +kernel))
  · change Nat.nth Nat.Prime 150 = 877
    rw [← count_877]
    exact Nat.nth_count (eligible_sound (p := 877) (by decide +kernel))
  · change Nat.nth Nat.Prime 156 = 919
    rw [← count_919]
    exact Nat.nth_count (eligible_sound (p := 919) (by decide +kernel))
  · change Nat.nth Nat.Prime 162 = 967
    rw [← count_967]
    exact Nat.nth_count (eligible_sound (p := 967) (by decide +kernel))
  · change Nat.nth Nat.Prime 166 = 991
    rw [← count_991]
    exact Nat.nth_count (eligible_sound (p := 991) (by decide +kernel))
  · change Nat.nth Nat.Prime 178 = 1063
    rw [← count_1063]
    exact Nat.nth_count (eligible_sound (p := 1063) (by decide +kernel))
  · change Nat.nth Nat.Prime 180 = 1087
    rw [← count_1087]
    exact Nat.nth_count (eligible_sound (p := 1087) (by decide +kernel))
  · change Nat.nth Nat.Prime 190 = 1153
    rw [← count_1153]
    exact Nat.nth_count (eligible_sound (p := 1153) (by decide +kernel))
  · change Nat.nth Nat.Prime 192 = 1171
    rw [← count_1171]
    exact Nat.nth_count (eligible_sound (p := 1171) (by decide +kernel))
  · change Nat.nth Nat.Prime 196 = 1201
    rw [← count_1201]
    exact Nat.nth_count (eligible_sound (p := 1201) (by decide +kernel))
  · change Nat.nth Nat.Prime 198 = 1217
    rw [← count_1217]
    exact Nat.nth_count (eligible_sound (p := 1217) (by decide +kernel))
  · change Nat.nth Nat.Prime 210 = 1297
    rw [← count_1297]
    exact Nat.nth_count (eligible_sound (p := 1297) (by decide +kernel))
  · change Nat.nth Nat.Prime 222 = 1409
    rw [← count_1409]
    exact Nat.nth_count (eligible_sound (p := 1409) (by decide +kernel))
  · change Nat.nth Nat.Prime 228 = 1447
    rw [← count_1447]
    exact Nat.nth_count (eligible_sound (p := 1447) (by decide +kernel))
  · change Nat.nth Nat.Prime 232 = 1471
    rw [← count_1471]
    exact Nat.nth_count (eligible_sound (p := 1471) (by decide +kernel))
  · change Nat.nth Nat.Prime 240 = 1523
    rw [← count_1523]
    exact Nat.nth_count (eligible_sound (p := 1523) (by decide +kernel))
  · change Nat.nth Nat.Prime 250 = 1597
    rw [← count_1597]
    exact Nat.nth_count (eligible_sound (p := 1597) (by decide +kernel))
  · change Nat.nth Nat.Prime 256 = 1621
    rw [← count_1621]
    exact Nat.nth_count (eligible_sound (p := 1621) (by decide +kernel))
  · change Nat.nth Nat.Prime 262 = 1669
    rw [← count_1669]
    exact Nat.nth_count (eligible_sound (p := 1669) (by decide +kernel))
  · change Nat.nth Nat.Prime 268 = 1723
    rw [← count_1723]
    exact Nat.nth_count (eligible_sound (p := 1723) (by decide +kernel))
  · change Nat.nth Nat.Prime 270 = 1741
    rw [← count_1741]
    exact Nat.nth_count (eligible_sound (p := 1741) (by decide +kernel))
  · change Nat.nth Nat.Prime 276 = 1787
    rw [← count_1787]
    exact Nat.nth_count (eligible_sound (p := 1787) (by decide +kernel))
  · change Nat.nth Nat.Prime 282 = 1847
    rw [← count_1847]
    exact Nat.nth_count (eligible_sound (p := 1847) (by decide +kernel))
  · change Nat.nth Nat.Prime 312 = 2081
    rw [← count_2081]
    exact Nat.nth_count (eligible_sound (p := 2081) (by decide +kernel))
  · change Nat.nth Nat.Prime 330 = 2221
    rw [← count_2221]
    exact Nat.nth_count (eligible_sound (p := 2221) (by decide +kernel))
  · change Nat.nth Nat.Prime 336 = 2269
    rw [← count_2269]
    exact Nat.nth_count (eligible_sound (p := 2269) (by decide +kernel))
  · change Nat.nth Nat.Prime 346 = 2341
    rw [← count_2341]
    exact Nat.nth_count (eligible_sound (p := 2341) (by decide +kernel))
  · change Nat.nth Nat.Prime 366 = 2477
    rw [← count_2477]
    exact Nat.nth_count (eligible_sound (p := 2477) (by decide +kernel))
  · change Nat.nth Nat.Prime 378 = 2609
    rw [← count_2609]
    exact Nat.nth_count (eligible_sound (p := 2609) (by decide +kernel))
  · change Nat.nth Nat.Prime 382 = 2647
    rw [← count_2647]
    exact Nat.nth_count (eligible_sound (p := 2647) (by decide +kernel))
  · change Nat.nth Nat.Prime 388 = 2683
    rw [← count_2683]
    exact Nat.nth_count (eligible_sound (p := 2683) (by decide +kernel))
  · change Nat.nth Nat.Prime 400 = 2749
    rw [← count_2749]
    exact Nat.nth_count (eligible_sound (p := 2749) (by decide +kernel))
  · change Nat.nth Nat.Prime 420 = 2909
    rw [← count_2909]
    exact Nat.nth_count (eligible_sound (p := 2909) (by decide +kernel))
  · change Nat.nth Nat.Prime 430 = 3001
    rw [← count_3001]
    exact Nat.nth_count (eligible_sound (p := 3001) (by decide +kernel))
  · change Nat.nth Nat.Prime 438 = 3067
    rw [← count_3067]
    exact Nat.nth_count (eligible_sound (p := 3067) (by decide +kernel))
  · change Nat.nth Nat.Prime 442 = 3109
    rw [← count_3109]
    exact Nat.nth_count (eligible_sound (p := 3109) (by decide +kernel))
  · change Nat.nth Nat.Prime 448 = 3169
    rw [← count_3169]
    exact Nat.nth_count (eligible_sound (p := 3169) (by decide +kernel))
  · change Nat.nth Nat.Prime 460 = 3259
    rw [← count_3259]
    exact Nat.nth_count (eligible_sound (p := 3259) (by decide +kernel))
  · change Nat.nth Nat.Prime 490 = 3517
    rw [← count_3517]
    exact Nat.nth_count (eligible_sound (p := 3517) (by decide +kernel))
  · change Nat.nth Nat.Prime 522 = 3761
    rw [← count_3761]
    exact Nat.nth_count (eligible_sound (p := 3761) (by decide +kernel))
  · change Nat.nth Nat.Prime 586 = 4273
    rw [← count_4273]
    exact Nat.nth_count (eligible_sound (p := 4273) (by decide +kernel))
  · change Nat.nth Nat.Prime 592 = 4339
    rw [← count_4339]
    exact Nat.nth_count (eligible_sound (p := 4339) (by decide +kernel))
  · change Nat.nth Nat.Prime 612 = 4517
    rw [← count_4517]
    exact Nat.nth_count (eligible_sound (p := 4517) (by decide +kernel))
  · change Nat.nth Nat.Prime 616 = 4549
    rw [← count_4549]
    exact Nat.nth_count (eligible_sound (p := 4549) (by decide +kernel))
  · change Nat.nth Nat.Prime 640 = 4759
    rw [← count_4759]
    exact Nat.nth_count (eligible_sound (p := 4759) (by decide +kernel))
  · change Nat.nth Nat.Prime 772 = 5869
    rw [← count_5869]
    exact Nat.nth_count (eligible_sound (p := 5869) (by decide +kernel))
  · change Nat.nth Nat.Prime 862 = 6691
    rw [← count_6691]
    exact Nat.nth_count (eligible_sound (p := 6691) (by decide +kernel))
  · change Nat.nth Nat.Prime 940 = 7417
    rw [← count_7417]
    exact Nat.nth_count (eligible_sound (p := 7417) (by decide +kernel))
  · change Nat.nth Nat.Prime 1018 = 8101
    rw [← count_8101]
    exact Nat.nth_count (eligible_sound (p := 8101) (by decide +kernel))
private def valid (n i : ℕ) : Bool :=
  let p := small i
  let q := 2*n-p
  decide (i < 82 ∧ p+q = 2*n) && eligible p && eligible q && eligible (large i+q-1)

private def block (start data : ℕ) : Prop :=
  ∀ i : Fin 50, 2 < start + i.val + 1 →
    valid (start + i.val + 1) (data / 128 ^ i.val % 128) = true

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_0 : block 0 1265350578226136453227982759466803974642471656918662506435117066249099299672798048590503214856169062400 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_1 : block 50 215715501136382608998507248001771209504788541150610256247568991145594101006658595257731933353927795278081 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_2 : block 100 109362562073334225090477076871495239298579099364822821372219915495620267763433475298337031275070516953480 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_3 : block 150 2256260462535151603689404224782347694050414913003302971334090427423974175648137085149755143832203445894 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_4 : block 200 180453670543373198479388137513596080131495803849802102705124926796106787275392741892764110690474692658310 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_5 : block 250 125852281465762684911750263737559977395765896656727481261769743828115116048868761424388225476006544343168 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_6 : block 300 235734339215723459720410238671228148576310266931847396140222741796207228431933468029901008567071829756944 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_7 : block 350 72807117476795524498794144681010217614258039540366361574665006151456923402288712604960012808864349718923 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_8 : block 400 95504201291882696891504745989948874334883516652819689698841400175927218898166610418225556681794099709576 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_9 : block 450 234209741422189542844533866116529528760212288476064151626053124339093203101008100490000300199799322414860 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_10 : block 500 35975917075958768035602525968549028939308924576632774007652711197888099087262891231128950615501439205635 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_11 : block 550 143782285770372789271570982214964746204116215939653645110351100940678724279770083778781537192533433614734 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_12 : block 600 281318309326427550722561005806730761722610174135893516388645579830999831629159121926441059958447751561 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_13 : block 650 108259213911823400257787651761006793677581574814966300879549700188552745475996372682821773797396498614401 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_14 : block 700 148667440308496501697040724084955238252115461743015189950203821996714072685156929895132776930346657071240 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_15 : block 750 1265350444727203824314940045079820131977474002681584820185320909957583053474059700896903220484605313414 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_16 : block 800 36955866350297368131769890266726957728596569411028324181930777201641786203944776736534415910565883576577 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_17 : block 850 254215499400941494728054679938340800090201557753925504501570217800533861730160810145890585870015236472990 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_18 : block 900 144634500876189590911541601571858449448602920334213757788825136462515777934824454970501742754335368959884 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_19 : block 950 71811832958655094460140728038850423519060333327158331462975898928034182435666247341052528800257989575817 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_20 : block 1000 92962539050032650931689836238113951566311683661390114407275872413948212694366164030753338486992826107008 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_21 : block 1050 272554526660819069221075924714973192448875814688092865441155396923289824786027482839183383530069028867076 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_22 : block 1100 36535938708211829556665449982696491555777797881342520215559067379404722875916666911755017199692317459979 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_23 : block 1150 92953789846824035225199872699208744825036091858765121977303300713648417372965539232968756012264324138120 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_24 : block 1200 252117940768149826228359910268378416972602185509703470118764078692552653889752686060317961032755327353255 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_25 : block 1250 38271505732219264849341892220486360825654424483574907393728949941612413667215346513692038062635682973854 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_26 : block 1300 58411632775687905621269574177958893078095840634943613612837523500723548934880667141158416706754947647107 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_27 : block 1350 2381241873750307507876502150247885426276105931558473327601269903180152125333269576192744392806841295108 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_28 : block 1400 72107111800226291365246360296187573608348513904628812557644348632911736146316493204658406896510985623056 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_29 : block 1450 148710162254070545516379928647235625511298084480691850921076973587652201504048102014729453707412765771407 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_30 : block 1500 55159438990002233606018423111082282724035251145971649576066565583420060735080624642207832078610920916642 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_31 : block 1550 179615953449072034210348617473133023992956818376153046878298110073916579617402213695989550056762956662288 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_32 : block 1600 234771926139248755767593649908755526286577111919354609424025476207379650880426892931530623701922969912579 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_33 : block 1650 681177792613422145576509596388238630434398449514830863339654637784828619636183688034778960855267509749388 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_34 : block 1700 485059023851966095630458701076865445454234503509255597242338691775127302775082734285122745909925583766667 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_35 : block 1750 293550946342600232647092481727839274216356620523733088224760138635177806449357162141444862369340406252870 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_36 : block 1800 2241043829605446349533163648778460641968301823052319419066294034148667358755153636934538352186693468553 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_37 : block 1850 286827456775293816617419766892399462328795998782446687174573403162193363753880460543424561032790371715209 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_38 : block 1900 65099220419597456830967673614451605538829006334757836330759016776965388019044886388310849798726112838046 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_39 : block 1950 55032434604831319908457311780424068123612876824947508201174209491217766206051766279651797934152190347012 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_40 : block 2000 360193271429030256170815030416216762056865981720313701262800375168111229800752288591850453885309520185743 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_41 : block 2050 130751807327289049763023513141535436370482330002931105831937348043588189019048625036008987629831491488398 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_42 : block 2100 235328612749083010870626547746206528045219991668176764945551907999570177803658867760885022466823426170892 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_43 : block 2150 181740937432160490454002469206320815820877695870492632835926334800823341686309862742986506167499146626566 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_44 : block 2200 110871766479349024981809798612960084866213801033933699265977967957765906697327934368783673259631711946371 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_45 : block 2250 253665516042148893769061228218376548879873120027597801414922933810077316141722255674200495911711495405958 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_46 : block 2300 360243553352213853154903253536710419909302208204709175620422566334581758393862421458279808339015742768387 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_47 : block 2350 197536089626960954310856924267123790077662926496522795040331814186216418920275146877978484862306113307779 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_48 : block 2400 56980496432703053213441026709829827714029303318947650100290581322212995419928494276424834689159202564130 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_49 : block 2450 36017475180216379566096460901444685808688425183193759568339088721495455794217753188174299095565989561867 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_50 : block 2500 109352856892405768910622695543426208405324665892489126155630642768930794430747898088652092062839903469696 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_51 : block 2550 146149251500948643256553113877675382775206849250256753893892022255173860339239791559028145853057565036315 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_52 : block 2600 108953666203054039462196646777760766287152052079765873108910444024529467857059422393316846703649715619079 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_53 : block 2650 520061626892248637238636688465381526069345848679610049817994917004395022220491762140286705080941194626184 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_54 : block 2700 276202945978057421454979915972541887933749678279536102125043885128789244002998418946082509925119783323433 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_55 : block 2750 108253677425575394193127438487145656944574086854021907128156378010412171608091068970397314161485048452750 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_56 : block 2800 91422791242831439917275011773950088864061292560148828830009846570270790859291256620539713689434108265880 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_57 : block 2850 932014900902848878764044761242892534244019993519763861032340826835641980262878829139750760952760616633990 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_58 : block 2900 215757187451008160207505383644382817715809565099076497592440625436981415816356008016436841680650986309763 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_59 : block 2950 113120327186898127184817883424302577252004225925961776587578629693327012943057913488053820300073307276942 := by
  unfold block
  decide +kernel

private def packed : ℕ → ℕ
  | 0 => 1265350578226136453227982759466803974642471656918662506435117066249099299672798048590503214856169062400
  | 1 => 215715501136382608998507248001771209504788541150610256247568991145594101006658595257731933353927795278081
  | 2 => 109362562073334225090477076871495239298579099364822821372219915495620267763433475298337031275070516953480
  | 3 => 2256260462535151603689404224782347694050414913003302971334090427423974175648137085149755143832203445894
  | 4 => 180453670543373198479388137513596080131495803849802102705124926796106787275392741892764110690474692658310
  | 5 => 125852281465762684911750263737559977395765896656727481261769743828115116048868761424388225476006544343168
  | 6 => 235734339215723459720410238671228148576310266931847396140222741796207228431933468029901008567071829756944
  | 7 => 72807117476795524498794144681010217614258039540366361574665006151456923402288712604960012808864349718923
  | 8 => 95504201291882696891504745989948874334883516652819689698841400175927218898166610418225556681794099709576
  | 9 => 234209741422189542844533866116529528760212288476064151626053124339093203101008100490000300199799322414860
  | 10 => 35975917075958768035602525968549028939308924576632774007652711197888099087262891231128950615501439205635
  | 11 => 143782285770372789271570982214964746204116215939653645110351100940678724279770083778781537192533433614734
  | 12 => 281318309326427550722561005806730761722610174135893516388645579830999831629159121926441059958447751561
  | 13 => 108259213911823400257787651761006793677581574814966300879549700188552745475996372682821773797396498614401
  | 14 => 148667440308496501697040724084955238252115461743015189950203821996714072685156929895132776930346657071240
  | 15 => 1265350444727203824314940045079820131977474002681584820185320909957583053474059700896903220484605313414
  | 16 => 36955866350297368131769890266726957728596569411028324181930777201641786203944776736534415910565883576577
  | 17 => 254215499400941494728054679938340800090201557753925504501570217800533861730160810145890585870015236472990
  | 18 => 144634500876189590911541601571858449448602920334213757788825136462515777934824454970501742754335368959884
  | 19 => 71811832958655094460140728038850423519060333327158331462975898928034182435666247341052528800257989575817
  | 20 => 92962539050032650931689836238113951566311683661390114407275872413948212694366164030753338486992826107008
  | 21 => 272554526660819069221075924714973192448875814688092865441155396923289824786027482839183383530069028867076
  | 22 => 36535938708211829556665449982696491555777797881342520215559067379404722875916666911755017199692317459979
  | 23 => 92953789846824035225199872699208744825036091858765121977303300713648417372965539232968756012264324138120
  | 24 => 252117940768149826228359910268378416972602185509703470118764078692552653889752686060317961032755327353255
  | 25 => 38271505732219264849341892220486360825654424483574907393728949941612413667215346513692038062635682973854
  | 26 => 58411632775687905621269574177958893078095840634943613612837523500723548934880667141158416706754947647107
  | 27 => 2381241873750307507876502150247885426276105931558473327601269903180152125333269576192744392806841295108
  | 28 => 72107111800226291365246360296187573608348513904628812557644348632911736146316493204658406896510985623056
  | 29 => 148710162254070545516379928647235625511298084480691850921076973587652201504048102014729453707412765771407
  | 30 => 55159438990002233606018423111082282724035251145971649576066565583420060735080624642207832078610920916642
  | 31 => 179615953449072034210348617473133023992956818376153046878298110073916579617402213695989550056762956662288
  | 32 => 234771926139248755767593649908755526286577111919354609424025476207379650880426892931530623701922969912579
  | 33 => 681177792613422145576509596388238630434398449514830863339654637784828619636183688034778960855267509749388
  | 34 => 485059023851966095630458701076865445454234503509255597242338691775127302775082734285122745909925583766667
  | 35 => 293550946342600232647092481727839274216356620523733088224760138635177806449357162141444862369340406252870
  | 36 => 2241043829605446349533163648778460641968301823052319419066294034148667358755153636934538352186693468553
  | 37 => 286827456775293816617419766892399462328795998782446687174573403162193363753880460543424561032790371715209
  | 38 => 65099220419597456830967673614451605538829006334757836330759016776965388019044886388310849798726112838046
  | 39 => 55032434604831319908457311780424068123612876824947508201174209491217766206051766279651797934152190347012
  | 40 => 360193271429030256170815030416216762056865981720313701262800375168111229800752288591850453885309520185743
  | 41 => 130751807327289049763023513141535436370482330002931105831937348043588189019048625036008987629831491488398
  | 42 => 235328612749083010870626547746206528045219991668176764945551907999570177803658867760885022466823426170892
  | 43 => 181740937432160490454002469206320815820877695870492632835926334800823341686309862742986506167499146626566
  | 44 => 110871766479349024981809798612960084866213801033933699265977967957765906697327934368783673259631711946371
  | 45 => 253665516042148893769061228218376548879873120027597801414922933810077316141722255674200495911711495405958
  | 46 => 360243553352213853154903253536710419909302208204709175620422566334581758393862421458279808339015742768387
  | 47 => 197536089626960954310856924267123790077662926496522795040331814186216418920275146877978484862306113307779
  | 48 => 56980496432703053213441026709829827714029303318947650100290581322212995419928494276424834689159202564130
  | 49 => 36017475180216379566096460901444685808688425183193759568339088721495455794217753188174299095565989561867
  | 50 => 109352856892405768910622695543426208405324665892489126155630642768930794430747898088652092062839903469696
  | 51 => 146149251500948643256553113877675382775206849250256753893892022255173860339239791559028145853057565036315
  | 52 => 108953666203054039462196646777760766287152052079765873108910444024529467857059422393316846703649715619079
  | 53 => 520061626892248637238636688465381526069345848679610049817994917004395022220491762140286705080941194626184
  | 54 => 276202945978057421454979915972541887933749678279536102125043885128789244002998418946082509925119783323433
  | 55 => 108253677425575394193127438487145656944574086854021907128156378010412171608091068970397314161485048452750
  | 56 => 91422791242831439917275011773950088864061292560148828830009846570270790859291256620539713689434108265880
  | 57 => 932014900902848878764044761242892534244019993519763861032340826835641980262878829139750760952760616633990
  | 58 => 215757187451008160207505383644382817715809565099076497592440625436981415816356008016436841680650986309763
  | 59 => 113120327186898127184817883424302577252004225925961776587578629693327012943057913488053820300073307276942
  | _ => 0

private theorem blocks (j : Fin 60) : block (50 * j.val) (packed j.val) := by
  fin_cases j
  · exact block_0
  · exact block_1
  · exact block_2
  · exact block_3
  · exact block_4
  · exact block_5
  · exact block_6
  · exact block_7
  · exact block_8
  · exact block_9
  · exact block_10
  · exact block_11
  · exact block_12
  · exact block_13
  · exact block_14
  · exact block_15
  · exact block_16
  · exact block_17
  · exact block_18
  · exact block_19
  · exact block_20
  · exact block_21
  · exact block_22
  · exact block_23
  · exact block_24
  · exact block_25
  · exact block_26
  · exact block_27
  · exact block_28
  · exact block_29
  · exact block_30
  · exact block_31
  · exact block_32
  · exact block_33
  · exact block_34
  · exact block_35
  · exact block_36
  · exact block_37
  · exact block_38
  · exact block_39
  · exact block_40
  · exact block_41
  · exact block_42
  · exact block_43
  · exact block_44
  · exact block_45
  · exact block_46
  · exact block_47
  · exact block_48
  · exact block_49
  · exact block_50
  · exact block_51
  · exact block_52
  · exact block_53
  · exact block_54
  · exact block_55
  · exact block_56
  · exact block_57
  · exact block_58
  · exact block_59

private theorem represented (n i : ℕ) (h : valid n i = true) : 0 < a n := by
  let p := small i
  let q := 2*n-p
  change (decide (i < 82 ∧ p+q = 2*n) && eligible p && eligible q && eligible (large i+q-1)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hi, he⟩, hp⟩, hq⟩, hr⟩ := h
  have hpr : pr p = large i := index_sound ⟨i,hi⟩
  unfold a
  have hf : Set.Finite {t : ℕ × ℕ | P n t.1 t.2} := by
    apply ((Set.finite_Iic (2*n)).prod (Set.finite_Iic (2*n))).subset
    intro t ht
    have hx := (show P n t.1 t.2 from ht).1
    exact ⟨by change t.1 ≤ 2*n; omega, by change t.2 ≤ 2*n; omega⟩
  exact (Set.ncard_pos hf).2 ⟨(p,q), he, eligible_sound hp, eligible_sound hq, by rw [hpr]; exact eligible_sound hr⟩

theorem OMA.solution : OMA.R_oeis_a235187_R1.H1 := by
  intro n hn ht
  let j : Fin 60 := ⟨(n - 1) / 50, by omega⟩
  let i : Fin 50 := ⟨(n - 1) % 50, Nat.mod_lt _ (by decide)⟩
  have e : 50 * j.val + i.val + 1 = n := by dsimp [i, j]; omega
  have h := blocks j i
  rw [e] at h
  exact represented n _ (h hn)
